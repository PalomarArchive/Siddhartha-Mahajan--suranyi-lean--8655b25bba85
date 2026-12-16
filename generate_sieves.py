#!/usr/bin/env python3
import os
import math

LEAN_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "src", "SuranyiProof")

# 19 primes > 580,000 and < 2^20 = 1,048,576
PS_K24 = [
    580001, 580031, 580033, 580079, 580081, 580093, 580133, 580163, 580169, 580183,
    580187, 580201, 580213, 580219, 580231, 580259, 580291, 580301, 580303,
]

# Greedy set-cover primes from find_primes_greedy.c
MOD_CONFIGS = {
    "Mod0": {
        "N": 55000,
        "depth": 4,  # 2^4 * 4096 = 65536 > 55673
        "ks": {
            3: [55609, 55373, 55291, 55219, 55673, 55589, 55163, 55441, 55009, 55259, 55201, 55021, 55049, 55579, 55633, 55631, 55061, 55529, 55109, 55073, 55001],
            6: [55331, 55373, 55339, 55663, 55259, 55487, 55201, 55051, 55229, 55001],
            9: [55109, 55579, 55603, 55213, 55207, 55663, 55117, 55343, 55229, 55529, 55339, 55333, 55373, 55079, 55009, 55331, 55049, 55073],
            12: [55079, 55343, 55049, 55249, 55021, 55457, 55109, 55213, 55103],
            15: [55021, 55333, 55061, 55331, 55343, 55411, 55441, 55439, 55049, 55213, 55009, 55663, 55603, 55259, 55057, 55633, 55381, 55399, 55073],
        },
    },
    "Mod2": {
        "N": 112000,
        "depth": 5,  # 2^5 * 4096 = 131072 > 112741
        "ks": {
            5: [112067, 112687, 112213, 112097, 112663, 112657, 112397, 112601, 112289, 112337, 112121, 112603, 112139, 112061, 112291, 112253, 112103, 112363, 112031, 112111],
            8: [112181, 112247, 112601, 112241, 112429, 112139, 112291, 112559, 112481, 112031, 112067],
            11: [112621, 112129, 112559, 112459, 112241, 112403, 112181, 112153, 112349, 112261, 112361, 112663, 112279, 112363, 112139, 112019, 112253, 112741, 112061, 112103],
            14: [112397, 112289, 112163, 112111, 112291, 112577, 112031, 112241, 112019, 112303],
        },
    },
    "Mod1": {
        "N": 165000,
        "depth": 6,  # 2^6 * 4096 = 262144 > 165707
        "ks": {
            7: [165703, 165047, 165313, 165079, 165559, 165083, 165463, 165211, 165437, 165397, 165049, 165611, 165469, 165541, 165041, 165233, 165379, 165059, 165037, 165089, 165103],
            10: [165089, 165673, 165001, 165233, 165317, 165541, 165703, 165349, 165511, 165037, 165041],
            13: [165049, 165707, 165083, 165001, 165611, 165587, 165089, 165041, 165589, 165541, 165233, 165349, 165617, 165203, 165047, 165533, 165443, 165367, 165173, 165059, 165293],
        },
    },
}


def write_lean(name, content):
    path = os.path.join(LEAN_DIR, name)
    with open(path, "w") as f:
        f.write(content)
    return path


def gen_k24():
    M = 1
    for p in PS_K24:
        M *= p

    # 1. SieveK24Defs.lean (Init-only)
    write_lean(
        "SieveK24Defs.lean",
        f"""module

public import SuranyiProof.SieveDefs

@[expose] public section

namespace SuranyiSieve

def ps_k24 : List Nat :=
  {PS_K24}

def M_k24 : Nat := ps_k24.foldl (· * ·) 1

end SuranyiSieve
""",
    )

    # 2. SieveK24Primes.lean
    cases_prime = " | ".join(["rfl"] * len(PS_K24))
    write_lean(
        "SieveK24Primes.lean",
        f"""module

public import SuranyiProof.SieveCore
public import SuranyiProof.SieveK24Defs

@[expose] public section

namespace SuranyiSieve

lemma k24_M_gt : 1 < M_k24 := by decide +kernel

lemma k24_dvd : ∀ p ∈ ps_k24, p ∣ M_k24 := by decide +kernel

lemma k24_prime : ∀ p ∈ ps_k24, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := by
  intro p hp
  simp only [ps_k24, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with {cases_prime} <;> norm_num

end SuranyiSieve
""",
    )

    chunk_files = []
    for k, c, label, expected_surv0 in [(2, 4, "K2", [2, 3]), (4, 1, "K4", [4, 5, 7])]:
        N = 580000
        step_size = 2000
        chunks_per_file = 10
        # Simulate chunks
        a = 2
        fac = 1
        chunks = []
        while a <= N:
            steps = min(step_size, N - a + 1)
            a_start, fac_start = a, fac
            surv = []
            for _ in range(steps):
                fac = (fac * a) % M
                ok = True
                for p in PS_K24:
                    val = (c * (fac % p) + 1) % p
                    if pow(val, (p - 1) // 2, p) == p - 1:
                        ok = False
                        break
                if ok:
                    surv.append(a)
                a += 1
            chunks.append((a_start, steps, fac_start, surv, fac))
        assert chunks[0][3] == expected_surv0, f"k={k} surv0={chunks[0][3]}"
        for ch in chunks[1:]:
            assert ch[3] == [], f"k={k} unexpected surv={ch[3]} at a={ch[0]}"

        # Write 29 chunk files (10 chunks each)
        n_files = (len(chunks) + chunks_per_file - 1) // chunks_per_file
        for f_idx in range(n_files):
            sub = chunks[f_idx * chunks_per_file : (f_idx + 1) * chunks_per_file]
            fname = f"Sieve{label}_C{f_idx:02d}.lean"
            lines = ["module", "", "public import SuranyiProof.SieveDefs", "public import SuranyiProof.SieveK24Defs", "", "@[expose] public section", "", "namespace SuranyiSieve", ""]
            for j, (a_s, st, f_s, surv, f_e) in enumerate(sub):
                g_idx = f_idx * chunks_per_file + j
                lines.append(
                    f"theorem {label.lower()}_c{g_idx} : eulerPassState {c} M_k24 ps_k24 {st} {a_s} {f_s} [] = ({surv}, {f_e}) := by decide +kernel"
                )
            lines.append("")
            lines.append("end SuranyiSieve")
            write_lean(fname, "\n".join(lines) + "\n")
            chunk_files.append(fname)

        # Write wrapper SieveK2.lean / SieveK4.lean
        imports = "\n".join(["module", "", "public import SuranyiProof.SieveCore", "public import SuranyiProof.SieveK24Primes"] + [f"public import SuranyiProof.Sieve{label}_C{i:02d}" for i in range(n_files)])
        # Build fac chain theorems
        fac_lemmas = []
        for g_idx, (a_s, st, f_s, surv, f_e) in enumerate(chunks):
            if g_idx == 0:
                fac_lemmas.append(f"private lemma {label.lower()}_fac0 : (2 - 1).factorial % M_k24 = 1 := by simp [Nat.mod_eq_of_lt k24_M_gt]")
            else:
                prev_a, prev_st, prev_f, _, _ = chunks[g_idx - 1]
                fac_lemmas.append(
                    f"private lemma {label.lower()}_fac{g_idx} : ({a_s - 1}).factorial % M_k24 = {f_s} := by\n"
                    f"  have h := congrArg Prod.snd {label.lower()}_c{g_idx - 1}\n"
                    f"  rw [eulerPassState_eq] at h; dsimp only at h\n"
                    f"  have hfac := facModAux_eq M_k24 k24_M_gt {prev_st} {prev_a} {prev_f} (by omega)\n"
                    f"    (by rw [show {prev_a} - 1 = {prev_a - 1} by rfl]; exact {label.lower()}_fac{g_idx - 1}.symm)\n"
                    f"  rw [show {prev_a} - 1 + {prev_st} = {a_s - 1} by rfl] at hfac\n"
                    f"  exact hfac.symm.trans h"
                )

        # Helper per file-group of 10 chunks
        grp_lemmas = []
        for f_idx in range(n_files):
            sub = chunks[f_idx * chunks_per_file : (f_idx + 1) * chunks_per_file]
            a_lo = sub[0][0]
            a_hi = sub[-1][0] + sub[-1][1] - 1
            ret_type = f"A ∈ ({expected_surv0} : List ℕ)" if f_idx == 0 else "False"
            body = [
                f"private lemma {label.lower()}_g{f_idx} {{A B : ℕ}} (hlo : {a_lo} ≤ A) (hhi : A ≤ {a_hi})",
                f"    (hsq : {c} * A.factorial + 1 = ({'2 * B + 3' if k == 2 else 'B ^ 2 + 5 * B + 5'}) * ({'2 * B + 3' if k == 2 else 'B ^ 2 + 5 * B + 5'})) : {ret_type} := by",
            ]
            for j, (a_s, st, f_s, surv, f_e) in enumerate(sub):
                g_idx = f_idx * chunks_per_file + j
                a_end = a_s + st
                indent = "  "
                if j < len(sub) - 1:
                    body.append(f"{indent}by_cases h{g_idx} : A < {a_end}")
                    body.append(f"{indent}· have hc := congrArg Prod.fst {label.lower()}_c{g_idx}")
                    body.append(f"{indent}  rw [eulerPassState_eq, eulerPassTR_eq _ _ _ (fun p hp => ⟨(k24_prime p hp).1.one_lt, (k24_prime p hp).2.2⟩)] at hc; dsimp only at hc")
                    body.append(f"{indent}  have hmem := eulerPass_mem {c} M_k24 ps_k24 k24_M_gt k24_dvd k24_prime {st} {a_s} {f_s} [] A _ (by omega) (by rw [show {a_s} - 1 = {a_s - 1} by rfl]; exact {label.lower()}_fac{g_idx}.symm) (by omega) h{g_idx} hsq")
                    if f_idx == 0 and j == 0:
                        body.append(f"{indent}  simpa [hc] using hmem")
                    else:
                        body.append(f"{indent}  simp [hc] at hmem")
                else:
                    body.append(f"{indent}have hc := congrArg Prod.fst {label.lower()}_c{g_idx}")
                    body.append(f"{indent}rw [eulerPassState_eq, eulerPassTR_eq _ _ _ (fun p hp => ⟨(k24_prime p hp).1.one_lt, (k24_prime p hp).2.2⟩)] at hc; dsimp only at hc")
                    body.append(f"{indent}have hmem := eulerPass_mem {c} M_k24 ps_k24 k24_M_gt k24_dvd k24_prime {st} {a_s} {f_s} [] A _ (by omega) (by rw [show {a_s} - 1 = {a_s - 1} by rfl]; exact {label.lower()}_fac{g_idx}.symm) (by omega) (by omega) hsq")
                    body.append(f"{indent}simp [hc] at hmem")
            grp_lemmas.append("\n".join(body))

        # Main theorem dispatch
        main_lines = []
        if k == 2:
            main_lines.append("lemma suranyi_k2_le_580000 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 580000) (hAB : A ≤ B)")
            main_lines.append("    (hEq : A.factorial = (B + 1) * (B + 2)) : False := by")
            main_lines.append("  have hsq : 4 * A.factorial + 1 = (2 * B + 3) * (2 * B + 3) := by rw [hEq]; ring")
        else:
            main_lines.append("lemma suranyi_k4_le_580000 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 580000) (hAB : A ≤ B)")
            main_lines.append("    (hEq : A.factorial = (B + 1) * (B + 2) * (B + 3) * (B + 4)) : False := by")
            main_lines.append("  have hsq : 1 * A.factorial + 1 = (B ^ 2 + 5 * B + 5) * (B ^ 2 + 5 * B + 5) := by rw [hEq]; ring")

        for f_idx in range(n_files):
            sub = chunks[f_idx * chunks_per_file : (f_idx + 1) * chunks_per_file]
            a_lo = sub[0][0]
            a_hi = sub[-1][0] + sub[-1][1] - 1
            if f_idx < n_files - 1:
                main_lines.append(f"  by_cases hg{f_idx} : A ≤ {a_hi}")
                if f_idx == 0:
                    main_lines.append(f"  · have hmem := k2_g0 hA2 hg0 hsq" if k == 2 else f"  · have hmem := k4_g0 hA2 hg0 hsq")
                    if k == 2:
                        main_lines.append("    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem")
                        main_lines.append("    have hlt : A.factorial < (A + 1) * (A + 2) := by rcases hmem with rfl | rfl <;> decide")
                        main_lines.append("    have hge : (A + 1) * (A + 2) ≤ A.factorial := by rw [hEq]; exact Nat.mul_le_mul (by omega) (by omega)")
                        main_lines.append("    omega")
                    else:
                        main_lines.append("    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem")
                        main_lines.append("    have hlt : A.factorial < (A + 1) * (A + 2) * (A + 3) * (A + 4) := by rcases hmem with rfl | rfl | rfl <;> decide")
                        main_lines.append("    have hge : (A + 1) * (A + 2) * (A + 3) * (A + 4) ≤ A.factorial := by")
                        main_lines.append("      rw [hEq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)")
                        main_lines.append("    omega")
                else:
                    main_lines.append(f"  · exact {label.lower()}_g{f_idx} (by omega) hg{f_idx} hsq")
            else:
                main_lines.append(f"  exact {label.lower()}_g{f_idx} (by omega) hA_le hsq")

        wrapper = "\n\n".join([imports, "@[expose] public section", "namespace SuranyiSieve"] + fac_lemmas + grp_lemmas + ["\n".join(main_lines), "end SuranyiSieve"]) + "\n"
        write_lean(f"Sieve{label}.lean", wrapper)

    return chunk_files


def build_leaf4096(imgs, depth):
    # imgs is set/array of True residues < 2^depth * 4096
    n_leaves = 1 << depth
    leaves = []
    for idx in range(n_leaves):
        mask = 0
        base = idx * 4096
        for bit in range(4096):
            r = base + bit
            if r < len(imgs) and imgs[r]:
                mask |= (1 << bit)
        leaves.append(f"(.leaf {hex(mask)})")
    def make_tree(arr):
        if len(arr) == 1:
            return arr[0]
        return f"(.node {make_tree(arr[0::2])} {make_tree(arr[1::2])})"
    return make_tree(leaves)


def gen_mods():
    leaf_files = []
    pass_files = []
    for mod_name, cfg in MOD_CONFIGS.items():
        N = cfg["N"]
        depth = cfg["depth"]
        mod_imports = ["module", "", "public import SuranyiProof.SieveCore"]
        mod_bodies = ["@[expose] public section", "", "namespace SuranyiSieve", ""]

        for k, primes in cfg["ks"].items():
            is_even = (k % 2 == 0)
            cov_fn = "allCoverEven" if is_even else "allCoverOdd"
            cov_lemma = "allCover_of_even" if is_even else "allCover_of_odd"
            cov_step = 6000 if is_even else 4000

            pass_imports = ["module", "", "public import SuranyiProof.SieveDefs"]
            ps_list_terms = []
            leaf_proofs = []

            for idx, p in enumerate(primes):
                # Compute image of (b+1)..(b+k) mod p
                imgs = bytearray(p)
                imgs[0] = 1
                prod = 1
                for i in range(1, k + 1):
                    prod = (prod * i) % p
                imgs[prod] = 1
                for b in range(1, p - k):
                    prod = (prod * (b + k) * pow(b, p - 2, p)) % p
                    imgs[prod] = 1

                tree_expr = build_leaf4096(imgs, depth)
                half_n = (p - k) // 2 + 1
                n_cov_chunks = (half_n + cov_step - 1) // cov_step
                fname = f"SieveLeaf_{k}_{idx:02d}.lean"
                tname = f"leaf_{k}_{idx:02d}"
                lines = [
                    "module",
                    "",
                    "public import SuranyiProof.SieveDefs",
                    "",
                    "@[expose] public section",
                    "",
                    "namespace SuranyiSieve",
                    "",
                    f"def {tname} : Leaf4096 :=\n  {tree_expr}",
                    "",
                    f"theorem {tname}_zero : {tname}.get 0 {depth} = true := by decide +kernel",
                ]
                for ci in range(n_cov_chunks):
                    lo = ci * cov_step
                    cnt = min(cov_step, half_n - lo)
                    lines.append(
                        f"theorem {tname}_c{ci} : {cov_fn} {tname} {k} {p} {depth} {cnt} {lo} = true := by decide +kernel"
                    )
                lines.extend(["", "end SuranyiSieve", ""])
                write_lean(fname, "\n".join(lines))
                leaf_files.append(fname)
                mod_imports.append(f"public import SuranyiProof.SieveLeaf_{k}_{idx:02d}")
                pass_imports.append(f"public import SuranyiProof.SieveLeaf_{k}_{idx:02d}")
                ps_list_terms.append(f"({p}, {depth}, {tname})")

                # Stitch allCover in Mod wrapper
                if n_cov_chunks == 1:
                    cov_expr = f"{tname}_c0"
                else:
                    # Combine using allCoverEven_add / allCoverOdd_add
                    add_fn = "allCoverEven_add" if is_even else "allCoverOdd_add"
                    cov_expr = f"by\n    have h0 := {tname}_c0"
                    acc_n = min(cov_step, half_n)
                    for ci in range(1, n_cov_chunks):
                        cnt = min(cov_step, half_n - ci * cov_step)
                        cov_expr += f"\n    have h{ci} : {cov_fn} {tname} {k} {p} {depth} {acc_n + cnt} 0 = true := by rw [show {acc_n + cnt} = {acc_n} + {cnt} by rfl, {add_fn}]; simp [h{ci-1}, {tname}_c{ci}]"
                        acc_n += cnt
                    cov_expr += f"\n    exact h{n_cov_chunks - 1}"

                if cov_expr.startswith("by"):
                    leaf_proofs.append(
                        f"private lemma cov_{k}_{idx:02d} : allCover {tname} {k} {p} {depth} {p} 0 = true := by\n"
                        f"  have hcov : {cov_fn} {tname} {k} {p} {depth} {half_n} 0 = true := {cov_expr}\n"
                        f"  exact {cov_lemma} {tname} {k} {p} {depth} (by decide) (by simp) {tname}_zero hcov"
                    )
                else:
                    leaf_proofs.append(
                        f"private lemma cov_{k}_{idx:02d} : allCover {tname} {k} {p} {depth} {p} 0 = true :=\n"
                        f"  {cov_lemma} {tname} {k} {p} {depth} (by decide) (by simp) {tname}_zero {cov_expr}"
                    )

            # SievePass_{k}.lean
            M = 1
            for p in primes:
                M *= p
            pass_step = 2500
            a = 2
            fac = 1
            pass_chunks = []
            # Precompute imgs for python check
            p_imgs = []
            for p in primes:
                imgs = bytearray(p)
                imgs[0] = 1
                prod = 1
                for i in range(1, k + 1):
                    prod = (prod * i) % p
                imgs[prod] = 1
                for b in range(1, p - k):
                    prod = (prod * (b + k) * pow(b, p - 2, p)) % p
                    imgs[prod] = 1
                p_imgs.append((p, imgs))

            while a <= N:
                steps = min(pass_step, N - a + 1)
                a_s, f_s = a, fac
                surv = []
                for _ in range(steps):
                    fac = (fac * a) % M
                    ok = True
                    for p, imgs in p_imgs:
                        if not imgs[fac % p]:
                            ok = False
                            break
                    if ok:
                        surv.append(a)
                    a += 1
                pass_chunks.append((a_s, steps, f_s, surv, fac))

            expected_surv0 = [3, 4, 5, 6] if k == 3 else [k, k + 1]
            assert pass_chunks[0][3] == expected_surv0, f"k={k} surv0={pass_chunks[0][3]}"
            for ch in pass_chunks[1:]:
                assert ch[3] == [], f"k={k} surv={ch[3]} at {ch[0]}"

            pass_fname = f"SievePass_{k}.lean"
            p_lines = pass_imports + [
                "",
                "@[expose] public section",
                "",
                "namespace SuranyiSieve",
                "",
                f"def ps_{k} : List (Nat × Nat × Leaf4096) :=\n  [{', '.join(ps_list_terms)}]",
                "",
                f"def M_{k} : Nat := ps_{k}.foldl (fun acc x => acc * x.1) 1",
                "",
            ]
            for j, (a_s, st, f_s, surv, f_e) in enumerate(pass_chunks):
                p_lines.append(
                    f"theorem pass_{k}_c{j} : filterLeafPassMultiState M_{k} ps_{k} {st} {a_s} {f_s} [] = ({surv}, {f_e}) := by decide +kernel"
                )
            p_lines.extend(["", "end SuranyiSieve", ""])
            write_lean(pass_fname, "\n".join(p_lines))
            pass_files.append(pass_fname)
            mod_imports.append(f"public import SuranyiProof.SievePass_{k}")

            # Stitch k in Mod wrapper
            mod_bodies.extend(leaf_proofs)
            mod_bodies.append(f"private lemma M_{k}_gt : 1 < M_{k} := by decide +kernel")
            mod_bodies.append(f"private lemma ps_{k}_dvd : ∀ x ∈ ps_{k}, 1 < x.1 ∧ x.1 ∣ M_{k} := by decide +kernel")
            cov_cases = "\n".join([f"  · exact ⟨hd.1, hd.2, cov_{k}_{i:02d}⟩" for i in range(len(primes))])
            mod_bodies.append(
                f"private lemma ps_{k}_cov : ∀ x ∈ ps_{k}, 1 < x.1 ∧ x.1 ∣ M_{k} ∧ allCover x.2.2 {k} x.1 x.2.1 x.1 0 = true := by\n"
                f"  intro x hx\n"
                f"  have hd := ps_{k}_dvd x hx\n"
                f"  simp only [ps_{k}, List.mem_cons, List.not_mem_nil, or_false] at hx\n"
                f"  rcases hx with {' | '.join(['rfl'] * len(primes))}\n"
                f"{cov_cases}"
            )
            for j, (a_s, st, f_s, surv, f_e) in enumerate(pass_chunks):
                if j == 0:
                    mod_bodies.append(f"private lemma fac_{k}_0 : (2 - 1).factorial % M_{k} = 1 := by simp [Nat.mod_eq_of_lt M_{k}_gt]")
                else:
                    pa, pst, pf, _, _ = pass_chunks[j - 1]
                    mod_bodies.append(
                        f"private lemma fac_{k}_{j} : ({a_s - 1}).factorial % M_{k} = {f_s} := by\n"
                        f"  have h := congrArg Prod.snd pass_{k}_c{j-1}\n"
                        f"  rw [filterLeafPassMultiState_eq] at h; dsimp only at h\n"
                        f"  have hf := facModAux_eq M_{k} M_{k}_gt {pst} {pa} {pf} (by omega)\n"
                        f"    (by rw [show {pa} - 1 = {pa - 1} by rfl]; exact fac_{k}_{j-1}.symm)\n"
                        f"  rw [show {pa} - 1 + {pst} = {a_s - 1} by rfl] at hf\n"
                        f"  exact hf.symm.trans h"
                    )

            # k-level lemma
            if k == 3:
                k_head = f"private lemma solve_k3 {{A B : ℕ}} (hA2 : 2 ≤ A) (hA_le : A ≤ {N}) (hAB : A ≤ B)\n    (hEq : A.factorial = ∏ i ∈ Finset.range 3, (B + 1 + i)) : A = 6 ∧ B = 7 := by"
            else:
                k_head = f"private lemma solve_k{k} {{A B : ℕ}} (hA2 : 2 ≤ A) (hA_le : A ≤ {N}) (hAB : A ≤ B)\n    (hEq : A.factorial = ∏ i ∈ Finset.range {k}, (B + 1 + i)) : False := by"
            k_lines = [k_head, f"  have hmem : A ∈ ({expected_surv0} : List ℕ) := by"]
            for j, (a_s, st, f_s, surv, f_e) in enumerate(pass_chunks):
                a_end = a_s + st
                if j < len(pass_chunks) - 1:
                    k_lines.append(f"    by_cases h{j} : A < {a_end}")
                    k_lines.append(f"    · have hc := congrArg Prod.fst pass_{k}_c{j}")
                    k_lines.append(f"      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc")
                    k_lines.append(f"      have hm := filterLeafPassMulti_mem M_{k} M_{k}_gt ps_{k} {k} ps_{k}_cov {st} {a_s} {f_s} [] A B (by omega) (by rw [show {a_s} - 1 = {a_s - 1} by rfl]; exact fac_{k}_{j}.symm) (by omega) h{j} hEq")
                    if j == 0:
                        k_lines.append("      simpa [hc] using hm")
                    else:
                        k_lines.append("      simp [hc] at hm")
                else:
                    k_lines.append(f"    have hc := congrArg Prod.fst pass_{k}_c{j}")
                    k_lines.append(f"    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc")
                    k_lines.append(f"    have hm := filterLeafPassMulti_mem M_{k} M_{k}_gt ps_{k} {k} ps_{k}_cov {st} {a_s} {f_s} [] A B (by omega) (by rw [show {a_s} - 1 = {a_s - 1} by rfl]; exact fac_{k}_{j}.symm) (by omega) (by omega) hEq")
                    k_lines.append("    simp [hc] at hm")
            k_lines.append("  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem")
            if k == 3:
                k_lines.append("  have hprod_eq : A.factorial = (B + 1) * (B + 2) * (B + 3) := by simpa [Finset.prod_range_succ, mul_assoc] using hEq")
                k_lines.append("  rcases hmem with rfl | rfl | rfl | rfl")
                for a_small in [3, 4, 5]:
                    k_lines.append(f"  · have hlt : ({a_small} : ℕ).factorial < ({a_small} + 1) * ({a_small} + 2) * ({a_small} + 3) := by decide")
                    k_lines.append(f"    have hge : ({a_small} + 1) * ({a_small} + 2) * ({a_small} + 3) ≤ ({a_small} : ℕ).factorial := by rw [hprod_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)")
                    k_lines.append("    omega")
                k_lines.append("  · refine ⟨rfl, ?_⟩")
                k_lines.append("    have h720 : (B + 1) * (B + 2) * (B + 3) = 720 := hprod_eq.symm.trans (by decide)")
                k_lines.append("    by_contra hB7")
                k_lines.append("    rcases lt_or_gt_of_ne hB7 with hlt | hgt")
                k_lines.append("    · have : (B + 1) * (B + 2) * (B + 3) ≤ 7 * 8 * 9 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)")
                k_lines.append("      omega")
                k_lines.append("    · have : 9 * 10 * 11 ≤ (B + 1) * (B + 2) * (B + 3) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)")
                k_lines.append("      omega")
            else:
                k_lines.append(f"  have hlt : A.factorial < ∏ i ∈ Finset.range {k}, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide")
                k_lines.append(f"  have hge : ∏ i ∈ Finset.range {k}, (A + 1 + i) ≤ A.factorial := by")
                k_lines.append("    rw [hEq]")
                k_lines.append("    exact Finset.prod_le_prod' fun i _ => by omega")
                k_lines.append("  omega")
            mod_bodies.append("\n".join(k_lines))

        # Mod main theorem
        ks_list = list(cfg["ks"].keys())
        if mod_name == "Mod0":
            mod_bodies.append(
                f"lemma suranyi_mod0_le_55000 {{A B k : ℕ}} (hk : k ∈ {ks_list})\n"
                f"    (hA2 : 2 ≤ A) (hA_le : A ≤ 55000) (hAB : A ≤ B)\n"
                f"    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : A = 6 ∧ B = 7 ∧ k = 3 := by\n"
                f"  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk\n"
                f"  rcases hk with rfl | rfl | rfl | rfl | rfl\n"
                f"  · exact ⟨(solve_k3 hA2 hA_le hAB hEq).1, (solve_k3 hA2 hA_le hAB hEq).2, rfl⟩\n"
                f"  · exact False.elim (solve_k6 hA2 hA_le hAB hEq)\n"
                f"  · exact False.elim (solve_k9 hA2 hA_le hAB hEq)\n"
                f"  · exact False.elim (solve_k12 hA2 hA_le hAB hEq)\n"
                f"  · exact False.elim (solve_k15 hA2 hA_le hAB hEq)"
            )
        else:
            thm_name = "suranyi_mod2_le_112000" if mod_name == "Mod2" else "suranyi_mod1_le_165000"
            mod_bodies.append(
                f"lemma {thm_name} {{A B k : ℕ}} (hk : k ∈ {ks_list})\n"
                f"    (hA2 : 2 ≤ A) (hA_le : A ≤ {N}) (hAB : A ≤ B)\n"
                f"    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : False := by\n"
                f"  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk\n"
                f"  rcases hk with {' | '.join(['rfl'] * len(ks_list))}\n"
                + "\n".join([f"  · exact solve_k{k} hA2 hA_le hAB hEq" for k in ks_list])
            )
        mod_bodies.append("end SuranyiSieve")
        write_lean(f"Sieve{mod_name}.lean", "\n".join(mod_imports) + "\n\n" + "\n\n".join(mod_bodies) + "\n")

    return leaf_files, pass_files


if __name__ == "__main__":
    k24_files = gen_k24()
    leaf_files, pass_files = gen_mods()
    print(f"Generated {len(k24_files)} K2/K4 chunk files, {len(leaf_files)} Leaf files, {len(pass_files)} Pass files.")
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "build_chunks.txt"), "w") as f:
        for fn in k24_files + leaf_files + pass_files:
            f.write(os.path.join(LEAN_DIR, fn) + "\n")
