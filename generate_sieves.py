#!/usr/bin/env python3
import os

LEAN_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "src", "SuranyiProof")

# Greedy Euler primes > 45000 for k=2 (stages of 2 primes + final 1 -> fac*a < 2^47)
PS_K2 = [
    45007, 45119, 45013, 45083, 45061, 45053, 45077, 45121, 45181, 45127,
    45599, 45497, 45137,
]

# Greedy Euler primes > 15000 for k=4 (stages of 3 primes -> fac*a < 2^56)
PS_K4 = [
    15073, 15077, 15031, 15053, 15061, 15013, 15017, 15083, 15121, 15451,
    15259, 15091,
]

MOD_CONFIGS = {
    "Mod0": {
        "N": 6000,
        "thm": "suranyi_mod0_le_6000",
        "ks": {
            3: [6047, 6011, 6053, 6091, 6073, 6089, 6043, 6007, 6079, 6037, 6067, 6029, 6173, 6101, 6229, 6421, 6199],
            6: [6089, 6079, 6029, 6007, 6047, 6011, 6101, 6043],
            9: [6029, 6011, 6089, 6067, 6079, 6043, 6091, 6053, 6047, 6073, 6007, 6037, 6221, 6151, 6163, 6121],
            12: [6007, 6073, 6029, 6067, 6089, 6053, 6217, 6043],
            15: [6091, 6053, 6067, 6043, 6011, 6073, 6007, 6079, 6037, 6089, 6047, 6029, 6581, 6599, 6101],
        },
    },
    "Mod1": {
        "N": 10000,
        "thm": "suranyi_mod1_le_10000",
        "ks": {
            7: [10067, 10093, 10037, 10091, 10007, 10069, 10009, 10103, 10079, 10039, 10099, 10061, 10111, 10459, 10313, 10457],
            10: [10037, 10099, 10093, 10079, 10091, 10061, 10631, 10009],
            13: [10079, 10037, 10091, 10061, 10039, 10103, 10007, 10069, 10099, 10067, 10009, 10093, 10111, 10529, 10627, 10139],
        },
    },
    "Mod2": {
        "N": 11000,
        "thm": "suranyi_mod2_le_11000",
        "ks": {
            5: [11093, 11113, 11047, 11117, 11003, 11087, 11083, 11059, 11071, 11057, 11027, 11069, 11171, 11677, 11897, 11177],
            8: [11003, 11113, 11117, 11057, 11027, 11047, 11083, 11279],
            11: [11057, 11047, 11093, 11087, 11113, 11069, 11117, 11071, 11003, 11059, 11027, 11083, 11119, 11279, 11321, 11239],
            14: [11069, 11093, 11071, 11003, 11087, 11047, 11059, 11197],
        },
    },
}


def write_lean(name, content):
    path = os.path.join(LEAN_DIR, name)
    if os.path.exists(path):
        with open(path, "r") as f:
            if f.read() == content:
                return path
    with open(path, "w") as f:
        f.write(content)
    return path


# Build order for the memory-heavy `decide +kernel` certificate modules. Each one imports the
# previous module in this list, and the first imports the `OAI` modules that `Suranyi.lean`
# uses, so Lake builds the certificates one at a time, after `OAI` is done. These imports
# exist only to fix the build order (several certificates building in parallel exceed the
# memory of a 32 GB build machine); no declaration from them is used.
CERTIFICATE_CHAIN = (
    [f"SieveK2_C{j}" for j in range(9)]
    + ["SieveK4"]
    + [f"SieveTrees_{k}" for k in (3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)]
)
OAI_BUILD_ORDER_IMPORTS = [
    "OAI.NumberTheory.Beal.SpectralBound.Inequality",
    "OAI.NumberTheory.Beal.Cyclic.DegreeSix",
    "OAI.NumberTheory.Beal.Cyclic.DegreeSixBound",
    "OAI.NumberTheory.Beal.Cyclic.Local",
    "OAI.NumberTheory.Beal.Cyclic.Score",
    "OAI.NumberTheory.Beal.Cyclic.Bridge",
    "OAI.NumberTheory.Beal.Cyclic.LocalEstimate",
    "OAI.NumberTheory.Beal.Cyclic.PrimeSum",
    "OAI.NumberTheory.Beal.Jets.Peel",
    "OAI.NumberTheory.Beal.Numerics",
]


def build_order_imports(name):
    """Non-public imports placing module `name` in the certificate build chain."""
    i = CERTIFICATE_CHAIN.index(name)
    targets = OAI_BUILD_ORDER_IMPORTS if i == 0 else [f"SuranyiProof.{CERTIFICATE_CHAIN[i - 1]}"]
    return "\n".join(f"import {t}" for t in targets)


def chunk_list(xs, size):
    return [xs[i : i + size] for i in range(0, len(xs), size)]


def prod_int(xs):
    m = 1
    for x in xs:
        m *= x
    return m


def sim_euler(N, c, primes):
    surv = list(range(2, N + 1))
    for grp in chunk_list(primes, 2 if N > 20000 else 3):
        M = prod_int(grp)
        fac = 1
        t_idx = 0
        nxt = []
        for a in range(2, N + 1):
            fac = (fac * a) % M
            if t_idx < len(surv) and surv[t_idx] == a:
                ok = True
                for p in grp:
                    if pow((c * (fac % p) + 1) % p, (p - 1) // 2, p) == p - 1:
                        ok = False
                        break
                if ok:
                    nxt.append(a)
                t_idx += 1
        surv = nxt
    return surv


def gen_k2_k4():
    # k = 2 is generated separately (chunked windows) by `gen_k2_chunked`.
    configs = [
        (4, 1, 15000, PS_K4, 3, [4, 5, 7], "K4", "suranyi_k4_le_15000"),
    ]
    for k, c, N, primes, stage_sz, expected, label, thm_name in configs:
        surv = sim_euler(N, c, primes)
        assert surv == expected, f"k={k}: got {surv}, expected {expected}"
        groups = chunk_list(primes, stage_sz)
        stages = [(prod_int(g), g) for g in groups]
        stages_lean = "[\n    " + ",\n    ".join(f"({M}, {g})" for M, g in stages) + "\n  ]"

        stage_proofs = []
        for M, g in stages:
            or_p = " | ".join(["rfl"] * len(g))
            stage_proofs.append(
                f"  · refine ⟨by decide, fun p hp => ?_⟩\n"
                f"    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n"
                f"    rcases hp with {or_p} <;> refine ⟨by decide, by norm_num, by omega, by decide⟩"
            )
        or_st = " | ".join(["rfl"] * len(stages))

        if k == 2:
            tail = """  have hsq : 4 * A.factorial + 1 = (2 * B + 3) * (2 * B + 3) := by rw [hEq]; ring
  have hm := stagedEuler_mem 4 stages_k2 44999 A (2 * B + 3) hA2 (by omega) hsq (by decide) stages_k2_ok
  rw [k2_sieve_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hlt : A.factorial < (A + 1) * (A + 2) := by rcases hm with rfl | rfl <;> decide
  have hge : (A + 1) * (A + 2) ≤ A.factorial := by rw [hEq]; exact Nat.mul_le_mul (by omega) (by omega)
  omega"""
            sig = f"lemma {thm_name} {{A B : ℕ}} (hA2 : 2 ≤ A) (hA_le : A ≤ {N}) (hAB : A ≤ B)\n    (hEq : A.factorial = (B + 1) * (B + 2)) : False := by"
        else:
            tail = """  have hsq : 1 * A.factorial + 1 = (B ^ 2 + 5 * B + 5) * (B ^ 2 + 5 * B + 5) := by rw [hEq]; ring
  have hm := stagedEuler_mem 1 stages_k4 14999 A (B ^ 2 + 5 * B + 5) hA2 (by omega) hsq (by decide) stages_k4_ok
  rw [k4_sieve_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hlt : A.factorial < (A + 1) * (A + 2) * (A + 3) * (A + 4) := by rcases hm with rfl | rfl | rfl <;> decide
  have hge : (A + 1) * (A + 2) * (A + 3) * (A + 4) ≤ A.factorial := by
    rw [hEq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  omega"""
            sig = f"lemma {thm_name} {{A B : ℕ}} (hA2 : 2 ≤ A) (hA_le : A ≤ {N}) (hAB : A ≤ B)\n    (hEq : A.factorial = (B + 1) * (B + 2) * (B + 3) * (B + 4)) : False := by"

        lbl = label.lower()
        content = f"""module

public import SuranyiProof.SieveCore
{build_order_imports(f"Sieve{label}")}

@[expose] public section

namespace SuranyiSieve

def stages_{lbl} : List (ℕ × List ℕ) :=
  {stages_lean}

theorem {lbl}_sieve_ok : stagedEuler {c} stages_{lbl} {N - 1} = {expected} := by decide +kernel

private lemma stages_{lbl}_ok : ∀ st ∈ stages_{lbl},
    1 < st.1 ∧ ∀ p ∈ st.2, p ∣ st.1 ∧ Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := by
  intro st hst
  simp only [stages_{lbl}, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with {or_st}
{chr(10).join(stage_proofs)}

{sig}
{tail}

end SuranyiSieve
"""
        write_lean(f"Sieve{label}.lean", content)


K2_N = 45000          # cover 2 ≤ A ≤ K2_N
K2_WINDOW = 5000      # A-values per `decide +kernel` window
K2_C = 4              # 4 * A! + 1 = (2B + 3)^2
K2_STAGE_SZ = 2


def euler_ok(c, fac, grp):
    for p in grp:
        if pow((c * (fac % p) + 1) % p, (p - 1) // 2, p) == p - 1:
            return False
    return True


def sim_staged_window(c, a, steps, stages):
    """Mirror of `stagedEulerAt c a steps stages` (stages = [(M, ps, (a-1)! % M)])."""
    surv = None
    for M, grp, fac0 in stages:
        fac = fac0
        nxt = []
        cand = set(surv) if surv is not None else None
        for x in range(a, a + steps):
            fac = (fac * x) % M
            if (cand is None or x in cand) and euler_ok(c, fac, grp):
                nxt.append(x)
        surv = nxt
    return surv


def fac_mod(n, M):
    f = 1 % M
    for i in range(2, n + 1):
        f = (f * i) % M
    return f


def gen_k2_chunked():
    groups = chunk_list(PS_K2, K2_STAGE_SZ)
    mods = [(prod_int(g), g) for g in groups]
    windows = []
    a = 2
    while a <= K2_N:
        steps = min(K2_WINDOW, K2_N + 1 - a)
        windows.append((a, steps))
        a += steps
    assert windows[-1][0] + windows[-1][1] == K2_N + 1

    all_surv = []
    win_data = []
    for j, (a, steps) in enumerate(windows):
        stages = [(M, g, fac_mod(a - 1, M)) for M, g in mods]
        surv = sim_staged_window(K2_C, a, steps, stages)
        all_surv += surv
        win_data.append((a, steps, stages, surv))
    assert all_surv == [2, 3], f"k=2 chunked survivors {all_surv}"
    assert all_surv == sim_euler(K2_N, K2_C, PS_K2)

    def stages_lean(stages):
        return "[\n    " + ",\n    ".join(f"({M}, {g}, {f})" for M, g, f in stages) + "\n  ]"

    for j, (a, steps, stages, surv) in enumerate(win_data):
        content = f"""module

public import SuranyiProof.SieveStaged
{build_order_imports(f"SieveK2_C{j}")}

@[expose] public section

namespace SuranyiSieve

/-- `k = 2` sieve window `{a} ≤ A < {a + steps}`: `(M, primes, ({a} - 1)! % M)` per stage. -/
def k2_stages_{j} : List (ℕ × List ℕ × ℕ) :=
  {stages_lean(stages)}

theorem k2_sieve_{j} : stagedEulerAt {K2_C} {a} {steps} k2_stages_{j} = {surv} := by decide +kernel

end SuranyiSieve
"""
        write_lean(f"SieveK2_C{j}.lean", content)

    n_win = len(win_data)
    imports = "\n".join(f"public import SuranyiProof.SieveK2_C{j}" for j in range(n_win))

    # StagesOK for window 0 directly; later windows by advancing the factorial residues.
    or_st = " | ".join(["rfl"] * len(mods))
    stage_proofs = []
    for M, g in mods:
        or_p = " | ".join(["rfl"] * len(g))
        stage_proofs.append(
            f"  · refine ⟨by decide, fun p hp => ?_, by decide⟩\n"
            f"    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n"
            f"    rcases hp with {or_p} <;> refine ⟨by decide, by norm_num, by omega, by decide⟩"
        )
    ok_lemmas = [
        f"""private lemma k2_ok_0 : StagesOK 2 k2_stages_0 := by
  intro st hst
  simp only [k2_stages_0, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with {or_st}
{chr(10).join(stage_proofs)}"""
    ]
    for j in range(n_win - 1):
        a, steps = win_data[j][0], win_data[j][1]
        a_next = win_data[j + 1][0]
        ok_lemmas.append(
            f"""theorem k2_adv_{j} : advanceFacs {steps} {a} k2_stages_{j} = k2_stages_{j + 1} := by decide +kernel

private lemma k2_ok_{j + 1} : StagesOK {a_next} k2_stages_{j + 1} := by
  rw [← k2_adv_{j}]; exact StagesOK.advance (by norm_num) k2_ok_{j}"""
        )

    cases = []
    for j, (a, steps, stages, surv) in enumerate(win_data):
        body = [
            f"have h := stagedEulerAt_mem {K2_C} {a} {steps} k2_stages_{j} A (2 * B + 3) "
            f"(by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_{j}]) k2_ok_{j}",
            f"rw [k2_sieve_{j}] at h",
            "exact h" if surv else "simp at h",
        ]
        if j < n_win - 1:
            cases.append(f"    by_cases h{j} : A < {a + steps}")
            cases.append("    · " + body[0])
            cases += ["      " + l for l in body[1:]]
        else:
            # The last window needs no case split.
            cases += ["    " + l for l in body]
    dispatch = "\n".join(cases)

    content = f"""module

public import SuranyiProof.SieveStaged
{imports}

@[expose] public section

namespace SuranyiSieve

{chr(10).join(chr(10) + l if i else l for i, l in enumerate(ok_lemmas))}

lemma suranyi_k2_le_45000 {{A B : ℕ}} (hA2 : 2 ≤ A) (hA_le : A ≤ {K2_N}) (hAB : A ≤ B)
    (hEq : A.factorial = (B + 1) * (B + 2)) : False := by
  have hsq : 4 * A.factorial + 1 = (2 * B + 3) * (2 * B + 3) := by rw [hEq]; ring
  have hm : A ∈ [2, 3] := by
{dispatch}
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hlt : A.factorial < (A + 1) * (A + 2) := by rcases hm with rfl | rfl <;> decide
  have hge : (A + 1) * (A + 2) ≤ A.factorial := by rw [hEq]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

end SuranyiSieve
"""
    write_lean("SieveK2.lean", content)


def compute_prod_imgs(k, p):
    imgs = bytearray(p)
    imgs[0] = 1
    prod = 1
    for i in range(1, k + 1):
        prod = (prod * i) % p
    imgs[prod] = 1
    for b in range(1, p - k):
        prod = (prod * (b + k) * pow(b, p - 2, p)) % p
        imgs[prod] = 1
    return imgs


def format_word32_tree(imgs):
    words = [0] * 512
    for r, flag in enumerate(imgs):
        if flag:
            words[r // 32] |= 1 << (r % 32)

    def build(sl, d, indent):
        if all(w == 0 for w in sl):
            return ".empty"
        if d == 0:
            return f"(.leaf {sl[0]})"
        if d == 1:
            children = " ".join(f"(.leaf {w})" if w else ".empty" for w in sl)
            return f"(.node {children})"
        pad = " " * indent
        children = [build(sl[j::8], d - 1, indent + 2) for j in range(8)]
        return f"(.node\n{pad}  " + f"\n{pad}  ".join(children) + ")"

    return build(words, 3, 2)


def sim_tree_stages(N, k, primes):
    p_imgs = {p: compute_prod_imgs(k, p) for p in primes}
    surv = list(range(2, N + 1))
    for grp in chunk_list(primes, 3):
        M = prod_int(grp)
        fac = 1
        t_idx = 0
        nxt = []
        for a in range(2, N + 1):
            fac = (fac * a) % M
            if t_idx < len(surv) and surv[t_idx] == a:
                if all(p_imgs[p][fac % p] for p in grp):
                    nxt.append(a)
                t_idx += 1
        surv = nxt
    return surv


def gen_mods():
    for mod_name, cfg in MOD_CONFIGS.items():
        N = cfg["N"]
        thm_name = cfg["thm"]
        ks_list = list(cfg["ks"].keys())
        mod_imports = ["module", "", "public import SuranyiProof.SieveCore"]
        mod_bodies = ["@[expose] public section", "", "namespace SuranyiSieve", ""]

        for k, primes in cfg["ks"].items():
            is_even = k % 2 == 0
            cov_fn = "allCoverEven" if is_even else "allCoverOdd"
            cov_lemma = "allCover_of_even" if is_even else "allCover_of_odd"
            expected = [3, 4, 5, 6] if k == 3 else [k, k + 1]
            surv = sim_tree_stages(N, k, primes)
            assert surv == expected, f"k={k}: got {surv}, expected {expected}"

            tree_lines = [
                "module",
                "",
                "public import SuranyiProof.SieveDefs",
                build_order_imports(f"SieveTrees_{k}"),
                "",
                "@[expose] public section",
                "",
                "namespace SuranyiSieve",
                "",
            ]
            prime_to_name = {}
            for idx, p in enumerate(primes):
                tname = f"tree_{k}_{idx:02d}"
                prime_to_name[p] = tname
                imgs = compute_prod_imgs(k, p)
                tree_expr = format_word32_tree(imgs)
                half_n = (p - k) // 2 + 1
                tree_lines.extend([
                    f"def {tname} : Word32Tree :=",
                    f"  {tree_expr}",
                    "",
                    f"theorem {tname}_zero : {tname}.getBit 0 = true := by decide +kernel",
                    f"theorem {tname}_cov : {cov_fn} {tname} {k} {p} {half_n} 0 = true := by decide +kernel",
                    "",
                ])

            groups = chunk_list(primes, 3)
            stages = [(prod_int(g), [(p, prime_to_name[p]) for p in g]) for g in groups]
            stages_lean = "[\n    " + ",\n    ".join(
                f"({M}, [" + ", ".join(f"({p}, {tn})" for p, tn in pts) + "])"
                for M, pts in stages
            ) + "\n  ]"
            tree_lines.extend([
                f"def stages_{k} : List (Nat × List (Nat × Word32Tree)) :=",
                f"  {stages_lean}",
                "",
                f"theorem pass_{k}_ok : stagedTreeSieve stages_{k} {N - 1} = {expected} := by decide +kernel",
                "",
                "end SuranyiSieve",
                "",
            ])
            write_lean(f"SieveTrees_{k}.lean", "\n".join(tree_lines))
            mod_imports.append(f"public import SuranyiProof.SieveTrees_{k}")

            # Proof in Mod wrapper
            stage_proofs = []
            for M, pts in stages:
                or_p = " | ".join(["rfl"] * len(pts))
                cov_cases = "\n".join(
                    f"    · exact ⟨by decide, by decide, {cov_lemma} {tn} {k} {p} (by decide) (by decide) {tn}_zero {tn}_cov⟩"
                    for p, tn in pts
                )
                stage_proofs.append(
                    f"  · refine ⟨by decide, fun x hx => ?_⟩\n"
                    f"    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx\n"
                    f"    rcases hx with {or_p}\n"
                    f"{cov_cases}"
                )
            or_st = " | ".join(["rfl"] * len(stages))
            mod_bodies.append(
                f"private lemma stages_{k}_ok : ∀ st ∈ stages_{k},\n"
                f"    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 {k} x.1 x.1 0 = true := by\n"
                f"  intro st hst\n"
                f"  simp only [stages_{k}, List.mem_cons, List.not_mem_nil, or_false] at hst\n"
                f"  rcases hst with {or_st}\n"
                + "\n".join(stage_proofs)
            )

            if k == 3:
                k_head = f"private lemma solve_k3 {{A B : ℕ}} (hA2 : 2 ≤ A) (hA_le : A ≤ {N}) (hAB : A ≤ B)\n    (hEq : A.factorial = ∏ i ∈ Finset.range 3, (B + 1 + i)) : A = 6 ∧ B = 7 := by"
                k_tail = """  have hprod_eq : A.factorial = (B + 1) * (B + 2) * (B + 3) := by simpa [Finset.prod_range_succ, mul_assoc] using hEq
  rcases hmem with rfl | rfl | rfl | rfl
  · have hlt : (3 : ℕ).factorial < (3 + 1) * (3 + 2) * (3 + 3) := by decide
    have hge : (3 + 1) * (3 + 2) * (3 + 3) ≤ (3 : ℕ).factorial := by rw [hprod_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  · have hlt : (4 : ℕ).factorial < (4 + 1) * (4 + 2) * (4 + 3) := by decide
    have hge : (4 + 1) * (4 + 2) * (4 + 3) ≤ (4 : ℕ).factorial := by rw [hprod_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  · have hlt : (5 : ℕ).factorial < (5 + 1) * (5 + 2) * (5 + 3) := by decide
    have hge : (5 + 1) * (5 + 2) * (5 + 3) ≤ (5 : ℕ).factorial := by rw [hprod_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  · refine ⟨rfl, ?_⟩
    have h720 : (B + 1) * (B + 2) * (B + 3) = 720 := hprod_eq.symm.trans (by decide)
    by_contra hB7
    rcases lt_or_gt_of_ne hB7 with hlt | hgt
    · have : (B + 1) * (B + 2) * (B + 3) ≤ 7 * 8 * 9 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      omega
    · have : 9 * 10 * 11 ≤ (B + 1) * (B + 2) * (B + 3) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      omega"""
            else:
                k_head = f"private lemma solve_k{k} {{A B : ℕ}} (hA2 : 2 ≤ A) (hA_le : A ≤ {N}) (hAB : A ≤ B)\n    (hEq : A.factorial = ∏ i ∈ Finset.range {k}, (B + 1 + i)) : False := by"
                k_tail = f"""  have hlt : A.factorial < ∏ i ∈ Finset.range {k}, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range {k}, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega"""

            mod_bodies.append(
                f"{k_head}\n"
                f"  have hmem := stagedTreeSieve_mem {k} stages_{k} {N - 1} A B hA2 (by omega) hEq (by decide) stages_{k}_ok\n"
                f"  rw [pass_{k}_ok] at hmem\n"
                f"  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem\n"
                f"{k_tail}"
            )

        if mod_name == "Mod0":
            mod_bodies.append(
                f"lemma {thm_name} {{A B k : ℕ}} (hk : k ∈ {ks_list})\n"
                f"    (hA2 : 2 ≤ A) (hA_le : A ≤ {N}) (hAB : A ≤ B)\n"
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
            mod_bodies.append(
                f"lemma {thm_name} {{A B k : ℕ}} (hk : k ∈ {ks_list})\n"
                f"    (hA2 : 2 ≤ A) (hA_le : A ≤ {N}) (hAB : A ≤ B)\n"
                f"    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : False := by\n"
                f"  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk\n"
                f"  rcases hk with {' | '.join(['rfl'] * len(ks_list))}\n"
                + "\n".join(f"  · exact solve_k{k} hA2 hA_le hAB hEq" for k in ks_list)
            )

        mod_bodies.append("end SuranyiSieve")
        write_lean(f"Sieve{mod_name}.lean", "\n".join(mod_imports) + "\n\n" + "\n\n".join(mod_bodies) + "\n")


if __name__ == "__main__":
    gen_k2_chunked()
    gen_k2_k4()
    gen_mods()
    print("Generated K2, K4, 12 SieveTrees_k, and Mod0/Mod1/Mod2 files.")
