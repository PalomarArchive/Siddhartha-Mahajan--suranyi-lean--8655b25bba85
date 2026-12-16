module

public import SuranyiProof.SieveDefs
import SuranyiProof.SieveTrees_9

@[expose] public section

namespace SuranyiSieve

def tree_10_00 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 2770523113) (.leaf 302620876) (.leaf 871256545) (.leaf 3867267104) (.leaf 335930528) .empty .empty .empty)
      (.node (.leaf 3591921625) (.leaf 14747248) (.leaf 621043776) (.leaf 3678527779) (.leaf 42756108) .empty .empty .empty)
      (.node (.leaf 381100160) (.leaf 1915046702) (.leaf 1775386636) (.leaf 1103500136) (.leaf 364487233) .empty .empty .empty)
      (.node (.leaf 3771368567) (.leaf 1610759213) (.leaf 1365914132) (.leaf 1756651700) (.leaf 1983238) .empty .empty .empty)
      (.node (.leaf 90517768) (.leaf 2551777314) (.leaf 673739190) (.leaf 744833140) (.leaf 784336924) .empty .empty .empty)
      (.node (.leaf 2212497417) (.leaf 1124552008) (.leaf 1427808856) (.leaf 128914456) (.leaf 2148735546) .empty .empty .empty)
      (.node (.leaf 2059562593) (.leaf 367791735) (.leaf 843135745) (.leaf 958407957) (.leaf 1132073992) .empty .empty .empty)
      (.node (.leaf 686006737) (.leaf 1240882321) (.leaf 1364140) (.leaf 3196093164) (.leaf 145176065) .empty .empty .empty))
    (.node
      (.node (.leaf 1770037256) (.leaf 3423706522) (.leaf 111486825) (.leaf 1870300819) (.leaf 1543675808) .empty .empty .empty)
      (.node (.leaf 3312190668) (.leaf 2575747776) (.leaf 886375073) (.leaf 2167865739) (.leaf 1210095127) .empty .empty .empty)
      (.node (.leaf 574685712) (.leaf 355478034) (.leaf 2851853723) (.leaf 2033247408) (.leaf 1454489932) .empty .empty .empty)
      (.node (.leaf 2843048184) (.leaf 1009050721) (.leaf 1887627154) (.leaf 1955906078) (.leaf 536889072) .empty .empty .empty)
      (.node (.leaf 3473428880) (.leaf 1624292737) (.leaf 1132876697) (.leaf 1107902736) (.leaf 2288615985) .empty .empty .empty)
      (.node (.leaf 1112864328) (.leaf 3932990128) (.leaf 2961609046) (.leaf 2415956262) (.leaf 1416210585) .empty .empty .empty)
      (.node (.leaf 3833635626) (.leaf 110089278) (.leaf 2175387937) (.leaf 3859054049) (.leaf 546071241) .empty .empty .empty)
      (.node (.leaf 3389033479) (.leaf 1483279443) (.leaf 34183978) (.leaf 3398701139) (.leaf 2013308) .empty .empty .empty))
    (.node
      (.node (.leaf 1061691628) (.leaf 1088326214) (.leaf 1084318018) (.leaf 649109943) (.leaf 128136050) .empty .empty .empty)
      (.node (.leaf 3064269188) (.leaf 2607808616) (.leaf 54995735) (.leaf 1075794309) (.leaf 2194958520) .empty .empty .empty)
      (.node (.leaf 2366465222) (.leaf 2175028489) (.leaf 120373481) (.leaf 2970429064) (.leaf 2978300963) .empty .empty .empty)
      (.node (.leaf 2807038619) (.leaf 1485660790) (.leaf 153198552) (.leaf 3173066248) (.leaf 1182933041) .empty .empty .empty)
      (.node (.leaf 691020999) (.leaf 2357766434) (.leaf 2500706624) (.leaf 270537252) (.leaf 2787509296) .empty .empty .empty)
      (.node (.leaf 1376433216) (.leaf 79343) (.leaf 632460602) (.leaf 3616156324) (.leaf 404236806) .empty .empty .empty)
      (.node (.leaf 1598051092) (.leaf 4170039991) (.leaf 3272260721) (.leaf 696321024) (.leaf 2757283064) .empty .empty .empty)
      (.node (.leaf 356682882) (.leaf 2728584373) (.leaf 161473270) (.leaf 579912728) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3290509326) (.leaf 879792690) (.leaf 2692972888) (.leaf 3227170376) (.leaf 3639264023) .empty .empty .empty)
      (.node (.leaf 2481084184) (.leaf 1208099052) (.leaf 690051105) (.leaf 3190311387) (.leaf 890409025) .empty .empty .empty)
      (.node (.leaf 482755636) (.leaf 1795169493) (.leaf 1485048888) (.leaf 2842712066) (.leaf 2839938370) .empty .empty .empty)
      (.node (.leaf 66707824) (.leaf 2595267658) (.leaf 1491551288) (.leaf 580996170) (.leaf 1251136415) .empty .empty .empty)
      (.node (.leaf 2362315125) (.leaf 3351064856) (.leaf 2290361013) (.leaf 2970586440) (.leaf 1891640340) .empty .empty .empty)
      (.node (.leaf 2427019521) (.leaf 3091345509) (.leaf 1652601533) (.leaf 1487626764) (.leaf 1480214609) .empty .empty .empty)
      (.node (.leaf 1545684547) (.leaf 286681667) (.leaf 3618084572) (.leaf 2282463650) (.leaf 2292584755) .empty .empty .empty)
      (.node (.leaf 1082146893) (.leaf 1335262210) (.leaf 1668750495) (.leaf 134497544) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2703152065) (.leaf 4028807182) (.leaf 726473050) (.leaf 3611927507) (.leaf 3172799656) .empty .empty .empty)
      (.node (.leaf 3025742660) (.leaf 288605236) (.leaf 304367364) (.leaf 212403112) (.leaf 2965248084) .empty .empty .empty)
      (.node (.leaf 1555537945) (.leaf 2571719112) (.leaf 41084732) (.leaf 966541393) (.leaf 1085868802) .empty .empty .empty)
      (.node (.leaf 929079428) (.leaf 311302154) (.leaf 571474578) (.leaf 3775155252) (.leaf 1309746498) .empty .empty .empty)
      (.node (.leaf 2865320464) (.leaf 2252606352) (.leaf 2852247560) (.leaf 2200010923) (.leaf 4263806633) .empty .empty .empty)
      (.node (.leaf 250516248) (.leaf 125963538) (.leaf 310527771) (.leaf 1298274317) (.leaf 942689383) .empty .empty .empty)
      (.node (.leaf 3061907756) (.leaf 1843436225) (.leaf 713131712) (.leaf 2462565058) (.leaf 1084769352) .empty .empty .empty)
      (.node (.leaf 3493855497) (.leaf 2260237804) (.leaf 3389966940) (.leaf 1848316210) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 643623084) (.leaf 1040799428) (.leaf 4230952199) (.leaf 787518250) (.leaf 134525996) .empty .empty .empty)
      (.node (.leaf 2831630502) (.leaf 2299536882) (.leaf 463644889) (.leaf 1287007209) (.leaf 288657448) .empty .empty .empty)
      (.node (.leaf 4096510451) (.leaf 234914832) (.leaf 3403712998) (.leaf 50799910) (.leaf 3815334309) .empty .empty .empty)
      (.node (.leaf 1076593939) (.leaf 2382679340) (.leaf 1288256085) (.leaf 1401600004) (.leaf 3265235689) .empty .empty .empty)
      (.node (.leaf 2858978231) (.leaf 81085448) (.leaf 946374646) (.leaf 2097420098) (.leaf 122703417) .empty .empty .empty)
      (.node (.leaf 4001869376) (.leaf 328369290) (.leaf 1160213668) (.leaf 707133639) (.leaf 1628903685) .empty .empty .empty)
      (.node (.leaf 1668354785) (.leaf 3553109128) (.leaf 804536352) (.leaf 1461807482) (.leaf 3763901061) .empty .empty .empty)
      (.node (.leaf 2719582213) (.leaf 1185555526) (.leaf 2732132169) (.leaf 273004766) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3456536337) (.leaf 139433984) (.leaf 3196094466) (.leaf 1215127561) (.leaf 1396847148) .empty .empty .empty)
      (.node (.leaf 141635584) (.leaf 3582699069) (.leaf 65633505) (.leaf 1124930067) (.leaf 3243451512) .empty .empty .empty)
      (.node (.leaf 1851793679) (.leaf 2134532320) (.leaf 3529685444) (.leaf 1629401184) (.leaf 3162790088) .empty .empty .empty)
      (.node (.leaf 1227325576) (.leaf 3811074656) (.leaf 604995750) (.leaf 2713978419) (.leaf 402741833) .empty .empty .empty)
      (.node (.leaf 1797482029) (.leaf 309609608) (.leaf 1468416051) (.leaf 505418120) (.leaf 18885315) .empty .empty .empty)
      (.node (.leaf 170210704) (.leaf 1435109667) (.leaf 2421989394) (.leaf 4018345264) (.leaf 1594098449) .empty .empty .empty)
      (.node (.leaf 2525110298) (.leaf 3763174433) (.leaf 2559654162) (.leaf 153362128) (.leaf 590007312) .empty .empty .empty)
      (.node (.leaf 833667597) (.leaf 1252623051) (.leaf 2256965782) (.leaf 182000159) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 453019168) (.leaf 138840218) (.leaf 1346691089) (.leaf 721621376) (.leaf 1387826330) .empty .empty .empty)
      (.node (.leaf 2686459978) (.leaf 2459207696) (.leaf 704676433) (.leaf 2904858720) (.leaf 713106325) .empty .empty .empty)
      (.node (.leaf 206685088) (.leaf 1650712864) (.leaf 2617808775) (.leaf 146681489) (.leaf 67289892) .empty .empty .empty)
      (.node (.leaf 257829192) (.leaf 550004288) (.leaf 1197234401) (.leaf 371815432) (.leaf 3278418753) .empty .empty .empty)
      (.node (.leaf 1253183633) (.leaf 171825550) (.leaf 2183051314) (.leaf 2023114172) (.leaf 263226156) .empty .empty .empty)
      (.node (.leaf 505285793) (.leaf 44320962) (.leaf 1927720198) (.leaf 207185568) (.leaf 67468352) .empty .empty .empty)
      (.node (.leaf 347366024) (.leaf 273970722) (.leaf 4047536347) (.leaf 3496106637) (.leaf 2160102472) .empty .empty .empty)
      (.node (.leaf 164441824) (.leaf 190083347) (.leaf 1460145920) (.leaf 2504180132) .empty .empty .empty .empty)))

theorem tree_10_00_zero : tree_10_00.getBit 0 = true := by decide +kernel
theorem tree_10_00_cov : allCoverEven tree_10_00 10 10037 5014 0 = true := by decide +kernel

def tree_10_01 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 1860394771) (.leaf 1279286411) (.leaf 346174661) (.leaf 246696362) (.leaf 3763677574) .empty .empty .empty)
      (.node (.leaf 1969249651) (.leaf 2057836056) (.leaf 34522899) (.leaf 284592906) (.leaf 2187913954) .empty .empty .empty)
      (.node (.leaf 2005508289) (.leaf 3573945732) (.leaf 2416685417) (.leaf 76729509) (.leaf 4214779883) .empty .empty .empty)
      (.node (.leaf 3359911208) (.leaf 316993573) (.leaf 1482697208) (.leaf 436251879) (.leaf 1763039015) .empty .empty .empty)
      (.node (.leaf 3680507400) (.leaf 328352246) (.leaf 1416641220) (.leaf 816056493) (.leaf 44058986) .empty .empty .empty)
      (.node (.leaf 1883096065) (.leaf 3242197696) (.leaf 1946832922) (.leaf 725864928) (.leaf 2320434707) .empty .empty .empty)
      (.node (.leaf 1931258208) (.leaf 142848907) (.leaf 270290189) (.leaf 2772525206) (.leaf 1282770500) .empty .empty .empty)
      (.node (.leaf 291793027) (.leaf 1645757384) (.leaf 1561099664) (.leaf 93602036) (.leaf 1131042293) .empty .empty .empty))
    (.node
      (.node (.leaf 1204697113) (.leaf 3105508232) (.leaf 2148561302) (.leaf 3806661801) (.leaf 3433696324) .empty .empty .empty)
      (.node (.leaf 866673568) (.leaf 415294274) (.leaf 3542319449) (.leaf 445784454) (.leaf 3143722638) .empty .empty .empty)
      (.node (.leaf 2147517711) (.leaf 2491630900) (.leaf 93342626) (.leaf 1250149708) (.leaf 1112328467) .empty .empty .empty)
      (.node (.leaf 211941844) (.leaf 406850563) (.leaf 1316038731) (.leaf 402802658) (.leaf 2374083732) .empty .empty .empty)
      (.node (.leaf 54826097) (.leaf 3525446374) (.leaf 3389804337) (.leaf 3711748) (.leaf 3796111988) .empty .empty .empty)
      (.node (.leaf 2571371847) (.leaf 3900053043) (.leaf 1972310534) (.leaf 645947393) (.leaf 1095964599) .empty .empty .empty)
      (.node (.leaf 684657796) (.leaf 3820617955) (.leaf 3442704597) (.leaf 2909719768) (.leaf 1219248205) .empty .empty .empty)
      (.node (.leaf 2248430002) (.leaf 741822880) (.leaf 940851268) (.leaf 2836433515) (.leaf 1091078334) .empty .empty .empty))
    (.node
      (.node (.leaf 3159785986) (.leaf 671490104) (.leaf 1177171568) (.leaf 2370373056) (.leaf 2560624835) .empty .empty .empty)
      (.node (.leaf 1165455104) (.leaf 841335821) (.leaf 2020870848) (.leaf 3223866480) (.leaf 3532016582) .empty .empty .empty)
      (.node (.leaf 799743936) (.leaf 1464356100) (.leaf 559418928) (.leaf 151390834) (.leaf 1889806643) .empty .empty .empty)
      (.node (.leaf 170182828) (.leaf 768215623) (.leaf 36140768) (.leaf 1133009992) (.leaf 172498824) .empty .empty .empty)
      (.node (.leaf 3500165359) (.leaf 2289584202) (.leaf 552603747) (.leaf 2484601217) (.leaf 2421710181) .empty .empty .empty)
      (.node (.leaf 3330278979) (.leaf 2823241892) (.leaf 2357933265) (.leaf 284312843) (.leaf 3694308418) .empty .empty .empty)
      (.node (.leaf 3120895460) (.leaf 13308726) (.leaf 1353084445) (.leaf 1107628899) (.leaf 1162799026) .empty .empty .empty)
      (.node (.leaf 3031708553) (.leaf 3976177676) (.leaf 1126181770) (.leaf 114894099) (.leaf 121704784) .empty .empty .empty))
    (.node
      (.node (.leaf 2844863684) (.leaf 2159280148) (.leaf 1709185301) (.leaf 3262263809) (.leaf 269652029) .empty .empty .empty)
      (.node (.leaf 1120962909) (.leaf 3717205031) (.leaf 19120520) (.leaf 3584564258) (.leaf 323096659) .empty .empty .empty)
      (.node (.leaf 2707756254) (.leaf 2334261787) (.leaf 1378812490) (.leaf 148403708) (.leaf 3561567857) .empty .empty .empty)
      (.node (.leaf 2199314958) (.leaf 51149597) (.leaf 9604176) (.leaf 4226307729) (.leaf 704661591) .empty .empty .empty)
      (.node (.leaf 270482306) (.leaf 178538257) (.leaf 3238012035) (.leaf 159413258) (.leaf 2048896153) .empty .empty .empty)
      (.node (.leaf 2942074978) (.leaf 2083168405) (.leaf 2701294000) (.leaf 138158385) (.leaf 134547466) .empty .empty .empty)
      (.node (.leaf 418556501) (.leaf 307281618) (.leaf 2454202011) (.leaf 2286032544) (.leaf 3829989902) .empty .empty .empty)
      (.node (.leaf 825374828) (.leaf 3530906664) (.leaf 676269746) (.leaf 3741921977) (.leaf 268905) .empty .empty .empty))
    (.node
      (.node (.leaf 3466219585) (.leaf 3431759933) (.leaf 1082769482) (.leaf 3094791683) (.leaf 43263765) .empty .empty .empty)
      (.node (.leaf 2898920163) (.leaf 3299054995) (.leaf 293699608) (.leaf 2307072542) (.leaf 3375976000) .empty .empty .empty)
      (.node (.leaf 1083250077) (.leaf 1115175247) (.leaf 1194203153) (.leaf 584241208) (.leaf 1136699587) .empty .empty .empty)
      (.node (.leaf 3322070310) (.leaf 3287036320) (.leaf 2651455896) (.leaf 468125995) (.leaf 3401600580) .empty .empty .empty)
      (.node (.leaf 4177532562) (.leaf 2704021855) (.leaf 1895832609) (.leaf 891027648) (.leaf 4090005025) .empty .empty .empty)
      (.node (.leaf 207006374) (.leaf 2650915957) (.leaf 2516730304) (.leaf 209995914) (.leaf 1819214467) .empty .empty .empty)
      (.node (.leaf 102327338) (.leaf 139087120) (.leaf 79732896) (.leaf 304420608) (.leaf 1083023378) .empty .empty .empty)
      (.node (.leaf 1051086851) (.leaf 4220662295) (.leaf 4081791569) (.leaf 319168532) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 341056124) (.leaf 443813890) (.leaf 2857123945) (.leaf 271249544) (.leaf 688264476) .empty .empty .empty)
      (.node (.leaf 387466252) (.leaf 2966805283) (.leaf 393041414) (.leaf 1617299837) (.leaf 16261843) .empty .empty .empty)
      (.node (.leaf 1004994976) (.leaf 810180158) (.leaf 2998026562) (.leaf 1364072976) (.leaf 1443440901) .empty .empty .empty)
      (.node (.leaf 933391025) (.leaf 69814401) (.leaf 483689303) (.leaf 2198366208) (.leaf 464) .empty .empty .empty)
      (.node (.leaf 69454482) (.leaf 2286085582) (.leaf 89168908) (.leaf 1086987284) (.leaf 1687339304) .empty .empty .empty)
      (.node (.leaf 710018449) (.leaf 3964953226) (.leaf 50792465) (.leaf 3964142601) (.leaf 68752034) .empty .empty .empty)
      (.node (.leaf 3230149338) (.leaf 1591759746) (.leaf 342917667) (.leaf 314732608) (.leaf 374022410) .empty .empty .empty)
      (.node (.leaf 2659771220) (.leaf 1130874885) (.leaf 638635299) (.leaf 3628116230) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1327629319) (.leaf 2818259408) (.leaf 2166445248) (.leaf 17141360) (.leaf 2967475241) .empty .empty .empty)
      (.node (.leaf 3223067361) (.leaf 1772324469) (.leaf 2903733928) (.leaf 1258443590) (.leaf 180921473) .empty .empty .empty)
      (.node (.leaf 403965394) (.leaf 944049178) (.leaf 483700457) (.leaf 412695693) (.leaf 1317424952) .empty .empty .empty)
      (.node (.leaf 1880208405) (.leaf 3454483101) (.leaf 270501096) (.leaf 2262864722) (.leaf 3780043520) .empty .empty .empty)
      (.node (.leaf 2600718341) (.leaf 308331828) (.leaf 820134939) (.leaf 3391690113) (.leaf 354992230) .empty .empty .empty)
      (.node (.leaf 960572960) (.leaf 2878639688) (.leaf 324720924) (.leaf 50937351) (.leaf 141232954) .empty .empty .empty)
      (.node (.leaf 643056221) (.leaf 2399674982) (.leaf 3386389565) (.leaf 1617256460) (.leaf 237574849) .empty .empty .empty)
      (.node (.leaf 4002022197) (.leaf 681115920) (.leaf 2802008732) (.leaf 67249180) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 118043904) (.leaf 572063576) (.leaf 221800450) (.leaf 3639517727) (.leaf 1162485016) .empty .empty .empty)
      (.node (.leaf 1539635617) (.leaf 1081885776) (.leaf 2852722705) (.leaf 1163433557) (.leaf 1143599168) .empty .empty .empty)
      (.node (.leaf 4277373033) (.leaf 3313590561) (.leaf 1444319232) (.leaf 41429687) (.leaf 4281991744) .empty .empty .empty)
      (.node (.leaf 934933640) (.leaf 1813162804) (.leaf 208883861) (.leaf 2484768032) (.leaf 543236258) .empty .empty .empty)
      (.node (.leaf 3681570002) (.leaf 1504774256) (.leaf 1753449780) (.leaf 114502004) (.leaf 3363914100) .empty .empty .empty)
      (.node (.leaf 426921962) (.leaf 2245477916) (.leaf 1789124686) (.leaf 6308527) (.leaf 80644932) .empty .empty .empty)
      (.node (.leaf 2203464490) (.leaf 2383042036) (.leaf 143130644) (.leaf 3077447969) (.leaf 1195492156) .empty .empty .empty)
      (.node (.leaf 4231596334) (.leaf 76356389) (.leaf 123885686) (.leaf 646992354) .empty .empty .empty .empty)))

theorem tree_10_01_zero : tree_10_01.getBit 0 = true := by decide +kernel
theorem tree_10_01_cov : allCoverEven tree_10_01 10 10099 5045 0 = true := by decide +kernel

def tree_10_02 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 813866633) (.leaf 407450026) (.leaf 4031169281) (.leaf 17712961) (.leaf 208188217) .empty .empty .empty)
      (.node (.leaf 22041395) (.leaf 547094978) (.leaf 1231038348) (.leaf 423069104) (.leaf 1802491808) .empty .empty .empty)
      (.node (.leaf 268579071) (.leaf 2925009476) (.leaf 1074008192) (.leaf 1350227569) (.leaf 1477096576) .empty .empty .empty)
      (.node (.leaf 182977034) (.leaf 245368419) (.leaf 45625621) (.leaf 2912220109) (.leaf 3604844358) .empty .empty .empty)
      (.node (.leaf 16876034) (.leaf 457419129) (.leaf 1074356960) (.leaf 865497794) (.leaf 3224260930) .empty .empty .empty)
      (.node (.leaf 272983047) (.leaf 1755382920) (.leaf 1282248474) (.leaf 1984431652) (.leaf 1175640710) .empty .empty .empty)
      (.node (.leaf 634071217) (.leaf 723250792) (.leaf 2418857990) (.leaf 2723169506) (.leaf 1692796726) .empty .empty .empty)
      (.node (.leaf 1536429301) (.leaf 64161974) (.leaf 1140982764) (.leaf 2905769819) (.leaf 1636205320) .empty .empty .empty))
    (.node
      (.node (.leaf 553726147) (.leaf 22807364) (.leaf 1300258827) (.leaf 4039265446) (.leaf 2433439104) .empty .empty .empty)
      (.node (.leaf 3428139285) (.leaf 4298347) (.leaf 473482875) (.leaf 474656336) (.leaf 1756421945) .empty .empty .empty)
      (.node (.leaf 1106428688) (.leaf 2118123648) (.leaf 780169232) (.leaf 907283972) (.leaf 3495205304) .empty .empty .empty)
      (.node (.leaf 3507045423) (.leaf 2257477827) (.leaf 2601060394) (.leaf 3683266314) (.leaf 2306155) .empty .empty .empty)
      (.node (.leaf 3807727398) (.leaf 2174762037) (.leaf 1695403787) (.leaf 883242291) (.leaf 1130306506) .empty .empty .empty)
      (.node (.leaf 1435867224) (.leaf 1711284706) (.leaf 811401661) (.leaf 1648505954) (.leaf 3493068958) .empty .empty .empty)
      (.node (.leaf 1415249628) (.leaf 3054108820) (.leaf 1292004869) (.leaf 740564133) (.leaf 538018737) .empty .empty .empty)
      (.node (.leaf 457382992) (.leaf 3285844513) (.leaf 4027713008) (.leaf 381867100) (.leaf 986784482) .empty .empty .empty))
    (.node
      (.node (.leaf 606537919) (.leaf 1191650316) (.leaf 1519127314) (.leaf 2448187416) (.leaf 944880657) .empty .empty .empty)
      (.node (.leaf 1957849509) (.leaf 2569352628) (.leaf 58728294) (.leaf 1919426953) (.leaf 12658022) .empty .empty .empty)
      (.node (.leaf 2887803948) (.leaf 2096943815) (.leaf 3365028501) (.leaf 1884424790) (.leaf 2469302409) .empty .empty .empty)
      (.node (.leaf 2199397286) (.leaf 1342376609) (.leaf 3818182968) (.leaf 3732706024) (.leaf 1246336484) .empty .empty .empty)
      (.node (.leaf 1914969093) (.leaf 2898866451) (.leaf 1143573632) (.leaf 2187134240) (.leaf 2745697001) .empty .empty .empty)
      (.node (.leaf 3825165334) (.leaf 2938670073) (.leaf 310481252) (.leaf 3713026922) (.leaf 2518475352) .empty .empty .empty)
      (.node (.leaf 1409677137) (.leaf 1015095505) (.leaf 10098417) (.leaf 11738961) (.leaf 3765436683) .empty .empty .empty)
      (.node (.leaf 3671992596) (.leaf 1661715270) (.leaf 566266549) (.leaf 172648584) (.leaf 1619650227) .empty .empty .empty))
    (.node
      (.node (.leaf 434654112) (.leaf 587880201) (.leaf 555746311) (.leaf 2480180234) (.leaf 1689142584) .empty .empty .empty)
      (.node (.leaf 837690404) (.leaf 4144024482) (.leaf 731529402) (.leaf 813713449) (.leaf 271993686) .empty .empty .empty)
      (.node (.leaf 711131186) (.leaf 52511641) (.leaf 1100135048) (.leaf 773067874) (.leaf 101600608) .empty .empty .empty)
      (.node (.leaf 868299384) (.leaf 1700348998) (.leaf 647579700) (.leaf 141434432) (.leaf 1959068559) .empty .empty .empty)
      (.node (.leaf 110340638) (.leaf 2849590222) (.leaf 787784167) (.leaf 1909986049) (.leaf 2689765992) .empty .empty .empty)
      (.node (.leaf 2174984310) (.leaf 405346408) (.leaf 808490641) (.leaf 1078264332) (.leaf 3266442252) .empty .empty .empty)
      (.node (.leaf 21921898) (.leaf 425322928) (.leaf 1996538624) (.leaf 1757709752) (.leaf 550555708) .empty .empty .empty)
      (.node (.leaf 458752520) (.leaf 3532167330) (.leaf 3254520900) (.leaf 3919721869) (.leaf 2078) .empty .empty .empty))
    (.node
      (.node (.leaf 3013024353) (.leaf 1107428993) (.leaf 184582864) (.leaf 686873167) (.leaf 1245058999) .empty .empty .empty)
      (.node (.leaf 1196540800) (.leaf 2701287461) (.leaf 2014327279) (.leaf 15959010) (.leaf 1349586474) .empty .empty .empty)
      (.node (.leaf 1611907126) (.leaf 3031138990) (.leaf 3000023168) (.leaf 3260319788) (.leaf 735728866) .empty .empty .empty)
      (.node (.leaf 402756656) (.leaf 161579268) (.leaf 1895700000) (.leaf 742491516) (.leaf 611557476) .empty .empty .empty)
      (.node (.leaf 1946833488) (.leaf 398208137) (.leaf 1858396509) (.leaf 874653979) (.leaf 1191053345) .empty .empty .empty)
      (.node (.leaf 46304579) (.leaf 2433093159) (.leaf 1413608557) (.leaf 4097452870) (.leaf 3237188496) .empty .empty .empty)
      (.node (.leaf 738473476) (.leaf 113939467) (.leaf 695008202) (.leaf 8407570) (.leaf 1857229104) .empty .empty .empty)
      (.node (.leaf 3999543467) (.leaf 143557252) (.leaf 1233984103) (.leaf 551699507) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1182154311) (.leaf 2736328897) (.leaf 740706897) (.leaf 3901900581) (.leaf 1659373649) .empty .empty .empty)
      (.node (.leaf 1108354178) (.leaf 851855369) (.leaf 1678825290) (.leaf 3596637794) (.leaf 2659313552) .empty .empty .empty)
      (.node (.leaf 1848026976) (.leaf 601128978) (.leaf 2755029171) (.leaf 33780431) (.leaf 214402914) .empty .empty .empty)
      (.node (.leaf 3629202481) (.leaf 268699439) (.leaf 2254370796) (.leaf 134366655) (.leaf 2208605313) .empty .empty .empty)
      (.node (.leaf 4052007436) (.leaf 2258430720) (.leaf 1810379334) (.leaf 3245048440) (.leaf 2393674504) .empty .empty .empty)
      (.node (.leaf 2288529671) (.leaf 1087610706) (.leaf 87070592) (.leaf 3591872520) (.leaf 441259013) .empty .empty .empty)
      (.node (.leaf 134482728) (.leaf 771926656) (.leaf 2317363272) (.leaf 18881008) (.leaf 1659380757) .empty .empty .empty)
      (.node (.leaf 588552737) (.leaf 2224147516) (.leaf 90459490) (.leaf 26003144) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 688712077) (.leaf 3109610515) (.leaf 1704656979) (.leaf 3359516332) (.leaf 437079088) .empty .empty .empty)
      (.node (.leaf 671097868) (.leaf 1889884582) (.leaf 1444429824) (.leaf 378924228) (.leaf 3797819411) .empty .empty .empty)
      (.node (.leaf 3931673171) (.leaf 3230206298) (.leaf 1745362127) (.leaf 77840688) (.leaf 2516849700) .empty .empty .empty)
      (.node (.leaf 1386928296) (.leaf 2356486273) (.leaf 618289857) (.leaf 2032915747) (.leaf 3107988691) .empty .empty .empty)
      (.node (.leaf 1361315665) (.leaf 881726236) (.leaf 84019665) (.leaf 618137834) (.leaf 2720048198) .empty .empty .empty)
      (.node (.leaf 2366227458) (.leaf 3138968819) (.leaf 111479299) (.leaf 2864448582) (.leaf 1140885516) .empty .empty .empty)
      (.node (.leaf 537011139) (.leaf 1965131499) (.leaf 841195956) (.leaf 311213276) (.leaf 1446119739) .empty .empty .empty)
      (.node (.leaf 48534105) (.leaf 337528280) (.leaf 4236362944) (.leaf 1371394472) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2876279172) (.leaf 1579423) (.leaf 2151130183) (.leaf 2959911070) (.leaf 1124152869) .empty .empty .empty)
      (.node (.leaf 281666226) (.leaf 2240897408) (.leaf 852504489) (.leaf 2202874890) (.leaf 3792274022) .empty .empty .empty)
      (.node (.leaf 1361052544) (.leaf 830669324) (.leaf 1150043312) (.leaf 1910566950) (.leaf 145076346) .empty .empty .empty)
      (.node (.leaf 2350393795) (.leaf 1179274250) (.leaf 303196737) (.leaf 2866089656) (.leaf 2022310660) .empty .empty .empty)
      (.node (.leaf 349244994) (.leaf 135468332) (.leaf 2263273132) (.leaf 1638935232) (.leaf 1076842758) .empty .empty .empty)
      (.node (.leaf 3114088840) (.leaf 2483181064) (.leaf 2820393249) (.leaf 1747145112) (.leaf 268907441) .empty .empty .empty)
      (.node (.leaf 591660580) (.leaf 582166593) (.leaf 3345864838) (.leaf 1762271308) (.leaf 2468643300) .empty .empty .empty)
      (.node (.leaf 2523710600) (.leaf 28705340) (.leaf 2818974818) (.leaf 72603196) .empty .empty .empty .empty)))

theorem tree_10_02_zero : tree_10_02.getBit 0 = true := by decide +kernel
theorem tree_10_02_cov : allCoverEven tree_10_02 10 10093 5042 0 = true := by decide +kernel

def tree_10_03 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 2166694565) (.leaf 671367170) (.leaf 2472609414) (.leaf 3239217737) (.leaf 2269511808) .empty .empty .empty)
      (.node (.leaf 1718098553) (.leaf 3389270272) (.leaf 1073791856) (.leaf 18225944) (.leaf 2189733256) .empty .empty .empty)
      (.node (.leaf 3835104912) (.leaf 157426930) (.leaf 3963951588) (.leaf 2420231804) (.leaf 12063302) .empty .empty .empty)
      (.node (.leaf 3428729360) (.leaf 732598550) (.leaf 324168675) (.leaf 2485157913) (.leaf 2850607405) .empty .empty .empty)
      (.node (.leaf 288772676) (.leaf 1326621865) (.leaf 2756490444) (.leaf 37216641) (.leaf 4166231375) .empty .empty .empty)
      (.node (.leaf 2744360289) (.leaf 2204133731) (.leaf 4110426173) (.leaf 3364934391) (.leaf 1946346824) .empty .empty .empty)
      (.node (.leaf 1107448094) (.leaf 2797445874) (.leaf 4149924677) (.leaf 1359079109) (.leaf 3869821697) .empty .empty .empty)
      (.node (.leaf 2384623510) (.leaf 280037888) (.leaf 1221163440) (.leaf 3919780551) (.leaf 644112898) .empty .empty .empty))
    (.node
      (.node (.leaf 753530104) (.leaf 2168006215) (.leaf 2257758306) (.leaf 3229780567) (.leaf 1770005519) .empty .empty .empty)
      (.node (.leaf 280701952) (.leaf 3084702793) (.leaf 2436185386) (.leaf 122559823) (.leaf 2714872001) .empty .empty .empty)
      (.node (.leaf 1292392601) (.leaf 151651116) (.leaf 3221229754) (.leaf 1016782869) (.leaf 479595670) .empty .empty .empty)
      (.node (.leaf 3959730130) (.leaf 3635676100) (.leaf 3563397697) (.leaf 343957856) (.leaf 1673938945) .empty .empty .empty)
      (.node (.leaf 2004998213) (.leaf 2809141387) (.leaf 1511530282) (.leaf 2348588008) (.leaf 2375048451) .empty .empty .empty)
      (.node (.leaf 3240249601) (.leaf 2281737461) (.leaf 1479529570) (.leaf 168042625) (.leaf 1727697193) .empty .empty .empty)
      (.node (.leaf 1747717216) (.leaf 4719924) (.leaf 1458196784) (.leaf 135729344) (.leaf 340863179) .empty .empty .empty)
      (.node (.leaf 851322368) (.leaf 161745736) (.leaf 2688811127) (.leaf 809291201) (.leaf 2924901107) .empty .empty .empty))
    (.node
      (.node (.leaf 687937923) (.leaf 1201823852) (.leaf 4108866692) (.leaf 4160772363) (.leaf 2729198904) .empty .empty .empty)
      (.node (.leaf 2164262475) (.leaf 2267054294) (.leaf 1807811588) (.leaf 1615730692) (.leaf 1345753426) .empty .empty .empty)
      (.node (.leaf 287886614) (.leaf 1151544540) (.leaf 347421708) (.leaf 155436093) (.leaf 2157079911) .empty .empty .empty)
      (.node (.leaf 159596783) (.leaf 439028148) (.leaf 1111074092) (.leaf 875589875) (.leaf 1199663872) .empty .empty .empty)
      (.node (.leaf 1630059205) (.leaf 1931034928) (.leaf 65229834) (.leaf 831207456) (.leaf 141716940) .empty .empty .empty)
      (.node (.leaf 2962340730) (.leaf 174533312) (.leaf 59596880) (.leaf 621614621) (.leaf 1801471673) .empty .empty .empty)
      (.node (.leaf 326644804) (.leaf 429057661) (.leaf 3791896758) (.leaf 439125279) (.leaf 2424611072) .empty .empty .empty)
      (.node (.leaf 2417037321) (.leaf 3098018737) (.leaf 3863545787) (.leaf 3763688193) (.leaf 628478756) .empty .empty .empty))
    (.node
      (.node (.leaf 1175586075) (.leaf 261686538) (.leaf 22030215) (.leaf 2492196036) (.leaf 230921794) .empty .empty .empty)
      (.node (.leaf 706829786) (.leaf 2908826278) (.leaf 439109847) (.leaf 2375037698) (.leaf 3263843352) .empty .empty .empty)
      (.node (.leaf 1350919697) (.leaf 3928904380) (.leaf 2821252867) (.leaf 3903471648) (.leaf 1582485513) .empty .empty .empty)
      (.node (.leaf 460329187) (.leaf 3435563634) (.leaf 3426987052) (.leaf 519054176) (.leaf 579018788) .empty .empty .empty)
      (.node (.leaf 86130561) (.leaf 1009982084) (.leaf 3960095885) (.leaf 2052166755) (.leaf 2149648901) .empty .empty .empty)
      (.node (.leaf 696517713) (.leaf 3200860352) (.leaf 1354885217) (.leaf 658679366) (.leaf 1046848516) .empty .empty .empty)
      (.node (.leaf 407118498) (.leaf 2419163821) (.leaf 34619392) (.leaf 56964571) (.leaf 1613302090) .empty .empty .empty)
      (.node (.leaf 470352008) (.leaf 54264216) (.leaf 1233197909) (.leaf 3045069152) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1219833935) (.leaf 1246012173) (.leaf 278970880) (.leaf 3302367328) (.leaf 617490731) .empty .empty .empty)
      (.node (.leaf 141570163) (.leaf 607275827) (.leaf 573600046) (.leaf 1032269884) (.leaf 1635910785) .empty .empty .empty)
      (.node (.leaf 546743425) (.leaf 1678170228) (.leaf 444794700) (.leaf 3235257322) (.leaf 678467704) .empty .empty .empty)
      (.node (.leaf 1116867170) (.leaf 142807921) (.leaf 3414406103) (.leaf 2623957057) (.leaf 1113442189) .empty .empty .empty)
      (.node (.leaf 1158833251) (.leaf 2685493391) (.leaf 692636195) (.leaf 2833555785) (.leaf 740456289) .empty .empty .empty)
      (.node (.leaf 698262924) (.leaf 3760388185) (.leaf 2546191700) (.leaf 202312197) (.leaf 151204008) .empty .empty .empty)
      (.node (.leaf 125083842) (.leaf 367507809) (.leaf 93744897) (.leaf 1084588189) (.leaf 1749414148) .empty .empty .empty)
      (.node (.leaf 374392534) (.leaf 166199606) (.leaf 512037130) (.leaf 3292170655) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1248920335) (.leaf 113248450) (.leaf 1519564177) (.leaf 341623439) (.leaf 143725450) .empty .empty .empty)
      (.node (.leaf 1269943585) (.leaf 4096905371) (.leaf 1510097254) (.leaf 2319649901) (.leaf 629969584) .empty .empty .empty)
      (.node (.leaf 1074072588) (.leaf 3598713448) (.leaf 2601556991) (.leaf 1080158466) (.leaf 95559838) .empty .empty .empty)
      (.node (.leaf 2562131618) (.leaf 794888030) (.leaf 3502327875) (.leaf 471878416) (.leaf 1394685004) .empty .empty .empty)
      (.node (.leaf 3224818200) (.leaf 563524744) (.leaf 2057253892) (.leaf 1670775141) (.leaf 119309975) .empty .empty .empty)
      (.node (.leaf 2261409696) (.leaf 2300474752) (.leaf 621391567) (.leaf 3838486980) (.leaf 374094886) .empty .empty .empty)
      (.node (.leaf 2847349125) (.leaf 2357717755) (.leaf 53788770) (.leaf 3457320) (.leaf 1135809536) .empty .empty .empty)
      (.node (.leaf 1107854336) (.leaf 2776860970) (.leaf 1095318793) (.leaf 6849587) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2908250473) (.leaf 397219287) (.leaf 308810904) (.leaf 685193539) (.leaf 1950648377) .empty .empty .empty)
      (.node (.leaf 2722000655) (.leaf 90245800) (.leaf 823484806) (.leaf 3869982973) (.leaf 4161053472) .empty .empty .empty)
      (.node (.leaf 3514933388) (.leaf 1103159098) (.leaf 2147746335) (.leaf 37525575) (.leaf 3292269642) .empty .empty .empty)
      (.node (.leaf 1308655715) (.leaf 480774552) (.leaf 2331773642) (.leaf 394268181) (.leaf 421701142) .empty .empty .empty)
      (.node (.leaf 1166162316) (.leaf 390381604) (.leaf 3923545349) (.leaf 96197666) (.leaf 3323581952) .empty .empty .empty)
      (.node (.leaf 660902660) (.leaf 164683171) (.leaf 2965936547) (.leaf 1374759460) (.leaf 305135642) .empty .empty .empty)
      (.node (.leaf 131216585) (.leaf 1311350388) (.leaf 2836441238) (.leaf 40442143) (.leaf 1580532418) .empty .empty .empty)
      (.node (.leaf 3607980626) (.leaf 698478176) (.leaf 288409987) (.leaf 2574291229) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2819621522) (.leaf 2999055133) (.leaf 413860166) (.leaf 6717929) (.leaf 2699371071) .empty .empty .empty)
      (.node (.leaf 1921573778) (.leaf 75767840) (.leaf 2594907276) (.leaf 843522656) (.leaf 1278756117) .empty .empty .empty)
      (.node (.leaf 378185513) (.leaf 1386000043) (.leaf 2105906660) (.leaf 2252415363) (.leaf 1662736544) .empty .empty .empty)
      (.node (.leaf 3092045486) (.leaf 2379621641) (.leaf 820884683) (.leaf 810138169) (.leaf 3696054944) .empty .empty .empty)
      (.node (.leaf 1122014268) (.leaf 4238170300) (.leaf 85152277) (.leaf 1411121234) (.leaf 1497513028) .empty .empty .empty)
      (.node (.leaf 1541933220) (.leaf 2481108161) (.leaf 2220999365) (.leaf 645330368) (.leaf 3308824113) .empty .empty .empty)
      (.node (.leaf 1610726346) (.leaf 378089613) (.leaf 1748011408) (.leaf 442745002) (.leaf 554969615) .empty .empty .empty)
      (.node (.leaf 2150896840) (.leaf 565248086) (.leaf 88221762) (.leaf 3901410913) .empty .empty .empty .empty)))

theorem tree_10_03_zero : tree_10_03.getBit 0 = true := by decide +kernel
theorem tree_10_03_cov : allCoverEven tree_10_03 10 10079 5035 0 = true := by decide +kernel

def tree_10_04 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 35599709) (.leaf 659260344) (.leaf 1369072605) (.leaf 2051735504) (.leaf 2114009094) .empty .empty .empty)
      (.node (.leaf 2501830692) (.leaf 2300615973) (.leaf 3524547882) (.leaf 66376709) (.leaf 383856325) .empty .empty .empty)
      (.node (.leaf 1936235520) (.leaf 353192159) (.leaf 3834643639) (.leaf 3268454920) (.leaf 3666679663) .empty .empty .empty)
      (.node (.leaf 3097335448) (.leaf 2684659401) (.leaf 404807691) (.leaf 4018745174) (.leaf 361309218) .empty .empty .empty)
      (.node (.leaf 1139589768) (.leaf 2440132555) (.leaf 618141571) (.leaf 3519314952) (.leaf 2350716309) .empty .empty .empty)
      (.node (.leaf 3649180458) (.leaf 3338691200) (.leaf 2701771815) (.leaf 1152135445) (.leaf 1130009797) .empty .empty .empty)
      (.node (.leaf 102321955) (.leaf 978150639) (.leaf 1126305397) (.leaf 878543120) (.leaf 5332037) .empty .empty .empty)
      (.node (.leaf 3614193730) (.leaf 160902656) (.leaf 2695882377) (.leaf 78445332) (.leaf 1214783775) .empty .empty .empty))
    (.node
      (.node (.leaf 3221788710) (.leaf 2908918112) (.leaf 141838480) (.leaf 34964539) (.leaf 774384731) .empty .empty .empty)
      (.node (.leaf 201514784) (.leaf 2336225418) (.leaf 1667085236) (.leaf 1186496624) (.leaf 612969097) .empty .empty .empty)
      (.node (.leaf 866820916) (.leaf 3045163246) (.leaf 82040979) (.leaf 854945912) (.leaf 2227458760) .empty .empty .empty)
      (.node (.leaf 3926231459) (.leaf 2118742184) (.leaf 362348772) (.leaf 362521137) (.leaf 539985872) .empty .empty .empty)
      (.node (.leaf 187191431) (.leaf 164123926) (.leaf 2234067009) (.leaf 1453696919) (.leaf 2953947433) .empty .empty .empty)
      (.node (.leaf 954253829) (.leaf 143368922) (.leaf 169380610) (.leaf 427821363) (.leaf 161728811) .empty .empty .empty)
      (.node (.leaf 1303416849) (.leaf 1477403232) (.leaf 269388801) (.leaf 623040614) (.leaf 237665682) .empty .empty .empty)
      (.node (.leaf 2191864262) (.leaf 608433443) (.leaf 3202541828) (.leaf 262243305) (.leaf 3234432012) .empty .empty .empty))
    (.node
      (.node (.leaf 738726080) (.leaf 2884312496) (.leaf 3898672705) (.leaf 2961912140) (.leaf 3248914969) .empty .empty .empty)
      (.node (.leaf 3161489990) (.leaf 2567177924) (.leaf 71437901) (.leaf 1309226570) (.leaf 1214361638) .empty .empty .empty)
      (.node (.leaf 1223933384) (.leaf 3556948195) (.leaf 156758) (.leaf 3829563197) (.leaf 3626791104) .empty .empty .empty)
      (.node (.leaf 2996966686) (.leaf 2753921031) (.leaf 3893797162) (.leaf 692351588) (.leaf 1086562978) .empty .empty .empty)
      (.node (.leaf 816225587) (.leaf 3133483400) (.leaf 2707856753) (.leaf 3562553616) (.leaf 2361369508) .empty .empty .empty)
      (.node (.leaf 2160759606) (.leaf 134259523) (.leaf 272263336) (.leaf 336113908) (.leaf 2426503496) .empty .empty .empty)
      (.node (.leaf 3691282947) (.leaf 2452110402) (.leaf 2485683776) (.leaf 2637238858) (.leaf 264641406) .empty .empty .empty)
      (.node (.leaf 9624016) (.leaf 2260225190) (.leaf 151044901) (.leaf 2156007424) (.leaf 1316286632) .empty .empty .empty))
    (.node
      (.node (.leaf 308234326) (.leaf 1614795273) (.leaf 2393482826) (.leaf 705937115) (.leaf 724936463) .empty .empty .empty)
      (.node (.leaf 1179788820) (.leaf 100679740) (.leaf 3824884473) (.leaf 2693153632) (.leaf 2161412526) .empty .empty .empty)
      (.node (.leaf 2152362041) (.leaf 3327395779) (.leaf 1472441642) (.leaf 220594726) (.leaf 3791757865) .empty .empty .empty)
      (.node (.leaf 1138950246) (.leaf 3294129156) (.leaf 340535041) (.leaf 1752794024) (.leaf 716503096) .empty .empty .empty)
      (.node (.leaf 3282532609) (.leaf 2678133480) (.leaf 1549165608) (.leaf 784895310) (.leaf 341071392) .empty .empty .empty)
      (.node (.leaf 169348205) (.leaf 2102719068) (.leaf 3229614915) (.leaf 2453702147) (.leaf 2201781380) .empty .empty .empty)
      (.node (.leaf 316983434) (.leaf 1455039617) (.leaf 2607420805) (.leaf 1668092738) (.leaf 27739199) .empty .empty .empty)
      (.node (.leaf 3679482980) (.leaf 1094103168) (.leaf 1448185004) (.leaf 4028858479) (.leaf 273) .empty .empty .empty))
    (.node
      (.node (.leaf 3870536785) (.leaf 1176315536) (.leaf 844902926) (.leaf 3792784659) (.leaf 2307132557) .empty .empty .empty)
      (.node (.leaf 990905417) (.leaf 574782572) (.leaf 619323532) (.leaf 3242398418) (.leaf 258045448) .empty .empty .empty)
      (.node (.leaf 415827498) (.leaf 2174702744) (.leaf 1567887395) (.leaf 2219050446) (.leaf 748548618) .empty .empty .empty)
      (.node (.leaf 1079599891) (.leaf 1875325102) (.leaf 2156759873) (.leaf 525622596) (.leaf 1253089474) .empty .empty .empty)
      (.node (.leaf 473016809) (.leaf 1627720965) (.leaf 1441423877) (.leaf 6968352) (.leaf 2013937689) .empty .empty .empty)
      (.node (.leaf 1619396369) (.leaf 368411010) (.leaf 2585788967) (.leaf 34070098) (.leaf 3924496174) .empty .empty .empty)
      (.node (.leaf 2080872630) (.leaf 1871389192) (.leaf 1213116240) (.leaf 847934977) (.leaf 1217327109) .empty .empty .empty)
      (.node (.leaf 285444188) (.leaf 3575813104) (.leaf 3221366051) (.leaf 3019980906) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3129102036) (.leaf 3966568704) (.leaf 307214666) (.leaf 1465649813) (.leaf 821151852) .empty .empty .empty)
      (.node (.leaf 604966065) (.leaf 29438428) (.leaf 13868115) (.leaf 268701955) (.leaf 1667731143) .empty .empty .empty)
      (.node (.leaf 268893707) (.leaf 3731199155) (.leaf 2300998672) (.leaf 413198380) (.leaf 3292749968) .empty .empty .empty)
      (.node (.leaf 3013083688) (.leaf 975599104) (.leaf 2279815376) (.leaf 2911993105) (.leaf 1045540901) .empty .empty .empty)
      (.node (.leaf 1584887906) (.leaf 622601349) (.leaf 289997044) (.leaf 14913893) (.leaf 201954522) .empty .empty .empty)
      (.node (.leaf 2223383489) (.leaf 302141458) (.leaf 2689859909) (.leaf 3362369216) (.leaf 773901280) .empty .empty .empty)
      (.node (.leaf 2687566294) (.leaf 1356875833) (.leaf 3286614028) (.leaf 1426194602) (.leaf 3129493906) .empty .empty .empty)
      (.node (.leaf 656684048) (.leaf 1159286099) (.leaf 3895013441) (.leaf 2418049134) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2286424163) (.leaf 62916787) (.leaf 1289162781) (.leaf 1918986673) (.leaf 1090627256) .empty .empty .empty)
      (.node (.leaf 2605187226) (.leaf 2148660333) (.leaf 884549897) (.leaf 2697356036) (.leaf 52578401) .empty .empty .empty)
      (.node (.leaf 218309139) (.leaf 1677745297) (.leaf 1887617445) (.leaf 2697777436) (.leaf 2713675916) .empty .empty .empty)
      (.node (.leaf 545955767) (.leaf 2579562517) (.leaf 1814733606) (.leaf 4086121642) (.leaf 639728649) .empty .empty .empty)
      (.node (.leaf 1293173650) (.leaf 291563028) (.leaf 806133793) (.leaf 881255945) (.leaf 698110562) .empty .empty .empty)
      (.node (.leaf 2370765856) (.leaf 1198852110) (.leaf 2837469532) (.leaf 425869912) (.leaf 135573027) .empty .empty .empty)
      (.node (.leaf 838871096) (.leaf 539313014) (.leaf 285835653) (.leaf 1768288576) (.leaf 2643562626) .empty .empty .empty)
      (.node (.leaf 3547886076) (.leaf 1221509370) (.leaf 848658842) (.leaf 558142485) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 191902774) (.leaf 2837473401) (.leaf 866529821) (.leaf 3422835846) (.leaf 1598490824) .empty .empty .empty)
      (.node (.leaf 3637580786) (.leaf 2818703637) (.leaf 1134317589) (.leaf 1002508549) (.leaf 2155156928) .empty .empty .empty)
      (.node (.leaf 411353181) (.leaf 2491755681) (.leaf 2092201390) (.leaf 1786873861) (.leaf 1679923983) .empty .empty .empty)
      (.node (.leaf 2259207686) (.leaf 3419719865) (.leaf 3780124704) (.leaf 3654956130) (.leaf 4169191998) .empty .empty .empty)
      (.node (.leaf 1141368349) (.leaf 3795864078) (.leaf 343949782) (.leaf 3454025053) (.leaf 324681832) .empty .empty .empty)
      (.node (.leaf 1196181573) (.leaf 1067149416) (.leaf 1145241689) (.leaf 3387413106) (.leaf 1695667267) .empty .empty .empty)
      (.node (.leaf 1619072325) (.leaf 763079333) (.leaf 678016088) (.leaf 197206282) (.leaf 810060032) .empty .empty .empty)
      (.node (.leaf 3810301899) (.leaf 1778623649) (.leaf 1809581505) (.leaf 1528893447) .empty .empty .empty .empty)))

theorem tree_10_04_zero : tree_10_04.getBit 0 = true := by decide +kernel
theorem tree_10_04_cov : allCoverEven tree_10_04 10 10091 5041 0 = true := by decide +kernel

def tree_10_05 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 3017724445) (.leaf 109779677) (.leaf 1116801730) (.leaf 394625026) (.leaf 1588659498) .empty .empty .empty)
      (.node (.leaf 816185354) (.leaf 153706633) (.leaf 112043240) (.leaf 688079737) (.leaf 1963631661) .empty .empty .empty)
      (.node (.leaf 513939584) (.leaf 2800886847) (.leaf 71635249) (.leaf 395727136) (.leaf 1706602730) .empty .empty .empty)
      (.node (.leaf 2722372168) (.leaf 3649997840) (.leaf 1443792759) (.leaf 1064797470) (.leaf 2252771844) .empty .empty .empty)
      (.node (.leaf 3891404814) (.leaf 2701690209) (.leaf 281040945) (.leaf 2205324193) (.leaf 2075029600) .empty .empty .empty)
      (.node (.leaf 1350691996) (.leaf 271209760) (.leaf 890447361) (.leaf 2830145185) (.leaf 3033645148) .empty .empty .empty)
      (.node (.leaf 226103500) (.leaf 2634618769) (.leaf 1151510532) (.leaf 615035303) (.leaf 44333187) .empty .empty .empty)
      (.node (.leaf 3448027160) (.leaf 1414376914) (.leaf 1889026102) (.leaf 1915038044) (.leaf 3236476441) .empty .empty .empty))
    (.node
      (.node (.leaf 1079296026) (.leaf 3500277760) (.leaf 3299422100) (.leaf 3170894562) (.leaf 2356412493) .empty .empty .empty)
      (.node (.leaf 1281134597) (.leaf 265762816) (.leaf 1079888404) (.leaf 2823704149) (.leaf 767200080) .empty .empty .empty)
      (.node (.leaf 71934513) (.leaf 163734240) (.leaf 718478295) (.leaf 266487091) (.leaf 2312671513) .empty .empty .empty)
      (.node (.leaf 3334998531) (.leaf 959824900) (.leaf 2156752977) (.leaf 737813520) (.leaf 3693779169) .empty .empty .empty)
      (.node (.leaf 1635392769) (.leaf 181910724) (.leaf 1084492790) (.leaf 813013334) (.leaf 538430080) .empty .empty .empty)
      (.node (.leaf 3243581952) (.leaf 3036691644) (.leaf 2416098051) (.leaf 1414368291) (.leaf 3292917767) .empty .empty .empty)
      (.node (.leaf 2149237636) (.leaf 234931430) (.leaf 1796457506) (.leaf 764616988) (.leaf 589834332) .empty .empty .empty)
      (.node (.leaf 1242440274) (.leaf 2106263567) (.leaf 2589614272) (.leaf 313098075) (.leaf 321389283) .empty .empty .empty))
    (.node
      (.node (.leaf 3472516633) (.leaf 2443249935) (.leaf 2390859992) (.leaf 873631754) (.leaf 2421045156) .empty .empty .empty)
      (.node (.leaf 16377089) (.leaf 323579264) (.leaf 340011276) (.leaf 3902824577) (.leaf 1989623979) .empty .empty .empty)
      (.node (.leaf 3385119118) (.leaf 2358278421) (.leaf 820572293) (.leaf 1483825990) (.leaf 591455704) .empty .empty .empty)
      (.node (.leaf 1426670686) (.leaf 1031798913) (.leaf 627017796) (.leaf 2953850376) (.leaf 2903643842) .empty .empty .empty)
      (.node (.leaf 3229689094) (.leaf 2450583976) (.leaf 3265391682) (.leaf 3302689565) (.leaf 1322637692) .empty .empty .empty)
      (.node (.leaf 48460628) (.leaf 1681938071) (.leaf 2989635370) (.leaf 855681408) (.leaf 3302015152) .empty .empty .empty)
      (.node (.leaf 1199624278) (.leaf 3641229921) (.leaf 3324297362) (.leaf 215483542) (.leaf 2467497024) .empty .empty .empty)
      (.node (.leaf 2487308715) (.leaf 179836097) (.leaf 227655184) (.leaf 2555140720) (.leaf 4506) .empty .empty .empty))
    (.node
      (.node (.leaf 1787822220) (.leaf 23208672) (.leaf 68440867) (.leaf 1028721885) (.leaf 1794471616) .empty .empty .empty)
      (.node (.leaf 202711159) (.leaf 4027929958) (.leaf 453555443) (.leaf 1812570880) (.leaf 3298838403) .empty .empty .empty)
      (.node (.leaf 445399867) (.leaf 1663124154) (.leaf 87780032) (.leaf 3309897736) (.leaf 2152596486) .empty .empty .empty)
      (.node (.leaf 2073852584) (.leaf 880976035) (.leaf 577022368) (.leaf 835815721) (.leaf 3937351174) .empty .empty .empty)
      (.node (.leaf 3895136688) (.leaf 2899497481) (.leaf 2695448164) (.leaf 3046753369) (.leaf 564971027) .empty .empty .empty)
      (.node (.leaf 1469878453) (.leaf 2226417992) (.leaf 2361101463) (.leaf 3265367866) (.leaf 558535348) .empty .empty .empty)
      (.node (.leaf 2131794499) (.leaf 2080518146) (.leaf 199757844) (.leaf 3955820548) (.leaf 405559813) .empty .empty .empty)
      (.node (.leaf 3668597641) (.leaf 1926023043) (.leaf 1119132874) (.leaf 373117893) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3255091341) (.leaf 554028615) (.leaf 182531) (.leaf 26389062) (.leaf 418906699) .empty .empty .empty)
      (.node (.leaf 85278763) (.leaf 1382619274) (.leaf 3334515012) (.leaf 2597589312) (.leaf 576802821) .empty .empty .empty)
      (.node (.leaf 3390053930) (.leaf 558931993) (.leaf 1649412493) (.leaf 2223802269) (.leaf 2382518559) .empty .empty .empty)
      (.node (.leaf 1317409155) (.leaf 1074922697) (.leaf 2449899676) (.leaf 3389328722) (.leaf 1741137217) .empty .empty .empty)
      (.node (.leaf 1294221475) (.leaf 3244819490) (.leaf 3423150086) (.leaf 2215204375) (.leaf 537581618) .empty .empty .empty)
      (.node (.leaf 3523490889) (.leaf 1195259980) (.leaf 2785065872) (.leaf 2917375038) (.leaf 2329941032) .empty .empty .empty)
      (.node (.leaf 4183506944) (.leaf 3437848635) (.leaf 1321310590) (.leaf 3065936930) (.leaf 3792519266) .empty .empty .empty)
      (.node (.leaf 3055625529) (.leaf 201351232) (.leaf 2875343882) (.leaf 2642795920) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2690372370) (.leaf 134759210) (.leaf 224532746) (.leaf 3123664445) (.leaf 2899054747) .empty .empty .empty)
      (.node (.leaf 4206890252) (.leaf 1429106178) (.leaf 2802349588) (.leaf 2472875276) (.leaf 17094963) .empty .empty .empty)
      (.node (.leaf 1616448834) (.leaf 487590417) (.leaf 3640796803) (.leaf 2636173341) (.leaf 2542897552) .empty .empty .empty)
      (.node (.leaf 139292340) (.leaf 793012809) (.leaf 24149646) (.leaf 1160537605) (.leaf 155757616) .empty .empty .empty)
      (.node (.leaf 274833486) (.leaf 2256970642) (.leaf 2164436244) (.leaf 2813178403) (.leaf 1553250310) .empty .empty .empty)
      (.node (.leaf 151151459) (.leaf 3491790980) (.leaf 3664184452) (.leaf 2684999401) (.leaf 3120941749) .empty .empty .empty)
      (.node (.leaf 646341827) (.leaf 683616768) (.leaf 3611418900) (.leaf 2315870305) (.leaf 721177297) .empty .empty .empty)
      (.node (.leaf 656623618) (.leaf 2739275916) (.leaf 1829919513) (.leaf 429560225) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2279133968) (.leaf 270916172) (.leaf 373694474) (.leaf 7456835) (.leaf 1091569986) .empty .empty .empty)
      (.node (.leaf 2839832451) (.leaf 2158094948) (.leaf 1720808726) (.leaf 2645819722) (.leaf 4104945846) .empty .empty .empty)
      (.node (.leaf 573803540) (.leaf 1463844940) (.leaf 3279134785) (.leaf 814417314) (.leaf 1500516356) .empty .empty .empty)
      (.node (.leaf 768820912) (.leaf 3276427461) (.leaf 3911256453) (.leaf 2437194247) (.leaf 561425998) .empty .empty .empty)
      (.node (.leaf 171718932) (.leaf 2973703696) (.leaf 1986613868) (.leaf 3803600040) (.leaf 236459792) .empty .empty .empty)
      (.node (.leaf 327434496) (.leaf 2804970498) (.leaf 1122369068) (.leaf 2693010336) (.leaf 692373504) .empty .empty .empty)
      (.node (.leaf 16251507) (.leaf 480564616) (.leaf 22022810) (.leaf 1730884256) (.leaf 2947557349) .empty .empty .empty)
      (.node (.leaf 2290229762) (.leaf 458733094) (.leaf 307458415) (.leaf 2726773765) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3105785515) (.leaf 2449754754) (.leaf 3918483557) (.leaf 175708520) (.leaf 1083244880) .empty .empty .empty)
      (.node (.leaf 1721238784) (.leaf 424507589) (.leaf 3325048365) (.leaf 1810035968) (.leaf 33651716) .empty .empty .empty)
      (.node (.leaf 20991532) (.leaf 177344056) (.leaf 4120169721) (.leaf 1221792641) (.leaf 136621387) .empty .empty .empty)
      (.node (.leaf 2861013708) (.leaf 859860232) (.leaf 1761669336) (.leaf 319783627) (.leaf 134826368) .empty .empty .empty)
      (.node (.leaf 1276397856) (.leaf 381691046) (.leaf 1745957143) (.leaf 285602384) (.leaf 3934414634) .empty .empty .empty)
      (.node (.leaf 1152559473) (.leaf 3616592084) (.leaf 957914529) (.leaf 2226600232) (.leaf 2162431762) .empty .empty .empty)
      (.node (.leaf 1544063143) (.leaf 1363149572) (.leaf 2468726932) (.leaf 3635677515) (.leaf 1779334820) .empty .empty .empty)
      (.node (.leaf 4079223552) (.leaf 193655964) (.leaf 2858442819) (.leaf 3595782204) .empty .empty .empty .empty)))

theorem tree_10_05_zero : tree_10_05.getBit 0 = true := by decide +kernel
theorem tree_10_05_cov : allCoverEven tree_10_05 10 10061 5026 0 = true := by decide +kernel

def tree_10_06 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 2594177973) (.leaf 1620156608) (.leaf 540541761) (.leaf 817178784) (.leaf 2563658758) (.leaf 3503441744) .empty .empty)
      (.node (.leaf 990514033) (.leaf 1488739471) (.leaf 1953983116) (.leaf 2286588388) (.leaf 1636885698) (.leaf 2641410077) .empty .empty)
      (.node (.leaf 100973666) (.leaf 2187946708) (.leaf 211166758) (.leaf 2646859836) (.leaf 1285378712) .empty .empty .empty)
      (.node (.leaf 3989309958) (.leaf 821306487) (.leaf 2692288778) (.leaf 207171751) (.leaf 3074458017) .empty .empty .empty)
      (.node (.leaf 2553833224) (.leaf 959530066) (.leaf 3222196521) (.leaf 2974159236) (.leaf 1082799234) .empty .empty .empty)
      (.node (.leaf 28361867) (.leaf 178607874) (.leaf 1653113098) (.leaf 189236227) (.leaf 1209492613) .empty .empty .empty)
      (.node (.leaf 1140881860) (.leaf 411867903) (.leaf 3846279171) (.leaf 683676931) (.leaf 2154176533) .empty .empty .empty)
      (.node (.leaf 288692385) (.leaf 1133546791) (.leaf 3524741141) (.leaf 2834840837) (.leaf 1717175906) .empty .empty .empty))
    (.node
      (.node (.leaf 127939352) (.leaf 1938637096) (.leaf 5526571) (.leaf 3074241001) (.leaf 744001670) (.leaf 47265190) .empty .empty)
      (.node (.leaf 4004775998) (.leaf 40109952) (.leaf 2854294087) (.leaf 3726137354) (.leaf 893661198) (.leaf 3776775320) .empty .empty)
      (.node (.leaf 2187604630) (.leaf 528424) (.leaf 92424736) (.leaf 38808081) (.leaf 3432126755) .empty .empty .empty)
      (.node (.leaf 3294629344) (.leaf 458820178) (.leaf 157502147) (.leaf 440762466) (.leaf 3603093535) .empty .empty .empty)
      (.node (.leaf 1617107663) (.leaf 3302119124) (.leaf 229711110) (.leaf 273641490) (.leaf 2361680) .empty .empty .empty)
      (.node (.leaf 480496213) (.leaf 235626161) (.leaf 34269708) (.leaf 2159204372) (.leaf 2297090097) .empty .empty .empty)
      (.node (.leaf 459322357) (.leaf 2157325327) (.leaf 2470532289) (.leaf 3706013219) (.leaf 2854669511) .empty .empty .empty)
      (.node (.leaf 813120241) (.leaf 1705521734) (.leaf 1398804608) (.leaf 112587005) (.leaf 696333442) .empty .empty .empty))
    (.node
      (.node (.leaf 1694076160) (.leaf 693048496) (.leaf 3111055185) (.leaf 707846676) (.leaf 910558417) (.leaf 1506480229) .empty .empty)
      (.node (.leaf 3668237276) (.leaf 351825249) (.leaf 276199651) (.leaf 638481042) (.leaf 2573239304) (.leaf 608766125) .empty .empty)
      (.node (.leaf 1306274587) (.leaf 1076811525) (.leaf 59053273) (.leaf 3749242509) (.leaf 541873154) .empty .empty .empty)
      (.node (.leaf 2430755135) (.leaf 631156998) (.leaf 6357248) (.leaf 2329505732) (.leaf 2462125090) .empty .empty .empty)
      (.node (.leaf 560168990) (.leaf 308025228) (.leaf 3216433494) (.leaf 4261890) (.leaf 610435161) .empty .empty .empty)
      (.node (.leaf 303375171) (.leaf 721440044) (.leaf 1376522265) (.leaf 1643127650) (.leaf 1828892322) .empty .empty .empty)
      (.node (.leaf 538236416) (.leaf 4182509217) (.leaf 2175439453) (.leaf 1112443450) (.leaf 1656018704) .empty .empty .empty)
      (.node (.leaf 4186529827) (.leaf 3913342912) (.leaf 1217053376) (.leaf 2653007913) (.leaf 2686996518) .empty .empty .empty))
    (.node
      (.node (.leaf 2752674474) (.leaf 3338600986) (.leaf 2751431655) (.leaf 69014738) (.leaf 2499806904) (.leaf 118512036) .empty .empty)
      (.node (.leaf 3238651936) (.leaf 2986646867) (.leaf 1282624143) (.leaf 168063234) (.leaf 241681543) (.leaf 2821267072) .empty .empty)
      (.node (.leaf 1614709898) (.leaf 822018182) (.leaf 474476652) (.leaf 2206210852) (.leaf 3224113261) .empty .empty .empty)
      (.node (.leaf 3390608421) (.leaf 2707887404) (.leaf 3377781348) (.leaf 2688907294) (.leaf 997458733) .empty .empty .empty)
      (.node (.leaf 3458072855) (.leaf 176755332) (.leaf 745073202) (.leaf 1145058447) (.leaf 2934738743) .empty .empty .empty)
      (.node (.leaf 3351294086) (.leaf 760005036) (.leaf 218766016) (.leaf 571447411) (.leaf 305468113) .empty .empty .empty)
      (.node (.leaf 470319530) (.leaf 275647586) (.leaf 940099720) (.leaf 2479197516) (.leaf 2294991650) .empty .empty .empty)
      (.node (.leaf 681329961) (.leaf 654836769) (.leaf 2343201314) (.leaf 2009290322) (.leaf 1354590663) .empty .empty .empty))
    (.node
      (.node (.leaf 897780677) (.leaf 2723860861) (.leaf 292197392) (.leaf 1080110928) (.leaf 3552837774) (.leaf 2976944997) .empty .empty)
      (.node (.leaf 1513457289) (.leaf 3772449) (.leaf 1885735569) (.leaf 44447330) (.leaf 279314852) (.leaf 65) .empty .empty)
      (.node (.leaf 1902129323) (.leaf 2752777232) (.leaf 2871634057) (.leaf 2736625669) (.leaf 1075651444) .empty .empty .empty)
      (.node (.leaf 1264076292) (.leaf 3292297216) (.leaf 1093048537) (.leaf 335773757) (.leaf 583020807) .empty .empty .empty)
      (.node (.leaf 268838656) (.leaf 102120663) (.leaf 495204405) (.leaf 521266858) (.leaf 146924012) .empty .empty .empty)
      (.node (.leaf 1971499016) (.leaf 5394613) (.leaf 1650459272) (.leaf 473827527) (.leaf 335683672) .empty .empty .empty)
      (.node (.leaf 1705083962) (.leaf 420823760) (.leaf 1099234268) (.leaf 1074010880) (.leaf 546329145) .empty .empty .empty)
      (.node (.leaf 479273922) (.leaf 3842048333) (.leaf 211172751) (.leaf 2277410911) (.leaf 59018760) .empty .empty .empty))
    (.node
      (.node (.leaf 4161143820) (.leaf 1278356632) (.leaf 1694979347) (.leaf 2189645936) (.leaf 433097255) (.leaf 2167541086) .empty .empty)
      (.node (.leaf 2685946200) (.leaf 3776006540) (.leaf 1611974697) (.leaf 3839558721) (.leaf 2217402643) .empty .empty .empty)
      (.node (.leaf 3783404725) (.leaf 1504781570) (.leaf 145368148) (.leaf 422126396) (.leaf 2349664840) .empty .empty .empty)
      (.node (.leaf 1347463318) (.leaf 2246749194) (.leaf 2970409361) (.leaf 669532248) (.leaf 1108359128) .empty .empty .empty)
      (.node (.leaf 722602148) (.leaf 329328327) (.leaf 3599647744) (.leaf 3590791607) (.leaf 429799957) .empty .empty .empty)
      (.node (.leaf 3389733581) (.leaf 483367027) (.leaf 1148487309) (.leaf 490900676) (.leaf 3225968180) .empty .empty .empty)
      (.node (.leaf 2169322384) (.leaf 1387467344) (.leaf 961537571) (.leaf 3043190811) (.leaf 79713041) .empty .empty .empty)
      (.node (.leaf 1208525076) (.leaf 752898305) (.leaf 833639693) (.leaf 746179203) (.leaf 2424314981) .empty .empty .empty))
    (.node
      (.node (.leaf 682106511) (.leaf 407445639) (.leaf 3309445164) (.leaf 637057509) (.leaf 2285077101) (.leaf 1188170024) .empty .empty)
      (.node (.leaf 2169613314) (.leaf 691304326) (.leaf 2509113444) (.leaf 339281640) (.leaf 2171381526) .empty .empty .empty)
      (.node (.leaf 210469222) (.leaf 1961892909) (.leaf 302795658) (.leaf 1352947230) (.leaf 3758249793) .empty .empty .empty)
      (.node (.leaf 722536264) (.leaf 629147777) (.leaf 3655505299) (.leaf 8389486) (.leaf 3662544968) .empty .empty .empty)
      (.node (.leaf 3836257329) (.leaf 2228359482) (.leaf 2341801398) (.leaf 4053801109) (.leaf 9984433) .empty .empty .empty)
      (.node (.leaf 1111828717) (.leaf 1082288132) (.leaf 1108490206) (.leaf 9990549) (.leaf 2157135441) .empty .empty .empty)
      (.node (.leaf 2350252271) (.leaf 323645479) (.leaf 2272720470) (.leaf 583024646) (.leaf 281534466) .empty .empty .empty)
      (.node (.leaf 633473352) (.leaf 101875886) (.leaf 1143332209) (.leaf 3787462814) (.leaf 1499220589) .empty .empty .empty))
    (.node
      (.node (.leaf 2179842179) (.leaf 613428716) (.leaf 1713446118) (.leaf 1365403940) (.leaf 1168814282) (.leaf 282501104) .empty .empty)
      (.node (.leaf 1008478465) (.leaf 1394344414) (.leaf 1679203449) (.leaf 1747511298) (.leaf 2461180945) .empty .empty .empty)
      (.node (.leaf 94016726) (.leaf 252889176) (.leaf 294979617) (.leaf 3763307536) (.leaf 1770000580) .empty .empty .empty)
      (.node (.leaf 3870370717) (.leaf 846242453) (.leaf 1646171927) (.leaf 1112766825) (.leaf 3576702394) .empty .empty .empty)
      (.node (.leaf 3642417964) (.leaf 1715903527) (.leaf 2689270016) (.leaf 2329947698) (.leaf 1496625925) .empty .empty .empty)
      (.node (.leaf 424612) (.leaf 2183202553) (.leaf 3270027338) (.leaf 1881788181) (.leaf 1892644441) .empty .empty .empty)
      (.node (.leaf 2407584392) (.leaf 134742044) (.leaf 51660953) (.leaf 822486313) (.leaf 1448843738) .empty .empty .empty)
      (.node (.leaf 3261985331) (.leaf 70574197) (.leaf 336347300) (.leaf 463808772) (.leaf 858145741) .empty .empty .empty)))

theorem tree_10_06_zero : tree_10_06.getBit 0 = true := by decide +kernel
theorem tree_10_06_cov : allCoverEven tree_10_06 10 10631 5311 0 = true := by decide +kernel

def tree_10_07 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 1392574677) (.leaf 3673543066) (.leaf 1172711892) (.leaf 3616178305) (.leaf 4068507850) .empty .empty .empty)
      (.node (.leaf 2962768392) (.leaf 752885139) (.leaf 1990800294) (.leaf 831138873) (.leaf 2285929530) .empty .empty .empty)
      (.node (.leaf 328667152) (.leaf 78757671) (.leaf 87335088) (.leaf 788697814) (.leaf 2895908960) .empty .empty .empty)
      (.node (.leaf 2568413727) (.leaf 1740327009) (.leaf 151784343) (.leaf 3370807021) (.leaf 2441644080) .empty .empty .empty)
      (.node (.leaf 3849356801) (.leaf 1231092544) (.leaf 2199825000) (.leaf 555955856) (.leaf 2150762764) .empty .empty .empty)
      (.node (.leaf 181288963) (.leaf 338474290) (.leaf 1644205413) (.leaf 1233442112) (.leaf 762880) .empty .empty .empty)
      (.node (.leaf 2261864553) (.leaf 3270973671) (.leaf 35195156) (.leaf 3860908185) (.leaf 335981342) .empty .empty .empty)
      (.node (.leaf 2753678) (.leaf 1104643870) (.leaf 617089813) (.leaf 3725070915) (.leaf 18355060) .empty .empty .empty))
    (.node
      (.node (.leaf 3177971944) (.leaf 3723995265) (.leaf 2561200230) (.leaf 2356355742) (.leaf 1982636647) .empty .empty .empty)
      (.node (.leaf 421568582) (.leaf 57546638) (.leaf 2722975955) (.leaf 956471309) (.leaf 71609102) .empty .empty .empty)
      (.node (.leaf 140293782) (.leaf 3243464973) (.leaf 3804605640) (.leaf 2697032100) (.leaf 2234486265) .empty .empty .empty)
      (.node (.leaf 2771584434) (.leaf 1393683520) (.leaf 2999486474) (.leaf 1612724416) (.leaf 2440106012) .empty .empty .empty)
      (.node (.leaf 2164345313) (.leaf 3590013651) (.leaf 1330254304) (.leaf 346186062) (.leaf 1066278433) .empty .empty .empty)
      (.node (.leaf 2964677956) (.leaf 2630164540) (.leaf 3697346046) (.leaf 2895336065) (.leaf 1276792081) .empty .empty .empty)
      (.node (.leaf 1491476640) (.leaf 273527207) (.leaf 3064247057) (.leaf 459965955) (.leaf 2806034838) .empty .empty .empty)
      (.node (.leaf 135270416) (.leaf 428097910) (.leaf 1258893872) (.leaf 2990707471) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2820960264) (.leaf 1453884804) (.leaf 760137844) (.leaf 3502281288) (.leaf 2021714451) .empty .empty .empty)
      (.node (.leaf 193170383) (.leaf 1275301419) (.leaf 68266032) (.leaf 1246234624) (.leaf 2464444436) .empty .empty .empty)
      (.node (.leaf 1134278737) (.leaf 3557556897) (.leaf 658520596) (.leaf 430510649) (.leaf 1511465666) .empty .empty .empty)
      (.node (.leaf 337468451) (.leaf 610102574) (.leaf 1106577424) (.leaf 3360369495) (.leaf 1151872018) .empty .empty .empty)
      (.node (.leaf 592365334) (.leaf 2213331374) (.leaf 3176817221) (.leaf 1368003338) (.leaf 135636123) .empty .empty .empty)
      (.node (.leaf 1074181158) (.leaf 1407553571) (.leaf 1882207074) (.leaf 1888575662) (.leaf 1651314931) .empty .empty .empty)
      (.node (.leaf 3473252555) (.leaf 137403710) (.leaf 122532108) (.leaf 742995410) (.leaf 590939272) .empty .empty .empty)
      (.node (.leaf 185263395) (.leaf 2227367129) (.leaf 546096784) (.leaf 2722447874) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 19412294) (.leaf 3515198690) (.leaf 3466967060) (.leaf 812038808) (.leaf 4101768192) .empty .empty .empty)
      (.node (.leaf 403178598) (.leaf 54952070) (.leaf 2163745942) (.leaf 277351971) (.leaf 1804740389) .empty .empty .empty)
      (.node (.leaf 1275201712) (.leaf 1669680520) (.leaf 2688554251) (.leaf 1143277731) (.leaf 1962998027) .empty .empty .empty)
      (.node (.leaf 1954270072) (.leaf 1745277448) (.leaf 2643724568) (.leaf 87691864) (.leaf 3595314171) .empty .empty .empty)
      (.node (.leaf 3763502354) (.leaf 2361951561) (.leaf 1076101156) (.leaf 2319102507) (.leaf 250135620) .empty .empty .empty)
      (.node (.leaf 106693854) (.leaf 237389108) (.leaf 435325105) (.leaf 1300272291) (.leaf 1760492358) .empty .empty .empty)
      (.node (.leaf 68172041) (.leaf 1346763681) (.leaf 757760012) (.leaf 2029784209) (.leaf 3374664964) .empty .empty .empty)
      (.node (.leaf 1075982918) (.leaf 679483614) (.leaf 3280099840) (.leaf 745284794) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 218113600) (.leaf 2383371689) (.leaf 2214857179) (.leaf 46558260) (.leaf 2386822618) .empty .empty .empty)
      (.node (.leaf 593563906) (.leaf 3784937248) (.leaf 3289869496) (.leaf 423529629) (.leaf 50736416) .empty .empty .empty)
      (.node (.leaf 289508427) (.leaf 3827574810) (.leaf 1889213185) (.leaf 2754781720) (.leaf 1632502664) .empty .empty .empty)
      (.node (.leaf 593498224) (.leaf 190879594) (.leaf 76762181) (.leaf 321929367) (.leaf 2156146961) .empty .empty .empty)
      (.node (.leaf 2316042930) (.leaf 2083817381) (.leaf 2176332674) (.leaf 357082273) (.leaf 3088554249) .empty .empty .empty)
      (.node (.leaf 236517478) (.leaf 3296755928) (.leaf 1711502934) (.leaf 921338017) (.leaf 334508853) .empty .empty .empty)
      (.node (.leaf 739996200) (.leaf 388773234) (.leaf 184796434) (.leaf 2537827625) (.leaf 2206372162) .empty .empty .empty)
      (.node (.leaf 4052936769) (.leaf 1317956380) (.leaf 1788249189) (.leaf 488935677) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 395125468) (.leaf 2299302271) (.leaf 332679192) (.leaf 3059995217) (.leaf 1023422605) .empty .empty .empty)
      (.node (.leaf 3113534947) (.leaf 3296535077) (.leaf 1112176504) (.leaf 2330383882) (.leaf 2097874297) .empty .empty .empty)
      (.node (.leaf 1803432392) (.leaf 2372686880) (.leaf 20976236) (.leaf 48499296) (.leaf 135055960) .empty .empty .empty)
      (.node (.leaf 1464488416) (.leaf 1393194165) (.leaf 566705000) (.leaf 2236759075) (.leaf 1887813769) .empty .empty .empty)
      (.node (.leaf 236097549) (.leaf 1518553194) (.leaf 4167475394) (.leaf 1159711043) (.leaf 511842061) .empty .empty .empty)
      (.node (.leaf 708844560) (.leaf 546522160) (.leaf 1464374114) (.leaf 3834382515) (.leaf 1359787014) .empty .empty .empty)
      (.node (.leaf 1074135442) (.leaf 4058766025) (.leaf 2149095427) (.leaf 3553022977) (.leaf 168116522) .empty .empty .empty)
      (.node (.leaf 1266901368) (.leaf 2286462792) (.leaf 3002665978) (.leaf 159709369) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1622319762) (.leaf 799036425) (.leaf 2193830157) (.leaf 67131517) (.leaf 1298139649) .empty .empty .empty)
      (.node (.leaf 3860651484) (.leaf 3762453060) (.leaf 2349334598) (.leaf 2099857930) (.leaf 3088845362) .empty .empty .empty)
      (.node (.leaf 4030054414) (.leaf 1421436054) (.leaf 1082593450) (.leaf 1007697814) (.leaf 67910130) .empty .empty .empty)
      (.node (.leaf 1780621769) (.leaf 276832157) (.leaf 2421548470) (.leaf 4124118592) (.leaf 2995790185) .empty .empty .empty)
      (.node (.leaf 528496934) (.leaf 3164050436) (.leaf 2808111200) (.leaf 86501514) (.leaf 1327205639) .empty .empty .empty)
      (.node (.leaf 2181558979) (.leaf 269829453) (.leaf 473991557) (.leaf 135732308) (.leaf 3296850985) .empty .empty .empty)
      (.node (.leaf 3490241664) (.leaf 36815088) (.leaf 622179842) (.leaf 836493391) (.leaf 1376880109) .empty .empty .empty)
      (.node (.leaf 3514693122) (.leaf 1953809473) (.leaf 817975350) (.leaf 3492808610) .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3647280801) (.leaf 2753130603) (.leaf 2117572139) (.leaf 3322948949) (.leaf 1057798534) .empty .empty .empty)
      (.node (.leaf 1384148015) (.leaf 3549702240) (.leaf 869778560) (.leaf 3592673208) (.leaf 120181716) .empty .empty .empty)
      (.node (.leaf 1376823568) (.leaf 945055743) (.leaf 1941084576) (.leaf 4060219106) (.leaf 3273509642) .empty .empty .empty)
      (.node (.leaf 1785994940) (.leaf 1342365939) (.leaf 278328897) (.leaf 836588652) (.leaf 2680973) .empty .empty .empty)
      (.node (.leaf 543458106) (.leaf 1241650192) (.leaf 2097152016) (.leaf 404171444) (.leaf 2165063880) .empty .empty .empty)
      (.node (.leaf 2537361686) (.leaf 2227602124) (.leaf 3257421609) (.leaf 2660336694) (.leaf 2627284053) .empty .empty .empty)
      (.node (.leaf 889332104) (.leaf 3171184652) (.leaf 1447363441) (.leaf 2496439109) (.leaf 4192497958) .empty .empty .empty)
      (.node (.leaf 67961973) (.leaf 4134555714) (.leaf 1211269636) (.leaf 1578239236) .empty .empty .empty .empty)))

theorem tree_10_07_zero : tree_10_07.getBit 0 = true := by decide +kernel
theorem tree_10_07_cov : allCoverEven tree_10_07 10 10009 5000 0 = true := by decide +kernel

def stages_10 : List (Nat × List (Nat × Word32Tree)) :=
  [
    (1023063450659, [(10037, tree_10_00), (10099, tree_10_01), (10093, tree_10_02)]),
    (1023276028529, [(10079, tree_10_03), (10091, tree_10_04), (10061, tree_10_05)]),
    (106405679, [(10631, tree_10_06), (10009, tree_10_07)])
  ]

theorem pass_10_ok : stagedTreeSieve stages_10 9999 = [10, 11] := by decide +kernel

end SuranyiSieve
