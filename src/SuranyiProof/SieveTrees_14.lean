module

public import SuranyiProof.SieveDefs
import SuranyiProof.SieveTrees_13

@[expose] public section

namespace SuranyiSieve

def tree_14_00 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 2164352331) (.leaf 176586948) (.leaf 180264) (.leaf 3381710982) (.leaf 2489525573) (.leaf 210797632) .empty .empty)
      (.node (.leaf 2815627126) (.leaf 2901708812) (.leaf 2328519856) (.leaf 371474525) (.leaf 1771455805) (.leaf 1337283981) .empty .empty)
      (.node (.leaf 745620385) (.leaf 479701248) (.leaf 389039176) (.leaf 3861565705) (.leaf 3251135891) (.leaf 1974095946) .empty .empty)
      (.node (.leaf 1007158863) (.leaf 4094653286) (.leaf 1257964169) (.leaf 2437810251) (.leaf 2184692740) (.leaf 1510004818) .empty .empty)
      (.node (.leaf 2866940422) (.leaf 3777472675) (.leaf 3524806457) (.leaf 278143523) (.leaf 2386831404) .empty .empty .empty)
      (.node (.leaf 1120666629) (.leaf 465933504) (.leaf 1124362525) (.leaf 2386199810) (.leaf 1120033217) .empty .empty .empty)
      (.node (.leaf 3498680391) (.leaf 2596154776) (.leaf 18707398) (.leaf 213932219) (.leaf 1244528916) .empty .empty .empty)
      (.node (.leaf 620105728) (.leaf 1787954837) (.leaf 545821240) (.leaf 2981107654) (.leaf 576389698) .empty .empty .empty))
    (.node
      (.node (.leaf 637650194) (.leaf 3585229125) (.leaf 3669303746) (.leaf 77244478) (.leaf 1178243091) (.leaf 1074805208) .empty .empty)
      (.node (.leaf 3057975303) (.leaf 2344796263) (.leaf 3230151369) (.leaf 4207032565) (.leaf 297935894) (.leaf 185536980) .empty .empty)
      (.node (.leaf 2216307991) (.leaf 3351250320) (.leaf 2956990475) (.leaf 3463055037) (.leaf 2626996738) (.leaf 1095344850) .empty .empty)
      (.node (.leaf 147074704) (.leaf 217455570) (.leaf 1645478574) (.leaf 342542798) (.leaf 74035073) (.leaf 29757696) .empty .empty)
      (.node (.leaf 1411782673) (.leaf 647578637) (.leaf 705825210) (.leaf 496045520) (.leaf 396080509) .empty .empty .empty)
      (.node (.leaf 413184142) (.leaf 39758852) (.leaf 3785363874) (.leaf 3425521290) (.leaf 3272412978) .empty .empty .empty)
      (.node (.leaf 2015429674) (.leaf 3909452107) (.leaf 2775629872) (.leaf 3954351187) (.leaf 1139565480) .empty .empty .empty)
      (.node (.leaf 3776123416) (.leaf 29913420) (.leaf 4067083329) (.leaf 1854943265) (.leaf 3332384655) .empty .empty .empty))
    (.node
      (.node (.leaf 1831491960) (.leaf 1309471305) (.leaf 3513757803) (.leaf 1076461740) (.leaf 784536719) (.leaf 2248208587) .empty .empty)
      (.node (.leaf 1386882582) (.leaf 2566717206) (.leaf 806436055) (.leaf 3735308306) (.leaf 4057653286) (.leaf 88420440) .empty .empty)
      (.node (.leaf 488319071) (.leaf 2539917141) (.leaf 809894945) (.leaf 2684432081) (.leaf 1232300252) (.leaf 2487421949) .empty .empty)
      (.node (.leaf 2199016544) (.leaf 1328294410) (.leaf 21652912) (.leaf 52377760) (.leaf 1619772839) .empty .empty .empty)
      (.node (.leaf 3701024262) (.leaf 1325441068) (.leaf 540551727) (.leaf 1141803635) (.leaf 920912515) .empty .empty .empty)
      (.node (.leaf 127541986) (.leaf 3356292282) (.leaf 337784195) (.leaf 2428649897) (.leaf 2495864978) .empty .empty .empty)
      (.node (.leaf 289938257) (.leaf 2988469546) (.leaf 419452452) (.leaf 81580112) (.leaf 3364882445) .empty .empty .empty)
      (.node (.leaf 52021312) (.leaf 10551336) (.leaf 1580483816) (.leaf 4092068251) (.leaf 877162514) .empty .empty .empty))
    (.node
      (.node (.leaf 3851845741) (.leaf 1203659541) (.leaf 2183561389) (.leaf 3300634884) (.leaf 2852224926) (.leaf 2297733149) .empty .empty)
      (.node (.leaf 3028428844) (.leaf 4266135397) (.leaf 2557055105) (.leaf 894005840) (.leaf 16937576) (.leaf 3787559435) .empty .empty)
      (.node (.leaf 1757169282) (.leaf 2582355041) (.leaf 3337881602) (.leaf 842959043) (.leaf 1781008385) (.leaf 1786066504) .empty .empty)
      (.node (.leaf 3658061237) (.leaf 4015030422) (.leaf 1342180857) (.leaf 712598549) (.leaf 1079830596) .empty .empty .empty)
      (.node (.leaf 106606599) (.leaf 71666332) (.leaf 2576370434) (.leaf 1284411996) (.leaf 1186919027) .empty .empty .empty)
      (.node (.leaf 3917616813) (.leaf 3612675850) (.leaf 1233292580) (.leaf 961872296) (.leaf 219243429) .empty .empty .empty)
      (.node (.leaf 2734112008) (.leaf 1614254502) (.leaf 3211700481) (.leaf 196656840) (.leaf 444663533) .empty .empty .empty)
      (.node (.leaf 3506990387) (.leaf 84431494) (.leaf 991010818) (.leaf 162030400) (.leaf 3764408337) .empty .empty .empty))
    (.node
      (.node (.leaf 16786873) (.leaf 1871200846) (.leaf 1171108417) (.leaf 327433877) (.leaf 1212080168) (.leaf 2558970262) .empty .empty)
      (.node (.leaf 4112629910) (.leaf 429412384) (.leaf 1242335427) (.leaf 1444946790) (.leaf 1872055) (.leaf 3424329789) .empty .empty)
      (.node (.leaf 66269396) (.leaf 13637152) (.leaf 587220496) (.leaf 2785805377) (.leaf 939952288) (.leaf 2225029773) .empty .empty)
      (.node (.leaf 3705678547) (.leaf 1544904836) (.leaf 1745506968) (.leaf 1505073462) (.leaf 37617927) .empty .empty .empty)
      (.node (.leaf 2689213034) (.leaf 383812736) (.leaf 426545606) (.leaf 3523595264) (.leaf 669515780) .empty .empty .empty)
      (.node (.leaf 1146450072) (.leaf 1966056464) (.leaf 2550215236) (.leaf 2635140201) (.leaf 675813676) .empty .empty .empty)
      (.node (.leaf 286179619) (.leaf 432620416) (.leaf 2186211382) (.leaf 1225523209) (.leaf 335238708) .empty .empty .empty)
      (.node (.leaf 1244230151) (.leaf 3782314132) (.leaf 256471118) (.leaf 461674360) (.leaf 8479939) .empty .empty .empty))
    (.node
      (.node (.leaf 1344056645) (.leaf 170656865) (.leaf 232885065) (.leaf 2191989252) (.leaf 3222987296) (.leaf 3965908067) .empty .empty)
      (.node (.leaf 3391687898) (.leaf 2208661528) (.leaf 940191954) (.leaf 1398329424) (.leaf 3469493691) (.leaf 3897082651) .empty .empty)
      (.node (.leaf 1142047744) (.leaf 2847609122) (.leaf 2536536854) (.leaf 1281969478) (.leaf 587894864) (.leaf 170007372) .empty .empty)
      (.node (.leaf 1174941822) (.leaf 4052435432) (.leaf 236402721) (.leaf 3296790060) (.leaf 2731088117) .empty .empty .empty)
      (.node (.leaf 541510201) (.leaf 25239392) (.leaf 273306475) (.leaf 1104450962) (.leaf 2567867403) .empty .empty .empty)
      (.node (.leaf 1290184023) (.leaf 3063832120) (.leaf 721367439) (.leaf 1343101058) (.leaf 344219653) .empty .empty .empty)
      (.node (.leaf 1182384162) (.leaf 3682664646) (.leaf 2349846234) (.leaf 761999968) (.leaf 58810700) .empty .empty .empty)
      (.node (.leaf 4137080373) (.leaf 3626527873) (.leaf 2360653094) (.leaf 764688408) (.leaf 2695771461) .empty .empty .empty))
    (.node
      (.node (.leaf 1375945220) (.leaf 310437649) (.leaf 1275870274) (.leaf 189002657) (.leaf 1477069405) (.leaf 371459122) .empty .empty)
      (.node (.leaf 2759428456) (.leaf 2800161560) (.leaf 441266597) (.leaf 3434766340) (.leaf 2356748436) (.leaf 335710468) .empty .empty)
      (.node (.leaf 1272800518) (.leaf 864308846) (.leaf 2478677987) (.leaf 1054319220) (.leaf 1631322309) (.leaf 3995225376) .empty .empty)
      (.node (.leaf 85015777) (.leaf 419797740) (.leaf 2550696198) (.leaf 3272133898) (.leaf 2775990400) .empty .empty .empty)
      (.node (.leaf 884495385) (.leaf 1238106705) (.leaf 1503419833) (.leaf 2540312680) (.leaf 1352327557) .empty .empty .empty)
      (.node (.leaf 1675930038) (.leaf 3369673812) (.leaf 1162033265) (.leaf 1043375696) (.leaf 268575029) .empty .empty .empty)
      (.node (.leaf 942706595) (.leaf 3242954887) (.leaf 1150376512) (.leaf 323477970) (.leaf 1487986980) .empty .empty .empty)
      (.node (.leaf 3437449385) (.leaf 4050448256) (.leaf 2455402532) (.leaf 2708029989) (.leaf 674247298) .empty .empty .empty))
    (.node
      (.node (.leaf 1344012301) (.leaf 1635881376) (.leaf 3791849538) (.leaf 406017466) (.leaf 1083707570) (.leaf 1393573092) .empty .empty)
      (.node (.leaf 705758620) (.leaf 857927830) (.leaf 625544320) (.leaf 1419381566) (.leaf 850493505) (.leaf 167904522) .empty .empty)
      (.node (.leaf 1273523364) (.leaf 2718067986) (.leaf 301638167) (.leaf 1242049216) (.leaf 27554758) (.leaf 2236978338) .empty .empty)
      (.node (.leaf 2039649988) (.leaf 2577455153) (.leaf 710935568) (.leaf 2535084049) (.leaf 4015569664) .empty .empty .empty)
      (.node (.leaf 1588725259) (.leaf 3221308166) (.leaf 2181059848) (.leaf 2886058217) (.leaf 481821682) .empty .empty .empty)
      (.node (.leaf 2274740432) (.leaf 375472952) (.leaf 38809939) (.leaf 1088463924) (.leaf 3365598088) .empty .empty .empty)
      (.node (.leaf 957918284) (.leaf 1025808921) (.leaf 324737092) (.leaf 545487531) (.leaf 652009677) .empty .empty .empty)
      (.node (.leaf 1769339975) (.leaf 176712035) (.leaf 729334433) (.leaf 3568638680) (.leaf 3397425312) .empty .empty .empty)))

theorem tree_14_00_zero : tree_14_00.getBit 0 = true := by decide +kernel
theorem tree_14_00_cov : allCoverEven tree_14_00 14 11069 5528 0 = true := by decide +kernel

def tree_14_01 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 156033187) (.leaf 604250347) (.leaf 2357292715) (.leaf 891818080) (.leaf 2255268041) (.leaf 4227858961) .empty .empty)
      (.node (.leaf 3944377620) (.leaf 2250117345) (.leaf 1418691992) (.leaf 138732306) (.leaf 3838107173) (.leaf 540455334) .empty .empty)
      (.node (.leaf 1078813013) (.leaf 858227456) (.leaf 2307932377) (.leaf 2986634552) (.leaf 812939331) (.leaf 2535917356) .empty .empty)
      (.node (.leaf 109791248) (.leaf 1850164489) (.leaf 1076400688) (.leaf 432199041) (.leaf 2294352677) (.leaf 1669941382) .empty .empty)
      (.node (.leaf 1082610508) (.leaf 29496675) (.leaf 2639272112) (.leaf 1746788435) (.leaf 548173121) .empty .empty .empty)
      (.node (.leaf 2216297011) (.leaf 2319521056) (.leaf 2152765706) (.leaf 3859638053) (.leaf 3911557238) .empty .empty .empty)
      (.node (.leaf 8594703) (.leaf 274828304) (.leaf 836669634) (.leaf 536994023) (.leaf 542181390) .empty .empty .empty)
      (.node (.leaf 2756903047) (.leaf 721630560) (.leaf 1158680598) (.leaf 144916482) (.leaf 1642339921) .empty .empty .empty))
    (.node
      (.node (.leaf 2907834056) (.leaf 2907259723) (.leaf 2728995856) (.leaf 1099829281) (.leaf 2376616282) (.leaf 2359683684) .empty .empty)
      (.node (.leaf 2400743664) (.leaf 268768322) (.leaf 1841372384) (.leaf 103458945) (.leaf 1695687755) (.leaf 3225440144) .empty .empty)
      (.node (.leaf 1281128608) (.leaf 1887506163) (.leaf 911839190) (.leaf 6817938) (.leaf 644877890) (.leaf 851511618) .empty .empty)
      (.node (.leaf 1835421384) (.leaf 3897067653) (.leaf 169875160) (.leaf 2709863663) (.leaf 1648676168) (.leaf 345825107) .empty .empty)
      (.node (.leaf 228869544) (.leaf 1883840404) (.leaf 135029098) (.leaf 625378204) (.leaf 537173941) .empty .empty .empty)
      (.node (.leaf 235037050) (.leaf 2269524835) (.leaf 1141251252) (.leaf 69407588) (.leaf 972034524) .empty .empty .empty)
      (.node (.leaf 2479121232) (.leaf 3322753210) (.leaf 1684079011) (.leaf 2185396968) (.leaf 3079190616) .empty .empty .empty)
      (.node (.leaf 2193326347) (.leaf 2684584852) (.leaf 3577827848) (.leaf 2337456147) (.leaf 4061200677) .empty .empty .empty))
    (.node
      (.node (.leaf 3827352264) (.leaf 2344297770) (.leaf 470452240) (.leaf 483505860) (.leaf 1748715780) (.leaf 1006671808) .empty .empty)
      (.node (.leaf 2386879780) (.leaf 473043815) (.leaf 1715106059) (.leaf 1615597902) (.leaf 2485094666) (.leaf 1186779616) .empty .empty)
      (.node (.leaf 345042636) (.leaf 614903896) (.leaf 3423263429) (.leaf 2757436266) (.leaf 223352100) (.leaf 419074921) .empty .empty)
      (.node (.leaf 12997130) (.leaf 1914765888) (.leaf 1794419) (.leaf 1309843954) (.leaf 272914437) (.leaf 37761) .empty .empty)
      (.node (.leaf 551520833) (.leaf 4275837466) (.leaf 1157500255) (.leaf 138644086) (.leaf 3431028454) .empty .empty .empty)
      (.node (.leaf 53760168) (.leaf 1075974677) (.leaf 3099361310) (.leaf 2645827620) (.leaf 404769386) .empty .empty .empty)
      (.node (.leaf 233536531) (.leaf 2149211919) (.leaf 1705009408) (.leaf 676448411) (.leaf 3394060610) .empty .empty .empty)
      (.node (.leaf 1998271372) (.leaf 1386748364) (.leaf 610410768) (.leaf 2846919956) (.leaf 1350647972) .empty .empty .empty))
    (.node
      (.node (.leaf 3644872480) (.leaf 1830289575) (.leaf 3321122050) (.leaf 172393188) (.leaf 1735431948) (.leaf 788792610) .empty .empty)
      (.node (.leaf 277612626) (.leaf 2658566738) (.leaf 1411771664) (.leaf 3562081568) (.leaf 2859537586) (.leaf 360395085) .empty .empty)
      (.node (.leaf 2013936739) (.leaf 220498050) (.leaf 338430044) (.leaf 1558352772) (.leaf 874538027) (.leaf 647915803) .empty .empty)
      (.node (.leaf 3850633233) (.leaf 1556131977) (.leaf 423084034) (.leaf 2429258124) (.leaf 706060434) .empty .empty .empty)
      (.node (.leaf 622768217) (.leaf 3489939037) (.leaf 1125832651) (.leaf 170500157) (.leaf 3292636785) .empty .empty .empty)
      (.node (.leaf 3265269768) (.leaf 3793540433) (.leaf 2047870452) (.leaf 3825381431) (.leaf 2222035734) .empty .empty .empty)
      (.node (.leaf 1174815123) (.leaf 2494394567) (.leaf 694695900) (.leaf 1074917667) (.leaf 1346007662) .empty .empty .empty)
      (.node (.leaf 1380237472) (.leaf 1210475535) (.leaf 1853027759) (.leaf 965857895) (.leaf 35014161) .empty .empty .empty))
    (.node
      (.node (.leaf 1377206552) (.leaf 2052101163) (.leaf 1629508358) (.leaf 1231553938) (.leaf 688433340) (.leaf 680563736) .empty .empty)
      (.node (.leaf 75548800) (.leaf 1308882944) (.leaf 1347084299) (.leaf 1461907028) (.leaf 2876752545) (.leaf 1078251744) .empty .empty)
      (.node (.leaf 1074890940) (.leaf 1092752733) (.leaf 1141236016) (.leaf 44052744) (.leaf 3003192166) (.leaf 1963006947) .empty .empty)
      (.node (.leaf 620860057) (.leaf 147497573) (.leaf 943883328) (.leaf 2377961193) (.leaf 1989328317) .empty .empty .empty)
      (.node (.leaf 2157593392) (.leaf 2255259533) (.leaf 2716210620) (.leaf 1096426803) (.leaf 3306299527) .empty .empty .empty)
      (.node (.leaf 2709681245) (.leaf 421293650) (.leaf 2526059289) (.leaf 3373301317) (.leaf 852042513) .empty .empty .empty)
      (.node (.leaf 3777799445) (.leaf 289467569) (.leaf 3274023425) (.leaf 3432654547) (.leaf 2166966799) .empty .empty .empty)
      (.node (.leaf 622118062) (.leaf 716669742) (.leaf 113906181) (.leaf 2672255312) (.leaf 722206848) .empty .empty .empty))
    (.node
      (.node (.leaf 971818504) (.leaf 2677018144) (.leaf 3845136523) (.leaf 2695118376) (.leaf 276302878) (.leaf 3558186249) .empty .empty)
      (.node (.leaf 2157563469) (.leaf 2374290119) (.leaf 4095809603) (.leaf 3994019176) (.leaf 295609499) (.leaf 1376913921) .empty .empty)
      (.node (.leaf 201564881) (.leaf 2946663320) (.leaf 142779187) (.leaf 313090637) (.leaf 17904881) (.leaf 499221908) .empty .empty)
      (.node (.leaf 332439138) (.leaf 493948246) (.leaf 2042742282) (.leaf 686963712) (.leaf 4116104217) .empty .empty .empty)
      (.node (.leaf 1125177865) (.leaf 134565251) (.leaf 67716385) (.leaf 1009055074) (.leaf 951105120) .empty .empty .empty)
      (.node (.leaf 772018217) (.leaf 1520194052) (.leaf 923147289) (.leaf 2281805044) (.leaf 2202441327) .empty .empty .empty)
      (.node (.leaf 130092548) (.leaf 1814118576) (.leaf 2431336524) (.leaf 2385013361) (.leaf 547809304) .empty .empty .empty)
      (.node (.leaf 2847300996) (.leaf 3808929314) (.leaf 215835162) (.leaf 16319777) (.leaf 3071160544) .empty .empty .empty))
    (.node
      (.node (.leaf 587746900) (.leaf 1839236) (.leaf 337251200) (.leaf 4028304571) (.leaf 1315971720) (.leaf 1293197968) .empty .empty)
      (.node (.leaf 2228304036) (.leaf 2695403002) (.leaf 822165630) (.leaf 2176979979) (.leaf 597759180) (.leaf 3285262694) .empty .empty)
      (.node (.leaf 95587111) (.leaf 1110977216) (.leaf 1818267797) (.leaf 2031666036) (.leaf 1063289480) (.leaf 1814371762) .empty .empty)
      (.node (.leaf 269771201) (.leaf 677630724) (.leaf 2197050752) (.leaf 1309675024) (.leaf 3143979347) .empty .empty .empty)
      (.node (.leaf 2967124307) (.leaf 2053250520) (.leaf 2222145677) (.leaf 1880240017) (.leaf 2158721558) .empty .empty .empty)
      (.node (.leaf 3016320024) (.leaf 1796807825) (.leaf 1007915520) (.leaf 3414729792) (.leaf 285247635) .empty .empty .empty)
      (.node (.leaf 1476584744) (.leaf 70438368) (.leaf 3392766377) (.leaf 1923656507) (.leaf 2642647043) .empty .empty .empty)
      (.node (.leaf 1682204735) (.leaf 1091964786) (.leaf 154283303) (.leaf 286389556) (.leaf 1110713878) .empty .empty .empty))
    (.node
      (.node (.leaf 1082230316) (.leaf 2590034984) (.leaf 609487696) (.leaf 1144362060) (.leaf 1997332515) (.leaf 89343835) .empty .empty)
      (.node (.leaf 1076990800) (.leaf 3764763163) (.leaf 347187516) (.leaf 3809309959) (.leaf 2653097089) (.leaf 3354990355) .empty .empty)
      (.node (.leaf 203983978) (.leaf 2683340213) (.leaf 220721239) (.leaf 268768576) (.leaf 337814548) (.leaf 301045766) .empty .empty)
      (.node (.leaf 788555808) (.leaf 2422756563) (.leaf 3607397535) (.leaf 1939390758) (.leaf 76116289) .empty .empty .empty)
      (.node (.leaf 4144543025) (.leaf 1429736587) (.leaf 1237854241) (.leaf 891950006) (.leaf 939765596) .empty .empty .empty)
      (.node (.leaf 3556251726) (.leaf 3250596012) (.leaf 2152063184) (.leaf 1116492322) (.leaf 2160365760) .empty .empty .empty)
      (.node (.leaf 51430500) (.leaf 2162432600) (.leaf 1644292813) (.leaf 759763972) (.leaf 1646984782) .empty .empty .empty)
      (.node (.leaf 2164395009) (.leaf 2298940930) (.leaf 2184711999) (.leaf 39452941) (.leaf 350037300) .empty .empty .empty)))

theorem tree_14_01_zero : tree_14_01.getBit 0 = true := by decide +kernel
theorem tree_14_01_cov : allCoverEven tree_14_01 14 11093 5540 0 = true := by decide +kernel

def tree_14_02 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 1510799761) (.leaf 1925244996) (.leaf 1783707120) (.leaf 16810094) (.leaf 357187654) (.leaf 1897847119) .empty .empty)
      (.node (.leaf 1115605696) (.leaf 2993768760) (.leaf 1293492362) (.leaf 777339180) (.leaf 1178337332) (.leaf 1495353534) .empty .empty)
      (.node (.leaf 1035614360) (.leaf 78668685) (.leaf 604455433) (.leaf 446747299) (.leaf 2190287387) (.leaf 2749308689) .empty .empty)
      (.node (.leaf 3311948163) (.leaf 33559533) (.leaf 1161300033) (.leaf 1928011191) (.leaf 852072740) (.leaf 812667152) .empty .empty)
      (.node (.leaf 2324416726) (.leaf 1335100980) (.leaf 2361396537) (.leaf 643041700) (.leaf 3226557209) .empty .empty .empty)
      (.node (.leaf 1287787772) (.leaf 201134) (.leaf 2572618140) (.leaf 1176649650) (.leaf 2372520448) .empty .empty .empty)
      (.node (.leaf 1796448290) (.leaf 437572138) (.leaf 1793368327) (.leaf 667549744) (.leaf 682479762) .empty .empty .empty)
      (.node (.leaf 3575794431) (.leaf 1202266115) (.leaf 3634200896) (.leaf 470375572) (.leaf 2408173646) .empty .empty .empty))
    (.node
      (.node (.leaf 2443989033) (.leaf 2607023040) (.leaf 772162118) (.leaf 1777116180) (.leaf 1106932754) (.leaf 1635354251) .empty .empty)
      (.node (.leaf 2169096892) (.leaf 200044573) (.leaf 356755) (.leaf 1459619987) (.leaf 3694501362) (.leaf 2214697346) .empty .empty)
      (.node (.leaf 4119102980) (.leaf 2869764712) (.leaf 171079733) (.leaf 206296364) (.leaf 878052161) (.leaf 2579416577) .empty .empty)
      (.node (.leaf 3966783696) (.leaf 2957256802) (.leaf 1191839375) (.leaf 2819762789) (.leaf 2885796103) (.leaf 1159840018) .empty .empty)
      (.node (.leaf 3443181994) (.leaf 403730650) (.leaf 67540379) (.leaf 1411953841) (.leaf 776946865) .empty .empty .empty)
      (.node (.leaf 163810475) (.leaf 33696173) (.leaf 3664321024) (.leaf 2624347296) (.leaf 2248383654) .empty .empty .empty)
      (.node (.leaf 1304993146) (.leaf 1629888770) (.leaf 689337155) (.leaf 2724255179) (.leaf 3139619623) .empty .empty .empty)
      (.node (.leaf 881608792) (.leaf 1108878144) (.leaf 1760888461) (.leaf 2916770194) (.leaf 841296592) .empty .empty .empty))
    (.node
      (.node (.leaf 576637024) (.leaf 416182410) (.leaf 512516864) (.leaf 1478759716) (.leaf 1972454992) (.leaf 1447812418) .empty .empty)
      (.node (.leaf 1114232456) (.leaf 36742338) (.leaf 841224272) (.leaf 43319589) (.leaf 1075194652) (.leaf 1613239720) .empty .empty)
      (.node (.leaf 4336844) (.leaf 2771475220) (.leaf 93884769) (.leaf 294784450) (.leaf 812677144) (.leaf 3837919390) .empty .empty)
      (.node (.leaf 3320348676) (.leaf 2419630480) (.leaf 2751603194) (.leaf 2645965860) (.leaf 1140758298) .empty .empty .empty)
      (.node (.leaf 3093487616) (.leaf 3794201866) (.leaf 2751805191) (.leaf 1682704506) (.leaf 927013362) .empty .empty .empty)
      (.node (.leaf 230172712) (.leaf 2755555360) (.leaf 150184321) (.leaf 537328913) (.leaf 3239162999) .empty .empty .empty)
      (.node (.leaf 1763719012) (.leaf 1398307523) (.leaf 538464778) (.leaf 62335126) (.leaf 4193334718) .empty .empty .empty)
      (.node (.leaf 1179658072) (.leaf 3770158441) (.leaf 1179959649) (.leaf 923644008) (.leaf 338211888) .empty .empty .empty))
    (.node
      (.node (.leaf 3569717504) (.leaf 172095492) (.leaf 1275109120) (.leaf 3519493697) (.leaf 558966411) (.leaf 2602889898) .empty .empty)
      (.node (.leaf 1113605493) (.leaf 2485242072) (.leaf 1358629931) (.leaf 1085313409) (.leaf 2390304801) (.leaf 2340558948) .empty .empty)
      (.node (.leaf 2447412993) (.leaf 3965946981) (.leaf 1726780970) (.leaf 339754150) (.leaf 4059878575) (.leaf 3319845409) .empty .empty)
      (.node (.leaf 1988422551) (.leaf 2366649603) (.leaf 26705936) (.leaf 1285869293) (.leaf 805339673) .empty .empty .empty)
      (.node (.leaf 3468741723) (.leaf 638592558) (.leaf 74257156) (.leaf 146161195) (.leaf 17409039) .empty .empty .empty)
      (.node (.leaf 1929734228) (.leaf 1750114569) (.leaf 2157996584) (.leaf 2393485336) (.leaf 413024357) .empty .empty .empty)
      (.node (.leaf 3853095308) (.leaf 4193959936) (.leaf 1074847828) (.leaf 2596561612) (.leaf 2080395431) .empty .empty .empty)
      (.node (.leaf 3533705776) (.leaf 537348320) (.leaf 840213824) (.leaf 1007062478) (.leaf 1190073673) .empty .empty .empty))
    (.node
      (.node (.leaf 2900627752) (.leaf 1300818202) (.leaf 553668368) (.leaf 2235626505) (.leaf 1148665875) (.leaf 2454243161) .empty .empty)
      (.node (.leaf 1362157614) (.leaf 2753727756) (.leaf 872813728) (.leaf 4176087315) (.leaf 3523346953) (.leaf 497614928) .empty .empty)
      (.node (.leaf 399534432) (.leaf 2168012813) (.leaf 2738054414) (.leaf 3898955163) (.leaf 101857568) (.leaf 1288570543) .empty .empty)
      (.node (.leaf 321096741) (.leaf 585175329) (.leaf 181832895) (.leaf 1187662424) (.leaf 135988326) .empty .empty .empty)
      (.node (.leaf 1305895697) (.leaf 2223779976) (.leaf 2495929600) (.leaf 2212692625) (.leaf 588176933) .empty .empty .empty)
      (.node (.leaf 3289346342) (.leaf 2959220230) (.leaf 1344537350) (.leaf 1765605466) (.leaf 610815368) .empty .empty .empty)
      (.node (.leaf 1115961903) (.leaf 1217572838) (.leaf 15750492) (.leaf 561983430) (.leaf 626069507) .empty .empty .empty)
      (.node (.leaf 394272768) (.leaf 955306112) (.leaf 471046732) (.leaf 3947431009) (.leaf 58987385) .empty .empty .empty))
    (.node
      (.node (.leaf 3100174820) (.leaf 3363837826) (.leaf 2349015552) (.leaf 691561344) (.leaf 4257218592) (.leaf 3561783693) .empty .empty)
      (.node (.leaf 851928119) (.leaf 426849896) (.leaf 260579382) (.leaf 307495329) (.leaf 2289383751) (.leaf 31196866) .empty .empty)
      (.node (.leaf 1154096148) (.leaf 2875791330) (.leaf 164257398) (.leaf 3408204672) (.leaf 3548574657) (.leaf 2277277865) .empty .empty)
      (.node (.leaf 772932105) (.leaf 403442050) (.leaf 2533876868) (.leaf 707445829) (.leaf 2868986002) .empty .empty .empty)
      (.node (.leaf 3621241892) (.leaf 3245510810) (.leaf 485778195) (.leaf 3845201943) (.leaf 2861173045) .empty .empty .empty)
      (.node (.leaf 25111119) (.leaf 2419343366) (.leaf 856081178) (.leaf 3491091983) (.leaf 2713611527) .empty .empty .empty)
      (.node (.leaf 4126548035) (.leaf 690035811) (.leaf 20155182) (.leaf 2061582354) (.leaf 109807856) .empty .empty .empty)
      (.node (.leaf 2706165258) (.leaf 393287986) (.leaf 3860462937) (.leaf 3163450834) (.leaf 3225557193) .empty .empty .empty))
    (.node
      (.node (.leaf 1480939077) (.leaf 2445548746) (.leaf 3464253945) (.leaf 3351815297) (.leaf 766217809) (.leaf 1028663778) .empty .empty)
      (.node (.leaf 4180811977) (.leaf 4539147) (.leaf 2638386600) (.leaf 419460420) (.leaf 2379162443) (.leaf 1633985583) .empty .empty)
      (.node (.leaf 2045851459) (.leaf 1477555720) (.leaf 4066663178) (.leaf 2447709628) (.leaf 453462355) (.leaf 2182169537) .empty .empty)
      (.node (.leaf 583528535) (.leaf 78921936) (.leaf 142755825) (.leaf 2058366016) (.leaf 573703172) .empty .empty .empty)
      (.node (.leaf 4040473684) (.leaf 1217094413) (.leaf 1995429445) (.leaf 729896480) (.leaf 185729800) .empty .empty .empty)
      (.node (.leaf 71031428) (.leaf 1479546466) (.leaf 193628265) (.leaf 2218342669) (.leaf 598369119) .empty .empty .empty)
      (.node (.leaf 1412696093) (.leaf 15812921) (.leaf 1634977315) (.leaf 102953472) (.leaf 1887844384) .empty .empty .empty)
      (.node (.leaf 3397682784) (.leaf 865760072) (.leaf 1045308488) (.leaf 583747676) (.leaf 4249654288) .empty .empty .empty))
    (.node
      (.node (.leaf 605593780) (.leaf 655892611) (.leaf 1173770282) (.leaf 3558809983) (.leaf 168110912) (.leaf 1774516568) .empty .empty)
      (.node (.leaf 565254134) (.leaf 1191839170) (.leaf 949174433) (.leaf 947142864) (.leaf 306184216) (.leaf 2005538086) .empty .empty)
      (.node (.leaf 420741613) (.leaf 2730504899) (.leaf 774308249) (.leaf 2167197772) (.leaf 1510540141) (.leaf 1995261572) .empty .empty)
      (.node (.leaf 3384361480) (.leaf 3394306312) (.leaf 1303983968) (.leaf 1627963668) (.leaf 2554307088) .empty .empty .empty)
      (.node (.leaf 3405841274) (.leaf 2173191829) (.leaf 925428853) (.leaf 692079816) (.leaf 2715871201) .empty .empty .empty)
      (.node (.leaf 2083447314) (.leaf 3536342280) (.leaf 1620654105) (.leaf 4060107863) (.leaf 84044677) .empty .empty .empty)
      (.node (.leaf 2335637783) (.leaf 4058122756) (.leaf 33885203) (.leaf 3491468904) (.leaf 278171208) .empty .empty .empty)
      (.node (.leaf 3412704918) (.leaf 2826077194) (.leaf 2745272332) (.leaf 2225111827) (.leaf 2974195896) .empty .empty .empty)))

theorem tree_14_02_zero : tree_14_02.getBit 0 = true := by decide +kernel
theorem tree_14_02_cov : allCoverEven tree_14_02 14 11071 5529 0 = true := by decide +kernel

def tree_14_03 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 509796993) (.leaf 2415958407) (.leaf 335749782) (.leaf 378211106) (.leaf 156279327) (.leaf 812688117) .empty .empty)
      (.node (.leaf 1749041646) (.leaf 2028065916) (.leaf 1874143688) (.leaf 959082515) (.leaf 828982222) (.leaf 1480658182) .empty .empty)
      (.node (.leaf 110625824) (.leaf 864641654) (.leaf 4064576273) (.leaf 2466519404) (.leaf 2687895961) (.leaf 1041469057) .empty .empty)
      (.node (.leaf 2181390528) (.leaf 1405634841) (.leaf 1116341280) (.leaf 4069689877) (.leaf 285867904) .empty .empty .empty)
      (.node (.leaf 1998590852) (.leaf 1317168849) (.leaf 145510530) (.leaf 3460983457) (.leaf 4078966945) .empty .empty .empty)
      (.node (.leaf 146141455) (.leaf 4053297443) (.leaf 155247045) (.leaf 1826414368) (.leaf 3488105714) .empty .empty .empty)
      (.node (.leaf 137175166) (.leaf 2219196945) (.leaf 274379530) (.leaf 1296252184) (.leaf 320178561) .empty .empty .empty)
      (.node (.leaf 290741279) (.leaf 3545409250) (.leaf 3237768101) (.leaf 981545172) (.leaf 246483559) .empty .empty .empty))
    (.node
      (.node (.leaf 3330539873) (.leaf 3838452512) (.leaf 209764975) (.leaf 857174658) (.leaf 1988631176) (.leaf 2550809082) .empty .empty)
      (.node (.leaf 1033020250) (.leaf 825514948) (.leaf 1107441860) (.leaf 2928194924) (.leaf 163676498) (.leaf 3759781581) .empty .empty)
      (.node (.leaf 42828801) (.leaf 22184609) (.leaf 1786135064) (.leaf 1110782738) (.leaf 3528725186) (.leaf 134770016) .empty .empty)
      (.node (.leaf 3548974155) (.leaf 1362259599) (.leaf 46946068) (.leaf 420896000) (.leaf 2051621174) .empty .empty .empty)
      (.node (.leaf 2989688120) (.leaf 2173969206) (.leaf 2485519148) (.leaf 735689232) (.leaf 2484630570) .empty .empty .empty)
      (.node (.leaf 2017540310) (.leaf 2965942981) (.leaf 1842185348) (.leaf 1127384016) (.leaf 3102091539) .empty .empty .empty)
      (.node (.leaf 542393102) (.leaf 1955126450) (.leaf 1194795352) (.leaf 256576512) (.leaf 1042822214) .empty .empty .empty)
      (.node (.leaf 1123365127) (.leaf 1587664266) (.leaf 2157057408) (.leaf 2365986617) (.leaf 2531525684) .empty .empty .empty))
    (.node
      (.node (.leaf 1217488084) (.leaf 2689110671) (.leaf 2033486058) (.leaf 1125089736) (.leaf 91312800) (.leaf 3997907249) .empty .empty)
      (.node (.leaf 151700687) (.leaf 568107632) (.leaf 1914842674) (.leaf 1105170754) (.leaf 1780877125) (.leaf 168350116) .empty .empty)
      (.node (.leaf 805307385) (.leaf 2203866332) (.leaf 1422210590) (.leaf 418775954) (.leaf 1478105866) (.leaf 3801386211) .empty .empty)
      (.node (.leaf 41035488) (.leaf 2735407349) (.leaf 619338145) (.leaf 3391129617) (.leaf 1557672194) .empty .empty .empty)
      (.node (.leaf 760754057) (.leaf 604125602) (.leaf 1578025701) (.leaf 816579716) (.leaf 1322616208) .empty .empty .empty)
      (.node (.leaf 650462738) (.leaf 1250031523) (.leaf 609987137) (.leaf 3291062019) (.leaf 2747963076) .empty .empty .empty)
      (.node (.leaf 2355984417) (.leaf 1493242934) (.leaf 1209162058) (.leaf 3293659186) (.leaf 645988418) .empty .empty .empty)
      (.node (.leaf 4969608) (.leaf 3049427857) (.leaf 2749672040) (.leaf 2163482802) (.leaf 135290659) .empty .empty .empty))
    (.node
      (.node (.leaf 441060628) (.leaf 2894137530) (.leaf 2878156856) (.leaf 281099331) (.leaf 2074903747) (.leaf 2573610125) .empty .empty)
      (.node (.leaf 518271906) (.leaf 295330516) (.leaf 75004289) (.leaf 1454650648) (.leaf 3290132739) (.leaf 2165658123) .empty .empty)
      (.node (.leaf 2271339648) (.leaf 505598622) (.leaf 697049772) (.leaf 1130630722) (.leaf 296807261) (.leaf 336076993) .empty .empty)
      (.node (.leaf 1771703344) (.leaf 160243946) (.leaf 1345044748) (.leaf 3902047142) (.leaf 78561282) .empty .empty .empty)
      (.node (.leaf 2047903044) (.leaf 1916813378) (.leaf 2189981202) (.leaf 2046927445) (.leaf 3000894627) .empty .empty .empty)
      (.node (.leaf 3393357042) (.leaf 1900823598) (.leaf 1574615573) (.leaf 1579372949) (.leaf 2545591042) .empty .empty .empty)
      (.node (.leaf 1250992696) (.leaf 254357696) (.leaf 33899537) (.leaf 1399554731) (.leaf 2443534853) .empty .empty .empty)
      (.node (.leaf 966140436) (.leaf 2550533222) (.leaf 2887848529) (.leaf 421138528) (.leaf 840631271) .empty .empty .empty))
    (.node
      (.node (.leaf 2148560044) (.leaf 1394619602) (.leaf 2471301124) (.leaf 1847865489) (.leaf 2117076392) (.leaf 2157085998) .empty .empty)
      (.node (.leaf 1219758655) (.leaf 329653489) (.leaf 718345658) (.leaf 4771434) (.leaf 1395486323) (.leaf 3509782773) .empty .empty)
      (.node (.leaf 1073777291) (.leaf 2492865509) (.leaf 2382714242) (.leaf 2542470321) (.leaf 55828616) (.leaf 3445433344) .empty .empty)
      (.node (.leaf 1132608365) (.leaf 3268551220) (.leaf 3662792034) (.leaf 337939458) (.leaf 3028494432) .empty .empty .empty)
      (.node (.leaf 3772997420) (.leaf 1678254115) (.leaf 1278330138) (.leaf 1549726515) (.leaf 1376043286) .empty .empty .empty)
      (.node (.leaf 907254881) (.leaf 3315646712) (.leaf 2442727708) (.leaf 1139202561) (.leaf 1368840304) .empty .empty .empty)
      (.node (.leaf 1581799828) (.leaf 155879663) (.leaf 74043528) (.leaf 2355102078) (.leaf 19949026) .empty .empty .empty)
      (.node (.leaf 63748098) (.leaf 1947798177) (.leaf 824159140) (.leaf 646548884) (.leaf 1275594522) .empty .empty .empty))
    (.node
      (.node (.leaf 2013810962) (.leaf 2491698788) (.leaf 939654247) (.leaf 1662003736) (.leaf 3927523518) (.leaf 2828508801) .empty .empty)
      (.node (.leaf 1984024522) (.leaf 2162934546) (.leaf 2695936226) (.leaf 1261231364) (.leaf 3146470810) (.leaf 646277252) .empty .empty)
      (.node (.leaf 2517332377) (.leaf 1412442254) (.leaf 2434990846) (.leaf 1886808282) (.leaf 3355467666) (.leaf 3294704008) .empty .empty)
      (.node (.leaf 1744925746) (.leaf 1083755238) (.leaf 4211933272) (.leaf 438174997) (.leaf 3743680536) .empty .empty .empty)
      (.node (.leaf 34702769) (.leaf 173304864) (.leaf 1411453842) (.leaf 1952060181) (.leaf 2891604612) .empty .empty .empty)
      (.node (.leaf 2518606070) (.leaf 2633260131) (.leaf 182635296) (.leaf 1384908042) (.leaf 2182137408) .empty .empty .empty)
      (.node (.leaf 2139685332) (.leaf 3758885045) (.leaf 810238528) (.leaf 3329895759) (.leaf 717626378) .empty .empty .empty)
      (.node (.leaf 2348816996) (.leaf 723937285) (.leaf 959971846) (.leaf 173637678) (.leaf 672696512) .empty .empty .empty))
    (.node
      (.node (.leaf 2117252266) (.leaf 2437800612) (.leaf 145391660) (.leaf 168272429) (.leaf 19573187) (.leaf 2714115233) .empty .empty)
      (.node (.leaf 2475541704) (.leaf 94307718) (.leaf 38883484) (.leaf 3558376964) (.leaf 573625408) (.leaf 39687318) .empty .empty)
      (.node (.leaf 414666241) (.leaf 623790265) (.leaf 470726665) (.leaf 2787554040) (.leaf 2418262977) (.leaf 3136030752) .empty .empty)
      (.node (.leaf 147901570) (.leaf 2727379088) (.leaf 900696105) (.leaf 3415226437) (.leaf 3293863461) .empty .empty .empty)
      (.node (.leaf 1282445796) (.leaf 126011291) (.leaf 3022797892) (.leaf 1583663956) (.leaf 3424528344) .empty .empty .empty)
      (.node (.leaf 646542628) (.leaf 3237837) (.leaf 617427288) (.leaf 582805062) (.leaf 80693632) .empty .empty .empty)
      (.node (.leaf 1006717392) (.leaf 3495011417) (.leaf 538546354) (.leaf 268960856) (.leaf 2164525189) .empty .empty .empty)
      (.node (.leaf 1849045) (.leaf 1307837608) (.leaf 2949061222) (.leaf 67385437) (.leaf 2455397458) .empty .empty .empty))
    (.node
      (.node (.leaf 545073597) (.leaf 3123894735) (.leaf 4197017770) (.leaf 2534274817) (.leaf 620021396) (.leaf 601098757) .empty .empty)
      (.node (.leaf 2228998411) (.leaf 2427979173) (.leaf 151570569) (.leaf 814254578) (.leaf 2269365608) (.leaf 2395545654) .empty .empty)
      (.node (.leaf 2688164686) (.leaf 2280295578) (.leaf 1094915395) (.leaf 2618323287) (.leaf 559941392) (.leaf 68789766) .empty .empty)
      (.node (.leaf 592841600) (.leaf 145889414) (.leaf 2197886999) (.leaf 672237756) (.leaf 35030163) .empty .empty .empty)
      (.node (.leaf 3771511360) (.leaf 102653159) (.leaf 709903116) (.leaf 4079633234) (.leaf 1147210052) .empty .empty .empty)
      (.node (.leaf 1246286234) (.leaf 537465726) (.leaf 157855413) (.leaf 3944158320) (.leaf 276304272) .empty .empty .empty)
      (.node (.leaf 454740742) (.leaf 1231032370) (.leaf 3829701262) (.leaf 3448251953) (.leaf 742108637) .empty .empty .empty)
      (.node (.leaf 808000942) (.leaf 2965451012) (.leaf 395518644) (.leaf 661736578) (.leaf 2166437238) .empty .empty .empty)))

theorem tree_14_03_zero : tree_14_03.getBit 0 = true := by decide +kernel
theorem tree_14_03_cov : allCoverEven tree_14_03 14 11003 5495 0 = true := by decide +kernel

def tree_14_04 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 2106598747) (.leaf 1074141258) (.leaf 627450420) (.leaf 75314976) (.leaf 2701467968) (.leaf 1612859793) .empty .empty)
      (.node (.leaf 541675866) (.leaf 809853076) (.leaf 1142737926) (.leaf 2565083185) (.leaf 337496771) (.leaf 975766326) .empty .empty)
      (.node (.leaf 2052538558) (.leaf 1375866992) (.leaf 2071490981) (.leaf 2204864930) (.leaf 1820626470) (.leaf 2739541028) .empty .empty)
      (.node (.leaf 1632142757) (.leaf 2478539778) (.leaf 2684971584) (.leaf 3402122629) (.leaf 407424296) (.leaf 91214773) .empty .empty)
      (.node (.leaf 3943235585) (.leaf 2341771396) (.leaf 3130003465) (.leaf 274499517) (.leaf 3380654096) .empty .empty .empty)
      (.node (.leaf 3978573217) (.leaf 4096860227) (.leaf 423717712) (.leaf 1077946428) (.leaf 3420650654) .empty .empty .empty)
      (.node (.leaf 2483265536) (.leaf 2286777762) (.leaf 1115480210) (.leaf 2214814631) (.leaf 3339280904) .empty .empty .empty)
      (.node (.leaf 435602476) (.leaf 2172741792) (.leaf 361156662) (.leaf 727754689) (.leaf 2206503944) .empty .empty .empty))
    (.node
      (.node (.leaf 616323699) (.leaf 2250512523) (.leaf 587441408) (.leaf 1829243272) (.leaf 569124697) (.leaf 75812981) .empty .empty)
      (.node (.leaf 22102801) (.leaf 305464709) (.leaf 3582739696) (.leaf 128188814) (.leaf 1082726621) (.leaf 840378817) .empty .empty)
      (.node (.leaf 3919032946) (.leaf 2890463791) (.leaf 1933482076) (.leaf 2488453869) (.leaf 592025810) (.leaf 2810233066) .empty .empty)
      (.node (.leaf 268790531) (.leaf 593737010) (.leaf 13287682) (.leaf 227697425) (.leaf 901878880) (.leaf 39602189) .empty .empty)
      (.node (.leaf 3640920002) (.leaf 1084434438) (.leaf 2367184791) (.leaf 3795217608) (.leaf 4076594788) .empty .empty .empty)
      (.node (.leaf 2820934867) (.leaf 1620133510) (.leaf 151507552) (.leaf 486277554) (.leaf 2572067242) .empty .empty .empty)
      (.node (.leaf 908366960) (.leaf 3990119086) (.leaf 1352355411) (.leaf 813737100) (.leaf 226910495) .empty .empty .empty)
      (.node (.leaf 842438326) (.leaf 2552956933) (.leaf 424416977) (.leaf 20662346) (.leaf 2505092338) .empty .empty .empty))
    (.node
      (.node (.leaf 3805287432) (.leaf 2459960506) (.leaf 2365519140) (.leaf 1058394147) (.leaf 2208719233) (.leaf 738542029) .empty .empty)
      (.node (.leaf 388769459) (.leaf 2165351591) (.leaf 2198997044) (.leaf 1822115619) (.leaf 16515747) (.leaf 2955955788) .empty .empty)
      (.node (.leaf 1813610152) (.leaf 416501748) (.leaf 1354109955) (.leaf 3059887937) (.leaf 2480029771) (.leaf 1476604098) .empty .empty)
      (.node (.leaf 103663818) (.leaf 832641710) (.leaf 35414727) (.leaf 13950834) (.leaf 586527648) (.leaf 4222) .empty .empty)
      (.node (.leaf 627590677) (.leaf 1622382574) (.leaf 348238516) (.leaf 1612722448) (.leaf 2686358161) .empty .empty .empty)
      (.node (.leaf 1813383843) (.leaf 4060135937) (.leaf 1143020838) (.leaf 843327309) (.leaf 939660778) .empty .empty .empty)
      (.node (.leaf 3227713920) (.leaf 2126565897) (.leaf 9070928) (.leaf 1889646091) (.leaf 1575052309) .empty .empty .empty)
      (.node (.leaf 2169097784) (.leaf 499759192) (.leaf 21375008) (.leaf 3074720260) (.leaf 1149415553) .empty .empty .empty))
    (.node
      (.node (.leaf 2211848963) (.leaf 3222242400) (.leaf 1145018499) (.leaf 1505903986) (.leaf 617701466) (.leaf 2214854678) .empty .empty)
      (.node (.leaf 539575864) (.leaf 590874900) (.leaf 1632456857) (.leaf 624056835) (.leaf 1626679760) (.leaf 260550273) .empty .empty)
      (.node (.leaf 1161862240) (.leaf 2863788802) (.leaf 1826623876) (.leaf 1350861009) (.leaf 3080782116) (.leaf 3069061248) .empty .empty)
      (.node (.leaf 2861204588) (.leaf 1344294084) (.leaf 2295191584) (.leaf 339189184) (.leaf 2906764196) .empty .empty .empty)
      (.node (.leaf 82060476) (.leaf 1747732354) (.leaf 8554025) (.leaf 89930594) (.leaf 1624361126) .empty .empty .empty)
      (.node (.leaf 2762609138) (.leaf 3566346030) (.leaf 2164590087) (.leaf 1503077) (.leaf 2316739857) .empty .empty .empty)
      (.node (.leaf 3299029921) (.leaf 2926478985) (.leaf 3200734615) (.leaf 1079068209) (.leaf 3109972612) .empty .empty .empty)
      (.node (.leaf 2263123978) (.leaf 1296599646) (.leaf 4036065422) (.leaf 847351401) (.leaf 245437350) .empty .empty .empty))
    (.node
      (.node (.leaf 3794404168) (.leaf 2986354343) (.leaf 303119080) (.leaf 50423436) (.leaf 566150069) (.leaf 563194240) .empty .empty)
      (.node (.leaf 2152099750) (.leaf 3932160385) (.leaf 708719634) (.leaf 2157774928) (.leaf 2529365287) (.leaf 4264981322) .empty .empty)
      (.node (.leaf 3308128362) (.leaf 185398869) (.leaf 885187609) (.leaf 302973157) (.leaf 3775734049) (.leaf 128611180) .empty .empty)
      (.node (.leaf 1661010307) (.leaf 1010306226) (.leaf 3327073828) (.leaf 2160722313) (.leaf 2360441632) .empty .empty .empty)
      (.node (.leaf 941362340) (.leaf 1085555223) (.leaf 680600398) (.leaf 141791365) (.leaf 2797796034) .empty .empty .empty)
      (.node (.leaf 10232149) (.leaf 2955087000) (.leaf 537403849) (.leaf 1779480932) (.leaf 3534096938) .empty .empty .empty)
      (.node (.leaf 3520183844) (.leaf 1553683029) (.leaf 570753595) (.leaf 4293601372) (.leaf 2401528352) .empty .empty .empty)
      (.node (.leaf 2583892154) (.leaf 3038056448) (.leaf 806552065) (.leaf 272831514) (.leaf 739794379) .empty .empty .empty))
    (.node
      (.node (.leaf 1099500226) (.leaf 3671048094) (.leaf 2416171018) (.leaf 2543321326) (.leaf 992508238) (.leaf 3422552081) .empty .empty)
      (.node (.leaf 2923005747) (.leaf 1896137504) (.leaf 1124153604) (.leaf 1424251842) (.leaf 939786322) (.leaf 1529191832) .empty .empty)
      (.node (.leaf 2417230622) (.leaf 766861378) (.leaf 671458467) (.leaf 1859163330) (.leaf 18456732) (.leaf 2435860291) .empty .empty)
      (.node (.leaf 268983312) (.leaf 2918878376) (.leaf 3537117549) (.leaf 676719165) (.leaf 3608781992) .empty .empty .empty)
      (.node (.leaf 613961905) (.leaf 3551528481) (.leaf 2167013808) (.leaf 2416086146) (.leaf 8946002) .empty .empty .empty)
      (.node (.leaf 732586240) (.leaf 153196620) (.leaf 2718521961) (.leaf 4079424884) (.leaf 1442990784) .empty .empty .empty)
      (.node (.leaf 711203907) (.leaf 3980984482) (.leaf 1097933312) (.leaf 832368018) (.leaf 2459976533) .empty .empty .empty)
      (.node (.leaf 2025969708) (.leaf 2747288380) (.leaf 3506576474) (.leaf 1183682636) (.leaf 3781415958) .empty .empty .empty))
    (.node
      (.node (.leaf 3590936049) (.leaf 3598984165) (.leaf 804274482) (.leaf 2534953232) (.leaf 3374795851) (.leaf 2433383076) .empty .empty)
      (.node (.leaf 1858142288) (.leaf 556794058) (.leaf 414224681) (.leaf 786395798) (.leaf 1213474304) (.leaf 2492794893) .empty .empty)
      (.node (.leaf 3323380322) (.leaf 1225799117) (.leaf 1092690626) (.leaf 2986761909) (.leaf 305158924) (.leaf 1168927361) .empty .empty)
      (.node (.leaf 2987431122) (.leaf 2881602199) (.leaf 2927733820) (.leaf 2351032724) (.leaf 2500938025) .empty .empty .empty)
      (.node (.leaf 1612742950) (.leaf 1812077141) (.leaf 584697029) (.leaf 1160075742) (.leaf 1934117631) .empty .empty .empty)
      (.node (.leaf 2917665825) (.leaf 3053245508) (.leaf 1901116416) (.leaf 3124396131) (.leaf 319558218) .empty .empty .empty)
      (.node (.leaf 1342735944) (.leaf 2231632932) (.leaf 396006573) (.leaf 298970956) (.leaf 878511352) .empty .empty .empty)
      (.node (.leaf 3858784834) (.leaf 1301574313) (.leaf 2469724198) (.leaf 2571130725) (.leaf 3301082164) .empty .empty .empty))
    (.node
      (.node (.leaf 3437774979) (.leaf 895524985) (.leaf 2177695798) (.leaf 633799536) (.leaf 2214648302) (.leaf 3782312200) .empty .empty)
      (.node (.leaf 180159534) (.leaf 287351451) (.leaf 2397623924) (.leaf 1662049326) (.leaf 1367770171) (.leaf 1701126976) .empty .empty)
      (.node (.leaf 3791816832) (.leaf 228676841) (.leaf 2148874037) (.leaf 3382969410) (.leaf 1078339972) (.leaf 3190252774) .empty .empty)
      (.node (.leaf 2969463424) (.leaf 1044810146) (.leaf 3083887572) (.leaf 1493648591) (.leaf 1234997440) .empty .empty .empty)
      (.node (.leaf 3623950098) (.leaf 929853210) (.leaf 2376241086) (.leaf 3424656721) (.leaf 2992896327) .empty .empty .empty)
      (.node (.leaf 3803728966) (.leaf 2693816900) (.leaf 1045009088) (.leaf 2551213930) (.leaf 738608667) .empty .empty .empty)
      (.node (.leaf 1423517078) (.leaf 579127474) (.leaf 2173077785) (.leaf 568350948) (.leaf 712013093) .empty .empty .empty)
      (.node (.leaf 1360003668) (.leaf 2220294449) (.leaf 4026867875) (.leaf 1875306496) (.leaf 4102083172) .empty .empty .empty)))

theorem tree_14_04_zero : tree_14_04.getBit 0 = true := by decide +kernel
theorem tree_14_04_cov : allCoverEven tree_14_04 14 11087 5537 0 = true := by decide +kernel

def tree_14_05 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 38928855) (.leaf 379097624) (.leaf 2954680787) (.leaf 25340037) (.leaf 3078898774) (.leaf 566270464) .empty .empty)
      (.node (.leaf 76981889) (.leaf 1149601305) (.leaf 50542797) (.leaf 2389475381) (.leaf 115439261) (.leaf 204357636) .empty .empty)
      (.node (.leaf 3092659282) (.leaf 2243437378) (.leaf 325878196) (.leaf 2592423942) (.leaf 2148276232) (.leaf 4064417179) .empty .empty)
      (.node (.leaf 119164910) (.leaf 514068231) (.leaf 2441284368) (.leaf 875594248) (.leaf 2889388245) (.leaf 2374408440) .empty .empty)
      (.node (.leaf 420311199) (.leaf 1653813845) (.leaf 878779008) (.leaf 2271356187) (.leaf 3862226024) .empty .empty .empty)
      (.node (.leaf 2756972682) (.leaf 2871613895) (.leaf 4108448556) (.leaf 2159523882) (.leaf 472937107) .empty .empty .empty)
      (.node (.leaf 558911602) (.leaf 7066719) (.leaf 1611384654) (.leaf 2508464203) (.leaf 736662825) .empty .empty .empty)
      (.node (.leaf 1959879170) (.leaf 154245141) (.leaf 338365089) (.leaf 258061898) (.leaf 3502253827) .empty .empty .empty))
    (.node
      (.node (.leaf 877152740) (.leaf 3951700465) (.leaf 3831111685) (.leaf 2942358672) (.leaf 2282533988) (.leaf 897586167) .empty .empty)
      (.node (.leaf 2140722442) (.leaf 3476889652) (.leaf 2223105595) (.leaf 3316721733) (.leaf 50856704) (.leaf 1117786506) .empty .empty)
      (.node (.leaf 2886029953) (.leaf 398857692) (.leaf 915152902) (.leaf 2837490100) (.leaf 822788312) (.leaf 169273116) .empty .empty)
      (.node (.leaf 37519634) (.leaf 1654718551) (.leaf 1344962624) (.leaf 1762052650) (.leaf 3499501886) (.leaf 21) .empty .empty)
      (.node (.leaf 832611168) (.leaf 2593000660) (.leaf 2167604625) (.leaf 3896782851) (.leaf 629625147) .empty .empty .empty)
      (.node (.leaf 4144161961) (.leaf 212639054) (.leaf 557991622) (.leaf 857568522) (.leaf 860336330) .empty .empty .empty)
      (.node (.leaf 1091053478) (.leaf 2514682924) (.leaf 1947732379) (.leaf 1557641679) (.leaf 2170625720) .empty .empty .empty)
      (.node (.leaf 303235617) (.leaf 3305193541) (.leaf 3860647938) (.leaf 4230054625) (.leaf 674730376) .empty .empty .empty))
    (.node
      (.node (.leaf 157569093) (.leaf 261691734) (.leaf 3762823936) (.leaf 239146213) (.leaf 2844236138) (.leaf 598518132) .empty .empty)
      (.node (.leaf 639443048) (.leaf 1907688040) (.leaf 670363898) (.leaf 1293948992) (.leaf 285312743) (.leaf 706003362) .empty .empty)
      (.node (.leaf 1150317577) (.leaf 1085432408) (.leaf 755338208) (.leaf 3565371540) (.leaf 1781537298) (.leaf 1046650966) .empty .empty)
      (.node (.leaf 1998166315) (.leaf 1556662132) (.leaf 680658955) (.leaf 1400009826) (.leaf 1030621130) .empty .empty .empty)
      (.node (.leaf 3100164225) (.leaf 3157299681) (.leaf 10488468) (.leaf 767690017) (.leaf 1078051968) .empty .empty .empty)
      (.node (.leaf 3825548492) (.leaf 3544264981) (.leaf 87907712) (.leaf 1905008818) (.leaf 547510403) .empty .empty .empty)
      (.node (.leaf 2563562664) (.leaf 1443105950) (.leaf 614073347) (.leaf 944712918) (.leaf 4044428289) .empty .empty .empty)
      (.node (.leaf 2131908648) (.leaf 2611645730) (.leaf 1487204287) (.leaf 1083769192) (.leaf 1933141618) .empty .empty .empty))
    (.node
      (.node (.leaf 1705195116) (.leaf 1681067841) (.leaf 1084501034) (.leaf 3787475297) (.leaf 15546376) (.leaf 3206296321) .empty .empty)
      (.node (.leaf 2232968360) (.leaf 1877000468) (.leaf 2743208901) (.leaf 1776330129) (.leaf 841794575) (.leaf 1279157390) .empty .empty)
      (.node (.leaf 3576205921) (.leaf 371540299) (.leaf 883660595) (.leaf 1112136296) (.leaf 3358089314) (.leaf 102354202) .empty .empty)
      (.node (.leaf 2753213696) (.leaf 822883232) (.leaf 1458225402) (.leaf 3222880322) (.leaf 982668046) .empty .empty .empty)
      (.node (.leaf 136742976) (.leaf 2709531398) (.leaf 990817896) (.leaf 728181005) (.leaf 125912426) .empty .empty .empty)
      (.node (.leaf 1554106666) (.leaf 2769436722) (.leaf 2000201758) (.leaf 438966300) (.leaf 849515466) .empty .empty .empty)
      (.node (.leaf 52083408) (.leaf 405610162) (.leaf 628195329) (.leaf 633784640) (.leaf 2157810444) .empty .empty .empty)
      (.node (.leaf 438416787) (.leaf 391055776) (.leaf 3626088834) (.leaf 739292161) (.leaf 18101685) .empty .empty .empty))
    (.node
      (.node (.leaf 1385500756) (.leaf 4965440) (.leaf 1723345736) (.leaf 1965195836) (.leaf 574229632) (.leaf 1192056866) .empty .empty)
      (.node (.leaf 2232043652) (.leaf 1868368524) (.leaf 2768916865) (.leaf 2785433248) (.leaf 2758213746) (.leaf 592478314) .empty .empty)
      (.node (.leaf 1684283990) (.leaf 78341) (.leaf 935339235) (.leaf 782399614) (.leaf 606418474) (.leaf 721862820) .empty .empty)
      (.node (.leaf 1433004233) (.leaf 4018409592) (.leaf 3829214411) (.leaf 1744839474) (.leaf 2174933929) .empty .empty .empty)
      (.node (.leaf 2274365457) (.leaf 1897153603) (.leaf 2239766752) (.leaf 2468462922) (.leaf 810147160) .empty .empty .empty)
      (.node (.leaf 291569783) (.leaf 2856584355) (.leaf 2210580561) (.leaf 1084863032) (.leaf 2156179220) .empty .empty .empty)
      (.node (.leaf 36847532) (.leaf 1355209687) (.leaf 2433009518) (.leaf 621357010) (.leaf 562900969) .empty .empty .empty)
      (.node (.leaf 2896507122) (.leaf 207303066) (.leaf 285312701) (.leaf 907222170) (.leaf 1631875378) .empty .empty .empty))
    (.node
      (.node (.leaf 1647577964) (.leaf 2458387252) (.leaf 3946496034) (.leaf 2724600885) (.leaf 692149067) (.leaf 4031916304) .empty .empty)
      (.node (.leaf 211300382) (.leaf 986204385) (.leaf 2812037589) (.leaf 884322938) (.leaf 3221405701) (.leaf 109899464) .empty .empty)
      (.node (.leaf 963577258) (.leaf 1770177600) (.leaf 1275422336) (.leaf 3094093796) (.leaf 3296792362) (.leaf 178624704) .empty .empty)
      (.node (.leaf 1918329348) (.leaf 2959837112) (.leaf 349456006) (.leaf 3879838020) (.leaf 2156585620) .empty .empty .empty)
      (.node (.leaf 552162405) (.leaf 1159048780) (.leaf 244237697) (.leaf 1399769097) (.leaf 327182000) .empty .empty .empty)
      (.node (.leaf 2254928955) (.leaf 1140863016) (.leaf 4005496833) (.leaf 2182132377) (.leaf 1078092160) .empty .empty .empty)
      (.node (.leaf 2421320833) (.leaf 86294567) (.leaf 1215399244) (.leaf 2436891535) (.leaf 996315307) .empty .empty .empty)
      (.node (.leaf 1085064803) (.leaf 3544251407) (.leaf 2508521739) (.leaf 3300972626) (.leaf 3511440640) .empty .empty .empty))
    (.node
      (.node (.leaf 347309478) (.leaf 3003651907) (.leaf 34109467) (.leaf 423108650) (.leaf 1454429734) (.leaf 2439661573) .empty .empty)
      (.node (.leaf 1106107536) (.leaf 2764072814) (.leaf 3247515012) (.leaf 670837938) (.leaf 3911450774) (.leaf 874201892) .empty .empty)
      (.node (.leaf 606348561) (.leaf 2536163171) (.leaf 96944633) (.leaf 2613510276) (.leaf 2907139375) (.leaf 2535035918) .empty .empty)
      (.node (.leaf 1487539660) (.leaf 2843999684) (.leaf 2738618424) (.leaf 1712636161) (.leaf 28336224) .empty .empty .empty)
      (.node (.leaf 661338826) (.leaf 642458020) (.leaf 2277564495) (.leaf 753403409) (.leaf 706743954) .empty .empty .empty)
      (.node (.leaf 1852760512) (.leaf 3076941861) (.leaf 3392454687) (.leaf 276926768) (.leaf 1126961877) .empty .empty .empty)
      (.node (.leaf 3919209168) (.leaf 2564174097) (.leaf 1243317260) (.leaf 725827881) (.leaf 908911633) .empty .empty .empty)
      (.node (.leaf 696658064) (.leaf 474124587) (.leaf 613718944) (.leaf 1826648597) (.leaf 1126510608) .empty .empty .empty))
    (.node
      (.node (.leaf 809709697) (.leaf 1272236354) (.leaf 1798062085) (.leaf 4215518197) (.leaf 4077553957) (.leaf 693276693) .empty .empty)
      (.node (.leaf 1689289157) (.leaf 2342277210) (.leaf 2705072656) (.leaf 2589533308) (.leaf 2195420250) (.leaf 389553834) .empty .empty)
      (.node (.leaf 3030397074) (.leaf 451658027) (.leaf 3361271810) (.leaf 3241108737) (.leaf 1459970578) (.leaf 1663460743) .empty .empty)
      (.node (.leaf 2597393801) (.leaf 43139829) (.leaf 2397602049) (.leaf 447860952) (.leaf 2353009987) .empty .empty .empty)
      (.node (.leaf 2161506712) (.leaf 2322673716) (.leaf 2961641086) (.leaf 3713614864) (.leaf 278833237) .empty .empty .empty)
      (.node (.leaf 282504215) (.leaf 189957909) (.leaf 2415969280) (.leaf 2240005978) (.leaf 1272283189) .empty .empty .empty)
      (.node (.leaf 1855736032) (.leaf 260669731) (.leaf 2141667495) (.leaf 1971979084) (.leaf 2098252289) .empty .empty .empty)
      (.node (.leaf 219370116) (.leaf 412258326) (.leaf 3093598410) (.leaf 2149056944) (.leaf 1822729985) .empty .empty .empty)))

theorem tree_14_05_zero : tree_14_05.getBit 0 = true := by decide +kernel
theorem tree_14_05_cov : allCoverEven tree_14_05 14 11047 5517 0 = true := by decide +kernel

def tree_14_06 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 1180837075) (.leaf 4034988089) (.leaf 4243095556) (.leaf 3980591424) (.leaf 1351028487) (.leaf 1322296984) .empty .empty)
      (.node (.leaf 2152529943) (.leaf 554717339) (.leaf 330301640) (.leaf 4291130134) (.leaf 15109938) (.leaf 168624208) .empty .empty)
      (.node (.leaf 1248084408) (.leaf 1217351361) (.leaf 572527413) (.leaf 748532243) (.leaf 3708293171) (.leaf 2425062917) .empty .empty)
      (.node (.leaf 1580748616) (.leaf 775969885) (.leaf 894309822) (.leaf 1775879133) (.leaf 543420393) (.leaf 2151952530) .empty .empty)
      (.node (.leaf 2535655621) (.leaf 2250187446) (.leaf 1578235034) (.leaf 982781228) (.leaf 534111344) .empty .empty .empty)
      (.node (.leaf 2495800922) (.leaf 4241034892) (.leaf 1412512518) (.leaf 2735836129) (.leaf 3397674120) .empty .empty .empty)
      (.node (.leaf 1930452065) (.leaf 1111851527) (.leaf 675317893) (.leaf 540299790) (.leaf 18366137) .empty .empty .empty)
      (.node (.leaf 2781386040) (.leaf 1927078152) (.leaf 205687604) (.leaf 2413291573) (.leaf 575785542) .empty .empty .empty))
    (.node
      (.node (.leaf 201379049) (.leaf 20449409) (.leaf 1290801889) (.leaf 947093634) (.leaf 2668732546) (.leaf 559907429) .empty .empty)
      (.node (.leaf 3154399916) (.leaf 1112566407) (.leaf 2102136080) (.leaf 1119876) (.leaf 1629506472) (.leaf 7287888) .empty .empty)
      (.node (.leaf 851445289) (.leaf 1800226811) (.leaf 207530076) (.leaf 3277417848) (.leaf 3496252406) (.leaf 47548580) .empty .empty)
      (.node (.leaf 2840149464) (.leaf 294152712) (.leaf 1812088905) (.leaf 2945473099) (.leaf 546657349) (.leaf 141388) .empty .empty)
      (.node (.leaf 648947924) (.leaf 306069541) (.leaf 3372525788) (.leaf 139862833) (.leaf 3780405536) .empty .empty .empty)
      (.node (.leaf 143579139) (.leaf 1787434000) (.leaf 679821580) (.leaf 3767277057) (.leaf 765016336) .empty .empty .empty)
      (.node (.leaf 1141513954) (.leaf 3155535818) (.leaf 3873493089) (.leaf 2199945730) (.leaf 3401581829) .empty .empty .empty)
      (.node (.leaf 1114178409) (.leaf 1381491014) (.leaf 2344616989) (.leaf 4167677376) (.leaf 1168778296) .empty .empty .empty))
    (.node
      (.node (.leaf 2989064473) (.leaf 2555971156) (.leaf 3783526450) (.leaf 822300706) (.leaf 1097254405) (.leaf 3001072914) .empty .empty)
      (.node (.leaf 3947004738) (.leaf 2534556689) (.leaf 170917915) (.leaf 3714296388) (.leaf 25854602) (.leaf 2702623955) .empty .empty)
      (.node (.leaf 82886916) (.leaf 2260739171) (.leaf 443543026) (.leaf 3399746540) (.leaf 758671157) (.leaf 3961850641) .empty .empty)
      (.node (.leaf 1763341758) (.leaf 282124372) (.leaf 1689654917) (.leaf 2789737266) (.leaf 53312308) .empty .empty .empty)
      (.node (.leaf 3562803672) (.leaf 841320645) (.leaf 139550649) (.leaf 2072692590) (.leaf 3042996836) .empty .empty .empty)
      (.node (.leaf 161007628) (.leaf 2960827392) (.leaf 170969154) (.leaf 544008744) (.leaf 3483720624) .empty .empty .empty)
      (.node (.leaf 2175291473) (.leaf 3227552293) (.leaf 3366289433) (.leaf 3297130215) (.leaf 1299488868) .empty .empty .empty)
      (.node (.leaf 152677473) (.leaf 3293897024) (.leaf 98647574) (.leaf 1073843714) (.leaf 2570326645) .empty .empty .empty))
    (.node
      (.node (.leaf 3481508642) (.leaf 3893066404) (.leaf 1563479950) (.leaf 624146008) (.leaf 1105453636) (.leaf 809952336) .empty .empty)
      (.node (.leaf 473130112) (.leaf 1863123380) (.leaf 4199719336) (.leaf 3503567492) (.leaf 1673307668) (.leaf 2434374182) .empty .empty)
      (.node (.leaf 2320958064) (.leaf 3909666985) (.leaf 3637642366) (.leaf 375975584) (.leaf 1579161730) (.leaf 2816196) .empty .empty)
      (.node (.leaf 505544802) (.leaf 1748115596) (.leaf 177223984) (.leaf 436929866) (.leaf 2038592162) .empty .empty .empty)
      (.node (.leaf 3525055058) (.leaf 2692882866) (.leaf 1818576921) (.leaf 3724806720) (.leaf 1617867207) .empty .empty .empty)
      (.node (.leaf 428869568) (.leaf 3981513152) (.leaf 2627749562) (.leaf 71371965) (.leaf 1353849000) .empty .empty .empty)
      (.node (.leaf 272685774) (.leaf 482805141) (.leaf 1486116630) (.leaf 4060430561) (.leaf 2744191533) .empty .empty .empty)
      (.node (.leaf 1086890568) (.leaf 1210805312) (.leaf 1277653156) (.leaf 2152482944) (.leaf 1085090561) .empty .empty .empty))
    (.node
      (.node (.leaf 1216777106) (.leaf 4084981644) (.leaf 725384645) (.leaf 1346536596) (.leaf 677739026) (.leaf 146604051) .empty .empty)
      (.node (.leaf 547718657) (.leaf 2033203731) (.leaf 1937823928) (.leaf 3655338017) (.leaf 3236026928) (.leaf 3091343138) .empty .empty)
      (.node (.leaf 2547279768) (.leaf 1744996614) (.leaf 1476858560) (.leaf 68181668) (.leaf 864221277) (.leaf 1245756175) .empty .empty)
      (.node (.leaf 136258088) (.leaf 3256353251) (.leaf 4266603080) (.leaf 179323942) (.leaf 2068239562) .empty .empty .empty)
      (.node (.leaf 1376019585) (.leaf 1106117441) (.leaf 3239126618) (.leaf 2729611024) (.leaf 533305872) .empty .empty .empty)
      (.node (.leaf 3231814103) (.leaf 595742657) (.leaf 2499854491) (.leaf 2820364463) (.leaf 64045380) .empty .empty .empty)
      (.node (.leaf 1432246698) (.leaf 202460233) (.leaf 2361803665) (.leaf 3278685334) (.leaf 3210342852) .empty .empty .empty)
      (.node (.leaf 2305295645) (.leaf 1582406312) (.leaf 1649410201) (.leaf 4085352831) (.leaf 545669367) .empty .empty .empty))
    (.node
      (.node (.leaf 1301546196) (.leaf 263544871) (.leaf 2233012805) (.leaf 1701745388) (.leaf 69564450) (.leaf 1602767191) .empty .empty)
      (.node (.leaf 2357461409) (.leaf 1033523536) (.leaf 2022082959) (.leaf 2052770837) (.leaf 187978752) (.leaf 2289099018) .empty .empty)
      (.node (.leaf 2189643815) (.leaf 55333408) (.leaf 2236725) (.leaf 427176593) (.leaf 2435215842) (.leaf 89875457) .empty .empty)
      (.node (.leaf 683729842) (.leaf 2291193746) (.leaf 494943395) (.leaf 2424805139) (.leaf 130352105) .empty .empty .empty)
      (.node (.leaf 3789572105) (.leaf 817661651) (.leaf 436134153) (.leaf 1630951181) (.leaf 2785592386) .empty .empty .empty)
      (.node (.leaf 187097771) (.leaf 446539905) (.leaf 1158294336) (.leaf 1092689952) (.leaf 810224258) .empty .empty .empty)
      (.node (.leaf 3450734553) (.leaf 1644651140) (.leaf 573233283) (.leaf 1415971441) (.leaf 3089353745) .empty .empty .empty)
      (.node (.leaf 2519871874) (.leaf 1145609483) (.leaf 1087637259) (.leaf 402840906) (.leaf 1187088434) .empty .empty .empty))
    (.node
      (.node (.leaf 124126340) (.leaf 588066941) (.leaf 7356432) (.leaf 3109903473) (.leaf 1212516700) (.leaf 3875346573) .empty .empty)
      (.node (.leaf 2173460232) (.leaf 1976765971) (.leaf 2153076372) (.leaf 3561235737) (.leaf 3763619512) (.leaf 2557455068) .empty .empty)
      (.node (.leaf 2519934621) (.leaf 2220249210) (.leaf 2714386432) (.leaf 1994713054) (.leaf 1255190828) (.leaf 1309160458) .empty .empty)
      (.node (.leaf 1148298504) (.leaf 2689903164) (.leaf 877775166) (.leaf 397943042) (.leaf 3437367391) .empty .empty .empty)
      (.node (.leaf 3240695185) (.leaf 67660964) (.leaf 705694549) (.leaf 1921014825) (.leaf 3717603412) .empty .empty .empty)
      (.node (.leaf 3386265681) (.leaf 287191395) (.leaf 788861698) (.leaf 833818961) (.leaf 4083370464) .empty .empty .empty)
      (.node (.leaf 2178452100) (.leaf 1846813082) (.leaf 15990824) (.leaf 1596596745) (.leaf 3695294112) .empty .empty .empty)
      (.node (.leaf 3095852690) (.leaf 2284897028) (.leaf 1175491974) (.leaf 1218818600) (.leaf 658025818) .empty .empty .empty))
    (.node
      (.node (.leaf 2199656538) (.leaf 5068844) (.leaf 889253096) (.leaf 2342841473) (.leaf 2842927755) (.leaf 2148073682) .empty .empty)
      (.node (.leaf 584192311) (.leaf 1368788380) (.leaf 243661399) (.leaf 2919715386) (.leaf 3320220995) (.leaf 732442760) .empty .empty)
      (.node (.leaf 108043461) (.leaf 1476709458) (.leaf 74993898) (.leaf 4286745) (.leaf 32002081) (.leaf 2572314761) .empty .empty)
      (.node (.leaf 3033397852) (.leaf 929583224) (.leaf 593170117) (.leaf 86904346) (.leaf 2987268752) .empty .empty .empty)
      (.node (.leaf 2962033559) (.leaf 690772347) (.leaf 990056465) (.leaf 1156010781) (.leaf 537628953) .empty .empty .empty)
      (.node (.leaf 1476675586) (.leaf 826286486) (.leaf 2559350904) (.leaf 2869804678) (.leaf 881292806) .empty .empty .empty)
      (.node (.leaf 2158012784) (.leaf 2149909508) (.leaf 2651894282) (.leaf 2159165725) (.leaf 2988152836) .empty .empty .empty)
      (.node (.leaf 2220393061) (.leaf 1692856) (.leaf 2452622387) (.leaf 3125875597) (.leaf 806618122) .empty .empty .empty)))

theorem tree_14_06_zero : tree_14_06.getBit 0 = true := by decide +kernel
theorem tree_14_06_cov : allCoverEven tree_14_06 14 11059 5523 0 = true := by decide +kernel

def tree_14_07 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 335018079) (.leaf 3623035521) (.leaf 2281194369) (.leaf 1107304612) (.leaf 715197195) (.leaf 2897783561) .empty .empty)
      (.node (.leaf 2198377043) (.leaf 1380501257) (.leaf 1499663173) (.leaf 158404840) (.leaf 710165557) (.leaf 1231094537) .empty .empty)
      (.node (.leaf 3556966481) (.leaf 2352570463) (.leaf 683806779) (.leaf 1218221124) (.leaf 2383448078) (.leaf 2177902987) .empty .empty)
      (.node (.leaf 91770926) (.leaf 227135745) (.leaf 269492741) (.leaf 3496517890) (.leaf 25749813) (.leaf 2759467018) .empty .empty)
      (.node (.leaf 624637240) (.leaf 2615279616) (.leaf 290260769) (.leaf 50778718) (.leaf 2702575282) .empty .empty .empty)
      (.node (.leaf 1184898637) (.leaf 4043999846) (.leaf 2174357738) (.leaf 890892330) (.leaf 1572004373) .empty .empty .empty)
      (.node (.leaf 963963962) (.leaf 3498666370) (.leaf 1235852818) (.leaf 3341132351) (.leaf 1372661294) .empty .empty .empty)
      (.node (.leaf 2374328316) (.leaf 728197138) (.leaf 2383209618) (.leaf 2387961040) (.leaf 3443540633) .empty .empty .empty))
    (.node
      (.node (.leaf 1209505358) (.leaf 568030737) (.leaf 1208066947) (.leaf 1447690573) (.leaf 443669262) (.leaf 50371783) .empty .empty)
      (.node (.leaf 1407593774) (.leaf 2326862848) (.leaf 577253510) (.leaf 2368016386) (.leaf 3410088085) (.leaf 986127284) .empty .empty)
      (.node (.leaf 401741600) (.leaf 173297867) (.leaf 169403952) (.leaf 305473261) (.leaf 3506448212) (.leaf 3789699238) .empty .empty)
      (.node (.leaf 1921336936) (.leaf 3365462709) (.leaf 1628234834) (.leaf 1277339938) (.leaf 1155174972) (.leaf 3797882106) .empty .empty)
      (.node (.leaf 893026447) (.leaf 2722184881) (.leaf 3280659598) (.leaf 2572371468) (.leaf 3449337264) .empty .empty .empty)
      (.node (.leaf 1298958857) (.leaf 3006444324) (.leaf 644872288) (.leaf 2688834820) (.leaf 3408217344) .empty .empty .empty)
      (.node (.leaf 2191348342) (.leaf 2187370820) (.leaf 1275146490) (.leaf 143735197) (.leaf 139067459) .empty .empty .empty)
      (.node (.leaf 3647639171) (.leaf 2065062587) (.leaf 656540174) (.leaf 1355157605) (.leaf 517223005) .empty .empty .empty))
    (.node
      (.node (.leaf 3913226044) (.leaf 2989752562) (.leaf 2969835617) (.leaf 2299554172) (.leaf 2729055652) (.leaf 690034448) .empty .empty)
      (.node (.leaf 3596887328) (.leaf 3205510944) (.leaf 3787696518) (.leaf 1616120423) (.leaf 2288752721) (.leaf 52464974) .empty .empty)
      (.node (.leaf 549683494) (.leaf 2610538512) (.leaf 1666198630) (.leaf 2416173404) (.leaf 2034446336) (.leaf 559371340) .empty .empty)
      (.node (.leaf 207116824) (.leaf 1246531974) (.leaf 721177672) (.leaf 630721252) (.leaf 3544846361) (.leaf 251660264) .empty .empty)
      (.node (.leaf 134925236) (.leaf 1010827315) (.leaf 3477213249) (.leaf 3239052241) (.leaf 2611603457) .empty .empty .empty)
      (.node (.leaf 201573638) (.leaf 990022003) (.leaf 2923661812) (.leaf 498340164) (.leaf 872516761) .empty .empty .empty)
      (.node (.leaf 1382871091) (.leaf 73138816) (.leaf 3064665201) (.leaf 1912807600) (.leaf 5007340) .empty .empty .empty)
      (.node (.leaf 890841328) (.leaf 1176100490) (.leaf 78740709) (.leaf 140032529) (.leaf 2298566796) .empty .empty .empty))
    (.node
      (.node (.leaf 80746826) (.leaf 1949397625) (.leaf 2265073823) (.leaf 3575779472) (.leaf 201388166) (.leaf 1986046021) .empty .empty)
      (.node (.leaf 2516633860) (.leaf 3255196945) (.leaf 808704077) (.leaf 2485654678) (.leaf 55695379) (.leaf 615223041) .empty .empty)
      (.node (.leaf 1357370409) (.leaf 2527083446) (.leaf 1812404352) (.leaf 3843174506) (.leaf 162128949) (.leaf 3865128004) .empty .empty)
      (.node (.leaf 2206212466) (.leaf 2461416208) (.leaf 2720161955) (.leaf 820410958) (.leaf 462326210) (.leaf 1140939560) .empty .empty)
      (.node (.leaf 4254622720) (.leaf 1896886598) (.leaf 1243887682) (.leaf 360814166) (.leaf 3995493505) .empty .empty .empty)
      (.node (.leaf 3813589298) (.leaf 577257631) (.leaf 361585005) (.leaf 1389742146) (.leaf 1148601938) .empty .empty .empty)
      (.node (.leaf 2739406534) (.leaf 2266318126) (.leaf 136661028) (.leaf 2252379924) (.leaf 927221760) .empty .empty .empty)
      (.node (.leaf 1181500374) (.leaf 3939632911) (.leaf 1390457199) (.leaf 940573402) (.leaf 89208743) .empty .empty .empty))
    (.node
      (.node (.leaf 1244033024) (.leaf 4079814485) (.leaf 1384457809) (.leaf 2436866129) (.leaf 1431743233) (.leaf 2047355044) .empty .empty)
      (.node (.leaf 1377843437) (.leaf 2253306512) (.leaf 543320322) (.leaf 1644310152) (.leaf 2235128996) (.leaf 1174409155) .empty .empty)
      (.node (.leaf 886772400) (.leaf 1617119696) (.leaf 3166965796) (.leaf 1638540384) (.leaf 573606302) (.leaf 1084071977) .empty .empty)
      (.node (.leaf 805441969) (.leaf 1948066400) (.leaf 2442166724) (.leaf 11429018) (.leaf 1011091589) (.leaf 2328172048) .empty .empty)
      (.node (.leaf 437320440) (.leaf 1320601632) (.leaf 2150242384) (.leaf 805881246) (.leaf 3458503614) .empty .empty .empty)
      (.node (.leaf 3978985411) (.leaf 170035621) (.leaf 193600103) (.leaf 3546096000) (.leaf 3823166312) .empty .empty .empty)
      (.node (.leaf 875039058) (.leaf 1716521025) (.leaf 557432231) (.leaf 541725387) (.leaf 3255265079) .empty .empty .empty)
      (.node (.leaf 2051695114) (.leaf 3287346739) (.leaf 352901898) (.leaf 2527745168) (.leaf 3595682570) .empty .empty .empty))
    (.node
      (.node (.leaf 3341637057) (.leaf 2005730698) (.leaf 2239779392) (.leaf 3760825383) (.leaf 2458603675) (.leaf 710482245) .empty .empty)
      (.node (.leaf 554734075) (.leaf 1402978) (.leaf 2113934350) (.leaf 35805452) (.leaf 2825377148) (.leaf 1343098778) .empty .empty)
      (.node (.leaf 629364797) (.leaf 4263560344) (.leaf 336394507) (.leaf 2421851201) (.leaf 3977584723) (.leaf 29290837) .empty .empty)
      (.node (.leaf 643674253) (.leaf 4068179978) (.leaf 2167558274) (.leaf 2236980737) (.leaf 1282112178) (.leaf 375426208) .empty .empty)
      (.node (.leaf 681051402) (.leaf 2912857109) (.leaf 1297193832) (.leaf 2846259714) (.leaf 2282072177) .empty .empty .empty)
      (.node (.leaf 323260743) (.leaf 437568960) (.leaf 1661632592) (.leaf 2590957773) (.leaf 36055042) .empty .empty .empty)
      (.node (.leaf 4128653534) (.leaf 404964962) (.leaf 1660598565) (.leaf 750000392) (.leaf 3246931553) .empty .empty .empty)
      (.node (.leaf 2811201059) (.leaf 573560035) (.leaf 881694242) (.leaf 1991315458) (.leaf 1439132593) .empty .empty .empty))
    (.node
      (.node (.leaf 3339262532) (.leaf 2158489886) (.leaf 1295311395) (.leaf 71397922) (.leaf 3228189896) (.leaf 105462824) .empty .empty)
      (.node (.leaf 1633800356) (.leaf 822502544) (.leaf 2736835912) (.leaf 2199077217) (.leaf 277022888) (.leaf 24778432) .empty .empty)
      (.node (.leaf 3090366098) (.leaf 597689961) (.leaf 3318851078) (.leaf 2189719736) (.leaf 3355796850) (.leaf 318804743) .empty .empty)
      (.node (.leaf 3925647980) (.leaf 3892342438) (.leaf 982871384) (.leaf 2181998760) (.leaf 579999344) .empty .empty .empty)
      (.node (.leaf 2420047874) (.leaf 1213237528) (.leaf 1129454611) (.leaf 2997967918) (.leaf 3816494815) .empty .empty .empty)
      (.node (.leaf 1476416097) (.leaf 3543056951) (.leaf 1116377251) (.leaf 70470668) (.leaf 1977688648) .empty .empty .empty)
      (.node (.leaf 12264409) (.leaf 2386827308) (.leaf 4342547) (.leaf 809894960) (.leaf 2282304891) .empty .empty .empty)
      (.node (.leaf 3246869040) (.leaf 2499547535) (.leaf 2415630596) (.leaf 1149570618) (.leaf 2841498635) .empty .empty .empty))
    (.node
      (.node (.leaf 1073803548) (.leaf 477902544) (.leaf 806496116) (.leaf 376803114) (.leaf 595707565) (.leaf 2158007703) .empty .empty)
      (.node (.leaf 269877394) (.leaf 11049475) (.leaf 2000359018) (.leaf 1040265434) (.leaf 3503400512) (.leaf 2203149328) .empty .empty)
      (.node (.leaf 2975238332) (.leaf 1312623817) (.leaf 210251781) (.leaf 3599001346) (.leaf 1880195615) (.leaf 4177817747) .empty .empty)
      (.node (.leaf 620504815) (.leaf 1724171322) (.leaf 2116250504) (.leaf 3861259469) (.leaf 2164851789) .empty .empty .empty)
      (.node (.leaf 3627538705) (.leaf 806377481) (.leaf 2598650904) (.leaf 408255782) (.leaf 348028934) .empty .empty .empty)
      (.node (.leaf 261503048) (.leaf 852361732) (.leaf 2097424769) (.leaf 1145127313) (.leaf 2201331112) .empty .empty .empty)
      (.node (.leaf 2349166783) (.leaf 4163144748) (.leaf 344289316) (.leaf 3037027450) (.leaf 881622578) .empty .empty .empty)
      (.node (.leaf 772233671) (.leaf 2233615960) (.leaf 2339672091) (.leaf 29892728) (.leaf 3430827010) .empty .empty .empty)))

theorem tree_14_07_zero : tree_14_07.getBit 0 = true := by decide +kernel
theorem tree_14_07_cov : allCoverEven tree_14_07 14 11197 5592 0 = true := by decide +kernel

def stages_14 : List (Nat × List (Nat × Word32Tree)) :=
  [
    (1359390564607, [(11069, tree_14_00), (11093, tree_14_01), (11071, tree_14_02)]),
    (1347626413267, [(11003, tree_14_03), (11087, tree_14_04), (11047, tree_14_05)]),
    (123827623, [(11059, tree_14_06), (11197, tree_14_07)])
  ]

theorem pass_14_ok : stagedTreeSieve stages_14 10999 = [14, 15] := by decide +kernel

end SuranyiSieve
