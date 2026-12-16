module

public import SuranyiProof.SieveDefs
import SuranyiProof.SieveTrees_11

@[expose] public section

namespace SuranyiSieve

def tree_12_00 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 2148223369) (.leaf 169118540) (.leaf 913623832) .empty .empty .empty .empty .empty)
      (.node (.leaf 3373356700) (.leaf 1218819457) (.leaf 2400221699) .empty .empty .empty .empty .empty)
      (.node (.leaf 87766833) (.leaf 1141080320) (.leaf 80291925) .empty .empty .empty .empty .empty)
      (.node (.leaf 2606991603) (.leaf 2162437717) (.leaf 2158104905) .empty .empty .empty .empty .empty)
      (.node (.leaf 2654142902) (.leaf 2430731152) (.leaf 3356541346) .empty .empty .empty .empty .empty)
      (.node (.leaf 1015154242) (.leaf 1233795317) (.leaf 3777085664) .empty .empty .empty .empty .empty)
      (.node (.leaf 3781501248) (.leaf 1082222370) (.leaf 2609804003) .empty .empty .empty .empty .empty)
      (.node (.leaf 2839655922) (.leaf 138806784) (.leaf 1098289953) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3473806476) (.leaf 3775701581) (.leaf 3885340476) .empty .empty .empty .empty .empty)
      (.node (.leaf 2383620814) (.leaf 1914733906) (.leaf 1313940224) .empty .empty .empty .empty .empty)
      (.node (.leaf 3705316757) (.leaf 67704416) (.leaf 3093500288) .empty .empty .empty .empty .empty)
      (.node (.leaf 1825246600) (.leaf 3328852051) (.leaf 2791653640) .empty .empty .empty .empty .empty)
      (.node (.leaf 2594430870) (.leaf 3505014899) (.leaf 3499499632) .empty .empty .empty .empty .empty)
      (.node (.leaf 776503838) (.leaf 2720530812) (.leaf 389584902) .empty .empty .empty .empty .empty)
      (.node (.leaf 555476266) (.leaf 2287534440) (.leaf 857215593) .empty .empty .empty .empty .empty)
      (.node (.leaf 202554353) (.leaf 2415531036) (.leaf 2246204505) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1574992128) (.leaf 79875168) (.leaf 4135158630) .empty .empty .empty .empty .empty)
      (.node (.leaf 729188504) (.leaf 104245260) (.leaf 3427586881) .empty .empty .empty .empty .empty)
      (.node (.leaf 1293194252) (.leaf 3492320332) (.leaf 34612031) .empty .empty .empty .empty .empty)
      (.node (.leaf 3625633609) (.leaf 2495727756) (.leaf 524330632) .empty .empty .empty .empty .empty)
      (.node (.leaf 1211655290) (.leaf 184831121) (.leaf 566131) .empty .empty .empty .empty .empty)
      (.node (.leaf 3939238183) (.leaf 273550512) (.leaf 1384533120) .empty .empty .empty .empty .empty)
      (.node (.leaf 2277730839) (.leaf 84029524) (.leaf 2452881600) .empty .empty .empty .empty .empty)
      (.node (.leaf 4179215477) (.leaf 206374593) (.leaf 1629428450) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2987393100) (.leaf 1015290379) (.leaf 2370721973) .empty .empty .empty .empty .empty)
      (.node (.leaf 2462384962) (.leaf 808291901) (.leaf 1845635814) .empty .empty .empty .empty .empty)
      (.node (.leaf 1004033027) (.leaf 1952154536) (.leaf 3653239744) .empty .empty .empty .empty .empty)
      (.node (.leaf 945826522) (.leaf 1852362771) (.leaf 2572984472) .empty .empty .empty .empty .empty)
      (.node (.leaf 3737795381) (.leaf 3113800024) (.leaf 763954305) .empty .empty .empty .empty .empty)
      (.node (.leaf 2991154284) (.leaf 2207040265) (.leaf 20228878) .empty .empty .empty .empty .empty)
      (.node (.leaf 3000357040) (.leaf 1543569988) (.leaf 911248531) .empty .empty .empty .empty .empty)
      (.node (.leaf 537023427) (.leaf 1198701445) (.leaf 4672512) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 811415960) (.leaf 2220060944) (.leaf 2866725574) .empty .empty .empty .empty .empty)
      (.node (.leaf 3906090248) (.leaf 3510678605) (.leaf 167905808) .empty .empty .empty .empty .empty)
      (.node (.leaf 608699173) (.leaf 3463508495) (.leaf 3998937216) .empty .empty .empty .empty .empty)
      (.node (.leaf 1640433923) (.leaf 3951722744) (.leaf 3297899088) .empty .empty .empty .empty .empty)
      (.node (.leaf 2684051969) (.leaf 2428807916) (.leaf 68424066) .empty .empty .empty .empty .empty)
      (.node (.leaf 2252357708) (.leaf 2835910610) (.leaf 683672176) .empty .empty .empty .empty .empty)
      (.node (.leaf 1245831826) (.leaf 1114048747) (.leaf 1090347718) .empty .empty .empty .empty .empty)
      (.node (.leaf 1438712053) (.leaf 91916594) .empty .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1191710216) (.leaf 3323495219) (.leaf 824839486) .empty .empty .empty .empty .empty)
      (.node (.leaf 27739780) (.leaf 268720466) (.leaf 1042221236) .empty .empty .empty .empty .empty)
      (.node (.leaf 713043813) (.leaf 2699830017) (.leaf 2777876691) .empty .empty .empty .empty .empty)
      (.node (.leaf 1858113730) (.leaf 242033730) (.leaf 914436224) .empty .empty .empty .empty .empty)
      (.node (.leaf 1116878640) (.leaf 910207394) (.leaf 3831542404) .empty .empty .empty .empty .empty)
      (.node (.leaf 484983770) (.leaf 450399787) (.leaf 2692962408) .empty .empty .empty .empty .empty)
      (.node (.leaf 909361624) (.leaf 3976758785) (.leaf 1176685861) .empty .empty .empty .empty .empty)
      (.node (.leaf 2820018754) (.leaf 3706738756) .empty .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2368083490) (.leaf 2353445408) (.leaf 2200863200) .empty .empty .empty .empty .empty)
      (.node (.leaf 2261604485) (.leaf 973242881) (.leaf 2842787924) .empty .empty .empty .empty .empty)
      (.node (.leaf 3666417157) (.leaf 1384846326) (.leaf 1077998648) .empty .empty .empty .empty .empty)
      (.node (.leaf 3280094232) (.leaf 3263969928) (.leaf 3356505106) .empty .empty .empty .empty .empty)
      (.node (.leaf 2487328007) (.leaf 2693483084) (.leaf 1603571347) .empty .empty .empty .empty .empty)
      (.node (.leaf 2023957164) (.leaf 353389225) (.leaf 708579223) .empty .empty .empty .empty .empty)
      (.node (.leaf 3580272392) (.leaf 1140890260) (.leaf 59506817) .empty .empty .empty .empty .empty)
      (.node (.leaf 1369440978) (.leaf 634210944) .empty .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 4001628647) (.leaf 3359901444) (.leaf 793545990) .empty .empty .empty .empty .empty)
      (.node (.leaf 2290410002) (.leaf 2171072222) (.leaf 2458994384) .empty .empty .empty .empty .empty)
      (.node (.leaf 2331017093) (.leaf 1891661449) (.leaf 2285145666) .empty .empty .empty .empty .empty)
      (.node (.leaf 3684767806) (.leaf 1157762074) (.leaf 3300722970) .empty .empty .empty .empty .empty)
      (.node (.leaf 1218003808) (.leaf 3629155129) (.leaf 592058226) .empty .empty .empty .empty .empty)
      (.node (.leaf 2735886928) (.leaf 3535363444) (.leaf 780012194) .empty .empty .empty .empty .empty)
      (.node (.leaf 138742560) (.leaf 2292717698) (.leaf 806088837) .empty .empty .empty .empty .empty)
      (.node (.leaf 1497671736) (.leaf 806879364) .empty .empty .empty .empty .empty .empty)))

theorem tree_12_00_zero : tree_12_00.getBit 0 = true := by decide +kernel
theorem tree_12_00_cov : allCoverEven tree_12_00 12 6007 2998 0 = true := by decide +kernel

def tree_12_01 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 415506933) (.leaf 2045059602) (.leaf 3521425840) .empty .empty .empty .empty .empty)
      (.node (.leaf 1343681284) (.leaf 1472254517) (.leaf 276218108) .empty .empty .empty .empty .empty)
      (.node (.leaf 798099521) (.leaf 1794279796) (.leaf 3777907491) .empty .empty .empty .empty .empty)
      (.node (.leaf 2184980101) (.leaf 386253850) (.leaf 2706376216) .empty .empty .empty .empty .empty)
      (.node (.leaf 1079129194) (.leaf 228606585) (.leaf 1275241573) .empty .empty .empty .empty .empty)
      (.node (.leaf 1643145442) (.leaf 410659301) (.leaf 352782440) .empty .empty .empty .empty .empty)
      (.node (.leaf 4125892776) (.leaf 3593373344) (.leaf 1755233942) .empty .empty .empty .empty .empty)
      (.node (.leaf 8362511) (.leaf 1278074427) (.leaf 191899412) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3833794787) (.leaf 1241791075) (.leaf 3759735300) .empty .empty .empty .empty .empty)
      (.node (.leaf 163023361) (.leaf 270049291) (.leaf 2604856453) .empty .empty .empty .empty .empty)
      (.node (.leaf 2299530498) (.leaf 1379302947) (.leaf 2034563232) .empty .empty .empty .empty .empty)
      (.node (.leaf 73430533) (.leaf 2403611810) (.leaf 3391834091) .empty .empty .empty .empty .empty)
      (.node (.leaf 2853467876) (.leaf 2348876000) (.leaf 509208381) .empty .empty .empty .empty .empty)
      (.node (.leaf 1231886183) (.leaf 2009629656) (.leaf 1684834133) .empty .empty .empty .empty .empty)
      (.node (.leaf 1034913934) (.leaf 546709714) (.leaf 584361482) .empty .empty .empty .empty .empty)
      (.node (.leaf 550407547) (.leaf 2795735005) (.leaf 1612875497) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 246229832) (.leaf 2574668948) (.leaf 2185811955) .empty .empty .empty .empty .empty)
      (.node (.leaf 305402638) (.leaf 1144091782) (.leaf 611067360) .empty .empty .empty .empty .empty)
      (.node (.leaf 1762322884) (.leaf 813765968) (.leaf 1200357785) .empty .empty .empty .empty .empty)
      (.node (.leaf 19136514) (.leaf 849740851) (.leaf 1287266641) .empty .empty .empty .empty .empty)
      (.node (.leaf 55338016) (.leaf 21010480) (.leaf 1714596002) .empty .empty .empty .empty .empty)
      (.node (.leaf 55460055) (.leaf 218959767) (.leaf 1787263253) .empty .empty .empty .empty .empty)
      (.node (.leaf 1321288259) (.leaf 180372137) (.leaf 3423291428) .empty .empty .empty .empty .empty)
      (.node (.leaf 866264891) (.leaf 271140914) (.leaf 2314341106) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1147178600) (.leaf 1083649800) (.leaf 482402993) .empty .empty .empty .empty .empty)
      (.node (.leaf 1628700961) (.leaf 94477376) (.leaf 3654844973) .empty .empty .empty .empty .empty)
      (.node (.leaf 2686083765) (.leaf 2441487513) (.leaf 2704853521) .empty .empty .empty .empty .empty)
      (.node (.leaf 3019987042) (.leaf 133246350) (.leaf 3348332591) .empty .empty .empty .empty .empty)
      (.node (.leaf 1647116844) (.leaf 1428469382) (.leaf 1435246009) .empty .empty .empty .empty .empty)
      (.node (.leaf 274825351) (.leaf 2796212516) (.leaf 1392591172) .empty .empty .empty .empty .empty)
      (.node (.leaf 95176619) (.leaf 886396203) (.leaf 4030993226) .empty .empty .empty .empty .empty)
      (.node (.leaf 481473620) (.leaf 2166739020) (.leaf 2290999493) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3731021004) (.leaf 1344521353) (.leaf 1145140261) .empty .empty .empty .empty .empty)
      (.node (.leaf 3215203480) (.leaf 3248816900) (.leaf 3285845686) .empty .empty .empty .empty .empty)
      (.node (.leaf 1315786169) (.leaf 1438163678) (.leaf 60437344) .empty .empty .empty .empty .empty)
      (.node (.leaf 2179010696) (.leaf 2334724516) (.leaf 2762861503) .empty .empty .empty .empty .empty)
      (.node (.leaf 960439364) (.leaf 811698753) (.leaf 2220574374) .empty .empty .empty .empty .empty)
      (.node (.leaf 1532196945) (.leaf 19995654) (.leaf 175374661) .empty .empty .empty .empty .empty)
      (.node (.leaf 24781895) (.leaf 1403023396) (.leaf 2013409752) .empty .empty .empty .empty .empty)
      (.node (.leaf 160995595) (.leaf 4232155336) (.leaf 2898573312) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 168897457) (.leaf 3501006172) (.leaf 2555647576) .empty .empty .empty .empty .empty)
      (.node (.leaf 16785489) (.leaf 1961406066) (.leaf 235372564) .empty .empty .empty .empty .empty)
      (.node (.leaf 961036113) (.leaf 87650473) (.leaf 952533010) .empty .empty .empty .empty .empty)
      (.node (.leaf 111218386) (.leaf 273738444) (.leaf 536891908) .empty .empty .empty .empty .empty)
      (.node (.leaf 1685243310) (.leaf 2152483133) (.leaf 168534642) .empty .empty .empty .empty .empty)
      (.node (.leaf 490459983) (.leaf 2421724934) (.leaf 727062988) .empty .empty .empty .empty .empty)
      (.node (.leaf 3987900720) (.leaf 1607516457) (.leaf 581476868) .empty .empty .empty .empty .empty)
      (.node (.leaf 1333024617) (.leaf 2605981722) (.leaf 19273344) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2185252173) (.leaf 3809205376) (.leaf 840624715) .empty .empty .empty .empty .empty)
      (.node (.leaf 1386952777) (.leaf 579519140) (.leaf 154144785) .empty .empty .empty .empty .empty)
      (.node (.leaf 556843790) (.leaf 2392459329) (.leaf 17842816) .empty .empty .empty .empty .empty)
      (.node (.leaf 48671814) (.leaf 3979784622) (.leaf 539501088) .empty .empty .empty .empty .empty)
      (.node (.leaf 806619664) (.leaf 41948970) (.leaf 1498941215) .empty .empty .empty .empty .empty)
      (.node (.leaf 2408341541) (.leaf 1213141081) (.leaf 1210716144) .empty .empty .empty .empty .empty)
      (.node (.leaf 206735991) (.leaf 1628047686) (.leaf 2651935168) .empty .empty .empty .empty .empty)
      (.node (.leaf 1850121429) (.leaf 22025864) .empty .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2176853050) (.leaf 1984195670) (.leaf 2280235426) .empty .empty .empty .empty .empty)
      (.node (.leaf 1573442784) (.leaf 4047810832) (.leaf 3949545916) .empty .empty .empty .empty .empty)
      (.node (.leaf 2424919632) (.leaf 1660421889) (.leaf 2725272603) .empty .empty .empty .empty .empty)
      (.node (.leaf 1856772452) (.leaf 1083624342) (.leaf 2581594121) .empty .empty .empty .empty .empty)
      (.node (.leaf 721445283) (.leaf 1849608192) (.leaf 1216811779) .empty .empty .empty .empty .empty)
      (.node (.leaf 2687083714) (.leaf 1107298914) (.leaf 3225502784) .empty .empty .empty .empty .empty)
      (.node (.leaf 2441699897) (.leaf 2288828518) (.leaf 814275266) .empty .empty .empty .empty .empty)
      (.node (.leaf 1149357141) (.leaf 1359020864) .empty .empty .empty .empty .empty .empty)))

theorem tree_12_01_zero : tree_12_01.getBit 0 = true := by decide +kernel
theorem tree_12_01_cov : allCoverEven tree_12_01 12 6073 3031 0 = true := by decide +kernel

def tree_12_02 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 131092491) (.leaf 196816552) (.leaf 2705637391) .empty .empty .empty .empty .empty)
      (.node (.leaf 1576826839) (.leaf 2450359863) (.leaf 361140384) .empty .empty .empty .empty .empty)
      (.node (.leaf 1209028789) (.leaf 1091276114) (.leaf 4073589185) .empty .empty .empty .empty .empty)
      (.node (.leaf 282201836) (.leaf 639254637) (.leaf 1890355232) .empty .empty .empty .empty .empty)
      (.node (.leaf 3870393614) (.leaf 3009162176) (.leaf 4032879191) .empty .empty .empty .empty .empty)
      (.node (.leaf 3837977873) (.leaf 1344669207) (.leaf 2990890010) .empty .empty .empty .empty .empty)
      (.node (.leaf 2225688758) (.leaf 1897498977) (.leaf 2709390594) .empty .empty .empty .empty .empty)
      (.node (.leaf 3589376434) (.leaf 477909970) (.leaf 423333007) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1619669536) (.leaf 725762226) (.leaf 2193968835) .empty .empty .empty .empty .empty)
      (.node (.leaf 1078038598) (.leaf 956629683) (.leaf 587468836) .empty .empty .empty .empty .empty)
      (.node (.leaf 424707417) (.leaf 2739965080) (.leaf 2198996038) .empty .empty .empty .empty .empty)
      (.node (.leaf 49033347) (.leaf 136057868) (.leaf 877906118) .empty .empty .empty .empty .empty)
      (.node (.leaf 4157115521) (.leaf 2547016769) (.leaf 139743573) .empty .empty .empty .empty .empty)
      (.node (.leaf 2439649312) (.leaf 1888343218) (.leaf 1646762901) .empty .empty .empty .empty .empty)
      (.node (.leaf 1349124491) (.leaf 3154353105) (.leaf 143166861) .empty .empty .empty .empty .empty)
      (.node (.leaf 168304782) (.leaf 160600768) (.leaf 3226566916) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3563454593) (.leaf 809803798) (.leaf 837800610) .empty .empty .empty .empty .empty)
      (.node (.leaf 571492516) (.leaf 3434741954) (.leaf 2189900802) .empty .empty .empty .empty .empty)
      (.node (.leaf 444620506) (.leaf 157864448) (.leaf 3579947028) .empty .empty .empty .empty .empty)
      (.node (.leaf 408101130) (.leaf 2957089908) (.leaf 3658580707) .empty .empty .empty .empty .empty)
      (.node (.leaf 1692740096) (.leaf 746921046) (.leaf 738875010) .empty .empty .empty .empty .empty)
      (.node (.leaf 2257401563) (.leaf 2234741009) (.leaf 1073766406) .empty .empty .empty .empty .empty)
      (.node (.leaf 2014225537) (.leaf 321545344) (.leaf 3489795266) .empty .empty .empty .empty .empty)
      (.node (.leaf 3841034855) (.leaf 3296072800) (.leaf 3324510720) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 155929569) (.leaf 2916430251) (.leaf 4199417745) .empty .empty .empty .empty .empty)
      (.node (.leaf 529352956) (.leaf 2162925670) (.leaf 3267440147) .empty .empty .empty .empty .empty)
      (.node (.leaf 1141696984) (.leaf 1619922824) (.leaf 2727489540) .empty .empty .empty .empty .empty)
      (.node (.leaf 1184105252) (.leaf 2692022351) (.leaf 3628843928) .empty .empty .empty .empty .empty)
      (.node (.leaf 18488456) (.leaf 842011653) (.leaf 2241287944) .empty .empty .empty .empty .empty)
      (.node (.leaf 391185010) (.leaf 1373406688) (.leaf 294028899) .empty .empty .empty .empty .empty)
      (.node (.leaf 2273219687) (.leaf 154534296) (.leaf 1078189722) .empty .empty .empty .empty .empty)
      (.node (.leaf 3373555777) (.leaf 3321162064) (.leaf 74718034) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 175773009) (.leaf 1685332752) (.leaf 1494561295) .empty .empty .empty .empty .empty)
      (.node (.leaf 3922790017) (.leaf 4131785130) (.leaf 1452988953) .empty .empty .empty .empty .empty)
      (.node (.leaf 806620200) (.leaf 3694658565) (.leaf 3399000357) .empty .empty .empty .empty .empty)
      (.node (.leaf 787564585) (.leaf 1136731117) (.leaf 604697034) .empty .empty .empty .empty .empty)
      (.node (.leaf 570446684) (.leaf 244919869) (.leaf 706333863) .empty .empty .empty .empty .empty)
      (.node (.leaf 3774259783) (.leaf 1266944058) (.leaf 505095996) .empty .empty .empty .empty .empty)
      (.node (.leaf 2684624951) (.leaf 341908142) (.leaf 1526243992) .empty .empty .empty .empty .empty)
      (.node (.leaf 2280243434) (.leaf 2417162964) (.leaf 550) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2835897314) (.leaf 4104552456) (.leaf 2189500984) .empty .empty .empty .empty .empty)
      (.node (.leaf 541396572) (.leaf 1052905146) (.leaf 2986486328) .empty .empty .empty .empty .empty)
      (.node (.leaf 2520961579) (.leaf 4199306156) (.leaf 2957736773) .empty .empty .empty .empty .empty)
      (.node (.leaf 487810070) (.leaf 227422256) (.leaf 1753649511) .empty .empty .empty .empty .empty)
      (.node (.leaf 16495748) (.leaf 996294734) (.leaf 3187818692) .empty .empty .empty .empty .empty)
      (.node (.leaf 3300961568) (.leaf 228770865) (.leaf 2684893641) .empty .empty .empty .empty .empty)
      (.node (.leaf 1349838805) (.leaf 2209158496) (.leaf 151004238) .empty .empty .empty .empty .empty)
      (.node (.leaf 1417503290) (.leaf 2658979335) .empty .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2132431621) (.leaf 3797072444) (.leaf 1968900681) .empty .empty .empty .empty .empty)
      (.node (.leaf 1190143257) (.leaf 1963110115) (.leaf 55210000) .empty .empty .empty .empty .empty)
      (.node (.leaf 2669450072) (.leaf 546840840) (.leaf 1854949392) .empty .empty .empty .empty .empty)
      (.node (.leaf 4117958757) (.leaf 540845505) (.leaf 907101496) .empty .empty .empty .empty .empty)
      (.node (.leaf 808782643) (.leaf 2494589761) (.leaf 1657369366) .empty .empty .empty .empty .empty)
      (.node (.leaf 174099669) (.leaf 554779237) (.leaf 1858388505) .empty .empty .empty .empty .empty)
      (.node (.leaf 1418555266) (.leaf 308346179) (.leaf 371247632) .empty .empty .empty .empty .empty)
      (.node (.leaf 580659377) (.leaf 1432464848) .empty .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1624378554) (.leaf 795934921) (.leaf 3972911032) .empty .empty .empty .empty .empty)
      (.node (.leaf 1283091458) (.leaf 1578701442) (.leaf 2995326694) .empty .empty .empty .empty .empty)
      (.node (.leaf 3288362369) (.leaf 1157937155) (.leaf 931926275) .empty .empty .empty .empty .empty)
      (.node (.leaf 662856506) (.leaf 2669691957) (.leaf 2174092568) .empty .empty .empty .empty .empty)
      (.node (.leaf 2199233543) (.leaf 1909885306) (.leaf 2210918085) .empty .empty .empty .empty .empty)
      (.node (.leaf 3507765616) (.leaf 204261729) (.leaf 461455890) .empty .empty .empty .empty .empty)
      (.node (.leaf 270791487) (.leaf 671777296) (.leaf 3240933582) .empty .empty .empty .empty .empty)
      (.node (.leaf 1191958) (.leaf 1288717437) .empty .empty .empty .empty .empty .empty)))

theorem tree_12_02_zero : tree_12_02.getBit 0 = true := by decide +kernel
theorem tree_12_02_cov : allCoverEven tree_12_02 12 6029 3009 0 = true := by decide +kernel

def tree_12_03 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 2630496433) (.leaf 2362263149) (.leaf 342036700) .empty .empty .empty .empty .empty)
      (.node (.leaf 1155008776) (.leaf 889206028) (.leaf 2316181521) .empty .empty .empty .empty .empty)
      (.node (.leaf 688095525) (.leaf 1743682951) (.leaf 1147150912) .empty .empty .empty .empty .empty)
      (.node (.leaf 745301946) (.leaf 570714307) (.leaf 2434130850) .empty .empty .empty .empty .empty)
      (.node (.leaf 1312369862) (.leaf 328941837) (.leaf 2298804828) .empty .empty .empty .empty .empty)
      (.node (.leaf 4166176259) (.leaf 285683272) (.leaf 1245822419) .empty .empty .empty .empty .empty)
      (.node (.leaf 1119029972) (.leaf 962742275) (.leaf 2279642784) .empty .empty .empty .empty .empty)
      (.node (.leaf 1814611202) (.leaf 2173348423) (.leaf 2184251079) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2231427109) (.leaf 1882694764) (.leaf 2148705456) .empty .empty .empty .empty .empty)
      (.node (.leaf 2809689188) (.leaf 3323117670) (.leaf 828415362) .empty .empty .empty .empty .empty)
      (.node (.leaf 2295302660) (.leaf 1074138288) (.leaf 1502745508) .empty .empty .empty .empty .empty)
      (.node (.leaf 2240054523) (.leaf 2265795040) (.leaf 3114132820) .empty .empty .empty .empty .empty)
      (.node (.leaf 2149581187) (.leaf 4089776594) (.leaf 1167336488) .empty .empty .empty .empty .empty)
      (.node (.leaf 1108090351) (.leaf 3193223108) (.leaf 561621137) .empty .empty .empty .empty .empty)
      (.node (.leaf 2215389709) (.leaf 3588444370) (.leaf 3759380034) .empty .empty .empty .empty .empty)
      (.node (.leaf 446704427) (.leaf 2498976004) (.leaf 1258685404) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3977842560) (.leaf 3711287555) (.leaf 522198669) .empty .empty .empty .empty .empty)
      (.node (.leaf 2189607119) (.leaf 50967193) (.leaf 2710386200) .empty .empty .empty .empty .empty)
      (.node (.leaf 1232266357) (.leaf 1548988442) (.leaf 3307210274) .empty .empty .empty .empty .empty)
      (.node (.leaf 2318238928) (.leaf 394463375) (.leaf 1151089264) .empty .empty .empty .empty .empty)
      (.node (.leaf 56683917) (.leaf 604291792) (.leaf 1615334567) .empty .empty .empty .empty .empty)
      (.node (.leaf 980029522) (.leaf 529682690) (.leaf 72449061) .empty .empty .empty .empty .empty)
      (.node (.leaf 3063169192) (.leaf 1297977867) (.leaf 2840595142) .empty .empty .empty .empty .empty)
      (.node (.leaf 745816077) (.leaf 884150811) (.leaf 325466081) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 89093645) (.leaf 1484435579) (.leaf 1124275890) .empty .empty .empty .empty .empty)
      (.node (.leaf 1282572778) (.leaf 321455718) (.leaf 2067112234) .empty .empty .empty .empty .empty)
      (.node (.leaf 230214583) (.leaf 2179219973) (.leaf 1828931855) .empty .empty .empty .empty .empty)
      (.node (.leaf 2854619609) (.leaf 1402640384) (.leaf 2153405763) .empty .empty .empty .empty .empty)
      (.node (.leaf 1436970011) (.leaf 714289536) (.leaf 3291771594) .empty .empty .empty .empty .empty)
      (.node (.leaf 1698256004) (.leaf 2335213640) (.leaf 256115414) .empty .empty .empty .empty .empty)
      (.node (.leaf 715137058) (.leaf 3533901333) (.leaf 3896625440) .empty .empty .empty .empty .empty)
      (.node (.leaf 3182428233) (.leaf 939592742) (.leaf 2555350928) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 589857426) (.leaf 1484858914) (.leaf 592085122) .empty .empty .empty .empty .empty)
      (.node (.leaf 1886127521) (.leaf 289854542) (.leaf 1545646708) .empty .empty .empty .empty .empty)
      (.node (.leaf 49701176) (.leaf 2326869668) (.leaf 78776352) .empty .empty .empty .empty .empty)
      (.node (.leaf 1187979913) (.leaf 1105789536) (.leaf 2148274770) .empty .empty .empty .empty .empty)
      (.node (.leaf 2024021352) (.leaf 841226668) (.leaf 1389429413) .empty .empty .empty .empty .empty)
      (.node (.leaf 1180064553) (.leaf 1216171968) (.leaf 1711374612) .empty .empty .empty .empty .empty)
      (.node (.leaf 906034881) (.leaf 3689972744) (.leaf 1468284673) .empty .empty .empty .empty .empty)
      (.node (.leaf 136503473) (.leaf 2953930809) (.leaf 33757409) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2542715940) (.leaf 1504188480) (.leaf 67710424) .empty .empty .empty .empty .empty)
      (.node (.leaf 638589540) (.leaf 1954121319) (.leaf 2101398700) .empty .empty .empty .empty .empty)
      (.node (.leaf 755798990) (.leaf 3694416432) (.leaf 988988114) .empty .empty .empty .empty .empty)
      (.node (.leaf 1964928078) (.leaf 1343879861) (.leaf 1847003652) .empty .empty .empty .empty .empty)
      (.node (.leaf 741263773) (.leaf 148055) (.leaf 2701086857) .empty .empty .empty .empty .empty)
      (.node (.leaf 2433623306) (.leaf 1148325965) (.leaf 2159457668) .empty .empty .empty .empty .empty)
      (.node (.leaf 352580160) (.leaf 608729984) (.leaf 2527592504) .empty .empty .empty .empty .empty)
      (.node (.leaf 3859608378) (.leaf 3281667264) (.leaf 239712) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3120571289) (.leaf 370169345) (.leaf 807150610) .empty .empty .empty .empty .empty)
      (.node (.leaf 3529769272) (.leaf 865051730) (.leaf 1078632072) .empty .empty .empty .empty .empty)
      (.node (.leaf 3540712470) (.leaf 607621402) (.leaf 2216954499) .empty .empty .empty .empty .empty)
      (.node (.leaf 2150242584) (.leaf 373915681) (.leaf 4052495994) .empty .empty .empty .empty .empty)
      (.node (.leaf 1291208983) (.leaf 3574210562) (.leaf 2197287483) .empty .empty .empty .empty .empty)
      (.node (.leaf 2183817232) (.leaf 3491563753) (.leaf 423630854) .empty .empty .empty .empty .empty)
      (.node (.leaf 1960467009) (.leaf 546595112) (.leaf 2861256844) .empty .empty .empty .empty .empty)
      (.node (.leaf 2157647750) (.leaf 2244857681) .empty .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 767843585) (.leaf 1145724532) (.leaf 2165390002) .empty .empty .empty .empty .empty)
      (.node (.leaf 1279041987) (.leaf 549215008) (.leaf 10507651) .empty .empty .empty .empty .empty)
      (.node (.leaf 2173446338) (.leaf 210491776) (.leaf 310935907) .empty .empty .empty .empty .empty)
      (.node (.leaf 1260757008) (.leaf 1397699104) (.leaf 3123743315) .empty .empty .empty .empty .empty)
      (.node (.leaf 193627554) (.leaf 2591711793) (.leaf 2851739730) .empty .empty .empty .empty .empty)
      (.node (.leaf 2383446107) (.leaf 1283621229) (.leaf 960708271) .empty .empty .empty .empty .empty)
      (.node (.leaf 1930959668) (.leaf 2872760467) (.leaf 4212561601) .empty .empty .empty .empty .empty)
      (.node (.leaf 1917184028) (.leaf 3230526611) .empty .empty .empty .empty .empty .empty)))

theorem tree_12_03_zero : tree_12_03.getBit 0 = true := by decide +kernel
theorem tree_12_03_cov : allCoverEven tree_12_03 12 6067 3028 0 = true := by decide +kernel

def tree_12_04 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 907036875) (.leaf 1922248720) (.leaf 1376197281) .empty .empty .empty .empty .empty)
      (.node (.leaf 35067118) (.leaf 388138064) (.leaf 2559852641) .empty .empty .empty .empty .empty)
      (.node (.leaf 266094821) (.leaf 4162846977) (.leaf 2600522757) .empty .empty .empty .empty .empty)
      (.node (.leaf 1128298284) (.leaf 3810280983) (.leaf 663295788) .empty .empty .empty .empty .empty)
      (.node (.leaf 1566765365) (.leaf 1260537960) (.leaf 2162264705) .empty .empty .empty .empty .empty)
      (.node (.leaf 2688138446) (.leaf 1381639282) (.leaf 2847079940) .empty .empty .empty .empty .empty)
      (.node (.leaf 55871643) (.leaf 1260391562) (.leaf 603211181) .empty .empty .empty .empty .empty)
      (.node (.leaf 648350848) (.leaf 1126196352) (.leaf 1738856492) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 34085170) (.leaf 850571969) (.leaf 2483654691) .empty .empty .empty .empty .empty)
      (.node (.leaf 1318070420) (.leaf 2400192787) (.leaf 1209040176) .empty .empty .empty .empty .empty)
      (.node (.leaf 444080257) (.leaf 3511458051) (.leaf 3892760065) .empty .empty .empty .empty .empty)
      (.node (.leaf 3587252313) (.leaf 16912796) (.leaf 557327250) .empty .empty .empty .empty .empty)
      (.node (.leaf 1312058432) (.leaf 1485071397) (.leaf 2425394) .empty .empty .empty .empty .empty)
      (.node (.leaf 1045111664) (.leaf 1543734943) (.leaf 1624499734) .empty .empty .empty .empty .empty)
      (.node (.leaf 1027180044) (.leaf 4102383681) (.leaf 1464354146) .empty .empty .empty .empty .empty)
      (.node (.leaf 1391199513) (.leaf 2160345144) (.leaf 1972644838) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1150523973) (.leaf 2995211065) (.leaf 1446128240) .empty .empty .empty .empty .empty)
      (.node (.leaf 1405110402) (.leaf 543757860) (.leaf 310658060) .empty .empty .empty .empty .empty)
      (.node (.leaf 1660812391) (.leaf 69528971) (.leaf 1530059201) .empty .empty .empty .empty .empty)
      (.node (.leaf 506612565) (.leaf 1177404682) (.leaf 714409477) .empty .empty .empty .empty .empty)
      (.node (.leaf 1962511940) (.leaf 1033640256) (.leaf 222472753) .empty .empty .empty .empty .empty)
      (.node (.leaf 807496233) (.leaf 1401184806) (.leaf 2717135331) .empty .empty .empty .empty .empty)
      (.node (.leaf 1174702100) (.leaf 168707085) (.leaf 1209502478) .empty .empty .empty .empty .empty)
      (.node (.leaf 4055107330) (.leaf 1378726329) (.leaf 420443994) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 344207137) (.leaf 1203807757) (.leaf 1226911645) .empty .empty .empty .empty .empty)
      (.node (.leaf 1866660549) (.leaf 824512085) (.leaf 48021802) .empty .empty .empty .empty .empty)
      (.node (.leaf 53402476) (.leaf 2025345937) (.leaf 2537840648) .empty .empty .empty .empty .empty)
      (.node (.leaf 3758262408) (.leaf 48764956) (.leaf 1115788580) .empty .empty .empty .empty .empty)
      (.node (.leaf 2764735456) (.leaf 3562820140) (.leaf 2228494624) .empty .empty .empty .empty .empty)
      (.node (.leaf 1007807024) (.leaf 1223896724) (.leaf 2736211205) .empty .empty .empty .empty .empty)
      (.node (.leaf 467841350) (.leaf 589320208) (.leaf 3693326477) .empty .empty .empty .empty .empty)
      (.node (.leaf 4132579442) (.leaf 27263441) (.leaf 3296854328) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3268678547) (.leaf 3315899202) (.leaf 54660244) .empty .empty .empty .empty .empty)
      (.node (.leaf 2754592517) (.leaf 1346519356) (.leaf 2569282314) .empty .empty .empty .empty .empty)
      (.node (.leaf 3761912514) (.leaf 3800567877) (.leaf 2156066100) .empty .empty .empty .empty .empty)
      (.node (.leaf 1145091350) (.leaf 3262221748) (.leaf 560670368) .empty .empty .empty .empty .empty)
      (.node (.leaf 1482982453) (.leaf 2825818217) (.leaf 5129403) .empty .empty .empty .empty .empty)
      (.node (.leaf 584485000) (.leaf 34096898) (.leaf 1438910786) .empty .empty .empty .empty .empty)
      (.node (.leaf 957735125) (.leaf 1191385524) (.leaf 12849250) .empty .empty .empty .empty .empty)
      (.node (.leaf 575907033) (.leaf 1165069356) (.leaf 574645804) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 4180332000) (.leaf 137391567) (.leaf 948490780) .empty .empty .empty .empty .empty)
      (.node (.leaf 4037880416) (.leaf 3267416214) (.leaf 1132544392) .empty .empty .empty .empty .empty)
      (.node (.leaf 3986514170) (.leaf 311163426) (.leaf 4712633) .empty .empty .empty .empty .empty)
      (.node (.leaf 1955478064) (.leaf 1661644384) (.leaf 1962985280) .empty .empty .empty .empty .empty)
      (.node (.leaf 2316152248) (.leaf 3759710730) (.leaf 3558034728) .empty .empty .empty .empty .empty)
      (.node (.leaf 944799944) (.leaf 452000323) (.leaf 1122708705) .empty .empty .empty .empty .empty)
      (.node (.leaf 3292964212) (.leaf 162256616) (.leaf 3284191460) .empty .empty .empty .empty .empty)
      (.node (.leaf 655057095) (.leaf 2483880796) (.leaf 592451616) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1537885272) (.leaf 2751605670) (.leaf 3836158852) .empty .empty .empty .empty .empty)
      (.node (.leaf 667099432) (.leaf 1367975583) (.leaf 191768417) .empty .empty .empty .empty .empty)
      (.node (.leaf 3229653312) (.leaf 605882985) (.leaf 2259289526) .empty .empty .empty .empty .empty)
      (.node (.leaf 309557784) (.leaf 13546726) (.leaf 1729667208) .empty .empty .empty .empty .empty)
      (.node (.leaf 1143009524) (.leaf 571836950) (.leaf 3411280289) .empty .empty .empty .empty .empty)
      (.node (.leaf 711262545) (.leaf 2252730472) (.leaf 3314024580) .empty .empty .empty .empty .empty)
      (.node (.leaf 37635506) (.leaf 1156374) (.leaf 528754693) .empty .empty .empty .empty .empty)
      (.node (.leaf 3719628296) (.leaf 2743872384) (.leaf 129) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 619469859) (.leaf 2414381480) (.leaf 243273936) .empty .empty .empty .empty .empty)
      (.node (.leaf 621439144) (.leaf 11505412) (.leaf 2824540464) .empty .empty .empty .empty .empty)
      (.node (.leaf 2860720139) (.leaf 3476160944) (.leaf 154438925) .empty .empty .empty .empty .empty)
      (.node (.leaf 31830273) (.leaf 1451580482) (.leaf 3560597761) .empty .empty .empty .empty .empty)
      (.node (.leaf 704734676) (.leaf 803740187) (.leaf 1254270195) .empty .empty .empty .empty .empty)
      (.node (.leaf 1377861390) (.leaf 3872917012) (.leaf 705725998) .empty .empty .empty .empty .empty)
      (.node (.leaf 1699846806) (.leaf 89778981) (.leaf 3372570060) .empty .empty .empty .empty .empty)
      (.node (.leaf 2671835399) (.leaf 2542381568) .empty .empty .empty .empty .empty .empty)))

theorem tree_12_04_zero : tree_12_04.getBit 0 = true := by decide +kernel
theorem tree_12_04_cov : allCoverEven tree_12_04 12 6089 3039 0 = true := by decide +kernel

def tree_12_05 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 289890473) (.leaf 268832304) (.leaf 1409747034) .empty .empty .empty .empty .empty)
      (.node (.leaf 304229571) (.leaf 250371863) (.leaf 661013555) .empty .empty .empty .empty .empty)
      (.node (.leaf 548211249) (.leaf 2772833548) (.leaf 553893897) .empty .empty .empty .empty .empty)
      (.node (.leaf 3702530608) (.leaf 1795636926) (.leaf 323945740) .empty .empty .empty .empty .empty)
      (.node (.leaf 402719451) (.leaf 3297247628) (.leaf 2761247364) .empty .empty .empty .empty .empty)
      (.node (.leaf 83959424) (.leaf 1210430160) (.leaf 554177168) .empty .empty .empty .empty .empty)
      (.node (.leaf 3371794623) (.leaf 2493026332) (.leaf 1567695700) .empty .empty .empty .empty .empty)
      (.node (.leaf 1266992650) (.leaf 2412304208) (.leaf 887138531) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 322717344) (.leaf 3028968693) (.leaf 315636520) .empty .empty .empty .empty .empty)
      (.node (.leaf 3280769835) (.leaf 3591700545) (.leaf 1347002400) .empty .empty .empty .empty .empty)
      (.node (.leaf 2019975828) (.leaf 1729700544) (.leaf 4167738858) .empty .empty .empty .empty .empty)
      (.node (.leaf 1074454660) (.leaf 908001474) (.leaf 2458976915) .empty .empty .empty .empty .empty)
      (.node (.leaf 3335133762) (.leaf 1229724914) (.leaf 3859166231) .empty .empty .empty .empty .empty)
      (.node (.leaf 235971034) (.leaf 554323987) (.leaf 2966368355) .empty .empty .empty .empty .empty)
      (.node (.leaf 1263129144) (.leaf 38040210) (.leaf 2109739776) .empty .empty .empty .empty .empty)
      (.node (.leaf 2698127146) (.leaf 86685225) (.leaf 217559237) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 690299082) (.leaf 2324169040) (.leaf 850602072) .empty .empty .empty .empty .empty)
      (.node (.leaf 1490363124) (.leaf 371385148) (.leaf 2015535574) .empty .empty .empty .empty .empty)
      (.node (.leaf 281161976) (.leaf 141382002) (.leaf 3842441314) .empty .empty .empty .empty .empty)
      (.node (.leaf 18288432) (.leaf 701874630) (.leaf 2170586044) .empty .empty .empty .empty .empty)
      (.node (.leaf 409103019) (.leaf 1168450730) (.leaf 3328254144) .empty .empty .empty .empty .empty)
      (.node (.leaf 813877796) (.leaf 1950614390) (.leaf 58853774) .empty .empty .empty .empty .empty)
      (.node (.leaf 1922699074) (.leaf 2879535259) (.leaf 1023449350) .empty .empty .empty .empty .empty)
      (.node (.leaf 691147520) (.leaf 43519023) (.leaf 2846105742) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3507594891) (.leaf 3713403797) (.leaf 196350221) .empty .empty .empty .empty .empty)
      (.node (.leaf 3043784212) (.leaf 1392632926) (.leaf 4606978) .empty .empty .empty .empty .empty)
      (.node (.leaf 3550482618) (.leaf 2789226192) (.leaf 1278227840) .empty .empty .empty .empty .empty)
      (.node (.leaf 596083793) (.leaf 153701617) (.leaf 3040276039) .empty .empty .empty .empty .empty)
      (.node (.leaf 851867525) (.leaf 2764788593) (.leaf 3759396556) .empty .empty .empty .empty .empty)
      (.node (.leaf 108693092) (.leaf 620875093) (.leaf 1695129992) .empty .empty .empty .empty .empty)
      (.node (.leaf 1086071492) (.leaf 809308679) (.leaf 3191361646) .empty .empty .empty .empty .empty)
      (.node (.leaf 3322450770) (.leaf 3276834499) (.leaf 1940476705) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 822151192) (.leaf 151213201) (.leaf 2895271013) .empty .empty .empty .empty .empty)
      (.node (.leaf 827328566) (.leaf 211595728) (.leaf 3221458313) .empty .empty .empty .empty .empty)
      (.node (.leaf 2194367913) (.leaf 67292047) (.leaf 2793526912) .empty .empty .empty .empty .empty)
      (.node (.leaf 3527690439) (.leaf 580867098) (.leaf 346064388) .empty .empty .empty .empty .empty)
      (.node (.leaf 3836223798) (.leaf 1457374484) (.leaf 1074060229) .empty .empty .empty .empty .empty)
      (.node (.leaf 1214558344) (.leaf 765733544) (.leaf 1049139117) .empty .empty .empty .empty .empty)
      (.node (.leaf 3062269880) (.leaf 843925524) (.leaf 2880641538) .empty .empty .empty .empty .empty)
      (.node (.leaf 2853195861) (.leaf 974469388) (.leaf 694567272) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3241092614) (.leaf 2391786878) (.leaf 3289161989) .empty .empty .empty .empty .empty)
      (.node (.leaf 617992948) (.leaf 1713930866) (.leaf 2176853679) .empty .empty .empty .empty .empty)
      (.node (.leaf 103336484) (.leaf 376669696) (.leaf 1645858818) .empty .empty .empty .empty .empty)
      (.node (.leaf 3223399824) (.leaf 553005762) (.leaf 690040936) .empty .empty .empty .empty .empty)
      (.node (.leaf 698353193) (.leaf 19808546) (.leaf 956701836) .empty .empty .empty .empty .empty)
      (.node (.leaf 2471014930) (.leaf 2216959314) (.leaf 1200681113) .empty .empty .empty .empty .empty)
      (.node (.leaf 679043364) (.leaf 3322188856) (.leaf 606942420) .empty .empty .empty .empty .empty)
      (.node (.leaf 4119474572) (.leaf 2690733980) (.leaf 11) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 159532702) (.leaf 2898509831) (.leaf 2058633242) .empty .empty .empty .empty .empty)
      (.node (.leaf 402760920) (.leaf 1720470358) (.leaf 637898541) .empty .empty .empty .empty .empty)
      (.node (.leaf 65285644) (.leaf 2313163328) (.leaf 2500757371) .empty .empty .empty .empty .empty)
      (.node (.leaf 328734216) (.leaf 4165093849) (.leaf 1661534564) .empty .empty .empty .empty .empty)
      (.node (.leaf 2153606772) (.leaf 1880241131) (.leaf 1466015305) .empty .empty .empty .empty .empty)
      (.node (.leaf 951553119) (.leaf 3548136516) (.leaf 672350529) .empty .empty .empty .empty .empty)
      (.node (.leaf 3831829602) (.leaf 1387480117) (.leaf 2639304715) .empty .empty .empty .empty .empty)
      (.node (.leaf 2173386957) (.leaf 574822549) .empty .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 4063023737) (.leaf 2228772355) (.leaf 2663663619) .empty .empty .empty .empty .empty)
      (.node (.leaf 2169920377) (.leaf 2176978966) (.leaf 239108814) .empty .empty .empty .empty .empty)
      (.node (.leaf 2149853735) (.leaf 18927104) (.leaf 1141401930) .empty .empty .empty .empty .empty)
      (.node (.leaf 1413493529) (.leaf 1549197681) (.leaf 2227770482) .empty .empty .empty .empty .empty)
      (.node (.leaf 1421943809) (.leaf 3654357889) (.leaf 1254631039) .empty .empty .empty .empty .empty)
      (.node (.leaf 430540288) (.leaf 984059664) (.leaf 60276969) .empty .empty .empty .empty .empty)
      (.node (.leaf 2439553826) (.leaf 4211521349) (.leaf 1759551518) .empty .empty .empty .empty .empty)
      (.node (.leaf 3898216127) (.leaf 3257201416) .empty .empty .empty .empty .empty .empty)))

theorem tree_12_05_zero : tree_12_05.getBit 0 = true := by decide +kernel
theorem tree_12_05_cov : allCoverEven tree_12_05 12 6053 3021 0 = true := by decide +kernel

def tree_12_06 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 2169106501) (.leaf 724478338) (.leaf 445651329) (.leaf 764320074) .empty .empty .empty .empty)
      (.node (.leaf 3194667950) (.leaf 96530763) (.leaf 3491820756) .empty .empty .empty .empty .empty)
      (.node (.leaf 843196373) (.leaf 2500103323) (.leaf 1075025470) .empty .empty .empty .empty .empty)
      (.node (.leaf 2777733217) (.leaf 3255535845) (.leaf 1640508656) .empty .empty .empty .empty .empty)
      (.node (.leaf 1814375808) (.leaf 2244927712) (.leaf 818282649) .empty .empty .empty .empty .empty)
      (.node (.leaf 2701150741) (.leaf 1582535235) (.leaf 1401544288) .empty .empty .empty .empty .empty)
      (.node (.leaf 2370377185) (.leaf 206873569) (.leaf 755407627) .empty .empty .empty .empty .empty)
      (.node (.leaf 113533185) (.leaf 247401422) (.leaf 1121086612) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 810410445) (.leaf 3940125348) (.leaf 3547055230) (.leaf 505430984) .empty .empty .empty .empty)
      (.node (.leaf 612221957) (.leaf 859808308) (.leaf 2182227891) .empty .empty .empty .empty .empty)
      (.node (.leaf 3747639396) (.leaf 153279497) (.leaf 327812636) .empty .empty .empty .empty .empty)
      (.node (.leaf 4196758714) (.leaf 1420535585) (.leaf 3759543694) .empty .empty .empty .empty .empty)
      (.node (.leaf 561254221) (.leaf 2511744005) (.leaf 312259481) .empty .empty .empty .empty .empty)
      (.node (.leaf 337938026) (.leaf 2188411968) (.leaf 1801281669) .empty .empty .empty .empty .empty)
      (.node (.leaf 37759954) (.leaf 2419246864) (.leaf 1898161688) .empty .empty .empty .empty .empty)
      (.node (.leaf 83905155) (.leaf 3492296813) (.leaf 1383285094) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2484439136) (.leaf 2773043792) (.leaf 1476673612) (.leaf 200) .empty .empty .empty .empty)
      (.node (.leaf 51659882) (.leaf 27857925) (.leaf 618666124) .empty .empty .empty .empty .empty)
      (.node (.leaf 2248327278) (.leaf 2216598064) (.leaf 3229534432) .empty .empty .empty .empty .empty)
      (.node (.leaf 340435832) (.leaf 654511320) (.leaf 3100246647) .empty .empty .empty .empty .empty)
      (.node (.leaf 3430831187) (.leaf 2961556381) (.leaf 846614790) .empty .empty .empty .empty .empty)
      (.node (.leaf 2852149472) (.leaf 290228272) (.leaf 2483537716) .empty .empty .empty .empty .empty)
      (.node (.leaf 1405773955) (.leaf 538482284) (.leaf 2459959795) .empty .empty .empty .empty .empty)
      (.node (.leaf 3681185284) (.leaf 3053729793) (.leaf 2829768257) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 272910998) (.leaf 12916702) (.leaf 1631761312) .empty .empty .empty .empty .empty)
      (.node (.leaf 2432976024) (.leaf 2349105416) (.leaf 334570091) .empty .empty .empty .empty .empty)
      (.node (.leaf 3254889032) (.leaf 1957259685) (.leaf 1202348441) .empty .empty .empty .empty .empty)
      (.node (.leaf 433690961) (.leaf 235538944) (.leaf 824077036) .empty .empty .empty .empty .empty)
      (.node (.leaf 960495849) (.leaf 1227235643) (.leaf 899838264) .empty .empty .empty .empty .empty)
      (.node (.leaf 879986120) (.leaf 738778385) (.leaf 262182232) .empty .empty .empty .empty .empty)
      (.node (.leaf 546918939) (.leaf 4096299362) (.leaf 2486577228) .empty .empty .empty .empty .empty)
      (.node (.leaf 3668473099) (.leaf 46368125) (.leaf 4985226) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2701409097) (.leaf 2237826176) (.leaf 2987925890) .empty .empty .empty .empty .empty)
      (.node (.leaf 42117737) (.leaf 1342725854) (.leaf 1347683138) .empty .empty .empty .empty .empty)
      (.node (.leaf 2583847011) (.leaf 1143150309) (.leaf 3226473805) .empty .empty .empty .empty .empty)
      (.node (.leaf 2157642647) (.leaf 2160082693) (.leaf 2736370755) .empty .empty .empty .empty .empty)
      (.node (.leaf 2626158619) (.leaf 581800980) (.leaf 3125283042) .empty .empty .empty .empty .empty)
      (.node (.leaf 348389448) (.leaf 3445908052) (.leaf 63221033) .empty .empty .empty .empty .empty)
      (.node (.leaf 3087443307) (.leaf 97092335) (.leaf 1101135913) .empty .empty .empty .empty .empty)
      (.node (.leaf 56731991) (.leaf 761676387) (.leaf 1007129991) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 783820434) (.leaf 52494848) (.leaf 838898016) .empty .empty .empty .empty .empty)
      (.node (.leaf 2458977313) (.leaf 2686061770) (.leaf 834748627) .empty .empty .empty .empty .empty)
      (.node (.leaf 3129842096) (.leaf 805802139) (.leaf 1479130790) .empty .empty .empty .empty .empty)
      (.node (.leaf 605725571) (.leaf 4876624) (.leaf 245383363) .empty .empty .empty .empty .empty)
      (.node (.leaf 906733843) (.leaf 134283377) (.leaf 1975127424) .empty .empty .empty .empty .empty)
      (.node (.leaf 1530032320) (.leaf 2952077610) (.leaf 1005098240) .empty .empty .empty .empty .empty)
      (.node (.leaf 3395622722) (.leaf 2249533704) (.leaf 2600993208) .empty .empty .empty .empty .empty)
      (.node (.leaf 3495887257) (.leaf 161808792) (.leaf 146915360) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2018700082) (.leaf 1155697264) (.leaf 856202357) .empty .empty .empty .empty .empty)
      (.node (.leaf 2484085445) (.leaf 888036577) (.leaf 3274712218) .empty .empty .empty .empty .empty)
      (.node (.leaf 3235471392) (.leaf 3427672327) (.leaf 2828551110) .empty .empty .empty .empty .empty)
      (.node (.leaf 1036011176) (.leaf 2375709908) (.leaf 655631104) .empty .empty .empty .empty .empty)
      (.node (.leaf 1334223872) (.leaf 3479798016) (.leaf 3196089706) .empty .empty .empty .empty .empty)
      (.node (.leaf 1845745664) (.leaf 1405878625) (.leaf 1834616003) .empty .empty .empty .empty .empty)
      (.node (.leaf 975222989) (.leaf 546752208) (.leaf 616685853) .empty .empty .empty .empty .empty)
      (.node (.leaf 2214858591) (.leaf 369496400) (.leaf 733858352) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3295294212) (.leaf 186930160) (.leaf 105818488) .empty .empty .empty .empty .empty)
      (.node (.leaf 103407745) (.leaf 1044464234) (.leaf 1098975883) .empty .empty .empty .empty .empty)
      (.node (.leaf 554492928) (.leaf 13239195) (.leaf 20782331) .empty .empty .empty .empty .empty)
      (.node (.leaf 206586227) (.leaf 575742989) (.leaf 1407958118) .empty .empty .empty .empty .empty)
      (.node (.leaf 235042837) (.leaf 3620091920) (.leaf 538399260) .empty .empty .empty .empty .empty)
      (.node (.leaf 77966509) (.leaf 3147834468) (.leaf 1850938925) .empty .empty .empty .empty .empty)
      (.node (.leaf 1332271721) (.leaf 235696281) (.leaf 3376288418) .empty .empty .empty .empty .empty)
      (.node (.leaf 1782252242) (.leaf 1929971137) (.leaf 369699502) .empty .empty .empty .empty .empty)))

theorem tree_12_06_zero : tree_12_06.getBit 0 = true := by decide +kernel
theorem tree_12_06_cov : allCoverEven tree_12_06 12 6217 3103 0 = true := by decide +kernel

def tree_12_07 : Word32Tree :=
  (.node
    (.node
      (.node (.leaf 3893887253) (.leaf 1638337140) (.leaf 1279940789) .empty .empty .empty .empty .empty)
      (.node (.leaf 1798423250) (.leaf 2436121392) (.leaf 3277604180) .empty .empty .empty .empty .empty)
      (.node (.leaf 2602774072) (.leaf 107379262) (.leaf 1107924135) .empty .empty .empty .empty .empty)
      (.node (.leaf 1082497227) (.leaf 2092986668) (.leaf 1900752098) .empty .empty .empty .empty .empty)
      (.node (.leaf 1353860155) (.leaf 1888530738) (.leaf 4286412337) .empty .empty .empty .empty .empty)
      (.node (.leaf 67244174) (.leaf 3436211586) (.leaf 2734786632) .empty .empty .empty .empty .empty)
      (.node (.leaf 3681223616) (.leaf 1414806544) (.leaf 231749457) .empty .empty .empty .empty .empty)
      (.node (.leaf 1919550616) (.leaf 1163981316) (.leaf 1212160404) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3557360301) (.leaf 665503735) (.leaf 742670979) .empty .empty .empty .empty .empty)
      (.node (.leaf 1377943683) (.leaf 3478531272) (.leaf 3224982915) .empty .empty .empty .empty .empty)
      (.node (.leaf 1477739699) (.leaf 1158845508) (.leaf 1819443378) .empty .empty .empty .empty .empty)
      (.node (.leaf 2416451779) (.leaf 3486553379) (.leaf 426482652) .empty .empty .empty .empty .empty)
      (.node (.leaf 3933709) (.leaf 3510904210) (.leaf 3643810259) .empty .empty .empty .empty .empty)
      (.node (.leaf 3639921294) (.leaf 2831991133) (.leaf 1153455515) .empty .empty .empty .empty .empty)
      (.node (.leaf 1606444496) (.leaf 2261291155) (.leaf 4038552344) .empty .empty .empty .empty .empty)
      (.node (.leaf 604039499) (.leaf 1927024823) (.leaf 2769491465) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 253693473) (.leaf 105453834) (.leaf 642843437) .empty .empty .empty .empty .empty)
      (.node (.leaf 134445639) (.leaf 1500847680) (.leaf 1107341635) .empty .empty .empty .empty .empty)
      (.node (.leaf 1440208020) (.leaf 1168233605) (.leaf 587641761) .empty .empty .empty .empty .empty)
      (.node (.leaf 3225451426) (.leaf 331425085) (.leaf 79464279) .empty .empty .empty .empty .empty)
      (.node (.leaf 3883536432) (.leaf 623345800) (.leaf 3791960071) .empty .empty .empty .empty .empty)
      (.node (.leaf 551583148) (.leaf 2157175818) (.leaf 2194359736) .empty .empty .empty .empty .empty)
      (.node (.leaf 661794921) (.leaf 218138863) (.leaf 1072519248) .empty .empty .empty .empty .empty)
      (.node (.leaf 453577749) (.leaf 2332644480) (.leaf 303565544) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 1753482583) (.leaf 416422857) (.leaf 52913099) .empty .empty .empty .empty .empty)
      (.node (.leaf 137652502) (.leaf 3466609745) (.leaf 2315272747) .empty .empty .empty .empty .empty)
      (.node (.leaf 3347536531) (.leaf 27755644) (.leaf 1814563381) .empty .empty .empty .empty .empty)
      (.node (.leaf 3518056964) (.leaf 3256330544) (.leaf 2639661382) .empty .empty .empty .empty .empty)
      (.node (.leaf 3246424928) (.leaf 618190354) (.leaf 2702708923) .empty .empty .empty .empty .empty)
      (.node (.leaf 2185299635) (.leaf 1293249571) (.leaf 1405647658) .empty .empty .empty .empty .empty)
      (.node (.leaf 172265555) (.leaf 3510939546) (.leaf 108546130) .empty .empty .empty .empty .empty)
      (.node (.leaf 2546248764) (.leaf 262275943) (.leaf 590415938) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3305163845) (.leaf 868586612) (.leaf 2594089567) .empty .empty .empty .empty .empty)
      (.node (.leaf 252759055) (.leaf 4161579330) (.leaf 3725095460) .empty .empty .empty .empty .empty)
      (.node (.leaf 1434761358) (.leaf 2160102356) (.leaf 1749411969) .empty .empty .empty .empty .empty)
      (.node (.leaf 2325326264) (.leaf 1500039243) (.leaf 136354183) .empty .empty .empty .empty .empty)
      (.node (.leaf 739390738) (.leaf 1046782243) (.leaf 2028740775) .empty .empty .empty .empty .empty)
      (.node (.leaf 3315366552) (.leaf 60009280) (.leaf 2819787992) .empty .empty .empty .empty .empty)
      (.node (.leaf 3678741978) (.leaf 3267416109) (.leaf 1833964301) .empty .empty .empty .empty .empty)
      (.node (.leaf 704810440) (.leaf 124496650) (.leaf 114034860) .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 2424409183) (.leaf 3293225997) (.leaf 3930723400) .empty .empty .empty .empty .empty)
      (.node (.leaf 571294186) (.leaf 412162460) (.leaf 3244074132) .empty .empty .empty .empty .empty)
      (.node (.leaf 155226827) (.leaf 3091345457) (.leaf 3360802592) .empty .empty .empty .empty .empty)
      (.node (.leaf 153913380) (.leaf 3538190505) (.leaf 1213247760) .empty .empty .empty .empty .empty)
      (.node (.leaf 307085313) (.leaf 2544454322) (.leaf 1883385544) .empty .empty .empty .empty .empty)
      (.node (.leaf 2538865756) (.leaf 203501587) (.leaf 1276652592) .empty .empty .empty .empty .empty)
      (.node (.leaf 2041489418) (.leaf 2563988793) (.leaf 23857307) .empty .empty .empty .empty .empty)
      (.node (.leaf 9047423) (.leaf 121098282) .empty .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 3238272326) (.leaf 606348392) (.leaf 3341867736) .empty .empty .empty .empty .empty)
      (.node (.leaf 2358859225) (.leaf 1079186049) (.leaf 3431308034) .empty .empty .empty .empty .empty)
      (.node (.leaf 308298808) (.leaf 2592132681) (.leaf 1158549840) .empty .empty .empty .empty .empty)
      (.node (.leaf 1322019616) (.leaf 1107455026) (.leaf 4112603630) .empty .empty .empty .empty .empty)
      (.node (.leaf 2440242273) (.leaf 1518285177) (.leaf 383814721) .empty .empty .empty .empty .empty)
      (.node (.leaf 1621582352) (.leaf 1108619317) (.leaf 191693640) .empty .empty .empty .empty .empty)
      (.node (.leaf 1374599200) (.leaf 2505188127) (.leaf 3916107570) .empty .empty .empty .empty .empty)
      (.node (.leaf 366626388) (.leaf 2179474692) .empty .empty .empty .empty .empty .empty))
    (.node
      (.node (.leaf 134232141) (.leaf 41707805) (.leaf 128065256) .empty .empty .empty .empty .empty)
      (.node (.leaf 1091699662) (.leaf 3107247146) (.leaf 75018375) .empty .empty .empty .empty .empty)
      (.node (.leaf 2353137668) (.leaf 1980041048) (.leaf 3361226780) .empty .empty .empty .empty .empty)
      (.node (.leaf 406884431) (.leaf 236257435) (.leaf 3056914579) .empty .empty .empty .empty .empty)
      (.node (.leaf 470549795) (.leaf 2186285377) (.leaf 762415404) .empty .empty .empty .empty .empty)
      (.node (.leaf 2657625393) (.leaf 2691204966) (.leaf 3291531435) .empty .empty .empty .empty .empty)
      (.node (.leaf 1112828074) (.leaf 3902139242) (.leaf 671765769) .empty .empty .empty .empty .empty)
      (.node (.leaf 1889009697) (.leaf 2938146161) .empty .empty .empty .empty .empty .empty)))

theorem tree_12_07_zero : tree_12_07.getBit 0 = true := by decide +kernel
theorem tree_12_07_cov : allCoverEven tree_12_07 12 6043 3016 0 = true := by decide +kernel

def stages_12 : List (Nat × List (Nat × Word32Tree)) :=
  [
    (219941000819, [(6007, tree_12_00), (6073, tree_12_01), (6029, tree_12_02)]),
    (223609702039, [(6067, tree_12_03), (6089, tree_12_04), (6053, tree_12_05)]),
    (37569331, [(6217, tree_12_06), (6043, tree_12_07)])
  ]

theorem pass_12_ok : stagedTreeSieve stages_12 5999 = [12, 13] := by decide +kernel

end SuranyiSieve
