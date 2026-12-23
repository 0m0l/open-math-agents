import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Step mo-509986.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2: hypothesis H2 of reduction mo-509986.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1
-- Every q with 2097152 < q <= 4194304 and q % 8 in {1, 7} (prime or not) is checked by the kernel:
-- 2 ^ (q - 1) % q ^ 2 is not 1. The range is cut into chunks of 2048 terms of step 8,
-- and the chunks are collected in groups of 16.

namespace WiefH2

/-- Test for one `q`: `2 ^ (q - 1)` is not `1` modulo `q ^ 2`. -/
def good (q : ℕ) : Bool :=
  2 ^ (q - 1) % (q ^ 2) != 1

theorem cA0 : (List.range' 2097153 2048 8).all good = true := by decide +kernel
theorem cA1 : (List.range' 2113537 2048 8).all good = true := by decide +kernel
theorem cA2 : (List.range' 2129921 2048 8).all good = true := by decide +kernel
theorem cA3 : (List.range' 2146305 2048 8).all good = true := by decide +kernel
theorem cA4 : (List.range' 2162689 2048 8).all good = true := by decide +kernel
theorem cA5 : (List.range' 2179073 2048 8).all good = true := by decide +kernel
theorem cA6 : (List.range' 2195457 2048 8).all good = true := by decide +kernel
theorem cA7 : (List.range' 2211841 2048 8).all good = true := by decide +kernel
theorem cA8 : (List.range' 2228225 2048 8).all good = true := by decide +kernel
theorem cA9 : (List.range' 2244609 2048 8).all good = true := by decide +kernel
theorem cA10 : (List.range' 2260993 2048 8).all good = true := by decide +kernel
theorem cA11 : (List.range' 2277377 2048 8).all good = true := by decide +kernel
theorem cA12 : (List.range' 2293761 2048 8).all good = true := by decide +kernel
theorem cA13 : (List.range' 2310145 2048 8).all good = true := by decide +kernel
theorem cA14 : (List.range' 2326529 2048 8).all good = true := by decide +kernel
theorem cA15 : (List.range' 2342913 2048 8).all good = true := by decide +kernel
theorem cA16 : (List.range' 2359297 2048 8).all good = true := by decide +kernel
theorem cA17 : (List.range' 2375681 2048 8).all good = true := by decide +kernel
theorem cA18 : (List.range' 2392065 2048 8).all good = true := by decide +kernel
theorem cA19 : (List.range' 2408449 2048 8).all good = true := by decide +kernel
theorem cA20 : (List.range' 2424833 2048 8).all good = true := by decide +kernel
theorem cA21 : (List.range' 2441217 2048 8).all good = true := by decide +kernel
theorem cA22 : (List.range' 2457601 2048 8).all good = true := by decide +kernel
theorem cA23 : (List.range' 2473985 2048 8).all good = true := by decide +kernel
theorem cA24 : (List.range' 2490369 2048 8).all good = true := by decide +kernel
theorem cA25 : (List.range' 2506753 2048 8).all good = true := by decide +kernel
theorem cA26 : (List.range' 2523137 2048 8).all good = true := by decide +kernel
theorem cA27 : (List.range' 2539521 2048 8).all good = true := by decide +kernel
theorem cA28 : (List.range' 2555905 2048 8).all good = true := by decide +kernel
theorem cA29 : (List.range' 2572289 2048 8).all good = true := by decide +kernel
theorem cA30 : (List.range' 2588673 2048 8).all good = true := by decide +kernel
theorem cA31 : (List.range' 2605057 2048 8).all good = true := by decide +kernel
theorem cA32 : (List.range' 2621441 2048 8).all good = true := by decide +kernel
theorem cA33 : (List.range' 2637825 2048 8).all good = true := by decide +kernel
theorem cA34 : (List.range' 2654209 2048 8).all good = true := by decide +kernel
theorem cA35 : (List.range' 2670593 2048 8).all good = true := by decide +kernel
theorem cA36 : (List.range' 2686977 2048 8).all good = true := by decide +kernel
theorem cA37 : (List.range' 2703361 2048 8).all good = true := by decide +kernel
theorem cA38 : (List.range' 2719745 2048 8).all good = true := by decide +kernel
theorem cA39 : (List.range' 2736129 2048 8).all good = true := by decide +kernel
theorem cA40 : (List.range' 2752513 2048 8).all good = true := by decide +kernel
theorem cA41 : (List.range' 2768897 2048 8).all good = true := by decide +kernel
theorem cA42 : (List.range' 2785281 2048 8).all good = true := by decide +kernel
theorem cA43 : (List.range' 2801665 2048 8).all good = true := by decide +kernel
theorem cA44 : (List.range' 2818049 2048 8).all good = true := by decide +kernel
theorem cA45 : (List.range' 2834433 2048 8).all good = true := by decide +kernel
theorem cA46 : (List.range' 2850817 2048 8).all good = true := by decide +kernel
theorem cA47 : (List.range' 2867201 2048 8).all good = true := by decide +kernel
theorem cA48 : (List.range' 2883585 2048 8).all good = true := by decide +kernel
theorem cA49 : (List.range' 2899969 2048 8).all good = true := by decide +kernel
theorem cA50 : (List.range' 2916353 2048 8).all good = true := by decide +kernel
theorem cA51 : (List.range' 2932737 2048 8).all good = true := by decide +kernel
theorem cA52 : (List.range' 2949121 2048 8).all good = true := by decide +kernel
theorem cA53 : (List.range' 2965505 2048 8).all good = true := by decide +kernel
theorem cA54 : (List.range' 2981889 2048 8).all good = true := by decide +kernel
theorem cA55 : (List.range' 2998273 2048 8).all good = true := by decide +kernel
theorem cA56 : (List.range' 3014657 2048 8).all good = true := by decide +kernel
theorem cA57 : (List.range' 3031041 2048 8).all good = true := by decide +kernel
theorem cA58 : (List.range' 3047425 2048 8).all good = true := by decide +kernel
theorem cA59 : (List.range' 3063809 2048 8).all good = true := by decide +kernel
theorem cA60 : (List.range' 3080193 2048 8).all good = true := by decide +kernel
theorem cA61 : (List.range' 3096577 2048 8).all good = true := by decide +kernel
theorem cA62 : (List.range' 3112961 2048 8).all good = true := by decide +kernel
theorem cA63 : (List.range' 3129345 2048 8).all good = true := by decide +kernel
theorem cA64 : (List.range' 3145729 2048 8).all good = true := by decide +kernel
theorem cA65 : (List.range' 3162113 2048 8).all good = true := by decide +kernel
theorem cA66 : (List.range' 3178497 2048 8).all good = true := by decide +kernel
theorem cA67 : (List.range' 3194881 2048 8).all good = true := by decide +kernel
theorem cA68 : (List.range' 3211265 2048 8).all good = true := by decide +kernel
theorem cA69 : (List.range' 3227649 2048 8).all good = true := by decide +kernel
theorem cA70 : (List.range' 3244033 2048 8).all good = true := by decide +kernel
theorem cA71 : (List.range' 3260417 2048 8).all good = true := by decide +kernel
theorem cA72 : (List.range' 3276801 2048 8).all good = true := by decide +kernel
theorem cA73 : (List.range' 3293185 2048 8).all good = true := by decide +kernel
theorem cA74 : (List.range' 3309569 2048 8).all good = true := by decide +kernel
theorem cA75 : (List.range' 3325953 2048 8).all good = true := by decide +kernel
theorem cA76 : (List.range' 3342337 2048 8).all good = true := by decide +kernel
theorem cA77 : (List.range' 3358721 2048 8).all good = true := by decide +kernel
theorem cA78 : (List.range' 3375105 2048 8).all good = true := by decide +kernel
theorem cA79 : (List.range' 3391489 2048 8).all good = true := by decide +kernel
theorem cA80 : (List.range' 3407873 2048 8).all good = true := by decide +kernel
theorem cA81 : (List.range' 3424257 2048 8).all good = true := by decide +kernel
theorem cA82 : (List.range' 3440641 2048 8).all good = true := by decide +kernel
theorem cA83 : (List.range' 3457025 2048 8).all good = true := by decide +kernel
theorem cA84 : (List.range' 3473409 2048 8).all good = true := by decide +kernel
theorem cA85 : (List.range' 3489793 2048 8).all good = true := by decide +kernel
theorem cA86 : (List.range' 3506177 2048 8).all good = true := by decide +kernel
theorem cA87 : (List.range' 3522561 2048 8).all good = true := by decide +kernel
theorem cA88 : (List.range' 3538945 2048 8).all good = true := by decide +kernel
theorem cA89 : (List.range' 3555329 2048 8).all good = true := by decide +kernel
theorem cA90 : (List.range' 3571713 2048 8).all good = true := by decide +kernel
theorem cA91 : (List.range' 3588097 2048 8).all good = true := by decide +kernel
theorem cA92 : (List.range' 3604481 2048 8).all good = true := by decide +kernel
theorem cA93 : (List.range' 3620865 2048 8).all good = true := by decide +kernel
theorem cA94 : (List.range' 3637249 2048 8).all good = true := by decide +kernel
theorem cA95 : (List.range' 3653633 2048 8).all good = true := by decide +kernel
theorem cA96 : (List.range' 3670017 2048 8).all good = true := by decide +kernel
theorem cA97 : (List.range' 3686401 2048 8).all good = true := by decide +kernel
theorem cA98 : (List.range' 3702785 2048 8).all good = true := by decide +kernel
theorem cA99 : (List.range' 3719169 2048 8).all good = true := by decide +kernel
theorem cA100 : (List.range' 3735553 2048 8).all good = true := by decide +kernel
theorem cA101 : (List.range' 3751937 2048 8).all good = true := by decide +kernel
theorem cA102 : (List.range' 3768321 2048 8).all good = true := by decide +kernel
theorem cA103 : (List.range' 3784705 2048 8).all good = true := by decide +kernel
theorem cA104 : (List.range' 3801089 2048 8).all good = true := by decide +kernel
theorem cA105 : (List.range' 3817473 2048 8).all good = true := by decide +kernel
theorem cA106 : (List.range' 3833857 2048 8).all good = true := by decide +kernel
theorem cA107 : (List.range' 3850241 2048 8).all good = true := by decide +kernel
theorem cA108 : (List.range' 3866625 2048 8).all good = true := by decide +kernel
theorem cA109 : (List.range' 3883009 2048 8).all good = true := by decide +kernel
theorem cA110 : (List.range' 3899393 2048 8).all good = true := by decide +kernel
theorem cA111 : (List.range' 3915777 2048 8).all good = true := by decide +kernel
theorem cA112 : (List.range' 3932161 2048 8).all good = true := by decide +kernel
theorem cA113 : (List.range' 3948545 2048 8).all good = true := by decide +kernel
theorem cA114 : (List.range' 3964929 2048 8).all good = true := by decide +kernel
theorem cA115 : (List.range' 3981313 2048 8).all good = true := by decide +kernel
theorem cA116 : (List.range' 3997697 2048 8).all good = true := by decide +kernel
theorem cA117 : (List.range' 4014081 2048 8).all good = true := by decide +kernel
theorem cA118 : (List.range' 4030465 2048 8).all good = true := by decide +kernel
theorem cA119 : (List.range' 4046849 2048 8).all good = true := by decide +kernel
theorem cA120 : (List.range' 4063233 2048 8).all good = true := by decide +kernel
theorem cA121 : (List.range' 4079617 2048 8).all good = true := by decide +kernel
theorem cA122 : (List.range' 4096001 2048 8).all good = true := by decide +kernel
theorem cA123 : (List.range' 4112385 2048 8).all good = true := by decide +kernel
theorem cA124 : (List.range' 4128769 2048 8).all good = true := by decide +kernel
theorem cA125 : (List.range' 4145153 2048 8).all good = true := by decide +kernel
theorem cA126 : (List.range' 4161537 2048 8).all good = true := by decide +kernel
theorem cA127 : (List.range' 4177921 2048 8).all good = true := by decide +kernel
theorem cB0 : (List.range' 2097159 2048 8).all good = true := by decide +kernel
theorem cB1 : (List.range' 2113543 2048 8).all good = true := by decide +kernel
theorem cB2 : (List.range' 2129927 2048 8).all good = true := by decide +kernel
theorem cB3 : (List.range' 2146311 2048 8).all good = true := by decide +kernel
theorem cB4 : (List.range' 2162695 2048 8).all good = true := by decide +kernel
theorem cB5 : (List.range' 2179079 2048 8).all good = true := by decide +kernel
theorem cB6 : (List.range' 2195463 2048 8).all good = true := by decide +kernel
theorem cB7 : (List.range' 2211847 2048 8).all good = true := by decide +kernel
theorem cB8 : (List.range' 2228231 2048 8).all good = true := by decide +kernel
theorem cB9 : (List.range' 2244615 2048 8).all good = true := by decide +kernel
theorem cB10 : (List.range' 2260999 2048 8).all good = true := by decide +kernel
theorem cB11 : (List.range' 2277383 2048 8).all good = true := by decide +kernel
theorem cB12 : (List.range' 2293767 2048 8).all good = true := by decide +kernel
theorem cB13 : (List.range' 2310151 2048 8).all good = true := by decide +kernel
theorem cB14 : (List.range' 2326535 2048 8).all good = true := by decide +kernel
theorem cB15 : (List.range' 2342919 2048 8).all good = true := by decide +kernel
theorem cB16 : (List.range' 2359303 2048 8).all good = true := by decide +kernel
theorem cB17 : (List.range' 2375687 2048 8).all good = true := by decide +kernel
theorem cB18 : (List.range' 2392071 2048 8).all good = true := by decide +kernel
theorem cB19 : (List.range' 2408455 2048 8).all good = true := by decide +kernel
theorem cB20 : (List.range' 2424839 2048 8).all good = true := by decide +kernel
theorem cB21 : (List.range' 2441223 2048 8).all good = true := by decide +kernel
theorem cB22 : (List.range' 2457607 2048 8).all good = true := by decide +kernel
theorem cB23 : (List.range' 2473991 2048 8).all good = true := by decide +kernel
theorem cB24 : (List.range' 2490375 2048 8).all good = true := by decide +kernel
theorem cB25 : (List.range' 2506759 2048 8).all good = true := by decide +kernel
theorem cB26 : (List.range' 2523143 2048 8).all good = true := by decide +kernel
theorem cB27 : (List.range' 2539527 2048 8).all good = true := by decide +kernel
theorem cB28 : (List.range' 2555911 2048 8).all good = true := by decide +kernel
theorem cB29 : (List.range' 2572295 2048 8).all good = true := by decide +kernel
theorem cB30 : (List.range' 2588679 2048 8).all good = true := by decide +kernel
theorem cB31 : (List.range' 2605063 2048 8).all good = true := by decide +kernel
theorem cB32 : (List.range' 2621447 2048 8).all good = true := by decide +kernel
theorem cB33 : (List.range' 2637831 2048 8).all good = true := by decide +kernel
theorem cB34 : (List.range' 2654215 2048 8).all good = true := by decide +kernel
theorem cB35 : (List.range' 2670599 2048 8).all good = true := by decide +kernel
theorem cB36 : (List.range' 2686983 2048 8).all good = true := by decide +kernel
theorem cB37 : (List.range' 2703367 2048 8).all good = true := by decide +kernel
theorem cB38 : (List.range' 2719751 2048 8).all good = true := by decide +kernel
theorem cB39 : (List.range' 2736135 2048 8).all good = true := by decide +kernel
theorem cB40 : (List.range' 2752519 2048 8).all good = true := by decide +kernel
theorem cB41 : (List.range' 2768903 2048 8).all good = true := by decide +kernel
theorem cB42 : (List.range' 2785287 2048 8).all good = true := by decide +kernel
theorem cB43 : (List.range' 2801671 2048 8).all good = true := by decide +kernel
theorem cB44 : (List.range' 2818055 2048 8).all good = true := by decide +kernel
theorem cB45 : (List.range' 2834439 2048 8).all good = true := by decide +kernel
theorem cB46 : (List.range' 2850823 2048 8).all good = true := by decide +kernel
theorem cB47 : (List.range' 2867207 2048 8).all good = true := by decide +kernel
theorem cB48 : (List.range' 2883591 2048 8).all good = true := by decide +kernel
theorem cB49 : (List.range' 2899975 2048 8).all good = true := by decide +kernel
theorem cB50 : (List.range' 2916359 2048 8).all good = true := by decide +kernel
theorem cB51 : (List.range' 2932743 2048 8).all good = true := by decide +kernel
theorem cB52 : (List.range' 2949127 2048 8).all good = true := by decide +kernel
theorem cB53 : (List.range' 2965511 2048 8).all good = true := by decide +kernel
theorem cB54 : (List.range' 2981895 2048 8).all good = true := by decide +kernel
theorem cB55 : (List.range' 2998279 2048 8).all good = true := by decide +kernel
theorem cB56 : (List.range' 3014663 2048 8).all good = true := by decide +kernel
theorem cB57 : (List.range' 3031047 2048 8).all good = true := by decide +kernel
theorem cB58 : (List.range' 3047431 2048 8).all good = true := by decide +kernel
theorem cB59 : (List.range' 3063815 2048 8).all good = true := by decide +kernel
theorem cB60 : (List.range' 3080199 2048 8).all good = true := by decide +kernel
theorem cB61 : (List.range' 3096583 2048 8).all good = true := by decide +kernel
theorem cB62 : (List.range' 3112967 2048 8).all good = true := by decide +kernel
theorem cB63 : (List.range' 3129351 2048 8).all good = true := by decide +kernel
theorem cB64 : (List.range' 3145735 2048 8).all good = true := by decide +kernel
theorem cB65 : (List.range' 3162119 2048 8).all good = true := by decide +kernel
theorem cB66 : (List.range' 3178503 2048 8).all good = true := by decide +kernel
theorem cB67 : (List.range' 3194887 2048 8).all good = true := by decide +kernel
theorem cB68 : (List.range' 3211271 2048 8).all good = true := by decide +kernel
theorem cB69 : (List.range' 3227655 2048 8).all good = true := by decide +kernel
theorem cB70 : (List.range' 3244039 2048 8).all good = true := by decide +kernel
theorem cB71 : (List.range' 3260423 2048 8).all good = true := by decide +kernel
theorem cB72 : (List.range' 3276807 2048 8).all good = true := by decide +kernel
theorem cB73 : (List.range' 3293191 2048 8).all good = true := by decide +kernel
theorem cB74 : (List.range' 3309575 2048 8).all good = true := by decide +kernel
theorem cB75 : (List.range' 3325959 2048 8).all good = true := by decide +kernel
theorem cB76 : (List.range' 3342343 2048 8).all good = true := by decide +kernel
theorem cB77 : (List.range' 3358727 2048 8).all good = true := by decide +kernel
theorem cB78 : (List.range' 3375111 2048 8).all good = true := by decide +kernel
theorem cB79 : (List.range' 3391495 2048 8).all good = true := by decide +kernel
theorem cB80 : (List.range' 3407879 2048 8).all good = true := by decide +kernel
theorem cB81 : (List.range' 3424263 2048 8).all good = true := by decide +kernel
theorem cB82 : (List.range' 3440647 2048 8).all good = true := by decide +kernel
theorem cB83 : (List.range' 3457031 2048 8).all good = true := by decide +kernel
theorem cB84 : (List.range' 3473415 2048 8).all good = true := by decide +kernel
theorem cB85 : (List.range' 3489799 2048 8).all good = true := by decide +kernel
theorem cB86 : (List.range' 3506183 2048 8).all good = true := by decide +kernel
theorem cB87 : (List.range' 3522567 2048 8).all good = true := by decide +kernel
theorem cB88 : (List.range' 3538951 2048 8).all good = true := by decide +kernel
theorem cB89 : (List.range' 3555335 2048 8).all good = true := by decide +kernel
theorem cB90 : (List.range' 3571719 2048 8).all good = true := by decide +kernel
theorem cB91 : (List.range' 3588103 2048 8).all good = true := by decide +kernel
theorem cB92 : (List.range' 3604487 2048 8).all good = true := by decide +kernel
theorem cB93 : (List.range' 3620871 2048 8).all good = true := by decide +kernel
theorem cB94 : (List.range' 3637255 2048 8).all good = true := by decide +kernel
theorem cB95 : (List.range' 3653639 2048 8).all good = true := by decide +kernel
theorem cB96 : (List.range' 3670023 2048 8).all good = true := by decide +kernel
theorem cB97 : (List.range' 3686407 2048 8).all good = true := by decide +kernel
theorem cB98 : (List.range' 3702791 2048 8).all good = true := by decide +kernel
theorem cB99 : (List.range' 3719175 2048 8).all good = true := by decide +kernel
theorem cB100 : (List.range' 3735559 2048 8).all good = true := by decide +kernel
theorem cB101 : (List.range' 3751943 2048 8).all good = true := by decide +kernel
theorem cB102 : (List.range' 3768327 2048 8).all good = true := by decide +kernel
theorem cB103 : (List.range' 3784711 2048 8).all good = true := by decide +kernel
theorem cB104 : (List.range' 3801095 2048 8).all good = true := by decide +kernel
theorem cB105 : (List.range' 3817479 2048 8).all good = true := by decide +kernel
theorem cB106 : (List.range' 3833863 2048 8).all good = true := by decide +kernel
theorem cB107 : (List.range' 3850247 2048 8).all good = true := by decide +kernel
theorem cB108 : (List.range' 3866631 2048 8).all good = true := by decide +kernel
theorem cB109 : (List.range' 3883015 2048 8).all good = true := by decide +kernel
theorem cB110 : (List.range' 3899399 2048 8).all good = true := by decide +kernel
theorem cB111 : (List.range' 3915783 2048 8).all good = true := by decide +kernel
theorem cB112 : (List.range' 3932167 2048 8).all good = true := by decide +kernel
theorem cB113 : (List.range' 3948551 2048 8).all good = true := by decide +kernel
theorem cB114 : (List.range' 3964935 2048 8).all good = true := by decide +kernel
theorem cB115 : (List.range' 3981319 2048 8).all good = true := by decide +kernel
theorem cB116 : (List.range' 3997703 2048 8).all good = true := by decide +kernel
theorem cB117 : (List.range' 4014087 2048 8).all good = true := by decide +kernel
theorem cB118 : (List.range' 4030471 2048 8).all good = true := by decide +kernel
theorem cB119 : (List.range' 4046855 2048 8).all good = true := by decide +kernel
theorem cB120 : (List.range' 4063239 2048 8).all good = true := by decide +kernel
theorem cB121 : (List.range' 4079623 2048 8).all good = true := by decide +kernel
theorem cB122 : (List.range' 4096007 2048 8).all good = true := by decide +kernel
theorem cB123 : (List.range' 4112391 2048 8).all good = true := by decide +kernel
theorem cB124 : (List.range' 4128775 2048 8).all good = true := by decide +kernel
theorem cB125 : (List.range' 4145159 2048 8).all good = true := by decide +kernel
theorem cB126 : (List.range' 4161543 2048 8).all good = true := by decide +kernel
theorem cB127 : (List.range' 4177927 2048 8).all good = true := by decide +kernel

theorem dA0 (q : ℕ) (hlo : 2097153 ≤ q) (hhi : q < 2359297) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 2113537 with h0 | h0
  · exact List.all_eq_true.mp cA0 q (List.mem_range'.mpr ⟨(q - 2097153) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2129921 with h1 | h1
  · exact List.all_eq_true.mp cA1 q (List.mem_range'.mpr ⟨(q - 2113537) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2146305 with h2 | h2
  · exact List.all_eq_true.mp cA2 q (List.mem_range'.mpr ⟨(q - 2129921) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2162689 with h3 | h3
  · exact List.all_eq_true.mp cA3 q (List.mem_range'.mpr ⟨(q - 2146305) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2179073 with h4 | h4
  · exact List.all_eq_true.mp cA4 q (List.mem_range'.mpr ⟨(q - 2162689) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2195457 with h5 | h5
  · exact List.all_eq_true.mp cA5 q (List.mem_range'.mpr ⟨(q - 2179073) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2211841 with h6 | h6
  · exact List.all_eq_true.mp cA6 q (List.mem_range'.mpr ⟨(q - 2195457) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2228225 with h7 | h7
  · exact List.all_eq_true.mp cA7 q (List.mem_range'.mpr ⟨(q - 2211841) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2244609 with h8 | h8
  · exact List.all_eq_true.mp cA8 q (List.mem_range'.mpr ⟨(q - 2228225) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2260993 with h9 | h9
  · exact List.all_eq_true.mp cA9 q (List.mem_range'.mpr ⟨(q - 2244609) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2277377 with h10 | h10
  · exact List.all_eq_true.mp cA10 q (List.mem_range'.mpr ⟨(q - 2260993) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2293761 with h11 | h11
  · exact List.all_eq_true.mp cA11 q (List.mem_range'.mpr ⟨(q - 2277377) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2310145 with h12 | h12
  · exact List.all_eq_true.mp cA12 q (List.mem_range'.mpr ⟨(q - 2293761) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2326529 with h13 | h13
  · exact List.all_eq_true.mp cA13 q (List.mem_range'.mpr ⟨(q - 2310145) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2342913 with h14 | h14
  · exact List.all_eq_true.mp cA14 q (List.mem_range'.mpr ⟨(q - 2326529) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA15 q (List.mem_range'.mpr ⟨(q - 2342913) / 8, by omega, by omega⟩)

theorem dA1 (q : ℕ) (hlo : 2359297 ≤ q) (hhi : q < 2621441) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 2375681 with h0 | h0
  · exact List.all_eq_true.mp cA16 q (List.mem_range'.mpr ⟨(q - 2359297) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2392065 with h1 | h1
  · exact List.all_eq_true.mp cA17 q (List.mem_range'.mpr ⟨(q - 2375681) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2408449 with h2 | h2
  · exact List.all_eq_true.mp cA18 q (List.mem_range'.mpr ⟨(q - 2392065) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2424833 with h3 | h3
  · exact List.all_eq_true.mp cA19 q (List.mem_range'.mpr ⟨(q - 2408449) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2441217 with h4 | h4
  · exact List.all_eq_true.mp cA20 q (List.mem_range'.mpr ⟨(q - 2424833) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2457601 with h5 | h5
  · exact List.all_eq_true.mp cA21 q (List.mem_range'.mpr ⟨(q - 2441217) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2473985 with h6 | h6
  · exact List.all_eq_true.mp cA22 q (List.mem_range'.mpr ⟨(q - 2457601) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2490369 with h7 | h7
  · exact List.all_eq_true.mp cA23 q (List.mem_range'.mpr ⟨(q - 2473985) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2506753 with h8 | h8
  · exact List.all_eq_true.mp cA24 q (List.mem_range'.mpr ⟨(q - 2490369) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2523137 with h9 | h9
  · exact List.all_eq_true.mp cA25 q (List.mem_range'.mpr ⟨(q - 2506753) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2539521 with h10 | h10
  · exact List.all_eq_true.mp cA26 q (List.mem_range'.mpr ⟨(q - 2523137) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2555905 with h11 | h11
  · exact List.all_eq_true.mp cA27 q (List.mem_range'.mpr ⟨(q - 2539521) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2572289 with h12 | h12
  · exact List.all_eq_true.mp cA28 q (List.mem_range'.mpr ⟨(q - 2555905) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2588673 with h13 | h13
  · exact List.all_eq_true.mp cA29 q (List.mem_range'.mpr ⟨(q - 2572289) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2605057 with h14 | h14
  · exact List.all_eq_true.mp cA30 q (List.mem_range'.mpr ⟨(q - 2588673) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA31 q (List.mem_range'.mpr ⟨(q - 2605057) / 8, by omega, by omega⟩)

theorem dA2 (q : ℕ) (hlo : 2621441 ≤ q) (hhi : q < 2883585) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 2637825 with h0 | h0
  · exact List.all_eq_true.mp cA32 q (List.mem_range'.mpr ⟨(q - 2621441) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2654209 with h1 | h1
  · exact List.all_eq_true.mp cA33 q (List.mem_range'.mpr ⟨(q - 2637825) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2670593 with h2 | h2
  · exact List.all_eq_true.mp cA34 q (List.mem_range'.mpr ⟨(q - 2654209) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2686977 with h3 | h3
  · exact List.all_eq_true.mp cA35 q (List.mem_range'.mpr ⟨(q - 2670593) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2703361 with h4 | h4
  · exact List.all_eq_true.mp cA36 q (List.mem_range'.mpr ⟨(q - 2686977) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2719745 with h5 | h5
  · exact List.all_eq_true.mp cA37 q (List.mem_range'.mpr ⟨(q - 2703361) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2736129 with h6 | h6
  · exact List.all_eq_true.mp cA38 q (List.mem_range'.mpr ⟨(q - 2719745) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2752513 with h7 | h7
  · exact List.all_eq_true.mp cA39 q (List.mem_range'.mpr ⟨(q - 2736129) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2768897 with h8 | h8
  · exact List.all_eq_true.mp cA40 q (List.mem_range'.mpr ⟨(q - 2752513) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2785281 with h9 | h9
  · exact List.all_eq_true.mp cA41 q (List.mem_range'.mpr ⟨(q - 2768897) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2801665 with h10 | h10
  · exact List.all_eq_true.mp cA42 q (List.mem_range'.mpr ⟨(q - 2785281) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2818049 with h11 | h11
  · exact List.all_eq_true.mp cA43 q (List.mem_range'.mpr ⟨(q - 2801665) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2834433 with h12 | h12
  · exact List.all_eq_true.mp cA44 q (List.mem_range'.mpr ⟨(q - 2818049) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2850817 with h13 | h13
  · exact List.all_eq_true.mp cA45 q (List.mem_range'.mpr ⟨(q - 2834433) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2867201 with h14 | h14
  · exact List.all_eq_true.mp cA46 q (List.mem_range'.mpr ⟨(q - 2850817) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA47 q (List.mem_range'.mpr ⟨(q - 2867201) / 8, by omega, by omega⟩)

theorem dA3 (q : ℕ) (hlo : 2883585 ≤ q) (hhi : q < 3145729) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 2899969 with h0 | h0
  · exact List.all_eq_true.mp cA48 q (List.mem_range'.mpr ⟨(q - 2883585) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2916353 with h1 | h1
  · exact List.all_eq_true.mp cA49 q (List.mem_range'.mpr ⟨(q - 2899969) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2932737 with h2 | h2
  · exact List.all_eq_true.mp cA50 q (List.mem_range'.mpr ⟨(q - 2916353) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2949121 with h3 | h3
  · exact List.all_eq_true.mp cA51 q (List.mem_range'.mpr ⟨(q - 2932737) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2965505 with h4 | h4
  · exact List.all_eq_true.mp cA52 q (List.mem_range'.mpr ⟨(q - 2949121) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2981889 with h5 | h5
  · exact List.all_eq_true.mp cA53 q (List.mem_range'.mpr ⟨(q - 2965505) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2998273 with h6 | h6
  · exact List.all_eq_true.mp cA54 q (List.mem_range'.mpr ⟨(q - 2981889) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3014657 with h7 | h7
  · exact List.all_eq_true.mp cA55 q (List.mem_range'.mpr ⟨(q - 2998273) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3031041 with h8 | h8
  · exact List.all_eq_true.mp cA56 q (List.mem_range'.mpr ⟨(q - 3014657) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3047425 with h9 | h9
  · exact List.all_eq_true.mp cA57 q (List.mem_range'.mpr ⟨(q - 3031041) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3063809 with h10 | h10
  · exact List.all_eq_true.mp cA58 q (List.mem_range'.mpr ⟨(q - 3047425) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3080193 with h11 | h11
  · exact List.all_eq_true.mp cA59 q (List.mem_range'.mpr ⟨(q - 3063809) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3096577 with h12 | h12
  · exact List.all_eq_true.mp cA60 q (List.mem_range'.mpr ⟨(q - 3080193) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3112961 with h13 | h13
  · exact List.all_eq_true.mp cA61 q (List.mem_range'.mpr ⟨(q - 3096577) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3129345 with h14 | h14
  · exact List.all_eq_true.mp cA62 q (List.mem_range'.mpr ⟨(q - 3112961) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA63 q (List.mem_range'.mpr ⟨(q - 3129345) / 8, by omega, by omega⟩)

theorem dA4 (q : ℕ) (hlo : 3145729 ≤ q) (hhi : q < 3407873) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 3162113 with h0 | h0
  · exact List.all_eq_true.mp cA64 q (List.mem_range'.mpr ⟨(q - 3145729) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3178497 with h1 | h1
  · exact List.all_eq_true.mp cA65 q (List.mem_range'.mpr ⟨(q - 3162113) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3194881 with h2 | h2
  · exact List.all_eq_true.mp cA66 q (List.mem_range'.mpr ⟨(q - 3178497) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3211265 with h3 | h3
  · exact List.all_eq_true.mp cA67 q (List.mem_range'.mpr ⟨(q - 3194881) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3227649 with h4 | h4
  · exact List.all_eq_true.mp cA68 q (List.mem_range'.mpr ⟨(q - 3211265) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3244033 with h5 | h5
  · exact List.all_eq_true.mp cA69 q (List.mem_range'.mpr ⟨(q - 3227649) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3260417 with h6 | h6
  · exact List.all_eq_true.mp cA70 q (List.mem_range'.mpr ⟨(q - 3244033) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3276801 with h7 | h7
  · exact List.all_eq_true.mp cA71 q (List.mem_range'.mpr ⟨(q - 3260417) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3293185 with h8 | h8
  · exact List.all_eq_true.mp cA72 q (List.mem_range'.mpr ⟨(q - 3276801) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3309569 with h9 | h9
  · exact List.all_eq_true.mp cA73 q (List.mem_range'.mpr ⟨(q - 3293185) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3325953 with h10 | h10
  · exact List.all_eq_true.mp cA74 q (List.mem_range'.mpr ⟨(q - 3309569) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3342337 with h11 | h11
  · exact List.all_eq_true.mp cA75 q (List.mem_range'.mpr ⟨(q - 3325953) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3358721 with h12 | h12
  · exact List.all_eq_true.mp cA76 q (List.mem_range'.mpr ⟨(q - 3342337) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3375105 with h13 | h13
  · exact List.all_eq_true.mp cA77 q (List.mem_range'.mpr ⟨(q - 3358721) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3391489 with h14 | h14
  · exact List.all_eq_true.mp cA78 q (List.mem_range'.mpr ⟨(q - 3375105) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA79 q (List.mem_range'.mpr ⟨(q - 3391489) / 8, by omega, by omega⟩)

theorem dA5 (q : ℕ) (hlo : 3407873 ≤ q) (hhi : q < 3670017) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 3424257 with h0 | h0
  · exact List.all_eq_true.mp cA80 q (List.mem_range'.mpr ⟨(q - 3407873) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3440641 with h1 | h1
  · exact List.all_eq_true.mp cA81 q (List.mem_range'.mpr ⟨(q - 3424257) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3457025 with h2 | h2
  · exact List.all_eq_true.mp cA82 q (List.mem_range'.mpr ⟨(q - 3440641) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3473409 with h3 | h3
  · exact List.all_eq_true.mp cA83 q (List.mem_range'.mpr ⟨(q - 3457025) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3489793 with h4 | h4
  · exact List.all_eq_true.mp cA84 q (List.mem_range'.mpr ⟨(q - 3473409) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3506177 with h5 | h5
  · exact List.all_eq_true.mp cA85 q (List.mem_range'.mpr ⟨(q - 3489793) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3522561 with h6 | h6
  · exact List.all_eq_true.mp cA86 q (List.mem_range'.mpr ⟨(q - 3506177) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3538945 with h7 | h7
  · exact List.all_eq_true.mp cA87 q (List.mem_range'.mpr ⟨(q - 3522561) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3555329 with h8 | h8
  · exact List.all_eq_true.mp cA88 q (List.mem_range'.mpr ⟨(q - 3538945) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3571713 with h9 | h9
  · exact List.all_eq_true.mp cA89 q (List.mem_range'.mpr ⟨(q - 3555329) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3588097 with h10 | h10
  · exact List.all_eq_true.mp cA90 q (List.mem_range'.mpr ⟨(q - 3571713) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3604481 with h11 | h11
  · exact List.all_eq_true.mp cA91 q (List.mem_range'.mpr ⟨(q - 3588097) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3620865 with h12 | h12
  · exact List.all_eq_true.mp cA92 q (List.mem_range'.mpr ⟨(q - 3604481) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3637249 with h13 | h13
  · exact List.all_eq_true.mp cA93 q (List.mem_range'.mpr ⟨(q - 3620865) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3653633 with h14 | h14
  · exact List.all_eq_true.mp cA94 q (List.mem_range'.mpr ⟨(q - 3637249) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA95 q (List.mem_range'.mpr ⟨(q - 3653633) / 8, by omega, by omega⟩)

theorem dA6 (q : ℕ) (hlo : 3670017 ≤ q) (hhi : q < 3932161) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 3686401 with h0 | h0
  · exact List.all_eq_true.mp cA96 q (List.mem_range'.mpr ⟨(q - 3670017) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3702785 with h1 | h1
  · exact List.all_eq_true.mp cA97 q (List.mem_range'.mpr ⟨(q - 3686401) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3719169 with h2 | h2
  · exact List.all_eq_true.mp cA98 q (List.mem_range'.mpr ⟨(q - 3702785) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3735553 with h3 | h3
  · exact List.all_eq_true.mp cA99 q (List.mem_range'.mpr ⟨(q - 3719169) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3751937 with h4 | h4
  · exact List.all_eq_true.mp cA100 q (List.mem_range'.mpr ⟨(q - 3735553) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3768321 with h5 | h5
  · exact List.all_eq_true.mp cA101 q (List.mem_range'.mpr ⟨(q - 3751937) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3784705 with h6 | h6
  · exact List.all_eq_true.mp cA102 q (List.mem_range'.mpr ⟨(q - 3768321) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3801089 with h7 | h7
  · exact List.all_eq_true.mp cA103 q (List.mem_range'.mpr ⟨(q - 3784705) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3817473 with h8 | h8
  · exact List.all_eq_true.mp cA104 q (List.mem_range'.mpr ⟨(q - 3801089) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3833857 with h9 | h9
  · exact List.all_eq_true.mp cA105 q (List.mem_range'.mpr ⟨(q - 3817473) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3850241 with h10 | h10
  · exact List.all_eq_true.mp cA106 q (List.mem_range'.mpr ⟨(q - 3833857) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3866625 with h11 | h11
  · exact List.all_eq_true.mp cA107 q (List.mem_range'.mpr ⟨(q - 3850241) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3883009 with h12 | h12
  · exact List.all_eq_true.mp cA108 q (List.mem_range'.mpr ⟨(q - 3866625) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3899393 with h13 | h13
  · exact List.all_eq_true.mp cA109 q (List.mem_range'.mpr ⟨(q - 3883009) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3915777 with h14 | h14
  · exact List.all_eq_true.mp cA110 q (List.mem_range'.mpr ⟨(q - 3899393) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA111 q (List.mem_range'.mpr ⟨(q - 3915777) / 8, by omega, by omega⟩)

theorem dA7 (q : ℕ) (hlo : 3932161 ≤ q) (hhi : q < 4194305) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 3948545 with h0 | h0
  · exact List.all_eq_true.mp cA112 q (List.mem_range'.mpr ⟨(q - 3932161) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3964929 with h1 | h1
  · exact List.all_eq_true.mp cA113 q (List.mem_range'.mpr ⟨(q - 3948545) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3981313 with h2 | h2
  · exact List.all_eq_true.mp cA114 q (List.mem_range'.mpr ⟨(q - 3964929) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3997697 with h3 | h3
  · exact List.all_eq_true.mp cA115 q (List.mem_range'.mpr ⟨(q - 3981313) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4014081 with h4 | h4
  · exact List.all_eq_true.mp cA116 q (List.mem_range'.mpr ⟨(q - 3997697) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4030465 with h5 | h5
  · exact List.all_eq_true.mp cA117 q (List.mem_range'.mpr ⟨(q - 4014081) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4046849 with h6 | h6
  · exact List.all_eq_true.mp cA118 q (List.mem_range'.mpr ⟨(q - 4030465) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4063233 with h7 | h7
  · exact List.all_eq_true.mp cA119 q (List.mem_range'.mpr ⟨(q - 4046849) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4079617 with h8 | h8
  · exact List.all_eq_true.mp cA120 q (List.mem_range'.mpr ⟨(q - 4063233) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4096001 with h9 | h9
  · exact List.all_eq_true.mp cA121 q (List.mem_range'.mpr ⟨(q - 4079617) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4112385 with h10 | h10
  · exact List.all_eq_true.mp cA122 q (List.mem_range'.mpr ⟨(q - 4096001) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4128769 with h11 | h11
  · exact List.all_eq_true.mp cA123 q (List.mem_range'.mpr ⟨(q - 4112385) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4145153 with h12 | h12
  · exact List.all_eq_true.mp cA124 q (List.mem_range'.mpr ⟨(q - 4128769) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4161537 with h13 | h13
  · exact List.all_eq_true.mp cA125 q (List.mem_range'.mpr ⟨(q - 4145153) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4177921 with h14 | h14
  · exact List.all_eq_true.mp cA126 q (List.mem_range'.mpr ⟨(q - 4161537) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA127 q (List.mem_range'.mpr ⟨(q - 4177921) / 8, by omega, by omega⟩)

theorem dB0 (q : ℕ) (hlo : 2097159 ≤ q) (hhi : q < 2359303) (h8 : q % 8 = 7) :
    good q = true := by
  rcases Nat.lt_or_ge q 2113543 with h0 | h0
  · exact List.all_eq_true.mp cB0 q (List.mem_range'.mpr ⟨(q - 2097159) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2129927 with h1 | h1
  · exact List.all_eq_true.mp cB1 q (List.mem_range'.mpr ⟨(q - 2113543) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2146311 with h2 | h2
  · exact List.all_eq_true.mp cB2 q (List.mem_range'.mpr ⟨(q - 2129927) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2162695 with h3 | h3
  · exact List.all_eq_true.mp cB3 q (List.mem_range'.mpr ⟨(q - 2146311) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2179079 with h4 | h4
  · exact List.all_eq_true.mp cB4 q (List.mem_range'.mpr ⟨(q - 2162695) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2195463 with h5 | h5
  · exact List.all_eq_true.mp cB5 q (List.mem_range'.mpr ⟨(q - 2179079) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2211847 with h6 | h6
  · exact List.all_eq_true.mp cB6 q (List.mem_range'.mpr ⟨(q - 2195463) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2228231 with h7 | h7
  · exact List.all_eq_true.mp cB7 q (List.mem_range'.mpr ⟨(q - 2211847) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2244615 with h8 | h8
  · exact List.all_eq_true.mp cB8 q (List.mem_range'.mpr ⟨(q - 2228231) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2260999 with h9 | h9
  · exact List.all_eq_true.mp cB9 q (List.mem_range'.mpr ⟨(q - 2244615) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2277383 with h10 | h10
  · exact List.all_eq_true.mp cB10 q (List.mem_range'.mpr ⟨(q - 2260999) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2293767 with h11 | h11
  · exact List.all_eq_true.mp cB11 q (List.mem_range'.mpr ⟨(q - 2277383) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2310151 with h12 | h12
  · exact List.all_eq_true.mp cB12 q (List.mem_range'.mpr ⟨(q - 2293767) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2326535 with h13 | h13
  · exact List.all_eq_true.mp cB13 q (List.mem_range'.mpr ⟨(q - 2310151) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2342919 with h14 | h14
  · exact List.all_eq_true.mp cB14 q (List.mem_range'.mpr ⟨(q - 2326535) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB15 q (List.mem_range'.mpr ⟨(q - 2342919) / 8, by omega, by omega⟩)

theorem dB1 (q : ℕ) (hlo : 2359303 ≤ q) (hhi : q < 2621447) (h8 : q % 8 = 7) :
    good q = true := by
  rcases Nat.lt_or_ge q 2375687 with h0 | h0
  · exact List.all_eq_true.mp cB16 q (List.mem_range'.mpr ⟨(q - 2359303) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2392071 with h1 | h1
  · exact List.all_eq_true.mp cB17 q (List.mem_range'.mpr ⟨(q - 2375687) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2408455 with h2 | h2
  · exact List.all_eq_true.mp cB18 q (List.mem_range'.mpr ⟨(q - 2392071) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2424839 with h3 | h3
  · exact List.all_eq_true.mp cB19 q (List.mem_range'.mpr ⟨(q - 2408455) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2441223 with h4 | h4
  · exact List.all_eq_true.mp cB20 q (List.mem_range'.mpr ⟨(q - 2424839) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2457607 with h5 | h5
  · exact List.all_eq_true.mp cB21 q (List.mem_range'.mpr ⟨(q - 2441223) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2473991 with h6 | h6
  · exact List.all_eq_true.mp cB22 q (List.mem_range'.mpr ⟨(q - 2457607) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2490375 with h7 | h7
  · exact List.all_eq_true.mp cB23 q (List.mem_range'.mpr ⟨(q - 2473991) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2506759 with h8 | h8
  · exact List.all_eq_true.mp cB24 q (List.mem_range'.mpr ⟨(q - 2490375) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2523143 with h9 | h9
  · exact List.all_eq_true.mp cB25 q (List.mem_range'.mpr ⟨(q - 2506759) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2539527 with h10 | h10
  · exact List.all_eq_true.mp cB26 q (List.mem_range'.mpr ⟨(q - 2523143) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2555911 with h11 | h11
  · exact List.all_eq_true.mp cB27 q (List.mem_range'.mpr ⟨(q - 2539527) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2572295 with h12 | h12
  · exact List.all_eq_true.mp cB28 q (List.mem_range'.mpr ⟨(q - 2555911) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2588679 with h13 | h13
  · exact List.all_eq_true.mp cB29 q (List.mem_range'.mpr ⟨(q - 2572295) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2605063 with h14 | h14
  · exact List.all_eq_true.mp cB30 q (List.mem_range'.mpr ⟨(q - 2588679) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB31 q (List.mem_range'.mpr ⟨(q - 2605063) / 8, by omega, by omega⟩)

theorem dB2 (q : ℕ) (hlo : 2621447 ≤ q) (hhi : q < 2883591) (h8 : q % 8 = 7) :
    good q = true := by
  rcases Nat.lt_or_ge q 2637831 with h0 | h0
  · exact List.all_eq_true.mp cB32 q (List.mem_range'.mpr ⟨(q - 2621447) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2654215 with h1 | h1
  · exact List.all_eq_true.mp cB33 q (List.mem_range'.mpr ⟨(q - 2637831) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2670599 with h2 | h2
  · exact List.all_eq_true.mp cB34 q (List.mem_range'.mpr ⟨(q - 2654215) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2686983 with h3 | h3
  · exact List.all_eq_true.mp cB35 q (List.mem_range'.mpr ⟨(q - 2670599) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2703367 with h4 | h4
  · exact List.all_eq_true.mp cB36 q (List.mem_range'.mpr ⟨(q - 2686983) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2719751 with h5 | h5
  · exact List.all_eq_true.mp cB37 q (List.mem_range'.mpr ⟨(q - 2703367) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2736135 with h6 | h6
  · exact List.all_eq_true.mp cB38 q (List.mem_range'.mpr ⟨(q - 2719751) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2752519 with h7 | h7
  · exact List.all_eq_true.mp cB39 q (List.mem_range'.mpr ⟨(q - 2736135) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2768903 with h8 | h8
  · exact List.all_eq_true.mp cB40 q (List.mem_range'.mpr ⟨(q - 2752519) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2785287 with h9 | h9
  · exact List.all_eq_true.mp cB41 q (List.mem_range'.mpr ⟨(q - 2768903) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2801671 with h10 | h10
  · exact List.all_eq_true.mp cB42 q (List.mem_range'.mpr ⟨(q - 2785287) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2818055 with h11 | h11
  · exact List.all_eq_true.mp cB43 q (List.mem_range'.mpr ⟨(q - 2801671) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2834439 with h12 | h12
  · exact List.all_eq_true.mp cB44 q (List.mem_range'.mpr ⟨(q - 2818055) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2850823 with h13 | h13
  · exact List.all_eq_true.mp cB45 q (List.mem_range'.mpr ⟨(q - 2834439) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2867207 with h14 | h14
  · exact List.all_eq_true.mp cB46 q (List.mem_range'.mpr ⟨(q - 2850823) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB47 q (List.mem_range'.mpr ⟨(q - 2867207) / 8, by omega, by omega⟩)

theorem dB3 (q : ℕ) (hlo : 2883591 ≤ q) (hhi : q < 3145735) (h8 : q % 8 = 7) :
    good q = true := by
  rcases Nat.lt_or_ge q 2899975 with h0 | h0
  · exact List.all_eq_true.mp cB48 q (List.mem_range'.mpr ⟨(q - 2883591) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2916359 with h1 | h1
  · exact List.all_eq_true.mp cB49 q (List.mem_range'.mpr ⟨(q - 2899975) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2932743 with h2 | h2
  · exact List.all_eq_true.mp cB50 q (List.mem_range'.mpr ⟨(q - 2916359) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2949127 with h3 | h3
  · exact List.all_eq_true.mp cB51 q (List.mem_range'.mpr ⟨(q - 2932743) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2965511 with h4 | h4
  · exact List.all_eq_true.mp cB52 q (List.mem_range'.mpr ⟨(q - 2949127) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2981895 with h5 | h5
  · exact List.all_eq_true.mp cB53 q (List.mem_range'.mpr ⟨(q - 2965511) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 2998279 with h6 | h6
  · exact List.all_eq_true.mp cB54 q (List.mem_range'.mpr ⟨(q - 2981895) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3014663 with h7 | h7
  · exact List.all_eq_true.mp cB55 q (List.mem_range'.mpr ⟨(q - 2998279) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3031047 with h8 | h8
  · exact List.all_eq_true.mp cB56 q (List.mem_range'.mpr ⟨(q - 3014663) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3047431 with h9 | h9
  · exact List.all_eq_true.mp cB57 q (List.mem_range'.mpr ⟨(q - 3031047) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3063815 with h10 | h10
  · exact List.all_eq_true.mp cB58 q (List.mem_range'.mpr ⟨(q - 3047431) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3080199 with h11 | h11
  · exact List.all_eq_true.mp cB59 q (List.mem_range'.mpr ⟨(q - 3063815) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3096583 with h12 | h12
  · exact List.all_eq_true.mp cB60 q (List.mem_range'.mpr ⟨(q - 3080199) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3112967 with h13 | h13
  · exact List.all_eq_true.mp cB61 q (List.mem_range'.mpr ⟨(q - 3096583) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3129351 with h14 | h14
  · exact List.all_eq_true.mp cB62 q (List.mem_range'.mpr ⟨(q - 3112967) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB63 q (List.mem_range'.mpr ⟨(q - 3129351) / 8, by omega, by omega⟩)

theorem dB4 (q : ℕ) (hlo : 3145735 ≤ q) (hhi : q < 3407879) (h8 : q % 8 = 7) :
    good q = true := by
  rcases Nat.lt_or_ge q 3162119 with h0 | h0
  · exact List.all_eq_true.mp cB64 q (List.mem_range'.mpr ⟨(q - 3145735) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3178503 with h1 | h1
  · exact List.all_eq_true.mp cB65 q (List.mem_range'.mpr ⟨(q - 3162119) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3194887 with h2 | h2
  · exact List.all_eq_true.mp cB66 q (List.mem_range'.mpr ⟨(q - 3178503) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3211271 with h3 | h3
  · exact List.all_eq_true.mp cB67 q (List.mem_range'.mpr ⟨(q - 3194887) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3227655 with h4 | h4
  · exact List.all_eq_true.mp cB68 q (List.mem_range'.mpr ⟨(q - 3211271) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3244039 with h5 | h5
  · exact List.all_eq_true.mp cB69 q (List.mem_range'.mpr ⟨(q - 3227655) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3260423 with h6 | h6
  · exact List.all_eq_true.mp cB70 q (List.mem_range'.mpr ⟨(q - 3244039) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3276807 with h7 | h7
  · exact List.all_eq_true.mp cB71 q (List.mem_range'.mpr ⟨(q - 3260423) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3293191 with h8 | h8
  · exact List.all_eq_true.mp cB72 q (List.mem_range'.mpr ⟨(q - 3276807) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3309575 with h9 | h9
  · exact List.all_eq_true.mp cB73 q (List.mem_range'.mpr ⟨(q - 3293191) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3325959 with h10 | h10
  · exact List.all_eq_true.mp cB74 q (List.mem_range'.mpr ⟨(q - 3309575) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3342343 with h11 | h11
  · exact List.all_eq_true.mp cB75 q (List.mem_range'.mpr ⟨(q - 3325959) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3358727 with h12 | h12
  · exact List.all_eq_true.mp cB76 q (List.mem_range'.mpr ⟨(q - 3342343) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3375111 with h13 | h13
  · exact List.all_eq_true.mp cB77 q (List.mem_range'.mpr ⟨(q - 3358727) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3391495 with h14 | h14
  · exact List.all_eq_true.mp cB78 q (List.mem_range'.mpr ⟨(q - 3375111) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB79 q (List.mem_range'.mpr ⟨(q - 3391495) / 8, by omega, by omega⟩)

theorem dB5 (q : ℕ) (hlo : 3407879 ≤ q) (hhi : q < 3670023) (h8 : q % 8 = 7) :
    good q = true := by
  rcases Nat.lt_or_ge q 3424263 with h0 | h0
  · exact List.all_eq_true.mp cB80 q (List.mem_range'.mpr ⟨(q - 3407879) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3440647 with h1 | h1
  · exact List.all_eq_true.mp cB81 q (List.mem_range'.mpr ⟨(q - 3424263) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3457031 with h2 | h2
  · exact List.all_eq_true.mp cB82 q (List.mem_range'.mpr ⟨(q - 3440647) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3473415 with h3 | h3
  · exact List.all_eq_true.mp cB83 q (List.mem_range'.mpr ⟨(q - 3457031) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3489799 with h4 | h4
  · exact List.all_eq_true.mp cB84 q (List.mem_range'.mpr ⟨(q - 3473415) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3506183 with h5 | h5
  · exact List.all_eq_true.mp cB85 q (List.mem_range'.mpr ⟨(q - 3489799) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3522567 with h6 | h6
  · exact List.all_eq_true.mp cB86 q (List.mem_range'.mpr ⟨(q - 3506183) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3538951 with h7 | h7
  · exact List.all_eq_true.mp cB87 q (List.mem_range'.mpr ⟨(q - 3522567) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3555335 with h8 | h8
  · exact List.all_eq_true.mp cB88 q (List.mem_range'.mpr ⟨(q - 3538951) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3571719 with h9 | h9
  · exact List.all_eq_true.mp cB89 q (List.mem_range'.mpr ⟨(q - 3555335) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3588103 with h10 | h10
  · exact List.all_eq_true.mp cB90 q (List.mem_range'.mpr ⟨(q - 3571719) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3604487 with h11 | h11
  · exact List.all_eq_true.mp cB91 q (List.mem_range'.mpr ⟨(q - 3588103) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3620871 with h12 | h12
  · exact List.all_eq_true.mp cB92 q (List.mem_range'.mpr ⟨(q - 3604487) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3637255 with h13 | h13
  · exact List.all_eq_true.mp cB93 q (List.mem_range'.mpr ⟨(q - 3620871) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3653639 with h14 | h14
  · exact List.all_eq_true.mp cB94 q (List.mem_range'.mpr ⟨(q - 3637255) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB95 q (List.mem_range'.mpr ⟨(q - 3653639) / 8, by omega, by omega⟩)

theorem dB6 (q : ℕ) (hlo : 3670023 ≤ q) (hhi : q < 3932167) (h8 : q % 8 = 7) :
    good q = true := by
  rcases Nat.lt_or_ge q 3686407 with h0 | h0
  · exact List.all_eq_true.mp cB96 q (List.mem_range'.mpr ⟨(q - 3670023) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3702791 with h1 | h1
  · exact List.all_eq_true.mp cB97 q (List.mem_range'.mpr ⟨(q - 3686407) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3719175 with h2 | h2
  · exact List.all_eq_true.mp cB98 q (List.mem_range'.mpr ⟨(q - 3702791) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3735559 with h3 | h3
  · exact List.all_eq_true.mp cB99 q (List.mem_range'.mpr ⟨(q - 3719175) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3751943 with h4 | h4
  · exact List.all_eq_true.mp cB100 q (List.mem_range'.mpr ⟨(q - 3735559) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3768327 with h5 | h5
  · exact List.all_eq_true.mp cB101 q (List.mem_range'.mpr ⟨(q - 3751943) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3784711 with h6 | h6
  · exact List.all_eq_true.mp cB102 q (List.mem_range'.mpr ⟨(q - 3768327) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3801095 with h7 | h7
  · exact List.all_eq_true.mp cB103 q (List.mem_range'.mpr ⟨(q - 3784711) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3817479 with h8 | h8
  · exact List.all_eq_true.mp cB104 q (List.mem_range'.mpr ⟨(q - 3801095) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3833863 with h9 | h9
  · exact List.all_eq_true.mp cB105 q (List.mem_range'.mpr ⟨(q - 3817479) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3850247 with h10 | h10
  · exact List.all_eq_true.mp cB106 q (List.mem_range'.mpr ⟨(q - 3833863) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3866631 with h11 | h11
  · exact List.all_eq_true.mp cB107 q (List.mem_range'.mpr ⟨(q - 3850247) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3883015 with h12 | h12
  · exact List.all_eq_true.mp cB108 q (List.mem_range'.mpr ⟨(q - 3866631) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3899399 with h13 | h13
  · exact List.all_eq_true.mp cB109 q (List.mem_range'.mpr ⟨(q - 3883015) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3915783 with h14 | h14
  · exact List.all_eq_true.mp cB110 q (List.mem_range'.mpr ⟨(q - 3899399) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB111 q (List.mem_range'.mpr ⟨(q - 3915783) / 8, by omega, by omega⟩)

theorem dB7 (q : ℕ) (hlo : 3932167 ≤ q) (hhi : q < 4194305) (h8 : q % 8 = 7) :
    good q = true := by
  rcases Nat.lt_or_ge q 3948551 with h0 | h0
  · exact List.all_eq_true.mp cB112 q (List.mem_range'.mpr ⟨(q - 3932167) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3964935 with h1 | h1
  · exact List.all_eq_true.mp cB113 q (List.mem_range'.mpr ⟨(q - 3948551) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3981319 with h2 | h2
  · exact List.all_eq_true.mp cB114 q (List.mem_range'.mpr ⟨(q - 3964935) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 3997703 with h3 | h3
  · exact List.all_eq_true.mp cB115 q (List.mem_range'.mpr ⟨(q - 3981319) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4014087 with h4 | h4
  · exact List.all_eq_true.mp cB116 q (List.mem_range'.mpr ⟨(q - 3997703) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4030471 with h5 | h5
  · exact List.all_eq_true.mp cB117 q (List.mem_range'.mpr ⟨(q - 4014087) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4046855 with h6 | h6
  · exact List.all_eq_true.mp cB118 q (List.mem_range'.mpr ⟨(q - 4030471) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4063239 with h7 | h7
  · exact List.all_eq_true.mp cB119 q (List.mem_range'.mpr ⟨(q - 4046855) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4079623 with h8 | h8
  · exact List.all_eq_true.mp cB120 q (List.mem_range'.mpr ⟨(q - 4063239) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4096007 with h9 | h9
  · exact List.all_eq_true.mp cB121 q (List.mem_range'.mpr ⟨(q - 4079623) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4112391 with h10 | h10
  · exact List.all_eq_true.mp cB122 q (List.mem_range'.mpr ⟨(q - 4096007) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4128775 with h11 | h11
  · exact List.all_eq_true.mp cB123 q (List.mem_range'.mpr ⟨(q - 4112391) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4145159 with h12 | h12
  · exact List.all_eq_true.mp cB124 q (List.mem_range'.mpr ⟨(q - 4128775) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4161543 with h13 | h13
  · exact List.all_eq_true.mp cB125 q (List.mem_range'.mpr ⟨(q - 4145159) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 4177927 with h14 | h14
  · exact List.all_eq_true.mp cB126 q (List.mem_range'.mpr ⟨(q - 4161543) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB127 q (List.mem_range'.mpr ⟨(q - 4177927) / 8, by omega, by omega⟩)

theorem all_good (q : ℕ) (hlo : 2097152 < q) (hhi : q ≤ 4194304) (h8 : q % 8 = 1 ∨ q % 8 = 7) :
    good q = true := by
  rcases h8 with h8 | h8
  · rcases Nat.lt_or_ge q 2359297 with g0 | g0
    · exact dA0 q (by omega) g0 h8
    rcases Nat.lt_or_ge q 2621441 with g1 | g1
    · exact dA1 q (by omega) g1 h8
    rcases Nat.lt_or_ge q 2883585 with g2 | g2
    · exact dA2 q (by omega) g2 h8
    rcases Nat.lt_or_ge q 3145729 with g3 | g3
    · exact dA3 q (by omega) g3 h8
    rcases Nat.lt_or_ge q 3407873 with g4 | g4
    · exact dA4 q (by omega) g4 h8
    rcases Nat.lt_or_ge q 3670017 with g5 | g5
    · exact dA5 q (by omega) g5 h8
    rcases Nat.lt_or_ge q 3932161 with g6 | g6
    · exact dA6 q (by omega) g6 h8
    exact dA7 q (by omega) (by omega) h8
  · rcases Nat.lt_or_ge q 2359303 with g0 | g0
    · exact dB0 q (by omega) g0 h8
    rcases Nat.lt_or_ge q 2621447 with g1 | g1
    · exact dB1 q (by omega) g1 h8
    rcases Nat.lt_or_ge q 2883591 with g2 | g2
    · exact dB2 q (by omega) g2 h8
    rcases Nat.lt_or_ge q 3145735 with g3 | g3
    · exact dB3 q (by omega) g3 h8
    rcases Nat.lt_or_ge q 3407879 with g4 | g4
    · exact dB4 q (by omega) g4 h8
    rcases Nat.lt_or_ge q 3670023 with g5 | g5
    · exact dB5 q (by omega) g5 h8
    rcases Nat.lt_or_ge q 3932167 with g6 | g6
    · exact dB6 q (by omega) g6 h8
    exact dB7 q (by omega) (by omega) h8

end WiefH2

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
  unfold OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2
  intro q hlo hhi _ h8 hdvd
  have h1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
  have hq2 : 1 < q ^ 2 := by
    first
      | exact Nat.one_lt_pow two_ne_zero (by omega)
      | (rw [pow_two]; nlinarith)
  have hm : 2 ^ (q - 1) % q ^ 2 = 1 := by
    first
      | (obtain ⟨c, hc⟩ := hdvd
         have e : 2 ^ (q - 1) = 1 + q ^ 2 * c := by omega
         rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq2])
      | (have h := (Nat.modEq_iff_dvd' h1).mpr hdvd
         unfold Nat.ModEq at h
         rw [Nat.mod_eq_of_lt hq2] at h
         exact h.symm)
  have hg : WiefH2.good q = true := WiefH2.all_good q hlo hhi h8
  first
    | simp [WiefH2.good, hm] at hg
    | (rw [WiefH2.good, hm] at hg
       exact absurd hg (by decide))
