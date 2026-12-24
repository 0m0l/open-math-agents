import OMAReductions.R_oeis_a002450_R1_H2_R2
import Mathlib

/-!
  Threshold split for H1 of oeis-a002450.R1.H2.R2 at n = 1791.
  For every n ≤ 1791 with n % 12 = 3 (150 cases), we exhibit an explicit
  stopping time t with collatz^[t] n < n.
  The leftover is every n > 1791.
-/

namespace OMA.R_oeis_a002450_R1_H2_R2_H1_R1

open OMA.S_oeis_a002450

private lemma iter_trans {a b c m n : ℕ} (h1 : collatz^[m] a = b) (h2 : collatz^[n] b = c) :
    collatz^[n + m] a = c := by
  rw [Function.iterate_add_apply, h1, h2]

private theorem drop_0 : ∃ t : ℕ, collatz^[t] 3 < 3 := ⟨6, by rw [(by decide : collatz^[6] 3 = 2)]; norm_num⟩
private theorem drop_1 : ∃ t : ℕ, collatz^[t] 15 < 15 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 15 = 80) (by decide : collatz^[3] 80 = 10))]; norm_num⟩
private theorem drop_2 : ∃ t : ℕ, collatz^[t] 27 < 27 := ⟨96, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 27 = 142) (by decide : collatz^[8] 142 = 121)) (by decide : collatz^[8] 121 = 103)) (by decide : collatz^[8] 103 = 526)) (by decide : collatz^[8] 526 = 445)) (by decide : collatz^[8] 445 = 377)) (by decide : collatz^[8] 377 = 319)) (by decide : collatz^[8] 319 = 1619)) (by decide : collatz^[8] 1619 = 1367)) (by decide : collatz^[8] 1367 = 1154)) (by decide : collatz^[8] 1154 = 976)) (by decide : collatz^[8] 976 = 23))]; norm_num⟩
private theorem drop_3 : ∃ t : ℕ, collatz^[t] 39 < 39 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 39 = 202) (by decide : collatz^[5] 202 = 38))]; norm_num⟩
private theorem drop_4 : ∃ t : ℕ, collatz^[t] 51 < 51 := ⟨6, by rw [(by decide : collatz^[6] 51 = 29)]; norm_num⟩
private theorem drop_5 : ∃ t : ℕ, collatz^[t] 63 < 63 := ⟨88, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 63 = 323) (by decide : collatz^[8] 323 = 274)) (by decide : collatz^[8] 274 = 233)) (by decide : collatz^[8] 233 = 1186)) (by decide : collatz^[8] 1186 = 167)) (by decide : collatz^[8] 167 = 850)) (by decide : collatz^[8] 850 = 719)) (by decide : collatz^[8] 719 = 3644)) (by decide : collatz^[8] 3644 = 3077)) (by decide : collatz^[8] 3077 = 433)) (by decide : collatz^[8] 433 = 61))]; norm_num⟩
private theorem drop_6 : ∃ t : ℕ, collatz^[t] 75 < 75 := ⟨8, by rw [(by decide : collatz^[8] 75 = 64)]; norm_num⟩
private theorem drop_7 : ∃ t : ℕ, collatz^[t] 87 < 87 := ⟨8, by rw [(by decide : collatz^[8] 87 = 74)]; norm_num⟩
private theorem drop_8 : ∃ t : ℕ, collatz^[t] 99 < 99 := ⟨6, by rw [(by decide : collatz^[6] 99 = 56)]; norm_num⟩
private theorem drop_9 : ∃ t : ℕ, collatz^[t] 111 < 111 := ⟨50, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 111 = 566) (by decide : collatz^[8] 566 = 479)) (by decide : collatz^[8] 479 = 2429)) (by decide : collatz^[8] 2429 = 2051)) (by decide : collatz^[8] 2051 = 1732)) (by decide : collatz^[8] 1732 = 244)) (by decide : collatz^[2] 244 = 61))]; norm_num⟩
private theorem drop_10 : ∃ t : ℕ, collatz^[t] 123 < 123 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 123 = 628) (by decide : collatz^[5] 628 = 118))]; norm_num⟩
private theorem drop_11 : ∃ t : ℕ, collatz^[t] 135 < 135 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 135 = 688) (by decide : collatz^[3] 688 = 86))]; norm_num⟩
private theorem drop_12 : ∃ t : ℕ, collatz^[t] 147 < 147 := ⟨6, by rw [(by decide : collatz^[6] 147 = 83)]; norm_num⟩
private theorem drop_13 : ∃ t : ℕ, collatz^[t] 159 < 159 := ⟨34, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 159 = 809) (by decide : collatz^[8] 809 = 4102)) (by decide : collatz^[8] 4102 = 577)) (by decide : collatz^[8] 577 = 488)) (by decide : collatz^[2] 488 = 122))]; norm_num⟩
private theorem drop_14 : ∃ t : ℕ, collatz^[t] 171 < 171 := ⟨8, by rw [(by decide : collatz^[8] 171 = 145)]; norm_num⟩
private theorem drop_15 : ∃ t : ℕ, collatz^[t] 183 < 183 := ⟨8, by rw [(by decide : collatz^[8] 183 = 155)]; norm_num⟩
private theorem drop_16 : ∃ t : ℕ, collatz^[t] 195 < 195 := ⟨6, by rw [(by decide : collatz^[6] 195 = 110)]; norm_num⟩
private theorem drop_17 : ∃ t : ℕ, collatz^[t] 207 < 207 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 207 = 1052) (by decide : collatz^[8] 1052 = 890)) (by decide : collatz^[5] 890 = 167))]; norm_num⟩
private theorem drop_18 : ∃ t : ℕ, collatz^[t] 219 < 219 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 219 = 1114) (by decide : collatz^[5] 1114 = 209))]; norm_num⟩
private theorem drop_19 : ∃ t : ℕ, collatz^[t] 231 < 231 := ⟨19, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 231 = 1174) (by decide : collatz^[8] 1174 = 992)) (by decide : collatz^[3] 992 = 124))]; norm_num⟩
private theorem drop_20 : ∃ t : ℕ, collatz^[t] 243 < 243 := ⟨6, by rw [(by decide : collatz^[6] 243 = 137)]; norm_num⟩
private theorem drop_21 : ∃ t : ℕ, collatz^[t] 255 < 255 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 255 = 1295) (by decide : collatz^[8] 1295 = 6560)) (by decide : collatz^[5] 6560 = 205))]; norm_num⟩
private theorem drop_22 : ∃ t : ℕ, collatz^[t] 267 < 267 := ⟨8, by rw [(by decide : collatz^[8] 267 = 226)]; norm_num⟩
private theorem drop_23 : ∃ t : ℕ, collatz^[t] 279 < 279 := ⟨8, by rw [(by decide : collatz^[8] 279 = 236)]; norm_num⟩
private theorem drop_24 : ∃ t : ℕ, collatz^[t] 291 < 291 := ⟨6, by rw [(by decide : collatz^[6] 291 = 164)]; norm_num⟩
private theorem drop_25 : ∃ t : ℕ, collatz^[t] 303 < 303 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 303 = 1538) (by decide : collatz^[8] 1538 = 1300)) (by decide : collatz^[5] 1300 = 244))]; norm_num⟩
private theorem drop_26 : ∃ t : ℕ, collatz^[t] 315 < 315 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 315 = 1600) (by decide : collatz^[3] 1600 = 200))]; norm_num⟩
private theorem drop_27 : ∃ t : ℕ, collatz^[t] 327 < 327 := ⟨34, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 327 = 1660) (by decide : collatz^[8] 1660 = 1403)) (by decide : collatz^[8] 1403 = 7108)) (by decide : collatz^[8] 7108 = 1000)) (by decide : collatz^[2] 1000 = 250))]; norm_num⟩
private theorem drop_28 : ∃ t : ℕ, collatz^[t] 339 < 339 := ⟨6, by rw [(by decide : collatz^[6] 339 = 191)]; norm_num⟩
private theorem drop_29 : ∃ t : ℕ, collatz^[t] 351 < 351 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 351 = 1781) (by decide : collatz^[5] 1781 = 334))]; norm_num⟩
private theorem drop_30 : ∃ t : ℕ, collatz^[t] 363 < 363 := ⟨8, by rw [(by decide : collatz^[8] 363 = 307)]; norm_num⟩
private theorem drop_31 : ∃ t : ℕ, collatz^[t] 375 < 375 := ⟨8, by rw [(by decide : collatz^[8] 375 = 317)]; norm_num⟩
private theorem drop_32 : ∃ t : ℕ, collatz^[t] 387 < 387 := ⟨6, by rw [(by decide : collatz^[6] 387 = 218)]; norm_num⟩
private theorem drop_33 : ∃ t : ℕ, collatz^[t] 399 < 399 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 399 = 2024) (by decide : collatz^[3] 2024 = 253))]; norm_num⟩
private theorem drop_34 : ∃ t : ℕ, collatz^[t] 411 < 411 := ⟨24, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 411 = 2086) (by decide : collatz^[8] 2086 = 1762)) (by decide : collatz^[8] 1762 = 248))]; norm_num⟩
private theorem drop_35 : ∃ t : ℕ, collatz^[t] 423 < 423 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 423 = 2146) (by decide : collatz^[8] 2146 = 302))]; norm_num⟩
private theorem drop_36 : ∃ t : ℕ, collatz^[t] 435 < 435 := ⟨6, by rw [(by decide : collatz^[6] 435 = 245)]; norm_num⟩
private theorem drop_37 : ∃ t : ℕ, collatz^[t] 447 < 447 := ⟨65, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 447 = 2267) (by decide : collatz^[8] 2267 = 11482)) (by decide : collatz^[8] 11482 = 1615)) (by decide : collatz^[8] 1615 = 8180)) (by decide : collatz^[8] 8180 = 1151)) (by decide : collatz^[8] 1151 = 5831)) (by decide : collatz^[8] 5831 = 29524)) (by decide : collatz^[8] 29524 = 692)) (by decide : collatz^[1] 692 = 346))]; norm_num⟩
private theorem drop_38 : ∃ t : ℕ, collatz^[t] 459 < 459 := ⟨8, by rw [(by decide : collatz^[8] 459 = 388)]; norm_num⟩
private theorem drop_39 : ∃ t : ℕ, collatz^[t] 471 < 471 := ⟨8, by rw [(by decide : collatz^[8] 471 = 398)]; norm_num⟩
private theorem drop_40 : ∃ t : ℕ, collatz^[t] 483 < 483 := ⟨6, by rw [(by decide : collatz^[6] 483 = 272)]; norm_num⟩
private theorem drop_41 : ∃ t : ℕ, collatz^[t] 495 < 495 := ⟨44, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 495 = 2510) (by decide : collatz^[8] 2510 = 2119)) (by decide : collatz^[8] 2119 = 10732)) (by decide : collatz^[8] 10732 = 9058)) (by decide : collatz^[8] 9058 = 1274)) (by decide : collatz^[4] 1274 = 478))]; norm_num⟩
private theorem drop_42 : ∃ t : ℕ, collatz^[t] 507 < 507 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 507 = 2572) (by decide : collatz^[8] 2572 = 362))]; norm_num⟩
private theorem drop_43 : ∃ t : ℕ, collatz^[t] 519 < 519 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 519 = 2632) (by decide : collatz^[3] 2632 = 329))]; norm_num⟩
private theorem drop_44 : ∃ t : ℕ, collatz^[t] 531 < 531 := ⟨6, by rw [(by decide : collatz^[6] 531 = 299)]; norm_num⟩
private theorem drop_45 : ∃ t : ℕ, collatz^[t] 543 < 543 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 543 = 2753) (by decide : collatz^[8] 2753 = 2324)) (by decide : collatz^[5] 2324 = 436))]; norm_num⟩
private theorem drop_46 : ∃ t : ℕ, collatz^[t] 555 < 555 := ⟨8, by rw [(by decide : collatz^[8] 555 = 469)]; norm_num⟩
private theorem drop_47 : ∃ t : ℕ, collatz^[t] 567 < 567 := ⟨8, by rw [(by decide : collatz^[8] 567 = 479)]; norm_num⟩
private theorem drop_48 : ∃ t : ℕ, collatz^[t] 579 < 579 := ⟨6, by rw [(by decide : collatz^[6] 579 = 326)]; norm_num⟩
private theorem drop_49 : ∃ t : ℕ, collatz^[t] 591 < 591 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 591 = 2996) (by decide : collatz^[5] 2996 = 562))]; norm_num⟩
private theorem drop_50 : ∃ t : ℕ, collatz^[t] 603 < 603 := ⟨26, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 603 = 3058) (by decide : collatz^[8] 3058 = 2582)) (by decide : collatz^[8] 2582 = 2180)) (by decide : collatz^[2] 2180 = 545))]; norm_num⟩
private theorem drop_51 : ∃ t : ℕ, collatz^[t] 615 < 615 := ⟨19, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 615 = 3118) (by decide : collatz^[8] 3118 = 2632)) (by decide : collatz^[3] 2632 = 329))]; norm_num⟩
private theorem drop_52 : ∃ t : ℕ, collatz^[t] 627 < 627 := ⟨6, by rw [(by decide : collatz^[6] 627 = 353)]; norm_num⟩
private theorem drop_53 : ∃ t : ℕ, collatz^[t] 639 < 639 := ⟨37, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 639 = 3239) (by decide : collatz^[8] 3239 = 16402)) (by decide : collatz^[8] 16402 = 13841)) (by decide : collatz^[8] 13841 = 11680)) (by decide : collatz^[5] 11680 = 365))]; norm_num⟩
private theorem drop_54 : ∃ t : ℕ, collatz^[t] 651 < 651 := ⟨8, by rw [(by decide : collatz^[8] 651 = 550)]; norm_num⟩
private theorem drop_55 : ∃ t : ℕ, collatz^[t] 663 < 663 := ⟨8, by rw [(by decide : collatz^[8] 663 = 560)]; norm_num⟩
private theorem drop_56 : ∃ t : ℕ, collatz^[t] 675 < 675 := ⟨6, by rw [(by decide : collatz^[6] 675 = 380)]; norm_num⟩
private theorem drop_57 : ∃ t : ℕ, collatz^[t] 687 < 687 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 687 = 3482) (by decide : collatz^[5] 3482 = 653))]; norm_num⟩
private theorem drop_58 : ∃ t : ℕ, collatz^[t] 699 < 699 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 699 = 3544) (by decide : collatz^[3] 3544 = 443))]; norm_num⟩
private theorem drop_59 : ∃ t : ℕ, collatz^[t] 711 < 711 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 711 = 3604) (by decide : collatz^[5] 3604 = 676))]; norm_num⟩
private theorem drop_60 : ∃ t : ℕ, collatz^[t] 723 < 723 := ⟨6, by rw [(by decide : collatz^[6] 723 = 407)]; norm_num⟩
private theorem drop_61 : ∃ t : ℕ, collatz^[t] 735 < 735 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 735 = 3725) (by decide : collatz^[8] 3725 = 524))]; norm_num⟩
private theorem drop_62 : ∃ t : ℕ, collatz^[t] 747 < 747 := ⟨8, by rw [(by decide : collatz^[8] 747 = 631)]; norm_num⟩
private theorem drop_63 : ∃ t : ℕ, collatz^[t] 759 < 759 := ⟨8, by rw [(by decide : collatz^[8] 759 = 641)]; norm_num⟩
private theorem drop_64 : ∃ t : ℕ, collatz^[t] 771 < 771 := ⟨6, by rw [(by decide : collatz^[6] 771 = 434)]; norm_num⟩
private theorem drop_65 : ∃ t : ℕ, collatz^[t] 783 < 783 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 783 = 3968) (by decide : collatz^[3] 3968 = 496))]; norm_num⟩
private theorem drop_66 : ∃ t : ℕ, collatz^[t] 795 < 795 := ⟨44, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 795 = 4030) (by decide : collatz^[8] 4030 = 20410)) (by decide : collatz^[8] 20410 = 17224)) (by decide : collatz^[8] 17224 = 2423)) (by decide : collatz^[8] 2423 = 2045)) (by decide : collatz^[4] 2045 = 767))]; norm_num⟩
private theorem drop_67 : ∃ t : ℕ, collatz^[t] 807 < 807 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 807 = 4090) (by decide : collatz^[5] 4090 = 767))]; norm_num⟩
private theorem drop_68 : ∃ t : ℕ, collatz^[t] 819 < 819 := ⟨6, by rw [(by decide : collatz^[6] 819 = 461)]; norm_num⟩
private theorem drop_69 : ∃ t : ℕ, collatz^[t] 831 < 831 := ⟨24, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 831 = 4211) (by decide : collatz^[8] 4211 = 3554)) (by decide : collatz^[8] 3554 = 500))]; norm_num⟩
private theorem drop_70 : ∃ t : ℕ, collatz^[t] 843 < 843 := ⟨8, by rw [(by decide : collatz^[8] 843 = 712)]; norm_num⟩
private theorem drop_71 : ∃ t : ℕ, collatz^[t] 855 < 855 := ⟨8, by rw [(by decide : collatz^[8] 855 = 722)]; norm_num⟩
private theorem drop_72 : ∃ t : ℕ, collatz^[t] 867 < 867 := ⟨6, by rw [(by decide : collatz^[6] 867 = 488)]; norm_num⟩
private theorem drop_73 : ∃ t : ℕ, collatz^[t] 879 < 879 := ⟨19, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 879 = 4454) (by decide : collatz^[8] 4454 = 3760)) (by decide : collatz^[3] 3760 = 470))]; norm_num⟩
private theorem drop_74 : ∃ t : ℕ, collatz^[t] 891 < 891 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 891 = 4516) (by decide : collatz^[5] 4516 = 847))]; norm_num⟩
private theorem drop_75 : ∃ t : ℕ, collatz^[t] 903 < 903 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 903 = 4576) (by decide : collatz^[3] 4576 = 572))]; norm_num⟩
private theorem drop_76 : ∃ t : ℕ, collatz^[t] 915 < 915 := ⟨6, by rw [(by decide : collatz^[6] 915 = 515)]; norm_num⟩
private theorem drop_77 : ∃ t : ℕ, collatz^[t] 927 < 927 := ⟨60, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 927 = 4697) (by decide : collatz^[8] 4697 = 3964)) (by decide : collatz^[8] 3964 = 3347)) (by decide : collatz^[8] 3347 = 2825)) (by decide : collatz^[8] 2825 = 14308)) (by decide : collatz^[8] 14308 = 12076)) (by decide : collatz^[8] 12076 = 10192)) (by decide : collatz^[4] 10192 = 637))]; norm_num⟩
private theorem drop_78 : ∃ t : ℕ, collatz^[t] 939 < 939 := ⟨8, by rw [(by decide : collatz^[8] 939 = 793)]; norm_num⟩
private theorem drop_79 : ∃ t : ℕ, collatz^[t] 951 < 951 := ⟨8, by rw [(by decide : collatz^[8] 951 = 803)]; norm_num⟩
private theorem drop_80 : ∃ t : ℕ, collatz^[t] 963 < 963 := ⟨6, by rw [(by decide : collatz^[6] 963 = 542)]; norm_num⟩
private theorem drop_81 : ∃ t : ℕ, collatz^[t] 975 < 975 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 975 = 4940) (by decide : collatz^[8] 4940 = 695))]; norm_num⟩
private theorem drop_82 : ∃ t : ℕ, collatz^[t] 987 < 987 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 987 = 5002) (by decide : collatz^[5] 5002 = 938))]; norm_num⟩
private theorem drop_83 : ∃ t : ℕ, collatz^[t] 999 < 999 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 999 = 5062) (by decide : collatz^[8] 5062 = 712))]; norm_num⟩
private theorem drop_84 : ∃ t : ℕ, collatz^[t] 1011 < 1011 := ⟨6, by rw [(by decide : collatz^[6] 1011 = 569)]; norm_num⟩
private theorem drop_85 : ∃ t : ℕ, collatz^[t] 1023 < 1023 := ⟨29, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1023 = 5183) (by decide : collatz^[8] 5183 = 26243)) (by decide : collatz^[8] 26243 = 22144)) (by decide : collatz^[5] 22144 = 692))]; norm_num⟩
private theorem drop_86 : ∃ t : ℕ, collatz^[t] 1035 < 1035 := ⟨8, by rw [(by decide : collatz^[8] 1035 = 874)]; norm_num⟩
private theorem drop_87 : ∃ t : ℕ, collatz^[t] 1047 < 1047 := ⟨8, by rw [(by decide : collatz^[8] 1047 = 884)]; norm_num⟩
private theorem drop_88 : ∃ t : ℕ, collatz^[t] 1059 < 1059 := ⟨6, by rw [(by decide : collatz^[6] 1059 = 596)]; norm_num⟩
private theorem drop_89 : ∃ t : ℕ, collatz^[t] 1071 < 1071 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1071 = 5426) (by decide : collatz^[8] 5426 = 4580)) (by decide : collatz^[5] 4580 = 859))]; norm_num⟩
private theorem drop_90 : ∃ t : ℕ, collatz^[t] 1083 < 1083 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1083 = 5488) (by decide : collatz^[3] 5488 = 686))]; norm_num⟩
private theorem drop_91 : ∃ t : ℕ, collatz^[t] 1095 < 1095 := ⟨24, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1095 = 5548) (by decide : collatz^[8] 5548 = 4684)) (by decide : collatz^[8] 4684 = 659))]; norm_num⟩
private theorem drop_92 : ∃ t : ℕ, collatz^[t] 1107 < 1107 := ⟨6, by rw [(by decide : collatz^[6] 1107 = 623)]; norm_num⟩
private theorem drop_93 : ∃ t : ℕ, collatz^[t] 1119 < 1119 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1119 = 5669) (by decide : collatz^[5] 5669 = 1063))]; norm_num⟩
private theorem drop_94 : ∃ t : ℕ, collatz^[t] 1131 < 1131 := ⟨8, by rw [(by decide : collatz^[8] 1131 = 955)]; norm_num⟩
private theorem drop_95 : ∃ t : ℕ, collatz^[t] 1143 < 1143 := ⟨8, by rw [(by decide : collatz^[8] 1143 = 965)]; norm_num⟩
private theorem drop_96 : ∃ t : ℕ, collatz^[t] 1155 < 1155 := ⟨6, by rw [(by decide : collatz^[6] 1155 = 650)]; norm_num⟩
private theorem drop_97 : ∃ t : ℕ, collatz^[t] 1167 < 1167 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1167 = 5912) (by decide : collatz^[3] 5912 = 739))]; norm_num⟩
private theorem drop_98 : ∃ t : ℕ, collatz^[t] 1179 < 1179 := ⟨26, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1179 = 5974) (by decide : collatz^[8] 5974 = 5042)) (by decide : collatz^[8] 5042 = 4256)) (by decide : collatz^[2] 4256 = 1064))]; norm_num⟩
private theorem drop_99 : ∃ t : ℕ, collatz^[t] 1191 < 1191 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1191 = 6034) (by decide : collatz^[8] 6034 = 5093)) (by decide : collatz^[5] 5093 = 955))]; norm_num⟩
private theorem drop_100 : ∃ t : ℕ, collatz^[t] 1203 < 1203 := ⟨6, by rw [(by decide : collatz^[6] 1203 = 677)]; norm_num⟩
private theorem drop_101 : ∃ t : ℕ, collatz^[t] 1215 < 1215 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1215 = 6155) (by decide : collatz^[8] 6155 = 5194)) (by decide : collatz^[5] 5194 = 974))]; norm_num⟩
private theorem drop_102 : ∃ t : ℕ, collatz^[t] 1227 < 1227 := ⟨8, by rw [(by decide : collatz^[8] 1227 = 1036)]; norm_num⟩
private theorem drop_103 : ∃ t : ℕ, collatz^[t] 1239 < 1239 := ⟨8, by rw [(by decide : collatz^[8] 1239 = 1046)]; norm_num⟩
private theorem drop_104 : ∃ t : ℕ, collatz^[t] 1251 < 1251 := ⟨6, by rw [(by decide : collatz^[6] 1251 = 704)]; norm_num⟩
private theorem drop_105 : ∃ t : ℕ, collatz^[t] 1263 < 1263 := ⟨42, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1263 = 6398) (by decide : collatz^[8] 6398 = 32398)) (by decide : collatz^[8] 32398 = 27337)) (by decide : collatz^[8] 27337 = 138400)) (by decide : collatz^[8] 138400 = 3244)) (by decide : collatz^[2] 3244 = 811))]; norm_num⟩
private theorem drop_106 : ∃ t : ℕ, collatz^[t] 1275 < 1275 := ⟨24, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1275 = 6460) (by decide : collatz^[8] 6460 = 5453)) (by decide : collatz^[8] 5453 = 767))]; norm_num⟩
private theorem drop_107 : ∃ t : ℕ, collatz^[t] 1287 < 1287 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1287 = 6520) (by decide : collatz^[3] 6520 = 815))]; norm_num⟩
private theorem drop_108 : ∃ t : ℕ, collatz^[t] 1299 < 1299 := ⟨6, by rw [(by decide : collatz^[6] 1299 = 731)]; norm_num⟩
private theorem drop_109 : ∃ t : ℕ, collatz^[t] 1311 < 1311 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 1311 = 6641) (by decide : collatz^[8] 6641 = 934))]; norm_num⟩
private theorem drop_110 : ∃ t : ℕ, collatz^[t] 1323 < 1323 := ⟨8, by rw [(by decide : collatz^[8] 1323 = 1117)]; norm_num⟩
private theorem drop_111 : ∃ t : ℕ, collatz^[t] 1335 < 1335 := ⟨8, by rw [(by decide : collatz^[8] 1335 = 1127)]; norm_num⟩
private theorem drop_112 : ∃ t : ℕ, collatz^[t] 1347 < 1347 := ⟨6, by rw [(by decide : collatz^[6] 1347 = 758)]; norm_num⟩
private theorem drop_113 : ∃ t : ℕ, collatz^[t] 1359 < 1359 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1359 = 6884) (by decide : collatz^[5] 6884 = 1291))]; norm_num⟩
private theorem drop_114 : ∃ t : ℕ, collatz^[t] 1371 < 1371 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 1371 = 6946) (by decide : collatz^[8] 6946 = 977))]; norm_num⟩
private theorem drop_115 : ∃ t : ℕ, collatz^[t] 1383 < 1383 := ⟨63, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1383 = 7006) (by decide : collatz^[8] 7006 = 35476)) (by decide : collatz^[8] 35476 = 4990)) (by decide : collatz^[8] 4990 = 25270)) (by decide : collatz^[8] 25270 = 21323)) (by decide : collatz^[8] 21323 = 17992)) (by decide : collatz^[8] 17992 = 2531)) (by decide : collatz^[7] 2531 = 712))]; norm_num⟩
private theorem drop_116 : ∃ t : ℕ, collatz^[t] 1395 < 1395 := ⟨6, by rw [(by decide : collatz^[6] 1395 = 785)]; norm_num⟩
private theorem drop_117 : ∃ t : ℕ, collatz^[t] 1407 < 1407 := ⟨132, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1407 = 7127) (by decide : collatz^[8] 7127 = 6014)) (by decide : collatz^[8] 6014 = 30454)) (by decide : collatz^[8] 30454 = 25697)) (by decide : collatz^[8] 25697 = 21683)) (by decide : collatz^[8] 21683 = 18296)) (by decide : collatz^[8] 18296 = 15442)) (by decide : collatz^[8] 15442 = 13031)) (by decide : collatz^[8] 13031 = 65974)) (by decide : collatz^[8] 65974 = 55667)) (by decide : collatz^[8] 55667 = 46970)) (by decide : collatz^[8] 46970 = 39634)) (by decide : collatz^[8] 39634 = 33443)) (by decide : collatz^[8] 33443 = 4703)) (by decide : collatz^[8] 4703 = 23813)) (by decide : collatz^[8] 23813 = 3349)) (by decide : collatz^[4] 3349 = 1256))]; norm_num⟩
private theorem drop_118 : ∃ t : ℕ, collatz^[t] 1419 < 1419 := ⟨8, by rw [(by decide : collatz^[8] 1419 = 1198)]; norm_num⟩
private theorem drop_119 : ∃ t : ℕ, collatz^[t] 1431 < 1431 := ⟨8, by rw [(by decide : collatz^[8] 1431 = 1208)]; norm_num⟩
private theorem drop_120 : ∃ t : ℕ, collatz^[t] 1443 < 1443 := ⟨6, by rw [(by decide : collatz^[6] 1443 = 812)]; norm_num⟩
private theorem drop_121 : ∃ t : ℕ, collatz^[t] 1455 < 1455 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1455 = 7370) (by decide : collatz^[5] 7370 = 1382))]; norm_num⟩
private theorem drop_122 : ∃ t : ℕ, collatz^[t] 1467 < 1467 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1467 = 7432) (by decide : collatz^[3] 7432 = 929))]; norm_num⟩
private theorem drop_123 : ∃ t : ℕ, collatz^[t] 1479 < 1479 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1479 = 7492) (by decide : collatz^[5] 7492 = 1405))]; norm_num⟩
private theorem drop_124 : ∃ t : ℕ, collatz^[t] 1491 < 1491 := ⟨6, by rw [(by decide : collatz^[6] 1491 = 839)]; norm_num⟩
private theorem drop_125 : ∃ t : ℕ, collatz^[t] 1503 < 1503 := ⟨34, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1503 = 7613) (by decide : collatz^[8] 7613 = 6425)) (by decide : collatz^[8] 6425 = 5422)) (by decide : collatz^[8] 5422 = 4576)) (by decide : collatz^[2] 4576 = 1144))]; norm_num⟩
private theorem drop_126 : ∃ t : ℕ, collatz^[t] 1515 < 1515 := ⟨8, by rw [(by decide : collatz^[8] 1515 = 1279)]; norm_num⟩
private theorem drop_127 : ∃ t : ℕ, collatz^[t] 1527 < 1527 := ⟨8, by rw [(by decide : collatz^[8] 1527 = 1289)]; norm_num⟩
private theorem drop_128 : ∃ t : ℕ, collatz^[t] 1539 < 1539 := ⟨6, by rw [(by decide : collatz^[6] 1539 = 866)]; norm_num⟩
private theorem drop_129 : ∃ t : ℕ, collatz^[t] 1551 < 1551 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1551 = 7856) (by decide : collatz^[3] 7856 = 982))]; norm_num⟩
private theorem drop_130 : ∃ t : ℕ, collatz^[t] 1563 < 1563 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1563 = 7918) (by decide : collatz^[8] 7918 = 6682)) (by decide : collatz^[5] 6682 = 1253))]; norm_num⟩
private theorem drop_131 : ∃ t : ℕ, collatz^[t] 1575 < 1575 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1575 = 7978) (by decide : collatz^[5] 7978 = 1496))]; norm_num⟩
private theorem drop_132 : ∃ t : ℕ, collatz^[t] 1587 < 1587 := ⟨6, by rw [(by decide : collatz^[6] 1587 = 893)]; norm_num⟩
private theorem drop_133 : ∃ t : ℕ, collatz^[t] 1599 < 1599 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 1599 = 8099) (by decide : collatz^[8] 8099 = 1139))]; norm_num⟩
private theorem drop_134 : ∃ t : ℕ, collatz^[t] 1611 < 1611 := ⟨8, by rw [(by decide : collatz^[8] 1611 = 1360)]; norm_num⟩
private theorem drop_135 : ∃ t : ℕ, collatz^[t] 1623 < 1623 := ⟨8, by rw [(by decide : collatz^[8] 1623 = 1370)]; norm_num⟩
private theorem drop_136 : ∃ t : ℕ, collatz^[t] 1635 < 1635 := ⟨6, by rw [(by decide : collatz^[6] 1635 = 920)]; norm_num⟩
private theorem drop_137 : ∃ t : ℕ, collatz^[t] 1647 < 1647 := ⟨19, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1647 = 8342) (by decide : collatz^[8] 8342 = 7040)) (by decide : collatz^[3] 7040 = 880))]; norm_num⟩
private theorem drop_138 : ∃ t : ℕ, collatz^[t] 1659 < 1659 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1659 = 8404) (by decide : collatz^[5] 8404 = 1576))]; norm_num⟩
private theorem drop_139 : ∃ t : ℕ, collatz^[t] 1671 < 1671 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1671 = 8464) (by decide : collatz^[3] 8464 = 1058))]; norm_num⟩
private theorem drop_140 : ∃ t : ℕ, collatz^[t] 1683 < 1683 := ⟨6, by rw [(by decide : collatz^[6] 1683 = 947)]; norm_num⟩
private theorem drop_141 : ∃ t : ℕ, collatz^[t] 1695 < 1695 := ⟨52, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1695 = 8585) (by decide : collatz^[8] 8585 = 43468)) (by decide : collatz^[8] 43468 = 6113)) (by decide : collatz^[8] 6113 = 5159)) (by decide : collatz^[8] 5159 = 26122)) (by decide : collatz^[8] 26122 = 3674)) (by decide : collatz^[4] 3674 = 1378))]; norm_num⟩
private theorem drop_142 : ∃ t : ℕ, collatz^[t] 1707 < 1707 := ⟨8, by rw [(by decide : collatz^[8] 1707 = 1441)]; norm_num⟩
private theorem drop_143 : ∃ t : ℕ, collatz^[t] 1719 < 1719 := ⟨8, by rw [(by decide : collatz^[8] 1719 = 1451)]; norm_num⟩
private theorem drop_144 : ∃ t : ℕ, collatz^[t] 1731 < 1731 := ⟨6, by rw [(by decide : collatz^[6] 1731 = 974)]; norm_num⟩
private theorem drop_145 : ∃ t : ℕ, collatz^[t] 1743 < 1743 := ⟨57, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1743 = 8828) (by decide : collatz^[8] 8828 = 7451)) (by decide : collatz^[8] 7451 = 37726)) (by decide : collatz^[8] 37726 = 190996)) (by decide : collatz^[8] 190996 = 26860)) (by decide : collatz^[8] 26860 = 22666)) (by decide : collatz^[8] 22666 = 3188)) (by decide : collatz^[1] 3188 = 1594))]; norm_num⟩
private theorem drop_146 : ∃ t : ℕ, collatz^[t] 1755 < 1755 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1755 = 8890) (by decide : collatz^[5] 8890 = 1667))]; norm_num⟩
private theorem drop_147 : ∃ t : ℕ, collatz^[t] 1767 < 1767 := ⟨34, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1767 = 8950) (by decide : collatz^[8] 8950 = 7553)) (by decide : collatz^[8] 7553 = 6374)) (by decide : collatz^[8] 6374 = 5380)) (by decide : collatz^[2] 5380 = 1345))]; norm_num⟩
private theorem drop_148 : ∃ t : ℕ, collatz^[t] 1779 < 1779 := ⟨6, by rw [(by decide : collatz^[6] 1779 = 1001)]; norm_num⟩
private theorem drop_149 : ∃ t : ℕ, collatz^[t] 1791 < 1791 := ⟨29, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1791 = 9071) (by decide : collatz^[8] 9071 = 45926)) (by decide : collatz^[8] 45926 = 38752)) (by decide : collatz^[5] 38752 = 1211))]; norm_num⟩

private theorem drop_block_0_24 (k : ℕ) (hlo : 0 ≤ k) (hhi : k ≤ 24) :
    ∃ t : ℕ, collatz^[t] (12 * k + 3) < 12 * k + 3 := by
  interval_cases k
  · exact drop_0
  · exact drop_1
  · exact drop_2
  · exact drop_3
  · exact drop_4
  · exact drop_5
  · exact drop_6
  · exact drop_7
  · exact drop_8
  · exact drop_9
  · exact drop_10
  · exact drop_11
  · exact drop_12
  · exact drop_13
  · exact drop_14
  · exact drop_15
  · exact drop_16
  · exact drop_17
  · exact drop_18
  · exact drop_19
  · exact drop_20
  · exact drop_21
  · exact drop_22
  · exact drop_23
  · exact drop_24
private theorem drop_block_25_49 (k : ℕ) (hlo : 25 ≤ k) (hhi : k ≤ 49) :
    ∃ t : ℕ, collatz^[t] (12 * k + 3) < 12 * k + 3 := by
  interval_cases k
  · exact drop_25
  · exact drop_26
  · exact drop_27
  · exact drop_28
  · exact drop_29
  · exact drop_30
  · exact drop_31
  · exact drop_32
  · exact drop_33
  · exact drop_34
  · exact drop_35
  · exact drop_36
  · exact drop_37
  · exact drop_38
  · exact drop_39
  · exact drop_40
  · exact drop_41
  · exact drop_42
  · exact drop_43
  · exact drop_44
  · exact drop_45
  · exact drop_46
  · exact drop_47
  · exact drop_48
  · exact drop_49
private theorem drop_block_50_74 (k : ℕ) (hlo : 50 ≤ k) (hhi : k ≤ 74) :
    ∃ t : ℕ, collatz^[t] (12 * k + 3) < 12 * k + 3 := by
  interval_cases k
  · exact drop_50
  · exact drop_51
  · exact drop_52
  · exact drop_53
  · exact drop_54
  · exact drop_55
  · exact drop_56
  · exact drop_57
  · exact drop_58
  · exact drop_59
  · exact drop_60
  · exact drop_61
  · exact drop_62
  · exact drop_63
  · exact drop_64
  · exact drop_65
  · exact drop_66
  · exact drop_67
  · exact drop_68
  · exact drop_69
  · exact drop_70
  · exact drop_71
  · exact drop_72
  · exact drop_73
  · exact drop_74
private theorem drop_block_75_99 (k : ℕ) (hlo : 75 ≤ k) (hhi : k ≤ 99) :
    ∃ t : ℕ, collatz^[t] (12 * k + 3) < 12 * k + 3 := by
  interval_cases k
  · exact drop_75
  · exact drop_76
  · exact drop_77
  · exact drop_78
  · exact drop_79
  · exact drop_80
  · exact drop_81
  · exact drop_82
  · exact drop_83
  · exact drop_84
  · exact drop_85
  · exact drop_86
  · exact drop_87
  · exact drop_88
  · exact drop_89
  · exact drop_90
  · exact drop_91
  · exact drop_92
  · exact drop_93
  · exact drop_94
  · exact drop_95
  · exact drop_96
  · exact drop_97
  · exact drop_98
  · exact drop_99
private theorem drop_block_100_124 (k : ℕ) (hlo : 100 ≤ k) (hhi : k ≤ 124) :
    ∃ t : ℕ, collatz^[t] (12 * k + 3) < 12 * k + 3 := by
  interval_cases k
  · exact drop_100
  · exact drop_101
  · exact drop_102
  · exact drop_103
  · exact drop_104
  · exact drop_105
  · exact drop_106
  · exact drop_107
  · exact drop_108
  · exact drop_109
  · exact drop_110
  · exact drop_111
  · exact drop_112
  · exact drop_113
  · exact drop_114
  · exact drop_115
  · exact drop_116
  · exact drop_117
  · exact drop_118
  · exact drop_119
  · exact drop_120
  · exact drop_121
  · exact drop_122
  · exact drop_123
  · exact drop_124
private theorem drop_block_125_149 (k : ℕ) (hlo : 125 ≤ k) (hhi : k ≤ 149) :
    ∃ t : ℕ, collatz^[t] (12 * k + 3) < 12 * k + 3 := by
  interval_cases k
  · exact drop_125
  · exact drop_126
  · exact drop_127
  · exact drop_128
  · exact drop_129
  · exact drop_130
  · exact drop_131
  · exact drop_132
  · exact drop_133
  · exact drop_134
  · exact drop_135
  · exact drop_136
  · exact drop_137
  · exact drop_138
  · exact drop_139
  · exact drop_140
  · exact drop_141
  · exact drop_142
  · exact drop_143
  · exact drop_144
  · exact drop_145
  · exact drop_146
  · exact drop_147
  · exact drop_148
  · exact drop_149

private theorem drop_of_le (k : ℕ) (hk : k ≤ 149) :
    ∃ t : ℕ, collatz^[t] (12 * k + 3) < 12 * k + 3 := by
  rcases Nat.lt_or_ge k 25 with h25 | h25
  · exact drop_block_0_24 k (Nat.zero_le k) (Nat.lt_succ_iff.mp h25)
  rcases Nat.lt_or_ge k 50 with h50 | h50
  · exact drop_block_25_49 k h25 (Nat.lt_succ_iff.mp h50)
  rcases Nat.lt_or_ge k 75 with h75 | h75
  · exact drop_block_50_74 k h50 (Nat.lt_succ_iff.mp h75)
  rcases Nat.lt_or_ge k 100 with h100 | h100
  · exact drop_block_75_99 k h75 (Nat.lt_succ_iff.mp h100)
  rcases Nat.lt_or_ge k 125 with h125 | h125
  · exact drop_block_100_124 k h100 (Nat.lt_succ_iff.mp h125)
  exact drop_block_125_149 k h125 hk

def H1 : Prop := ∀ n : ℕ, n ≤ 1791 → n % 12 = 3 → ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop := ∀ n : ℕ, 1791 < n → n % 12 = 3 → ∃ t : ℕ, collatz^[t] n < n

theorem H1_holds : H1 := by
  intro n hn hmod
  have hk : n / 12 ≤ 149 := by omega
  have heq : n = 12 * (n / 12) + 3 := by omega
  rw [heq]
  exact drop_of_le (n / 12) hk

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R2.H1 := by
  intro h1 h2 n hmod
  rcases Nat.lt_or_ge 1791 n with h | h
  · exact h2 n h hmod
  · exact h1 n h hmod

end OMA.R_oeis_a002450_R1_H2_R2_H1_R1
