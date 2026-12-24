import OMAReductions.R_oeis_a002450_R1_H2_R2
import Mathlib

/-!
  Threshold split for H2 of oeis-a002450.R1.H2.R2 at n = 1795.
  For every n ≤ 1795 with n % 12 = 7 (150 cases), we exhibit an explicit
  stopping time t with collatz^[t] n < n.
  The leftover is every n > 1795.
-/

namespace OMA.R_oeis_a002450_R1_H2_R2_H2_R1

open OMA.S_oeis_a002450

private lemma iter_trans {a b c m n : ℕ} (h1 : collatz^[m] a = b) (h2 : collatz^[n] b = c) :
    collatz^[n + m] a = c := by
  rw [Function.iterate_add_apply, h1, h2]

private theorem drop_0 : ∃ t : ℕ, collatz^[t] 7 < 7 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 7 = 40) (by decide : collatz^[3] 40 = 5))]; norm_num⟩
private theorem drop_1 : ∃ t : ℕ, collatz^[t] 19 < 19 := ⟨6, by rw [(by decide : collatz^[6] 19 = 11)]; norm_num⟩
private theorem drop_2 : ∃ t : ℕ, collatz^[t] 31 < 31 := ⟨91, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 31 = 161) (by decide : collatz^[8] 161 = 137)) (by decide : collatz^[8] 137 = 700)) (by decide : collatz^[8] 700 = 593)) (by decide : collatz^[8] 593 = 502)) (by decide : collatz^[8] 502 = 425)) (by decide : collatz^[8] 425 = 2158)) (by decide : collatz^[8] 2158 = 1822)) (by decide : collatz^[8] 1822 = 9232)) (by decide : collatz^[8] 9232 = 1300)) (by decide : collatz^[8] 1300 = 184)) (by decide : collatz^[3] 184 = 23))]; norm_num⟩
private theorem drop_3 : ∃ t : ℕ, collatz^[t] 43 < 43 := ⟨8, by rw [(by decide : collatz^[8] 43 = 37)]; norm_num⟩
private theorem drop_4 : ∃ t : ℕ, collatz^[t] 55 < 55 := ⟨8, by rw [(by decide : collatz^[8] 55 = 47)]; norm_num⟩
private theorem drop_5 : ∃ t : ℕ, collatz^[t] 67 < 67 := ⟨6, by rw [(by decide : collatz^[6] 67 = 38)]; norm_num⟩
private theorem drop_6 : ∃ t : ℕ, collatz^[t] 79 < 79 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 79 = 404) (by decide : collatz^[5] 404 = 76))]; norm_num⟩
private theorem drop_7 : ∃ t : ℕ, collatz^[t] 91 < 91 := ⟨73, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 91 = 466) (by decide : collatz^[8] 466 = 395)) (by decide : collatz^[8] 395 = 334)) (by decide : collatz^[8] 334 = 283)) (by decide : collatz^[8] 283 = 1438)) (by decide : collatz^[8] 1438 = 7288)) (by decide : collatz^[8] 7288 = 6154)) (by decide : collatz^[8] 6154 = 866)) (by decide : collatz^[8] 866 = 122)) (by decide : collatz^[1] 122 = 61))]; norm_num⟩
private theorem drop_8 : ∃ t : ℕ, collatz^[t] 103 < 103 := ⟨68, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 103 = 526) (by decide : collatz^[8] 526 = 445)) (by decide : collatz^[8] 445 = 377)) (by decide : collatz^[8] 377 = 319)) (by decide : collatz^[8] 319 = 1619)) (by decide : collatz^[8] 1619 = 1367)) (by decide : collatz^[8] 1367 = 1154)) (by decide : collatz^[8] 1154 = 976)) (by decide : collatz^[4] 976 = 61))]; norm_num⟩
private theorem drop_9 : ∃ t : ℕ, collatz^[t] 115 < 115 := ⟨6, by rw [(by decide : collatz^[6] 115 = 65)]; norm_num⟩
private theorem drop_10 : ∃ t : ℕ, collatz^[t] 127 < 127 := ⟨24, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 127 = 647) (by decide : collatz^[8] 647 = 3280)) (by decide : collatz^[8] 3280 = 77))]; norm_num⟩
private theorem drop_11 : ∃ t : ℕ, collatz^[t] 139 < 139 := ⟨8, by rw [(by decide : collatz^[8] 139 = 118)]; norm_num⟩
private theorem drop_12 : ∃ t : ℕ, collatz^[t] 151 < 151 := ⟨8, by rw [(by decide : collatz^[8] 151 = 128)]; norm_num⟩
private theorem drop_13 : ∃ t : ℕ, collatz^[t] 163 < 163 := ⟨6, by rw [(by decide : collatz^[6] 163 = 92)]; norm_num⟩
private theorem drop_14 : ∃ t : ℕ, collatz^[t] 175 < 175 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 175 = 890) (by decide : collatz^[5] 890 = 167))]; norm_num⟩
private theorem drop_15 : ∃ t : ℕ, collatz^[t] 187 < 187 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 187 = 952) (by decide : collatz^[3] 952 = 119))]; norm_num⟩
private theorem drop_16 : ∃ t : ℕ, collatz^[t] 199 < 199 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 199 = 1012) (by decide : collatz^[5] 1012 = 190))]; norm_num⟩
private theorem drop_17 : ∃ t : ℕ, collatz^[t] 211 < 211 := ⟨6, by rw [(by decide : collatz^[6] 211 = 119)]; norm_num⟩
private theorem drop_18 : ∃ t : ℕ, collatz^[t] 223 < 223 := ⟨50, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 223 = 1133) (by decide : collatz^[8] 1133 = 958)) (by decide : collatz^[8] 958 = 4858)) (by decide : collatz^[8] 4858 = 4102)) (by decide : collatz^[8] 4102 = 577)) (by decide : collatz^[8] 577 = 488)) (by decide : collatz^[2] 488 = 122))]; norm_num⟩
private theorem drop_19 : ∃ t : ℕ, collatz^[t] 235 < 235 := ⟨8, by rw [(by decide : collatz^[8] 235 = 199)]; norm_num⟩
private theorem drop_20 : ∃ t : ℕ, collatz^[t] 247 < 247 := ⟨8, by rw [(by decide : collatz^[8] 247 = 209)]; norm_num⟩
private theorem drop_21 : ∃ t : ℕ, collatz^[t] 259 < 259 := ⟨6, by rw [(by decide : collatz^[6] 259 = 146)]; norm_num⟩
private theorem drop_22 : ∃ t : ℕ, collatz^[t] 271 < 271 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 271 = 1376) (by decide : collatz^[3] 1376 = 172))]; norm_num⟩
private theorem drop_23 : ∃ t : ℕ, collatz^[t] 283 < 283 := ⟨39, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 283 = 1438) (by decide : collatz^[8] 1438 = 7288)) (by decide : collatz^[8] 7288 = 6154)) (by decide : collatz^[8] 6154 = 866)) (by decide : collatz^[7] 866 = 244))]; norm_num⟩
private theorem drop_24 : ∃ t : ℕ, collatz^[t] 295 < 295 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 295 = 1498) (by decide : collatz^[5] 1498 = 281))]; norm_num⟩
private theorem drop_25 : ∃ t : ℕ, collatz^[t] 307 < 307 := ⟨6, by rw [(by decide : collatz^[6] 307 = 173)]; norm_num⟩
private theorem drop_26 : ∃ t : ℕ, collatz^[t] 319 < 319 := ⟨34, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 319 = 1619) (by decide : collatz^[8] 1619 = 1367)) (by decide : collatz^[8] 1367 = 1154)) (by decide : collatz^[8] 1154 = 976)) (by decide : collatz^[2] 976 = 244))]; norm_num⟩
private theorem drop_27 : ∃ t : ℕ, collatz^[t] 331 < 331 := ⟨8, by rw [(by decide : collatz^[8] 331 = 280)]; norm_num⟩
private theorem drop_28 : ∃ t : ℕ, collatz^[t] 343 < 343 := ⟨8, by rw [(by decide : collatz^[8] 343 = 290)]; norm_num⟩
private theorem drop_29 : ∃ t : ℕ, collatz^[t] 355 < 355 := ⟨6, by rw [(by decide : collatz^[6] 355 = 200)]; norm_num⟩
private theorem drop_30 : ∃ t : ℕ, collatz^[t] 367 < 367 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 367 = 1862) (by decide : collatz^[8] 1862 = 262))]; norm_num⟩
private theorem drop_31 : ∃ t : ℕ, collatz^[t] 379 < 379 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 379 = 1924) (by decide : collatz^[5] 1924 = 361))]; norm_num⟩
private theorem drop_32 : ∃ t : ℕ, collatz^[t] 391 < 391 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 391 = 1984) (by decide : collatz^[3] 1984 = 248))]; norm_num⟩
private theorem drop_33 : ∃ t : ℕ, collatz^[t] 403 < 403 := ⟨6, by rw [(by decide : collatz^[6] 403 = 227)]; norm_num⟩
private theorem drop_34 : ∃ t : ℕ, collatz^[t] 415 < 415 := ⟨24, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 415 = 2105) (by decide : collatz^[8] 2105 = 1777)) (by decide : collatz^[8] 1777 = 250))]; norm_num⟩
private theorem drop_35 : ∃ t : ℕ, collatz^[t] 427 < 427 := ⟨8, by rw [(by decide : collatz^[8] 427 = 361)]; norm_num⟩
private theorem drop_36 : ∃ t : ℕ, collatz^[t] 439 < 439 := ⟨8, by rw [(by decide : collatz^[8] 439 = 371)]; norm_num⟩
private theorem drop_37 : ∃ t : ℕ, collatz^[t] 451 < 451 := ⟨6, by rw [(by decide : collatz^[6] 451 = 254)]; norm_num⟩
private theorem drop_38 : ∃ t : ℕ, collatz^[t] 463 < 463 := ⟨19, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 463 = 2348) (by decide : collatz^[8] 2348 = 1984)) (by decide : collatz^[3] 1984 = 248))]; norm_num⟩
private theorem drop_39 : ∃ t : ℕ, collatz^[t] 475 < 475 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 475 = 2410) (by decide : collatz^[5] 2410 = 452))]; norm_num⟩
private theorem drop_40 : ∃ t : ℕ, collatz^[t] 487 < 487 := ⟨32, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 487 = 2470) (by decide : collatz^[8] 2470 = 2086)) (by decide : collatz^[8] 2086 = 1762)) (by decide : collatz^[8] 1762 = 248))]; norm_num⟩
private theorem drop_41 : ∃ t : ℕ, collatz^[t] 499 < 499 := ⟨6, by rw [(by decide : collatz^[6] 499 = 281)]; norm_num⟩
private theorem drop_42 : ∃ t : ℕ, collatz^[t] 511 < 511 := ⟨29, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 511 = 2591) (by decide : collatz^[8] 2591 = 13121)) (by decide : collatz^[8] 13121 = 11072)) (by decide : collatz^[5] 11072 = 346))]; norm_num⟩
private theorem drop_43 : ∃ t : ℕ, collatz^[t] 523 < 523 := ⟨8, by rw [(by decide : collatz^[8] 523 = 442)]; norm_num⟩
private theorem drop_44 : ∃ t : ℕ, collatz^[t] 535 < 535 := ⟨8, by rw [(by decide : collatz^[8] 535 = 452)]; norm_num⟩
private theorem drop_45 : ∃ t : ℕ, collatz^[t] 547 < 547 := ⟨6, by rw [(by decide : collatz^[6] 547 = 308)]; norm_num⟩
private theorem drop_46 : ∃ t : ℕ, collatz^[t] 559 < 559 := ⟨26, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 559 = 2834) (by decide : collatz^[8] 2834 = 2393)) (by decide : collatz^[8] 2393 = 2020)) (by decide : collatz^[2] 2020 = 505))]; norm_num⟩
private theorem drop_47 : ∃ t : ℕ, collatz^[t] 571 < 571 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 571 = 2896) (by decide : collatz^[3] 2896 = 362))]; norm_num⟩
private theorem drop_48 : ∃ t : ℕ, collatz^[t] 583 < 583 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 583 = 2956) (by decide : collatz^[8] 2956 = 416))]; norm_num⟩
private theorem drop_49 : ∃ t : ℕ, collatz^[t] 595 < 595 := ⟨6, by rw [(by decide : collatz^[6] 595 = 335)]; norm_num⟩
private theorem drop_50 : ∃ t : ℕ, collatz^[t] 607 < 607 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 607 = 3077) (by decide : collatz^[5] 3077 = 577))]; norm_num⟩
private theorem drop_51 : ∃ t : ℕ, collatz^[t] 619 < 619 := ⟨8, by rw [(by decide : collatz^[8] 619 = 523)]; norm_num⟩
private theorem drop_52 : ∃ t : ℕ, collatz^[t] 631 < 631 := ⟨8, by rw [(by decide : collatz^[8] 631 = 533)]; norm_num⟩
private theorem drop_53 : ∃ t : ℕ, collatz^[t] 643 < 643 := ⟨6, by rw [(by decide : collatz^[6] 643 = 362)]; norm_num⟩
private theorem drop_54 : ∃ t : ℕ, collatz^[t] 655 < 655 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 655 = 3320) (by decide : collatz^[3] 3320 = 415))]; norm_num⟩
private theorem drop_55 : ∃ t : ℕ, collatz^[t] 667 < 667 := ⟨39, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 667 = 3382) (by decide : collatz^[8] 3382 = 2855)) (by decide : collatz^[8] 2855 = 14458)) (by decide : collatz^[8] 14458 = 12202)) (by decide : collatz^[7] 12202 = 572))]; norm_num⟩
private theorem drop_56 : ∃ t : ℕ, collatz^[t] 679 < 679 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 679 = 3442) (by decide : collatz^[8] 3442 = 2906)) (by decide : collatz^[5] 2906 = 545))]; norm_num⟩
private theorem drop_57 : ∃ t : ℕ, collatz^[t] 691 < 691 := ⟨6, by rw [(by decide : collatz^[6] 691 = 389)]; norm_num⟩
private theorem drop_58 : ∃ t : ℕ, collatz^[t] 703 < 703 := ⟨132, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 703 = 3563) (by decide : collatz^[8] 3563 = 3007)) (by decide : collatz^[8] 3007 = 15227)) (by decide : collatz^[8] 15227 = 77092)) (by decide : collatz^[8] 77092 = 65050)) (by decide : collatz^[8] 65050 = 9148)) (by decide : collatz^[8] 9148 = 7721)) (by decide : collatz^[8] 7721 = 39094)) (by decide : collatz^[8] 39094 = 32987)) (by decide : collatz^[8] 32987 = 167002)) (by decide : collatz^[8] 167002 = 23485)) (by decide : collatz^[8] 23485 = 19817)) (by decide : collatz^[8] 19817 = 100330)) (by decide : collatz^[8] 100330 = 14110)) (by decide : collatz^[8] 14110 = 71440)) (by decide : collatz^[8] 71440 = 10048)) (by decide : collatz^[4] 10048 = 628))]; norm_num⟩
private theorem drop_59 : ∃ t : ℕ, collatz^[t] 715 < 715 := ⟨8, by rw [(by decide : collatz^[8] 715 = 604)]; norm_num⟩
private theorem drop_60 : ∃ t : ℕ, collatz^[t] 727 < 727 := ⟨8, by rw [(by decide : collatz^[8] 727 = 614)]; norm_num⟩
private theorem drop_61 : ∃ t : ℕ, collatz^[t] 739 < 739 := ⟨6, by rw [(by decide : collatz^[6] 739 = 416)]; norm_num⟩
private theorem drop_62 : ∃ t : ℕ, collatz^[t] 751 < 751 := ⟨34, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 751 = 3806) (by decide : collatz^[8] 3806 = 19276)) (by decide : collatz^[8] 19276 = 2711)) (by decide : collatz^[8] 2711 = 2288)) (by decide : collatz^[2] 2288 = 572))]; norm_num⟩
private theorem drop_63 : ∃ t : ℕ, collatz^[t] 763 < 763 := ⟨32, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 763 = 3868) (by decide : collatz^[8] 3868 = 3266)) (by decide : collatz^[8] 3266 = 2758)) (by decide : collatz^[8] 2758 = 388))]; norm_num⟩
private theorem drop_64 : ∃ t : ℕ, collatz^[t] 775 < 775 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 775 = 3928) (by decide : collatz^[3] 3928 = 491))]; norm_num⟩
private theorem drop_65 : ∃ t : ℕ, collatz^[t] 787 < 787 := ⟨6, by rw [(by decide : collatz^[6] 787 = 443)]; norm_num⟩
private theorem drop_66 : ∃ t : ℕ, collatz^[t] 799 < 799 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 799 = 4049) (by decide : collatz^[8] 4049 = 3418)) (by decide : collatz^[5] 3418 = 641))]; norm_num⟩
private theorem drop_67 : ∃ t : ℕ, collatz^[t] 811 < 811 := ⟨8, by rw [(by decide : collatz^[8] 811 = 685)]; norm_num⟩
private theorem drop_68 : ∃ t : ℕ, collatz^[t] 823 < 823 := ⟨8, by rw [(by decide : collatz^[8] 823 = 695)]; norm_num⟩
private theorem drop_69 : ∃ t : ℕ, collatz^[t] 835 < 835 := ⟨6, by rw [(by decide : collatz^[6] 835 = 470)]; norm_num⟩
private theorem drop_70 : ∃ t : ℕ, collatz^[t] 847 < 847 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 847 = 4292) (by decide : collatz^[5] 4292 = 805))]; norm_num⟩
private theorem drop_71 : ∃ t : ℕ, collatz^[t] 859 < 859 := ⟨26, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 859 = 4354) (by decide : collatz^[8] 4354 = 3676)) (by decide : collatz^[8] 3676 = 3104)) (by decide : collatz^[2] 3104 = 776))]; norm_num⟩
private theorem drop_72 : ∃ t : ℕ, collatz^[t] 871 < 871 := ⟨57, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 871 = 4414) (by decide : collatz^[8] 4414 = 22354)) (by decide : collatz^[8] 22354 = 18863)) (by decide : collatz^[8] 18863 = 95498)) (by decide : collatz^[8] 95498 = 13430)) (by decide : collatz^[8] 13430 = 11333)) (by decide : collatz^[8] 11333 = 1594)) (by decide : collatz^[1] 1594 = 797))]; norm_num⟩
private theorem drop_73 : ∃ t : ℕ, collatz^[t] 883 < 883 := ⟨6, by rw [(by decide : collatz^[6] 883 = 497)]; norm_num⟩
private theorem drop_74 : ∃ t : ℕ, collatz^[t] 895 < 895 := ⟨39, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 895 = 4535) (by decide : collatz^[8] 4535 = 3827)) (by decide : collatz^[8] 3827 = 3230)) (by decide : collatz^[8] 3230 = 16360)) (by decide : collatz^[7] 16360 = 767))]; norm_num⟩
private theorem drop_75 : ∃ t : ℕ, collatz^[t] 907 < 907 := ⟨8, by rw [(by decide : collatz^[8] 907 = 766)]; norm_num⟩
private theorem drop_76 : ∃ t : ℕ, collatz^[t] 919 < 919 := ⟨8, by rw [(by decide : collatz^[8] 919 = 776)]; norm_num⟩
private theorem drop_77 : ∃ t : ℕ, collatz^[t] 931 < 931 := ⟨6, by rw [(by decide : collatz^[6] 931 = 524)]; norm_num⟩
private theorem drop_78 : ∃ t : ℕ, collatz^[t] 943 < 943 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 943 = 4778) (by decide : collatz^[5] 4778 = 896))]; norm_num⟩
private theorem drop_79 : ∃ t : ℕ, collatz^[t] 955 < 955 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 955 = 4840) (by decide : collatz^[3] 4840 = 605))]; norm_num⟩
private theorem drop_80 : ∃ t : ℕ, collatz^[t] 967 < 967 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 967 = 4900) (by decide : collatz^[5] 4900 = 919))]; norm_num⟩
private theorem drop_81 : ∃ t : ℕ, collatz^[t] 979 < 979 := ⟨6, by rw [(by decide : collatz^[6] 979 = 551)]; norm_num⟩
private theorem drop_82 : ∃ t : ℕ, collatz^[t] 991 < 991 := ⟨42, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 991 = 5021) (by decide : collatz^[8] 5021 = 4238)) (by decide : collatz^[8] 4238 = 3577)) (by decide : collatz^[8] 3577 = 3019)) (by decide : collatz^[8] 3019 = 2548)) (by decide : collatz^[2] 2548 = 637))]; norm_num⟩
private theorem drop_83 : ∃ t : ℕ, collatz^[t] 1003 < 1003 := ⟨8, by rw [(by decide : collatz^[8] 1003 = 847)]; norm_num⟩
private theorem drop_84 : ∃ t : ℕ, collatz^[t] 1015 < 1015 := ⟨8, by rw [(by decide : collatz^[8] 1015 = 857)]; norm_num⟩
private theorem drop_85 : ∃ t : ℕ, collatz^[t] 1027 < 1027 := ⟨6, by rw [(by decide : collatz^[6] 1027 = 578)]; norm_num⟩
private theorem drop_86 : ∃ t : ℕ, collatz^[t] 1039 < 1039 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1039 = 5264) (by decide : collatz^[3] 5264 = 658))]; norm_num⟩
private theorem drop_87 : ∃ t : ℕ, collatz^[t] 1051 < 1051 := ⟨39, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1051 = 5326) (by decide : collatz^[8] 5326 = 4495)) (by decide : collatz^[8] 4495 = 22760)) (by decide : collatz^[8] 22760 = 3202)) (by decide : collatz^[7] 3202 = 901))]; norm_num⟩
private theorem drop_88 : ∃ t : ℕ, collatz^[t] 1063 < 1063 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1063 = 5386) (by decide : collatz^[5] 5386 = 1010))]; norm_num⟩
private theorem drop_89 : ∃ t : ℕ, collatz^[t] 1075 < 1075 := ⟨6, by rw [(by decide : collatz^[6] 1075 = 605)]; norm_num⟩
private theorem drop_90 : ∃ t : ℕ, collatz^[t] 1087 < 1087 := ⟨19, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1087 = 5507) (by decide : collatz^[8] 5507 = 4648)) (by decide : collatz^[3] 4648 = 581))]; norm_num⟩
private theorem drop_91 : ∃ t : ℕ, collatz^[t] 1099 < 1099 := ⟨8, by rw [(by decide : collatz^[8] 1099 = 928)]; norm_num⟩
private theorem drop_92 : ∃ t : ℕ, collatz^[t] 1111 < 1111 := ⟨8, by rw [(by decide : collatz^[8] 1111 = 938)]; norm_num⟩
private theorem drop_93 : ∃ t : ℕ, collatz^[t] 1123 < 1123 := ⟨6, by rw [(by decide : collatz^[6] 1123 = 632)]; norm_num⟩
private theorem drop_94 : ∃ t : ℕ, collatz^[t] 1135 < 1135 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1135 = 5750) (by decide : collatz^[8] 5750 = 4853)) (by decide : collatz^[5] 4853 = 910))]; norm_num⟩
private theorem drop_95 : ∃ t : ℕ, collatz^[t] 1147 < 1147 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1147 = 5812) (by decide : collatz^[5] 5812 = 1090))]; norm_num⟩
private theorem drop_96 : ∃ t : ℕ, collatz^[t] 1159 < 1159 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1159 = 5872) (by decide : collatz^[3] 5872 = 734))]; norm_num⟩
private theorem drop_97 : ∃ t : ℕ, collatz^[t] 1171 < 1171 := ⟨6, by rw [(by decide : collatz^[6] 1171 = 659)]; norm_num⟩
private theorem drop_98 : ∃ t : ℕ, collatz^[t] 1183 < 1183 := ⟨26, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1183 = 5993) (by decide : collatz^[8] 5993 = 30346)) (by decide : collatz^[8] 30346 = 4268)) (by decide : collatz^[2] 4268 = 1067))]; norm_num⟩
private theorem drop_99 : ∃ t : ℕ, collatz^[t] 1195 < 1195 := ⟨8, by rw [(by decide : collatz^[8] 1195 = 1009)]; norm_num⟩
private theorem drop_100 : ∃ t : ℕ, collatz^[t] 1207 < 1207 := ⟨8, by rw [(by decide : collatz^[8] 1207 = 1019)]; norm_num⟩
private theorem drop_101 : ∃ t : ℕ, collatz^[t] 1219 < 1219 := ⟨6, by rw [(by decide : collatz^[6] 1219 = 686)]; norm_num⟩
private theorem drop_102 : ∃ t : ℕ, collatz^[t] 1231 < 1231 := ⟨19, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1231 = 6236) (by decide : collatz^[8] 6236 = 5264)) (by decide : collatz^[3] 5264 = 658))]; norm_num⟩
private theorem drop_103 : ∃ t : ℕ, collatz^[t] 1243 < 1243 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1243 = 6298) (by decide : collatz^[5] 6298 = 1181))]; norm_num⟩
private theorem drop_104 : ∃ t : ℕ, collatz^[t] 1255 < 1255 := ⟨32, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1255 = 6358) (by decide : collatz^[8] 6358 = 5366)) (by decide : collatz^[8] 5366 = 4529)) (by decide : collatz^[8] 4529 = 637))]; norm_num⟩
private theorem drop_105 : ∃ t : ℕ, collatz^[t] 1267 < 1267 := ⟨6, by rw [(by decide : collatz^[6] 1267 = 713)]; norm_num⟩
private theorem drop_106 : ∃ t : ℕ, collatz^[t] 1279 < 1279 := ⟨37, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1279 = 6479) (by decide : collatz^[8] 6479 = 32804)) (by decide : collatz^[8] 32804 = 27682)) (by decide : collatz^[8] 27682 = 3893)) (by decide : collatz^[5] 3893 = 730))]; norm_num⟩
private theorem drop_107 : ∃ t : ℕ, collatz^[t] 1291 < 1291 := ⟨8, by rw [(by decide : collatz^[8] 1291 = 1090)]; norm_num⟩
private theorem drop_108 : ∃ t : ℕ, collatz^[t] 1303 < 1303 := ⟨8, by rw [(by decide : collatz^[8] 1303 = 1100)]; norm_num⟩
private theorem drop_109 : ∃ t : ℕ, collatz^[t] 1315 < 1315 := ⟨6, by rw [(by decide : collatz^[6] 1315 = 740)]; norm_num⟩
private theorem drop_110 : ∃ t : ℕ, collatz^[t] 1327 < 1327 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1327 = 6722) (by decide : collatz^[8] 6722 = 5674)) (by decide : collatz^[5] 5674 = 1064))]; norm_num⟩
private theorem drop_111 : ∃ t : ℕ, collatz^[t] 1339 < 1339 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1339 = 6784) (by decide : collatz^[3] 6784 = 848))]; norm_num⟩
private theorem drop_112 : ∃ t : ℕ, collatz^[t] 1351 < 1351 := ⟨26, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1351 = 6844) (by decide : collatz^[8] 6844 = 5777)) (by decide : collatz^[8] 5777 = 4876)) (by decide : collatz^[2] 4876 = 1219))]; norm_num⟩
private theorem drop_113 : ∃ t : ℕ, collatz^[t] 1363 < 1363 := ⟨6, by rw [(by decide : collatz^[6] 1363 = 767)]; norm_num⟩
private theorem drop_114 : ∃ t : ℕ, collatz^[t] 1375 < 1375 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1375 = 6965) (by decide : collatz^[5] 6965 = 1306))]; norm_num⟩
private theorem drop_115 : ∃ t : ℕ, collatz^[t] 1387 < 1387 := ⟨8, by rw [(by decide : collatz^[8] 1387 = 1171)]; norm_num⟩
private theorem drop_116 : ∃ t : ℕ, collatz^[t] 1399 < 1399 := ⟨8, by rw [(by decide : collatz^[8] 1399 = 1181)]; norm_num⟩
private theorem drop_117 : ∃ t : ℕ, collatz^[t] 1411 < 1411 := ⟨6, by rw [(by decide : collatz^[6] 1411 = 794)]; norm_num⟩
private theorem drop_118 : ∃ t : ℕ, collatz^[t] 1423 < 1423 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1423 = 7208) (by decide : collatz^[3] 7208 = 901))]; norm_num⟩
private theorem drop_119 : ∃ t : ℕ, collatz^[t] 1435 < 1435 := ⟨19, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1435 = 7270) (by decide : collatz^[8] 7270 = 6136)) (by decide : collatz^[3] 6136 = 767))]; norm_num⟩
private theorem drop_120 : ∃ t : ℕ, collatz^[t] 1447 < 1447 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 1447 = 7330) (by decide : collatz^[8] 7330 = 1031))]; norm_num⟩
private theorem drop_121 : ∃ t : ℕ, collatz^[t] 1459 < 1459 := ⟨6, by rw [(by decide : collatz^[6] 1459 = 821)]; norm_num⟩
private theorem drop_122 : ∃ t : ℕ, collatz^[t] 1471 < 1471 := ⟨50, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1471 = 7451) (by decide : collatz^[8] 7451 = 37726)) (by decide : collatz^[8] 37726 = 190996)) (by decide : collatz^[8] 190996 = 26860)) (by decide : collatz^[8] 26860 = 22666)) (by decide : collatz^[8] 22666 = 3188)) (by decide : collatz^[2] 3188 = 797))]; norm_num⟩
private theorem drop_123 : ∃ t : ℕ, collatz^[t] 1483 < 1483 := ⟨8, by rw [(by decide : collatz^[8] 1483 = 1252)]; norm_num⟩
private theorem drop_124 : ∃ t : ℕ, collatz^[t] 1495 < 1495 := ⟨8, by rw [(by decide : collatz^[8] 1495 = 1262)]; norm_num⟩
private theorem drop_125 : ∃ t : ℕ, collatz^[t] 1507 < 1507 := ⟨6, by rw [(by decide : collatz^[6] 1507 = 848)]; norm_num⟩
private theorem drop_126 : ∃ t : ℕ, collatz^[t] 1519 < 1519 := ⟨26, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1519 = 7694) (by decide : collatz^[8] 7694 = 6493)) (by decide : collatz^[8] 6493 = 5480)) (by decide : collatz^[2] 5480 = 1370))]; norm_num⟩
private theorem drop_127 : ∃ t : ℕ, collatz^[t] 1531 < 1531 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 1531 = 7756) (by decide : collatz^[8] 7756 = 1091))]; norm_num⟩
private theorem drop_128 : ∃ t : ℕ, collatz^[t] 1543 < 1543 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1543 = 7816) (by decide : collatz^[3] 7816 = 977))]; norm_num⟩
private theorem drop_129 : ∃ t : ℕ, collatz^[t] 1555 < 1555 := ⟨6, by rw [(by decide : collatz^[6] 1555 = 875)]; norm_num⟩
private theorem drop_130 : ∃ t : ℕ, collatz^[t] 1567 < 1567 := ⟨21, by rw [(iter_trans (iter_trans (by decide : collatz^[8] 1567 = 7937) (by decide : collatz^[8] 7937 = 6698)) (by decide : collatz^[5] 6698 = 1256))]; norm_num⟩
private theorem drop_131 : ∃ t : ℕ, collatz^[t] 1579 < 1579 := ⟨8, by rw [(by decide : collatz^[8] 1579 = 1333)]; norm_num⟩
private theorem drop_132 : ∃ t : ℕ, collatz^[t] 1591 < 1591 := ⟨8, by rw [(by decide : collatz^[8] 1591 = 1343)]; norm_num⟩
private theorem drop_133 : ∃ t : ℕ, collatz^[t] 1603 < 1603 := ⟨6, by rw [(by decide : collatz^[6] 1603 = 902)]; norm_num⟩
private theorem drop_134 : ∃ t : ℕ, collatz^[t] 1615 < 1615 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1615 = 8180) (by decide : collatz^[5] 8180 = 1534))]; norm_num⟩
private theorem drop_135 : ∃ t : ℕ, collatz^[t] 1627 < 1627 := ⟨26, by rw [(iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1627 = 8242) (by decide : collatz^[8] 8242 = 6956)) (by decide : collatz^[8] 6956 = 5872)) (by decide : collatz^[2] 5872 = 1468))]; norm_num⟩
private theorem drop_136 : ∃ t : ℕ, collatz^[t] 1639 < 1639 := ⟨70, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1639 = 8302) (by decide : collatz^[8] 8302 = 7006)) (by decide : collatz^[8] 7006 = 35476)) (by decide : collatz^[8] 35476 = 4990)) (by decide : collatz^[8] 4990 = 25270)) (by decide : collatz^[8] 25270 = 21323)) (by decide : collatz^[8] 21323 = 17992)) (by decide : collatz^[8] 17992 = 2531)) (by decide : collatz^[6] 2531 = 1424))]; norm_num⟩
private theorem drop_137 : ∃ t : ℕ, collatz^[t] 1651 < 1651 := ⟨6, by rw [(by decide : collatz^[6] 1651 = 929)]; norm_num⟩
private theorem drop_138 : ∃ t : ℕ, collatz^[t] 1663 < 1663 := ⟨39, by rw [(iter_trans (iter_trans (iter_trans (iter_trans (by decide : collatz^[8] 1663 = 8423) (by decide : collatz^[8] 8423 = 42646)) (by decide : collatz^[8] 42646 = 35984)) (by decide : collatz^[8] 35984 = 5062)) (by decide : collatz^[7] 5062 = 1424))]; norm_num⟩
private theorem drop_139 : ∃ t : ℕ, collatz^[t] 1675 < 1675 := ⟨8, by rw [(by decide : collatz^[8] 1675 = 1414)]; norm_num⟩
private theorem drop_140 : ∃ t : ℕ, collatz^[t] 1687 < 1687 := ⟨8, by rw [(by decide : collatz^[8] 1687 = 1424)]; norm_num⟩
private theorem drop_141 : ∃ t : ℕ, collatz^[t] 1699 < 1699 := ⟨6, by rw [(by decide : collatz^[6] 1699 = 956)]; norm_num⟩
private theorem drop_142 : ∃ t : ℕ, collatz^[t] 1711 < 1711 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1711 = 8666) (by decide : collatz^[5] 8666 = 1625))]; norm_num⟩
private theorem drop_143 : ∃ t : ℕ, collatz^[t] 1723 < 1723 := ⟨11, by rw [(iter_trans (by decide : collatz^[8] 1723 = 8728) (by decide : collatz^[3] 8728 = 1091))]; norm_num⟩
private theorem drop_144 : ∃ t : ℕ, collatz^[t] 1735 < 1735 := ⟨13, by rw [(iter_trans (by decide : collatz^[8] 1735 = 8788) (by decide : collatz^[5] 8788 = 1648))]; norm_num⟩
private theorem drop_145 : ∃ t : ℕ, collatz^[t] 1747 < 1747 := ⟨6, by rw [(by decide : collatz^[6] 1747 = 983)]; norm_num⟩
private theorem drop_146 : ∃ t : ℕ, collatz^[t] 1759 < 1759 := ⟨16, by rw [(iter_trans (by decide : collatz^[8] 1759 = 8909) (by decide : collatz^[8] 8909 = 1253))]; norm_num⟩
private theorem drop_147 : ∃ t : ℕ, collatz^[t] 1771 < 1771 := ⟨8, by rw [(by decide : collatz^[8] 1771 = 1495)]; norm_num⟩
private theorem drop_148 : ∃ t : ℕ, collatz^[t] 1783 < 1783 := ⟨8, by rw [(by decide : collatz^[8] 1783 = 1505)]; norm_num⟩
private theorem drop_149 : ∃ t : ℕ, collatz^[t] 1795 < 1795 := ⟨6, by rw [(by decide : collatz^[6] 1795 = 1010)]; norm_num⟩

private theorem drop_block_0_24 (k : ℕ) (hlo : 0 ≤ k) (hhi : k ≤ 24) :
    ∃ t : ℕ, collatz^[t] (12 * k + 7) < 12 * k + 7 := by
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
    ∃ t : ℕ, collatz^[t] (12 * k + 7) < 12 * k + 7 := by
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
    ∃ t : ℕ, collatz^[t] (12 * k + 7) < 12 * k + 7 := by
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
    ∃ t : ℕ, collatz^[t] (12 * k + 7) < 12 * k + 7 := by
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
    ∃ t : ℕ, collatz^[t] (12 * k + 7) < 12 * k + 7 := by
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
    ∃ t : ℕ, collatz^[t] (12 * k + 7) < 12 * k + 7 := by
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
    ∃ t : ℕ, collatz^[t] (12 * k + 7) < 12 * k + 7 := by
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

def H1 : Prop := ∀ n : ℕ, n ≤ 1795 → n % 12 = 7 → ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop := ∀ n : ℕ, 1795 < n → n % 12 = 7 → ∃ t : ℕ, collatz^[t] n < n

theorem H1_holds : H1 := by
  intro n hn hmod
  have hk : n / 12 ≤ 149 := by omega
  have heq : n = 12 * (n / 12) + 7 := by omega
  rw [heq]
  exact drop_of_le (n / 12) hk

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R2.H2 := by
  intro h1 h2 n hmod
  rcases Nat.lt_or_ge 1795 n with h | h
  · exact h2 n h hmod
  · exact h1 n h hmod

end OMA.R_oeis_a002450_R1_H2_R2_H2_R1
