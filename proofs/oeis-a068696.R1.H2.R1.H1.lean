import OMAReductions.R_oeis_a068696_R1_H2_R1
import Mathlib
open OMA.S_oeis_a068696

namespace Cert068696

private theorem pr_263 : Nat.Prime 263 := by norm_num
private theorem pr_271 : Nat.Prime 271 := by norm_num
private theorem pr_281 : Nat.Prime 281 := by norm_num
private theorem pr_293 : Nat.Prime 293 := by norm_num
private theorem pr_307 : Nat.Prime 307 := by norm_num
private theorem pr_311 : Nat.Prime 311 := by norm_num
private theorem pr_331 : Nat.Prime 331 := by norm_num
private theorem pr_347 : Nat.Prime 347 := by norm_num
private theorem pr_353 : Nat.Prime 353 := by norm_num
private theorem pr_367 : Nat.Prime 367 := by norm_num
private theorem pr_373 : Nat.Prime 373 := by norm_num
private theorem pr_383 : Nat.Prime 383 := by norm_num
private theorem pr_397 : Nat.Prime 397 := by norm_num
private theorem pr_401 : Nat.Prime 401 := by norm_num
private theorem pr_419 : Nat.Prime 419 := by norm_num
private theorem pr_421 : Nat.Prime 421 := by norm_num
private theorem pr_431 : Nat.Prime 431 := by norm_num
private theorem pr_443 : Nat.Prime 443 := by norm_num
private theorem pr_457 : Nat.Prime 457 := by norm_num
private theorem pr_461 : Nat.Prime 461 := by norm_num
private theorem pr_479 : Nat.Prime 479 := by norm_num
private theorem pr_487 : Nat.Prime 487 := by norm_num
private theorem pr_491 : Nat.Prime 491 := by norm_num
private theorem pr_503 : Nat.Prime 503 := by norm_num
private theorem pr_521 : Nat.Prime 521 := by norm_num
private theorem pr_541 : Nat.Prime 541 := by norm_num
private theorem pr_557 : Nat.Prime 557 := by norm_num
private theorem pr_563 : Nat.Prime 563 := by norm_num
private theorem pr_571 : Nat.Prime 571 := by norm_num
private theorem pr_587 : Nat.Prime 587 := by norm_num
private theorem pr_593 : Nat.Prime 593 := by norm_num
private theorem pr_601 : Nat.Prime 601 := by norm_num
private theorem pr_613 : Nat.Prime 613 := by norm_num
private theorem pr_631 : Nat.Prime 631 := by norm_num
private theorem pr_641 : Nat.Prime 641 := by norm_num
private theorem pr_653 : Nat.Prime 653 := by norm_num
private theorem pr_661 : Nat.Prime 661 := by norm_num
private theorem pr_673 : Nat.Prime 673 := by norm_num
private theorem pr_683 : Nat.Prime 683 := by norm_num
private theorem pr_691 : Nat.Prime 691 := by norm_num
private theorem pr_701 : Nat.Prime 701 := by norm_num
private theorem pr_719 : Nat.Prime 719 := by norm_num
private theorem pr_727 : Nat.Prime 727 := by norm_num
private theorem pr_733 : Nat.Prime 733 := by norm_num
private theorem pr_743 : Nat.Prime 743 := by norm_num
private theorem pr_751 : Nat.Prime 751 := by norm_num
private theorem pr_761 : Nat.Prime 761 := by norm_num
private theorem pr_773 : Nat.Prime 773 := by norm_num
private theorem pr_787 : Nat.Prime 787 := by norm_num
private theorem pr_797 : Nat.Prime 797 := by norm_num
private theorem pr_809 : Nat.Prime 809 := by norm_num
private theorem pr_811 : Nat.Prime 811 := by norm_num
private theorem pr_821 : Nat.Prime 821 := by norm_num
private theorem pr_839 : Nat.Prime 839 := by norm_num
private theorem pr_853 : Nat.Prime 853 := by norm_num
private theorem pr_863 : Nat.Prime 863 := by norm_num
private theorem pr_877 : Nat.Prime 877 := by norm_num
private theorem pr_881 : Nat.Prime 881 := by norm_num
private theorem pr_907 : Nat.Prime 907 := by norm_num
private theorem pr_911 : Nat.Prime 911 := by norm_num
private theorem pr_929 : Nat.Prime 929 := by norm_num
private theorem pr_937 : Nat.Prime 937 := by norm_num
private theorem pr_941 : Nat.Prime 941 := by norm_num
private theorem pr_953 : Nat.Prime 953 := by norm_num
private theorem pr_967 : Nat.Prime 967 := by norm_num
private theorem pr_971 : Nat.Prime 971 := by norm_num
private theorem pr_983 : Nat.Prime 983 := by norm_num
private theorem pr_991 : Nat.Prime 991 := by norm_num
private theorem pr_1009 : Nat.Prime 1009 := by norm_num
private theorem pr_1013 : Nat.Prime 1013 := by norm_num
private theorem pr_1021 : Nat.Prime 1021 := by norm_num
private theorem pr_1031 : Nat.Prime 1031 := by norm_num
private theorem pr_1049 : Nat.Prime 1049 := by norm_num
private theorem pr_1051 : Nat.Prime 1051 := by norm_num
private theorem pr_1061 : Nat.Prime 1061 := by norm_num
private theorem pr_1087 : Nat.Prime 1087 := by norm_num
private theorem pr_1091 : Nat.Prime 1091 := by norm_num
private theorem pr_1103 : Nat.Prime 1103 := by norm_num
private theorem pr_1117 : Nat.Prime 1117 := by norm_num
private theorem pr_1123 : Nat.Prime 1123 := by norm_num
private theorem pr_1151 : Nat.Prime 1151 := by norm_num
private theorem pr_1163 : Nat.Prime 1163 := by norm_num
private theorem pr_1171 : Nat.Prime 1171 := by norm_num
private theorem pr_1181 : Nat.Prime 1181 := by norm_num
private theorem pr_1193 : Nat.Prime 1193 := by norm_num
private theorem pr_1201 : Nat.Prime 1201 := by norm_num
private theorem pr_1213 : Nat.Prime 1213 := by norm_num
private theorem pr_1223 : Nat.Prime 1223 := by norm_num
private theorem pr_1231 : Nat.Prime 1231 := by norm_num
private theorem pr_1249 : Nat.Prime 1249 := by norm_num
private theorem pr_1259 : Nat.Prime 1259 := by norm_num
private theorem pr_1277 : Nat.Prime 1277 := by norm_num
private theorem pr_1283 : Nat.Prime 1283 := by norm_num
private theorem pr_1291 : Nat.Prime 1291 := by norm_num
private theorem pr_1301 : Nat.Prime 1301 := by norm_num
private theorem pr_1319 : Nat.Prime 1319 := by norm_num
private theorem pr_1321 : Nat.Prime 1321 := by norm_num
private theorem pr_1361 : Nat.Prime 1361 := by norm_num
private theorem pr_1373 : Nat.Prime 1373 := by norm_num
private theorem pr_1381 : Nat.Prime 1381 := by norm_num
private theorem pr_1399 : Nat.Prime 1399 := by norm_num
private theorem pr_1409 : Nat.Prime 1409 := by norm_num
private theorem pr_1423 : Nat.Prime 1423 := by norm_num
private theorem pr_1433 : Nat.Prime 1433 := by norm_num
private theorem pr_1447 : Nat.Prime 1447 := by norm_num
private theorem pr_1451 : Nat.Prime 1451 := by norm_num
private theorem pr_1471 : Nat.Prime 1471 := by norm_num
private theorem pr_1481 : Nat.Prime 1481 := by norm_num
private theorem pr_1493 : Nat.Prime 1493 := by norm_num
private theorem pr_1511 : Nat.Prime 1511 := by norm_num
private theorem pr_1523 : Nat.Prime 1523 := by norm_num
private theorem pr_1531 : Nat.Prime 1531 := by norm_num
private theorem pr_1543 : Nat.Prime 1543 := by norm_num
private theorem pr_1553 : Nat.Prime 1553 := by norm_num
private theorem pr_1567 : Nat.Prime 1567 := by norm_num
private theorem pr_1571 : Nat.Prime 1571 := by norm_num
private theorem pr_1583 : Nat.Prime 1583 := by norm_num
private theorem pr_1597 : Nat.Prime 1597 := by norm_num
private theorem pr_1601 : Nat.Prime 1601 := by norm_num
private theorem pr_1613 : Nat.Prime 1613 := by norm_num
private theorem pr_1621 : Nat.Prime 1621 := by norm_num
private theorem pr_1637 : Nat.Prime 1637 := by norm_num
private theorem pr_1657 : Nat.Prime 1657 := by norm_num
private theorem pr_1663 : Nat.Prime 1663 := by norm_num
private theorem pr_1693 : Nat.Prime 1693 := by norm_num
private theorem pr_1709 : Nat.Prime 1709 := by norm_num
private theorem pr_1721 : Nat.Prime 1721 := by norm_num
private theorem pr_1733 : Nat.Prime 1733 := by norm_num
private theorem pr_1741 : Nat.Prime 1741 := by norm_num
private theorem pr_1753 : Nat.Prime 1753 := by norm_num
private theorem pr_1777 : Nat.Prime 1777 := by norm_num
private theorem pr_1783 : Nat.Prime 1783 := by norm_num
private theorem pr_1801 : Nat.Prime 1801 := by norm_num
private theorem pr_1811 : Nat.Prime 1811 := by norm_num
private theorem pr_1823 : Nat.Prime 1823 := by norm_num
private theorem pr_1831 : Nat.Prime 1831 := by norm_num
private theorem pr_1847 : Nat.Prime 1847 := by norm_num
private theorem pr_1861 : Nat.Prime 1861 := by norm_num
private theorem pr_1871 : Nat.Prime 1871 := by norm_num
private theorem pr_1889 : Nat.Prime 1889 := by norm_num
private theorem pr_1901 : Nat.Prime 1901 := by norm_num
private theorem pr_1913 : Nat.Prime 1913 := by norm_num
private theorem pr_1931 : Nat.Prime 1931 := by norm_num
private theorem pr_1949 : Nat.Prime 1949 := by norm_num
private theorem pr_1951 : Nat.Prime 1951 := by norm_num
private theorem pr_1973 : Nat.Prime 1973 := by norm_num
private theorem pr_1987 : Nat.Prime 1987 := by norm_num
private theorem pr_1993 : Nat.Prime 1993 := by norm_num
private theorem pr_2003 : Nat.Prime 2003 := by norm_num
private theorem pr_2011 : Nat.Prime 2011 := by norm_num
private theorem pr_2027 : Nat.Prime 2027 := by norm_num
private theorem pr_2039 : Nat.Prime 2039 := by norm_num
private theorem pr_2053 : Nat.Prime 2053 := by norm_num
private theorem pr_2063 : Nat.Prime 2063 := by norm_num
private theorem pr_2081 : Nat.Prime 2081 := by norm_num
private theorem pr_2099 : Nat.Prime 2099 := by norm_num
private theorem pr_2111 : Nat.Prime 2111 := by norm_num
private theorem pr_2129 : Nat.Prime 2129 := by norm_num
private theorem pr_2131 : Nat.Prime 2131 := by norm_num
private theorem pr_2141 : Nat.Prime 2141 := by norm_num
private theorem pr_2153 : Nat.Prime 2153 := by norm_num
private theorem pr_2161 : Nat.Prime 2161 := by norm_num
private theorem pr_2179 : Nat.Prime 2179 := by norm_num
private theorem pr_2203 : Nat.Prime 2203 := by norm_num
private theorem pr_2213 : Nat.Prime 2213 := by norm_num
private theorem pr_2221 : Nat.Prime 2221 := by norm_num
private theorem pr_2237 : Nat.Prime 2237 := by norm_num
private theorem pr_2243 : Nat.Prime 2243 := by norm_num
private theorem pr_2251 : Nat.Prime 2251 := by norm_num
private theorem pr_2267 : Nat.Prime 2267 := by norm_num
private theorem pr_2273 : Nat.Prime 2273 := by norm_num
private theorem pr_2281 : Nat.Prime 2281 := by norm_num
private theorem pr_2293 : Nat.Prime 2293 := by norm_num
private theorem pr_2309 : Nat.Prime 2309 := by norm_num
private theorem pr_2311 : Nat.Prime 2311 := by norm_num
private theorem pr_2333 : Nat.Prime 2333 := by norm_num
private theorem pr_2341 : Nat.Prime 2341 := by norm_num
private theorem pr_2351 : Nat.Prime 2351 := by norm_num
private theorem pr_2371 : Nat.Prime 2371 := by norm_num
private theorem pr_2381 : Nat.Prime 2381 := by norm_num
private theorem pr_2393 : Nat.Prime 2393 := by norm_num
private theorem pr_2411 : Nat.Prime 2411 := by norm_num
private theorem pr_2423 : Nat.Prime 2423 := by norm_num
private theorem pr_2437 : Nat.Prime 2437 := by norm_num
private theorem pr_2441 : Nat.Prime 2441 := by norm_num
private theorem pr_2459 : Nat.Prime 2459 := by norm_num
private theorem pr_2467 : Nat.Prime 2467 := by norm_num
private theorem pr_2473 : Nat.Prime 2473 := by norm_num
private theorem pr_2503 : Nat.Prime 2503 := by norm_num
private theorem pr_2521 : Nat.Prime 2521 := by norm_num
private theorem pr_2531 : Nat.Prime 2531 := by norm_num
private theorem pr_2543 : Nat.Prime 2543 := by norm_num
private theorem pr_2551 : Nat.Prime 2551 := by norm_num
private theorem pr_2579 : Nat.Prime 2579 := by norm_num
private theorem pr_2591 : Nat.Prime 2591 := by norm_num
private theorem pr_2609 : Nat.Prime 2609 := by norm_num
private theorem pr_2617 : Nat.Prime 2617 := by norm_num
private theorem pr_2621 : Nat.Prime 2621 := by norm_num
private theorem pr_2633 : Nat.Prime 2633 := by norm_num
private theorem pr_2647 : Nat.Prime 2647 := by norm_num
private theorem pr_2657 : Nat.Prime 2657 := by norm_num
private theorem pr_2663 : Nat.Prime 2663 := by norm_num
private theorem pr_2671 : Nat.Prime 2671 := by norm_num
private theorem pr_2683 : Nat.Prime 2683 := by norm_num
private theorem pr_2693 : Nat.Prime 2693 := by norm_num
private theorem pr_2707 : Nat.Prime 2707 := by norm_num
private theorem pr_2711 : Nat.Prime 2711 := by norm_num
private theorem pr_2729 : Nat.Prime 2729 := by norm_num
private theorem pr_2731 : Nat.Prime 2731 := by norm_num
private theorem pr_2741 : Nat.Prime 2741 := by norm_num
private theorem pr_2753 : Nat.Prime 2753 := by norm_num
private theorem pr_2767 : Nat.Prime 2767 := by norm_num
private theorem pr_2777 : Nat.Prime 2777 := by norm_num
private theorem pr_2789 : Nat.Prime 2789 := by norm_num
private theorem pr_2791 : Nat.Prime 2791 := by norm_num
private theorem pr_2801 : Nat.Prime 2801 := by norm_num
private theorem pr_2819 : Nat.Prime 2819 := by norm_num
private theorem pr_2833 : Nat.Prime 2833 := by norm_num
private theorem pr_2843 : Nat.Prime 2843 := by norm_num
private theorem pr_2851 : Nat.Prime 2851 := by norm_num
private theorem pr_2861 : Nat.Prime 2861 := by norm_num
private theorem pr_2879 : Nat.Prime 2879 := by norm_num
private theorem pr_2887 : Nat.Prime 2887 := by norm_num
private theorem pr_2897 : Nat.Prime 2897 := by norm_num
private theorem pr_2903 : Nat.Prime 2903 := by norm_num
private theorem pr_2917 : Nat.Prime 2917 := by norm_num
private theorem pr_2927 : Nat.Prime 2927 := by norm_num
private theorem pr_2939 : Nat.Prime 2939 := by norm_num
private theorem pr_2953 : Nat.Prime 2953 := by norm_num
private theorem pr_2963 : Nat.Prime 2963 := by norm_num
private theorem pr_2971 : Nat.Prime 2971 := by norm_num
private theorem pr_2999 : Nat.Prime 2999 := by norm_num
private theorem pr_3001 : Nat.Prime 3001 := by norm_num
private theorem pr_3011 : Nat.Prime 3011 := by norm_num
private theorem pr_3023 : Nat.Prime 3023 := by norm_num
private theorem pr_3037 : Nat.Prime 3037 := by norm_num
private theorem pr_3041 : Nat.Prime 3041 := by norm_num
private theorem pr_3061 : Nat.Prime 3061 := by norm_num
private theorem pr_3079 : Nat.Prime 3079 := by norm_num
private theorem pr_3083 : Nat.Prime 3083 := by norm_num
private theorem pr_3109 : Nat.Prime 3109 := by norm_num
private theorem pr_3119 : Nat.Prime 3119 := by norm_num
private theorem pr_3121 : Nat.Prime 3121 := by norm_num
private theorem pr_3137 : Nat.Prime 3137 := by norm_num
private theorem pr_3163 : Nat.Prime 3163 := by norm_num
private theorem pr_3181 : Nat.Prime 3181 := by norm_num
private theorem pr_3191 : Nat.Prime 3191 := by norm_num
private theorem pr_3203 : Nat.Prime 3203 := by norm_num
private theorem pr_3217 : Nat.Prime 3217 := by norm_num
private theorem pr_3221 : Nat.Prime 3221 := by norm_num
private theorem pr_3251 : Nat.Prime 3251 := by norm_num
private theorem pr_5113 : Nat.Prime 5113 := by norm_num
private theorem pr_5323 : Nat.Prime 5323 := by norm_num
private theorem pr_6211 : Nat.Prime 6211 := by norm_num
private theorem pr_8419 : Nat.Prime 8419 := by norm_num
private theorem pr_8923 : Nat.Prime 8923 := by norm_num
private theorem pr_10711 : Nat.Prime 10711 := by norm_num
private theorem pr_11311 : Nat.Prime 11311 := by norm_num
private theorem pr_11411 : Nat.Prime 11411 := by norm_num
private theorem pr_12611 : Nat.Prime 12611 := by norm_num
private theorem pr_13313 : Nat.Prime 13313 := by norm_num
private theorem pr_13411 : Nat.Prime 13411 := by norm_num
private theorem pr_13513 : Nat.Prime 13513 := by norm_num
private theorem pr_14143 : Nat.Prime 14143 := by norm_num
private theorem pr_14621 : Nat.Prime 14621 := by norm_num
private theorem pr_15013 : Nat.Prime 15013 := by norm_num
private theorem pr_16411 : Nat.Prime 16411 := by norm_num
private theorem pr_16729 : Nat.Prime 16729 := by norm_num
private theorem pr_16811 : Nat.Prime 16811 := by norm_num
private theorem pr_17117 : Nat.Prime 17117 := by norm_num
private theorem pr_17623 : Nat.Prime 17623 := by norm_num
private theorem pr_17911 : Nat.Prime 17911 := by norm_num
private theorem pr_18517 : Nat.Prime 18517 := by norm_num
private theorem pr_18911 : Nat.Prime 18911 := by norm_num
private theorem pr_19211 : Nat.Prime 19211 := by norm_num
private theorem pr_19661 : Nat.Prime 19661 := by norm_num
private theorem pr_20411 : Nat.Prime 20411 := by norm_num
private theorem pr_20717 : Nat.Prime 20717 := by norm_num
private theorem pr_21011 : Nat.Prime 21011 := by norm_num
private theorem pr_21817 : Nat.Prime 21817 := by norm_num
private theorem pr_21911 : Nat.Prime 21911 := by norm_num
private theorem pr_23227 : Nat.Prime 23227 := by norm_num
private theorem pr_23623 : Nat.Prime 23623 := by norm_num
private theorem pr_24019 : Nat.Prime 24019 := by norm_num
private theorem pr_24821 : Nat.Prime 24821 := by norm_num
private theorem pr_24917 : Nat.Prime 24917 := by norm_num
private theorem pr_25111 : Nat.Prime 25111 := by norm_num
private theorem pr_25621 : Nat.Prime 25621 := by norm_num
private theorem pr_25819 : Nat.Prime 25819 := by norm_num
private theorem pr_28211 : Nat.Prime 28211 := by norm_num
private theorem pr_29411 : Nat.Prime 29411 := by norm_num
private theorem pr_29819 : Nat.Prime 29819 := by norm_num
private theorem pr_30517 : Nat.Prime 30517 := by norm_num
private theorem pr_30911 : Nat.Prime 30911 := by norm_num
private theorem pr_31469 : Nat.Prime 31469 := by norm_num
private theorem pr_31511 : Nat.Prime 31511 := by norm_num
private theorem pr_31721 : Nat.Prime 31721 := by norm_num
private theorem pr_32321 : Nat.Prime 32321 := by norm_num
private theorem pr_32411 : Nat.Prime 32411 := by norm_num

private def P (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (concat n k).Prime
private theorem at_26 : P 26 := ⟨3, by decide, by decide, pr_263⟩
private theorem at_27 : P 27 := ⟨1, by decide, by decide, pr_271⟩
private theorem at_28 : P 28 := ⟨1, by decide, by decide, pr_281⟩
private theorem at_29 : P 29 := ⟨3, by decide, by decide, pr_293⟩
private theorem at_30 : P 30 := ⟨7, by decide, by decide, pr_307⟩
private theorem at_31 : P 31 := ⟨1, by decide, by decide, pr_311⟩
private theorem at_32 : P 32 := ⟨17, by decide, by decide, pr_3217⟩
private theorem at_33 : P 33 := ⟨1, by decide, by decide, pr_331⟩
private theorem at_34 : P 34 := ⟨7, by decide, by decide, pr_347⟩
private theorem at_35 : P 35 := ⟨3, by decide, by decide, pr_353⟩
private theorem at_36 : P 36 := ⟨7, by decide, by decide, pr_367⟩
private theorem at_37 : P 37 := ⟨3, by decide, by decide, pr_373⟩
private theorem at_38 : P 38 := ⟨3, by decide, by decide, pr_383⟩
private theorem at_39 : P 39 := ⟨7, by decide, by decide, pr_397⟩
private theorem at_40 : P 40 := ⟨1, by decide, by decide, pr_401⟩
private theorem at_41 : P 41 := ⟨9, by decide, by decide, pr_419⟩
private theorem at_42 : P 42 := ⟨1, by decide, by decide, pr_421⟩
private theorem at_43 : P 43 := ⟨1, by decide, by decide, pr_431⟩
private theorem at_44 : P 44 := ⟨3, by decide, by decide, pr_443⟩
private theorem at_45 : P 45 := ⟨7, by decide, by decide, pr_457⟩
private theorem at_46 : P 46 := ⟨1, by decide, by decide, pr_461⟩
private theorem at_47 : P 47 := ⟨9, by decide, by decide, pr_479⟩
private theorem at_48 : P 48 := ⟨7, by decide, by decide, pr_487⟩
private theorem at_49 : P 49 := ⟨1, by decide, by decide, pr_491⟩
private theorem at_50 : P 50 := ⟨3, by decide, by decide, pr_503⟩
private theorem at_51 : P 51 := ⟨13, by decide, by decide, pr_5113⟩
private theorem at_52 : P 52 := ⟨1, by decide, by decide, pr_521⟩
private theorem at_53 : P 53 := ⟨23, by decide, by decide, pr_5323⟩
private theorem at_54 : P 54 := ⟨1, by decide, by decide, pr_541⟩
private theorem at_55 : P 55 := ⟨7, by decide, by decide, pr_557⟩
private theorem at_56 : P 56 := ⟨3, by decide, by decide, pr_563⟩
private theorem at_57 : P 57 := ⟨1, by decide, by decide, pr_571⟩
private theorem at_58 : P 58 := ⟨7, by decide, by decide, pr_587⟩
private theorem at_59 : P 59 := ⟨3, by decide, by decide, pr_593⟩
private theorem at_60 : P 60 := ⟨1, by decide, by decide, pr_601⟩
private theorem at_61 : P 61 := ⟨3, by decide, by decide, pr_613⟩
private theorem at_62 : P 62 := ⟨11, by decide, by decide, pr_6211⟩
private theorem at_63 : P 63 := ⟨1, by decide, by decide, pr_631⟩
private theorem at_64 : P 64 := ⟨1, by decide, by decide, pr_641⟩
private theorem at_65 : P 65 := ⟨3, by decide, by decide, pr_653⟩
private theorem at_66 : P 66 := ⟨1, by decide, by decide, pr_661⟩
private theorem at_67 : P 67 := ⟨3, by decide, by decide, pr_673⟩
private theorem at_68 : P 68 := ⟨3, by decide, by decide, pr_683⟩
private theorem at_69 : P 69 := ⟨1, by decide, by decide, pr_691⟩
private theorem at_70 : P 70 := ⟨1, by decide, by decide, pr_701⟩
private theorem at_71 : P 71 := ⟨9, by decide, by decide, pr_719⟩
private theorem at_72 : P 72 := ⟨7, by decide, by decide, pr_727⟩
private theorem at_73 : P 73 := ⟨3, by decide, by decide, pr_733⟩
private theorem at_74 : P 74 := ⟨3, by decide, by decide, pr_743⟩
private theorem at_75 : P 75 := ⟨1, by decide, by decide, pr_751⟩
private theorem at_76 : P 76 := ⟨1, by decide, by decide, pr_761⟩
private theorem at_77 : P 77 := ⟨3, by decide, by decide, pr_773⟩
private theorem at_78 : P 78 := ⟨7, by decide, by decide, pr_787⟩
private theorem at_79 : P 79 := ⟨7, by decide, by decide, pr_797⟩
private theorem at_80 : P 80 := ⟨9, by decide, by decide, pr_809⟩
private theorem at_81 : P 81 := ⟨1, by decide, by decide, pr_811⟩
private theorem at_82 : P 82 := ⟨1, by decide, by decide, pr_821⟩
private theorem at_83 : P 83 := ⟨9, by decide, by decide, pr_839⟩
private theorem at_84 : P 84 := ⟨19, by decide, by decide, pr_8419⟩
private theorem at_85 : P 85 := ⟨3, by decide, by decide, pr_853⟩
private theorem at_86 : P 86 := ⟨3, by decide, by decide, pr_863⟩
private theorem at_87 : P 87 := ⟨7, by decide, by decide, pr_877⟩
private theorem at_88 : P 88 := ⟨1, by decide, by decide, pr_881⟩
private theorem at_89 : P 89 := ⟨23, by decide, by decide, pr_8923⟩
private theorem at_90 : P 90 := ⟨7, by decide, by decide, pr_907⟩
private theorem at_91 : P 91 := ⟨1, by decide, by decide, pr_911⟩
private theorem at_92 : P 92 := ⟨9, by decide, by decide, pr_929⟩
private theorem at_93 : P 93 := ⟨7, by decide, by decide, pr_937⟩
private theorem at_94 : P 94 := ⟨1, by decide, by decide, pr_941⟩
private theorem at_95 : P 95 := ⟨3, by decide, by decide, pr_953⟩
private theorem at_96 : P 96 := ⟨7, by decide, by decide, pr_967⟩
private theorem at_97 : P 97 := ⟨1, by decide, by decide, pr_971⟩
private theorem at_98 : P 98 := ⟨3, by decide, by decide, pr_983⟩
private theorem at_99 : P 99 := ⟨1, by decide, by decide, pr_991⟩
private theorem at_100 : P 100 := ⟨9, by decide, by decide, pr_1009⟩
private theorem at_101 : P 101 := ⟨3, by decide, by decide, pr_1013⟩
private theorem at_102 : P 102 := ⟨1, by decide, by decide, pr_1021⟩
private theorem at_103 : P 103 := ⟨1, by decide, by decide, pr_1031⟩
private theorem at_104 : P 104 := ⟨9, by decide, by decide, pr_1049⟩
private theorem at_105 : P 105 := ⟨1, by decide, by decide, pr_1051⟩
private theorem at_106 : P 106 := ⟨1, by decide, by decide, pr_1061⟩
private theorem at_107 : P 107 := ⟨11, by decide, by decide, pr_10711⟩
private theorem at_108 : P 108 := ⟨7, by decide, by decide, pr_1087⟩
private theorem at_109 : P 109 := ⟨1, by decide, by decide, pr_1091⟩
private theorem at_110 : P 110 := ⟨3, by decide, by decide, pr_1103⟩
private theorem at_111 : P 111 := ⟨7, by decide, by decide, pr_1117⟩
private theorem at_112 : P 112 := ⟨3, by decide, by decide, pr_1123⟩
private theorem at_113 : P 113 := ⟨11, by decide, by decide, pr_11311⟩
private theorem at_114 : P 114 := ⟨11, by decide, by decide, pr_11411⟩
private theorem at_115 : P 115 := ⟨1, by decide, by decide, pr_1151⟩
private theorem at_116 : P 116 := ⟨3, by decide, by decide, pr_1163⟩
private theorem at_117 : P 117 := ⟨1, by decide, by decide, pr_1171⟩
private theorem at_118 : P 118 := ⟨1, by decide, by decide, pr_1181⟩
private theorem at_119 : P 119 := ⟨3, by decide, by decide, pr_1193⟩
private theorem at_120 : P 120 := ⟨1, by decide, by decide, pr_1201⟩
private theorem at_121 : P 121 := ⟨3, by decide, by decide, pr_1213⟩
private theorem at_122 : P 122 := ⟨3, by decide, by decide, pr_1223⟩
private theorem at_123 : P 123 := ⟨1, by decide, by decide, pr_1231⟩
private theorem at_124 : P 124 := ⟨9, by decide, by decide, pr_1249⟩
private theorem at_125 : P 125 := ⟨9, by decide, by decide, pr_1259⟩
private theorem at_126 : P 126 := ⟨11, by decide, by decide, pr_12611⟩
private theorem at_127 : P 127 := ⟨7, by decide, by decide, pr_1277⟩
private theorem at_128 : P 128 := ⟨3, by decide, by decide, pr_1283⟩
private theorem at_129 : P 129 := ⟨1, by decide, by decide, pr_1291⟩
private theorem at_130 : P 130 := ⟨1, by decide, by decide, pr_1301⟩
private theorem at_131 : P 131 := ⟨9, by decide, by decide, pr_1319⟩
private theorem at_132 : P 132 := ⟨1, by decide, by decide, pr_1321⟩
private theorem at_133 : P 133 := ⟨13, by decide, by decide, pr_13313⟩
private theorem at_134 : P 134 := ⟨11, by decide, by decide, pr_13411⟩
private theorem at_135 : P 135 := ⟨13, by decide, by decide, pr_13513⟩
private theorem at_136 : P 136 := ⟨1, by decide, by decide, pr_1361⟩
private theorem at_137 : P 137 := ⟨3, by decide, by decide, pr_1373⟩
private theorem at_138 : P 138 := ⟨1, by decide, by decide, pr_1381⟩
private theorem at_139 : P 139 := ⟨9, by decide, by decide, pr_1399⟩
private theorem at_140 : P 140 := ⟨9, by decide, by decide, pr_1409⟩
private theorem at_141 : P 141 := ⟨43, by decide, by decide, pr_14143⟩
private theorem at_142 : P 142 := ⟨3, by decide, by decide, pr_1423⟩
private theorem at_143 : P 143 := ⟨3, by decide, by decide, pr_1433⟩
private theorem at_144 : P 144 := ⟨7, by decide, by decide, pr_1447⟩
private theorem at_145 : P 145 := ⟨1, by decide, by decide, pr_1451⟩
private theorem at_146 : P 146 := ⟨21, by decide, by decide, pr_14621⟩
private theorem at_147 : P 147 := ⟨1, by decide, by decide, pr_1471⟩
private theorem at_148 : P 148 := ⟨1, by decide, by decide, pr_1481⟩
private theorem at_149 : P 149 := ⟨3, by decide, by decide, pr_1493⟩
private theorem at_150 : P 150 := ⟨13, by decide, by decide, pr_15013⟩
private theorem at_151 : P 151 := ⟨1, by decide, by decide, pr_1511⟩
private theorem at_152 : P 152 := ⟨3, by decide, by decide, pr_1523⟩
private theorem at_153 : P 153 := ⟨1, by decide, by decide, pr_1531⟩
private theorem at_154 : P 154 := ⟨3, by decide, by decide, pr_1543⟩
private theorem at_155 : P 155 := ⟨3, by decide, by decide, pr_1553⟩
private theorem at_156 : P 156 := ⟨7, by decide, by decide, pr_1567⟩
private theorem at_157 : P 157 := ⟨1, by decide, by decide, pr_1571⟩
private theorem at_158 : P 158 := ⟨3, by decide, by decide, pr_1583⟩
private theorem at_159 : P 159 := ⟨7, by decide, by decide, pr_1597⟩
private theorem at_160 : P 160 := ⟨1, by decide, by decide, pr_1601⟩
private theorem at_161 : P 161 := ⟨3, by decide, by decide, pr_1613⟩
private theorem at_162 : P 162 := ⟨1, by decide, by decide, pr_1621⟩
private theorem at_163 : P 163 := ⟨7, by decide, by decide, pr_1637⟩
private theorem at_164 : P 164 := ⟨11, by decide, by decide, pr_16411⟩
private theorem at_165 : P 165 := ⟨7, by decide, by decide, pr_1657⟩
private theorem at_166 : P 166 := ⟨3, by decide, by decide, pr_1663⟩
private theorem at_167 : P 167 := ⟨29, by decide, by decide, pr_16729⟩
private theorem at_168 : P 168 := ⟨11, by decide, by decide, pr_16811⟩
private theorem at_169 : P 169 := ⟨3, by decide, by decide, pr_1693⟩
private theorem at_170 : P 170 := ⟨9, by decide, by decide, pr_1709⟩
private theorem at_171 : P 171 := ⟨17, by decide, by decide, pr_17117⟩
private theorem at_172 : P 172 := ⟨1, by decide, by decide, pr_1721⟩
private theorem at_173 : P 173 := ⟨3, by decide, by decide, pr_1733⟩
private theorem at_174 : P 174 := ⟨1, by decide, by decide, pr_1741⟩
private theorem at_175 : P 175 := ⟨3, by decide, by decide, pr_1753⟩
private theorem at_176 : P 176 := ⟨23, by decide, by decide, pr_17623⟩
private theorem at_177 : P 177 := ⟨7, by decide, by decide, pr_1777⟩
private theorem at_178 : P 178 := ⟨3, by decide, by decide, pr_1783⟩
private theorem at_179 : P 179 := ⟨11, by decide, by decide, pr_17911⟩
private theorem at_180 : P 180 := ⟨1, by decide, by decide, pr_1801⟩
private theorem at_181 : P 181 := ⟨1, by decide, by decide, pr_1811⟩
private theorem at_182 : P 182 := ⟨3, by decide, by decide, pr_1823⟩
private theorem at_183 : P 183 := ⟨1, by decide, by decide, pr_1831⟩
private theorem at_184 : P 184 := ⟨7, by decide, by decide, pr_1847⟩
private theorem at_185 : P 185 := ⟨17, by decide, by decide, pr_18517⟩
private theorem at_186 : P 186 := ⟨1, by decide, by decide, pr_1861⟩
private theorem at_187 : P 187 := ⟨1, by decide, by decide, pr_1871⟩
private theorem at_188 : P 188 := ⟨9, by decide, by decide, pr_1889⟩
private theorem at_189 : P 189 := ⟨11, by decide, by decide, pr_18911⟩
private theorem at_190 : P 190 := ⟨1, by decide, by decide, pr_1901⟩
private theorem at_191 : P 191 := ⟨3, by decide, by decide, pr_1913⟩
private theorem at_192 : P 192 := ⟨11, by decide, by decide, pr_19211⟩
private theorem at_193 : P 193 := ⟨1, by decide, by decide, pr_1931⟩
private theorem at_194 : P 194 := ⟨9, by decide, by decide, pr_1949⟩
private theorem at_195 : P 195 := ⟨1, by decide, by decide, pr_1951⟩
private theorem at_196 : P 196 := ⟨61, by decide, by decide, pr_19661⟩
private theorem at_197 : P 197 := ⟨3, by decide, by decide, pr_1973⟩
private theorem at_198 : P 198 := ⟨7, by decide, by decide, pr_1987⟩
private theorem at_199 : P 199 := ⟨3, by decide, by decide, pr_1993⟩
private theorem at_200 : P 200 := ⟨3, by decide, by decide, pr_2003⟩
private theorem at_201 : P 201 := ⟨1, by decide, by decide, pr_2011⟩
private theorem at_202 : P 202 := ⟨7, by decide, by decide, pr_2027⟩
private theorem at_203 : P 203 := ⟨9, by decide, by decide, pr_2039⟩
private theorem at_204 : P 204 := ⟨11, by decide, by decide, pr_20411⟩
private theorem at_205 : P 205 := ⟨3, by decide, by decide, pr_2053⟩
private theorem at_206 : P 206 := ⟨3, by decide, by decide, pr_2063⟩
private theorem at_207 : P 207 := ⟨17, by decide, by decide, pr_20717⟩
private theorem at_208 : P 208 := ⟨1, by decide, by decide, pr_2081⟩
private theorem at_209 : P 209 := ⟨9, by decide, by decide, pr_2099⟩
private theorem at_210 : P 210 := ⟨11, by decide, by decide, pr_21011⟩
private theorem at_211 : P 211 := ⟨1, by decide, by decide, pr_2111⟩
private theorem at_212 : P 212 := ⟨9, by decide, by decide, pr_2129⟩
private theorem at_213 : P 213 := ⟨1, by decide, by decide, pr_2131⟩
private theorem at_214 : P 214 := ⟨1, by decide, by decide, pr_2141⟩
private theorem at_215 : P 215 := ⟨3, by decide, by decide, pr_2153⟩
private theorem at_216 : P 216 := ⟨1, by decide, by decide, pr_2161⟩
private theorem at_217 : P 217 := ⟨9, by decide, by decide, pr_2179⟩
private theorem at_218 : P 218 := ⟨17, by decide, by decide, pr_21817⟩
private theorem at_219 : P 219 := ⟨11, by decide, by decide, pr_21911⟩
private theorem at_220 : P 220 := ⟨3, by decide, by decide, pr_2203⟩
private theorem at_221 : P 221 := ⟨3, by decide, by decide, pr_2213⟩
private theorem at_222 : P 222 := ⟨1, by decide, by decide, pr_2221⟩
private theorem at_223 : P 223 := ⟨7, by decide, by decide, pr_2237⟩
private theorem at_224 : P 224 := ⟨3, by decide, by decide, pr_2243⟩
private theorem at_225 : P 225 := ⟨1, by decide, by decide, pr_2251⟩
private theorem at_226 : P 226 := ⟨7, by decide, by decide, pr_2267⟩
private theorem at_227 : P 227 := ⟨3, by decide, by decide, pr_2273⟩
private theorem at_228 : P 228 := ⟨1, by decide, by decide, pr_2281⟩
private theorem at_229 : P 229 := ⟨3, by decide, by decide, pr_2293⟩
private theorem at_230 : P 230 := ⟨9, by decide, by decide, pr_2309⟩
private theorem at_231 : P 231 := ⟨1, by decide, by decide, pr_2311⟩
private theorem at_232 : P 232 := ⟨27, by decide, by decide, pr_23227⟩
private theorem at_233 : P 233 := ⟨3, by decide, by decide, pr_2333⟩
private theorem at_234 : P 234 := ⟨1, by decide, by decide, pr_2341⟩
private theorem at_235 : P 235 := ⟨1, by decide, by decide, pr_2351⟩
private theorem at_236 : P 236 := ⟨23, by decide, by decide, pr_23623⟩
private theorem at_237 : P 237 := ⟨1, by decide, by decide, pr_2371⟩
private theorem at_238 : P 238 := ⟨1, by decide, by decide, pr_2381⟩
private theorem at_239 : P 239 := ⟨3, by decide, by decide, pr_2393⟩
private theorem at_240 : P 240 := ⟨19, by decide, by decide, pr_24019⟩
private theorem at_241 : P 241 := ⟨1, by decide, by decide, pr_2411⟩
private theorem at_242 : P 242 := ⟨3, by decide, by decide, pr_2423⟩
private theorem at_243 : P 243 := ⟨7, by decide, by decide, pr_2437⟩
private theorem at_244 : P 244 := ⟨1, by decide, by decide, pr_2441⟩
private theorem at_245 : P 245 := ⟨9, by decide, by decide, pr_2459⟩
private theorem at_246 : P 246 := ⟨7, by decide, by decide, pr_2467⟩
private theorem at_247 : P 247 := ⟨3, by decide, by decide, pr_2473⟩
private theorem at_248 : P 248 := ⟨21, by decide, by decide, pr_24821⟩
private theorem at_249 : P 249 := ⟨17, by decide, by decide, pr_24917⟩
private theorem at_250 : P 250 := ⟨3, by decide, by decide, pr_2503⟩
private theorem at_251 : P 251 := ⟨11, by decide, by decide, pr_25111⟩
private theorem at_252 : P 252 := ⟨1, by decide, by decide, pr_2521⟩
private theorem at_253 : P 253 := ⟨1, by decide, by decide, pr_2531⟩
private theorem at_254 : P 254 := ⟨3, by decide, by decide, pr_2543⟩
private theorem at_255 : P 255 := ⟨1, by decide, by decide, pr_2551⟩
private theorem at_256 : P 256 := ⟨21, by decide, by decide, pr_25621⟩
private theorem at_257 : P 257 := ⟨9, by decide, by decide, pr_2579⟩
private theorem at_258 : P 258 := ⟨19, by decide, by decide, pr_25819⟩
private theorem at_259 : P 259 := ⟨1, by decide, by decide, pr_2591⟩
private theorem at_260 : P 260 := ⟨9, by decide, by decide, pr_2609⟩
private theorem at_261 : P 261 := ⟨7, by decide, by decide, pr_2617⟩
private theorem at_262 : P 262 := ⟨1, by decide, by decide, pr_2621⟩
private theorem at_263 : P 263 := ⟨3, by decide, by decide, pr_2633⟩
private theorem at_264 : P 264 := ⟨7, by decide, by decide, pr_2647⟩
private theorem at_265 : P 265 := ⟨7, by decide, by decide, pr_2657⟩
private theorem at_266 : P 266 := ⟨3, by decide, by decide, pr_2663⟩
private theorem at_267 : P 267 := ⟨1, by decide, by decide, pr_2671⟩
private theorem at_268 : P 268 := ⟨3, by decide, by decide, pr_2683⟩
private theorem at_269 : P 269 := ⟨3, by decide, by decide, pr_2693⟩
private theorem at_270 : P 270 := ⟨7, by decide, by decide, pr_2707⟩
private theorem at_271 : P 271 := ⟨1, by decide, by decide, pr_2711⟩
private theorem at_272 : P 272 := ⟨9, by decide, by decide, pr_2729⟩
private theorem at_273 : P 273 := ⟨1, by decide, by decide, pr_2731⟩
private theorem at_274 : P 274 := ⟨1, by decide, by decide, pr_2741⟩
private theorem at_275 : P 275 := ⟨3, by decide, by decide, pr_2753⟩
private theorem at_276 : P 276 := ⟨7, by decide, by decide, pr_2767⟩
private theorem at_277 : P 277 := ⟨7, by decide, by decide, pr_2777⟩
private theorem at_278 : P 278 := ⟨9, by decide, by decide, pr_2789⟩
private theorem at_279 : P 279 := ⟨1, by decide, by decide, pr_2791⟩
private theorem at_280 : P 280 := ⟨1, by decide, by decide, pr_2801⟩
private theorem at_281 : P 281 := ⟨9, by decide, by decide, pr_2819⟩
private theorem at_282 : P 282 := ⟨11, by decide, by decide, pr_28211⟩
private theorem at_283 : P 283 := ⟨3, by decide, by decide, pr_2833⟩
private theorem at_284 : P 284 := ⟨3, by decide, by decide, pr_2843⟩
private theorem at_285 : P 285 := ⟨1, by decide, by decide, pr_2851⟩
private theorem at_286 : P 286 := ⟨1, by decide, by decide, pr_2861⟩
private theorem at_287 : P 287 := ⟨9, by decide, by decide, pr_2879⟩
private theorem at_288 : P 288 := ⟨7, by decide, by decide, pr_2887⟩
private theorem at_289 : P 289 := ⟨7, by decide, by decide, pr_2897⟩
private theorem at_290 : P 290 := ⟨3, by decide, by decide, pr_2903⟩
private theorem at_291 : P 291 := ⟨7, by decide, by decide, pr_2917⟩
private theorem at_292 : P 292 := ⟨7, by decide, by decide, pr_2927⟩
private theorem at_293 : P 293 := ⟨9, by decide, by decide, pr_2939⟩
private theorem at_294 : P 294 := ⟨11, by decide, by decide, pr_29411⟩
private theorem at_295 : P 295 := ⟨3, by decide, by decide, pr_2953⟩
private theorem at_296 : P 296 := ⟨3, by decide, by decide, pr_2963⟩
private theorem at_297 : P 297 := ⟨1, by decide, by decide, pr_2971⟩
private theorem at_298 : P 298 := ⟨19, by decide, by decide, pr_29819⟩
private theorem at_299 : P 299 := ⟨9, by decide, by decide, pr_2999⟩
private theorem at_300 : P 300 := ⟨1, by decide, by decide, pr_3001⟩
private theorem at_301 : P 301 := ⟨1, by decide, by decide, pr_3011⟩
private theorem at_302 : P 302 := ⟨3, by decide, by decide, pr_3023⟩
private theorem at_303 : P 303 := ⟨7, by decide, by decide, pr_3037⟩
private theorem at_304 : P 304 := ⟨1, by decide, by decide, pr_3041⟩
private theorem at_305 : P 305 := ⟨17, by decide, by decide, pr_30517⟩
private theorem at_306 : P 306 := ⟨1, by decide, by decide, pr_3061⟩
private theorem at_307 : P 307 := ⟨9, by decide, by decide, pr_3079⟩
private theorem at_308 : P 308 := ⟨3, by decide, by decide, pr_3083⟩
private theorem at_309 : P 309 := ⟨11, by decide, by decide, pr_30911⟩
private theorem at_310 : P 310 := ⟨9, by decide, by decide, pr_3109⟩
private theorem at_311 : P 311 := ⟨9, by decide, by decide, pr_3119⟩
private theorem at_312 : P 312 := ⟨1, by decide, by decide, pr_3121⟩
private theorem at_313 : P 313 := ⟨7, by decide, by decide, pr_3137⟩
private theorem at_314 : P 314 := ⟨69, by decide, by decide, pr_31469⟩
private theorem at_315 : P 315 := ⟨11, by decide, by decide, pr_31511⟩
private theorem at_316 : P 316 := ⟨3, by decide, by decide, pr_3163⟩
private theorem at_317 : P 317 := ⟨21, by decide, by decide, pr_31721⟩
private theorem at_318 : P 318 := ⟨1, by decide, by decide, pr_3181⟩
private theorem at_319 : P 319 := ⟨1, by decide, by decide, pr_3191⟩
private theorem at_320 : P 320 := ⟨3, by decide, by decide, pr_3203⟩
private theorem at_321 : P 321 := ⟨7, by decide, by decide, pr_3217⟩
private theorem at_322 : P 322 := ⟨1, by decide, by decide, pr_3221⟩
private theorem at_323 : P 323 := ⟨21, by decide, by decide, pr_32321⟩
private theorem at_324 : P 324 := ⟨11, by decide, by decide, pr_32411⟩
private theorem at_325 : P 325 := ⟨1, by decide, by decide, pr_3251⟩

set_option maxRecDepth 1000000 in
private theorem block_0 (v : Fin 20) : P (26 + v.val) := by
  fin_cases v
  · exact at_26
  · exact at_27
  · exact at_28
  · exact at_29
  · exact at_30
  · exact at_31
  · exact at_32
  · exact at_33
  · exact at_34
  · exact at_35
  · exact at_36
  · exact at_37
  · exact at_38
  · exact at_39
  · exact at_40
  · exact at_41
  · exact at_42
  · exact at_43
  · exact at_44
  · exact at_45

set_option maxRecDepth 1000000 in
private theorem block_20 (v : Fin 20) : P (46 + v.val) := by
  fin_cases v
  · exact at_46
  · exact at_47
  · exact at_48
  · exact at_49
  · exact at_50
  · exact at_51
  · exact at_52
  · exact at_53
  · exact at_54
  · exact at_55
  · exact at_56
  · exact at_57
  · exact at_58
  · exact at_59
  · exact at_60
  · exact at_61
  · exact at_62
  · exact at_63
  · exact at_64
  · exact at_65

set_option maxRecDepth 1000000 in
private theorem block_40 (v : Fin 20) : P (66 + v.val) := by
  fin_cases v
  · exact at_66
  · exact at_67
  · exact at_68
  · exact at_69
  · exact at_70
  · exact at_71
  · exact at_72
  · exact at_73
  · exact at_74
  · exact at_75
  · exact at_76
  · exact at_77
  · exact at_78
  · exact at_79
  · exact at_80
  · exact at_81
  · exact at_82
  · exact at_83
  · exact at_84
  · exact at_85

set_option maxRecDepth 1000000 in
private theorem block_60 (v : Fin 20) : P (86 + v.val) := by
  fin_cases v
  · exact at_86
  · exact at_87
  · exact at_88
  · exact at_89
  · exact at_90
  · exact at_91
  · exact at_92
  · exact at_93
  · exact at_94
  · exact at_95
  · exact at_96
  · exact at_97
  · exact at_98
  · exact at_99
  · exact at_100
  · exact at_101
  · exact at_102
  · exact at_103
  · exact at_104
  · exact at_105

set_option maxRecDepth 1000000 in
private theorem block_80 (v : Fin 20) : P (106 + v.val) := by
  fin_cases v
  · exact at_106
  · exact at_107
  · exact at_108
  · exact at_109
  · exact at_110
  · exact at_111
  · exact at_112
  · exact at_113
  · exact at_114
  · exact at_115
  · exact at_116
  · exact at_117
  · exact at_118
  · exact at_119
  · exact at_120
  · exact at_121
  · exact at_122
  · exact at_123
  · exact at_124
  · exact at_125

set_option maxRecDepth 1000000 in
private theorem block_100 (v : Fin 20) : P (126 + v.val) := by
  fin_cases v
  · exact at_126
  · exact at_127
  · exact at_128
  · exact at_129
  · exact at_130
  · exact at_131
  · exact at_132
  · exact at_133
  · exact at_134
  · exact at_135
  · exact at_136
  · exact at_137
  · exact at_138
  · exact at_139
  · exact at_140
  · exact at_141
  · exact at_142
  · exact at_143
  · exact at_144
  · exact at_145

set_option maxRecDepth 1000000 in
private theorem block_120 (v : Fin 20) : P (146 + v.val) := by
  fin_cases v
  · exact at_146
  · exact at_147
  · exact at_148
  · exact at_149
  · exact at_150
  · exact at_151
  · exact at_152
  · exact at_153
  · exact at_154
  · exact at_155
  · exact at_156
  · exact at_157
  · exact at_158
  · exact at_159
  · exact at_160
  · exact at_161
  · exact at_162
  · exact at_163
  · exact at_164
  · exact at_165

set_option maxRecDepth 1000000 in
private theorem block_140 (v : Fin 20) : P (166 + v.val) := by
  fin_cases v
  · exact at_166
  · exact at_167
  · exact at_168
  · exact at_169
  · exact at_170
  · exact at_171
  · exact at_172
  · exact at_173
  · exact at_174
  · exact at_175
  · exact at_176
  · exact at_177
  · exact at_178
  · exact at_179
  · exact at_180
  · exact at_181
  · exact at_182
  · exact at_183
  · exact at_184
  · exact at_185

set_option maxRecDepth 1000000 in
private theorem block_160 (v : Fin 20) : P (186 + v.val) := by
  fin_cases v
  · exact at_186
  · exact at_187
  · exact at_188
  · exact at_189
  · exact at_190
  · exact at_191
  · exact at_192
  · exact at_193
  · exact at_194
  · exact at_195
  · exact at_196
  · exact at_197
  · exact at_198
  · exact at_199
  · exact at_200
  · exact at_201
  · exact at_202
  · exact at_203
  · exact at_204
  · exact at_205

set_option maxRecDepth 1000000 in
private theorem block_180 (v : Fin 20) : P (206 + v.val) := by
  fin_cases v
  · exact at_206
  · exact at_207
  · exact at_208
  · exact at_209
  · exact at_210
  · exact at_211
  · exact at_212
  · exact at_213
  · exact at_214
  · exact at_215
  · exact at_216
  · exact at_217
  · exact at_218
  · exact at_219
  · exact at_220
  · exact at_221
  · exact at_222
  · exact at_223
  · exact at_224
  · exact at_225

set_option maxRecDepth 1000000 in
private theorem block_200 (v : Fin 20) : P (226 + v.val) := by
  fin_cases v
  · exact at_226
  · exact at_227
  · exact at_228
  · exact at_229
  · exact at_230
  · exact at_231
  · exact at_232
  · exact at_233
  · exact at_234
  · exact at_235
  · exact at_236
  · exact at_237
  · exact at_238
  · exact at_239
  · exact at_240
  · exact at_241
  · exact at_242
  · exact at_243
  · exact at_244
  · exact at_245

set_option maxRecDepth 1000000 in
private theorem block_220 (v : Fin 20) : P (246 + v.val) := by
  fin_cases v
  · exact at_246
  · exact at_247
  · exact at_248
  · exact at_249
  · exact at_250
  · exact at_251
  · exact at_252
  · exact at_253
  · exact at_254
  · exact at_255
  · exact at_256
  · exact at_257
  · exact at_258
  · exact at_259
  · exact at_260
  · exact at_261
  · exact at_262
  · exact at_263
  · exact at_264
  · exact at_265

set_option maxRecDepth 1000000 in
private theorem block_240 (v : Fin 20) : P (266 + v.val) := by
  fin_cases v
  · exact at_266
  · exact at_267
  · exact at_268
  · exact at_269
  · exact at_270
  · exact at_271
  · exact at_272
  · exact at_273
  · exact at_274
  · exact at_275
  · exact at_276
  · exact at_277
  · exact at_278
  · exact at_279
  · exact at_280
  · exact at_281
  · exact at_282
  · exact at_283
  · exact at_284
  · exact at_285

set_option maxRecDepth 1000000 in
private theorem block_260 (v : Fin 20) : P (286 + v.val) := by
  fin_cases v
  · exact at_286
  · exact at_287
  · exact at_288
  · exact at_289
  · exact at_290
  · exact at_291
  · exact at_292
  · exact at_293
  · exact at_294
  · exact at_295
  · exact at_296
  · exact at_297
  · exact at_298
  · exact at_299
  · exact at_300
  · exact at_301
  · exact at_302
  · exact at_303
  · exact at_304
  · exact at_305

set_option maxRecDepth 1000000 in
private theorem block_280 (v : Fin 20) : P (306 + v.val) := by
  fin_cases v
  · exact at_306
  · exact at_307
  · exact at_308
  · exact at_309
  · exact at_310
  · exact at_311
  · exact at_312
  · exact at_313
  · exact at_314
  · exact at_315
  · exact at_316
  · exact at_317
  · exact at_318
  · exact at_319
  · exact at_320
  · exact at_321
  · exact at_322
  · exact at_323
  · exact at_324
  · exact at_325

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem proof : OMA.R_oeis_a068696_R1_H2_R1.H1 := by
  intro n hn hu
  let i := n - 26
  have hw : P n := by
    by_cases h20 : i < 20
    · have hlo : 0 ≤ i := by omega
      let v : Fin 20 := ⟨i-0, by omega⟩
      have he : 26 + v.val = n := by
        change 26 + (i - 0) = n
        dsimp only [i]
        omega
      exact he ▸ block_0 v
    by_cases h40 : i < 40
    · have hlo : 20 ≤ i := by omega
      let v : Fin 20 := ⟨i-20, by omega⟩
      have he : 46 + v.val = n := by
        change 46 + (i - 20) = n
        dsimp only [i]
        omega
      exact he ▸ block_20 v
    by_cases h60 : i < 60
    · have hlo : 40 ≤ i := by omega
      let v : Fin 20 := ⟨i-40, by omega⟩
      have he : 66 + v.val = n := by
        change 66 + (i - 40) = n
        dsimp only [i]
        omega
      exact he ▸ block_40 v
    by_cases h80 : i < 80
    · have hlo : 60 ≤ i := by omega
      let v : Fin 20 := ⟨i-60, by omega⟩
      have he : 86 + v.val = n := by
        change 86 + (i - 60) = n
        dsimp only [i]
        omega
      exact he ▸ block_60 v
    by_cases h100 : i < 100
    · have hlo : 80 ≤ i := by omega
      let v : Fin 20 := ⟨i-80, by omega⟩
      have he : 106 + v.val = n := by
        change 106 + (i - 80) = n
        dsimp only [i]
        omega
      exact he ▸ block_80 v
    by_cases h120 : i < 120
    · have hlo : 100 ≤ i := by omega
      let v : Fin 20 := ⟨i-100, by omega⟩
      have he : 126 + v.val = n := by
        change 126 + (i - 100) = n
        dsimp only [i]
        omega
      exact he ▸ block_100 v
    by_cases h140 : i < 140
    · have hlo : 120 ≤ i := by omega
      let v : Fin 20 := ⟨i-120, by omega⟩
      have he : 146 + v.val = n := by
        change 146 + (i - 120) = n
        dsimp only [i]
        omega
      exact he ▸ block_120 v
    by_cases h160 : i < 160
    · have hlo : 140 ≤ i := by omega
      let v : Fin 20 := ⟨i-140, by omega⟩
      have he : 166 + v.val = n := by
        change 166 + (i - 140) = n
        dsimp only [i]
        omega
      exact he ▸ block_140 v
    by_cases h180 : i < 180
    · have hlo : 160 ≤ i := by omega
      let v : Fin 20 := ⟨i-160, by omega⟩
      have he : 186 + v.val = n := by
        change 186 + (i - 160) = n
        dsimp only [i]
        omega
      exact he ▸ block_160 v
    by_cases h200 : i < 200
    · have hlo : 180 ≤ i := by omega
      let v : Fin 20 := ⟨i-180, by omega⟩
      have he : 206 + v.val = n := by
        change 206 + (i - 180) = n
        dsimp only [i]
        omega
      exact he ▸ block_180 v
    by_cases h220 : i < 220
    · have hlo : 200 ≤ i := by omega
      let v : Fin 20 := ⟨i-200, by omega⟩
      have he : 226 + v.val = n := by
        change 226 + (i - 200) = n
        dsimp only [i]
        omega
      exact he ▸ block_200 v
    by_cases h240 : i < 240
    · have hlo : 220 ≤ i := by omega
      let v : Fin 20 := ⟨i-220, by omega⟩
      have he : 246 + v.val = n := by
        change 246 + (i - 220) = n
        dsimp only [i]
        omega
      exact he ▸ block_220 v
    by_cases h260 : i < 260
    · have hlo : 240 ≤ i := by omega
      let v : Fin 20 := ⟨i-240, by omega⟩
      have he : 266 + v.val = n := by
        change 266 + (i - 240) = n
        dsimp only [i]
        omega
      exact he ▸ block_240 v
    by_cases h280 : i < 280
    · have hlo : 260 ≤ i := by omega
      let v : Fin 20 := ⟨i-260, by omega⟩
      have he : 286 + v.val = n := by
        change 286 + (i - 260) = n
        dsimp only [i]
        omega
      exact he ▸ block_260 v
    by_cases h300 : i < 300
    · have hlo : 280 ≤ i := by omega
      let v : Fin 20 := ⟨i-280, by omega⟩
      have he : 306 + v.val = n := by
        change 306 + (i - 280) = n
        dsimp only [i]
        omega
      exact he ▸ block_280 v
    · exfalso; dsimp only [i] at *; omega
  obtain ⟨k, hk, hkn, hp⟩ := hw
  have ha : 0 < a n := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkn⟩, hp⟩⟩
  constructor
  · intro hz; omega
  · intro he; omega

end Cert068696

theorem OMA.solution : OMA.R_oeis_a068696_R1_H2_R1.H1 := Cert068696.proof
