import OMAReductions.R_oeis_a098700_R1
import Mathlib

/-
  Every k with 12 < k ≤ 162 satisfies the leftover claim H2 of oeis-a098700.R1, by explicit witnesses.
  The leftover is every k > 162.
-/

namespace OMA.R_oeis_a098700_R1_H2_R1

open OMA.S_oeis_a098700

private lemma ad_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : arithDeriv (p*q) = p + q := by
  have hpq : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  rw [Finset.sum_union (by simpa [Finset.disjoint_singleton] using hne), Finset.sum_singleton, Finset.sum_singleton, Nat.factorization_mul hp.ne_zero hq.ne_zero]
  simp [hp.factorization, hq.factorization, hne, hne.symm, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
  omega

private lemma ad_sq {p : ℕ} (hp : p.Prime) : arithDeriv (p*p) = 2*p := by
  have hpq : p * p ≠ 0 := Nat.mul_ne_zero hp.ne_zero hp.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hp.ne_zero, hp.primeFactors]
  simp [Nat.factorization_mul hp.ne_zero hp.ne_zero, hp.factorization, Nat.mul_div_cancel _ hp.pos]


private theorem exists_13 (he : Even 13) :
    ∃ x : ℕ, arithDeriv x = 13 :=
  absurd he (by decide)
private theorem exists_14 (he : Even 14) :
    ∃ x : ℕ, arithDeriv x = 14 :=
  ⟨33, by rw [show (33:ℕ) = 3*11 by norm_num, ad_semiprime (p := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_15 (he : Even 15) :
    ∃ x : ℕ, arithDeriv x = 15 :=
  absurd he (by decide)
private theorem exists_16 (he : Even 16) :
    ∃ x : ℕ, arithDeriv x = 16 :=
  ⟨39, by rw [show (39:ℕ) = 3*13 by norm_num, ad_semiprime (p := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_17 (he : Even 17) :
    ∃ x : ℕ, arithDeriv x = 17 :=
  absurd he (by decide)
private theorem exists_18 (he : Even 18) :
    ∃ x : ℕ, arithDeriv x = 18 :=
  ⟨65, by rw [show (65:ℕ) = 5*13 by norm_num, ad_semiprime (p := 5) (q := 13) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_19 (he : Even 19) :
    ∃ x : ℕ, arithDeriv x = 19 :=
  absurd he (by decide)
private theorem exists_20 (he : Even 20) :
    ∃ x : ℕ, arithDeriv x = 20 :=
  ⟨51, by rw [show (51:ℕ) = 3*17 by norm_num, ad_semiprime (p := 3) (q := 17) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_21 (he : Even 21) :
    ∃ x : ℕ, arithDeriv x = 21 :=
  absurd he (by decide)
private theorem exists_22 (he : Even 22) :
    ∃ x : ℕ, arithDeriv x = 22 :=
  ⟨57, by rw [show (57:ℕ) = 3*19 by norm_num, ad_semiprime (p := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_23 (he : Even 23) :
    ∃ x : ℕ, arithDeriv x = 23 :=
  absurd he (by decide)
private theorem exists_24 (he : Even 24) :
    ∃ x : ℕ, arithDeriv x = 24 :=
  ⟨95, by rw [show (95:ℕ) = 5*19 by norm_num, ad_semiprime (p := 5) (q := 19) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_25 (he : Even 25) :
    ∃ x : ℕ, arithDeriv x = 25 :=
  absurd he (by decide)
private theorem exists_26 (he : Even 26) :
    ∃ x : ℕ, arithDeriv x = 26 :=
  ⟨69, by rw [show (69:ℕ) = 3*23 by norm_num, ad_semiprime (p := 3) (q := 23) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_27 (he : Even 27) :
    ∃ x : ℕ, arithDeriv x = 27 :=
  absurd he (by decide)
private theorem exists_28 (he : Even 28) :
    ∃ x : ℕ, arithDeriv x = 28 :=
  ⟨115, by rw [show (115:ℕ) = 5*23 by norm_num, ad_semiprime (p := 5) (q := 23) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_29 (he : Even 29) :
    ∃ x : ℕ, arithDeriv x = 29 :=
  absurd he (by decide)
private theorem exists_30 (he : Even 30) :
    ∃ x : ℕ, arithDeriv x = 30 :=
  ⟨161, by rw [show (161:ℕ) = 7*23 by norm_num, ad_semiprime (p := 7) (q := 23) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_31 (he : Even 31) :
    ∃ x : ℕ, arithDeriv x = 31 :=
  absurd he (by decide)
private theorem exists_32 (he : Even 32) :
    ∃ x : ℕ, arithDeriv x = 32 :=
  ⟨87, by rw [show (87:ℕ) = 3*29 by norm_num, ad_semiprime (p := 3) (q := 29) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_33 (he : Even 33) :
    ∃ x : ℕ, arithDeriv x = 33 :=
  absurd he (by decide)
private theorem exists_34 (he : Even 34) :
    ∃ x : ℕ, arithDeriv x = 34 :=
  ⟨93, by rw [show (93:ℕ) = 3*31 by norm_num, ad_semiprime (p := 3) (q := 31) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_35 (he : Even 35) :
    ∃ x : ℕ, arithDeriv x = 35 :=
  absurd he (by decide)
private theorem exists_36 (he : Even 36) :
    ∃ x : ℕ, arithDeriv x = 36 :=
  ⟨155, by rw [show (155:ℕ) = 5*31 by norm_num, ad_semiprime (p := 5) (q := 31) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_37 (he : Even 37) :
    ∃ x : ℕ, arithDeriv x = 37 :=
  absurd he (by decide)
private theorem exists_38 (he : Even 38) :
    ∃ x : ℕ, arithDeriv x = 38 :=
  ⟨217, by rw [show (217:ℕ) = 7*31 by norm_num, ad_semiprime (p := 7) (q := 31) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_39 (he : Even 39) :
    ∃ x : ℕ, arithDeriv x = 39 :=
  absurd he (by decide)
private theorem exists_40 (he : Even 40) :
    ∃ x : ℕ, arithDeriv x = 40 :=
  ⟨111, by rw [show (111:ℕ) = 3*37 by norm_num, ad_semiprime (p := 3) (q := 37) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_41 (he : Even 41) :
    ∃ x : ℕ, arithDeriv x = 41 :=
  absurd he (by decide)
private theorem exists_42 (he : Even 42) :
    ∃ x : ℕ, arithDeriv x = 42 :=
  ⟨185, by rw [show (185:ℕ) = 5*37 by norm_num, ad_semiprime (p := 5) (q := 37) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_43 (he : Even 43) :
    ∃ x : ℕ, arithDeriv x = 43 :=
  absurd he (by decide)
private theorem exists_44 (he : Even 44) :
    ∃ x : ℕ, arithDeriv x = 44 :=
  ⟨123, by rw [show (123:ℕ) = 3*41 by norm_num, ad_semiprime (p := 3) (q := 41) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_45 (he : Even 45) :
    ∃ x : ℕ, arithDeriv x = 45 :=
  absurd he (by decide)
private theorem exists_46 (he : Even 46) :
    ∃ x : ℕ, arithDeriv x = 46 :=
  ⟨129, by rw [show (129:ℕ) = 3*43 by norm_num, ad_semiprime (p := 3) (q := 43) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_47 (he : Even 47) :
    ∃ x : ℕ, arithDeriv x = 47 :=
  absurd he (by decide)
private theorem exists_48 (he : Even 48) :
    ∃ x : ℕ, arithDeriv x = 48 :=
  ⟨215, by rw [show (215:ℕ) = 5*43 by norm_num, ad_semiprime (p := 5) (q := 43) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_49 (he : Even 49) :
    ∃ x : ℕ, arithDeriv x = 49 :=
  absurd he (by decide)
private theorem exists_50 (he : Even 50) :
    ∃ x : ℕ, arithDeriv x = 50 :=
  ⟨141, by rw [show (141:ℕ) = 3*47 by norm_num, ad_semiprime (p := 3) (q := 47) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_51 (he : Even 51) :
    ∃ x : ℕ, arithDeriv x = 51 :=
  absurd he (by decide)
private theorem exists_52 (he : Even 52) :
    ∃ x : ℕ, arithDeriv x = 52 :=
  ⟨235, by rw [show (235:ℕ) = 5*47 by norm_num, ad_semiprime (p := 5) (q := 47) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_53 (he : Even 53) :
    ∃ x : ℕ, arithDeriv x = 53 :=
  absurd he (by decide)
private theorem exists_54 (he : Even 54) :
    ∃ x : ℕ, arithDeriv x = 54 :=
  ⟨329, by rw [show (329:ℕ) = 7*47 by norm_num, ad_semiprime (p := 7) (q := 47) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_55 (he : Even 55) :
    ∃ x : ℕ, arithDeriv x = 55 :=
  absurd he (by decide)
private theorem exists_56 (he : Even 56) :
    ∃ x : ℕ, arithDeriv x = 56 :=
  ⟨159, by rw [show (159:ℕ) = 3*53 by norm_num, ad_semiprime (p := 3) (q := 53) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_57 (he : Even 57) :
    ∃ x : ℕ, arithDeriv x = 57 :=
  absurd he (by decide)
private theorem exists_58 (he : Even 58) :
    ∃ x : ℕ, arithDeriv x = 58 :=
  ⟨265, by rw [show (265:ℕ) = 5*53 by norm_num, ad_semiprime (p := 5) (q := 53) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_59 (he : Even 59) :
    ∃ x : ℕ, arithDeriv x = 59 :=
  absurd he (by decide)
private theorem exists_60 (he : Even 60) :
    ∃ x : ℕ, arithDeriv x = 60 :=
  ⟨371, by rw [show (371:ℕ) = 7*53 by norm_num, ad_semiprime (p := 7) (q := 53) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_61 (he : Even 61) :
    ∃ x : ℕ, arithDeriv x = 61 :=
  absurd he (by decide)
private theorem exists_62 (he : Even 62) :
    ∃ x : ℕ, arithDeriv x = 62 :=
  ⟨177, by rw [show (177:ℕ) = 3*59 by norm_num, ad_semiprime (p := 3) (q := 59) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_63 (he : Even 63) :
    ∃ x : ℕ, arithDeriv x = 63 :=
  absurd he (by decide)
private theorem exists_64 (he : Even 64) :
    ∃ x : ℕ, arithDeriv x = 64 :=
  ⟨183, by rw [show (183:ℕ) = 3*61 by norm_num, ad_semiprime (p := 3) (q := 61) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_65 (he : Even 65) :
    ∃ x : ℕ, arithDeriv x = 65 :=
  absurd he (by decide)
private theorem exists_66 (he : Even 66) :
    ∃ x : ℕ, arithDeriv x = 66 :=
  ⟨305, by rw [show (305:ℕ) = 5*61 by norm_num, ad_semiprime (p := 5) (q := 61) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_67 (he : Even 67) :
    ∃ x : ℕ, arithDeriv x = 67 :=
  absurd he (by decide)
private theorem exists_68 (he : Even 68) :
    ∃ x : ℕ, arithDeriv x = 68 :=
  ⟨427, by rw [show (427:ℕ) = 7*61 by norm_num, ad_semiprime (p := 7) (q := 61) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_69 (he : Even 69) :
    ∃ x : ℕ, arithDeriv x = 69 :=
  absurd he (by decide)
private theorem exists_70 (he : Even 70) :
    ∃ x : ℕ, arithDeriv x = 70 :=
  ⟨201, by rw [show (201:ℕ) = 3*67 by norm_num, ad_semiprime (p := 3) (q := 67) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_71 (he : Even 71) :
    ∃ x : ℕ, arithDeriv x = 71 :=
  absurd he (by decide)
private theorem exists_72 (he : Even 72) :
    ∃ x : ℕ, arithDeriv x = 72 :=
  ⟨335, by rw [show (335:ℕ) = 5*67 by norm_num, ad_semiprime (p := 5) (q := 67) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_73 (he : Even 73) :
    ∃ x : ℕ, arithDeriv x = 73 :=
  absurd he (by decide)
private theorem exists_74 (he : Even 74) :
    ∃ x : ℕ, arithDeriv x = 74 :=
  ⟨213, by rw [show (213:ℕ) = 3*71 by norm_num, ad_semiprime (p := 3) (q := 71) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_75 (he : Even 75) :
    ∃ x : ℕ, arithDeriv x = 75 :=
  absurd he (by decide)
private theorem exists_76 (he : Even 76) :
    ∃ x : ℕ, arithDeriv x = 76 :=
  ⟨219, by rw [show (219:ℕ) = 3*73 by norm_num, ad_semiprime (p := 3) (q := 73) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_77 (he : Even 77) :
    ∃ x : ℕ, arithDeriv x = 77 :=
  absurd he (by decide)
private theorem exists_78 (he : Even 78) :
    ∃ x : ℕ, arithDeriv x = 78 :=
  ⟨365, by rw [show (365:ℕ) = 5*73 by norm_num, ad_semiprime (p := 5) (q := 73) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_79 (he : Even 79) :
    ∃ x : ℕ, arithDeriv x = 79 :=
  absurd he (by decide)
private theorem exists_80 (he : Even 80) :
    ∃ x : ℕ, arithDeriv x = 80 :=
  ⟨511, by rw [show (511:ℕ) = 7*73 by norm_num, ad_semiprime (p := 7) (q := 73) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_81 (he : Even 81) :
    ∃ x : ℕ, arithDeriv x = 81 :=
  absurd he (by decide)
private theorem exists_82 (he : Even 82) :
    ∃ x : ℕ, arithDeriv x = 82 :=
  ⟨237, by rw [show (237:ℕ) = 3*79 by norm_num, ad_semiprime (p := 3) (q := 79) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_83 (he : Even 83) :
    ∃ x : ℕ, arithDeriv x = 83 :=
  absurd he (by decide)
private theorem exists_84 (he : Even 84) :
    ∃ x : ℕ, arithDeriv x = 84 :=
  ⟨395, by rw [show (395:ℕ) = 5*79 by norm_num, ad_semiprime (p := 5) (q := 79) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_85 (he : Even 85) :
    ∃ x : ℕ, arithDeriv x = 85 :=
  absurd he (by decide)
private theorem exists_86 (he : Even 86) :
    ∃ x : ℕ, arithDeriv x = 86 :=
  ⟨249, by rw [show (249:ℕ) = 3*83 by norm_num, ad_semiprime (p := 3) (q := 83) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_87 (he : Even 87) :
    ∃ x : ℕ, arithDeriv x = 87 :=
  absurd he (by decide)
private theorem exists_88 (he : Even 88) :
    ∃ x : ℕ, arithDeriv x = 88 :=
  ⟨415, by rw [show (415:ℕ) = 5*83 by norm_num, ad_semiprime (p := 5) (q := 83) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_89 (he : Even 89) :
    ∃ x : ℕ, arithDeriv x = 89 :=
  absurd he (by decide)
private theorem exists_90 (he : Even 90) :
    ∃ x : ℕ, arithDeriv x = 90 :=
  ⟨581, by rw [show (581:ℕ) = 7*83 by norm_num, ad_semiprime (p := 7) (q := 83) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_91 (he : Even 91) :
    ∃ x : ℕ, arithDeriv x = 91 :=
  absurd he (by decide)
private theorem exists_92 (he : Even 92) :
    ∃ x : ℕ, arithDeriv x = 92 :=
  ⟨267, by rw [show (267:ℕ) = 3*89 by norm_num, ad_semiprime (p := 3) (q := 89) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_93 (he : Even 93) :
    ∃ x : ℕ, arithDeriv x = 93 :=
  absurd he (by decide)
private theorem exists_94 (he : Even 94) :
    ∃ x : ℕ, arithDeriv x = 94 :=
  ⟨445, by rw [show (445:ℕ) = 5*89 by norm_num, ad_semiprime (p := 5) (q := 89) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_95 (he : Even 95) :
    ∃ x : ℕ, arithDeriv x = 95 :=
  absurd he (by decide)
private theorem exists_96 (he : Even 96) :
    ∃ x : ℕ, arithDeriv x = 96 :=
  ⟨623, by rw [show (623:ℕ) = 7*89 by norm_num, ad_semiprime (p := 7) (q := 89) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_97 (he : Even 97) :
    ∃ x : ℕ, arithDeriv x = 97 :=
  absurd he (by decide)
private theorem exists_98 (he : Even 98) :
    ∃ x : ℕ, arithDeriv x = 98 :=
  ⟨1501, by rw [show (1501:ℕ) = 19*79 by norm_num, ad_semiprime (p := 19) (q := 79) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_99 (he : Even 99) :
    ∃ x : ℕ, arithDeriv x = 99 :=
  absurd he (by decide)
private theorem exists_100 (he : Even 100) :
    ∃ x : ℕ, arithDeriv x = 100 :=
  ⟨291, by rw [show (291:ℕ) = 3*97 by norm_num, ad_semiprime (p := 3) (q := 97) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_101 (he : Even 101) :
    ∃ x : ℕ, arithDeriv x = 101 :=
  absurd he (by decide)
private theorem exists_102 (he : Even 102) :
    ∃ x : ℕ, arithDeriv x = 102 :=
  ⟨485, by rw [show (485:ℕ) = 5*97 by norm_num, ad_semiprime (p := 5) (q := 97) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_103 (he : Even 103) :
    ∃ x : ℕ, arithDeriv x = 103 :=
  absurd he (by decide)
private theorem exists_104 (he : Even 104) :
    ∃ x : ℕ, arithDeriv x = 104 :=
  ⟨303, by rw [show (303:ℕ) = 3*101 by norm_num, ad_semiprime (p := 3) (q := 101) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_105 (he : Even 105) :
    ∃ x : ℕ, arithDeriv x = 105 :=
  absurd he (by decide)
private theorem exists_106 (he : Even 106) :
    ∃ x : ℕ, arithDeriv x = 106 :=
  ⟨309, by rw [show (309:ℕ) = 3*103 by norm_num, ad_semiprime (p := 3) (q := 103) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_107 (he : Even 107) :
    ∃ x : ℕ, arithDeriv x = 107 :=
  absurd he (by decide)
private theorem exists_108 (he : Even 108) :
    ∃ x : ℕ, arithDeriv x = 108 :=
  ⟨515, by rw [show (515:ℕ) = 5*103 by norm_num, ad_semiprime (p := 5) (q := 103) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_109 (he : Even 109) :
    ∃ x : ℕ, arithDeriv x = 109 :=
  absurd he (by decide)
private theorem exists_110 (he : Even 110) :
    ∃ x : ℕ, arithDeriv x = 110 :=
  ⟨321, by rw [show (321:ℕ) = 3*107 by norm_num, ad_semiprime (p := 3) (q := 107) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_111 (he : Even 111) :
    ∃ x : ℕ, arithDeriv x = 111 :=
  absurd he (by decide)
private theorem exists_112 (he : Even 112) :
    ∃ x : ℕ, arithDeriv x = 112 :=
  ⟨327, by rw [show (327:ℕ) = 3*109 by norm_num, ad_semiprime (p := 3) (q := 109) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_113 (he : Even 113) :
    ∃ x : ℕ, arithDeriv x = 113 :=
  absurd he (by decide)
private theorem exists_114 (he : Even 114) :
    ∃ x : ℕ, arithDeriv x = 114 :=
  ⟨545, by rw [show (545:ℕ) = 5*109 by norm_num, ad_semiprime (p := 5) (q := 109) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_115 (he : Even 115) :
    ∃ x : ℕ, arithDeriv x = 115 :=
  absurd he (by decide)
private theorem exists_116 (he : Even 116) :
    ∃ x : ℕ, arithDeriv x = 116 :=
  ⟨339, by rw [show (339:ℕ) = 3*113 by norm_num, ad_semiprime (p := 3) (q := 113) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_117 (he : Even 117) :
    ∃ x : ℕ, arithDeriv x = 117 :=
  absurd he (by decide)
private theorem exists_118 (he : Even 118) :
    ∃ x : ℕ, arithDeriv x = 118 :=
  ⟨565, by rw [show (565:ℕ) = 5*113 by norm_num, ad_semiprime (p := 5) (q := 113) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_119 (he : Even 119) :
    ∃ x : ℕ, arithDeriv x = 119 :=
  absurd he (by decide)
private theorem exists_120 (he : Even 120) :
    ∃ x : ℕ, arithDeriv x = 120 :=
  ⟨791, by rw [show (791:ℕ) = 7*113 by norm_num, ad_semiprime (p := 7) (q := 113) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_121 (he : Even 121) :
    ∃ x : ℕ, arithDeriv x = 121 :=
  absurd he (by decide)
private theorem exists_122 (he : Even 122) :
    ∃ x : ℕ, arithDeriv x = 122 :=
  ⟨1417, by rw [show (1417:ℕ) = 13*109 by norm_num, ad_semiprime (p := 13) (q := 109) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_123 (he : Even 123) :
    ∃ x : ℕ, arithDeriv x = 123 :=
  absurd he (by decide)
private theorem exists_124 (he : Even 124) :
    ∃ x : ℕ, arithDeriv x = 124 :=
  ⟨1243, by rw [show (1243:ℕ) = 11*113 by norm_num, ad_semiprime (p := 11) (q := 113) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_125 (he : Even 125) :
    ∃ x : ℕ, arithDeriv x = 125 :=
  absurd he (by decide)
private theorem exists_126 (he : Even 126) :
    ∃ x : ℕ, arithDeriv x = 126 :=
  ⟨1469, by rw [show (1469:ℕ) = 13*113 by norm_num, ad_semiprime (p := 13) (q := 113) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_127 (he : Even 127) :
    ∃ x : ℕ, arithDeriv x = 127 :=
  absurd he (by decide)
private theorem exists_128 (he : Even 128) :
    ∃ x : ℕ, arithDeriv x = 128 :=
  ⟨2071, by rw [show (2071:ℕ) = 19*109 by norm_num, ad_semiprime (p := 19) (q := 109) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_129 (he : Even 129) :
    ∃ x : ℕ, arithDeriv x = 129 :=
  absurd he (by decide)
private theorem exists_130 (he : Even 130) :
    ∃ x : ℕ, arithDeriv x = 130 :=
  ⟨381, by rw [show (381:ℕ) = 3*127 by norm_num, ad_semiprime (p := 3) (q := 127) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_131 (he : Even 131) :
    ∃ x : ℕ, arithDeriv x = 131 :=
  absurd he (by decide)
private theorem exists_132 (he : Even 132) :
    ∃ x : ℕ, arithDeriv x = 132 :=
  ⟨635, by rw [show (635:ℕ) = 5*127 by norm_num, ad_semiprime (p := 5) (q := 127) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_133 (he : Even 133) :
    ∃ x : ℕ, arithDeriv x = 133 :=
  absurd he (by decide)
private theorem exists_134 (he : Even 134) :
    ∃ x : ℕ, arithDeriv x = 134 :=
  ⟨393, by rw [show (393:ℕ) = 3*131 by norm_num, ad_semiprime (p := 3) (q := 131) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_135 (he : Even 135) :
    ∃ x : ℕ, arithDeriv x = 135 :=
  absurd he (by decide)
private theorem exists_136 (he : Even 136) :
    ∃ x : ℕ, arithDeriv x = 136 :=
  ⟨655, by rw [show (655:ℕ) = 5*131 by norm_num, ad_semiprime (p := 5) (q := 131) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_137 (he : Even 137) :
    ∃ x : ℕ, arithDeriv x = 137 :=
  absurd he (by decide)
private theorem exists_138 (he : Even 138) :
    ∃ x : ℕ, arithDeriv x = 138 :=
  ⟨917, by rw [show (917:ℕ) = 7*131 by norm_num, ad_semiprime (p := 7) (q := 131) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_139 (he : Even 139) :
    ∃ x : ℕ, arithDeriv x = 139 :=
  absurd he (by decide)
private theorem exists_140 (he : Even 140) :
    ∃ x : ℕ, arithDeriv x = 140 :=
  ⟨411, by rw [show (411:ℕ) = 3*137 by norm_num, ad_semiprime (p := 3) (q := 137) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_141 (he : Even 141) :
    ∃ x : ℕ, arithDeriv x = 141 :=
  absurd he (by decide)
private theorem exists_142 (he : Even 142) :
    ∃ x : ℕ, arithDeriv x = 142 :=
  ⟨417, by rw [show (417:ℕ) = 3*139 by norm_num, ad_semiprime (p := 3) (q := 139) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_143 (he : Even 143) :
    ∃ x : ℕ, arithDeriv x = 143 :=
  absurd he (by decide)
private theorem exists_144 (he : Even 144) :
    ∃ x : ℕ, arithDeriv x = 144 :=
  ⟨695, by rw [show (695:ℕ) = 5*139 by norm_num, ad_semiprime (p := 5) (q := 139) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_145 (he : Even 145) :
    ∃ x : ℕ, arithDeriv x = 145 :=
  absurd he (by decide)
private theorem exists_146 (he : Even 146) :
    ∃ x : ℕ, arithDeriv x = 146 :=
  ⟨973, by rw [show (973:ℕ) = 7*139 by norm_num, ad_semiprime (p := 7) (q := 139) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_147 (he : Even 147) :
    ∃ x : ℕ, arithDeriv x = 147 :=
  absurd he (by decide)
private theorem exists_148 (he : Even 148) :
    ∃ x : ℕ, arithDeriv x = 148 :=
  ⟨1507, by rw [show (1507:ℕ) = 11*137 by norm_num, ad_semiprime (p := 11) (q := 137) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_149 (he : Even 149) :
    ∃ x : ℕ, arithDeriv x = 149 :=
  absurd he (by decide)
private theorem exists_150 (he : Even 150) :
    ∃ x : ℕ, arithDeriv x = 150 :=
  ⟨1529, by rw [show (1529:ℕ) = 11*139 by norm_num, ad_semiprime (p := 11) (q := 139) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_151 (he : Even 151) :
    ∃ x : ℕ, arithDeriv x = 151 :=
  absurd he (by decide)
private theorem exists_152 (he : Even 152) :
    ∃ x : ℕ, arithDeriv x = 152 :=
  ⟨447, by rw [show (447:ℕ) = 3*149 by norm_num, ad_semiprime (p := 3) (q := 149) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_153 (he : Even 153) :
    ∃ x : ℕ, arithDeriv x = 153 :=
  absurd he (by decide)
private theorem exists_154 (he : Even 154) :
    ∃ x : ℕ, arithDeriv x = 154 :=
  ⟨453, by rw [show (453:ℕ) = 3*151 by norm_num, ad_semiprime (p := 3) (q := 151) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_155 (he : Even 155) :
    ∃ x : ℕ, arithDeriv x = 155 :=
  absurd he (by decide)
private theorem exists_156 (he : Even 156) :
    ∃ x : ℕ, arithDeriv x = 156 :=
  ⟨755, by rw [show (755:ℕ) = 5*151 by norm_num, ad_semiprime (p := 5) (q := 151) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_157 (he : Even 157) :
    ∃ x : ℕ, arithDeriv x = 157 :=
  absurd he (by decide)
private theorem exists_158 (he : Even 158) :
    ∃ x : ℕ, arithDeriv x = 158 :=
  ⟨1057, by rw [show (1057:ℕ) = 7*151 by norm_num, ad_semiprime (p := 7) (q := 151) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_159 (he : Even 159) :
    ∃ x : ℕ, arithDeriv x = 159 :=
  absurd he (by decide)
private theorem exists_160 (he : Even 160) :
    ∃ x : ℕ, arithDeriv x = 160 :=
  ⟨471, by rw [show (471:ℕ) = 3*157 by norm_num, ad_semiprime (p := 3) (q := 157) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_161 (he : Even 161) :
    ∃ x : ℕ, arithDeriv x = 161 :=
  absurd he (by decide)
private theorem exists_162 (he : Even 162) :
    ∃ x : ℕ, arithDeriv x = 162 :=
  ⟨785, by rw [show (785:ℕ) = 5*157 by norm_num, ad_semiprime (p := 5) (q := 157) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_block_13_32 (k : ℕ) (hlo : 13 ≤ k) (hhi : k ≤ 32) (he : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
  · exact exists_13 he
  · exact exists_14 he
  · exact exists_15 he
  · exact exists_16 he
  · exact exists_17 he
  · exact exists_18 he
  · exact exists_19 he
  · exact exists_20 he
  · exact exists_21 he
  · exact exists_22 he
  · exact exists_23 he
  · exact exists_24 he
  · exact exists_25 he
  · exact exists_26 he
  · exact exists_27 he
  · exact exists_28 he
  · exact exists_29 he
  · exact exists_30 he
  · exact exists_31 he
  · exact exists_32 he
private theorem exists_block_33_52 (k : ℕ) (hlo : 33 ≤ k) (hhi : k ≤ 52) (he : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
  · exact exists_33 he
  · exact exists_34 he
  · exact exists_35 he
  · exact exists_36 he
  · exact exists_37 he
  · exact exists_38 he
  · exact exists_39 he
  · exact exists_40 he
  · exact exists_41 he
  · exact exists_42 he
  · exact exists_43 he
  · exact exists_44 he
  · exact exists_45 he
  · exact exists_46 he
  · exact exists_47 he
  · exact exists_48 he
  · exact exists_49 he
  · exact exists_50 he
  · exact exists_51 he
  · exact exists_52 he
private theorem exists_block_53_72 (k : ℕ) (hlo : 53 ≤ k) (hhi : k ≤ 72) (he : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
  · exact exists_53 he
  · exact exists_54 he
  · exact exists_55 he
  · exact exists_56 he
  · exact exists_57 he
  · exact exists_58 he
  · exact exists_59 he
  · exact exists_60 he
  · exact exists_61 he
  · exact exists_62 he
  · exact exists_63 he
  · exact exists_64 he
  · exact exists_65 he
  · exact exists_66 he
  · exact exists_67 he
  · exact exists_68 he
  · exact exists_69 he
  · exact exists_70 he
  · exact exists_71 he
  · exact exists_72 he
private theorem exists_block_73_92 (k : ℕ) (hlo : 73 ≤ k) (hhi : k ≤ 92) (he : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
  · exact exists_73 he
  · exact exists_74 he
  · exact exists_75 he
  · exact exists_76 he
  · exact exists_77 he
  · exact exists_78 he
  · exact exists_79 he
  · exact exists_80 he
  · exact exists_81 he
  · exact exists_82 he
  · exact exists_83 he
  · exact exists_84 he
  · exact exists_85 he
  · exact exists_86 he
  · exact exists_87 he
  · exact exists_88 he
  · exact exists_89 he
  · exact exists_90 he
  · exact exists_91 he
  · exact exists_92 he
private theorem exists_block_93_112 (k : ℕ) (hlo : 93 ≤ k) (hhi : k ≤ 112) (he : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
  · exact exists_93 he
  · exact exists_94 he
  · exact exists_95 he
  · exact exists_96 he
  · exact exists_97 he
  · exact exists_98 he
  · exact exists_99 he
  · exact exists_100 he
  · exact exists_101 he
  · exact exists_102 he
  · exact exists_103 he
  · exact exists_104 he
  · exact exists_105 he
  · exact exists_106 he
  · exact exists_107 he
  · exact exists_108 he
  · exact exists_109 he
  · exact exists_110 he
  · exact exists_111 he
  · exact exists_112 he
private theorem exists_block_113_132 (k : ℕ) (hlo : 113 ≤ k) (hhi : k ≤ 132) (he : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
  · exact exists_113 he
  · exact exists_114 he
  · exact exists_115 he
  · exact exists_116 he
  · exact exists_117 he
  · exact exists_118 he
  · exact exists_119 he
  · exact exists_120 he
  · exact exists_121 he
  · exact exists_122 he
  · exact exists_123 he
  · exact exists_124 he
  · exact exists_125 he
  · exact exists_126 he
  · exact exists_127 he
  · exact exists_128 he
  · exact exists_129 he
  · exact exists_130 he
  · exact exists_131 he
  · exact exists_132 he
private theorem exists_block_133_152 (k : ℕ) (hlo : 133 ≤ k) (hhi : k ≤ 152) (he : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
  · exact exists_133 he
  · exact exists_134 he
  · exact exists_135 he
  · exact exists_136 he
  · exact exists_137 he
  · exact exists_138 he
  · exact exists_139 he
  · exact exists_140 he
  · exact exists_141 he
  · exact exists_142 he
  · exact exists_143 he
  · exact exists_144 he
  · exact exists_145 he
  · exact exists_146 he
  · exact exists_147 he
  · exact exists_148 he
  · exact exists_149 he
  · exact exists_150 he
  · exact exists_151 he
  · exact exists_152 he
private theorem exists_block_153_162 (k : ℕ) (hlo : 153 ≤ k) (hhi : k ≤ 162) (he : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
  · exact exists_153 he
  · exact exists_154 he
  · exact exists_155 he
  · exact exists_156 he
  · exact exists_157 he
  · exact exists_158 he
  · exact exists_159 he
  · exact exists_160 he
  · exact exists_161 he
  · exact exists_162 he

private theorem exists_of_range (k : ℕ) (hn : 12 < k) (hN : k ≤ 162) (he : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  rcases Nat.lt_or_ge k 33 with h33 | h33
  · exact exists_block_13_32 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h33) he
  rcases Nat.lt_or_ge k 53 with h53 | h53
  · exact exists_block_33_52 k h33 (Nat.lt_succ_iff.mp h53) he
  rcases Nat.lt_or_ge k 73 with h73 | h73
  · exact exists_block_53_72 k h53 (Nat.lt_succ_iff.mp h73) he
  rcases Nat.lt_or_ge k 93 with h93 | h93
  · exact exists_block_73_92 k h73 (Nat.lt_succ_iff.mp h93) he
  rcases Nat.lt_or_ge k 113 with h113 | h113
  · exact exists_block_93_112 k h93 (Nat.lt_succ_iff.mp h113) he
  rcases Nat.lt_or_ge k 133 with h133 | h133
  · exact exists_block_113_132 k h113 (Nat.lt_succ_iff.mp h133) he
  rcases Nat.lt_or_ge k 153 with h153 | h153
  · exact exists_block_133_152 k h133 (Nat.lt_succ_iff.mp h153) he
  exact exists_block_153_162 k h153 hN he

def H1 : Prop :=
  ∀ k : ℕ, 12 < k → k ≤ 162 → Even k →
    ∃ x : ℕ, arithDeriv x = k

def H2 : Prop :=
  ∀ k : ℕ, 162 < k → Even k →
    ∃ x : ℕ, arithDeriv x = k

theorem H1_holds : H1 := by
  intro k hn hN he
  exact exists_of_range k hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a098700_R1.H2 := by
  intro h1 h2 k hn he
  rcases Nat.lt_or_ge 162 k with h | h
  · exact h2 k h he
  · exact h1 k hn h he

end OMA.R_oeis_a098700_R1_H2_R1
