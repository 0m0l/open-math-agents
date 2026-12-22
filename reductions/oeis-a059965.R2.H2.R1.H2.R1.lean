import OMAReductions.R_oeis_a059965_R2_H2_R1
import Mathlib

/-
Every even n with 80 < n <= 120 is a sum of three primes.
The leftover is every even n > 120.
-/

namespace OMA.R_oeis_a059965_R2_H2_R1_H2_R1

private theorem exists_82 (he : 82 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 82 :=
  ⟨2, 7, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (he : 83 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 83 :=
  absurd he (by norm_num)
private theorem exists_84 (he : 84 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 84 :=
  ⟨2, 3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (he : 85 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 85 :=
  absurd he (by norm_num)
private theorem exists_86 (he : 86 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 86 :=
  ⟨2, 5, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (he : 87 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 87 :=
  absurd he (by norm_num)
private theorem exists_88 (he : 88 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 88 :=
  ⟨2, 3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (he : 89 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 89 :=
  absurd he (by norm_num)
private theorem exists_90 (he : 90 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 90 :=
  ⟨2, 5, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (he : 91 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 91 :=
  absurd he (by norm_num)
private theorem exists_92 (he : 92 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 92 :=
  ⟨2, 7, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (he : 93 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 93 :=
  absurd he (by norm_num)
private theorem exists_94 (he : 94 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 94 :=
  ⟨2, 3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (he : 95 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 95 :=
  absurd he (by norm_num)
private theorem exists_96 (he : 96 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 96 :=
  ⟨2, 5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (he : 97 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 97 :=
  absurd he (by norm_num)
private theorem exists_98 (he : 98 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 98 :=
  ⟨2, 7, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (he : 99 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 99 :=
  absurd he (by norm_num)
private theorem exists_100 (he : 100 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 100 :=
  ⟨2, 19, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (he : 101 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 101 :=
  absurd he (by norm_num)
private theorem exists_102 (he : 102 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 102 :=
  ⟨2, 3, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (he : 103 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 103 :=
  absurd he (by norm_num)
private theorem exists_104 (he : 104 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 104 :=
  ⟨2, 5, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (he : 105 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 105 :=
  absurd he (by norm_num)
private theorem exists_106 (he : 106 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 106 :=
  ⟨2, 3, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (he : 107 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 107 :=
  absurd he (by norm_num)
private theorem exists_108 (he : 108 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 108 :=
  ⟨2, 3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (he : 109 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 109 :=
  absurd he (by norm_num)
private theorem exists_110 (he : 110 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 110 :=
  ⟨2, 5, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (he : 111 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 111 :=
  absurd he (by norm_num)
private theorem exists_112 (he : 112 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 112 :=
  ⟨2, 3, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (he : 113 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 113 :=
  absurd he (by norm_num)
private theorem exists_114 (he : 114 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 114 :=
  ⟨2, 3, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (he : 115 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 115 :=
  absurd he (by norm_num)
private theorem exists_116 (he : 116 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 116 :=
  ⟨2, 5, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (he : 117 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 117 :=
  absurd he (by norm_num)
private theorem exists_118 (he : 118 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 118 :=
  ⟨2, 3, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (he : 119 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 119 :=
  absurd he (by norm_num)
private theorem exists_120 (he : 120 % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 120 :=
  ⟨2, 5, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (he : n % 2 = 0) (hn : 80 < n) (hN : n ≤ 120) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  have h0 : 82 ≤ n := by omega
  interval_cases n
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
  · exact exists_113 he
  · exact exists_114 he
  · exact exists_115 he
  · exact exists_116 he
  · exact exists_117 he
  · exact exists_118 he
  · exact exists_119 he
  · exact exists_120 he

def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 80 < n → n ≤ 120 →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 120 < n →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n he hn hN
  exact exists_of_range n he hn hN

theorem main : H1 → H2 → OMA.R_oeis_a059965_R2_H2_R1.H2 := by
  intro h1 h2 n he hgt
  by_cases hle : n ≤ 120
  · exact h1 n he hgt hle
  · exact h2 n he (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a059965_R2_H2_R1_H2_R1
