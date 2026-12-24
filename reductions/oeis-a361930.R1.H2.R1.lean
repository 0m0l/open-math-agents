import OMAReductions.R_oeis_a361930_R1
import Mathlib

/-
  Every prime P with 100 < P ≤ 150 has primes p, q, r with p + q^2 + r^3 = P^4, by explicit witnesses.
  The leftover is every prime P > 150.
-/

namespace OMA.R_oeis_a361930_R1_H2_R1

private theorem exists_101 (hP : Nat.Prime 101) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 101 ^ 4 :=
  by exact ⟨1669, 1487, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hP : Nat.Prime 102) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 102 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_103 (hP : Nat.Prime 103) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 103 ^ 4 :=
  by exact ⟨21001, 1621, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hP : Nat.Prime 104) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 104 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_105 (hP : Nat.Prime 105) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 105 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_106 (hP : Nat.Prime 106) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 106 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_107 (hP : Nat.Prime 107) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 107 ^ 4 :=
  by exact ⟨87313, 1931, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hP : Nat.Prime 108) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 108 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_109 (hP : Nat.Prime 109) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 109 ^ 4 :=
  by exact ⟨62563, 3037, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hP : Nat.Prime 110) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 110 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_111 (hP : Nat.Prime 111) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 111 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_112 (hP : Nat.Prime 112) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 112 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_113 (hP : Nat.Prime 113) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 113 ^ 4 :=
  by exact ⟨37019, 2161, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hP : Nat.Prime 114) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 114 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_115 (hP : Nat.Prime 115) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 115 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_116 (hP : Nat.Prime 116) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 116 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_117 (hP : Nat.Prime 117) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 117 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_118 (hP : Nat.Prime 118) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 118 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_119 (hP : Nat.Prime 119) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 119 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_120 (hP : Nat.Prime 120) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 120 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_121 (hP : Nat.Prime 121) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 121 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_122 (hP : Nat.Prime 122) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 122 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_123 (hP : Nat.Prime 123) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 123 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_124 (hP : Nat.Prime 124) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 124 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_125 (hP : Nat.Prime 125) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 125 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_126 (hP : Nat.Prime 126) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 126 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_127 (hP : Nat.Prime 127) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 127 ^ 4 :=
  by exact ⟨90089, 2969, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hP : Nat.Prime 128) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 128 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_129 (hP : Nat.Prime 129) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 129 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_130 (hP : Nat.Prime 130) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 130 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_131 (hP : Nat.Prime 131) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 131 ^ 4 :=
  by exact ⟨16451, 2383, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hP : Nat.Prime 132) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 132 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_133 (hP : Nat.Prime 133) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 133 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_134 (hP : Nat.Prime 134) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 134 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_135 (hP : Nat.Prime 135) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 135 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_136 (hP : Nat.Prime 136) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 136 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_137 (hP : Nat.Prime 137) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 137 ^ 4 :=
  by exact ⟨61211, 7963, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hP : Nat.Prime 138) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 138 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_139 (hP : Nat.Prime 139) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 139 ^ 4 :=
  by exact ⟨21001, 1259, 719, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hP : Nat.Prime 140) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 140 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_141 (hP : Nat.Prime 141) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 141 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_142 (hP : Nat.Prime 142) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 142 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_143 (hP : Nat.Prime 143) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 143 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_144 (hP : Nat.Prime 144) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 144 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_145 (hP : Nat.Prime 145) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 145 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_146 (hP : Nat.Prime 146) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 146 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_147 (hP : Nat.Prime 147) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 147 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_148 (hP : Nat.Prime 148) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 148 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_149 (hP : Nat.Prime 149) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 149 ^ 4 :=
  by exact ⟨109517, 2309, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hP : Nat.Prime 150) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = 150 ^ 4 :=
  by exfalso; revert hP; norm_num
private theorem exists_block_101_120 (P : ℕ) (hlo : 101 ≤ P) (hhi : P ≤ 120) (hP : Nat.Prime P) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4 := by
  interval_cases P
  · exact exists_101 hP
  · exact exists_102 hP
  · exact exists_103 hP
  · exact exists_104 hP
  · exact exists_105 hP
  · exact exists_106 hP
  · exact exists_107 hP
  · exact exists_108 hP
  · exact exists_109 hP
  · exact exists_110 hP
  · exact exists_111 hP
  · exact exists_112 hP
  · exact exists_113 hP
  · exact exists_114 hP
  · exact exists_115 hP
  · exact exists_116 hP
  · exact exists_117 hP
  · exact exists_118 hP
  · exact exists_119 hP
  · exact exists_120 hP
private theorem exists_block_121_140 (P : ℕ) (hlo : 121 ≤ P) (hhi : P ≤ 140) (hP : Nat.Prime P) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4 := by
  interval_cases P
  · exact exists_121 hP
  · exact exists_122 hP
  · exact exists_123 hP
  · exact exists_124 hP
  · exact exists_125 hP
  · exact exists_126 hP
  · exact exists_127 hP
  · exact exists_128 hP
  · exact exists_129 hP
  · exact exists_130 hP
  · exact exists_131 hP
  · exact exists_132 hP
  · exact exists_133 hP
  · exact exists_134 hP
  · exact exists_135 hP
  · exact exists_136 hP
  · exact exists_137 hP
  · exact exists_138 hP
  · exact exists_139 hP
  · exact exists_140 hP
private theorem exists_block_141_150 (P : ℕ) (hlo : 141 ≤ P) (hhi : P ≤ 150) (hP : Nat.Prime P) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4 := by
  interval_cases P
  · exact exists_141 hP
  · exact exists_142 hP
  · exact exists_143 hP
  · exact exists_144 hP
  · exact exists_145 hP
  · exact exists_146 hP
  · exact exists_147 hP
  · exact exists_148 hP
  · exact exists_149 hP
  · exact exists_150 hP

private theorem exists_of_range (P : ℕ) (hn : 100 < P) (hN : P ≤ 150) (hP : Nat.Prime P) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4 := by
  rcases Nat.lt_or_ge P 121 with h121 | h121
  · exact exists_block_101_120 P (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h121) hP
  rcases Nat.lt_or_ge P 141 with h141 | h141
  · exact exists_block_121_140 P h121 (Nat.lt_succ_iff.mp h141) hP
  exact exists_block_141_150 P h141 hN hP

def H1 : Prop :=
  ∀ P : ℕ, 100 < P → P ≤ 150 → Nat.Prime P → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4

def H2 : Prop :=
  ∀ P : ℕ, 150 < P → P.Prime → 5 ≤ P → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4

theorem H1_holds : H1 := by
  intro P hn hN hP
  exact exists_of_range P hn hN hP

theorem main : H1 → H2 → OMA.R_oeis_a361930_R1.H2 := by
  intro h1 h2 P h100 hP h5
  rcases Nat.lt_or_ge 150 P with h | h
  · exact h2 P h hP h5
  · exact h1 P h100 h hP

end OMA.R_oeis_a361930_R1_H2_R1
