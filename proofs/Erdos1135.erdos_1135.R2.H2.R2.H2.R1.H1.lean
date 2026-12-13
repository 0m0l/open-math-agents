import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1

-- Step Erdos1135.erdos_1135.R2.H2.R2.H2.R1.H1
-- Credit: @shingokmg
-- Method: for each s in [135, 305] off the list, K s = ⌊s·log₂3⌋ + 1 satisfies
-- 2^(K s - 1) ≤ 3^s (so 3^s < 2^k forces K s ≤ k) and 6145^s < 2^(K s)·2048^s;
-- both facts are checked by the kernel over the whole range.

namespace OMA.P_Erdos1135_R2_H2_R2_H2_R1_H1

def K (s : ℕ) : ℕ := s * 158496250 / 100000000 + 1

def good (s : ℕ) : Bool :=
  s ∈ ([135, 147, 188, 200, 229, 241, 253, 270, 282, 294] : List ℕ) ||
    (decide (2 ^ (K s - 1) ≤ 3 ^ s) && decide (6145 ^ s < 2 ^ K s * 2048 ^ s))

lemma table : (List.range 171).all (fun i => good (i + 135)) = true := by decide +kernel

end OMA.P_Erdos1135_R2_H2_R2_H2_R1_H1

open OMA.P_Erdos1135_R2_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1.H1 := by
  intro k s h1 h2 hnot h3 h4
  have hg := List.all_eq_true.mp table (s - 135) (List.mem_range.mpr (by omega))
  rw [show s - 135 + 135 = s by omega] at hg
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
  rcases hg with hl | ⟨ha, hb⟩
  · exact hnot hl
  · have hlt : K s - 1 < k := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt ha h3)
    have hle : 2 ^ K s ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul_right (2048 ^ s) hle
    omega
