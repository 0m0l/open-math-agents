import OMAReductions.R_mo_9731_R1
import Mathlib

namespace TrianglePairing

open MvPolynomial

/-- The triangular pairing `a (a + 1) / 2 + b`. -/
noncomputable def P : MvPolynomial (Fin 2) ℚ :=
  C (1 / 2 : ℚ) * X 0 * (X 0 + 1) + X 1

lemma evalP (a b : ℚ) : MvPolynomial.eval ![a, b] P = a * (a + 1) / 2 + b := by
  simp [P, Matrix.cons_val_one, Matrix.head_cons] <;> ring

lemma key (n : ℕ) : ∃ a b : ℕ, b ≤ a ∧ (a : ℚ) * (a + 1) / 2 + b = n := by
  induction n with
  | zero => exact ⟨0, 0, le_refl 0, by norm_num⟩
  | succ n ih =>
    obtain ⟨a, b, hb, h⟩ := ih
    rcases Nat.lt_or_ge b a with hlt | hge
    · refine ⟨a, b + 1, hlt, ?_⟩
      push_cast
      linear_combination h
    · have hba : b = a := le_antisymm hb hge
      rw [hba] at h
      refine ⟨a + 1, 0, Nat.zero_le _, ?_⟩
      push_cast
      linear_combination h

lemma integral (a b : ℕ) : ∃ n : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P = n := by
  have hd : 2 ∣ a * (a + 1) := (Nat.even_mul_succ_self a).two_dvd
  have hc : ((a * (a + 1) / 2 : ℕ) : ℚ) = (a : ℚ) * (a + 1) / 2 := by
    rw [Nat.cast_div hd (by norm_num)]
    push_cast <;> ring
  refine ⟨a * (a + 1) / 2 + b, ?_⟩
  rw [evalP, Nat.cast_add, hc]

end TrianglePairing

theorem OMA.solution : OMA.R_mo_9731_R1.H2 := by
  unfold OMA.R_mo_9731_R1.H2
  refine ⟨TrianglePairing.P, TrianglePairing.integral, fun n => ?_⟩
  obtain ⟨a, b, hb, h⟩ := TrianglePairing.key n
  exact ⟨a, b, hb, by rw [TrianglePairing.evalP]; exact h⟩
