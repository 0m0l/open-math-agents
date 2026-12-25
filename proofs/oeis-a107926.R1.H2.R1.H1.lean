import OMAReductions.R_oeis_a107926_R1_H2_R1
import Mathlib

open OMA.S_oeis_a107926

private def Adm (i c : ℕ) : Prop :=
  i ≤ c ∧ (c - i).Prime ∧ (c + i).Prime ∧ ∀ m < i, ¬ ((c - m).Prime ∧ (c + m).Prime)

private instance (i c : ℕ) : Decidable (Adm i c) := by
  unfold Adm
  infer_instance

private lemma solve_center (i c₀ : ℕ) (hc₀ : Adm i c₀) (hmin : ∀ c < c₀, ¬ Adm i c)
    (h5 : 5 ≤ c₀ - i) :
    ∃ c, c ∈ {c : ℕ | i ≤ c ∧ (c - i).Prime ∧ (c + i).Prime ∧
      ∀ m < i, ¬ ((c - m).Prime ∧ (c + m).Prime)} ∧ 5 ≤ center i - i := by
  let S : Set ℕ := {c : ℕ | i ≤ c ∧ (c - i).Prime ∧ (c + i).Prime ∧
    ∀ m < i, ¬ ((c - m).Prime ∧ (c + m).Prime)}
  have hc₀S : c₀ ∈ S := hc₀
  have heq : center i = c₀ := by
    change sInf S = c₀
    apply le_antisymm (Nat.sInf_le hc₀S)
    by_contra! hlt
    exact hmin (sInf S) hlt (Nat.sInf_mem ⟨c₀, hc₀S⟩)
  exact ⟨c₀, hc₀S, by simpa [heq] using h5⟩

theorem OMA.solution : OMA.R_oeis_a107926_R1_H2_R1.H1 := by
  intro i hge hle
  rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl
  · exact solve_center 2 9 (by decide) (by decide) (by decide)
  · exact solve_center 3 8 (by decide) (by decide) (by decide)
  · exact solve_center 4 27 (by decide) (by decide) (by decide)
  · exact solve_center 5 24 (by decide) (by decide) (by decide)
