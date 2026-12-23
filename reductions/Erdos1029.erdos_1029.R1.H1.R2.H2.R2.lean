import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R2

/-!
# Reduction of `Erdos1029.erdos_1029.R1.H1.R2.H2` Discharging `a = 0` and Splitting `a = 1` vs `a >= 2`

Discharges the vacuous case `a = 0` unconditionally via the empty graph `N = 0, q = 0`, and splits
the remaining positive multipliers into the threshold case `a = 1` (`n = k * 2^(k/2)`) and
arbitrary multipliers `2 ≤ a`.
-/

open SimpleGraph

namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2

/-- Threshold probabilistic-alteration lower bound (`a = 1`, `n = k * 2^(2*s)`). -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := k * 2 ^ (2 * s)
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (ℋ : Finset (Finset (Fin N))) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 ∧
      (∀ S ∈ ℋ, S.card = k) ∧
      (∀ S : Finset (Fin N), (G.IsNClique k S ∨ Gᶜ.IsNClique k S) → S ∈ ℋ) ∧
      (n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k

/-- Superlinear-constant probabilistic-alteration lower bound (`2 ≤ a`). -/
def H2 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (ℋ : Finset (Finset (Fin N))) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 ∧
      (∀ S ∈ ℋ, S.card = k) ∧
      (∀ S : Finset (Fin N), (G.IsNClique k S ∨ Gᶜ.IsNClique k S) → S ∈ ℋ) ∧
      (n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H1_R2.H2 := by
  intro h1 h2 a
  rcases a with _ | _ | a'
  · refine ⟨1, fun s hs => ?_⟩
    refine ⟨0, ⊥, ∅, 0, le_rfl, zero_le_one, by simp, ?_, by simp⟩
    intro S hS
    have hcard : S.card = 2 * (2 * s) := by
      rcases hS with h | h <;> exact h.card_eq
    have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Subsingleton.elim S ∅)
    omega
  · simpa only [H1, zero_add, one_mul] using h1
  · exact h2 (a' + 2) (by omega)

end OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2
