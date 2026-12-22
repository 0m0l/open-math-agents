import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-!
Reduce the spatial count to maxima on one ranked sheet of vertical critical
points. The rank counts earlier critical points along an oriented line.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6

open Arxiv.«2607.27197»
open scoped BigOperators InnerProductSpace

/-- A finite Morse sample transfers, up to a linear factor, to one ranked sheet
for a nonneutral configuration with the same number of sites. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
      ∃ (q' : Fin n → ℝ) (a' : Fin n → EuclideanSpace ℝ (Fin 3)) (e : EuclideanSpace ℝ (Fin 3)) (k : ℕ),
        Function.Injective a' ∧ (∀ j, q' j ≠ 0) ∧ (∑ j, q' j) ≠ 0 ∧
        (∀ x ∈ equilibria q' a', HasNondegenerateHessianAt (potential q' a') x) ∧
        ‖e‖ = 1 ∧ k < 2 * n ∧
        (T.card : ℕ∞) ≤ ((32 * n : ℕ) : ℕ∞) *
          ({x ∈ equilibria q' a' |
            let h (s : ℝ) := potential q' a' (x + s • e)
            ‖e‖ = 1 ∧
            (∀ s : ℝ, x + s • e ∉ Set.range a') ∧
            (∀ s : ℝ, deriv h s = 0 → deriv (deriv h) s ≠ 0) ∧
            ({s : ℝ | s < 0 ∧ deriv h s = 0}).encard = k ∧
            0 < deriv (deriv h) 0 ∧
            ∃ (r : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ), 0 < r ∧ g 0 = 0 ∧
              ContinuousOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r ∩
                  {y : EuclideanSpace ℝ (Fin 3) | ⟪e, y⟫_ℝ = 0}) ∧
              ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < r → ⟪e, y⟫_ℝ = 0 →
                x + y + g y • e ∉ Set.range a' ∧
                deriv (fun s : ℝ => potential q' a' (x + y + s • e)) (g y) = 0 ∧
                (y ≠ 0 → potential q' a' (x + y + g y • e) < potential q' a' x)}).encard

/-- Bound the maxima on one ranked vertically minimizing sheet. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    ∀ (e : EuclideanSpace ℝ (Fin 3)) (k : ℕ), ‖e‖ = 1 → k < 2 * n →
      ({x ∈ equilibria q a |
        let h (s : ℝ) := potential q a (x + s • e)
        ‖e‖ = 1 ∧
        (∀ s : ℝ, x + s • e ∉ Set.range a) ∧
        (∀ s : ℝ, deriv h s = 0 → deriv (deriv h) s ≠ 0) ∧
        ({s : ℝ | s < 0 ∧ deriv h s = 0}).encard = k ∧
        0 < deriv (deriv h) 0 ∧
        ∃ (r : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ), 0 < r ∧ g 0 = 0 ∧
          ContinuousOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r ∩
                  {y : EuclideanSpace ℝ (Fin 3) | ⟪e, y⟫_ℝ = 0}) ∧
          ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < r → ⟪e, y⟫_ℝ = 0 →
            x + y + g y • e ∉ Set.range a ∧
            deriv (fun s : ℝ => potential q a (x + y + s • e)) (g y) = 0 ∧
            (y ≠ 0 → potential q a (x + y + g y • e) < potential q a x)}).encard ≤ (C * n ^ d : ℕ)

theorem main : H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  rintro hTransfer ⟨C, d, hRanked⟩
  refine ⟨32 * C, 1 + d, ?_⟩
  intro n hn q a ha hq hmorse
  let M : ℕ := 32 * C * n ^ (1 + d)
  by_contra! hlarge
  have hsample : ((M + 1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨S, hS, hScard⟩ := Set.exists_subset_encard_eq hsample
  let hf := Set.finite_of_encard_eq_coe hScard
  let T := hf.toFinset
  have hsize : T.card = M + 1 := by
    exact_mod_cast hf.encard_eq_coe_toFinset_card.symm.trans hScard
  have hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a := by
    intro x hx
    have hx' := hS (hf.mem_toFinset.mp hx)
    exact ⟨hx', hmorse x hx'⟩
  obtain ⟨q', a', e, k, ha', hq', htotal, hmorse', he, hk, hcount⟩ :=
    hTransfer n hn q a ha hq T hT
  have hRank := hRanked n hn q' a' ha' hq' htotal hmorse' e k he hk
  have hbound : (T.card : ℕ∞) ≤ (M : ℕ∞) := by
    calc
      _ ≤ ((32 * n : ℕ) : ℕ∞) * _ := hcount
      _ ≤ ((32 * n : ℕ) : ℕ∞) * ((C * n ^ d : ℕ) : ℕ∞) := by gcongr
      _ = (M : ℕ∞) := by
        norm_cast
        dsimp [M]
        rw [pow_add, pow_one]
        ring
  rw [hsize] at hbound
  exact (Nat.not_succ_le_self M) (by exact_mod_cast hbound)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6
