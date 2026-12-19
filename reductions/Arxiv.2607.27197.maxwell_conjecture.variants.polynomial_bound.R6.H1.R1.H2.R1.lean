import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1

/-!
A pole-free oriented line reduces the rank bound to a differential formula
and a scalar zero bound for inverse powers of positive quadratics.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1

open Arxiv.«2607.27197»
open scoped BigOperators

/-- Represent the derivative of the potential along a pole-free line. -/
def H1 : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
    (x e : EuclideanSpace ℝ (Fin 3)), ‖e‖ = 1 →
    (∀ s : ℝ, x + s • e ∉ Set.range a) →
    ∃ (c p b : Fin n → ℝ), (∀ j, 0 < b j) ∧
      ∀ s : ℝ, deriv (fun t : ℝ => potential q a (x + t • e)) s =
        ∑ j, c j * (s - p j) / (Real.sqrt ((s - p j) ^ 2 + b j)) ^ 3

/-- Bound the number of zeros of a nonzero signed scalar sum. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (c p b : Fin n → ℝ), (∀ j, 0 < b j) →
    (∃ s : ℝ, (∑ j, c j * (s - p j) / (Real.sqrt ((s - p j) ^ 2 + b j)) ^ 3) ≠ 0) →
    ({s : ℝ | (∑ j, c j * (s - p j) / (Real.sqrt ((s - p j) ^ 2 + b j)) ^ 3) = 0}).encard
      ≤ ((2 * n - 1 : ℕ) : ℕ∞)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1.H2 := by
  intro hFormula hZeros n hn q a _ _ x e he
  dsimp
  intro hpole _ hpos
  obtain ⟨c, p, b, hb, hEq⟩ := hFormula n q a x e he hpole
  have hnonzero : ∃ s : ℝ,
      (∑ j, c j * (s - p j) / (Real.sqrt ((s - p j) ^ 2 + b j)) ^ 3) ≠ 0 := by
    by_contra! hzero
    have hconst : deriv (fun t : ℝ => potential q a (x + t • e)) = fun _ => 0 := by
      funext s
      rw [hEq, hzero]
    rw [hconst, deriv_const] at hpos
    exact (lt_irrefl 0) hpos
  have hsubset :
      {s : ℝ | s < 0 ∧ deriv (fun t : ℝ => potential q a (x + t • e)) s = 0} ⊆
        {s : ℝ | (∑ j, c j * (s - p j) / (Real.sqrt ((s - p j) ^ 2 + b j)) ^ 3) = 0} := by
    intro s hs
    exact (hEq s).symm.trans hs.2
  refine (Set.encard_le_encard hsubset).trans_lt ((hZeros n hn c p b hb hnonzero).trans_lt ?_)
  exact_mod_cast (show 2 * n - 1 < 2 * n by omega)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1
