import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1

/-!
The in-plane Maxwell step reduces to counting extrema of the restricted
potential. The first hypothesis packages the planar index contribution of the
sites and infinity. The second asks for a polynomial bound on planar extrema.
This follows the strategy of the merged three-charge proof by aliuyar1234.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H1_R1

open Arxiv.«2607.27197»

/-- The planar index inequality for arbitrary noncollinear planar sites. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    ¬ Collinear ℝ (Set.range a) → affineSpan ℝ (Set.range a) ≠ ⊤ →
    let P := (affineSpan ℝ (Set.range a) : Set (EuclideanSpace ℝ (Fin 3)))
    (equilibria q a ∩ P).encard ≤
      2 * {x | x ∈ equilibria q a ∩ P ∧ IsLocalExtrOn (potential q a) P x}.encard +
        ((n - 1 : ℕ) : ℕ∞)

/-- Count the extrema among the in-plane equilibria. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    ¬ Collinear ℝ (Set.range a) → affineSpan ℝ (Set.range a) ≠ ⊤ →
    let P := (affineSpan ℝ (Set.range a) : Set (EuclideanSpace ℝ (Fin 3)))
    {x | x ∈ equilibria q a ∩ P ∧ IsLocalExtrOn (potential q a) P x}.encard ≤
      (C * n ^ d : ℕ)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1.H1 := by
  intro hIndex hExtrema
  obtain ⟨C, d, hExtrema⟩ := hExtrema
  refine ⟨2 * C + 1, d + 1, ?_⟩
  intro n hn q a ha hq hnd hc hp
  have hPow : n ^ d ≤ n ^ (d + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hn
  have hSites : n - 1 ≤ n ^ (d + 1) := by
    apply (Nat.sub_le n 1).trans
    rw [pow_succ, Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ (pow_pos hn _)
  have hBound : 2 * (C * n ^ d) + (n - 1) ≤ (2 * C + 1) * n ^ (d + 1) := by
    calc
      _ ≤ 2 * (C * n ^ (d + 1)) + n ^ (d + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C hPow)) hSites
      _ = _ := by ring
  have hCast : 2 * ((C * n ^ d : ℕ) : ℕ∞) + ((n - 1 : ℕ) : ℕ∞) ≤
      (((2 * C + 1) * n ^ (d + 1) : ℕ) : ℕ∞) := by
    exact_mod_cast hBound
  refine (hIndex n hn q a ha hq hnd hc hp).trans ?_
  apply LE.le.trans ?_ hCast
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hExtrema n hn q a ha hq hnd hc hp) (by norm_num)) le_rfl

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H1_R1
