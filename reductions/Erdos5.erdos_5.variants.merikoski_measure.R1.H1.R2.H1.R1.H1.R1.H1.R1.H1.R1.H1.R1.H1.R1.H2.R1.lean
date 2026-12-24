import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the Lipschitz bound for L(σ, χ) near 1 (real primitive χ):
- H1: on [1 - 1 / log d, 1] the derivative Dirichlet series converges:
  the partial sums of χ(n) log n n^(-t) tend to -L'(t, χ).
- H2: these partial sums are bounded by A (log d)^2 uniformly in N
  (partial summation with the character sum bound).
The main proof bounds the derivative by the limit and applies the mean value theorem.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Real Finset Function
open scoped Topology BigOperators

-- Convergence of the derivative series in the range [1 - 1 / log d, 1].
def H1 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ t : ℝ, 1 - 1 / log (d : ℝ) ≤ t → t ≤ 1 →
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
            χ (n : ZMod d) * (((Real.log (n : ℝ)) * (n : ℝ) ^ (-t) : ℝ) : ℂ))
          atTop (𝓝 (-deriv (fun s : ℂ => χ.LFunction s) (t : ℂ)))

-- Uniform bound A (log d)^2 for the partial sums of the derivative series.
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ t : ℝ, 1 - 1 / log (d : ℝ) ≤ t → t ≤ 1 → ∀ N : ℕ,
        ‖∑ n ∈ Finset.range N,
            χ (n : ZMod d) * (((Real.log (n : ℝ)) * (n : ℝ) ^ (-t) : ℝ) : ℂ)‖
          ≤ A * (log (d : ℝ)) ^ 2

lemma ne_one_of_prim' {d : ℕ} [NeZero d] (hd : 2 < d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 : χ.conductor = 1 := by
    rw [h]
    exact DirichletCharacter.conductor_one
  rw [DirichletCharacter.isPrimitive_def] at hχ
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro hser ⟨A, hA, hbd⟩
  refine ⟨A, hA, ?_⟩
  intro d _ hd χ hχ hχ2 σ hσ1 hσ2
  have hχ1 : χ ≠ 1 := ne_one_of_prim' hd hχ
  let f : ℝ → ℂ := fun t => χ.LFunction (t : ℂ)
  have hderiv : ∀ t : ℝ, HasDerivAt f (deriv (fun s : ℂ => χ.LFunction s) (t : ℂ)) t :=
    fun t => ((DirichletCharacter.differentiableAt_LFunction χ (t : ℂ)
      (Or.inr hχ1)).hasDerivAt).comp_ofReal
  have hb : ∀ t ∈ Set.Ico σ 1,
      ‖deriv (fun s : ℂ => χ.LFunction s) (t : ℂ)‖ ≤ A * (log (d : ℝ)) ^ 2 := by
    intro t ht
    have h1 : 1 - 1 / log (d : ℝ) ≤ t := le_trans hσ1 ht.1
    have h2 : t ≤ 1 := ht.2.le
    have hlim := hser d hd χ hχ hχ2 t h1 h2
    rw [← norm_neg]
    exact le_of_tendsto' hlim.norm (fun N => hbd d hd χ hχ hχ2 t h1 h2 N)
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (a := σ) (b := 1)
    (fun x _ => (hderiv x).hasDerivWithinAt) hb 1 ⟨hσ2, le_rfl⟩
  have hf1 : f 1 = χ.LFunction 1 := by simp [f]
  have hfσ : f σ = χ.LFunction (σ : ℂ) := rfl
  rw [hf1, hfσ] at key
  exact key

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
