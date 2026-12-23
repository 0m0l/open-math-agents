import Mathlib

/-!
Source: https://mathoverflow.net/questions/448003
Credit: @kent234535
-/

namespace OMA.S_mo_448003

def rpSetoid (r : ℕ) : Setoid {x : EuclideanSpace ℝ (Fin r) // x ≠ 0} where
  r x y := ∃ c : ℝ, c ≠ 0 ∧ c • x.1 = y.1
  iseqv :=
    ⟨fun x => ⟨1, one_ne_zero, one_smul ℝ x.1⟩,
     fun ⟨c, hc, hxy⟩ => ⟨c⁻¹, inv_ne_zero hc, by rw [← hxy, inv_smul_smul₀ hc]⟩,
     fun ⟨c₁, hc₁, hxy⟩ ⟨c₂, hc₂, hyz⟩ =>
       ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, by rw [mul_smul, hxy, hyz]⟩⟩

noncomputable def evalNorm (𝕜 : Type) [RCLike 𝕜] {n r : ℕ}
    (A : Fin r → Matrix (Fin n) (Fin n) 𝕜) (x : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n))
      (∑ j : Fin r, (algebraMap ℝ 𝕜 (x j)) • A j)‖ / ‖x‖

noncomputable def fObj (𝕜 : Type) [RCLike 𝕜] {n r : ℕ}
    (A : Fin r → Matrix (Fin n) (Fin n) 𝕜) : Quotient (rpSetoid r) → ℝ :=
  Quotient.lift (fun x => evalNorm 𝕜 A x.1) (by
    rintro x y ⟨c, hc, hxy⟩
    dsimp only [evalNorm]
    rw [← hxy]
    have hlin : (∑ j : Fin r, (algebraMap ℝ 𝕜 ((c • x.1) j)) • A j) =
        (algebraMap ℝ 𝕜 c) • ∑ j : Fin r, (algebraMap ℝ 𝕜 (x.1 j)) • A j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (algebraMap ℝ 𝕜 (c * x.1 j)) • A j =
        (algebraMap ℝ 𝕜 c) • ((algebraMap ℝ 𝕜 (x.1 j)) • A j)
      rw [map_mul, mul_smul]
    have hnm : ‖algebraMap ℝ 𝕜 c‖ = ‖c‖ := by
      rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
    rw [hlin, map_smul, norm_smul, norm_smul, hnm,
      mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)])

def hasAtMostNLocalMaxValues (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (n r : ℕ), 0 < n → 0 < r →
    ∀ (A : Fin r → Matrix (Fin n) (Fin n) 𝕜),
      (∀ j : Fin r, (A j).IsHermitian) →
      ∃ S : Finset ℝ, S.card ≤ n ∧
        ∀ p : Quotient (rpSetoid r), IsLocalMax (fObj 𝕜 A) p → fObj 𝕜 A p ∈ S

/--
The question of MO 448003 asks whether, for `K ∈ {ℝ, ℂ, ℍ}` and Hermitian matrices
`A₁, ..., Aᵣ ∈ M_n(K)`, the projective spectral norm quotient
`f([x₁, ..., xᵣ]) = ‖x₁ A₁ + ... + xᵣ Aᵣ‖_∞ / ‖(x₁, ..., xᵣ)‖₂` on `ℝP^{r-1}`
(written `ℝP^{n-1}` in the post by a typo for the `r` homogeneous coordinates)
can have at most `n` local maximum values.
-/
theorem main : hasAtMostNLocalMaxValues ℝ ∧ hasAtMostNLocalMaxValues ℂ := by
  sorry

end OMA.S_mo_448003
