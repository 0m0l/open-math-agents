import OMAStatements.S_mo_129312

open Matrix
theorem OMA.P_mo_129312.aux {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    (-(A * B * A)) *ᵥ w = -(A *ᵥ (B *ᵥ (A *ᵥ w))) := by
  rw [neg_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

open OMA.S_mo_129312 in
theorem OMA.P_mo_129312.hr {N : ℕ} (lam : ℝ) (w : Fin N → ℝ) (Ω : Fin N → Fin N → ℝ)
    (hA : (sysMat lam Ω).det ≠ 0) :
    ∃ R' : (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → ℝ), HasFDerivAt (fixedPt lam w) R' Ω ∧
      ∀ H, R' H = -((sysMat lam Ω)⁻¹ *ᵥ (Matrix.of H *ᵥ fixedPt lam w Ω)) := by
  let inst1 : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
  let inst2 : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedAlgebra
  have hU : IsUnit (sysMat lam Ω) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
  obtain ⟨u, hu⟩ := hU
  let Lof : (Fin N → Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  let Lw : Matrix (Fin N) (Fin N) ℝ →L[ℝ] (Fin N → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M *ᵥ w
        map_add' := fun M M' => Matrix.add_mulVec M M' w
        map_smul' := fun c M => Matrix.smul_mulVec c M w }
  have h1 : HasFDerivAt (sysMat lam) Lof Ω :=
    (Lof.hasFDerivAt (x := Ω)).add_const (lam • (1 : Matrix (Fin N) (Fin N) ℝ))
  have h2 : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin N) (Fin N) ℝ)
        (↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ) ↑u⁻¹) (sysMat lam Ω) := by
    rw [← hu]; exact hasFDerivAt_ringInverse u
  have h3 := Lw.hasFDerivAt.comp Ω (h2.comp Ω h1)
  have hfun : fixedPt lam w = ⇑Lw ∘ Ring.inverse ∘ sysMat lam := by
    funext Ω'
    simp [fixedPt, Lw, Matrix.nonsing_inv_eq_ringInverse]
  rw [← hfun] at h3
  refine ⟨_, h3, fun H => ?_⟩
  have hinv : (↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ) = (sysMat lam Ω)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  rw [hinv]
  exact OMA.P_mo_129312.aux (sysMat lam Ω)⁻¹ (Matrix.of H) w

open OMA.S_mo_129312 in
theorem OMA.solution : type_of% @OMA.S_mo_129312.main := by
  intro N lam w Ω hA
  have hdet : IsUnit (sysMat lam Ω).det := isUnit_iff_ne_zero.mpr hA
  obtain ⟨R', hR, hR'⟩ := OMA.P_mo_129312.hr lam w Ω hA
  have hri : ∀ i, HasFDerivAt (fun Ω' => fixedPt lam w Ω' i)
      ((ContinuousLinearMap.proj i).comp R') Ω := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt.comp Ω hR
  have hqfun : q lam w = fun Ω' => ∑ i, (fixedPt lam w Ω' i * fixedPt lam w Ω' i
      - w i * fixedPt lam w Ω' i) := by
    funext Ω'
    simp [q, dotProduct, Finset.sum_sub_distrib]
  have hq0 := HasFDerivAt.sum (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => ((hri i).mul (hri i)).sub ((hri i).const_mul (w i)))
  have hq := hq0.congr_of_eventuallyEq (f₁ := q lam w) (Filter.Eventually.of_forall (fun y => by
    simp only [hqfun, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply]))
  refine ⟨?_, hq.differentiableAt, fun H => ?_⟩
  · show w - sysMat lam Ω *ᵥ ((sysMat lam Ω)⁻¹ *ᵥ w) = 0
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, sub_self]
  · rw [hq.fderiv]
    simp only [_root_.sum_apply, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hR', smul_eq_mul]
    set r := fixedPt lam w Ω with hr
    set B := (sysMat lam Ω)⁻¹ with hB
    set v := Matrix.of H *ᵥ r with hv
    have L : ∑ i, (r i * (-(B *ᵥ v)) i + r i * (-(B *ᵥ v)) i - w i * (-(B *ᵥ v)) i)
        = -(((2 : ℝ) • r - w) ⬝ᵥ (B *ᵥ v)) := by
      simp only [dotProduct, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have R : ∑ i, ∑ j, gradQ lam w Ω i j * H i j = -(((2 : ℝ) • r - w) ⬝ᵥ (B *ᵥ v)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
      simp only [gradQ, ← hr, ← hB, dotProduct, hv, mulVec, of_apply, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_neg_distrib]; ring
    rw [L, R]

