import OMAStatements.S_mo_402457

open OMA.S_mo_402457
open scoped Matrix

namespace MO402457

variable {k m : ℕ}

lemma blk_mul (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin k) (Fin m) ℂ) :
    Matrix.fromBlocks 1 X 0 1 * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks (A + X * C) (B + X * D) C D := by
  rw [Matrix.fromBlocks_multiply]
  simp

lemma blk_facts (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (h : Matrix.fromBlocks A B C D * (Matrix.fromBlocks A B C D)ᴴ = 1)
    (X : Matrix (Fin k) (Fin m) ℂ) :
    (A + X * C) * (A + X * C)ᴴ + (B + X * D) * (B + X * D)ᴴ = 1 + X * Xᴴ ∧
    (A + X * C) * Aᴴ + (B + X * D) * Bᴴ = 1 ∧
    (A + X * C) * Cᴴ + (B + X * D) * Dᴴ = X := by
  set g := Matrix.fromBlocks A B C D with hgdef
  set W : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ := Matrix.fromBlocks 1 X 0 1 with hW
  have hT : W * g = Matrix.fromBlocks (A + X * C) (B + X * D) C D := blk_mul A B C D X
  have h1 : (W * g) * gᴴ = W := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  have h2 : (W * g) * (W * g)ᴴ = W * Wᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g, h, Matrix.one_mul]
  rw [hT, hgdef, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] at h1
  rw [hT, hW, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h2
  have h1' := Matrix.fromBlocks_inj.mp h1
  have h2' := Matrix.fromBlocks_inj.mp h2
  refine ⟨?_, ?_, ?_⟩
  · simpa using h2'.1
  · simpa using h1'.1
  · simpa using h1'.2.1


lemma blk_det (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (h : Matrix.fromBlocks A B C D * (Matrix.fromBlocks A B C D)ᴴ = 1)
    (X : Matrix (Fin k) (Fin m) ℂ) (hP : (A + X * C).det ≠ 0) :
    Complex.normSq (A + X * C).det *
      Complex.normSq (D - C * (A + X * C)⁻¹ * (B + X * D)).det = 1 := by
  have hg : (Matrix.fromBlocks A B C D).det * star (Matrix.fromBlocks A B C D).det = 1 := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
  have hT := blk_mul A B C D X
  have hdet : (Matrix.fromBlocks (A + X * C) (B + X * D) C D).det =
      (Matrix.fromBlocks A B C D).det := by
    rw [← hT, Matrix.det_mul]
    simp
  have : Invertible (A + X * C) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hP)
  have h2 := Matrix.det_fromBlocks₁₁ (A + X * C) (B + X * D) C D
  rw [hdet, Matrix.invOf_eq_nonsing_inv] at h2
  have h3 : Complex.normSq (Matrix.fromBlocks A B C D).det = 1 := by
    have := Complex.mul_conj (Matrix.fromBlocks A B C D).det
    rw [← Complex.star_def, hg] at this
    exact_mod_cast this.symm
  rw [← map_mul, ← h2, h3]

lemma blk_gram (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (h : Matrix.fromBlocks A B C D * (Matrix.fromBlocks A B C D)ᴴ = 1)
    (X : Matrix (Fin k) (Fin m) ℂ) (hP : (A + X * C).det ≠ 0) :
    1 + ((A + X * C)⁻¹ * (B + X * D)) * ((A + X * C)⁻¹ * (B + X * D))ᴴ =
      (A + X * C)⁻¹ * (1 + X * Xᴴ) * ((A + X * C)⁻¹)ᴴ := by
  obtain ⟨F1, -, -⟩ := blk_facts A B C D h X
  generalize A + X * C = P at *
  generalize B + X * D = Q at *
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hi : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hu
  have hi' : Pᴴ * (P⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hi, Matrix.conjTranspose_one]
  rw [← F1]
  have e1 : (1 : Matrix (Fin k) (Fin k) ℂ) = P⁻¹ * (P * Pᴴ) * (P⁻¹)ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hi', Matrix.mul_one, hi]
  conv_lhs => rw [e1]
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

lemma blk_inv (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (h : Matrix.fromBlocks A B C D * (Matrix.fromBlocks A B C D)ᴴ = 1)
    (X : Matrix (Fin k) (Fin m) ℂ) (hP : (A + X * C).det ≠ 0) :
    X = (Aᴴ + ((A + X * C)⁻¹ * (B + X * D)) * Bᴴ)⁻¹ *
      (Cᴴ + ((A + X * C)⁻¹ * (B + X * D)) * Dᴴ) := by
  obtain ⟨-, F2, F3⟩ := blk_facts A B C D h X
  set P := A + X * C with hPdef
  set Q := B + X * D with hQdef
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hQ : Q = P * (P⁻¹ * Q) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hu, Matrix.one_mul]
  set Y := P⁻¹ * Q with hY
  have e2 : P * (Aᴴ + Y * Bᴴ) = 1 := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc P Y, ← hQ]; exact F2
  have e3 : X = P * (Cᴴ + Y * Dᴴ) := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc P Y, ← hQ]; exact F3.symm
  have e4 : (Aᴴ + Y * Bᴴ) = P⁻¹ := (Matrix.inv_eq_right_inv e2).symm
  rw [e4, Matrix.nonsing_inv_nonsing_inv P hu]
  exact e3


/-- transposition of the coordinates -/
def swapE (k m : ℕ) : (Fin k → Fin m → ℂ) ≃ₗ[ℂ] (Fin m → Fin k → ℂ) where
  toFun H := fun j i => H i j
  invFun G := fun i j => G j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def rightMul (k : ℕ) (R : Matrix (Fin m) (Fin m) ℂ) :
    (Fin k → Fin m → ℂ) →ₗ[ℂ] (Fin k → Fin m → ℂ) :=
  LinearMap.pi (fun i : Fin k => Matrix.toLin' Rᵀ ∘ₗ LinearMap.proj i)

noncomputable def leftMul (m : ℕ) (U : Matrix (Fin k) (Fin k) ℂ) :
    (Fin k → Fin m → ℂ) →ₗ[ℂ] (Fin k → Fin m → ℂ) :=
  (swapE k m).symm.toLinearMap ∘ₗ
    (LinearMap.pi (fun j : Fin m => Matrix.toLin' U ∘ₗ LinearMap.proj j)) ∘ₗ
    (swapE k m).toLinearMap

noncomputable def twoSided (U : Matrix (Fin k) (Fin k) ℂ) (R : Matrix (Fin m) (Fin m) ℂ) :
    (Fin k → Fin m → ℂ) →ₗ[ℂ] (Fin k → Fin m → ℂ) :=
  leftMul m U ∘ₗ rightMul k R

lemma twoSided_apply (U : Matrix (Fin k) (Fin k) ℂ) (R : Matrix (Fin m) (Fin m) ℂ)
    (H : Fin k → Fin m → ℂ) (i : Fin k) (j : Fin m) :
    twoSided U R H i j = (U * Matrix.of H * R) i j := by
  simp [twoSided, leftMul, rightMul, swapE, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

lemma det_twoSided (U : Matrix (Fin k) (Fin k) ℂ) (R : Matrix (Fin m) (Fin m) ℂ) :
    LinearMap.det (twoSided U R) = U.det ^ m * R.det ^ k := by
  unfold twoSided
  rw [LinearMap.det_comp]
  congr 1
  · unfold leftMul
    have h := LinearMap.det_conj (LinearMap.pi (fun j : Fin m => Matrix.toLin' U ∘ₗ LinearMap.proj j))
      (swapE k m).symm
    simp only [LinearEquiv.symm_symm] at h
    rw [h, LinearMap.det_pi]
    simp [LinearMap.det_toLin']
  · unfold rightMul
    rw [LinearMap.det_pi]
    simp [LinearMap.det_toLin']


section Calc

open scoped Matrix.Norms.Operator

/-- The chart transition in terms of the blocks. -/
noncomputable def Phi (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (X : Fin k → Fin m → ℂ) :
    Fin k → Fin m → ℂ :=
  fun i j => ((A + Matrix.of X * C)⁻¹ * (B + Matrix.of X * D)) i j

noncomputable def mulRightE (C : Matrix (Fin m) (Fin k) ℂ) :
    (Fin k → Fin m → ℂ) →L[ℝ] Matrix (Fin k) (Fin k) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => Matrix.of H * C
      map_add' := fun H1 H2 => by
        ext i j
        simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r H => by
        ext i j
        simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc] }

noncomputable def mulRightE' (D : Matrix (Fin m) (Fin m) ℂ) :
    (Fin k → Fin m → ℂ) →L[ℝ] (Fin k → Fin m → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => fun i j => (Matrix.of H * D) i j
      map_add' := fun H1 H2 => by
        ext i j
        simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r H => by
        ext i j
        simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc] }

noncomputable def Bil (k m : ℕ) :
    Matrix (Fin k) (Fin k) ℂ →L[ℝ] ((Fin k → Fin m → ℂ) →L[ℝ] (Fin k → Fin m → ℂ)) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap.toLinearMap) ∘ₗ
      (LinearMap.mk₂ ℝ (fun (U : Matrix (Fin k) (Fin k) ℂ) (H : Fin k → Fin m → ℂ) =>
        (fun i j => (U * Matrix.of H) i j : Fin k → Fin m → ℂ))
        (fun U1 U2 H => by ext i j; simp [Matrix.add_mul])
        (fun r U H => by ext i j; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc])
        (fun U H1 H2 => by ext i j; simp [Matrix.mul_apply, mul_add, Finset.sum_add_distrib])
        (fun r U H => by ext i j; simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm])))

lemma Bil_apply (U : Matrix (Fin k) (Fin k) ℂ) (H : Fin k → Fin m → ℂ) (i : Fin k) (j : Fin m) :
    Bil k m U H i j = (U * Matrix.of H) i j := by
  simp [Bil]


lemma hasFDerivAt_Phi (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (X : Fin k → Fin m → ℂ)
    (hP : (A + Matrix.of X * C).det ≠ 0) :
    HasFDerivAt (Phi A B C D)
      (LinearMap.toContinuousLinearMap
        ((twoSided (A + Matrix.of X * C)⁻¹
          (D - C * (A + Matrix.of X * C)⁻¹ * (B + Matrix.of X * D))).restrictScalars ℝ)) X := by
  have hPu : IsUnit (A + Matrix.of X * C) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hP)
  set u := hPu.unit with hu
  have hu' : (u : Matrix (Fin k) (Fin k) ℂ) = A + Matrix.of X * C := rfl
  have h1 : HasFDerivAt (fun Y : Fin k → Fin m → ℂ => A + Matrix.of Y * C) (mulRightE C) X := by
    have := (mulRightE C).hasFDerivAt (x := X)
    exact this.const_add A
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) (R := Matrix (Fin k) (Fin k) ℂ) u
  rw [hu'] at h2
  have h3 := h2.comp X h1
  have h4 : HasFDerivAt (fun Y : Fin k → Fin m → ℂ => (fun i j => (B + Matrix.of Y * D) i j :
      Fin k → Fin m → ℂ)) (mulRightE' D) X := by
    have := (mulRightE' D).hasFDerivAt (x := X)
    have := this.const_add (fun i j => B i j : Fin k → Fin m → ℂ)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
    ext i j
    simp [mulRightE']
  have h5 := (Bil k m).hasFDerivAt_of_bilinear h3 h4
  refine HasFDerivAt.congr_fderiv
    (h5.congr_of_eventuallyEq (f₁ := Phi A B C D) (Filter.Eventually.of_forall fun Y => ?_)) ?_
  · ext i j
    simp only [Phi, Function.comp_apply, Matrix.nonsing_inv_eq_ringInverse]
    rfl
  · ext H : 1
    ext i j
    have e1 : (↑(u⁻¹) : Matrix (Fin k) (Fin k) ℂ) = (A + Matrix.of X * C)⁻¹ := by
      rw [Matrix.coe_units_inv, hu']
    have e2 : Ring.inverse (A + Matrix.of X * C) = (A + Matrix.of X * C)⁻¹ :=
      (Matrix.nonsing_inv_eq_ringInverse _).symm
    change (Bil k m (Ring.inverse (A + Matrix.of X * C)) (mulRightE' D H) +
      Bil k m (-((↑(u⁻¹) : Matrix (Fin k) (Fin k) ℂ) * mulRightE C H *
        (↑(u⁻¹) : Matrix (Fin k) (Fin k) ℂ))) (fun i j => (B + Matrix.of X * D) i j)) i j = _
    refine Eq.trans ?_ (twoSided_apply _ _ H i j).symm
    rw [Pi.add_apply, Pi.add_apply, Bil_apply, Bil_apply, e1, e2]
    have e3 : (A + Matrix.of X * C)⁻¹ * (Matrix.of H * D) +
        (-((A + Matrix.of X * C)⁻¹ * (Matrix.of H * C) * (A + Matrix.of X * C)⁻¹)) *
          (B + Matrix.of X * D) =
        (A + Matrix.of X * C)⁻¹ * Matrix.of H *
          (D - C * (A + Matrix.of X * C)⁻¹ * (B + Matrix.of X * D)) := by
      rw [Matrix.mul_sub, sub_eq_add_neg]
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
    have e4 := congrFun (congrFun e3 i) j
    rw [Matrix.add_apply] at e4
    exact e4

end Calc


lemma detJac (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (h : Matrix.fromBlocks A B C D * (Matrix.fromBlocks A B C D)ᴴ = 1)
    (X : Fin k → Fin m → ℂ) (hP : (A + Matrix.of X * C).det ≠ 0) :
    ENNReal.ofReal |(LinearMap.toContinuousLinearMap
        ((twoSided (A + Matrix.of X * C)⁻¹
          (D - C * (A + Matrix.of X * C)⁻¹ * (B + Matrix.of X * D))).restrictScalars ℝ)).det| *
      density k m (Phi A B C D X) = density k m X := by
  have hPu : IsUnit (A + Matrix.of X * C).det := isUnit_iff_ne_zero.mpr hP
  have hRP := blk_det A B C D h (Matrix.of X) hP
  have hPn : Complex.normSq (A + Matrix.of X * C).det ≠ 0 := by
    rwa [Ne, Complex.normSq_eq_zero]
  have h1 : Complex.normSq (A + Matrix.of X * C)⁻¹.det * Complex.normSq (A + Matrix.of X * C).det
      = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Matrix.nonsing_inv_mul _ hPu, Matrix.det_one, map_one]
  have hinv : Complex.normSq (A + Matrix.of X * C)⁻¹.det =
      Complex.normSq (D - C * (A + Matrix.of X * C)⁻¹ * (B + Matrix.of X * D)).det := by
    refine mul_right_cancel₀ hPn ?_
    rw [h1, mul_comm, hRP]
  set nR := Complex.normSq (D - C * (A + Matrix.of X * C)⁻¹ * (B + Matrix.of X * D)).det with hnR
  have hRne : nR ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hRP
    exact zero_ne_one hRP
  have hJ : (LinearMap.toContinuousLinearMap
        ((twoSided (A + Matrix.of X * C)⁻¹
          (D - C * (A + Matrix.of X * C)⁻¹ * (B + Matrix.of X * D))).restrictScalars ℝ)).det
      = nR ^ m * nR ^ k := by
    show LinearMap.det (LinearMap.restrictScalars ℝ (twoSided _ _)) = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, det_twoSided, map_mul,
      map_pow, map_pow, hinv]
  have hz : (1 + Matrix.of (Phi A B C D X) * (Matrix.of (Phi A B C D X))ᴴ).det =
      (1 + Matrix.of X * (Matrix.of X)ᴴ).det * (nR : ℂ) := by
    have hY : Matrix.of (Phi A B C D X) = (A + Matrix.of X * C)⁻¹ * (B + Matrix.of X * D) := rfl
    rw [hY, blk_gram A B C D h (Matrix.of X) hP, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_conjTranspose, ← hinv]
    have := Complex.mul_conj (A + Matrix.of X * C)⁻¹.det
    rw [← Complex.star_def] at this
    linear_combination (1 + Matrix.of X * (Matrix.of X)ᴴ).det * this
  have hnR0 : 0 ≤ nR := Complex.normSq_nonneg _
  have hJ0 : 0 ≤ nR ^ m * nR ^ k := mul_nonneg (pow_nonneg hnR0 _) (pow_nonneg hnR0 _)
  rw [hJ, abs_of_nonneg hJ0]
  unfold density
  rw [hz, Complex.re_mul_ofReal, ← ENNReal.ofReal_mul hJ0]
  congr 1
  rw [mul_pow, mul_inv, ← pow_add, add_comm m k, mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hRne), mul_one]

lemma core (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (h : Matrix.fromBlocks A B C D * (Matrix.fromBlocks A B C D)ᴴ = 1)
    (s : Set (Fin k → Fin m → ℂ)) (hs : MeasurableSet s)
    (hsU : ∀ X ∈ s, (A + Matrix.of X * C).det ≠ 0) :
    (MeasureTheory.volume.withDensity (density k m)) (Phi A B C D '' s) =
      (MeasureTheory.volume.withDensity (density k m)) s := by
  have hs' : ∀ X ∈ s, HasFDerivWithinAt (Phi A B C D)
      (LinearMap.toContinuousLinearMap
        ((twoSided (A + Matrix.of X * C)⁻¹
          (D - C * (A + Matrix.of X * C)⁻¹ * (B + Matrix.of X * D))).restrictScalars ℝ)) s X :=
    fun X hX => (hasFDerivAt_Phi A B C D X (hsU X hX)).hasFDerivWithinAt
  have hinj : Set.InjOn (Phi A B C D) s := by
    intro X hX X' hX' hXX
    have e1 := blk_inv A B C D h (Matrix.of X) (hsU X hX)
    have e2 := blk_inv A B C D h (Matrix.of X') (hsU X' hX')
    have hY : (A + Matrix.of X * C)⁻¹ * (B + Matrix.of X * D) =
        (A + Matrix.of X' * C)⁻¹ * (B + Matrix.of X' * D) := by
      ext i j
      exact congrFun (congrFun hXX i) j
    rw [hY] at e1
    exact Matrix.of.injective (e1.trans e2.symm)
  have hH : (MeasureTheory.volume : MeasureTheory.Measure (Fin k → Fin m → ℂ)).IsAddHaarMeasure :=
    MeasureTheory.Measure.pi.isAddHaarMeasure
      (fun _ : Fin k => (MeasureTheory.volume : MeasureTheory.Measure (Fin m → ℂ)))
  rw [MeasureTheory.withDensity_apply _ (MeasureTheory.measurable_image_of_fderivWithin hs hs' hinj),
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (MeasureTheory.volume : MeasureTheory.Measure (Fin k → Fin m → ℂ)) hs hs' hinj,
    MeasureTheory.withDensity_apply _ hs]
  exact MeasureTheory.setLIntegral_congr_fun hs fun X hX => detJac A B C D h X (hsU X hX)

end MO402457

theorem OMA.solution : type_of% @OMA.S_mo_402457.main := by
  intro k m g hg s hs hsU
  have h : Matrix.fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ g.toBlocks₂₁ g.toBlocks₂₂ *
      (Matrix.fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ g.toBlocks₂₁ g.toBlocks₂₂)ᴴ = 1 := by
    rw [Matrix.fromBlocks_toBlocks]
    exact Matrix.mem_unitaryGroup_iff.mp hg
  exact MO402457.core _ _ _ _ h s hs hsU
