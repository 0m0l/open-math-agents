import OMAStatements.S_mo_222496
import Mathlib
open Set Matrix Polynomial Complex


open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Zero sets of nonzero complex polynomials are null for products of atomless measures. -/
theorem null_zero (ν : Measure ℂ) [SigmaFinite ν] [NullSingletonClass ν] :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), P ≠ 0 →
      Measure.pi (fun _ : Fin n => ν) {x | MvPolynomial.eval x P = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro P hP
    have : {x : Fin 0 → ℂ | MvPolynomial.eval x P = 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hx
      apply hP
      apply MvPolynomial.funext
      intro y
      have : y = x := Subsingleton.elim _ _
      subst this
      simp [hx]
    rw [this, measure_empty]
  | succ n ih =>
    intro P hP
    set Q := MvPolynomial.finSuccEquiv ℂ n P with hQ
    have hQ0 : Q ≠ 0 := by
      intro h; apply hP
      exact (MvPolynomial.finSuccEquiv ℂ n).injective (by rw [← hQ, h, map_zero])
    have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    set S : Set (ℂ × (Fin n → ℂ)) :=
      {q | eval q.1 (map (MvPolynomial.eval q.2) Q) = 0} with hS
    have hpre : {x : Fin (n + 1) → ℂ | MvPolynomial.eval x P = 0} = e ⁻¹' S := by
      ext x
      have hx : e x = (x 0, Fin.tail x) := by
        ext j
        · simp [e, MeasurableEquiv.piFinSuccAbove_apply]
        · simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
      rw [mem_preimage, hx, hS, mem_ofPred_eq, mem_ofPred_eq, hQ,
        ← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    rw [hpre, hmp.measure_preimage_equiv]
    have hSm : MeasurableSet S := by
      apply IsClosed.measurableSet
      apply isClosed_eq _ continuous_const
      have : (fun q : ℂ × (Fin n → ℂ) =>
          eval q.1 (map (MvPolynomial.eval q.2) Q)) =
          fun q => MvPolynomial.eval (Fin.cons q.1 q.2 : Fin (n + 1) → ℂ) P := by
        ext q; rw [MvPolynomial.eval_eq_eval_mv_eval']
      rw [this]
      exact (MvPolynomial.continuous_eval P).comp (by fun_prop)
    rw [Measure.prod_apply_symm hSm]
    have hnull := ih _ hlc
    have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => ν),
        MvPolynomial.eval y Q.leadingCoeff ≠ 0 := by
      rw [ae_iff]; simpa using hnull
    rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [hae] with y hy
    have hm : map (MvPolynomial.eval y) Q ≠ 0 := by
      intro h
      apply hy
      have := congrArg (fun r => coeff r Q.natDegree) h
      simpa [coeff_map] using this
    apply Set.Finite.measure_zero
    refine (finite_setOfPred_isRoot hm).subset ?_
    intro t ht
    simpa [hS] using ht

theorem null_fintype {σ : Type*} [Fintype σ] (ν : Measure ℂ) [SigmaFinite ν]
    [NullSingletonClass ν] (P : MvPolynomial σ ℂ) (hP : P ≠ 0) :
    Measure.pi (fun _ : σ => ν) {x | MvPolynomial.eval x P = 0} = 0 := by
  set f := Fintype.equivFin σ
  have hP' : MvPolynomial.rename f P ≠ 0 := by
    intro h; apply hP
    exact MvPolynomial.rename_injective _ f.injective (by rw [h, map_zero])
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card σ) => ν) f
  have key := null_zero ν _ _ hP'
  rw [← hmp.measure_preimage_equiv] at key
  convert key using 2
  ext x
  have hx : (MeasurableEquiv.piCongrLeft (fun _ => ℂ) f) x ∘ f = x := by
    ext i; simp [MeasurableEquiv.piCongrLeft]
  simp only [mem_ofPred_eq, mem_preimage, MvPolynomial.eval_rename, hx]

open OMA.S_mo_222496

theorem cg_eq (v : ℝ≥0) : complexGaussian v =
    ((gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2))).map
      measurableEquivRealProd.symm := rfl

instance (v : ℝ≥0) : IsProbabilityMeasure (complexGaussian v) := by
  rw [cg_eq]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem cg_nullSingleton (v : ℝ≥0) (hv : v ≠ 0) : NullSingletonClass (complexGaussian v) := by
  have hv2 : v / 2 ≠ 0 := by simpa using hv
  have := nullSingletonClass_gaussianReal (μ := 0) hv2
  refine ⟨fun a => ?_⟩
  rw [cg_eq, MeasurableEquiv.map_apply]
  have : (measurableEquivRealProd.symm ⁻¹' {a} : Set (ℝ × ℝ)) = {a.re} ×ˢ {a.im} := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_prod]
    constructor
    · rintro rfl; simp [measurableEquivRealProd_symm_apply]
    · rintro ⟨h1, h2⟩
      apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply, h1, h2]
  rw [this, Measure.prod_prod, measure_singleton, zero_mul]

theorem pi_curry (ν : Measure ℂ) [IsProbabilityMeasure ν] (n k : ℕ) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin k => ν) =
    (Measure.pi fun _ : Fin n × Fin k => ν).map (MeasurableEquiv.curry (Fin n) (Fin k) ℂ) := by
  have h := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin k) => ν)
  simp only [Measure.infinitePi_eq_pi] at h
  rw [h]

open MvPolynomial in
/-- The leading `n x n` minor as a matrix of polynomials in the entries. -/
noncomputable def polyMat {n k : ℕ} (h : n ≤ k) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin k) ℂ) :=
  of fun i j => X (i, Fin.castLE h j)

theorem det_ne_zero {n k : ℕ} (h : n ≤ k) : (polyMat h).det ≠ 0 := by
  intro hd
  have := congrArg (MvPolynomial.eval
    (fun q : Fin n × Fin k => if (q.2 : ℕ) = q.1 then (1 : ℂ) else 0)) hd
  rw [RingHom.map_det, map_zero] at this
  have h1 : (MvPolynomial.eval
      (fun q : Fin n × Fin k => if (q.2 : ℕ) = q.1 then (1 : ℂ) else 0)).mapMatrix
      (polyMat h) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, polyMat, of_apply,
      MvPolynomial.eval_X, Fin.val_castLE, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg, if_neg hij]
      intro hc; exact hij (Fin.ext hc).symm
  rw [h1, det_one] at this
  exact one_ne_zero this

theorem OMA.solution : type_of% @OMA.S_mo_222496.main := by
  intro v hv n k h
  have := cg_nullSingleton v hv
  have hnull := null_fintype (complexGaussian v) _ (det_ne_zero h)
  rw [pi_curry, ae_iff, MeasurableEquiv.map_apply]
  refine measure_mono_null ?_ hnull
  intro x hx
  simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
  by_contra hD
  apply hx
  set A := of (MeasurableEquiv.curry (Fin n) (Fin k) ℂ x) with hA
  set B := A.submatrix id (Fin.castLE h) with hB
  have hdet : B.det = MvPolynomial.eval x (polyMat h).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [hB, hA, polyMat, MeasurableEquiv.coe_curry]
  have hu : IsUnit B := (isUnit_iff_isUnit_det B).mpr
    (by rw [hdet]; exact isUnit_iff_ne_zero.mpr hD)
  have hBr : B.rank = n := by rw [rank_of_isUnit B hu, Fintype.card_fin]
  apply le_antisymm (rank_le_height A)
  calc n = B.rank := hBr.symm
    _ ≤ A.rank := rank_submatrix_le A id (Fin.castLE h)


