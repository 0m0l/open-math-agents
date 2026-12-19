import OMAStatements.S_mo_456984

namespace OMA.X_mo_456984

open OMA.S_mo_456984
open scoped BigOperators Polynomial

noncomputable section

section Differential

variable {K : Type} [Field K]

/-- Evaluating at a dual-number point computes the value and directional derivative together. -/
def dualEval (z v : Coordinates → K) : MvPolynomial Coordinates K →ₐ[K] DualNumber K :=
  MvPolynomial.aeval (fun i => (⟨z i, v i⟩ : DualNumber K))

def differential (z v : Coordinates → K) (p : MvPolynomial Coordinates K) : K :=
  ((dualEval z v) p).snd

theorem dualEval_X (z v : Coordinates → K) (i : Coordinates) :
    dualEval z v (MvPolynomial.X i) = (⟨z i, v i⟩ : DualNumber K) :=
  MvPolynomial.aeval_X _ _

theorem eval_fst (z v : Coordinates → K) (p : MvPolynomial Coordinates K) :
    ((dualEval z v) p).fst = MvPolynomial.aeval z p := by
  have h : (TrivSqZeroExt.fstHom K K K).comp (dualEval z v) = MvPolynomial.aeval z := by
    ext i
    rw [AlgHom.comp_apply, dualEval_X, MvPolynomial.aeval_X]
    rfl
  exact congrArg (fun f : MvPolynomial Coordinates K →ₐ[K] K => f p) h

theorem differential_eq_sum (z v : Coordinates → K) (p : MvPolynomial Coordinates K) :
    differential z v p = ∑ i, v i * MvPolynomial.aeval z (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [differential, dualEval, TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq =>
    simp only [differential, map_add, TrivSqZeroExt.snd_add] at hp hq ⊢
    simp only [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [differential, map_mul, DualNumber.snd_mul] at hp ⊢
    rw [eval_fst, hp, dualEval_X]
    change _ * v j + _ * z j = _
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
      MvPolynomial.aeval_X, mul_add, Finset.sum_add_distrib, Pi.single_apply]
    have h₁ : (∑ i, v i * (MvPolynomial.aeval z p *
        MvPolynomial.aeval z (if j = i then (1 : MvPolynomial Coordinates K) else 0))) = MvPolynomial.aeval z p * v j := by
      simp [apply_ite]
      ac_rfl
    rw [h₁, add_right_inj, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem eval_map (p : MvPolynomial Coordinates ℚ) :
    MvPolynomial.aeval (entries (1 : BigMatrix ℝ)) (MvPolynomial.map (algebraMap ℚ ℝ) p) =
      algebraMap ℚ ℝ (MvPolynomial.aeval (entries (1 : BigMatrix ℚ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hp]
    congr 1
    by_cases hi : i.1 = i.2 <;> simp [entries, Matrix.one_apply, hi]

theorem differential_map (v : Coordinates → ℝ) (p : MvPolynomial Coordinates ℚ) :
    differential (entries (1 : BigMatrix ℝ)) v (MvPolynomial.map (algebraMap ℚ ℝ) p) =
      ∑ i, v i *
        algebraMap ℚ ℝ (MvPolynomial.aeval (entries (1 : BigMatrix ℚ)) (MvPolynomial.pderiv i p)) := by
  rw [differential_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.pderiv_map]
  exact congrArg (v i * ·) (eval_map (MvPolynomial.pderiv i p))

/-- The directional derivative along a curve defined over the whole real line. -/
theorem differential_line_zero (z v : Coordinates → ℝ) (p : MvPolynomial Coordinates ℝ)
    (h : ∀ t : ℝ, MvPolynomial.aeval (fun i => z i + t * v i) p = 0) :
    differential z v p = 0 := by
  let pol : ℝ[X] := MvPolynomial.aeval
    (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i)) p
  have heval (t : ℝ) : pol.eval t = MvPolynomial.aeval (fun i => z i + t * v i) p := by
    let ev : ℝ[X] →ₐ[ℝ] ℝ := Polynomial.aeval t
    have he : ev.comp (MvPolynomial.aeval
        (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i))) =
        MvPolynomial.aeval (fun i => z i + t * v i) := by
      ext i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ev, map_add, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self_apply]
    exact congrArg (fun f : MvPolynomial Coordinates ℝ →ₐ[ℝ] ℝ => f p) he
  have hz : pol = 0 := Polynomial.funext fun t => by rw [heval, h, Polynomial.eval_zero]
  let ev : ℝ[X] →ₐ[ℝ] DualNumber ℝ := Polynomial.aeval DualNumber.eps
  have he : ev.comp (MvPolynomial.aeval
      (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i))) = dualEval z v := by
    ext i : 1
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, dualEval_X]
    apply TrivSqZeroExt.ext <;> simp [ev, TrivSqZeroExt.algebraMap_eq_inl]
  have hval : ev pol = dualEval z v p :=
    congrArg (fun f : MvPolynomial Coordinates ℝ →ₐ[ℝ] DualNumber ℝ => f p) he
  unfold differential
  rw [← hval, hz, map_zero, TrivSqZeroExt.snd_zero]

end Differential


abbrev Big := BigMatrix ℝ
abbrev Small := SmallMatrix ℝ
abbrev Rational := BigMatrix ℚ

def duplicateHom : Small →ₐ[ℝ] Big where
  toFun := duplicate
  map_zero' := Matrix.blockDiagonal_zero
  map_one' := by
    change Matrix.blockDiagonal (1 : Fin 2 → Small) = 1
    exact Matrix.blockDiagonal_one
  map_add' a b := by
    change Matrix.blockDiagonal ((fun _ : Fin 2 => a) + fun _ => b) = _
    exact Matrix.blockDiagonal_add _ _
  map_mul' a b := by simpa only [duplicate] using
    Matrix.blockDiagonal_mul (fun _ : Fin 2 => a) (fun _ : Fin 2 => b)
  commutes' r := by
    ext i j
    by_cases hij : i.2 = j.2
    · simp [duplicate, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply, hij,
        Prod.ext_iff]
    · simp [duplicate, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply, hij,
        Prod.ext_iff]

def conjugation (g : Bigˣ) : Big →ₐ[ℝ] Big where
  toFun a := (g : Big) * a * (↑g⁻¹ : Big)
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp only [mul_add, add_mul]
  map_mul' a b := by
    simp only [mul_assoc]
    rw [← mul_assoc (↑g⁻¹ : Big) (g : Big), Units.inv_mul, one_mul]
  commutes' r := by
    rw [← Algebra.commutes r (g : Big), mul_assoc, Units.mul_inv, mul_one]

def representation (g : Bigˣ) : Small →ₐ[ℝ] Big :=
  (conjugation g).comp duplicateHom

theorem representation_apply (g : Bigˣ) (m : Small) :
    representation g m = (g : Big) * duplicate m * (↑g⁻¹ : Big) := rfl

theorem duplicate_injective : Function.Injective duplicate := by
  intro a b hab
  ext i j
  have hdiag (m : Small) : duplicate m (i, 0) (j, 0) = m i j := by
    change (if (0 : Fin 2) = 0 then m i j else 0) = m i j
    exact if_pos rfl
  exact (hdiag a).symm.trans ((congrArg (fun m : Big => m (i, 0) (j, 0)) hab).trans (hdiag b))

theorem representation_injective (g : Bigˣ) : Function.Injective (representation g) := by
  intro a b hab
  apply duplicate_injective
  have h := congrArg (fun m : Big => (↑g⁻¹ : Big) * m * (g : Big)) hab
  simp only [representation_apply, ← mul_assoc, Units.inv_mul, one_mul] at h
  simpa only [mul_assoc, Units.inv_mul, mul_one] using h

def realAlgebra (g : Bigˣ) : Subalgebra ℝ Big := (representation g).range

def smallEquiv (g : Bigˣ) : Small ≃ₐ[ℝ] realAlgebra g :=
  AlgEquiv.ofInjective (representation g) (representation_injective g)

def rationalCast : Rational →ₐ[ℚ] Big :=
  (Algebra.ofId ℚ ℝ).mapMatrix

theorem rationalCast_apply (m : Rational) (i j : Index) :
    rationalCast m i j = algebraMap ℚ ℝ (m i j) := rfl

def rationalAlgebra (g : Bigˣ) : Subalgebra ℚ Rational :=
  ((realAlgebra g).restrictScalars ℚ).comap rationalCast

def rationalInclusion (g : Bigˣ) : rationalAlgebra g →ₐ[ℚ] realAlgebra g where
  toFun m := ⟨rationalCast m.val, m.property⟩
  map_zero' := Subtype.ext (map_zero rationalCast)
  map_one' := Subtype.ext (map_one rationalCast)
  map_add' a b := Subtype.ext (map_add rationalCast a.val b.val)
  map_mul' a b := Subtype.ext (map_mul rationalCast a.val b.val)
  commutes' r := Subtype.ext (rationalCast.commutes r)

theorem rationalInclusion_injective (g : Bigˣ) : Function.Injective (rationalInclusion g) := by
  intro a b hab
  apply Subtype.ext
  ext i j
  apply (algebraMap ℚ ℝ).injective
  exact congrArg (fun m : realAlgebra g => m.val i j) hab

theorem one_mem_points (g : Bigˣ) : (1 : Big) ∈ conjugatePoints g :=
  ⟨1, Matrix.det_one, (map_one (representation g)).symm⟩

theorem points_le_realAlgebra (g : Bigˣ) : conjugatePoints g ⊆ realAlgebra g := by
  rintro _ ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

def entryEquiv : Big ≃ₗ[ℝ] (Coordinates → ℝ) where
  toFun := entries
  invFun v i j := v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def linearEquation (f : (Coordinates → ℝ) →ₗ[ℝ] ℝ) : MvPolynomial Coordinates ℝ :=
  ∑ i, MvPolynomial.C (f (Pi.single i 1)) * MvPolynomial.X i

theorem finite_coordinate_sum (v : Coordinates → ℝ) :
    (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

theorem linearEquation_eval (f : (Coordinates → ℝ) →ₗ[ℝ] ℝ) (v : Coordinates → ℝ) :
    MvPolynomial.aeval v (linearEquation f) = f v := by
  simp only [linearEquation, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Algebra.algebraMap_self_apply]
  conv_rhs => rw [← finite_coordinate_sum v, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

theorem linearEquation_diff (f : (Coordinates → ℝ) →ₗ[ℝ] ℝ)
    (z v : Coordinates → ℝ) : differential z v (linearEquation f) = f v := by
  classical
  have hp (i : Coordinates) : MvPolynomial.pderiv i (linearEquation f) =
      MvPolynomial.C (f (Pi.single i 1)) := by
    simp [linearEquation, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_ite]
  rw [differential_eq_sum]
  simp only [hp, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  conv_rhs => rw [← finite_coordinate_sum v, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]

theorem tangent_mem_algebra (g : Bigˣ) (v : Big)
    (hv : ∀ p ∈ MvPolynomial.vanishingIdeal ℝ (entries '' conjugatePoints g),
      differential (entries (1 : Big)) (entries v) p = 0) :
    v ∈ realAlgebra g := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (realAlgebra g).toSubmodule v).1
  intro f hf
  let f' := f.comp entryEquiv.symm.toLinearMap
  have h : linearEquation f' ∈ MvPolynomial.vanishingIdeal ℝ (entries '' conjugatePoints g) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨m, hm, rfl⟩
    rw [linearEquation_eval]
    exact ((Submodule.mem_dualAnnihilator f).mp hf) m (points_le_realAlgebra g hm)
  have he := hv _ h
  rw [linearEquation_diff] at he
  exact he

def derivativeRow (p : MvPolynomial Coordinates ℚ) (i : Coordinates) : ℚ :=
  MvPolynomial.aeval (entries (1 : Rational)) (MvPolynomial.pderiv i p)

theorem cast_mem_algebra_of_rational_tangent (g : Bigˣ) (I : Ideal (MvPolynomial Coordinates ℚ))
    (hI : MvPolynomial.vanishingIdeal ℝ (entries '' conjugatePoints g) =
      I.map (MvPolynomial.map (algebraMap ℚ ℝ)))
    (m : Rational) (hm : ∀ p ∈ I, ∑ i, entries m i * derivativeRow p i = 0) :
    rationalCast m ∈ realAlgebra g := by
  apply tangent_mem_algebra
  let ev := dualEval (entries (1 : Big)) (entries (rationalCast m))
  have hle : I.map (MvPolynomial.map (algebraMap ℚ ℝ)) ≤ RingHom.ker ev.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    let q := (MvPolynomial.map (algebraMap ℚ ℝ)) p
    change ev q = 0
    apply TrivSqZeroExt.ext
    · rw [eval_fst, TrivSqZeroExt.fst_zero]
      have hq : q ∈ MvPolynomial.vanishingIdeal ℝ (entries '' conjugatePoints g) :=
        hI ▸ Ideal.mem_map_of_mem _ hp
      exact hq _ (Set.mem_image_of_mem _ (one_mem_points g))
    · change differential _ _ q = 0
      rw [differential_map]
      simpa only [map_sum, map_mul, map_zero, derivativeRow, entries, rationalCast_apply] using
        congrArg (algebraMap ℚ ℝ) (hm p hp)
  intro p hp
  exact congrArg TrivSqZeroExt.snd (hle (hI ▸ hp))


section Descent

variable (g : Bigˣ)

/-- The real span of the matrices in the conjugate algebra with rational entries. -/
def rationalSpan : Submodule ℝ (realAlgebra g) :=
  Submodule.span ℝ (Set.range (rationalInclusion g))

theorem span_mul {a b : realAlgebra g}
    (ha : a ∈ rationalSpan g) (hb : b ∈ rationalSpan g) : a * b ∈ rationalSpan g := by
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact Submodule.subset_span ⟨x * y, map_mul _ _ _⟩
  | zero_left y hy => simp
  | zero_right x hx => simp
  | add_left x y z hx hy hz h₁ h₂ =>
    rw [add_mul]
    exact (rationalSpan g).add_mem h₁ h₂
  | add_right x y z hx hy hz h₁ h₂ =>
    rw [mul_add]
    exact (rationalSpan g).add_mem h₁ h₂
  | smul_left r x y hx hy h =>
    rw [smul_mul_assoc]
    exact (rationalSpan g).smul_mem r h
  | smul_right r x y hx hy h =>
    rw [mul_smul_comm]
    exact (rationalSpan g).smul_mem r h

/-- Expand each real coordinate in a rational basis and take its component matrices. -/
theorem rational_directions_span (I : Ideal (MvPolynomial Coordinates ℚ))
    (hI : MvPolynomial.vanishingIdeal ℝ (entries '' conjugatePoints g) =
      I.map (MvPolynomial.map (algebraMap ℚ ℝ)))
    (v : realAlgebra g)
    (hv : ∀ p ∈ I, ∑ i, entries v.val i * algebraMap ℚ ℝ (derivativeRow p i) = 0) :
    v ∈ rationalSpan g := by
  classical
  let basis := Module.Free.chooseBasis ℚ ℝ
  let component (k : Module.Free.ChooseBasisIndex ℚ ℝ) : Rational :=
    fun i j => basis.repr (v.val i j) k
  have hm (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
      ∀ p ∈ I, ∑ i, entries (component k) i * derivativeRow p i = 0 := by
    intro p hp
    have h := congrArg (fun x : ℝ => basis.repr x k) (hv p hp)
    have hterm (i : Coordinates) :
        entries v.val i * algebraMap ℚ ℝ (derivativeRow p i) =
          derivativeRow p i • entries v.val i := by
      rw [Algebra.smul_def, mul_comm]
    simp only [hterm, map_sum, map_smul, map_zero, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, smul_eq_mul] at h
    simpa only [component, entries, mul_comm] using h
  let matrix (k : Module.Free.ChooseBasisIndex ℚ ℝ) : rationalAlgebra g :=
    ⟨component k, cast_mem_algebra_of_rational_tangent g I hI _ (hm k)⟩
  let indices := Finset.univ.biUnion (fun i : Coordinates => (basis.repr (entries v.val i)).support)
  have hsum : (∑ k ∈ indices, basis k • rationalInclusion g (matrix k)) = v := by
    apply Subtype.ext
    ext i j
    change (realAlgebra g).val (∑ k ∈ indices, basis k • rationalInclusion g (matrix k)) i j = v.val i j
    rw [map_sum]
    simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply]
    change (∑ k ∈ indices, basis k * algebraMap ℚ ℝ (basis.repr (v.val i j) k)) = v.val i j
    have hsupport : (basis.repr (v.val i j)).support ⊆ indices := by
      intro k hk
      exact Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _, hk⟩
    rw [← Finset.sum_subset hsupport (fun k _ hk => by
      rw [Finsupp.notMem_support_iff.mp hk, map_zero, mul_zero])]
    have hb := basis.linearCombination_repr (v.val i j)
    change (∑ k ∈ (basis.repr (v.val i j)).support, basis.repr (v.val i j) k • basis k) =
      v.val i j at hb
    simpa only [Algebra.smul_def, mul_comm] using hb
  rw [← hsum]
  exact (rationalSpan g).sum_mem fun k _ =>
    (rationalSpan g).smul_mem _ (Submodule.subset_span (Set.mem_range_self _))

set_option maxHeartbeats 1500000 in
theorem off_diagonal_span (I : Ideal (MvPolynomial Coordinates ℚ))
    (hI : MvPolynomial.vanishingIdeal ℝ (entries '' conjugatePoints g) =
      I.map (MvPolynomial.map (algebraMap ℚ ℝ)))
    (i j : Fin 4) (hij : i ≠ j) :
    smallEquiv g (Matrix.single i j 1) ∈ rationalSpan g := by
  apply rational_directions_span g I hI
  intro p hp
  let pR := (MvPolynomial.map (algebraMap ℚ ℝ)) p
  have hpR : pR ∈ MvPolynomial.vanishingIdeal ℝ (entries '' conjugatePoints g) :=
    hI ▸ Ideal.mem_map_of_mem _ hp
  have hzero : differential (entries (1 : Big))
      (entries ((smallEquiv g (Matrix.single i j 1)).val)) pR = 0 := by
    apply differential_line_zero
    intro t
    have he : (fun ij : Coordinates => entries (1 : Big) ij +
        t * entries ((smallEquiv g (Matrix.single i j 1)).val) ij) =
        entries (representation g (Matrix.transvection i j t)) := by
      have htr : Matrix.transvection i j t = 1 + t • Matrix.single i j (1 : ℝ) := by
        simp [Matrix.transvection, Matrix.smul_single]
      rw [htr, map_add, map_one, map_smul]
      rfl
    rw [he]
    exact hpR _ ⟨_, ⟨Matrix.transvection i j t, Matrix.det_transvection_of_ne i j hij t, rfl⟩, rfl⟩
  rw [differential_map] at hzero
  exact hzero

/-- Tangents to transvections give the off-diagonal matrix units, which generate the algebra. -/
theorem rational_span_top (I : Ideal (MvPolynomial Coordinates ℚ))
    (hI : MvPolynomial.vanishingIdeal ℝ (entries '' conjugatePoints g) =
      I.map (MvPolynomial.map (algebraMap ℚ ℝ))) : rationalSpan g = ⊤ := by
  have hs (i j : Fin 4) : smallEquiv g (Matrix.single i j 1) ∈ rationalSpan g := by
    by_cases hij : i = j
    · subst j
      obtain ⟨j, hj⟩ := exists_ne i
      have h := span_mul g (off_diagonal_span g I hI i j hj.symm)
        (off_diagonal_span g I hI j i hj)
      rw [← map_mul, Matrix.single_mul_single_same, mul_one] at h
      exact h
    · exact off_diagonal_span g I hI i j hij
  let basis := Matrix.stdBasis ℝ (Fin 4) (Fin 4)
  have hall : (⊤ : Submodule ℝ Small) ≤ (rationalSpan g).comap (smallEquiv g).toLinearMap := by
    rw [← basis.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i,j⟩, rfl⟩
    change smallEquiv g (basis (i,j)) ∈ rationalSpan g
    rw [Matrix.stdBasis_eq_single]
    exact hs i j
  apply top_unique
  intro x _
  have h := hall (show (smallEquiv g).symm x ∈ (⊤ : Submodule ℝ Small) from trivial)
  change smallEquiv g ((smallEquiv g).symm x) ∈ rationalSpan g at h
  simpa only [AlgEquiv.apply_symm_apply] using h


/-- Extend a rational ideal by taking the real span of its elements. -/
def extendedIdealSpan (J : Ideal (rationalAlgebra g)) : Submodule ℝ (realAlgebra g) :=
  Submodule.span ℝ (rationalInclusion g '' (J : Set (rationalAlgebra g)))

theorem extendedIdeal_absorb (J : Ideal (rationalAlgebra g)) [J.IsTwoSided]
    {a b : realAlgebra g} (ha : a ∈ rationalSpan g) (hb : b ∈ extendedIdealSpan g J) :
    a * b ∈ extendedIdealSpan g J ∧ b * a ∈ extendedIdealSpan g J := by
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨Submodule.subset_span ⟨x * y, J.mul_mem_left x hy, map_mul _ _ _⟩,
      Submodule.subset_span ⟨y * x, J.mul_mem_right x hy, map_mul _ _ _⟩⟩
  | zero_left y hy =>
    simp only [zero_mul, mul_zero]
    exact ⟨(extendedIdealSpan g J).zero_mem, (extendedIdealSpan g J).zero_mem⟩
  | zero_right x hx =>
    simp only [zero_mul, mul_zero]
    exact ⟨(extendedIdealSpan g J).zero_mem, (extendedIdealSpan g J).zero_mem⟩
  | add_left x y z hx hy hz h₁ h₂ =>
    rw [add_mul, mul_add]
    exact ⟨(extendedIdealSpan g J).add_mem h₁.1 h₂.1, (extendedIdealSpan g J).add_mem h₁.2 h₂.2⟩
  | add_right x y z hx hy hz h₁ h₂ =>
    rw [mul_add, add_mul]
    exact ⟨(extendedIdealSpan g J).add_mem h₁.1 h₂.1, (extendedIdealSpan g J).add_mem h₁.2 h₂.2⟩
  | smul_left r x y hx hy h =>
    rw [smul_mul_assoc, mul_smul_comm]
    exact ⟨(extendedIdealSpan g J).smul_mem r h.1, (extendedIdealSpan g J).smul_mem r h.2⟩
  | smul_right r x y hx hy h =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨(extendedIdealSpan g J).smul_mem r h.1, (extendedIdealSpan g J).smul_mem r h.2⟩

def extendedIdeal (hs : rationalSpan g = ⊤) (J : Ideal (rationalAlgebra g)) [J.IsTwoSided] :
    Ideal (realAlgebra g) where
  carrier := extendedIdealSpan g J
  zero_mem' := (extendedIdealSpan g J).zero_mem
  add_mem' := (extendedIdealSpan g J).add_mem
  smul_mem' a _ hb :=
    (extendedIdeal_absorb g J (hs ▸ (Submodule.mem_top : a ∈ (⊤ : Submodule ℝ (realAlgebra g)))) hb).1

theorem extendedIdeal_twoSided (hs : rationalSpan g = ⊤) (J : Ideal (rationalAlgebra g))
    [J.IsTwoSided] : (extendedIdeal g hs J).IsTwoSided where
  mul_mem_of_left b ha :=
    (extendedIdeal_absorb g J (hs ▸ (Submodule.mem_top : b ∈ (⊤ : Submodule ℝ (realAlgebra g)))) ha).2

theorem exists_rat_projection :
    ∃ π : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, π (algebraMap ℚ ℝ q) = q := by
  let emb := (Algebra.ofId ℚ ℝ).toLinearMap
  obtain ⟨π, hπ⟩ := emb.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  exact ⟨π, fun q => congrArg (fun f : ℚ →ₗ[ℚ] ℚ => f q) hπ⟩

theorem one_mem_descends (J : Ideal (rationalAlgebra g))
    (h : (1 : realAlgebra g) ∈ extendedIdealSpan g J) : (1 : rationalAlgebra g) ∈ J := by
  obtain ⟨π, hπ⟩ := exists_rat_projection
  have recover (x : realAlgebra g) (hx : x ∈ extendedIdealSpan g J) :
      ∀ r : ℝ, ∃ a ∈ J, a.val = π.mapMatrix (r • x.val) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rintro r
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨π r • a, ?_, ?_⟩
      · rw [Algebra.smul_def]
        exact J.mul_mem_left _ ha
      · ext i j
        change π r * a.val i j = π (r * algebraMap ℚ ℝ (a.val i j))
        rw [mul_comm r, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    | zero =>
      intro r
      exact ⟨0, J.zero_mem, by simp⟩
    | add x y hx hy ihx ihy =>
      intro r
      obtain ⟨a, ha, he⟩ := ihx r
      obtain ⟨b, hb, hf⟩ := ihy r
      exact ⟨a + b, J.add_mem ha hb, by
        change a.val + b.val = π.mapMatrix (r • (x.val + y.val))
        rw [smul_add, map_add, he, hf]⟩
    | smul r x hx ih =>
      intro s
      obtain ⟨a, ha, he⟩ := ih (s * r)
      refine ⟨a, ha, ?_⟩
      change a.val = π.mapMatrix (s • r • x.val)
      simpa only [smul_smul] using he
  obtain ⟨a, ha, he⟩ := recover 1 h 1
  suffices a = 1 by rwa [← this]
  apply Subtype.ext
  ext i j
  have hij := congrArg (fun m : Rational => m i j) he
  change a.val i j = π ((1 : ℝ) * (1 : Big) i j) at hij
  rw [one_mul] at hij
  have hc : (1 : Big) i j = algebraMap ℚ ℝ ((1 : Rational) i j) := by
    rw [← rationalCast_apply, map_one]
  rw [hc, hπ] at hij
  exact hij

/-- A proper nonzero two-sided ideal would extend to a proper nonzero real ideal. -/
theorem rational_simple (hs : rationalSpan g = ⊤) : IsSimpleRing (rationalAlgebra g) := by
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, ?_⟩
  intro J hJ
  by_cases hbot : J = ⊥
  · exact Or.inl hbot
  right
  let _ : IsSimpleRing (realAlgebra g) :=
    IsSimpleRing.of_ringEquiv (smallEquiv g).toRingEquiv inferInstance
  let K := extendedIdeal g hs J
  have hK := extendedIdeal_twoSided g hs J
  rcases (isSimpleRing_iff_isTwoSided_imp.mp (inferInstance : IsSimpleRing (realAlgebra g))).2
      K hK with h | h
  · obtain ⟨a, ha, hn⟩ := J.ne_bot_iff.mp hbot
    have hj : rationalInclusion g a ∈ K :=
      Submodule.subset_span ⟨a, ha, rfl⟩
    rw [h, Ideal.mem_bot] at hj
    exact (hn ((rationalInclusion_injective g) (hj.trans (map_zero _).symm))).elim
  · apply Ideal.eq_top_of_isUnit_mem J _ isUnit_one
    apply one_mem_descends g J
    change (1 : realAlgebra g) ∈ K
    simp [h]

theorem rational_dimension (hs : rationalSpan g = ⊤) :
    16 ≤ Module.finrank ℚ (rationalAlgebra g) := by
  let basis := Module.finBasis ℚ (rationalAlgebra g)
  let rs := Submodule.span ℝ (Set.range (fun i => rationalInclusion g (basis i)))
  have hx : rationalSpan g ≤ rs := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    rw [← basis.sum_repr x, map_sum]
    refine rs.sum_mem fun i _ => ?_
    rw [map_smul, ← algebraMap_smul ℝ]
    exact rs.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have ht : rs = ⊤ := top_unique (hs ▸ hx)
  have hb := finrank_le_of_span_eq_top ht
  rw [← (smallEquiv g).toLinearEquiv.finrank_eq, Module.finrank_matrix] at hb
  simpa using hb

open scoped Matrix in
def evaluateVector (v : Index → ℚ) : rationalAlgebra g →ₗ[ℚ] (Index → ℚ) where
  toFun a := a.val *ᵥ v
  map_add' _ _ := Matrix.add_mulVec _ _ _
  map_smul' _ _ := Matrix.smul_mulVec _ _ _

open scoped Matrix in
/-- A division algebra of dimension at least sixteen cannot act on an eight-dimensional
rational module, since evaluation on a nonzero vector would be injective. -/
theorem nonunit (hs : rationalSpan g = ⊤) :
    ∃ a : rationalAlgebra g, a ≠ 0 ∧ ¬ IsUnit a := by
  let v : Index → ℚ := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    have he := congrFun h (0, 0)
    norm_num [v] at he
  have hinj : ¬ Function.Injective (evaluateVector g v) := by
    intro h
    have he := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi_fintype] at he
    have hdim := rational_dimension g hs
    simp [Index] at he
    omega
  obtain ⟨a, ha, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (evaluateVector g v).ker ≠ ⊥ from fun h => hinj (LinearMap.ker_eq_bot.mp h))
  refine ⟨a, hn, ?_⟩
  rintro ⟨u, rfl⟩
  let inv : Rational := (↑u⁻¹ : rationalAlgebra g).val
  have he : ((u : rationalAlgebra g).val) *ᵥ v = 0 := ha
  have hmul : inv * ((u : rationalAlgebra g).val) = 1 :=
    congrArg (fun a : rationalAlgebra g => a.val) (Units.inv_mul u)
  apply hv
  rw [← Matrix.one_mulVec v, ← hmul, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]


end Descent

section Diagonal

variable {n : ℕ} {D : Type} [DivisionRing D] [Algebra ℚ D]

def slot (i : Fin n) (t : ℚ) : Matrix (Fin n) (Fin n) D :=
  Matrix.diagonal fun k => if k = i then algebraMap ℚ D t else 1

def pairSlots (i j : Fin n) (t : ℚˣ) : Matrix (Fin n) (Fin n) D :=
  Matrix.diagonal fun k =>
    if k = i then algebraMap ℚ D t.val
    else if k = j then algebraMap ℚ D (t⁻¹ : ℚˣ).val else 1

def swapMatrix (i j : Fin n) : Matrix (Fin n) (Fin n) D :=
  (Equiv.swap i j).permMatrix D

omit [Algebra ℚ D] in
theorem swapMatrix_mul_self (i j : Fin n) :
    (swapMatrix i j : Matrix (Fin n) (Fin n) D) * swapMatrix i j = 1 := by
  unfold swapMatrix
  rw [← Matrix.permMatrix_mul]
  have he : Equiv.swap i j * Equiv.swap i j = 1 := by
    apply Equiv.ext
    intro k
    exact Equiv.swap_apply_self i j k
  rw [he, Matrix.permMatrix_one]

theorem slot_mul_slot (i : Fin n) (s t : ℚ) :
    (slot i s : Matrix (Fin n) (Fin n) D) * slot i t = slot i (s * t) := by
  rw [slot, slot, slot, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hk : k = i
  · simpa only [if_pos hk, Pi.mul_apply] using (map_mul (algebraMap ℚ D) s t).symm
  · simp [hk]

theorem slot_one (i : Fin n) : (slot i 1 : Matrix (Fin n) (Fin n) D) = 1 := by
  simp [slot, Matrix.diagonal_one]

theorem swap_slot (i j : Fin n) (t : ℚ) :
    (swapMatrix i j : Matrix (Fin n) (Fin n) D) * slot i t * swapMatrix i j = slot j t := by
  unfold swapMatrix slot Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  simp only [Matrix.submatrix_apply, id_eq]
  have h : (Equiv.swap i j).symm = Equiv.swap i j := Equiv.symm_swap i j
  rw [h]
  have heq : Equiv.swap i j a = i ↔ a = j := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  simp [Matrix.diagonal_apply, heq]

theorem pair_eq_slot_product (i j : Fin n) (hij : i ≠ j) (t : ℚˣ) :
    (pairSlots i j t : Matrix (Fin n) (Fin n) D) = slot i t.val * slot j (t⁻¹ : ℚˣ).val := by
  rw [pairSlots, slot, slot, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp [hij]
  · by_cases hj : k = j
    · simp only [if_neg hi, if_pos hj, one_mul]
    · simp only [if_neg hi, if_neg hj, one_mul]

theorem pair_eq_commutator (i j : Fin n) (hij : i ≠ j) (t : ℚˣ) :
    (pairSlots i j t : Matrix (Fin n) (Fin n) D) =
      slot i t.val * (swapMatrix i j * slot i (t⁻¹ : ℚˣ).val * swapMatrix i j) := by
  rw [swap_slot, pair_eq_slot_product i j hij]

theorem pair_one (i j : Fin n) :
    (pairSlots i j 1 : Matrix (Fin n) (Fin n) D) = 1 := by
  simp [pairSlots, Matrix.diagonal_one]

theorem pair_mul (i j : Fin n) (s t : ℚˣ) :
    (pairSlots i j (s * t) : Matrix (Fin n) (Fin n) D) = pairSlots i j s * pairSlots i j t := by
  rw [pairSlots, pairSlots, pairSlots, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hi : k = i
  · simp only [if_pos hi, Units.val_mul, map_mul]
  · by_cases hj : k = j
    · simp only [if_neg hi, if_pos hj]
      rw [show (s * t)⁻¹ = s⁻¹ * t⁻¹ by rw [mul_inv_rev, mul_comm], Units.val_mul, map_mul]
    · simp only [if_neg hi, if_neg hj, one_mul]

theorem pair_shape (i j : Fin n) (hij : i ≠ j) (t : ℚˣ) :
    pairSlots i j t =
      t.val • (Matrix.single i i (1 : D)) +
      (t⁻¹ : ℚˣ).val • Matrix.single j j 1 +
      (1 - Matrix.single i i 1 - Matrix.single j j 1) := by
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  by_cases h : a = b
  · subst b
    by_cases ha : a = i
    · subst a
      simp [pairSlots, Ne.symm hij, Algebra.smul_def]
    · by_cases hb : a = j
      · subst a
        simp [pairSlots, hij, Ne.symm hij, Algebra.smul_def]
      · simp [pairSlots, ha, hb, Ne.symm ha, Ne.symm hb, Algebra.smul_def]
  · have hi : ¬ (i = a ∧ i = b) := by rintro ⟨rfl, rfl⟩; exact h rfl
    have hj : ¬ (j = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact h rfl
    simp [pairSlots, h, hi, hj, Algebra.smul_def]

end Diagonal

section Torus

variable (g : Bigˣ)

def smallRepresentation : rationalAlgebra g →ₐ[ℚ] Small :=
  ((smallEquiv g).symm.toAlgHom.restrictScalars ℚ).comp (rationalInclusion g)

theorem belong_of_det_one (x : rationalAlgebra g) (hx : (smallRepresentation g x).det = 1) :
    rationalCast x.val ∈ conjugatePoints g := by
  refine ⟨smallRepresentation g x, hx, ?_⟩
  have e := (smallEquiv g).apply_symm_apply (rationalInclusion g x)
  exact (congrArg (fun y : realAlgebra g => y.val) e).symm

def coeffs {n : ℕ} {D : Type} [DivisionRing D] [Algebra ℚ D]
    (e : rationalAlgebra g ≃ₐ[ℚ] Matrix (Fin n) (Fin n) D) (i j : Fin n) :
    ℤ →₀ Rational :=
  Finsupp.single (1 : ℤ) (e.symm (Matrix.single i i 1)).val +
  Finsupp.single (-1 : ℤ) (e.symm (Matrix.single j j 1)).val +
  Finsupp.single (0 : ℤ) (e.symm (1 - Matrix.single i i 1 - Matrix.single j j 1)).val

theorem eval_coeffs {n : ℕ} {D : Type} [DivisionRing D] [Algebra ℚ D]
    (e : rationalAlgebra g ≃ₐ[ℚ] Matrix (Fin n) (Fin n) D) (i j : Fin n) (hij : i ≠ j) (t : ℚˣ) :
    evalLaurent (coeffs g e i j) t = (e.symm (pairSlots i j t)).val := by
  rw [pair_shape i j hij]
  simp only [map_add, map_smul, Subalgebra.coe_add, Subalgebra.coe_smul]
  unfold evalLaurent coeffs
  rw [Finsupp.sum_add_index' (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _),
    Finsupp.sum_add_index' (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)]
  have hsingle (k : ℤ) (m : Rational) :
      (Finsupp.single k m).sum (fun l a => (t.val ^ l) • a) = (t.val ^ k) • m :=
    Finsupp.sum_single_index (h := fun l (a : Rational) => (t.val ^ l) • a) (smul_zero _)
  rw [hsingle, hsingle, hsingle, zpow_one, zpow_neg_one, zpow_zero, one_smul,
    Units.val_inv_eq_inv_val]

/-- The two reciprocal diagonal slots form a commutator, which has determinant one. -/
theorem det_pair {n : ℕ} {D : Type} [DivisionRing D] [Algebra ℚ D]
    (f : Matrix (Fin n) (Fin n) D →ₐ[ℚ] Small) (i j : Fin n) (hij : i ≠ j) (t : ℚˣ) :
    (f (pairSlots i j t)).det = 1 := by
  have h₁ : (f (slot i t.val)).det * (f (slot i (t⁻¹ : ℚˣ).val)).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, slot_mul_slot, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, slot_one, map_one, Matrix.det_one]
  have h₂ : (f (swapMatrix i j)).det * (f (swapMatrix i j)).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, swapMatrix_mul_self, map_one, Matrix.det_one]
  rw [pair_eq_commutator i j hij]
  simp only [map_mul, Matrix.det_mul]
  calc
    _ = ((f (slot i t.val)).det * (f (slot i (t⁻¹ : ℚˣ).val)).det) *
        ((f (swapMatrix i j)).det * (f (swapMatrix i j)).det) := by ring
    _ = 1 := by rw [h₁, h₂, one_mul]

theorem split_from_blocks {n : ℕ} {D : Type} [DivisionRing D] [Algebra ℚ D]
    (e : rationalAlgebra g ≃ₐ[ℚ] Matrix (Fin n) (Fin n) D) (i j : Fin n) (hij : i ≠ j) :
    HasSplitCocharacter (conjugatePoints g) := by
  refine ⟨coeffs g e i j, ?_, ?_, ?_, ?_⟩
  · rw [eval_coeffs g e i j hij, pair_one, map_one]
    rfl
  · intro s t
    rw [eval_coeffs g e i j hij, eval_coeffs g e i j hij, eval_coeffs g e i j hij, pair_mul, map_mul]
    rfl
  · let two : ℚˣ := Units.mk0 2 (by norm_num)
    refine ⟨two, ?_⟩
    rw [eval_coeffs g e i j hij]
    intro h
    have he : e.symm (pairSlots i j two) = 1 := Subtype.ext h
    have hpair : (pairSlots i j two : Matrix (Fin n) (Fin n) D) = 1 :=
      e.symm.injective (he.trans (map_one e.symm).symm)
    have hx := congrArg (fun m : Matrix (Fin n) (Fin n) D => m i i) hpair
    simp only [pairSlots, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hx
    have hf : (2 : ℚ) = 1 := (algebraMap ℚ D).injective (hx.trans (map_one _).symm)
    norm_num at hf
  · intro t
    rw [eval_coeffs g e i j hij]
    apply belong_of_det_one
    exact det_pair ((smallRepresentation g).comp e.symm.toAlgHom) i j hij t

theorem split_of_rational_span (hs : rationalSpan g = ⊤) :
    HasSplitCocharacter (conjugatePoints g) := by
  let _ : IsSimpleRing (rationalAlgebra g) := rational_simple g hs
  let _ : IsArtinianRing (rationalAlgebra g) := isArtinian_of_tower ℚ
    (inferInstance : IsArtinian ℚ (rationalAlgebra g))
  obtain ⟨n, hn, D, hD, hAlg, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing ℚ (rationalAlgebra g)
  have hn' : 1 < n := by
    by_contra! h
    have hn0 := NeZero.ne n
    have hn1 : n = 1 := by omega
    subst n
    obtain ⟨a, ha, hau⟩ := nonunit g hs
    let f : rationalAlgebra g ≃+* D := e.toRingEquiv.trans Matrix.uniqueRingEquiv
    have hf : f a ≠ 0 := fun h => ha (f.injective (h.trans (map_zero f).symm))
    exact hau (IsUnit.map f.symm ((isUnit_iff_ne_zero.mpr hf)) |> fun h => by simpa using h)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn'⟩
  apply split_from_blocks g e i j
  intro h
  have he : (0 : ℕ) = 1 := congrArg Fin.val h
  omega

end Torus

end

end OMA.X_mo_456984

open OMA.X_mo_456984 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456984.main) := by
  rintro ⟨g, _, ⟨I, hI⟩, hno⟩
  exact hno (split_of_rational_span g (rational_span_top g I hI))
