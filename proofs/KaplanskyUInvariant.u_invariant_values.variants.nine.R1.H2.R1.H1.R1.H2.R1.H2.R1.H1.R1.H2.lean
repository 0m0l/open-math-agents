import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @xdaybreakerx

/-!
# Pfister's theorem on ten-dimensional forms in `I^3`

Proof of `KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2`: an anisotropic ten-dimensional diagonal form is not
Witt-equivalent to a sum of scaled three-fold Pfister forms (Pfister 1966).

Route: a nondegenerate ten-form with trivial signed discriminant and split Clifford algebra is
isotropic (spinor argument over the algebraic closure, then descent of a kernel vector); a form
in `I^3` has these invariants (Clifford algebras of scaled Pfister sums split, transported
through a stable presentation of the Witt ring). The encoding (a linear equivalence carrying
hyperbolic planes `x.1 * x.2`) is turned into an isometry of diagonal forms, and isometric
diagonal forms have the same class in the presented Witt ring.
-/

/-! Dimension bounds for the division-algebra part of a Clifford algebra
after finite scalar extension. -/

namespace PfTenKNCliffordIndex

open scoped Matrix.Module TensorProduct
open TensorProduct

/-- A representation of a division algebra on matrix columns imposes a
divisibility condition on their dimension over the base field. -/
theorem finrank_dvd_of_matrix_representation {F D B ι : Type*}
    [Field F] [DivisionRing D] [Ring B] [Algebra F D] [Algebra F B]
    [FiniteDimensional F B] [Fintype ι] [DecidableEq ι] (f : D →ₐ[F] Matrix ι ι B) :
    Module.finrank F D ∣ Fintype.card ι * Module.finrank F B := by
  let M := ι → B
  let _ : Module D M := Module.compHom M f.toRingHom
  let _ : IsScalarTower F D M := IsScalarTower.of_algebraMap_smul fun a v => by
    change f (algebraMap F D a) • v = a • v
    rw [f.commutes]
    have hs : algebraMap F (Matrix ι ι B) a = Matrix.scalar ι (algebraMap F B a) := by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hs, Matrix.Module.scalar_smul]
    ext i
    exact Algebra.smul_def a (v i) |>.symm
  have h := Module.finrank_dvd_finrank_right F D M
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h

private theorem finrank_scalar_extension {F E D : Type*}
    [Field F] [Field E] [Algebra F E] [Ring D] [Algebra F D]
    [FiniteDimensional F D] :
    Module.finrank E (E ⊗[F] D) = Module.finrank F D := by
  let b := Module.Free.chooseBasis F D
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex F D)
  exact (Module.finrank_eq_card_basis (b.baseChange E)).trans
    (Module.finrank_eq_card_basis b).symm

/-- If the scalar extension of a division algebra is written as a matrix
algebra over another division algebra, the matrix size divides the extension
degree. -/
theorem matrix_size_dvd_extension_degree {F E D D' ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [DivisionRing D] [DivisionRing D'] [Algebra F D] [Algebra E D']
    [FiniteDimensional F D] [FiniteDimensional E D']
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : (E ⊗[F] D) ≃ₐ[E] Matrix ι ι D') :
    Fintype.card ι ∣ Module.finrank F E := by
  let _ : Algebra F D' := Algebra.compHom D' (algebraMap F E)
  let _ : IsScalarTower F E D' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : FiniteDimensional F D' := Module.Finite.trans E D'
  let f : D →ₐ[F] Matrix ι ι D' :=
    (e.restrictScalars F).toAlgHom.comp Algebra.TensorProduct.includeRight
  have h := finrank_dvd_of_matrix_representation f
  have hD' := Module.finrank_mul_finrank F E D'
  rw [← hD'] at h
  have hd := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_matrix] at hd
  rw [finrank_scalar_extension] at hd
  rw [hd] at h
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hdim : 0 < Module.finrank E D' := Module.finrank_pos
  have hcancel : (Fintype.card ι * Module.finrank E D') * Fintype.card ι ∣
      (Fintype.card ι * Module.finrank E D') * Module.finrank F E := by
    convert h using 1 <;> ac_rfl
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hcard hdim) hcancel

/-- A central division algebra remains simple after finite scalar extension.
Choose a nonzero element of a two-sided ideal with the fewest nonzero
coefficients in a basis of the extension field. Normalize a coefficient to
one. Commutators with the original algebra then have strictly smaller support
and must vanish, forcing every coefficient to be central. -/
theorem simple_tensor_of_central_division {F E D : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] :
    IsSimpleRing (E ⊗[F] D) := by
  classical
  let ι := Module.Free.ChooseBasisIndex F E
  let b : Module.Basis ι F E := Module.Free.chooseBasis F E
  let _ : Fintype ι := Fintype.ofFinite ι
  let c (i : ι) : E ⊗[F] D →ₗ[F] D :=
    (TensorProduct.lid F D).toLinearMap.comp (TensorProduct.map (b.coord i) LinearMap.id)
  have ct (i : ι) (x : E) (d : D) : c i (x ⊗ₜ[F] d) = b.repr x i • d := by
    simp [c, Module.Basis.coord_apply]
  have expand (z : E ⊗[F] D) : (∑ i, b i ⊗ₜ[F] c i z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x d =>
      simp only [ct, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
  have cr (i : ι) (z : E ⊗[F] D) (d : D) :
      c i (z * (1 ⊗ₜ[F] d)) = c i z * d := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x d' =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, ct]
    | add x y hx hy => simp [add_mul, hx, hy]
  have cl (i : ι) (z : E ⊗[F] D) (d : D) :
      c i ((1 ⊗ₜ[F] d) * z) = d * c i z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x d' =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, ct]
    | add x y hx hy => simp [mul_add, hx, hy]
  let support (z : E ⊗[F] D) := Finset.univ.filter fun i => c i z ≠ 0
  have member_iff (z : E ⊗[F] D) (i : ι) : i ∈ support z ↔ c i z ≠ 0 := by
    simp [support]
  apply isSimpleRing_iff_isTwoSided_imp.mpr
  refine ⟨inferInstance, ?_⟩
  intro I hI
  let _ : I.IsTwoSided := hI
  by_cases hb : I = ⊥
  · exact Or.inl hb
  right
  obtain ⟨z, hz, hne⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra! h
    apply hb
    apply eq_bot_iff.mpr
    intro x hx
    rw [h x hx]
    exact Ideal.zero_mem _
  let P (n : ℕ) : Prop := ∃ z ∈ I, z ≠ 0 ∧ (support z).card = n
  have hex : ∃ n, P n := ⟨_, z, hz, hne, rfl⟩
  obtain ⟨z, hz, hne, hmin⟩ := Nat.find_spec hex
  obtain ⟨j, hj⟩ : ∃ j, c j z ≠ 0 := by
    by_contra! h
    exact hne (by simpa only [h, TensorProduct.tmul_zero, Finset.sum_const_zero] using (expand z).symm)
  let w := z * (1 ⊗ₜ[F] (c j z)⁻¹)
  have hw : w ∈ I := I.mul_mem_right _ hz
  have hcj : c j w = 1 := by
    change c j (z * (1 ⊗ₜ[F] (c j z)⁻¹)) = 1
    rw [cr, mul_inv_cancel₀ hj]
  have hsw : support w = support z := by
    ext i
    rw [member_iff, member_iff]
    change c i (z * (1 ⊗ₜ[F] (c j z)⁻¹)) ≠ 0 ↔ c i z ≠ 0
    rw [cr]
    simp [hj]
  have hcomm (d : D) : (1 ⊗ₜ[F] d) * w - w * (1 ⊗ₜ[F] d) = 0 := by
    let v := (1 ⊗ₜ[F] d) * w - w * (1 ⊗ₜ[F] d)
    by_contra hzero
    have hv : v ∈ I := I.sub_mem (I.mul_mem_left _ hw) (I.mul_mem_right _ hw)
    have hsubset : support v ⊆ support w := by
      intro i hi
      rw [member_iff] at hi
      change c i ((1 ⊗ₜ[F] d) * w - w * (1 ⊗ₜ[F] d)) ≠ 0 at hi
      rw [map_sub, cl i w d, cr i w d] at hi
      rw [member_iff]
      intro h
      apply hi
      rw [h, mul_zero, zero_mul, sub_self]
    have hstrict : support v ⊂ support w := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsubset, fun he => ?_⟩
      have hjw : j ∈ support w := (member_iff _ _).2 (by simp [hcj])
      have hjv := (member_iff v j).1 (he.symm ▸ hjw)
      exact hjv (by simp [v, cl, cr, hcj])
    have hlt := Finset.card_lt_card hstrict
    rw [hsw, hmin] at hlt
    exact Nat.find_min hex hlt ⟨v, hv, hzero, rfl⟩
  have hcentral (i : ι) : c i w ∈ Subalgebra.center F D := by
    rw [Subalgebra.mem_center_iff]
    intro d
    have h := congrArg (c i) (hcomm d)
    simpa only [map_sub, cl, cr, map_zero, sub_eq_zero] using h
  have hlift (i : ι) : ∃ a : F, algebraMap F D a = c i w :=
    (Algebra.IsCentral.out (K := F) (D := D) (hcentral i))
  choose a ha using hlift
  have hscalar : w = algebraMap E (E ⊗[F] D) (∑ i, a i • b i) := by
    rw [← expand w, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ha i, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    rfl
  have hscalar0 : (∑ i, a i • b i) ≠ 0 := by
    intro he
    have hw0 : w = 0 := by simp [hscalar, he]
    exact one_ne_zero (hcj.symm.trans (by simp [hw0]))
  apply Ideal.eq_top_of_isUnit_mem I hw
  rw [hscalar]
  exact (isUnit_iff_ne_zero.mpr hscalar0).map (algebraMap E (E ⊗[F] D))

/-- A finite scalar extension of degree coprime to the dimension of a
central division algebra leaves it a division algebra. -/
theorem isUnit_tensor_of_coprime_degree {F E D : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hcop : Nat.Coprime (Module.finrank F E) (Module.finrank F D)) :
    ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  classical
  let A := E ⊗[F] D
  let _ : IsSimpleRing A := simple_tensor_of_central_division
  let _ : FiniteDimensional E A := Module.Finite.of_basis
    ((Module.Free.chooseBasis F D).baseChange E)
  let _ : IsArtinianRing A := IsArtinianRing.of_finite E A
  obtain ⟨n, hn, B, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite E A
  let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hd : n ∣ Module.finrank F E := by
    simpa only [Fintype.card_fin] using matrix_size_dvd_extension_degree e
  have hnD : n ∣ Module.finrank F D := by
    have he := e.toLinearEquiv.finrank_eq
    change Module.finrank E (E ⊗[F] D) = _ at he
    rw [finrank_scalar_extension, Module.finrank_matrix, Fintype.card_fin] at he
    exact ⟨n * Module.finrank E B, by rw [he, mul_assoc]⟩
  have hone := Nat.eq_one_of_dvd_coprimes hcop hd hnD
  subst n
  intro x hx
  have he : e x ≠ 0 := by simpa only [map_zero] using e.injective.ne hx
  let scalar : B →+* Matrix (Fin 1) (Fin 1) B := Matrix.scalar (Fin 1)
  have hscalar : scalar (e x 0 0) = e x := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simp [scalar, Matrix.scalar_apply]
  have hnz : e x 0 0 ≠ 0 := by
    intro hz
    exact he (hscalar.symm.trans (by rw [hz, map_zero]))
  have hu : IsUnit (e x) := hscalar ▸ (isUnit_iff_ne_zero.mpr hnz).map scalar
  simpa only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using hu.map e.symm.toAlgHom


/-- Scalar extension of a matrix algebra over the base field acts on its
coefficient algebra. -/
noncomputable def tensorMatrixEquiv {F E D ι : Type*}
    [Field F] [Field E] [Algebra F E] [Ring D] [Algebra F D]
    [Fintype ι] [DecidableEq ι] :
    (E ⊗[F] Matrix ι ι D) ≃ₐ[E] Matrix ι ι (E ⊗[F] D) := by
  let B := E ⊗[F] D
  let i : (E ⊗[F] Matrix ι ι D) ≃ₐ[E] E ⊗[F] (D ⊗[F] Matrix ι ι F) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) (matrixEquivTensor ι F D)
  let j : (E ⊗[F] (D ⊗[F] Matrix ι ι F)) ≃ₐ[E] B ⊗[F] Matrix ι ι F :=
    (Algebra.TensorProduct.assoc F F E E D (Matrix ι ι F)).symm
  let k : B ⊗[F] Matrix ι ι F ≃ₐ[F] Matrix ι ι B := (matrixEquivTensor ι F B).symm
  let kE : B ⊗[F] Matrix ι ι F ≃ₐ[E] Matrix ι ι B := AlgEquiv.ofRingEquiv
    (f := k.toRingEquiv) (fun a => by
      change k (algebraMap E B a ⊗ₜ[F] (1 : Matrix ι ι F)) = algebraMap E (Matrix ι ι B) a
      rw [matrixEquivTensor_apply_symm]
      ext x y
      by_cases h : x = y
      · subst y
        simp [Matrix.algebraMap_matrix_apply]
      · simp [Matrix.algebraMap_matrix_apply, h])
  exact i.trans (j.trans kE)

/-- If a matrix presentation has a central division coefficient algebra of
two-power dimension, an odd-degree extension keeps the same matrix size and
the scalar-extended coefficient algebra is still division. -/
theorem matrix_presentation_preserved_of_odd_degree {F E A D ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Ring A] [Algebra F A] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] [Fintype ι] [DecidableEq ι]
    (e : A ≃ₐ[F] Matrix ι ι D) (k : ℕ) (hk : Module.finrank F D = 2 ^ k)
    (hodd : Odd (Module.finrank F E)) :
    Nonempty ((E ⊗[F] A) ≃ₐ[E] Matrix ι ι (E ⊗[F] D)) ∧
      ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  constructor
  · exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e).trans tensorMatrixEquiv⟩
  · apply isUnit_tensor_of_coprime_degree
    rw [hk]
    apply Nat.prime_two.coprime_pow_of_not_dvd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff.mp hodd]
    decide

/-- Over an infinite field, a polynomial tensor product with a division
algebra has no zero divisors. Nonzero coordinates from two factors can be
kept simultaneously nonzero by evaluating at a suitable base-field point. -/
theorem noZeroDivisors_polynomialTensor {F D J : Type*}
    [Field F] [Infinite F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D] :
    NoZeroDivisors (MvPolynomial J F ⊗[F] D) := by
  classical
  let R := MvPolynomial J F
  let ι := Module.Free.ChooseBasisIndex F D
  let b : Module.Basis ι F D := Module.Free.chooseBasis F D
  let _ : Fintype ι := Fintype.ofFinite ι
  let c := b.baseChange R
  let specialize (p : J → F) : R ⊗[F] D →ₐ[F] D :=
    (Algebra.TensorProduct.lid F D).toAlgHom.comp
      (Algebra.TensorProduct.map (MvPolynomial.aeval p) (AlgHom.id F D))
  have eval_coeff (p : J → F) (z : R ⊗[F] D) (i : ι) :
      b.repr (specialize p z) i = MvPolynomial.eval p (c.repr z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r d =>
      change b.repr (MvPolynomial.eval p r • d) i =
        MvPolynomial.eval p ((b.baseChange R).repr (r ⊗ₜ[F] d) i)
      rw [Module.Basis.baseChange_repr_tmul, MvPolynomial.smul_eval, map_smul,
        Finsupp.smul_apply, smul_eq_mul, mul_comm]
    | add x y hx hy => simp [map_add, hx, hy]
  have coord (z : R ⊗[F] D) (hz : z ≠ 0) : ∃ i, c.repr z i ≠ 0 := by
    by_contra! h
    apply hz
    apply c.repr.injective
    ext i
    simp [h]
  constructor
  intro x y hxy
  by_contra! hn
  obtain ⟨i, hi⟩ := coord x hn.1
  obtain ⟨j, hj⟩ := coord y hn.2
  let r := c.repr x i * c.repr y j
  obtain ⟨p, hp⟩ : ∃ p : J → F, MvPolynomial.eval p r ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hi hj) (MvPolynomial.funext fun p => by rw [map_zero]; exact h p)
  have hpx : specialize p x ≠ 0 := by
    intro hz
    have he := eval_coeff p x i
    rw [hz, map_zero, Finsupp.zero_apply] at he
    exact hp (by simp [r, ← he])
  have hpy : specialize p y ≠ 0 := by
    intro hz
    have he := eval_coeff p y j
    rw [hz, map_zero, Finsupp.zero_apply] at he
    exact hp (by simp [r, ← he])
  exact (mul_ne_zero hpx hpy) (by simpa only [map_mul, map_zero] using congrArg (specialize p) hxy)

/-- A division algebra stays division over a multivariate rational function
field over an infinite base field. -/
theorem isUnit_rationalFunction_tensor {F E D J : Type*}
    [Field F] [Infinite F] [Field E] [Algebra F E]
    [Algebra (MvPolynomial J F) E] [IsScalarTower F (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] :
    ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  classical
  let R := MvPolynomial J F
  let T := R ⊗[F] D
  let A := E ⊗[F] D
  let _ : NoZeroDivisors T := noZeroDivisors_polynomialTensor
  let ι := Module.Free.ChooseBasisIndex F D
  let b : Module.Basis ι F D := Module.Free.chooseBasis F D
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : FiniteDimensional E A := Module.Finite.of_basis (b.baseChange E)
  let f : T →ₐ[F] A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom F R E) (AlgHom.id F D)
  have hf : Function.Injective f := by
    have hmap : f.toLinearMap = ((IsScalarTower.toAlgHom F R E).toLinearMap).rTensor D := by
      ext r d
      rfl
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := D)
      (IsScalarTower.toAlgHom F R E).toLinearMap (IsFractionRing.injective R E)
    rw [← hmap] at hinj
    exact hinj
  have clear (x : A) : ∃ d : E, d ≠ 0 ∧ ∃ z : T, f z = d • x := by
    let v (i : ι) := (b.baseChange E).repr x i
    let S := nonZeroDivisors R
    let d := IsLocalization.commonDenom S Finset.univ v
    let r (i : ι) := IsLocalization.integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
    have hr (i : ι) : algebraMap R E (r i) = algebraMap R E (d : R) * v i := by
      simpa only [r, d, S, Submonoid.smul_def, Algebra.smul_def] using
        IsLocalization.map_integerMultiple S Finset.univ v ⟨i, Finset.mem_univ i⟩
    refine ⟨algebraMap R E (d : R),
      (map_ne_zero_iff _ (IsFractionRing.injective R E)).2 (nonZeroDivisors.ne_zero d.2),
      ∑ i, r i ⊗ₜ[F] b i, ?_⟩
    have hterm (i : ι) : f (r i ⊗ₜ[F] b i) =
        algebraMap R E (d : R) • (v i • (b.baseChange E) i) := by
      change algebraMap R E (r i) ⊗ₜ[F] b i = _
      rw [hr, Module.Basis.baseChange_apply, smul_tmul', smul_tmul']
      simp
    simp only [map_sum, hterm, ← Finset.smul_sum, v, (b.baseChange E).sum_repr]
  let _ : NoZeroDivisors A := ⟨by
    intro x y hxy
    obtain ⟨d, hd, z, hz⟩ := clear x
    obtain ⟨e, he, w, hw⟩ := clear y
    have hp : z * w = 0 := by
      apply hf
      rw [map_mul, hz, hw, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hxy, smul_zero,
        smul_zero, map_zero]
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl ((smul_eq_zero.mp (hz.symm.trans (h ▸ map_zero f))).resolve_left hd)
    · exact Or.inr ((smul_eq_zero.mp (hw.symm.trans (h ▸ map_zero f))).resolve_left he)⟩
  let _ : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : DivisionRing A := divisionRingOfFiniteDimensional E A
  intro x hx
  exact isUnit_iff_ne_zero.mpr hx

/-- A division algebra stays division under a unirational extension, meaning
a field extension embedded in a purely transcendental extension. -/
theorem isUnit_unirational_tensor {F E G D J : Type*}
    [Field F] [Infinite F] [Field E] [Algebra F E] [Field G] [Algebra F G]
    [Algebra (MvPolynomial J F) G] [IsScalarTower F (MvPolynomial J F) G]
    [IsFractionRing (MvPolynomial J F) G]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] (emb : E →ₐ[F] G) :
    ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  let A := E ⊗[F] D
  let f : A →ₐ[F] G ⊗[F] D := Algebra.TensorProduct.map emb (AlgHom.id F D)
  have hf : Function.Injective f := by
    have hmap : f.toLinearMap = emb.toLinearMap.rTensor D := by
      ext r d
      rfl
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := D)
      emb.toLinearMap emb.injective
    rw [← hmap] at hinj
    exact hinj
  let _ : NoZeroDivisors A := ⟨by
    intro x y hxy
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have hfx : f x ≠ 0 := by simpa only [map_zero] using hf.ne hx
      obtain ⟨u, hu⟩ := isUnit_rationalFunction_tensor (J := J) (f x) hfx
      have hp : (↑u : G ⊗[F] D) * f y = 0 := by
        rw [hu, ← map_mul, hxy, map_zero]
      have hz : f y = 0 := by
        have h := congrArg (fun t => (↑u⁻¹ : G ⊗[F] D) * t) hp
        simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using h
      exact hf (hz.trans (map_zero f).symm)⟩
  let _ : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : FiniteDimensional E A :=
    Module.Finite.of_basis ((Module.Free.chooseBasis F D).baseChange E)
  let _ : DivisionRing A := divisionRingOfFiniteDimensional E A
  intro x hx
  exact isUnit_iff_ne_zero.mpr hx

/-- For a central finite-dimensional division algebra, the matrix
presentation persists under a unirational scalar extension. The finite
base-field case follows from Wedderburn's little theorem. -/
theorem matrix_presentation_preserved_of_unirational {F E G A D J ι : Type*}
    [Field F] [Field E] [Algebra F E] [Field G] [Algebra F G]
    [Algebra (MvPolynomial J F) G] [IsScalarTower F (MvPolynomial J F) G]
    [IsFractionRing (MvPolynomial J F) G]
    [Ring A] [Algebra F A] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] [Fintype ι] [DecidableEq ι]
    (e : A ≃ₐ[F] Matrix ι ι D) (emb : E →ₐ[F] G) :
    Nonempty ((E ⊗[F] A) ≃ₐ[E] Matrix ι ι (E ⊗[F] D)) ∧
      ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  refine ⟨⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e).trans tensorMatrixEquiv⟩, ?_⟩
  rcases finite_or_infinite F with hF | hF
  · let b := Module.Free.chooseBasis F D
    let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex F D)
    let _ : Finite D := Finite.of_injective b.equivFun b.equivFun.injective
    let _ : Field D := littleWedderburn D
    have hs : Function.Surjective (algebraMap F D) := fun d =>
      Algebra.IsCentral.out (K := F) (D := D) (by
        rw [Subalgebra.mem_center_iff]
        exact fun x => mul_comm x d)
    let f : F ≃ₐ[F] D := AlgEquiv.ofBijective (Algebra.ofId F D)
      ⟨(algebraMap F D).injective, hs⟩
    let g : E ⊗[F] D ≃ₐ[E] E :=
      (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) f.symm).trans
        (Algebra.TensorProduct.rid F E E)
    intro x hx
    have hg : g x ≠ 0 := by simpa only [map_zero] using g.injective.ne hx
    simpa only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
      (isUnit_iff_ne_zero.mpr hg).map g.symm.toAlgHom
  · exact isUnit_unirational_tensor (J := J) emb

end PfTenKNCliffordIndex

/-! Hyperbolic-plane splitting for the Witt index arguments on quadrics. -/

namespace PfTenKNWittSplitting

open QuadraticMap

def hyperbolicPlane (F : Type*) [Field F] : QuadraticForm F (F × F) :=
  linMulLin (LinearMap.fst F F F) (LinearMap.snd F F F)

@[simp]
theorem hyperbolicPlane_apply {F : Type*} [Field F] (x : F × F) :
    hyperbolicPlane F x = x.1 * x.2 := rfl

/-- An isotropic vector which pairs nontrivially with another vector belongs
to a hyperbolic pair. -/
theorem exists_hyperbolic_partner {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (x : V) (hx : q x = 0)
    (h : ∃ y, polar q x y ≠ 0) :
    ∃ y, q y = 0 ∧ polar q x y = 1 := by
  obtain ⟨v, hv⟩ := h
  let z := (polar q x v)⁻¹ • v
  have hz : polar q x z = 1 := by
    simp [z, polar_smul_right, smul_eq_mul, hv]
  have hzx : polar q z x = 1 := (polar_comm q z x).trans hz
  refine ⟨z + (-q z) • x, ?_, ?_⟩
  · rw [QuadraticMap.map_add q, q.map_smul (-q z) x, hx, smul_zero, add_zero,
      polar_smul_right, hzx, smul_eq_mul, mul_one, add_neg_cancel]
  · rw [polar_add_right, hz, polar_smul_right, polar_self, hx, smul_zero, smul_zero, add_zero]

/-- The orthogonal complement of a hyperbolic pair provides an explicit split
of the full quadratic space. -/
theorem hyperbolic_split {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (x y : V) (hx : q x = 0) (hy : q y = 0)
    (hxy : polar q x y = 1) :
    let W := (q.polarBilin x).ker ⊓ (q.polarBilin y).ker
    Nonempty (((hyperbolicPlane F).prod (q.comp W.subtype)).IsometryEquiv q) ∧
      (q.Nondegenerate → (q.comp W.subtype).Nondegenerate) := by
  dsimp only
  let W := (q.polarBilin x).ker ⊓ (q.polarBilin y).ker
  let B := q.polarBilin
  have hxx : B x x = 0 := by change polar q x x = 0; rw [polar_self, hx, smul_zero]
  have hyy : B y y = 0 := by change polar q y y = 0; rw [polar_self, hy, smul_zero]
  have hxy' : B x y = 1 := hxy
  have hyx : B y x = 1 := (polar_comm q y x).trans hxy
  have hW (w : W) : B x w = 0 ∧ B y w = 0 := w.2
  let f : (F × F) × W →ₗ[F] V :=
    { toFun := fun t => t.1.1 • x + t.1.2 • y + ↑t.2
      map_add' := by
        intro a b
        change (a.1.1 + b.1.1) • x + (a.1.2 + b.1.2) • y + (↑a.2 + ↑b.2) = _
        simp only [add_smul]
        abel
      map_smul' := by
        intro a t
        change (a * t.1.1) • x + (a * t.1.2) • y + a • (↑t.2 : V) =
          a • (t.1.1 • x + t.1.2 • y + ↑t.2)
        simp [smul_add, mul_smul] }
  have Bx (t : (F × F) × W) : B x (f t) = t.1.2 := by
    change B x (t.1.1 • x + t.1.2 • y + ↑t.2) = _
    simp [map_add, map_smul, hxx, hxy', (hW t.2).1, smul_eq_mul]
  have By (t : (F × F) × W) : B y (f t) = t.1.1 := by
    change B y (t.1.1 • x + t.1.2 • y + ↑t.2) = _
    simp [map_add, map_smul, hyx, hyy, (hW t.2).2, smul_eq_mul]
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h₁ := congrArg (B y) hab
      have h₂ := congrArg (B x) hab
      rw [By, By] at h₁
      rw [Bx, Bx] at h₂
      have hu : (a.2 : V) = b.2 := by
        change a.1.1 • x + a.1.2 • y + ↑a.2 = b.1.1 • x + b.1.2 • y + ↑b.2 at hab
        rw [h₁, h₂] at hab
        exact add_left_cancel hab
      exact Prod.ext (Prod.ext h₁ h₂) (Subtype.ext hu)
    · intro v
      let w := v - (B y v • x + B x v • y)
      have hw : w ∈ W := by
        change B x w = 0 ∧ B y w = 0
        constructor <;> simp [w, map_sub, map_add, map_smul, hxx, hxy', hyx, hyy, smul_eq_mul]
      exact ⟨((B y v, B x v), ⟨w, hw⟩), by
        change B y v • x + B x v • y + (v - (B y v • x + B x v • y)) = v
        abel⟩
  constructor
  · refine ⟨{ toLinearEquiv := LinearEquiv.ofBijective f hf, map_app' := ?_ }⟩
    intro t
    change q (t.1.1 • x + t.1.2 • y + ↑t.2) = t.1.1 * t.1.2 + q ↑t.2
    have hp₁ : polar q x (t.2 : V) = 0 := (hW t.2).1
    have hp₂ : polar q y (t.2 : V) = 0 := (hW t.2).2
    simp only [QuadraticMap.map_add q, q.map_smul, hx, hy, zero_add, polar_add_left,
      polar_smul_left, polar_smul_right, hxy, hp₁, hp₂, smul_eq_mul, mul_one, mul_zero, add_zero]
    ring
  · intro hn
    have hB := nondegenerate_polar_iff.mpr hn
    apply nondegenerate_polar_iff.mp
    have hleft : LinearMap.SeparatingLeft (q.comp W.subtype).polarBilin := by
      intro w hw
      apply Subtype.ext
      apply hB.1
      intro v
      obtain ⟨t, rfl⟩ := hf.2 v
      have hwx : polar q (w : V) x = 0 := (polar_comm q _ _).trans (hW w).1
      have hwy : polar q (w : V) y = 0 := (polar_comm q _ _).trans (hW w).2
      have hwt := hw t.2
      change polar (q.comp W.subtype) w t.2 = 0 at hwt
      simp only [polar, comp_apply, map_add] at hwt
      change polar q (w : V) (t.1.1 • x + t.1.2 • y + ↑t.2) = 0
      simp only [polar_add_right, polar_smul_right, hwx, hwy, smul_zero, zero_add]
      exact hwt
    exact ⟨hleft, fun w hw => hleft w fun t => (polar_comm (q.comp W.subtype) w t).trans (hw t)⟩


/-- The orthogonal sum of `n` hyperbolic planes. -/
def hyperbolicSum (F : Type*) [Field F] (n : ℕ) :
    QuadraticForm F (Fin n → F × F) :=
  QuadraticMap.pi fun _ => hyperbolicPlane F

private noncomputable def prependHyperbolic {F A : Type*} [Field F]
    [AddCommGroup A] [Module F A] (n : ℕ) (q : QuadraticForm F A) :
    ((hyperbolicPlane F).prod ((hyperbolicSum F n).prod q)).IsometryEquiv
      ((hyperbolicSum F (n + 1)).prod q) where
  toLinearEquiv := (LinearEquiv.prodAssoc F (F × F) (Fin n → F × F) A).symm.trans
    ((Fin.consLinearEquiv F fun _ : Fin (n + 1) => F × F).prodCongr (LinearEquiv.refl F A))
  map_app' t := by
    simp [hyperbolicSum, QuadraticMap.pi_apply, Fin.sum_univ_succ, add_assoc]
    rfl

universe u

/-- A finite-dimensional nondegenerate quadratic form in characteristic
different from two is an orthogonal sum of hyperbolic planes and an
anisotropic form. -/
theorem exists_witt_decomposition {F V : Type u} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hn : q.Nondegenerate) :
    ∃ (n : ℕ) (A : Type u) (_ : AddCommGroup A) (_ : Module F A)
      (_ : FiniteDimensional F A) (r : QuadraticForm F A), r.Anisotropic ∧
        Nonempty (((hyperbolicSum F n).prod r).IsometryEquiv q) := by
  generalize hdim : Module.finrank F V = d
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    by_cases hq : q.Anisotropic
    · let f := LinearMap.snd F (Fin 0 → F × F) V
      have hf : Function.Bijective f :=
        ⟨fun x y h => Prod.ext (Subsingleton.elim _ _) h, fun v => ⟨(0, v), rfl⟩⟩
      refine ⟨0, V, inferInstance, inferInstance, inferInstance, q, hq,
        ⟨{ toLinearEquiv := LinearEquiv.ofBijective f hf, map_app' := ?_ }⟩⟩
      intro t
      change q t.2 = (∑ i : Fin 0, hyperbolicPlane F (t.1 i)) + q t.2
      simp
    · obtain ⟨x, hx0, hx⟩ := (q.not_anisotropic_iff_exists).mp hq
      have hpair : ∃ y, polar q x y ≠ 0 := by
        by_contra! h
        exact hx0 ((nondegenerate_polar_iff.mpr hn).1 x h)
      obtain ⟨y, hy, hxy⟩ := exists_hyperbolic_partner q x hx hpair
      let W := (q.polarBilin x).ker ⊓ (q.polarBilin y).ker
      let qw := q.comp W.subtype
      obtain ⟨⟨e⟩, hqw⟩ := hyperbolic_split q x y hx hy hxy
      have hd := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod] at hd
      simp only [Module.finrank_self, hdim] at hd
      change 1 + 1 + Module.finrank F W = d at hd
      have hW : Module.finrank F W < d := by omega
      obtain ⟨n, A, _, _, hA, r, hr, ⟨e'⟩⟩ :=
        ih (Module.finrank F W) hW qw (hqw hn) rfl
      refine ⟨n + 1, A, inferInstance, inferInstance, hA, r, hr, ⟨?_⟩⟩
      exact (prependHyperbolic n r).symm.trans
        (((QuadraticMap.IsometryEquiv.refl (hyperbolicPlane F)).prod e').trans e)

/-- No totally isotropic subspace can have dimension larger than the number
of displayed hyperbolic planes if the remaining summand is anisotropic. -/
theorem finrank_totally_isotropic_le {F A : Type*} [Field F]
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (n : ℕ) (q : QuadraticForm F A) (ha : q.Anisotropic)
    (U : Submodule F ((Fin n → F × F) × A))
    (hU : ∀ u ∈ U, ((hyperbolicSum F n).prod q) u = 0) :
    Module.finrank F U ≤ n := by
  classical
  let f : U →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun i => (LinearMap.fst F F F).comp
      ((LinearMap.proj i).comp ((LinearMap.fst F _ A).comp U.subtype))
  let g : U →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun i => (LinearMap.snd F F F).comp
      ((LinearMap.proj i).comp ((LinearMap.fst F _ A).comp U.subtype))
  let w : U →ₗ[F] A := (LinearMap.snd F _ A).comp U.subtype
  let Q := (hyperbolicSum F n).prod q
  have hq (u : U) : Q u = (∑ i, f u i * g u i) + q (w u) := by
    change hyperbolicSum F n u.1.1 + q u.1.2 = _
    simp only [hyperbolicSum, QuadraticMap.pi_apply, hyperbolicPlane_apply]
    rfl
  have hker (u : f.ker) : w u = 0 := by
    have hfu : f u = 0 := u.2
    have hz := hU (u : U).1 (u : U).2
    change Q (u : U) = 0 at hz
    rw [hq, hfu] at hz
    apply ha
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] using hz
  let B : LinearMap.BilinForm F (Fin n → F) := dotProductBilin F F
  have Bapply (x y : Fin n → F) : B x y = ∑ i, x i * y i := rfl
  have hB : B.Nondegenerate := by
    constructor
    · intro x hx
      funext i
      simpa [Bapply, Pi.single_apply, mul_ite] using hx (Pi.single i 1)
    · intro x hx
      funext i
      simpa [Bapply, Pi.single_apply, ite_mul] using hx (Pi.single i 1)
  have horth (u : f.ker) : g u ∈ B.orthogonal f.range := by
    intro x hx
    obtain ⟨v, rfl⟩ := hx
    have h0 : Q (v + (u : U) : U) = 0 := hU _ (v + (u : U)).2
    have hv : Q v = 0 := hU _ v.2
    have hu : Q (u : U) = 0 := hU _ (u : U).2
    have hfu : f u = 0 := u.2
    rw [hq] at h0 hv hu
    simp only [map_add, hfu, hker, Pi.zero_apply, add_zero,
      Pi.add_apply, mul_add, Finset.sum_add_distrib] at h0
    rw [Bapply]
    linear_combination h0 - hv
  let k : f.ker →ₗ[F] B.orthogonal f.range :=
    (g.comp f.ker.subtype).codRestrict _ horth
  have hkinj : Function.Injective k := by
    intro u v huv
    have hgu : g u = g v := congrArg Subtype.val huv
    have hfu : f u = 0 := u.2
    have hfv : f v = 0 := v.2
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact Prod.ext (congrFun (hfu.trans hfv.symm) i) (congrFun hgu i)
    · exact (hker u).trans (hker v).symm
  have hk := LinearMap.finrank_le_finrank_of_injective hkinj
  have hd := f.finrank_range_add_finrank_ker
  rw [LinearMap.BilinForm.finrank_orthogonal hB] at hk
  have hr : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hfr : Module.finrank F f.range ≤ n :=
    (Submodule.finrank_le _).trans_eq hr
  rw [hr] at hk
  omega

/-- A decomposition with an anisotropic remainder computes the Witt index:
the number of hyperbolic planes is the largest totally isotropic dimension. -/
theorem wittIndex_of_decomposition {F V A : Type*} [Field F]
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (r : QuadraticForm F A) (hr : r.Anisotropic) (n : ℕ)
    (e : ((hyperbolicSum F n).prod r).IsometryEquiv q) :
    IsGreatest {m : ℕ | ∃ U : Submodule F V, Module.finrank F U = m ∧ ∀ u ∈ U, q u = 0} n := by
  constructor
  · let f : (Fin n → F) →ₗ[F] ((Fin n → F × F) × A) :=
      { toFun := fun z => (fun i => (z i, 0), 0)
        map_add' := by intro x y; ext i <;> simp
        map_smul' := by intro c z; ext i <;> simp }
    have hf : Function.Injective f := by
      intro x y h
      funext i
      exact congrArg (fun p : (Fin n → F × F) × A => (p.1 i).1) h
    refine ⟨f.range.map e.toLinearEquiv.toLinearMap, ?_, ?_⟩
    · rw [e.toLinearEquiv.finrank_map_eq, LinearMap.finrank_range_of_inj hf,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    · intro v hv
      obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hv
      change q (e (f z)) = 0
      rw [e.map_app]
      simp [f, hyperbolicSum, QuadraticMap.pi_apply]
  · rintro m ⟨U, rfl, hU⟩
    let U' := U.map e.symm.toLinearEquiv.toLinearMap
    have hU' : ∀ u ∈ U', ((hyperbolicSum F n).prod r) u = 0 := by
      rintro _ ⟨v, hv, rfl⟩
      exact (e.symm.map_app v).trans (hU v hv)
    simpa only [U', e.symm.toLinearEquiv.finrank_map_eq] using
      finrank_totally_isotropic_le n r hr U' hU'

/-- The decomposition constructs the largest totally isotropic dimension
of a finite-dimensional nondegenerate quadratic space. -/
theorem exists_witt_index {F V : Type u} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hn : q.Nondegenerate) :
    ∃ n, IsGreatest {m : ℕ | ∃ U : Submodule F V,
      Module.finrank F U = m ∧ ∀ u ∈ U, q u = 0} n := by
  obtain ⟨n, A, _, _, _, r, hr, ⟨e⟩⟩ := exists_witt_decomposition q hn
  exact ⟨n, wittIndex_of_decomposition q r hr n e⟩

end PfTenKNWittSplitting

/-! Polynomial descent for the odd-degree anisotropy theorem. -/

namespace PfTenKNSpringer

open Polynomial
open scoped Polynomial

private theorem odd_natDegree_has_odd_irreducible_factor {F : Type*} [Field F]
    (p : F[X]) (h : Odd p.natDegree) :
    ∃ r : F[X], Irreducible r ∧ Odd r.natDegree ∧ r ∣ p := by
  generalize hn : p.natDegree = n at h
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hp : Irreducible p
    · exact ⟨p, hp, hn ▸ h, dvd_rfl⟩
    have hpdeg : p.natDegree ≠ 0 := by have := Nat.odd_iff.mp h; omega
    have hpu : ¬ IsUnit p := fun hu => hpdeg (natDegree_eq_zero_of_isUnit hu)
    rw [irreducible_iff, not_and_or] at hp
    rcases hp with hu | hp
    · exact (hpu (not_not.mp hu)).elim
    push Not at hp
    obtain ⟨a, b, rfl, ha, hb⟩ := hp
    have hab : a * b ≠ 0 := fun hz => hpdeg (by simp [hz])
    have han : a ≠ 0 := fun hz => hab (by simp [hz])
    have hbn : b ≠ 0 := fun hz => hab (by simp [hz])
    have ha0 : 0 < a.natDegree := by
      by_contra! hle
      apply ha
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hz
        exact han (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle), hz, C_0])))
    have hb0 : 0 < b.natDegree := by
      by_contra! hle
      apply hb
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hz
        exact hbn (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle), hz, C_0])))
    rw [natDegree_mul han hbn] at hn
    by_cases hoa : Odd a.natDegree
    · obtain ⟨r, hr, hor, hd⟩ := ih a.natDegree (by omega) a rfl hoa
      exact ⟨r, hr, hor, hd.trans (dvd_mul_right a b)⟩
    · have hob : Odd b.natDegree := by
        have hm := Nat.odd_iff.mp h
        rw [Nat.odd_iff] at hoa ⊢
        omega
      obtain ⟨r, hr, hor, hd⟩ := ih b.natDegree (by omega) b rfl hob
      exact ⟨r, hr, hor, hd.trans (dvd_mul_left b a)⟩

theorem natDegree_diagonal_sum {F I : Type*} [Field F] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (y : I → F[X]) (j : I) (hj : y j ≠ 0)
    (hmax : ∀ i, (y i).natDegree ≤ (y j).natDegree) :
    (∑ i, C (a i) * y i ^ 2).natDegree = 2 * (y j).natDegree ∧
      (∑ i, C (a i) * y i ^ 2) ≠ 0 := by
  classical
  let d := (y j).natDegree
  let z := fun i => (y i).coeff d
  have hcoeff (i : I) : (C (a i) * y i ^ 2).coeff (2 * d) = a i * z i ^ 2 := by
    rw [coeff_C_mul]
    rcases (hmax i).lt_or_eq with hlt | heq
    · have hsquare : (y i ^ 2).natDegree < 2 * d :=
        natDegree_pow_le.trans_lt (by dsimp [d] at *; omega)
      have hz : z i = 0 := coeff_eq_zero_of_natDegree_lt hlt
      simp only [coeff_eq_zero_of_natDegree_lt hsquare, hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · simp only [z, d, ← heq, coeff_pow_mul_natDegree, coeff_natDegree]
  have hleading : (∑ i, C (a i) * y i ^ 2).coeff (2 * d) ≠ 0 := by
    rw [finsetSum_coeff]
    simp only [hcoeff]
    intro hz
    have hc := congrFun (ha z hz) j
    exact (leadingCoeff_ne_zero.mpr hj) hc
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ hleading, fun h => hleading (by simp [h])⟩
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans
    (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (hmax i)))

/-- Polynomial form of Springer's odd-degree theorem. -/
theorem dvd_coordinates_of_odd_irreducible {F I : Type*} [Field F] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (p : F[X]) (hp : Irreducible p) (hodd : Odd p.natDegree)
    (x : I → F[X]) (hx : p ∣ ∑ i, C (a i) * x i ^ 2) :
    ∀ i, p ∣ x i := by
  classical
  by_contra! hfail
  let W (n : ℕ) : Prop :=
    ∃ (p : F[X]) (x : I → F[X]), p.natDegree = n ∧ Irreducible p ∧ Odd n ∧
      (p ∣ ∑ i, C (a i) * x i ^ 2) ∧ ∃ j, ¬ p ∣ x j
  have hex : ∃ n, W n := ⟨_, p, x, rfl, hp, hodd, hx, hfail⟩
  obtain ⟨p, x, hdeg, hp, hodd, hx, j, hj⟩ := Nat.find_spec hex
  have hp0 : p.natDegree ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
  let y (i : I) := x i % p
  have hydeg (i : I) : (y i).natDegree < p.natDegree := natDegree_mod_lt _ hp0
  have hyj : ¬ p ∣ y j := fun h => hj ((EuclideanDomain.dvd_mod_iff dvd_rfl).mp h)
  have hy : p ∣ ∑ i, C (a i) * y i ^ 2 := by
    let f := AdjoinRoot.mk p
    have hf (i : I) : f (y i) = f (x i) := by
      have h := congrArg f (EuclideanDomain.mod_add_div (x i) p)
      simpa only [y, map_add, map_mul, show f p = 0 from AdjoinRoot.mk_eq_zero.mpr dvd_rfl,
        zero_mul, add_zero] using h
    apply AdjoinRoot.mk_eq_zero.mp
    have h0 := AdjoinRoot.mk_eq_zero.mpr hx
    simpa only [f, map_sum, map_mul, map_pow, hf] using h0
  let g := Finset.univ.gcd y
  have hg (i : I) : g ∣ y i := Finset.gcd_dvd (Finset.mem_univ i)
  have hg0 : g ≠ 0 := fun h => hyj (by rw [show y j = 0 by simpa [h] using hg j]; exact dvd_zero _)
  have hpg : ¬ p ∣ g := fun h => hyj (h.trans (hg j))
  choose z hz using hg
  have hprimitive (r : F[X]) (hr : Irreducible r) : ∃ i, ¬ r ∣ z i := by
    by_contra! hn
    have hd : g * r ∣ g := Finset.dvd_gcd fun i _ => by
      rw [hz]
      exact mul_dvd_mul_left g (hn i)
    have hgr := natDegree_le_of_dvd hd hg0
    rw [natDegree_mul hg0 hr.ne_zero] at hgr
    have hzdeg : r.natDegree = 0 := by omega
    exact hr.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hr.ne_zero, hzdeg]
      rfl))
  have hzd (i : I) : (z i).natDegree < p.natDegree := by
    by_cases h0 : z i = 0
    · simp [h0, Nat.pos_of_ne_zero hp0]
    · have h := hydeg i
      rw [hz, natDegree_mul hg0 h0] at h
      omega
  have hscale :
      (∑ i, C (a i) * y i ^ 2) = g ^ 2 * (∑ i, C (a i) * z i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz]
    ring
  have hprime := irreducible_iff_prime.mp hp
  have hpq : p ∣ ∑ i, C (a i) * z i ^ 2 := by
    rw [hscale] at hy
    exact (hprime.dvd_mul.mp hy).resolve_left (fun h => hpg (hprime.dvd_of_dvd_pow h))
  have hzj : z j ≠ 0 := fun h => hyj (by simp [hz j, h])
  obtain ⟨k, hk, hmax⟩ := (Finset.univ.filter fun i => z i ≠ 0).exists_max_image
    (fun i => (z i).natDegree) ⟨j, by simp [hzj]⟩
  have hdegmax (i : I) : (z i).natDegree ≤ (z k).natDegree := by
    by_cases h0 : z i = 0
    · simp [h0]
    · exact hmax i (by simp [h0])
  obtain ⟨heven, hq0⟩ := natDegree_diagonal_sum a ha z k (Finset.mem_filter.mp hk).2 hdegmax
  obtain ⟨f, hf⟩ := hpq
  have hf0 : f ≠ 0 := fun h => hq0 (by simp [hf, h])
  have hsum : p.natDegree + f.natDegree = 2 * (z k).natDegree := by
    rw [← natDegree_mul hp.ne_zero hf0, ← hf, heven]
  have hfd : f.natDegree < p.natDegree := by
    have hklt := hzd k
    omega
  have hfodd : Odd f.natDegree := by
    rw [Nat.odd_iff] at *
    omega
  obtain ⟨r, hr, hrodd, hrf⟩ := odd_natDegree_has_odd_irreducible_factor f hfodd
  have hrd : r.natDegree < Nat.find hex := (natDegree_le_of_dvd hrf hf0).trans_lt (hdeg ▸ hfd)
  apply Nat.find_min hex hrd
  exact ⟨r, z, rfl, hr, hrodd, hf ▸ hrf.trans (dvd_mul_left f p), hprimitive r hr⟩

/-- A diagonal form anisotropic over a field remains anisotropic over the
simple extension defined by an irreducible polynomial of odd degree. -/
theorem anisotropic_adjoinRoot_of_odd_degree {F I : Type*} [Field F] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (p : F[X]) (hp : Irreducible p) (hodd : Odd p.natDegree)
    (x : I → AdjoinRoot p)
    (hx : (∑ i, AdjoinRoot.of p (a i) * x i ^ 2) = 0) :
    x = 0 := by
  choose y hy using fun i => AdjoinRoot.mk_surjective (g := p) (x i)
  have hd : p ∣ ∑ i, C (a i) * y i ^ 2 := by
    apply AdjoinRoot.mk_eq_zero.mp
    have hC (c : F) : AdjoinRoot.mk p (C c) = AdjoinRoot.of p c := rfl
    simpa only [map_sum, map_mul, map_pow, hC, hy] using hx
  funext i
  rw [Pi.zero_apply, ← hy i]
  exact AdjoinRoot.mk_eq_zero.mpr (dvd_coordinates_of_odd_irreducible a ha p hp hodd y hd i)

open IntermediateField
open scoped IntermediateField

/-- Transfer the simple-extension result from the polynomial quotient to the
subfield generated by an integral element. -/
theorem anisotropic_adjoin_simple_of_odd_degree {F E I : Type*}
    [Field F] [Field E] [Algebra F E] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (α : E) (hint : IsIntegral F α) (hodd : Odd (Module.finrank F F⟮α⟯))
    (x : I → F⟮α⟯) (hx : (∑ i, algebraMap F F⟮α⟯ (a i) * x i ^ 2) = 0) :
    x = 0 := by
  let e := (adjoinRootEquivAdjoin F hint).symm
  have hv : (∑ i, AdjoinRoot.of (minpoly F α) (a i) * e (x i) ^ 2) = 0 := by
    have hcoef (r : F) : e (algebraMap F F⟮α⟯ r) = AdjoinRoot.of (minpoly F α) r :=
      e.commutes r
    simpa only [map_sum, map_mul, map_pow, map_zero, hcoef] using congrArg e hx
  have hdeg : Odd (minpoly F α).natDegree := (adjoin.finrank hint) ▸ hodd
  have hzero := anisotropic_adjoinRoot_of_odd_degree a ha _ (minpoly.irreducible hint) hdeg _ hv
  funext i
  apply e.injective
  simpa only [Pi.zero_apply, map_zero] using congrFun hzero i

universe u

/-- Springer’s theorem for diagonal forms over arbitrary finite odd-degree
field extensions, obtained by repeatedly adjoining one element. -/
theorem anisotropic_of_odd_finrank {F E : Type u} {I : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hodd : Odd (Module.finrank F E))
    (x : I → E) (hx : (∑ i, algebraMap F E (a i) * x i ^ 2) = 0) :
    x = 0 := by
  generalize hn : Module.finrank F E = n at hodd
  induction n using Nat.strong_induction_on generalizing F E with
  | h n ih =>
    by_cases hbot : (⊥ : IntermediateField F E) = ⊤
    · have lifts (i : I) : ∃ c : F, algebraMap F E c = x i :=
        IntermediateField.mem_bot.mp (hbot.symm ▸ IntermediateField.mem_top)
      choose y hy using lifts
      have h0 : (∑ i, a i * y i ^ 2) = 0 := by
        apply (algebraMap F E).injective
        simpa only [map_sum, map_mul, map_pow, map_zero, hy] using hx
      obtain rfl := ha y h0
      funext i
      simpa only [Pi.zero_apply, map_zero] using (hy i).symm
    · obtain ⟨α, hα⟩ : ∃ α : E, α ∉ (⊥ : IntermediateField F E) := by
        by_contra! h
        exact hbot (eq_top_iff.mpr fun α _ => h α)
      let K := F⟮α⟯
      have hK : K ≠ ⊥ := fun h => hα (h ▸ mem_adjoin_simple_self F α)
      have hdim : 1 < Module.finrank F K := by
        have hne : Module.finrank F K ≠ 1 := mt IntermediateField.finrank_eq_one_iff.mp hK
        have hpos : 0 < Module.finrank F K := Module.finrank_pos
        omega
      let _ : FiniteDimensional K E := FiniteDimensional.right F K E
      have htower : Module.finrank F K * Module.finrank K E = n :=
        (Module.finrank_mul_finrank F K E).trans hn
      have hord := Nat.odd_mul.mp (htower.symm ▸ hodd)
      have hlt : Module.finrank K E < n := by
        rw [← htower]
        simpa only [one_mul] using
          (mul_lt_mul_of_pos_right hdim (Module.finrank_pos : 0 < Module.finrank K E))
      have hka : ∀ z : I → K, (∑ i, algebraMap F K (a i) * z i ^ 2) = 0 → z = 0 :=
        anisotropic_adjoin_simple_of_odd_degree a ha α (Algebra.IsIntegral.isIntegral α) hord.1
      have hxe : (∑ i, algebraMap K E (algebraMap F K (a i)) * x i ^ 2) = 0 := by
        simpa only [← IsScalarTower.algebraMap_apply F K E] using hx
      exact ih (Module.finrank K E) hlt (fun i => algebraMap F K (a i)) hka x hxe rfl hord.2


end PfTenKNSpringer

/-! Detecting isotropy of a diagonal form over an affine quadric chart. -/

namespace PfTenKNBinarySubform

/-- An anisotropic diagonal form becomes isotropic over an extension obtained by
adjoining a square root precisely when it has orthogonal vectors whose values
have ratio the negative of the radicand. This formulation also works for the
quadratic algebra before its field structure is installed. -/
theorem isotropy_over_quadratic_iff {F I : Type*} [Field F] [NeZero (2 : F)]
    [Fintype I] (δ : F) (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) :
    (∃ z : I → QuadraticAlgebra F δ 0, z ≠ 0 ∧
      (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2) = 0) ↔
      ∃ x y : I → F, y ≠ 0 ∧
        (∑ i, a i * x i ^ 2) = -δ * (∑ i, a i * y i ^ 2) ∧
        (∑ i, a i * x i * y i) = 0 := by
  classical
  have hreal (z : I → QuadraticAlgebra F δ 0) :
      (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).re =
        (∑ i, a i * (z i).re ^ 2) + δ * (∑ i, a i * (z i).im ^ 2) := by
    change QuadraticAlgebra.reₗ δ 0 (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2) = _
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).re = _
    simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
      add_zero]
    ring
  have himag (z : I → QuadraticAlgebra F δ 0) :
      (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).im =
        2 * (∑ i, a i * (z i).re * (z i).im) := by
    change QuadraticAlgebra.imₗ δ 0 (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2) = _
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F (QuadraticAlgebra F δ 0) (a i) * z i ^ 2).im = _
    simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
      add_zero]
    ring
  constructor
  · rintro ⟨z, hz, hzero⟩
    let x := fun i => (z i).re
    let y := fun i => (z i).im
    have hr : (∑ i, a i * x i ^ 2) + δ * (∑ i, a i * y i ^ 2) = 0 := by
      rw [← hreal z, hzero, QuadraticAlgebra.re_zero]
    have hi : 2 * (∑ i, a i * x i * y i) = 0 := by
      rw [← himag z, hzero, QuadraticAlgebra.im_zero]
    have hy : y ≠ 0 := by
      intro hy
      have hx : x = 0 := ha x (by simpa [hy] using hr)
      apply hz
      funext i
      apply QuadraticAlgebra.ext
      · exact congrFun hx i
      · exact congrFun hy i
    exact ⟨x, y, hy, by linear_combination hr, (mul_eq_zero.mp hi).resolve_left (NeZero.ne 2)⟩
  · rintro ⟨x, y, hy, hr, hi⟩
    let z : I → QuadraticAlgebra F δ 0 := fun i => ⟨x i, y i⟩
    refine ⟨z, ?_, ?_⟩
    · intro hz
      apply hy
      funext i
      exact congrArg QuadraticAlgebra.im (congrFun hz i)
    · apply QuadraticAlgebra.ext
      · rw [hreal]
        change (∑ i, a i * x i ^ 2) + δ * (∑ i, a i * y i ^ 2) = 0
        linear_combination hr
      · rw [himag]
        change 2 * (∑ i, a i * x i * y i) = 0
        rw [hi, mul_zero]

/-- For integral coefficients and radicand, a common denominator turns an
orthogonal pair over the fraction field into an orthogonal pair over the ring. -/
theorem orthogonalPair_fractionRing_iff {R F I : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype I] (δ : R) (a : I → R) :
    (∃ x y : I → F, y ≠ 0 ∧
      (∑ i, algebraMap R F (a i) * x i ^ 2) =
        -(algebraMap R F δ) * (∑ i, algebraMap R F (a i) * y i ^ 2) ∧
      (∑ i, algebraMap R F (a i) * x i * y i) = 0) ↔
      ∃ x y : I → R, y ≠ 0 ∧
        (∑ i, a i * x i ^ 2) = -δ * (∑ i, a i * y i ^ 2) ∧
        (∑ i, a i * x i * y i) = 0 := by
  let f := algebraMap R F
  have hfinj := IsFractionRing.injective R F
  constructor
  · rintro ⟨x, y, hy, heq, horth⟩
    let vec := Sum.elim x y
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors R) vec
    have hdnz : f (d : R) ≠ 0 := by
      exact (map_ne_zero_iff f hfinj).2 (nonZeroDivisors.ne_zero d.2)
    have hx (i : I) : ∃ w : R, f w = f (d : R) * x i := by
      simpa only [vec, Sum.elim_inl, f, Algebra.smul_def] using
        (show ∃ w, f w = (d : R) • vec (Sum.inl i) from hd (Sum.inl i))
    have hy' (i : I) : ∃ w : R, f w = f (d : R) * y i := by
      simpa only [vec, Sum.elim_inr, f, Algebra.smul_def] using
        (show ∃ w, f w = (d : R) • vec (Sum.inr i) from hd (Sum.inr i))
    choose X hX using hx
    choose Y hY using hy'
    have hscale (u v : I → F) :
        (∑ i, f (a i) * (f (d : R) * u i) * (f (d : R) * v i)) =
          f (d : R) ^ 2 * (∑ i, f (a i) * u i * v i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    refine ⟨X, Y, ?_, ?_, ?_⟩
    · intro hzero
      apply hy
      funext i
      have hi := hY i
      rw [congrFun hzero i, Pi.zero_apply, map_zero] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left hdnz
    · apply hfinj
      change f (∑ i, a i * X i ^ 2) = f (-δ * ∑ i, a i * Y i ^ 2)
      simp only [map_sum, map_mul, map_neg, map_pow, hX, hY]
      have hs (u : I → F) :
          (∑ i, f (a i) * (f (d : R) * u i) ^ 2) =
            f (d : R) ^ 2 * (∑ i, f (a i) * u i ^ 2) := by
        simpa only [pow_two, mul_assoc] using hscale u u
      rw [hs, hs]
      change (∑ i, f (a i) * x i ^ 2) = -f δ * (∑ i, f (a i) * y i ^ 2) at heq
      rw [heq]
      ring
    · apply hfinj
      change f (∑ i, a i * X i * Y i) = f 0
      simp only [map_sum, map_mul, map_zero, hX, hY, hscale]
      rw [show (∑ i, f (a i) * x i * y i) = 0 from horth, mul_zero]
  · rintro ⟨x, y, hy, heq, horth⟩
    refine ⟨f ∘ x, f ∘ y, ?_, ?_, ?_⟩
    · intro hz
      apply hy
      funext i
      apply hfinj
      simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun hz i
    · simpa only [Function.comp_apply, map_sum, map_mul, map_pow, map_neg] using congrArg f heq
    · simpa only [Function.comp_apply, map_sum, map_mul, map_zero] using congrArg f horth

/-- With polynomial coefficients and radicand, the possible isotropic vectors
over a quadratic extension of the fraction field are detected entirely by
two polynomial vector equations. -/
theorem isotropy_over_integral_radicand_iff
    {R F I : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [NeZero (2 : F)] [Fintype I] (δ : R) (a : I → R)
    (ha : ∀ x : I → F, (∑ i, algebraMap R F (a i) * x i ^ 2) = 0 → x = 0) :
    let Q := QuadraticAlgebra F (algebraMap R F δ) 0
    (∃ z : I → Q, z ≠ 0 ∧
      (∑ i, algebraMap F Q (algebraMap R F (a i)) * z i ^ 2) = 0) ↔
      ∃ x y : I → R, y ≠ 0 ∧
        (∑ i, a i * x i ^ 2) = -δ * (∑ i, a i * y i ^ 2) ∧
        (∑ i, a i * x i * y i) = 0 :=
  (isotropy_over_quadratic_iff (algebraMap R F δ) (fun i => algebraMap R F (a i)) ha).trans
    (orthogonalPair_fractionRing_iff (F := F) δ a)

open Polynomial
open scoped Polynomial

/-- If the radicand has a nonzero square value at zero, an orthogonal
polynomial witness would specialize to an isotropic vector over the base field. -/
theorem noOrthogonalPair_of_square_at_zero {F I : Type*} [Field F] [NeZero (2 : F)]
    [Fintype I] (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (δ : F[X]) (s : F) (hs : s ≠ 0) (hδ : δ.eval 0 = s ^ 2) :
    ¬ ∃ x y : I → F[X], y ≠ 0 ∧
      (∑ i, C (a i) * x i ^ 2) = -δ * (∑ i, C (a i) * y i ^ 2) ∧
      (∑ i, C (a i) * x i * y i) = 0 := by
  classical
  let W (n : ℕ) : Prop := ∃ (x y : I → F[X]) (j : I), y j ≠ 0 ∧
    (y j).natDegree = n ∧
    (∑ i, C (a i) * x i ^ 2) = -δ * (∑ i, C (a i) * y i ^ 2) ∧
    (∑ i, C (a i) * x i * y i) = 0
  rintro ⟨x, y, hy, hratio, horth⟩
  have hex : ∃ n, W n := by
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra! h
      exact hy (funext h)
    exact ⟨_, x, y, j, hj, rfl, hratio, horth⟩
  obtain ⟨p, q, j, hj, hdeg, hr, ho⟩ := Nat.find_spec hex
  let f := evalRingHom (0 : F)
  have evratio : (∑ i, a i * f (p i) ^ 2) = -(s ^ 2) * (∑ i, a i * f (q i) ^ 2) := by
    simpa only [map_sum, map_mul, map_pow, map_neg, f, coe_evalRingHom, eval_C, hδ] using
      congrArg f hr
  have evorth : (∑ i, a i * f (p i) * f (q i)) = 0 := by
    simpa only [map_sum, map_mul, map_zero, f, coe_evalRingHom, eval_C] using congrArg f ho
  have iso (t : F) (ht : t ^ 2 = s ^ 2) : (fun i => f (p i) + t * f (q i)) = 0 := by
    apply ha
    calc
      (∑ i, a i * (f (p i) + t * f (q i)) ^ 2) =
          (∑ i, a i * f (p i) ^ 2) + t ^ 2 * (∑ i, a i * f (q i) ^ 2) +
            (2 * t) * (∑ i, a i * f (p i) * f (q i)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [evratio, ht, evorth]; ring
  have evzero (i : I) : f (p i) = 0 ∧ f (q i) = 0 := by
    have hplus : f (p i) + s * f (q i) = 0 := congrFun (iso s rfl) i
    have hminus : f (p i) + (-s) * f (q i) = 0 := congrFun (iso (-s) (by ring)) i
    have htwo : (2 : F) * s * f (q i) = 0 := by linear_combination hplus - hminus
    have hq := (mul_eq_zero.mp htwo).resolve_left (mul_ne_zero (NeZero.ne 2) hs)
    exact ⟨by simpa [hq] using hplus, hq⟩
  have dvdP (i : I) : X ∣ p i := X_dvd_iff.mpr (by simpa [f, coeff_zero_eq_eval_zero] using (evzero i).1)
  have dvdQ (i : I) : X ∣ q i := X_dvd_iff.mpr (by simpa [f, coeff_zero_eq_eval_zero] using (evzero i).2)
  choose p' hp' using dvdP
  choose q' hq' using dvdQ
  have hj' : q' j ≠ 0 := by
    intro h
    exact hj (by simp [hq' j, h])
  have hlt : (q' j).natDegree < Nat.find hex := by
    rw [hq' j, natDegree_X_mul hj'] at hdeg
    omega
  apply (Nat.find_min hex hlt)
  have scale (u v : I → F[X]) :
      (∑ i, C (a i) * (X * u i) * (X * v i)) =
        X ^ 2 * (∑ i, C (a i) * u i * v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have squareScale (u : I → F[X]) :
      (∑ i, C (a i) * (X * u i) ^ 2) = X ^ 2 * (∑ i, C (a i) * u i ^ 2) := by
    simpa only [pow_two, mul_assoc] using scale u u
  have hX : (X : F[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  refine ⟨p', q', j, hj', rfl, ?_, ?_⟩
  · apply mul_left_cancel₀ hX
    simp only [hp', hq', squareScale] at hr
    rwa [mul_left_comm (X ^ 2)]
  · apply mul_left_cancel₀ hX
    simp only [hp', hq', scale] at ho
    simpa only [mul_zero] using ho

/-- Restrict to a line through the specialization point and a point where a
nonzero witness coordinate remains nonzero. -/
theorem noOrthogonalPair_of_square_at_point {F I J : Type*} [Field F] [NeZero (2 : F)]
    [Infinite F] [Fintype I] (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (δ : MvPolynomial J F) (point : J → F) (s : F) (hs : s ≠ 0)
    (hδ : MvPolynomial.eval point δ = s ^ 2) :
    ¬ ∃ x y : I → MvPolynomial J F, y ≠ 0 ∧
      (∑ i, MvPolynomial.C (a i) * x i ^ 2) =
        -δ * (∑ i, MvPolynomial.C (a i) * y i ^ 2) ∧
      (∑ i, MvPolynomial.C (a i) * x i * y i) = 0 := by
  rintro ⟨x, y, hy, hratio, horth⟩
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  obtain ⟨other, hother⟩ : ∃ other : J → F, MvPolynomial.eval other (y j) ≠ 0 := by
    by_contra! h
    exact hj (MvPolynomial.funext fun u => by simpa using h u)
  let line (k : J) : F[X] := C (point k) + C (other k - point k) * X
  let g : MvPolynomial J F →ₐ[F] F[X] := MvPolynomial.aeval line
  have ev0 (p : MvPolynomial J F) : (g p).eval 0 = MvPolynomial.eval point p := by
    change ((Polynomial.aeval (0 : F)).comp g) p = _
    rw [show (Polynomial.aeval (0 : F)).comp g = MvPolynomial.aeval point by
      ext k
      simp [g, line]]
    rfl
  have ev1 (p : MvPolynomial J F) : (g p).eval 1 = MvPolynomial.eval other p := by
    change ((Polynomial.aeval (1 : F)).comp g) p = _
    rw [show (Polynomial.aeval (1 : F)).comp g = MvPolynomial.aeval other by
      ext k
      simp [g, line]]
    rfl
  have hc (c : F) : g (MvPolynomial.C c) = C c := by simp [g]
  apply noOrthogonalPair_of_square_at_zero a ha (g δ) s hs ((ev0 δ).trans hδ)
  refine ⟨g ∘ x, g ∘ y, ?_, ?_, ?_⟩
  · intro hzero
    apply hother
    rw [← ev1]
    have h := congrFun hzero j
    change g (y j) = 0 at h
    rw [h, eval_zero]
  · simpa only [map_sum, map_mul, map_pow, map_neg, hc, Function.comp_apply] using
      congrArg g hratio
  · simpa only [map_sum, map_mul, map_zero, hc, Function.comp_apply] using congrArg g horth

/-- Anisotropy over an infinite field persists in a multivariate
rational function field. -/
theorem anisotropic_fractionRing_mvPolynomial {F I J E : Type*}
    [Field F] [Infinite F] [Fintype I] [Field E] [Algebra (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E] (a : I → F)
    (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (x : I → E) (hx : (∑ i, algebraMap (MvPolynomial J F) E (MvPolynomial.C (a i)) *
      x i ^ 2) = 0) : x = 0 := by
  classical
  let R := MvPolynomial J F
  let f := algebraMap R E
  let D := nonZeroDivisors R
  let d := IsLocalization.commonDenom D Finset.univ x
  let y (i : I) := IsLocalization.integerMultiple D Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hd : f (d : R) ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective R E)).2 (nonZeroDivisors.ne_zero d.2)
  have hy (i : I) : f (y i) = f (d : R) * x i := by
    simpa only [y, d, D, f, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple D Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hp : (∑ i, MvPolynomial.C (a i) * y i ^ 2) = 0 := by
    apply IsFractionRing.injective R E
    change f (∑ i, MvPolynomial.C (a i) * y i ^ 2) = f 0
    simp only [map_sum, map_mul, map_pow, map_zero, hy]
    calc
      (∑ i, f (MvPolynomial.C (a i)) * (f (d : R) * x i) ^ 2) =
          f (d : R) ^ 2 * (∑ i, f (MvPolynomial.C (a i)) * x i ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [show (∑ i, f (MvPolynomial.C (a i)) * x i ^ 2) = 0 from hx, mul_zero]
  have heval (point : J → F) : (fun i => MvPolynomial.eval point (y i)) = 0 := by
    apply ha
    simpa only [map_sum, map_mul, map_pow, map_zero, MvPolynomial.eval_C] using congrArg (MvPolynomial.eval point) hp
  funext i
  have hi : y i = 0 := MvPolynomial.funext fun point => by
    simpa only [Pi.zero_apply, map_zero] using congrFun (heval point) i
  have hm := hy i
  rw [hi, map_zero] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left hd

/-- The quadric chart cannot make a diagonal form isotropic if the radicand
takes a nonzero square value at a base-field point. -/
theorem anisotropic_chart_of_square_at_point {F I J E : Type*}
    [Field F] [NeZero (2 : F)] [Infinite F] [Fintype I] [Field E] [NeZero (2 : E)]
    [Algebra (MvPolynomial J F) E] [IsFractionRing (MvPolynomial J F) E]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (δ : MvPolynomial J F) (point : J → F) (s : F) (hs : s ≠ 0)
    (hδ : MvPolynomial.eval point δ = s ^ 2) :
    let R := MvPolynomial J F
    let Q := QuadraticAlgebra E (algebraMap R E δ) 0
    ∀ z : I → Q,
      (∑ i, algebraMap E Q (algebraMap R E (MvPolynomial.C (a i))) * z i ^ 2) = 0 →
        z = 0 := by
  dsimp only
  intro z hz
  by_contra hne
  have hbase := anisotropic_fractionRing_mvPolynomial (J := J) (E := E) a ha
  exact noOrthogonalPair_of_square_at_point a ha δ point s hs hδ
    ((isotropy_over_integral_radicand_iff δ (fun i => MvPolynomial.C (a i)) hbase).mp
      ⟨z, hne, hz⟩)

/-- Over an infinite field a nondegenerate isotropic diagonal form has an
isotropic vector with all coordinates nonzero. Reflect an initial isotropic
vector in a vector chosen outside the finitely many polynomial zero sets. -/
theorem exists_isotropic_all_coordinates {F I : Type*} [Field F] [NeZero (2 : F)]
    [Infinite F] [Fintype I] [Nontrivial I]
    (b : I → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : I → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    ∃ x : I → F, (∀ i, x i ≠ 0) ∧ (∑ i, b i * x i ^ 2) = 0 := by
  classical
  obtain ⟨x, hx, hq⟩ := hiso
  let q (v : I → F) := ∑ i, b i * v i ^ 2
  let B (v : I → F) := ∑ i, b i * x i * v i
  let qP : MvPolynomial I F := ∑ i, MvPolynomial.C (b i) * MvPolynomial.X i ^ 2
  let BP : MvPolynomial I F := ∑ i, MvPolynomial.C (b i * x i) * MvPolynomial.X i
  let P (i : I) := MvPolynomial.C (x i) * qP - 2 * BP * MvPolynomial.X i
  have eqQ (v : I → F) : MvPolynomial.eval v qP = q v := by simp [qP, q]
  have eqB (v : I → F) : MvPolynomial.eval v BP = B v := by simp [BP, B]
  have eqP (v : I → F) (i : I) :
      MvPolynomial.eval v (P i) = x i * q v - 2 * B v * v i := by
    simp [P, eqQ, eqB]
  have qsingle (j : I) : q (Pi.single j 1) = b j := by
    simp [q, Pi.single_apply, apply_ite]
  have bsingle (j : I) : B (Pi.single j 1) = b j * x j := by
    simp [B, Pi.single_apply, mul_ite]
  have hqP : qP ≠ 0 := by
    intro he
    obtain ⟨j⟩ := (inferInstance : Nonempty I)
    have hn := eqQ (Pi.single j 1)
    rw [he, map_zero, qsingle] at hn
    exact hb j hn.symm
  have hP (i : I) : P i ≠ 0 := by
    by_cases hxi : x i = 0
    · obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
        by_contra! h
        exact hx (funext h)
      have hji : j ≠ i := by rintro rfl; exact hj hxi
      let v : I → F := Pi.single j 1 + Pi.single i 1
      have hvi : v i = 1 := by simp [v, hji.symm]
      have hBv : B v = b j * x j := by
        have hadd : B v = B (Pi.single j 1) + B (Pi.single i 1) := by
          simp [v, B, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hadd, bsingle, bsingle, hxi, mul_zero, add_zero]
      intro he
      have hp := eqP v i
      rw [he, map_zero, hxi, zero_mul, hBv, hvi, mul_one, zero_sub] at hp
      exact (neg_ne_zero.mpr (mul_ne_zero (NeZero.ne 2) (mul_ne_zero (hb j) hj))) hp.symm
    · obtain ⟨j, hji⟩ := exists_ne i
      let v : I → F := Pi.single j 1
      have hvi : v i = 0 := by simp [v, hji.symm]
      intro he
      have hp := eqP v i
      rw [he, map_zero, hvi, mul_zero, sub_zero, qsingle j] at hp
      exact (mul_ne_zero hxi (hb j)) hp.symm
  let avoid : MvPolynomial I F := qP * ∏ i, P i
  have hAvoid : avoid ≠ 0 := mul_ne_zero hqP (Finset.prod_ne_zero_iff.mpr fun i _ => hP i)
  obtain ⟨v, hv⟩ : ∃ v : I → F, MvPolynomial.eval v avoid ≠ 0 := by
    by_contra! h
    exact hAvoid (MvPolynomial.funext fun u => by simpa using h u)
  simp only [avoid, map_mul, map_prod, eqQ, eqP] at hv
  have hqv : q v ≠ 0 := (mul_ne_zero_iff.mp hv).1
  have hvP (i : I) : x i * q v - 2 * B v * v i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).2 i (Finset.mem_univ i)
  let c := 2 * B v / q v
  have hc : c * q v = 2 * B v := div_mul_cancel₀ _ hqv
  let w (i : I) := x i - c * v i
  refine ⟨w, ?_, ?_⟩
  · intro i h
    have hm : w i * q v = x i * q v - 2 * B v * v i := by
      dsimp only [w]
      rw [sub_mul]
      congr 1
      linear_combination v i * hc
    exact hvP i (by simpa [h] using hm.symm)
  · calc
      (∑ i, b i * w i ^ 2) = q x + c ^ 2 * q v - (2 * c) * B v := by
        simp only [w, q, B, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        change q x = 0 at hq
        rw [hq]
        linear_combination c * hc

/-- An isotropic ten-form over an infinite base field supplies a nonzero
square specialization of the radicand in its standard affine chart. -/
theorem tenForm_nonzero_square_specialization {F : Type*} [Field F] [Infinite F]
    [NeZero (2 : F)] (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    let δ : MvPolynomial (Fin 8) F := MvPolynomial.C (-((b 9)⁻¹)) *
      (MvPolynomial.C (b 8) +
        ∑ i : Fin 8, MvPolynomial.C (b i.castSucc.castSucc) * MvPolynomial.X i ^ 2)
    ∃ point : Fin 8 → F, ∃ s : F, s ≠ 0 ∧ MvPolynomial.eval point δ = s ^ 2 := by
  obtain ⟨x, hn, h⟩ := exists_isotropic_all_coordinates b hb hiso
  let point (i : Fin 8) := x i.castSucc.castSucc / x 8
  let s := x 9 / x 8
  refine ⟨point, s, div_ne_zero (hn 9) (hn 8), ?_⟩
  have hnormalized :
      (∑ i : Fin 8, b i.castSucc.castSucc * point i ^ 2) + b 8 + b 9 * s ^ 2 = 0 := by
    let y (i : Fin 10) := x i / x 8
    have hy : (∑ i, b i * y i ^ 2) = 0 := by
      simp only [y, div_pow, ← mul_div_assoc, ← Finset.sum_div, h, zero_div]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hy
    have h8 : y 8 = 1 := div_self (hn 8)
    have hy' : (∑ i : Fin 8, b i.castSucc.castSucc * point i ^ 2) +
        b 8 * y 8 ^ 2 + b 9 * y 9 ^ 2 = 0 := hy
    simpa only [h8, one_pow, mul_one] using hy'
  simp only [map_mul, map_add, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  field_simp [hb 9]
  linear_combination -hnormalized

/-- Over an infinite base field, the affine chart of an isotropic ten-form
preserves anisotropy of every diagonal form over the base field. -/
theorem anisotropic_tenForm_chart_of_isotropic {F I : Type*} [Field F]
    [Infinite F] [NeZero (2 : F)] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    let R := MvPolynomial (Fin 8) F
    let E := FractionRing R
    let δ : E := -((algebraMap F E (b 9))⁻¹) *
      (algebraMap F E (b 8) +
        ∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) *
          (algebraMap R E (MvPolynomial.X i)) ^ 2)
    let Q := QuadraticAlgebra E δ 0
    ∀ x : I → Q, (∑ i, algebraMap F Q (a i) * x i ^ 2) = 0 → x = 0 := by
  dsimp only
  let R := MvPolynomial (Fin 8) F
  let E := FractionRing R
  let d : R := MvPolynomial.C (-((b 9)⁻¹)) *
    (MvPolynomial.C (b 8) +
      ∑ i : Fin 8, MvPolynomial.C (b i.castSucc.castSucc) * MvPolynomial.X i ^ 2)
  have hd : algebraMap R E d = -((algebraMap F E (b 9))⁻¹) *
      (algebraMap F E (b 8) +
        ∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) *
          (algebraMap R E (MvPolynomial.X i)) ^ 2) := by
    have hC (x : F) : algebraMap R E (MvPolynomial.C x) = algebraMap F E x := by
      rw [IsScalarTower.algebraMap_apply F R E]
      rfl
    simp only [d, map_mul, map_add, map_sum, map_pow, hC, map_neg, map_inv₀]
  have : NeZero (2 : E) := ⟨by
    have h := (algebraMap F E).injective.ne (NeZero.ne (2 : F))
    simpa only [map_ofNat, map_zero] using h⟩
  obtain ⟨point, s, hs, hpoint⟩ := tenForm_nonzero_square_specialization b hb hiso
  have hchart := anisotropic_chart_of_square_at_point (E := E) a ha d point s hs hpoint
  have toChart (u v : E) (he : u = v)
      (hh : ∀ x : I → QuadraticAlgebra E u 0,
        (∑ i, algebraMap F (QuadraticAlgebra E u 0) (a i) * x i ^ 2) = 0 → x = 0) :
      ∀ x : I → QuadraticAlgebra E v 0,
        (∑ i, algebraMap F (QuadraticAlgebra E v 0) (a i) * x i ^ 2) = 0 → x = 0 := by
    subst v
    exact hh
  apply toChart _ _ hd
  exact hchart

end PfTenKNBinarySubform

/-! Scalar extension of Witt decompositions and odd-degree invariance. -/

namespace PfTenKNWittBaseChange

open TensorProduct QuadraticMap PfTenKNWittSplitting
open scoped TensorProduct

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Invertible (2 : F)]

noncomputable def baseChangeIsometry {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (e : q.IsometryEquiv r) :
    (q.baseChange E).IsometryEquiv (r.baseChange E) where
  toLinearEquiv := e.toLinearEquiv.baseChange F E V W
  map_app' := by
    have h : (r.baseChange E).comp (e.toLinearEquiv.baseChange F E V W).toLinearMap =
        q.baseChange E := by
      apply baseChange_ext
      intro v
      simp [e.map_app]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] V) => p v) h

noncomputable def baseChangeProd {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (q : QuadraticForm F V) (r : QuadraticForm F W) :
    (QuadraticForm.baseChange E (q.prod r)).IsometryEquiv ((q.baseChange E).prod (r.baseChange E)) where
  toLinearEquiv := TensorProduct.prodRight F E E V W
  map_app' := by
    have h : ((q.baseChange E).prod (r.baseChange E)).comp
        (TensorProduct.prodRight F E E V W).toLinearMap = QuadraticForm.baseChange E (q.prod r) := by
      apply baseChange_ext
      intro v
      simp [add_smul]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] (V × W)) => p v) h

noncomputable def baseChangeHyperbolicPlane :
    ((hyperbolicPlane F).baseChange E).IsometryEquiv (hyperbolicPlane E) where
  toLinearEquiv := (TensorProduct.prodRight F E E F F).trans
    ((AlgebraTensorModule.rid F E E).prodCongr (AlgebraTensorModule.rid F E E))
  map_app' := by
    let e := (TensorProduct.prodRight F E E F F).trans
      ((AlgebraTensorModule.rid F E E).prodCongr (AlgebraTensorModule.rid F E E))
    have h : (hyperbolicPlane E).comp e.toLinearMap = (hyperbolicPlane F).baseChange E := by
      apply baseChange_ext
      intro v
      simp [e, Algebra.smul_def, map_mul]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] (F × F)) => p v) h

noncomputable def baseChangeHyperbolicSum (n : ℕ) :
    ((hyperbolicSum F n).baseChange E).IsometryEquiv (hyperbolicSum E n) where
  toLinearEquiv :=
    (TensorProduct.piRight F E E (fun _ : Fin n => F × F)).trans
      (LinearEquiv.piCongrRight fun _ => (baseChangeHyperbolicPlane (F := F) (E := E)).toLinearEquiv)
  map_app' := by
    let e := (TensorProduct.piRight F E E (fun _ : Fin n => F × F)).trans
      (LinearEquiv.piCongrRight fun _ => (baseChangeHyperbolicPlane (F := F) (E := E)).toLinearEquiv)
    have h : (hyperbolicSum E n).comp e.toLinearMap = (hyperbolicSum F n).baseChange E := by
      apply baseChange_ext
      intro v
      simp [e, piRight_apply, piRightHom_tmul, hyperbolicSum, QuadraticMap.pi_apply,
        baseChangeHyperbolicPlane, Algebra.smul_def, map_sum, map_mul]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] (Fin n → F × F)) => p v) h

noncomputable def baseChangeDiagonal {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → F) :
    (QuadraticForm.baseChange E (weightedSumSquares F a)).IsometryEquiv
      (weightedSumSquares E (fun i => algebraMap F E (a i))) where
  toLinearEquiv := TensorProduct.piScalarRight F E E I
  map_app' := by
    have h : (weightedSumSquares E (fun i => algebraMap F E (a i))).comp
        (TensorProduct.piScalarRight F E E I).toLinearMap = QuadraticForm.baseChange E (weightedSumSquares F a) := by
      apply baseChange_ext
      intro v
      simp [weightedSumSquares_apply, Algebra.smul_def, map_sum, map_mul,
        TensorProduct.piScalarRightHom_tmul]
    intro v
    exact congrArg (fun p : QuadraticForm E (E ⊗[F] (I → F)) => p v) h

universe u

/-- A scalar extension which preserves anisotropy of diagonal forms also
preserves the Witt index of every nondegenerate form. -/
theorem wittIndex_preserved_of_anisotropy {F E V : Type u}
    [Field F] [Field E] [Algebra F E] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate)
    (preserve : ∀ (m : ℕ) (a : Fin m → F),
      (∀ x : Fin m → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) →
      ∀ x : Fin m → E, (∑ i, algebraMap F E (a i) * x i ^ 2) = 0 → x = 0) :
    ∃ n, (IsGreatest {m : ℕ | ∃ U : Submodule F V,
        Module.finrank F U = m ∧ ∀ u ∈ U, q u = 0} n) ∧
      IsGreatest {m : ℕ | ∃ U : Submodule E (E ⊗[F] V),
        Module.finrank E U = m ∧ ∀ u ∈ U, (q.baseChange E) u = 0} n := by
  obtain ⟨n, A, _, _, _, r, hr, ⟨e⟩⟩ := exists_witt_decomposition q hq
  refine ⟨n, wittIndex_of_decomposition q r hr n e, ?_⟩
  obtain ⟨a, ⟨ed⟩⟩ := r.equivalent_weightedSumSquares
  let d := weightedSumSquares F a
  let dE := weightedSumSquares E (fun i => algebraMap F E (a i))
  have hdiag : ∀ x : Fin (Module.finrank F A) → F,
      (∑ i, a i * x i ^ 2) = 0 → x = 0 := by
    intro x hx
    have hpre : r (ed.symm x) = 0 := by
      rw [ed.symm.map_app]
      simpa only [weightedSumSquares_apply, smul_eq_mul, _root_.sq] using hx
    exact ed.symm.toLinearEquiv.map_eq_zero_iff.mp (hr _ hpre)
  have hE : dE.Anisotropic := by
    intro x hx
    apply preserve _ a hdiag x
    simpa only [dE, weightedSumSquares_apply, smul_eq_mul, _root_.sq] using hx
  let em := ((QuadraticMap.IsometryEquiv.refl (hyperbolicSum F n)).prod ed.symm).trans e
  let et := (baseChangeProd (E := E) (hyperbolicSum F n) d).trans
    ((baseChangeHyperbolicSum (F := F) (E := E) n).prod (baseChangeDiagonal (E := E) a))
  exact wittIndex_of_decomposition (q.baseChange E) dE hE n
    (et.symm.trans (baseChangeIsometry (E := E) em))

/-- Extending scalars by a finite odd degree leaves the largest dimension of
a totally isotropic subspace unchanged. -/
theorem wittIndex_preserved_of_odd_finrank {F E V : Type u}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate) (hodd : Odd (Module.finrank F E)) :
    ∃ n, (IsGreatest {m : ℕ | ∃ U : Submodule F V,
        Module.finrank F U = m ∧ ∀ u ∈ U, q u = 0} n) ∧
      IsGreatest {m : ℕ | ∃ U : Submodule E (E ⊗[F] V),
        Module.finrank E U = m ∧ ∀ u ∈ U, (q.baseChange E) u = 0} n :=
  wittIndex_preserved_of_anisotropy q hq fun _ a ha =>
    PfTenKNSpringer.anisotropic_of_odd_finrank a ha hodd

/-- A multivariate purely transcendental extension preserves the Witt index
over an infinite base field. -/
theorem wittIndex_preserved_over_rational_functions {F J E V : Type u}
    [Field F] [Infinite F] [Invertible (2 : F)] [Field E] [Algebra F E]
    [Algebra (MvPolynomial J F) E] [IsScalarTower F (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate) :
    ∃ n, (IsGreatest {m : ℕ | ∃ U : Submodule F V,
        Module.finrank F U = m ∧ ∀ u ∈ U, q u = 0} n) ∧
      IsGreatest {m : ℕ | ∃ U : Submodule E (E ⊗[F] V),
        Module.finrank E U = m ∧ ∀ u ∈ U, (q.baseChange E) u = 0} n := by
  apply wittIndex_preserved_of_anisotropy (E := E) q hq
  intro m a ha x hx
  simp only [IsScalarTower.algebraMap_apply F (MvPolynomial J F) E] at hx
  exact PfTenKNBinarySubform.anisotropic_fractionRing_mvPolynomial (J := J) a ha x hx

end PfTenKNWittBaseChange

/-! Scalar extension commutes with the even Clifford algebra in characteristic
different from two. -/

namespace PfTenKNEvenCliffordBaseChange

open CliffordAlgebra TensorProduct
open scoped TensorProduct

variable {F V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]

private theorem eq_of_add_self_eq_add_self {K M : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] {x y : M} (h : x + x = y + y) : x = y := by
  rw [← two_smul K, ← two_smul K] at h
  exact (smul_right_injective _ (Invertible.ne_zero (2 : K))) h

private noncomputable def evenProjection (q : QuadraticForm F V) :
    CliffordAlgebra q →ₗ[F] CliffordAlgebra.even q :=
  (LinearMap.fst F (evenOdd q 0) (evenOdd q 1)).comp
    (Submodule.prodEquivOfIsCompl (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q)).symm.toLinearMap

omit [Invertible (2 : F)] in
private theorem evenProjection_left (q : QuadraticForm F V) (x : even q) :
    evenProjection q (x : CliffordAlgebra q) = x := by
  let y : evenOdd q 0 := ⟨x.val, x.2⟩
  exact congrArg Prod.fst (Submodule.prodEquivOfIsCompl_symm_apply_left
    (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q) y)

omit [Invertible (2 : F)] in
private theorem evenProjection_double (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    (↑(evenProjection q x) : CliffordAlgebra q) + ↑(evenProjection q x) = x + involute x := by
  let e := Submodule.prodEquivOfIsCompl (evenOdd q 0) (evenOdd q 1) (evenOdd_isCompl q)
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
  have h : evenProjection q (e (u, v)) = u := by
    change (e.symm (e (u, v))).1 = u
    rw [e.symm_apply_apply]
  rw [h, Submodule.coe_prodEquivOfIsCompl', map_add,
    involute_eq_of_mem_even u.2, involute_eq_of_mem_odd v.2]
  abel

/-- In characteristic different from two, the even algebra is the fixed
subalgebra of the grading involution. -/
theorem mem_even_iff_involute_eq (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    x ∈ even q ↔ involute x = x := by
  constructor
  · exact fun h => involute_eq_of_mem_even h
  · intro h
    have hd := evenProjection_double q x
    rw [h] at hd
    have he : (↑(evenProjection q x) : CliffordAlgebra q) = x :=
      eq_of_add_self_eq_add_self (K := F) hd
    exact he ▸ (evenProjection q x).2

omit [Invertible (2 : F)] in
private theorem isometry_involute {W : Type*} [AddCommGroup W] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (e : q.IsometryEquiv r)
    (x : CliffordAlgebra q) :
    equivOfIsometry e (involute x) = involute (equivOfIsometry e x) := by
  let f := (equivOfIsometry e).toAlgHom
  have h : f.comp involute = involute.comp f := by
    apply CliffordAlgebra.hom_ext
    ext v
    change equivOfIsometry e (involute (ι q v)) = involute (equivOfIsometry e (ι q v))
    simp [equivOfIsometry_apply, map_apply_ι]
  exact AlgHom.congr_fun h x

/-- An isometry of forms induces an algebra equivalence of their even
Clifford algebras. -/
noncomputable def evenEquivOfIsometry {W : Type*} [AddCommGroup W] [Module F W]
    {q : QuadraticForm F V} {r : QuadraticForm F W} (e : q.IsometryEquiv r) :
    even q ≃ₐ[F] even r := by
  let f := equivOfIsometry e
  have hf (x : even q) : f x.val ∈ even r := by
    apply (mem_even_iff_involute_eq _ _).2
    rw [← isometry_involute e, involute_eq_of_mem_even x.2]
  let g := (f.toAlgHom.comp (even q).val).codRestrict (even r) hf
  apply AlgEquiv.ofBijective g
  constructor
  · intro x y h
    apply Subtype.ext
    apply f.injective
    exact congrArg Subtype.val h
  · intro y
    have hy : f.symm y.val ∈ even q := by
      apply (mem_even_iff_involute_eq _ _).2
      rw [show f.symm = equivOfIsometry e.symm from equivOfIsometry_symm e,
        ← isometry_involute e.symm, involute_eq_of_mem_even y.2]
    exact ⟨⟨f.symm y.val, hy⟩, Subtype.ext (f.apply_symm_apply _)⟩

private def evenHomScale (q r : QuadraticForm F V) (u : F) (hu : u ≠ 0)
    (hr : r = u • q) : even q →ₐ[F] even r :=
  even.lift q
    { bilin := u⁻¹ • (even.ι r).bilin
      contract := fun x => by
        change u⁻¹ • (even.ι r).bilin x x = _
        rw [(even.ι r).contract, hr]
        change u⁻¹ • algebraMap F (even (u • q)) (u * q x) =
          algebraMap F (even (u • q)) (q x)
        rw [Algebra.smul_def, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
      contract_mid := fun x y z => by
        change (u⁻¹ • (even.ι r).bilin x y) * (u⁻¹ • (even.ι r).bilin y z) =
          q y • (u⁻¹ • (even.ι r).bilin x z)
        rw [smul_mul_smul_comm, (even.ι r).contract_mid, hr]
        change (u⁻¹ * u⁻¹) • ((u * q y) • (even.ι (u • q)).bilin x z) =
          q y • (u⁻¹ • (even.ι (u • q)).bilin x z)
        rw [smul_smul, smul_smul]
        congr 1
        field_simp }

omit [Invertible (2 : F)] in
private theorem evenHomScale_ι (q r : QuadraticForm F V) (u : F) (hu : u ≠ 0)
    (hr : r = u • q) (x y : V) :
    evenHomScale q r u hu hr ((even.ι q).bilin x y) = u⁻¹ • (even.ι r).bilin x y :=
  even.lift_ι _ _ _ _

omit [Invertible (2 : F)] in
private theorem evenHomScale_inverse (q r : QuadraticForm F V) (u v : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hr : r = u • q) (hq : q = v • r)
    (huv : u * v = 1) :
    (evenHomScale r q v hv hq).comp (evenHomScale q r u hu hr) = AlgHom.id F _ := by
  apply even.algHom_ext
  apply EvenHom.ext
  ext x y : 2
  change evenHomScale r q v hv hq (evenHomScale q r u hu hr ((even.ι q).bilin x y)) =
    (even.ι q).bilin x y
  rw [evenHomScale_ι, map_smul, evenHomScale_ι, smul_smul, ← mul_inv, huv, inv_one, one_smul]

/-- Multiplying a quadratic form by a nonzero scalar preserves its even
Clifford algebra. -/
noncomputable def evenEquivOfScale (q : QuadraticForm F V) (u : F) (hu : u ≠ 0) :
    even q ≃ₐ[F] even (u • q) := by
  have hq : q = u⁻¹ • (u • q) := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
  let h := evenHomScale q (u • q) u hu rfl
  let g := evenHomScale (u • q) q u⁻¹ (inv_ne_zero hu) hq
  exact AlgEquiv.ofAlgHom h g
    (evenHomScale_inverse _ _ _ _ (inv_ne_zero hu) hu hq rfl (inv_mul_cancel₀ hu))
    (evenHomScale_inverse _ _ _ _ hu (inv_ne_zero hu) rfl hq (mul_inv_cancel₀ hu))

variable {E : Type*} [Field E] [Algebra F E] [Invertible (2 : E)]

/-- The even Clifford algebra of a scalar-extended form is the scalar
extension of its even Clifford algebra. -/
noncomputable def evenEquivBaseChange (q : QuadraticForm F V) :
    (E ⊗[F] even q) ≃ₐ[E] even (q.baseChange E) := by
  let f : E ⊗[F] even q →ₐ[E] E ⊗[F] CliffordAlgebra q :=
    Algebra.TensorProduct.map (AlgHom.id E E) (even q).val
  let σ : E ⊗[F] CliffordAlgebra q →ₗ[E] E ⊗[F] CliffordAlgebra q :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : E →ₗ[E] E) involute.toLinearMap
  let p : E ⊗[F] CliffordAlgebra q →ₗ[E] E ⊗[F] even q :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : E →ₗ[E] E) (evenProjection q)
  have hleft (z : E ⊗[F] even q) : p (f z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [f, p, evenProjection_left]
    | add x y hx hy => simp [map_add, hx, hy]
  have hfixed (z : E ⊗[F] even q) : σ (f z) = f z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      have hx : involute (x : CliffordAlgebra q) = x := involute_eq_of_mem_even x.2
      simp [f, σ, hx]
    | add x y hx hy => simp [map_add, hx, hy]
  have hdouble (z : E ⊗[F] CliffordAlgebra q) : f (p z) + f (p z) = z + σ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      simp only [f, p, σ, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.val_apply,
        AlgHom.toLinearMap_apply, ← TensorProduct.tmul_add, evenProjection_double]
    | add x y hx hy =>
      simp only [map_add] at *
      calc
        _ = (f (p x) + f (p x)) + (f (p y) + f (p y)) := by abel
        _ = _ := by rw [hx, hy]; abel
  have hcommute (x : CliffordAlgebra (q.baseChange E)) :
      toBaseChange E q (involute x) = σ (toBaseChange E q x) := by
    exact toBaseChange_involute E q x
  let g := (ofBaseChange E q).comp f
  have hg (z : E ⊗[F] even q) : g z ∈ even (q.baseChange E) := by
    apply (mem_even_iff_involute_eq _ _).2
    apply (equivBaseChange E q).injective
    change toBaseChange E q (involute (ofBaseChange E q (f z))) =
      toBaseChange E q (ofBaseChange E q (f z))
    rw [hcommute, toBaseChange_ofBaseChange, hfixed]
  let g' := g.codRestrict (even (q.baseChange E)) hg
  apply AlgEquiv.ofBijective g'
  constructor
  · intro x y h
    have he := congrArg (fun z : even (q.baseChange E) => toBaseChange E q z.val) h
    change toBaseChange E q (ofBaseChange E q (f x)) =
      toBaseChange E q (ofBaseChange E q (f y)) at he
    rw [toBaseChange_ofBaseChange, toBaseChange_ofBaseChange] at he
    simpa only [hleft] using congrArg p he
  · intro x
    let z := toBaseChange E q (x : CliffordAlgebra (q.baseChange E))
    have hz : σ z = z := by
      rw [← hcommute, involute_eq_of_mem_even x.2]
    have hd := hdouble z
    rw [hz] at hd
    have he := eq_of_add_self_eq_add_self (K := E) hd
    refine ⟨p z, Subtype.ext ?_⟩
    change ofBaseChange E q (f (p z)) = x.val
    rw [he]
    exact ofBaseChange_toBaseChange E q x.val

/-- Base change for the diagonal forms used by the reductions. -/
noncomputable def evenDiagonalEquivBaseChange {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → F) :
    (E ⊗[F] even (QuadraticMap.weightedSumSquares F a)) ≃ₐ[E]
      even (QuadraticMap.weightedSumSquares E (fun i => algebraMap F E (a i))) :=
  (evenEquivBaseChange (E := E) (QuadraticMap.weightedSumSquares F a)).trans
    (evenEquivOfIsometry (PfTenKNWittBaseChange.baseChangeDiagonal (E := E) a))

/-- Under an odd-degree scalar extension, an even Clifford algebra with a
central division coefficient algebra of two-power dimension retains its
matrix size and its division coefficient property. -/
theorem evenDiagonal_presentation_of_odd_degree {I D ι : Type*}
    [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    [FiniteDimensional F E]
    (a : I → F) (e : even (QuadraticMap.weightedSumSquares F a) ≃ₐ[F] Matrix ι ι D)
    (k : ℕ) (hk : Module.finrank F D = 2 ^ k) (hodd : Odd (Module.finrank F E)) :
    Nonempty (even (QuadraticMap.weightedSumSquares E (fun i => algebraMap F E (a i))) ≃ₐ[E]
      Matrix ι ι (E ⊗[F] D)) ∧
      ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  obtain ⟨⟨m⟩, h⟩ := PfTenKNCliffordIndex.matrix_presentation_preserved_of_odd_degree
    (E := E) e k hk hodd
  exact ⟨⟨(evenDiagonalEquivBaseChange (E := E) a).symm.trans m⟩, h⟩

/-- Under a unirational scalar extension, an even Clifford algebra presented
over a central division coefficient algebra retains the matrix size and
division coefficient property. -/
theorem evenDiagonal_presentation_of_unirational {I D ι G J : Type*}
    [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    [Field G] [Algebra F G] [Algebra (MvPolynomial J F) G]
    [IsScalarTower F (MvPolynomial J F) G] [IsFractionRing (MvPolynomial J F) G]
    (a : I → F) (e : even (QuadraticMap.weightedSumSquares F a) ≃ₐ[F] Matrix ι ι D)
    (emb : E →ₐ[F] G) :
    Nonempty (even (QuadraticMap.weightedSumSquares E (fun i => algebraMap F E (a i))) ≃ₐ[E]
      Matrix ι ι (E ⊗[F] D)) ∧
      ∀ x : E ⊗[F] D, x ≠ 0 → IsUnit x := by
  obtain ⟨⟨m⟩, h⟩ := PfTenKNCliffordIndex.matrix_presentation_preserved_of_unirational
    (J := J) e emb
  exact ⟨⟨(evenDiagonalEquivBaseChange (E := E) a).symm.trans m⟩, h⟩

/-- Normalize the first diagonal coefficient to minus one and remove it.
This identifies the even Clifford algebra in dimension nine with an ordinary
Clifford algebra in dimension eight. -/
noncomputable def evenNineEquivCliffordEight (a : Fin 9 → F) (ha : a 0 ≠ 0) :
    even (QuadraticMap.weightedSumSquares F a) ≃ₐ[F]
      CliffordAlgebra (QuadraticMap.weightedSumSquares F
        (fun i : Fin 8 => -((a 0)⁻¹) * a i.succ)) := by
  let u := -((a 0)⁻¹)
  have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  have hu0 : u * a 0 = -1 := by rw [show u = -((a 0)⁻¹) from rfl, neg_mul, inv_mul_cancel₀ ha]
  let q := QuadraticMap.weightedSumSquares F (fun i : Fin 8 => u * a i.succ)
  let r := QuadraticMap.weightedSumSquares F a
  let l := (LinearEquiv.prodComm F (Fin 8 → F) F).trans
    (Fin.consLinearEquiv F fun _ : Fin 9 => F)
  have hmap (t : (Fin 8 → F) × F) :
      (u • r) (l t) = CliffordAlgebra.EquivEven.Q' q t := by
    rw [CliffordAlgebra.EquivEven.Q'_apply]
    have hl : l t = Fin.cons (α := fun _ : Fin 9 => F) t.2 t.1 := rfl
    rw [hl]
    simp only [r, q, smul_apply, QuadraticMap.weightedSumSquares_apply,
      smul_eq_mul, Fin.sum_univ_succ (n := 8), Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, ← mul_assoc, hu0, neg_one_mul, Finset.mul_sum]
    have hsum :
        ∑ i : Fin 8, u * (a i.succ * (t.1 i * t.1 i)) =
          ∑ i : Fin 8, u * a i.succ * (t.1 i * t.1 i) :=
      Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  let iso : (CliffordAlgebra.EquivEven.Q' q).IsometryEquiv (u • r) := ⟨l, hmap⟩
  exact (evenEquivOfScale r u hu).trans
    ((evenEquivOfIsometry iso).symm.trans (CliffordAlgebra.equivEven q).symm)

end PfTenKNEvenCliffordBaseChange

/-! Matrix model of a Clifford algebra after adjoining a hyperbolic plane. -/

namespace PfTenKNHyperbolicClifford

open CliffordAlgebra QuadraticMap PfTenKNWittSplitting
open scoped Matrix

universe uF

variable {F : Type uF} {V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]

private def generator (q : QuadraticForm F V) :
    V × (F × F) →ₗ[F] Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) where
  toFun x := !![ι q x.1, algebraMap F (CliffordAlgebra q) x.2.1;
    algebraMap F (CliffordAlgebra q) x.2.2, -(ι q x.1)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [neg_add_rev, add_comm]
  map_smul' a x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def, map_mul]

omit [Invertible (2 : F)] in
private theorem generator_square (q : QuadraticForm F V) (x : V × (F × F)) :
    generator q x * generator q x =
      algebraMap F (Matrix (Fin 2) (Fin 2) (CliffordAlgebra q)) ((q.prod (hyperbolicPlane F)) x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply,
      ι_sq_scalar, hyperbolicPlane_apply, map_add, map_mul, mul_comm x.2.1 x.2.2]
  · exact Algebra.commutes _ _
  · rw [Algebra.commutes x.2.1 (ι q x.1)]
    simp
  · rw [Algebra.commutes x.2.2 (ι q x.1)]
    simp
  · exact add_comm _ _

private def matrixRep (q : QuadraticForm F V) :
    CliffordAlgebra (q.prod (hyperbolicPlane F)) →ₐ[F]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) :=
  CliffordAlgebra.lift _ ⟨generator q, generator_square q⟩

omit [Invertible (2 : F)] in
private theorem matrixRep_ι (q : QuadraticForm F V) (x : V × (F × F)) :
    matrixRep q (ι (q.prod (hyperbolicPlane F)) x) = generator q x :=
  CliffordAlgebra.lift_ι_apply _ _ x

private def gradedDiagonal (q : QuadraticForm F V) :
    CliffordAlgebra q →ₐ[F] Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) :=
  (Matrix.diagonalAlgHom F).comp (AlgHom.pi
    (fun i : Fin 2 => if i = 0 then AlgHom.id F _ else involute))

omit [Invertible (2 : F)] in
private theorem gradedDiagonal_in_range (q : QuadraticForm F V) (x : CliffordAlgebra q) :
    gradedDiagonal q x ∈ (matrixRep q).range := by
  let f := CliffordAlgebra.map (QuadraticMap.Isometry.inl q (hyperbolicPlane F))
  have h : (matrixRep q).comp f = gradedDiagonal q := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change matrixRep q (f (ι q v)) = gradedDiagonal q (ι q v)
    rw [show f (ι q v) = ι (q.prod (hyperbolicPlane F)) (v, 0) from map_apply_ι _ _,
      matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, gradedDiagonal]
  exact ⟨f x, AlgHom.congr_fun h x⟩

omit [Invertible (2 : F)] in
private theorem offDiagonal_in_range (q : QuadraticForm F V) :
    Matrix.single (0 : Fin 2) 1 1 ∈ (matrixRep q).range ∧
      Matrix.single (1 : Fin 2) 0 (1 : CliffordAlgebra q) ∈ (matrixRep q).range := by
  constructor
  · refine ⟨ι (q.prod (hyperbolicPlane F)) (0, (1, 0)), ?_⟩
    change matrixRep q (ι (q.prod (hyperbolicPlane F)) _) = _
    rw [matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, Matrix.single]
  · refine ⟨ι (q.prod (hyperbolicPlane F)) (0, (0, 1)), ?_⟩
    change matrixRep q (ι (q.prod (hyperbolicPlane F)) _) = _
    rw [matrixRep_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator, Matrix.single]

omit [Invertible (2 : F)] in
private theorem matrixRep_surjective (q : QuadraticForm F V) :
    Function.Surjective (matrixRep q) := by
  let S := (matrixRep q).range
  obtain ⟨h01, h10⟩ := offDiagonal_in_range q
  have h00 : Matrix.single (0 : Fin 2) 0 (1 : CliffordAlgebra q) ∈ S := by
    have h := S.mul_mem h01 h10
    simpa only [Matrix.single_mul_single_same, one_mul] using h
  have hsingle (i j : Fin 2) (x : CliffordAlgebra q) : Matrix.single i j x ∈ S := by
    have hx : Matrix.single (0 : Fin 2) 0 x ∈ S := by
      have h := S.mul_mem (gradedDiagonal_in_range q x) h00
      convert h using 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gradedDiagonal, Matrix.single, Matrix.diagonal_apply, Matrix.mul_apply]
    have h01x : Matrix.single (0 : Fin 2) 1 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, mul_one] using S.mul_mem hx h01
    have h10x : Matrix.single (1 : Fin 2) 0 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, one_mul] using S.mul_mem h10 hx
    have h11x : Matrix.single (1 : Fin 2) 1 x ∈ S := by
      simpa only [Matrix.single_mul_single_same, one_mul] using S.mul_mem h10 h01x
    fin_cases i <;> fin_cases j
    · exact hx
    · exact h01x
    · exact h10x
    · exact h11x
  intro A
  show A ∈ S
  rw [Matrix.matrix_eq_sum_single A]
  exact sum_mem fun i _ => sum_mem fun j _ => hsingle i j (A i j)

private noncomputable def cliffordBasis (q : QuadraticForm F V) [FiniteDimensional F V] :
    Module.Basis (Finset (Fin (Module.finrank F V))) F (CliffordAlgebra q) :=
  (Module.finBasis F V).ExteriorAlgebra.map (CliffordAlgebra.equivExterior q).symm

theorem finrank_clifford (q : QuadraticForm F V) [FiniteDimensional F V] :
    Module.finrank F (CliffordAlgebra q) = 2 ^ Module.finrank F V := by
  rw [Module.finrank_eq_card_basis (cliffordBasis q), Fintype.card_finset, Fintype.card_fin]

/-- Adjoining a hyperbolic plane gives two-by-two matrices over the original Clifford algebra. -/
noncomputable def hyperbolicPlaneEquiv (q : QuadraticForm F V) [FiniteDimensional F V] :
    CliffordAlgebra (q.prod (hyperbolicPlane F)) ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra q) := by
  letI : FiniteDimensional F (CliffordAlgebra q) := Module.Finite.of_basis (cliffordBasis q)
  letI : FiniteDimensional F (CliffordAlgebra (q.prod (hyperbolicPlane F))) :=
    Module.Finite.of_basis (cliffordBasis (q.prod (hyperbolicPlane F)))
  have hrank : Module.finrank F (CliffordAlgebra (q.prod (hyperbolicPlane F))) =
      Module.finrank F (Matrix (Fin 2) (Fin 2) (CliffordAlgebra q)) := by
    rw [finrank_clifford, Module.finrank_matrix, finrank_clifford, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self, Fintype.card_fin, pow_add]
    ring
  have hsurj := matrixRep_surjective q
  exact AlgEquiv.ofBijective (matrixRep q)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (matrixRep q).toLinearMap) hrank).mpr hsurj, hsurj⟩

private noncomputable def emptyHyperbolicEquiv :
    (hyperbolicSum F 0).IsometryEquiv (0 : QuadraticForm F Unit) where
  toLinearEquiv :=
    { toFun := fun _ => ()
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => Subsingleton.elim _ _ }
  map_app' t := by simp [hyperbolicSum, QuadraticMap.pi_apply]

private noncomputable def appendHyperbolic (n : ℕ) :
    ((hyperbolicSum F n).prod (hyperbolicPlane F)).IsometryEquiv (hyperbolicSum F (n + 1)) where
  toLinearEquiv := (LinearEquiv.prodComm F _ _).trans
    (Fin.consLinearEquiv F fun _ : Fin (n + 1) => F × F)
  map_app' t := by
    simp [hyperbolicSum, QuadraticMap.pi_apply, Fin.sum_univ_succ, add_comm]

/-- The Clifford algebra of a split form of dimension `2 * n` is a matrix
algebra of degree `2 ^ n` over the ground field. -/
noncomputable def hyperbolicSumEquiv (n : ℕ) :
    CliffordAlgebra (hyperbolicSum F n) ≃ₐ[F] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) F := by
  induction n with
  | zero =>
    let f := Algebra.ofId F (Matrix (Fin 1) (Fin 1) F)
    have hf : Function.Bijective f := by
      refine ⟨fun a b h => ?_, fun M => ⟨M 0 0, ?_⟩⟩
      · have h' := congrArg (fun M : Matrix (Fin 1) (Fin 1) F => M 0 0) h
        simpa [f, Matrix.algebraMap_matrix_apply] using h'
      · ext i j
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain rfl : j = 0 := Subsingleton.elim _ _
        simp [f, Matrix.algebraMap_matrix_apply]
    exact (CliffordAlgebra.equivOfIsometry emptyHyperbolicEquiv).trans
      (CliffordAlgebraRing.equiv.trans (AlgEquiv.ofBijective f hf))
  | succ n ih =>
    let e : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
      finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))
    exact (CliffordAlgebra.equivOfIsometry (appendHyperbolic n).symm).trans
      ((hyperbolicPlaneEquiv (hyperbolicSum F n)).trans
        (ih.mapMatrix.trans ((Matrix.compAlgEquiv _ _ _ _).trans
          (Matrix.reindexAlgEquiv F F e))))

theorem hyperbolicSum_nondegenerate (n : ℕ) : (hyperbolicSum F n).Nondegenerate := by
  apply nondegenerate_polar_iff.mp
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun x y => (polar_comm (hyperbolicSum F n) y x).trans)).mpr
  intro x hx
  funext i
  have hfirst := hx (Pi.single i (0, 1))
  have hsecond := hx (Pi.single i (1, 0))
  have hp (y : F × F) : polar (hyperbolicSum F n) x (Pi.single i y) =
      polar (hyperbolicPlane F) (x i) y := by
    rw [hyperbolicSum, QuadraticMap.Ring.polar_pi, Finset.sum_eq_single i, Pi.single_eq_same]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [polarBilin_apply_apply, hp] at hfirst hsecond
  have h₁ : (x i).1 = 0 := by
    simpa [polar, hyperbolicPlane_apply, mul_add] using hfirst
  have h₂ : (x i).2 = 0 := by
    simpa [polar, hyperbolicPlane_apply, add_mul] using hsecond
  exact Prod.ext h₁ h₂

universe v

theorem clifford_split_of_isAlgClosed {K W : Type v} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (q : QuadraticForm K W) (hq : q.Nondegenerate) (n : ℕ)
    (hd : Module.finrank K W = 2 * n) :
    Nonempty (CliffordAlgebra q ≃ₐ[K] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K) := by
  have hs : Module.finrank K (Fin n → K × K) = 2 * n := by
    rw [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self]
    simp [Nat.mul_comm]
  obtain ⟨e⟩ := q.equivalent_weightedSumSquares_of_isAlgClosed
    (nondegenerate_associated_iff.mpr hq).1
  obtain ⟨f⟩ := (hyperbolicSum K n).equivalent_weightedSumSquares_of_isAlgClosed
    (nondegenerate_associated_iff.mpr (hyperbolicSum_nondegenerate n)).1
  rw [hd] at e
  rw [hs] at f
  exact ⟨(CliffordAlgebra.equivOfIsometry (e.trans f.symm)).trans (hyperbolicSumEquiv n)⟩

section Descent

open scoped TensorProduct
open TensorProduct

universe u

variable {K E : Type*} {A : Type u} [Field K] [Field E] [Ring A] [Algebra K E] [Algebra K A]

private theorem isSimpleRing_of_baseChange [Nontrivial A] [IsSimpleRing (E ⊗[K] A)] :
    IsSimpleRing A := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_right.mpr fun hI => ?_
  have inj (B : Type u) [Ring B] [Algebra K B] :
      Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[K] E ⊗[K] B) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K E).injective
  let f : A →ₐ[K] I.ringCon.Quotient := I.ringCon.mkₐ (α := K)
  let g := Algebra.TensorProduct.map (AlgHom.id E E) f
  have : Nontrivial I.ringCon.Quotient := by
    refine ⟨⟨f 1, f 0, fun h => hI (I.one_mem_iff.mp ?_)⟩⟩
    let _ := I.ringCon.toSetoid
    change Quotient.mk' (1 : A) = Quotient.mk' 0 at h
    exact (I.mem_iff 1).mpr (Quotient.eq'.mp h)
  have := (inj I.ringCon.Quotient).nontrivial
  have hg : Function.Injective g := g.toRingHom.injective
  rw [← I.ker_ringCon_mk']
  apply (TwoSidedIdeal.ker_eq_bot f.toRingHom).mpr
  intro x y h
  change f x = f y at h
  apply inj A
  apply hg
  change g (1 ⊗ₜ[K] x) = g (1 ⊗ₜ[K] y)
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, h]

private theorem isCentral_of_baseChange [Algebra.IsCentral E (E ⊗[K] A)] :
    Algebra.IsCentral K A := by
  constructor
  intro x hx
  let i : A →ₐ[K] E ⊗[K] A := Algebra.TensorProduct.includeRight
  have hi : i x ∈ Subalgebra.center K (E ⊗[K] A) :=
    Algebra.TensorProduct.includeRight_map_center_le K E A
      (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)
  have hi' : i x ∈ Subalgebra.center E (E ⊗[K] A) := by
    simpa only [Subalgebra.mem_center_iff] using hi
  obtain ⟨e, he⟩ := Algebra.IsCentral.out (K := E) (D := E ⊗[K] A) hi'
  obtain ⟨r, hr⟩ := ((Algebra.ofId K E).toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  have hr1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  let s := (TensorProduct.lid K A).toLinearMap.comp (TensorProduct.map r (LinearMap.id (R := K)))
  have h := congrArg s he
  change s (e ⊗ₜ[K] (1 : A)) = s ((1 : E) ⊗ₜ[K] x) at h
  have h' : r e • (1 : A) = x := by
    simpa [s, TensorProduct.map_tmul, hr1] using h
  exact ⟨r e, (Algebra.algebraMap_eq_smul_one _).trans h'⟩

end Descent

section Diagonal

open scoped TensorProduct

private theorem diagonal_nondegenerate {I : Type*} [Fintype I] (a : I → F)
    (ha : ∀ i, a i ≠ 0) : (weightedSumSquares F a).Nondegenerate := by
  classical
  apply nondegenerate_polar_iff.mp
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun x y => (polar_comm (weightedSumSquares F a) y x).trans)).mpr
  intro x hx
  funext i
  have h := hx (Pi.single i 1)
  rw [polarBilin_apply_apply] at h
  have he : polar (weightedSumSquares F a) x (Pi.single i 1) = 2 * a i * x i := by
    simp only [polar, weightedSumSquares_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (Invertible.ne_zero _) (ha i))

/-- A nondegenerate diagonal form of even dimension has a central simple
Clifford algebra. -/
theorem diagonal_clifford_central_simple (n : ℕ) (a : Fin (2 * n) → F)
    (ha : ∀ i, a i ≠ 0) :
    Algebra.IsCentral F (CliffordAlgebra (weightedSumSquares F a)) ∧
      IsSimpleRing (CliffordAlgebra (weightedSumSquares F a)) := by
  let E := AlgebraicClosure F
  have htwo : (2 : E) ≠ 0 := by
    intro h
    have h' : algebraMap F E (2 : F) = algebraMap F E 0 := by
      simpa only [map_ofNat, map_zero] using h
    exact Invertible.ne_zero (2 : F) ((algebraMap F E).injective h')
  let _ := invertibleOfNonzero htwo
  let q := weightedSumSquares F a
  let b := fun i => algebraMap F E (a i)
  let qE := weightedSumSquares E b
  have hb : ∀ i, b i ≠ 0 := by
    intro i h
    apply ha i
    apply (algebraMap F E).injective
    simpa only [b, map_zero] using h
  have hd : Module.finrank E (Fin (2 * n) → E) = 2 * n := by simp
  obtain ⟨e⟩ := clifford_split_of_isAlgClosed qE (diagonal_nondegenerate b hb) n hd
  let e' := (CliffordAlgebra.equivBaseChange E q).symm.trans
    ((CliffordAlgebra.equivOfIsometry
      (PfTenKNWittBaseChange.baseChangeDiagonal (E := E) a)).trans e)
  have : Nonempty (Fin (2 ^ n)) := ⟨⟨0, pow_pos (by decide) n⟩⟩
  have : IsSimpleRing (E ⊗[F] CliffordAlgebra q) :=
    IsSimpleRing.of_ringEquiv e'.symm.toRingEquiv inferInstance
  have : Algebra.IsCentral E (E ⊗[F] CliffordAlgebra q) :=
    Algebra.IsCentral.of_algEquiv E _ _ e'.symm
  exact ⟨isCentral_of_baseChange (E := E), isSimpleRing_of_baseChange (K := F) (E := E)⟩

end Diagonal

/-- The even Clifford algebra of a nondegenerate diagonal nine-dimensional
form is central simple. -/
theorem even_nine_central_simple (a : Fin 9 → F) (ha : ∀ i, a i ≠ 0) :
    Algebra.IsCentral F (even (weightedSumSquares F a)) ∧
      IsSimpleRing (even (weightedSumSquares F a)) := by
  let b : Fin 8 → F := fun i => -((a 0)⁻¹) * a i.succ
  have hb (i : Fin 8) : b i ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (ha 0))) (ha i.succ)
  obtain ⟨hc, hs⟩ := diagonal_clifford_central_simple 4 b hb
  let e := PfTenKNEvenCliffordBaseChange.evenNineEquivCliffordEight a (ha 0)
  exact ⟨Algebra.IsCentral.of_algEquiv F _ _ e.symm,
    IsSimpleRing.of_ringEquiv e.symm.toRingEquiv hs⟩

theorem even_nine_finrank (a : Fin 9 → F) (ha : a 0 ≠ 0) :
    Module.finrank F (even (weightedSumSquares F a)) = 256 := by
  let e := PfTenKNEvenCliffordBaseChange.evenNineEquivCliffordEight a ha
  rw [e.toLinearEquiv.finrank_eq, finrank_clifford]
  norm_num [Module.finrank_pi_fintype]

theorem even_nine_division_presentation (a : Fin 9 → F) (ha : ∀ i, a i ≠ 0) :
    ∃ (m : ℕ) (_ : NeZero m) (D : Type uF) (_ : DivisionRing D) (_ : Algebra F D)
      (_ : FiniteDimensional F D), Algebra.IsCentral F D ∧
        Nonempty (even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin m) (Fin m) D) ∧
        m * m * Module.finrank F D = 256 := by
  let A := even (weightedSumSquares F a)
  let e₈ := PfTenKNEvenCliffordBaseChange.evenNineEquivCliffordEight a (ha 0)
  have : FiniteDimensional F A := .of_basis ((cliffordBasis _).map e₈.symm.toLinearEquiv)
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  obtain ⟨hc, hs⟩ := even_nine_central_simple a ha
  obtain ⟨m, hm, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  refine ⟨m, hm, D, inferInstance, inferInstance, inferInstance, ?_, ⟨e⟩, ?_⟩
  · have hc' : Algebra.IsCentral F (Matrix (Fin m) (Fin m) D) :=
      Algebra.IsCentral.of_algEquiv F _ _ e
    constructor
    intro d hd
    have hmem : Matrix.scalarAlgHom (Fin m) F d ∈ Subalgebra.center F (Matrix (Fin m) (Fin m) D) := by
      rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
      exact Subalgebra.mem_map.mpr ⟨d, hd, rfl⟩
    obtain ⟨c, h⟩ := hc'.out hmem
    have hh := congrArg (fun M : Matrix (Fin m) (Fin m) D => M 0 0) h
    exact ⟨c, by simpa [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply] using hh⟩
  · have h := e.toLinearEquiv.finrank_eq
    rw [even_nine_finrank a (ha 0), Module.finrank_matrix, Fintype.card_fin] at h
    exact h.symm

end PfTenKNHyperbolicClifford

/-! The exterior spinor model for a sum of hyperbolic planes. -/

namespace PfTenKNSplitSpinor

open PfTenKNWittSplitting QuadraticMap CliffordAlgebra
open scoped Matrix

variable {F : Type*} [Field F]

abbrev Spinors (F : Type*) (n : ℕ) := (Fin n → Bool) → F
abbrev Vectors (F : Type*) (n : ℕ) := Fin n → F × F

private def component {n : ℕ} (b : Bool) (s : Spinors F (n + 1)) : Spinors F n :=
  fun s' => s (Fin.cons b s')

/-- Prepending a hyperbolic pair gives the two-by-two block action on
the components of a spinor with first exterior coordinate absent or present. -/
def action : (n : ℕ) → Vectors F n → Spinors F n → Spinors F n
  | 0, _, _ => 0
  | n + 1, v, s => fun t =>
      if t 0 then
        (v 0).2 * component false s (Fin.tail t) -
          action n (Fin.tail v) (component true s) (Fin.tail t)
      else
        action n (Fin.tail v) (component false s) (Fin.tail t) +
          (v 0).1 * component true s (Fin.tail t)

private theorem action_false {n : ℕ} (v : Vectors F (n + 1)) (s : Spinors F (n + 1)) :
    component false (action (n + 1) v s) =
      action n (Fin.tail v) (component false s) + (v 0).1 • component true s := by
  funext t
  simp [action, component, smul_eq_mul]

private theorem action_true {n : ℕ} (v : Vectors F (n + 1)) (s : Spinors F (n + 1)) :
    component true (action (n + 1) v s) =
      (v 0).2 • component false s - action n (Fin.tail v) (component true s) := by
  funext t
  simp [action, component, smul_eq_mul]

omit [Field F] in
private theorem component_ext {n : ℕ} {s t : Spinors F (n + 1)}
    (h₀ : component false s = component false t)
    (h₁ : component true s = component true t) : s = t := by
  funext x
  rw [← Fin.cons_self_tail x]
  cases h : x 0
  · exact congrFun h₀ (Fin.tail x)
  · exact congrFun h₁ (Fin.tail x)

private theorem action_add_spinor (n : ℕ) (v : Vectors F n) (s t : Spinors F n) :
    action n v (s + t) = action n v s + action n v t := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    apply component_ext
    · change component false (action (n + 1) v (s + t)) =
        component false (action (n + 1) v s) + component false (action (n + 1) v t)
      simp only [action_false]
      change action n (Fin.tail v) (component false s + component false t) +
        (v 0).1 • (component true s + component true t) = _
      rw [ih, smul_add]
      abel
    · change component true (action (n + 1) v (s + t)) =
        component true (action (n + 1) v s) + component true (action (n + 1) v t)
      simp only [action_true]
      change (v 0).2 • (component false s + component false t) -
        action n (Fin.tail v) (component true s + component true t) = _
      rw [ih, smul_add]
      abel

private theorem action_smul_spinor (n : ℕ) (v : Vectors F n) (a : F) (s : Spinors F n) :
    action n v (a • s) = a • action n v s := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    apply component_ext
    · change component false (action (n + 1) v (a • s)) = a • component false (action (n + 1) v s)
      rw [action_false, action_false]
      change action n (Fin.tail v) (a • component false s) + (v 0).1 • (a • component true s) = _
      rw [ih, smul_add, smul_comm ((v 0).1) a]
    · change component true (action (n + 1) v (a • s)) = a • component true (action (n + 1) v s)
      rw [action_true, action_true]
      change (v 0).2 • (a • component false s) - action n (Fin.tail v) (a • component true s) = _
      rw [ih, smul_sub, smul_comm ((v 0).2) a]

private theorem action_sub_spinor (n : ℕ) (v : Vectors F n) (s t : Spinors F n) :
    action n v (s - t) = action n v s - action n v t := by
  rw [sub_eq_add_neg, action_add_spinor, ← neg_one_smul F t,
    action_smul_spinor, neg_one_smul, sub_eq_add_neg]

private theorem action_add_vector (n : ℕ) (v w : Vectors F n) (s : Spinors F n) :
    action n (v + w) s = action n v s + action n w s := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    apply component_ext
    · change component false (action (n + 1) (v + w) s) =
        component false (action (n + 1) v s) + component false (action (n + 1) w s)
      simp only [action_false]
      change action n (Fin.tail v + Fin.tail w) (component false s) +
        ((v 0).1 + (w 0).1) • component true s = _
      rw [ih, add_smul]
      abel
    · change component true (action (n + 1) (v + w) s) =
        component true (action (n + 1) v s) + component true (action (n + 1) w s)
      simp only [action_true]
      change ((v 0).2 + (w 0).2) • component false s -
        action n (Fin.tail v + Fin.tail w) (component true s) = _
      rw [ih, add_smul]
      abel

private theorem action_smul_vector (n : ℕ) (a : F) (v : Vectors F n) (s : Spinors F n) :
    action n (a • v) s = a • action n v s := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    apply component_ext
    · change component false (action (n + 1) (a • v) s) = a • component false (action (n + 1) v s)
      rw [action_false, action_false]
      change action n (a • Fin.tail v) (component false s) +
        (a * (v 0).1) • component true s = _
      rw [ih, smul_add, mul_smul]
    · change component true (action (n + 1) (a • v) s) = a • component true (action (n + 1) v s)
      rw [action_true, action_true]
      change (a * (v 0).2) • component false s -
        action n (a • Fin.tail v) (component true s) = _
      rw [ih, smul_sub, mul_smul]

def vectorAction (n : ℕ) : Vectors F n →ₗ[F] Module.End F (Spinors F n) where
  toFun v :=
    { toFun := action n v
      map_add' := action_add_spinor n v
      map_smul' := action_smul_spinor n v }
  map_add' v w := LinearMap.ext (action_add_vector n v w)
  map_smul' a v := LinearMap.ext (action_smul_vector n a v)

/-- Toggle one exterior coordinate of a basis label. -/
def flipBit : (n : ℕ) → Fin n → (Fin n → Bool) → (Fin n → Bool)
  | 0, i, _ => i.elim0
  | n + 1, i, t => Fin.cases (Fin.cons (!t 0) (Fin.tail t))
      (fun j => Fin.cons (t 0) (flipBit n j (Fin.tail t))) i

/-- The sign from crossing the exterior coordinates before the toggled coordinate. -/
def exteriorSign : (n : ℕ) → Fin n → (Fin n → Bool) → F
  | 0, i, _ => i.elim0
  | n + 1, i, t => Fin.cases (1 : F)
      (fun j => if t 0 then -exteriorSign n j (Fin.tail t) else exteriorSign n j (Fin.tail t)) i

/-- Each coordinate of the action is a sum over the basis labels obtained
by one bit flip. -/
theorem action_apply (n : ℕ) (v : Vectors F n) (s : Spinors F n) (t : Fin n → Bool) :
    action n v s t =
      ∑ i : Fin n, exteriorSign n i t * (if t i then (v i).2 else (v i).1) * s (flipBit n i t) := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    cases ht : t 0
    · simp only [action, ht, Bool.false_eq_true, ↓reduceIte, ih, exteriorSign, flipBit,
        Fin.cases_zero, Fin.cases_succ, Bool.not_false, one_mul, component, Fin.tail_def]
      exact add_comm _ _
    · simp only [action, ht, ↓reduceIte, ih, exteriorSign, flipBit, Fin.cases_zero,
        Fin.cases_succ, Bool.not_true, one_mul, component, Fin.tail_def, neg_mul]
      rw [Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem hyperbolicSum_succ (n : ℕ) (v : Vectors F (n + 1)) :
    hyperbolicSum F (n + 1) v = (v 0).1 * (v 0).2 + hyperbolicSum F n (Fin.tail v) := by
  simp only [hyperbolicSum, QuadraticMap.pi_apply, hyperbolicPlane_apply]
  exact Fin.sum_univ_succ (fun i => (v i).1 * (v i).2)

theorem action_square (n : ℕ) (v : Vectors F n) (s : Spinors F n) :
    action n v (action n v s) = hyperbolicSum F n v • s := by
  induction n with
  | zero => simp [action, hyperbolicSum, QuadraticMap.pi_apply]
  | succ n ih =>
    apply component_ext
    · change component false (action (n + 1) v (action (n + 1) v s)) =
        hyperbolicSum F (n + 1) v • component false s
      rw [action_false, action_false, action_true, action_add_spinor, action_smul_spinor,
        ih, smul_sub, ← mul_smul, hyperbolicSum_succ, add_smul]
      abel
    · change component true (action (n + 1) v (action (n + 1) v s)) =
        hyperbolicSum F (n + 1) v • component true s
      rw [action_true, action_false, action_true, action_sub_spinor, action_smul_spinor,
        ih, smul_add, ← mul_smul, hyperbolicSum_succ, mul_comm (v 0).1 (v 0).2, add_smul]
      abel

/-- Parity of an exterior basis element indexed by a subset. -/
def parity : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, t => Bool.xor (t 0) (parity n (Fin.tail t))

/-- The grading operator acts by `(-1)^degree` on the exterior basis. -/
def grading (n : ℕ) : Module.End F (Spinors F n) where
  toFun s t := if parity n t then -s t else s t
  map_add' s t := by
    funext x
    cases h : parity n x <;> simp [h, add_comm]
  map_smul' c s := by
    funext x
    cases h : parity n x <;> simp [h, smul_eq_mul]

@[simp] theorem grading_involutive (n : ℕ) (s : Spinors F n) :
    grading n (grading n s) = s := by
  funext x
  change (if parity n x then -(if parity n x then -s x else s x) else
    (if parity n x then -s x else s x)) = s x
  cases parity n x <;> simp

def gradingEquiv (n : ℕ) : Spinors F n ≃ₗ[F] Spinors F n where
  toLinearMap := grading n
  invFun := grading n
  left_inv := grading_involutive n
  right_inv := grading_involutive n

private theorem grading_false {n : ℕ} (s : Spinors F (n + 1)) :
    component false (grading (n + 1) s) = grading n (component false s) := by
  funext t
  cases h : parity n t <;> simp [grading, component, parity, h]

private theorem grading_true {n : ℕ} (s : Spinors F (n + 1)) :
    component true (grading (n + 1) s) = -grading n (component true s) := by
  funext t
  cases h : parity n t <;> simp [grading, component, parity, h]

/-- Every vector swaps the two chiralities. -/
theorem grading_action (n : ℕ) (v : Vectors F n) (s : Spinors F n) :
    grading n (action n v s) = -action n v (grading n s) := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    apply component_ext
    · change component false (grading (n + 1) (action (n + 1) v s)) =
        -component false (action (n + 1) v (grading (n + 1) s))
      rw [grading_false, action_false, action_false, grading_false, grading_true,
        map_add, map_smul, ih, smul_neg]
      abel
    · change component true (grading (n + 1) (action (n + 1) v s)) =
        -component true (action (n + 1) v (grading (n + 1) s))
      rw [grading_true, action_true, action_true, grading_false, grading_true,
        map_sub, map_smul, ih]
      have hn := (vectorAction n (Fin.tail v)).map_neg (grading n (component true s))
      change action n (Fin.tail v) (-grading n (component true s)) =
        -action n (Fin.tail v) (grading n (component true s)) at hn
      rw [hn]

/-- A vector annihilating a nonzero spinor is isotropic. -/
theorem hyperbolicSum_eq_zero_of_action_eq_zero {n : ℕ} {v : Vectors F n} {s : Spinors F n}
    (hs : s ≠ 0) (h : action n v s = 0) : hyperbolicSum F n v = 0 := by
  have hh := action_square n v s
  rw [h] at hh
  change vectorAction n v 0 = hyperbolicSum F n v • s at hh
  rw [map_zero] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_right hs

/-- The Clifford action on functions indexed by the subsets of the hyperbolic pairs. -/
def cliffordAction (n : ℕ) :
    CliffordAlgebra (hyperbolicSum F n) →ₐ[F] Module.End F (Spinors F n) :=
  CliffordAlgebra.lift _ ⟨vectorAction n, fun v => LinearMap.ext (action_square n v)⟩

@[simp] theorem cliffordAction_ι (n : ℕ) (v : Vectors F n) (s : Spinors F n) :
    cliffordAction n (ι (hyperbolicSum F n) v) s = action n v s := by
  rw [cliffordAction, CliffordAlgebra.lift_ι_apply]
  rfl

/-- On split spinors the grade involution of the Clifford algebra is
conjugation by the exterior parity operator. -/
theorem grading_conj_cliffordAction (n : ℕ) :
    ((gradingEquiv (F := F) n).conjAlgEquiv F).toAlgHom.comp (cliffordAction n) =
      (cliffordAction n).comp CliffordAlgebra.involute := by
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro s
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply,
    CliffordAlgebra.involute_ι, map_neg, LinearMap.neg_apply]
  change grading n (cliffordAction n (ι (hyperbolicSum F n) v) (grading n s)) =
    -cliffordAction n (ι (hyperbolicSum F n) v) s
  rw [cliffordAction_ι, grading_action, grading_involutive, cliffordAction_ι]

/-- An annihilator found after acting by a unit-norm vector pulls back
to an annihilator of the original spinor by Clifford conjugation. -/
theorem exists_annihilator_of_unit_action {n : ℕ} {s : Spinors F n} {w v : Vectors F n}
    (hw : hyperbolicSum F n w = 1) (hv : v ≠ 0) (h : action n v (action n w s) = 0) :
    ∃ u : Vectors F n, u ≠ 0 ∧ action n u s = 0 := by
  let q := hyperbolicSum F n
  let d := polar q w v
  refine ⟨d • w - v, ?_, ?_⟩
  · intro hu
    have he : d • w = v := sub_eq_zero.mp hu
    have hd : d = d * 2 := calc
      d = polar q w (d • w) := by rw [he]
      _ = d * 2 := by rw [polar_smul_right, polar_self, hw]; simp [smul_eq_mul]
    have hd₀ : d = 0 := by linear_combination -hd
    exact hv (by simpa [hd₀] using he.symm)
  · have hc := congrArg (fun x : CliffordAlgebra q => cliffordAction n x s)
      (CliffordAlgebra.ι_mul_ι_mul_ι (Q := q) w v)
    change cliffordAction n (ι q w * ι q v * ι q w) s =
      cliffordAction n (ι q (d • w - q w • v)) s at hc
    have hz : action n w 0 = 0 := (vectorAction n w).map_zero
    change q w = 1 at hw
    simp only [map_mul, Module.End.mul_apply, q, cliffordAction_ι] at hc
    rw [h, hz] at hc
    simpa only [q, hw, one_smul] using hc.symm

/-- The exterior action identifies the split Clifford algebra with the full
endomorphism algebra of the spinor space. -/
noncomputable def cliffordActionEquiv [Invertible (2 : F)] (n : ℕ) :
    CliffordAlgebra (hyperbolicSum F n) ≃ₐ[F] Module.End F (Spinors F n) := by
  classical
  let e := PfTenKNHyperbolicClifford.hyperbolicSumEquiv (F := F) n
  let : FiniteDimensional F (CliffordAlgebra (hyperbolicSum F n)) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  let : IsSimpleRing (CliffordAlgebra (hyperbolicSum F n)) :=
    IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance
  let f := cliffordAction (F := F) n
  have hinj : Function.Injective f := f.toRingHom.injective
  have hrank :
      Module.finrank F (CliffordAlgebra (hyperbolicSum F n)) =
        Module.finrank F (Module.End F (Spinors F n)) := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Module.finrank_self,
      Fintype.card_fin, mul_one]
    change _ = Module.finrank F ((Spinors F n) →ₗ[F] (Spinors F n))
    rw [Module.finrank_linearMap, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  exact AlgEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      hrank).mp hinj⟩

@[simp] theorem cliffordActionEquiv_ι [Invertible (2 : F)] (n : ℕ)
    (v : Vectors F n) (s : Spinors F n) :
    cliffordActionEquiv n (ι (hyperbolicSum F n) v) s = action n v s :=
  cliffordAction_ι n v s

/-- Any full endomorphism model of the split Clifford algebra has the same
vector action after a linear change of spinor coordinates. -/
theorem exists_intertwiner [Invertible (2 : F)] (n : ℕ) {S : Type*}
    [AddCommGroup S] [Module F S]
    (e : CliffordAlgebra (hyperbolicSum F n) ≃ₐ[F] Module.End F S) :
    ∃ T : S ≃ₗ[F] Spinors F n, ∀ v s,
      T (e (ι (hyperbolicSum F n) v) s) = action n v (T s) := by
  let f := e.symm.trans (cliffordActionEquiv n)
  obtain ⟨T, hT⟩ := f.eq_linearEquivConjAlgEquiv
  refine ⟨T, fun v s => ?_⟩
  have h := congrArg (fun g : Module.End F S ≃ₐ[F] Module.End F (Spinors F n) =>
    g (e (ι (hyperbolicSum F n) v)) (T s)) hT
  simpa [f, LinearEquiv.conjAlgEquiv_apply] using h.symm

/-- A nonzero kernel of a finite matrix after extending scalars already
exists over the original field. -/
theorem exists_kernel_vector_of_map {E I J : Type*} [Field E] [Fintype I] [Fintype J]
    (f : F →+* E) (A : Matrix J I F)
    (h : ∃ z : I → E, z ≠ 0 ∧ A.map f *ᵥ z = 0) :
    ∃ z : I → F, z ≠ 0 ∧ A *ᵥ z = 0 := by
  classical
  by_contra! hno
  have hinj : Function.Injective A.toLin' := by
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr (fun z hz => by
      by_contra hne
      exact hno z hne (by simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using hz))
  obtain ⟨g, hg⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hmat : g.toMatrix' * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  have hmatE : g.toMatrix'.map f * A.map f = 1 := by
    rw [← Matrix.map_mul, hmat, Matrix.map_one f (map_zero f) (map_one f)]
  obtain ⟨z, hz, hn⟩ := h
  apply hz
  calc
    z = (g.toMatrix'.map f * A.map f) *ᵥ z := by rw [hmatE, Matrix.one_mulVec]
    _ = g.toMatrix'.map f *ᵥ (A.map f *ᵥ z) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hn, Matrix.mulVec_zero]

end PfTenKNSplitSpinor

/-! Coordinates for the even half-spin representation on five hyperbolic pairs. -/

namespace PfTenKNFivePairs

open PfTenKNSplitSpinor
open scoped Matrix

variable {F : Type*} [Field F]

/-- Label the exterior basis by the five binary digits of an index. -/
def bitLabel (m : Fin 32) (i : Fin 5) : Bool := m.val.testBit i.val

private theorem bitLabel_surjective : Function.Surjective bitLabel := by
  decide

private def flippedLabel (i : Fin 5) (m : Fin 32) : Fin 32 :=
  ⟨m.val ^^^ (2 ^ i.val), Nat.xor_lt_two_pow (show m.val < 2 ^ 5 from m.isLt)
    (Nat.pow_lt_pow_right (by decide) i.isLt)⟩

private theorem flipBit_label (i : Fin 5) (m : Fin 32) :
    flipBit 5 i (bitLabel m) = bitLabel (flippedLabel i m) := by
  decide +revert

private def bivector (s : Spinors F 5) : Matrix (Fin 5) (Fin 5) F :=
  !![0, s (bitLabel 3), s (bitLabel 5), s (bitLabel 9), s (bitLabel 17);
    -s (bitLabel 3), 0, s (bitLabel 6), s (bitLabel 10), s (bitLabel 18);
    -s (bitLabel 5), -s (bitLabel 6), 0, s (bitLabel 12), s (bitLabel 20);
    -s (bitLabel 9), -s (bitLabel 10), -s (bitLabel 12), 0, s (bitLabel 24);
    -s (bitLabel 17), -s (bitLabel 18), -s (bitLabel 20), -s (bitLabel 24), 0]

private def pfaffian4 (w : Matrix (Fin 5) (Fin 5) F) (i j k l : Fin 5) : F :=
  w i j * w k l - w i k * w j l + w i l * w j k

private def complement (i : Fin 5) : Fin 32 := flippedLabel i 31

/-- The signed coordinates of the four-form obtained by subtracting the
Pfaffian of the degree-two part from the scaled degree-four part. -/
private def dualFour (s : Spinors F 5) : Fin 5 → F :=
  let a := s (bitLabel 0)
  let w := bivector s
  ![a * s (bitLabel (complement 0)) - pfaffian4 w 1 2 3 4,
    -(a * s (bitLabel (complement 1)) - pfaffian4 w 0 2 3 4),
    a * s (bitLabel (complement 2)) - pfaffian4 w 0 1 3 4,
    -(a * s (bitLabel (complement 3)) - pfaffian4 w 0 1 2 4),
    a * s (bitLabel (complement 4)) - pfaffian4 w 0 1 2 3]

private def directionCandidate (s : Spinors F 5) (d : Fin 5 → F) : Vectors F 5 :=
  fun i => (s (bitLabel 0) * d i, -∑ j, d j * bivector s j i)

private def candidate (s : Spinors F 5) : Vectors F 5 :=
  directionCandidate s (dualFour s)

private theorem zero_of_grade {s : Spinors F 5} (hs : grading 5 s = s)
    (m : Fin 32) (hm : parity 5 (bitLabel m) = true) [Invertible (2 : F)] :
    s (bitLabel m) = 0 := by
  have h := congrFun hs (bitLabel m)
  change (if parity 5 (bitLabel m) then -s (bitLabel m) else s (bitLabel m)) = s (bitLabel m) at h
  rw [hm, if_pos rfl] at h
  have ht : (2 : F) * s (bitLabel m) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp ht).resolve_left (Invertible.ne_zero _)

set_option maxHeartbeats 2000000 in
private theorem action_candidate [Invertible (2 : F)] {s : Spinors F 5}
    (hs : grading 5 s = s) : action 5 (candidate s) s = 0 := by
  funext t
  obtain ⟨m, rfl⟩ := bitLabel_surjective t
  rw [action_apply]
  simp only [flipBit_label, Pi.zero_apply]
  fin_cases m <;>
    simp +decide [Fin.sum_univ_succ, exteriorSign, candidate,
      directionCandidate, dualFour, bivector, complement, pfaffian4, flippedLabel, bitLabel] <;>
    (try simp (disch := decide) only [zero_of_grade hs, mul_zero, add_zero, zero_add]) <;>
    ring

private def complementaryPfaffian (s : Spinors F 5) : Fin 5 → F :=
  let w := bivector s
  ![pfaffian4 w 1 2 3 4, pfaffian4 w 0 2 3 4, pfaffian4 w 0 1 3 4,
    pfaffian4 w 0 1 2 4, pfaffian4 w 0 1 2 3]

private theorem four_eq_of_dualFour_eq_zero {s : Spinors F 5} (ha : s (bitLabel 0) ≠ 0)
    (h : dualFour s = 0) (i : Fin 5) :
    s (bitLabel (complement i)) = complementaryPfaffian s i / s (bitLabel 0) := by
  apply (eq_div_iff ha).mpr
  have hi := congrFun h i
  fin_cases i <;>
    simp [dualFour, complementaryPfaffian, sub_eq_zero, mul_comm] at hi ⊢ <;>
    first | exact hi | exact hi.symm

set_option maxHeartbeats 2000000 in
private theorem action_direction_pure [Invertible (2 : F)] {s : Spinors F 5}
    (hs : grading 5 s = s) (ha : s (bitLabel 0) ≠ 0) (h : dualFour s = 0) :
    action 5 (directionCandidate s (Pi.single 0 1)) s = 0 := by
  have h1 := four_eq_of_dualFour_eq_zero ha h 1
  have h2 := four_eq_of_dualFour_eq_zero ha h 2
  have h3 := four_eq_of_dualFour_eq_zero ha h 3
  have h4 := four_eq_of_dualFour_eq_zero ha h 4
  simp [complement, flippedLabel, complementaryPfaffian, bivector, pfaffian4] at h1 h2 h3 h4
  funext t
  obtain ⟨m, rfl⟩ := bitLabel_surjective t
  rw [action_apply]
  simp only [flipBit_label, Pi.zero_apply]
  fin_cases m <;>
    simp +decide [Fin.sum_univ_succ, exteriorSign, directionCandidate,
      Pi.single_apply, bivector, flippedLabel, bitLabel] <;>
    (try simp (disch := decide) only [zero_of_grade hs, h1, h2, h3, h4, mul_zero, add_zero,
      zero_add]) <;>
    (try field_simp [ha]) <;> first | exact Or.inr trivial | ring

/-- A half-spinor in the chart with nonzero scalar coordinate has a
nonzero annihilating vector. -/
theorem exists_annihilator_of_scalar_ne_zero [Invertible (2 : F)] {s : Spinors F 5}
    (hs : grading 5 s = s) (ha : s (bitLabel 0) ≠ 0) :
    ∃ v : Vectors F 5, v ≠ 0 ∧ action 5 v s = 0 := by
  by_cases h : dualFour s = 0
  · refine ⟨directionCandidate s (Pi.single 0 1), ?_, action_direction_pure hs ha h⟩
    intro hv
    apply ha
    simpa [directionCandidate] using congrArg (fun v : Vectors F 5 => (v 0).1) hv
  · refine ⟨candidate s, ?_, action_candidate hs⟩
    intro hv
    apply h
    funext i
    have hi : s (bitLabel 0) * dualFour s i = 0 :=
      congrArg (fun v : Vectors F 5 => (v i).1) hv
    exact (mul_eq_zero.mp hi).resolve_left ha

private def unitVector (i : Fin 5) : Vectors F 5 := Pi.single i (1, 1)

private theorem action_unitVector (i : Fin 5) (s : Spinors F 5) (m : Fin 32) :
    action 5 (unitVector i) s (bitLabel m) =
      exteriorSign 5 i (bitLabel m) * s (bitLabel (flippedLabel i m)) := by
  rw [action_apply, Finset.sum_eq_single i]
  · simp only [unitVector, Pi.single_eq_same, ite_self, mul_one, flipBit_label]
  · intro j _ hj
    simp [unitVector, Pi.single_eq_of_ne hj]
  · simp

private theorem exteriorSign_ne_zero (n : ℕ) (i : Fin n) (t : Fin n → Bool) :
    (exteriorSign n i t : F) ≠ 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact one_ne_zero
    · cases h : t 0 <;> simp [exteriorSign, h, ih]

private theorem unitVector_norm (i : Fin 5) :
    PfTenKNWittSplitting.hyperbolicSum F 5 (unitVector i) = 1 := by
  simp only [PfTenKNWittSplitting.hyperbolicSum, QuadraticMap.pi_apply,
    PfTenKNWittSplitting.hyperbolicPlane_apply]
  rw [Finset.sum_eq_single i]
  · simp [unitVector]
  · intro j _ hj
    simp [unitVector, Pi.single_eq_of_ne hj]
  · simp

private theorem flippedLabel_involutive (i : Fin 5) (m : Fin 32) :
    flippedLabel i (flippedLabel i m) = m := by
  decide +revert

private theorem exists_lowering_bit (m : Fin 32) (hm : m ≠ 0) :
    ∃ i : Fin 5, (flippedLabel i m).val < m.val := by
  decide +revert

private theorem exists_annihilator_of_nonzero_coordinate [Invertible (2 : F)]
    {s : Spinors F 5} (hs : grading 5 s = s ∨ grading 5 s = -s)
    (m : Fin 32) (hm : s (bitLabel m) ≠ 0) :
    ∃ v : Vectors F 5, v ≠ 0 ∧ action 5 v s = 0 := by
  by_cases hz : m = 0
  · subst m
    apply exists_annihilator_of_scalar_ne_zero _ hm
    rcases hs with hs | hs
    · exact hs
    · have h := congrFun hs (bitLabel 0)
      change s (bitLabel 0) = -s (bitLabel 0) at h
      have ht : (2 : F) * s (bitLabel 0) = 0 := by linear_combination h
      exact False.elim (mul_ne_zero (Invertible.ne_zero _) hm ht)
  · obtain ⟨i, hi⟩ := exists_lowering_bit m hz
    let s' := action 5 (unitVector i) s
    have hg : grading 5 s' = s' ∨ grading 5 s' = -s' := by
      change grading 5 (action 5 (unitVector i) s) = s' ∨
        grading 5 (action 5 (unitVector i) s) = -s'
      rw [grading_action]
      rcases hs with hs | hs
      · exact Or.inr (by rw [hs])
      · left
        have hn := (vectorAction 5 (unitVector (F := F) i)).map_neg s
        change action 5 (unitVector i) (-s) = -s' at hn
        rw [hs, hn, neg_neg]
    have hne : s' (bitLabel (flippedLabel i m)) ≠ 0 := by
      change action 5 (unitVector i) s (bitLabel (flippedLabel i m)) ≠ 0
      rw [action_unitVector, flippedLabel_involutive]
      exact mul_ne_zero (exteriorSign_ne_zero _ _ _) hm
    obtain ⟨v, hv, h⟩ := exists_annihilator_of_nonzero_coordinate hg (flippedLabel i m) hne
    exact exists_annihilator_of_unit_action (unitVector_norm i) hv h
termination_by m.val

/-- Every nonzero half-spinor for five hyperbolic pairs has a
nonzero annihilating vector, for either chirality. -/
theorem exists_annihilator [Invertible (2 : F)] {s : Spinors F 5} (hs : s ≠ 0)
    (hg : grading 5 s = s ∨ grading 5 s = -s) :
    ∃ v : Vectors F 5, v ≠ 0 ∧ action 5 v s = 0 := by
  have h : ∃ m : Fin 32, s (bitLabel m) ≠ 0 := by
    by_contra! hall
    apply hs
    funext t
    obtain ⟨m, rfl⟩ := bitLabel_surjective t
    exact hall m
  obtain ⟨m, hm⟩ := h
  exact exists_annihilator_of_nonzero_coordinate hg m hm

end PfTenKNFivePairs

/-! Untwisting the Clifford algebra of an orthogonal sum using an anticommuting element. -/

namespace PfTenKNCliffordOrthogonalTensor

open CliffordAlgebra QuadraticMap
open Algebra.TensorProduct PfTenKNHyperbolicClifford
open scoped TensorProduct

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

private abbrev Target (q : QuadraticForm F V) (r : QuadraticForm F W) (d : F) :=
  CliffordAlgebra q ⊗[F] CliffordAlgebra (d⁻¹ • r)

private def generator (q : QuadraticForm F V) (r : QuadraticForm F W) (d : F)
    (v : CliffordAlgebra q) : V × W →ₗ[F] Target q r d :=
  ((includeLeft : CliffordAlgebra q →ₐ[F] Target q r d).toLinearMap.comp
    ((ι q).comp (LinearMap.fst F V W))) +
  (LinearMap.mulLeft F ((includeLeft : CliffordAlgebra q →ₐ[F] Target q r d) v)).comp
    ((includeRight : CliffordAlgebra (d⁻¹ • r) →ₐ[F] Target q r d).toLinearMap.comp
      ((ι (d⁻¹ • r)).comp (LinearMap.snd F V W)))

private theorem generator_apply (q : QuadraticForm F V) (r : QuadraticForm F W) (d : F)
    (v : CliffordAlgebra q) (x : V × W) :
    generator q r d v x = (ι q x.1 ⊗ₜ[F] 1) + (v ⊗ₜ[F] ι (d⁻¹ • r) x.2) := by
  change (ι q x.1 ⊗ₜ[F] 1) + (v ⊗ₜ[F] 1) * (1 ⊗ₜ[F] ι (d⁻¹ • r) x.2) = _
  rw [tmul_mul_tmul, mul_one, one_mul]

private theorem generator_square (q : QuadraticForm F V) (r : QuadraticForm F W)
    (d : F) (hd : d ≠ 0) (v : CliffordAlgebra q)
    (hv : v * v = algebraMap F _ d)
    (hanti : ∀ x, ι q x * v + v * ι q x = 0) (x : V × W) :
    generator q r d v x * generator q r d v x =
      algebraMap F (Target q r d) ((q.prod r) x) := by
  rw [generator_apply]
  simp only [mul_add, add_mul, tmul_mul_tmul, mul_one, one_mul, ι_sq_scalar, hv]
  have hc : ((ι q x.1 * v) ⊗ₜ[F] ι (d⁻¹ • r) x.2) +
      ((v * ι q x.1) ⊗ₜ[F] ι (d⁻¹ • r) x.2) = 0 := by
    rw [← TensorProduct.add_tmul, hanti, TensorProduct.zero_tmul]
  have hs : (algebraMap F (CliffordAlgebra q) d ⊗ₜ[F]
      algebraMap F (CliffordAlgebra (d⁻¹ • r)) ((d⁻¹ • r) x.2)) =
      algebraMap F (Target q r d) (r x.2) := by
    rw [← show (algebraMap F (Target q r d) d) *
        (algebraMap F (Target q r d) ((d⁻¹ • r) x.2)) =
          (algebraMap F (CliffordAlgebra q) d ⊗ₜ[F]
            algebraMap F (CliffordAlgebra (d⁻¹ • r)) ((d⁻¹ • r) x.2)) by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply',
        tmul_mul_tmul, mul_one, one_mul]]
    rw [← map_mul, smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  rw [hs]
  change _ = algebraMap F (Target q r d) (q x.1 + r x.2)
  rw [map_add, Algebra.TensorProduct.algebraMap_apply]
  calc
    _ = (algebraMap F (CliffordAlgebra q) (q x.1) ⊗ₜ[F] 1) +
        (((ι q x.1 * v) ⊗ₜ[F] ι (d⁻¹ • r) x.2) +
          ((v * ι q x.1) ⊗ₜ[F] ι (d⁻¹ • r) x.2)) + algebraMap F (Target q r d) (r x.2) := by abel
    _ = _ := by simp only [hc, add_zero, Algebra.TensorProduct.algebraMap_apply]

/-- The homomorphism which uses an anticommuting element to implement the
Clifford sign rule in the ordinary tensor product. -/
def tensorRep (q : QuadraticForm F V) (r : QuadraticForm F W) (d : F) (hd : d ≠ 0)
    (v : CliffordAlgebra q) (hv : v * v = algebraMap F _ d)
    (hanti : ∀ x, ι q x * v + v * ι q x = 0) :
    CliffordAlgebra (q.prod r) →ₐ[F] Target q r d :=
  CliffordAlgebra.lift _ ⟨generator q r d v, generator_square q r d hd v hv hanti⟩

theorem tensorRep_ι (q : QuadraticForm F V) (r : QuadraticForm F W) (d : F) (hd : d ≠ 0)
    (v : CliffordAlgebra q) (hv : v * v = algebraMap F _ d)
    (hanti : ∀ x, ι q x * v + v * ι q x = 0) (x : V × W) :
    tensorRep q r d hd v hv hanti (ι (q.prod r) x) =
      (ι q x.1 ⊗ₜ[F] 1) + (v ⊗ₜ[F] ι (d⁻¹ • r) x.2) := by
  rw [tensorRep, CliffordAlgebra.lift_ι_apply, generator_apply]

theorem tensorRep_surjective (q : QuadraticForm F V) (r : QuadraticForm F W) (d : F) (hd : d ≠ 0)
    (v : CliffordAlgebra q) (hv : v * v = algebraMap F _ d)
    (hanti : ∀ x, ι q x * v + v * ι q x = 0) :
    Function.Surjective (tensorRep q r d hd v hv hanti) := by
  let f := tensorRep q r d hd v hv hanti
  let S := f.range
  let g := CliffordAlgebra.map (QuadraticMap.Isometry.inl q r)
  have hleft_eq : f.comp g = (includeLeft : CliffordAlgebra q →ₐ[F] Target q r d) := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    change f (g (ι q x)) = ι q x ⊗ₜ[F] 1
    rw [show g (ι q x) = ι (q.prod r) (x, 0) from map_apply_ι _ _,
      tensorRep_ι, map_zero, TensorProduct.tmul_zero, add_zero]
  have hleft (x : CliffordAlgebra q) : x ⊗ₜ[F] (1 : CliffordAlgebra (d⁻¹ • r)) ∈ S :=
    ⟨g x, AlgHom.congr_fun hleft_eq x⟩
  let v' := algebraMap F (CliffordAlgebra q) d⁻¹ * v
  have hv' : v' * v = 1 := by
    change (algebraMap F (CliffordAlgebra q) d⁻¹ * v) * v = 1
    rw [mul_assoc, hv, ← map_mul, inv_mul_cancel₀ hd, map_one]
  have hright_gen (x : W) : (1 : CliffordAlgebra q) ⊗ₜ[F] ι (d⁻¹ • r) x ∈ S := by
    have hx : v ⊗ₜ[F] ι (d⁻¹ • r) x ∈ S := by
      refine ⟨ι (q.prod r) (0, x), ?_⟩
      change tensorRep q r d hd v hv hanti (ι (q.prod r) (0, x)) = _
      rw [tensorRep_ι, map_zero, TensorProduct.zero_tmul, zero_add]
    simpa only [tmul_mul_tmul, one_mul, hv'] using S.mul_mem (hleft v') hx
  have hright (x : CliffordAlgebra (d⁻¹ • r)) : (1 : CliffordAlgebra q) ⊗ₜ[F] x ∈ S := by
    induction x using CliffordAlgebra.induction with
    | algebraMap a => rw [← Algebra.TensorProduct.algebraMap_apply']; exact S.algebraMap_mem a
    | ι w => exact hright_gen w
    | mul x y hx hy => simpa only [tmul_mul_tmul, one_mul] using S.mul_mem hx hy
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact S.add_mem hx hy
  intro x
  show x ∈ S
  induction x using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul a b => simpa only [tmul_mul_tmul, mul_one, one_mul] using S.mul_mem (hleft a) (hright b)
  | add a b ha hb => exact S.add_mem ha hb

private theorem finite_clifford {A : Type*} [Invertible (2 : F)]
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (q : QuadraticForm F A) : FiniteDimensional F (CliffordAlgebra q) :=
  Module.Finite.of_basis ((Module.finBasis F A).ExteriorAlgebra.map (CliffordAlgebra.equivExterior q).symm)

/-- For finite-dimensional forms the ordinary tensor model is an isomorphism. -/
noncomputable def orthogonalTensorEquiv [Invertible (2 : F)] [FiniteDimensional F V]
    [FiniteDimensional F W] (q : QuadraticForm F V) (r : QuadraticForm F W) (d : F) (hd : d ≠ 0)
    (v : CliffordAlgebra q) (hv : v * v = algebraMap F _ d)
    (hanti : ∀ x, ι q x * v + v * ι q x = 0) :
    CliffordAlgebra (q.prod r) ≃ₐ[F] Target q r d := by
  letI := finite_clifford q
  letI := finite_clifford (d⁻¹ • r)
  letI := finite_clifford (q.prod r)
  let f := tensorRep q r d hd v hv hanti
  have hrank : Module.finrank F (CliffordAlgebra (q.prod r)) = Module.finrank F (Target q r d) := by
    rw [finrank_clifford, Module.finrank_prod]
    change _ = Module.finrank F (CliffordAlgebra q ⊗[F] CliffordAlgebra (d⁻¹ • r))
    rw [Module.finrank_tensorProduct, finrank_clifford, finrank_clifford, pow_add]
  have hs := tensorRep_surjective q r d hd v hv hanti
  exact AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hrank).mpr hs, hs⟩

/-- The volume element of a diagonal binary form is the product of its two
coordinate generators. -/
noncomputable def binaryVolume (a : Fin 2 → F) : CliffordAlgebra (weightedSumSquares F a) :=
  ι (weightedSumSquares F a) (Pi.single 0 1) * ι (weightedSumSquares F a) (Pi.single 1 1)

theorem binaryVolume_properties (a : Fin 2 → F) :
    binaryVolume a * binaryVolume a = algebraMap F _ (-(a 0 * a 1)) ∧
      ∀ x, ι (weightedSumSquares F a) x * binaryVolume a +
        binaryVolume a * ι (weightedSumSquares F a) x = 0 := by
  let q := weightedSumSquares F a
  let e (i : Fin 2) : Fin 2 → F := Pi.single i 1
  let z (i : Fin 2) := ι q (e i)
  have hsq (i : Fin 2) : z i * z i = algebraMap F _ (a i) := by
    dsimp only [z]
    rw [ι_sq_scalar]
    simp [q, e, weightedSumSquares_apply, Pi.single_apply]
  have he : q.IsOrtho (e 1) (e 0) := by
    rw [← isOrtho_polarBilin]
    change polar q (e 1) (e 0) = 0
    simp [polar, q, e, weightedSumSquares_apply, Fin.sum_univ_two, Pi.single_apply]
  have hcomm : z 1 * z 0 = -(z 0 * z 1) := ι_mul_ι_comm_of_isOrtho he
  have hanti₀ : z 0 * (z 0 * z 1) + (z 0 * z 1) * z 0 = 0 := by
    rw [mul_assoc (z 0) (z 1) (z 0), hcomm, mul_neg, add_neg_cancel]
  have hanti₁ : z 1 * (z 0 * z 1) + (z 0 * z 1) * z 1 = 0 := by
    rw [← mul_assoc (z 1) (z 0) (z 1), hcomm, neg_mul, neg_add_cancel]
  constructor
  · change (z 0 * z 1) * (z 0 * z 1) = _
    rw [← mul_assoc, mul_assoc (z 0) (z 1) (z 0), hcomm, mul_neg, neg_mul,
      ← mul_assoc (z 0) (z 0) (z 1), mul_assoc (z 0 * z 0) (z 1) (z 1),
      hsq, hsq, ← map_mul, map_neg]
  · intro x
    have hx : x 0 • e 0 + x 1 • e 1 = x := by
      funext i
      fin_cases i <;> simp [e]
    have hz : ι q x = x 0 • z 0 + x 1 • z 1 := by
      simpa only [map_add, LinearMap.map_smul, z] using congrArg (ι q) hx.symm
    change ι q x * (z 0 * z 1) + (z 0 * z 1) * ι q x = 0
    rw [hz, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
    calc
      _ = x 0 • (z 0 * (z 0 * z 1) + (z 0 * z 1) * z 0) +
          x 1 • (z 1 * (z 0 * z 1) + (z 0 * z 1) * z 1) := by simp only [smul_add]; abel
      _ = 0 := by simp only [hanti₀, hanti₁, smul_zero, add_zero]

/-- Splitting off a diagonal binary block gives an ordinary tensor product,
with the other quadratic form scaled by the inverse signed determinant. -/
noncomputable def binaryTensorEquiv [Invertible (2 : F)] [FiniteDimensional F W]
    (a : Fin 2 → F) (ha : ∀ i, a i ≠ 0) (r : QuadraticForm F W) :
    CliffordAlgebra ((weightedSumSquares F a).prod r) ≃ₐ[F]
      (CliffordAlgebra (weightedSumSquares F a) ⊗[F]
        CliffordAlgebra ((-(a 0 * a 1))⁻¹ • r)) :=
  orthogonalTensorEquiv _ _ _ (neg_ne_zero.mpr (mul_ne_zero (ha 0) (ha 1)))
    (binaryVolume a) (binaryVolume_properties a).1 (binaryVolume_properties a).2

end PfTenKNCliffordOrthogonalTensor

/-! The commutative ring presentation by nonzero diagonal line classes. -/

namespace PfTenKNWittPresentation

open scoped MonoidAlgebra

variable (F : Type*) [Field F]

abbrev Free := MonoidAlgebra ℤ Fˣ

noncomputable def gen : Fˣ →* Free F := MonoidAlgebra.of ℤ Fˣ

/-- The defining diagonal relations: square rescaling, the hyperbolic line
pair, and the change of basis for a diagonal binary form. -/
def Relations (r : Free F) : Prop :=
  (∃ s : Fˣ, r = gen F (s ^ 2) - 1) ∨
  r = gen F (-1) + 1 ∨
  ∃ a b : Fˣ, ∃ h : (a : F) + (b : F) ≠ 0,
    r = gen F a + gen F b -
      (gen F (Units.mk0 ((a : F) + (b : F)) h) +
        gen F (a * b / Units.mk0 ((a : F) + (b : F)) h))

noncomputable def relationIdeal : Ideal (Free F) := Ideal.span (Set.ofPred (Relations F))

abbrev DiagonalWittRing := Free F ⧸ relationIdeal F

noncomputable def unitLine : Fˣ →* DiagonalWittRing F :=
  (Ideal.Quotient.mk (relationIdeal F)).toMonoidHom.comp (gen F)

theorem unitLine_apply (u : Fˣ) :
    unitLine F u = Ideal.Quotient.mk (relationIdeal F) (gen F u) := rfl

/-- The line class is extended by zero at zero so it can be
used with leading coefficients. -/
noncomputable def line (x : F) : DiagonalWittRing F := by
  classical
  exact if h : x = 0 then 0 else unitLine F (Units.mk0 x h)

@[simp] theorem line_zero : line F 0 = 0 := by simp [line]

@[simp] theorem line_coe (u : Fˣ) : line F (u : F) = unitLine F u := by
  simp [line, Units.ne_zero]

@[simp] theorem line_one : line F 1 = 1 := by
  simpa only [Units.val_one, map_one] using line_coe F (1 : Fˣ)

theorem line_mul (x y : F) : line F (x * y) = line F x * line F y := by
  by_cases hx : x = 0
  · simp only [hx, zero_mul, line_zero]
    exact (zero_mul (line F y)).symm
  by_cases hy : y = 0
  · simp only [hy, mul_zero, line_zero]
    exact (mul_zero (line F x)).symm
  let u := Units.mk0 x hx
  let v := Units.mk0 y hy
  change line F ((u * v : Fˣ) : F) = line F (u : F) * line F (v : F)
  rw [line_coe, line_coe, line_coe, map_mul]

private theorem rel_zero {r : Free F} (hr : Relations F r) :
    Ideal.Quotient.mk (relationIdeal F) r = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr)

theorem unitLine_sq (u : Fˣ) : unitLine F (u ^ 2) = 1 := by
  have h := rel_zero F (r := gen F (u ^ 2) - 1) (Or.inl ⟨u, rfl⟩)
  exact sub_eq_zero.mp (by simpa only [map_sub, map_one, unitLine_apply] using h)

theorem unitLine_neg_one : unitLine F (-1) = -1 := by
  have h := rel_zero F (r := gen F (-1) + 1) (Or.inr (Or.inl rfl))
  exact eq_neg_of_add_eq_zero_left (by simpa only [map_add, map_one, unitLine_apply] using h)

theorem line_neg (x : F) (_hx : x ≠ 0) : line F (-x) = -line F x := by
  rw [← neg_one_mul x, line_mul, show line F (-1) = -1 from
    (line_coe F (-1 : Fˣ)).trans (unitLine_neg_one F)]
  ring

theorem line_square_scale (x s : F) (_hx : x ≠ 0) (hs : s ≠ 0) :
    line F (x * s ^ 2) = line F x := by
  rw [line_mul]
  have h : line F (s ^ 2) = 1 := by
    change line F (((Units.mk0 s hs : Fˣ) ^ 2 : Fˣ) : F) = 1
    rw [line_coe, unitLine_sq]
  rw [h]
  exact mul_one (line F x)

theorem line_binary (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hd : x + y ≠ 0) :
    line F x + line F y = line F (x + y) + line F (x * y / (x + y)) := by
  let a := Units.mk0 x hx
  let b := Units.mk0 y hy
  let d := Units.mk0 (x + y) hd
  have h := rel_zero F (r := gen F a + gen F b - (gen F d + gen F (a * b / d)))
    (Or.inr (Or.inr ⟨a, b, hd, rfl⟩))
  have he : unitLine F a + unitLine F b = unitLine F d + unitLine F (a * b / d) :=
    sub_eq_zero.mp (by simpa only [map_sub, map_add, unitLine_apply] using h)
  simpa only [← line_coe, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0, a, b, d] using he

/-- Universal map from the presentation to a commutative ring equipped with
multiplicative line classes satisfying the three relations. -/
noncomputable def lift {A : Type*} [CommRing A] (f : Fˣ →* A)
    (hsq : ∀ s : Fˣ, f (s ^ 2) = 1)
    (hneg : f (-1) = -1)
    (hbin : ∀ a b : Fˣ, ∀ h : (a : F) + (b : F) ≠ 0,
      let d := Units.mk0 ((a : F) + (b : F)) h
      f a + f b = f d + f (a * b / d)) :
    DiagonalWittRing F →+* A :=
  Ideal.Quotient.lift (relationIdeal F) (MonoidAlgebra.lift ℤ A Fˣ f).toRingHom (by
    intro r hr
    have hkill : relationIdeal F ≤ RingHom.ker (MonoidAlgebra.lift ℤ A Fˣ f).toRingHom := by
      apply Ideal.span_le.mpr
      rintro r (⟨s, rfl⟩ | rfl | ⟨a, b, h, rfl⟩)
      · simp [RingHom.mem_ker, gen, hsq]
      · simp [RingHom.mem_ker, gen, hneg]
      · simp [RingHom.mem_ker, gen, sub_eq_zero]
        exact hbin a b h
    exact hkill hr)

@[simp] theorem lift_unitLine {A : Type*} [CommRing A] (f : Fˣ →* A)
    (hsq hneg hbin) (u : Fˣ) : lift F f hsq hneg hbin (unitLine F u) = f u := by
  exact MonoidAlgebra.lift_of f u

/-- The presented ring is generated by its line classes. -/
theorem hom_ext {A : Type*} [CommRing A] {f g : DiagonalWittRing F →+* A}
    (h : ∀ u : Fˣ, f (unitLine F u) = g (unitLine F u)) : f = g := by
  let q := Ideal.Quotient.mk (relationIdeal F)
  have he : f.comp q = g.comp q := by
    apply MonoidAlgebra.ringHom_ext'
    · exact Subsingleton.elim _ _
    · ext u
      exact h u
  apply RingHom.ext
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact RingHom.congr_fun he r

/-- Dimension of a diagonal presentation modulo two. -/
noncomputable def dimension : DiagonalWittRing F →+* ZMod 2 :=
  lift F 1 (by simp) (by change (1 : ZMod 2) = -1; decide) (by simp)

/-- The dimension-zero ideal in the presentation. -/
noncomputable def fundamental : Ideal (DiagonalWittRing F) := RingHom.ker (dimension F)

@[simp] theorem dimension_unitLine (u : Fˣ) : dimension F (unitLine F u) = 1 := by
  simp [dimension]

theorem dimension_line_of_ne {x : F} (hx : x ≠ 0) : dimension F (line F x) = 1 := by
  simp [line, hx]

theorem two_mem_fundamental : (2 : DiagonalWittRing F) ∈ fundamental F := by
  rw [fundamental, RingHom.mem_ker]
  have h : (2 : DiagonalWittRing F) = 1 + 1 := by ring
  rw [h, map_add, map_one]
  decide

theorem binary_mem_fundamental {x : F} (hx : x ≠ 0) : 1 + line F x ∈ fundamental F := by
  rw [fundamental, RingHom.mem_ker, map_add, map_one, dimension_line_of_ne F hx]
  decide

/-- A field embedding acts on the presented line classes. -/
noncomputable def map {G : Type*} [Field G] (f : F →+* G) :
    DiagonalWittRing F →+* DiagonalWittRing G :=
  lift (A := DiagonalWittRing G) F ((unitLine G).comp (Units.map f.toMonoidHom)) (by
    intro s
    change unitLine G ((Units.map f.toMonoidHom) (s ^ 2)) = 1
    rw [map_pow, unitLine_sq]) (by
    have hn : Units.map f.toMonoidHom (-1 : Fˣ) = (-1 : Gˣ) :=
      Units.ext (by change f (-1) = -1; simp)
    change unitLine G ((Units.map f.toMonoidHom) (-1 : Fˣ)) = -1
    rw [hn, unitLine_neg_one]) (by
    intro a b h
    let d := Units.mk0 ((a : F) + (b : F)) h
    have he := line_binary G (f a) (f b)
      (by simpa using f.injective.ne a.ne_zero)
      (by simpa using f.injective.ne b.ne_zero)
      (by simpa only [map_add, map_zero] using f.injective.ne h)
    rw [← map_add, ← map_mul, ← map_div₀] at he
    have hf (x : F) : f.toMonoidHom x = f x := rfl
    simpa only [MonoidHom.comp_apply, ← line_coe, Units.coe_map, Units.val_mul,
      Units.val_div_eq_div_val, Units.val_mk0, d, hf] using he)

@[simp] theorem map_unitLine {G : Type*} [Field G] (f : F →+* G) (u : Fˣ) :
    map F f (unitLine F u) = unitLine G (Units.map f.toMonoidHom u) := by
  unfold map
  rw [lift_unitLine]
  rfl

theorem map_fundamental_pow {G : Type*} [Field G] (f : F →+* G) (n : ℕ)
    {x : DiagonalWittRing F} (hx : x ∈ fundamental F ^ n) :
    map F f x ∈ fundamental G ^ n := by
  let : CommRing (DiagonalWittRing F) := inferInstance
  let : CommRing (DiagonalWittRing G) := inferInstance
  have he : (dimension G).comp (map F f) = dimension F := by
    apply hom_ext F
    intro u
    simp
  have hle : Ideal.map (map F f) (fundamental F) ≤ fundamental G := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    exact (RingHom.congr_fun he y).trans hy
  have hm := Ideal.mem_map_of_mem (map F f) hx
  rw [Ideal.map_pow (map F f) (fundamental F) n] at hm
  exact (show (Ideal.map (map F f) (fundamental F)) ^ n ≤ fundamental G ^ n by gcongr) hm

end PfTenKNWittPresentation

/-! A diagonal basis move and its effect on the presented Witt class. -/

namespace PfTenKNWittBasisMove

open QuadraticMap PfTenKNWittPresentation

/-- Splitting off a nonzero sum of two diagonal weights gives the new
weights `a+b` and `ab/(a+b)`. -/
noncomputable def movedWeights {F I : Type*} [Field F] [DecidableEq I]
    (w : I → F) (i j : I) : I → F :=
  fun k => if k = i then w i + w j else
    if k = j then w i * w j / (w i + w j) else w k

private def forward {F I : Type*} [Field F] [DecidableEq I]
    (a b : F) (i j : I) (x : I → F) (k : I) : F :=
  if k = i then x i + (b / (a + b)) * x j else
    if k = j then x i - (a / (a + b)) * x j else x k

private def backward {F I : Type*} [Field F] [DecidableEq I]
    (a b : F) (i j : I) (x : I → F) (k : I) : F :=
  if k = i then (a * x i + b * x j) / (a + b) else
    if k = j then x i - x j else x k

private noncomputable def moveEquiv {F I : Type*} [Field F] [DecidableEq I]
    (a b : F) (i j : I) (hij : i ≠ j) (h : a + b ≠ 0) :
    (I → F) ≃ₗ[F] (I → F) where
  toFun := forward a b i j
  invFun := backward a b i j
  left_inv x := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [forward, backward, Ne.symm hij]
      field_simp
      <;> ring
    · by_cases hj : k = j
      · subst k
        simp [forward, backward, hi]
        field_simp
        <;> ring
      · simp [forward, backward, hi, hj]
  right_inv x := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [forward, backward, Ne.symm hij]
      field_simp
      <;> ring
    · by_cases hj : k = j
      · subst k
        simp [forward, backward, hi]
        field_simp
        <;> ring
      · simp [forward, backward, hi, hj]
  map_add' x y := by
    funext k
    by_cases hi : k = i
    · simp [forward, hi]; ring
    · by_cases hj : k = j
      · subst k
        simp [forward, Ne.symm hij]; ring
      · simp [forward, hi, hj]
  map_smul' r x := by
    funext k
    by_cases hi : k = i
    · simp [forward, hi]; ring
    · by_cases hj : k = j
      · subst k
        simp [forward, Ne.symm hij]; ring
      · simp [forward, hi, hj]

/-- Split the sum of two designated basis vectors as the first vector
of a new diagonal pair, with every other coordinate left fixed. -/
noncomputable def binary_move {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (w : I → F) (i j : I) (hij : i ≠ j) (h : w i + w j ≠ 0) :
    (weightedSumSquares F (movedWeights w i j)).IsometryEquiv (weightedSumSquares F w) where
  toLinearEquiv := moveEquiv (w i) (w j) i j hij h
  map_app' x := by
    simp only [weightedSumSquares_apply, smul_eq_mul]
    let a (k : I) := w k *
      (forward (w i) (w j) i j x k * forward (w i) (w j) i j x k)
    let b (k : I) := movedWeights w i j k * (x k * x k)
    change (∑ k, a k) = ∑ k, b k
    have hpair : a i + a j = b i + b j := by
      simp [a, b, forward, movedWeights, Ne.symm hij]
      field_simp
      <;> ring
    let S : Finset I := (Finset.univ.erase i).erase j
    have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ _
    have hj : j ∈ (Finset.univ : Finset I).erase i := by simp [Ne.symm hij]
    have hrest : (∑ k ∈ S, a k) = ∑ k ∈ S, b k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hne := Finset.mem_erase.mp hk
      have hni := (Finset.mem_erase.mp hne.2).1
      simp [a, b, forward, movedWeights, hni, hne.1]
    rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hj,
      ← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hj]
    change ((∑ k ∈ S, a k) + a j) + a i = ((∑ k ∈ S, b k) + b j) + b i
    rw [hrest, add_assoc, add_assoc, add_comm (a j) (a i), hpair, add_comm (b i) (b j)]

/-- A finite diagonal representative in the presented ring. -/
noncomputable def diagonalClass {F I : Type*} [Field F] [Fintype I] (w : I → F) :
    DiagonalWittRing F :=
  ∑ k, line F (w k)

/-- The presentation identifies the two diagonal bases of the binary move. -/
theorem binary_move_class {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (w : I → F) (i j : I) (hij : i ≠ j) (hi : w i ≠ 0) (hj : w j ≠ 0)
    (hd : w i + w j ≠ 0) :
    diagonalClass w = diagonalClass (movedWeights w i j) := by
  let S : Finset I := (Finset.univ.erase i).erase j
  have hmi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ _
  have hmj : j ∈ (Finset.univ : Finset I).erase i := by simp [Ne.symm hij]
  have hrest : (∑ k ∈ S, line F (w k)) = ∑ k ∈ S, line F (movedWeights w i j k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hne := Finset.mem_erase.mp hk
    have hni := (Finset.mem_erase.mp hne.2).1
    simp [movedWeights, hni, hne.1]
  simp only [diagonalClass]
  rw [← Finset.sum_erase_add _ _ hmi, ← Finset.sum_erase_add _ _ hmj,
    ← Finset.sum_erase_add _ _ hmi, ← Finset.sum_erase_add _ _ hmj]
  change ((∑ k ∈ S, line F (w k)) + line F (w j)) + line F (w i) =
    ((∑ k ∈ S, line F (movedWeights w i j k)) + line F (movedWeights w i j j)) +
      line F (movedWeights w i j i)
  rw [hrest]
  simp only [movedWeights, if_neg (Ne.symm hij)]
  have hb := line_binary F (w i) (w j) hi hj hd
  rw [add_assoc, add_assoc, add_comm (line F (w j)) (line F (w i)), hb]
  exact congrArg (fun z => (∑ k ∈ S, line F (movedWeights w i j k)) + z) (add_comm _ _)

/-- If at least two entries are nonzero and their total is nonzero, a
nonzero pair sum exists in characteristic different from two. -/
theorem exists_pair_to_merge {F I : Type*} [Field F] [NeZero (2 : F)] [Fintype I] [DecidableEq I]
    (c : I → F) (hs : (∑ k, c k) ≠ 0)
    (h₂ : ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0) :
    ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧ c i + c j ≠ 0 := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ := h₂
  by_contra! hn
  have h := hn i j hij hi hj
  have hz (k : I) (hki : k ≠ i) (hkj : k ≠ j) : c k = 0 := by
    by_contra hk
    have h₁ := hn k i hki hk hi
    have h₂ := hn k j hkj hk hj
    have hzero : 2 * c k = 0 := by linear_combination h₁ + h₂ - h
    exact (mul_ne_zero (NeZero.ne (2 : F)) hk) hzero
  apply hs
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ _ (show j ∈ Finset.univ.erase i by simp [Ne.symm hij])]
  rw [Finset.sum_eq_zero (fun k hk =>
    hz k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1),
    zero_add, add_comm, h]

/-- A vector with entries zero or one and nonzero represented value can
be made into a basis vector by a sequence of the checked binary moves. -/
theorem align_indicator {F I : Type*} [Field F] [NeZero (2 : F)] [Fintype I] [DecidableEq I]
    (w x : I → F) (hw : ∀ i, w i ≠ 0)
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hq : weightedSumSquares F w x ≠ 0) :
    ∃ (v : I → F) (i : I) (e : (weightedSumSquares F v).IsometryEquiv (weightedSumSquares F w)),
      (∀ k, v k ≠ 0) ∧ diagonalClass v = diagonalClass w ∧ e (Pi.single i 1) = x := by
  classical
  let S (y : I → F) := Finset.univ.filter fun k => y k ≠ 0
  generalize hd : (S x).card = n
  induction n using Nat.strong_induction_on generalizing w x with
  | h n ih =>
    have hx₀ : x ≠ 0 := by intro hz; exact hq (by simp [hz])
    have hex : ∃ i, x i ≠ 0 := by
      by_contra! hn
      exact hx₀ (funext hn)
    by_cases h2 : ∃ i j, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0
    · let c (i : I) := w i * x i ^ 2
      have hc₀ (i : I) : c i ≠ 0 ↔ x i ≠ 0 := by simp [c, hw i]
      have hsum : (∑ i, c i) ≠ 0 := by
        simpa only [weightedSumSquares_apply, smul_eq_mul, _root_.sq, c] using hq
      obtain ⟨i, j, hij, hi, hj⟩ := h2
      obtain ⟨i, j, hij, hi, hj, hsumij⟩ := exists_pair_to_merge c hsum
        ⟨i, j, hij, (hc₀ i).mpr hi, (hc₀ j).mpr hj⟩
      have hxi : x i = 1 := (hx i).resolve_left ((hc₀ i).mp hi)
      have hxj : x j = 1 := (hx j).resolve_left ((hc₀ j).mp hj)
      have hwij : w i + w j ≠ 0 := by simpa [c, hxi, hxj] using hsumij
      let w' := movedWeights w i j
      let e := binary_move w i j hij hwij
      let y := e.symm x
      have hyi : y i = 1 := by
        change backward (w i) (w j) i j x i = 1
        simp [backward, hxi, hxj, hwij]
      have hyj : y j = 0 := by
        change backward (w i) (w j) i j x j = 0
        simp [backward, hxi, hxj, Ne.symm hij]
      have hrest (k : I) (hki : k ≠ i) (hkj : k ≠ j) : y k = x k := by
        change backward (w i) (w j) i j x k = _
        simp [backward, hki, hkj]
      have hS : S y = (S x).erase j := by
        ext k
        by_cases hki : k = i
        · subst k
          simp [S, hyi, hxi, hij]
        · by_cases hkj : k = j
          · subst k
            simp [S, hyj]
          · simp [S, hkj, hrest k hki hkj]
      have hjS : j ∈ S x := by simp [S, hxj]
      have hsmall : (S y).card < n := by
        rw [hS, Finset.card_erase_of_mem hjS, hd]
        have hn : 0 < (S x).card := Finset.card_pos.mpr ⟨j, hjS⟩
        omega
      have hw' (k : I) : w' k ≠ 0 := by
        by_cases hki : k = i
        · subst k
          simpa [w', movedWeights] using hwij
        · by_cases hkj : k = j
          · subst k
            simpa [w', movedWeights, hki] using div_ne_zero (mul_ne_zero (hw i) (hw j)) hwij
          · simpa [w', movedWeights, hki, hkj] using hw k
      have hy (k : I) : y k = 0 ∨ y k = 1 := by
        by_cases hki : k = i
        · exact Or.inr (hki ▸ hyi)
        · by_cases hkj : k = j
          · exact Or.inl (hkj ▸ hyj)
          · rw [hrest k hki hkj]
            exact hx k
      have hq' : weightedSumSquares F w' y ≠ 0 := by
        rw [show weightedSumSquares F w' y = weightedSumSquares F w x from (e.symm.map_app x)]
        exact hq
      obtain ⟨v, k, f, hv, hc, hf⟩ := ih _ hsmall w' y hw' hy hq' rfl
      refine ⟨v, k, f.trans e, hv, hc.trans (binary_move_class w i j hij (hw i) (hw j) hwij).symm, ?_⟩
      change e (f (Pi.single k 1)) = x
      rw [hf, show e y = x from e.apply_symm_apply x]
    · obtain ⟨i, hi⟩ := hex
      refine ⟨w, i, QuadraticMap.IsometryEquiv.refl _, hw, rfl, ?_⟩
      change Pi.single i 1 = x
      funext k
      by_cases hk : k = i
      · subst k
        exact (Pi.single_eq_same i 1).trans ((hx i).resolve_left hi).symm
      · rw [Pi.single_eq_of_ne hk]
        by_contra h
        exact h2 ⟨k, i, hk, Ne.symm h, hi⟩

/-- A vector of nonzero norm can be made into a diagonal basis vector
without changing the presented class of the weights. -/
theorem align_represented_vector {F I : Type*} [Field F] [NeZero (2 : F)] [Fintype I] [DecidableEq I]
    (w x : I → F) (hw : ∀ i, w i ≠ 0) (hq : weightedSumSquares F w x ≠ 0) :
    ∃ (v : I → F) (i : I) (e : (weightedSumSquares F v).IsometryEquiv (weightedSumSquares F w)),
      (∀ k, v k ≠ 0) ∧ diagonalClass v = diagonalClass w ∧
      e (Pi.single i 1) = x ∧ v i = weightedSumSquares F w x := by
  classical
  let s (i : I) := if x i = 0 then 1 else x i
  let y (i : I) : F := if x i = 0 then 0 else 1
  have hs (i : I) : s i ≠ 0 := by
    by_cases h : x i = 0 <;> simp [s, h]
  let u (i : I) := w i * s i ^ 2
  have hu (i : I) : u i ≠ 0 := mul_ne_zero (hw i) (pow_ne_zero _ (hs i))
  let g : (weightedSumSquares F u).IsometryEquiv (weightedSumSquares F w) :=
    QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares
      (fun i => Units.mk0 (s i) (hs i)) (fun _ => rfl)
  have hey : g y = x := by
    funext i
    change s i * y i = x i
    by_cases h : x i = 0 <;> simp [s, y, h]
  have hy (i : I) : y i = 0 ∨ y i = 1 := by
    by_cases h : x i = 0 <;> simp [y, h]
  have hq' : weightedSumSquares F u y ≠ 0 := by
    rw [← g.map_app, hey]
    exact hq
  obtain ⟨v, i, f, hv, hc, he⟩ := align_indicator u y hu hy hq'
  have hclass : diagonalClass u = diagonalClass w := by
    unfold diagonalClass
    apply Finset.sum_congr rfl
    intro j _
    exact line_square_scale F (w j) (s j) (hw j) (hs j)
  let e := f.trans g
  have he' : e (Pi.single i 1) = x := by
    change g (f (Pi.single i 1)) = x
    rw [he, hey]
  refine ⟨v, i, e, hv, hc.trans hclass, he', ?_⟩
  have hvi : weightedSumSquares F v (Pi.single i 1) = v i := by
    simp [weightedSumSquares_apply, Pi.single_apply]
  rw [← hvi, ← e.map_app, he']

end PfTenKNWittBasisMove

/-! The signed discriminant detects diagonal classes outside the second ideal power. -/

namespace PfTenKNWittDiscriminant

open PfTenKNWittPresentation PfTenKNWittBasisMove
open TrivSqZeroExt

variable (F : Type*) [Field F]

private def doubles : AddSubgroup (Additive Fˣ) :=
  (2 • AddMonoidHom.id (Additive Fˣ)).range

abbrev SquareClasses := Additive Fˣ ⧸ doubles F

def squareClass (u : Fˣ) : SquareClasses F :=
  QuotientAddGroup.mk' (doubles F) (Additive.ofMul u)

@[simp] theorem squareClass_one : squareClass F 1 = 0 :=
  map_zero (QuotientAddGroup.mk' (doubles F))

theorem squareClass_mul (u v : Fˣ) :
    squareClass F (u * v) = squareClass F u + squareClass F v :=
  map_add (QuotientAddGroup.mk' (doubles F)) (Additive.ofMul u) (Additive.ofMul v)

theorem squareClass_div (u v : Fˣ) :
    squareClass F (u / v) = squareClass F u - squareClass F v := by
  have h : squareClass F (u / v) + squareClass F v = squareClass F u := by
    rw [← squareClass_mul, div_mul_cancel]
  exact eq_sub_of_add_eq h

theorem squareClass_eq_zero_iff (u : Fˣ) :
    squareClass F u = 0 ↔ ∃ s : Fˣ, s ^ 2 = u := by
  change QuotientAddGroup.mk (Additive.ofMul u) = (0 : SquareClasses F) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.toMul, ?_⟩
    change ((2 : ℕ) • s).toMul = u at hs
    rw [two_nsmul] at hs
    rw [pow_two]
    exact hs
  · rintro ⟨s, rfl⟩
    refine ⟨Additive.ofMul s, ?_⟩
    change (2 : ℕ) • Additive.ofMul s = Additive.ofMul (s ^ 2)
    rw [two_nsmul, pow_two]
    rfl

private theorem two_zsmul_squareClasses (x : SquareClasses F) : (2 : ℤ) • x = 0 := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (doubles F) x
  change (2 : ℤ) • squareClass F u.toMul = 0
  rw [two_zsmul, ← squareClass_mul]
  exact (squareClass_eq_zero_iff F _).mpr ⟨u.toMul, pow_two _⟩

private instance : Module ℤᵐᵒᵖ (SquareClasses F) :=
  Module.compHom (SquareClasses F) (RingEquiv.toOpposite ℤ).symm.toRingHom

private instance : IsCentralScalar ℤ (SquareClasses F) := ⟨fun _ _ => rfl⟩

abbrev DiscRing := TrivSqZeroExt ℤ (SquareClasses F)

private instance : CommRing (DiscRing F) := TrivSqZeroExt.commRing

private def pair (r : ℤ) (s : SquareClasses F) : DiscRing F := ⟨r, s⟩

private def hyperbolic : DiscRing F := pair F 2 (squareClass F (-1))

private noncomputable def hyperbolicIdeal : Ideal (DiscRing F) :=
  Ideal.span {hyperbolic F}

abbrev DiscQuotient := DiscRing F ⧸ hyperbolicIdeal F

private noncomputable def discMk : DiscRing F →+* DiscQuotient F :=
  Ideal.Quotient.mk (hyperbolicIdeal F)

private def linePair : Fˣ →* DiscRing F where
  toFun u := pair F 1 (squareClass F u)
  map_one' := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact squareClass_one F
  map_mul' u v := by
    apply TrivSqZeroExt.ext
    · rw [fst_mul]
      rfl
    · rw [snd_mul]
      change squareClass F (u * v) = (1 : ℤ) • squareClass F v + (1 : ℤ) • squareClass F u
      simp [squareClass_mul, add_comm]

/-- The rank and determinant modulo squares in a square-zero ring, quotiented
by the contribution of a hyperbolic plane. -/
noncomputable def invariant : DiagonalWittRing F →+* DiscQuotient F :=
  lift F ((discMk F).toMonoidHom.comp (linePair F)) (by
    intro s
    have h : linePair F (s ^ 2) = 1 := by
      apply TrivSqZeroExt.ext
      · rfl
      · exact (squareClass_eq_zero_iff F (s ^ 2)).mpr ⟨s, rfl⟩
    change discMk F (linePair F (s ^ 2)) = 1
    rw [h, map_one]) (by
    have h : linePair F (-1) + 1 = hyperbolic F := by
      apply TrivSqZeroExt.ext
      · rfl
      · rw [snd_add]
        change squareClass F (-1) + 0 = squareClass F (-1)
        exact add_zero (squareClass F (-1))
    change discMk F (linePair F (-1)) = -1
    apply eq_neg_of_add_eq_zero_left
    rw [← (discMk F).map_one, ← map_add, h]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))) (by
    intro a b h
    let d := Units.mk0 ((a : F) + (b : F)) h
    change discMk F (linePair F a) + discMk F (linePair F b) =
      discMk F (linePair F d) + discMk F (linePair F (a * b / d))
    rw [← (discMk F).map_add, ← (discMk F).map_add]
    apply congrArg (discMk F)
    apply TrivSqZeroExt.ext
    · rfl
    · rw [snd_add, snd_add]
      change squareClass F a + squareClass F b = squareClass F d + squareClass F (a * b / d)
      simp only [← squareClass_mul]
      congr 1
      rw [mul_comm d, div_mul_cancel])

@[simp] private theorem invariant_line (u : Fˣ) :
    invariant F (unitLine F u) = discMk F (pair F 1 (squareClass F u)) := by
  unfold invariant
  rw [lift_unitLine]
  rfl

private def parityBefore : DiscRing F →+* ZMod 2 where
  toFun x := x.fst
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp [fst_add]
  map_mul' x y := by simp [fst_mul]

private noncomputable def parity : DiscQuotient F →+* ZMod 2 :=
  Ideal.Quotient.lift (hyperbolicIdeal F) (parityBefore F) (by
    change hyperbolicIdeal F ≤ RingHom.ker (parityBefore F)
    apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change ((2 : ℤ) : ZMod 2) = 0
    decide)

private theorem dimension_eq : (parity F).comp (invariant F) = dimension F := by
  apply hom_ext F
  intro u
  rw [RingHom.comp_apply, invariant_line, dimension_unitLine]
  rfl

private theorem invariant_mul_eq_zero {x y : DiagonalWittRing F}
    (hx : x ∈ fundamental F) (hy : y ∈ fundamental F) :
    invariant F (x * y) = 0 := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (invariant F x)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (invariant F y)
  have heven (z : DiagonalWittRing F) (hz : z ∈ fundamental F)
      (r : DiscRing F) (hr : discMk F r = invariant F z) : (2 : ℤ) ∣ r.fst := by
    change dimension F z = 0 at hz
    rw [← dimension_eq F, RingHom.comp_apply, ← hr] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd r.fst 2).mp hz
  obtain ⟨p', hpp⟩ := heven x hx p hp
  obtain ⟨q', hqq⟩ := heven y hy q hq
  rw [map_mul, ← hp, ← hq, ← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨pair F (2 * (p' * q')) 0, ?_⟩
  apply TrivSqZeroExt.ext
  · rw [fst_mul, fst_mul]
    change p.fst * q.fst = 2 * (2 * (p' * q'))
    rw [hpp, hqq]
    ring
  · rw [snd_mul, snd_mul]
    change p.fst • q.snd + q.fst • p.snd =
      (2 : ℤ) • (0 : SquareClasses F) + (2 * (p' * q')) • squareClass F (-1)
    have he (z : ℤ) (a : SquareClasses F) : (2 * z) • a = 0 := by
      calc
        (2 * z) • a = (z * 2) • a := congrArg (fun r : ℤ => r • a) (mul_comm 2 z)
        _ = z • ((2 : ℤ) • a) := mul_zsmul a z 2
        _ = 0 := by rw [two_zsmul_squareClasses, smul_zero]
    simp only [hpp, hqq, he, smul_zero]

private theorem invariant_eq_zero_of_mem_sq {x : DiagonalWittRing F}
    (hx : x ∈ fundamental F ^ 2) : invariant F x = 0 := by
  have hle : fundamental F * fundamental F ≤ RingHom.ker (invariant F) :=
    Ideal.mul_le.mpr (fun _ hy _ hz => invariant_mul_eq_zero F hy hz)
  have he : fundamental F ^ (2 : ℕ) = fundamental F * fundamental F := by
    rw [Submodule.pow_succ, Submodule.pow_one]
  rw [he] at hx
  exact hle hx

private def squareClassHom : Fˣ →* Multiplicative (SquareClasses F) where
  toFun u := Multiplicative.ofAdd (squareClass F u)
  map_one' := congrArg Multiplicative.ofAdd (squareClass_one F)
  map_mul' u v := congrArg Multiplicative.ofAdd (squareClass_mul F u v)

private theorem squareClass_pow (u : Fˣ) (n : ℕ) :
    squareClass F (u ^ n) = n • squareClass F u :=
  congrArg Multiplicative.toAdd (map_pow (squareClassHom F) u n)

private theorem invariant_diagonal {I : Type*} [Fintype I] (a : I → Fˣ) :
    invariant F (diagonalClass (fun i => (a i : F))) =
      discMk F (pair F (Fintype.card I) (squareClass F (∏ i, a i))) := by
  classical
  simp only [diagonalClass, map_sum (invariant F), line_coe, invariant_line]
  rw [← map_sum (discMk F)]
  apply congrArg (discMk F)
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_sum]
    change ∑ _ : I, (1 : ℤ) = _
    simp [pair]
  · rw [TrivSqZeroExt.snd_sum]
    change ∑ i, squareClass F (a i) = squareClass F (∏ i, a i)
    exact (congrArg Multiplicative.toAdd (map_prod (squareClassHom F) a Finset.univ)).symm

/-- For an even-dimensional diagonal form in the square of the fundamental
ideal, the product of its diagonal coefficients times the usual sign is a square. -/
theorem signed_discriminant_of_mem_sq {I : Type*} [Fintype I] (a : I → Fˣ) (n : ℕ)
    (hdim : Fintype.card I = 2 * n)
    (h : diagonalClass (fun i => (a i : F)) ∈ fundamental F ^ 2) :
    ∃ s : Fˣ, s ^ 2 = (-1) ^ n * ∏ i, a i := by
  have hz := invariant_eq_zero_of_mem_sq F h
  rw [invariant_diagonal F a] at hz
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hc₁ := congrArg TrivSqZeroExt.fst hc
  have hc₂ := congrArg TrivSqZeroExt.snd hc
  rw [fst_mul] at hc₁
  change (Fintype.card I : ℤ) = 2 * c.fst at hc₁
  have hcn : c.fst = (n : ℤ) := by omega
  rw [snd_mul] at hc₂
  change squareClass F (∏ i, a i) = (2 : ℤ) • c.snd + c.fst • squareClass F (-1) at hc₂
  rw [two_zsmul_squareClasses, hcn, natCast_zsmul] at hc₂
  have hd : squareClass F (∏ i, a i) = n • squareClass F (-1) :=
    hc₂.trans (zero_add (n • squareClass F (-1)))
  apply (squareClass_eq_zero_iff F _).mp
  rw [squareClass_mul, squareClass_pow, hd]
  exact (two_zsmul (n • squareClass F (-1))).symm.trans (two_zsmul_squareClasses F _)

/-- A congruence modulo the square of the fundamental ideal determines the
determinant up to the sign contributed by the difference in dimensions. -/
theorem discriminant_difference {I J : Type*} [Fintype I] [Fintype J]
    (a : I → Fˣ) (b : J → Fˣ) (n : ℕ) (hdim : Fintype.card I = Fintype.card J + 2 * n)
    (h : diagonalClass (fun i => (a i : F)) - diagonalClass (fun j => (b j : F)) ∈
      fundamental F ^ 2) :
    squareClass F (∏ i, a i) - squareClass F (∏ j, b j) = n • squareClass F (-1) := by
  have hz := invariant_eq_zero_of_mem_sq F h
  rw [map_sub, invariant_diagonal F a, invariant_diagonal F b, ← (discMk F).map_sub] at hz
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hc₁ := congrArg TrivSqZeroExt.fst hc
  have hc₂ := congrArg TrivSqZeroExt.snd hc
  rw [fst_sub, fst_mul] at hc₁
  change (Fintype.card I : ℤ) - Fintype.card J = 2 * c.fst at hc₁
  have hcn : c.fst = (n : ℤ) := by omega
  rw [snd_sub, snd_mul] at hc₂
  change squareClass F (∏ i, a i) - squareClass F (∏ j, b j) =
    (2 : ℤ) • c.snd + c.fst • squareClass F (-1) at hc₂
  rw [two_zsmul_squareClasses, hcn, natCast_zsmul] at hc₂
  exact hc₂.trans (zero_add (n • squareClass F (-1)))

theorem ninefold_scale_squareclass (a : Fin 9 → Fˣ) (c : Fˣ) :
    squareClass F (∏ i, c * a i) = squareClass F c + squareClass F (∏ i, a i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    squareClass_mul, squareClass_pow]
  have he (x : SquareClasses F) : (9 : ℕ) • x = x := by
    have htwo : (2 : ℕ) • x = 0 := two_zsmul_squareClasses F x
    calc
      (9 : ℕ) • x = (4 * 2 + 1 : ℕ) • x := rfl
      _ = x := by
        rw [Nat.mul_comm 4 2, add_nsmul, mul_nsmul, htwo, nsmul_zero, one_nsmul, zero_add]
  rw [he]

/-- A scalar relating two nine-dimensional diagonal classes modulo `I²`
has square class given by the quotient of their determinants. -/
theorem ninefold_scale_square {a b : Fin 9 → Fˣ} (c : Fˣ)
    (h : diagonalClass (fun i => (a i : F)) - diagonalClass (fun j => ((c * b j : Fˣ) : F)) ∈
      fundamental F ^ 2) :
    ∃ s : Fˣ, c = ((∏ i, a i) / ∏ i, b i) * s ^ 2 := by
  have hd := discriminant_difference F a (fun j => c * b j) 0 (by simp) h
  rw [zero_nsmul, sub_eq_zero, ninefold_scale_squareclass] at hd
  let r := (∏ i, a i) / ∏ i, b i
  have hr : squareClass F (c / r) = 0 := by
    dsimp only [r]
    rw [squareClass_div, squareClass_div, hd, add_sub_cancel_right, sub_self]
  obtain ⟨s, hs⟩ := (squareClass_eq_zero_iff F _).mp hr
  exact ⟨s, by rw [hs, mul_comm, div_mul_cancel]⟩

/-- Rescaling all diagonal coefficients by scalars with the same square class
gives the same class in the presented ring. -/
theorem diagonal_scale_eq_of_squareClass_eq {I : Type*} [Fintype I] (a : I → Fˣ)
    {c d : Fˣ} (h : squareClass F c = squareClass F d) :
    diagonalClass (fun i => ((c * a i : Fˣ) : F)) =
      diagonalClass (fun i => ((d * a i : Fˣ) : F)) := by
  have hz : squareClass F (c / d) = 0 := by rw [squareClass_div, h, sub_self]
  obtain ⟨s, hs⟩ := (squareClass_eq_zero_iff F _).mp hz
  have hc : c = d * s ^ 2 := by rw [hs, mul_comm, div_mul_cancel]
  unfold diagonalClass
  apply Finset.sum_congr rfl
  intro i _
  rw [hc]
  change line F ((d : F) * (s : F) ^ 2 * (a i : F)) = line F ((d : F) * (a i : F))
  rw [mul_right_comm, line_square_scale F _ _ (mul_ne_zero d.ne_zero (a i).ne_zero) s.ne_zero]

/-- Determinant normalization for the orthogonal complement of a line in a
ten-dimensional form. The scalar gives the same nine-form class as the
product of the line coefficient and the quotient of the constant determinants. -/
theorem normalize_hyperplane_scale (b : Fin 10 → Fˣ) (w a : Fin 9 → Fˣ) (t c : Fˣ)
    (hsplit : diagonalClass (fun i => (b i : F)) = line F (t : F) +
      diagonalClass (fun j => (w j : F)))
    (h : diagonalClass (fun j => (w j : F)) - diagonalClass (fun j => ((c * a j : Fˣ) : F)) ∈
      fundamental F ^ 2) :
    let d := t * ((∏ i, b i) / ∏ j, a j)
    diagonalClass (fun j => ((c * a j : Fˣ) : F)) = diagonalClass (fun j => ((d * a j : Fˣ) : F)) := by
  let z : Unit ⊕ Fin 9 → Fˣ := Sum.elim (fun _ => t) w
  have hz : diagonalClass (fun i => (z i : F)) = line F (t : F) +
      diagonalClass (fun j => (w j : F)) := by
    simp [diagonalClass, Fintype.sum_sum_type, z]
  have h₁ : diagonalClass (fun i => (z i : F)) - diagonalClass (fun i => (b i : F)) ∈
      fundamental F ^ 2 := by
    rw [hz, ← hsplit, sub_self]
    exact Ideal.zero_mem _
  have hd := discriminant_difference F z b 0 (by simp) h₁
  rw [zero_nsmul, sub_eq_zero, Fintype.prod_sum_type] at hd
  have hd' : squareClass F t + squareClass F (∏ j, w j) = squareClass F (∏ i, b i) := by
    simpa [z, squareClass_mul] using hd
  have hw := discriminant_difference F w (fun j => c * a j) 0 (by simp) h
  rw [zero_nsmul, sub_eq_zero, ninefold_scale_squareclass] at hw
  apply diagonal_scale_eq_of_squareClass_eq
  rw [squareClass_mul, squareClass_div, ← hd', hw]
  have ht : squareClass F t + squareClass F t = 0 :=
    (two_zsmul (squareClass F t)).symm.trans (two_zsmul_squareClasses F _)
  symm
  calc
    _ = squareClass F c + (squareClass F t + squareClass F t) := by abel
    _ = _ := by rw [ht]; exact add_zero (squareClass F c)

/-- A nonsquare signed discriminant excludes a ten-dimensional form from
the third power of the fundamental ideal. -/
theorem rank_ten_not_mem_cube {a : Fin 10 → F} (ha : ∀ i, a i ≠ 0)
    (hdisc : ∀ s : F, s ^ 2 ≠ -(∏ i, a i)) :
    diagonalClass a ∉ fundamental F ^ 3 := by
  intro h
  let u (i : Fin 10) := Units.mk0 (a i) (ha i)
  have hm : diagonalClass (fun i => (u i : F)) ∈ fundamental F ^ 2 :=
    Ideal.pow_le_pow_right (by decide : 2 ≤ 3) h
  obtain ⟨s, hs⟩ := signed_discriminant_of_mem_sq F u 5 (by decide) hm
  apply hdisc s
  have hcoe := congrArg (Units.coeHom F) hs
  simp only [map_mul, map_pow, map_prod, Units.coeHom_apply, Units.val_neg, Units.val_one,
    Units.val_mk0, u] at hcoe
  rw [hcoe]
  ring

end PfTenKNWittDiscriminant

/-! The connection between the degree-two division-algebra obstruction and
the explicit quaternion matrix obstruction in the (u=9) reduction. -/

namespace PfTenKNQuaternionObstruction

open CliffordAlgebra QuadraticMap PfTenKNHyperbolicClifford
open scoped Matrix

variable {F A : Type*} [Field F] [Invertible (2 : F)] [Ring A] [Algebra F A]

private def binaryForm (p q : F) : QuadraticForm F (Fin 2 → F) :=
  weightedSumSquares F ![p, q]

private def binaryRep (p q : F) (x y : A)
    (hx : x * x = algebraMap F A p) (hy : y * y = algebraMap F A q)
    (hxy : y * x = -(x * y)) : CliffordAlgebra (binaryForm p q) →ₐ[F] A := by
  let f : (Fin 2 → F) →ₗ[F] A :=
    (LinearMap.toSpanSingleton F A x).comp (LinearMap.proj 0) +
      (LinearMap.toSpanSingleton F A y).comp (LinearMap.proj 1)
  refine CliffordAlgebra.lift _ ⟨f, fun v => ?_⟩
  change (v 0 • x + v 1 • y) * (v 0 • x + v 1 • y) = _
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_smul_comm, hx, hy, hxy, smul_neg]
  simp only [mul_comm (v 1) (v 0), add_assoc, add_neg_cancel_left]
  unfold binaryForm
  simp only [weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, map_add, Algebra.smul_def]
  simp only [← map_mul, mul_comm p, mul_comm q]

private noncomputable def binaryEquiv [Nontrivial A] [FiniteDimensional F A]
    (p q : F) (hp : p ≠ 0) (hq : q ≠ 0)
    (x y : A) (hx : x * x = algebraMap F A p) (hy : y * y = algebraMap F A q)
    (hxy : y * x = -(x * y)) (hrank : Module.finrank F A = 4) :
    CliffordAlgebra (binaryForm p q) ≃ₐ[F] A := by
  have hweights : ∀ i : Fin 2, (![p, q] : Fin 2 → F) i ≠ 0 := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
  have hSimple : IsSimpleRing (CliffordAlgebra (binaryForm p q)) :=
    (diagonal_clifford_central_simple 1 ![p, q] hweights).2
  let f := binaryRep p q x y hx hy hxy
  have hinj : Function.Injective f := f.toRingHom.injective
  have hdim : Module.finrank F (CliffordAlgebra (binaryForm p q)) = 4 := by
    rw [finrank_clifford]
    norm_num [Module.finrank_pi_fintype]
  have : FiniteDimensional F (CliffordAlgebra (binaryForm p q)) :=
    FiniteDimensional.of_finrank_pos (by omega)
  exact AlgEquiv.ofBijective f ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) (hdim.trans hrank.symm)).mp hinj⟩

/-- The binary Clifford algebra is the quaternion algebra with the same
two generator squares. -/
noncomputable def binaryEquivQuaternion (p q : F) (hp : p ≠ 0) (hq : q ≠ 0) :
    CliffordAlgebra (binaryForm p q) ≃ₐ[F] QuaternionAlgebra F p 0 q := by
  let x : QuaternionAlgebra F p 0 q := ⟨0, 1, 0, 0⟩
  let y : QuaternionAlgebra F p 0 q := ⟨0, 0, 1, 0⟩
  refine binaryEquiv p q hp hq x y ?_ ?_ ?_ (QuaternionAlgebra.finrank_eq_four _ _ _)
  · ext <;> simp [x]
  · ext <;> simp [y]
  · ext <;> simp [x, y]

/-- A quaternion algebra with a nonzero square first parameter is split. -/
noncomputable def splitQuaternionSquare (c t : F) (hc : c ≠ 0) (ht : t ≠ 0) :
    QuaternionAlgebra F (c ^ 2) 0 t ≃ₐ[F] Matrix (Fin 2) (Fin 2) F := by
  let x : Matrix (Fin 2) (Fin 2) F := !![c, 0; 0, -c]
  let y : Matrix (Fin 2) (Fin 2) F := !![0, t; 1, 0]
  have hrank : Module.finrank F (Matrix (Fin 2) (Fin 2) F) = 4 := by
    simp [Module.finrank_matrix]
  refine (binaryEquivQuaternion (c ^ 2) t (pow_ne_zero _ hc) ht).symm.trans
    (binaryEquiv (c ^ 2) t (pow_ne_zero _ hc) ht x y ?_ ?_ ?_ hrank)
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x, y, Matrix.mul_apply, Matrix.algebraMap_matrix_apply, Fin.sum_univ_two, pow_two,
        mul_comm c t]

/-- A quaternion algebra with first parameter one and nonzero second parameter is split. -/
noncomputable def splitQuaternionWithParameter (t : F) (ht : t ≠ 0) :
    QuaternionAlgebra F 1 0 t ≃ₐ[F] Matrix (Fin 2) (Fin 2) F :=
  cast (congrArg (fun c : F => QuaternionAlgebra F c 0 t ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)
    (one_pow 2)) (splitQuaternionSquare 1 t one_ne_zero ht)

/-- A quaternion algebra with parameters (1,1) is split. -/
noncomputable def splitQuaternion :
    QuaternionAlgebra F 1 0 1 ≃ₐ[F] Matrix (Fin 2) (Fin 2) F :=
  splitQuaternionWithParameter 1 one_ne_zero

section Division

variable {D : Type*} [DivisionRing D] [Algebra F D] [FiniteDimensional F D]

omit [Invertible (2 : F)] in
/-- The field generated by a noncentral element of a four-dimensional
division algebra is quadratic. In particular, the element satisfies a
monic quadratic equation over the ground field. -/
private theorem quadratic_relation (hD : Module.finrank F D = 4) (x : D)
    (hx : x ∉ Subalgebra.center F D) :
    ∃ a b : F, x * x = algebraMap F D a + b • x := by
  classical
  let B := Algebra.adjoin F ({x} : Set D)
  let xB : B := ⟨x, Algebra.self_mem_adjoin_singleton F x⟩
  have hBtop : B.toSubmodule ≠ ⊤ := by
    intro h
    apply hx
    rw [Subalgebra.mem_center_iff]
    intro y
    have hy : y ∈ B := by
      change y ∈ B.toSubmodule
      simp [h]
    exact congrArg Subtype.val (mul_comm (⟨y, hy⟩ : B) xB)
  have hlt : Module.finrank F B < 4 := hD ▸ Submodule.finrank_lt hBtop
  have hBneq : Module.finrank F B ≠ 1 := by
    intro h
    have he := (Subalgebra.finrank_eq_one_iff.mp h : B = ⊥)
    have hx' : x ∈ (⊥ : Subalgebra F D) := he ▸ xB.property
    change x ∈ Set.range (algebraMap F D) at hx'
    obtain ⟨a, rfl⟩ := hx'
    exact hx (Subalgebra.algebraMap_mem _ a)
  let _ : DivisionRing B := (fieldOfFiniteDimensional F B).toDivisionRing
  let _ : Module B D := Module.compHom D B.val.toRingHom
  have hTower : IsScalarTower F B D := IsScalarTower.of_algebraMap_smul fun a d => by
    change algebraMap F D a * d = a • d
    exact (Algebra.smul_def a d).symm
  have hdvd := @Module.finrank_dvd_finrank_right F B D _ _ _ _ _ _ hTower _ _ _ _
  rw [hD] at hdvd
  have h2 : Module.finrank F B = 2 := by
    have hpos : 0 < Module.finrank F B := Module.finrank_pos
    interval_cases (Module.finrank F B) <;> simp_all
  let v : Fin 2 → B := ![xB, 1]
  have hv : LinearIndependent F v := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero, fun a h => ?_⟩
    have he : algebraMap F D a = x := by
      simpa [v, xB, Algebra.smul_def] using congrArg Subtype.val h
    exact hx (he ▸ Subalgebra.algebraMap_mem _ a)
  have hrange : Set.range v = {xB, 1} := by
    ext z
    simp [v, or_comm]
  have hspan := hv.span_eq_top_of_card_eq_finrank (Fintype.card_fin 2 |>.trans h2.symm)
  rw [hrange] at hspan
  have hmem : xB * xB ∈ Submodule.span F ({xB, 1} : Set B) := by simp [hspan]
  obtain ⟨b, a, h⟩ := Submodule.mem_span_pair.mp hmem
  refine ⟨a, b, ?_⟩
  have h' := congrArg Subtype.val h
  simpa [xB, Algebra.smul_def, add_comm] using h'.symm

theorem quaternion_of_finrank_four [Algebra.IsCentral F D] (hD : Module.finrank F D = 4) :
    ∃ p q : F, p ≠ 0 ∧ q ≠ 0 ∧ Nonempty (D ≃ₐ[F] QuaternionAlgebra F p 0 q) := by
  classical
  have hex : ∃ u z : D, u * z ≠ z * u := by
    by_contra! hc
    have hs : Function.Surjective (algebraMap F D) := fun d =>
      Algebra.IsCentral.out (K := F) (D := D) (Subalgebra.mem_center_iff.mpr (hc · d))
    have hd := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap F D).injective, hs⟩
    omega
  obtain ⟨u, z, huz⟩ := hex
  have hu : u ∉ Subalgebra.center F D := fun h => huz ((Subalgebra.mem_center_iff.mp h z).symm)
  obtain ⟨a, b, hab⟩ := quadratic_relation hD u hu
  let r := b / 2
  let s := algebraMap F D r
  let x := u - s
  let p := a + r * r
  have hb : r + r = b := by
    dsimp [r]
    rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ (Invertible.ne_zero (2 : F))]
  have hs (d : D) : s * d = d * s := Algebra.commutes r d
  have hxp : x * x = algebraMap F D p := by
    have hbs : (s + s) * u = b • u := by
      rw [← map_add (algebraMap F D), hb, Algebra.smul_def]
    calc
      x * x = u * u - (s + s) * u + s * s := by
        dsimp [x]
        rw [sub_mul, mul_sub, mul_sub, ← hs u, add_mul]
        abel
      _ = algebraMap F D p := by rw [hab, hbs, add_sub_cancel_right]; simp [p, s]
  have hxz : x * z ≠ z * x := by
    intro h
    apply huz
    simpa [x, sub_mul, mul_sub, hs z] using h
  have hx0 : x ≠ 0 := fun h => hxz (by simp [h])
  have hp : p ≠ 0 := fun h => mul_ne_zero hx0 hx0 (by simpa [h] using hxp)
  let y := x * z - z * x
  have hy0 : y ≠ 0 := sub_ne_zero.mpr hxz
  have hxy : y * x = -(x * y) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      y * x + x * y = (x * x) * z - z * (x * x) := by dsimp [y]; noncomm_ring
      _ = 0 := by rw [hxp, Algebra.commutes, sub_self]
  have hy : y ∉ Subalgebra.center F D := by
    intro h
    have hz : x * y = -(x * y) := (Subalgebra.mem_center_iff.mp h x).trans hxy
    have hz' : (2 : F) • (x * y) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hz
    exact mul_ne_zero hx0 hy0 ((smul_eq_zero.mp hz').resolve_left (Invertible.ne_zero _))
  obtain ⟨c, d, hcd⟩ := quadratic_relation hD y hy
  have hcomm : (y * y) * x = x * (y * y) := by
    calc
      (y * y) * x = y * (y * x) := mul_assoc _ _ _
      _ = -(y * x) * y := by
        conv_lhs => rw [hxy, mul_neg, ← mul_assoc]
        rw [neg_mul]
      _ = x * (y * y) := by rw [hxy, neg_neg, mul_assoc]
  have hd : d = 0 := by
    rw [hcd, add_mul, mul_add, Algebra.commutes c x, add_right_inj,
      smul_mul_assoc, mul_smul_comm, hxy, smul_neg] at hcomm
    have hz : (2 : F) • (d • (x * y)) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hcomm.symm
    have hzero := (smul_eq_zero.mp hz).resolve_left (Invertible.ne_zero _)
    exact (smul_eq_zero.mp hzero).resolve_right (mul_ne_zero hx0 hy0)
  have hyc : y * y = algebraMap F D c := by simpa [hd] using hcd
  have hc : c ≠ 0 := fun h => mul_ne_zero hy0 hy0 (by simpa [h] using hyc)
  exact ⟨p, c, hp, hc, ⟨(binaryEquiv p c hp hc x y hxp hyc hxy hD).symm.trans
    (binaryEquivQuaternion p c hp hc)⟩⟩

end Division

/-- In dimension 256, a division-algebra presentation with matrix size at
least eight yields a quaternion matrix presentation, including the split case. -/
theorem quaternion_presentation_of_large_matrix {D : Type*} [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] {m : ℕ}
    (e : A ≃ₐ[F] Matrix (Fin m) (Fin m) D)
    (h : m * m * Module.finrank F D = 256) (hm : 8 ≤ m) :
    ∃ p q : F, p ≠ 0 ∧ q ≠ 0 ∧
      Nonempty (A ≃ₐ[F] Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q)) := by
  have hsq : m * m ≤ 256 := Nat.le_of_dvd (by decide) ⟨_, h.symm⟩
  have hle : m ≤ 16 := by nlinarith
  have hdiv : m ∣ 256 := ⟨m * Module.finrank F D, by rw [← mul_assoc, h]⟩
  have hsize : m = 8 ∨ m = 16 := by
    interval_cases m <;> norm_num at hdiv <;> omega
  rcases hsize with rfl | rfl
  · have hdim : Module.finrank F D = 4 := by omega
    obtain ⟨p, q, hp, hq, ⟨f⟩⟩ := quaternion_of_finrank_four hdim
    exact ⟨p, q, hp, hq, ⟨e.trans f.mapMatrix⟩⟩
  · have hdim : Module.finrank F D = 1 := by omega
    let f := AlgEquiv.ofBijective (Algebra.ofId F D)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim)
    let g : Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F 1 0 1) ≃ₐ[F]
        Matrix (Fin 16) (Fin 16) F :=
      splitQuaternion.mapMatrix.trans ((Matrix.compAlgEquiv _ _ _ _).trans
        (Matrix.reindexAlgEquiv F F finProdFinEquiv))
    exact ⟨1, 1, one_ne_zero, one_ne_zero, ⟨e.trans (f.symm.mapMatrix.trans g.symm)⟩⟩

/-- The explicit quaternion obstruction implies that the division algebra in
any Wedderburn presentation of the even Clifford algebra has dimension at least 16. -/
theorem even_nine_division_finrank_ge_sixteen (a : Fin 9 → F) (ha : a 0 ≠ 0)
    (hcl : ∀ p q : F, p ≠ 0 → q ≠ 0 →
      IsEmpty (even (weightedSumSquares F a) ≃ₐ[F]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q)))
    {D : Type*} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    {m : ℕ} (e : even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin m) (Fin m) D) :
    16 ≤ Module.finrank F D := by
  have he := e.toLinearEquiv.finrank_eq
  rw [even_nine_finrank a ha, Module.finrank_matrix, Fintype.card_fin] at he
  have hlt : m < 8 := by
    by_contra! hm
    obtain ⟨p, q, hp, hq, ⟨f⟩⟩ := quaternion_presentation_of_large_matrix e he.symm hm
    exact (hcl p q hp hq).false f
  have hdiv : m ∣ 256 := ⟨m * Module.finrank F D, by rw [← mul_assoc, ← he]⟩
  interval_cases m <;> norm_num at hdiv <;> norm_num at he <;> omega

section MatrixSize

variable {D I J : Type*} [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]

private def columnMatrix (k : I) : (I → D) →ₗ[F] Matrix I I D where
  toFun v := Matrix.of (fun i j => if j = k then v i else 0)
  map_add' x y := by ext i j; by_cases h : j = k <;> simp [h]
  map_smul' r x := by ext i j; by_cases h : j = k <;> simp [h]

omit [Invertible (2 : F)] [FiniteDimensional F D] in
/-- A faithful matrix representation contains a copy of the natural
column module over the source division algebra. -/
private theorem exists_column_intertwiner
    (f : Matrix I I D →ₐ[F] Matrix J J A) (hf : Function.Injective f) :
    ∃ g : (I → D) →ₗ[F] (J → A), Function.Injective g ∧
      ∀ M v, g (M *ᵥ v) = f M *ᵥ g v := by
  classical
  let k : I := Classical.choice inferInstance
  let P := Matrix.single k k (1 : D)
  have hp : f P ≠ 0 := by
    intro h
    have h' : P = 0 := hf (h.trans f.map_zero.symm)
    have := congrArg (fun M : Matrix I I D => M k k) h'
    simp [P] at this
  obtain ⟨j, hj⟩ : ∃ j : J, f P *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra! h
    apply hp
    ext i j
    have he := congrFun (h j) i
    simpa [Matrix.col] using he
  let w : J → A := Pi.single j 1
  let col := columnMatrix (F := F) (D := D) k
  let g := ((Matrix.mulVecBilin F F).flip w).comp (f.toLinearMap.comp col)
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change f (col v) *ᵥ w = 0 at hv
    funext i
    by_contra hi
    change v i ≠ 0 at hi
    let M := Matrix.single k i (v i)⁻¹
    have hm : M * col v = P := by
      ext a b
      by_cases ha : a = k
      · subst a
        rw [Matrix.single_mul_apply_same]
        by_cases hb : b = k
        · simp [col, columnMatrix, P, hb, Matrix.single, hi]
        · simp [col, columnMatrix, P, hb, Matrix.single, Ne.symm hb]
      · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha]
        simp [P, Matrix.single, Ne.symm ha]
    have hz := congrArg (fun v => f M *ᵥ v) hv
    rw [Matrix.mulVec_mulVec, ← map_mul, hm, Matrix.mulVec_zero] at hz
    exact hj hz
  refine ⟨g, hg, fun M v => ?_⟩
  change f (col (M *ᵥ v)) *ᵥ w = f M *ᵥ (f (col v) *ᵥ w)
  rw [Matrix.mulVec_mulVec, ← map_mul]
  congr 2
  ext i j
  by_cases hj : j = k
  · simp [col, columnMatrix, hj, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [col, columnMatrix, hj, Matrix.mul_apply]

omit [Invertible (2 : F)] in
/-- The natural column module of a faithful representation gives a
lower bound on the target column dimension. -/
theorem columns_finrank_le_of_matrix_embedding [FiniteDimensional F A]
    (f : Matrix I I D →ₐ[F] Matrix J J A) (hf : Function.Injective f) :
    Fintype.card I * Module.finrank F D ≤ Fintype.card J * Module.finrank F A := by
  obtain ⟨g, hg, _⟩ := exists_column_intertwiner f hf
  have h := LinearMap.finrank_le_finrank_of_injective hg
  simpa [Module.finrank_pi_fintype] using h

omit [Invertible (2 : F)] in
/-- For a faithful matrix representation of equal column dimensions, a square
root of a ground-field scalar in the target coefficient ring gives a square
root of the same scalar in the source division algebra. -/
theorem square_root_of_matrix_embedding_equal_dim [FiniteDimensional F A]
    (f : Matrix I I D →ₐ[F] Matrix J J A) (hf : Function.Injective f)
    (hd : Fintype.card I * Module.finrank F D = Fintype.card J * Module.finrank F A)
    (δ : F) (r : A) (hr : r * r = algebraMap F A δ) :
    ∃ s : D, s * s = algebraMap F D δ := by
  classical
  obtain ⟨g, hg, hcomm⟩ := exists_column_intertwiner f hf
  have hdim : Module.finrank F (I → D) = Module.finrank F (J → A) := by
    simpa [Module.finrank_pi_fintype] using hd
  let e := LinearEquiv.ofBijective g
    ⟨hg, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g) hdim).mp hg⟩
  let T (v : I → D) : I → D := e.symm (fun j => e v j * r)
  have hT (v : I → D) (j : J) : e (T v) j = e v j * r :=
    congrFun (e.apply_symm_apply _) j
  have hTcomm (M : Matrix I I D) (v : I → D) : T (M *ᵥ v) = M *ᵥ T v := by
    apply e.injective
    change e (T (M *ᵥ v)) = g (M *ᵥ T v)
    rw [hcomm]
    funext j
    rw [hT]
    change g (M *ᵥ v) j * r = (f M *ᵥ e (T v)) j
    rw [hcomm]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, hT, mul_assoc]
    rfl
  have hT2 (v : I → D) : T (T v) = δ • v := by
    apply e.injective
    funext j
    rw [hT, hT, mul_assoc, hr, map_smul, Pi.smul_apply, Algebra.smul_def, Algebra.commutes]
  let k : I := Classical.choice inferInstance
  let u : I → D := Pi.single k 1
  let s := T u k
  have hTs (v : I → D) (i : I) : T v i = v i * s := by
    have hu : columnMatrix (F := F) k v *ᵥ u = v := by
      funext j
      simp [u, Matrix.col, columnMatrix]
    rw [← hu, hTcomm]
    conv_rhs => rw [hu]
    change (∑ j, (columnMatrix (F := F) k v) i j * T u j) = v i * s
    rw [Finset.sum_eq_single k]
    · simp [columnMatrix, s]
    · intro j _ hj
      simp [columnMatrix, hj]
    · simp
  refine ⟨s, ?_⟩
  have h := congrFun (hT2 u) k
  rw [hTs] at h
  simpa [s, u, Algebra.smul_def] using h

end MatrixSize

/-- The quaternion exclusion appearing in the Kaplansky reduction is
equivalent to a Clifford index of at least four, measured by the dimension
of the division algebra in the Wedderburn presentation. -/
theorem even_nine_quaternion_obstruction_iff (a : Fin 9 → F) (ha : a 0 ≠ 0)
    {D : Type*} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    {m : ℕ} [NeZero m]
    (e : even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin m) (Fin m) D) :
    (∀ p q : F, p ≠ 0 → q ≠ 0 →
      IsEmpty (even (weightedSumSquares F a) ≃ₐ[F]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q))) ↔
      16 ≤ Module.finrank F D := by
  refine ⟨fun h => even_nine_division_finrank_ge_sixteen a ha h e, ?_⟩
  intro hdim p q _ _
  constructor
  intro g
  let f := e.symm.trans g
  let _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  have hb : m * Module.finrank F D ≤ 32 := by
    simpa [QuaternionAlgebra.finrank_eq_four] using
      columns_finrank_le_of_matrix_embedding f.toAlgHom f.injective
  have he := e.toLinearEquiv.finrank_eq
  rw [even_nine_finrank a ha, Module.finrank_matrix, Fintype.card_fin] at he
  have hm : 8 ≤ m := by
    have h := Nat.mul_le_mul_left m hb
    rw [← mul_assoc, ← he] at h
    omega
  have h := (Nat.mul_le_mul_right (Module.finrank F D) hm).trans hb
  omega

end PfTenKNQuaternionObstruction

/-! The common-slot identity for two quaternion algebras. -/

namespace PfTenKNQuaternionCommonSlot

open Algebra.TensorProduct
open scoped TensorProduct

variable {F : Type*} [Field F]

abbrev Q (F : Type*) [Field F] (s a : F) := QuaternionAlgebra F s 0 a

private abbrev T (s t a : F) := Q F s a ⊗[F] Q F t a

private def pureBasis {A : Type*} [Ring A] [Algebra F A] (s a : F) (i j : A)
    (hi : i * i = algebraMap F A s) (hj : j * j = algebraMap F A a)
    (hanti : j * i = -(i * j)) : QuaternionAlgebra.Basis (R := F) A s 0 a where
  i := i
  j := j
  k := i * j
  i_mul_i := by simpa [Algebra.algebraMap_eq_smul_one] using hi
  j_mul_j := by simpa [Algebra.algebraMap_eq_smul_one] using hj
  i_mul_j := rfl
  j_mul_i := by simpa using hanti

private abbrev bi (s a : F) : Q F s a := (QuaternionAlgebra.Basis.self F).i
private abbrev bj (s a : F) : Q F s a := (QuaternionAlgebra.Basis.self F).j

private theorem bi_sq (s a : F) : bi s a * bi s a = algebraMap F (Q F s a) s := by
  rw [QuaternionAlgebra.Basis.i_mul_i, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]

private theorem bj_sq (s a : F) : bj s a * bj s a = algebraMap F (Q F s a) a := by
  rw [QuaternionAlgebra.Basis.j_mul_j, ← Algebra.algebraMap_eq_smul_one]

private theorem bj_mul_bi (s a : F) : bj s a * bi s a = -(bi s a * bj s a) := by
  rw [QuaternionAlgebra.Basis.j_mul_i, zero_smul, zero_sub, QuaternionAlgebra.Basis.i_mul_j]

private def U (s t a : F) : T s t a := bi s a ⊗ₜ[F] bi t a
private def V (s t a : F) : T s t a := bj s a ⊗ₜ[F] 1
private def Z (s t a : F) : T s t a := a⁻¹ • (bj s a ⊗ₜ[F] bj t a)
private def W (s t a : F) : T s t a := 1 ⊗ₜ[F] bi t a

private def firstBasis (s t a : F) : QuaternionAlgebra.Basis (R := F) (T s t a) (s * t) 0 a :=
  pureBasis _ _ (U s t a) (V s t a) (by
    rw [U, tmul_mul_tmul, bi_sq, bi_sq, map_mul]
    rw [Algebra.TensorProduct.algebraMap_apply (R := F) (S := F),
      Algebra.TensorProduct.algebraMap_apply', tmul_mul_tmul, mul_one, one_mul]) (by
    rw [V, tmul_mul_tmul, bj_sq, one_mul]
    rfl) (by
    simp only [V, U, tmul_mul_tmul, one_mul, mul_one, bj_mul_bi, TensorProduct.neg_tmul])

private def secondBasis (s t a : F) (ha : a ≠ 0) :
    QuaternionAlgebra.Basis (R := F) (T s t a) 1 0 t :=
  pureBasis _ _ (Z s t a) (W s t a) (by
    rw [Z, smul_mul_smul_comm, tmul_mul_tmul, bj_sq, bj_sq, map_one]
    simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul]
    have he : (a⁻¹ * a⁻¹) * (a * a) = 1 := by
      rw [mul_mul_mul_comm, inv_mul_cancel₀ ha, one_mul]
    rw [he, one_smul]
    rfl) (by
    rw [W, tmul_mul_tmul, bi_sq, one_mul, Algebra.TensorProduct.algebraMap_apply']) (by
    simp only [W, Z, mul_smul_comm, smul_mul_assoc, tmul_mul_tmul, one_mul, mul_one,
      bj_mul_bi, TensorProduct.tmul_neg, smul_neg, neg_neg])

private theorem commute_UZ (s t a : F) : Commute (U s t a) (Z s t a) := by
  change U s t a * Z s t a = Z s t a * U s t a
  simp only [U, Z, mul_smul_comm, smul_mul_assoc, tmul_mul_tmul, bj_mul_bi,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

private theorem commute_UW (s t a : F) : Commute (U s t a) (W s t a) := by
  change U s t a * W s t a = W s t a * U s t a
  simp only [U, W, tmul_mul_tmul, mul_one, one_mul]

private theorem commute_VZ (s t a : F) : Commute (V s t a) (Z s t a) := by
  change V s t a * Z s t a = Z s t a * V s t a
  simp only [V, Z, mul_smul_comm, smul_mul_assoc, tmul_mul_tmul, mul_one, one_mul]

private theorem commute_VW (s t a : F) : Commute (V s t a) (W s t a) := by
  change V s t a * W s t a = W s t a * V s t a
  simp only [V, W, tmul_mul_tmul, mul_one, one_mul]

private theorem commute_lift_right {A : Type*} [Ring A] [Algebra F A] {s a : F}
    (B : QuaternionAlgebra.Basis (R := F) A s 0 a) (x : A)
    (hi : Commute x B.i) (hj : Commute x B.j) (y : Q F s a) : Commute x (B.liftHom y) := by
  change Commute x (algebraMap F A y.re + y.imI • B.i + y.imJ • B.j + y.imK • B.k)
  have hk : Commute x B.k := B.i_mul_j ▸ hi.mul_right hj
  have hscalar : Commute x (algebraMap F A y.re) := (Algebra.commutes y.re x).symm
  exact ((hscalar.add_right (hi.smul_right _)).add_right
    (hj.smul_right _)).add_right (hk.smul_right _)

private theorem commute_bases (s t a : F) (ha : a ≠ 0) (x : Q F (s * t) a) (y : Q F 1 t) :
    Commute ((firstBasis s t a).liftHom x) ((secondBasis s t a ha).liftHom y) :=
  (commute_lift_right (firstBasis s t a) _
    (commute_lift_right (secondBasis s t a ha) _ (commute_UZ s t a) (commute_UW s t a) y).symm
    (commute_lift_right (secondBasis s t a ha) _ (commute_VZ s t a) (commute_VW s t a) y).symm x).symm

private def commonSlotHom (s t a : F) (ha : a ≠ 0) :
    (Q F (s * t) a ⊗[F] Q F 1 t) →ₐ[F] T s t a :=
  Algebra.TensorProduct.lift (firstBasis s t a).liftHom (secondBasis s t a ha).liftHom
    (commute_bases s t a ha)

private theorem liftHom_i {A : Type*} [Ring A] [Algebra F A] {s a : F}
    (B : QuaternionAlgebra.Basis (R := F) A s 0 a) : B.liftHom (bi s a) = B.i := by
  simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift]

private theorem liftHom_j {A : Type*} [Ring A] [Algebra F A] {s a : F}
    (B : QuaternionAlgebra.Basis (R := F) A s 0 a) : B.liftHom (bj s a) = B.j := by
  simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift]

private theorem map_mem_of_generators {A : Type*} [Ring A] [Algebra F A] {s a : F}
    (S : Subalgebra F A) (f : Q F s a →ₐ[F] A)
    (hi : f (bi s a) ∈ S) (hj : f (bj s a) ∈ S) (x : Q F s a) : f x ∈ S := by
  let B := (QuaternionAlgebra.Basis.self F).compHom f
  have hB : B.liftHom = f := by
    apply QuaternionAlgebra.hom_ext
    · exact liftHom_i B
    · exact liftHom_j B
  have hk : B.k ∈ S := B.i_mul_j ▸ S.mul_mem hi hj
  rw [← hB]
  change algebraMap F A x.re + x.imI • B.i + x.imJ • B.j + x.imK • B.k ∈ S
  exact S.add_mem (S.add_mem (S.add_mem (S.algebraMap_mem _)
    (S.smul_mem hi _)) (S.smul_mem hj _)) (S.smul_mem hk _)

private theorem commonSlotHom_surjective (s t a : F) (ht : t ≠ 0) (ha : a ≠ 0) :
    Function.Surjective (commonSlotHom s t a ha) := by
  let f := commonSlotHom s t a ha
  let S := f.range
  have hU : U s t a ∈ S := by
    refine ⟨bi (s * t) a ⊗ₜ[F] 1, ?_⟩
    change commonSlotHom s t a ha _ = _
    rw [commonSlotHom, lift_tmul, map_one, mul_one, liftHom_i]
    rfl
  have hV : V s t a ∈ S := by
    refine ⟨bj (s * t) a ⊗ₜ[F] 1, ?_⟩
    change commonSlotHom s t a ha _ = _
    rw [commonSlotHom, lift_tmul, map_one, mul_one, liftHom_j]
    rfl
  have hZ : Z s t a ∈ S := by
    refine ⟨1 ⊗ₜ[F] bi 1 t, ?_⟩
    change commonSlotHom s t a ha _ = _
    rw [commonSlotHom, lift_tmul, map_one, one_mul, liftHom_i]
    rfl
  have hW : W s t a ∈ S := by
    refine ⟨1 ⊗ₜ[F] bj 1 t, ?_⟩
    change commonSlotHom s t a ha _ = _
    rw [commonSlotHom, lift_tmul, map_one, one_mul, liftHom_j]
    rfl
  have hl : bi s a ⊗ₜ[F] (1 : Q F t a) ∈ S := by
    have he := S.smul_mem (S.mul_mem hU hW) t⁻¹
    rwa [U, W, tmul_mul_tmul, mul_one, bi_sq, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul] at he
  have hr : (1 : Q F s a) ⊗ₜ[F] bj t a ∈ S := by
    have he := S.mul_mem hV hZ
    rwa [V, Z, mul_smul_comm, tmul_mul_tmul, bj_sq, one_mul, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul', smul_smul, inv_mul_cancel₀ ha, one_smul] at he
  have hl' (x : Q F s a) : x ⊗ₜ[F] (1 : Q F t a) ∈ S :=
    map_mem_of_generators S (includeLeft : Q F s a →ₐ[F] T s t a) hl hV x
  have hr' (y : Q F t a) : (1 : Q F s a) ⊗ₜ[F] y ∈ S :=
    map_mem_of_generators S includeRight hW hr y
  intro x
  show x ∈ S
  induction x using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul u w => simpa only [tmul_mul_tmul, mul_one, one_mul] using S.mul_mem (hl' u) (hr' w)
  | add u w hu hw => exact S.add_mem hu hw

/-- Quaternion algebras with a common second parameter combine into a
quaternion with first parameter `s*t` and one split quaternion factor. -/
noncomputable def commonSlotEquiv (s t a : F) (ht : t ≠ 0) (ha : a ≠ 0) :
    (Q F s a ⊗[F] Q F t a) ≃ₐ[F] (Q F (s * t) a ⊗[F] Q F 1 t) := by
  let f := commonSlotHom s t a ha
  have hs := commonSlotHom_surjective s t a ht ha
  have hrank : Module.finrank F (Q F (s * t) a ⊗[F] Q F 1 t) =
      Module.finrank F (T s t a) := by
    simp [T, Module.finrank_tensorProduct, QuaternionAlgebra.finrank_eq_four]
  exact (AlgEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) hrank).mpr hs, hs⟩).symm

/-- The common-slot identity as a matrix algebra over the remaining quaternion algebra. -/
noncomputable def commonSlotMatrixEquiv [Invertible (2 : F)] (s t a : F) (ht : t ≠ 0) (ha : a ≠ 0) :
    (Q F s a ⊗[F] Q F t a) ≃ₐ[F] Matrix (Fin 2) (Fin 2) (Q F (s * t) a) :=
  (commonSlotEquiv s t a ht ha).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : Q F (s * t) a ≃ₐ[F] Q F (s * t) a)
      (PfTenKNQuaternionObstruction.splitQuaternionWithParameter t ht)).trans
        (matrixEquivTensor (Fin 2) F (Q F (s * t) a)).symm)

/-- Changing the second generator of `(s,-s*a)` to `ij/s` puts it in common-slot form `(s,a)`. -/
noncomputable def normalizeBinaryQuaternion (s a : F) (hs : s ≠ 0) :
    Q F s (-s * a) ≃ₐ[F] Q F s a := by
  let b : QuaternionAlgebra.Basis (R := F) (Q F s (-s * a)) s 0 (-s * a) :=
    QuaternionAlgebra.Basis.self F
  let j' := s⁻¹ • b.k
  have hj_sq : j' * j' = algebraMap F _ a := by
    change (s⁻¹ • b.k) * (s⁻¹ • b.k) = _
    rw [smul_mul_smul_comm, QuaternionAlgebra.Basis.k_mul_k, ← neg_smul, smul_smul]
    have he : (s⁻¹ * s⁻¹) * -(s * (-s * a)) = a := by field_simp
    exact (congrArg (fun c : F => c • (1 : Q F s (-s * a))) he).trans
      (Algebra.algebraMap_eq_smul_one a).symm
  have hj_anti : j' * b.i = -(b.i * j') := by
    change (s⁻¹ • b.k) * b.i = -(b.i * (s⁻¹ • b.k))
    simp only [smul_mul_assoc, mul_smul_comm, QuaternionAlgebra.Basis.k_mul_i,
      QuaternionAlgebra.Basis.i_mul_k, zero_smul, add_zero, neg_smul, smul_neg]
  let B := pureBasis s a b.i j' (bi_sq s (-s * a)) hj_sq hj_anti
  let f := B.liftHom
  have hi : b.i ∈ f.range := ⟨bi s a, liftHom_i B⟩
  have hj' : j' ∈ f.range := ⟨bj s a, liftHom_j B⟩
  have hj : b.j ∈ f.range := by
    have he := f.range.mul_mem hi hj'
    change b.i * (s⁻¹ • b.k) ∈ f.range at he
    rw [mul_smul_comm, QuaternionAlgebra.Basis.i_mul_k, zero_smul, add_zero,
      smul_smul, inv_mul_cancel₀ hs, one_smul] at he
    exact he
  have hsurj : Function.Surjective f := by
    intro x
    exact map_mem_of_generators f.range (AlgHom.id F (Q F s (-s * a))) hi hj x
  have hd : Module.finrank F (Q F s a) = Module.finrank F (Q F s (-s * a)) := by
    simp only [Q, QuaternionAlgebra.finrank_eq_four]
  exact (AlgEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) hd).mpr hsurj, hsurj⟩).symm

/-- A diagonal block with weights `s` and `-s*a` has quaternion Clifford algebra `(s,a)`. -/
noncomputable def binaryCliffordCommonSlot [Invertible (2 : F)] (s a : F)
    (hs : s ≠ 0) (ha : a ≠ 0) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares F ![s, -s * a]) ≃ₐ[F] Q F s a :=
  (PfTenKNQuaternionObstruction.binaryEquivQuaternion s (-s * a) hs
    (mul_ne_zero (neg_ne_zero.mpr hs) ha)).trans (normalizeBinaryQuaternion s a hs)

end PfTenKNQuaternionCommonSlot

/-! The fundamental-ideal filtration and its generators by Pfister classes. -/

namespace PfTenKNWittPfisterGeneration

open PfTenKNWittPresentation PfTenKNWittBasisMove
open scoped Pointwise MonoidAlgebra

variable (F : Type*) [Field F]

noncomputable def factor (u : Fˣ) : DiagonalWittRing F := 1 - unitLine F u

private theorem factor_mem (u : Fˣ) : factor F u ∈ fundamental F := by
  change dimension F (1 - unitLine F u) = 0
  rw [map_sub, map_one, dimension_unitLine, sub_self]

/-- The fundamental ideal is generated by binary Pfister classes. -/
theorem fundamental_eq_span : fundamental F = Ideal.span (Set.range (factor F)) := by
  let : CommRing (DiagonalWittRing F) := inferInstance
  let J : Ideal (DiagonalWittRing F) := Ideal.span (Set.range (factor F))
  have hJ : J ≤ fundamental F := Ideal.span_le.mpr (by rintro _ ⟨u, rfl⟩; exact factor_mem F u)
  let Q := DiagonalWittRing F ⧸ J
  let : CommRing Q := inferInstanceAs (CommRing (DiagonalWittRing F ⧸ J))
  let q : DiagonalWittRing F →+* Q := Ideal.Quotient.mk J
  have hq (u : Fˣ) : q (unitLine F u) = 1 := by
    have he : q (factor F u) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨u, rfl⟩)
    exact (sub_eq_zero.mp (by simpa only [factor, map_sub, map_one] using he)).symm
  have h2 : (2 : Q) = 0 := by
    have he := hq (-1)
    rw [unitLine_neg_one, map_neg, map_one] at he
    linear_combination -he
  have htop : J ≠ ⊤ := by
    intro h
    have hone : (1 : DiagonalWittRing F) ∈ J := h ▸ Submodule.mem_top
    have hd : dimension F (1 : DiagonalWittRing F) = 0 := hJ hone
    rw [map_one] at hd
    exact one_ne_zero hd
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr htop
  let : CharP Q 2 := (CharP.charP_iff_prime_eq_zero (R := Q) Nat.prime_two).mpr h2
  let f : ZMod 2 →+* Q := ZMod.castHom (dvd_refl 2) Q
  have heq : q = f.comp (dimension F) := by
    apply hom_ext F
    intro u
    rw [hq, RingHom.comp_apply, dimension_unitLine, map_one]
  refine le_antisymm (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_) hJ
  change dimension F x = 0 at hx
  change q x = 0
  rw [heq, RingHom.comp_apply, hx, map_zero]

/-- A Pfister class as the product of its binary factors. -/
noncomputable def pfisterClass {n : ℕ} (u : Fin n → Fˣ) : DiagonalWittRing F :=
  ∏ i, factor F (u i)

theorem fundamental_pow_eq_span (n : ℕ) : fundamental F ^ n =
    Ideal.span (Set.range (pfisterClass F (n := n))) := by
  classical
  let : CommRing (DiagonalWittRing F) := inferInstance
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    symm
    apply Ideal.eq_top_of_isUnit_mem _ (x := 1) _ isUnit_one
    exact Ideal.subset_span ⟨Fin.elim0, by simp [pfisterClass]⟩
  | succ n ih =>
    rw [Submodule.pow_succ, ih, fundamental_eq_span F, Ideal.span_mul_span']
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
      refine ⟨Fin.cons v a, ?_⟩
      simp only [pfisterClass, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact mul_comm _ _
    · rintro ⟨a, rfl⟩
      refine ⟨pfisterClass F (fun j => a j.succ), ⟨_, rfl⟩, factor F (a 0), ⟨_, rfl⟩, ?_⟩
      change pfisterClass F (fun j => a j.succ) * factor F (a 0) = pfisterClass F a
      rw [mul_comm]
      exact (Fin.prod_univ_succ (fun i => factor F (a i))).symm

theorem span_unitLine : Submodule.span ℤ (Set.range (unitLine F)) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction r using MonoidAlgebra.induction_on with
  | of u => exact Submodule.subset_span ⟨u, rfl⟩
  | add r s hr hs => exact Submodule.add_mem _ hr hs
  | smul z r hr =>
    have hs : Ideal.Quotient.mk (relationIdeal F) (z • r) =
        z • Ideal.Quotient.mk (relationIdeal F) r := map_zsmul _ _ _
    rw [hs]
    exact Submodule.smul_mem _ _ hr

/-- The scalar multiples by line classes suffice for additive generation. -/
noncomputable def scaledPfisterClass {n : ℕ} (p : Fˣ × (Fin n → Fˣ)) :
    DiagonalWittRing F :=
  unitLine F p.1 * pfisterClass F p.2

private noncomputable def scaledSpan (n : ℕ) : Submodule ℤ (DiagonalWittRing F) :=
  Submodule.span ℤ (Set.range (scaledPfisterClass F (n := n)))

private theorem mul_mem_scaledSpan (n : ℕ) (a x : DiagonalWittRing F)
    (hx : x ∈ scaledSpan F n) : a * x ∈ scaledSpan F n := by
  let : CommRing (DiagonalWittRing F) := inferInstance
  refine Submodule.span_induction (p := fun x _ => a * x ∈ scaledSpan F n) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    have ha : a ∈ Submodule.span ℤ (Set.range (unitLine F)) := by rw [span_unitLine]; trivial
    refine Submodule.span_induction (p := fun y _ =>
      y * scaledPfisterClass F (u, v) ∈ scaledSpan F n) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨c, rfl⟩
      have h : scaledPfisterClass F (c * u, v) ∈ scaledSpan F n :=
        Submodule.subset_span ⟨(c * u, v), rfl⟩
      simpa only [scaledPfisterClass, map_mul, mul_assoc] using h
    · rw [zero_mul]
      exact Submodule.zero_mem _
    · intro y z _ _ hy hz
      rw [add_mul]
      exact Submodule.add_mem _ hy hz
    · intro c y _ hy
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ hy
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  · intro c y _ hy
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hy

private noncomputable def scaledIdeal (n : ℕ) : Ideal (DiagonalWittRing F) where
  carrier := scaledSpan F n
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := mul_mem_scaledSpan F n

/-- The powers of the fundamental ideal are the integer spans of scaled
Pfister classes. -/
theorem mem_fundamental_pow_iff_scaled_span (n : ℕ) (x : DiagonalWittRing F) :
    x ∈ fundamental F ^ n ↔
      x ∈ Submodule.span ℤ (Set.range (scaledPfisterClass F (n := n))) := by
  let : CommRing (DiagonalWittRing F) := inferInstance
  rw [fundamental_pow_eq_span]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hle : Ideal.span (Set.range (pfisterClass F (n := n))) ≤ scaledIdeal F n := by
      apply Ideal.span_le.mpr
      rintro _ ⟨v, rfl⟩
      change pfisterClass F v ∈ scaledSpan F n
      have hh : scaledPfisterClass F (1, v) ∈ scaledSpan F n :=
        Submodule.subset_span ⟨(1, v), rfl⟩
      simpa only [scaledPfisterClass, map_one, one_mul] using hh
    exact hle hx
  · refine Submodule.span_induction (p := fun y _ => y ∈ Ideal.span (Set.range
      (pfisterClass F (n := n)))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨u, v⟩, rfl⟩
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
    · exact Ideal.zero_mem _
    · intro y z _ _ hy hz
      exact Ideal.add_mem _ hy hz
    · intro c y _ hy
      exact zsmul_mem hy c

/-- The diagonal coefficients of a scaled Pfister form. -/
noncomputable def scaledPfisterWeights {n : ℕ} (p : Fˣ × (Fin n → Fˣ))
    (s : Fin n → Bool) : F :=
  (↑(p.1 * ∏ i, if s i then -p.2 i else 1) : F)

theorem diagonalClass_scaledPfisterWeights {n : ℕ} (p : Fˣ × (Fin n → Fˣ)) :
    diagonalClass (scaledPfisterWeights F p) = scaledPfisterClass F p := by
  classical
  let : CommRing (DiagonalWittRing F) := inferInstance
  have hfactor (i : Fin n) : factor F (p.2 i) =
      ∑ b : Bool, unitLine F (if b then -p.2 i else 1) := by
    rw [Fintype.sum_bool]
    change 1 - unitLine F (p.2 i) = unitLine F (-p.2 i) + unitLine F 1
    rw [← neg_one_mul, map_mul, unitLine_neg_one, map_one]
    ring
  simp only [diagonalClass, scaledPfisterWeights, scaledPfisterClass, pfisterClass, line_coe,
    map_mul, map_prod, hfactor]
  rw [Fintype.prod_sum, Finset.mul_sum]

/-- An additive invariant defined on a subgroup containing the `n`th ideal
power vanishes on that power if it vanishes on scaled `n`-fold Pfister forms. -/
theorem additive_invariant_eq_zero {A : Type*} [AddCommGroup A] (n : ℕ)
    (D : AddSubgroup (DiagonalWittRing F))
    (hD : ∀ {x}, x ∈ fundamental F ^ n → x ∈ D) (f : D →+ A)
    (hgen : ∀ p : Fˣ × (Fin n → Fˣ),
      f ⟨scaledPfisterClass F p, hD ((mem_fundamental_pow_iff_scaled_span F n _).mpr
        (Submodule.subset_span ⟨p, rfl⟩))⟩ = 0)
    {x : DiagonalWittRing F} (hx : x ∈ fundamental F ^ n) : f ⟨x, hD hx⟩ = 0 := by
  let S := Set.range (scaledPfisterClass F (n := n))
  have hm {y : DiagonalWittRing F} (hy : y ∈ Submodule.span ℤ S) : y ∈ D :=
    hD ((mem_fundamental_pow_iff_scaled_span F n y).mpr hy)
  change f ⟨x, hm ((mem_fundamental_pow_iff_scaled_span F n x).mp hx)⟩ = 0
  refine Submodule.span_induction (p := fun y hy => f ⟨y, hm hy⟩ = 0) ?_ ?_ ?_ ?_
    ((mem_fundamental_pow_iff_scaled_span F n x).mp hx)
  · rintro _ ⟨p, rfl⟩
    exact hgen p
  · exact map_zero f
  · intro y z hy hz hfy hfz
    change f (⟨y, hm hy⟩ + ⟨z, hm hz⟩) = _
    rw [map_add, hfy, hfz, add_zero]
  · intro r y hy hfy
    change f (r • ⟨y, hm hy⟩) = _
    rw [map_zsmul, hfy, smul_zero]

end PfTenKNWittPfisterGeneration

/-! A split matrix presentation for the Clifford algebra of a scaled three-fold Pfister form. -/

namespace PfTenKNPfisterCliffordSplit

open CliffordAlgebra QuadraticMap
open PfTenKNQuaternionCommonSlot PfTenKNCliffordOrthogonalTensor
open PfTenKNQuaternionObstruction
open scoped TensorProduct Matrix

variable {F : Type*} [Field F]

private def block (s a : F) : QuadraticForm F (Fin 2 → F) :=
  weightedSumSquares F ![s, -s * a]

private def blocks (s t u v a : F) :=
  (block s a).prod ((block t a).prod ((block u a).prod (block v a)))

private theorem scale_block (m s a : F) : m • block s a = block (m * s) a := by
  ext x
  simp only [block, smul_apply, smul_eq_mul, weightedSumSquares_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem scale_prod {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (m : F) (q : QuadraticForm F V) (r : QuadraticForm F W) :
    m • q.prod r = (m • q).prod (m • r) := by
  ext x
  simp [prod_apply, smul_eq_mul, mul_add]

private def cliffordCongr {V : Type*} [AddCommGroup V] [Module F V]
    {q r : QuadraticForm F V} (h : q = r) : CliffordAlgebra q ≃ₐ[F] CliffordAlgebra r := by
  subst r
  exact AlgEquiv.refl

private def untwist (s a : F) : F := (a * s ^ 2)⁻¹

private theorem untwist_ne (s a : F) (hs : s ≠ 0) (ha : a ≠ 0) : untwist s a ≠ 0 :=
  inv_ne_zero (mul_ne_zero ha (pow_ne_zero _ hs))

private noncomputable def splitBlock [Invertible (2 : F)] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] (s a : F) (hs : s ≠ 0) (ha : a ≠ 0)
    (r : QuadraticForm F W) :
    CliffordAlgebra ((block s a).prod r) ≃ₐ[F]
      Q F s a ⊗[F] CliffordAlgebra (untwist s a • r) := by
  let e := binaryTensorEquiv ![s, -s * a] (fun i => by
    fin_cases i
    · exact hs
    · exact mul_ne_zero (neg_ne_zero.mpr hs) ha) r
  have he : -((![s, -s * a] : Fin 2 → F) 0 * ![s, -s * a] 1) = a * s ^ 2 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact e.trans (Algebra.TensorProduct.congr (binaryCliffordCommonSlot s a hs ha)
    (cliffordCongr (by simp only [untwist, he])))

private noncomputable def matrixTensor {A B : Type*} [Ring A] [Ring B] [Algebra F A] [Algebra F B] :
    Matrix (Fin 2) (Fin 2) A ⊗[F] B ≃ₐ[F] Matrix (Fin 2) (Fin 2) (A ⊗[F] B) := by
  let M := Matrix (Fin 2) (Fin 2) F
  exact (Algebra.TensorProduct.congr (matrixEquivTensor (Fin 2) F A) (AlgEquiv.refl)).trans
    ((Algebra.TensorProduct.assoc F F F A M B).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl) (Algebra.TensorProduct.comm F M B)).trans
        ((Algebra.TensorProduct.assoc F F F A B M).symm.trans (matrixEquivTensor _ F _).symm)))

private noncomputable def peelCommonSlot [Invertible (2 : F)] {B : Type*} [Ring B] [Algebra F B]
    (s t a : F) (ht : t ≠ 0) (ha : a ≠ 0) :
    (Q F s a ⊗[F] (Q F t a ⊗[F] B)) ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) (Q F (s * t) a ⊗[F] B) :=
  (Algebra.TensorProduct.assoc F F F (Q F s a) (Q F t a) B).symm.trans
    ((Algebra.TensorProduct.congr (commonSlotMatrixEquiv s t a ht ha) (AlgEquiv.refl)).trans matrixTensor)

private noncomputable def blocksMatrix [Invertible (2 : F)] (s t u v a : F)
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) :
    let d := untwist s a
    let e := untwist (d * t) a
    let u' := e * (d * u)
    let g := untwist u' a
    CliffordAlgebra (blocks s t u v a) ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2)
        (Q F ((s * (d * t) * u') * (g * (e * (d * v)))) a))) := by
  dsimp only
  let d := untwist s a
  have hd : d ≠ 0 := untwist_ne s a hs ha
  let e := untwist (d * t) a
  have he : e ≠ 0 := untwist_ne _ a (mul_ne_zero hd ht) ha
  let u' := e * (d * u)
  have hu' : u' ≠ 0 := mul_ne_zero he (mul_ne_zero hd hu)
  let g := untwist u' a
  have hg : g ≠ 0 := untwist_ne u' a hu' ha
  let v' := g * (e * (d * v))
  have hv' : v' ≠ 0 := mul_ne_zero hg (mul_ne_zero he (mul_ne_zero hd hv))
  let step₁ := splitBlock s a hs ha ((block t a).prod ((block u a).prod (block v a)))
  let step₂ := splitBlock (d * t) a (mul_ne_zero hd ht) ha
    ((block (d * u) a).prod (block (d * v) a))
  let step₃ := splitBlock u' a hu' ha (block (e * (d * v)) a)
  let step₄ := binaryCliffordCommonSlot v' a hv' ha
  have h₁ : d • (block t a).prod ((block u a).prod (block v a)) =
      (block (d * t) a).prod ((block (d * u) a).prod (block (d * v) a)) := by
    simp only [scale_prod, scale_block]
  have h₂ : e • (block (d * u) a).prod (block (d * v) a) =
      (block u' a).prod (block (e * (d * v)) a) := by
    simp only [scale_prod, scale_block, u']
  have h₃ : g • block (e * (d * v)) a = block v' a := scale_block _ _ _
  let first := step₁.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl)
    ((cliffordCongr h₁).trans step₂)).trans (peelCommonSlot s (d * t) a (mul_ne_zero hd ht) ha))
  let second := (Algebra.TensorProduct.congr (AlgEquiv.refl)
    ((cliffordCongr h₂).trans step₃)).trans (peelCommonSlot (s * (d * t)) u' a hu' ha)
  let third := (Algebra.TensorProduct.congr (AlgEquiv.refl)
    ((cliffordCongr h₃).trans step₄)).trans (commonSlotMatrixEquiv (s * (d * t) * u') v' a hv' ha)
  exact first.trans (second.mapMatrix.trans (third.mapMatrix.mapMatrix))

private noncomputable def flattenFour :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2)
      (Matrix (Fin 2) (Fin 2) F))) ≃ₐ[F] Matrix (Fin 16) (Fin 16) F := by
  let idx : (((Fin 2 × Fin 2) × Fin 2) × Fin 2) ≃ Fin 16 :=
    (Fintype.equivFin _).trans (finCongr (by simp))
  exact (Matrix.compAlgEquiv _ _ _ _).trans
    ((Matrix.compAlgEquiv _ _ _ _).trans
      ((Matrix.compAlgEquiv _ _ _ _).trans (Matrix.reindexAlgEquiv F F idx)))

private noncomputable def blocksPfisterSplit [Invertible (2 : F)] (s a b c : F)
    (hs : s ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    CliffordAlgebra (blocks s (-s * b) (-s * c) (s * b * c) a) ≃ₐ[F]
      Matrix (Fin 16) (Fin 16) F := by
  have ht : -s * b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs) hb
  have hu : -s * c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs) hc
  have hv : s * b * c ≠ 0 := mul_ne_zero (mul_ne_zero hs hb) hc
  let d := untwist s a
  have hd : d ≠ 0 := untwist_ne s a hs ha
  let e := untwist (d * (-s * b)) a
  have he : e ≠ 0 := untwist_ne _ a (mul_ne_zero hd ht) ha
  let u := e * (d * (-s * c))
  have hu' : u ≠ 0 := mul_ne_zero he (mul_ne_zero hd hu)
  let g := untwist u a
  have hg : g ≠ 0 := untwist_ne u a hu' ha
  let z := s ^ 2 * b * c * d * e * (a * s * u)⁻¹
  have hz : z ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs) hb) hc) hd) he)
    (inv_ne_zero (mul_ne_zero (mul_ne_zero ha hs) hu'))
  have hdg : d * g = ((a * s * u)⁻¹) ^ 2 := by
    change (a * s ^ 2)⁻¹ * (a * u ^ 2)⁻¹ = _
    field_simp
  have hsq : (s * (d * (-s * b)) * u) * (g * (e * (d * (s * b * c)))) = z ^ 2 := by
    calc
      _ = (s ^ 2 * b * c * d * e) ^ 2 * (d * g) := by simp only [u]; ring
      _ = _ := by rw [hdg, ← mul_pow]
  let tail : Q F ((s * (d * (-s * b)) * u) * (g * (e * (d * (s * b * c))))) a ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) F :=
    cast (congrArg (fun w : F => Q F w a ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) hsq.symm)
      (splitQuaternionSquare z a hz ha)
  exact (blocksMatrix s (-s * b) (-s * c) (s * b * c) a hs ht hu hv ha).trans
    ((tail.mapMatrix.mapMatrix).mapMatrix.trans flattenFour)

private def bits : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) where
  toFun x := ![x.2.2, x.1, x.2.1]
  invFun x := (x 1, x 2, x 0)
  left_inv _ := rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

@[simp] private theorem bits_zero (x : Bool × Bool × Bool) : bits x 0 = x.2.2 := rfl
@[simp] private theorem bits_one (x : Bool × Bool × Bool) : bits x 1 = x.1 := rfl
@[simp] private theorem bits_two (x : Bool × Bool × Bool) : bits x 2 = x.2.1 := rfl

private abbrev BlockSpace (F : Type*) :=
  (Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F)

private noncomputable def splitBits : ((Fin 3 → Bool) → F) ≃ₗ[F] BlockSpace F := by
  let f : ((Fin 3 → Bool) → F) →ₗ[F] BlockSpace F :=
    { toFun := fun x => (fun i => x (bits (false, false, decide (i = 1))),
        fun i => x (bits (true, false, decide (i = 1))),
        fun i => x (bits (false, true, decide (i = 1))),
        fun i => x (bits (true, true, decide (i = 1))))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    funext j
    obtain ⟨⟨b, c, a⟩, rfl⟩ := bits.surjective j
    let i : Fin 2 := if a then 1 else 0
    have hi : decide (i = 1) = a := by cases a <;> decide
    cases b <;> cases c
    · simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, hi] using
        congrArg (fun p : BlockSpace F => p.1 i) h
    · simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, hi] using
        congrArg (fun p : BlockSpace F => p.2.2.1 i) h
    · simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, hi] using
        congrArg (fun p : BlockSpace F => p.2.1 i) h
    · simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, hi] using
        congrArg (fun p : BlockSpace F => p.2.2.2 i) h
  · intro x
    let y (j : Fin 3 → Bool) : F :=
      let i : Fin 2 := if j 0 then 1 else 0
      if j 1 then if j 2 then x.2.2.2 i else x.2.1 i
        else if j 2 then x.2.2.1 i else x.1 i
    refine ⟨y, Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    all_goals
      funext i
      fin_cases i <;> rfl

private theorem splitBits_apply (x : (Fin 3 → Bool) → F) : splitBits x =
    (fun i => x (bits (false, false, decide (i = 1))),
      fun i => x (bits (true, false, decide (i = 1))),
      fun i => x (bits (false, true, decide (i = 1))),
      fun i => x (bits (true, true, decide (i = 1)))) := rfl

private def weights (s a b c : F) (x : Fin 3 → Bool) : F :=
  s * (∏ i, if x i then -(![a, b, c] : Fin 3 → F) i else 1)

private noncomputable def pfisterBlocks (s a b c : F) :
    (weightedSumSquares F (weights s a b c)).IsometryEquiv
      (blocks s (-s * b) (-s * c) (s * b * c) a) where
  toLinearEquiv := splitBits
  map_app' x := by
    simp only [blocks, block, prod_apply, weightedSumSquares_apply, smul_eq_mul]
    rw [← Equiv.sum_comp bits]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, weights, Fin.prod_univ_succ,
      splitBits_apply, Fin.succ_zero_eq_one]
    ring

/-- The full Clifford algebra of every scaled three-fold Pfister form is split. -/
noncomputable def scaledThreePfisterCliffordSplit [Invertible (2 : F)]
    (s a b c : F) (hs : s ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    CliffordAlgebra (weightedSumSquares F (weights s a b c)) ≃ₐ[F]
      Matrix (Fin 16) (Fin 16) F :=
  (CliffordAlgebra.equivOfIsometry (pfisterBlocks s a b c)).trans
    (blocksPfisterSplit s a b c hs ha hb hc)

/-- The split Clifford presentation for the exact diagonal generators of `I³`. -/
noncomputable def scaledThreePfisterGeneratorSplit [Invertible (2 : F)]
    (p : Fˣ × (Fin 3 → Fˣ)) :
    CliffordAlgebra (weightedSumSquares F
      (PfTenKNWittPfisterGeneration.scaledPfisterWeights F p)) ≃ₐ[F]
      Matrix (Fin 16) (Fin 16) F := by
  have hc : PfTenKNWittPfisterGeneration.scaledPfisterWeights F p =
      weights (p.1 : F) (p.2 0 : F) (p.2 1 : F) (p.2 2 : F) := by
    funext x
    simp only [PfTenKNWittPfisterGeneration.scaledPfisterWeights, weights,
      Fin.prod_univ_three, Units.val_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;> rfl
  exact (cliffordCongr (congrArg (weightedSumSquares F) hc)).trans
    (scaledThreePfisterCliffordSplit _ _ _ _ p.1.ne_zero (p.2 0).ne_zero
      (p.2 1).ne_zero (p.2 2).ne_zero)

end PfTenKNPfisterCliffordSplit

/-! Volume elements of even-dimensional diagonal Clifford algebras. -/

namespace PfTenKNCliffordVolume

open CliffordAlgebra QuadraticMap
open scoped TensorProduct

variable {F : Type*} [Field F]

private theorem mul_list_prod_anti {R I : Type*} [Ring R] [Algebra F R]
    (z : I → R) (i : I) (l : List I) (h : ∀ j ∈ l, z i * z j = -(z j * z i)) :
    z i * (l.map z).prod = ((-1 : F) ^ l.length) • ((l.map z).prod * z i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, h j List.mem_cons_self, neg_mul, mul_assoc,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), mul_smul_comm, ← mul_assoc,
      pow_succ, mul_comm _ (-1 : F), ← smul_smul, neg_one_smul]

private theorem mul_list_prod_member {R I : Type*} [Ring R] [Algebra F R]
    (z : I → R) (h : ∀ i j, i ≠ j → z i * z j = -(z j * z i))
    (i : I) (l : List I) (hn : l.Nodup) (hi : i ∈ l) :
    z i * (l.map z).prod = ((-1 : F) ^ (l.length - 1)) • ((l.map z).prod * z i) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    rcases List.mem_cons.mp hi with rfl | hi'
    · have ha := mul_list_prod_anti (F := F) z i l (fun k hk => h i k (fun e => hj (e ▸ hk)))
      calc
        z i * (z i * (l.map z).prod) =
            z i * (((-1 : F) ^ l.length) • ((l.map z).prod * z i)) := congrArg (z i * ·) ha
        _ = _ := by rw [mul_smul_comm, mul_assoc]
    · have hij : i ≠ j := fun e => hj (e ▸ hi')
      have hlen : l.length - 1 + 1 = l.length := by
        have hp : 0 < l.length := List.length_pos_of_mem hi'
        omega
      have hsign : (-1 : F) ^ l.length = (-1) ^ (l.length - 1) * (-1) := by
        calc
          _ = (-1 : F) ^ (l.length - 1 + 1) := congrArg _ hlen.symm
          _ = _ := pow_succ _ _
      rw [← mul_assoc, h i j hij, neg_mul, mul_assoc, ih hl hi', mul_smul_comm, ← mul_assoc,
        hsign, mul_comm _ (-1 : F), ← smul_smul, neg_one_smul]

private def signedProduct : List F → F
  | [] => 1
  | a :: l => (-1) ^ l.length * a * signedProduct l

private theorem list_volume_sq {R I : Type*} [Ring R] [Algebra F R]
    (a : I → F) (z : I → R)
    (hs : ∀ i, z i * z i = algebraMap F R (a i))
    (h : ∀ i j, i ≠ j → z i * z j = -(z j * z i))
    (l : List I) (hn : l.Nodup) :
    (l.map z).prod * (l.map z).prod = algebraMap F R (signedProduct (l.map a)) := by
  induction l with
  | nil => simp [signedProduct]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.prod_cons, signedProduct, List.length_map]
    have hc := mul_list_prod_anti (F := F) z j l (fun k hk => h j k (fun e => hj (e ▸ hk)))
    let p := (l.map z).prod
    change (z j * p) * (z j * p) = _
    calc
      _ = ((z j * p) * z j) * p := by simp only [mul_assoc]
      _ = ((-1 : F) ^ l.length) • ((p * (z j * z j)) * p) := by
        rw [hc, smul_mul_assoc, smul_mul_assoc, mul_assoc p]
      _ = _ := by
        rw [hs, ← Algebra.commutes (a j) p, mul_assoc, ih hl, ← map_mul,
          Algebra.smul_def, ← map_mul, ← mul_assoc]

private theorem signedProduct_even (n : ℕ) (l : List F) (hl : l.length = 2 * n) :
    signedProduct l = (-1) ^ n * l.prod := by
  induction n generalizing l with
  | zero =>
    have h0 : l = [] := by simpa using hl
    simp [h0, signedProduct]
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      cases l with
      | nil => simp at hl; omega
      | cons b l =>
        have htail : l.length = 2 * n := by simp only [List.length_cons] at hl; omega
        have he : (-1 : F) ^ l.length = 1 := (show Even l.length by exact ⟨n, by omega⟩).neg_one_pow
        simp only [signedProduct, List.length_cons, List.prod_cons, pow_succ (-1 : F) l.length,
          he, ih l htail, one_mul, pow_succ (-1 : F) n]
        ring

variable {I : Type*} [Fintype I] [DecidableEq I]

private def coord (a : I → F) (i : I) : CliffordAlgebra (weightedSumSquares F a) :=
  ι (weightedSumSquares F a) (Pi.single i 1)

private theorem coord_sq (a : I → F) (i : I) :
    coord a i * coord a i = algebraMap F _ (a i) := by
  rw [coord, ι_sq_scalar]
  simp [weightedSumSquares_apply, Pi.single_apply]

private theorem coord_anti (a : I → F) (i j : I) (hij : i ≠ j) :
    coord a i * coord a j = -(coord a j * coord a i) := by
  apply ι_mul_ι_comm_of_isOrtho
  rw [← isOrtho_polarBilin]
  change polar (weightedSumSquares F a) (Pi.single i 1) (Pi.single j 1) = 0
  simp only [polar, weightedSumSquares_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hi : k = i
  · subst k
    simp [hij]
  · by_cases hj : k = j
    · subst k
      simp [hi]
    · simp [hi, hj]

/-- Product of the diagonal coordinate generators in the Clifford algebra. -/
noncomputable def diagonalVolume (a : I → F) : CliffordAlgebra (weightedSumSquares F a) :=
  (Finset.univ.toList.map (coord a)).prod

/-- In dimension 2n, the square of the volume element is the signed determinant. -/
theorem diagonalVolume_sq (a : I → F) (n : ℕ) (hn : Fintype.card I = 2 * n) :
    diagonalVolume a * diagonalVolume a =
      algebraMap F _ ((-1) ^ n * ∏ i, a i) := by
  classical
  let l := (Finset.univ : Finset I).toList
  have hl : (l.map a).length = 2 * n := by simpa [l] using hn
  have hp : (l.map a).prod = ∏ i, a i := by simp [l]
  change (l.map (coord a)).prod * (l.map (coord a)).prod = _
  rw [list_volume_sq a (coord a) (coord_sq a) (coord_anti a) l (Finset.nodup_toList _),
    signedProduct_even n (l.map a) hl, hp]

/-- In even dimension the volume element anticommutes with every vector generator. -/
theorem diagonalVolume_anti (a : I → F) (n : ℕ) (hn : Fintype.card I = 2 * n) (x : I → F) :
    ι (weightedSumSquares F a) x * diagonalVolume a +
      diagonalVolume a * ι (weightedSumSquares F a) x = 0 := by
  classical
  let l := (Finset.univ : Finset I).toList
  have hcoord (i : I) : coord a i * diagonalVolume a + diagonalVolume a * coord a i = 0 := by
    have hi : i ∈ l := by simp [l]
    have hlen : l.length = 2 * n := by simpa [l] using hn
    have hp : 0 < l.length := List.length_pos_of_mem hi
    have ho : Odd (l.length - 1) := ⟨n - 1, by omega⟩
    change coord a i * (l.map (coord a)).prod + (l.map (coord a)).prod * coord a i = 0
    rw [mul_list_prod_member (F := F) (coord a) (coord_anti a) i l (Finset.nodup_toList _) hi,
      ho.neg_one_pow, neg_one_smul, neg_add_cancel]
  have hx : ∑ i : I, x i • Pi.single i (1 : F) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hι : ι (weightedSumSquares F a) x = ∑ i : I, x i • coord a i := by
    calc
      _ = ι (weightedSumSquares F a) (∑ i : I, x i • Pi.single i 1) := congrArg _ hx.symm
      _ = _ := by simp only [map_sum, LinearMap.map_smul, coord]
  rw [hι, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_zero]
  intro i _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hcoord, smul_zero]

/-- A square signed discriminant removes the twist in the ordinary tensor
formula for the Clifford algebra of an orthogonal sum. -/
noncomputable def diagonalSquareDiscTensor [Invertible (2 : F)]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (a : I → F) (n : ℕ) (hn : Fintype.card I = 2 * n) (s : F) (hs : s ≠ 0)
    (hdisc : (-1) ^ n * (∏ i, a i) = s ^ 2) (r : QuadraticForm F W) :
    CliffordAlgebra ((weightedSumSquares F a).prod r) ≃ₐ[F]
      CliffordAlgebra (weightedSumSquares F a) ⊗[F] CliffordAlgebra r := by
  let v := s⁻¹ • diagonalVolume a
  have hV : v * v = algebraMap F _ 1 := by
    change (s⁻¹ • diagonalVolume a) * (s⁻¹ • diagonalVolume a) = _
    rw [smul_mul_smul_comm, diagonalVolume_sq a n hn, hdisc, Algebra.smul_def, ← map_mul]
    congr 1
    field_simp
  have hanti (x : I → F) : ι (weightedSumSquares F a) x * v +
      v * ι (weightedSumSquares F a) x = 0 := by
    change ι (weightedSumSquares F a) x * (s⁻¹ • diagonalVolume a) +
      (s⁻¹ • diagonalVolume a) * ι (weightedSumSquares F a) x = 0
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, diagonalVolume_anti a n hn x, smul_zero]
  have he : (1 : F)⁻¹ • r = r := by simp
  let e : ((1 : F)⁻¹ • r).IsometryEquiv r := by rw [he]
  exact (PfTenKNCliffordOrthogonalTensor.orthogonalTensorEquiv _ r 1
    one_ne_zero v hV hanti).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl) (CliffordAlgebra.equivOfIsometry e))

/-- If the diagonal class lies in the square of the fundamental ideal, its
Clifford algebra contributes an untwisted tensor factor in an orthogonal sum. -/
noncomputable def diagonalISquaredTensor [Invertible (2 : F)]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (a : I → Fˣ) (n : ℕ) (hn : Fintype.card I = 2 * n)
    (h : PfTenKNWittBasisMove.diagonalClass (fun i => (a i : F)) ∈
      PfTenKNWittPresentation.fundamental F ^ 2) (r : QuadraticForm F W) :
    CliffordAlgebra ((weightedSumSquares F (fun i => (a i : F))).prod r) ≃ₐ[F]
      CliffordAlgebra (weightedSumSquares F (fun i => (a i : F))) ⊗[F] CliffordAlgebra r := by
  let s := Classical.choose (PfTenKNWittDiscriminant.signed_discriminant_of_mem_sq F a n hn h)
  have hdisc := congrArg (Units.coeHom F) (Classical.choose_spec
    (PfTenKNWittDiscriminant.signed_discriminant_of_mem_sq F a n hn h))
  simp only [map_mul, map_pow, map_prod, Units.coeHom_apply, Units.val_neg, Units.val_one] at hdisc
  exact diagonalSquareDiscTensor _ n hn (s : F) s.ne_zero hdisc.symm r

/-- Adding a scaled three-fold Pfister form to an even diagonal form in
the square of the fundamental ideal gives a matrix algebra over its Clifford algebra. -/
noncomputable def addScaledThreePfister [Invertible (2 : F)] (a : I → Fˣ) (n : ℕ)
    (hn : Fintype.card I = 2 * n)
    (h : PfTenKNWittBasisMove.diagonalClass (fun i => (a i : F)) ∈
      PfTenKNWittPresentation.fundamental F ^ 2) (p : Fˣ × (Fin 3 → Fˣ)) :
    CliffordAlgebra ((weightedSumSquares F (fun i => (a i : F))).prod
      (weightedSumSquares F (PfTenKNWittPfisterGeneration.scaledPfisterWeights F p))) ≃ₐ[F]
      Matrix (Fin 16) (Fin 16) (CliffordAlgebra (weightedSumSquares F (fun i => (a i : F)))) :=
  (diagonalISquaredTensor a n hn h _).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl)
      (PfTenKNPfisterCliffordSplit.scaledThreePfisterGeneratorSplit p)).trans
        (matrixEquivTensor (Fin 16) F _).symm)

end PfTenKNCliffordVolume

/-! Stable isometry and matrix stabilization for Clifford algebras. -/

namespace PfTenKNStableClifford

open QuadraticMap PfTenKNWittSplitting PfTenKNHyperbolicClifford

variable {F V W X : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

noncomputable def prodAssoc (p : QuadraticForm F V) (q : QuadraticForm F W) (r : QuadraticForm F X) :
    ((p.prod q).prod r).IsometryEquiv (p.prod (q.prod r)) where
  toLinearEquiv := LinearEquiv.prodAssoc F V W X
  map_app' x := by
    change p x.1.1 + (q x.1.2 + r x.2) = p x.1.1 + q x.1.2 + r x.2
    rw [add_assoc]

private noncomputable def hyperbolicSucc (F : Type*) [Field F] (n : ℕ) :
    ((hyperbolicSum F n).prod (hyperbolicPlane F)).IsometryEquiv (hyperbolicSum F (n + 1)) where
  toLinearEquiv := (LinearEquiv.prodComm F _ _).trans (Fin.consLinearEquiv F fun _ => F × F)
  map_app' x := by
    simp only [hyperbolicSum, QuadraticMap.prod_apply, QuadraticMap.pi_apply]
    change (∑ i : Fin (n + 1), hyperbolicPlane F (@Fin.cons n (fun _ => F × F) x.2 x.1 i)) =
      (∑ i : Fin n, hyperbolicPlane F (x.1 i)) + hyperbolicPlane F x.2
    rw [Fin.sum_univ_succ, Fin.cons_zero, add_comm]
    simp only [Fin.cons_succ]

noncomputable def hyperbolicAdd (F : Type*) [Field F] (m n : ℕ) :
    ((hyperbolicSum F m).prod (hyperbolicSum F n)).IsometryEquiv (hyperbolicSum F (m + n)) where
  toLinearEquiv :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) F (F × F)).symm.trans
      (LinearEquiv.funCongrLeft F (F × F) finSumFinEquiv.symm)
  map_app' x := by
    simp only [hyperbolicSum, QuadraticMap.prod_apply, QuadraticMap.pi_apply]
    rw [← Equiv.sum_comp (finSumFinEquiv (m := m) (n := n)), Fintype.sum_sum_type]
    have h (i : Fin m ⊕ Fin n) :
        ((LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) F (F × F)).symm.trans
          (LinearEquiv.funCongrLeft F (F × F) finSumFinEquiv.symm) x) (finSumFinEquiv i) =
          Sum.elim x.1 x.2 i := by
      change Sum.elim x.1 x.2 (finSumFinEquiv.symm (finSumFinEquiv i)) = _
      rw [Equiv.symm_apply_apply]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      exact congrArg (hyperbolicPlane F) (h (.inl i))
    · apply Finset.sum_congr rfl
      intro i _
      exact congrArg (hyperbolicPlane F) (h (.inr i))

private noncomputable def prodHyperbolicZero (p : QuadraticForm F V) :
    (p.prod (hyperbolicSum F 0)).IsometryEquiv p where
  toLinearEquiv := LinearEquiv.prodUnique (R := F) (M := V) (M₂ := Fin 0 → F × F)
  map_app' x := by
    change p x.1 = p x.1 + hyperbolicSum F 0 x.2
    simp [hyperbolicSum, QuadraticMap.pi_apply]

/-- Adjoining any number of hyperbolic planes corresponds to increasing the
matrix size of the Clifford algebra. -/
noncomputable def cliffordHyperbolicStabilization [Invertible (2 : F)] [FiniteDimensional F V]
    (p : QuadraticForm F V) (n : ℕ) :
    CliffordAlgebra (p.prod (hyperbolicSum F n)) ≃ₐ[F]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (CliffordAlgebra p) := by
  induction n with
  | zero =>
    let f : CliffordAlgebra p →ₐ[F] Matrix (Fin 1) (Fin 1) (CliffordAlgebra p) :=
      (Matrix.diagonalAlgHom F).comp (AlgHom.pi fun _ : Fin 1 => AlgHom.id F _)
    have hf : Function.Bijective f := by
      constructor
      · intro a b h
        simpa [f] using congrArg (fun m : Matrix (Fin 1) (Fin 1) (CliffordAlgebra p) => m 0 0) h
      · intro m
        refine ⟨m 0 0, ?_⟩
        ext i j
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain rfl : j = 0 := Subsingleton.elim _ _
        simp [f]
    exact (CliffordAlgebra.equivOfIsometry (prodHyperbolicZero p)).trans (AlgEquiv.ofBijective f hf)
  | succ n ih =>
    let reindex : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
      finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))
    let e := ((QuadraticMap.IsometryEquiv.refl p).prod (hyperbolicSucc F n).symm).trans
      (prodAssoc p (hyperbolicSum F n) (hyperbolicPlane F)).symm
    exact (CliffordAlgebra.equivOfIsometry e).trans
      ((hyperbolicPlaneEquiv (p.prod (hyperbolicSum F n))).trans
        (ih.mapMatrix.trans ((Matrix.compAlgEquiv _ _ _ _).trans
          (Matrix.reindexAlgEquiv F (CliffordAlgebra p) reindex))))

/-- Two forms are stably isometric if they become isometric after adjoining
possibly different numbers of hyperbolic planes. -/
def StableIso (p : QuadraticForm F V) (q : QuadraticForm F W) : Prop :=
  ∃ m n : ℕ, Nonempty ((p.prod (hyperbolicSum F m)).IsometryEquiv
    (q.prod (hyperbolicSum F n)))

theorem stableIso_of_isometry {p : QuadraticForm F V} {q : QuadraticForm F W}
    (e : p.IsometryEquiv q) : StableIso p q :=
  ⟨0, 0, ⟨e.prod (QuadraticMap.IsometryEquiv.refl (hyperbolicSum F 0))⟩⟩

theorem StableIso.symm {p : QuadraticForm F V} {q : QuadraticForm F W}
    (h : StableIso p q) : StableIso q p := by
  obtain ⟨m, n, ⟨e⟩⟩ := h
  exact ⟨n, m, ⟨e.symm⟩⟩

theorem StableIso.trans {p : QuadraticForm F V} {q : QuadraticForm F W} {r : QuadraticForm F X}
    (h₁ : StableIso p q) (h₂ : StableIso q r) : StableIso p r := by
  obtain ⟨m, n, ⟨e⟩⟩ := h₁
  obtain ⟨k, l, ⟨f⟩⟩ := h₂
  let P := hyperbolicSum F m
  let Q := hyperbolicSum F n
  let K := hyperbolicSum F k
  let L := hyperbolicSum F l
  let e₁ := ((QuadraticMap.IsometryEquiv.refl p).prod (hyperbolicAdd F m k).symm).trans
    (prodAssoc p P K).symm
  let e₂ := e.prod (QuadraticMap.IsometryEquiv.refl K)
  let e₃ := (prodAssoc q Q K).trans
    (((QuadraticMap.IsometryEquiv.refl q).prod (IsometryEquiv.prodComm Q K)).trans (prodAssoc q K Q).symm)
  let e₄ := f.prod (QuadraticMap.IsometryEquiv.refl Q)
  let e₅ := (prodAssoc r L Q).trans ((QuadraticMap.IsometryEquiv.refl r).prod (hyperbolicAdd F l n))
  exact ⟨m + k, l + n, ⟨e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))⟩⟩

private noncomputable def prodSwapTail {A B C : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    (p : QuadraticForm F A) (q : QuadraticForm F B) (r : QuadraticForm F C) :
    ((p.prod q).prod r).IsometryEquiv ((p.prod r).prod q) :=
  (prodAssoc p q r).trans (((QuadraticMap.IsometryEquiv.refl p).prod (IsometryEquiv.prodComm q r)).trans
    (prodAssoc p r q).symm)

theorem StableIso.prod_right {p : QuadraticForm F V} {q : QuadraticForm F W}
    (h : StableIso p q) (r : QuadraticForm F X) : StableIso (p.prod r) (q.prod r) := by
  obtain ⟨m, n, ⟨e⟩⟩ := h
  exact ⟨m, n, ⟨(prodSwapTail p r (hyperbolicSum F m)).trans
    ((e.prod (QuadraticMap.IsometryEquiv.refl r)).trans (prodSwapTail q (hyperbolicSum F n) r))⟩⟩

/-- Stable isometry is compatible with taking orthogonal sums. -/
theorem StableIso.prod {Y : Type*} [AddCommGroup Y] [Module F Y]
    {p : QuadraticForm F V} {q : QuadraticForm F W} {r : QuadraticForm F X} {s : QuadraticForm F Y}
    (h₁ : StableIso p q) (h₂ : StableIso r s) : StableIso (p.prod r) (q.prod s) :=
  (h₁.prod_right r).trans ((stableIso_of_isometry (IsometryEquiv.prodComm q r)).trans
    ((h₂.prod_right q).trans (stableIso_of_isometry (IsometryEquiv.prodComm s q))))

/-- Stable isometry implies an isomorphism after matrix stabilization
of the full Clifford algebras. -/
theorem stableClifford [Invertible (2 : F)] [FiniteDimensional F V] [FiniteDimensional F W]
    {p : QuadraticForm F V} {q : QuadraticForm F W} (h : StableIso p q) :
    ∃ m n : ℕ, Nonempty (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (CliffordAlgebra p) ≃ₐ[F]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (CliffordAlgebra q)) := by
  obtain ⟨m, n, ⟨e⟩⟩ := h
  exact ⟨m, n, ⟨(cliffordHyperbolicStabilization p m).symm.trans
    ((CliffordAlgebra.equivOfIsometry e).trans (cliffordHyperbolicStabilization q n))⟩⟩

/-- A nonempty matrix stabilization of a finite-dimensional simple algebra
can be split only if the algebra itself is split. -/
theorem matrixSplit_cancel {A : Type*} [Ring A] [Algebra F A] [FiniteDimensional F A]
    [IsSimpleRing A] (n k : ℕ) (hn : n ≠ 0)
    (e : Matrix (Fin n) (Fin n) A ≃ₐ[F] Matrix (Fin k) (Fin k) F) :
    ∃ m : ℕ, Nonempty (A ≃ₐ[F] Matrix (Fin m) (Fin m) F) := by
  let : IsArtinianRing A := IsArtinianRing.of_finite F A
  obtain ⟨m, hm, D, _, _, _, ⟨f⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  let J := Fin n × Fin m
  let : Nonempty J := ⟨⟨⟨0, Nat.pos_of_ne_zero hn⟩, ⟨0, Nat.pos_of_ne_zero hm.out⟩⟩⟩
  let g : Matrix J J D ≃ₐ[F] Matrix (Fin k) (Fin k) F :=
    (Matrix.compAlgEquiv (Fin n) (Fin m) D F).symm.trans (f.symm.mapMatrix.trans e)
  let d := Module.finrank F D
  let j := Fintype.card J
  have hj : 0 < j := Fintype.card_pos
  have hd : 0 < d := Module.finrank_pos
  have hcol : j * d ≤ k := by
    simpa only [Module.finrank_self, Fintype.card_fin, mul_one] using
      PfTenKNQuaternionObstruction.columns_finrank_le_of_matrix_embedding g.toAlgHom g.injective
  have he := g.toLinearEquiv.finrank_eq
  rw [Module.finrank_matrix, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
    mul_one] at he
  change j * j * d = k * k at he
  have hk : k ≤ j := by
    have hmul : (j * d) * k ≤ (j * d) * j := by
      calc
        _ ≤ k * k := Nat.mul_le_mul_right k hcol
        _ = _ := by rw [← he]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hj hd)
  have hd₁ : d ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ hj
    rw [mul_one]
    exact hcol.trans hk
  have hd' : Module.finrank F D = 1 := by omega
  let de := AlgEquiv.ofBijective (Algebra.ofId F D)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd')
  exact ⟨m, ⟨f.trans de.symm.mapMatrix⟩⟩

/-- If the target has split Clifford algebra, so does any stably isometric
form with simple Clifford algebra. -/
theorem StableIso.clifford_split [Invertible (2 : F)] [FiniteDimensional F V] [FiniteDimensional F W]
    {p : QuadraticForm F V} {q : QuadraticForm F W} [IsSimpleRing (CliffordAlgebra p)]
    (h : StableIso p q) (hs : ∃ k, Nonempty (CliffordAlgebra q ≃ₐ[F] Matrix (Fin k) (Fin k) F)) :
    ∃ k, Nonempty (CliffordAlgebra p ≃ₐ[F] Matrix (Fin k) (Fin k) F) := by
  obtain ⟨m, n, ⟨e⟩⟩ := stableClifford h
  obtain ⟨k, ⟨f⟩⟩ := hs
  let : FiniteDimensional F (CliffordAlgebra p) :=
    Module.Finite.of_basis ((Module.finBasis F V).ExteriorAlgebra.map (CliffordAlgebra.equivExterior p).symm)
  let g := e.trans (f.mapMatrix.trans ((Matrix.compAlgEquiv _ _ _ _).trans
    (Matrix.reindexAlgEquiv F F (finProdFinEquiv : Fin (2 ^ n) × Fin k ≃ Fin (2 ^ n * k)))))
  exact matrixSplit_cancel _ _ (pow_ne_zero _ (by decide)) g

end PfTenKNStableClifford

/-! Isometric diagonal forms have the same class in the diagonal Witt presentation. -/

namespace PfTenKNWittIsometry

open QuadraticMap PfTenKNWittBasisMove

private theorem polar_single {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (a : I → F) (x : I → F) (i : I) :
    polar (weightedSumSquares F a) x (Pi.single i 1) = 2 * a i * x i := by
  simp only [polar, weightedSumSquares_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.add_apply, Pi.single_eq_same]
    ring
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private def extendByZero {F I : Type*} [Field F] [DecidableEq I] (i : I) :
    ({k : I // k ≠ i} → F) →ₗ[F] (I → F) where
  toFun x k := if h : k ≠ i then x ⟨k, h⟩ else 0
  map_add' x y := by
    funext k
    by_cases h : k = i <;> simp [h]
  map_smul' c x := by
    funext k
    by_cases h : k ≠ i <;> simp [h]

private def restrictCoord {F I : Type*} [Field F] (i : I) :
    (I → F) →ₗ[F] ({k : I // k ≠ i} → F) where
  toFun x k := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem extend_restrict {F I : Type*} [Field F] [DecidableEq I]
    (i : I) (x : I → F) (hx : x i = 0) : extendByZero i (restrictCoord i x) = x := by
  funext k
  by_cases h : k ≠ i
  · simp [extendByZero, restrictCoord, h]
  · obtain rfl := not_ne_iff.mp h
    simp [extendByZero, hx]

private theorem extend_q {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (a : I → F) (i : I) (x : {k : I // k ≠ i} → F) :
    weightedSumSquares F a (extendByZero i x) =
      weightedSumSquares F (fun k : {k : I // k ≠ i} => a k) x := by
  simp only [weightedSumSquares_apply, smul_eq_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hi : extendByZero i x i = 0 := by simp [extendByZero]
  rw [hi, mul_zero, mul_zero, add_zero]
  rw [Finset.sum_subtype (Finset.univ.erase i)
    (p := fun k => k ≠ i) (fun k => by simp)]
  apply Finset.sum_congr rfl
  intro k _
  simp [extendByZero, k.property]

private theorem maps_zero_coord {F I J : Type*} [Field F] [NeZero (2 : F)]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : I → F) (b : J → F) (i : I) (j : J)
    (e : (weightedSumSquares F a).IsometryEquiv (weightedSumSquares F b))
    (he : e (Pi.single i 1) = Pi.single j 1) (hb : b j ≠ 0)
    (x : I → F) (hx : x i = 0) : (e x) j = 0 := by
  have hp : polar (weightedSumSquares F b) (e x) (Pi.single j 1) =
      polar (weightedSumSquares F a) x (Pi.single i 1) := by
    rw [← he]
    have hadd : e (x + Pi.single i 1) = e x + e (Pi.single i 1) :=
      e.toLinearEquiv.map_add _ _
    simp only [polar, ← hadd, e.map_app]
  rw [polar_single, polar_single, hx, mul_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (NeZero.ne (2 : F)) hb)

/-- Once an isometry sends one diagonal basis vector to another, it
restricts to the corresponding coordinate complements. -/
noncomputable def omit_isometry {F I J : Type*} [Field F] [NeZero (2 : F)]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : I → F) (b : J → F) (i : I) (j : J)
    (ha : a i ≠ 0) (hb : b j ≠ 0)
    (e : (weightedSumSquares F a).IsometryEquiv (weightedSumSquares F b))
    (he : e (Pi.single i 1) = Pi.single j 1) :
    (weightedSumSquares F (fun k : {k : I // k ≠ i} => a k)).IsometryEquiv
      (weightedSumSquares F (fun k : {k : J // k ≠ j} => b k)) := by
  let f := (restrictCoord j).comp (e.toLinearEquiv.toLinearMap.comp (extendByZero i))
  let g := (restrictCoord i).comp (e.symm.toLinearEquiv.toLinearMap.comp (extendByZero j))
  have hei : e.symm (Pi.single j 1) = Pi.single i 1 := by rw [← he]; exact e.symm_apply_apply _
  have hF (x : {k : I // k ≠ i} → F) : (e (extendByZero i x)) j = 0 :=
    maps_zero_coord a b i j e he hb _ (by simp [extendByZero])
  have hG (y : {k : J // k ≠ j} → F) : (e.symm (extendByZero j y)) i = 0 :=
    maps_zero_coord b a j i e.symm hei ha _ (by simp [extendByZero])
  have hleft : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext k
    change (e.symm (extendByZero j (restrictCoord j (e (extendByZero i x))))) k = x k
    rw [extend_restrict j _ (hF x), e.symm_apply_apply]
    simp [extendByZero, k.property]
  have hright : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro y
    funext k
    change (e (extendByZero i (restrictCoord i (e.symm (extendByZero j y))))) k = y k
    rw [extend_restrict i _ (hG y), e.apply_symm_apply]
    simp [extendByZero, k.property]
  refine ⟨LinearEquiv.ofLinearMap f g hright hleft, ?_⟩
  intro x
  change weightedSumSquares F _ (f x) = weightedSumSquares F _ x
  rw [← extend_q b j, ← extend_q a i]
  change weightedSumSquares F b (extendByZero j (restrictCoord j (e (extendByZero i x)))) =
    weightedSumSquares F a (extendByZero i x)
  rw [extend_restrict j _ (hF x), e.map_app]

private theorem class_omit {F I : Type*} [Field F] [Fintype I] [DecidableEq I] (a : I → F) (i : I) :
    diagonalClass a =
      diagonalClass (fun k : {k : I // k ≠ i} => a k) + PfTenKNWittPresentation.line F (a i) := by
  unfold diagonalClass
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun k => k ≠ i) (fun k => by simp)]

/-- Isometry of two nondegenerate diagonal forms preserves their class
in the line presentation. -/
theorem diagonal_class_eq_of_isometry {F : Type*} [Field F] [NeZero (2 : F)]
    {I : Type u} {J : Type v} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : I → F) (b : J → F) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (e : (weightedSumSquares F a).IsometryEquiv (weightedSumSquares F b)) :
    diagonalClass a = diagonalClass b := by
  generalize hcard : Fintype.card I = n
  induction n using Nat.strong_induction_on generalizing I J with
  | h n ih =>
    have hdim := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hdim
    by_cases hn : n = 0
    · have hI : IsEmpty I := Fintype.card_eq_zero_iff.mp (hcard.trans hn)
      have hJ : IsEmpty J := Fintype.card_eq_zero_iff.mp (hdim.symm.trans (hcard.trans hn))
      simp [diagonalClass]
    · have hI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
      let i := Classical.choice hI
      let x := e (Pi.single i 1)
      have hxi : weightedSumSquares F b x = a i := by
        change weightedSumSquares F b (e (Pi.single i 1)) = a i
        rw [e.map_app]
        simp [weightedSumSquares_apply, Pi.single_apply]
      obtain ⟨b', j, f, hb', hc, hfx, hval⟩ := align_represented_vector b x hb (hxi ▸ ha i)
      let g := e.trans f.symm
      have hg : g (Pi.single i 1) = Pi.single j 1 := by
        change f.symm x = _
        rw [← hfx, f.symm_apply_apply]
      let d := omit_isometry a b' i j (ha i) (hb' j) g hg
      have hsmall : Fintype.card {k : I // k ≠ i} < n := by
        rw [Fintype.card_subtype_compl (fun k : I => k = i)]
        have he : Fintype.card {k : I // k = i} = 1 := by
          let u : Unique {k : I // k = i} :=
            { default := ⟨i, rfl⟩, uniq := fun x => Subtype.ext x.property }
          exact Fintype.card_unique
        rw [he, hcard]
        omega
      have hrest := ih _ hsmall (fun k : {k : I // k ≠ i} => a k)
        (fun k : {k : J // k ≠ j} => b' k) (fun k => ha k) (fun k => hb' k) d rfl
      rw [← hc, class_omit a i, class_omit b' j, hrest, hval, hxi]

end PfTenKNWittIsometry

/-! An additive model of diagonal forms up to stable isometry. -/

namespace PfTenKNStableDiagonal

open QuadraticMap PfTenKNStableClifford

structure Diagonal (F : Type*) [Field F] where
  Index : Type
  [fintype : Fintype Index]
  weights : Index → Fˣ

instance Diagonal.instFintypeIndex {F : Type*} [Field F] (a : Diagonal F) : Fintype a.Index :=
  a.fintype

variable {F : Type*} [Field F]

noncomputable def Diagonal.form (a : Diagonal F) : QuadraticForm F (a.Index → F) :=
  weightedSumSquares F (fun i => (a.weights i : F))

private def Diagonal.sum (a b : Diagonal F) : Diagonal F :=
  ⟨a.Index ⊕ b.Index, Sum.elim a.weights b.weights⟩

private def Diagonal.zero : Diagonal F := ⟨Empty, Empty.elim⟩

private noncomputable def sumIso (a b : Diagonal F) :
    (a.sum b).form.IsometryEquiv (a.form.prod b.form) where
  toLinearEquiv := LinearEquiv.sumArrowLequivProdArrow a.Index b.Index F F
  map_app' x := by
    simp only [Diagonal.form, prod_apply, weightedSumSquares_apply]
    change (∑ i : a.Index, (a.weights i : F) • (x (.inl i) * x (.inl i))) +
      (∑ i : b.Index, (b.weights i : F) • (x (.inr i) * x (.inr i))) =
        ∑ i : a.Index ⊕ b.Index, (Sum.elim a.weights b.weights i : Fˣ) • (x i * x i)
    rw [Fintype.sum_sum_type]
    rfl

private noncomputable def sumZeroIso (a : Diagonal F) :
    (a.sum Diagonal.zero).form.IsometryEquiv a.form :=
  (sumIso a Diagonal.zero).trans
    ⟨LinearEquiv.prodUnique (R := F) (M := a.Index → F) (M₂ := Empty → F), by
      intro x
      change a.form x.1 = a.form x.1 + Diagonal.zero.form x.2
      have hz : (Diagonal.zero : Diagonal F).form x.2 = 0 := by
        rw [Diagonal.form, weightedSumSquares_apply]
        exact Finset.sum_eq_zero (fun i _ => Empty.elim i)
      rw [hz, add_zero]⟩

private def stableSetoid (F : Type*) [Field F] : Setoid (Diagonal F) where
  r a b := StableIso a.form b.form
  iseqv :=
    ⟨fun a => stableIso_of_isometry (QuadraticMap.IsometryEquiv.refl a.form),
      fun h => h.symm, fun h k => h.trans k⟩

abbrev StableClass (F : Type*) [Field F] := Quotient (stableSetoid F)

def classOf (a : Diagonal F) : StableClass F := Quotient.mk _ a

theorem classOf_eq_iff {a b : Diagonal F} : classOf a = classOf b ↔ StableIso a.form b.form :=
  Quotient.eq_iff_equiv

private theorem sum_congr {a a' b b' : Diagonal F}
    (ha : StableIso a.form a'.form) (hb : StableIso b.form b'.form) :
    StableIso (a.sum b).form (a'.sum b').form :=
  (stableIso_of_isometry (sumIso a b)).trans
    ((ha.prod hb).trans (stableIso_of_isometry (sumIso a' b').symm))

private theorem sum_assoc (a b c : Diagonal F) :
    StableIso ((a.sum b).sum c).form (a.sum (b.sum c)).form :=
  stableIso_of_isometry ((sumIso (a.sum b) c).trans
    (((sumIso a b).prod (QuadraticMap.IsometryEquiv.refl c.form)).trans
      ((prodAssoc a.form b.form c.form).trans
        (((QuadraticMap.IsometryEquiv.refl a.form).prod (sumIso b c).symm).trans
          (sumIso a (b.sum c)).symm))))

private theorem sum_comm (a b : Diagonal F) : StableIso (a.sum b).form (b.sum a).form :=
  stableIso_of_isometry ((sumIso a b).trans
    ((IsometryEquiv.prodComm a.form b.form).trans (sumIso b a).symm))

instance : Zero (StableClass F) := ⟨classOf Diagonal.zero⟩

instance : Add (StableClass F) := ⟨Quotient.map₂ Diagonal.sum (fun _ _ ha _ _ hb => sum_congr ha hb)⟩

instance : AddCommMonoid (StableClass F) where
  nsmul := nsmulRec
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun a b c => ?_
    exact classOf_eq_iff.mpr (sum_assoc a b c)
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun a b => ?_
    exact classOf_eq_iff.mpr (sum_comm a b)
  add_zero a := by
    refine Quotient.inductionOn a fun a => ?_
    exact classOf_eq_iff.mpr (stableIso_of_isometry (sumZeroIso a))
  zero_add a := by
    refine Quotient.inductionOn a fun a => ?_
    exact classOf_eq_iff.mpr ((sum_comm _ _).trans (stableIso_of_isometry (sumZeroIso a)))

@[simp] theorem classOf_sum (a b : Diagonal F) : classOf (a.sum b) = classOf a + classOf b := rfl

private def Diagonal.neg (a : Diagonal F) : Diagonal F :=
  ⟨a.Index, fun i => -a.weights i⟩

open PfTenKNWittSplitting

private noncomputable def pairHyperbolic [Invertible (2 : F)] (a : Diagonal F) :
    (a.form.prod a.neg.form).IsometryEquiv
      (QuadraticMap.pi fun _ : a.Index => hyperbolicPlane F) := by
  let u (i : a.Index) : F := a.weights i
  have hu (i : a.Index) : u i ≠ 0 := (a.weights i).ne_zero
  let f : ((a.Index → F) × (a.Index → F)) →ₗ[F] (a.Index → F × F) :=
    { toFun := fun x i => (x.1 i + x.2 i, u i * (x.1 i - x.2 i))
      map_add' := by
        intro x y
        funext i
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
      map_smul' := by
        intro c x
        funext i
        apply Prod.ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
          ring }
  have hd : (2 : F) ≠ 0 := Invertible.ne_zero _
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have h₁ (i : a.Index) : x.1 i + x.2 i = y.1 i + y.2 i :=
        congrArg (fun z : a.Index → F × F => (z i).1) h
      have h₂ (i : a.Index) : x.1 i - x.2 i = y.1 i - y.2 i :=
        mul_left_cancel₀ (hu i) (congrArg (fun z : a.Index → F × F => (z i).2) h)
      apply Prod.ext <;> funext i <;> apply mul_left_cancel₀ hd
      · linear_combination h₁ i + h₂ i
      · linear_combination h₁ i - h₂ i
    · intro x
      let y : (a.Index → F) × (a.Index → F) :=
        (fun i => ((x i).1 + (x i).2 / u i) / 2, fun i => ((x i).1 - (x i).2 / u i) / 2)
      refine ⟨y, ?_⟩
      funext i
      apply Prod.ext
      · change ((x i).1 + (x i).2 / u i) / 2 + ((x i).1 - (x i).2 / u i) / 2 = (x i).1
        field_simp
        ring
      · change u i * (((x i).1 + (x i).2 / u i) / 2 - ((x i).1 - (x i).2 / u i) / 2) = (x i).2
        field_simp [hu i]
        ring
  refine ⟨LinearEquiv.ofBijective f hf, ?_⟩
  intro x
  simp only [Diagonal.form, prod_apply, QuadraticMap.pi_apply, weightedSumSquares_apply,
    smul_eq_mul]
  change (∑ i : a.Index, hyperbolicPlane F (f x i)) =
    (∑ i : a.Index, u i * (x.1 i * x.1 i)) +
      ∑ i : a.Index, -u i * (x.2 i * x.2 i)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (x.1 i + x.2 i) * (u i * (x.1 i - x.2 i)) =
    u i * (x.1 i * x.1 i) + -u i * (x.2 i * x.2 i)
  ring

private noncomputable def pairIso [Invertible (2 : F)] (a : Diagonal F) :
    (a.sum a.neg).form.IsometryEquiv (hyperbolicSum F (Fintype.card a.Index)) := by
  let e := Fintype.equivFin a.Index
  let f : (QuadraticMap.pi fun _ : a.Index => hyperbolicPlane F).IsometryEquiv
      (hyperbolicSum F (Fintype.card a.Index)) :=
    ⟨LinearEquiv.funCongrLeft F (F × F) e.symm, by
      intro x
      simp only [hyperbolicSum, QuadraticMap.pi_apply]
      change (∑ i : Fin (Fintype.card a.Index), hyperbolicPlane F (x (e.symm i))) = _
      exact Equiv.sum_comp e.symm (fun i : a.Index => hyperbolicPlane F (x i))⟩
  exact (sumIso a a.neg).trans ((pairHyperbolic a).trans f)

theorem classOf_add_opposite [Invertible (2 : F)] (a : Diagonal F) :
    classOf a + classOf a.neg = 0 := by
  apply classOf_eq_iff.mpr
  let n := Fintype.card a.Index
  let e : ((Diagonal.zero : Diagonal F).form.prod (hyperbolicSum F n)).IsometryEquiv
      (hyperbolicSum F n) :=
    ⟨LinearEquiv.uniqueProd (R := F) (M := Fin n → F × F) (M₂ := Empty → F), by
      intro x
      change hyperbolicSum F n x.2 = Diagonal.zero.form x.1 + hyperbolicSum F n x.2
      have hz : (Diagonal.zero : Diagonal F).form x.1 = 0 := by
        rw [Diagonal.form, weightedSumSquares_apply]
        exact Finset.sum_eq_zero (fun i _ => Empty.elim i)
      rw [hz, zero_add]⟩
  exact ⟨0, n, ⟨((pairIso a).prod (QuadraticMap.IsometryEquiv.refl (hyperbolicSum F 0))).trans
    ((hyperbolicAdd F n 0).trans e.symm)⟩⟩

private theorem exists_inverse [Invertible (2 : F)] (x : StableClass F) :
    ∃ y, y + x = 0 := by
  refine Quotient.inductionOn x fun a => ⟨classOf a.neg, ?_⟩
  change classOf a.neg + classOf a = 0
  rw [add_comm, classOf_add_opposite]

noncomputable instance [Invertible (2 : F)] : Neg (StableClass F) :=
  ⟨fun x => Classical.choose (exists_inverse x)⟩

noncomputable instance [Invertible (2 : F)] : AddCommGroup (StableClass F) where
  __ := (inferInstance : AddCommMonoid (StableClass F))
  __ := AddGroup.ofLeftAxioms add_assoc zero_add (fun x => Classical.choose_spec (exists_inverse x))

@[simp] theorem classOf_neg [Invertible (2 : F)] (a : Diagonal F) :
    classOf a.neg = -classOf a := eq_neg_of_add_eq_zero_right (classOf_add_opposite a)

private def Diagonal.line (u : Fˣ) : Diagonal F :=
  ⟨Unit, fun _ => u⟩

private def stableLine (u : Fˣ) : StableClass F := classOf (Diagonal.line u)

private theorem stableLine_square_scale (u s : Fˣ) :
    stableLine (u * s ^ 2) = stableLine u := by
  apply classOf_eq_iff.mpr
  apply stableIso_of_isometry
  refine ⟨LinearEquiv.smulOfUnit (R := F) (M := Unit → F) s, ?_⟩
  intro x
  change Unit → F at x
  change weightedSumSquares F (fun _ : Unit => (u : F)) (fun i => (s : F) * x i) =
    weightedSumSquares F (fun _ : Unit => (↑(u * s ^ 2) : F)) x
  simp only [weightedSumSquares_apply, Fintype.sum_unique, smul_eq_mul, pow_two, Units.val_mul]
  ring

private theorem stableLine_add_neg [Invertible (2 : F)] (u : Fˣ) :
    stableLine u + stableLine (-u) = 0 :=
  classOf_add_opposite (Diagonal.line u)

private theorem stableLine_binary (a b : Fˣ) (h : (a : F) + b ≠ 0) :
    let c := Units.mk0 ((a : F) + b) h
    stableLine a + stableLine b = stableLine c + stableLine (a * b / c) := by
  classical
  let d := (Diagonal.line a).sum (Diagonal.line b)
  let c := Units.mk0 ((a : F) + b) h
  let e := (Diagonal.line c).sum (Diagonal.line (a * b / c))
  change classOf d = classOf e
  let i : Unit ⊕ Unit := .inl ()
  let j : Unit ⊕ Unit := .inr ()
  let w : Unit ⊕ Unit → F := fun k => d.weights k
  have hm : PfTenKNWittBasisMove.movedWeights w i j = fun k => (e.weights k : F) := by
    funext k
    rcases k with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      simp [PfTenKNWittBasisMove.movedWeights, d, e, c, w, i, j, Diagonal.sum,
        Diagonal.line]
  have he := PfTenKNWittBasisMove.binary_move w i j (by decide) h
  rw [hm] at he
  exact classOf_eq_iff.mpr (stableIso_of_isometry he.symm)

open PfTenKNWittPresentation in
private noncomputable def evalFree [Invertible (2 : F)] : Free F →+ StableClass F :=
  (Finsupp.liftAddHom fun u : Fˣ => zmultiplesHom (StableClass F) (stableLine u)).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

open PfTenKNWittPresentation in
@[simp] private theorem evalFree_gen [Invertible (2 : F)] (u : Fˣ) :
    evalFree (gen F u) = stableLine u := by
  change Finsupp.liftAddHom _ (Finsupp.single u 1) = _
  rw [Finsupp.liftAddHom_apply_single]
  exact one_zsmul _

open PfTenKNWittPresentation in
private theorem evalFree_gen_mul_relation [Invertible (2 : F)] (u : Fˣ)
    {r : Free F} (hr : Relations F r) : evalFree (gen F u * r) = 0 := by
  have gen_mul (a b : Fˣ) : gen F a * gen F b = gen F (a * b) := (map_mul _ _ _).symm
  rcases hr with ⟨s, rfl⟩ | rfl | ⟨a, b, h, rfl⟩
  · rw [mul_sub, mul_one, gen_mul, map_sub, evalFree_gen, evalFree_gen,
      stableLine_square_scale, sub_self]
  · rw [mul_add, mul_one, gen_mul, map_add, evalFree_gen, evalFree_gen, mul_neg_one, add_comm]
    exact stableLine_add_neg u
  · let c := Units.mk0 ((a : F) + b) h
    have hu : (↑(u * a) : F) + ↑(u * b) ≠ 0 := by
      rw [Units.val_mul, Units.val_mul, ← mul_add]
      exact mul_ne_zero u.ne_zero h
    have hc : Units.mk0 ((↑(u * a) : F) + ↑(u * b)) hu = u * c := by
      apply Units.ext
      simp [c, mul_add]
    have hquot : (u * a) * (u * b) / (u * c) = u * (a * b / c) := by
      apply Units.ext
      push_cast
      field_simp [u.ne_zero, c.ne_zero]
    have hb := stableLine_binary (u * a) (u * b) hu
    dsimp only at hb
    rw [hc, hquot] at hb
    rw [mul_sub, mul_add, mul_add, gen_mul, gen_mul, gen_mul, gen_mul,
      map_sub, map_add, map_add, evalFree_gen, evalFree_gen, evalFree_gen, evalFree_gen]
    exact sub_eq_zero.mpr hb

open PfTenKNWittPresentation in
private theorem evalFree_mul_relation [Invertible (2 : F)] (x : Free F) {r : Free F}
    (hr : Relations F r) : evalFree (x * r) = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of u => exact evalFree_gen_mul_relation u hr
  | add x y hx hy => simp [add_mul, hx, hy]
  | smul n x hx =>
    change evalFree ((n • x) * r) = 0
    rw [smul_mul_assoc, map_zsmul, hx, smul_zero]

open PfTenKNWittPresentation in
private theorem evalFree_ideal [Invertible (2 : F)] {r : Free F}
    (hr : r ∈ relationIdeal F) : evalFree r = 0 := by
  have aux (r : Free F) (hr : r ∈ relationIdeal F) :
      ∀ x : Free F, evalFree (x * r) = 0 := by
    refine Submodule.span_induction (p := fun r _ => ∀ x : Free F, evalFree (x * r) = 0)
      ?_ ?_ ?_ ?_ hr
    · exact fun r hr x => evalFree_mul_relation x hr
    · intro x; simp
    · intro a b _ _ ha hb x; simp [mul_add, ha x, hb x]
    · intro a b _ hb x
      change evalFree (x * (a * b)) = 0
      rw [← mul_assoc]
      exact hb (x * a)
  simpa using aux r hr 1

open PfTenKNWittPresentation in
/-- Evaluate a presented Witt class as a stable isometry class of diagonal forms. -/
noncomputable def evalWitt [Invertible (2 : F)] : DiagonalWittRing F →+ StableClass F :=
  QuotientAddGroup.lift (relationIdeal F).toAddSubgroup evalFree (fun _ h => evalFree_ideal h)

open PfTenKNWittPresentation in
@[simp] private theorem evalWitt_unitLine [Invertible (2 : F)] (u : Fˣ) :
    evalWitt (unitLine F u) = stableLine u :=
  evalFree_gen u

private theorem classOf_eq_of_reindex {a b : Diagonal F} (e : a.Index ≃ b.Index)
    (h : ∀ i, a.weights i = b.weights (e i)) : classOf a = classOf b := by
  apply classOf_eq_iff.mpr
  apply stableIso_of_isometry
  refine ⟨LinearEquiv.funCongrLeft F F e.symm, ?_⟩
  intro x
  simp only [Diagonal.form, weightedSumSquares_apply]
  change (∑ i : b.Index, (b.weights i : F) • (x (e.symm i) * x (e.symm i))) =
    ∑ i : a.Index, (a.weights i : F) • (x i * x i)
  simpa only [h, Equiv.apply_symm_apply] using
    Equiv.sum_comp e.symm (fun i : a.Index => (a.weights i : F) • (x i * x i))

private theorem classOf_eq_sum (a : Diagonal F) :
    classOf a = ∑ i, stableLine (a.weights i) := by
  classical
  by_cases h : Nonempty a.Index
  · let i := Classical.choice h
    let b : Diagonal F := ⟨{k : a.Index // k ≠ i}, fun k => a.weights k⟩
    let e : Unit ≃ {k : a.Index // k = i} :=
      { toFun := fun _ => ⟨i, rfl⟩
        invFun := fun _ => ()
        left_inv := fun u => by cases u; rfl
        right_inv := fun k => Subtype.ext k.property.symm }
    let f : ((Diagonal.line (a.weights i)).sum b).Index ≃ a.Index :=
      (e.sumCongr (Equiv.refl b.Index)).trans (Equiv.sumCompl fun k => k = i)
    have hf : classOf ((Diagonal.line (a.weights i)).sum b) = classOf a := by
      apply classOf_eq_of_reindex f
      intro k
      cases k <;> rfl
    rw [← hf, classOf_sum, classOf_eq_sum b]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun k => k ≠ i) (fun k => by simp)]
    exact add_comm _ _
  · let : IsEmpty a.Index := not_nonempty_iff.mp h
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact classOf_eq_of_reindex (Equiv.equivOfIsEmpty a.Index Empty) (fun i => isEmptyElim i)
termination_by Fintype.card a.Index
decreasing_by
  classical
  exact Fintype.card_lt_of_injective_of_notMem (b := i) Subtype.val Subtype.val_injective
    (fun ⟨k, hk⟩ => k.property hk)

open PfTenKNWittPresentation PfTenKNWittBasisMove in
theorem evalWitt_diagonalClass [Invertible (2 : F)] (a : Diagonal F) :
    evalWitt (diagonalClass (fun i => (a.weights i : F))) = classOf a := by
  rw [classOf_eq_sum, diagonalClass, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : line F (a.weights i : F) = unitLine F (a.weights i) := by
    simp [line, (a.weights i).ne_zero]
  rw [h, evalWitt_unitLine]

/-- Splitting transfers along equality of stable classes when the source Clifford algebra is simple. -/
theorem clifford_split_of_classOf_eq [Invertible (2 : F)] {a b : Diagonal F}
    [IsSimpleRing (CliffordAlgebra a.form)] (h : classOf a = classOf b)
    (hb : ∃ k, Nonempty (CliffordAlgebra b.form ≃ₐ[F] Matrix (Fin k) (Fin k) F)) :
    ∃ k, Nonempty (CliffordAlgebra a.form ≃ₐ[F] Matrix (Fin k) (Fin k) F) :=
  (classOf_eq_iff.mp h).clifford_split hb

open PfTenKNWittBasisMove in
/-- Equal diagonal Witt classes carry the same splitting implication as stable isometry. -/
theorem clifford_split_of_diagonalClass_eq [Invertible (2 : F)] {a b : Diagonal F}
    [IsSimpleRing (CliffordAlgebra a.form)]
    (h : diagonalClass (fun i => (a.weights i : F)) = diagonalClass (fun i => (b.weights i : F)))
    (hb : ∃ k, Nonempty (CliffordAlgebra b.form ≃ₐ[F] Matrix (Fin k) (Fin k) F)) :
    ∃ k, Nonempty (CliffordAlgebra a.form ≃ₐ[F] Matrix (Fin k) (Fin k) F) := by
  apply clifford_split_of_classOf_eq _ hb
  simpa only [evalWitt_diagonalClass] using congrArg (evalWitt (F := F)) h

section PfisterSums

open PfTenKNWittPresentation PfTenKNWittBasisMove
open PfTenKNWittPfisterGeneration PfTenKNPfisterCliffordSplit

private abbrev PfisterParameters (F : Type*) [Field F] := Fˣ × (Fin 3 → Fˣ)

private theorem scaledPfisterClass_mem_cube (p : PfisterParameters F) :
    scaledPfisterClass F p ∈ fundamental F ^ 3 :=
  (mem_fundamental_pow_iff_scaled_span F 3 _).mpr (Submodule.subset_span ⟨p, rfl⟩)

theorem exists_pfister_sum {x : DiagonalWittRing F} (hx : x ∈ fundamental F ^ 3) :
    ∃ l : List (PfisterParameters F), (l.map (scaledPfisterClass F)).sum = x := by
  let : CommRing (DiagonalWittRing F) := inferInstance
  let S : AddSubgroup (DiagonalWittRing F) :=
    { carrier := {x | ∃ l : List (PfisterParameters F), (l.map (scaledPfisterClass F)).sum = x}
      zero_mem' := ⟨[], rfl⟩
      add_mem' := by
        rintro x y ⟨l, rfl⟩ ⟨m, rfl⟩
        exact ⟨l ++ m, by rw [List.map_append, List.sum_append]⟩
      neg_mem' := by
        rintro x ⟨l, rfl⟩
        refine ⟨l.map (fun p => (-p.1, p.2)), ?_⟩
        induction l with
        | nil => simp
        | cons p l ih =>
          simp only [List.map_cons, List.sum_cons, ih, neg_add]
          have hp : scaledPfisterClass F (-p.1, p.2) = -scaledPfisterClass F p := by
            change unitLine F (-p.1) * pfisterClass F p.2 =
              -(unitLine F p.1 * pfisterClass F p.2)
            have hneg : unitLine F (-p.1) = -unitLine F p.1 := by
              rw [← neg_one_mul p.1, map_mul, unitLine_neg_one, neg_one_mul]
            rw [hneg, neg_mul]
          rw [hp] }
  change x ∈ S
  refine Submodule.span_induction (p := fun y _ => y ∈ S) ?_ S.zero_mem
    (fun _ _ _ _ => S.add_mem) (fun z _ _ h => S.zsmul_mem h z)
    ((mem_fundamental_pow_iff_scaled_span F 3 x).mp hx)
  rintro _ ⟨p, rfl⟩
  exact ⟨[p], by simp⟩

private noncomputable def pfisterDiagonal (p : PfisterParameters F) : Diagonal F :=
  ⟨Fin 3 → Bool, fun s => p.1 * ∏ i, if s i then -p.2 i else 1⟩

private theorem diagonalClass_sum (a b : Diagonal F) :
    diagonalClass (fun i => ((a.sum b).weights i : F)) =
      diagonalClass (fun i => (a.weights i : F)) + diagonalClass (fun i => (b.weights i : F)) := by
  unfold diagonalClass
  change (∑ i : a.Index ⊕ b.Index, line F (Sum.elim a.weights b.weights i : Fˣ)) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- A finite sum of scaled three-fold Pfister classes has an even diagonal
representative with split Clifford algebra. -/
theorem pfister_sum_split [Invertible (2 : F)] (l : List (PfisterParameters F)) :
    ∃ a : Diagonal F, ∃ n : ℕ, Fintype.card a.Index = 2 * n ∧
      diagonalClass (fun i => (a.weights i : F)) = (l.map (scaledPfisterClass F)).sum ∧
      ∃ k, Nonempty (CliffordAlgebra a.form ≃ₐ[F] Matrix (Fin k) (Fin k) F) := by
  classical
  induction l with
  | nil =>
    let p : PfisterParameters F := (1, fun _ => 1)
    refine ⟨pfisterDiagonal p, 4, ?_, ?_, 16, ⟨scaledThreePfisterGeneratorSplit p⟩⟩
    · change Fintype.card (Fin 3 → Bool) = 8
      decide
    change diagonalClass (scaledPfisterWeights F p) = 0
    rw [diagonalClass_scaledPfisterWeights]
    let : CommRing (DiagonalWittRing F) := inferInstance
    simp [p, scaledPfisterClass, pfisterClass, factor]
  | cons p l ih =>
    obtain ⟨a, n, hn, ha, k, ⟨ek⟩⟩ := ih
    have h₃ : diagonalClass (fun i => (a.weights i : F)) ∈ fundamental F ^ 3 := by
      rw [ha]
      clear ha hn ek
      induction l with
      | nil => exact Ideal.zero_mem _
      | cons q l ih =>
        exact Ideal.add_mem _ (scaledPfisterClass_mem_cube q) ih
    have h₂ : diagonalClass (fun i => (a.weights i : F)) ∈ fundamental F ^ 2 :=
      Ideal.pow_le_pow_right (by decide : 2 ≤ 3) h₃
    let b := pfisterDiagonal p
    refine ⟨a.sum b, n + 4, ?_, ?_, 16 * k, ?_⟩
    · change Fintype.card (a.Index ⊕ (Fin 3 → Bool)) = _
      rw [Fintype.card_sum, hn]
      have : Fintype.card (Fin 3 → Bool) = 8 := by decide
      omega
    · rw [diagonalClass_sum, ha, List.map_cons, List.sum_cons]
      change _ + diagonalClass (scaledPfisterWeights F p) = scaledPfisterClass F p + _
      rw [diagonalClass_scaledPfisterWeights, add_comm]
    · let e := PfTenKNCliffordVolume.addScaledThreePfister a.weights n hn h₂ p
      exact ⟨(CliffordAlgebra.equivOfIsometry (sumIso a b)).trans
        (e.trans (ek.mapMatrix.trans ((Matrix.compAlgEquiv _ _ _ _).trans
          (Matrix.reindexAlgEquiv F F (finProdFinEquiv : Fin 16 × Fin k ≃ Fin (16 * k))))))⟩

/-- In particular, a nondegenerate ten-form in the third power of the
fundamental ideal has split full Clifford algebra. -/
theorem rank_ten_clifford_split_of_mem_cube [Invertible (2 : F)] (w : Fin 10 → Fˣ)
    (h : diagonalClass (fun i => (w i : F)) ∈ fundamental F ^ 3) :
    Nonempty (CliffordAlgebra (weightedSumSquares F (fun i => (w i : F))) ≃ₐ[F]
      Matrix (Fin 32) (Fin 32) F) := by
  let a : Diagonal F := ⟨Fin 10, w⟩
  let : IsSimpleRing (CliffordAlgebra a.form) :=
    (PfTenKNHyperbolicClifford.diagonal_clifford_central_simple 5 _
      (fun i => (w i).ne_zero)).2
  obtain ⟨l, hl⟩ := exists_pfister_sum h
  obtain ⟨b, _, _, hb, hs⟩ := pfister_sum_split l
  obtain ⟨k, ⟨e⟩⟩ := clifford_split_of_diagonalClass_eq
    (a := a) (b := b) (hl.symm.trans hb.symm) hs
  have hdim := e.toLinearEquiv.finrank_eq
  rw [PfTenKNHyperbolicClifford.finrank_clifford, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one] at hdim
  change 2 ^ Module.finrank F (Fin 10 → F) = _ at hdim
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hk : k = 32 := Nat.pow_left_injective (by decide : 2 ≠ 0)
    (show k ^ 2 = 32 ^ 2 by rw [pow_two]; exact hdim.symm)
  subst k
  exact ⟨e⟩

/-- The remaining rank-ten isotropy input can be restricted to forms with
square signed discriminant and split full Clifford algebra. -/
theorem rank_ten_not_mem_cube_of_split_isotropy [Invertible (2 : F)] (w : Fin 10 → F)
    (hw : ∀ i, w i ≠ 0)
    (ha : ∀ x : Fin 10 → F, (∑ i, w i * x i ^ 2) = 0 → x = 0)
    (hi : (∃ s : F, s ^ 2 = -(∏ i, w i)) →
      Nonempty (CliffordAlgebra (weightedSumSquares F w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F) →
      ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, w i * x i ^ 2) = 0) :
    diagonalClass w ∉ fundamental F ^ 3 := by
  intro h
  let u (i : Fin 10) := Units.mk0 (w i) (hw i)
  have h₂ : diagonalClass (fun i => (u i : F)) ∈ fundamental F ^ 2 :=
    Ideal.pow_le_pow_right (by decide : 2 ≤ 3) h
  obtain ⟨s, hs⟩ := PfTenKNWittDiscriminant.signed_discriminant_of_mem_sq F u 5
    (by decide) h₂
  have hcoe := congrArg (Units.coeHom F) hs
  simp only [map_mul, map_pow, map_prod, Units.coeHom_apply, Units.val_neg, Units.val_one,
    Units.val_mk0, u] at hcoe
  have hdisc : (s : F) ^ 2 = -(∏ i, w i) := by rw [hcoe]; ring
  obtain ⟨x, hx, hq⟩ := hi ⟨s, hdisc⟩ (rank_ten_clifford_split_of_mem_cube u h)
  exact hx (ha x hq)

end PfisterSums

end PfTenKNStableDiagonal

/-! Pfister's rank-ten isotropy theorem and the rank-ten obstruction in `I³`. -/

namespace PfTenKNRankTenIsotropy

open QuadraticMap CliffordAlgebra PfTenKNWittSplitting PfTenKNSplitSpinor
open PfTenKNFivePairs PfTenKNCliffordVolume PfTenKNStableDiagonal
open PfTenKNWittPresentation PfTenKNWittBasisMove
open scoped Matrix TensorProduct

section AlgClosedIsometry

variable {E : Type*} [Field E] [IsAlgClosed E] [Invertible (2 : E)]

omit [Invertible (2 : E)] in
private theorem exists_sq_eq (c : E) : ∃ r : E, r ^ 2 = c :=
  IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)

private def pairEven (k : Fin 5) : Fin 10 := ⟨2 * k.val, by omega⟩
private def pairOdd (k : Fin 5) : Fin 10 := ⟨2 * k.val + 1, by omega⟩

/-- Over an algebraically closed field of characteristic not two, every
nondegenerate diagonal ten-form is isometric to five hyperbolic planes. -/
noncomputable def diagTenIsoHyperbolic (w : Fin 10 → E) (hw : ∀ i, w i ≠ 0) :
    (weightedSumSquares E w).IsometryEquiv (hyperbolicSum E 5) := by
  classical
  let α : Fin 5 → E := fun k => Classical.choose (exists_sq_eq (w (pairEven k)))
  let β : Fin 5 → E := fun k => Classical.choose (exists_sq_eq (-w (pairOdd k)))
  have hαsq (k : Fin 5) : (α k) ^ 2 = w (pairEven k) :=
    Classical.choose_spec (exists_sq_eq (w (pairEven k)))
  have hβsq (k : Fin 5) : (β k) ^ 2 = -w (pairOdd k) :=
    Classical.choose_spec (exists_sq_eq (-w (pairOdd k)))
  have hα (k : Fin 5) : α k ≠ 0 := by
    intro h
    have := hαsq k
    rw [h, zero_pow (by decide : 2 ≠ 0)] at this
    exact hw (pairEven k) this.symm
  have hβ (k : Fin 5) : β k ≠ 0 := by
    intro h
    have := hβsq k
    rw [h, zero_pow (by decide : 2 ≠ 0)] at this
    exact neg_ne_zero.mpr (hw (pairOdd k)) this.symm
  have h2 : (2 : E) ≠ 0 := Invertible.ne_zero (2 : E)
  let toFun : (Fin 10 → E) → (Fin 5 → E × E) := fun x k =>
    (α k * x (pairEven k) + β k * x (pairOdd k),
     α k * x (pairEven k) - β k * x (pairOdd k))
  let invFun : (Fin 5 → E × E) → (Fin 10 → E) := fun y i =>
    let k : Fin 5 := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then
      ((y k).1 + (y k).2) * (2 * α k)⁻¹
    else
      ((y k).1 - (y k).2) * (2 * β k)⁻¹
  let lin : (Fin 10 → E) ≃ₗ[E] (Fin 5 → E × E) :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun x y => by
        funext k
        ext <;> simp [toFun] <;> ring
      map_smul' := fun c x => by
        funext k
        ext <;> simp [toFun] <;> ring
      left_inv := fun x => by
        funext i
        fin_cases i <;>
          simp [invFun, toFun, pairEven, pairOdd] <;>
          field_simp [h2, hα, hβ] <;> ring
      right_inv := fun y => by
        funext k
        fin_cases k <;>
          ext <;>
          simp [invFun, toFun, pairEven, pairOdd] <;>
          field_simp [h2, hα, hβ] <;> ring }
  refine ⟨lin, fun x => ?_⟩
  change hyperbolicSum E 5 (toFun x) = weightedSumSquares E w x
  simp only [hyperbolicSum, QuadraticMap.pi_apply, hyperbolicPlane_apply,
    weightedSumSquares_apply, smul_eq_mul, toFun]
  have hpair (k : Fin 5) :
      (α k * x (pairEven k) + β k * x (pairOdd k)) *
        (α k * x (pairEven k) - β k * x (pairOdd k)) =
      w (pairEven k) * (x (pairEven k) * x (pairEven k)) +
        w (pairOdd k) * (x (pairOdd k) * x (pairOdd k)) := by
    have h1 := hαsq k
    have h2' := hβsq k
    calc
      _ = (α k) ^ 2 * (x (pairEven k) * x (pairEven k)) -
            (β k) ^ 2 * (x (pairOdd k) * x (pairOdd k)) := by ring
      _ = w (pairEven k) * (x (pairEven k) * x (pairEven k)) -
            (-w (pairOdd k)) * (x (pairOdd k) * x (pairOdd k)) := by rw [h1, h2']
      _ = _ := by ring
  simp_rw [hpair]
  simp [Fin.sum_univ_succ, pairEven, pairOdd]
  ring

end AlgClosedIsometry

section BaseChangeAndSpinor

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private noncomputable def matrixBaseChangeEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (E ⊗[F] Matrix ι ι F) ≃ₐ[E] Matrix ι ι E :=
  AlgEquiv.ofRingEquiv (f := (matrixEquivTensor ι F E).symm.toRingEquiv) (fun a => by
    change (matrixEquivTensor ι F E).symm (a ⊗ₜ[F] (1 : Matrix ι ι F)) =
      algebraMap E (Matrix ι ι E) a
    rw [matrixEquivTensor_apply_symm]
    ext x y
    by_cases h : x = y
    · subst y
      simp [Matrix.algebraMap_matrix_apply]
    · simp [Matrix.algebraMap_matrix_apply, h])

private theorem matrixBaseChangeEquiv_tmul (ι : Type*) [Fintype ι] [DecidableEq ι]
    (a : E) (M : Matrix ι ι F) :
    matrixBaseChangeEquiv (F := F) (E := E) ι (a ⊗ₜ[F] M) = a • M.map (algebraMap F E) := by
  change (matrixEquivTensor ι F E).symm (a ⊗ₜ[F] M) = a • M.map (algebraMap F E)
  rw [matrixEquivTensor_apply_symm]

private theorem matrixBaseChangeEquiv_one_tmul (ι : Type*) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) :
    matrixBaseChangeEquiv (F := F) (E := E) ι ((1 : E) ⊗ₜ[F] M) = M.map (algebraMap F E) := by
  rw [matrixBaseChangeEquiv_tmul, one_smul]

private noncomputable def matrixToEndEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι E ≃ₐ[E] Module.End E (ι → E) :=
  AlgEquiv.ofLinearEquiv Matrix.toLin'
    (by exact Matrix.toLin'_one)
    (fun A B => by
      change Matrix.toLin' (A * B) = Matrix.toLin' A ∘ₗ Matrix.toLin' B
      exact Matrix.toLin'_mul A B)

private noncomputable def extendMatrixPresentation [Invertible (2 : F)]
    (w : Fin 10 → F)
    (e : CliffordAlgebra (weightedSumSquares F w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F) :
    CliffordAlgebra (weightedSumSquares E (fun i => algebraMap F E (w i))) ≃ₐ[E]
      Matrix (Fin 32) (Fin 32) E :=
  (CliffordAlgebra.equivOfIsometry
      (PfTenKNWittBaseChange.baseChangeDiagonal (F := F) (E := E) w)).symm.trans
    ((CliffordAlgebra.equivBaseChange E (weightedSumSquares F w)).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e).trans
        (matrixBaseChangeEquiv (F := F) (E := E) (Fin 32))))

private theorem extendMatrixPresentation_ι_single [Invertible (2 : F)]
    (w : Fin 10 → F)
    (e : CliffordAlgebra (weightedSumSquares F w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F)
    (i : Fin 10) :
    extendMatrixPresentation (E := E) w e
        (ι (weightedSumSquares E (fun j => algebraMap F E (w j))) (Pi.single i 1)) =
      (e (ι (weightedSumSquares F w) (Pi.single i 1))).map (algebraMap F E) := by
  let qF := weightedSumSquares F w
  let qE := weightedSumSquares E (fun j => algebraMap F E (w j))
  let iso := PfTenKNWittBaseChange.baseChangeDiagonal (F := F) (E := E) w
  have hsymm : iso.symm (Pi.single i (1 : E)) = (1 : E) ⊗ₜ[F] Pi.single i (1 : F) := by
    apply iso.injective
    change iso (iso.symm (Pi.single i (1 : E))) = _
    rw [iso.apply_symm_apply]
    change Pi.single i (1 : E) =
      TensorProduct.piScalarRight F E E (Fin 10) ((1 : E) ⊗ₜ[F] Pi.single i (1 : F))
    funext j
    simp [TensorProduct.piScalarRightHom_tmul, Pi.single_apply]
  change matrixBaseChangeEquiv (F := F) (E := E) (Fin 32)
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e
      (CliffordAlgebra.equivBaseChange E qF
        ((CliffordAlgebra.equivOfIsometry iso).symm (ι qE (Pi.single i 1))))) = _
  rw [CliffordAlgebra.equivOfIsometry_symm, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.map_apply_ι]
  change matrixBaseChangeEquiv (F := F) (E := E) (Fin 32)
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e
      (CliffordAlgebra.equivBaseChange E qF
        (ι (QuadraticForm.baseChange E qF) (iso.symm (Pi.single i 1))))) = _
  rw [hsymm]
  have hbc : CliffordAlgebra.equivBaseChange E qF
      (ι (QuadraticForm.baseChange E qF) ((1 : E) ⊗ₜ[F] Pi.single i (1 : F))) =
      (1 : E) ⊗ₜ[F] ι qF (Pi.single i 1) := by
    change CliffordAlgebra.toBaseChange E qF
      (ι (QuadraticForm.baseChange E qF) ((1 : E) ⊗ₜ[F] Pi.single i (1 : F))) = _
    simp [CliffordAlgebra.toBaseChange_ι]
  rw [hbc]
  have hcongr : Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e
      ((1 : E) ⊗ₜ[F] ι qF (Pi.single i 1)) =
      (1 : E) ⊗ₜ[F] e (ι qF (Pi.single i 1)) := rfl
  rw [hcongr, matrixBaseChangeEquiv_one_tmul]

private theorem extendMatrixPresentation_diagonalVolume [Invertible (2 : F)]
    (w : Fin 10 → F)
    (e : CliffordAlgebra (weightedSumSquares F w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F) :
    extendMatrixPresentation (E := E) w e
        (diagonalVolume (fun j => algebraMap F E (w j))) =
      (e (diagonalVolume w)).map (algebraMap F E) := by
  let f := algebraMap F E
  let eE := extendMatrixPresentation (E := E) w e
  let mapMat : Matrix (Fin 32) (Fin 32) F →+* Matrix (Fin 32) (Fin 32) E :=
    RingHom.mapMatrix f
  have hlist (l : List (Fin 10)) :
      eE (l.map (fun i => ι (weightedSumSquares E (fun j => f (w j))) (Pi.single i 1))).prod =
        mapMat (e (l.map (fun i => ι (weightedSumSquares F w) (Pi.single i 1))).prod) := by
    induction l with
    | nil => simp [map_one]
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]
      congr 1
      exact extendMatrixPresentation_ι_single (E := E) w e i
  exact hlist (Finset.univ : Finset (Fin 10)).toList

private theorem scalar_of_commute_all_end {n : ℕ}
    (C : Module.End E (Spinors E n))
    (hcomm : ∀ g : Module.End E (Spinors E n), C * g = g * C) :
    ∃ c : E, C = c • (1 : Module.End E (Spinors E n)) := by
  let b₀ : Fin n → Bool := fun _ => false
  let c : E := C (Pi.single b₀ 1) b₀
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro s
  have hs : s = ∑ t : Fin n → Bool, s t • Pi.single t (1 : E) := by
    funext u
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hs, map_sum]
  simp only [LinearMap.map_smul, LinearMap.smul_apply, Module.End.one_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  let Et : Module.End E (Spinors E n) :=
    { toFun := fun u => u b₀ • Pi.single t (1 : E)
      map_add' := fun u v => by simp [add_smul]
      map_smul' := fun r u => by simp [mul_smul] }
  have hEq := LinearMap.congr_fun (hcomm Et) (Pi.single b₀ 1)
  change C (Et (Pi.single b₀ 1)) = Et (C (Pi.single b₀ 1)) at hEq
  have hCt : C (Pi.single t 1) = c • Pi.single t 1 := by simpa [Et, c] using hEq
  rw [hCt, smul_comm]

private theorem end_commute_cliffordAction {n : ℕ} [Invertible (2 : E)]
    (C : Module.End E (Spinors E n))
    (h : ∀ v : Vectors E n, C * vectorAction n v = vectorAction n v * C) :
    ∀ g : Module.End E (Spinors E n), C * g = g * C := by
  have hcl : ∀ x : CliffordAlgebra (hyperbolicSum E n),
      C * cliffordAction n x = cliffordAction n x * C := by
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      apply LinearMap.ext
      intro s
      simp [Algebra.algebraMap_eq_smul_one]
    | ι v =>
      apply LinearMap.ext
      intro s
      have := LinearMap.congr_fun (h v) s
      change C (action n v s) = action n v (C s) at this
      simpa [cliffordAction_ι] using this
    | mul x y hx hy =>
      rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
    | add x y hx hy =>
      rw [map_add, mul_add, add_mul, hx, hy]
  intro g
  obtain ⟨x, rfl⟩ := (cliffordActionEquiv (F := E) n).surjective g
  exact hcl x

end BaseChangeAndSpinor

section RankTenIsotropy

variable {F : Type*} [Field F] [Invertible (2 : F)]

/-- A nondegenerate ten-form over a field of characteristic not two with square
signed discriminant and split full Clifford algebra is isotropic. -/
theorem rank_ten_isotropic_of_split (w : Fin 10 → F) (hw : ∀ i, w i ≠ 0)
    (hdisc : ∃ s : F, s ^ 2 = -(∏ i, w i))
    (he : Nonempty (CliffordAlgebra (weightedSumSquares F w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F)) :
    ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, w i * x i ^ 2) = 0 := by
  classical
  obtain ⟨s, hs⟩ := hdisc
  obtain ⟨e⟩ := he
  let qF := weightedSumSquares F w
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
    exact neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hw i) hs.symm
  let z : CliffordAlgebra qF := s⁻¹ • diagonalVolume w
  have hzsq : z * z = 1 := by
    have hvol := diagonalVolume_sq w 5 (by decide)
    have hsign : (-1 : F) ^ 5 = -1 := by norm_num
    rw [hsign, neg_one_mul, ← hs] at hvol
    change (s⁻¹ • diagonalVolume w) * (s⁻¹ • diagonalVolume w) = 1
    rw [smul_mul_smul_comm, hvol, Algebra.smul_def, ← map_mul]
    have h1 : s⁻¹ * s⁻¹ * s ^ 2 = 1 := by field_simp [hs0]
    rw [h1, map_one]
  have hzanti (x : Fin 10 → F) : z * ι qF x = -(ι qF x * z) := by
    have ha := diagonalVolume_anti w 5 (by decide) x
    have h1 : diagonalVolume w * ι qF x = -(ι qF x * diagonalVolume w) :=
      eq_neg_of_add_eq_zero_right ha
    change (s⁻¹ • diagonalVolume w) * ι qF x = -(ι qF x * (s⁻¹ • diagonalVolume w))
    rw [smul_mul_assoc, mul_smul_comm, h1, smul_neg]
  let Z : Matrix (Fin 32) (Fin 32) F := e z
  have hZsq : Z * Z = 1 := by
    change e z * e z = 1
    rw [← map_mul, hzsq, map_one]
  have hZne : Z ≠ -1 := by
    intro h
    have hzeq : z = -1 := e.injective (by simpa [Z] using h)
    have hanti0 := hzanti (Pi.single 0 1)
    rw [hzeq, neg_one_mul, mul_neg_one, neg_neg] at hanti0
    have h2ι : (2 : F) • ι qF (Pi.single 0 1) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hanti0.symm
    have hι0 : ι qF (Pi.single 0 1) = 0 :=
      (smul_eq_zero.mp h2ι).resolve_left (Invertible.ne_zero (2 : F))
    have hsq0 : algebraMap F (CliffordAlgebra qF) (w 0) = 0 := by
      have := ι_sq_scalar qF (Pi.single 0 1)
      rw [hι0, zero_mul] at this
      simpa [qF, weightedSumSquares_apply, Pi.single_apply] using this.symm
    have hm0 : algebraMap F (Matrix (Fin 32) (Fin 32) F) (w 0) = 0 := by
      simpa using congrArg e hsq0
    have hw0 : w 0 = 0 := by
      have h00 := congrArg (fun M : Matrix (Fin 32) (Fin 32) F => M 0 0) hm0
      simpa [Matrix.algebraMap_matrix_apply] using h00
    exact hw 0 hw0
  have h1Zne : (1 : Matrix (Fin 32) (Fin 32) F) + Z ≠ 0 := by
    intro h
    exact hZne (eq_neg_of_add_eq_zero_right h)
  have hexrc : ∃ r c : Fin 32, ((1 : Matrix (Fin 32) (Fin 32) F) + Z) r c ≠ 0 := by
    by_contra! hall
    apply h1Zne
    ext r c
    exact hall r c
  obtain ⟨r₀, c₀, hrc⟩ := hexrc
  let v₀ : Fin 32 → F := ((1 : Matrix (Fin 32) (Fin 32) F) + Z) *ᵥ Pi.single c₀ 1
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have hr := congrFun h r₀
    simp only [v₀, Matrix.mulVec_single_one, Pi.zero_apply] at hr
    exact hrc hr
  have hZv₀ : Z *ᵥ v₀ = v₀ := by
    simp only [v₀, Matrix.mulVec_mulVec, mul_add, mul_one, hZsq, add_comm Z 1]
  -- Build the 32 × 10 matrix of vector action on v₀
  let A : Matrix (Fin 32) (Fin 10) F :=
    fun r i => (e (ι qF (Pi.single i 1)) *ᵥ v₀) r
  have hA_apply (x : Fin 10 → F) : A *ᵥ x = e (ι qF x) *ᵥ v₀ := by
    have hx : x = ∑ i : Fin 10, x i • Pi.single i (1 : F) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hιx : ι qF x = ∑ i : Fin 10, x i • ι qF (Pi.single i 1) := by
      conv_lhs => rw [hx]
      simp only [map_sum, LinearMap.map_smul]
    rw [hιx, map_sum]
    funext r
    simp only [Matrix.mulVec, dotProduct, A, Matrix.sum_apply, map_smul,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  -- Extend scalars to the algebraic closure E
  let E := AlgebraicClosure F
  let f : F →+* E := algebraMap F E
  let : Invertible (2 : E) := Invertible.map f (2 : F)
  let wE : Fin 10 → E := fun i => f (w i)
  have hwE : ∀ i, wE i ≠ 0 := fun i => (map_ne_zero f).mpr (hw i)
  let qE := weightedSumSquares E wE
  let eE : CliffordAlgebra qE ≃ₐ[E] Matrix (Fin 32) (Fin 32) E :=
    extendMatrixPresentation (E := E) w e
  let iso : qE.IsometryEquiv (hyperbolicSum E 5) := diagTenIsoHyperbolic wE hwE
  let eH : CliffordAlgebra (hyperbolicSum E 5) ≃ₐ[E] Module.End E (Fin 32 → E) :=
    (CliffordAlgebra.equivOfIsometry iso).symm.trans
      (eE.trans (matrixToEndEquiv (Fin 32)))
  obtain ⟨T, hT⟩ := exists_intertwiner (F := E) 5 eH
  let v₀E : Fin 32 → E := fun r => f (v₀ r)
  let s₀ : Spinors E 5 := T v₀E
  have hs₀ : s₀ ≠ 0 := by
    intro h
    have hv0E : v₀E = 0 := T.injective (by simpa [s₀] using h)
    apply hv₀
    funext r
    exact (map_eq_zero f).mp (congrFun hv0E r)
  -- Transport Z to Spinors E 5
  let ZE : Matrix (Fin 32) (Fin 32) E := Z.map f
  let Z' : Module.End E (Spinors E 5) :=
    T.conjAlgEquiv E (Matrix.toLin' ZE)
  have hZ'sq : Z' * Z' = 1 := by
    rw [← map_mul]
    have hZEsq : ZE * ZE = 1 := by
      change Z.map f * Z.map f = 1
      rw [← Matrix.map_mul, hZsq, Matrix.map_one f (map_zero f) (map_one f)]
    have hlin : Matrix.toLin' ZE * Matrix.toLin' ZE = 1 := by
      change Matrix.toLin' ZE ∘ₗ Matrix.toLin' ZE = 1
      rw [← Matrix.toLin'_mul, hZEsq, Matrix.toLin'_one]
      rfl
    rw [hlin, map_one]
  have hZ's₀ : Z' s₀ = s₀ := by
    change T (ZE *ᵥ T.symm (T v₀E)) = T v₀E
    rw [T.symm_apply_apply]
    congr 1
    funext r
    have hrow := congrFun hZv₀ r
    have := congrArg f hrow
    simpa [ZE, v₀E, Matrix.mulVec, dotProduct, map_sum, map_mul] using this
  have hZE_eq : ZE = eE (f s⁻¹ • diagonalVolume wE) := by
    have h1 : ZE = (e (s⁻¹ • diagonalVolume w)).map f := rfl
    rw [h1, map_smul, map_smul, extendMatrixPresentation_diagonalVolume (E := E) w e]
    ext r c
    simp [Matrix.map_apply, map_mul, f]
  have hZ'anti (v : Vectors E 5) : Z' * vectorAction 5 v = -(vectorAction 5 v * Z') := by
    have hx := diagonalVolume_anti wE 5 (by decide) (iso.symm v)
    have h1 : (f s⁻¹ • diagonalVolume wE) * ι qE (iso.symm v) =
        -(ι qE (iso.symm v) * (f s⁻¹ • diagonalVolume wE)) := by
      have := eq_neg_of_add_eq_zero_right hx
      rw [smul_mul_assoc, mul_smul_comm, this, smul_neg]
    have h2 : ZE * eE (ι qE (iso.symm v)) = -(eE (ι qE (iso.symm v)) * ZE) := by
      rw [hZE_eq, ← map_mul, h1, map_neg, map_mul]
    have h3 : Matrix.toLin' ZE * eH (ι (hyperbolicSum E 5) v) =
        -(eH (ι (hyperbolicSum E 5) v) * Matrix.toLin' ZE) := by
      have heHv : eH (ι (hyperbolicSum E 5) v) = Matrix.toLin' (eE (ι qE (iso.symm v))) := by
        simp only [eH, AlgEquiv.trans_apply, CliffordAlgebra.equivOfIsometry_symm,
          CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
        rfl
      rw [heHv]
      change Matrix.toLin' ZE ∘ₗ Matrix.toLin' (eE (ι qE (iso.symm v))) =
        -(Matrix.toLin' (eE (ι qE (iso.symm v))) ∘ₗ Matrix.toLin' ZE)
      rw [← Matrix.toLin'_mul, h2, map_neg, Matrix.toLin'_mul]
    have h4 : T.conjAlgEquiv E (eH (ι (hyperbolicSum E 5) v)) = vectorAction 5 v := by
      apply LinearMap.ext
      intro s'
      change T (eH (ι (hyperbolicSum E 5) v) (T.symm s')) = action 5 v s'
      rw [hT, T.apply_symm_apply]
    have h5 := congrArg (T.conjAlgEquiv E) h3
    simpa only [map_mul, map_neg, h4, Z'] using h5
  let C : Module.End E (Spinors E 5) := Z' * grading 5
  have hCcomm : ∀ g : Module.End E (Spinors E 5), C * g = g * C := by
    apply end_commute_cliffordAction
    intro v
    have hg : grading 5 * vectorAction 5 v = -(vectorAction 5 v * grading 5) := by
      apply LinearMap.ext
      intro s'
      exact grading_action 5 v s'
    calc
      C * vectorAction 5 v = Z' * (grading 5 * vectorAction 5 v) := mul_assoc _ _ _
      _ = Z' * -(vectorAction 5 v * grading 5) := by rw [hg]
      _ = -(Z' * vectorAction 5 v) * grading 5 := by
        apply LinearMap.ext
        intro s'
        simp [Module.End.mul_apply]
      _ = -(-(vectorAction 5 v * Z')) * grading 5 := by rw [hZ'anti v]
      _ = vectorAction 5 v * C := by rw [neg_neg, mul_assoc]
  obtain ⟨c, hc⟩ := scalar_of_commute_all_end C hCcomm
  have hgg : grading (F := E) 5 * grading (F := E) 5 = 1 := by
    apply LinearMap.ext
    intro s'
    exact grading_involutive 5 s'
  have hZ'eq : Z' = c • grading 5 := by
    calc
      Z' = Z' * (grading 5 * grading 5) := by rw [hgg, mul_one]
      _ = C * grading 5 := (mul_assoc _ _ _).symm
      _ = (c • (1 : Module.End E (Spinors E 5))) * grading 5 := by rw [hc]
      _ = c • grading 5 := by rw [smul_mul_assoc, one_mul]
  have hcsq : c * c = 1 := by
    have h1 : (c * c) • (1 : Module.End E (Spinors E 5)) = 1 := by
      calc
        (c * c) • (1 : Module.End E (Spinors E 5))
            = (c • grading 5) * (c • grading 5) := by
                rw [smul_mul_smul_comm, hgg]
        _ = Z' * Z' := by rw [← hZ'eq]
        _ = 1 := hZ'sq
    have hb := congrFun (LinearMap.congr_fun h1 (Pi.single (fun _ => false) 1)) (fun _ => false)
    simpa using hb
  have hcpm : c = 1 ∨ c = -1 := by
    have h0 : (c - 1) * (c + 1) = 0 := by linear_combination hcsq
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hg₀ : grading 5 s₀ = s₀ ∨ grading 5 s₀ = -s₀ := by
    have hZs : c • grading 5 s₀ = s₀ := by
      simpa [hZ'eq] using hZ's₀
    rcases hcpm with rfl | rfl
    · exact Or.inl (by simpa using hZs)
    · exact Or.inr (by rw [neg_one_smul] at hZs; exact neg_eq_iff_eq_neg.mp hZs)
  -- Apply the five-pair spinor annihilator theorem
  obtain ⟨v, hv, hvs⟩ := exists_annihilator hs₀ hg₀
  let xE : Fin 10 → E := iso.symm v
  have hxE : xE ≠ 0 := by
    intro h
    exact hv (iso.symm.injective (by simpa [xE] using h))
  have hAxE : A.map f *ᵥ xE = 0 := by
    have hAv : eH (ι (hyperbolicSum E 5) v) v₀E = 0 := by
      apply T.injective
      rw [hT, map_zero]
      exact hvs
    have heHv : eE (ι qE xE) *ᵥ v₀E = 0 := by
      simpa [eH, xE, AlgEquiv.trans_apply, CliffordAlgebra.equivOfIsometry_symm,
        CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι,
        matrixToEndEquiv] using hAv
    have hxdecomp : xE = ∑ i : Fin 10, xE i • Pi.single i (1 : E) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hιxE : ι qE xE = ∑ i : Fin 10, xE i • ι qE (Pi.single i 1) := by
      conv_lhs => rw [hxdecomp]
      simp only [map_sum, LinearMap.map_smul]
    rw [← heHv, hιxE, map_sum]
    have hcol (i : Fin 10) (r : Fin 32) :
        (A.map f) r i = (eE (ι qE (Pi.single i 1)) *ᵥ v₀E) r := by
      change f (A r i) = _
      simp only [A, Matrix.mulVec, dotProduct, map_sum, map_mul, v₀E]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact (congrFun (congrFun (extendMatrixPresentation_ι_single (E := E) w e i) r) j).symm
    funext r
    simp only [Matrix.mulVec, dotProduct, hcol, Matrix.sum_apply, map_smul,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    calc
      ∑ i : Fin 10, (eE (ι qE (Pi.single i 1)) r j) * v₀E j * xE i
          = ∑ i : Fin 10, (xE i * (eE (ι qE (Pi.single i 1)) r j)) * v₀E j :=
            Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (∑ i : Fin 10, xE i * (eE (ι qE (Pi.single i 1)) r j)) * v₀E j :=
            (Finset.sum_mul _ _ _).symm
  -- Descend the nonzero kernel vector from E back to F
  obtain ⟨x, hx, hAx⟩ := exists_kernel_vector_of_map f A ⟨xE, hxE, hAxE⟩
  refine ⟨x, hx, ?_⟩
  rw [hA_apply] at hAx
  have hsq : qF x • v₀ = 0 := by
    have h1 := congrArg (fun u => e (ι qF x) *ᵥ u) hAx
    simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← map_mul, ι_sq_scalar] at h1
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec] using h1
  have hqx : qF x = 0 := (smul_eq_zero.mp hsq).resolve_right hv₀
  simpa [qF, weightedSumSquares_apply, pow_two] using hqx

/-- Every anisotropic nondegenerate ten-form over a field of characteristic not
two has diagonal Witt class outside `I³`. -/
theorem rank_ten_not_mem_cube (w : Fin 10 → F) (hw : ∀ i, w i ≠ 0)
    (ha : ∀ x : Fin 10 → F, (∑ i, w i * x i ^ 2) = 0 → x = 0) :
    diagonalClass w ∉ fundamental F ^ 3 :=
  rank_ten_not_mem_cube_of_split_isotropy w hw ha (rank_ten_isotropic_of_split w hw)

end RankTenIsotropy

end PfTenKNRankTenIsotropy

/-!
# Pfister's theorem in the encoding of the u-9 leaf `<X>.H2.R1.H1.R1.H2`

An anisotropic ten-dimensional diagonal form is not Witt-equivalent to a sum of scaled
three-fold Pfister forms. The mathematical content is `rank_ten_not_mem_cube` (proved in the
PfTenKN library through split spinors); this file only translates the explicit encoding
(a linear equivalence carrying hyperbolic planes `x.1 * x.2`) into the presented Witt ring.
-/

namespace PfTenBridge

open QuadraticMap PfTenKNWittPresentation PfTenKNWittBasisMove
  PfTenKNWittPfisterGeneration PfTenKNWittIsometry

/-- The leaf statement, copied verbatim from the Pfister split. -/
def Target : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (b : Fin 10 → K),
    (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
      ¬ ∃ (n r s : ℕ) (cp : Fin n → K) (u : Fin n → Fin 3 → K),
        (∀ k, cp k ≠ 0) ∧ (∀ k j, u k j ≠ 0) ∧
        ∃ e : ((Fin 10 → K) × (Fin r → K × K)) ≃ₗ[K]
            ((Fin n → (Fin 3 → Bool) → K) × (Fin s → K × K)),
          ∀ x, (∑ j, b j * (x.1 j) ^ 2) + ∑ j, (x.2 j).1 * (x.2 j).2 =
            (∑ k, cp k * ∑ v : Fin 3 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
              ∑ j, ((e x).2 j).1 * ((e x).2 j).2

section Hyp

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- Hyperbolic coordinates from diagonal `⟨1, -1⟩` coordinates. -/
def hypFwd (m : ℕ) (y : Fin m × Bool → K) (j : Fin m) : K × K :=
  (y (j, false) + y (j, true), y (j, false) - y (j, true))

/-- Diagonal `⟨1, -1⟩` coordinates from hyperbolic coordinates. -/
noncomputable def hypBwd (m : ℕ) (z : Fin m → K × K) (p : Fin m × Bool) : K :=
  if p.2 then ((z p.1).1 - (z p.1).2) / 2 else ((z p.1).1 + (z p.1).2) / 2

/-- `m` copies of `⟨1, -1⟩` are linearly identified with `m` hyperbolic planes. -/
noncomputable def hypDiag (m : ℕ) : (Fin m × Bool → K) ≃ₗ[K] (Fin m → K × K) where
  toFun := hypFwd m
  invFun := hypBwd m
  left_inv y := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    funext p
    obtain ⟨j, c⟩ := p
    cases c <;> simp only [hypBwd, hypFwd] <;> simp <;> field_simp <;> ring
  right_inv z := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    funext j
    simp only [hypBwd, hypFwd]
    ext <;> simp <;> field_simp <;> ring
  map_add' y y' := by
    funext j
    simp only [hypFwd, Pi.add_apply, Prod.mk_add_mk]
    ext <;> ring
  map_smul' c y := by
    funext j
    simp only [hypFwd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
    ext <;> ring

theorem hypDiag_apply (m : ℕ) (y : Fin m × Bool → K) (j : Fin m) :
    hypDiag m y j = (y (j, false) + y (j, true), y (j, false) - y (j, true)) := rfl

/-- The weights `⟨1, -1⟩` of a hyperbolic plane. -/
def hw (p : Fin m × Bool) : K := if p.2 then -1 else 1

theorem hw_ne_zero (p : Fin m × Bool) : (hw p : K) ≠ 0 := by
  unfold hw; split_ifs <;> simp

theorem hyp_sum (m : ℕ) (y : Fin m × Bool → K) :
    (∑ j, (hypDiag m y j).1 * (hypDiag m y j).2) = ∑ p, hw p * y p ^ 2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hypDiag_apply, hw, Fintype.sum_bool]
  simp only [if_true]
  simp
  ring

end Hyp

theorem pfister_ten : Target := by
  intro K _ _ b hb ⟨n, r, s, cp, u, hcp, hu, e, he⟩
  classical
  letI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  have hb0 : ∀ j, b j ≠ 0 := by
    intro j hj
    have h := hb (Pi.single j 1) (by
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hi; simp [Pi.single_apply, hi]
      · simp)
    have := congrFun h j
    simp at this
  -- diagonal weights on both sides
  let pw : Fin n → (Fin 3 → Bool) → K := fun k v => cp k * ∏ j, if v j then u k j else 1
  let wL : Fin 10 ⊕ (Fin r × Bool) → K := Sum.elim b hw
  let wR : (Fin n × (Fin 3 → Bool)) ⊕ (Fin s × Bool) → K := Sum.elim (fun q => pw q.1 q.2) hw
  have hwL : ∀ i, wL i ≠ 0 := by
    rintro (i | p)
    · exact hb0 i
    · exact hw_ne_zero p
  have hwR : ∀ i, wR i ≠ 0 := by
    rintro (q | p)
    · exact mul_ne_zero (hcp q.1) (Finset.prod_ne_zero_iff.mpr fun j _ => by
        split_ifs
        · exact hu _ _
        · exact one_ne_zero)
    · exact hw_ne_zero p
  let L1 : (Fin 10 ⊕ (Fin r × Bool) → K) ≃ₗ[K] (Fin 10 → K) × (Fin r → K × K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl K _) (hypDiag r))
  let L2 : ((Fin n × (Fin 3 → Bool)) ⊕ (Fin s × Bool) → K) ≃ₗ[K]
      (Fin n → (Fin 3 → Bool) → K) × (Fin s → K × K) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
      (LinearEquiv.prodCongr (LinearEquiv.curry K K _ _) (hypDiag s))
  have hL1 : ∀ y, weightedSumSquares K wL y =
      (∑ j, b j * ((L1 y).1 j) ^ 2) + ∑ j, ((L1 y).2 j).1 * ((L1 y).2 j).2 := by
    intro y
    have h2 : (L1 y).2 = hypDiag r (fun p => y (Sum.inr p)) := rfl
    have h1 : ∀ j, (L1 y).1 j = y (Sum.inl j) := fun j => rfl
    rw [h2, hyp_sum, weightedSumSquares_apply, Fintype.sum_sum_type]
    simp only [h1, wL, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, pow_two]
  have hL2 : ∀ w, weightedSumSquares K wR w =
      (∑ k, cp k * ∑ v : Fin 3 → Bool, (∏ j, if v j then u k j else 1) * ((L2 w).1 k v) ^ 2) +
        ∑ j, ((L2 w).2 j).1 * ((L2 w).2 j).2 := by
    intro w
    have h2 : (L2 w).2 = hypDiag s (fun p => w (Sum.inr p)) := rfl
    have h1 : ∀ k v, (L2 w).1 k v = w (Sum.inl (k, v)) := fun k v => rfl
    rw [h2, hyp_sum, weightedSumSquares_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [h1, wR, pw, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, pow_two, Finset.mul_sum, mul_assoc]
  let E := (L1.trans e).trans L2.symm
  let hiso : (weightedSumSquares K wL).IsometryEquiv (weightedSumSquares K wR) :=
    { toLinearEquiv := E
      map_app' := fun y => by
        change weightedSumSquares K wR (L2.symm (e (L1 y))) = _
        rw [hL2, LinearEquiv.apply_symm_apply, hL1]
        exact (he (L1 y)).symm }
  have hcls := diagonal_class_eq_of_isometry wL wR hwL hwR hiso
  -- the left class is the class of `b`
  have hL : diagonalClass wL = diagonalClass b := by
    simp only [diagonalClass, Fintype.sum_sum_type, wL, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, Fintype.sum_bool, hw, if_true]
    simp only [Bool.false_eq_true, if_false]
    rw [line_neg K 1 one_ne_zero]
    simp
  -- the right class is a sum of scaled Pfister classes
  let pp : Fin n → Kˣ × (Fin 3 → Kˣ) := fun k =>
    (Units.mk0 (cp k) (hcp k), fun j => Units.mk0 (-(u k j)) (neg_ne_zero.mpr (hu k j)))
  have hR : diagonalClass wR = ∑ k, scaledPfisterClass K (pp k) := by
    simp only [diagonalClass, Fintype.sum_sum_type, wR, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, Fintype.sum_bool, hw, if_true]
    simp only [Bool.false_eq_true, if_false]
    rw [line_neg K 1 one_ne_zero, neg_add_cancel, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [← diagonalClass_scaledPfisterWeights]
    simp only [diagonalClass]
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    simp only [scaledPfisterWeights, pp, pw, Units.val_mul, Units.coe_prod, Units.val_mk0]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    split_ifs <;> simp
  have hmem : diagonalClass b ∈ fundamental K ^ 3 := by
    rw [← hL, hcls, hR, mem_fundamental_pow_iff_scaled_span]
    exact Submodule.sum_mem _ (fun k _ => Submodule.subset_span ⟨pp k, rfl⟩)
  exact PfTenKNRankTenIsotropy.rank_ten_not_mem_cube b hb0 hb hmem

end PfTenBridge

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  PfTenBridge.pfister_ten
