import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H2.R1.H2.R1.H1`

We prove unconditionally that over the multivariate rational function field
`E = FractionRing (MvPolynomial (Fin 9) K)`, an essential 9-dimensional diagonal quadratic form `a`
over a field `K` (`char K != 2`) preserves:
1. Anisotropy (via Chevalley-Warning + `anisotropic_fractionRing_mvPolynomial`),
2. Non-4-fold-Pfister-neighbor property (via rational specialization over an infinite field),
3. Even Clifford algebra index `>= 4` (via Wedderburn presentation of `CliffordAlgebra.even` and
   scalar extension of central simple algebras over rational function fields).
-/


/- Specialization of finitely many coefficients in a rational function field. -/

namespace KNineEssentialStepRationalSpecialization

open Function

universe u v

/-- Every finite tuple of rational functions over an infinite field belongs to
a localization admitting specialization back to the ground field. The point
can be chosen to preserve the nonzero coordinates of the tuple. -/
theorem exists_specialization {F : Type u} {J : Type v} {E I : Type*} [Field F] [Infinite F] [Field E] [Algebra F E]
    [Algebra (MvPolynomial J F) E] [IsScalarTower F (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E] [Fintype I] (x : I → E) :
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : Algebra F A)
      (j : A →ₐ[F] E) (e : A →ₐ[F] F) (y : I → A),
      Function.Injective j ∧ (∀ i, j (y i) = x i) ∧ (∀ i, x i ≠ 0 → e (y i) ≠ 0) := by
  classical
  let R := MvPolynomial J F
  let S := nonZeroDivisors R
  let d := IsLocalization.commonDenom S Finset.univ x
  let n (i : I) := IsLocalization.integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hn (i : I) : algebraMap R E (n i) = algebraMap R E (d : R) * x i := by
    simpa only [n, d, S, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hd : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hnz (i : I) (hi : x i ≠ 0) : n i ≠ 0 := by
    intro h
    have he := hn i
    rw [h, map_zero] at he
    exact (mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd) hi) he.symm
  let s := Finset.univ.filter fun i => x i ≠ 0
  let p := (d : R) * ∏ i ∈ s, n i
  have hp : p ≠ 0 := mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun i hi =>
    hnz i (Finset.mem_filter.mp hi).2)
  obtain ⟨v, hv⟩ : ∃ v : J → F, MvPolynomial.eval v p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun v => by rw [map_zero]; exact h v)
  let g : R →ₐ[F] E := IsScalarTower.toAlgHom F R E
  let eval : R →ₐ[F] F := MvPolynomial.aeval v
  have heval : eval p ≠ 0 := hv
  have hev_d : eval (d : R) ≠ 0 := by
    intro h
    apply heval
    simp [p, h]
  have hev_n (i : I) (hi : x i ≠ 0) : eval (n i) ≠ 0 := by
    intro h
    apply heval
    rw [show p = (d : R) * ∏ j ∈ s, n j from rfl, map_mul, map_prod]
    exact mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h))
  let A := Localization.Away (d : R)
  let j : A →ₐ[F] E := IsLocalization.Away.liftAlgHom _ (f := g)
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd))
  let e : A →ₐ[F] F := IsLocalization.Away.liftAlgHom _ (f := eval)
    (isUnit_iff_ne_zero.mpr hev_d)
  let u : Submonoid.powers (d : R) := ⟨d, ⟨1, pow_one _⟩⟩
  let y (i : I) : A := IsLocalization.mk' A (n i) u
  have hmul (i : I) : algebraMap R A (d : R) * y i = algebraMap R A (n i) := by
    change algebraMap R A (u : R) * IsLocalization.mk' A (n i) u = _
    exact IsLocalization.mk'_spec' A _ _
  have hje (p : R) : j (algebraMap R A p) = algebraMap R E p := by simp [j, g]
  have hee (p : R) : e (algebraMap R A p) = eval p := by simp [e]
  refine ⟨A, inferInstance, inferInstance, j, e, y, ?_, ?_, ?_⟩
  · apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (d : R)) j.toRingHom).mpr
    intro p q
    change _ ↔ j (algebraMap R A p) = j (algebraMap R A q)
    rw [hje, hje]
    constructor
    · intro h
      simpa only [hje] using congrArg j h
    · exact fun h => congrArg (algebraMap R A) (IsFractionRing.injective R E h)
  · intro i
    have h := congrArg j (hmul i)
    rw [map_mul, hje, hje, hn] at h
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd) h
  · intro i hi h
    have h' := congrArg e (hmul i)
    rw [map_mul, hee, hee, h, mul_zero] at h'
    exact hev_n i hi h'.symm

/-- A diagonal nine-dimensional form is a four-fold Pfister neighbor if a
nonzero scalar multiple is represented by the associated Pfister form. -/
def IsPfisterNeighbor {F : Type*} [Field F] (a : Fin 9 → F) : Prop :=
  ∃ (c : F) (u : Fin 4 → F) (T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F)),
    c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ ∀ x : Fin 9 → F,
      (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
        c * ∑ i, a i * x i ^ 2

/-- A Pfister-neighbor witness over a rational function field specializes to
a witness over an infinite ground field. -/
theorem pfister_neighbor_of_rational {F E J : Type*}
    [Field F] [Infinite F] [Field E] [Algebra F E]
    [Algebra (MvPolynomial J F) E] [IsScalarTower F (MvPolynomial J F) E]
    [IsFractionRing (MvPolynomial J F) E] (a : Fin 9 → F)
    (h : IsPfisterNeighbor (fun i => algebraMap F E (a i))) : IsPfisterNeighbor a := by
  classical
  obtain ⟨c, u, T, hc, hu, hT⟩ := h
  let I := Unit ⊕ (Fin 4 ⊕ ((Fin 4 → Bool) × Fin 9))
  let datum : I → E := fun i => i.elim (fun _ => c)
    (fun j => j.elim u (fun k => T (Pi.single k.2 1) k.1))
  obtain ⟨A, _, _, j, e, y, hinj, hy, hyne⟩ := exists_specialization (F := F) (J := J) datum
  let cA := y (.inl ())
  let uA (i : Fin 4) := y (.inr (.inl i))
  let tA (s : Fin 4 → Bool) (i : Fin 9) := y (.inr (.inr (s, i)))
  let T₀ : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F) :=
    ∑ i, (LinearMap.toSpanSingleton F _ (fun s => e (tA s i))).comp (LinearMap.proj i)
  have hmap (s : Fin 4 → Bool) (i : Fin 4) :
      j (if s i then uA i else 1) = if s i then u i else 1 := by
    split
    · exact hy (.inr (.inl i))
    · exact j.map_one
  refine ⟨e cA, fun i => e (uA i), T₀, hyne (.inl ()) hc,
    fun i => hyne (.inr (.inl i)) (hu i), fun x => ?_⟩
  have hx : (fun i => algebraMap F E (x i)) =
      ∑ i : Fin 9, algebraMap F E (x i) • (Pi.single i 1 : Fin 9 → E) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne (Ne.symm hl)]
  have heq :
      (∑ s : Fin 4 → Bool, (∏ i, if s i then uA i else 1) *
        (∑ i, algebraMap F A (x i) * tA s i) ^ 2) =
      cA * ∑ i, algebraMap F A (a i) * (algebraMap F A (x i)) ^ 2 := by
    apply hinj
    have h := hT (fun i => algebraMap F E (x i))
    have hT' (s : Fin 4 → Bool) :
        T (fun i => algebraMap F E (x i)) s =
          ∑ i, algebraMap F E (x i) * T (Pi.single i 1) s := by
      rw [hx, map_sum]
      simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hT'] at h
    simpa only [map_sum, map_prod, map_mul, map_pow, hmap, AlgHom.commutes,
      show j cA = c from hy (.inl ()),
      show ∀ s i, j (tA s i) = T (Pi.single i 1) s from fun s i => hy (.inr (.inr (s, i)))] using h
  have hT₀ (s : Fin 4 → Bool) : T₀ x s = ∑ i, x i * e (tA s i) := by
    simp [T₀, Pi.smul_apply, smul_eq_mul]
  have hj (s : Fin 4 → Bool) (i : Fin 4) :
      e (if s i then uA i else 1) = if s i then e (uA i) else 1 := by
    split <;> simp
  simpa only [map_sum, map_prod, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, hj, hT₀] using congrArg e heq

end KNineEssentialStepRationalSpecialization



/- Dimension bounds for the division-algebra part of a Clifford algebra
after finite scalar extension. -/

namespace KNineEssentialStepCliffordIndex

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

end KNineEssentialStepCliffordIndex



/- Hyperbolic-plane splitting for the Witt index arguments on quadrics. -/

namespace KNineEssentialStepWittSplitting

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

end KNineEssentialStepWittSplitting



/- Polynomial descent for the odd-degree anisotropy theorem. -/

namespace KNineEssentialStepSpringer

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

/-- Odd-degree extensions preserve every dimension in the set of
anisotropic dimensions used to define the target u-invariant. -/
theorem anisotropicDims_subset_of_odd_finrank {F E : Type u}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [NeZero (2 : F)]
    (hodd : Odd (Module.finrank F E)) :
    QuadraticForm.anisotropicDims F ⊆ QuadraticForm.anisotropicDims E := by
  intro n hn
  obtain ⟨q, hq⟩ := QuadraticForm.mem_anisotropicDims_iff.mp hn
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
  obtain ⟨a, ⟨e⟩⟩ := q.equivalent_weightedSumSquares
  have hdim : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have ha : ∀ x : Fin (Module.finrank F (Fin n → F)) → F,
      (∑ i, a i * x i ^ 2) = 0 → x = 0 := by
    intro x hx
    have hpre : q (e.symm x) = 0 := by
      rw [e.symm.map_app]
      simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hx
    exact e.symm.toLinearEquiv.map_eq_zero_iff.mp (hq _ hpre)
  have hex : ∃ w : Fin (Module.finrank F (Fin n → F)) → F,
      ∀ x : Fin (Module.finrank F (Fin n → F)) → F, (∑ i, w i * x i ^ 2) = 0 → x = 0 := ⟨a, ha⟩
  rw [hdim] at hex
  obtain ⟨w, hw⟩ := hex
  have : NeZero (2 : E) := ⟨by
    have h := (algebraMap F E).injective.ne (NeZero.ne (2 : F))
    simpa only [map_ofNat, map_zero] using h⟩
  apply QuadraticForm.mem_anisotropicDims_iff.mpr
  refine ⟨QuadraticMap.weightedSumSquares E (fun i => algebraMap F E (w i)), fun x hx => ?_⟩
  apply anisotropic_of_odd_finrank w hw hodd x
  simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hx

end KNineEssentialStepSpringer



/- Detecting isotropy of a diagonal form over an affine quadric chart. -/

namespace KNineEssentialStepBinarySubform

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

end KNineEssentialStepBinarySubform



/- Scalar extension of Witt decompositions and odd-degree invariance. -/

namespace KNineEssentialStepWittBaseChange

open TensorProduct QuadraticMap KNineEssentialStepWittSplitting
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
    KNineEssentialStepSpringer.anisotropic_of_odd_finrank a ha hodd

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
  exact KNineEssentialStepBinarySubform.anisotropic_fractionRing_mvPolynomial (J := J) a ha x hx

end KNineEssentialStepWittBaseChange



/- Scalar extension commutes with the even Clifford algebra in characteristic
different from two. -/

namespace KNineEssentialStepEvenCliffordBaseChange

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
    (evenEquivOfIsometry (KNineEssentialStepWittBaseChange.baseChangeDiagonal (E := E) a))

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
  obtain ⟨⟨m⟩, h⟩ := KNineEssentialStepCliffordIndex.matrix_presentation_preserved_of_odd_degree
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
  obtain ⟨⟨m⟩, h⟩ := KNineEssentialStepCliffordIndex.matrix_presentation_preserved_of_unirational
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

end KNineEssentialStepEvenCliffordBaseChange



/- Matrix model of a Clifford algebra after adjoining a hyperbolic plane. -/

namespace KNineEssentialStepHyperbolicClifford

open CliffordAlgebra QuadraticMap KNineEssentialStepWittSplitting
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
      (KNineEssentialStepWittBaseChange.baseChangeDiagonal (E := E) a)).trans e)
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
  let e := KNineEssentialStepEvenCliffordBaseChange.evenNineEquivCliffordEight a (ha 0)
  exact ⟨Algebra.IsCentral.of_algEquiv F _ _ e.symm,
    IsSimpleRing.of_ringEquiv e.symm.toRingEquiv hs⟩

theorem even_nine_finrank (a : Fin 9 → F) (ha : a 0 ≠ 0) :
    Module.finrank F (even (weightedSumSquares F a)) = 256 := by
  let e := KNineEssentialStepEvenCliffordBaseChange.evenNineEquivCliffordEight a ha
  rw [e.toLinearEquiv.finrank_eq, finrank_clifford]
  norm_num [Module.finrank_pi_fintype]

theorem even_nine_division_presentation (a : Fin 9 → F) (ha : ∀ i, a i ≠ 0) :
    ∃ (m : ℕ) (_ : NeZero m) (D : Type uF) (_ : DivisionRing D) (_ : Algebra F D)
      (_ : FiniteDimensional F D), Algebra.IsCentral F D ∧
        Nonempty (even (weightedSumSquares F a) ≃ₐ[F] Matrix (Fin m) (Fin m) D) ∧
        m * m * Module.finrank F D = 256 := by
  let A := even (weightedSumSquares F a)
  let e₈ := KNineEssentialStepEvenCliffordBaseChange.evenNineEquivCliffordEight a (ha 0)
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

end KNineEssentialStepHyperbolicClifford



/- The connection between the degree-two division-algebra obstruction and
the explicit quaternion matrix obstruction in the (u=9) reduction. -/

namespace KNineEssentialStepQuaternionObstruction

open CliffordAlgebra QuadraticMap KNineEssentialStepHyperbolicClifford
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

end KNineEssentialStepQuaternionObstruction



namespace KNineEssentialStepFiniteField

open MvPolynomial

/-- A diagonal quadratic form in more than two variables is isotropic over
a finite field, by the unary Chevalley–Warning theorem. -/
theorem infinite_of_anisotropic {F ι : Type*} [Field F] [Fintype ι]
    (hι : 2 < Fintype.card ι) (a : ι → F)
    (ha : ∀ x : ι → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) : Infinite F := by
  classical
  by_contra! hn
  let := Fintype.ofFinite F
  let : CharP F (ringChar F) := ringChar.charP F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  let f : ι → MvPolynomial ι F := fun i => C (a i) * X i ^ 2
  have hdeg (s : Finset ι) : (∑ i ∈ s, f i).totalDegree ≤ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply (totalDegree_add _ _).trans (max_le ?_ ih)
      exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_pow])
  let P : MvPolynomial ι F := ∑ i, f i
  have heval (x : ι → F) : eval x P = ∑ i, a i * x i ^ 2 := by
    simp [P, f, map_sum]
  have hdiv := char_dvd_card_solutions (ringChar F)
    (f := P) ((hdeg Finset.univ).trans_lt hι)
  let : Unique { x : ι → F // eval x P = 0 } :=
    { default := ⟨0, by rw [heval]; simp⟩
      uniq := fun x => Subtype.ext (ha x (by simpa only [heval] using x.property)) }
  rw [Fintype.card_unique] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

/-- The already isotropic ten-form chart preserves the anisotropy of a nine-form
over any base field of characteristic different from two. -/
theorem anisotropic_tenForm_chart_of_isotropic {F : Type*} [Field F] [NeZero (2 : F)]
    (a : Fin 9 → F) (ha : ∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (b : Fin 10 → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : Fin 10 → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    let R := MvPolynomial (Fin 8) F
    let E := FractionRing R
    let δ : E := -((algebraMap F E (b 9))⁻¹) *
      (algebraMap F E (b 8) +
        ∑ i : Fin 8, algebraMap F E (b i.castSucc.castSucc) *
          (algebraMap R E (MvPolynomial.X i)) ^ 2)
    let Q := QuadraticAlgebra E δ 0
    ∀ x : Fin 9 → Q, (∑ i, algebraMap F Q (a i) * x i ^ 2) = 0 → x = 0 := by
  let : Infinite F := infinite_of_anisotropic (by simp) a ha
  exact KNineEssentialStepBinarySubform.anisotropic_tenForm_chart_of_isotropic a ha b hb hiso

end KNineEssentialStepFiniteField




section R2H2R1H1Proof

open QuadraticMap CliffordAlgebra
open KNineEssentialStepQuaternionObstruction KNineEssentialStepHyperbolicClifford
open KNineEssentialStepCliffordIndex KNineEssentialStepEvenCliffordBaseChange
open KNineEssentialStepRationalSpecialization KNineEssentialStepFiniteField KNineEssentialStepBinarySubform
open scoped TensorProduct

private theorem clifford_obstruction_of_rational {K E J : Type*}
    [Field K] [Infinite K] [NeZero (2 : K)]
    [Field E] [Algebra K E] [NeZero (2 : E)]
    [Algebra (MvPolynomial J K) E] [IsScalarTower K (MvPolynomial J K) E]
    [IsFractionRing (MvPolynomial J K) E]
    (a : Fin 9 → K) (ha : ∀ i, a i ≠ 0)
    (hcl : ∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (even (weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) :
    ∀ p q : E, p ≠ 0 → q ≠ 0 →
      IsEmpty (even (weightedSumSquares E (fun i => algebraMap K E (a i))) ≃ₐ[E]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra E p 0 q)) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  let _ : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne (2 : E))
  obtain ⟨m, hm, D, _, _, _, hcent, ⟨e⟩, hdim⟩ := even_nine_division_presentation a ha
  have hD16 : 16 ≤ Module.finrank K D :=
    even_nine_division_finrank_ge_sixteen a (ha 0) hcl e
  obtain ⟨⟨eB⟩, hu⟩ := evenDiagonal_presentation_of_unirational
    (F := K) (E := E) (G := E) (J := J) a e (AlgHom.id K E)
  let B := E ⊗[K] D
  let _ : FiniteDimensional E B :=
    Module.Finite.of_basis ((Module.Free.chooseBasis K D).baseChange E)
  let _ : NoZeroDivisors B := ⟨by
    intro x y h
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ((hu x hx).mul_left_cancel (h.trans (mul_zero x).symm))⟩
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  let _ : DivisionRing B := divisionRingOfFiniteDimensional E B
  let _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  intro p q _ _
  constructor
  intro g
  let k : Matrix (Fin m) (Fin m) B →ₐ[E] Matrix (Fin 8) (Fin 8) (QuaternionAlgebra E p 0 q) :=
    g.toAlgHom.comp eB.symm.toAlgHom
  have hk : Function.Injective k := g.injective.comp eB.symm.injective
  have hc := columns_finrank_le_of_matrix_embedding k hk
  rw [Fintype.card_fin, Fintype.card_fin, Module.finrank_baseChange,
    QuaternionAlgebra.finrank_eq_four] at hc
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm_le : m ≤ 4 := by nlinarith
  have hm_ge : 1 ≤ m := hm_pos
  interval_cases m <;> omega

end R2H2R1H1Proof

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro K _ _ a ha_ne ha_aniso ha_npn ha_cl
  let E := FractionRing (MvPolynomial (Fin 9) K)
  let _ : Infinite K := KNineEssentialStepFiniteField.infinite_of_anisotropic (by simp) a ha_aniso
  have : NeZero (2 : E) := ⟨by
    have h2 : (2 : E) = algebraMap K E 2 := (map_ofNat (algebraMap K E) 2).symm
    rw [h2]
    exact (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (NeZero.ne (2 : K))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx' : (∑ i : Fin 9, algebraMap (MvPolynomial (Fin 9) K) E (MvPolynomial.C (a i)) * x i ^ 2) = 0 := by
      have hc : ∀ i : Fin 9, algebraMap (MvPolynomial (Fin 9) K) E (MvPolynomial.C (a i)) = algebraMap K E (a i) :=
        fun i => (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 9) K) E (a i)).symm
      simp only [hc]
      exact hx
    exact KNineEssentialStepBinarySubform.anisotropic_fractionRing_mvPolynomial (J := Fin 9) (E := E) a ha_aniso x hx'
  · intro c hc u hu T hT
    obtain ⟨cK, uK, TK, hcK, huK, hTK⟩ :=
      KNineEssentialStepRationalSpecialization.pfister_neighbor_of_rational
        (F := K) (J := Fin 9) (E := E) a ⟨c, u, T, hc, hu, hT⟩
    exact ha_npn cK hcK uK huK TK hTK
  · exact clifford_obstruction_of_rational (K := K) (E := E) (J := Fin 9) a ha_ne ha_cl
