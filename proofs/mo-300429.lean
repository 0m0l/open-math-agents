import OMAStatements.S_mo_300429

open Module Polynomial TensorProduct KaehlerDifferential

/-!
The proof follows finite chains of field embeddings whose adjacent terms agree
on one of the two intermediate fields. At a chain with minimal relation ideal,
invariance of coefficient relations gives an injective tensor-product map
over their intersection. A derivation can then be lifted to the target field.
Projection to a transcendence basis over each intermediate field transports
membership in the generated space along the chain, and linear retraction
descends this membership to the original field.
-/

namespace DerivationFieldIntersection



theorem irreducible_map_of_relatively_closed {F L : Type} [Field F] [Field L] [Algebra F L]
    (hF : ∀ x : L, IsAlgebraic F x → ∃ a : F, algebraMap F L a = x)
    {p : F[X]} (hp : p.Monic) (hirr : Irreducible p) :
    Irreducible (p.map (algebraMap F L)) := by
  classical
  let f : F →+* L := algebraMap F L
  have hinj := Polynomial.map_injective f f.injective
  have lift (q : L[X]) (hq : q.Monic) (hd : q ∣ p.map f) :
      ∃ r : F[X], r.map f = q := by
    have hcoeff (i : ℕ) : ∃ a : F, f a = q.coeff i :=
      hF _ (Polynomial.isIntegral_coeff_of_dvd p q hp hq hd i).isAlgebraic
    choose a ha using hcoeff
    let r := ∑ i ∈ q.support, monomial i (a i)
    refine ⟨r, ?_⟩
    ext j
    rw [coeff_map]
    simp only [r, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
    by_cases hj : j ∈ q.support
    · simpa only [hj, if_true] using ha j
    · rw [if_neg hj, map_zero, notMem_support_iff.mp hj]
  have hpin := hp.irreducible_iff_natDegree.mp hirr
  refine ((hp.map f).irreducible_iff_natDegree).mpr ⟨fun h => hpin.1 (hinj ?_), ?_⟩
  · simpa only [Polynomial.map_one] using h
  · intro q r hq hr hmul
    obtain ⟨q₀, hq₀⟩ := lift q hq ⟨r, hmul.symm⟩
    obtain ⟨r₀, hr₀⟩ := lift r hr ⟨q, by rw [mul_comm, hmul]⟩
    have hp₀ : q₀ * r₀ = p := hinj (by rw [Polynomial.map_mul, hq₀, hr₀, hmul])
    have hqm : q₀.Monic := by
      unfold Monic
      apply f.injective
      rw [← leadingCoeff_map_of_injective f.injective, hq₀, hq.leadingCoeff, map_one]
    have hrm : r₀.Monic := by
      unfold Monic
      apply f.injective
      rw [← leadingCoeff_map_of_injective f.injective, hr₀, hr.leadingCoeff, map_one]
    have hqdeg : q₀.natDegree = q.natDegree := by
      rw [← hq₀, natDegree_map_eq_of_injective f.injective]
    have hrdeg : r₀.natDegree = r.natDegree := by
      rw [← hr₀, natDegree_map_eq_of_injective f.injective]
    exact (hpin.2 _ _ hqm hrm hp₀).imp (fun h => hqdeg.symm.trans h) (fun h => hrdeg.symm.trans h)

theorem tensor_domain_of_finite_algebraic {F L E : Type} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [CharZero F] [FiniteDimensional F E]
    (hF : ∀ x : L, IsAlgebraic F x → ∃ a : F, algebraMap F L a = x) :
    IsDomain (L ⊗[F] E) := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element F E
  have hA := Algebra.IsAlgebraic.isAlgebraic (R := F) a
  have ha' : Algebra.adjoin F {a} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hA)).mp ha
  let p := minpoly F a
  let equivE : AdjoinRoot p ≃ₐ[F] E :=
    (IsAdjoinRoot.mkOfAdjoinEqTop hA.isIntegral ha').adjoinRootAlgEquiv
  let r : F →+* L ⊗[F] F := Algebra.TensorProduct.includeRight.toRingHom
  let q := p.map r
  let e := Algebra.TensorProduct.rid F L L
  have hcomp : e.toRingHom.comp r = algebraMap F L := by
    ext x
    change e (1 ⊗ₜ[F] x) = algebraMap F L x
    simp [e, Algebra.smul_def]
  have hpm : Irreducible (p.map (algebraMap F L)) :=
    irreducible_map_of_relatively_closed hF (minpoly.monic hA.isIntegral)
      (minpoly.irreducible hA.isIntegral)
  let pL := p.map (algebraMap F L)
  have heq : q.map e.toRingHom = pL := by
    change (p.map r).map e.toRingHom = _
    rw [Polynomial.map_map, hcomp]
  let : Fact (Irreducible pL) := ⟨hpm⟩
  let eqv : L ⊗[F] E ≃+* AdjoinRoot pL :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[F] L) equivE.symm).toRingEquiv.trans
      ((AdjoinRoot.tensorAlgEquiv p q rfl).toRingEquiv.trans
        (AdjoinRoot.mapRingEquiv e.toRingEquiv q pL (by change Associated (q.map e.toRingHom) pL; rw [heq])))
  exact eqv.injective.isDomain eqv.toRingHom


private theorem baseChange_mono_subalgebra {F E : Type} [Field F] [CommRing E] [Algebra F E]
    (L : Type) [CommRing L] [Algebra F L] {A B : Subalgebra F E} (h : A ≤ B) :
    A.baseChange L ≤ B.baseChange L := by
  rintro _ ⟨x, rfl⟩
  refine ⟨Algebra.TensorProduct.map (AlgHom.id F L) (Subalgebra.inclusion h) x, ?_⟩
  change Algebra.TensorProduct.map (AlgHom.id F L) B.val
    (Algebra.TensorProduct.map (AlgHom.id F L) (Subalgebra.inclusion h) x) =
    Algebra.TensorProduct.map (AlgHom.id F L) A.val x
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  rfl

theorem tensor_domain_of_algebraic {F L E : Type} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [CharZero F] [Algebra.IsAlgebraic F E]
    (hF : ∀ x : L, IsAlgebraic F x → ∃ a : F, algebraMap F L a = x) :
    IsDomain (L ⊗[F] E) := by
  let : NoZeroDivisors (L ⊗[F] E) := ⟨by
    intro x y hxy
    obtain ⟨A, hA, hx⟩ := exists_fg_and_mem_baseChange x
    obtain ⟨B, hB, hy⟩ := exists_fg_and_mem_baseChange y
    obtain ⟨s, hs, hAB⟩ := Subalgebra.fg_def.mp (hA.sup hB)
    let A' := IntermediateField.adjoin F s
    have h' : A'.toSubalgebra = A ⊔ B :=
      (IntermediateField.adjoin_toSubalgebra s).trans hAB
    have hx' : x ∈ A'.toSubalgebra.baseChange L :=
      baseChange_mono_subalgebra L (h'.symm ▸ le_sup_left) hx
    have hy' : y ∈ A'.toSubalgebra.baseChange L :=
      baseChange_mono_subalgebra L (h'.symm ▸ le_sup_right) hy
    obtain ⟨x', rfl⟩ := hx'
    obtain ⟨y', rfl⟩ := hy'
    let : Finite s := hs
    let : FiniteDimensional F A' :=
      IntermediateField.finiteDimensional_adjoin (fun a _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) a).isIntegral)
    let : IsDomain (L ⊗[F] A') := tensor_domain_of_finite_algebraic hF
    let k : L ⊗[F] A' →ₐ[F] L ⊗[F] E :=
      Algebra.TensorProduct.map (AlgHom.id F L) A'.val
    have hk : Function.Injective k :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    change k x' * k y' = 0 at hxy
    have hxy' : x' * y' = 0 := hk (by rw [map_mul, hxy, map_zero])
    change k x' = 0 ∨ k y' = 0
    exact (mul_eq_zero.mp hxy').imp (fun h => by rw [h, map_zero])
      (fun h => by rw [h, map_zero])⟩
  exact NoZeroDivisors.to_isDomain _



private theorem exists_closed_field_point {F A : Type} [Field F] [IsAlgClosed F]
    [CommRing A] [Nontrivial A] [Algebra F A] [Algebra.FiniteType F A] :
    Nonempty (A →ₐ[F] F) := by
  obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
  let : m.IsMaximal := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite F (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing F (A ⧸ m)
  let φ : (A ⧸ m) →ₐ[F] F := IsAlgClosed.lift
  exact ⟨φ.comp (Ideal.Quotient.mkₐ F m)⟩

private noncomputable def tensorCoeff {F L ι A : Type} [Field F] [CommRing L] [Algebra F L]
    (b : Basis ι F L) [CommRing A] [Algebra F A] (z : L ⊗[F] A) (i : ι) : A :=
  (b.baseChange A).repr (Algebra.TensorProduct.comm F L A z) i

private theorem tensorCoeff_map {F L ι A B : Type} [Field F] [CommRing L] [Algebra F L]
    (b : Basis ι F L) [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) (x : L ⊗[F] A) (i : ι) :
    tensorCoeff b (Algebra.TensorProduct.map (AlgHom.id F L) f x) i =
      f (tensorCoeff b x i) := by
  induction x with
  | zero => simp [tensorCoeff]
  | tmul l a => simp [tensorCoeff, Algebra.smul_def]
  | add x y hx hy =>
    simp only [tensorCoeff, map_add, Finsupp.add_apply] at hx hy ⊢
    rw [hx, hy]

private theorem exists_tensorCoeff_ne_zero {F L ι A : Type} [Field F] [CommRing L] [Algebra F L]
    (b : Basis ι F L) [CommRing A] [Algebra F A] (x : L ⊗[F] A) (hx : x ≠ 0) :
    ∃ i, tensorCoeff b x i ≠ 0 := by
  by_contra! h
  apply hx
  apply (Algebra.TensorProduct.comm F L A).injective
  apply (b.baseChange A).repr.injective
  ext i
  simpa only [tensorCoeff, map_zero, Finsupp.zero_apply] using h i

theorem tensor_domain_of_algClosed {F L E : Type} [Field F] [IsAlgClosed F]
    [CommRing L] [IsDomain L] [Field E] [Algebra F L] [Algebra F E] :
    IsDomain (L ⊗[F] E) := by
  classical
  let b := Basis.ofVectorSpace F L
  let : NoZeroDivisors (L ⊗[F] E) := ⟨by
    intro x y hxy
    by_contra! hn
    obtain ⟨Dx, hDx, hx⟩ := exists_fg_and_mem_baseChange x
    obtain ⟨Dy, hDy, hy⟩ := exists_fg_and_mem_baseChange y
    let C := Dx ⊔ Dy
    have hC : C.FG := hDx.sup hDy
    have hx' : x ∈ C.baseChange L := baseChange_mono_subalgebra L le_sup_left hx
    have hy' : y ∈ C.baseChange L := baseChange_mono_subalgebra L le_sup_right hy
    let kc := Algebra.TensorProduct.map (AlgHom.id F L) C.val
    obtain ⟨x0, hx0⟩ := hx'
    obtain ⟨y0, hy0⟩ := hy'
    change kc x0 = x at hx0
    change kc y0 = y at hy0
    have hx0n : x0 ≠ 0 := fun h => hn.1 (hx0.symm.trans (by rw [h, map_zero]))
    have hy0n : y0 ≠ 0 := fun h => hn.2 (hy0.symm.trans (by rw [h, map_zero]))
    obtain ⟨i, hi⟩ := exists_tensorCoeff_ne_zero b x0 hx0n
    obtain ⟨j, hj⟩ := exists_tensorCoeff_ne_zero b y0 hy0n
    let u := tensorCoeff b x0 i
    let v := tensorCoeff b y0 j
    let T : Finset E := {(u : E)⁻¹, (v : E)⁻¹}
    let A := C ⊔ Algebra.adjoin F (T : Set E)
    have hA : A.FG := hC.sup (Subalgebra.fg_adjoin_finset T)
    let : Algebra.FiniteType F A := (Subalgebra.fg_iff_finiteType A).mp hA
    obtain ⟨φ⟩ := exists_closed_field_point (F := F) (A := A)
    let incl : C →ₐ[F] A := Subalgebra.inclusion le_sup_left
    let kA := Algebra.TensorProduct.map (AlgHom.id F L) A.val
    let inclT := Algebra.TensorProduct.map (AlgHom.id F L) incl
    let φT := Algebra.TensorProduct.map (AlgHom.id F L) φ
    have hxA0 : kA (inclT x0) = x := by
      change (kA.comp inclT) x0 = x
      rw [show kA.comp inclT = kc from by
        unfold kA inclT kc
        rw [← Algebra.TensorProduct.map_comp]
        rfl]
      exact hx0
    have hyA0 : kA (inclT y0) = y := by
      change (kA.comp inclT) y0 = y
      rw [show kA.comp inclT = kc from by
        unfold kA inclT kc
        rw [← Algebra.TensorProduct.map_comp]
        rfl]
      exact hy0
    have hk : Function.Injective kA :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    have hprod : inclT x0 * inclT y0 = 0 := hk (by rw [map_mul, hxA0, hyA0, hxy, map_zero])
    have retains (z : L ⊗[F] C) (k : _) (hz : tensorCoeff b z k ≠ 0)
        (hm : (C.val (tensorCoeff b z k))⁻¹ ∈ A) : φT (inclT z) ≠ 0 := by
      intro h
      have hc := congrArg (fun t => tensorCoeff b t k) h
      change tensorCoeff b (Algebra.TensorProduct.map (AlgHom.id F L) φ
        (Algebra.TensorProduct.map (AlgHom.id F L) incl z)) k = _ at hc
      rw [tensorCoeff_map, tensorCoeff_map] at hc
      have hc' : φ (incl (tensorCoeff b z k)) = 0 := by simpa [tensorCoeff] using hc
      let inv : A := ⟨_, hm⟩
      have he : incl (tensorCoeff b z k) * inv = 1 := by
        apply Subtype.ext
        change C.val (tensorCoeff b z k) * (C.val (tensorCoeff b z k))⁻¹ = 1
        exact mul_inv_cancel₀ (fun h => hz (Subtype.ext h))
      have he' := congrArg φ he
      rw [map_mul, hc', zero_mul, map_one] at he'
      exact zero_ne_one he'
    have hTA : Algebra.adjoin F (T : Set E) ≤ A := le_sup_right
    have hu : (u : E)⁻¹ ∈ A := hTA (Algebra.subset_adjoin (by simp [T]))
    have hv : (v : E)⁻¹ ∈ A := hTA (Algebra.subset_adjoin (by simp [T]))
    let e := Algebra.TensorProduct.rid F L L
    have hd : IsDomain (L ⊗[F] F) := e.injective.isDomain e.toRingHom
    have last := congrArg φT hprod
    rw [map_mul, map_zero] at last
    exact (mul_ne_zero (retains x0 i hi hu) (retains y0 j hj hv)) last⟩
  exact NoZeroDivisors.to_isDomain _


theorem tensor_domain_of_relatively_closed {F L E : Type} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [CharZero F]
    (hF : ∀ x : L, IsAlgebraic F x → ∃ a : F, algebraMap F L a = x) :
    IsDomain (L ⊗[F] E) := by
  let C := AlgebraicClosure F
  let H := AlgebraicClosure E
  let j : C →ₐ[F] H := IsAlgClosed.lift
  let : Algebra C H := j.toRingHom.toAlgebra
  let : IsScalarTower F C H := IsScalarTower.of_algebraMap_eq (fun a => (j.commutes a).symm)
  let : IsDomain (L ⊗[F] C) := tensor_domain_of_algebraic hF
  let c := Algebra.TensorProduct.comm F C L
  let : IsDomain (C ⊗[F] L) := c.injective.isDomain c.toRingHom
  let : IsDomain ((C ⊗[F] L) ⊗[C] H) := tensor_domain_of_algClosed
  let assoc := Algebra.TensorProduct.cancelBaseChange F C H H L
  let e := (Algebra.TensorProduct.comm F L H).toRingEquiv.trans
    (assoc.symm.toRingEquiv.trans (Algebra.TensorProduct.comm C H (C ⊗[F] L)).toRingEquiv)
  let : IsDomain (L ⊗[F] H) := e.injective.isDomain e.toRingHom
  let f : L ⊗[F] E →ₐ[F] L ⊗[F] H :=
    Algebra.TensorProduct.map (AlgHom.id F L) (IsScalarTower.toAlgHom F E H)
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (IsScalarTower.toAlgHom F E H).injective
  exact hf.isDomain f.toRingHom




theorem domain_tensor_fraction {F N R : Type} [Field F] [Field N] [CommRing R] [IsDomain R]
    [Algebra F N] [Algebra F R] [IsDomain (N ⊗[F] R)] :
    IsDomain (N ⊗[F] FractionRing R) := by
  let B := FractionRing R
  let j := IsScalarTower.toAlgHom F R B
  let f : N ⊗[F] R →ₐ[N] N ⊗[F] B :=
    Algebra.TensorProduct.map (AlgHom.id N N) j
  let : Algebra (N ⊗[F] R) (N ⊗[F] B) := f.toRingHom.toAlgebra
  let : IsScalarTower N (N ⊗[F] R) (N ⊗[F] B) :=
    IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  let i : R →ₐ[F] N ⊗[F] R := Algebra.TensorProduct.includeRight
  let i' : B →ₐ[F] N ⊗[F] B := Algebra.TensorProduct.includeRight
  have h : f.toRingHom.comp i.toRingHom = i'.toRingHom.comp (algebraMap R B) := by
    ext r
    change f (1 ⊗ₜ[F] r) = 1 ⊗ₜ[F] algebraMap R B r
    simp [f, j]
  let : IsLocalization ((nonZeroDivisors R).map i) (N ⊗[F] B) :=
    IsLocalization.tensorProduct_tensorProduct_right F N (nonZeroDivisors R) B h
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (R := N ⊗[F] R)
    (M := (nonZeroDivisors R).map i) (N ⊗[F] B)
  rintro _ ⟨z, hz, rfl⟩
  have hi : Function.Injective i :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F N).injective
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (map_ne_zero_iff i hi |>.mpr (nonZeroDivisors.ne_zero hz))


def GeometricallyDomain (F A : Type) [Field F] [CommRing A] [Algebra F A] : Prop :=
  ∀ (S : Type) [Field S] [Algebra F S], IsDomain (S ⊗[F] A)

theorem domain_tensor_geometricallyDomain {F R A : Type} [Field F] [CommRing R] [IsDomain R]
    [CommRing A] [Algebra F R] [Algebra F A] (hA : GeometricallyDomain F A) :
    IsDomain (R ⊗[F] A) := by
  let B := FractionRing R
  let j : R →ₐ[F] B := IsScalarTower.toAlgHom F R B
  let : IsDomain (B ⊗[F] A) := hA B
  let f : R ⊗[F] A →ₐ[F] B ⊗[F] A := Algebra.TensorProduct.map j (AlgHom.id F A)
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective R B)
  exact hf.isDomain f.toRingHom

theorem geometricallyDomain_baseChange {F E A : Type} [Field F] [Field E] [CommRing A]
    [Algebra F E] [Algebra F A] (hA : GeometricallyDomain F A) :
    GeometricallyDomain E (E ⊗[F] A) := by
  intro S _ _
  let : Algebra F S := ((algebraMap E S).comp (algebraMap F E)).toAlgebra
  let : IsScalarTower F E S := IsScalarTower.of_algebraMap_eq' rfl
  let : IsDomain (S ⊗[F] A) := hA S
  let e := Algebra.TensorProduct.cancelBaseChange F E S S A
  exact e.injective.isDomain e.toRingHom

theorem geometricallyDomain_fraction {F R : Type} [Field F] [CommRing R] [IsDomain R]
    [Algebra F R] (hR : GeometricallyDomain F R) :
    GeometricallyDomain F (FractionRing R) := by
  intro S _ _
  let : IsDomain (S ⊗[F] R) := hR S
  exact domain_tensor_fraction

theorem geometricallyDomain_tower {F M A : Type} [Field F] [Field M] [CommRing A]
    [Algebra F M] [Algebra M A] [Algebra F A] [IsScalarTower F M A]
    (hM : GeometricallyDomain F M) (hA : GeometricallyDomain M A) :
    GeometricallyDomain F A := by
  intro S _ _
  let c := Algebra.TensorProduct.comm F M S
  let : IsDomain (S ⊗[F] M) := hM S
  let : IsDomain (M ⊗[F] S) := c.injective.isDomain c.toRingHom
  let : IsDomain ((M ⊗[F] S) ⊗[M] A) := domain_tensor_geometricallyDomain hA
  let e := (Algebra.TensorProduct.comm F S A).toRingEquiv.trans
    ((Algebra.TensorProduct.cancelBaseChange F M A A S).symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm M A (M ⊗[F] S)).toRingEquiv)
  exact e.injective.isDomain e.toRingHom



theorem minimal_prime_of_nonempty {L ι : Type} [Field L] [Finite ι]
    (s : Set (Ideal (MvPolynomial ι L))) (hs : s.Nonempty)
    (prime : ∀ I ∈ s, Ideal.IsPrime I) :
    ∃ J ∈ s, ∀ I ∈ s, I ≤ J → I = J := by
  classical
  let p := fun n : ℕ => ∃ I ∈ s, I.height.toNat = n
  have ex : ∃ n, p n := by
    obtain ⟨I, hI⟩ := hs
    exact ⟨I.height.toNat, I, hI, rfl⟩
  have finiteHeight (I : Ideal (MvPolynomial ι L)) (hi : I ∈ s) : I.height < ⊤ := by
    let : I.IsPrime := prime I hi
    have hr : ringKrullDim (MvPolynomial ι L) < ⊤ := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
    exact WithBot.coe_lt_coe.mp (Ideal.height_le_ringKrullDim_of_isPrime.trans_lt hr)
  obtain ⟨J, hJ, hj⟩ := Nat.find_spec ex
  refine ⟨J, hJ, fun I hI hIJ => ?_⟩
  apply eq_of_le_of_not_lt hIJ
  intro hh
  let : I.IsPrime := prime I hI
  let : J.IsPrime := prime J hJ
  have hstrict := Ideal.height_strict_mono_of_isPrime_of_isPrime hh
  have hjI : J.height.toNat ≤ I.height.toNat :=
    hj.trans_le (Nat.find_min' ex ⟨I, hI, rfl⟩)
  have hle : I.height < J.height := hstrict
  rw [← ENat.natCast_toNat (ne_of_lt (finiteHeight I hI)),
    ← ENat.natCast_toNat (ne_of_lt (finiteHeight J hJ))] at hle
  exact (not_lt_of_ge hjI) (ENat.natCast_lt_natCast.mp hle)



section LieSpan

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private def vanishing (F : IntermediateField K L) : Set (Derivation K L L) :=
  {D | ∀ x ∈ F, D x = 0}

private def generated (F G : IntermediateField K L) : LieSubalgebra K (Derivation K L L) :=
  LieSubalgebra.lieSpan K (Derivation K L L) (vanishing F ∪ vanishing G)

private theorem smul_commutator (a : L) (D E : Derivation K L L) :
    a • ⁅D, E⁆ = ⁅a • D, E⁆ + E a • D := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.add_apply,
    smul_eq_mul, Derivation.leibniz]
  ring

theorem generated_smul_mem (F G : IntermediateField K L)
    {D : Derivation K L L} (hD : D ∈ generated F G) (a : L) :
    a • D ∈ generated F G := by
  let S := generated F G
  have membership : ∀ (D : Derivation K L L), D ∈ S → ∀ a : L, a • D ∈ S := by
    intro D hD
    induction hD using LieSubalgebra.lieSpan_induction with
    | mem D h =>
      intro c
      apply LieSubalgebra.subset_lieSpan
      rcases h with h | h
      · exact Or.inl fun x hx => by simp [Derivation.smul_apply, h x hx]
      · exact Or.inr fun x hx => by simp [Derivation.smul_apply, h x hx]
    | zero =>
      intro c
      simpa only [smul_zero] using S.zero_mem
    | add D E _ _ hD hE =>
      intro c
      rw [smul_add]
      exact S.add_mem (hD c) (hE c)
    | smul c D _ hD =>
      intro b
      rw [smul_comm b c D]
      exact S.smul_mem c (hD b)
    | lie D E _ hE hD _ =>
      intro b
      rw [smul_commutator]
      exact S.add_mem (S.lie_mem (hD b) hE) (hD (E b))
  exact membership D hD a

theorem generated_subset_intersection (F G : IntermediateField K L) :
    (generated F G : Set (Derivation K L L)) ⊆ vanishing (F ⊓ G) := by
  let A : LieSubalgebra K (Derivation K L L) :=
    { carrier := vanishing (F ⊓ G)
      add_mem' := fun hD hE x hx => by simp [Derivation.add_apply, hD x hx, hE x hx]
      zero_mem' := fun x _ => by simp
      smul_mem' := fun a {_} hD x hx => by simp [Derivation.smul_apply, hD x hx]
      lie_mem' := fun hD hE x hx => by
        simp [Derivation.commutator_apply, hD x hx, hE x hx] }
  have hle : generated F G ≤ A := by
    apply LieSubalgebra.lieSpan_le.mpr
    intro D h
    change D ∈ vanishing F ∪ vanishing G at h
    change ∀ x ∈ F ⊓ G, D x = 0
    intro x hx
    rcases h with hF | hG
    · exact hF x hx.1
    · exact hG x hx.2
  exact hle


end LieSpan

section Differentials

variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F]

theorem exists_differential_basis {ι : Type} {x : ι → E} (h : IsTranscendenceBasis F x) :
    ∃ b : Basis ι E Ω[E⁄F], ∀ i, b i = D F E (x i) := by
  let P := MvPolynomial ι F
  let Q := FractionRing P
  let T := IntermediateField.adjoin F (Set.range x)
  let e : Q ≃ₐ[F] T := h.1.aevalEquivField
  let : Algebra P T := (e.toRingHom.comp (algebraMap P Q)).toAlgebra
  let : Algebra P E := ((algebraMap T E).comp (algebraMap P T)).toAlgebra
  let e' : Q ≃ₐ[P] T := { e.toRingEquiv with commutes' := fun _ => rfl }
  let : IsFractionRing P T := IsFractionRing.of_algEquiv e'
  let : IsScalarTower P T E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F P E := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap F E a = algebraMap T E (e (algebraMap P Q (algebraMap F P a)))
    rw [← IsScalarTower.algebraMap_apply F P Q a, e.commutes,
      ← IsScalarTower.algebraMap_apply F T E a]
  let : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  let : Algebra.IsAlgebraic T E := h.isAlgebraic_field
  let : Algebra.FormallyEtale P T := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let : Algebra.FormallyEtale T E := Algebra.FormallyEtale.of_isSeparable T E
  let : Algebra.FormallyEtale P E := Algebra.FormallyEtale.comp P T E
  let b := ((mvPolynomialBasis F ι).baseChange E).map
    (tensorKaehlerEquivOfFormallyEtale F P E)
  refine ⟨b, fun i => ?_⟩
  have he : algebraMap P E (MvPolynomial.X i) = x i := by
    change ((e (algebraMap P Q (MvPolynomial.X i)) : T) : E) = x i
    rw [h.1.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  simp only [b, Basis.map_apply, Basis.baseChange_apply, mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply]
  change mapBaseChange F P E (1 ⊗ₜ[P] D F P (MvPolynomial.X i)) = _
  rw [mapBaseChange_tmul, one_smul, map_D, he]

theorem exists_derivation_of_transcendental {x : E} (hx : Transcendental F x) :
    ∃ d : Derivation F E E, d x = 1 := by
  let j : ({x} : Set E) := ⟨x, by simp⟩
  have hsingle : AlgebraicIndepOn F id ({x} : Set E) := by
    change AlgebraicIndependent F (fun a : ({x} : Set E) => (a : E))
    exact (algebraicIndependent_singleton_iff j).mpr hx
  obtain ⟨s, hsub, hs⟩ := exists_isTranscendenceBasis_superset hsingle
  obtain ⟨b, hb⟩ := exists_differential_basis hs
  let i : s := ⟨x, hsub (by simp)⟩
  refine ⟨linearMapEquivDerivation F E (b.coord i), ?_⟩
  change b.coord i (D F E (i : E)) = 1
  rw [← hb i]
  simp

end Differentials

section PivotBasis

theorem exists_pivot_basis {L ι : Type} [Field L] [Finite ι]
    (V : Submodule L (ι → L)) :
    ∃ (s : Set ι) (b : Basis s L V), ∀ (v : V) (i : s), b.repr v i = (v : ι → L) i := by
  classical
  let eval (i : ι) : Dual L V := (LinearMap.proj i).comp V.subtype
  have hspan : Submodule.span L (Set.range eval) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra! h
    apply hv
    apply Subtype.ext
    funext i
    exact h (eval i) ⟨i, rfl⟩
  obtain ⟨s, hi, hs⟩ := exists_maximal_linearIndepOn L eval
  have hrange : Set.range (fun i : s => eval i) = eval '' s := by
    ext d
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have htop : ⊤ ≤ Submodule.span L (Set.range (fun i : s => eval i)) := by
    rw [← hspan, hrange]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hm : i ∈ s
    · exact Submodule.subset_span ⟨i, hm, rfl⟩
    · obtain ⟨a, ha, h⟩ := hs i hm
      have h' := (Submodule.span L (eval '' s)).smul_mem a⁻¹ h
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h'
  let c : Basis s L (Dual L V) := Basis.mk hi htop
  have hc (i : s) : c i = eval i := Basis.mk_apply hi htop i
  let b : Basis s L V := c.dualBasis.map (Module.evalEquiv L V).symm
  refine ⟨s, b, fun v i => ?_⟩
  show b.repr v i = eval i v
  rw [← hc]
  simp [b]

theorem exists_fixed_pivot_basis {K L ι η : Type} [Field K] [Field L] [Algebra K L] [Finite ι]
    (V : Submodule L (ι → L)) (T : IntermediateField K L)
    (E : η → Derivation K L L)
    (hV : ∀ e (v : V), (fun j => E e ((v : ι → L) j)) ∈ V)
    (hT : ∀ x, (∀ e, E e x = 0) → x ∈ T) :
    ∃ (s : Set ι) (b : Basis s L V), ∀ (i : s) (j : ι), ((b i : V) : ι → L) j ∈ T := by
  classical
  obtain ⟨s, b, hb⟩ := exists_pivot_basis V
  refine ⟨s, b, fun i j => hT _ (fun e => ?_)⟩
  let dv : V := ⟨fun k => E e (((b i : V) : ι → L) k), hV e (b i)⟩
  have hd : dv = 0 := by
    apply b.repr.injective
    ext k
    rw [hb dv k, map_zero, Finsupp.zero_apply]
    change E e (((b i : V) : ι → L) k) = 0
    rw [← hb (b i) k, b.repr_self]
    by_cases h : i = k
    · subst k
      simp
    · simp [h]
  exact congrArg (fun v : V => (v : ι → L) j) hd


end PivotBasis

section ImageDescent

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]

theorem fixed_field_eq_of_relatively_closed (F : IntermediateField K L)
    (hF : ∀ x : L, IsAlgebraic F x → x ∈ F) (x : L) :
    (∀ (d : Derivation K L L), d ∈ vanishing F → d x = 0) ↔ x ∈ F := by
  refine ⟨fun h => ?_, fun hx d hd => hd x hx⟩
  by_contra hx
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ht : Transcendental F x := fun ha => hx (hF x ha)
  obtain ⟨d, hd⟩ := exists_derivation_of_transcendental ht
  let dK := d.restrictScalars K
  have hmem : dK ∈ vanishing F := by
    intro y hy
    exact d.map_algebraMap (⟨y, hy⟩ : F)
  exact one_ne_zero (hd.symm.trans (h dK hmem))

private def generatedModule (F G : IntermediateField K L) : Submodule L (Derivation K L L) where
  carrier := generated F G
  zero_mem' := (generated F G).zero_mem
  add_mem' := (generated F G).add_mem
  smul_mem' a _ hD := generated_smul_mem F G hD a

private def evalFamily {ι : Type} (x : ι → L) : Derivation K L L →ₗ[L] (ι → L) where
  toFun d i := d (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projected_basis_over_first_field {ι : Type} [Finite ι]
    (F G : IntermediateField K L) (hF : ∀ x : L, IsAlgebraic F x → x ∈ F)
    (x : ι → L) (hx : ∀ i, x i ∈ F) :
    let V := (generatedModule F G).map (evalFamily x)
    ∃ (s : Set ι) (b : Basis s L V), ∀ (i : s) (j : ι), ((b i : V) : ι → L) j ∈ F := by
  let V := (generatedModule F G).map (evalFamily x)
  let E : vanishing F → Derivation K L L := Subtype.val
  refine exists_fixed_pivot_basis V F E (fun e v => ?_) (fun y hy => ?_)
  · obtain ⟨d, hd, hde⟩ := v.property
    have he : E e ∈ generated F G := LieSubalgebra.subset_lieSpan (Or.inl e.property)
    refine ⟨⁅E e, d⁆, (generated F G).lie_mem he hd, ?_⟩
    funext i
    have hv : d (x i) = (v : ι → L) i := congrFun hde i
    change ⁅E e, d⁆ (x i) = E e ((v : ι → L) i)
    rw [Derivation.commutator_apply, hv]
    have ez : E e (x i) = 0 := e.property _ (hx i)
    simp [ez]
  · exact (fixed_field_eq_of_relatively_closed F hF y).mp (fun d hd => hy ⟨d, hd⟩)

end ImageDescent


theorem derivation_on_basis_injective {F E P ι : Type} [Field F] [Field E] [Field P]
    [Algebra F E] [Algebra E P] [Algebra F P] [IsScalarTower F E P] [CharZero F]
    {x : ι → E} (h : IsTranscendenceBasis F x) :
    Function.Injective (fun d : Derivation F E P => fun i => d (x i)) := by
  obtain ⟨b, hb⟩ := exists_differential_basis h
  intro d e he
  apply (linearMapEquivDerivation F E).symm.injective
  change d.liftKaehlerDifferential = e.liftKaehlerDifferential
  apply b.ext
  intro i
  rw [hb, Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
  exact congrFun he i

theorem derivations_span_from_field {F E P ι : Type} [Field F] [Field E] [Field P]
    [Algebra F E] [Algebra E P] [Algebra F P] [IsScalarTower F E P] [CharZero F] [Fintype ι]
    {x : ι → E} (h : IsTranscendenceBasis F x) (d : Derivation F E P) :
    (fun r => d r) ∈ Submodule.span P
      (Set.range (fun e : Derivation F E E => fun r => algebraMap E P (e r))) := by
  classical
  obtain ⟨b, hb⟩ := exists_differential_basis h
  let inst (i : ι) : Derivation F E E := linearMapEquivDerivation F E (b.coord i)
  let value (i : ι) : E → P := fun r => algebraMap E P (inst i r)
  let S := Submodule.span P
    (Set.range (fun e : Derivation F E E => fun r => algebraMap E P (e r)))
  have hbspan : (∑ i, d (x i) • value i) ∈ S :=
    S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨inst i, rfl⟩)
  have heq : (∑ i, d (x i) • value i) = (fun r => d r) := by
    funext r
    have hv (i : ι) : inst i r = b.repr (D F E r) i := rfl
    have hh := congrArg d.liftKaehlerDifferential (b.sum_repr (D F E r))
    simp only [map_sum, map_smul, hb, Derivation.liftKaehlerDifferential_comp_D] at hh
    simp only [Finset.sum_apply, Pi.smul_apply, value]
    change (∑ i, d (x i) * algebraMap E P (inst i r)) = _
    simp_rw [hv]
    simpa only [Algebra.smul_def, mul_comm] using hh
  exact heq ▸ hbspan

theorem finTrdeg_tower_of_top {F E P : Type} [Field F] [Field E] [Field P]
    [Algebra F E] [Algebra E P] [Algebra F P] [IsScalarTower F E P] [FinTrdeg F P] :
    FinTrdeg F E ∧ FinTrdeg E P := by
  rw [finTrdeg_iff_trdeg, finTrdeg_iff_trdeg, ← Cardinal.add_lt_aleph0_iff,
    trdeg_add_eq F E (A := P)]
  exact trdeg_lt_aleph0 F P


theorem extend_derivation_of_smooth {A B P : Type} [CommRing A] [CommRing B] [Field P]
    [Algebra A B] [Algebra B P] [Algebra A P] [IsScalarTower A B P]
    [Algebra.FormallySmooth B P] (d : Derivation A B P) :
    ∃ e : Derivation A P P, ∀ x : B, e (algebraMap B P x) = d x := by
  let f := mapBaseChange A B P
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y h
    have hxy : f (x - y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨t, ht⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange A B P (x - y)).mp hxy
    have hz : t = 0 := Subsingleton.elim _ _
    rw [hz, map_zero] at ht
    exact sub_eq_zero.mp ht.symm
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  let bc := TensorProduct.isBaseChange B Ω[B⁄A] P
  let h : P ⊗[B] Ω[B⁄A] →ₗ[P] P := bc.lift d.liftKaehlerDifferential
  refine ⟨linearMapEquivDerivation A P (h.comp g), fun x => ?_⟩
  change h (g (D A P (algebraMap B P x))) = d x
  have hx : f (1 ⊗ₜ[B] D A B x) = D A P (algebraMap B P x) := by simp [f]
  have hgf : g (f (1 ⊗ₜ[B] D A B x)) = 1 ⊗ₜ[B] D A B x :=
    LinearMap.congr_fun hg _
  rw [← hx, hgf]
  change (bc.lift d.liftKaehlerDifferential)
    (TensorProduct.mk B P Ω[B⁄A] 1 (D A B x)) = d x
  exact (bc.lift_eq d.liftKaehlerDifferential (D A B x)).trans
    (d.liftKaehlerDifferential_comp_D x)


theorem smooth_of_charZero_field {B P : Type} [Field B] [Field P] [Algebra B P]
    [CharZero B] : Algebra.FormallySmooth B P := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B P
  let S := IntermediateField.adjoin B (Set.range ((↑) : s → P))
  let : CharZero S := charZero_of_injective_algebraMap (algebraMap B S).injective
  let : Algebra.IsAlgebraic S P := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1


theorem embedded_derivation_mem_span {K L P : Type}
    [Field K] [Field L] [Field P] [Algebra K L]
    (ρ : L →+* P) (W : Submodule L (Derivation K L L)) {d : Derivation K L L}
    (hd : (fun x => ρ (d x)) ∈ Submodule.span P
      (Set.range (fun e : W => fun x => ρ (e.val x)))) : d ∈ W := by
  let : Algebra L P := ρ.toAlgebra
  let f : L →ₗ[L] P := Algebra.linearMap L P
  have hf : Function.Injective f := ρ.injective
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hret (a : L) : r (ρ a) = a := LinearMap.congr_fun hr a
  obtain ⟨co, hco⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hd
  let e : Derivation K L L := ∑ j ∈ co.support, (r (co j)) • j.val
  have he : e ∈ W := W.sum_mem (fun j _ => W.smul_mem _ j.property)
  have hterm (x : L) (j : W) :
      r (co j * ρ (j.val x)) = r (co j) * j.val x := by
    rw [mul_comm (co j)]
    change r (j.val x • co j) = _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hEq : d = e := by
    ext x
    have h := congrArg (fun g : L → P => r (g x)) hco
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, hterm, hret] at h
    change d x = Derivation.coeFnAddMonoidHom e x
    dsimp only [e]
    rw [map_sum, Finset.sum_apply]
    simpa only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul] using h.symm
  exact hEq ▸ he

section FieldChains

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private def sameFiber {Q : Type} [CommRing Q]
    (T : IntermediateField K L) (u v : L →+* Q) : Prop :=
  ∀ x : T, u (x : L) = v (x : L)

private def adjacent {Q : Type} [CommRing Q]
    (F G : IntermediateField K L) (u v : L →+* Q) : Prop :=
  sameFiber F u v ∨ sameFiber G u v

private theorem adjacent_comp {Q R : Type} [CommRing Q] [CommRing R]
    {F G : IntermediateField K L} {u v : L →+* Q} (h : adjacent F G u v)
    (j : Q →+* R) : adjacent F G (j.comp u) (j.comp v) := by
  rcases h with h | h
  · exact Or.inl (fun x => congrArg j (h x))
  · exact Or.inr (fun x => congrArg j (h x))

structure FieldChain (F G : IntermediateField K L) where
  target : Type
  fieldTarget : Field target
  firstAlgebra : Algebra L target
  last : L →+* target
  related : Relation.ReflTransGen (adjacent F G) (algebraMap L target) last
  geometric : GeometricallyDomain L target

instance FieldChain.instFieldTarget {F G : IntermediateField K L} (c : FieldChain F G) :
    Field c.target := c.fieldTarget

instance FieldChain.instAlgebraTarget {F G : IntermediateField K L} (c : FieldChain F G) :
    Algebra L c.target := c.firstAlgebra

private theorem geo_intermediate [CharZero K] (F : IntermediateField K L)
    (hF : ∀ x : L, IsAlgebraic F x → x ∈ F) : GeometricallyDomain F L := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  intro S _ _
  let : IsDomain (L ⊗[F] S) := tensor_domain_of_relatively_closed (fun x hx => ⟨⟨x, hF x hx⟩, rfl⟩)
  let e := Algebra.TensorProduct.comm F S L
  exact e.injective.isDomain e.toRingHom

private def FieldChain.refl (F G : IntermediateField K L) : FieldChain F G where
  target := L
  fieldTarget := inferInstance
  firstAlgebra := inferInstance
  last := algebraMap L L
  related := Relation.ReflTransGen.refl
  geometric := by
    intro S _ _
    let e := Algebra.TensorProduct.rid L S S
    exact e.injective.isDomain e.toRingHom

private noncomputable def FieldChain.prepend [CharZero K] {F G : IntermediateField K L}
    (c : FieldChain F G) (T : IntermediateField K L)
    (hT : ∀ x : L, IsAlgebraic T x → x ∈ T) (hchoice : T = F ∨ T = G) :
    FieldChain F G := by
  let P := c.target
  let S := L ⊗[T] P
  have hg : GeometricallyDomain T P := geometricallyDomain_tower (geo_intermediate T hT) c.geometric
  let : IsDomain S := hg L
  let Q := FractionRing S
  let j : P →+* Q :=
    (algebraMap S Q).comp (Algebra.TensorProduct.includeRight : P →ₐ[T] S).toRingHom
  refine ⟨Q, inferInstance, inferInstance, j.comp c.last, ?_, ?_⟩
  · have hlink : sameFiber T (algebraMap L Q) (j.comp (algebraMap L P)) := by
      intro x
      change algebraMap S Q ((x : L) ⊗ₜ[T] (1 : P)) = algebraMap S Q
        ((1 : L) ⊗ₜ[T] algebraMap L P (x : L))
      apply congrArg (algebraMap S Q)
      have hq : algebraMap L P (x : L) = algebraMap T P x := rfl
      rw [hq, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
      rfl
    have hpre : adjacent F G (algebraMap L Q) (j.comp (algebraMap L P)) :=
      hchoice.elim (fun h => Or.inl (h ▸ hlink)) (fun h => Or.inr (h ▸ hlink))
    exact Relation.ReflTransGen.head hpre (c.related.lift (fun u => j.comp u)
      (fun _ _ h => adjacent_comp h j))
  · exact geometricallyDomain_fraction (geometricallyDomain_baseChange hg)

private noncomputable def FieldChain.relationIdeal {F G : IntermediateField K L}
    (c : FieldChain F G) {ι : Type} (x : ι → L) : Ideal (MvPolynomial ι L) :=
  RingHom.ker (MvPolynomial.aeval (fun i => c.last (x i))).toRingHom

private theorem FieldChain.relationIdeal_isPrime {F G : IntermediateField K L}
    (c : FieldChain F G) {ι : Type} (x : ι → L) : (c.relationIdeal x).IsPrime :=
  RingHom.ker_isPrime _

private theorem FieldChain.prepend_relationIdeal_le [CharZero K] {F G : IntermediateField K L}
    (c : FieldChain F G) (T : IntermediateField K L)
    (hT : ∀ x : L, IsAlgebraic T x → x ∈ T) (hchoice : T = F ∨ T = G)
    {ι : Type} (x : ι → L) :
    (c.prepend T hT hchoice).relationIdeal x ≤ c.relationIdeal x := by
  let P := c.target
  let S := L ⊗[T] P
  let : IsDomain S := (geometricallyDomain_tower (geo_intermediate T hT) c.geometric) L
  let Q := FractionRing S
  let i : P →ₐ[T] S := Algebra.TensorProduct.includeRight
  let a : S →ₐ[L] Q := IsScalarTower.toAlgHom L S Q
  let p : MvPolynomial ι L →ₐ[L] S := MvPolynomial.aeval (fun k => i (c.last (x k)))
  let mulL : S →ₐ[L] P := Algebra.TensorProduct.lift (Algebra.ofId L P)
    (AlgHom.id T P) (fun _ _ => Commute.all _ _)
  let fQ : MvPolynomial ι L →ₐ[L] Q :=
    MvPolynomial.aeval (fun k => a (i (c.last (x k))))
  have hforward : a.comp p = fQ := by
    ext k
    simp only [fQ, p, AlgHom.comp_apply, MvPolynomial.aeval_X]
  have hback : mulL.comp p = MvPolynomial.aeval (R := L) (fun k => c.last (x k)) := by
    ext k
    simp only [AlgHom.comp_apply, p, MvPolynomial.aeval_X]
    change mulL (1 ⊗ₜ[T] c.last (x k)) = c.last (x k)
    dsimp only [mulL]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  intro f hf
  change fQ f = 0 at hf
  have hf' : a (p f) = 0 := (DFunLike.congr_fun hforward f).trans hf
  have hz : p f = 0 := IsFractionRing.injective S Q (by rw [← map_zero a] at hf'; exact hf')
  change MvPolynomial.aeval (R := L) (fun k => c.last (x k)) f = 0
  exact (DFunLike.congr_fun hback f).symm.trans (by simp [hz])

private theorem FieldChain.exists_minimal_relationIdeal
    (F G : IntermediateField K L) {ι : Type} [Finite ι] (x : ι → L) :
    ∃ c : FieldChain F G, ∀ d : FieldChain F G,
      d.relationIdeal x ≤ c.relationIdeal x → d.relationIdeal x = c.relationIdeal x := by
  let s := Set.range (fun c : FieldChain F G => c.relationIdeal x)
  have hs : s.Nonempty := ⟨_, ⟨FieldChain.refl F G, rfl⟩⟩
  have hp : ∀ I ∈ s, I.IsPrime := by
    rintro I ⟨c, rfl⟩
    exact c.relationIdeal_isPrime x
  obtain ⟨J, ⟨c, rfl⟩, hmin⟩ := minimal_prime_of_nonempty s hs hp
  exact ⟨c, fun d => hmin _ ⟨d, rfl⟩⟩

private theorem FieldChain.commutes_base {F G : IntermediateField K L}
    (c : FieldChain F G) (a : K) :
    c.last (algebraMap K L a) = algebraMap L c.target (algebraMap K L a) := by
  have aux {g : L →+* c.target}
      (h : Relation.ReflTransGen (adjacent F G) (algebraMap L c.target) g) :
      g (algebraMap K L a) = algebraMap L c.target (algebraMap K L a) := by
    induction h with
    | refl => rfl
    | tail _ e ih =>
      rcases e with e | e
      · exact (e ⟨_, F.algebraMap_mem a⟩).symm.trans ih
      · exact (e ⟨_, G.algebraMap_mem a⟩).symm.trans ih
  exact aux c.related

private noncomputable def FieldChain.linearRelations {F G : IntermediateField K L}
    (c : FieldChain F G) {J : Type} [Fintype J] (u : J → L) : Submodule L (J → L) := by
  let f : (J → L) →ₗ[L] c.target :=
    { toFun := fun z => ∑ j, z j • c.last (u j)
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a z => by
        change (∑ j, (a * z j) • c.last (u j)) = a • ∑ j, z j • c.last (u j)
        rw [Finset.smul_sum]
        simp only [smul_smul] }
  exact LinearMap.ker f

private theorem FieldChain.aeval_linear_relation {F G : IntermediateField K L}
    (c : FieldChain F G) {ι J : Type} [Fintype J]
    (x : ι → L) (z : J → L) (p : J → MvPolynomial ι K) :
    MvPolynomial.aeval (R := L) (fun k => c.last (x k))
      (∑ j, MvPolynomial.C (z j) * (p j).map (algebraMap K L)) =
      ∑ j, z j • c.last (MvPolynomial.aeval x (p j)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, MvPolynomial.aeval_C, Algebra.smul_def]
  congr 1
  change MvPolynomial.eval₂ (algebraMap L c.target) (fun k => c.last (x k))
    ((p j).map (algebraMap K L)) = c.last (MvPolynomial.eval₂ (algebraMap K L) x (p j))
  rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  have h : c.last.comp (algebraMap K L) =
      (algebraMap L c.target).comp (algebraMap K L) := RingHom.ext c.commutes_base
  rw [h]
  rfl


private theorem FieldChain.tensor_relation_zero [CharZero K] {F G : IntermediateField K L}
    (c : FieldChain F G) (T : IntermediateField K L)
    (hT : ∀ x : L, IsAlgebraic T x → x ∈ T) (hchoice : T = F ∨ T = G)
    {ι J : Type} [Fintype J] (x : ι → L) (u z : J → L)
    (hu : ∀ j, u j ∈ Algebra.adjoin K (Set.range x))
    (he : (c.prepend T hT hchoice).relationIdeal x = c.relationIdeal x)
    (hz : z ∈ c.linearRelations u) :
    (∑ j, z j ⊗ₜ[T] c.last (u j)) = 0 := by
  classical
  have hp (j : J) : ∃ p : MvPolynomial ι K, MvPolynomial.aeval x p = u j := by
    have huj := hu j
    rw [Algebra.adjoin_range_eq_range_aeval] at huj
    exact huj
  choose p hpu using hp
  let q : MvPolynomial ι L := ∑ j, MvPolynomial.C (z j) * (p j).map (algebraMap K L)
  have hq : q ∈ c.relationIdeal x := by
    change MvPolynomial.aeval (R := L) (fun k => c.last (x k)) q = 0
    dsimp only [q]
    rw [c.aeval_linear_relation]
    simpa only [hpu] using (show ∑ j, z j • c.last (u j) = 0 from hz)
  let c' := c.prepend T hT hchoice
  have hq' : q ∈ c'.relationIdeal x := he.symm ▸ hq
  have hs : ∑ j, z j • c'.last (u j) = 0 := by
    change MvPolynomial.aeval (R := L) (fun k => c'.last (x k)) q = 0 at hq'
    dsimp only [q] at hq'
    rw [c'.aeval_linear_relation] at hq'
    simpa only [hpu] using hq'
  let P := c.target
  let S := L ⊗[T] P
  let : IsDomain S := (geometricallyDomain_tower (geo_intermediate T hT) c.geometric) L
  let Q := FractionRing S
  apply IsFractionRing.injective S Q
  rw [map_sum, map_zero]
  change ∑ j, algebraMap S Q (z j ⊗ₜ[T] c.last (u j)) = 0
  trans ∑ j, z j • c'.last (u j)
  · apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def]
    change algebraMap S Q (z j ⊗ₜ[T] c.last (u j)) =
      algebraMap L Q (z j) * algebraMap S Q (1 ⊗ₜ[T] c.last (u j))
    rw [show algebraMap L Q (z j) = algebraMap S Q (z j ⊗ₜ[T] (1 : P)) from rfl,
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · exact hs

private def coeffDerivationLinear (T : IntermediateField K L) (d : Derivation K L L)
    (hd : ∀ x ∈ T, d x = 0) : L →ₗ[T] L where
  toFun := d
  map_add' := map_add d
  map_smul' := fun a x => by
    change d ((a : L) * x) = (a : L) * d x
    rw [d.leibniz]
    simp [smul_eq_mul, hd _ a.property]

private theorem FieldChain.linearRelations_stable [CharZero K] {F G : IntermediateField K L}
    (c : FieldChain F G) (T : IntermediateField K L)
    (hT : ∀ x : L, IsAlgebraic T x → x ∈ T) (hchoice : T = F ∨ T = G)
    {ι J : Type} [Fintype J] (x : ι → L) (u z : J → L)
    (hu : ∀ j, u j ∈ Algebra.adjoin K (Set.range x))
    (he : (c.prepend T hT hchoice).relationIdeal x = c.relationIdeal x)
    (hz : z ∈ c.linearRelations u)
    (d : Derivation K L L) (hd : ∀ x ∈ T, d x = 0) :
    (fun j => d (z j)) ∈ c.linearRelations u := by
  let P := c.target
  let S := L ⊗[T] P
  let dL := coeffDerivationLinear T d hd
  have h := c.tensor_relation_zero T hT hchoice x u z hu he hz
  have ht : ∑ j, d (z j) ⊗ₜ[T] c.last (u j) = (0 : S) := by
    have hdL (v : L) : dL v = d v := rfl
    simpa only [map_sum, map_zero, LinearMap.rTensor_tmul, hdL] using
      congrArg (dL.rTensor P) h
  let eval : S →ₐ[L] P := Algebra.TensorProduct.lift (Algebra.ofId L P)
    (AlgHom.id T P) (fun _ _ => Commute.all _ _)
  have heval (j : J) : eval (d (z j) ⊗ₜ[T] c.last (u j)) = d (z j) • c.last (u j) := by
    dsimp only [eval]
    rw [Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
    rfl
  change ∑ j, d (z j) • c.last (u j) = 0
  simpa only [map_sum, map_zero, heval] using congrArg eval ht

private theorem FieldChain.commutes_intersection {F G : IntermediateField K L}
    (c : FieldChain F G) (y : L) (hy : y ∈ F ⊓ G) :
    c.last y = algebraMap L c.target y := by
  have aux {g : L →+* c.target}
      (h : Relation.ReflTransGen (adjacent F G) (algebraMap L c.target) g) :
      g y = algebraMap L c.target y := by
    induction h with
    | refl => rfl
    | tail _ e ih =>
      rcases e with e | e
      · exact (e ⟨_, hy.1⟩).symm.trans ih
      · exact (e ⟨_, hy.2⟩).symm.trans ih
  exact aux c.related

private theorem FieldChain.linearRelations_basis [CharZero K] {F G : IntermediateField K L}
    (c : FieldChain F G)
    (hF : ∀ x : L, IsAlgebraic F x → x ∈ F) (hG : ∀ x : L, IsAlgebraic G x → x ∈ G)
    {ι J : Type} [Fintype J] (x : ι → L) (u : J → L)
    (hu : ∀ j, u j ∈ Algebra.adjoin K (Set.range x))
    (hmin : ∀ d : FieldChain F G,
      d.relationIdeal x ≤ c.relationIdeal x → d.relationIdeal x = c.relationIdeal x) :
    let V := c.linearRelations u
    ∃ (s : Set J) (b : Basis s L V),
      ∀ (i : s) (j : J), ((b i : V) : J → L) j ∈ F ⊓ G := by
  let V := c.linearRelations u
  let E : ↥(vanishing F ∪ vanishing G) → Derivation K L L := Subtype.val
  refine exists_fixed_pivot_basis V (F ⊓ G) E (fun e z => ?_) (fun y h => ?_)
  · rcases e.property with hf | hg
    · exact c.linearRelations_stable F hF (Or.inl rfl) x u z hu
        (hmin _ (c.prepend_relationIdeal_le F hF (Or.inl rfl) x)) z.property (E e) hf
    · exact c.linearRelations_stable G hG (Or.inr rfl) x u z hu
        (hmin _ (c.prepend_relationIdeal_le G hG (Or.inr rfl) x)) z.property (E e) hg
  · exact ⟨(fixed_field_eq_of_relatively_closed F hF y).mp (fun d hd => h ⟨d, Or.inl hd⟩),
      (fixed_field_eq_of_relatively_closed G hG y).mp (fun d hd => h ⟨d, Or.inr hd⟩)⟩

private noncomputable def FieldChain.tensorTo {F G : IntermediateField K L}
    (c : FieldChain F G) : L ⊗[↥(F ⊓ G)] L →ₐ[L] c.target :=
  let second : L →ₐ[↥(F ⊓ G)] c.target :=
    { c.last with commutes' := fun y => c.commutes_intersection _ y.property }
  Algebra.TensorProduct.lift (Algebra.ofId L c.target) second (fun _ _ => Commute.all _ _)

private theorem FieldChain.tensor_family_injective [CharZero K] {F G : IntermediateField K L}
    (c : FieldChain F G)
    (hF : ∀ x : L, IsAlgebraic F x → x ∈ F) (hG : ∀ x : L, IsAlgebraic G x → x ∈ G)
    {ι J : Type} [Fintype J] (x : ι → L) (u : J → L)
    (hu : ∀ j, u j ∈ Algebra.adjoin K (Set.range x))
    (hmin : ∀ d : FieldChain F G,
      d.relationIdeal x ≤ c.relationIdeal x → d.relationIdeal x = c.relationIdeal x)
    (z : J → L) (hz : c.tensorTo (∑ j, z j ⊗ₜ[↥(F ⊓ G)] u j) = 0) :
    (∑ j, z j ⊗ₜ[↥(F ⊓ G)] u j) = 0 := by
  classical
  let k := F ⊓ G
  let V := c.linearRelations u
  have heval (a b : L) : c.tensorTo (a ⊗ₜ[↥(F ⊓ G)] b) = a • c.last b := by
    dsimp only [FieldChain.tensorTo]
    rw [Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
    rfl
  have hzV : z ∈ V := by
    change ∑ j, z j • c.last (u j) = 0
    simpa only [map_sum, heval] using hz
  obtain ⟨s, b, hb⟩ := c.linearRelations_basis hF hG x u hu hmin
  let form : (J → L) →ₗ[L] L ⊗[k] L :=
    { toFun := fun v => ∑ j, v j • (1 ⊗ₜ[k] u j)
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        change (∑ j, (a * v j) • (1 ⊗ₜ[k] u j)) = a • ∑ j, v j • (1 ⊗ₜ[k] u j)
        rw [Finset.smul_sum]
        simp only [smul_smul] }
  have hform (v : J → L) : form v = ∑ j, v j ⊗ₜ[k] u j := by
    change (∑ j, v j • (1 ⊗ₜ[k] u j)) = _
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hzero : form.comp V.subtype = 0 := by
    apply b.ext
    intro i
    change form (b i) = 0
    rw [hform]
    let v (j : J) : k := ⟨_, hb i j⟩
    have hv : (∑ j, (v j : L) * u j) = 0 := by
      apply c.last.injective
      rw [map_sum, map_zero]
      have h := (b i).property
      change (∑ j, (v j : L) • c.last (u j)) = 0 at h
      simpa only [map_mul, c.commutes_intersection _ (v _).property,
        Algebra.smul_def] using h
    have he (j : J) : ((b i : V) : J → L) j ⊗ₜ[k] u j =
        (1 : L) ⊗ₜ[k] ((v j : L) * u j) := by
      change (v j : L) ⊗ₜ[k] u j = (1 : L) ⊗ₜ[k] ((v j : L) * u j)
      simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_one] using
        (TensorProduct.smul_tmul (v j) (1 : L) (u j))
    simp only [he, ← TensorProduct.tmul_sum, hv, TensorProduct.tmul_zero]
  have hz' := DFunLike.congr_fun hzero (⟨z, hzV⟩ : V)
  change form z = 0 at hz'
  rw [hform] at hz'
  exact hz'

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem clear_denominators {ι J : Type} [Finite J] (x : ι → L)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (u : J → L) :
    ∃ d : L, d ≠ 0 ∧ ∀ j, d * u j ∈ Algebra.adjoin K (Set.range x) := by
  let A := Algebra.adjoin K (Set.range x)
  let B := IntermediateField.adjoin K (Set.range x)
  let v : J → B := fun j => ⟨u j, by change u j ∈ IntermediateField.adjoin K (Set.range x); rw [hx]; trivial⟩
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) v
  refine ⟨((d : A) : L), fun h => nonZeroDivisors.ne_zero d.property (Subtype.ext h), ?_⟩
  intro j
  obtain ⟨e, he⟩ := hd j
  have hEL := congrArg (fun a : B => (a : L)) he
  change (e : L) = ((d : A) : L) * u j at hEL
  exact hEL ▸ e.property

private theorem FieldChain.tensorTo_injective [CharZero K] {F G : IntermediateField K L}
    (c : FieldChain F G)
    (hF : ∀ x : L, IsAlgebraic F x → x ∈ F) (hG : ∀ x : L, IsAlgebraic G x → x ∈ G)
    {ι : Type} (x : ι → L) (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hmin : ∀ d : FieldChain F G,
      d.relationIdeal x ≤ c.relationIdeal x → d.relationIdeal x = c.relationIdeal x) :
    Function.Injective c.tensorTo := by
  classical
  let k := F ⊓ G
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨n, z, u, rfl⟩ := TensorProduct.exists_sum_tmul_eq a
  obtain ⟨d, hd, hdu⟩ := clear_denominators x hx u
  let s : L ⊗[k] L := ∑ j, z j ⊗ₜ[k] u j
  let t : L ⊗[k] L := 1 ⊗ₜ[k] d
  let ti : L ⊗[k] L := 1 ⊗ₜ[k] d⁻¹
  have hm : s * t = ∑ j, z j ⊗ₜ[k] (d * u j) := by
    simp only [s, t, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      mul_comm _ d]
  have hh : c.tensorTo (∑ j, z j ⊗ₜ[k] (d * u j)) = 0 := by
    rw [← hm, map_mul, show c.tensorTo s = 0 from ha, zero_mul]
  have hzero := c.tensor_family_injective hF hG x (fun j => d * u j) hdu hmin z hh
  have ht : t * ti = 1 := by
    simp only [t, ti, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ hd]
    rfl
  change s = 0
  calc
    s = (s * t) * ti := by rw [mul_assoc, ht, mul_one]
    _ = 0 := by rw [hm, hzero, zero_mul]


private def embeddedSpan {P : Type} [Field P]
    (W : Submodule L (Derivation K L L)) (u : L →+* P) : Submodule P (L → P) :=
  Submodule.span P (Set.range (fun d : W => fun x => u (d.val x)))

private def restrictFamily {P I : Type} [Field P] (x : I → L) :
    (L → P) →ₗ[P] (I → P) where
  toFun f i := f (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem projected_embeddedSpan {P I : Type} [Field P] [Finite I]
    (W : Submodule L (Derivation K L L)) (x : I → L) (u : L →+* P)
    {J : Set I} (b : Basis J L (W.map (evalFamily x))) :
    (embeddedSpan W u).map (restrictFamily x) =
      Submodule.span P (Set.range (fun i : J => fun j => u ((b i : I → L) j))) := by
  classical
  let V := W.map (evalFamily x)
  let z (i : J) (j : I) := u ((b i : I → L) j)
  let S := Submodule.span P (Set.range z)
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨d, rfl⟩
    change (fun j => u (d.val (x j))) ∈ S
    let w : V := ⟨evalFamily x d.val, Submodule.mem_map.mpr ⟨d.val, d.property, rfl⟩⟩
    let : Fintype J := Fintype.ofFinite J
    have hsum : (∑ i, u (b.repr w i) • z i) ∈ S :=
      S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have heq : (∑ i, u (b.repr w i) • z i) = (fun j => u (d.val (x j))) := by
      funext j
      have hj := congrArg (fun a : V => (a : I → L) j) (b.sum_repr w)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hj
      have hj' := congrArg u hj
      simpa only [map_sum, map_mul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, z, w, evalFamily, LinearMap.coe_mk, AddHom.coe_mk] using hj'
    exact heq ▸ hsum
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨d, hd, he⟩ := (b i).property
    refine Submodule.mem_map.mpr ⟨fun r => u (d r), ?_, ?_⟩
    · exact Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
    · funext j
      exact congrArg u (congrFun he j)

private theorem projected_embeddedSpan_eq [CharZero K] {P I : Type} [Field P] [Finite I]
    (T U : IntermediateField K L) (hT : ∀ x : L, IsAlgebraic T x → x ∈ T)
    (x : I → T) {u v : L →+* P} (huv : sameFiber T u v) :
    let W := generatedModule T U
    let xL := fun i => (x i : L)
    (embeddedSpan W u).map (restrictFamily xL) =
      (embeddedSpan W v).map (restrictFamily xL) := by
  dsimp only
  obtain ⟨J, b, hb⟩ := projected_basis_over_first_field T U hT
    (fun i => (x i : L)) (fun i => (x i).property)
  rw [projected_embeddedSpan _ _ u b, projected_embeddedSpan _ _ v b]
  congr 2
  funext i j
  exact huv ⟨_, hb i j⟩

private theorem generatedModule_comm (F G : IntermediateField K L) :
    generatedModule F G = generatedModule G F := by
  ext d
  change d ∈ generated F G ↔ d ∈ generated G F
  rw [generated, generated, Set.union_comm]

private def alongDerivation {R E P : Type} [Field R] [Field E] [Field P]
    [Algebra R E] [Algebra E P] [Algebra R P] [IsScalarTower R E P] (f : E → P)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ x y, f (x * y) = algebraMap E P x * f y + algebraMap E P y * f x)
    (hconst : ∀ a : R, f (algebraMap R E a) = 0) : Derivation R E P := by
  let dm : E →ₗ[R] P :=
    { toFun := f
      map_add' := hadd
      map_smul' := fun a x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R E P, hmul, hconst, mul_zero, add_zero] }
  refine Derivation.mk' dm (fun a b => ?_)
  change f (a * b) = a • f b + b • f a
  simpa only [Algebra.smul_def] using hmul a b

private theorem push_embeddedSpan [CharZero K] [FinTrdeg K L]
    {P : Type} [Field P] [Algebra L P]
    (T U : IntermediateField K L) (hT : ∀ x : L, IsAlgebraic T x → x ∈ T)
    {u v : L →+* P} (huv : sameFiber T u v)
    (hvK : ∀ a : K, v (algebraMap K L a) = algebraMap L P (algebraMap K L a))
    (δ : Derivation L P P)
    (hδ : (fun x => δ (u x)) ∈ embeddedSpan (generatedModule T U) u) :
    (fun x => δ (v x)) ∈ embeddedSpan (generatedModule T U) v := by
  classical
  let W := generatedModule T U
  let : CharZero T := charZero_of_injective_algebraMap (algebraMap K T).injective
  obtain ⟨hKT, hTL⟩ := finTrdeg_tower_of_top (F := K) (E := T) (P := L)
  let : FinTrdeg K T := hKT
  let : FinTrdeg T L := hTL
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K T
  let : Finite s := finite_of_isTranscendenceBasis hs
  let x : s → L := fun i => ((i : T) : L)
  have hproj : (embeddedSpan W u).map (restrictFamily x) =
      (embeddedSpan W v).map (restrictFamily x) :=
    projected_embeddedSpan_eq T U hT ((↑) : s → T) huv
  have hres : restrictFamily x (fun a => δ (v a)) ∈
      (embeddedSpan W v).map (restrictFamily x) := by
    rw [← hproj]
    refine Submodule.mem_map.mpr ⟨_, hδ, ?_⟩
    funext i
    exact congrArg δ (huv (i : T))
  obtain ⟨g, hg, hgeq⟩ := Submodule.mem_map.mp hres
  have hδconst (a : K) : δ (v (algebraMap K L a)) = 0 := by
    rw [hvK]
    exact δ.map_algebraMap _
  have hδprod (a b : L) : δ (v (a * b)) = v a * δ (v b) + v b * δ (v a) := by
    rw [map_mul, δ.leibniz]
    rfl
  let vLP : Algebra L P := v.toAlgebra
  let vTP : Algebra T P := (v.comp (algebraMap T L)).toAlgebra
  let vKP : Algebra K P := (v.comp (algebraMap K L)).toAlgebra
  let vTLP : IsScalarTower T L P := IsScalarTower.of_algebraMap_eq (R := T) (S := L) (A := P) (fun _ => rfl)
  let vKLP : IsScalarTower K L P := IsScalarTower.of_algebraMap_eq (R := K) (S := L) (A := P) (fun _ => rfl)
  let vKTP : IsScalarTower K T P := IsScalarTower.of_algebraMap_eq (R := K) (S := T) (A := P) (fun a => by
    change v (algebraMap K L a) = v (algebraMap T L (algebraMap K T a))
    rw [IsScalarTower.algebraMap_apply K T L])
  let dV : Derivation K L P := alongDerivation (fun a => δ (v a))
    (fun a b => by rw [map_add, map_add])
    hδprod hδconst
  let eval : Derivation K L P →ₗ[P] (L → P) :=
    { toFun := fun d a => d a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hSpan : embeddedSpan W v ≤ LinearMap.range eval := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, rfl⟩
    refine ⟨alongDerivation (fun a => v (e.val a)) ?_ ?_ ?_, rfl⟩
    · intro a b
      rw [map_add, map_add]
    · intro a b
      change v (e.val (a * b)) = v a * v (e.val b) + v b * v (e.val a)
      rw [e.val.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    · intro a
      rw [e.val.map_algebraMap, map_zero]
  obtain ⟨gV, hgV⟩ := hSpan hg
  have hrestrict : (dV - gV).compAlgebraMap T = 0 := by
    apply (@derivation_on_basis_injective K T P s inferInstance inferInstance inferInstance
      inferInstance vTP vKP vKTP inferInstance Subtype.val hs)
    funext i
    have hh := congrFun hgeq i
    change g (x i) = δ (v (x i)) at hh
    change δ (v (x i)) - gV (x i) = 0
    have hgi : gV (x i) = g (x i) := congrFun hgV _
    rw [hgi, hh, sub_self]
  let q : Derivation K L P := dV - gV
  let qT : Derivation T L P :=
    @alongDerivation T L P inferInstance inferInstance inferInstance inferInstance
      vLP vTP vTLP q q.map_add
    (fun a b => by simpa only [Algebra.smul_def] using q.leibniz a b)
    (fun a => congrArg (fun d : Derivation K T P => d a) hrestrict)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis T L
  let : Finite t := finite_of_isTranscendenceBasis ht
  let : Fintype t := Fintype.ofFinite t
  have hq := @derivations_span_from_field T L P t inferInstance inferInstance inferInstance
    inferInstance vLP vTP vTLP inferInstance inferInstance Subtype.val ht qT
  have hle : Submodule.span P
      (Set.range (fun d : Derivation T L L => fun a => v (d a))) ≤ embeddedSpan W v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, rfl⟩
    refine Submodule.subset_span ⟨⟨e.restrictScalars K, ?_⟩, rfl⟩
    apply LieSubalgebra.subset_lieSpan
    exact Or.inl (fun a ha => e.map_algebraMap (⟨a, ha⟩ : T))
  have hq' : (fun a => (qT a)) ∈ embeddedSpan W v := hle hq
  have heq : (fun a => δ (v a)) = (fun a => qT a) + g := by
    funext a
    change δ (v a) = qT a + g a
    have hqTa : qT a = q a := rfl
    rw [hqTa]
    change δ (v a) = δ (v a) - gV a + g a
    have hga : gV a = g a := congrFun hgV a
    rw [← hga, sub_add_cancel]
  rw [heq]
  exact (embeddedSpan W v).add_mem hq' hg

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem FieldChain.lift_derivation_to_target [CharZero K]
    {F G : IntermediateField K L} (c : FieldChain F G)
    (hinj : Function.Injective c.tensorTo)
    (d : Derivation K L L) (hd : ∀ x ∈ F ⊓ G, d x = 0) :
    ∃ e : Derivation L c.target c.target, ∀ x, e (c.last x) = c.last (d x) := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let k := F ⊓ G
  let P := c.target
  let : Field P := c.fieldTarget
  let : Algebra L P := c.firstAlgebra
  let A := L ⊗[k] L
  let : CommRing A := inferInstanceAs (CommRing (L ⊗[k] L))
  let : Algebra L A := inferInstanceAs (Algebra L (L ⊗[k] L))
  let s : A →ₐ[L] P := c.tensorTo
  let : IsDomain A := hinj.isDomain s.toRingHom
  let : Algebra A P := s.toRingHom.toAlgebra
  let : IsScalarTower L A P := IsScalarTower.of_algebraMap_eq (fun a => (s.commutes a).symm)
  let v : L →ₐ[k] P :=
    { c.last with commutes' := fun x => c.commutes_intersection _ x.property }
  let g : L →ₗ[k] P := v.toLinearMap.comp (coeffDerivationLinear k d hd)
  let μ : L ⊗[k] P →ₐ[L] P := Algebra.TensorProduct.lift (Algebra.ofId L P)
    (AlgHom.id k P) (fun _ _ => Commute.all _ _)
  let dm : A →ₗ[L] P :=
    μ.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor L L g)
  have hdm (a b : L) : dm (a ⊗ₜ[k] b) = algebraMap L P a * c.last (d b) := by
    dsimp only [dm]
    rw [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul]
    change μ (a ⊗ₜ[k] g b) = _
    dsimp only [μ]
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have hs (a b : L) : s (a ⊗ₜ[k] b) = algebraMap L P a * c.last b := by
    dsimp only [s, FieldChain.tensorTo]
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have hprod (a b : A) : dm (a * b) = s a * dm b + s b * dm a := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw =>
      simp [add_mul, map_add, hu, hw]
      ring
    | tmul a₁ a₂ =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add u w hu hw =>
        simp [mul_add, map_add, hu, hw]
        ring
      | tmul b₁ b₂ =>
        change dm ((a₁ ⊗ₜ[k] a₂) * (b₁ ⊗ₜ[k] b₂)) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        simp only [hdm, hs, map_mul,
          Derivation.leibniz, smul_eq_mul, map_add]
        ring
  let e : Derivation L A P := Derivation.mk' dm (fun a b => hprod a b)
  let Q := FractionRing A
  let : Field Q := inferInstanceAs (Field (FractionRing A))
  let eQ : Q →ₐ[L] P := IsFractionRing.liftAlgHom hinj
  let : Algebra Q P := eQ.toRingHom.toAlgebra
  let : IsScalarTower A Q P := IsScalarTower.of_algebraMap_eq (R := A) (S := Q) (A := P) fun a => by
    change s a = eQ (algebraMap A Q a)
    exact (IsFractionRing.lift_algebraMap hinj a).symm
  let : CharZero Q := charZero_of_injective_algebraMap (algebraMap L Q).injective
  let : Algebra.FormallySmooth A Q := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  let : Algebra.FormallySmooth Q P := smooth_of_charZero_field
  let : Algebra.FormallySmooth A P := Algebra.FormallySmooth.comp A Q P
  obtain ⟨D, hD⟩ := extend_derivation_of_smooth (A := L) (B := A) (P := P) e
  refine ⟨D, fun x => ?_⟩
  have h := hD ((1 : L) ⊗ₜ[k] x)
  change D (s (1 ⊗ₜ[k] x)) = dm (1 ⊗ₜ[k] x) at h
  simpa only [hs, hdm, map_one, one_mul] using h

private theorem FieldChain.embeddedSpan_at_last [CharZero K] [FinTrdeg K L]
    {F G : IntermediateField K L} (c : FieldChain F G)
    (hF : ∀ x : L, IsAlgebraic F x → x ∈ F) (hG : ∀ x : L, IsAlgebraic G x → x ∈ G)
    (δ : Derivation L c.target c.target) :
    (fun x => δ (c.last x)) ∈ embeddedSpan (generatedModule F G) c.last := by
  let P := c.target
  let W := generatedModule F G
  have aux {v : L →+* P} (h : Relation.ReflTransGen (adjacent F G) (algebraMap L P) v) :
      (∀ a : K, v (algebraMap K L a) = algebraMap L P (algebraMap K L a)) ∧
        (fun x => δ (v x)) ∈ embeddedSpan W v := by
    induction h with
    | refl =>
      refine ⟨fun a => rfl, ?_⟩
      have hh : (fun x : L => δ (algebraMap L P x)) = 0 := by
        funext x
        exact δ.map_algebraMap x
      rw [hh]
      exact (embeddedSpan W (algebraMap L P)).zero_mem
    | @tail u v _ e ih =>
      have hv : ∀ a : K, v (algebraMap K L a) = algebraMap L P (algebraMap K L a) := by
        intro a
        rcases e with e | e
        · exact (e ⟨_, F.algebraMap_mem a⟩).symm.trans (ih.1 a)
        · exact (e ⟨_, G.algebraMap_mem a⟩).symm.trans (ih.1 a)
      refine ⟨hv, ?_⟩
      rcases e with e | e
      · exact push_embeddedSpan F G hF e hv δ ih.2
      · have he : W = generatedModule G F := generatedModule_comm F G
        rw [he] at ih ⊢
        exact push_embeddedSpan G F hG e hv δ ih.2
  exact (aux c.related).2

private theorem vanishing_eq_generated [CharZero K] (F G : IntermediateField K L)
    (hfg : ∃ S : Finset L, IntermediateField.adjoin K (S : Set L) = ⊤)
    (hF : ∀ x : L, IsAlgebraic F x → x ∈ F) (hG : ∀ x : L, IsAlgebraic G x → x ∈ G) :
    vanishing (F ⊓ G) = (generated F G : Set (Derivation K L L)) := by
  classical
  let : Algebra.EssFiniteType K L := IntermediateField.fg_top_iff.mp hfg
  let : FinTrdeg K L := inferInstance
  obtain ⟨S, hS⟩ := hfg
  let x : (↑S : Set L) → L := Subtype.val
  have hx : IntermediateField.adjoin K (Set.range x) = ⊤ := by
    change IntermediateField.adjoin K (Set.range (Subtype.val : (↑S : Set L) → L)) = ⊤
    rwa [Subtype.range_coe]
  obtain ⟨c, hc⟩ := FieldChain.exists_minimal_relationIdeal F G x
  have hinj := c.tensorTo_injective hF hG x hx hc
  refine Set.Subset.antisymm ?_ (generated_subset_intersection F G)
  intro d hd
  obtain ⟨δ, hδ⟩ := c.lift_derivation_to_target hinj d hd
  have hmem := c.embeddedSpan_at_last hF hG δ
  have heq : (fun x => δ (c.last x)) = (fun x => c.last (d x)) := funext hδ
  rw [heq] at hmem
  exact embedded_derivation_mem_span c.last (generatedModule F G) hmem

end FieldChains
end DerivationFieldIntersection

theorem OMA.solution : type_of% @OMA.S_mo_300429.main := by
  intro K L _ _ _ _ F G hfg hF hG
  exact DerivationFieldIntersection.vanishing_eq_generated F G hfg hF hG
