import OMAStatements.S_mo_137841

/-
Crux: For every countable subfield K of ℂ containing Complex.I and satisfying
∀ z : ℂ, z ∈ K → star z ∈ K, for every A : Type with a commutative ring
structure and a finite type K-algebra structure, if AlgebraicClosure K ⊗[K] A
is a domain, then there exist a countable subfield L of ℂ and an inclusion
K ≤ L such that ∀ z : ℂ, z ∈ L → star z ∈ L, such that
∀ z : ℂ, z ∈ L → IsIntegral K z → z ∈ K, and such that there exists a
K-algebra homomorphism A →ₐ[K] L for the inclusion algebra on L.
-/

open scoped TensorProduct
open Algebra.TensorProduct
open MvPolynomial

namespace OMA.Mo137841
noncomputable section

universe u v


private theorem pointAway {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {a : A} (ha : a ≠ 0) :
    ∃ f : A →ₐ[k] k, f a ≠ 0 := by
  let B := Localization.Away a
  have : IsDomain B := Localization.Away.isDomain ha
  have : Algebra.FiniteType A B := IsLocalization.finiteType_of_monoid_fg (.powers a) B
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A B)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  let q : B →ₐ[k] B ⧸ m := Ideal.Quotient.mkₐ k m
  have : Algebra.FiniteType k (B ⧸ m) := Algebra.FiniteType.of_surjective q
    (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  let e : (B ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  let f := e.comp (q.comp (IsScalarTower.toAlgHom k A B))
  refine ⟨f, ?_⟩
  have hu : IsUnit (algebraMap A B a) := IsLocalization.Away.algebraMap_isUnit a
  exact (hu.map (e.toRingHom.comp q.toRingHom)).ne_zero

private theorem tensorDomains {k A B : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [CommRing B] [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] : IsDomain (A ⊗[k] B) := by
  classical
  let b := Module.Free.chooseBasis k B
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  have : NoZeroDivisors (A ⊗[k] B) := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra! hn
    have hx : e x ≠ 0 := by simpa using e.injective.ne hn.1
    have hy : e y ≠ 0 := by simpa using e.injective.ne hn.2
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hx
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hy
    simp only [Finsupp.zero_apply] at hi hj
    obtain ⟨f, hf⟩ := pointAway (k := k) (mul_ne_zero hi hj)
    rw [map_mul, mul_ne_zero_iff] at hf
    let ev : A ⊗[k] B →ₐ[k] B :=
      lift ((Algebra.ofId k B).comp f) (AlgHom.id k B) (fun _ _ => .all _ _)
    have coeff (t : A ⊗[k] B) (l) : b.repr (ev t) l = f (e t l) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a y =>
        change b.repr (ev (a ⊗ₜ[k] y)) l = f (e (a ⊗ₜ[k] y) l)
        simp only [ev, e, lift_tmul, AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.id_apply,
          TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
        rw [← Algebra.smul_def, map_smul]
        simp [Algebra.smul_def, mul_comm (f a)]
      | add z w hz hw => simp [hz, hw]
    have hnx : ev x ≠ 0 := by
      intro hx0
      simpa [hx0] using (coeff x i).trans_ne hf.1
    have hny : ev y ≠ 0 := by
      intro hy0
      simpa [hy0] using (coeff y j).trans_ne hf.2
    have : ev x * ev y = 0 := by rw [← map_mul, hxy, map_zero]
    exact (mul_ne_zero hnx hny) this
  exact NoZeroDivisors.to_isDomain _

private theorem geomBaseChange {k C A : Type*} [Field k] [Field C] [Algebra k C]
    [IsAlgClosed C] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (h : IsDomain (AlgebraicClosure k ⊗[k] A)) : IsDomain (C ⊗[k] A) := by
  let E := AlgebraicClosure k
  let f : E →ₐ[k] C := IsAlgClosed.lift
  letI : Algebra E C := f.toRingHom.toAlgebra
  letI : IsScalarTower k E C := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  letI : IsDomain ((E ⊗[k] A) ⊗[E] C) := tensorDomains
  let e := (cancelBaseChange k E E C A).symm.trans (Algebra.TensorProduct.comm E C (E ⊗[k] A))
  exact e.injective.isDomain e

private theorem geomTensor {k C A B : Type*} [Field k] [Field C] [Algebra k C] [IsAlgClosed C]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A]
    (hA : IsDomain (C ⊗[k] A)) (hB : IsDomain (C ⊗[k] B)) :
    IsDomain (C ⊗[k] (A ⊗[k] B)) := by
  letI : IsDomain ((C ⊗[k] A) ⊗[C] (C ⊗[k] B)) := tensorDomains
  let e := (cancelBaseChange k C C (C ⊗[k] A) B).trans
    (Algebra.TensorProduct.assoc k k C C A B)
  exact e.symm.injective.isDomain e.symm

private theorem injective_of_integral_comp {R A B : Type*} [CommRing R] [Nontrivial R]
    [CommRing A] [IsDomain A] [CommRing B] (g : R →+* A) (f : A →+* B)
    (hg : g.IsIntegral) (h : Function.Injective (f.comp g)) : Function.Injective f := by
  letI : Algebra R A := g.toAlgebra
  letI : Algebra.IsIntegral R A := ⟨hg⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R := R)
  rw [show algebraMap R A = g from rfl, RingHom.comap_ker]
  exact (RingHom.injective_iff_ker_eq_bot _).mp h

private theorem integralElemMap {R S P T : Type*} [CommRing R] [CommRing S] [CommRing P]
    [CommRing T] (p : R →+* S) (g : P →+* T) (i : R →+* P) (l : S →+* T)
    (h : g.comp i = l.comp p) {a : S} (ha : p.IsIntegralElem a) :
    g.IsIntegralElem (l a) := by
  let : Algebra R S := p.toAlgebra
  let : Algebra P T := g.toAlgebra
  exact IsIntegral.map_of_comp_eq i l h ha

private theorem extendEvaluation {k A C : Type*} [Field k] [CommRing A] [IsDomain A]
    [Field C] [IsAlgClosed C] [Algebra k A] [Algebra k C] {n : ℕ}
    (p : MvPolynomial (Fin n) k →ₐ[k] A) (hp : Function.Injective p) (hi : p.IsIntegral)
    {z : Fin n → C} (hz : AlgebraicIndependent k z) :
    ∃ f : A →ₐ[k] C, ∀ i, f (p (X i)) = z i := by
  let P := MvPolynomial (Fin n) k
  let e : P →ₐ[k] C := aeval z
  let : Algebra P A := p.toRingHom.toAlgebra
  let : Algebra P C := e.toRingHom.toAlgebra
  let : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq' p.comp_algebraMap.symm
  let : IsScalarTower k P C := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  let : Module.IsTorsionFree P A := (Module.isTorsionFree_iff_algebraMap_injective ..).mpr hp
  let : Module.IsTorsionFree P C := (Module.isTorsionFree_iff_algebraMap_injective ..).mpr hz
  let : Algebra.IsIntegral P A := ⟨hi⟩
  let f : A →ₐ[P] C := IsAlgClosed.lift
  refine ⟨f.restrictScalars k, fun i => ?_⟩
  change f (algebraMap P A (X i)) = z i
  exact (f.commutes (X i)).trans (aeval_X z i)

private theorem tensorEvaluationInjective {k E C A B : Type*}
    [Field k] [Field E] [IsAlgClosed E] [Field C]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A]
    [Algebra k E] [Algebra E C] [Algebra k C] [IsScalarTower k E C]
    (hA : IsDomain (E ⊗[k] A)) (hB : IsDomain (E ⊗[k] B))
    {n m : ℕ} (pA : MvPolynomial (Fin n) k →ₐ[k] A) (pB : MvPolynomial (Fin m) k →ₐ[k] B)
    (hpA : pA.IsIntegral) (hpB : pB.IsIntegral)
    (fA : A →ₐ[k] C) (fB : B →ₐ[k] C)
    (h : AlgebraicIndependent E (Sum.elim (fun i => fA (pA (X i))) (fun i => fB (pB (X i))))) :
    Function.Injective
      (lift (IsScalarTower.toAlgHom k E C) (lift fA fB fun _ _ => .all _ _)
        (fun _ _ => .all _ _)) := by
  let D := A ⊗[k] B
  let T := E ⊗[k] D
  let : IsDomain T := geomTensor hA hB
  let P := MvPolynomial (Fin n ⊕ Fin m) E
  let right : D →ₐ[k] T := includeRight
  let left : E →ₐ[k] T := includeLeft
  let u : A →ₐ[k] T := right.comp includeLeft
  let v : B →ₐ[k] T := right.comp includeRight
  let g : P →ₐ[E] T := aeval (Sum.elim (fun i => u (pA (X i))) (fun i => v (pB (X i))))
  let f : T →ₐ[k] C := lift (IsScalarTower.toAlgHom k E C)
    (lift fA fB fun _ _ => .all _ _) (fun _ _ => .all _ _)
  change Function.Injective f.toRingHom
  apply injective_of_integral_comp g.toRingHom
  · let iA : MvPolynomial (Fin n) k →ₐ[k] P :=
      ((rename Sum.inl).restrictScalars k).comp (mapAlgHom (Algebra.ofId k E))
    let iB : MvPolynomial (Fin m) k →ₐ[k] P :=
      ((rename Sum.inr).restrictScalars k).comp (mapAlgHom (Algebra.ofId k E))
    have hA' : g.toRingHom.comp iA.toRingHom = u.toRingHom.comp pA.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [iA]
        change g (MvPolynomial.C (algebraMap k E r)) = algebraMap k T r
        exact (aeval_C _ _).trans (IsScalarTower.algebraMap_apply k E T r).symm
      · intro i
        simp [iA]
        exact aeval_X _ _
    have hB' : g.toRingHom.comp iB.toRingHom = v.toRingHom.comp pB.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [iB]
        change g (MvPolynomial.C (algebraMap k E r)) = algebraMap k T r
        exact (aeval_C _ _).trans (IsScalarTower.algebraMap_apply k E T r).symm
      · intro i
        simp [iB]
        exact aeval_X _ _
    have hIA (a : A) : g.toRingHom.IsIntegralElem (u a) :=
      integralElemMap _ _ _ _ hA' (hpA a)
    have hIB (b : B) : g.toRingHom.IsIntegralElem (v b) :=
      integralElemMap _ _ _ _ hB' (hpB b)
    have hIE (e : E) : g.toRingHom.IsIntegralElem (left e) := by
      have he : g (MvPolynomial.C e) = left e := aeval_C _ _
      rw [← he]
      exact g.toRingHom.isIntegralElem_map
    have hID (d : D) : g.toRingHom.IsIntegralElem (right d) := by
      induction d using TensorProduct.induction_on with
      | zero => simp [RingHom.isIntegralElem_zero]
      | tmul a b =>
        have he : u a * v b = right (a ⊗ₜ[k] b) := by
          change right (a ⊗ₜ[k] (1 : B)) * right ((1 : A) ⊗ₜ[k] b) = _
          rw [← map_mul]
          congr 1
          change (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) = _
          simp [tmul_mul_tmul]
        rw [← he]
        exact RingHom.IsIntegralElem.mul _ (hIA a) (hIB b)
      | add d₁ d₂ hi₁ hi₂ => simpa using RingHom.IsIntegralElem.add _ hi₁ hi₂
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact g.toRingHom.isIntegralElem_zero
    | tmul e d =>
      have he : left e * right d = e ⊗ₜ[k] d := by
        change (e ⊗ₜ[k] (1 : D)) * ((1 : E) ⊗ₜ[k] d) = _
        simp [tmul_mul_tmul]
      rw [← he]
      exact RingHom.IsIntegralElem.mul _ (hIE e) (hID d)
    | add t₁ t₂ hi₁ hi₂ => exact RingHom.IsIntegralElem.add _ hi₁ hi₂
  · have he : f.toRingHom.comp g.toRingHom =
        (aeval (R := E) (Sum.elim (fun i => fA (pA (X i))) (fun i => fB (pB (X i))))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro e
        change f (g (MvPolynomial.C e)) = _
        rw [show g (MvPolynomial.C e) = left e from aeval_C _ _]
        change f (e ⊗ₜ[k] (1 : D)) = aeval _ (MvPolynomial.C e)
        rw [aeval_C]
        change algebraMap E C e * (lift fA fB (fun _ _ => .all _ _)) 1 = _
        rw [map_one, mul_one]
      · rintro (i | i)
        · change f (g (X (Sum.inl i))) = _
          rw [show g (X (Sum.inl i)) = u (pA (X i)) from aeval_X _ _]
          change f ((1 : E) ⊗ₜ[k] (pA (X i) ⊗ₜ[k] (1 : B))) = _
          rw [show f ((1 : E) ⊗ₜ[k] (pA (X i) ⊗ₜ[k] (1 : B))) =
            (IsScalarTower.toAlgHom k E C) 1 * (fA (pA (X i)) * fB 1) from rfl]
          simp [aeval_X]
        · change f (g (X (Sum.inr i))) = _
          rw [show g (X (Sum.inr i)) = v (pB (X i)) from aeval_X _ _]
          change f ((1 : E) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] pB (X i))) = _
          rw [show f ((1 : E) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] pB (X i))) =
            (IsScalarTower.toAlgHom k E C) 1 * (fA 1 * fB (pB (X i))) from rfl]
          simp [aeval_X]
    rw [he]
    exact h

private theorem noNewConstants {k E D C : Type*} [Field k] [Field E] [CommRing D]
    [Field C] [Algebra k E] [Algebra k D] [Algebra k C]
    (e : E →ₐ[k] C) (d : D →ₐ[k] C)
    (h : Function.Injective (lift e d (fun _ _ => .all _ _)))
    (x : E) (hx : e x ∈ Subfield.closure (Set.range d)) :
    e x ∈ Set.range (algebraMap k C) := by
  obtain ⟨u, hu, v, hv, hquot⟩ := Subfield.mem_closure_iff.mp hx
  have hc : Subring.closure (Set.range d) ≤ d.toRingHom.range :=
    Subring.closure_le.mpr fun _ h => h
  obtain ⟨a, rfl⟩ := hc hu
  obtain ⟨b, rfl⟩ := hc hv
  change d a / d b = e x at hquot
  by_cases hv₀ : d b = 0
  · simp only [AlgHom.coe_toRingHom, hv₀, div_zero] at hquot
    exact ⟨0, (map_zero _).trans hquot⟩
  have hab : x ⊗ₜ[k] b = (1 : E) ⊗ₜ[k] a := by
    apply h
    simp only [lift_tmul, map_one, one_mul]
    exact ((div_eq_iff hv₀).mp hquot).symm
  have hb : b ≠ 0 := fun h => hv₀ (by simp [h])
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hb
  let l : E ⊗[k] D →ₗ[k] E :=
    (TensorProduct.rid k E).toLinearMap.comp (TensorProduct.map LinearMap.id φ)
  have hx' : x = algebraMap k E (φ a) := by
    simpa [l, hφ, Algebra.smul_def] using congrArg l hab
  exact ⟨φ a, by rw [hx', e.commutes]⟩

private theorem exists_transcendental_real (E : Subfield ℂ) [Countable E]
    (x : Set ℂ) (hx : x.Countable) :
    ∃ a : ℝ, Transcendental (IntermediateField.adjoin E x) (a : ℂ) := by
  let L := IntermediateField.adjoin E x
  have : Countable L := Cardinal.mk_le_aleph0_iff.mp <|
    (IntermediateField.cardinalMk_adjoin_le E x).trans <|
      sup_le (sup_le Cardinal.mk_le_aleph0 hx.le_aleph0) le_rfl
  have hc := (Algebraic.countable L ℂ).preimage Complex.ofReal_injective
  by_contra! h
  apply Cardinal.not_countable_real
  apply hc.mono
  intro a _
  exact not_not.mp (h a)

private theorem independentRealFin (E : Subfield ℂ) [Countable E] (n : ℕ) :
    ∃ x : Fin n → ℝ, AlgebraicIndependent E (fun i => (x i : ℂ)) := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, algebraicIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨a, ha⟩ :=
      exists_transcendental_real E (Set.range (fun i => (x i : ℂ))) (Set.countable_range _)
    let y : Option (Fin n) → ℝ := fun o => o.elim a x
    have hy : AlgebraicIndependent E (fun i => (y i : ℂ)) := by
      have ha' : Transcendental (Algebra.adjoin E (Set.range (fun i => (x i : ℂ)))) (a : ℂ) := by
        change Transcendental (IntermediateField.adjoin E _).toSubalgebra (a : ℂ) at ha
        apply Transcendental.of_tower_top_of_subalgebra_le _ ha
        exact Algebra.adjoin_le (IntermediateField.subset_adjoin E _)
      have h := (hx.option_iff_transcendental (a : ℂ)).mpr ha'
      convert h using 1
      ext i
      cases i <;> rfl
    exact ⟨fun i => y (finSuccEquiv n i), hy.comp _ (finSuccEquiv n).injective⟩

set_option maxHeartbeats 800000 in
private theorem independentConjugates (E : Subfield ℂ) [Countable E] (hI : Complex.I ∈ E)
    (n : ℕ) : ∃ z : Fin n → ℂ,
    AlgebraicIndependent E (Sum.elim z (fun j => star (z j))) := by
  let J : E := ⟨Complex.I, hI⟩
  have hJ : J ≠ 0 := fun h => Complex.I_ne_zero (congrArg Subtype.val h)
  let ι := Fin n ⊕ Fin n
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨u, hu⟩ := independentRealFin E (Fintype.card ι)
  let x : ι → ℝ := u ∘ e
  have hx : AlgebraicIndependent E (fun i => (x i : ℂ)) := hu.comp _ e.injective
  let P := MvPolynomial ι E
  let toPair : ι → P := Sum.elim
    (fun j => X (Sum.inl j) + C J * X (Sum.inr j))
    (fun j => X (Sum.inl j) - C J * X (Sum.inr j))
  let fromPair : ι → P := Sum.elim
    (fun j => C ((2 : E)⁻¹) * (X (Sum.inl j) + X (Sum.inr j)))
    (fun j => C ((2 * J)⁻¹) * (X (Sum.inl j) - X (Sum.inr j)))
  have h₂ : (2 : E) ≠ 0 := by norm_num
  have hhalf : (C ((2 : E)⁻¹) : P) + C ((2 : E)⁻¹) = 1 := by
    rw [← map_add, ← map_one (C : E →+* P)]
    congr 1
    field_simp <;> norm_num
  have hmul : (C J : P) * C ((2 * J)⁻¹) = C ((2 : E)⁻¹) := by
    rw [← map_mul]
    congr 1
    field_simp
  let toHom : P →ₐ[E] P := aeval toPair
  let fromHom : P →ₐ[E] P := aeval fromPair
  have hcomp : fromHom.comp toHom = AlgHom.id E P := by
    change (aeval fromPair).comp (aeval toPair) = AlgHom.id E P
    apply MvPolynomial.algHom_ext
    have hC : algebraMap E P J = C J := rfl
    rintro (i | i) <;>
      simp only [AlgHom.comp_apply, aeval_X, toPair, fromPair, Sum.elim_inl, Sum.elim_inr,
        map_add, map_sub, map_mul, aeval_C, hC, ← mul_assoc, hmul]
    · change _ = X (Sum.inl i)
      calc
        _ = (C ((2 : E)⁻¹) + C ((2 : E)⁻¹)) * X (Sum.inl i) := by ring
        _ = _ := by rw [hhalf, one_mul]
    · change _ = X (Sum.inr i)
      calc
        _ = (C ((2 : E)⁻¹) + C ((2 : E)⁻¹)) * X (Sum.inr i) := by ring
        _ = _ := by rw [hhalf, one_mul]
  have hleft : Function.LeftInverse fromHom toHom := fun p => DFunLike.congr_fun hcomp p
  have hinj : Function.Injective toHom := hleft.injective
  let z : Fin n → ℂ := fun j => (x (Sum.inl j) : ℂ) + Complex.I * (x (Sum.inr j) : ℂ)
  refine ⟨z, ?_⟩
  rw [algebraicIndependent_iff_injective_aeval]
  let ev : P →ₐ[E] ℂ := aeval (fun i => (x i : ℂ))
  have hmap : ev.comp toHom = aeval (Sum.elim z (fun j => star (z j))) := by
    change (aeval (fun i => (x i : ℂ))).comp (aeval toPair) = _
    apply MvPolynomial.algHom_ext
    have hCJ : algebraMap E ℂ J = Complex.I := rfl
    rintro (i | i) <;>
      simp [aeval_X, aeval_C, hCJ, toPair, z, sub_eq_add_neg, Complex.star_def, neg_mul]
  rw [← hmap]
  exact (algebraicIndependent_iff_injective_aeval.mp hx).comp hinj

private def tensorLiftRing {k A B T : Type*} [CommRing k] [CommRing A] [CommRing B]
    [CommRing T] [Algebra k A] [Algebra k B]
    (m : k →+* T) (a : A →+* T) (b : B →+* T)
    (ha : ∀ r, a (algebraMap k A r) = m r)
    (hb : ∀ r, b (algebraMap k B r) = m r) : A ⊗[k] B →+* T := by
  letI : Algebra k T := m.toAlgebra
  let F : A →ₐ[k] T := ⟨a, ha⟩
  let G : B →ₐ[k] T := ⟨b, hb⟩
  exact (lift F G (fun _ _ => .all _ _)).toRingHom

private def semilinearTensorHom {k A A' B B' : Type*} [CommRing k]
    [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    [Algebra k A] [Algebra k A'] [Algebra k B] [Algebra k B']
    (σ : k →+* k) (f : A →+* A') (g : B →+* B')
    (hf : ∀ x, f (algebraMap k A x) = algebraMap k A' (σ x))
    (hg : ∀ x, g (algebraMap k B x) = algebraMap k B' (σ x)) :
    A ⊗[k] B →+* A' ⊗[k] B' := by
  let T := A' ⊗[k] B'
  let a : A' →ₐ[k] T := includeLeft
  let b : B' →ₐ[k] T := includeRight
  let m : k →+* T := (algebraMap k T).comp σ
  apply tensorLiftRing m (a.toRingHom.comp f) (b.toRingHom.comp g)
  · intro x
    change a (f (algebraMap k A x)) = m x
    rw [hf]
    exact a.commutes (σ x)
  · intro x
    change b (g (algebraMap k B x)) = m x
    rw [hg]
    exact b.commutes (σ x)

private theorem semilinearTensorHom_tmul {k A A' B B' : Type*} [CommRing k]
    [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    [Algebra k A] [Algebra k A'] [Algebra k B] [Algebra k B']
    (σ : k →+* k) (f : A →+* A') (g : B →+* B')
    (hf : ∀ x, f (algebraMap k A x) = algebraMap k A' (σ x))
    (hg : ∀ x, g (algebraMap k B x) = algebraMap k B' (σ x)) (a : A) (b : B) :
    semilinearTensorHom σ f g hf hg (a ⊗ₜ[k] b) = f a ⊗ₜ[k] g b := by
  change (f a ⊗ₜ[k] (1 : B')) * ((1 : A') ⊗ₜ[k] g b) = _
  simp [tmul_mul_tmul]

private theorem semilinearTensorDomain {k A A' B B' : Type*} [CommRing k]
    [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    [Algebra k A] [Algebra k A'] [Algebra k B] [Algebra k B']
    (σ : k ≃+* k) (f : A ≃+* A') (g : B ≃+* B')
    (hf : ∀ x, f (algebraMap k A x) = algebraMap k A' (σ x))
    (hg : ∀ x, g (algebraMap k B x) = algebraMap k B' (σ x))
    (h : IsDomain (A ⊗[k] B)) : IsDomain (A' ⊗[k] B') := by
  have hf' (x : k) : f.symm (algebraMap k A' x) = algebraMap k A (σ.symm x) := by
    apply f.injective
    change f (f.symm _) = f (algebraMap k A (σ.symm x))
    rw [f.apply_symm_apply, hf, σ.apply_symm_apply]
  have hg' (x : k) : g.symm (algebraMap k B' x) = algebraMap k B (σ.symm x) := by
    apply g.injective
    change g (g.symm _) = g (algebraMap k B (σ.symm x))
    rw [g.apply_symm_apply, hg, σ.apply_symm_apply]
  let F := semilinearTensorHom σ.toRingHom f.toRingHom g.toRingHom hf hg
  let G := semilinearTensorHom σ.symm.toRingHom f.symm.toRingHom g.symm.toRingHom hf' hg'
  have hG : Function.Injective G := by
    refine Function.LeftInverse.injective (f := G) (g := F) ?_
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [F, G, semilinearTensorHom_tmul]
  exact hG.isDomain G

private def conjOn (S : Subfield ℂ) (hS : ∀ z ∈ S, star z ∈ S) : S ≃+* S :=
  RingEquiv.ofBijective ((Complex.conjAe.toRingHom.comp S.subtype).codRestrict S
    (fun z => hS z z.property)) <| by
      apply Function.Involutive.bijective
      intro z
      exact Subtype.ext (star_star (z : ℂ))

private theorem finiteTypeCountable {k A : Type*} [Field k] [Countable k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] : Countable A := by
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  have : Countable (MvPolynomial (Fin n) k) :=
    AddMonoidAlgebra.coeff_injective.countable
  exact hp.countable

private structure ConjugateCopy (A : Type*) where
  val : A

private def conjugateCopyEquiv (A : Type*) : ConjugateCopy A ≃ A where
  toFun := ConjugateCopy.val
  invFun := ConjugateCopy.mk
  left_inv := fun ⟨a⟩ => rfl
  right_inv := fun _ => rfl

private instance {A : Type*} [CommRing A] : CommRing (ConjugateCopy A) :=
  (conjugateCopyEquiv A).commRing

private theorem extendConjField (K : Subfield ℂ) [Countable K]
    (hK : ∀ z ∈ K, star z ∈ K) (hI : Complex.I ∈ K)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (hA : IsDomain (AlgebraicClosure K ⊗[K] A)) :
    ∃ (L : Subfield ℂ) (_ : Countable L) (hle : K ≤ L),
      (∀ z ∈ L, star z ∈ L) ∧ (∀ z ∈ L, IsIntegral K z → z ∈ K) ∧
      (let : Algebra K L := (Subfield.inclusion hle).toAlgebra; Nonempty (A →ₐ[K] L)) := by
  let E := algebraicClosure K ℂ
  let s := Complex.conjAe.toRingEquiv
  let σ := conjOn K hK
  have hcσ (x : K) : algebraMap K ℂ (σ x) = s (algebraMap K ℂ x) := rfl
  have hE (z : ℂ) (hz : IsIntegral K z) : IsIntegral K (s z) :=
    IsIntegral.map_of_comp_eq σ.toRingHom s.toRingHom (RingHom.ext hcσ) hz
  let τ : E ≃+* E := conjOn E.toSubfield (fun z hz => hE z hz)
  have hσ (x : K) : τ (algebraMap K E x) = algebraMap K E (σ x) := Subtype.ext rfl
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  let hAE : IsDomain (E ⊗[K] A) := geomBaseChange hA
  let aE : A →ₐ[K] E ⊗[K] A := includeRight
  have : IsDomain A := (includeRight_injective ((algebraMap K E).injective) :
    Function.Injective aE).isDomain aE
  obtain ⟨n, p, hp, hi⟩ := exists_integral_inj_algHom_of_fg K A
  have : Countable E.toSubfield := (Set.Countable.mono
    (fun _ hz => mem_algebraicClosure_iff.mp hz : (E.toSubfield : Set ℂ) ⊆ _)
    (Algebraic.countable K ℂ)).to_subtype
  have hIE : Complex.I ∈ E.toSubfield := E.algebraMap_mem ⟨_, hI⟩
  obtain ⟨z, hz⟩ := independentConjugates E.toSubfield hIE n
  have hzE : AlgebraicIndependent E z := hz.comp Sum.inl Sum.inl_injective
  have hzK : AlgebraicIndependent K z := AlgebraicIndependent.restrictScalars
    (RingHom.injective (algebraMap K E)) hzE
  obtain ⟨f, hf⟩ := extendEvaluation p hp hi hzK
  let B := ConjugateCopy A
  let b : A ≃+* B := (conjugateCopyEquiv A).ringEquiv.symm
  letI : Algebra K B := (b.toRingHom.comp ((algebraMap K A).comp σ.toRingHom)).toAlgebra
  have hb (x : K) : b (algebraMap K A x) = algebraMap K B (σ x) := by
    change b (algebraMap K A x) = b (algebraMap K A (σ (σ x)))
    have heq : σ (σ x) = x := Subtype.ext (star_star _)
    rw [heq]
  let hBE : IsDomain (E ⊗[K] B) := semilinearTensorDomain σ τ b hσ hb hAE
  let g : B →ₐ[K] ℂ :=
    ⟨s.toRingHom.comp (f.toRingHom.comp b.symm.toRingHom), fun x => by
      change s (f (b.symm (b (algebraMap K A (σ x))))) = algebraMap K ℂ x
      rw [b.symm_apply_apply, f.commutes, ← hcσ]
      exact congrArg (algebraMap K ℂ) (Subtype.ext (star_star _))⟩
  have hg (a : A) : g (b a) = s (f a) := by
    change s (f (b.symm (b a))) = _
    rw [b.symm_apply_apply]
  let q : MvPolynomial (Fin n) K →ₐ[K] B := aeval (fun i => b (p (X i)))
  let σp := MvPolynomial.map σ.toRingHom (σ := Fin n)
  have hq : q.toRingHom.comp σp = b.toRingHom.comp p.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change q (MvPolynomial.map σ.toRingHom (MvPolynomial.C x)) = b (p (MvPolynomial.C x))
      rw [MvPolynomial.map_C, aeval_C]
      change algebraMap K B (σ x) = b (p (algebraMap K _ x))
      rw [p.commutes, hb]
    · intro i
      change q (MvPolynomial.map σ.toRingHom (X i)) = b (p (X i))
      rw [MvPolynomial.map_X, aeval_X]
  have hqi : q.IsIntegral := by
    intro a
    obtain ⟨a, rfl⟩ := b.surjective a
    exact integralElemMap _ _ _ _ hq (hi a)
  have hz' : AlgebraicIndependent E
      (Sum.elim (fun i => f (p (X i))) (fun i => g (q (X i)))) := by
    have heq : Sum.elim (fun i => f (p (X i))) (fun i => g (q (X i))) =
        Sum.elim z (fun i => star (z i)) := by
      funext i
      rcases i with i | i
      · exact hf i
      · change g (aeval _ (X i)) = star (z i)
        rw [aeval_X, hg, hf]
        rfl
    rw [heq]
    exact hz
  let D := A ⊗[K] B
  let d : D →ₐ[K] ℂ := lift f g (fun _ _ => .all _ _)
  have hd_tmul (a : A) (y : B) : d (a ⊗ₜ[K] y) = f a * g y := rfl
  have hd := tensorEvaluationInjective hAE hBE p q hi hqi f g hz'
  let L := Subfield.closure (Set.range d)
  have hle : K ≤ L := by
    intro x hx
    apply Subfield.subset_closure
    exact ⟨algebraMap K D ⟨x, hx⟩, d.commutes _⟩
  have hr (t : D) : star (d t) ∈ L := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' =>
      obtain ⟨a', rfl⟩ := b.surjective a'
      change s (d (a ⊗ₜ[K] b a')) ∈ L
      have hh : s (d (a ⊗ₜ[K] b a')) = d (a' ⊗ₜ[K] b a) := by
        rw [hd_tmul, hd_tmul, map_mul, hg, hg]
        change s (f a) * star (star (f a')) = f a' * s (f a)
        rw [star_star, mul_comm]
      rw [hh]
      exact Subfield.subset_closure ⟨_, rfl⟩
    | add a a' ha ha' =>
      rw [map_add, star_add]
      exact L.add_mem ha ha'
  have hLc : ∀ z ∈ L, star z ∈ L := by
    have H : L ≤ L.comap s.toRingHom := Subfield.closure_le.mpr (by
      rintro _ ⟨t, rfl⟩
      exact hr t)
    exact fun _ h => H h
  have hLrel : ∀ w ∈ L, IsIntegral K w → w ∈ K := by
    intro w hw hi
    let wE : E := ⟨w, hi⟩
    obtain ⟨a, ha⟩ := noNewConstants (IsScalarTower.toAlgHom K E ℂ) d hd wE hw
    change (a : ℂ) = w at ha
    rw [← ha]
    exact a.property
  have : Countable A := finiteTypeCountable (k := K)
  have : Countable B := b.symm.injective.countable
  let sumTensors (l : List (A × B)) : D :=
    (l.map fun ab => ab.1 ⊗ₜ[K] ab.2).sum
  have ht : Function.Surjective sumTensors := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨[], rfl⟩
    | tmul a a' => exact ⟨[(a, a')], by simp [sumTensors]⟩
    | add x y hx hy =>
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨m, rfl⟩ := hy
      exact ⟨l ++ m, by simp [sumTensors]⟩
  have hDC : Countable D := ht.countable
  have hLC : Countable L := Cardinal.mk_le_aleph0_iff.mp <|
    (Subfield.cardinalMk_closure_le_max (Set.range d)).trans <|
      max_le (Set.countable_range d).le_aleph0 le_rfl
  let : Algebra K L := (Subfield.inclusion hle).toAlgebra
  have hfL (a : A) : f a ∈ L :=
    Subfield.subset_closure ⟨a ⊗ₜ[K] (1 : B), by rw [hd_tmul, map_one, mul_one]⟩
  let fL : A →ₐ[K] L :=
    ⟨f.toRingHom.codRestrict L.toSubring hfL, fun a => Subtype.ext (f.commutes a)⟩
  exact ⟨L, hLC, hle, hLc, hLrel, ⟨fL⟩⟩

private theorem ratCube (q : ℚ) : q ^ 3 ≠ 2 := by
  intro h
  have hn := congrArg Rat.num h
  norm_num [Rat.num_pow] at hn
  have hl : 1 < q.num := by
    by_contra! hc
    have hq : 0 ≤ q.num := by
      by_contra! hq
      have := (by decide : Odd 3).pow_neg hq
      omega
    have := pow_le_pow_left₀ hq hc 3
    norm_num at this
    omega
  have hu : 2 ≤ q.num := by omega
  have hh := pow_le_pow_left₀ (show (0 : ℤ) ≤ 2 by norm_num) hu 3
  norm_num at hh
  omega



private instance : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r) :=
  ⟨fun r hr => by linarith [sq_nonneg r]⟩

private abbrev Gaussian := QuadraticAlgebra ℚ (-1) 0

private def gaussianEmbedding : Gaussian →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I, by simp [Complex.I_mul_I]⟩

private abbrev gaussianSeed := gaussianEmbedding.toRingHom.fieldRange

private theorem gaussianCountable : Countable gaussianSeed := by
  have h : Function.Injective (fun x : Gaussian => (x.re, x.im)) := by
    intro x y h
    exact QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have : Countable Gaussian := h.countable
  exact (Set.countable_range gaussianEmbedding.toRingHom).to_subtype

private theorem gaussianImaginary : Complex.I ∈ gaussianSeed := by
  exact ⟨QuadraticAlgebra.omega, by simp [gaussianEmbedding, QuadraticAlgebra.lift]⟩

private theorem gaussianConj : ∀ z ∈ gaussianSeed, star z ∈ gaussianSeed := by
  rintro _ ⟨x, rfl⟩
  refine ⟨star x, ?_⟩
  change ((star x).re : ℚ) • (1 : ℂ) + ((star x).im : ℚ) • Complex.I =
    star (x.re • (1 : ℂ) + x.im • Complex.I)
  simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, Algebra.smul_def, neg_mul]

private theorem gaussianCube (ratCube : ∀ q : ℚ, q ^ 3 ≠ 2) : ∀ z ∈ gaussianSeed, z ^ 3 ≠ 2 := by
  rintro _ ⟨z, rfl⟩ hz
  have hz' : z ^ 3 = 2 := gaussianEmbedding.injective (by
    rw [map_pow, map_ofNat]
    exact hz)
  have hn : z.norm ^ 3 = 4 := by
    have h := congrArg (QuadraticAlgebra.norm (a := (-1 : ℚ)) (b := 0)) hz'
    change _ = QuadraticAlgebra.norm (2 : Gaussian) at h
    rw [map_pow, show QuadraticAlgebra.norm (2 : Gaussian) = (2 : ℚ) ^ 2 from
      QuadraticAlgebra.norm_natCast 2] at h
    norm_num at h
    exact h
  apply ratCube (2 / z.norm)
  rw [div_pow, hn]
  norm_num


private abbrev RealPart (S : Subfield ℂ) := S.comap Complex.ofRealHom

private def realPartInclusion (S : Subfield ℂ) : RealPart S →+* S :=
  (Complex.ofRealHom.comp (RealPart S).subtype).codRestrict S fun x => x.property

private theorem complexFieldFinite (S : Subfield ℂ) (hI : Complex.I ∈ S)
    (hc : ∀ z ∈ S, star z ∈ S) :
    let : Algebra (RealPart S) S := (realPartInclusion S).toAlgebra
    Module.Finite (RealPart S) S := by
  let F := RealPart S
  let j : F →+* S := realPartInclusion S
  let : Algebra F S := j.toAlgebra
  let I : S := ⟨Complex.I, hI⟩
  let f : F × F →ₗ[F] S :=
    { toFun := fun x => j x.1 + j x.2 * I
      map_add' := fun x y => by
        change j (x.1 + y.1) + j (x.2 + y.2) * I =
          (j x.1 + j x.2 * I) + (j y.1 + j y.2 * I)
        simp only [map_add]
        ring
      map_smul' := fun a x => by
        change j (a * x.1) + j (a * x.2) * I = j a * (j x.1 + j x.2 * I)
        simp only [map_mul]
        ring }
  apply Module.Finite.of_surjective f
  intro z
  have hstar : (star (z : ℂ)) ∈ S := hc _ z.property
  have hre : (z : ℂ).re ∈ F := by
    change (((z : ℂ).re : ℝ) : ℂ) ∈ S
    rw [Complex.re_eq_add_conj, ← Complex.star_def]
    exact S.div_mem (S.add_mem z.property hstar) (ofNat_mem S 2)
  have him : (z : ℂ).im ∈ F := by
    change (((z : ℂ).im : ℝ) : ℂ) ∈ S
    rw [Complex.im_eq_sub_conj, ← Complex.star_def]
    exact S.div_mem (S.sub_mem z.property hstar) (S.mul_mem (ofNat_mem S 2) hI)
  refine ⟨(⟨_, hre⟩, ⟨_, him⟩), Subtype.ext ?_⟩
  exact Complex.re_add_im (z : ℂ)

private theorem complexFieldLiftFinite (S : Subfield ℂ) (hI : Complex.I ∈ S)
    (hc : ∀ z ∈ S, star z ∈ S) :
    let : Algebra (RealPart S) S := (realPartInclusion S).toAlgebra
    let : Algebra (ULift.{u} (RealPart S)) (ULift.{v} S) := ULift.algebra' _ _
    Module.Finite (ULift.{u} (RealPart S)) (ULift.{v} S) := by
  let : Algebra (RealPart S) S := (realPartInclusion S).toAlgebra
  let : Algebra (ULift.{u} (RealPart S)) (ULift.{v} S) := ULift.algebra' _ _
  let : Module.Finite (RealPart S) S := complexFieldFinite S hI hc
  let e := (ULift.ringEquiv : ULift.{u} (RealPart S) ≃+* RealPart S).symm
  let : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : S →ₛₗ[e.toRingHom] ULift.{v} S :=
    { toFun := ULift.up
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective f ULift.up_surjective

private theorem realPartFormallyReal (S : Subfield ℂ) :
    IsFormallyReal (ULift.{u} (RealPart S)) := by
  let f := (ULift.ringEquiv : ULift.{u} (RealPart S) ≃+* RealPart S).toRingHom
  have hmap {s : ULift.{u} (RealPart S)} (h : IsSumNonzeroSq s) : IsSumNonzeroSq (f s) := by
    induction h with
    | sq ha => simpa only [map_mul] using IsSumNonzeroSq.sq (f.injective.ne ha)
    | sq_add ha _ ih =>
      simpa only [map_mul, map_add] using IsSumNonzeroSq.sq_add (f.injective.ne ha) ih
  exact ⟨fun h => IsFormallyReal.not_isSumNonzeroSq_zero (R := RealPart S)
    (by simpa only [map_zero] using hmap h)⟩

private theorem complexFieldLiftNotClosed (S : Subfield ℂ) (h : ∀ z ∈ S, z ^ 3 ≠ 2) :
    ¬ IsAlgClosed (ULift.{v} S) := by
  open Polynomial in
  intro hi
  let p : (ULift.{v} S)[X] := Polynomial.X ^ 3 - Polynomial.C 2
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by simp [p, degree_X_pow_sub_C])
  have hz' : z ^ 3 = 2 := by simpa [p, IsRoot, sub_eq_zero] using hz
  apply h (z.down : ℂ) z.down.property
  exact congrArg (fun w : ULift.{v} S => (w.down : ℂ)) hz'


private def polynomialQuotientBaseChange {k C ι : Type*} [Field k] [Field C] [Algebra k C]
    (I : Ideal (MvPolynomial ι k)) :
    C ⊗[k] (MvPolynomial ι k ⧸ I) ≃+*
      MvPolynomial ι C ⧸ I.map (MvPolynomial.map (algebraMap k C)) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := ι) k C
  let j : MvPolynomial ι k →ₐ[k] C ⊗[k] MvPolynomial ι k := includeRight
  have hej : e.toRingHom.comp j.toRingHom = MvPolynomial.map (algebraMap k C) := by
    apply RingHom.ext
    intro p
    change MvPolynomial.algebraTensorAlgEquiv k C (1 ⊗ₜ[k] p) =
      MvPolynomial.map (algebraMap k C) p
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  have hi : (I.map j.toRingHom).map e.toRingHom =
      I.map (MvPolynomial.map (algebraMap k C)) := by
    rw [Ideal.map_map, hej]
  let q := (tensorQuotientEquiv (R := k) C (MvPolynomial ι k) C I).toRingEquiv
  exact q.trans (Ideal.quotientEquiv _ _ e.toRingEquiv hi.symm)


private theorem polynomialDescend {ι : Type*} {S : ℕ → Subfield ℂ} (hS : Monotone S)
    (p : MvPolynomial ι (⨆ n, S n : Subfield ℂ)) :
    ∃ (n : ℕ) (q : MvPolynomial ι (S n)),
      MvPolynomial.map (Subfield.inclusion (le_iSup S n)) q = p := by
  classical
  have hb : ∃ n : ℕ, ∀ a ∈ p.coeffs, (a : ℂ) ∈ S n := by
    suffices h : ∀ F : Finset (⨆ n, S n : Subfield ℂ), ∃ n : ℕ, ∀ a ∈ F, (a : ℂ) ∈ S n from
      h p.coeffs
    intro F
    induction F using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a F _ ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨i, hi⟩ := (Subfield.mem_iSup_of_directed hS.directed_le).mp a.property
      refine ⟨max i j, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hS (le_max_left _ _) hi
      · exact hS (le_max_right _ _) (hj b hb)
  obtain ⟨n, hn⟩ := hb
  refine ⟨n, MvPolynomial.mem_range_map_iff_coeffs_subset.mpr ?_⟩
  intro a ha
  exact ⟨⟨a, hn a ha⟩, Subtype.ext rfl⟩



private abbrev Presentation (k : Type*) [Field k] :=
  Σ n : ℕ, List (MvPolynomial (Fin n) k)

private abbrev translate {k l : Type*} [Field k] [Field l] (f : k →+* l)
    (p : Presentation k) : Presentation l :=
  ⟨p.1, p.2.map (MvPolynomial.map f)⟩

private theorem translate_comp {k l m : Type*} [Field k] [Field l] [Field m]
    (f : k →+* l) (g : l →+* m) (p : Presentation k) :
    translate g (translate f p) = translate (g.comp f) p := by
  rcases p with ⟨n, ps⟩
  change Sigma.mk n _ = Sigma.mk n _
  apply congrArg (Sigma.mk n)
  change (ps.map (MvPolynomial.map f)).map (MvPolynomial.map g) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  exact MvPolynomial.map_map f g x

private def equations {k : Type*} [Field k] (p : Presentation k) :
    Ideal (MvPolynomial (Fin p.1) k) :=
  Ideal.span {q | q ∈ p.2}

private abbrev CoordinateRing {k : Type*} [Field k] (p : Presentation k) :=
  MvPolynomial (Fin p.1) k ⧸ equations p

private theorem equations_translate {k l : Type*} [Field k] [Field l] (f : k →+* l)
    (p : Presentation k) :
    (equations p).map (MvPolynomial.map f) = equations (translate f p) := by
  rw [equations, Ideal.map_span]
  congr 1
  ext q
  exact List.mem_map.symm

private def HasPointIn (p : Presentation ℂ) (S : Subfield ℂ) : Prop :=
  ∃ z : Fin p.1 → ℂ, (∀ i, z i ∈ S) ∧ ∀ q ∈ p.2, MvPolynomial.eval z q = 0

private theorem point_mono {p : Presentation ℂ} {S T : Subfield ℂ} (h : S ≤ T)
    (hp : HasPointIn p S) : HasPointIn p T := by
  obtain ⟨z, hz, hp⟩ := hp
  exact ⟨z, fun i => h (hz i), hp⟩

private def coordinateBaseChange {k C : Type*} [Field k] [Field C] [Algebra k C]
    (p : Presentation k) :
    C ⊗[k] CoordinateRing p ≃+* CoordinateRing (translate (algebraMap k C) p) :=
  (polynomialQuotientBaseChange (equations p)).trans
    (Ideal.quotEquivOfEq (equations_translate (algebraMap k C) p))

private theorem geomDescend {k E C A : Type*} [Field k] [Field E] [Field C]
    [CommRing A] [Algebra k A] [Algebra k E] [Algebra k C]
    (f : E →ₐ[k] C) (h : IsDomain (C ⊗[k] A)) : IsDomain (E ⊗[k] A) := by
  let g := Algebra.TensorProduct.map f (AlgHom.id k A)
  obtain ⟨r, hr⟩ := f.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.injective)
  have hg : Function.LeftInverse (TensorProduct.map r (LinearMap.id : A →ₗ[k] A)) g := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [g]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul e a =>
      have he : r (f e) = e := DFunLike.congr_fun hr e
      simp [g, he]
  exact hg.injective.isDomain g

private theorem extendPresentation (K : Subfield ℂ) [Countable K]
    (hK : ∀ z ∈ K, star z ∈ K) (hI : Complex.I ∈ K)
    (p : Presentation K) (hp : IsDomain (CoordinateRing (translate K.subtype p))) :
    ∃ (L : Subfield ℂ) (_ : Countable L), K ≤ L ∧ (∀ z ∈ L, star z ∈ L) ∧
      (∀ z ∈ L, IsIntegral K z → z ∈ K) ∧ HasPointIn (translate K.subtype p) L := by
  let A := CoordinateRing p
  have hA : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K (equations p))
      (Ideal.Quotient.mkₐ_surjective K (equations p))
  have hCp : IsDomain (CoordinateRing (translate (algebraMap K ℂ) p)) := hp
  let e := coordinateBaseChange (C := ℂ) p
  have hC : IsDomain (ℂ ⊗[K] A) := e.injective.isDomain e
  have hE : IsDomain (AlgebraicClosure K ⊗[K] A) :=
    geomDescend IsAlgClosed.lift hC
  obtain ⟨L, hLc, hle, hL, hrel, hf⟩ := extendConjField K hK hI A hE
  let : Algebra K L := (Subfield.inclusion hle).toAlgebra
  obtain ⟨f⟩ := hf
  let fC : A →ₐ[K] ℂ := ⟨L.subtype.comp f.toRingHom, fun x => by
    change (f (algebraMap K A x) : ℂ) = x
    rw [f.commutes]
    rfl⟩
  let g : MvPolynomial (Fin p.1) K →ₐ[K] ℂ :=
    fC.comp (Ideal.Quotient.mkₐ K (equations p))
  refine ⟨L, hLc, hle, hL, hrel, fun i => g (X i), fun i => (f (Ideal.Quotient.mk _ (X i))).property, ?_⟩
  change ∀ q ∈ p.2.map (MvPolynomial.map K.subtype), MvPolynomial.eval (fun i => g (X i)) q = 0
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  rw [MvPolynomial.eval_map]
  change (MvPolynomial.aeval (fun i => g (X i))) r = 0
  rw [show MvPolynomial.aeval (fun i => g (X i)) = g by
    ext i
    exact MvPolynomial.aeval_X _ i]
  have he : Ideal.Quotient.mk (equations p) r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr)
  change fC (Ideal.Quotient.mk (equations p) r) = 0
  rw [he, map_zero]

private structure Stage where
  carrier : Subfield ℂ
  countable : Countable carrier
  imaginary : Complex.I ∈ carrier
  conj_mem : ∀ z ∈ carrier, star z ∈ carrier
  cube_ne : ∀ z ∈ carrier, z ^ 3 ≠ 2

private theorem stagePoint (K : Stage) (p : Presentation K.carrier) :
    ∃ L : Stage, K.carrier ≤ L.carrier ∧
      (IsDomain (CoordinateRing (translate K.carrier.subtype p)) →
        HasPointIn (translate K.carrier.subtype p) L.carrier) := by
  classical
  by_cases hp : IsDomain (CoordinateRing (translate K.carrier.subtype p))
  · let : Countable K.carrier := K.countable
    obtain ⟨L, hc, hle, hj, hrel, hx⟩ := extendPresentation K.carrier K.conj_mem K.imaginary p hp
    refine ⟨⟨L, hc, hle K.imaginary, hj, ?_⟩, hle, fun _ => hx⟩
    intro z hz he
    have hi : IsIntegral K.carrier z := by
      refine ⟨Polynomial.X ^ 3 - Polynomial.C 2, Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
      simp [he, map_ofNat]
    exact K.cube_ne z (hrel z hz hi) he
  · exact ⟨K, le_rfl, fun h => False.elim (hp h)⟩

private theorem stageSup (S : ℕ → Stage) (hS : Monotone (fun n => (S n).carrier)) :
    ∃ L : Stage, L.carrier = ⨆ n, (S n).carrier := by
  let K : Subfield ℂ := ⨆ n, (S n).carrier
  have hm : ∀ z : ℂ, z ∈ K ↔ ∃ n, z ∈ (S n).carrier :=
    fun _ => Subfield.mem_iSup_of_directed hS.directed_le
  have hcount : Countable K := by
    have he : (K : Set ℂ) = ⋃ n : ℕ, ((S n).carrier : Set ℂ) := by
      ext z
      exact (hm z).trans Set.mem_iUnion.symm
    have hc : (K : Set ℂ).Countable := by
      rw [he]
      exact Set.countable_iUnion fun n => (S n).countable
    exact hc
  refine ⟨⟨K, hcount, (hm _).mpr ⟨0, (S 0).imaginary⟩, ?_, ?_⟩, rfl⟩
  · intro z hz
    obtain ⟨n, hn⟩ := (hm z).mp hz
    exact (hm _).mpr ⟨n, (S n).conj_mem z hn⟩
  · intro z hz
    obtain ⟨n, hn⟩ := (hm z).mp hz
    exact (S n).cube_ne z hn

private theorem countablePresentations (K : Stage) : Countable (Presentation K.carrier) := by
  let : Countable K.carrier := K.countable
  have (n : ℕ) : Countable (MvPolynomial (Fin n) K.carrier) :=
    AddMonoidAlgebra.coeff_injective.countable
  unfold Presentation
  infer_instance

private def visit (K : Stage) (p : ℕ → Presentation K.carrier) :
    ℕ → { L : Stage // K.carrier ≤ L.carrier }
  | 0 => ⟨K, le_rfl⟩
  | n + 1 =>
    let L := visit K p n
    let q := translate (Subfield.inclusion L.property) (p n)
    let h := stagePoint L.val q
    ⟨h.choose, L.property.trans h.choose_spec.1⟩

private theorem visitMonotone (K : Stage) (p : ℕ → Presentation K.carrier) :
    Monotone (fun n => (visit K p n).val.carrier) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (stagePoint (visit K p n).val
      (translate (Subfield.inclusion (visit K p n).property) (p n))).choose_spec.1

private theorem visitPoint (K : Stage) (p : ℕ → Presentation K.carrier) (n : ℕ)
    (h : IsDomain (CoordinateRing (translate K.carrier.subtype (p n)))) :
    HasPointIn (translate K.carrier.subtype (p n)) (visit K p (n + 1)).val.carrier := by
  let L := visit K p n
  let q := translate (Subfield.inclusion L.property) (p n)
  have hq : translate L.val.carrier.subtype q = translate K.carrier.subtype (p n) :=
    translate_comp _ _ _
  change HasPointIn (translate K.carrier.subtype (p n)) (stagePoint L.val q).choose.carrier
  rw [← hq] at h ⊢
  exact (stagePoint L.val q).choose_spec.2 h

private theorem completeStage (K : Stage) :
    ∃ L : Stage, K.carrier ≤ L.carrier ∧
      ∀ p : Presentation K.carrier,
        IsDomain (CoordinateRing (translate K.carrier.subtype p)) →
        HasPointIn (translate K.carrier.subtype p) L.carrier := by
  let : Countable (Presentation K.carrier) := countablePresentations K
  let : Nonempty (Presentation K.carrier) := ⟨⟨0, []⟩⟩
  obtain ⟨p, hp⟩ := exists_surjective_nat (Presentation K.carrier)
  obtain ⟨L, hL⟩ := stageSup (fun n => (visit K p n).val) (visitMonotone K p)
  have hn (n : ℕ) : (visit K p n).val.carrier ≤ L.carrier := by
    rw [hL]
    exact le_iSup (fun n => (visit K p n).val.carrier) n
  refine ⟨L, hn 0, ?_⟩
  intro q hq
  obtain ⟨n, rfl⟩ := hp q
  exact point_mono (hn (n + 1)) (visitPoint K p n hq)

private def rounds (K : Stage) : ℕ → Stage
  | 0 => K
  | n + 1 => (completeStage (rounds K n)).choose

private theorem roundsMonotone (K : Stage) : Monotone (fun n => (rounds K n).carrier) :=
  monotone_nat_of_le_succ fun n => (completeStage (rounds K n)).choose_spec.1

private def finalStage (K : Stage) : Stage :=
  (stageSup (rounds K) (roundsMonotone K)).choose

private theorem finalStage_eq (K : Stage) :
    (finalStage K).carrier = ⨆ n, (rounds K n).carrier :=
  (stageSup (rounds K) (roundsMonotone K)).choose_spec



private theorem listDescend {ι : Type*} {S : ℕ → Subfield ℂ} (hS : Monotone S)
    (ps : List (MvPolynomial ι (⨆ n, S n : Subfield ℂ))) :
    ∃ (n : ℕ) (qs : List (MvPolynomial ι (S n))),
      qs.map (MvPolynomial.map (Subfield.inclusion (le_iSup S n))) = ps := by
  induction ps with
  | nil => exact ⟨0, [], rfl⟩
  | cons p ps ih =>
    obtain ⟨i, q, hq⟩ := polynomialDescend hS p
    obtain ⟨j, qs, hqs⟩ := ih
    let n := max i j
    let f := Subfield.inclusion (hS (le_max_left i j))
    let g := Subfield.inclusion (hS (le_max_right i j))
    let h := Subfield.inclusion (le_iSup S n)
    refine ⟨n, MvPolynomial.map f q :: qs.map (MvPolynomial.map g), ?_⟩
    have hf : h.comp f = Subfield.inclusion (le_iSup S i) := rfl
    have hg : h.comp g = Subfield.inclusion (le_iSup S j) := rfl
    change (MvPolynomial.map h (MvPolynomial.map f q)) ::
      (qs.map (MvPolynomial.map g)).map (MvPolynomial.map h) = p :: ps
    rw [MvPolynomial.map_map, hf, hq, List.map_map]
    apply congrArg (List.cons p)
    rw [← hqs]
    apply List.map_congr_left
    intro x _
    rw [Function.comp_apply, MvPolynomial.map_map, hg]

private abbrev FinalField (K : Stage) : Subfield ℂ := ⨆ n, (rounds K n).carrier

private theorem finalPoint (K : Stage) (p : Presentation (FinalField K))
    (hp : IsDomain (CoordinateRing (translate (FinalField K).subtype p))) :
    HasPointIn (translate (FinalField K).subtype p) (FinalField K) := by
  obtain ⟨m, qs, hqs⟩ := listDescend (roundsMonotone K) p.2
  let q : Presentation (rounds K m).carrier := ⟨p.1, qs⟩
  let f := Subfield.inclusion (le_iSup (fun n => (rounds K n).carrier) m)
  have heq : translate f q = p := by
    obtain ⟨n, ps⟩ := p
    exact congrArg (Sigma.mk n) hqs
  have heq' : translate (rounds K m).carrier.subtype q =
      translate (FinalField K).subtype p := by
    rw [← heq, translate_comp] <;> rfl
  have hq := (completeStage (rounds K m)).choose_spec.2 q (heq'.symm ▸ hp)
  exact point_mono (le_iSup (fun n => (rounds K n).carrier) (m + 1)) (heq' ▸ hq)

private theorem pacOfComplexPoints {k : Type*} [Field k] (j : k →+* ℂ)
    (getPoint : ∀ p : Presentation k, IsDomain (CoordinateRing (translate j p)) →
      ∃ a : Fin p.1 → k, ∀ q ∈ p.2,
        MvPolynomial.eval (fun i => j (a i)) (MvPolynomial.map j q) = 0) :
    S_mo_137841.IsPseudoAlgebraicallyClosed k := by
  classical
  intro A _ _ _ hA
  letI : Algebra k ℂ := j.toAlgebra
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  obtain ⟨s, hs⟩ := (RingHom.ker f.toRingHom).fg_of_isNoetherianRing
  let p : Presentation k := ⟨n, s.toList⟩
  have hi : equations p = RingHom.ker f.toRingHom := by
    change Ideal.span {q | q ∈ s.toList} = _
    simpa using hs
  let e : CoordinateRing p ≃ₐ[k] A :=
    (Ideal.quotientEquivAlgOfEq k hi).trans (Ideal.quotientKerAlgEquivOfSurjective hf)
  have hC : IsDomain (ℂ ⊗[k] A) := geomBaseChange hA
  let t : ℂ ⊗[k] CoordinateRing p ≃ₐ[k] ℂ ⊗[k] A :=
    Algebra.TensorProduct.congr (.refl : ℂ ≃ₐ[k] ℂ) e
  have : IsDomain (ℂ ⊗[k] CoordinateRing p) := t.injective.isDomain t
  have hp : IsDomain (CoordinateRing (translate j p)) :=
    (coordinateBaseChange (C := ℂ) p).symm.injective.isDomain _
  obtain ⟨a, ha⟩ := getPoint p hp
  have hw (q : MvPolynomial (Fin p.1) k) (h : q ∈ p.2) : MvPolynomial.aeval a q = 0 := by
    apply j.injective
    rw [map_zero, MvPolynomial.map_aeval]
    change MvPolynomial.eval₂ (j.comp (algebraMap k k)) (fun i => j (a i)) q = 0
    rw [Algebra.algebraMap_self, RingHom.comp_id]
    exact (MvPolynomial.eval_map j _ q).symm.trans (ha q h)
  have hm : equations p ≤ RingHom.ker (MvPolynomial.aeval a).toRingHom :=
    Ideal.span_le.mpr hw
  exact ⟨(Ideal.Quotient.liftₐ (equations p) (MvPolynomial.aeval a) (fun q h => hm h)).comp
    e.symm.toAlgHom⟩

private theorem finalFieldPAC (K : Stage) :
    S_mo_137841.IsPseudoAlgebraicallyClosed (ULift.{v} (FinalField K)) := by
  let S := FinalField K
  let k := ULift.{v} S
  let d : k →+* S := ULift.ringEquiv.toRingHom
  let j : k →+* ℂ := S.subtype.comp d
  apply pacOfComplexPoints j
  intro p hp
  have he : translate S.subtype (translate d p) = translate j p := translate_comp _ _ _
  obtain ⟨z, hz, hq⟩ : HasPointIn (translate j p) S :=
    he ▸ finalPoint K (translate d p) (he.symm ▸ hp)
  refine ⟨fun i => ULift.up (⟨z i, hz i⟩ : S), fun q h => ?_⟩
  exact hq _ (List.mem_map.mpr ⟨q, h, rfl⟩)

private def initialStage : Stage :=
  ⟨gaussianSeed, gaussianCountable, gaussianImaginary, gaussianConj, gaussianCube ratCube⟩

private theorem finalFieldImaginary (K : Stage) : Complex.I ∈ FinalField K := by
  have h : (finalStage K).carrier = FinalField K := finalStage_eq K
  rw [← h]
  exact (finalStage K).imaginary

private theorem finalFieldConj (K : Stage) : ∀ z ∈ FinalField K, star z ∈ FinalField K := by
  have h : (finalStage K).carrier = FinalField K := finalStage_eq K
  rw [← h]
  exact (finalStage K).conj_mem

private theorem finalFieldCube (K : Stage) : ∀ z ∈ FinalField K, z ^ 3 ≠ 2 := by
  have h : (finalStage K).carrier = FinalField K := finalStage_eq K
  rw [← h]
  exact (finalStage K).cube_ne

end
end OMA.Mo137841

open OMA.Mo137841

theorem OMA.solution : type_of% @OMA.S_mo_137841.main := by
  let K := FinalField initialStage
  let : Algebra (RealPart K) K := (realPartInclusion K).toAlgebra
  refine ⟨ULift (RealPart K), ULift K, inferInstance, inferInstance, ULift.algebra' _ _,
    realPartFormallyReal K, complexFieldLiftFinite K (finalFieldImaginary initialStage)
      (finalFieldConj initialStage), finalFieldPAC initialStage,
    complexFieldLiftNotClosed K (finalFieldCube initialStage)⟩

