import OMAStatements.S_mo_120776
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.CategoryTheory.Sites.LocalProperties

/- Crux: ∀ (E : puncturedPlane.Modules), IsVectorBundle E →
  ∃ (M : ModuleCat PlaneRing), Module.Finite PlaneRing M ∧
    Module.Projective PlaneRing M ∧ Nonempty ((tilde M).restrict puncturedOpen.ι ≅ E). -/

open AlgebraicGeometry CategoryTheory OMA.S_mo_120776

section

open Polynomial

private def PairDivisible (R M : Type*) [CommRing R] [AddCommMonoid M] [Module R M] : Prop :=
  ∀ (p b : R), Prime p → ¬ p ∣ b → ∀ (u w : M), b • u = p • w → ∃ t : M, p • t = u

private theorem PairDivisible.of_equiv {R M N : Type*} [CommRing R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (h : PairDivisible R M) : PairDivisible R N := by
  intro p b hp hb u w hEq
  obtain ⟨t, ht⟩ := h p b hp hb (e.symm u) (e.symm w) (by
    simpa only [map_smul] using congrArg e.symm hEq)
  refine ⟨e t, ?_⟩
  simpa only [map_smul, e.apply_symm_apply] using congrArg e ht

private theorem mem_of_smul_pair {R V : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V] (L : Submodule R V)
    (hL : PairDivisible R L) {p b : R} (hp : Prime p) (hb : ¬ p ∣ b) {v : V}
    (hpv : p • v ∈ L) (hbv : b • v ∈ L) : v ∈ L := by
  let u : L := ⟨p • v, hpv⟩
  let w : L := ⟨b • v, hbv⟩
  obtain ⟨t, ht⟩ := hL p b hp hb u w (Subtype.ext (smul_comm b p v))
  exact (smul_right_injective V hp.ne_zero (congrArg Subtype.val ht)) ▸ t.property

private theorem dualPairDivisible (R N : Type*) [CommRing R] [IsDomain R]
    [AddCommGroup N] [Module R N] : PairDivisible R (Module.Dual R N) := by
  classical
  intro p b hp hb u w hEq
  have hdvd (x : N) : ∃ c : R, u x = p * c := by
    have h := DFunLike.congr_fun hEq x
    change b * u x = p * w x at h
    exact (hp.dvd_mul.mp ⟨w x, h⟩).resolve_left hb
  choose t ht using hdvd
  let f : Module.Dual R N :=
    { toFun := t
      map_add' := fun x y => mul_left_cancel₀ hp.ne_zero (by
        rw [mul_add, ← ht, ← ht, ← ht, map_add])
      map_smul' := fun a x => mul_left_cancel₀ hp.ne_zero (by
        change p * t (a • x) = p * (a * t x)
        rw [← ht, map_smul, smul_eq_mul, mul_left_comm, ← ht]) }
  exact ⟨f, LinearMap.ext (fun x => (ht x).symm)⟩

private abbrev A := Polynomial ℂ
private abbrev B := Polynomial A

private noncomputable def reduction (a : ℂ) : B →+* A := Polynomial.mapRingHom (evalRingHom a)

private theorem reduction_eq_zero_iff (a : ℂ) (q : B) :
    reduction a q = 0 ↔ (C (X - C a) : B) ∣ q := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp [reduction, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

private theorem shrink_multiplier {V : Type*} [AddCommGroup V] [Module B V]
    [Module.IsTorsionFree B V] (L : Submodule B V) (hL : PairDivisible B L)
    (a : ℂ) (g : A) (hcontain : ∀ v : V, (C (X - C a) * C g : B) • v ∈ L)
    {w : V} {b : B} (hb : reduction a b ≠ 0)
    (hW : ∃ v : V, b • w - (C (X - C a) : B) • v ∈ L) :
    (C g : B) • w ∈ L := by
  obtain ⟨v, hv⟩ := hW
  let p : B := C (X - C a)
  have hp : Prime p := Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C a)
  have hb' : ¬ p ∣ b := fun h => hb ((reduction_eq_zero_iff a b).mpr h)
  apply mem_of_smul_pair L hL hp hb'
  · simpa only [smul_smul] using hcontain w
  · have h := L.add_mem (L.smul_mem (C g) hv) (hcontain v)
    simpa only [p, smul_sub, smul_comm (C g : B), smul_smul, sub_add_cancel] using h

private noncomputable def sectionMap : A →+* B := Polynomial.mapRingHom (C : ℂ →+* A)

private theorem reduction_section (a : ℂ) (q : A) : reduction a (sectionMap q) = q := by
  ext k
  simp [sectionMap, reduction]

private noncomputable def reduceVec (a : ℂ) {I : Type*} :
    (I → B) →ₛₗ[reduction a] (I → A) where
  toFun v i := reduction a (v i)
  map_add' v w := by funext i; exact map_add (reduction a) _ _
  map_smul' b v := by funext i; exact map_mul (reduction a) _ _

private theorem reduceVec_eq_zero {I : Type*} (a : ℂ) (v : I → B)
    (hv : reduceVec a v = 0) : ∃ w : I → B, v = (C (X - C a) : B) • w := by
  classical
  have hd i := (reduction_eq_zero_iff a (v i)).mp (congrFun hv i)
  choose w hw using hd
  exact ⟨w, funext hw⟩

private theorem decomposition_of_surjection {R V Q : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    (q : V →ₗ[R] Q) (hq : Function.Surjective q) :
    ∃ e : V ≃ₗ[R] LinearMap.ker q × Q, ∀ v, (e v).2 = q v := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hs' (x : Q) : q (s x) = x := DFunLike.congr_fun hs x
  let proj := (LinearMap.id - s.comp q).codRestrict (LinearMap.ker q) (by
    intro v
    change q (v - s (q v)) = 0
    rw [map_sub, hs', sub_self])
  let f := proj.prod q
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro v w h
    have h₁ : v - s (q v) = w - s (q w) :=
      congrArg (fun x : LinearMap.ker q × Q => x.1.val) h
    have h₂ : q v = q w := congrArg Prod.snd h
    rw [h₂] at h₁
    exact sub_left_inj.mp h₁
  · rintro ⟨v, w⟩
    have hv : q v = 0 := v.property
    have h : q (v.val + s w) = w := by rw [map_add, hv, hs', zero_add]
    refine ⟨v.val + s w, Prod.ext (Subtype.ext ?_) h⟩
    change v.val + s w - s (q (v.val + s w)) = v.val
    rw [h, add_sub_cancel_right]

private theorem lift_coordinates {I J : Type*} [Fintype I] [Fintype J]
    (a : ℂ) (e : (I → A) ≃ₗ[A] (J → A)) :
    ∃ l : (I → B) ≃ₗ[B] (J → B), ∀ v, reduceVec a (l v) = e (reduceVec a v) := by
  classical
  let m := LinearMap.toMatrix' e.toLinearMap
  let n := LinearMap.toMatrix' e.symm.toLinearMap
  have hnm : n * m = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    simp [m, n]
  have hmn : m * n = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    simp [m, n]
  let l : (I → B) ≃ₗ[B] (J → B) :=
    { (m.map sectionMap).toLin' with
      invFun := (n.map sectionMap).toLin'
      left_inv := by
        intro v
        change (n.map sectionMap).toLin' ((m.map sectionMap).toLin' v) = v
        rw [← Matrix.toLin'_mul_apply, ← Matrix.map_mul, hnm, Matrix.map_one sectionMap (map_zero sectionMap) (map_one sectionMap), Matrix.toLin'_one]
        rfl
      right_inv := by
        intro v
        change (m.map sectionMap).toLin' ((n.map sectionMap).toLin' v) = v
        rw [← Matrix.toLin'_mul_apply, ← Matrix.map_mul, hmn, Matrix.map_one sectionMap (map_zero sectionMap) (map_one sectionMap), Matrix.toLin'_one]
        rfl }
  refine ⟨l, fun v => ?_⟩
  have hm : (m.map sectionMap).map (reduction a) = m := by
    apply Matrix.ext
    intro i j
    exact reduction_section a (m i j)
  change (fun j => reduction a (((m.map sectionMap).toLin' v) j)) = e (reduceVec a v)
  change (fun j => reduction a (((m.map sectionMap).mulVec v) j)) = e (reduceVec a v)
  funext j
  rw [RingHom.map_mulVec, hm]
  exact congrFun (DFunLike.congr_fun (Matrix.toLin'_toMatrix' e.toLinearMap) _) j

private theorem free_preimage {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (a : ℂ) (S : Submodule A (I → A)) (e : (I → A) ≃ₗ[A] (J ⊕ K → A))
    (he : ∀ v, v ∈ S ↔ ∀ k, e v (Sum.inr k) = 0) :
    Module.Free B (S.comap (reduceVec a)) := by
  classical
  obtain ⟨l, hl⟩ := lift_coordinates a e
  let p : B := C (X - C a)
  have hp : p ≠ 0 := (Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C a)).ne_zero
  let d : (J ⊕ K → B) →ₗ[B] (J ⊕ K → B) :=
    { toFun := fun v i => Sum.elim (fun j => v (.inl j)) (fun k => p * v (.inr k)) i
      map_add' := by
        intro v w
        funext i
        cases i <;> simp [mul_add]
      map_smul' := by
        intro c v
        funext i
        cases i with
        | inl j => rfl
        | inr k =>
          change p * (c * v (.inr k)) = c * (p * v (.inr k))
          exact mul_left_comm p c _ }
  have hd : Function.Injective d := by
    intro v w h
    funext i
    have hi := congrFun h i
    cases i with
    | inl j => exact hi
    | inr k => exact mul_left_cancel₀ hp hi
  have hmem (v : I → B) : v ∈ S.comap (reduceVec a) ↔
      ∀ k, p ∣ l v (Sum.inr k) := by
    change reduceVec a v ∈ S ↔ _
    rw [he, ← hl]
    exact forall_congr' fun k => reduction_eq_zero_iff a (l v (.inr k))
  let f := (l.symm.toLinearMap.comp d).codRestrict (S.comap (reduceVec a)) (by
    intro v
    rw [hmem]
    intro k
    change p ∣ l (l.symm (d v)) (.inr k)
    rw [l.apply_symm_apply]
    exact dvd_mul_right _ _)
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      exact hd (l.symm.injective (congrArg Subtype.val h))
    · intro v
      have hv := (hmem v.val).mp v.property
      choose c hc using hv
      let u : J ⊕ K → B := Sum.elim (fun j => l v.val (.inl j)) c
      have hu : d u = l v.val := by
        funext i
        cases i with
        | inl j => rfl
        | inr k => exact (hc k).symm
      refine ⟨u, Subtype.ext ?_⟩
      change l.symm (d u) = v.val
      rw [hu, l.symm_apply_apply]
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f hf)

private theorem free_enlargement {I : Type} [Fintype I] (L : Submodule B (I → B))
    (hL : PairDivisible B L) (a : ℂ) (g : A)
    (h : ∀ v : I → B, (C (X - C a) * C g : B) • v ∈ L) :
    ∃ W : Submodule B (I → B), Module.Free B W ∧ L ≤ W ∧
      ∀ w : I → B, w ∈ W → (C g : B) • w ∈ L := by
  classical
  letI : RingHomSurjective (reduction a) :=
    ⟨fun y => ⟨sectionMap y, reduction_section a y⟩⟩
  let Lbar := L.map (reduceVec a)
  let T := Submodule.torsion A ((I → A) ⧸ Lbar)
  let q := T.mkQ.comp Lbar.mkQ
  have hq : Function.Surjective q := T.mkQ_surjective.comp Lbar.mkQ_surjective
  letI : Module.Free A (((I → A) ⧸ Lbar) ⧸ T) :=
    inferInstance
  obtain ⟨e, he⟩ := decomposition_of_surjection q hq
  let d := Module.Free.chooseBasis A (LinearMap.ker q)
  let b := Module.Free.chooseBasis A (((I → A) ⧸ Lbar) ⧸ T)
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex A (LinearMap.ker q))
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex A (((I → A) ⧸ Lbar) ⧸ T))
  let e' := e.trans ((d.equivFun.prodCongr b.equivFun).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ A A).symm)
  let W := (LinearMap.ker q).comap (reduceVec a)
  refine ⟨W, free_preimage a (LinearMap.ker q) e' (fun v => ?_), ?_, ?_⟩
  · change q v = 0 ↔ ∀ k, e' v (.inr k) = 0
    simp only [e', LinearEquiv.trans_apply, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr,
      LinearEquiv.prodCongr_apply, he]
    rw [← funext_iff]
    change q v = 0 ↔ b.equivFun (q v) = 0
    rw [← map_zero b.equivFun, b.equivFun.injective.eq_iff]
  · intro w hw
    change T.mkQ (Lbar.mkQ (reduceVec a w)) = 0
    have hz : Lbar.mkQ (reduceVec a w) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
    rw [hz, map_zero]
  · intro w hw
    change q (reduceVec a w) = 0 at hw
    have ht : Lbar.mkQ (reduceVec a w) ∈ T := by
      rw [← Submodule.ker_mkQ T]
      exact hw
    obtain ⟨b, hb⟩ := (Submodule.mem_torsion_iff _).mp ht
    let c := sectionMap (b : A)
    have hc : reduction a c ≠ 0 := by
      rw [reduction_section]
      exact nonZeroDivisors.coe_ne_zero b
    have hm : (b : A) • reduceVec a w ∈ Lbar := by
      rw [← Submodule.ker_mkQ Lbar, LinearMap.mem_ker]
      rw [map_smul]
      exact hb
    obtain ⟨v, hv, hrv⟩ := Submodule.mem_map.mp hm
    have hz : reduceVec a (c • w - v) = 0 := by
      rw [map_sub, map_smulₛₗ, hrv, reduction_section, sub_self]
    obtain ⟨u, hu⟩ := reduceVec_eq_zero a _ hz
    exact shrink_multiplier L hL a g h hc ⟨u, by rw [← hu, sub_sub_cancel]; exact hv⟩

private theorem lattice_free (f : A) (hf : f ≠ 0) {I : Type} [Fintype I]
    (L : Submodule B (I → B)) (hpair : PairDivisible B L)
    (hL : ∀ v : I → B, (C f : B) • v ∈ L) : Module.Free B L := by
  classical
  let P (d : ℕ) := ∀ (f : A), f.natDegree = d → f ≠ 0 → ∀ (I : Type)
    [Fintype I] (L : Submodule B (I → B)) (hpair : PairDivisible B L),
      (∀ v : I → B, (C f : B) • v ∈ L) → Module.Free B L
  have H (d : ℕ) : P d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro f hfd hf I _ L hpair hL
      by_cases hz : f.natDegree = 0
      · have hu : IsUnit (C f : B) := by
          obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hz
          have hc : c ≠ 0 := fun hc => hf (hc ▸ map_zero C)
          exact (isUnit_iff_ne_zero.mpr hc).map (C : ℂ →+* A) |>.map (C : A →+* B)
        obtain ⟨u, hu⟩ := hu
        have heq : L = ⊤ := by
          rw [eq_top_iff]
          intro v _
          simpa [← hu, smul_smul] using hL ((↑u⁻¹ : B) • v)
        exact Module.Free.of_equiv (LinearEquiv.ofTop L heq).symm
      · have hdf : 0 < f.degree := by
          exact lt_of_not_ge fun hh => hz (natDegree_eq_zero_iff_degree_le_zero.mpr hh)
        obtain ⟨a, ha⟩ := Complex.exists_root hdf
        obtain ⟨g, hg⟩ := (Polynomial.dvd_iff_isRoot.mpr ha)
        have hg0 : g ≠ 0 := by intro hg0; exact hf (hg.trans (by simp [hg0]))
        have hgd : g.natDegree < d := by
          rw [← hfd, hg, natDegree_mul (X_sub_C_ne_zero a) hg0, natDegree_X_sub_C]
          omega
        obtain ⟨W, hfree, hLW, hW⟩ := free_enlargement L hpair a g
          (fun v => by simpa only [hg, map_mul] using hL v)
        letI := hfree
        let J := Module.Free.ChooseBasisIndex B W
        letI : Fintype J := Fintype.ofFinite J
        let b := Module.Free.chooseBasis B W
        let i := b.equivFun.toLinearMap.comp (Submodule.inclusion hLW)
        have hi : Function.Injective i :=
          b.equivFun.injective.comp (Submodule.inclusion_injective hLW)
        let e := LinearEquiv.ofInjective i hi
        have hepair := hpair.of_equiv e
        letI : Module.Free B (LinearMap.range i) := ih g.natDegree hgd g rfl hg0 J _ hepair (fun z => by
          let w := b.equivFun.symm z
          refine ⟨⟨C g • w.val, hW w.val w.property⟩, ?_⟩
          change b.equivFun ((C g : B) • w) = _
          rw [map_smul, b.equivFun.apply_symm_apply])
        exact Module.Free.of_equiv e.symm
  exact H f.natDegree f rfl hf I L hpair hL
open scoped nonZeroDivisors
private abbrev K := Polynomial (FractionRing A)

private theorem embedding_with_denominator (M : Type) [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module.IsTorsionFree B M] :
    ∃ (I : Type) (_ : Fintype I) (f : M →ₗ[B] (I → B)),
      Function.Injective f ∧ ∃ s : A, s ≠ 0 ∧
        ∀ w : I → B, (C s : B) • w ∈ LinearMap.range f := by
  classical
  let S : Submonoid B := A⁰.map C
  have hS (s : S) : (s : B) ≠ 0 := by
    obtain ⟨a, ha, he⟩ := s.property
    exact he ▸ (C_ne_zero.mpr (nonZeroDivisors.coe_ne_zero ⟨a, ha⟩))
  letI : Algebra B K := Polynomial.algebra A (FractionRing A)
  letI : IsLocalization S K := Polynomial.isLocalization (A⁰) (FractionRing A)
  let eK := IsLocalization.algEquiv S (Localization S) K
  letI : IsDomain (Localization S) := eK.toRingEquiv.toMulEquiv.isDomain K
  letI : IsPrincipalIdealRing K := by
    change IsPrincipalIdealRing (Polynomial (FractionRing A))
    letI : Field (FractionRing A) := FractionRing.field A
    letI : EuclideanDomain (Polynomial (FractionRing A)) := Polynomial.instEuclideanDomain
    infer_instance
  letI : IsPrincipalIdealRing (Localization S) :=
    IsPrincipalIdealRing.of_surjective eK.symm.toRingEquiv.toRingHom eK.symm.surjective
  letI : CommRing (Localization S) := inferInstance
  letI : AddCommGroup (LocalizedModule S M) := inferInstance
  let m := LocalizedModule.mkLinearMap S M
  letI : Module.IsTorsionFree (Localization S) (LocalizedModule S M) :=
    inferInstance
  letI : Module.Finite (Localization S) (LocalizedModule S M) :=
    Module.Finite.of_isLocalizedModule (Rₚ := Localization S) S m
  letI : Module.Free (Localization S) (LocalizedModule S M) := by
    have ⟨_, b⟩ : Σ n : ℕ, Module.Basis (Fin n) (Localization S) (LocalizedModule S M) :=
      Module.basisOfFiniteTypeTorsionFree' (R := Localization S) (M := LocalizedModule S M)
    exact Module.Free.of_basis b
  let I := Module.Free.ChooseBasisIndex (Localization S) (LocalizedModule S M)
  letI : Fintype I := Fintype.ofFinite I
  let b := Module.Free.chooseBasis (Localization S) (LocalizedModule S M)
  letI : AddCommGroup (I →₀ Localization S) := Finsupp.instAddCommGroup
  let v : (I →₀ B) →ₗ[B] (I →₀ Localization S) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap B (Localization S))
  let e : LocalizedModule S M ≃ₗ[B] (I →₀ Localization S) := b.repr.restrictScalars B
  haveI : Module.FinitePresentation B M := Module.finitePresentation_of_finite B M
  haveI : Module.FinitePresentation B (I →₀ B) :=
    inferInstance
  obtain ⟨f, s, hf⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    (M := M) (N := I →₀ B) (N' := I →₀ Localization S) S v (e.toLinearMap.comp m)
  obtain ⟨g, t, hg⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    (M := I →₀ B) (N := M) (N' := LocalizedModule S M) S m (e.symm.toLinearMap.comp v)
  have hm : Function.Injective m := (IsLocalizedModule.injective_iff_isRegular S m).mpr
    (fun a => smul_right_injective M (hS a))
  have hv : Function.Injective v :=
    (IsLocalizedModule.injective_iff_isRegular S v).mpr
      (fun a => smul_right_injective (I →₀ B) (hS a))
  have hf' (x : M) : v (f x) = (s : B) • e (m x) := DFunLike.congr_fun hf x
  have hg' (x : I →₀ B) : m (g x) = (t : B) • e.symm (v x) := DFunLike.congr_fun hg x
  let p := Finsupp.linearEquivFunOnFinite B B I
  refine ⟨I, inferInstance, p.toLinearMap.comp f, ?_, ?_⟩
  · intro x y hxy
    apply hm
    apply e.injective
    apply IsLocalizedModule.smul_injective v s
    change (s : B) • e (m x) = (s : B) • e (m y)
    rw [← hf' x, ← hf' y, p.injective hxy]
  · obtain ⟨a, _, ha⟩ := s.property
    obtain ⟨b, _, hb⟩ := t.property
    have hab : (C (a * b) : B) = (s : B) * (t : B) := by rw [map_mul, ha, hb]
    have hab0 : a * b ≠ 0 := by
      intro hz
      apply hS (s * t)
      change (s : B) * (t : B) = 0
      rw [← hab, hz, map_zero]
    refine ⟨a * b, hab0, ?_⟩
    intro w
    let x := p.symm w
    have hx : f (g x) = (C (a * b) : B) • x := by
      apply hv
      rw [hf', hg', LinearEquiv.map_smul, e.apply_symm_apply, map_smul, hab]
      exact (mul_smul (s : B) (t : B) (v x)).symm
    refine ⟨g x, ?_⟩
    change p (f (g x)) = _
    rw [hx, map_smul, p.apply_symm_apply]

private theorem iteratedPolynomialFree (M : Type) [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module.IsTorsionFree B M] (hpair : PairDivisible B M) : Module.Free B M := by
  obtain ⟨I, _, f, hf, s, hs, hL⟩ := embedding_with_denominator M
  let e := LinearEquiv.ofInjective f hf
  have hepair := hpair.of_equiv e
  letI : Module.Free B (LinearMap.range f) := lattice_free s hs _ hepair hL
  exact Module.Free.of_equiv e.symm

private noncomputable def planeEquiv :
    OMA.S_mo_120776.PlaneRing ≃+* B :=
  (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv.trans
    (Polynomial.mapEquiv ((MvPolynomial.finSuccEquiv ℂ 0).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toRingEquiv)))

private theorem planeDualFree (N : ModuleCat.{0} PlaneRing) [Module.Finite PlaneRing N] :
    Module.Free PlaneRing (Module.Dual PlaneRing N) := by
  letI : Module B N := Module.compHom N planeEquiv.symm.toRingHom
  letI : RingHomInvPair planeEquiv.symm.toRingHom planeEquiv.toRingHom :=
    RingHomInvPair.of_ringEquiv planeEquiv.symm
  letI : RingHomInvPair planeEquiv.toRingHom planeEquiv.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv planeEquiv
  let e : N ≃ₛₗ[planeEquiv.symm.toRingHom] N :=
    { AddEquiv.refl N with map_smul' := fun _ _ => rfl }
  letI : Module.Finite B N := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  letI : Module.Free B (Module.Dual B N) :=
    iteratedPolynomialFree (Module.Dual B N) (dualPairDivisible B N)
  let eR : B ≃ₛₗ[planeEquiv.symm.toRingHom] PlaneRing :=
    { planeEquiv.symm.toAddEquiv with map_smul' := fun r x => map_mul planeEquiv.symm r x }
  let t : Module.Dual B N ≃ₛₗ[planeEquiv.symm.toRingHom] Module.Dual PlaneRing N :=
    { toFun := fun f => eR.toLinearMap.comp (f.comp e.symm.toLinearMap)
      invFun := fun f => eR.symm.toLinearMap.comp (f.comp e.toLinearMap)
      left_inv := fun f => LinearMap.ext (fun x => by
        change eR.symm (eR (f (e.symm (e x)))) = f x
        rw [e.symm_apply_apply, eR.symm_apply_apply])
      right_inv := fun f => LinearMap.ext (fun x => by
        change eR (eR.symm (f (e (e.symm x)))) = f x
        rw [e.apply_symm_apply, eR.apply_symm_apply])
      map_add' := fun f g => LinearMap.ext (fun x => by
        change eR (f (e.symm x) + g (e.symm x)) = eR (f (e.symm x)) + eR (g (e.symm x))
        exact map_add eR _ _)
      map_smul' := fun r f => LinearMap.ext (fun x => by
        change eR (r * f (e.symm x)) = planeEquiv.symm r * eR (f (e.symm x))
        exact map_mul planeEquiv.symm _ _) }
  exact Module.Free.of_equiv t

end

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OMA.S_mo_120776

private noncomputable def overFreeIso {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (n : ℕ) (e : M.restrict U.ι ≅ freeModule U.toScheme n) :
    SheafOfModules.free (R := X.ringCatSheaf.over U) (Fin n) ≅ M.over U := by
  let F : SheafOfModules (X.ringCatSheaf.over U) ⥤ SheafOfModules U.toScheme.ringCatSheaf :=
    (Scheme.Modules.overEquiv U).functor
  letI : Limits.PreservesColimitsOfShape (Discrete (Fin n)) F :=
    (Scheme.Modules.overEquiv U).toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  let h : SheafOfModules.unit U.toScheme.ringCatSheaf ≅
      F.obj (SheafOfModules.unit (X.ringCatSheaf.over U)) :=
    (Opens.sheafOfModulesEquivOverUnit U X.ringCatSheaf).symm
  exact (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    ((SheafOfModules.mapFreeIso F (Fin n) h).symm ≪≫ e.symm ≪≫
      ((Scheme.Modules.overFunctorEquiv U).app M).symm)

private theorem bundleLocallyFree {X : Scheme.{0}} (M : X.Modules)
    (hM : IsVectorBundle M) : M.IsLocallyFree := by
  classical
  choose U n hp he using hM
  let e (p : X) := overFreeIso M (U p) (n p) (he p).some
  let q : SheafOfModules.LocalGeneratorsData M :=
    { I := X
      X := U
      coversTop := by
        rw [Opens.coversTop_iff]
        exact top_unique (fun p _ => Opens.mem_iSup.mpr ⟨p, hp p⟩)
      generators := fun p => (SheafOfModules.free.generatingSections (Fin (n p))).ofEpi (e p).hom }
  letI : q.IsLocallyFreeData := ⟨fun p => by
    change IsIso (((SheafOfModules.free.generatingSections (Fin (n p))).ofEpi (e p).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    change IsIso (𝟙 (SheafOfModules.free (Fin (n p))) ≫ (e p).hom)
    rw [Category.id_comp]
    infer_instance⟩
  exact q.isLocallyFree

private theorem bundleQuasicoherent {X : Scheme.{0}} (M : X.Modules)
    (hM : IsVectorBundle M) : M.IsQuasicoherent := by
  rcases (bundleLocallyFree M hM).exists_isLocallyFreeData with ⟨q, hq⟩
  letI := hq
  exact q.quasiCoherentData.isQuasicoherent

private noncomputable abbrev planeSpec := Spec (CommRingCat.of PlaneRing)

private noncomputable abbrev extendBySections (E : puncturedPlane.Modules) : planeSpec.Modules :=
  (Scheme.Modules.pushforward puncturedOpen.ι).obj E

private theorem restrict_extension_quasicoherent (E : puncturedPlane.Modules)
    (hE : E.IsQuasicoherent) {Y : Scheme.{0}} (f : Y ⟶ planeSpec) [IsOpenImmersion f]
    (hf : f.opensRange ≤ puncturedOpen) :
    ((extendBySections E).restrict f).IsQuasicoherent := by
  letI : E.IsQuasicoherent := hE
  let k : puncturedPlane ⟶ planeSpec := puncturedOpen.ι
  letI : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion puncturedOpen.ι)
  have hle : Set.range f ⊆ Set.range k := by
    change Set.range f ⊆ Set.range puncturedOpen.ι
    simpa [← Scheme.Hom.coe_opensRange] using hf
  let j : Y ⟶ puncturedPlane := IsOpenImmersion.lift k f hle
  have hj : j ≫ k = f := IsOpenImmersion.lift_fac _ _ _
  have hcomp : IsOpenImmersion (j ≫ k) := hj.symm ▸ (inferInstance : IsOpenImmersion f)
  have hjOpen : IsOpenImmersion j := @IsOpenImmersion.of_comp _ _ _ j k _ hcomp
  let J := @Scheme.Modules.restrictFunctor Y puncturedPlane j hjOpen
  let iso : (extendBySections E).restrict f ≅ J.obj E :=
    (Scheme.Modules.restrictFunctorCongr hj.symm).app (extendBySections E) ≪≫
    (@Scheme.Modules.restrictFunctorComp Y puncturedPlane planeSpec j k hjOpen _).app
      (extendBySections E) ≪≫
    J.mapIso ((Scheme.Modules.restrictFunctorAdjCounitIso k).app E)
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso iso.symm
    (@Scheme.Modules.isQuasicoherent_restrictFunctor Y puncturedPlane j hjOpen E hE)

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

section Pairs

variable {R : Type} [CommRing R] {X : TopCat.{0}}
variable (F : TopCat.Sheaf (ModuleCat.{0} R) X)

private abbrev sections (U : Opens X) := F.obj.obj (op U)

private abbrev res {U V : Opens X} (h : U ≤ V) :
    sections F V →ₗ[R] sections F U :=
  (F.obj.map (homOfLE h).op).hom

private theorem res_apply_res {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W)
    (x : sections F W) : res F h₁ (res F h₂ x) = res F (h₁.trans h₂) x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.obj.map_comp]
  rfl

private abbrev diff (U V : Opens X) :
    (sections F U × sections F V) →ₗ[R] sections F (U ⊓ V) :=
  (res F inf_le_left).comp (LinearMap.fst R _ _) - (res F inf_le_right).comp (LinearMap.snd R _ _)

private def sectionPair (U V : Opens X) :
    sections F (U ⊔ V) →ₗ[R] LinearMap.ker (diff F U V) :=
  ((res F le_sup_left).prod (res F le_sup_right)).codRestrict _ (fun x => by
    change res F inf_le_left (res F le_sup_left x) -
      res F inf_le_right (res F le_sup_right x) = 0
    rw [res_apply_res, res_apply_res, sub_self])

private theorem sectionPair_bijective (U V : Opens X) : Function.Bijective (sectionPair F U V) := by
  let H := F.isLimitPullbackCone U V
  constructor
  · intro x y hxy
    let f : ModuleCat.of R R ⟶ sections F (U ⊔ V) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
    let g : ModuleCat.of R R ⟶ sections F (U ⊔ V) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)
    have he : f = g := by
      apply PullbackCone.IsLimit.hom_ext H
      · apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change res F le_sup_left (r • x) = res F le_sup_left (r • y)
        rw [map_smul, map_smul]
        exact congrArg (r • ·) (congrArg (fun z => z.val.1) hxy)
      · apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change res F le_sup_right (r • x) = res F le_sup_right (r • y)
        rw [map_smul, map_smul]
        exact congrArg (r • ·) (congrArg (fun z => z.val.2) hxy)
    simpa [f, g] using DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) (1 : R)
  · intro z
    let f : ModuleCat.of R R ⟶ sections F U :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z.val.1)
    let g : ModuleCat.of R R ⟶ sections F V :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z.val.2)
    have hz : res F inf_le_left z.val.1 = res F inf_le_right z.val.2 :=
      sub_eq_zero.mp z.property
    have he : f ≫ F.obj.map (homOfLE inf_le_left).op =
        g ≫ F.obj.map (homOfLE inf_le_right).op := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change res F inf_le_left (r • z.val.1) = res F inf_le_right (r • z.val.2)
      rw [map_smul, map_smul, hz]
    let k := PullbackCone.IsLimit.lift H f g he
    refine ⟨k.hom 1, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have hk := PullbackCone.IsLimit.lift_fst H f g he
      have hh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hk) (1 : R)
      change res F le_sup_left (k.hom 1) = f.hom 1 at hh
      simpa [f, sectionPair] using hh
    · have hk := PullbackCone.IsLimit.lift_snd H f g he
      have hh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hk) (1 : R)
      change res F le_sup_right (k.hom 1) = g.hom 1 at hh
      simpa [g, sectionPair] using hh

private theorem isLocalizedModule_res_sup {U V W : Opens X} {S : Submonoid R}
    [hu : IsLocalizedModule S (res F (inf_le_left : U ⊓ W ≤ U))]
    [hv : IsLocalizedModule S (res F (inf_le_left : V ⊓ W ≤ V))]
    [hi : IsLocalizedModule S (res F (inf_le_left : (U ⊓ V) ⊓ W ≤ U ⊓ V))] :
    IsLocalizedModule S (res F (show (U ⊓ W) ⊔ (V ⊓ W) ≤ U ⊔ V from
      sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right))) := by
  let a := res F (inf_le_left : U ⊓ W ≤ U)
  let b := res F (inf_le_left : V ⊓ W ≤ V)
  let m := a.prodMap b
  let c := res F (show (U ⊓ W) ⊓ (V ⊓ W) ≤ U ⊓ V from
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
  have hcoord : (U ⊓ W) ⊓ (V ⊓ W) = (U ⊓ V) ⊓ W := by
    simp [inf_assoc, inf_left_comm, inf_comm]
  haveI hc : IsLocalizedModule S c := by
    let e := (F.obj.mapIso (eqToIso hcoord).op).toLinearEquiv
    have he : e.toLinearMap.comp (res F (inf_le_left : (U ⊓ V) ⊓ W ≤ U ⊓ V)) = c := by
      apply LinearMap.ext
      intro x
      change res F (le_of_eq hcoord) (res F inf_le_left x) = c x
      exact res_apply_res F _ _ _
    rw [← he]
    exact IsLocalizedModule.of_linearEquiv S _ e
  haveI hm : IsLocalizedModule S m := IsLocalizedModule.prodMap S a b
  have heq : IsLocalizedModule.map S m c (diff F U V) = diff F (U ⊓ W) (V ⊓ W) := by
    symm
    apply IsLocalizedModule.ext S m (IsLocalizedModule.map_units c)
    apply LinearMap.ext
    intro x
    change res F inf_le_left (a x.1) - res F inf_le_right (b x.2) =
      IsLocalizedModule.map S m c (diff F U V) (m x)
    rw [IsLocalizedModule.map_apply]
    simp only [diff, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, map_sub]
    change res F inf_le_left (res F inf_le_left x.1) -
      res F inf_le_right (res F inf_le_left x.2) =
      res F _ (res F inf_le_left x.1) - res F _ (res F inf_le_right x.2)
    simp only [res_apply_res]
  letI := IsLocalizedModule.module (A := Localization S) S m
  letI := IsLocalizedModule.isScalarTower_module (A := Localization S) S m
  letI := IsLocalizedModule.module (A := Localization S) S c
  letI := IsLocalizedModule.isScalarTower_module (A := Localization S) S c
  let e := LinearEquiv.ofEq _ _ (congrArg LinearMap.ker heq)
  let k := e.toLinearMap.comp (LinearMap.toKerIsLocalized S m c (diff F U V))
  haveI : IsLocalizedModule S (LinearMap.toKerIsLocalized S m c (diff F U V)) :=
    LinearMap.toKerLocalized_isLocalizedModule (Localization S) S m c (diff F U V)
  have hk : IsLocalizedModule S k := IsLocalizedModule.of_linearEquiv S _ e
  have hmap : (sectionPair F (U ⊓ W) (V ⊓ W)).comp (res F
      (show (U ⊓ W) ⊔ (V ⊓ W) ≤ U ⊔ V from
        sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right))) =
      k.comp (sectionPair F U V) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((sectionPair F (U ⊓ W) (V ⊓ W) (res F _ x)).val) = (e (LinearMap.toKerIsLocalized S m c (diff F U V) (sectionPair F U V x))).val
    rw [LinearEquiv.coe_ofEq_apply, LinearMap.toKerIsLocalized_apply_coe]
    change (res F le_sup_left (res F _ x), res F le_sup_right (res F _ x)) =
      (a (res F le_sup_left x), b (res F le_sup_right x))
    apply Prod.ext <;> simp only [a, b, res_apply_res]
  apply (IsLocalizedModule.comp_iff_of_bijective_left S _ (sectionPair_bijective F _ _)).mp
  rw [hmap]
  exact (IsLocalizedModule.comp_iff_of_bijective_right S _ (sectionPair_bijective F _ _)).mpr hk

private theorem localized_res_transport {U V U' V' : Opens X} {S : Submonoid R}
    (eU : U = U') (eV : V = V') (h : U ≤ V) (h' : U' ≤ V')
    (H : IsLocalizedModule S (res F h)) : IsLocalizedModule S (res F h') := by
  subst U'
  subst V'
  exact H

end Pairs

open _root_.PrimeSpectrum OMA.S_mo_120776

private theorem push_res_bijective {R : CommRingCat.{0}} {X : Scheme.{0}}
    (f : X ⟶ Spec R) (E : X.Modules) {U V : (Spec R).Opens}
    (h : U ≤ V) (he : f ⁻¹ᵁ U = f ⁻¹ᵁ V) :
    Function.Bijective (res (modulesSpecToSheaf.obj ((Scheme.Modules.pushforward f).obj E)) h) := by
  change Function.Bijective (E.presheaf.map ((Opens.map f.base).map (homOfLE h)).op)
  have heq : (Opens.map f.base).map (homOfLE h) = eqToHom he := Subsingleton.elim _ _
  rw [heq]
  exact ConcreteCategory.bijective_of_isIso _

private theorem push_res_cut_bijective {R : CommRingCat.{0}} {X : Scheme.{0}}
    (f : X ⟶ Spec R) [IsOpenImmersion f] (E : X.Modules) (V : (Spec R).Opens) :
    Function.Bijective (res (modulesSpecToSheaf.obj ((Scheme.Modules.pushforward f).obj E))
      (inf_le_right : f.opensRange ⊓ V ≤ V)) :=
  push_res_bijective f E _ (by rw [← f.image_preimage_eq_opensRange_inf, f.preimage_image_eq])

private theorem res_localizing_of_push_restrict {R : CommRingCat.{0}} {X : Scheme.{0}}
    (f : X ⟶ Spec R) [IsOpenImmersion f] (F : (Spec R).Modules) (r : R)
    (hH : IsLocalizing (modulesSpecToSheaf.obj
      ((Scheme.Modules.pushforward f).obj (F.restrict f)))) :
    IsLocalizedModule.Away r (res (modulesSpecToSheaf.obj F)
      (inf_le_left : f.opensRange ⊓ basicOpen r ≤ f.opensRange)) := by
  let G := modulesSpecToSheaf.obj F
  let E := F.restrict f
  let H := modulesSpecToSheaf.obj ((Scheme.Modules.pushforward f).obj E)
  let η := modulesSpecToSheaf.map ((Scheme.Modules.restrictAdjunction f).unit.app F)
  let cut (V : (Spec R).Opens) := f.opensRange ⊓ V
  let ρ (V : (Spec R).Opens) := res H (inf_le_right : cut V ≤ V)
  let e (V : (Spec R).Opens) : sections G (cut V) ≃ₗ[R] sections H (cut V) :=
    LinearEquiv.ofBijective (η.hom.app (op (cut V))).hom (by
      change Function.Bijective (((Scheme.Modules.restrictAdjunction f).unit.app F).app (cut V))
      rw [Scheme.Modules.restrictAdjunction_unit_app_app]
      have h : f ''ᵁ (f ⁻¹ᵁ cut V) = cut V := by simp [cut, f.image_preimage_eq_opensRange_inf, inf_assoc]
      have he : homOfLE (f.image_preimage_le (cut V)) = eqToHom h := Subsingleton.elim _ _
      rw [he]
      haveI hEq : IsIso ((eqToHom h).op) := inferInstance
      exact ConcreteCategory.bijective_of_isIso (F.presheaf.map ((eqToHom h).op)))
  let d (V : (Spec R).Opens) : sections G (cut V) ≃ₗ[R] sections H V :=
    (e V).trans (LinearEquiv.ofBijective (ρ V) (push_res_cut_bijective f E V)).symm
  have comm {U V : (Spec R).Opens} (h : U ≤ V) (z : sections G (cut V)) :
      res H h (d V z) = d U (res G (inf_le_inf_left _ h) z) := by
    apply (push_res_cut_bijective f E U).injective
    have hd (W : (Spec R).Opens) (x : sections G (cut W)) :
        ρ W (d W x) = e W x :=
      (LinearEquiv.ofBijective (ρ W) (push_res_cut_bijective f E W)).apply_symm_apply (e W x)
    change res H inf_le_right (res H h (d V z)) = ρ U (d U (res G _ z))
    rw [hd, res_apply_res]
    have hres := res_apply_res H (inf_le_inf_left f.opensRange h) (inf_le_right : cut V ≤ V) (d V z)
    rw [← hres]
    change res H (inf_le_inf_left f.opensRange h) (ρ V (d V z)) = _
    rw [hd]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (η.hom.naturality (homOfLE (inf_le_inf_left f.opensRange h)).op).symm) z
  have hl := hH r
  have hb : IsLocalizedModule.Away r (res G (inf_le_inf_left f.opensRange
      (le_top : basicOpen r ≤ ⊤))) := by
    apply (IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers r) _ (d (basicOpen r)).bijective).mp
    have heq : (d (basicOpen r)).toLinearMap.comp (res G (inf_le_inf_left f.opensRange
        (le_top : basicOpen r ≤ ⊤))) = (res H (le_top : basicOpen r ≤ ⊤)).comp (d ⊤).toLinearMap :=
      LinearMap.ext (fun z => (comm le_top z).symm)
    rw [heq]
    exact (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers r) _ (d ⊤).bijective).mpr hl
  exact localized_res_transport G rfl (inf_top_eq f.opensRange) _ _ hb

private theorem chart_localization {R : CommRingCat.{0}} (F : (Spec R).Modules) (g r : R)
    (hF : (F.restrict (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))).IsQuasicoherent) :
    IsLocalizedModule.Away r (res (modulesSpecToSheaf.obj F)
      (inf_le_left : basicOpen g ⊓ basicOpen r ≤ basicOpen g)) := by
  let a : R ⟶ CommRingCat.of (Localization.Away g) := CommRingCat.ofHom (algebraMap R _)
  letI := hF
  have hloc := (isIso_fromTildeΓ_iff_isLocalizing (F.restrict (Spec.map a))).mp
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _)
  have h := res_localizing_of_push_restrict (Spec.map a) F r
    (isLocalizing_pushforward_of_isLocalizing a hloc)
  have hr : (Spec.map a).opensRange = basicOpen g := Scheme.Hom.opensRange_localizationAway g
  exact localized_res_transport _ (congrArg (· ⊓ basicOpen r) hr) hr _ _ h

private noncomputable def restrictFree {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] (n : ℕ) :
    (freeModule Y n).restrict f ≅ freeModule X n := by
  let F : SheafOfModules Y.ringCatSheaf ⥤ SheafOfModules X.ringCatSheaf :=
    Scheme.Modules.restrictFunctor f
  letI : Limits.PreservesColimitsOfShape (Discrete (Fin n)) F :=
    (Scheme.Modules.restrictAdjunction f).leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact (SheafOfModules.mapFreeIso F (Fin n) (Scheme.Modules.restrictUnitIso f).symm).symm

set_option maxHeartbeats 450000 in
private theorem pushforwardLocalizingOfTwo {R : CommRingCat.{0}} {X : Scheme.{0}}
    (f : X ⟶ Spec R) [IsOpenImmersion f] (E : X.Modules) (x y : R)
    (hU : basicOpen x ⊔ basicOpen y = f.opensRange)
    (hchart : ∀ g : R, basicOpen g ≤ f.opensRange →
      (((Scheme.Modules.pushforward f).obj E).restrict
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))).IsQuasicoherent) :
    IsLocalizing (modulesSpecToSheaf.obj ((Scheme.Modules.pushforward f).obj E)) := by
  let F := (Scheme.Modules.pushforward f).obj E
  let G := modulesSpecToSheaf.obj F
  let U := f.opensRange
  intro r
  haveI hX : IsLocalizedModule.Away r (res G
      (inf_le_left : basicOpen x ⊓ basicOpen r ≤ basicOpen x)) :=
    chart_localization F x r (hchart x (le_sup_left.trans_eq hU))
  haveI hY : IsLocalizedModule.Away r (res G
      (inf_le_left : basicOpen y ⊓ basicOpen r ≤ basicOpen y)) :=
    chart_localization F y r (hchart y (le_sup_right.trans_eq hU))
  have hc : basicOpen (x * y) ≤ U := by
    change basicOpen (x * y) ≤ f.opensRange
    rw [basicOpen_mul, ← hU]
    exact inf_le_left.trans le_sup_left
  haveI hI : IsLocalizedModule.Away r (res G
      (inf_le_left : (basicOpen x ⊓ basicOpen y) ⊓ basicOpen r ≤ basicOpen x ⊓ basicOpen y)) := by
    have e := basicOpen_mul x y
    exact localized_res_transport G (congrArg (· ⊓ basicOpen r) e) e _ _
      (chart_localization F (x * y) r (hchart _ hc))
  have h := isLocalizedModule_res_sup G (U := basicOpen x) (V := basicOpen y)
    (W := basicOpen r) (S := Submonoid.powers r) (hu := hX) (hv := hY) (hi := hI)
  change IsLocalizedModule.Away r (res G (le_top : basicOpen r ≤ ⊤))
  have hh : IsLocalizedModule.Away r (res G (inf_le_left : U ⊓ basicOpen r ≤ U)) :=
    localized_res_transport G ((inf_sup_right (basicOpen x) (basicOpen y) (basicOpen r)).symm.trans (congrArg (· ⊓ basicOpen r) hU))
      hU _ _ h
  let k := res G (le_top : U ≤ ⊤)
  let j := res G (inf_le_right : U ⊓ basicOpen r ≤ basicOpen r)
  have hk : Function.Bijective k :=
    push_res_bijective f E _ (f.preimage_opensRange.trans
      (by simp : ⊤ = f ⁻¹ᵁ (⊤ : (Spec R).Opens)))
  have hj : Function.Bijective j := push_res_cut_bijective f E _
  have hcomp : j.comp (res G (le_top : basicOpen r ≤ ⊤)) =
      (res G (inf_le_left : U ⊓ basicOpen r ≤ U)).comp k := by
    apply LinearMap.ext
    intro z
    exact (res_apply_res G _ _ z).trans (res_apply_res G _ _ z).symm
  apply (IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers r) _ hj).mp
  rw [hcomp]
  exact (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers r) _ hk).mpr hh

private theorem extensionLocalizing (E : puncturedPlane.Modules) (hE : E.IsQuasicoherent) :
    IsLocalizing (modulesSpecToSheaf.obj (extendBySections E)) := by
  refine pushforwardLocalizingOfTwo puncturedOpen.ι E (MvPolynomial.X (0 : Fin 2))
    (MvPolynomial.X (1 : Fin 2))
    (show puncturedOpen = puncturedOpen.ι.opensRange from (Scheme.Opens.opensRange_ι puncturedOpen).symm) ?_
  intro g hg
  exact restrict_extension_quasicoherent E hE _
    ((Scheme.Hom.opensRange_localizationAway g).trans_le
      (hg.trans_eq (Scheme.Opens.opensRange_ι _)))

private noncomputable abbrev affineChart {R : CommRingCat.{0}} (g : R) :
    Spec (CommRingCat.of (Localization.Away g)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))

private noncomputable def restrictLiftIso {X Y Z : Scheme.{0}} (F : Z.Modules)
    (f : X ⟶ Z) (j : X ⟶ Y) (i : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion j]
    [IsOpenImmersion i] (h : j ≫ i = f) :
    F.restrict f ≅ (F.restrict i).restrict j :=
  (Scheme.Modules.restrictFunctorCongr h.symm).app F ≪≫
    (Scheme.Modules.restrictFunctorComp j i).app F

set_option maxHeartbeats 500000 in
private theorem trivialChartCoverOfCompact {R : CommRingCat.{0}} (U : (Spec R).Opens)
    (hK : IsCompact U.1) (E : U.toScheme.Modules) (hE : IsVectorBundle E) :
    ∃ (s : Finset R), U.1 ⊆ ⋃ g ∈ s, (basicOpen g : (Spec R).Opens).1 ∧
      ∀ g : s, basicOpen g.val ≤ U ∧ ∃ n : ℕ,
        Nonempty (((Scheme.Modules.pushforward U.ι).obj E).restrict (affineChart g.val)
          ≅ freeModule _ n) := by
  classical
  let F := (Scheme.Modules.pushforward U.ι).obj E
  let P (g : R) := basicOpen g ≤ U ∧ ∃ n : ℕ,
    Nonempty (F.restrict (affineChart g) ≅ freeModule _ n)
  have hcov : U.1 ⊆ ⋃ g : {g // P g}, (basicOpen g.val : (Spec R).Opens).1 := by
    intro p hp
    let q : U.toScheme := ⟨p, hp⟩
    obtain ⟨V, n, hV, ⟨e⟩⟩ := hE q
    let k := V.ι ≫ U.ι
    letI : IsOpenImmersion k := IsOpenImmersion.comp V.ι U.ι
    have hkr : k.opensRange = U.ι ''ᵁ V :=
      (Scheme.Hom.opensRange_comp V.ι U.ι).trans
        (congrArg (U.ι ''ᵁ ·) (Scheme.Opens.opensRange_ι V))
    have hp' : p ∈ U.ι ''ᵁ V := U.ι.apply_mem_image_iff.mpr hV
    obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hpg, hg⟩ :=
      (PrimeSpectrum.isBasis_basic_opens (R := R)).exists_subset_of_mem_open hp' (U.ι ''ᵁ V).2
    let φ := affineChart (R := R) g
    have hr := Scheme.Hom.opensRange_localizationAway (R := R) g
    have hφset : Set.range φ = (basicOpen g : (Spec R).Opens).1 :=
      (Scheme.Hom.coe_opensRange φ).symm.trans (congrArg Opens.carrier hr)
    have hkset : Set.range k = (U.ι ''ᵁ V).1 :=
      (Scheme.Hom.coe_opensRange k).symm.trans (congrArg Opens.carrier hkr)
    have hle : Set.range φ ⊆ Set.range k :=
      by rw [hφset, hkset]; exact hg
    let j := IsOpenImmersion.lift k φ hle
    have hj : j ≫ k = φ := IsOpenImmersion.lift_fac _ _ _
    haveI hcomp : IsOpenImmersion (j ≫ k) := hj.symm ▸ (Scheme.isOpenImmersion_SpecMap_localizationAway g)
    letI : IsOpenImmersion j := @IsOpenImmersion.of_comp _ _ _ j k _ hcomp
    have ek : F.restrict k ≅ E.restrict V.ι :=
      (Scheme.Modules.restrictFunctorComp V.ι U.ι).app F ≪≫
        (Scheme.Modules.restrictFunctor V.ι).mapIso
          ((Scheme.Modules.restrictFunctorAdjCounitIso U.ι).app E)
    have hgU : basicOpen g ≤ U :=
      hg.trans ((U.ι.image_le_opensRange V).trans_eq (Scheme.Opens.opensRange_ι _))
    refine Set.mem_iUnion.mpr ⟨⟨g, hgU, n, ⟨?_⟩⟩, hpg⟩
    exact restrictLiftIso F φ j k hj ≪≫ (Scheme.Modules.restrictFunctor j).mapIso (ek ≪≫ e) ≪≫
      restrictFree j n
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun g : {g // P g} => (basicOpen g.val).2) hcov
  let s : Finset R := t.image Subtype.val
  refine ⟨s, ?_, ?_⟩
  · intro p hp
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp (ht hp)
    obtain ⟨hgt, hpg⟩ := Set.mem_iUnion.mp hg
    exact Set.mem_iUnion.mpr ⟨g.val, Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hgt, hpg⟩⟩
  · intro g
    obtain ⟨g', _, e⟩ := Finset.mem_image.mp g.property
    have hh := g'.property
    change P g'.val at hh
    change P g.val
    rwa [← e]

private theorem trivialChartCover (E : puncturedPlane.Modules) (hE : IsVectorBundle E) :
    ∃ (s : Finset PlaneRing), puncturedOpen.1 ⊆
        ⋃ g ∈ s, (basicOpen g : planeSpec.Opens).1 ∧
      ∀ g : s, basicOpen g.val ≤ puncturedOpen ∧ ∃ n : ℕ,
        Nonempty ((extendBySections E).restrict
          (affineChart (R := CommRingCat.of PlaneRing) g.val) ≅ freeModule _ n) :=
  trivialChartCoverOfCompact puncturedOpen
    ((PrimeSpectrum.isCompact_basicOpen (MvPolynomial.X (0 : Fin 2) : PlaneRing)).union
      (PrimeSpectrum.isCompact_basicOpen (MvPolynomial.X (1 : Fin 2) : PlaneRing))) E hE

private noncomputable abbrev chartSections {R : CommRingCat.{0}} (F : (Spec R).Modules) (g : R) :=
  (moduleSpecΓFunctor (R := CommRingCat.of (Localization.Away g))).obj
    (F.restrict (affineChart g))

private noncomputable def chartSectionsIso {R : CommRingCat.{0}} (F : (Spec R).Modules) (g : R) :
    RestrictScalars R (Localization.Away g) (chartSections F g) ≃ₗ[R]
      sections (modulesSpecToSheaf.obj F) (basicOpen g) := by
  let φ := affineChart g
  have h : basicOpen g = φ ''ᵁ (⊤ : (Spec (CommRingCat.of (Localization.Away g))).Opens) :=
    (Scheme.Hom.opensRange_localizationAway g).symm.trans φ.image_top_eq_opensRange.symm
  let e := F.restrictAppIso φ ⊤
  let d : RestrictScalars R (Localization.Away g) (chartSections F g) ≃ₗ[R]
      sections (modulesSpecToSheaf.obj F) (φ ''ᵁ (⊤ : (Spec (CommRingCat.of (Localization.Away g))).Opens)) :=
    { e.addCommGroupIsoToAddEquiv with
      map_smul' := fun a z => by
        exact Scheme.Modules.restrictAppIso_smul_Spec
          (CommRingCat.ofHom (algebraMap R (Localization.Away g))) a z }
  exact d.trans (((modulesSpecToSheaf.obj F).obj.mapIso (eqToIso h).op).toLinearEquiv)

private noncomputable def chartRes {R : CommRingCat.{0}} (F : (Spec R).Modules) (g : R) :
    (sections (modulesSpecToSheaf.obj F) ⊤ : Type) →ₗ[R]
      RestrictScalars R (Localization.Away g) (chartSections F g) :=
  (chartSectionsIso F g).symm.toLinearMap.comp (res (modulesSpecToSheaf.obj F)
    (le_top : basicOpen g ≤ ⊤))

private theorem chartRes_localized {R : CommRingCat.{0}} (F : (Spec R).Modules)
    (hF : IsLocalizing (modulesSpecToSheaf.obj F)) (g : R) :
    IsLocalizedModule.Away g (chartRes F g) := by
  exact IsLocalizedModule.of_linearEquiv (Submonoid.powers g) _ (chartSectionsIso F g).symm
    (hf := hF g)

private theorem chartSections_finiteFree {R : CommRingCat.{0}} (F : (Spec R).Modules) (g : R)
    (n : ℕ) (e : F.restrict (affineChart g) ≅ freeModule _ n) :
    Module.Finite (Localization.Away g) (chartSections F g) ∧
      Module.Free (Localization.Away g) (chartSections F g) := by
  let T := Localization.Away g
  let M := ModuleCat.of T (Fin n →₀ T)
  let e' := (moduleSpecΓFunctor (R := CommRingCat.of T)).mapIso ((tildeFinsupp (Fin n)) ≪≫ e.symm)
  let d := ((tilde.toTildeΓNatIso (R := CommRingCat.of T)).app M ≪≫ e').toLinearEquiv
  change (Fin n →₀ T) ≃ₗ[T] (chartSections F g) at d
  exact ⟨Module.Finite.of_surjective d.toLinearMap d.surjective, Module.Free.of_equiv d⟩

section
variable {R M P T : Type} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module T P]
  [IsScalarTower R T P] (S : Submonoid R) [IsLocalization S T]
  (f : M →ₗ[R] P) [IsLocalizedModule S f]

private theorem finiteLocalizationLifts [Module.Finite T P] :
    ∃ s : Finset M, ∀ N : Submodule R M, (↑s : Set M) ⊆ N →
      IsLocalizedModule S (f.comp N.subtype) := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := T) (M := P)
  choose v h using fun p : t => IsLocalizedModule.surj S f p.val
  refine ⟨t.attach.image (fun p => (v p).1), ?_⟩
  intro N hN
  let fN := LocalizedModule.mkLinearMap S N
  letI : Module T (LocalizedModule S N) := IsLocalizedModule.module S fN
  letI : IsScalarTower R T (LocalizedModule S N) := IsLocalizedModule.isScalarTower_module S fN
  let l := IsLocalizedModule.mapExtendScalars S fN f T N.subtype
  have hl : l.restrictScalars R = IsLocalizedModule.map S fN f N.subtype := rfl
  have hinj : Function.Injective l := by
    change Function.Injective (l.restrictScalars R)
    rw [hl]
    exact IsLocalizedModule.map_injective S fN f _ Subtype.val_injective
  have hsurj : Function.Surjective l := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← ht, Submodule.span_le]
    intro p hp
    let q : t := ⟨p, hp⟩
    let w : N := ⟨(v q).1, hN (Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩)⟩
    have hw : l (fN w) = (v q).2.val • p := by
      change (l.restrictScalars R) (fN w) = _
      rw [hl, IsLocalizedModule.map_apply]
      exact h q |>.symm
    have hu : IsUnit (algebraMap R T (v q).2.val) := IsLocalization.map_units T (v q).2
    obtain ⟨a, ha⟩ := hu
    refine ⟨(↑a⁻¹ : T) • fN w, ?_⟩
    rw [map_smul, hw, ← algebraMap_smul T ((v q).2 : R) p, ← ha, smul_smul, Units.inv_mul, one_smul]
  have hcomp : (l.restrictScalars R).comp fN = f.comp N.subtype := by
    rw [hl]
    exact LinearMap.ext (IsLocalizedModule.map_apply S fN f N.subtype)
  rw [← hcomp]
  exact (IsLocalizedModule.comp_iff_of_bijective_left S _ ⟨hinj, hsurj⟩).mpr inferInstance

end

section
variable {R M P T : Type} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module T P]
  [IsScalarTower R T P] (S : Submonoid R) [IsLocalization S T]
  (f : M →ₗ[R] P) [IsLocalizedModule S f]

private noncomputable abbrev mapDual :
    Module.Dual R M →ₗ[R] Module.Dual T P :=
  IsLocalizedModule.mapExtendScalars S f (Algebra.linearMap R T) T

private theorem mapDual_apply (u : Module.Dual R M) (x : M) :
    mapDual (T := T) S f u (f x) = algebraMap R T (u x) := by
  simp [mapDual]

private theorem localizeDual [Module.FinitePresentation R M] :
    IsLocalizedModule S (mapDual (T := T) S f) := by
  constructor
  · intro s
    simpa only [← AlgHom.commutes (Algebra.lsmul R R (A := T) (Module.Dual T P))] using
      (IsLocalization.map_units T s).map (Algebra.lsmul R R (A := T) (Module.Dual T P))
  · intro w
    obtain ⟨u, s, hu⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
      S (Algebra.linearMap R T) ((w.restrictScalars R).comp f)
    refine ⟨⟨u, s⟩, ?_⟩
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext S f (Algebra.linearMap R T)
    apply LinearMap.ext
    intro x
    have hh := DFunLike.congr_fun hu x
    change (s : R) • w (f x) = mapDual (T := T) S f u (f x)
    rw [mapDual_apply]
    exact hh.symm
  · intro u v huv
    exact Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S (Algebra.linearMap R T) u v
      (LinearMap.ext fun x => by
        simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, mapDual_apply] using
          DFunLike.congr_fun huv (f x))

include f in
private theorem doubleDual_map_bijective [Module.FinitePresentation R M]
    [Module.FinitePresentation R (Module.Dual R M)] [Module.IsReflexive T P] :
    Function.Bijective (LocalizedModule.map S (Module.Dual.eval R M)) := by
  haveI hD := localizeDual (T := T) S f
  haveI hDD := localizeDual (T := T) S (mapDual (T := T) S f)
  apply (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective (S := S) f
    (mapDual (T := T) S (mapDual (T := T) S f))).mp
  have heq : IsLocalizedModule.map S f (mapDual (T := T) S (mapDual (T := T) S f)) (Module.Dual.eval R M) =
      (Module.Dual.eval T P).restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext S f (mapDual (T := T) S (mapDual (T := T) S f))
    apply LinearMap.ext
    intro x
    change IsLocalizedModule.map S f (mapDual (T := T) S (mapDual (T := T) S f)) (Module.Dual.eval R M) (f x) = _
    rw [IsLocalizedModule.map_apply]
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext S (mapDual (T := T) S f) (Algebra.linearMap R T)
    apply LinearMap.ext
    intro u
    change mapDual (T := T) S (mapDual (T := T) S f) (Module.Dual.eval R M x) (mapDual (T := T) S f u) =
      mapDual (T := T) S f u (f x)
    rw [mapDual_apply, mapDual_apply, Module.Dual.eval_apply]
  rw [heq]
  exact Module.bijective_dual_eval T P
end

private theorem finiteChartLifts {R : CommRingCat.{0}} (F : (Spec R).Modules)
    (g : R) (h : IsLocalizing (modulesSpecToSheaf.obj F))
    (hfin : Module.Finite (Localization.Away g) (chartSections F g)) :
    ∃ t : Finset (sections (modulesSpecToSheaf.obj F) ⊤),
      ∀ N : Submodule R (sections (modulesSpecToSheaf.obj F) ⊤),
      (↑t : Set (sections (modulesSpecToSheaf.obj F) ⊤)) ⊆ N →
      IsLocalizedModule.Away g ((chartRes F g).comp N.subtype) := by
  letI hT := RestrictScalars.moduleOrig R (Localization.Away g) (chartSections F g)
  letI hR := RestrictScalars.module R (Localization.Away g) (chartSections F g)
  letI hTower := RestrictScalars.isScalarTower R (Localization.Away g) (chartSections F g)
  exact @finiteLocalizationLifts R _ _ (Localization.Away g) _ _ _ _ _ _
    hR hT hTower (Submonoid.powers g) _ (chartRes F g) (chartRes_localized F h g) hfin

private theorem chartDoubleDualMap {R : CommRingCat.{0}} (F : (Spec R).Modules)
    (g : R) (N : Submodule R (sections (modulesSpecToSheaf.obj F) ⊤))
    [Module.FinitePresentation R N] [Module.FinitePresentation R (Module.Dual R N)]
    (hfin : Module.Finite (Localization.Away g) (chartSections F g))
    (hfree : Module.Free (Localization.Away g) (chartSections F g))
    (h : IsLocalizedModule.Away g ((chartRes F g).comp N.subtype)) :
    Function.Bijective (LocalizedModule.map (Submonoid.powers g) (Module.Dual.eval R N)) := by
  letI hT := RestrictScalars.moduleOrig R (Localization.Away g) (chartSections F g)
  letI hR := RestrictScalars.module R (Localization.Away g) (chartSections F g)
  letI hTower := RestrictScalars.isScalarTower R (Localization.Away g) (chartSections F g)
  exact @doubleDual_map_bijective R N _ (Localization.Away g) _ _ _ _ _ _
    hR hT hTower (Submonoid.powers g) _ ((chartRes F g).comp N.subtype) h _ _
    (@Module.IsReflexive.of_finite_of_free _ _ _ _ hT hfin hfree)

private theorem restrict_app_iso_iff {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (a : M ⟶ N) (W : X.Opens) :
    IsIso (((Scheme.Modules.restrictFunctor f).map a).app W) ↔ IsIso (a.app (f ''ᵁ W)) :=
  Iff.rfl

private theorem iso_app_at_image {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (a : M ⟶ N) [IsIso ((Scheme.Modules.restrictFunctor f).map a)]
    {W : Y.Opens} (hW : W ≤ f.opensRange) : IsIso (a.app W) := by
  have h : f ''ᵁ (f ⁻¹ᵁ W) = W :=
    (f.image_preimage_eq_opensRange_inf W).trans (inf_eq_right.mpr hW)
  rw [← h]
  exact (restrict_app_iso_iff f a _).mp inferInstance

private theorem iso_of_local_app {X : Scheme.{0}} {M N : X.Modules} (a : M ⟶ N)
    {I : Type} (U : I → X.Opens) (hU : iSup U = ⊤)
    (h : ∀ i W, W ≤ U i → IsIso (a.app W)) : IsIso a := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  let b := F.map a
  have hc : (Opens.grothendieckTopology X).CoversTop U := by
    rwa [Opens.coversTop_iff]
  have hb : IsIso b := by
    apply CategoryTheory.Sheaf.isIso_of_coversTop hc
    intro i
    rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
    intro W
    change IsIso (a.app W.unop.left)
    exact h i _ (leOfHom W.unop.hom)
  have hreflect : F.ReflectsIsomorphisms := inferInstanceAs
    ((SheafOfModules.toSheaf X.ringCatSheaf).ReflectsIsomorphisms)
  exact @isIso_of_reflects_iso _ _ _ _ _ _ a F hb hreflect

private theorem iso_on_chart {R : CommRingCat.{0}} {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (a : M ⟶ N) (g : R)
    (h : IsIso (a.app (basicOpen g))) :
    IsIso ((Scheme.Modules.restrictFunctor (affineChart g)).map a) := by
  let f := affineChart g
  let b := (Scheme.Modules.restrictFunctor f).map a
  have htop : IsIso (b.app ⊤) := by
    apply (restrict_app_iso_iff f a _).mpr
    rwa [f.image_top_eq_opensRange, show f.opensRange = basicOpen g from
      Scheme.Hom.opensRange_localizationAway g]
  let T := CommRingCat.of (Localization.Away g)
  let H := modulesSpecToSheaf (R := T)
  letI : IsOpenImmersion f := Scheme.isOpenImmersion_SpecMap_localizationAway g
  letI : (M.restrict f).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f M
  letI : (N.restrict f).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f N
  let c := (H.map b).hom.app (op ⊤)
  letI : IsIso ((forget₂ (ModuleCat T) AddCommGrpCat).map c) := htop
  have hc : IsIso c := isIso_of_reflects_iso c (forget₂ (ModuleCat T) AddCommGrpCat)
  have hb : IsIso (H.map b) := isLocalizing_of_isIso_app_top hc
    ((isIso_fromTildeΓ_iff_isLocalizing (M.restrict f)).mp
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _))
    ((isIso_fromTildeΓ_iff_isLocalizing (N.restrict f)).mp
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _))
  exact @isIso_of_reflects_iso _ _ _ _ _ _ b H hb
    (SpecModulesToSheafFullyFaithful (R := T)).reflectsIsomorphisms

set_option maxHeartbeats 550000 in
private theorem iso_restrict_of_iso_charts {R : CommRingCat.{0}} (U : (Spec R).Opens)
    {M N : (Spec R).Modules} (a : M ⟶ N) (s : Finset R)
    (hc : U.1 ⊆ ⋃ g ∈ s, (basicOpen g : (Spec R).Opens).1)
    (h : ∀ g : s, IsIso ((Scheme.Modules.restrictFunctor (affineChart g.val)).map a)) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map a) := by
  let V (g : s) := U.ι ⁻¹ᵁ basicOpen g.val
  apply iso_of_local_app _ V
  · apply top_unique
    intro p _
    have hp := hc p.property
    obtain ⟨g, hmem⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hgs, hpg⟩ := Set.mem_iUnion.mp hmem
    exact Opens.mem_iSup.mpr ⟨⟨g, hgs⟩, hpg⟩
  · intro g W hW
    apply (restrict_app_iso_iff U.ι a W).mpr
    let f := affineChart (R := R) g.val
    letI : IsIso ((Scheme.Modules.restrictFunctor f).map a) := h g
    apply iso_app_at_image f a
    rw [show f.opensRange = basicOpen g.val from Scheme.Hom.opensRange_localizationAway g.val]
    exact (U.ι.image_mono hW).trans (U.ι.image_preimage_le _)

private noncomputable def mapFromSections {R : CommRingCat.{0}} (F : (Spec R).Modules)
    {M : ModuleCat R} (f : M ⟶ (modulesSpecToSheaf.obj F).presheaf.obj (op ⊤)) :
    tilde M ⟶ F :=
  tilde.map f ≫ Scheme.Modules.fromTildeΓ (R := R) F

set_option maxHeartbeats 200000 in
private theorem iso_from_finite_submodule_app {R : CommRingCat.{0}}
    (F : (Spec R).Modules) {M : ModuleCat R}
    (f : M ⟶ (modulesSpecToSheaf.obj F).presheaf.obj (op ⊤))
    (g : R) (h : IsLocalizedModule.Away g
      (f ≫ (modulesSpecToSheaf.obj F).obj.map (basicOpen g).leTop.op).hom) :
    IsIso ((mapFromSections F f).app (basicOpen g)) := by
  let i := tilde.toOpen M (basicOpen g)
  let k := (modulesSpecToSheaf.map (mapFromSections F f)).hom.app (op (basicOpen g))
  have hi : IsLocalizedModule.Away g i.hom := by
    dsimp only [i]
    infer_instance
  have he : i ≫ k = f ≫ (modulesSpecToSheaf.obj F).obj.map (basicOpen g).leTop.op := by
    dsimp only [i, k, mapFromSections]
    rw [Functor.map_comp]
    change tilde.toOpen M (basicOpen g) ≫
      ((modulesSpecToSheaf.map (tilde.map f)).hom.app (op (basicOpen g)) ≫
        (modulesSpecToSheaf.map (Scheme.Modules.fromTildeΓ (R := R) F)).hom.app (op (basicOpen g))) = _
    rw [tilde.toOpen_map_app_assoc]
    exact congrArg (fun l => f ≫ l)
      (Scheme.Modules.toOpen_fromTildeΓ_app (R := R) F (basicOpen g))
  have hik : IsLocalizedModule.Away g (i ≫ k).hom := he.symm ▸ h
  letI : IsIso k := ModuleCat.isIso_of_isLocalizedModule_comp hi hik
  exact Functor.map_isIso (forget₂ (ModuleCat R) AddCommGrpCat) k

set_option maxHeartbeats 140000 in
private theorem iso_tilde_map_app {R : CommRingCat.{0}} {M N : ModuleCat R}
    (f : M ⟶ N) (g : R)
    (h : Function.Bijective (LocalizedModule.map (Submonoid.powers g) f.hom)) :
    IsIso ((tilde.map (R := R) f).app (basicOpen (R := R) g)) := by
  let k := (modulesSpecToSheaf.map (tilde.map (R := R) f)).hom.app (op (basicOpen (R := R) g))
  have hk : k.hom = IsLocalizedModule.map (Submonoid.powers g)
      (tilde.toOpen M (basicOpen (R := R) g)).hom (tilde.toOpen N (basicOpen (R := R) g)).hom f.hom := by
    apply IsLocalizedModule.ext (Submonoid.powers g) (tilde.toOpen M (basicOpen (R := R) g)).hom
      (IsLocalizedModule.map_units (tilde.toOpen N (basicOpen (R := R) g)).hom)
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, IsLocalizedModule.map_apply]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (tilde.toOpen_map_app f (basicOpen (R := R) g))) x
  have hinv : Function.Bijective k.hom := by
    rw [hk]
    exact (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective (S := Submonoid.powers g)
      (tilde.toOpen M (basicOpen (R := R) g)).hom (tilde.toOpen N (basicOpen (R := R) g)).hom).mpr h
  letI : IsIso k := (ConcreteCategory.isIso_iff_bijective _).mpr hinv
  exact Functor.map_isIso (forget₂ (ModuleCat R) AddCommGrpCat) k

set_option maxHeartbeats 650000 in
private theorem extendBundle (E : puncturedPlane.Modules) (hE : IsVectorBundle E) :
    ∃ (M : ModuleCat PlaneRing), Module.Finite PlaneRing M ∧
      Module.Projective PlaneRing M ∧ Module.Free PlaneRing M ∧ Nonempty ((tilde M).restrict puncturedOpen.ι ≅ E) := by
  classical
  let F := extendBySections E
  have hF : IsLocalizing (modulesSpecToSheaf.obj F) := extensionLocalizing E (bundleQuasicoherent E hE)
  letI : F.IsQuasicoherent := (isQuasicoherent_iff_isIso_fromTildeΓ F).mpr
    ((isIso_fromTildeΓ_iff_isLocalizing F).mpr hF)
  -- Lift a finite set of generators from each trivializing chart.
  obtain ⟨s, hs, hchart⟩ := trivialChartCover E hE
  let G := sections (modulesSpecToSheaf.obj F) ⊤
  have hP (g : s) : Module.Finite (Localization.Away g.val) (chartSections F g.val) ∧
      Module.Free (Localization.Away g.val) (chartSections F g.val) := by
    obtain ⟨n, ⟨e⟩⟩ := (hchart g).2
    exact chartSections_finiteFree F g.val n e
  have hgen (g : s) := finiteChartLifts F g.val hF (hP g).1
  choose t ht using hgen
  let u : Finset G := s.attach.biUnion t
  let N : Submodule PlaneRing G := Submodule.span PlaneRing (u : Set G)
  have hN (g : s) : IsLocalizedModule.Away g.val ((chartRes F g.val).comp N.subtype) := by
    apply ht g N
    intro a ha
    exact Submodule.subset_span (Finset.mem_biUnion.mpr ⟨g, Finset.mem_attach _ _, ha⟩)
  letI : Module.Finite PlaneRing N := Module.Finite.iff_fg.mpr ⟨u, rfl⟩
  -- The double dual is finite free, and evaluation becomes invertible on each chart.
  let M := ModuleCat.of PlaneRing (Module.Dual PlaneRing N)
  letI : Module.Finite PlaneRing M := by
    change Module.Finite PlaneRing (N →ₗ[PlaneRing] PlaneRing)
    infer_instance
  let D := ModuleCat.of PlaneRing (Module.Dual PlaneRing M)
  letI : Module.Finite PlaneRing D := by
    change Module.Finite PlaneRing (M →ₗ[PlaneRing] PlaneRing)
    infer_instance
  letI : Module.Free PlaneRing D := planeDualFree M
  let a : ModuleCat.of PlaneRing N ⟶ (modulesSpecToSheaf.obj F).presheaf.obj (op ⊤) :=
    ModuleCat.ofHom (R := PlaneRing) (Y := G) N.subtype
  let α : tilde (ModuleCat.of PlaneRing N) ⟶ F := mapFromSections F a
  let b : ModuleCat.of PlaneRing N ⟶ D := ModuleCat.ofHom (Module.Dual.eval PlaneRing N)
  let β : tilde (ModuleCat.of PlaneRing N) ⟶ tilde D := tilde.map (R := CommRingCat.of PlaneRing) b
  have hα (g : s) : IsIso (α.app (basicOpen g.val)) := by
    have hh := hN g
    change IsLocalizedModule.Away g.val ((chartSectionsIso F g.val).symm.toLinearMap.comp
      ((res (modulesSpecToSheaf.obj F) (le_top : basicOpen g.val ≤ ⊤)).comp N.subtype)) at hh
    exact iso_from_finite_submodule_app F a g.val
      ((IsLocalizedModule.comp_iff_of_bijective_left _ _ (chartSectionsIso F g.val).symm.bijective).mp hh)
  letI : Module.FinitePresentation (CommRingCat.of PlaneRing) N :=
    Module.finitePresentation_of_finite PlaneRing N
  letI : Module.FinitePresentation (CommRingCat.of PlaneRing)
      (Module.Dual (CommRingCat.of PlaneRing) N) :=
    Module.finitePresentation_of_finite PlaneRing (Module.Dual PlaneRing N)
  have hβ (g : s) : IsIso (β.app (basicOpen g.val)) := by
    exact iso_tilde_map_app (R := CommRingCat.of PlaneRing) b g.val
      (chartDoubleDualMap F g.val N (hP g).1 (hP g).2 (hN g))
  let J := Scheme.Modules.restrictFunctor puncturedOpen.ι
  letI : IsIso (J.map α) := iso_restrict_of_iso_charts puncturedOpen α s hs
    (fun g => iso_on_chart α g.val (hα g))
  letI : IsIso (J.map β) := iso_restrict_of_iso_charts puncturedOpen β s hs
    (fun g => iso_on_chart β g.val (hβ g))
  exact ⟨D, inferInstance, inferInstance, inferInstance, ⟨(asIso (J.map β)).symm ≪≫ asIso (J.map α) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso puncturedOpen.ι).app E⟩⟩

private theorem finiteFreeTilde (M : ModuleCat PlaneRing)
    [Module.Finite PlaneRing M] [Module.Free PlaneRing M] :
    ∃ n : ℕ, Nonempty (tilde M ≅ freeModule (Spec (CommRingCat.of PlaneRing)) n) := by
  classical
  let b := Module.Free.chooseBasis PlaneRing M
  letI : Fintype (Module.Free.ChooseBasisIndex PlaneRing M) := Fintype.ofFinite _
  let b' := b.reindex (Fintype.equivFin (Module.Free.ChooseBasisIndex PlaneRing M))
  exact ⟨_, ⟨(tilde.functor _).mapIso b'.repr.toModuleIso ≪≫ tildeFinsupp _⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_120776.main := by
  intro E hE
  obtain ⟨M, hfinite, hprojective, hfree, ⟨e⟩⟩ := extendBundle E hE
  letI := hfinite
  letI := hprojective
  letI := hfree
  obtain ⟨n, ⟨t⟩⟩ := finiteFreeTilde M
  exact ⟨n, ⟨e.symm ≪≫ (Scheme.Modules.restrictFunctor puncturedOpen.ι).mapIso t ≪≫
    restrictFree puncturedOpen.ι n⟩⟩
