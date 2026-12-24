import OMAStatements.S_mo_419145

open OMA.S_mo_419145
open CategoryTheory

namespace OMA.P_mo_419145

/-! ## Section 1: Categorical Morita invariant -/

def HasUniversalSubquotientProduct (C : Type*) [Category C] : Prop :=
  ∀ (X Y : C), ¬ Limits.IsZero X →
    ∃ (J : Type 0) (P : C) (π : J → (P ⟶ X)),
      Nonempty (Limits.IsLimit (Limits.Fan.mk P π)) ∧
      ∃ (W : C) (m : W ⟶ P) (e : W ⟶ Y), Mono m ∧ Epi e

lemma hasUniversalSubquotientProduct_of_equivalence
    {C D : Type*} [Category C] [Category D] (E : C ≌ D)
    (hC : HasUniversalSubquotientProduct C) :
    HasUniversalSubquotientProduct D := by
  intro X Y hX
  have hX' : ¬ Limits.IsZero (E.inverse.obj X) := by
    intro hz
    apply hX
    refine ⟨fun Z => ?_, fun Z => ?_⟩
    · obtain ⟨h1⟩ := hz.unique_to (E.inverse.obj Z)
      letI : Unique (E.inverse.obj X ⟶ E.inverse.obj Z) := h1
      let e1 : (X ⟶ Z) ≃ (E.inverse.obj X ⟶ E.inverse.obj Z) :=
        { toFun := fun f => E.inverse.map f
          invFun := fun g => (E.counitIso.app X).inv ≫ E.functor.map g ≫ (E.counitIso.app Z).hom
          left_inv := fun f => by simp
          right_inv := fun g => by
            apply E.functor.map_injective
            simp [Category.assoc, E.functor_unit_comp] }
      exact ⟨e1.unique⟩
    · obtain ⟨h1⟩ := hz.unique_from (E.inverse.obj Z)
      letI : Unique (E.inverse.obj Z ⟶ E.inverse.obj X) := h1
      let e1 : (Z ⟶ X) ≃ (E.inverse.obj Z ⟶ E.inverse.obj X) :=
        { toFun := fun f => E.inverse.map f
          invFun := fun g => (E.counitIso.app Z).inv ≫ E.functor.map g ≫ (E.counitIso.app X).hom
          left_inv := fun f => by simp
          right_inv := fun g => by
            apply E.functor.map_injective
            simp [Category.assoc, E.functor_unit_comp] }
      exact ⟨e1.unique⟩
  obtain ⟨J, P, π, ⟨hlim⟩, W, m, e, hm, he⟩ := hC (E.inverse.obj X) (E.inverse.obj Y) hX'
  refine ⟨J, E.functor.obj P, fun j => E.functor.map (π j) ≫ (E.counitIso.app X).hom, ?_,
    E.functor.obj W, E.functor.map m, E.functor.map e ≫ (E.counitIso.app Y).hom, ?_, ?_⟩
  · refine ⟨Limits.mkFanLimit (Limits.Fan.mk (E.functor.obj P)
      (fun j => E.functor.map (π j) ≫ (E.counitIso.app X).hom))
      (fun s => (E.counitIso.app s.pt).inv ≫
        E.functor.map (hlim.lift (Limits.Fan.mk (E.inverse.obj s.pt)
          (fun j => E.inverse.map (s.proj j)))))
      (fun s j => by
        rw [Category.assoc]
        change (E.counitIso.app s.pt).inv ≫
          E.functor.map (hlim.lift (Limits.Fan.mk (E.inverse.obj s.pt)
            (fun j => E.inverse.map (s.proj j)))) ≫
          E.functor.map (π j) ≫ (E.counitIso.app X).hom = s.proj j
        rw [← E.functor.map_comp_assoc]
        have hfac := hlim.fac (Limits.Fan.mk (E.inverse.obj s.pt)
          (fun j => E.inverse.map (s.proj j))) ⟨j⟩
        simp only [Limits.Fan.mk_π_app] at hfac
        rw [hfac]
        change (E.counitIso.app s.pt).inv ≫
          (E.inverse ⋙ E.functor).map (s.proj j) ≫ E.counit.app X = s.proj j
        have hnat : (E.inverse ⋙ E.functor).map (s.proj j) ≫ E.counit.app X =
            E.counit.app s.pt ≫ s.proj j := E.counit.naturality (s.proj j)
        rw [hnat]
        simp)
      (fun s g hg => by
        rw [Iso.eq_inv_comp]
        apply E.inverse.map_injective
        rw [← cancel_epi (E.unitIso.app (E.inverse.obj s.pt)).hom,
          ← cancel_mono (E.unitIso.app P).inv]
        apply hlim.hom_ext
        rintro ⟨j⟩
        simp only [Limits.Fan.mk_π_app, Category.assoc]
        have hfac := hlim.fac (Limits.Fan.mk (E.inverse.obj s.pt)
          (fun j => E.inverse.map (s.proj j))) ⟨j⟩
        simp only [Limits.Fan.mk_π_app] at hfac
        have hgj : g ≫ E.functor.map (π j) ≫ (E.counitIso.app X).hom = s.proj j := hg j
        have htri : (E.unitIso.app (E.inverse.obj s.pt)).hom ≫
            E.inverse.map (E.counitIso.app s.pt).hom = 𝟙 (E.inverse.obj s.pt) := by
          change E.unit.app (E.inverse.obj s.pt) ≫ E.inverse.map (E.counit.app s.pt) = _
          rw [E.unit_app_inverse, ← E.inverse.map_comp]
          simp
        have htriX : E.inverse.map (E.counitIso.app X).inv ≫
            (E.unitIso.app (E.inverse.obj X)).inv = 𝟙 (E.inverse.obj X) := by
          change E.inverse.map (E.counitInv.app X) ≫ E.unitInv.app (E.inverse.obj X) = _
          rw [← E.unit_app_inverse]
          simp
        calc (E.unitIso.app (E.inverse.obj s.pt)).hom ≫
              E.inverse.map ((E.counitIso.app s.pt).hom ≫ g) ≫ (E.unitIso.app P).inv ≫ π j
            = ((E.unitIso.app (E.inverse.obj s.pt)).hom ≫
              E.inverse.map (E.counitIso.app s.pt).hom) ≫
              E.inverse.map g ≫ (E.unitIso.app P).inv ≫ π j := by
                simp [Category.assoc]
          _ = E.inverse.map g ≫ (E.unitIso.app P).inv ≫ π j := by rw [htri]; simp
          _ = E.inverse.map g ≫ E.inverse.map (E.functor.map (π j)) ≫
              (E.unitIso.app (E.inverse.obj X)).inv := by
                simp [Category.assoc]
          _ = E.inverse.map (g ≫ E.functor.map (π j)) ≫
              (E.unitIso.app (E.inverse.obj X)).inv := by
                simp [Category.assoc]
          _ = E.inverse.map (g ≫ E.functor.map (π j) ≫ (E.counitIso.app X).hom) ≫
              E.inverse.map (E.counitIso.app X).inv ≫ (E.unitIso.app (E.inverse.obj X)).inv := by
                simp [Category.assoc]
          _ = E.inverse.map (s.proj j) ≫
              (E.inverse.map (E.counitIso.app X).inv ≫ (E.unitIso.app (E.inverse.obj X)).inv) := by
                rw [hgj]
          _ = E.inverse.map (s.proj j) := by rw [htriX]; simp
          _ = hlim.lift (Limits.Fan.mk (E.inverse.obj s.pt)
                (fun j => E.inverse.map (s.proj j))) ≫ π j := hfac.symm
          _ = (E.unitIso.app (E.inverse.obj s.pt)).hom ≫
              E.inverse.map (E.functor.map (hlim.lift (Limits.Fan.mk (E.inverse.obj s.pt)
                (fun j => E.inverse.map (s.proj j))))) ≫ (E.unitIso.app P).inv ≫ π j := by
                simp [Category.assoc])⟩
  · infer_instance
  · infer_instance

lemma hasUniversalSubquotientProduct_of_simple_ring (R : Type 0) [Ring R]
    (hsimple : ∀ (I : TwoSidedIdeal R), I = ⊥ ∨ I = ⊤) :
    HasUniversalSubquotientProduct (ModuleCat.{0} R) := by
  intro X Y hX
  have hXne : ∃ x₀ : X, x₀ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hX
    exact (Limits.IsZero.iff_id_eq_zero X).mpr (by ext x; exact h x)
  obtain ⟨x₀, hx₀⟩ := hXne
  have hAnn : ∀ a : R, (∀ x : X, a • x = 0) → a = 0 := by
    intro a ha
    let I : TwoSidedIdeal R := TwoSidedIdeal.mk'
      { r : R | ∀ x : X, r • x = 0 }
      (fun x => zero_smul R x)
      (fun hr hs x => by rw [add_smul, hr x, hs x, add_zero])
      (fun hr x => by rw [neg_smul, hr x, neg_zero])
      (fun {r s} hs x => by rw [mul_smul, hs x, smul_zero])
      (fun {r s} hr x => by rw [mul_smul, hr (s • x)])
    have hmemI : ∀ r : R, r ∈ I ↔ ∀ x : X, r • x = 0 := fun r => by
      simp [I, TwoSidedIdeal.mem_iff, TwoSidedIdeal.mk']
    have hI : I = ⊥ ∨ I = ⊤ := hsimple I
    rcases hI with hbot | htop
    · have : a ∈ I := (hmemI a).mpr ha
      rw [hbot] at this
      exact this
    · have h1 : (1 : R) ∈ I := htop.symm ▸ trivial
      have : (1 : R) • x₀ = 0 := (hmemI 1).mp h1 x₀
      rw [one_smul] at this
      exact False.elim (hx₀ this)
  let J : Type 0 := Y × X
  let P : ModuleCat.{0} R := ModuleCat.of R (J → X)
  let π : J → (P ⟶ X) := fun j => ModuleCat.ofHom (LinearMap.proj j)
  refine ⟨J, P, π, ?_, ModuleCat.of R (Y →₀ R), ?_, ?_, ?_, ?_⟩
  · refine ⟨Limits.mkFanLimit (Limits.Fan.mk P π)
      (fun s => ModuleCat.ofHom
        { toFun := fun z j => s.proj j z
          map_add' := fun z₁ z₂ => by ext j; exact map_add (s.proj j).hom z₁ z₂
          map_smul' := fun r z => by ext j; exact map_smul (s.proj j).hom r z })
      (fun s j => by ext z; rfl)
      (fun s g hg => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        funext j
        have hgj := hg j
        exact congr_arg (fun f : s.pt ⟶ X => f z) hgj)⟩
  · exact ModuleCat.ofHom
      { toFun := fun f j => f j.1 • j.2
        map_add' := fun f₁ f₂ => by ext j; simp [add_smul]
        map_smul' := fun r f => by ext j; simp [mul_smul] }
  · exact ModuleCat.ofHom (Finsupp.linearCombination R (fun y : Y => y))
  · rw [ModuleCat.mono_iff_injective]
    intro f₁ f₂ h
    ext y
    apply sub_eq_zero.mp
    apply hAnn (f₁ y - f₂ y)
    intro x
    rw [sub_smul, sub_eq_zero]
    exact congr_fun h (y, x)
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    refine ⟨Finsupp.single y 1, ?_⟩
    simp

lemma not_hasUniversalSubquotientProduct_of_annihilator (R : Type 0) [Ring R]
    (X : ModuleCat.{0} R) (hX : ¬ Limits.IsZero X)
    (a : R) (ha : a ≠ 0) (hann : ∀ x : X, a • x = 0) :
    ¬ HasUniversalSubquotientProduct (ModuleCat.{0} R) := by
  intro hU
  obtain ⟨J, P, π, ⟨hlim⟩, W, m, e, hm, he⟩ := hU X (ModuleCat.of R R) hX
  have hP : ∀ p : P, a • p = 0 := by
    intro p
    let f₁ : ModuleCat.of R R ⟶ P := ModuleCat.ofHom
      { toFun := fun r => r • (a • p)
        map_add' := fun r₁ r₂ => add_smul r₁ r₂ (a • p)
        map_smul' := fun r₁ r₂ => mul_smul r₁ r₂ (a • p) }
    let f₂ : ModuleCat.of R R ⟶ P := 0
    have heq : f₁ = f₂ := by
      apply hlim.hom_ext
      rintro ⟨j⟩
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      simp [f₁, f₂, hann]
    have h1 := congr_arg (fun f : ModuleCat.of R R ⟶ P => f (1 : R)) heq
    simpa [f₁, f₂] using h1
  have hm_inj : Function.Injective m := (ModuleCat.mono_iff_injective m).mp hm
  have hW : ∀ w : W, a • w = 0 := by
    intro w
    apply hm_inj
    rw [map_smul, hP, map_zero]
  have he_surj : Function.Surjective e := (ModuleCat.epi_iff_surjective e).mp he
  obtain ⟨w, hw⟩ := he_surj (1 : R)
  have : a = 0 := by
    calc a = a • (1 : R) := by simp
      _ = a • e w := by rw [hw]
      _ = e (a • w) := (map_smul e.hom a w).symm
      _ = e 0 := by rw [hW w]
      _ = 0 := map_zero e.hom
  exact ha this

/-! ## Section 2: Concrete sl2(C), Cartan subalgebra, root system, base, rho, lam -/

structure SL2 where
  e : ℂ
  h : ℂ
  f : ℂ

lemma SL2.ext {x y : SL2} (he : x.e = y.e) (hh : x.h = y.h) (hf : x.f = y.f) : x = y := by
  cases x; cases y; simp_all

instance : Zero SL2 := ⟨⟨0, 0, 0⟩⟩
instance : Add SL2 := ⟨fun x y => ⟨x.e + y.e, x.h + y.h, x.f + y.f⟩⟩
instance : Neg SL2 := ⟨fun x => ⟨-x.e, -x.h, -x.f⟩⟩
instance : Sub SL2 := ⟨fun x y => ⟨x.e - y.e, x.h - y.h, x.f - y.f⟩⟩
instance : SMul ℂ SL2 := ⟨fun c x => ⟨c * x.e, c * x.h, c * x.f⟩⟩
instance : SMul ℕ SL2 := ⟨fun n x => ⟨n • x.e, n • x.h, n • x.f⟩⟩
instance : SMul ℤ SL2 := ⟨fun n x => ⟨n • x.e, n • x.h, n • x.f⟩⟩
instance : Bracket SL2 SL2 :=
  ⟨fun x y => ⟨2 * (x.h * y.e - x.e * y.h), x.e * y.f - x.f * y.e, -2 * (x.h * y.f - x.f * y.h)⟩⟩

@[simp] lemma SL2.zero_e : (0 : SL2).e = 0 := rfl
@[simp] lemma SL2.zero_h : (0 : SL2).h = 0 := rfl
@[simp] lemma SL2.zero_f : (0 : SL2).f = 0 := rfl
@[simp] lemma SL2.add_e (x y : SL2) : (x + y).e = x.e + y.e := rfl
@[simp] lemma SL2.add_h (x y : SL2) : (x + y).h = x.h + y.h := rfl
@[simp] lemma SL2.add_f (x y : SL2) : (x + y).f = x.f + y.f := rfl
@[simp] lemma SL2.neg_e (x : SL2) : (-x).e = -x.e := rfl
@[simp] lemma SL2.neg_h (x : SL2) : (-x).h = -x.h := rfl
@[simp] lemma SL2.neg_f (x : SL2) : (-x).f = -x.f := rfl
@[simp] lemma SL2.sub_e (x y : SL2) : (x - y).e = x.e - y.e := rfl
@[simp] lemma SL2.sub_h (x y : SL2) : (x - y).h = x.h - y.h := rfl
@[simp] lemma SL2.sub_f (x y : SL2) : (x - y).f = x.f - y.f := rfl
@[simp] lemma SL2.smul_e (c : ℂ) (x : SL2) : (c • x).e = c * x.e := rfl
@[simp] lemma SL2.smul_h (c : ℂ) (x : SL2) : (c • x).h = c * x.h := rfl
@[simp] lemma SL2.smul_f (c : ℂ) (x : SL2) : (c • x).f = c * x.f := rfl
@[simp] lemma SL2.lie_e (x y : SL2) : ⁅x, y⁆.e = 2 * (x.h * y.e - x.e * y.h) := rfl
@[simp] lemma SL2.lie_h (x y : SL2) : ⁅x, y⁆.h = x.e * y.f - x.f * y.e := rfl
@[simp] lemma SL2.lie_f (x y : SL2) : ⁅x, y⁆.f = -2 * (x.h * y.f - x.f * y.h) := rfl

instance : AddCommGroup SL2 where
  add_assoc x y z := by apply SL2.ext <;> simp [add_assoc]
  zero_add x := by apply SL2.ext <;> simp
  add_zero x := by apply SL2.ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by apply SL2.ext <;> change (0 : ℕ) • _ = 0 <;> simp
  nsmul_succ n x := by apply SL2.ext <;> change (n + 1 : ℕ) • _ = n • _ + _ <;> simp [add_nsmul] <;> ring
  zsmul := (· • ·)
  zsmul_zero' x := by apply SL2.ext <;> change (0 : ℤ) • _ = 0 <;> simp
  zsmul_succ' n x := by apply SL2.ext <;> change (Int.ofNat n.succ) • _ = (n : ℤ) • _ + _ <;> simp [add_zsmul] <;> ring
  zsmul_neg' n x := by apply SL2.ext <;> change (Int.negSucc n) • _ = -((n + 1 : ℤ) • _) <;> simp [negSucc_zsmul] <;> ring
  neg_add_cancel x := by apply SL2.ext <;> simp
  add_comm x y := by apply SL2.ext <;> simp [add_comm]
  sub_eq_add_neg x y := by apply SL2.ext <;> simp [sub_eq_add_neg]

instance : Module ℂ SL2 where
  one_smul x := by apply SL2.ext <;> simp
  mul_smul c₁ c₂ x := by apply SL2.ext <;> simp [mul_assoc]
  smul_zero c := by apply SL2.ext <;> simp
  smul_add c x y := by apply SL2.ext <;> simp [mul_add]
  add_smul c₁ c₂ x := by apply SL2.ext <;> simp [add_mul]
  zero_smul x := by apply SL2.ext <;> simp

instance : LieRing SL2 where
  add_lie x y z := by apply SL2.ext <;> simp <;> ring
  lie_add x y z := by apply SL2.ext <;> simp <;> ring
  lie_self x := by apply SL2.ext <;> simp <;> ring
  leibniz_lie x y z := by apply SL2.ext <;> simp <;> ring

instance : LieAlgebra ℂ SL2 where
  lie_smul c x y := by apply SL2.ext <;> simp <;> ring

def sl2Equiv : SL2 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.e, x.h, x.f]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

instance : FiniteDimensional ℂ SL2 :=
  Module.Finite.equiv sl2Equiv.symm

def E₀ : SL2 := ⟨1, 0, 0⟩
def H₀ : SL2 := ⟨0, 1, 0⟩
def F₀ : SL2 := ⟨0, 0, 1⟩

lemma sl2_decomp (x : SL2) : x = x.e • E₀ + x.h • H₀ + x.f • F₀ := by
  apply SL2.ext <;> simp [E₀, H₀, F₀]

@[simp] lemma lie_E₀_F₀ : ⁅E₀, F₀⁆ = H₀ := by apply SL2.ext <;> simp [E₀, H₀, F₀]
@[simp] lemma lie_H₀_E₀ : ⁅H₀, E₀⁆ = (2 : ℂ) • E₀ := by apply SL2.ext <;> simp [E₀, H₀, F₀]
@[simp] lemma lie_H₀_F₀ : ⁅H₀, F₀⁆ = (-2 : ℂ) • F₀ := by apply SL2.ext <;> simp [E₀, H₀, F₀]

instance : Nontrivial SL2 := ⟨⟨E₀, 0, fun h => by have := congr_arg SL2.e h; simp [E₀] at this⟩⟩

instance : LieAlgebra.IsSimple ℂ SL2 where
  non_abelian := by
    intro hab
    have h1 : ⁅E₀, F₀⁆ = 0 := hab.trivial E₀ F₀
    rw [lie_E₀_F₀] at h1
    have h2 := congr_arg SL2.h h1
    simp [H₀] at h2
  eq_bot_or_eq_top := by
    intro I
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      have hne : ∃ x ∈ I, x ≠ 0 := by
        by_contra h
        push_neg at h
        apply hbot
        ext x
        simp only [LieSubmodule.mem_bot]
        exact ⟨h x, fun hx => hx ▸ I.zero_mem⟩
      obtain ⟨x, hxI, hx0⟩ := hne
      have hE : E₀ ∈ I := by
        by_cases hf : x.f ≠ 0
        · have h1 : ⁅E₀, ⁅E₀, x⁆⁆ ∈ I := I.lie_mem (I.lie_mem hxI)
          have h2 : ⁅E₀, ⁅E₀, x⁆⁆ = (-2 * x.f) • E₀ := by
            apply SL2.ext <;> simp [E₀] <;> ring
          rw [h2] at h1
          have hsmul : ((-2 * x.f)⁻¹) • ((-2 * x.f) • E₀) ∈ I := I.smul_mem _ h1
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hf), one_smul] at hsmul
        · push_neg at hf
          by_cases hh : x.h ≠ 0
          · have h1 : ⁅E₀, x⁆ ∈ I := I.lie_mem hxI
            have h2 : ⁅E₀, x⁆ = (-2 * x.h) • E₀ := by
              apply SL2.ext <;> simp [E₀, hf] <;> ring
            rw [h2] at h1
            have hsmul : ((-2 * x.h)⁻¹) • ((-2 * x.h) • E₀) ∈ I := I.smul_mem _ h1
            rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hh), one_smul] at hsmul
          · push_neg at hh
            have he : x.e ≠ 0 := by
              intro he0
              exact hx0 (SL2.ext he0 hh hf)
            have h2 : x = x.e • E₀ := by apply SL2.ext <;> simp [E₀, hh, hf]
            rw [h2] at hxI
            have hsmul : (x.e⁻¹) • (x.e • E₀) ∈ I := I.smul_mem _ hxI
            rwa [smul_smul, inv_mul_cancel₀ he, one_smul] at hsmul
      have hH : H₀ ∈ I := by
        have h1 : ⁅F₀, E₀⁆ ∈ I := I.lie_mem hE
        rw [← lie_E₀_F₀, ← lie_skew]
        exact I.neg_mem h1
      have hF : F₀ ∈ I := by
        have h1 : ⁅F₀, H₀⁆ ∈ I := I.lie_mem hH
        have h2 : ⁅H₀, F₀⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem h1
        rw [lie_H₀_F₀] at h2
        have hsmul : ((-2 : ℂ)⁻¹) • ((-2 : ℂ) • F₀) ∈ I := I.smul_mem _ h2
        rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hsmul
      rw [eq_top_iff]
      intro y _
      rw [sl2_decomp y]
      exact I.add_mem (I.add_mem (I.smul_mem _ hE) (I.smul_mem _ hH)) (I.smul_mem _ hF)

def cartanH : LieSubalgebra ℂ SL2 where
  carrier := { x : SL2 | x.e = 0 ∧ x.f = 0 }
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c x hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩

def H₀_mem : cartanH := ⟨H₀, rfl, rfl⟩

lemma cartanH_eq_smul (h : cartanH) : h = h.1.h • H₀_mem := by
  ext
  apply SL2.ext
  · simp [h.2.1, H₀_mem, H₀]
  · simp [H₀_mem, H₀]
  · simp [h.2.2, H₀_mem, H₀]

instance : IsLieAbelian cartanH where
  trivial x y := by
    ext
    apply SL2.ext
    · simp [x.2.1, y.2.1]
    · simp [x.2.1, x.2.2, y.2.1, y.2.2]
    · simp [x.2.2, y.2.2]

instance : cartanH.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm
    · intro x hx
      have h1 : ⁅H₀, x⁆ ∈ cartanH := hx H₀_mem
      have he : x.e = 0 := by
        have := h1.1
        simp [H₀] at this
        exact this
      have hf : x.f = 0 := by
        have := h1.2
        simp [H₀] at this
        exact this
      exact ⟨he, hf⟩
    · exact LieSubalgebra.le_normalizer cartanH

def alphaFun : cartanH → ℂ := fun h => 2 * h.1.h

lemma mem_rootSpace_alphaFun : E₀ ∈ LieAlgebra.rootSpace cartanH alphaFun := by
  rw [LieModule.mem_genWeightSpace]
  intro h
  refine ⟨1, ?_⟩
  simp only [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    LieModule.toEnd_apply_apply]
  apply SL2.ext
  · simp [E₀, alphaFun, h.2.1]
  · simp [E₀, alphaFun, h.2.1, h.2.2]
  · simp [E₀, alphaFun, h.2.2]

lemma mem_rootSpace_neg_alphaFun : F₀ ∈ LieAlgebra.rootSpace cartanH (-alphaFun) := by
  rw [LieModule.mem_genWeightSpace]
  intro h
  refine ⟨1, ?_⟩
  simp only [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    LieModule.toEnd_apply_apply, Pi.neg_apply]
  apply SL2.ext
  · simp [F₀, alphaFun, h.2.1]
  · simp [F₀, alphaFun, h.2.1, h.2.2]
  · simp [F₀, alphaFun, h.2.2]

lemma rootSpace_alphaFun_ne_bot : LieAlgebra.rootSpace cartanH alphaFun ≠ ⊥ := by
  intro hbot
  have h1 : E₀ ∈ (⊥ : LieSubmodule ℂ cartanH SL2) := hbot ▸ mem_rootSpace_alphaFun
  simp only [LieSubmodule.mem_bot] at h1
  have := congr_arg SL2.e h1
  simp [E₀] at this

lemma rootSpace_neg_alphaFun_ne_bot : LieAlgebra.rootSpace cartanH (-alphaFun) ≠ ⊥ := by
  intro hbot
  have h1 : F₀ ∈ (⊥ : LieSubmodule ℂ cartanH SL2) := hbot ▸ mem_rootSpace_neg_alphaFun
  simp only [LieSubmodule.mem_bot] at h1
  have := congr_arg SL2.f h1
  simp [F₀] at this

def alphaRoot : cartanH.root :=
  ⟨⟨alphaFun, rootSpace_alphaFun_ne_bot⟩, by
    have hnz : (⟨alphaFun, rootSpace_alphaFun_ne_bot⟩ : LieModule.Weight ℂ cartanH SL2).IsNonZero := by
      intro h0
      have : alphaFun H₀_mem = 0 := congr_fun h0 H₀_mem
      simp [alphaFun, H₀_mem, H₀] at this
    simpa using hnz⟩

def negAlphaRoot : cartanH.root :=
  ⟨⟨-alphaFun, rootSpace_neg_alphaFun_ne_bot⟩, by
    have hnz : (⟨-alphaFun, rootSpace_neg_alphaFun_ne_bot⟩ : LieModule.Weight ℂ cartanH SL2).IsNonZero := by
      intro h0
      have : (-alphaFun) H₀_mem = 0 := congr_fun h0 H₀_mem
      simp [alphaFun, H₀_mem, H₀] at this
    simpa using hnz⟩

lemma root_eq_alpha_or_neg (β : cartanH.root) : β = alphaRoot ∨ β = negAlphaRoot := by
  have hne : LieAlgebra.rootSpace cartanH (β.1 : cartanH → ℂ) ≠ ⊥ := β.1.2
  have hex : ∃ x ∈ LieAlgebra.rootSpace cartanH (β.1 : cartanH → ℂ), x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    ext x
    simp only [LieSubmodule.mem_bot]
    exact ⟨h x, fun hx => hx ▸ (LieAlgebra.rootSpace cartanH (β.1 : cartanH → ℂ)).zero_mem⟩
  obtain ⟨x, hx, hx0⟩ := hex
  rw [LieModule.mem_genWeightSpace] at hx
  obtain ⟨n, hn⟩ := hx H₀_mem
  have hpow : ∀ (k : ℕ) (y : SL2),
      ((LieModule.toEnd ℂ cartanH SL2 H₀_mem - (β.1 H₀_mem) • (1 : Module.End ℂ SL2)) ^ k) y =
      ⟨(2 - β.1 H₀_mem) ^ k * y.e, (0 - β.1 H₀_mem) ^ k * y.h, (-2 - β.1 H₀_mem) ^ k * y.f⟩ := by
    intro k
    induction k with
    | zero => intro y; apply SL2.ext <;> simp
    | succ k ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        LieModule.toEnd_apply_apply]
      apply SL2.ext <;> simp [H₀_mem, H₀] <;> ring
  rw [hpow n x] at hn
  have hβnz : β.1.IsNonZero :=
    LieModule.Weight.coe_toLinear_ne_zero_iff.mp ((LieAlgebra.IsKilling.rootSystem cartanH).ne_zero β)
  have hβ0 : β.1 H₀_mem ≠ 0 := by
    intro h0
    apply hβnz
    ext h
    rw [cartanH_eq_smul h]
    have hlin := β.1.toLinear.map_smul h.1.h H₀_mem
    simp only [LieModule.Weight.toLinear_apply] at hlin
    rw [hlin, h0, smul_zero]
    rfl
  have hh0 : x.h = 0 := by
    have := congr_arg SL2.h hn
    simp only [SL2.zero_h, zero_sub] at this
    have hpow0 : (-β.1 H₀_mem) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hβ0)
    exact (mul_eq_zero.mp this).resolve_left hpow0
  by_cases he : x.e ≠ 0
  · left
    have h2 : β.1 H₀_mem = 2 := by
      have := congr_arg SL2.e hn
      simp only [SL2.zero_e] at this
      have hpow0 : (2 - β.1 H₀_mem) ^ n = 0 := (mul_eq_zero.mp this).resolve_right he
      exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)).symm
    apply Subtype.ext
    ext h
    rw [cartanH_eq_smul h]
    have hlin := β.1.toLinear.map_smul h.1.h H₀_mem
    simp only [LieModule.Weight.toLinear_apply] at hlin
    rw [hlin, h2]
    simp [alphaRoot, alphaFun, H₀_mem, H₀, smul_eq_mul, mul_comm]
  · push_neg at he
    right
    have hf : x.f ≠ 0 := by
      intro hf0
      exact hx0 (SL2.ext he hh0 hf0)
    have h2 : β.1 H₀_mem = -2 := by
      have := congr_arg SL2.f hn
      simp only [SL2.zero_f] at this
      have hpow0 : (-2 - β.1 H₀_mem) ^ n = 0 := (mul_eq_zero.mp this).resolve_right hf
      exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)).symm
    apply Subtype.ext
    ext h
    rw [cartanH_eq_smul h]
    have hlin := β.1.toLinear.map_smul h.1.h H₀_mem
    simp only [LieModule.Weight.toLinear_apply] at hlin
    rw [hlin, h2]
    simp [negAlphaRoot, alphaFun, H₀_mem, H₀, smul_eq_mul]
    ring

lemma coroot_alphaRoot : LieAlgebra.IsKilling.coroot alphaRoot.1 = H₀_mem := by
  have h1 := cartanH_eq_smul (LieAlgebra.IsKilling.coroot alphaRoot.1)
  have hαnz : alphaRoot.1.IsNonZero :=
    LieModule.Weight.coe_toLinear_ne_zero_iff.mp ((LieAlgebra.IsKilling.rootSystem cartanH).ne_zero alphaRoot)
  have h2 := LieAlgebra.IsKilling.root_apply_coroot hαnz
  rw [h1] at h2
  have h3 : (alphaRoot.1 : cartanH → ℂ) ((LieAlgebra.IsKilling.coroot alphaRoot.1).1.h • H₀_mem) =
      2 * (LieAlgebra.IsKilling.coroot alphaRoot.1).1.h := by
    simp [alphaRoot, alphaFun, H₀_mem, H₀]
  rw [h3] at h2
  have hh : (LieAlgebra.IsKilling.coroot alphaRoot.1).1.h = 1 := by
    linear_combination h2 / 2
  rw [h1, hh, one_smul]

lemma rootSpace_alphaRoot_eq (e : SL2) (he : e ∈ LieAlgebra.rootSpace cartanH (alphaRoot : cartanH → ℂ)) :
    e = e.e • E₀ := by
  rw [LieModule.mem_genWeightSpace] at he
  obtain ⟨n, hn⟩ := he H₀_mem
  have hpow : ∀ (k : ℕ) (y : SL2),
      ((LieModule.toEnd ℂ cartanH SL2 H₀_mem - (2 : ℂ) • (1 : Module.End ℂ SL2)) ^ k) y =
      ⟨0 ^ k * y.e, (-2 : ℂ) ^ k * y.h, (-4 : ℂ) ^ k * y.f⟩ := by
    intro k
    induction k with
    | zero => intro y; apply SL2.ext <;> simp
    | succ k ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        LieModule.toEnd_apply_apply]
      apply SL2.ext <;> simp [H₀_mem, H₀] <;> ring
  have hval : (alphaRoot : cartanH → ℂ) H₀_mem = 2 := by simp [alphaRoot, alphaFun, H₀_mem, H₀]
  rw [hval, hpow n e] at hn
  have hh0 : e.h = 0 := by
    have := congr_arg SL2.h hn
    simp only [SL2.zero_h] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero n (by norm_num))
  have hf0 : e.f = 0 := by
    have := congr_arg SL2.f hn
    simp only [SL2.zero_f] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero n (by norm_num))
  apply SL2.ext <;> simp [E₀, hh0, hf0]

lemma rootSystem_negAlphaRoot :
    (LieAlgebra.IsKilling.rootSystem cartanH).root negAlphaRoot =
      -(LieAlgebra.IsKilling.rootSystem cartanH).root alphaRoot := by
  ext h
  simp [negAlphaRoot, alphaRoot, alphaFun]

lemma rootSystem_coroot_negAlphaRoot :
    (LieAlgebra.IsKilling.rootSystem cartanH).coroot negAlphaRoot =
      -(LieAlgebra.IsKilling.rootSystem cartanH).coroot alphaRoot := by
  have h1 : negAlphaRoot.1 = -alphaRoot.1 := by ext h; rfl
  simp only [LieAlgebra.IsKilling.rootSystem_coroot_apply, h1, LieAlgebra.IsKilling.coroot_neg]

noncomputable def sl2Base : (LieAlgebra.IsKilling.rootSystem cartanH).Base where
  support := {alphaRoot}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    exact (LieAlgebra.IsKilling.rootSystem cartanH).ne_zero alphaRoot
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    exact (LieAlgebra.IsKilling.rootSystem cartanH).flip.ne_zero alphaRoot
  root_mem_or_neg_mem β := by
    rcases root_eq_alpha_or_neg β with rfl | rfl
    · left
      exact AddSubmonoid.subset_closure (by simp)
    · right
      rw [rootSystem_negAlphaRoot, neg_neg]
      exact AddSubmonoid.subset_closure (by simp)
  coroot_mem_or_neg_mem β := by
    rcases root_eq_alpha_or_neg β with rfl | rfl
    · left
      exact AddSubmonoid.subset_closure (by simp)
    · right
      rw [rootSystem_coroot_negAlphaRoot, neg_neg]
      exact AddSubmonoid.subset_closure (by simp)

lemma sl2Base_isPos_iff (β : cartanH.root) : sl2Base.IsPos β ↔ β = alphaRoot := by
  constructor
  · intro hpos
    rcases root_eq_alpha_or_neg β with rfl | rfl
    · rfl
    · exfalso
      have hα : sl2Base.IsPos alphaRoot :=
        RootPairing.Base.isPos_of_mem_support (by simp [sl2Base])
      have hne : sl2Base.height negAlphaRoot = -1 := by
        have h1 : (LieAlgebra.IsKilling.rootSystem cartanH).root negAlphaRoot =
            ∑ l ∈ sl2Base.support, (fun _ => (-1 : ℤ)) l • (LieAlgebra.IsKilling.rootSystem cartanH).root l := by
          simpa [sl2Base] using rootSystem_negAlphaRoot
        rw [sl2Base.height_eq_sum h1]
        simp [sl2Base]
      rw [RootPairing.Base.isPos_iff, hne] at hpos
      omega
  · rintro rfl
    exact RootPairing.Base.isPos_of_mem_support (by simp [sl2Base])

lemma rho_sl2Base_apply_H₀ : rho cartanH sl2Base H₀_mem = 1 := by
  classical
  have hfilt : Finset.univ.filter (fun β : cartanH.root => sl2Base.IsPos β) = {alphaRoot} := by
    ext β
    simp [sl2Base_isPos_iff]
  unfold rho
  simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, smul_eq_mul]
  have hfilt' : Finset.filter (fun α : cartanH.root => sl2Base.IsPos α) Finset.univ = {alphaRoot} := hfilt
  rw [hfilt', Finset.sum_singleton]
  change (1 / 2 : ℂ) * (2 * H₀.h) = 1
  simp [H₀]

noncomputable def lamSL2 : Module.Dual ℂ cartanH := (-2 : ℂ) • rho cartanH sl2Base

lemma isAntidominantRegular_lamSL2 : IsAntidominantRegular cartanH sl2Base lamSL2 := by
  intro β hβ
  rw [sl2Base_isPos_iff] at hβ
  subst hβ
  refine ⟨(-2 : ℝ), by norm_num, ?_⟩
  rw [coroot_alphaRoot]
  simp [lamSL2, rho_sl2Base_apply_H₀]

lemma lam_add_rho_apply_H₀ : (lamSL2 + rho cartanH sl2Base) H₀_mem = -1 := by
  simp [lamSL2, rho_sl2Base_apply_H₀]
  ring

lemma lam_sub_rho_apply_H₀ : (lamSL2 - rho cartanH sl2Base) H₀_mem = -3 := by
  simp [lamSL2, rho_sl2Base_apply_H₀]
  ring

/-! ## Section 3: Verma modules, central characters, and the 2-dimensional quotient -/

abbrev Verma (μ : ℂ) : Type := ℕ →₀ ℂ

noncomputable def hOp (μ : ℂ) : Module.End ℂ (Verma μ) :=
  Finsupp.lsum ℂ (fun n : ℕ => (μ - 2 * (n : ℂ)) • Finsupp.lsingle n)

noncomputable def fOp (μ : ℂ) : Module.End ℂ (Verma μ) :=
  Finsupp.lsum ℂ (fun n : ℕ => Finsupp.lsingle (n + 1))

noncomputable def eOp (μ : ℂ) : Module.End ℂ (Verma μ) :=
  Finsupp.lsum ℂ (fun n : ℕ =>
    match n with
    | 0 => 0
    | k + 1 => ((k + 1 : ℂ) * (μ - (k : ℂ))) • Finsupp.lsingle k)

@[simp] lemma hOp_single (μ : ℂ) (n : ℕ) (c : ℂ) :
    hOp μ (Finsupp.single n c) = (μ - 2 * (n : ℂ)) • Finsupp.single n c := by
  simp [hOp]

@[simp] lemma fOp_single (μ : ℂ) (n : ℕ) (c : ℂ) :
    fOp μ (Finsupp.single n c) = Finsupp.single (n + 1) c := by
  simp [fOp]

@[simp] lemma eOp_single_zero (μ : ℂ) (c : ℂ) :
    eOp μ (Finsupp.single 0 c) = 0 := by
  simp [eOp]

@[simp] lemma eOp_single_succ (μ : ℂ) (k : ℕ) (c : ℂ) :
    eOp μ (Finsupp.single (k + 1) c) = ((k + 1 : ℂ) * (μ - (k : ℂ))) • Finsupp.single k c := by
  simp [eOp]

lemma hOp_comp_fOp (μ : ℂ) : hOp μ ∘ₗ fOp μ - fOp μ ∘ₗ hOp μ = (-2 : ℂ) • fOp μ := by
  apply Finsupp.lhom_ext'
  intro n
  ext
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Finsupp.lsingle_apply, hOp_single, fOp_single, map_smul, Nat.cast_add, Nat.cast_one]
  rw [← sub_smul]
  congr 1
  ring

lemma hOp_comp_eOp (μ : ℂ) : hOp μ ∘ₗ eOp μ - eOp μ ∘ₗ hOp μ = (2 : ℂ) • eOp μ := by
  apply Finsupp.lhom_ext'
  intro n
  ext
  cases n with
  | zero => simp
  | succ k =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Finsupp.lsingle_apply, hOp_single, eOp_single_succ, map_smul, Nat.cast_add, Nat.cast_one]
    rw [smul_smul, smul_smul, ← sub_smul, smul_smul]
    congr 1
    ring

lemma eOp_comp_fOp (μ : ℂ) : eOp μ ∘ₗ fOp μ - fOp μ ∘ₗ eOp μ = hOp μ := by
  apply Finsupp.lhom_ext'
  intro n
  ext
  cases n with
  | zero =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      fOp_single, eOp_single_succ, eOp_single_zero, hOp_single, map_zero, sub_zero,
      Nat.cast_zero, zero_add, sub_zero, one_mul, mul_zero]
  | succ k =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      fOp_single, eOp_single_succ, hOp_single, map_smul, Nat.cast_add, Nat.cast_one]
    rw [← sub_smul]
    congr 1
    ring

noncomputable def vermaLieHom (μ : ℂ) :
    letI : LieRing (Module.End ℂ (Verma μ)) := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ (Module.End ℂ (Verma μ)) := LieAlgebra.ofAssociativeAlgebra
    SL2 →ₗ⁅ℂ⁆ Module.End ℂ (Verma μ) :=
  letI : LieRing (Module.End ℂ (Verma μ)) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (Module.End ℂ (Verma μ)) := LieAlgebra.ofAssociativeAlgebra
  { toFun := fun x => x.e • eOp μ + x.h • hOp μ + x.f • fOp μ
    map_add' := fun x y => by simp [add_smul]; abel
    map_smul' := fun c x => by simp [smul_add, smul_smul]
    map_lie' := fun {x y} => by
      change (2 * (x.h * y.e - x.e * y.h)) • eOp μ + (x.e * y.f - x.f * y.e) • hOp μ +
          (-2 * (x.h * y.f - x.f * y.h)) • fOp μ =
        (x.e • eOp μ + x.h • hOp μ + x.f • fOp μ) * (y.e • eOp μ + y.h • hOp μ + y.f • fOp μ) -
        (y.e • eOp μ + y.h • hOp μ + y.f • fOp μ) * (x.e • eOp μ + x.h • hOp μ + x.f • fOp μ)
      have hhe : hOp μ * eOp μ - eOp μ * hOp μ = (2 : ℂ) • eOp μ := hOp_comp_eOp μ
      have hhf : hOp μ * fOp μ - fOp μ * hOp μ = (-2 : ℂ) • fOp μ := hOp_comp_fOp μ
      have hef : eOp μ * fOp μ - fOp μ * eOp μ = hOp μ := eOp_comp_fOp μ
      have h1 : hOp μ * eOp μ = eOp μ * hOp μ + (2 : ℂ) • eOp μ := sub_eq_iff_eq_add'.mp hhe
      have h2 : hOp μ * fOp μ = fOp μ * hOp μ + (-2 : ℂ) • fOp μ := sub_eq_iff_eq_add'.mp hhf
      have h3 : eOp μ * fOp μ = fOp μ * eOp μ + hOp μ := sub_eq_iff_eq_add'.mp hef
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2, h3,
        smul_add, smul_sub]
      module }

structure VermaMod (μ : ℂ) where
  val : Verma μ

noncomputable instance (μ : ℂ) : AddCommGroup (VermaMod μ) :=
  Equiv.addCommGroup { toFun := VermaMod.val, invFun := VermaMod.mk, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

noncomputable instance (μ : ℂ) : Module ℂ (VermaMod μ) :=
  { smul := fun c v => ⟨c • v.val⟩
    one_smul := fun v => by cases v; change VermaMod.mk ((1 : ℂ) • _) = _; simp
    mul_smul := fun a b v => by cases v; change VermaMod.mk ((a * b) • _) = VermaMod.mk (a • (b • _)); simp [mul_smul]
    smul_zero := fun a => by change VermaMod.mk (a • (0 : Verma μ)) = VermaMod.mk 0; simp
    smul_add := fun a v w => by cases v; cases w; change VermaMod.mk (a • (_ + _)) = VermaMod.mk (a • _ + a • _); simp [smul_add]
    add_smul := fun a b v => by cases v; change VermaMod.mk ((a + b) • _) = VermaMod.mk (a • _ + b • _); simp [add_smul]
    zero_smul := fun v => by cases v; change VermaMod.mk ((0 : ℂ) • _) = VermaMod.mk 0; simp }

@[simp] lemma VermaMod.val_zero (μ : ℂ) : (0 : VermaMod μ).val = 0 := rfl
@[simp] lemma VermaMod.val_add (μ : ℂ) (a b : VermaMod μ) : (a + b).val = a.val + b.val := rfl
@[simp] lemma VermaMod.val_smul (μ : ℂ) (c : ℂ) (a : VermaMod μ) : (c • a).val = c • a.val := rfl

noncomputable instance (μ : ℂ) : Bracket SL2 (VermaMod μ) :=
  ⟨fun x v => ⟨vermaLieHom μ x v.val⟩⟩

noncomputable instance (μ : ℂ) : LieRingModule SL2 (VermaMod μ) where
  add_lie x y v := by
    change VermaMod.mk (vermaLieHom μ (x + y) v.val) =
      VermaMod.mk (vermaLieHom μ x v.val + vermaLieHom μ y v.val)
    rw [map_add, LinearMap.add_apply]
  lie_add x v w := by
    change VermaMod.mk (vermaLieHom μ x (v.val + w.val)) =
      VermaMod.mk (vermaLieHom μ x v.val + vermaLieHom μ x w.val)
    rw [map_add]
  leibniz_lie x y v := by
    letI : LieRing (Module.End ℂ (Verma μ)) := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ (Module.End ℂ (Verma μ)) := LieAlgebra.ofAssociativeAlgebra
    have hlie := (vermaLieHom μ).map_lie (x := x) (y := y)
    change VermaMod.mk (vermaLieHom μ x (vermaLieHom μ y v.val)) =
      VermaMod.mk (vermaLieHom μ ⁅x, y⁆ v.val + vermaLieHom μ y (vermaLieHom μ x v.val))
    rw [hlie]
    change VermaMod.mk ((vermaLieHom μ x * vermaLieHom μ y) v.val) =
      VermaMod.mk ((vermaLieHom μ x * vermaLieHom μ y - vermaLieHom μ y * vermaLieHom μ x) v.val +
        (vermaLieHom μ y * vermaLieHom μ x) v.val)
    simp

noncomputable instance (μ : ℂ) : LieModule ℂ SL2 (VermaMod μ) where
  smul_lie c x v := by
    change VermaMod.mk (vermaLieHom μ (c • x) v.val) = VermaMod.mk (c • vermaLieHom μ x v.val)
    rw [map_smul, LinearMap.smul_apply]
  lie_smul c x v := by
    change VermaMod.mk (vermaLieHom μ x (c • v.val)) = VermaMod.mk (c • vermaLieHom μ x v.val)
    rw [map_smul]

noncomputable def vermaVec (μ : ℂ) (n : ℕ) : VermaMod μ := ⟨Finsupp.single n 1⟩

lemma verma_lie_H₀ (μ : ℂ) (n : ℕ) : ⁅H₀, vermaVec μ n⁆ = (μ - 2 * (n : ℂ)) • vermaVec μ n := by
  change VermaMod.mk (vermaLieHom μ H₀ (Finsupp.single n 1)) =
    VermaMod.mk ((μ - 2 * (n : ℂ)) • Finsupp.single n 1)
  simp [vermaLieHom, H₀]

lemma verma_lie_F₀ (μ : ℂ) (n : ℕ) : ⁅F₀, vermaVec μ n⁆ = vermaVec μ (n + 1) := by
  change VermaMod.mk (vermaLieHom μ F₀ (Finsupp.single n 1)) = VermaMod.mk (Finsupp.single (n + 1) 1)
  simp [vermaLieHom, F₀]

lemma verma_lie_E₀_zero (μ : ℂ) : ⁅E₀, vermaVec μ 0⁆ = 0 := by
  change VermaMod.mk (vermaLieHom μ E₀ (Finsupp.single 0 1)) = VermaMod.mk 0
  simp [vermaLieHom, E₀]

lemma verma_lie_E₀_succ (μ : ℂ) (k : ℕ) :
    ⁅E₀, vermaVec μ (k + 1)⁆ = ((k + 1 : ℂ) * (μ - (k : ℂ))) • vermaVec μ k := by
  change VermaMod.mk (vermaLieHom μ E₀ (Finsupp.single (k + 1) 1)) =
    VermaMod.mk (((k + 1 : ℂ) * (μ - (k : ℂ))) • Finsupp.single k 1)
  simp [vermaLieHom, E₀]

lemma verma_H₀_eigenspace (μ : ℂ) (v : VermaMod μ) (hv : ⁅H₀, v⁆ = μ • v) :
    v = (v.val 0) • vermaVec μ 0 := by
  cases v with | mk f =>
  change VermaMod.mk f = VermaMod.mk (f 0 • Finsupp.single 0 1)
  congr 1
  ext n
  have h1 : hOp μ f = μ • f := by
    have := congr_arg VermaMod.val hv
    change vermaLieHom μ H₀ f = μ • f at this
    simpa [vermaLieHom, H₀] using this
  have hcoeff : ∀ g : Verma μ, (hOp μ g) n = (μ - 2 * (n : ℂ)) * g n := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb, mul_add]
    | single k c =>
      simp only [hOp_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs with hkn
      · subst hkn; rfl
      · simp
  have h2 := congr_arg (fun g : Verma μ => g n) h1
  rw [hcoeff f, Finsupp.smul_apply, smul_eq_mul] at h2
  cases n with
  | zero => simp [vermaVec]
  | succ k =>
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    simp only [Nat.zero_ne_add_one, ↓reduceIte, smul_zero]
    have hdiff : (μ - 2 * ((k + 1 : ℕ) : ℂ) - μ) * f (k + 1) = 0 := by
      linear_combination h2
    have hne : μ - 2 * ((k + 1 : ℕ) : ℂ) - μ ≠ 0 := by
      have : μ - 2 * ((k + 1 : ℕ) : ℂ) - μ = -(2 * ((k + 1 : ℕ) : ℂ)) := by ring
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
    exact (mul_eq_zero.mp hdiff).resolve_left hne

lemma ueaAction_ι (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule SL2 V]
    [LieModule ℂ SL2 V] (x : SL2) (v : V) :
    ueaAction SL2 V (UniversalEnvelopingAlgebra.ι ℂ x) v = ⁅x, v⁆ := by
  unfold ueaAction
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

lemma verma_center_scalar (μ : ℂ) (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ SL2)) :
    ∀ w : VermaMod μ, ueaAction SL2 (VermaMod μ) z.1 w =
      ((ueaAction SL2 (VermaMod μ) z.1 (vermaVec μ 0)).val 0) • w := by
  set c : ℂ := (ueaAction SL2 (VermaMod μ) z.1 (vermaVec μ 0)).val 0
  have hzH : ⁅H₀, ueaAction SL2 (VermaMod μ) z.1 (vermaVec μ 0)⁆ =
      μ • ueaAction SL2 (VermaMod μ) z.1 (vermaVec μ 0) := by
    rw [← ueaAction_ι (VermaMod μ) H₀]
    have hcomm : UniversalEnvelopingAlgebra.ι ℂ H₀ * z.1 = z.1 * UniversalEnvelopingAlgebra.ι ℂ H₀ :=
      Subalgebra.mem_center_iff.mp z.2 (UniversalEnvelopingAlgebra.ι ℂ H₀)
    change (ueaAction SL2 (VermaMod μ) (UniversalEnvelopingAlgebra.ι ℂ H₀) *
      ueaAction SL2 (VermaMod μ) z.1) (vermaVec μ 0) = _
    rw [← map_mul, hcomm, map_mul, Module.End.mul_apply, ueaAction_ι, verma_lie_H₀]
    simp [map_smul]
  have hv0 : ueaAction SL2 (VermaMod μ) z.1 (vermaVec μ 0) = c • vermaVec μ 0 :=
    verma_H₀_eigenspace μ _ hzH
  have hvn : ∀ n : ℕ, ueaAction SL2 (VermaMod μ) z.1 (vermaVec μ n) = c • vermaVec μ n := by
    intro n
    induction n with
    | zero => exact hv0
    | succ k ih =>
      rw [← verma_lie_F₀, ← ueaAction_ι (VermaMod μ) F₀]
      have hcomm : z.1 * UniversalEnvelopingAlgebra.ι ℂ F₀ = UniversalEnvelopingAlgebra.ι ℂ F₀ * z.1 :=
        (Subalgebra.mem_center_iff.mp z.2 (UniversalEnvelopingAlgebra.ι ℂ F₀)).symm
      change (ueaAction SL2 (VermaMod μ) z.1 *
        ueaAction SL2 (VermaMod μ) (UniversalEnvelopingAlgebra.ι ℂ F₀)) (vermaVec μ k) = _
      rw [← map_mul, hcomm, map_mul, Module.End.mul_apply, ih, map_smul, ueaAction_ι, verma_lie_F₀]
  intro w
  cases w with | mk f =>
  induction f using Finsupp.induction_linear with
  | zero =>
    change ueaAction SL2 (VermaMod μ) z.1 0 = c • (0 : VermaMod μ)
    simp
  | add a b ha hb =>
    change ueaAction SL2 (VermaMod μ) z.1 (VermaMod.mk a + VermaMod.mk b) =
      c • (VermaMod.mk a + VermaMod.mk b)
    rw [map_add, ha, hb, smul_add]
  | single k a =>
    have hsmul : VermaMod.mk (Finsupp.single k a) = a • vermaVec μ k := by
      change VermaMod.mk (Finsupp.single k a) = VermaMod.mk (a • Finsupp.single k 1)
      simp
    rw [hsmul, map_smul, hvn k, smul_comm]

noncomputable def vermaChar (μ : ℂ) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ SL2) →ₐ[ℂ] ℂ where
  toFun z := (ueaAction SL2 (VermaMod μ) z.1 (vermaVec μ 0)).val 0
  map_one' := by simp [vermaVec]
  map_mul' z₁ z₂ := by
    have h1 := verma_center_scalar μ z₁ (ueaAction SL2 (VermaMod μ) z₂.1 (vermaVec μ 0))
    have h2 := verma_center_scalar μ z₂ (vermaVec μ 0)
    change (ueaAction SL2 (VermaMod μ) (z₁.1 * z₂.1) (vermaVec μ 0)).val 0 = _
    rw [map_mul, Module.End.mul_apply, h1, h2]
    change (((ueaAction SL2 (VermaMod μ) z₁.1 (vermaVec μ 0)).val 0 •
      ((ueaAction SL2 (VermaMod μ) z₂.1 (vermaVec μ 0)).val 0 • vermaVec μ 0)).val 0) = _
    simp [vermaVec, smul_eq_mul]
  map_zero' := by simp
  map_add' z₁ z₂ := by
    change (ueaAction SL2 (VermaMod μ) (z₁.1 + z₂.1) (vermaVec μ 0)).val 0 = _
    rw [map_add, LinearMap.add_apply]
    rfl
  commutes' c := by
    change (ueaAction SL2 (VermaMod μ) (algebraMap ℂ _ c) (vermaVec μ 0)).val 0 = c
    rw [AlgHom.commutes]
    change (c • vermaVec μ 0).val 0 = c
    simp [vermaVec]

lemma verma_lieSpan_eq_top (μ : ℂ) :
    LieSubmodule.lieSpan ℂ SL2 ({vermaVec μ 0} : Set (VermaMod μ)) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hvn : ∀ n : ℕ, vermaVec μ n ∈ LieSubmodule.lieSpan ℂ SL2 ({vermaVec μ 0} : Set (VermaMod μ)) := by
    intro n
    induction n with
    | zero => exact LieSubmodule.subset_lieSpan (by simp)
    | succ k ih =>
      rw [← verma_lie_F₀]
      exact LieSubmodule.lie_mem _ ih
  cases w with | mk f =>
  induction f using Finsupp.induction_linear with
  | zero => exact (LieSubmodule.lieSpan ℂ SL2 _).zero_mem
  | add a b ha hb => exact (LieSubmodule.lieSpan ℂ SL2 _).add_mem (ha trivial) (hb trivial)
  | single k a =>
    have hsmul : VermaMod.mk (Finsupp.single k a) = a • vermaVec μ k := by
      change VermaMod.mk (Finsupp.single k a) = VermaMod.mk (a • Finsupp.single k 1)
      simp
    rw [hsmul]
    exact (LieSubmodule.lieSpan ℂ SL2 _).smul_mem a (hvn k)

lemma isCentralCharacter_chi1 :
    IsCentralCharacter SL2 cartanH sl2Base (lamSL2 + rho cartanH sl2Base) (vermaChar (-1)) := by
  refine ⟨VermaMod (-1), inferInstance, inferInstance, inferInstance, inferInstance,
    vermaVec (-1) 0, ?_, verma_lieSpan_eq_top (-1), ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congr_arg (fun v : VermaMod (-1) => v.val 0) h
      simp [vermaVec] at this
    · intro h
      rw [cartanH_eq_smul h]
      have h1 : ((h.1.h • H₀_mem : cartanH) : SL2) = h.1.h • H₀ := rfl
      rw [h1, smul_lie, verma_lie_H₀, map_smul, lam_add_rho_apply_H₀]
      simp [smul_smul]
    · intro β hβ e he
      rw [sl2Base_isPos_iff] at hβ
      subst hβ
      rw [rootSpace_alphaRoot_eq e he, smul_lie, verma_lie_E₀_zero, smul_zero]
  · intro z w
    exact verma_center_scalar (-1) z w

def verma1Sub : LieSubmodule ℂ SL2 (VermaMod 1) where
  carrier := { v : VermaMod 1 | v.val 0 = 0 ∧ v.val 1 = 0 }
  add_mem' hx hy := ⟨by rw [VermaMod.val_add]; simp [hx.1, hy.1], by rw [VermaMod.val_add]; simp [hx.2, hy.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c v hv := ⟨by change c * _ = 0; simp [hv.1], by change c * _ = 0; simp [hv.2]⟩
  lie_mem {x v} hv := by
    have hcoeff : ∀ (f : Verma 1), f 0 = 0 → f 1 = 0 →
        (vermaLieHom 1 x f) 0 = 0 ∧ (vermaLieHom 1 x f) 1 = 0 := by
      intro f hf0 hf1
      have hdecomp : f = f.sum (fun n c => Finsupp.single n c) := (Finsupp.sum_single f).symm
      have hsum : ∀ (S : Finset ℕ), (∀ n ∈ S, 2 ≤ n) →
          (vermaLieHom 1 x (S.sum fun n => Finsupp.single n (f n))) 0 = 0 ∧
          (vermaLieHom 1 x (S.sum fun n => Finsupp.single n (f n))) 1 = 0 := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          rw [Finset.sum_insert has, map_add, Finsupp.add_apply, Finsupp.add_apply]
          have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self a s)
          have ih' := ih (fun n hn => hS n (Finset.mem_insert_of_mem hn))
          rw [ih'.1, ih'.2, add_zero, add_zero]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha2
          cases k with
          | zero =>
            simp [vermaLieHom, hOp_single, fOp_single, eOp_single_succ]
          | succ m =>
            have h2m : 2 + (m + 1) = (m + 2) + 1 := by omega
            rw [h2m]
            simp [vermaLieHom, hOp_single, fOp_single, eOp_single_succ]
      rw [hdecomp, Finsupp.sum]
      apply hsum
      intro n hn
      have hfn : f n ≠ 0 := Finsupp.mem_support_iff.mp hn
      by_contra hlt
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · exact hfn hf0
      · exact hfn hf1
    exact hcoeff v.val hv.1 hv.2

lemma ueaAction_submodule_coe (N : LieSubmodule ℂ SL2 (VermaMod 1))
    (u : UniversalEnvelopingAlgebra ℂ SL2) (v : N) :
    ((ueaAction SL2 N u v : N) : VermaMod 1) = ueaAction SL2 (VermaMod 1) u (v : VermaMod 1) := by
  let incl : N →ₗ[ℂ] VermaMod 1 := N.toSubmodule.subtype
  have hcompat : ∀ x : SL2, ∀ w : N,
      incl (ueaAction SL2 N (UniversalEnvelopingAlgebra.ι ℂ x) w) =
      ueaAction SL2 (VermaMod 1) (UniversalEnvelopingAlgebra.ι ℂ x) (incl w) := by
    intro x w
    rw [ueaAction_ι, ueaAction_ι]
    rfl
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ SL2) :=
    { carrier := { u | ∀ w : N, incl (ueaAction SL2 N u w) = ueaAction SL2 (VermaMod 1) u (incl w) }
      mul_mem' := fun {a b} ha hb w => by
        rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, Module.End.mul_apply]
      one_mem' := fun w => by simp
      add_mem' := fun {a b} ha hb w => by
        rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, LinearMap.add_apply]
      zero_mem' := fun w => by simp
      algebraMap_mem' := fun c w => by
        rw [AlgHom.commutes, AlgHom.commutes]
        simp }
  have hS : S = ⊤ := by
    rw [eq_top_iff]
    intro u _
    letI : LieRing S := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ S := LieAlgebra.ofAssociativeAlgebra
    let fLie : SL2 →ₗ⁅ℂ⁆ S :=
      { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ x, hcompat x⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x)
        map_lie' := fun {x y} => by
          letI : LieRing (UniversalEnvelopingAlgebra ℂ SL2) := LieRing.ofAssociativeRing
          letI : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ SL2) := LieAlgebra.ofAssociativeAlgebra
          exact Subtype.ext ((UniversalEnvelopingAlgebra.ι ℂ).map_lie (x := x) (y := y)) }
    have hid : S.val.comp (UniversalEnvelopingAlgebra.lift ℂ fLie) =
        AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ SL2) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      letI : LieRing (UniversalEnvelopingAlgebra ℂ SL2) := LieRing.ofAssociativeRing
      letI : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ SL2) := LieAlgebra.ofAssociativeAlgebra
      apply LieHom.ext
      intro x
      simp [UniversalEnvelopingAlgebra.lift_ι_apply, fLie]
    have hu : ((UniversalEnvelopingAlgebra.lift ℂ fLie u : S) : UniversalEnvelopingAlgebra ℂ SL2) = u :=
      congr_arg (fun f : UniversalEnvelopingAlgebra ℂ SL2 →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ SL2 => f u) hid
    rw [← hu]
    exact (UniversalEnvelopingAlgebra.lift ℂ fLie u).2
  exact (hS ▸ trivial : u ∈ S) v

lemma isCentralCharacter_chi2 :
    IsCentralCharacter SL2 cartanH sl2Base (lamSL2 - rho cartanH sl2Base) (vermaChar 1) := by
  let v2 : verma1Sub := ⟨vermaVec 1 2, by simp [vermaVec], by simp [vermaVec]⟩
  refine ⟨verma1Sub, inferInstance, inferInstance, inferInstance, inferInstance, v2, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congr_arg (fun v : verma1Sub => (v : VermaMod 1).val 2) h
      simp [v2, vermaVec] at this
    · intro h
      apply Subtype.ext
      change ⁅(h : SL2), vermaVec 1 2⁆ = (lamSL2 - rho cartanH sl2Base) h • vermaVec 1 2
      rw [cartanH_eq_smul h]
      have h1 : ((h.1.h • H₀_mem : cartanH) : SL2) = h.1.h • H₀ := rfl
      rw [h1, smul_lie, verma_lie_H₀, map_smul, lam_sub_rho_apply_H₀]
      simp [smul_smul]
      ring_nf
      rw [neg_smul]
    · intro β hβ e he
      rw [sl2Base_isPos_iff] at hβ
      subst hβ
      apply Subtype.ext
      change ⁅e, vermaVec 1 2⁆ = 0
      rw [rootSpace_alphaRoot_eq e he, smul_lie, verma_lie_E₀_succ]
      simp
  · rw [eq_top_iff]
    intro w _
    have hvn : ∀ k : ℕ, (⟨vermaVec 1 (k + 2), by simp [vermaVec], by simp [vermaVec]⟩ : verma1Sub) ∈
        LieSubmodule.lieSpan ℂ SL2 ({v2} : Set verma1Sub) := by
      intro k
      induction k with
      | zero => exact LieSubmodule.subset_lieSpan (by simp [v2])
      | succ m ih =>
        have hstep : ⁅F₀, (⟨vermaVec 1 (m + 2), by simp [vermaVec], by simp [vermaVec]⟩ : verma1Sub)⁆ =
            ⟨vermaVec 1 (m + 3), by simp [vermaVec], by simp [vermaVec]⟩ := by
          apply Subtype.ext
          exact verma_lie_F₀ 1 (m + 2)
        rw [← hstep]
        exact LieSubmodule.lie_mem _ ih
    cases w with | mk v hv =>
    cases v with | mk f =>
    have hdecomp : f = f.sum (fun n c => Finsupp.single n c) := (Finsupp.sum_single f).symm
    have hmem : ∀ (S : Finset ℕ), (∀ n ∈ S, 2 ≤ n) →
        ∀ hS : (VermaMod.mk (S.sum fun n => Finsupp.single n (f n))) ∈ verma1Sub,
        (⟨VermaMod.mk (S.sum fun n => Finsupp.single n (f n)), hS⟩ : verma1Sub) ∈
          LieSubmodule.lieSpan ℂ SL2 ({v2} : Set verma1Sub) := by
      intro S hS hmemS
      induction S using Finset.induction_on with
      | empty =>
        have h0 : (⟨VermaMod.mk ((∅ : Finset ℕ).sum fun n => Finsupp.single n (f n)), hmemS⟩ : verma1Sub) = 0 := by
          apply Subtype.ext
          simp
          rfl
        rw [h0]
        exact (LieSubmodule.lieSpan ℂ SL2 _).zero_mem
      | insert a s has ih =>
        have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self a s)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha2
        have hs_mem : (VermaMod.mk (s.sum fun n => Finsupp.single n (f n))) ∈ verma1Sub := by
          constructor <;> {
            change (s.sum fun n => Finsupp.single n (f n)) _ = 0
            rw [Finsupp.finset_sum_apply]
            apply Finset.sum_eq_zero
            intro n hn
            have hn2 := hS n (Finset.mem_insert_of_mem hn)
            rw [Finsupp.single_apply]
            split_ifs with h
            · omega
            · rfl }
        have hsplit : (⟨VermaMod.mk ((insert (2 + k) s).sum fun n => Finsupp.single n (f n)), hmemS⟩ : verma1Sub) =
            (f (2 + k)) • (⟨vermaVec 1 (k + 2), by simp [vermaVec], by simp [vermaVec]⟩ : verma1Sub) +
            ⟨VermaMod.mk (s.sum fun n => Finsupp.single n (f n)), hs_mem⟩ := by
          apply Subtype.ext
          change VermaMod.mk ((insert (2 + k) s).sum fun n => Finsupp.single n (f n)) =
            VermaMod.mk (f (2 + k) • Finsupp.single (k + 2) 1 + s.sum fun n => Finsupp.single n (f n))
          rw [Finset.sum_insert has, add_comm 2 k]
          simp
        rw [hsplit]
        exact (LieSubmodule.lieSpan ℂ SL2 _).add_mem
          ((LieSubmodule.lieSpan ℂ SL2 _).smul_mem _ (hvn k))
          (ih (fun n hn => hS n (Finset.mem_insert_of_mem hn)) hs_mem)
    have hsup : ∀ n ∈ f.support, 2 ≤ n := by
      intro n hn
      have hfn : f n ≠ 0 := Finsupp.mem_support_iff.mp hn
      by_contra hlt
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · exact hfn hv.1
      · exact hfn hv.2
    have hmem' := hmem f.support hsup (by rw [← Finsupp.sum, ← hdecomp]; exact hv)
    convert hmem' using 1
    apply Subtype.ext
    change VermaMod.mk f = VermaMod.mk (f.sum (fun n c => Finsupp.single n c))
    rw [← hdecomp]
  · intro z w
    apply Subtype.ext
    rw [ueaAction_submodule_coe]
    exact verma_center_scalar 1 z (w : VermaMod 1)

lemma ueaAction_quotient_mk (N : LieSubmodule ℂ SL2 (VermaMod 1))
    (u : UniversalEnvelopingAlgebra ℂ SL2) (v : VermaMod 1) :
    ueaAction SL2 ((VermaMod 1) ⧸ N) u (LieSubmodule.Quotient.mk v) =
      LieSubmodule.Quotient.mk (ueaAction SL2 (VermaMod 1) u v) := by
  let q : VermaMod 1 →ₗ[ℂ] (VermaMod 1) ⧸ N := N.toSubmodule.mkQ
  have hcompat : ∀ x : SL2, ∀ w : VermaMod 1,
      ueaAction SL2 ((VermaMod 1) ⧸ N) (UniversalEnvelopingAlgebra.ι ℂ x) (q w) =
      q (ueaAction SL2 (VermaMod 1) (UniversalEnvelopingAlgebra.ι ℂ x) w) := by
    intro x w
    rw [ueaAction_ι, ueaAction_ι]
    rfl
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ SL2) :=
    { carrier := { u | ∀ w : VermaMod 1,
        ueaAction SL2 ((VermaMod 1) ⧸ N) u (q w) = q (ueaAction SL2 (VermaMod 1) u w) }
      mul_mem' := fun {a b} ha hb w => by
        rw [map_mul, Module.End.mul_apply, hb, ha, map_mul, Module.End.mul_apply]
      one_mem' := fun w => by simp
      add_mem' := fun {a b} ha hb w => by
        rw [map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply, map_add]
      zero_mem' := fun w => by simp
      algebraMap_mem' := fun c w => by
        rw [AlgHom.commutes, AlgHom.commutes]
        simp }
  have hS : S = ⊤ := by
    rw [eq_top_iff]
    intro u _
    letI : LieRing S := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ S := LieAlgebra.ofAssociativeAlgebra
    let fLie : SL2 →ₗ⁅ℂ⁆ S :=
      { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ x, hcompat x⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x)
        map_lie' := fun {x y} => by
          letI : LieRing (UniversalEnvelopingAlgebra ℂ SL2) := LieRing.ofAssociativeRing
          letI : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ SL2) := LieAlgebra.ofAssociativeAlgebra
          exact Subtype.ext ((UniversalEnvelopingAlgebra.ι ℂ).map_lie (x := x) (y := y)) }
    have hid : S.val.comp (UniversalEnvelopingAlgebra.lift ℂ fLie) =
        AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ SL2) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      letI : LieRing (UniversalEnvelopingAlgebra ℂ SL2) := LieRing.ofAssociativeRing
      letI : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ SL2) := LieAlgebra.ofAssociativeAlgebra
      apply LieHom.ext
      intro x
      simp [UniversalEnvelopingAlgebra.lift_ι_apply, fLie]
    have hu : ((UniversalEnvelopingAlgebra.lift ℂ fLie u : S) : UniversalEnvelopingAlgebra ℂ SL2) = u :=
      congr_arg (fun f : UniversalEnvelopingAlgebra ℂ SL2 →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ SL2 => f u) hid
    rw [← hu]
    exact (UniversalEnvelopingAlgebra.lift ℂ fLie u).2
  exact (hS ▸ trivial : u ∈ S) v

/-! ## Section 4: Simplicity of centralQuotient SL2 (vermaChar (-1)) -/

abbrev U := UniversalEnvelopingAlgebra ℂ SL2
noncomputable def uE : U := UniversalEnvelopingAlgebra.ι ℂ E₀
noncomputable def uH : U := UniversalEnvelopingAlgebra.ι ℂ H₀
noncomputable def uF : U := UniversalEnvelopingAlgebra.ι ℂ F₀
noncomputable def casimir : U := uH * uH + (2 : ℂ) • uH + (4 : ℂ) • (uF * uE)

lemma uE_mul_uF : uE * uF = uF * uE + uH := by
  letI : LieRing U := LieRing.ofAssociativeRing
  have h := (UniversalEnvelopingAlgebra.ι ℂ (L := SL2)).map_lie (x := E₀) (y := F₀)
  rw [lie_E₀_F₀] at h
  change uH = uE * uF - uF * uE at h
  exact sub_eq_iff_eq_add'.mp h.symm

lemma uH_mul_uE : uH * uE = uE * uH + (2 : ℂ) • uE := by
  letI : LieRing U := LieRing.ofAssociativeRing
  have h := (UniversalEnvelopingAlgebra.ι ℂ (L := SL2)).map_lie (x := H₀) (y := E₀)
  rw [lie_H₀_E₀, map_smul] at h
  change (2 : ℂ) • uE = uH * uE - uE * uH at h
  exact sub_eq_iff_eq_add'.mp h.symm

lemma uH_mul_uF : uH * uF = uF * uH - (2 : ℂ) • uF := by
  letI : LieRing U := LieRing.ofAssociativeRing
  have h := (UniversalEnvelopingAlgebra.ι ℂ (L := SL2)).map_lie (x := H₀) (y := F₀)
  rw [lie_H₀_F₀, map_smul] at h
  change (-2 : ℂ) • uF = uH * uF - uF * uH at h
  have h1 : uH * uF = uF * uH + (-2 : ℂ) • uF := sub_eq_iff_eq_add'.mp h.symm
  rw [h1, neg_smul, sub_eq_add_neg]

lemma uE_mul_uH : uE * uH = uH * uE - (2 : ℂ) • uE := by
  rw [uH_mul_uE]; abel

lemma uF_mul_uH : uF * uH = uH * uF + (2 : ℂ) • uF := by
  rw [uH_mul_uF]; abel

lemma uea_adjoin_eq_top : Algebra.adjoin ℂ ({uE, uH, uF} : Set U) = ⊤ := by
  let S := Algebra.adjoin ℂ ({uE, uH, uF} : Set U)
  have hmem : ∀ x : SL2, UniversalEnvelopingAlgebra.ι ℂ x ∈ S := by
    intro x
    rw [sl2_decomp x, map_add, map_add, map_smul, map_smul, map_smul]
    exact S.add_mem (S.add_mem (S.smul_mem (Algebra.subset_adjoin (Or.inl rfl)) _)
      (S.smul_mem (Algebra.subset_adjoin (Or.inr (Or.inl rfl))) _))
      (S.smul_mem (Algebra.subset_adjoin (Or.inr (Or.inr rfl))) _)
  letI : LieRing S := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ S := LieAlgebra.ofAssociativeAlgebra
  let fLie : SL2 →ₗ⁅ℂ⁆ S :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ x, hmem x⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun c x => Subtype.ext (map_smul _ c x)
      map_lie' := fun {x y} => by
        letI : LieRing U := LieRing.ofAssociativeRing
        letI : LieAlgebra ℂ U := LieAlgebra.ofAssociativeAlgebra
        exact Subtype.ext ((UniversalEnvelopingAlgebra.ι ℂ).map_lie (x := x) (y := y)) }
  have hid : S.val.comp (UniversalEnvelopingAlgebra.lift ℂ fLie) = AlgHom.id ℂ U := by
    apply UniversalEnvelopingAlgebra.hom_ext
    letI : LieRing U := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ U := LieAlgebra.ofAssociativeAlgebra
    apply LieHom.ext
    intro x
    simp [UniversalEnvelopingAlgebra.lift_ι_apply, fLie]
  rw [eq_top_iff]
  intro u _
  have hu : ((UniversalEnvelopingAlgebra.lift ℂ fLie u : S) : U) = u :=
    congr_arg (fun f : U →ₐ[ℂ] U => f u) hid
  rw [← hu]
  exact (UniversalEnvelopingAlgebra.lift ℂ fLie u).2

lemma casimir_comm_uH : casimir * uH = uH * casimir := by
  unfold casimir
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  have h1 : uF * uE * uH = uH * (uF * uE) := by
    calc uF * uE * uH = uF * (uE * uH) := by rw [mul_assoc]
      _ = uF * (uH * uE - (2 : ℂ) • uE) := by rw [uE_mul_uH]
      _ = (uF * uH) * uE - (2 : ℂ) • (uF * uE) := by rw [mul_sub, mul_smul_comm, mul_assoc]
      _ = (uH * uF + (2 : ℂ) • uF) * uE - (2 : ℂ) • (uF * uE) := by rw [uF_mul_uH]
      _ = uH * (uF * uE) := by rw [add_mul, smul_mul_assoc, mul_assoc]; abel
  rw [h1, mul_assoc]

lemma casimir_comm_uE : casimir * uE = uE * casimir := by
  unfold casimir
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  have h1 : uH * uH * uE = uE * (uH * uH) + (4 : ℂ) • (uE * uH) + (4 : ℂ) • uE := by
    calc uH * uH * uE = uH * (uH * uE) := by rw [mul_assoc]
      _ = uH * (uE * uH + (2 : ℂ) • uE) := by rw [uH_mul_uE]
      _ = (uH * uE) * uH + (2 : ℂ) • (uH * uE) := by rw [mul_add, mul_smul_comm, mul_assoc]
      _ = (uE * uH + (2 : ℂ) • uE) * uH + (2 : ℂ) • (uE * uH + (2 : ℂ) • uE) := by rw [uH_mul_uE]
      _ = uE * (uH * uH) + (4 : ℂ) • (uE * uH) + (4 : ℂ) • uE := by
        simp only [add_mul, mul_add, smul_mul_assoc, smul_add, smul_smul, mul_assoc]
        module
  have h2 : (4 : ℂ) • (uF * uE * uE) = (4 : ℂ) • (uE * (uF * uE)) - (4 : ℂ) • (uH * uE) := by
    have hfe : uF * uE = uE * uF - uH := eq_sub_of_add_eq uE_mul_uF.symm
    calc (4 : ℂ) • (uF * uE * uE) = (4 : ℂ) • ((uE * uF - uH) * uE) := by rw [hfe]
      _ = (4 : ℂ) • (uE * (uF * uE)) - (4 : ℂ) • (uH * uE) := by
        rw [sub_mul, mul_assoc, smul_sub]
  rw [h1, h2, uH_mul_uE]
  simp only [smul_add, smul_smul]
  module

lemma casimir_comm_uF : casimir * uF = uF * casimir := by
  unfold casimir
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  have h1 : uH * uH * uF = uF * (uH * uH) - (4 : ℂ) • (uF * uH) + (4 : ℂ) • uF := by
    calc uH * uH * uF = uH * (uH * uF) := by rw [mul_assoc]
      _ = uH * (uF * uH - (2 : ℂ) • uF) := by rw [uH_mul_uF]
      _ = (uH * uF) * uH - (2 : ℂ) • (uH * uF) := by rw [mul_sub, mul_smul_comm, mul_assoc]
      _ = (uF * uH - (2 : ℂ) • uF) * uH - (2 : ℂ) • (uF * uH - (2 : ℂ) • uF) := by rw [uH_mul_uF]
      _ = uF * (uH * uH) - (4 : ℂ) • (uF * uH) + (4 : ℂ) • uF := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, smul_sub, smul_smul, mul_assoc]
        module
  have h2 : (4 : ℂ) • (uF * uE * uF) = (4 : ℂ) • (uF * (uF * uE)) + (4 : ℂ) • (uF * uH) := by
    calc (4 : ℂ) • (uF * uE * uF) = (4 : ℂ) • (uF * (uE * uF)) := by rw [mul_assoc]
      _ = (4 : ℂ) • (uF * (uF * uE + uH)) := by rw [uE_mul_uF]
      _ = (4 : ℂ) • (uF * (uF * uE)) + (4 : ℂ) • (uF * uH) := by rw [mul_add, smul_add]
  rw [h1, h2, uH_mul_uF]
  simp only [smul_sub, smul_smul]
  module

lemma casimir_mem_center : casimir ∈ Subalgebra.center ℂ U := by
  rw [Subalgebra.mem_center_iff]
  intro y
  have hy : y ∈ Algebra.adjoin ℂ ({uE, uH, uF} : Set U) := uea_adjoin_eq_top ▸ trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · exact casimir_comm_uE.symm
    · exact casimir_comm_uH.symm
    · exact casimir_comm_uF.symm
  | algebraMap c => exact Algebra.commutes c casimir
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

lemma vermaChar_neg_one_casimir : vermaChar (-1) ⟨casimir, casimir_mem_center⟩ = -1 := by
  change (ueaAction SL2 (VermaMod (-1)) casimir (vermaVec (-1) 0)).val 0 = -1
  unfold casimir
  simp only [map_add, map_mul, map_smul, LinearMap.add_apply, Module.End.mul_apply,
    LinearMap.smul_apply, uE, uH, uF, ueaAction_ι, verma_lie_E₀_zero, map_zero,
    verma_lie_H₀, Nat.cast_zero, mul_zero, sub_zero, map_smul, smul_smul, smul_zero, add_zero]
  rw [VermaMod.val_add, Finsupp.add_apply, VermaMod.val_smul, VermaMod.val_smul]
  simp [vermaVec]
  norm_num

noncomputable def Jchi (χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ) : TwoSidedIdeal U :=
  TwoSidedIdeal.span
    { x : U | ∃ z : Subalgebra.center ℂ U, x = z.1 - algebraMap ℂ U (χ z) }

lemma casimir_add_one_mem_Jchi1 : casimir + 1 ∈ Jchi (vermaChar (-1)) := by
  have h1 : casimir + 1 = casimir - algebraMap ℂ U (vermaChar (-1) ⟨casimir, casimir_mem_center⟩) := by
    rw [vermaChar_neg_one_casimir, map_neg, map_one, sub_neg_eq_add]
  rw [h1]
  exact TwoSidedIdeal.subset_span ⟨⟨casimir, casimir_mem_center⟩, rfl⟩

section Simplicity

noncomputable def pEval (p : Polynomial ℂ) : U := Polynomial.aeval uH p

lemma uE_mul_pEval (p : Polynomial ℂ) :
    uE * pEval p = pEval (p.comp (Polynomial.X - Polynomial.C 2)) * uE := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [pEval, map_add, Polynomial.add_comp, mul_add, add_mul] at *
    rw [hp, hq]
  | monomial n a =>
    simp only [pEval, Polynomial.monomial_comp, Polynomial.aeval_monomial, Polynomial.aeval_mul,
      Polynomial.aeval_C, map_pow, Polynomial.aeval_sub, Polynomial.aeval_X]
    rw [← mul_assoc, ← Algebra.commutes a uE, mul_assoc, mul_assoc]
    congr 1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ← mul_assoc, uE_mul_uH, sub_mul, mul_assoc, ih,
        smul_mul_assoc, ih, Algebra.smul_def]
      simp only [sub_mul, mul_assoc]

lemma uF_mul_pEval (p : Polynomial ℂ) :
    uF * pEval p = pEval (p.comp (Polynomial.X + Polynomial.C 2)) * uF := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [pEval, map_add, Polynomial.add_comp, mul_add, add_mul] at *
    rw [hp, hq]
  | monomial n a =>
    simp only [pEval, Polynomial.monomial_comp, Polynomial.aeval_monomial, Polynomial.aeval_mul,
      Polynomial.aeval_C, map_pow, Polynomial.aeval_add, Polynomial.aeval_X]
    rw [← mul_assoc, ← Algebra.commutes a uF, mul_assoc, mul_assoc]
    congr 1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ← mul_assoc, uF_mul_uH, add_mul, mul_assoc, ih,
        smul_mul_assoc, ih, Algebra.smul_def]
      simp only [add_mul, mul_assoc]

lemma pEval_mul_uE (p : Polynomial ℂ) :
    pEval p * uE = uE * pEval (p.comp (Polynomial.X + Polynomial.C 2)) := by
  rw [uE_mul_pEval]
  congr 2
  rw [Polynomial.comp_assoc]
  simp [Polynomial.add_comp, Polynomial.sub_comp]

lemma pEval_mul_uF (p : Polynomial ℂ) :
    pEval p * uF = uF * pEval (p.comp (Polynomial.X - Polynomial.C 2)) := by
  rw [uF_mul_pEval]
  congr 2
  rw [Polynomial.comp_assoc]
  simp [Polynomial.add_comp, Polynomial.sub_comp]

lemma uF_mul_uE_sub_pEval_mem (I : TwoSidedIdeal U) (hC : casimir + 1 ∈ I) :
    uF * uE - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2) ∈ I := by
  have h1 : (1 / 4 : ℂ) • (casimir + 1) ∈ I := by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ _ hC
  have heq : (1 / 4 : ℂ) • (casimir + 1) =
      uF * uE - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2) := by
    unfold casimir pEval
    simp only [map_mul, map_pow, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
      smul_add, smul_smul, sq, Algebra.smul_def, map_div₀, map_neg, map_ofNat]
    have hmul : algebraMap ℂ U (1 / 4) * algebraMap ℂ U 4 = 1 := by
      rw [← map_mul]; norm_num
    have hmul2 : algebraMap ℂ U (1 / 4) * algebraMap ℂ U 2 = algebraMap ℂ U (1 / 2) := by
      rw [← map_mul]; norm_num
    have hneg : algebraMap ℂ U (-1 / 4) = -algebraMap ℂ U (1 / 4) := by
      rw [← map_neg]; congr 1; ring
    rw [hneg]
    simp only [mul_add, add_mul, mul_one, one_mul, neg_mul, sub_neg_eq_add]
    have hcomm : ∀ x : U, algebraMap ℂ U (1 / 4) * x = x * algebraMap ℂ U (1 / 4) :=
      fun x => Algebra.commutes _ x
    calc algebraMap ℂ U (1 / 4) * (uH * uH) +
          algebraMap ℂ U (1 / 4) * (2 * uH) +
          algebraMap ℂ U (1 / 4) * (4 * (uF * uE)) +
          algebraMap ℂ U (1 / 4)
        = algebraMap ℂ U (1 / 4) * (uH * uH) +
          (algebraMap ℂ U (1 / 4) * algebraMap ℂ U 2) * uH +
          (algebraMap ℂ U (1 / 4) * algebraMap ℂ U 4) * (uF * uE) +
          algebraMap ℂ U (1 / 4) := by
          rw [← map_ofNat (algebraMap ℂ U) 2, ← map_ofNat (algebraMap ℂ U) 4]
          simp only [mul_assoc]
      _ = uF * uE + algebraMap ℂ U (1 / 4) * (uH * uH + uH + (uH + 1)) := by
          rw [hmul, one_mul, mul_add, mul_add, mul_add, mul_one]
          have h2 : algebraMap ℂ U (1 / 4) * algebraMap ℂ U 2 =
              algebraMap ℂ U (1 / 4) + algebraMap ℂ U (1 / 4) := by
            rw [← map_mul, ← map_add]; congr 1; norm_num
          rw [h2, add_mul]
          abel
      _ = _ := by
          simp only [mul_add, mul_one]
          abel
  rw [← heq]
  exact h1

lemma uE_mul_uF_sub_pEval_mem (I : TwoSidedIdeal U) (hC : casimir + 1 ∈ I) :
    uE * uF - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2) ∈ I := by
  have h1 := uF_mul_uE_sub_pEval_mem I hC
  have heq : uE * uF - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2) =
      uF * uE - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2) := by
    rw [uE_mul_uF]
    unfold pEval
    simp only [map_mul, map_pow, map_add, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
      sq]
    have h4 : algebraMap ℂ U (-1 / 4) * (4 : U) = -1 := by
      have : (4 : U) = algebraMap ℂ U 4 := (map_ofNat (algebraMap ℂ U) 4).symm
      rw [this, ← map_mul]
      norm_num
    have hcomm : ∀ x : U, algebraMap ℂ U (-1 / 4) * x = x * algebraMap ℂ U (-1 / 4) :=
      fun x => Algebra.commutes _ x
    have hsub : (uH - 1) * (uH - 1) - (uH + 1) * (uH + 1) = -((4 : U) * uH) := by
      noncomm_ring
    have hdiff : algebraMap ℂ U (-1 / 4) * ((uH - 1) * (uH - 1)) -
        algebraMap ℂ U (-1 / 4) * ((uH + 1) * (uH + 1)) = uH := by
      rw [← mul_sub, hsub, mul_neg, ← mul_assoc, h4, neg_mul, one_mul, neg_neg]
    calc uF * uE + uH - algebraMap ℂ U (-1 / 4) * ((uH - 1) * (uH - 1))
        = uF * uE + (algebraMap ℂ U (-1 / 4) * ((uH - 1) * (uH - 1)) -
          algebraMap ℂ U (-1 / 4) * ((uH + 1) * (uH + 1))) -
          algebraMap ℂ U (-1 / 4) * ((uH - 1) * (uH - 1)) := by rw [hdiff]
      _ = uF * uE - algebraMap ℂ U (-1 / 4) * ((uH + 1) * (uH + 1)) := by abel
  rw [heq]
  exact h1

lemma uF_pow_mul_uE_pow_mod (I : TwoSidedIdeal U) (hC : casimir + 1 ∈ I) (k : ℕ) :
    ∃ r : Polynomial ℂ, r ≠ 0 ∧ uF ^ k * uE ^ k - pEval r ∈ I := by
  induction k with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    simp [pEval, I.zero_mem]
  | succ k ih =>
    obtain ⟨r, hr0, hrmem⟩ := ih
    let q : Polynomial ℂ :=
      r.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)
    refine ⟨q, ?_, ?_⟩
    · apply mul_ne_zero
      · intro hcomp
        have h1 : (r.comp (Polynomial.X + Polynomial.C 2)).comp (Polynomial.X - Polynomial.C 2) = 0 := by
          rw [hcomp, Polynomial.zero_comp]
        rw [Polynomial.comp_assoc] at h1
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel,
          Polynomial.comp_X] at h1
        exact hr0 h1
      · apply mul_ne_zero
        · simp
        · exact pow_ne_zero 2 (Polynomial.X_add_C_ne_zero 1)
    · have h1 : uF * (uF ^ k * uE ^ k - pEval r) * uE ∈ I :=
        I.mul_mem_right _ _ (I.mul_mem_left _ _ hrmem)
      have h2 : pEval (r.comp (Polynomial.X + Polynomial.C 2)) *
          (uF * uE - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)) ∈ I :=
        I.mul_mem_left _ _ (uF_mul_uE_sub_pEval_mem I hC)
      have hsum := I.add_mem h1 h2
      have heq : uF ^ (k + 1) * uE ^ (k + 1) - pEval q =
          uF * (uF ^ k * uE ^ k - pEval r) * uE +
          pEval (r.comp (Polynomial.X + Polynomial.C 2)) *
            (uF * uE - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)) := by
        rw [pow_succ', pow_succ]
        simp only [mul_sub, sub_mul, mul_assoc]
        rw [← mul_assoc uF (pEval r) uE, uF_mul_pEval]
        simp only [q, pEval, map_mul, mul_assoc]
        abel
      rw [heq]
      exact hsum

lemma one_mem_of_pEval_mem (I : TwoSidedIdeal U) (hC : casimir + 1 ∈ I)
    (p : Polynomial ℂ) (hp0 : p ≠ 0) (hpI : pEval p ∈ I) :
    (1 : U) ∈ I := by
  let J : Ideal (Polynomial ℂ) :=
    { carrier := { q : Polynomial ℂ | pEval q ∈ I }
      add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, pEval, map_add] at *; exact I.add_mem ha hb
      zero_mem' := by simp [pEval, I.zero_mem]
      smul_mem' := fun r q hq => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, pEval, map_mul] at *
        exact I.mul_mem_left _ _ hq }
  have hJne : J ≠ ⊥ := by
    intro hbot
    have : p ∈ (⊥ : Ideal (Polynomial ℂ)) := hbot ▸ hpI
    exact hp0 (Ideal.mem_bot.mp this)
  obtain ⟨g, hJeq⟩ := IsPrincipalIdealRing.principal J
  have hg0 : g ≠ 0 := by
    intro h0
    apply hJne
    rw [hJeq, h0, Ideal.span_singleton_eq_bot]
  have hgI : pEval g ∈ I := by
    have : g ∈ J := hJeq ▸ Ideal.subset_span (Set.mem_singleton g)
    exact this
  have hdiv_plus : g ∣ g.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.X + 1) ^ 2 := by
    have hmem1 : uF * pEval g * uE ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _ hgI)
    rw [uF_mul_pEval, mul_assoc] at hmem1
    have hmem2 : pEval (g.comp (Polynomial.X + Polynomial.C 2)) *
        (uF * uE - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)) ∈ I :=
      I.mul_mem_left _ _ (uF_mul_uE_sub_pEval_mem I hC)
    have hmem3 : pEval (Polynomial.C (-1 / 4 : ℂ) *
        (g.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.X + 1) ^ 2)) ∈ I := by
      have heq : pEval (Polynomial.C (-1 / 4 : ℂ) *
          (g.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.X + 1) ^ 2)) =
          pEval (g.comp (Polynomial.X + Polynomial.C 2)) * (uF * uE) -
          pEval (g.comp (Polynomial.X + Polynomial.C 2)) *
            (uF * uE - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)) := by
        simp only [pEval, map_mul, mul_sub, Polynomial.aeval_C]
        have hcomm : algebraMap ℂ U (-1 / 4) * Polynomial.aeval uH (g.comp (Polynomial.X + Polynomial.C 2)) =
            Polynomial.aeval uH (g.comp (Polynomial.X + Polynomial.C 2)) * algebraMap ℂ U (-1 / 4) :=
          Algebra.commutes _ _
        rw [← mul_assoc, hcomm, mul_assoc]
        abel
      rw [heq]
      exact I.sub_mem hmem1 hmem2
    have hmem4 : g.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.X + 1) ^ 2 ∈ J := by
      have hsc := J.smul_mem (Polynomial.C (-4 : ℂ)) hmem3
      have hsimp : Polynomial.C (-4 : ℂ) * (Polynomial.C (-1 / 4 : ℂ) *
          (g.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.X + 1) ^ 2)) =
          g.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.X + 1) ^ 2 := by
        rw [← mul_assoc, ← map_mul]; norm_num
      simpa [smul_eq_mul, hsimp] using hsc
    rw [hJeq, Ideal.mem_span_singleton] at hmem4
    exact hmem4
  have hdiv_minus : g ∣ g.comp (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ 2 := by
    have hmem1 : uE * pEval g * uF ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _ hgI)
    rw [uE_mul_pEval, mul_assoc] at hmem1
    have hmem2 : pEval (g.comp (Polynomial.X - Polynomial.C 2)) *
        (uE * uF - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2)) ∈ I :=
      I.mul_mem_left _ _ (uE_mul_uF_sub_pEval_mem I hC)
    have hmem3 : pEval (Polynomial.C (-1 / 4 : ℂ) *
        (g.comp (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ 2)) ∈ I := by
      have heq : pEval (Polynomial.C (-1 / 4 : ℂ) *
          (g.comp (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ 2)) =
          pEval (g.comp (Polynomial.X - Polynomial.C 2)) * (uE * uF) -
          pEval (g.comp (Polynomial.X - Polynomial.C 2)) *
            (uE * uF - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2)) := by
        simp only [pEval, map_mul, mul_sub, Polynomial.aeval_C]
        have hcomm : algebraMap ℂ U (-1 / 4) * Polynomial.aeval uH (g.comp (Polynomial.X - Polynomial.C 2)) =
            Polynomial.aeval uH (g.comp (Polynomial.X - Polynomial.C 2)) * algebraMap ℂ U (-1 / 4) :=
          Algebra.commutes _ _
        rw [← mul_assoc, hcomm, mul_assoc]
        abel
      rw [heq]
      exact I.sub_mem hmem1 hmem2
    have hmem4 : g.comp (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ 2 ∈ J := by
      have hsc := J.smul_mem (Polynomial.C (-4 : ℂ)) hmem3
      have hsimp : Polynomial.C (-4 : ℂ) * (Polynomial.C (-1 / 4 : ℂ) *
          (g.comp (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ 2)) =
          g.comp (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ 2 := by
        rw [← mul_assoc, ← map_mul]; norm_num
      simpa [smul_eq_mul, hsimp] using hsc
    rw [hJeq, Ideal.mem_span_singleton] at hmem4
    exact hmem4
  have hdeg0 : g.natDegree = 0 := by
    by_contra hpos
    have hdeg_pos : 0 < g.degree := by
      rw [Polynomial.degree_eq_natDegree hg0]
      exact WithBot.coe_pos.mpr (Nat.pos_of_ne_zero hpos)
    obtain ⟨r₀, hr₀⟩ := Complex.exists_root hdeg_pos
    have hne : g.roots.toFinset.Nonempty := by
      refine ⟨r₀, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg0).mpr hr₀)⟩
    obtain ⟨z, hzmem, hzmax⟩ := Finset.exists_max_image g.roots.toFinset Complex.re hne
    obtain ⟨w, hwmem, hwmin⟩ := Finset.exists_min_image g.roots.toFinset Complex.re hne
    have hzroot : g.IsRoot z := (Polynomial.mem_roots hg0).mp (Multiset.mem_toFinset.mp hzmem)
    have hwroot : g.IsRoot w := (Polynomial.mem_roots hg0).mp (Multiset.mem_toFinset.mp hwmem)
    have hz1 : z = -1 := by
      obtain ⟨q, hq⟩ := hdiv_plus
      have hev := congr_arg (Polynomial.eval z) hq
      simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one,
        hzroot.eq_zero, zero_mul] at hev
      rcases mul_eq_zero.mp hev with hgz2 | hz1sq
      · exfalso
        have hmem2 : z + 2 ∈ g.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg0).mpr hgz2)
        have hle := hzmax (z + 2) hmem2
        simp at hle
        linarith
      · exact eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hz1sq)
    have hw1 : w = 1 := by
      obtain ⟨q, hq⟩ := hdiv_minus
      have hev := congr_arg (Polynomial.eval w) hq
      simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one,
        hwroot.eq_zero, zero_mul] at hev
      rcases mul_eq_zero.mp hev with hgw2 | hw1sq
      · exfalso
        have hmem2 : w - 2 ∈ g.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg0).mpr hgw2)
        have hle := hwmin (w - 2) hmem2
        simp at hle
        linarith
      · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hw1sq)
    have hle := hzmax w hwmem
    rw [hz1, hw1] at hle
    norm_num at hle
  set c0 : ℂ := g.coeff 0
  have hgC : g = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0 : c0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgC
    exact hg0 hgC
  have h1mem : (1 : Polynomial ℂ) ∈ J := by
    have hsc := J.smul_mem (Polynomial.C c0⁻¹) (show g ∈ J from hgI)
    rw [hgC, smul_eq_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one] at hsc
    exact hsc
  simpa [J, pEval] using h1mem

noncomputable def wtTerm (k : ℤ) (p : Polynomial ℂ) : U :=
  match k with
  | Int.ofNat 0 => pEval p
  | Int.ofNat (n + 1) => pEval p * uE ^ (n + 1)
  | Int.negSucc n => uF ^ (n + 1) * pEval p

lemma adH_wtTerm (k : ℤ) (p : Polynomial ℂ) :
    uH * wtTerm k p - wtTerm k p * uH = ((2 * k : ℤ) : ℂ) • wtTerm k p := by
  have hE : ∀ n : ℕ, uH * uE ^ n - uE ^ n * uH = (2 * (n : ℂ)) • uE ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← mul_assoc, uH_mul_uE, add_mul, smul_mul_assoc, mul_assoc,
        eq_add_of_sub_eq ih, mul_add, mul_smul_comm]
      simp only [Nat.cast_add, Nat.cast_one, mul_assoc]
      module
  have hF : ∀ n : ℕ, uH * uF ^ n - uF ^ n * uH = (-2 * (n : ℂ)) • uF ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← mul_assoc, uH_mul_uF, sub_mul, smul_mul_assoc, mul_assoc,
        eq_add_of_sub_eq ih, mul_add, mul_smul_comm]
      simp only [Nat.cast_add, Nat.cast_one, mul_assoc]
      module
  have hHp : uH * pEval p = pEval p * uH := by
    unfold pEval
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
    | monomial m c =>
      simp only [Polynomial.aeval_monomial]
      rw [← mul_assoc, ← Algebra.commutes c uH, mul_assoc, (Commute.refl uH).pow_right m, ← mul_assoc]
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp [wtTerm, hHp]
    | succ m =>
      simp only [wtTerm, Int.ofNat_eq_coe, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      calc uH * (pEval p * uE ^ (m + 1)) - pEval p * uE ^ (m + 1) * uH
          = pEval p * (uH * uE ^ (m + 1) - uE ^ (m + 1) * uH) := by
            rw [← mul_assoc, hHp, mul_assoc, mul_assoc, ← mul_sub]
        _ = (2 * ((m + 1 : ℕ) : ℂ)) • (pEval p * uE ^ (m + 1)) := by
            rw [hE (m + 1), mul_smul_comm]
  | negSucc m =>
    simp only [wtTerm, Int.cast_mul, Int.cast_ofNat, Int.cast_negSucc]
    calc uH * (uF ^ (m + 1) * pEval p) - uF ^ (m + 1) * pEval p * uH
        = (uH * uF ^ (m + 1) - uF ^ (m + 1) * uH) * pEval p := by
          rw [mul_assoc, ← hHp, ← mul_assoc, ← mul_assoc, ← sub_mul]
      _ = (-2 * ((m + 1 : ℕ) : ℂ)) • (uF ^ (m + 1) * pEval p) := by
          rw [hF (m + 1), smul_mul_assoc]
      _ = (2 * -((m + 1 : ℕ) : ℂ)) • (uF ^ (m + 1) * pEval p) := by
          congr 1; ring

def WtSpan (I : TwoSidedIdeal U) : Submodule ℂ U :=
  Submodule.span ℂ ({ x : U | x ∈ I } ∪ { x : U | ∃ (k : ℤ) (p : Polynomial ℂ), x = wtTerm k p })

lemma wtTerm_mul_uH_mem (I : TwoSidedIdeal U) (k : ℤ) (p : Polynomial ℂ) :
    wtTerm k p * uH ∈ WtSpan I := by
  have h1 : wtTerm k p * uH =
      match k with
      | Int.ofNat 0 => wtTerm 0 (p * Polynomial.X)
      | Int.ofNat (n + 1) => wtTerm (Int.ofNat (n + 1)) (p * (Polynomial.X - Polynomial.C (2 * (n + 1 : ℂ))))
      | Int.negSucc n => wtTerm (Int.negSucc n) (p * Polynomial.X) := by
    cases k with
    | ofNat n =>
      cases n with
      | zero => simp [wtTerm, pEval]
      | succ m =>
        simp only [wtTerm, pEval, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        have hE : uE ^ (m + 1) * uH = (uH - algebraMap ℂ U (2 * ((m + 1 : ℕ) : ℂ))) * uE ^ (m + 1) := by
          have h := adH_wtTerm (Int.ofNat (m + 1)) 1
          simp only [wtTerm, pEval, map_one, one_mul, Int.ofNat_eq_coe, Int.cast_mul,
            Int.cast_ofNat, Int.cast_natCast, Algebra.smul_def] at h
          rw [sub_mul]
          exact eq_sub_of_add_eq' (by rw [← h]; abel)
        rw [mul_assoc, hE, ← mul_assoc]
        simp [Nat.cast_add, Nat.cast_one]
    | negSucc m =>
      simp [wtTerm, pEval, mul_assoc]
  rw [h1]
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact Submodule.subset_span (Or.inr ⟨0, _, rfl⟩)
    | succ m => exact Submodule.subset_span (Or.inr ⟨Int.ofNat (m + 1), _, rfl⟩)
  | negSucc m => exact Submodule.subset_span (Or.inr ⟨Int.negSucc m, _, rfl⟩)

lemma wtTerm_mul_uE_mem (I : TwoSidedIdeal U) (hC : casimir + 1 ∈ I) (k : ℤ) (p : Polynomial ℂ) :
    wtTerm k p * uE ∈ WtSpan I := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change wtTerm 0 p * uE ∈ WtSpan I
      have : wtTerm 0 p * uE = wtTerm 1 p := by simp [wtTerm]
      rw [this]
      exact Submodule.subset_span (Or.inr ⟨1, p, rfl⟩)
    | succ m =>
      have : wtTerm (Int.ofNat (m + 1)) p * uE = wtTerm (Int.ofNat (m + 2)) p := by
        simp [wtTerm, pow_succ, mul_assoc]
      rw [this]
      exact Submodule.subset_span (Or.inr ⟨Int.ofNat (m + 2), p, rfl⟩)
  | negSucc m =>
    cases m with
    | zero =>
      have h1 : wtTerm (Int.negSucc 0) p * uE =
          pEval (p.comp (Polynomial.X + Polynomial.C 2)) *
            (uF * uE - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)) +
          wtTerm 0 (p.comp (Polynomial.X + Polynomial.C 2) *
            (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)) := by
        simp only [wtTerm, zero_add, pow_one, mul_assoc]
        rw [← mul_assoc uF, uF_mul_pEval, mul_assoc, mul_sub]
        simp only [pEval, map_mul]
        abel
      rw [h1]
      exact (WtSpan I).add_mem
        (Submodule.subset_span (Or.inl (I.mul_mem_left _ _ (uF_mul_uE_sub_pEval_mem I hC))))
        (Submodule.subset_span (Or.inr ⟨0, _, rfl⟩))
    | succ r =>
      have h1 : wtTerm (Int.negSucc (r + 1)) p * uE =
          uF ^ (r + 1) * pEval (p.comp (Polynomial.X + Polynomial.C 2)) *
            (uF * uE - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)) +
          wtTerm (Int.negSucc r) (p.comp (Polynomial.X + Polynomial.C 2) *
            (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)) := by
        simp only [wtTerm, pow_succ, mul_assoc]
        rw [← mul_assoc uF (pEval p), uF_mul_pEval]
        simp only [pEval, map_mul, mul_sub, mul_assoc]
        abel
      rw [h1]
      exact (WtSpan I).add_mem
        (Submodule.subset_span (Or.inl (I.mul_mem_left _ _ (uF_mul_uE_sub_pEval_mem I hC))))
        (Submodule.subset_span (Or.inr ⟨Int.negSucc r, _, rfl⟩))

lemma wtTerm_mul_uF_mem (I : TwoSidedIdeal U) (hC : casimir + 1 ∈ I) (k : ℤ) (p : Polynomial ℂ) :
    wtTerm k p * uF ∈ WtSpan I := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change wtTerm 0 p * uF ∈ WtSpan I
      have : wtTerm 0 p * uF = wtTerm (Int.negSucc 0) (p.comp (Polynomial.X - Polynomial.C 2)) := by
        simp only [wtTerm, zero_add, pow_one]
        exact pEval_mul_uF p
      rw [this]
      exact Submodule.subset_span (Or.inr ⟨Int.negSucc 0, _, rfl⟩)
    | succ m =>
      cases m with
      | zero =>
        have h1 : wtTerm (Int.ofNat 1) p * uF =
            pEval p * (uE * uF - pEval (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2)) +
            wtTerm 0 (p * (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2)) := by
          simp only [wtTerm, zero_add, pow_one, mul_assoc, mul_sub, pEval, map_mul]
          abel
        rw [h1]
        exact (WtSpan I).add_mem
          (Submodule.subset_span (Or.inl (I.mul_mem_left _ _ (uE_mul_uF_sub_pEval_mem I hC))))
          (Submodule.subset_span (Or.inr ⟨0, _, rfl⟩))
      | succ r =>
        set q₀ : Polynomial ℂ := Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2
        have h1 : wtTerm (Int.ofNat (r + 2)) p * uF =
            pEval p * uE ^ (r + 1) * (uE * uF - pEval q₀) +
            wtTerm (Int.ofNat (r + 1)) (p *
              q₀.comp (Polynomial.X - Polynomial.C (2 * ((r + 1 : ℕ) : ℂ)))) := by
          have hcomm : ∀ (n : ℕ) (q : Polynomial ℂ),
              uE ^ n * pEval q = pEval (q.comp (Polynomial.X - Polynomial.C (2 * (n : ℂ)))) * uE ^ n := by
            intro n
            induction n with
            | zero => intro q; simp
            | succ t iht =>
              intro q
              rw [pow_succ', mul_assoc, iht, ← mul_assoc, uE_mul_pEval, mul_assoc]
              congr 2
              rw [Polynomial.comp_assoc]
              congr 1
              simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
                Nat.cast_one]
              rw [sub_sub, ← map_add]
              congr 2
              ring
          simp only [wtTerm]
          rw [pow_succ uE (r + 1), mul_sub, mul_assoc (pEval p) (uE ^ (r + 1)) (pEval q₀),
            hcomm (r + 1) q₀, ← mul_assoc (pEval p) (pEval _)]
          have hpq : pEval p * pEval (q₀.comp (Polynomial.X - Polynomial.C (2 * ((r + 1 : ℕ) : ℂ)))) =
              pEval (p * q₀.comp (Polynomial.X - Polynomial.C (2 * ((r + 1 : ℕ) : ℂ)))) := by
            simp [pEval]
          rw [hpq, ← mul_assoc (pEval p) (uE ^ (r + 1)) uE,
            mul_assoc (pEval p * uE ^ (r + 1)) uE uF]
          abel
        rw [h1]
        exact (WtSpan I).add_mem
          (Submodule.subset_span (Or.inl (I.mul_mem_left _ _ (uE_mul_uF_sub_pEval_mem I hC))))
          (Submodule.subset_span (Or.inr ⟨Int.ofNat (r + 1), _, rfl⟩))
  | negSucc m =>
    have : wtTerm (Int.negSucc m) p * uF =
        wtTerm (Int.negSucc (m + 1)) (p.comp (Polynomial.X - Polynomial.C 2)) := by
      simp only [wtTerm, pow_succ, mul_assoc]
      rw [pEval_mul_uF]
    rw [this]
    exact Submodule.subset_span (Or.inr ⟨Int.negSucc (m + 1), _, rfl⟩)

lemma wtSpan_eq_top (I : TwoSidedIdeal U) (hC : casimir + 1 ∈ I) : WtSpan I = ⊤ := by
  have hmul : ∀ g ∈ ({uE, uH, uF} : Set U), ∀ x ∈ WtSpan I, x * g ∈ WtSpan I := by
    intro g hg x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with hyI | ⟨k, p, rfl⟩
      · exact Submodule.subset_span (Or.inl (I.mul_mem_right _ _ hyI))
      · rcases hg with rfl | rfl | rfl
        · exact wtTerm_mul_uE_mem I hC k p
        · exact wtTerm_mul_uH_mem I k p
        · exact wtTerm_mul_uF_mem I hC k p
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact (WtSpan I).add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact (WtSpan I).smul_mem c ha
  have hmul_all : ∀ y : U, ∀ x ∈ WtSpan I, x * y ∈ WtSpan I := by
    intro y
    have hy : y ∈ Algebra.adjoin ℂ ({uE, uH, uF} : Set U) := uea_adjoin_eq_top ▸ trivial
    induction hy using Algebra.adjoin_induction with
    | mem g hg => exact hmul g hg
    | algebraMap c =>
      intro x hx
      rw [← Algebra.commutes c x, ← Algebra.smul_def]
      exact (WtSpan I).smul_mem c hx
    | add a b _ _ ha hb =>
      intro x hx
      rw [mul_add]
      exact (WtSpan I).add_mem (ha x hx) (hb x hx)
    | mul a b _ _ ha hb =>
      intro x hx
      rw [← mul_assoc]
      exact hb (x * a) (ha x hx)
  rw [eq_top_iff]
  intro y _
  have h1 : (1 : U) ∈ WtSpan I := Submodule.subset_span (Or.inr ⟨0, 1, by simp [wtTerm, pEval]⟩)
  simpa using hmul_all y 1 h1

lemma twoSidedIdeal_eq_or_top_of_casimir_add_one
    (I₁ I₂ : TwoSidedIdeal U) (hC : casimir + 1 ∈ I₁) (hle : I₁ ≤ I₂) (hneq : I₁ ≠ I₂) :
    (1 : U) ∈ I₂ := by
  have hex : ∃ x ∈ I₂, x ∉ I₁ := by
    by_contra h
    push_neg at h
    exact hneq (le_antisymm hle h)
  obtain ⟨x, hx2, hx1⟩ := hex
  have hxSpan : x ∈ WtSpan I₁ := wtSpan_eq_top I₁ hC ▸ trivial
  have hdecomp : ∃ (S : Finset ℤ) (P : ℤ → Polynomial ℂ) (y : U),
      y ∈ I₁ ∧ x = y + S.sum (fun k => wtTerm k (P k)) := by
    clear hx2 hx1
    induction hxSpan using Submodule.span_induction with
    | mem z hz =>
      rcases hz with hz1 | ⟨k, p, rfl⟩
      · exact ⟨∅, fun _ => 0, z, hz1, by simp⟩
      · exact ⟨{k}, fun j => if j = k then p else 0, 0, I₁.zero_mem, by simp⟩
    | zero => exact ⟨∅, fun _ => 0, 0, I₁.zero_mem, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨Sa, Pa, ya, hya, rfl⟩ := ha
      obtain ⟨Sb, Pb, yb, hyb, rfl⟩ := hb
      classical
      refine ⟨Sa ∪ Sb, fun k => (if k ∈ Sa then Pa k else 0) + (if k ∈ Sb then Pb k else 0),
        ya + yb, I₁.add_mem hya hyb, ?_⟩
      have hwt_add : ∀ k p q, wtTerm k (p + q) = wtTerm k p + wtTerm k q := by
        intro k p q
        cases k with
        | ofNat n =>
          cases n with
          | zero => simp [wtTerm, pEval]
          | succ m => simp [wtTerm, pEval, add_mul]
        | negSucc m => simp [wtTerm, pEval, mul_add]
      have hwt_zero : ∀ k, wtTerm k 0 = 0 := by
        intro k
        cases k with
        | ofNat n =>
          cases n with
          | zero => simp [wtTerm, pEval]
          | succ m => simp [wtTerm, pEval]
        | negSucc m => simp [wtTerm, pEval]
      simp_rw [hwt_add, Finset.sum_add_distrib]
      have hSa : (Sa ∪ Sb).sum (fun k => wtTerm k (if k ∈ Sa then Pa k else 0)) =
          Sa.sum (fun k => wtTerm k (Pa k)) := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · apply Finset.sum_congr rfl; intro k hk; simp [hk]
        · intro k _ hk; simp [hk, hwt_zero]
      have hSb : (Sa ∪ Sb).sum (fun k => wtTerm k (if k ∈ Sb then Pb k else 0)) =
          Sb.sum (fun k => wtTerm k (Pb k)) := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · apply Finset.sum_congr rfl; intro k hk; simp [hk]
        · intro k _ hk; simp [hk, hwt_zero]
      rw [hSa, hSb]
      abel
    | smul c a _ ha =>
      obtain ⟨Sa, Pa, ya, hya, rfl⟩ := ha
      refine ⟨Sa, fun k => Polynomial.C c * Pa k, c • ya, ?_, ?_⟩
      · rw [Algebra.smul_def]; exact I₁.mul_mem_left _ _ hya
      · rw [smul_add, Finset.smul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        cases k with
        | ofNat n =>
          cases n with
          | zero => simp [wtTerm, pEval, Algebra.smul_def]
          | succ m => simp [wtTerm, pEval, Algebra.smul_def, mul_assoc]
        | negSucc m => simp [wtTerm, pEval, Algebra.smul_def, mul_smul_comm, Algebra.commutes, mul_assoc]
  obtain ⟨S, P, y, hy1, rfl⟩ := hdecomp
  have hsum2 : S.sum (fun k => wtTerm k (P k)) ∈ I₂ := by
    have : S.sum (fun k => wtTerm k (P k)) = (y + S.sum (fun k => wtTerm k (P k))) - y := by abel
    rw [this]
    exact I₂.sub_mem hx2 (hle hy1)
  have hsum1 : S.sum (fun k => wtTerm k (P k)) ∉ I₁ := by
    intro hmem
    exact hx1 (I₁.add_mem hy1 hmem)
  have hexk : ∃ k ∈ S, wtTerm k (P k) ∉ I₁ := by
    by_contra h
    push_neg at h
    apply hsum1
    exact Finset.sum_induction (fun k => wtTerm k (P k)) (fun z => z ∈ I₁)
      (fun _ _ => I₁.add_mem) I₁.zero_mem h
  obtain ⟨k₀, hk₀S, hk₀not1⟩ := hexk
  have hterm2 : wtTerm k₀ (P k₀) ∈ I₂ := by
    let adH : Module.End ℂ U :=
      { toFun := fun z => uH * z - z * uH
        map_add' := fun a b => by simp [mul_add, add_mul]; abel
        map_smul' := fun c a => by simp [mul_smul_comm, smul_mul_assoc, smul_sub] }
    have had_mem : ∀ z ∈ I₂, adH z ∈ I₂ := fun z hz =>
      I₂.sub_mem (I₂.mul_mem_left _ _ hz) (I₂.mul_mem_right _ _ hz)
    have had_wt : ∀ k p, adH (wtTerm k p) = ((2 * k : ℤ) : ℂ) • wtTerm k p := adH_wtTerm
    have hproj : ∀ (T : Finset ℤ), k₀ ∉ T →
        ∃ (c : ℂ), c ≠ 0 ∧ c • wtTerm k₀ (P k₀) +
          (S \ T).sum (fun k => if k = k₀ then 0 else ((T.prod fun j => ((2 * k : ℤ) : ℂ) - ((2 * j : ℤ) : ℂ)) • wtTerm k (P k))) ∈ I₂ := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨1, one_ne_zero, ?_⟩
        simp only [Finset.sdiff_empty, Finset.prod_empty, one_smul]
        have heq : wtTerm k₀ (P k₀) + S.sum (fun k => if k = k₀ then 0 else wtTerm k (P k)) =
            S.sum (fun k => wtTerm k (P k)) := by
          rw [← Finset.add_sum_erase _ (fun k => if k = k₀ then 0 else wtTerm k (P k)) hk₀S,
            ← Finset.add_sum_erase _ (fun k => wtTerm k (P k)) hk₀S]
          simp only [↓reduceIte, zero_add]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
          simp [hne]
        rw [heq]
        exact hsum2
      | insert j T hjT ih =>
        intro hk₀'
        have hk₀T : k₀ ∉ T := fun h => hk₀' (Finset.mem_insert_of_mem h)
        have hjk₀ : k₀ ≠ j := fun h => hk₀' (h ▸ Finset.mem_insert_self j T)
        obtain ⟨c, hc0, hmem⟩ := ih hk₀T
        let c' : ℂ := (((2 * k₀ : ℤ) : ℂ) - ((2 * j : ℤ) : ℂ)) * c
        refine ⟨c', ?_, ?_⟩
        · apply mul_ne_zero _ hc0
          intro h0
          have h2 : (2 * k₀ : ℤ) = 2 * j := by
            exact_mod_cast sub_eq_zero.mp h0
          exact hjk₀ (by omega)
        · have hstep : adH (c • wtTerm k₀ (P k₀) +
              (S \ T).sum (fun k => if k = k₀ then 0 else
                (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k))) -
              ((2 * j : ℤ) : ℂ) • (c • wtTerm k₀ (P k₀) +
              (S \ T).sum (fun k => if k = k₀ then 0 else
                (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k))) ∈ I₂ := by
            apply I₂.sub_mem (had_mem _ hmem)
            rw [Algebra.smul_def]
            exact I₂.mul_mem_left _ _ hmem
          have hstep_eq : adH (c • wtTerm k₀ (P k₀) +
              (S \ T).sum (fun k => if k = k₀ then 0 else
                (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k))) -
              ((2 * j : ℤ) : ℂ) • (c • wtTerm k₀ (P k₀) +
              (S \ T).sum (fun k => if k = k₀ then 0 else
                (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k))) =
              c' • wtTerm k₀ (P k₀) +
              (S \ insert j T).sum (fun k => if k = k₀ then 0 else
                ((insert j T).prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k)) := by
            rw [map_add, map_smul, map_sum, smul_add, Finset.smul_sum]
            have h0 : adH (wtTerm k₀ (P k₀)) = ((2 * k₀ : ℤ) : ℂ) • wtTerm k₀ (P k₀) := adH_wtTerm k₀ (P k₀)
            rw [h0]
            have hleft : c • (((2 * k₀ : ℤ) : ℂ) • wtTerm k₀ (P k₀)) -
                ((2 * j : ℤ) : ℂ) • (c • wtTerm k₀ (P k₀)) = c' • wtTerm k₀ (P k₀) := by
              rw [smul_smul, smul_smul, ← sub_smul]
              congr 1
              simp only [c']
              ring
            have hright : (S \ T).sum (fun k => adH (if k = k₀ then 0 else
                  (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k))) -
                (S \ T).sum (fun k => ((2 * j : ℤ) : ℂ) • (if k = k₀ then 0 else
                  (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k))) =
                (S \ insert j T).sum (fun k => if k = k₀ then 0 else
                  ((insert j T).prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k)) := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ k ∈ S \ T,
                  adH (if k = k₀ then 0 else
                    (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k)) -
                  ((2 * j : ℤ) : ℂ) • (if k = k₀ then 0 else
                    (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k)) =
                  if k = k₀ then 0 else
                    ((insert j T).prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k) := by
                intro k _
                split_ifs with hk
                · simp
                · rw [map_smul, had_wt, smul_smul, smul_smul, ← sub_smul, Finset.prod_insert hjT]
                  congr 1
                  ring
              rw [Finset.sum_congr rfl hterm]
              symm
              apply Finset.sum_subset (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) (Finset.subset_insert j T))
              intro k hk1 hk2
              have hkj : k = j := by
                simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hk1 hk2
                by_contra hne
                exact hk2 ⟨hk1.1, hne, hk1.2⟩
              subst hkj
              split_ifs with h
              · rfl
              · rw [Finset.prod_insert hjT, sub_self, zero_mul, zero_smul]
            calc c • (((2 * k₀ : ℤ) : ℂ) • wtTerm k₀ (P k₀)) +
                  (S \ T).sum (fun k => adH (if k = k₀ then 0 else
                    (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k))) -
                  (((2 * j : ℤ) : ℂ) • (c • wtTerm k₀ (P k₀)) +
                  (S \ T).sum (fun k => ((2 * j : ℤ) : ℂ) • (if k = k₀ then 0 else
                    (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k))))
                = (c • (((2 * k₀ : ℤ) : ℂ) • wtTerm k₀ (P k₀)) -
                    ((2 * j : ℤ) : ℂ) • (c • wtTerm k₀ (P k₀))) +
                  ((S \ T).sum (fun k => adH (if k = k₀ then 0 else
                    (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k))) -
                  (S \ T).sum (fun k => ((2 * j : ℤ) : ℂ) • (if k = k₀ then 0 else
                    (T.prod fun i => ((2 * k : ℤ) : ℂ) - ((2 * i : ℤ) : ℂ)) • wtTerm k (P k)))) := by abel
              _ = _ := by rw [hleft, hright]
          rw [← hstep_eq]
          exact hstep
    obtain ⟨c, hc0, hmem⟩ := hproj (S.erase k₀) (Finset.notMem_erase k₀ S)
    have hzero : (S \ S.erase k₀).sum (fun k => if k = k₀ then 0 else
        ((S.erase k₀).prod fun j => ((2 * k : ℤ) : ℂ) - ((2 * j : ℤ) : ℂ)) • wtTerm k (P k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkk₀ : k = k₀ := by
        simp only [Finset.mem_sdiff, Finset.mem_erase, not_and] at hk
        by_contra hne
        exact hk.2 hne hk.1
      simp [hkk₀]
    rw [hzero, add_zero] at hmem
    have hsc : c⁻¹ • (c • wtTerm k₀ (P k₀)) ∈ I₂ := by
      rw [Algebra.smul_def]
      exact I₂.mul_mem_left _ _ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsc
  have hP0 : P k₀ ≠ 0 := by
    intro h0
    apply hk₀not1
    have : wtTerm k₀ (P k₀) = 0 := by
      rw [h0]
      cases k₀ with
      | ofNat n => cases n <;> simp [wtTerm, pEval]
      | negSucc m => simp [wtTerm, pEval]
    rw [this]
    exact I₁.zero_mem
  have hC2 : casimir + 1 ∈ I₂ := hle hC
  cases hk₀ : k₀ with
  | ofNat n =>
    cases n with
    | zero =>
      rw [hk₀] at hterm2 hP0
      exact one_mem_of_pEval_mem I₂ hC2 (P 0) hP0 hterm2
    | succ m =>
      rw [hk₀] at hterm2 hP0
      obtain ⟨r, hr0, hrmem⟩ := uF_pow_mul_uE_pow_mod I₂ hC2 (m + 1)
      have hmul : uF ^ (m + 1) * wtTerm (Int.ofNat (m + 1)) (P (Int.ofNat (m + 1))) ∈ I₂ :=
        I₂.mul_mem_left _ _ hterm2
      have hcomm : ∀ (t : ℕ) (q : Polynomial ℂ),
          uF ^ t * pEval q = pEval (q.comp (Polynomial.X + Polynomial.C (2 * (t : ℂ)))) * uF ^ t := by
        intro t
        induction t with
        | zero => intro q; simp
        | succ s ihs =>
          intro q
          rw [pow_succ', mul_assoc, ihs, ← mul_assoc, uF_mul_pEval, mul_assoc]
          congr 2
          rw [Polynomial.comp_assoc]
          congr 1
          simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
            Nat.cast_one]
          rw [add_assoc, ← map_add]
          congr 2
          ring
      simp only [wtTerm] at hmul
      rw [← mul_assoc, hcomm (m + 1), mul_assoc] at hmul
      have hp_mem : pEval ((P (Int.ofNat (m + 1))).comp
          (Polynomial.X + Polynomial.C (2 * ((m + 1 : ℕ) : ℂ))) * r) ∈ I₂ := by
        have hsub := I₂.sub_mem hmul
          (I₂.mul_mem_left (pEval ((P (Int.ofNat (m + 1))).comp
            (Polynomial.X + Polynomial.C (2 * ((m + 1 : ℕ) : ℂ))))) _ hrmem)
        simpa [pEval, map_mul, mul_sub] using hsub
      have hp_ne : (P (Int.ofNat (m + 1))).comp
          (Polynomial.X + Polynomial.C (2 * ((m + 1 : ℕ) : ℂ))) * r ≠ 0 := by
        apply mul_ne_zero _ hr0
        intro hcomp
        have h1 := congr_arg (fun q => q.comp (Polynomial.X - Polynomial.C (2 * ((m + 1 : ℕ) : ℂ)))) hcomp
        rw [Polynomial.comp_assoc, Polynomial.zero_comp] at h1
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel,
          Polynomial.comp_X] at h1
        exact hP0 h1
      exact one_mem_of_pEval_mem I₂ hC2 _ hp_ne hp_mem
  | negSucc m =>
    rw [hk₀] at hterm2 hP0
    obtain ⟨r, hr0, hrmem⟩ := uF_pow_mul_uE_pow_mod I₂ hC2 (m + 1)
    have hmul : wtTerm (Int.negSucc m) (P (Int.negSucc m)) * uE ^ (m + 1) ∈ I₂ :=
      I₂.mul_mem_right _ _ hterm2
    have hcomm : ∀ (t : ℕ) (q : Polynomial ℂ),
        uF ^ t * pEval q = pEval (q.comp (Polynomial.X + Polynomial.C (2 * (t : ℂ)))) * uF ^ t := by
      intro t
      induction t with
      | zero => intro q; simp
      | succ s ihs =>
        intro q
        rw [pow_succ', mul_assoc, ihs, ← mul_assoc, uF_mul_pEval, mul_assoc]
        congr 2
        rw [Polynomial.comp_assoc]
        congr 1
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
          Nat.cast_one]
        rw [add_assoc, ← map_add]
        congr 2
        ring
    simp only [wtTerm] at hmul
    rw [hcomm (m + 1), mul_assoc] at hmul
    have hp_mem : pEval ((P (Int.negSucc m)).comp
        (Polynomial.X + Polynomial.C (2 * ((m + 1 : ℕ) : ℂ))) * r) ∈ I₂ := by
      have hsub := I₂.sub_mem hmul
        (I₂.mul_mem_left (pEval ((P (Int.negSucc m)).comp
          (Polynomial.X + Polynomial.C (2 * ((m + 1 : ℕ) : ℂ))))) _ hrmem)
      simpa [pEval, map_mul, mul_sub] using hsub
    have hp_ne : (P (Int.negSucc m)).comp
        (Polynomial.X + Polynomial.C (2 * ((m + 1 : ℕ) : ℂ))) * r ≠ 0 := by
      apply mul_ne_zero _ hr0
      intro hcomp
      have h1 := congr_arg (fun q => q.comp (Polynomial.X - Polynomial.C (2 * ((m + 1 : ℕ) : ℂ)))) hcomp
      rw [Polynomial.comp_assoc, Polynomial.zero_comp] at h1
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel,
        Polynomial.comp_X] at h1
      exact hP0 h1
    exact one_mem_of_pEval_mem I₂ hC2 _ hp_ne hp_mem

end Simplicity

lemma centralQuotient_chi1_simple :
    ∀ (I : TwoSidedIdeal (centralQuotient SL2 (vermaChar (-1)))), I = ⊥ ∨ I = ⊤ := by
  intro I
  let q : U →+* centralQuotient SL2 (vermaChar (-1)) := (Jchi (vermaChar (-1))).ringCon.mk'
  let I' : TwoSidedIdeal U := TwoSidedIdeal.mk'
    { x : U | q x ∈ I }
    (by simp [I.zero_mem])
    (fun ha hb => by simp only [Set.mem_setOf_eq, map_add] at *; exact I.add_mem ha hb)
    (fun ha => by simp only [Set.mem_setOf_eq, map_neg] at *; exact I.neg_mem ha)
    (fun {r s} hs => by simp only [Set.mem_setOf_eq, map_mul] at *; exact I.mul_mem_left _ _ hs)
    (fun {r s} hr => by simp only [Set.mem_setOf_eq, map_mul] at *; exact I.mul_mem_right _ _ hr)
  have hmemI' : ∀ x : U, x ∈ I' ↔ q x ∈ I := fun x => by
    simp [I', TwoSidedIdeal.mem_iff, TwoSidedIdeal.mk']
  have hle : Jchi (vermaChar (-1)) ≤ I' := by
    intro x hx
    rw [hmemI']
    have hq0 : q x = 0 := Quotient.sound hx
    rw [hq0]
    exact I.zero_mem
  by_cases heq : Jchi (vermaChar (-1)) = I'
  · left
    ext y
    obtain ⟨x, rfl⟩ : ∃ x : U, q x = y := Quotient.exists_rep y
    simp only [TwoSidedIdeal.mem_bot]
    constructor
    · intro hy
      have hx : x ∈ I' := (hmemI' x).mpr hy
      rw [← heq] at hx
      exact Quotient.sound hx
    · intro h0
      rw [h0]
      exact I.zero_mem
  · right
    have h1 : (1 : U) ∈ I' :=
      twoSidedIdeal_eq_or_top_of_casimir_add_one (Jchi (vermaChar (-1))) I'
        casimir_add_one_mem_Jchi1 hle heq
    rw [eq_top_iff]
    intro y _
    have h1I : (1 : centralQuotient SL2 (vermaChar (-1))) ∈ I := by
      rw [← map_one q]
      exact (hmemI' 1).mp h1
    simpa using I.mul_mem_left y 1 h1I

/-! ## Section 5: Non-simplicity of centralQuotient SL2 (vermaChar 1) and final disproof -/

lemma centralQuotient_chi2_not_universal :
    ¬ HasUniversalSubquotientProduct (ModuleCat.{0} (centralQuotient SL2 (vermaChar 1))) := by
  let Q : Type := (VermaMod 1) ⧸ verma1Sub
  let qHom : U →+* centralQuotient SL2 (vermaChar 1) := (Jchi (vermaChar 1)).ringCon.mk'
  have hkerQ : (Jchi (vermaChar 1)).ringCon ≤ RingCon.ker (ueaAction SL2 Q).toRingHom := by
    intro x y hxy
    rw [TwoSidedIdeal.rel_iff] at hxy
    change ueaAction SL2 Q x = ueaAction SL2 Q y
    rw [← sub_eq_zero, ← map_sub]
    have hle : Jchi (vermaChar 1) ≤ TwoSidedIdeal.ker (ueaAction SL2 Q).toRingHom := by
      rw [Jchi, TwoSidedIdeal.span_le]
      rintro u ⟨z, rfl⟩
      change z.1 - algebraMap ℂ U (vermaChar 1 z) ∈ TwoSidedIdeal.ker (ueaAction SL2 Q).toRingHom
      rw [TwoSidedIdeal.mem_ker]
      ext w
      refine Quotient.inductionOn' w fun v => ?_
      change ueaAction SL2 Q (z.1 - algebraMap ℂ U (vermaChar 1 z)) (LieSubmodule.Quotient.mk v) = 0
      rw [map_sub, LinearMap.sub_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply, ueaAction_quotient_mk, verma_center_scalar 1 z v]
      change verma1Sub.toSubmodule.mkQ (vermaChar 1 z • v) -
        vermaChar 1 z • verma1Sub.toSubmodule.mkQ v = 0
      rw [map_smul, sub_self]
    exact (TwoSidedIdeal.mem_ker _).mp (hle hxy)
  let actQ : centralQuotient SL2 (vermaChar 1) →+* Module.End ℂ Q :=
    RingCon.lift (Jchi (vermaChar 1)).ringCon (ueaAction SL2 Q).toRingHom hkerQ
  letI : Module (centralQuotient SL2 (vermaChar 1)) Q :=
    { smul := fun r q => actQ r q
      one_smul := fun q => by show actQ 1 q = q; rw [map_one]; rfl
      mul_smul := fun r s q => by show actQ (r * s) q = actQ r (actQ s q); rw [map_mul]; rfl
      smul_zero := fun r => map_zero (actQ r)
      smul_add := fun r q₁ q₂ => map_add (actQ r) q₁ q₂
      add_smul := fun r s q => by show actQ (r + s) q = actQ r q + actQ s q; rw [map_add]; rfl
      zero_smul := fun q => by show actQ 0 q = 0; rw [map_zero]; rfl }
  let X : ModuleCat.{0} (centralQuotient SL2 (vermaChar 1)) := ModuleCat.of _ Q
  have hXne : ¬ Limits.IsZero X := by
    intro hz
    have h0 : (LieSubmodule.Quotient.mk (vermaVec 1 0) : Q) = 0 := by
      have := congr_arg (fun f : X ⟶ X => f (LieSubmodule.Quotient.mk (vermaVec 1 0)))
        ((Limits.IsZero.iff_id_eq_zero X).mp hz)
      exact this
    have hmem : vermaVec 1 0 ∈ verma1Sub := (Submodule.Quotient.mk_eq_zero _).mp h0
    have := hmem.1
    simp [vermaVec] at this
  let a : centralQuotient SL2 (vermaChar 1) := qHom (uE * uE)
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hmem : uE * uE ∈ Jchi (vermaChar 1) := Quotient.exact ha0
    have hle : Jchi (vermaChar 1) ≤ TwoSidedIdeal.ker (ueaAction SL2 (VermaMod 1)).toRingHom := by
      rw [Jchi, TwoSidedIdeal.span_le]
      rintro u ⟨z, rfl⟩
      change z.1 - algebraMap ℂ U (vermaChar 1 z) ∈ TwoSidedIdeal.ker (ueaAction SL2 (VermaMod 1)).toRingHom
      rw [TwoSidedIdeal.mem_ker]
      ext w
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, LinearMap.sub_apply,
        LinearMap.zero_apply]
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Module.End.one_apply, verma_center_scalar 1 z w]
      change vermaChar 1 z • w - vermaChar 1 z • w = 0
      simp
    have h0 := (TwoSidedIdeal.mem_ker _).mp (hle hmem)
    have hval := congr_arg (fun f : Module.End ℂ (VermaMod 1) => (f (vermaVec 1 4)).val 2) h0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Module.End.mul_apply,
      uE, ueaAction_ι, verma_lie_E₀_succ, map_smul, LinearMap.zero_apply] at hval
    have hsmul_val : ∀ (c : ℂ) (v : VermaMod 1), (c • v).val 2 = c * v.val 2 := fun _ _ => rfl
    rw [hsmul_val, hsmul_val] at hval
    have hzero : (VermaMod.val (0 : VermaMod 1)) 2 = 0 := rfl
    have hv2 : (vermaVec 1 2).val 2 = 1 := by simp [vermaVec]
    rw [hv2, hzero] at hval
    norm_num at hval
  have hann : ∀ x : X, a • x = 0 := by
    intro x
    refine Quotient.inductionOn' x fun v => ?_
    change ueaAction SL2 Q (uE * uE) (LieSubmodule.Quotient.mk v) = 0
    rw [ueaAction_quotient_mk]
    rw [Submodule.Quotient.mk_eq_zero]
    cases v with | mk f =>
    have hdecomp : f = f.sum (fun n c => Finsupp.single n c) := (Finsupp.sum_single f).symm
    have hsum : ∀ (S : Finset ℕ),
        ueaAction SL2 (VermaMod 1) (uE * uE) (VermaMod.mk (S.sum fun n => Finsupp.single n (f n))) ∈ verma1Sub := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        change ueaAction SL2 (VermaMod 1) (uE * uE) 0 ∈ verma1Sub
        rw [map_zero]
        exact verma1Sub.zero_mem
      | insert k s hks ih =>
        rw [Finset.sum_insert hks]
        have hadd : VermaMod.mk (Finsupp.single k (f k) + s.sum fun n => Finsupp.single n (f n)) =
            f k • vermaVec 1 k + VermaMod.mk (s.sum fun n => Finsupp.single n (f n)) := by
          change VermaMod.mk _ = VermaMod.mk (f k • Finsupp.single k 1 + _)
          simp
        rw [hadd, map_add, map_smul]
        apply verma1Sub.add_mem _ ih
        apply verma1Sub.smul_mem
        rw [map_mul, Module.End.mul_apply, uE, ueaAction_ι, ueaAction_ι]
        cases k with
        | zero =>
          rw [verma_lie_E₀_zero, lie_zero]
          exact verma1Sub.zero_mem
        | succ m =>
          cases m with
          | zero =>
            rw [verma_lie_E₀_succ, lie_smul, verma_lie_E₀_zero, smul_zero]
            exact verma1Sub.zero_mem
          | succ r =>
            have hmem : vermaVec 1 (r + 2) ∈ verma1Sub := ⟨by simp [vermaVec], by simp [vermaVec]⟩
            exact verma1Sub.lie_mem (verma1Sub.lie_mem hmem)
    have hmem := hsum f.support
    rwa [← Finsupp.sum, ← hdecomp] at hmem
  exact not_hasUniversalSubquotientProduct_of_annihilator
    (centralQuotient SL2 (vermaChar 1)) X hXne a ha_ne hann

end OMA.P_mo_419145

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419145.main) := by
  intro hmain
  obtain ⟨E⟩ := hmain OMA.P_mo_419145.SL2 OMA.P_mo_419145.cartanH OMA.P_mo_419145.sl2Base
    OMA.P_mo_419145.lamSL2 OMA.P_mo_419145.isAntidominantRegular_lamSL2
    (OMA.P_mo_419145.vermaChar (-1)) (OMA.P_mo_419145.vermaChar 1)
    OMA.P_mo_419145.isCentralCharacter_chi1 OMA.P_mo_419145.isCentralCharacter_chi2
  have h1 := OMA.P_mo_419145.hasUniversalSubquotientProduct_of_simple_ring
    (centralQuotient OMA.P_mo_419145.SL2 (OMA.P_mo_419145.vermaChar (-1)))
    OMA.P_mo_419145.centralQuotient_chi1_simple
  have h2 := OMA.P_mo_419145.hasUniversalSubquotientProduct_of_equivalence E h1
  exact OMA.P_mo_419145.centralQuotient_chi2_not_universal h2
