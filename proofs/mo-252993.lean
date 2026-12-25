import OMAStatements.S_mo_252993
import Mathlib

namespace OMA_H_S

abbrev QZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

lemma zmodDual (n : ℕ) (hn : n ≠ 0) : Nonempty (ZMod n ≃+ (ZMod n →+ QZ)) := by
  have : NeZero n := ⟨hn⟩
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have key : ∀ m : ℤ, ((m • (1/(n:ℚ)) : ℚ) : QZ) = 0 ↔ (n:ℤ) ∣ m := by
    intro m
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      field_simp at hk
      rw [mul_comm]
      exact_mod_cast hk.symm
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      push_cast
      field_simp
  let g : ℤ →+ QZ := (QuotientAddGroup.mk' _).comp (zmultiplesHom ℚ (1/(n:ℚ)))
  have hg : ∀ m, g m = ((m • (1/(n:ℚ)) : ℚ) : QZ) := fun m => rfl
  let φ : ZMod n →+ QZ := ZMod.lift n ⟨g, by rw [hg, key]⟩
  have hφ : ∀ m : ℤ, φ (m : ZMod n) = g m := fun m => ZMod.lift_coe _ _ _
  have φinj : ∀ a, φ a = 0 → a = 0 := by
    intro a ha
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
    rw [hφ, hg, key] at ha
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ha
  let Φ : ZMod n →+ (ZMod n →+ QZ) :=
    AddMonoidHom.mk' (fun a => φ.comp (AddMonoidHom.mulLeft a)) (by
      intro a b; ext x; simp [add_mul])
  refine ⟨AddEquiv.ofBijective Φ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    apply φinj
    have := DFunLike.congr_fun ha 1
    simpa [Φ] using this
  · intro f
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (f 1)
    have h0 : (n:ℕ) • f 1 = 0 := by
      rw [← map_nsmul]; simp
    rw [← hq, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
    obtain ⟨m, hm⟩ := h0
    refine ⟨(m : ZMod n), ?_⟩
    have h1 : φ (m : ZMod n) = f 1 := by
      rw [hφ, hg, ← hq]
      congr 1
      simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm ⊢
      rw [hm]; field_simp
    ext x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    have h2 : ((k : ℤ) : ZMod n) = k • (1 : ZMod n) := by simp
    show φ ((m : ZMod n) * (k : ZMod n)) = f (k : ZMod n)
    rw [h2, mul_smul_comm, mul_one, map_zsmul, map_zsmul, h1]

universe u

lemma selfDual (G : Type u) [AddCommGroup G] [Finite G] : Nonempty (G ≃+ (G →+ QZ)) := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  have d : ∀ i, Nonempty (ZMod (p i ^ e i) ≃+ (ZMod (p i ^ e i) →+ QZ)) :=
    fun i => zmodDual _ (pow_ne_zero _ (hp i).ne_zero)
  let a : (DirectSum ι fun i => ZMod (p i ^ e i)) ≃+ ((i : ι) → ZMod (p i ^ e i)) :=
    (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (p i ^ e i))).toAddEquiv
  let b := AddEquiv.piCongrRight (fun i => Classical.choice (d i))
  let c : ((i : ι) → (ZMod (p i ^ e i) →+ QZ)) ≃+ ((DirectSum ι fun i => ZMod (p i ^ e i)) →+ QZ) :=
    DFinsupp.liftAddHom
  let h : ((DirectSum ι fun i => ZMod (p i ^ e i)) →+ QZ) ≃+ (G →+ QZ) :=
    { toFun := fun x => x.comp f.toAddMonoidHom
      invFun := fun y => y.comp f.symm.toAddMonoidHom
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_add' := fun _ _ => rfl }
  exact ⟨f.trans (a.trans (b.trans (c.trans h)))⟩

def ev (G : Type u) [AddCommGroup G] : G →+ ((G →+ QZ) →+ QZ) :=
  (AddMonoidHom.id (G →+ QZ)).flip

lemma ev_bij (G : Type u) [AddCommGroup G] [Finite G] : Function.Bijective (ev G) := by
  obtain ⟨e⟩ := selfDual G
  have : Finite (G →+ QZ) := Finite.of_equiv _ e.toEquiv
  obtain ⟨e2⟩ := selfDual (G →+ QZ)
  have : Finite ((G →+ QZ) →+ QZ) := Finite.of_equiv _ e2.toEquiv
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨?_, Nat.card_congr (e.toEquiv.trans e2.toEquiv)⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h
  exact hc (DFunLike.congr_fun ha c)

lemma torsFin (A : Type u) [AddCommGroup A] [Module.Finite ℤ A] : Finite (AddCommGroup.torsion A) := by
  have : Module.Finite ℤ (AddCommGroup.torsion A) :=
    inferInstanceAs (Module.Finite ℤ (AddSubgroup.toIntSubmodule (AddCommGroup.torsion A)))
  have : AddGroup.FG (AddCommGroup.torsion A) := Module.Finite.iff_addGroup_fg.1 this
  apply AddCommGroup.finite_of_fg_torsion
  intro x
  have := x.2
  exact AddSubmonoid.isOfFinAddOrder_coe.1 this

lemma tf (A : Type u) [AddCommGroup A] : ∀ x : A ⧸ AddCommGroup.torsion A, ∀ m : ℤ, m ≠ 0 → m • x = 0 → x = 0 := by
  intro x m hm h
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at h
  rw [QuotientAddGroup.eq_zero_iff]
  have h' : IsOfFinAddOrder (m • a) := h
  show IsOfFinAddOrder a
  rw [isOfFinAddOrder_iff_zsmul_eq_zero] at h' ⊢
  obtain ⟨k, hk, hk'⟩ := h'
  exact ⟨k * m, mul_ne_zero hk hm, by rw [mul_smul]; exact hk'⟩

def homEq (A : Type u) [AddCommGroup A] : (A →+ ℤ) ≃+ ((A ⧸ AddCommGroup.torsion A) →+ ℤ) where
  toFun f := QuotientAddGroup.lift _ f (by
    intro x hx
    have h : IsOfFinAddOrder x := hx
    have := f.isOfFinAddOrder h
    rw [isOfFinAddOrder_iff_zsmul_eq_zero] at this
    obtain ⟨k, hk, hk'⟩ := this
    exact (mul_eq_zero.1 (by simpa using hk')).resolve_left hk)
  invFun g := g.comp (QuotientAddGroup.mk' _)
  left_inv f := by ext; rfl
  right_inv g := by
    ext x; rfl
  map_add' f g := by
    ext x; rfl

lemma evZ (A : Type u) [AddCommGroup A] [Module.Finite ℤ A] :
    Function.Bijective ((AddMonoidHom.id ((A ⧸ AddCommGroup.torsion A) →+ ℤ)).flip) := by
  have : IsAddTorsionFree (A ⧸ AddCommGroup.torsion A) := ⟨fun m hm x y h => by
    have := tf A (x - y) (m:ℤ) (by exact_mod_cast hm) (by
      rw [smul_sub, natCast_zsmul, natCast_zsmul, sub_eq_zero]; exact h)
    exact sub_eq_zero.1 this⟩
  have : Module.Finite ℤ (A ⧸ AddCommGroup.torsion A) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' (AddCommGroup.torsion A)).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  have : Module.Free ℤ (A ⧸ AddCommGroup.torsion A) := inferInstance
  let E := Module.evalEquiv ℤ (A ⧸ AddCommGroup.torsion A)
  constructor
  · intro x y h
    apply E.injective
    apply LinearMap.ext
    intro f
    exact DFunLike.congr_fun h f.toAddMonoidHom
  · intro φ
    let ψ : Module.Dual ℤ (Module.Dual ℤ (A ⧸ AddCommGroup.torsion A)) :=
      (φ.comp (AddMonoidHom.mk' (fun f : Module.Dual ℤ (A ⧸ AddCommGroup.torsion A) => f.toAddMonoidHom)
        (fun _ _ => rfl))).toIntLinearMap
    refine ⟨E.symm ψ, ?_⟩
    ext f
    exact Module.apply_evalEquiv_symm_apply ℤ _ f.toIntLinearMap ψ

lemma homTF {B : Type*} [AddCommGroup B] (f : B →+ ℤ) (m : ℤ) (hm : m ≠ 0) (h : m • f = 0) : f = 0 := by
  ext x
  have := DFunLike.congr_fun h x
  simp at this
  simpa using this.resolve_left hm

universe v w
lemma precomp_bij {X : Type v} {Y : Type u} {Z : Type w} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (J : X ≃+ (Y →+ Z)) (hev : Function.Bijective ((AddMonoidHom.id (Y →+ Z)).flip)) :
    Function.Bijective J.toAddMonoidHom.flip := by
  have : ⇑J.toAddMonoidHom.flip = (fun g : (Y →+ Z) →+ Z => g.comp J.toAddMonoidHom) ∘ ⇑((AddMonoidHom.id (Y →+ Z)).flip) := rfl
  rw [this]
  refine Function.Bijective.comp ?_ hev
  constructor
  · intro a b h
    ext y
    have := DFunLike.congr_fun h (J.symm y)
    simpa using this
  · intro g
    refine ⟨g.comp J.symm.toAddMonoidHom, ?_⟩
    ext x; simp

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_252993.main := by
  intro n H C _ _ _ _ hPD hUCT
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _
    exact ⟨selfDual G, ev G, fun _ _ => rfl, ev_bij G⟩
  · intro A _ _
    refine ⟨torsFin A, tf A, ?_, ⟨homEq A⟩⟩
    intro f m hm h
    exact homTF f m hm h
  all_goals
    intro k
    obtain ⟨p⟩ := hPD k
    obtain ⟨q⟩ := hUCT (n - k)
    have e := p.trans q
    have := torsFin (H (n - k - 1))
    obtain ⟨d⟩ := selfDual (AddCommGroup.torsion (H (n - k - 1)))
    have : Finite (AddCommGroup.torsion (H (n - k - 1)) →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) :=
      Finite.of_equiv _ d.toEquiv
    have ht : ∀ x, x ∈ AddCommGroup.torsion (H k) ↔ (e x).1 = 0 := by
      intro x
      show IsOfFinAddOrder x ↔ _
      constructor
      · intro h
        have := ((AddMonoidHom.fst _ _).comp e.toAddMonoidHom).isOfFinAddOrder h
        rw [isOfFinAddOrder_iff_zsmul_eq_zero] at this
        obtain ⟨m, hm, h'⟩ := this
        exact homTF _ m hm h'
      · intro h
        have h2 : IsOfFinAddOrder (e x) := by
          have h3 := (AddMonoidHom.inr (H (n - k) →+ ℤ) (AddCommGroup.torsion (H (n - k - 1)) →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).isOfFinAddOrder (isOfFinAddOrder_of_finite (e x).2)
          have h4 : e x = (0, (e x).2) := Prod.ext h rfl
          rw [h4]; exact h3
        have := e.symm.toAddMonoidHom.isOfFinAddOrder h2
        simpa using this
  · let g : H k →+ (H (n - k) →+ ℤ) := (AddMonoidHom.fst _ _).comp e.toAddMonoidHom
    have gs : Function.Surjective g := fun y => ⟨e.symm (y, 0), by simp [g]⟩
    have hk : AddCommGroup.torsion (H k) = g.ker := by
      ext x; exact ht x
    let J := ((QuotientAddGroup.quotientAddEquivOfEq hk).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g gs)).trans (homEq (H (n - k)))
    exact ⟨J.toAddMonoidHom, J.bijective, precomp_bij J (evZ (H (n - k)))⟩
  · let J : AddCommGroup.torsion (H k) ≃+ (AddCommGroup.torsion (H (n - k - 1)) →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) :=
      { toFun := fun x => (e x.1).2
        invFun := fun y => ⟨e.symm (0, y), (ht _).2 (by simp)⟩
        left_inv := fun x => by
          apply Subtype.ext
          apply e.injective
          rw [e.apply_symm_apply]
          exact Prod.ext ((ht _).1 x.2).symm rfl
        right_inv := fun y => by simp
        map_add' := fun a b => by simp }
    exact ⟨J.toAddMonoidHom, J.bijective, precomp_bij J (ev_bij _)⟩
