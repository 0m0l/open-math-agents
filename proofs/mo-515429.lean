import OMAStatements.S_mo_515429

open OMA.S_mo_515429

namespace OMA.P_mo_515429

/-! ### Section 1: General HEq, Eq.ndrec, VIso, and VBase helper lemmas -/

lemma vhom_ndrec_heq {V : VBase} {α : Type} (F : α → V.Obj) {A : V.Obj}
    {a b : α} (h : a = b) (m : V.Hom A (F a)) :
    HEq (Eq.ndrec (motive := fun k => V.Hom A (F k)) m h) m := by
  cases h; rfl

lemma vhom_ndrec_dom_heq {V : VBase} {α : Type} (F : α → V.Obj) {B : V.Obj}
    {a b : α} (h : a = b) (m : V.Hom (F a) B) :
    HEq (Eq.ndrec (motive := fun k => V.Hom (F k) B) m h) m := by
  cases h; rfl

lemma vcomp_heq {V : VBase} {A₁ A₂ B₁ B₂ C₁ C₂ : V.Obj}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
    {g₁ : V.Hom B₁ C₁} {g₂ : V.Hom B₂ C₂}
    {f₁ : V.Hom A₁ B₁} {f₂ : V.Hom A₂ B₂}
    (hg : HEq g₁ g₂) (hf : HEq f₁ f₂) :
    HEq (V.comp g₁ f₁) (V.comp g₂ f₂) := by
  subst hA; subst hB; subst hC; cases hg; cases hf; rfl

lemma vtensor_heq {V : VBase} {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : V.Obj}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hD : D₁ = D₂)
    {f₁ : V.Hom A₁ B₁} {f₂ : V.Hom A₂ B₂}
    {g₁ : V.Hom C₁ D₁} {g₂ : V.Hom C₂ D₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (V.tensorHom f₁ g₁) (V.tensorHom f₂ g₂) := by
  subst hA; subst hB; subst hC; subst hD; cases hf; cases hg; rfl

lemma vid_heq {V : VBase} {A₁ A₂ : V.Obj} (hA : A₁ = A₂) :
    HEq (V.id A₁) (V.id A₂) := by
  subst hA; rfl

lemma vrunitInv_heq {V : VBase} {A₁ A₂ : V.Obj} (hA : A₁ = A₂) :
    HEq (V.runitInv A₁) (V.runitInv A₂) := by
  subst hA; rfl

lemma vhom_fun2_heq {V : VBase} {Ob : Type}
    {H₁ H₂ K₁ K₂ : Ob → Ob → V.Obj}
    (hH : H₁ = H₂) (hK : K₁ = K₂)
    (m₁ : ∀ x y, V.Hom (H₁ x y) (K₁ x y))
    (m₂ : ∀ x y, V.Hom (H₂ x y) (K₂ x y))
    (h : ∀ x y, HEq (m₁ x y) (m₂ x y)) : HEq m₁ m₂ := by
  subst hH; subst hK
  exact heq_of_eq (funext fun x => funext fun y => eq_of_heq (h x y))

lemma vhom_fun3_heq {V : VBase} {Ob : Type}
    {H₁ H₂ : Ob → Ob → V.Obj} (hH : H₁ = H₂)
    (c₁ : ∀ x y z, V.Hom (V.tensor (H₁ y z) (H₁ x y)) (H₁ x z))
    (c₂ : ∀ x y z, V.Hom (V.tensor (H₂ y z) (H₂ x y)) (H₂ x z))
    (h : ∀ x y z, HEq (c₁ x y z) (c₂ x y z)) : HEq c₁ c₂ := by
  subst hH
  exact heq_of_eq (funext fun x => funext fun y => funext fun z => eq_of_heq (h x y z))

lemma runitInv_nat {V : VBase} {X Y : V.Obj} (f : V.Hom X Y) :
    V.comp (V.runitInv Y) f = V.comp (V.tensorHom f (V.id V.unit)) (V.runitInv X) := by
  calc V.comp (V.runitInv Y) f
      = V.comp (V.runitInv Y) (V.comp f (V.id X)) := by rw [V.comp_id]
    _ = V.comp (V.runitInv Y) (V.comp f (V.comp (V.runit X) (V.runitInv X))) := by
        rw [V.runit_inv_hom]
    _ = V.comp (V.runitInv Y) (V.comp (V.comp f (V.runit X)) (V.runitInv X)) := by
        rw [V.comp_assoc]
    _ = V.comp (V.runitInv Y) (V.comp (V.comp (V.runit Y) (V.tensorHom f (V.id V.unit))) (V.runitInv X)) := by
        rw [V.runit_nat]
    _ = V.comp (V.comp (V.runitInv Y) (V.runit Y)) (V.comp (V.tensorHom f (V.id V.unit)) (V.runitInv X)) := by
        rw [← V.comp_assoc, ← V.comp_assoc, V.comp_assoc (V.comp (V.runitInv Y) (V.runit Y))]
    _ = V.comp (V.tensorHom f (V.id V.unit)) (V.runitInv X) := by
        rw [V.runit_hom_inv, V.id_comp]

lemma assoc_runitInv {V : VBase} (X Y : V.Obj) :
    V.comp (V.assoc X Y V.unit) (V.runitInv (V.tensor X Y)) =
      V.tensorHom (V.id X) (V.runitInv Y) := by
  have h1 : V.comp (V.tensorHom (V.id X) (V.runitInv Y)) (V.runit (V.tensor X Y)) =
      V.assoc X Y V.unit := by
    calc V.comp (V.tensorHom (V.id X) (V.runitInv Y)) (V.runit (V.tensor X Y))
        = V.comp (V.tensorHom (V.id X) (V.runitInv Y))
            (V.comp (V.tensorHom (V.id X) (V.runit Y)) (V.assoc X Y V.unit)) := by
          rw [← V.runit_tensor]
      _ = V.comp (V.tensorHom (V.comp (V.id X) (V.id X)) (V.comp (V.runitInv Y) (V.runit Y)))
            (V.assoc X Y V.unit) := by
          rw [← V.comp_assoc, ← V.tensor_comp]
      _ = V.assoc X Y V.unit := by
          rw [V.id_comp, V.runit_hom_inv, V.tensor_id, V.id_comp]
  calc V.comp (V.assoc X Y V.unit) (V.runitInv (V.tensor X Y))
      = V.comp (V.comp (V.tensorHom (V.id X) (V.runitInv Y)) (V.runit (V.tensor X Y)))
          (V.runitInv (V.tensor X Y)) := by
        rw [h1]
    _ = V.tensorHom (V.id X) (V.runitInv Y) := by
        rw [V.comp_assoc, V.runit_inv_hom, V.comp_id]

lemma runit_tensor_unit {V : VBase} (X : V.Obj) :
    V.runit (V.tensor X V.unit) = V.tensorHom (V.runit X) (V.id V.unit) := by
  have h1 : V.comp (V.runit X) (V.runit (V.tensor X V.unit)) =
      V.comp (V.runit X) (V.tensorHom (V.runit X) (V.id V.unit)) :=
    V.runit_nat (V.runit X)
  calc V.runit (V.tensor X V.unit)
      = V.comp (V.comp (V.runitInv X) (V.runit X)) (V.runit (V.tensor X V.unit)) := by
        rw [V.runit_hom_inv, V.id_comp]
    _ = V.comp (V.runitInv X) (V.comp (V.runit X) (V.runit (V.tensor X V.unit))) := by
        rw [V.comp_assoc]
    _ = V.comp (V.runitInv X) (V.comp (V.runit X) (V.tensorHom (V.runit X) (V.id V.unit))) := by
        rw [h1]
    _ = V.tensorHom (V.runit X) (V.id V.unit) := by
        rw [← V.comp_assoc, V.runit_hom_inv, V.id_comp]

lemma runitInv_tensor_unit {V : VBase} (X : V.Obj) :
    V.runitInv (V.tensor X V.unit) = V.tensorHom (V.runitInv X) (V.id V.unit) := by
  calc V.runitInv (V.tensor X V.unit)
      = V.comp (V.tensorHom (V.comp (V.runitInv X) (V.runit X)) (V.comp (V.id V.unit) (V.id V.unit)))
          (V.runitInv (V.tensor X V.unit)) := by
        rw [V.runit_hom_inv, V.id_comp, V.tensor_id, V.id_comp]
    _ = V.comp (V.tensorHom (V.runitInv X) (V.id V.unit))
          (V.comp (V.tensorHom (V.runit X) (V.id V.unit)) (V.runitInv (V.tensor X V.unit))) := by
        rw [V.tensor_comp, V.comp_assoc]
    _ = V.tensorHom (V.runitInv X) (V.id V.unit) := by
        rw [← runit_tensor_unit, V.runit_inv_hom, V.comp_id]

lemma viso_cancel_left {V : VBase} {X Y Z : V.Obj} (e : VIso V Y Z) {f g : V.Hom X Y}
    (h : V.comp e.hom f = V.comp e.hom g) : f = g := by
  calc f = V.comp (V.comp e.inv e.hom) f := by rw [e.inv_hom, V.id_comp]
    _ = V.comp e.inv (V.comp e.hom f) := V.comp_assoc _ _ _
    _ = V.comp e.inv (V.comp e.hom g) := by rw [h]
    _ = V.comp (V.comp e.inv e.hom) g := (V.comp_assoc _ _ _).symm
    _ = g := by rw [e.inv_hom, V.id_comp]

lemma vcat_ext {V : VBase} {E D : VCat V}
    (hOb : E.Ob = D.Ob)
    (hHom : HEq E.hom D.hom)
    (hId : HEq E.id D.id)
    (hComp : HEq E.comp D.comp) : E = D := by
  cases E; cases D
  dsimp at hOb; subst hOb
  dsimp at hHom hId hComp
  cases hHom; cases hId; cases hComp
  rfl

lemma vfunctor_heq {V : VBase} {E₁ E₂ D₁ D₂ : VCat V}
    (hE : E₁ = E₂) (hD : D₁ = D₂)
    (F₁ : VFunctor E₁ D₁) (F₂ : VFunctor E₂ D₂)
    (hObj : HEq F₁.obj F₂.obj)
    (hMap : HEq F₁.map F₂.map) : HEq F₁ F₂ := by
  subst hE; subst hD
  cases F₁; cases F₂
  dsimp at hObj hMap
  cases hObj; cases hMap
  rfl

lemma indexedVCat_ext {V : VBase} {C : SmallCat} {F₁ F₂ : IndexedVCat V C}
    (hFiber : F₁.fiber = F₂.fiber)
    (hReindex : ∀ c d (f : C.Hom c d), HEq (F₁.reindex f) (F₂.reindex f)) :
    F₁ = F₂ := by
  cases F₁ with | mk fib₁ rein₁ _ _ =>
  cases F₂ with | mk fib₂ rein₂ _ _ =>
  dsimp at hFiber; subst hFiber
  have h : @rein₁ = @rein₂ := by
    funext c d f
    exact eq_of_heq (hReindex c d f)
  subst h
  rfl

/-! ### Section 2: Part 1 - Enriched Grothendieck Construction -/

def grothId {V : VBase} (E : VCat V) (G : VFunctor E E) (hG : G = VFunctor.id E) (x : E.Ob) :
    V.Hom V.unit (E.hom x (G.obj x)) := by
  subst hG; exact E.id x

lemma grothId_heq {V : VBase} (E : VCat V) (G : VFunctor E E) (hG : G = VFunctor.id E) (x : E.Ob) :
    HEq (grothId E G hG x) (E.id x) := by
  subst hG; rfl

lemma grothId_fun_heq {V : VBase} (E : VCat V) (G : VFunctor E E) (hG : G = VFunctor.id E) :
    HEq (grothId E G hG) E.id := by
  subst hG; rfl

def grothComp {V : VBase} (E₁ E₂ E₃ : VCat V)
    (Gf : VFunctor E₂ E₁) (Gg : VFunctor E₃ E₂) (Ggf : VFunctor E₃ E₁)
    (hG : Ggf = VFunctor.comp Gf Gg)
    (x : E₁.Ob) (y : E₂.Ob) (z : E₃.Ob) :
    V.Hom (V.tensor (E₂.hom y (Gg.obj z)) (E₁.hom x (Gf.obj y))) (E₁.hom x (Ggf.obj z)) := by
  subst hG
  exact V.comp (E₁.comp x (Gf.obj y) (Gf.obj (Gg.obj z)))
    (V.tensorHom (Gf.map y (Gg.obj z)) (V.id (E₁.hom x (Gf.obj y))))

lemma grothComp_heq {V : VBase} (E₁ E₂ E₃ : VCat V)
    (Gf : VFunctor E₂ E₁) (Gg : VFunctor E₃ E₂) (Ggf : VFunctor E₃ E₁)
    (hG : Ggf = VFunctor.comp Gf Gg)
    (x : E₁.Ob) (y : E₂.Ob) (z : E₃.Ob) :
    HEq (grothComp E₁ E₂ E₃ Gf Gg Ggf hG x y z)
      (V.comp (E₁.comp x (Gf.obj y) (Gf.obj (Gg.obj z)))
        (V.tensorHom (Gf.map y (Gg.obj z)) (V.id (E₁.hom x (Gf.obj y))))) := by
  subst hG; rfl

def grothCartIso {V : VBase} {D : VCat V} (E : VCat V) (G : VFunctor E E) (hG : G = VFunctor.id E)
    (H : VFunctor D E) (x : E.Ob) (y : D.Ob) :
    VIso V (E.hom x (G.obj (H.obj y))) (E.hom x (H.obj y)) := by
  subst hG
  exact ⟨V.id (E.hom x (H.obj y)), V.id (E.hom x (H.obj y)), V.id_comp _, V.id_comp _⟩

lemma grothCartIso_hom_heq {V : VBase} {D : VCat V} (E : VCat V) (G : VFunctor E E)
    (hG : G = VFunctor.id E) (H : VFunctor D E) (x : E.Ob) (y : D.Ob) :
    HEq (grothCartIso E G hG H x y).hom (V.id (E.hom x (H.obj y))) := by
  subst hG; rfl

lemma grothCartIso_inv_heq {V : VBase} {D : VCat V} (E : VCat V) (G : VFunctor E E)
    (hG : G = VFunctor.id E) (H : VFunctor D E) (x : E.Ob) (y : D.Ob) :
    HEq (grothCartIso E G hG H x y).inv (V.id (E.hom x (H.obj y))) := by
  subst hG; rfl

lemma groth_id_comp {V : VBase} {C : SmallCat} (F : IndexedVCat V C)
    {a b : C.Obj} (f : C.Hom a b) (x : (F.fiber a).Ob) (y : (F.fiber b).Ob) :
    V.comp (grothComp (F.fiber a) (F.fiber b) (F.fiber b)
        (F.reindex f) (F.reindex (C.id b)) (F.reindex (C.comp (C.id b) f))
        (F.reindex_comp (C.id b) f) x y y)
      (V.tensorHom (grothId (F.fiber b) (F.reindex (C.id b)) (F.reindex_id b) y)
        (V.id ((F.fiber a).hom x ((F.reindex f).obj y)))) =
    Eq.ndrec
      (motive := fun h =>
        V.Hom (V.tensor V.unit ((F.fiber a).hom x ((F.reindex f).obj y)))
          ((F.fiber a).hom x ((F.reindex h).obj y)))
      (V.lunit ((F.fiber a).hom x ((F.reindex f).obj y))) (C.id_comp f).symm := by
  have hid : (F.reindex (C.id b)).obj y = y := by rw [F.reindex_id b]; rfl
  have hhomid : (F.fiber b).hom y ((F.reindex (C.id b)).obj y) = (F.fiber b).hom y y := by rw [hid]
  have hf_id : (F.reindex f).obj ((F.reindex (C.id b)).obj y) = (F.reindex f).obj y := by rw [hid]
  have hgf : (F.reindex (C.comp (C.id b) f)).obj y = (F.reindex f).obj y := by rw [C.id_comp f]
  have hhom_gf : (F.fiber a).hom x ((F.reindex (C.comp (C.id b) f)).obj y) =
      (F.fiber a).hom x ((F.reindex f).obj y) := by rw [hgf]
  have hhom_f_id : (F.fiber a).hom ((F.reindex f).obj y) ((F.reindex f).obj ((F.reindex (C.id b)).obj y)) =
      (F.fiber a).hom ((F.reindex f).obj y) ((F.reindex f).obj y) := by rw [hid]
  have hmap_f : HEq ((F.reindex f).map y ((F.reindex (C.id b)).obj y)) ((F.reindex f).map y y) := by
    rw [hid]
  have hcomp_f : HEq ((F.fiber a).comp x ((F.reindex f).obj y) ((F.reindex f).obj ((F.reindex (C.id b)).obj y)))
      ((F.fiber a).comp x ((F.reindex f).obj y) ((F.reindex f).obj y)) := by
    rw [hid]
  apply eq_of_heq
  have h1 : HEq
      (V.comp (grothComp (F.fiber a) (F.fiber b) (F.fiber b)
          (F.reindex f) (F.reindex (C.id b)) (F.reindex (C.comp (C.id b) f))
          (F.reindex_comp (C.id b) f) x y y)
        (V.tensorHom (grothId (F.fiber b) (F.reindex (C.id b)) (F.reindex_id b) y)
          (V.id ((F.fiber a).hom x ((F.reindex f).obj y)))))
      (V.comp
        (V.comp ((F.fiber a).comp x ((F.reindex f).obj y) ((F.reindex f).obj y))
          (V.tensorHom ((F.reindex f).map y y) (V.id ((F.fiber a).hom x ((F.reindex f).obj y)))))
        (V.tensorHom ((F.fiber b).id y) (V.id ((F.fiber a).hom x ((F.reindex f).obj y))))) := by
    refine vcomp_heq rfl (by rw [hhomid]) hhom_gf ?_ ?_
    · refine (grothComp_heq (F.fiber a) (F.fiber b) (F.fiber b)
          (F.reindex f) (F.reindex (C.id b)) (F.reindex (C.comp (C.id b) f))
          (F.reindex_comp (C.id b) f) x y y).trans ?_
      exact vcomp_heq (by rw [hhomid]) (by rw [hhom_f_id]) (by rw [hf_id])
        hcomp_f (vtensor_heq hhomid hhom_f_id rfl rfl hmap_f (HEq.refl _))
    · exact vtensor_heq rfl hhomid rfl rfl
        (grothId_heq (F.fiber b) (F.reindex (C.id b)) (F.reindex_id b) y)
        (HEq.refl (V.id ((F.fiber a).hom x ((F.reindex f).obj y))))
  have h2 :
      V.comp
        (V.comp ((F.fiber a).comp x ((F.reindex f).obj y) ((F.reindex f).obj y))
          (V.tensorHom ((F.reindex f).map y y) (V.id ((F.fiber a).hom x ((F.reindex f).obj y)))))
        (V.tensorHom ((F.fiber b).id y) (V.id ((F.fiber a).hom x ((F.reindex f).obj y)))) =
      V.lunit ((F.fiber a).hom x ((F.reindex f).obj y)) := by
    rw [V.comp_assoc, ← V.tensor_comp, (F.reindex f).map_id y, V.id_comp, (F.fiber a).id_comp]
  have h3 := vhom_ndrec_heq (fun h => (F.fiber a).hom x ((F.reindex h).obj y)) (C.id_comp f).symm
    (V.lunit ((F.fiber a).hom x ((F.reindex f).obj y)))
  exact h1.trans ((heq_of_eq h2).trans h3.symm)

lemma groth_comp_id {V : VBase} {C : SmallCat} (F : IndexedVCat V C)
    {a b : C.Obj} (f : C.Hom a b) (x : (F.fiber a).Ob) (y : (F.fiber b).Ob) :
    V.comp (grothComp (F.fiber a) (F.fiber a) (F.fiber b)
        (F.reindex (C.id a)) (F.reindex f) (F.reindex (C.comp f (C.id a)))
        (F.reindex_comp f (C.id a)) x x y)
      (V.tensorHom (V.id ((F.fiber a).hom x ((F.reindex f).obj y)))
        (grothId (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) x)) =
    Eq.ndrec
      (motive := fun h =>
        V.Hom (V.tensor ((F.fiber a).hom x ((F.reindex f).obj y)) V.unit)
          ((F.fiber a).hom x ((F.reindex h).obj y)))
      (V.runit ((F.fiber a).hom x ((F.reindex f).obj y))) (C.comp_id f).symm := by
  have hid : (F.reindex (C.id a)).obj x = x := by rw [F.reindex_id a]; rfl
  have hidy : (F.reindex (C.id a)).obj ((F.reindex f).obj y) = (F.reindex f).obj y := by
    rw [F.reindex_id a]; rfl
  have hhomid : (F.fiber a).hom x ((F.reindex (C.id a)).obj x) = (F.fiber a).hom x x := by rw [hid]
  have hhom2 : (F.fiber a).hom ((F.reindex (C.id a)).obj x) ((F.reindex (C.id a)).obj ((F.reindex f).obj y)) =
      (F.fiber a).hom x ((F.reindex f).obj y) := by rw [hid, hidy]
  have hhom3 : (F.fiber a).hom x ((F.reindex (C.comp f (C.id a))).obj y) =
      (F.fiber a).hom x ((F.reindex f).obj y) := by rw [C.comp_id f]
  have hmap : HEq ((F.reindex (C.id a)).map x ((F.reindex f).obj y))
      (V.id ((F.fiber a).hom x ((F.reindex f).obj y))) := by
    rw [F.reindex_id a]; rfl
  have hcomp_a : HEq ((F.fiber a).comp x ((F.reindex (C.id a)).obj x) ((F.reindex (C.id a)).obj ((F.reindex f).obj y)))
      ((F.fiber a).comp x x ((F.reindex f).obj y)) := by
    rw [hid, hidy]
  apply eq_of_heq
  have h1 : HEq
      (V.comp (grothComp (F.fiber a) (F.fiber a) (F.fiber b)
          (F.reindex (C.id a)) (F.reindex f) (F.reindex (C.comp f (C.id a)))
          (F.reindex_comp f (C.id a)) x x y)
        (V.tensorHom (V.id ((F.fiber a).hom x ((F.reindex f).obj y)))
          (grothId (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) x)))
      (V.comp
        (V.comp ((F.fiber a).comp x x ((F.reindex f).obj y))
          (V.tensorHom (V.id ((F.fiber a).hom x ((F.reindex f).obj y))) (V.id ((F.fiber a).hom x x))))
        (V.tensorHom (V.id ((F.fiber a).hom x ((F.reindex f).obj y))) ((F.fiber a).id x))) := by
    refine vcomp_heq rfl (by rw [hhomid]) hhom3 ?_ ?_
    · refine (grothComp_heq (F.fiber a) (F.fiber a) (F.fiber b)
          (F.reindex (C.id a)) (F.reindex f) (F.reindex (C.comp f (C.id a)))
          (F.reindex_comp f (C.id a)) x x y).trans ?_
      exact vcomp_heq (by rw [hhomid]) (by rw [hhom2, hhomid]) (by rw [hidy])
        hcomp_a (vtensor_heq rfl hhom2 hhomid hhomid hmap (vid_heq hhomid))
    · exact vtensor_heq rfl rfl rfl hhomid (HEq.refl _) (grothId_heq _ _ _ x)
  have h2 :
      V.comp
        (V.comp ((F.fiber a).comp x x ((F.reindex f).obj y))
          (V.tensorHom (V.id ((F.fiber a).hom x ((F.reindex f).obj y))) (V.id ((F.fiber a).hom x x))))
        (V.tensorHom (V.id ((F.fiber a).hom x ((F.reindex f).obj y))) ((F.fiber a).id x)) =
      V.runit ((F.fiber a).hom x ((F.reindex f).obj y)) := by
    rw [V.tensor_id, V.comp_id, (F.fiber a).comp_id]
  have h3 := vhom_ndrec_heq (fun h => (F.fiber a).hom x ((F.reindex h).obj y)) (C.comp_id f).symm
    (V.runit ((F.fiber a).hom x ((F.reindex f).obj y)))
  exact h1.trans ((heq_of_eq h2).trans h3.symm)

lemma groth_comp_assoc {V : VBase} {C : SmallCat} (F : IndexedVCat V C)
    {a b c d : C.Obj} (h : C.Hom c d) (g : C.Hom b c) (f : C.Hom a b)
    (w : (F.fiber a).Ob) (x : (F.fiber b).Ob) (y : (F.fiber c).Ob) (z : (F.fiber d).Ob) :
    V.comp
      (V.comp
        (grothComp (F.fiber a) (F.fiber c) (F.fiber d)
          (F.reindex (C.comp g f)) (F.reindex h) (F.reindex (C.comp h (C.comp g f)))
          (F.reindex_comp h (C.comp g f)) w y z)
        (V.tensorHom (V.id ((F.fiber c).hom y ((F.reindex h).obj z)))
          (grothComp (F.fiber a) (F.fiber b) (F.fiber c)
            (F.reindex f) (F.reindex g) (F.reindex (C.comp g f))
            (F.reindex_comp g f) w x y)))
      (V.assoc ((F.fiber c).hom y ((F.reindex h).obj z))
        ((F.fiber b).hom x ((F.reindex g).obj y))
        ((F.fiber a).hom w ((F.reindex f).obj x))) =
    Eq.ndrec
      (motive := fun k =>
        V.Hom
          (V.tensor (V.tensor ((F.fiber c).hom y ((F.reindex h).obj z))
            ((F.fiber b).hom x ((F.reindex g).obj y)))
            ((F.fiber a).hom w ((F.reindex f).obj x)))
          ((F.fiber a).hom w ((F.reindex k).obj z)))
      (V.comp
        (grothComp (F.fiber a) (F.fiber b) (F.fiber d)
          (F.reindex f) (F.reindex (C.comp h g)) (F.reindex (C.comp (C.comp h g) f))
          (F.reindex_comp (C.comp h g) f) w x z)
        (V.tensorHom
          (grothComp (F.fiber b) (F.fiber c) (F.fiber d)
            (F.reindex g) (F.reindex h) (F.reindex (C.comp h g))
            (F.reindex_comp h g) x y z)
          (V.id ((F.fiber a).hom w ((F.reindex f).obj x)))))
      (C.comp_assoc h g f) := by
  let fx := (F.reindex f).obj x
  let gy := (F.reindex g).obj y
  let hz := (F.reindex h).obj z
  let fgy := (F.reindex f).obj gy
  let ghz := (F.reindex g).obj hz
  let fghz := (F.reindex f).obj ghz
  have hgf : (F.reindex (C.comp g f)).obj y = fgy := by rw [F.reindex_comp]; rfl
  have hgfz : (F.reindex (C.comp g f)).obj hz = fghz := by rw [F.reindex_comp]; rfl
  have hhg : (F.reindex (C.comp h g)).obj z = ghz := by rw [F.reindex_comp]; rfl
  have hhgf : (F.reindex (C.comp (C.comp h g) f)).obj z = fghz := by
    rw [F.reindex_comp, F.reindex_comp]; rfl
  have hh_gf : (F.reindex (C.comp h (C.comp g f))).obj z = fghz := by
    rw [F.reindex_comp, F.reindex_comp]; rfl
  have hmap_gf : HEq ((F.reindex (C.comp g f)).map y hz)
      (V.comp ((F.reindex f).map gy ghz) ((F.reindex g).map y hz)) := by
    rw [F.reindex_comp]; rfl
  have hcomp_gf : HEq ((F.fiber a).comp w ((F.reindex (C.comp g f)).obj y) ((F.reindex (C.comp g f)).obj hz))
      ((F.fiber a).comp w fgy fghz) := by
    rw [hgf, hgfz]
  have hmap_f_hg : HEq ((F.reindex f).map x ((F.reindex (C.comp h g)).obj z))
      ((F.reindex f).map x ghz) := by
    rw [hhg]
  have hcomp_fhg : HEq ((F.fiber a).comp w fx ((F.reindex f).obj ((F.reindex (C.comp h g)).obj z)))
      ((F.fiber a).comp w fx fghz) := by
    rw [hhg]
  apply eq_of_heq
  have hL1 : HEq
      (V.comp
        (V.comp
          (grothComp (F.fiber a) (F.fiber c) (F.fiber d)
            (F.reindex (C.comp g f)) (F.reindex h) (F.reindex (C.comp h (C.comp g f)))
            (F.reindex_comp h (C.comp g f)) w y z)
          (V.tensorHom (V.id ((F.fiber c).hom y hz))
            (grothComp (F.fiber a) (F.fiber b) (F.fiber c)
              (F.reindex f) (F.reindex g) (F.reindex (C.comp g f))
              (F.reindex_comp g f) w x y)))
        (V.assoc ((F.fiber c).hom y hz) ((F.fiber b).hom x gy) ((F.fiber a).hom w fx)))
      (V.comp
        (V.comp
          (V.comp ((F.fiber a).comp w fgy fghz)
            (V.tensorHom (V.comp ((F.reindex f).map gy ghz) ((F.reindex g).map y hz))
              (V.id ((F.fiber a).hom w fgy))))
          (V.tensorHom (V.id ((F.fiber c).hom y hz))
            (V.comp ((F.fiber a).comp w fx fgy)
              (V.tensorHom ((F.reindex f).map x gy) (V.id ((F.fiber a).hom w fx))))))
        (V.assoc ((F.fiber c).hom y hz) ((F.fiber b).hom x gy) ((F.fiber a).hom w fx))) := by
    refine vcomp_heq rfl rfl (by rw [hh_gf]) ?_ (HEq.refl _)
    refine vcomp_heq rfl (by rw [hgf]) (by rw [hh_gf]) ?_ ?_
    · refine (grothComp_heq _ _ _ _ _ _ _ w y z).trans ?_
      refine vcomp_heq (by rw [hgf]) (by rw [hgf, hgfz]) (by rw [hgfz])
        hcomp_gf (vtensor_heq rfl (by rw [hgf, hgfz]) (by rw [hgf]) (by rw [hgf])
          hmap_gf (vid_heq (by rw [hgf])))
    · refine vtensor_heq rfl rfl rfl (by rw [hgf]) (HEq.refl _) ?_
      exact grothComp_heq _ _ _ _ _ _ _ w x y
  have hEq :
      V.comp
        (V.comp
          (V.comp ((F.fiber a).comp w fgy fghz)
            (V.tensorHom (V.comp ((F.reindex f).map gy ghz) ((F.reindex g).map y hz))
              (V.id ((F.fiber a).hom w fgy))))
          (V.tensorHom (V.id ((F.fiber c).hom y hz))
            (V.comp ((F.fiber a).comp w fx fgy)
              (V.tensorHom ((F.reindex f).map x gy) (V.id ((F.fiber a).hom w fx))))))
        (V.assoc ((F.fiber c).hom y hz) ((F.fiber b).hom x gy) ((F.fiber a).hom w fx)) =
      V.comp
        (V.comp ((F.fiber a).comp w fx fghz)
          (V.tensorHom ((F.reindex f).map x ghz) (V.id ((F.fiber a).hom w fx))))
        (V.tensorHom
          (V.comp ((F.fiber b).comp x gy ghz)
            (V.tensorHom ((F.reindex g).map y hz) (V.id ((F.fiber b).hom x gy))))
          (V.id ((F.fiber a).hom w fx))) := by
    have hA : V.comp
        (V.tensorHom (V.comp ((F.reindex f).map gy ghz) ((F.reindex g).map y hz))
          (V.id ((F.fiber a).hom w fgy)))
        (V.tensorHom (V.id ((F.fiber c).hom y hz))
          (V.comp ((F.fiber a).comp w fx fgy)
            (V.tensorHom ((F.reindex f).map x gy) (V.id ((F.fiber a).hom w fx))))) =
        V.comp
          (V.tensorHom (V.id ((F.fiber a).hom fgy fghz)) ((F.fiber a).comp w fx fgy))
          (V.tensorHom (V.comp ((F.reindex f).map gy ghz) ((F.reindex g).map y hz))
            (V.tensorHom ((F.reindex f).map x gy) (V.id ((F.fiber a).hom w fx)))) := by
      rw [← V.tensor_comp, ← V.tensor_comp, V.comp_id, V.id_comp, V.id_comp]
    rw [V.comp_assoc ((F.fiber a).comp w fgy fghz), hA]
    rw [← V.comp_assoc ((F.fiber a).comp w fgy fghz), V.comp_assoc _ _ (V.assoc _ _ _)]
    rw [V.assoc_nat]
    rw [← V.comp_assoc _ (V.assoc _ _ _)]
    rw [(F.fiber a).comp_assoc]
    rw [V.comp_assoc ((F.fiber a).comp w fx fghz)]
    rw [← V.tensor_comp, V.comp_id]
    have hB : V.comp ((F.fiber a).comp fx fgy fghz)
        (V.tensorHom (V.comp ((F.reindex f).map gy ghz) ((F.reindex g).map y hz))
          ((F.reindex f).map x gy)) =
        V.comp ((F.reindex f).map x ghz)
          (V.comp ((F.fiber b).comp x gy ghz)
            (V.tensorHom ((F.reindex g).map y hz) (V.id ((F.fiber b).hom x gy)))) := by
      calc V.comp ((F.fiber a).comp fx fgy fghz)
            (V.tensorHom (V.comp ((F.reindex f).map gy ghz) ((F.reindex g).map y hz))
              ((F.reindex f).map x gy))
          = V.comp ((F.fiber a).comp fx fgy fghz)
              (V.comp (V.tensorHom ((F.reindex f).map gy ghz) ((F.reindex f).map x gy))
                (V.tensorHom ((F.reindex g).map y hz) (V.id ((F.fiber b).hom x gy)))) := by
            rw [← V.tensor_comp, V.comp_id]
        _ = V.comp (V.comp ((F.fiber a).comp fx fgy fghz)
              (V.tensorHom ((F.reindex f).map gy ghz) ((F.reindex f).map x gy)))
              (V.tensorHom ((F.reindex g).map y hz) (V.id ((F.fiber b).hom x gy))) := by
            rw [← V.comp_assoc]
        _ = V.comp (V.comp ((F.reindex f).map x ghz) ((F.fiber b).comp x gy ghz))
              (V.tensorHom ((F.reindex g).map y hz) (V.id ((F.fiber b).hom x gy))) := by
            rw [← (F.reindex f).map_comp x gy ghz]
        _ = V.comp ((F.reindex f).map x ghz)
              (V.comp ((F.fiber b).comp x gy ghz)
                (V.tensorHom ((F.reindex g).map y hz) (V.id ((F.fiber b).hom x gy)))) := by
            rw [V.comp_assoc]
    rw [hB, V.comp_assoc ((F.fiber a).comp w fx fghz), ← V.tensor_comp, V.comp_id]
  have hR1 : HEq
      (V.comp
        (grothComp (F.fiber a) (F.fiber b) (F.fiber d)
          (F.reindex f) (F.reindex (C.comp h g)) (F.reindex (C.comp (C.comp h g) f))
          (F.reindex_comp (C.comp h g) f) w x z)
        (V.tensorHom
          (grothComp (F.fiber b) (F.fiber c) (F.fiber d)
            (F.reindex g) (F.reindex h) (F.reindex (C.comp h g))
            (F.reindex_comp h g) x y z)
          (V.id ((F.fiber a).hom w fx))))
      (V.comp
        (V.comp ((F.fiber a).comp w fx fghz)
          (V.tensorHom ((F.reindex f).map x ghz) (V.id ((F.fiber a).hom w fx))))
        (V.tensorHom
          (V.comp ((F.fiber b).comp x gy ghz)
            (V.tensorHom ((F.reindex g).map y hz) (V.id ((F.fiber b).hom x gy))))
          (V.id ((F.fiber a).hom w fx)))) := by
    refine vcomp_heq rfl (by rw [hhg]) (by rw [hhgf]) ?_ ?_
    · refine (grothComp_heq _ _ _ _ _ _ _ w x z).trans ?_
      exact vcomp_heq (by rw [hhg]) (by rw [hhg]) (by rw [hhg])
        hcomp_fhg (vtensor_heq (by rw [hhg]) (by rw [hhg]) rfl rfl hmap_f_hg (HEq.refl _))
    · apply vtensor_heq
      · rfl
      · rw [hhg]
      · rfl
      · rfl
      · exact grothComp_heq (F.fiber b) (F.fiber c) (F.fiber d)
          (F.reindex g) (F.reindex h) (F.reindex (C.comp h g))
          (F.reindex_comp h g) x y z
      · exact HEq.rfl
  have hR2 := vhom_ndrec_heq (fun k => (F.fiber a).hom w ((F.reindex k).obj z)) (C.comp_assoc h g f)
    (V.comp
      (grothComp (F.fiber a) (F.fiber b) (F.fiber d)
        (F.reindex f) (F.reindex (C.comp h g)) (F.reindex (C.comp (C.comp h g) f))
        (F.reindex_comp (C.comp h g) f) w x z)
      (V.tensorHom
        (grothComp (F.fiber b) (F.fiber c) (F.fiber d)
          (F.reindex g) (F.reindex h) (F.reindex (C.comp h g))
          (F.reindex_comp h g) x y z)
        (V.id ((F.fiber a).hom w fx))))
  exact hL1.trans ((heq_of_eq hEq).trans (hR1.symm.trans hR2.symm))

lemma groth_cartIso_comp {V : VBase} {C : SmallCat} (F : IndexedVCat V C)
    {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (x : (F.fiber a).Ob) (y : (F.fiber b).Ob) (z : (F.fiber c).Ob) :
    V.comp
      (grothComp (F.fiber a) (F.fiber b) (F.fiber c)
        (F.reindex f) (F.reindex g) (F.reindex (C.comp g f))
        (F.reindex_comp g f) x y z)
      (V.tensorHom
        (grothCartIso (F.fiber b) (F.reindex (C.id b)) (F.reindex_id b) (F.reindex g) y z).hom
        (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) x y).hom) =
    V.comp
      (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex (C.comp g f)) x z).hom
      (Eq.ndrec
        (motive := fun w =>
          V.Hom
            (V.tensor ((F.fiber b).hom y ((F.reindex (C.id b)).obj ((F.reindex g).obj z)))
              ((F.fiber a).hom x ((F.reindex (C.id a)).obj ((F.reindex f).obj y))))
            ((F.fiber a).hom x ((F.reindex (C.id a)).obj w)))
        (V.comp
          (Eq.ndrec
            (motive := fun h =>
              V.Hom
                (V.tensor
                  ((F.fiber a).hom ((F.reindex f).obj y)
                    ((F.reindex (C.id a)).obj ((F.reindex f).obj ((F.reindex g).obj z))))
                  ((F.fiber a).hom x ((F.reindex (C.id a)).obj ((F.reindex f).obj y))))
                ((F.fiber a).hom x ((F.reindex h).obj ((F.reindex f).obj ((F.reindex g).obj z)))))
            (grothComp (F.fiber a) (F.fiber a) (F.fiber a)
              (F.reindex (C.id a)) (F.reindex (C.id a)) (F.reindex (C.comp (C.id a) (C.id a)))
              (F.reindex_comp (C.id a) (C.id a)) x ((F.reindex f).obj y)
              ((F.reindex f).obj ((F.reindex g).obj z)))
            (C.id_comp (C.id a)))
          (V.tensorHom
            (V.comp
              (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f)
                ((F.reindex f).obj y) ((F.reindex g).obj z)).inv
              (V.comp
                (Eq.ndrec
                  (motive := fun h =>
                    V.Hom
                      (V.tensor ((F.fiber b).hom y ((F.reindex (C.id b)).obj ((F.reindex g).obj z)))
                        ((F.fiber a).hom ((F.reindex f).obj y) ((F.reindex f).obj y)))
                      ((F.fiber a).hom ((F.reindex f).obj y) ((F.reindex h).obj ((F.reindex g).obj z))))
                  (grothComp (F.fiber a) (F.fiber b) (F.fiber b)
                    (F.reindex f) (F.reindex (C.id b)) (F.reindex (C.comp (C.id b) f))
                    (F.reindex_comp (C.id b) f) ((F.reindex f).obj y) y ((F.reindex g).obj z))
                  (C.id_comp f))
                (V.comp
                  (V.tensorHom
                    (V.id ((F.fiber b).hom y ((F.reindex (C.id b)).obj ((F.reindex g).obj z))))
                    (V.comp
                      (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f)
                        ((F.reindex f).obj y) y).hom
                      (grothId (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) ((F.reindex f).obj y))))
                  (V.runitInv ((F.fiber b).hom y ((F.reindex (C.id b)).obj ((F.reindex g).obj z)))))))
            (V.id ((F.fiber a).hom x ((F.reindex (C.id a)).obj ((F.reindex f).obj y))))))
        (by rw [F.reindex_comp]; rfl : (F.reindex (C.comp g f)).obj z = (F.reindex f).obj ((F.reindex g).obj z)).symm) := by
  let fy := (F.reindex f).obj y
  let gz := (F.reindex g).obj z
  let fgz := (F.reindex f).obj gz
  have hid_fy : (F.reindex (C.id a)).obj fy = fy := by rw [F.reindex_id a]; rfl
  have hid_gz : (F.reindex (C.id b)).obj gz = gz := by rw [F.reindex_id b]; rfl
  have hid_fgz : (F.reindex (C.id a)).obj fgz = fgz := by rw [F.reindex_id a]; rfl
  have hgfz : (F.reindex (C.comp g f)).obj z = fgz := by rw [F.reindex_comp]; rfl
  have hid_gfz : (F.reindex (C.id a)).obj ((F.reindex (C.comp g f)).obj z) = fgz := by
    rw [hgfz, hid_fgz]
  have hid_hom_a : (F.fiber a).hom x ((F.reindex (C.id a)).obj fy) = (F.fiber a).hom x fy := by rw [hid_fy]
  have hid_hom_b : (F.fiber b).hom y ((F.reindex (C.id b)).obj gz) = (F.fiber b).hom y gz := by rw [hid_gz]
  have hid_hom_aa : (F.fiber a).hom fy ((F.reindex (C.id a)).obj fy) = (F.fiber a).hom fy fy := by rw [hid_fy]
  have hid_hom_af : (F.fiber a).hom fy ((F.reindex (C.id a)).obj fgz) = (F.fiber a).hom fy fgz := by rw [hid_fgz]
  have hid_hom_gf : (F.fiber a).hom x ((F.reindex (C.id a)).obj ((F.reindex (C.comp g f)).obj z)) =
      (F.fiber a).hom x fgz := by rw [hid_gfz]
  have hid_hom_xf : (F.fiber a).hom x ((F.reindex (C.id a)).obj fgz) = (F.fiber a).hom x fgz := by rw [hid_fgz]
  have hid_hom_ff : (F.fiber a).hom fy ((F.reindex (C.id a)).obj fgz) = (F.fiber a).hom fy fgz := by rw [hid_fgz]
  have hmap_a : HEq ((F.reindex (C.id a)).map fy fgz) (V.id ((F.fiber a).hom fy fgz)) := by
    rw [F.reindex_id a]; rfl
  have hmap_f_id : HEq ((F.reindex f).map y ((F.reindex (C.id b)).obj gz)) ((F.reindex f).map y gz) := by
    rw [hid_gz]
  have hcomp_f_id : HEq ((F.fiber a).comp fy fy ((F.reindex f).obj ((F.reindex (C.id b)).obj gz)))
      ((F.fiber a).comp fy fy fgz) := by
    rw [hid_gz]
  have hf_id_gz : (F.reindex f).obj ((F.reindex (C.id b)).obj gz) = fgz := by rw [hid_gz]
  let target := V.comp ((F.fiber a).comp x fy fgz)
    (V.tensorHom ((F.reindex f).map y gz) (V.id ((F.fiber a).hom x fy)))
  apply eq_of_heq
  have hLHS : HEq
      (V.comp
        (grothComp (F.fiber a) (F.fiber b) (F.fiber c)
          (F.reindex f) (F.reindex g) (F.reindex (C.comp g f))
          (F.reindex_comp g f) x y z)
        (V.tensorHom
          (grothCartIso (F.fiber b) (F.reindex (C.id b)) (F.reindex_id b) (F.reindex g) y z).hom
          (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) x y).hom))
      target := by
    have hcomp1 : HEq
        (grothComp (F.fiber a) (F.fiber b) (F.fiber c)
          (F.reindex f) (F.reindex g) (F.reindex (C.comp g f))
          (F.reindex_comp g f) x y z)
        target := by
      refine (grothComp_heq _ _ _ _ _ _ _ x y z).trans ?_
      exact HEq.rfl
    have htensor1 : HEq
        (V.tensorHom
          (grothCartIso (F.fiber b) (F.reindex (C.id b)) (F.reindex_id b) (F.reindex g) y z).hom
          (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) x y).hom)
        (V.id (V.tensor ((F.fiber b).hom y gz) ((F.fiber a).hom x fy))) := by
      rw [← V.tensor_id]
      exact vtensor_heq hid_hom_b rfl hid_hom_a rfl
        (grothCartIso_hom_heq (F.fiber b) (F.reindex (C.id b)) (F.reindex_id b) (F.reindex g) y z)
        (grothCartIso_hom_heq (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) x y)
    have hc1 := vcomp_heq (by rw [hid_hom_b, hid_hom_a]) rfl (by rw [hgfz]) hcomp1 htensor1
    refine hc1.trans ?_
    exact heq_of_eq (V.comp_id target)
  have hInner : HEq
      (V.comp
        (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) fy gz).inv
        (V.comp
          (Eq.ndrec
            (motive := fun h =>
              V.Hom (V.tensor ((F.fiber b).hom y ((F.reindex (C.id b)).obj gz)) ((F.fiber a).hom fy fy))
                ((F.fiber a).hom fy ((F.reindex h).obj gz)))
            (grothComp (F.fiber a) (F.fiber b) (F.fiber b)
              (F.reindex f) (F.reindex (C.id b)) (F.reindex (C.comp (C.id b) f))
              (F.reindex_comp (C.id b) f) fy y gz)
            (C.id_comp f))
          (V.comp
            (V.tensorHom (V.id ((F.fiber b).hom y ((F.reindex (C.id b)).obj gz)))
              (V.comp
                (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) fy y).hom
                (grothId (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) fy)))
            (V.runitInv ((F.fiber b).hom y ((F.reindex (C.id b)).obj gz))))))
      ((F.reindex f).map y gz) := by
    have hMid : HEq
        (V.comp
          (Eq.ndrec
            (motive := fun h =>
              V.Hom (V.tensor ((F.fiber b).hom y ((F.reindex (C.id b)).obj gz)) ((F.fiber a).hom fy fy))
                ((F.fiber a).hom fy ((F.reindex h).obj gz)))
            (grothComp (F.fiber a) (F.fiber b) (F.fiber b)
              (F.reindex f) (F.reindex (C.id b)) (F.reindex (C.comp (C.id b) f))
              (F.reindex_comp (C.id b) f) fy y gz)
            (C.id_comp f))
          (V.comp
            (V.tensorHom (V.id ((F.fiber b).hom y ((F.reindex (C.id b)).obj gz)))
              (V.comp
                (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) fy y).hom
                (grothId (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) fy)))
            (V.runitInv ((F.fiber b).hom y ((F.reindex (C.id b)).obj gz)))))
        (V.comp
          (V.comp ((F.fiber a).comp fy fy fgz)
            (V.tensorHom ((F.reindex f).map y gz) (V.id ((F.fiber a).hom fy fy))))
          (V.comp
            (V.tensorHom (V.id ((F.fiber b).hom y gz)) ((F.fiber a).id fy))
            (V.runitInv ((F.fiber b).hom y gz)))) := by
      refine vcomp_heq hid_hom_b (by rw [hid_hom_b]) rfl ?_ ?_
      · refine (vhom_ndrec_heq (fun h => (F.fiber a).hom fy ((F.reindex h).obj gz)) (C.id_comp f) _).trans ?_
        refine (grothComp_heq _ _ _ _ _ _ _ fy y gz).trans ?_
        exact vcomp_heq (by rw [hid_hom_b]) (by rw [hf_id_gz]) (by rw [hf_id_gz])
          hcomp_f_id (vtensor_heq hid_hom_b (by rw [hf_id_gz]) rfl rfl hmap_f_id (HEq.refl _))
      · refine vcomp_heq hid_hom_b (by rw [hid_hom_b]) (by rw [hid_hom_b]) ?_ (vrunitInv_heq hid_hom_b)
        refine vtensor_heq hid_hom_b hid_hom_b rfl rfl (vid_heq hid_hom_b) ?_
        have hid_u : HEq
            (V.comp
              (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) fy y).hom
              (grothId (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) fy))
            ((F.fiber a).id fy) := by
          have hc := vcomp_heq rfl hid_hom_aa rfl
            (grothCartIso_hom_heq (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) fy y)
            (grothId_heq (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) fy)
          refine hc.trans ?_
          exact heq_of_eq (V.id_comp _)
        exact hid_u
    have hMidSimp :
        V.comp
          (V.comp ((F.fiber a).comp fy fy fgz)
            (V.tensorHom ((F.reindex f).map y gz) (V.id ((F.fiber a).hom fy fy))))
          (V.comp
            (V.tensorHom (V.id ((F.fiber b).hom y gz)) ((F.fiber a).id fy))
            (V.runitInv ((F.fiber b).hom y gz))) =
        ((F.reindex f).map y gz) := by
      calc V.comp
            (V.comp ((F.fiber a).comp fy fy fgz)
              (V.tensorHom ((F.reindex f).map y gz) (V.id ((F.fiber a).hom fy fy))))
            (V.comp
              (V.tensorHom (V.id ((F.fiber b).hom y gz)) ((F.fiber a).id fy))
              (V.runitInv ((F.fiber b).hom y gz)))
          = V.comp
              (V.comp ((F.fiber a).comp fy fy fgz)
                (V.tensorHom ((F.reindex f).map y gz) ((F.fiber a).id fy)))
              (V.runitInv ((F.fiber b).hom y gz)) := by
            rw [← V.comp_assoc, V.comp_assoc ((F.fiber a).comp fy fy fgz), ← V.tensor_comp,
              V.comp_id, V.id_comp]
        _ = V.comp
              (V.comp ((F.fiber a).comp fy fy fgz)
                (V.comp (V.tensorHom (V.id ((F.fiber a).hom fy fgz)) ((F.fiber a).id fy))
                  (V.tensorHom ((F.reindex f).map y gz) (V.id V.unit))))
              (V.runitInv ((F.fiber b).hom y gz)) := by
            rw [← V.tensor_comp, V.id_comp, V.comp_id]
        _ = V.comp
              (V.comp (V.runit ((F.fiber a).hom fy fgz))
                (V.tensorHom ((F.reindex f).map y gz) (V.id V.unit)))
              (V.runitInv ((F.fiber b).hom y gz)) := by
            rw [← V.comp_assoc, (F.fiber a).comp_id]
        _ = V.comp
              (V.comp ((F.reindex f).map y gz) (V.runit ((F.fiber b).hom y gz)))
              (V.runitInv ((F.fiber b).hom y gz)) := by
            rw [V.runit_nat]
        _ = ((F.reindex f).map y gz) := by
            rw [V.comp_assoc, V.runit_inv_hom, V.comp_id]
    have hOuter := vcomp_heq hid_hom_b rfl hid_hom_ff
      (grothCartIso_inv_heq (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) fy gz)
      hMid
    refine hOuter.trans ?_
    rw [hMidSimp, V.id_comp]
  have hRHS : HEq
      (V.comp
        (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex (C.comp g f)) x z).hom
        (Eq.ndrec
          (motive := fun w =>
            V.Hom
              (V.tensor ((F.fiber b).hom y ((F.reindex (C.id b)).obj ((F.reindex g).obj z)))
                ((F.fiber a).hom x ((F.reindex (C.id a)).obj ((F.reindex f).obj y))))
              ((F.fiber a).hom x ((F.reindex (C.id a)).obj w)))
          (V.comp
            (Eq.ndrec
              (motive := fun h =>
                V.Hom
                  (V.tensor
                    ((F.fiber a).hom ((F.reindex f).obj y)
                      ((F.reindex (C.id a)).obj ((F.reindex f).obj ((F.reindex g).obj z))))
                    ((F.fiber a).hom x ((F.reindex (C.id a)).obj ((F.reindex f).obj y))))
                  ((F.fiber a).hom x ((F.reindex h).obj ((F.reindex f).obj ((F.reindex g).obj z)))))
              (grothComp (F.fiber a) (F.fiber a) (F.fiber a)
                (F.reindex (C.id a)) (F.reindex (C.id a)) (F.reindex (C.comp (C.id a) (C.id a)))
                (F.reindex_comp (C.id a) (C.id a)) x ((F.reindex f).obj y)
                ((F.reindex f).obj ((F.reindex g).obj z)))
              (C.id_comp (C.id a)))
            (V.tensorHom
              (V.comp
                (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f)
                  ((F.reindex f).obj y) ((F.reindex g).obj z)).inv
                (V.comp
                  (Eq.ndrec
                    (motive := fun h =>
                      V.Hom
                        (V.tensor ((F.fiber b).hom y ((F.reindex (C.id b)).obj ((F.reindex g).obj z)))
                          ((F.fiber a).hom ((F.reindex f).obj y) ((F.reindex f).obj y)))
                        ((F.fiber a).hom ((F.reindex f).obj y) ((F.reindex h).obj ((F.reindex g).obj z))))
                    (grothComp (F.fiber a) (F.fiber b) (F.fiber b)
                      (F.reindex f) (F.reindex (C.id b)) (F.reindex (C.comp (C.id b) f))
                      (F.reindex_comp (C.id b) f) ((F.reindex f).obj y) y ((F.reindex g).obj z))
                    (C.id_comp f))
                  (V.comp
                    (V.tensorHom
                      (V.id ((F.fiber b).hom y ((F.reindex (C.id b)).obj ((F.reindex g).obj z))))
                      (V.comp
                        (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f)
                          ((F.reindex f).obj y) y).hom
                        (grothId (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) ((F.reindex f).obj y))))
                    (V.runitInv ((F.fiber b).hom y ((F.reindex (C.id b)).obj ((F.reindex g).obj z)))))))
              (V.id ((F.fiber a).hom x ((F.reindex (C.id a)).obj ((F.reindex f).obj y))))))
          (by rw [F.reindex_comp]; rfl : (F.reindex (C.comp g f)).obj z = (F.reindex f).obj ((F.reindex g).obj z)).symm))
      target := by
    have hCompA : HEq
        (Eq.ndrec
          (motive := fun h =>
            V.Hom
              (V.tensor
                ((F.fiber a).hom fy ((F.reindex (C.id a)).obj fgz))
                ((F.fiber a).hom x ((F.reindex (C.id a)).obj fy)))
              ((F.fiber a).hom x ((F.reindex h).obj fgz)))
          (grothComp (F.fiber a) (F.fiber a) (F.fiber a)
            (F.reindex (C.id a)) (F.reindex (C.id a)) (F.reindex (C.comp (C.id a) (C.id a)))
            (F.reindex_comp (C.id a) (C.id a)) x fy fgz)
          (C.id_comp (C.id a)))
        ((F.fiber a).comp x fy fgz) := by
      refine (vhom_ndrec_heq (fun h => (F.fiber a).hom x ((F.reindex h).obj fgz)) (C.id_comp (C.id a)) _).trans ?_
      refine (grothComp_heq _ _ _ _ _ _ _ x fy fgz).trans ?_
      have hmap_a2 : HEq
          ((F.reindex (C.id a)).map fy ((F.reindex (C.id a)).obj fgz))
          (V.id ((F.fiber a).hom fy fgz)) := by
        have aux : ∀ (u : (F.fiber a).Ob), u = fgz →
            HEq ((F.reindex (C.id a)).map fy u) (V.id ((F.fiber a).hom fy fgz)) := by
          intro u hu; rw [hu]; exact hmap_a
        exact aux ((F.reindex (C.id a)).obj fgz) hid_fgz
      have hcomp_id_a : HEq
          ((F.fiber a).comp x ((F.reindex (C.id a)).obj fy) ((F.reindex (C.id a)).obj ((F.reindex (C.id a)).obj fgz)))
          ((F.fiber a).comp x fy fgz) := by
        rw [hid_fy, hid_fgz, hid_fgz]
      have hten_id_a : HEq
          (V.tensorHom ((F.reindex (C.id a)).map fy ((F.reindex (C.id a)).obj fgz))
            (V.id ((F.fiber a).hom x ((F.reindex (C.id a)).obj fy))))
          (V.tensorHom (V.id ((F.fiber a).hom fy fgz)) (V.id ((F.fiber a).hom x fy))) := by
        apply vtensor_heq
        · rw [hid_fgz]
        · rw [hid_fy, hid_fgz, hid_fgz]
        · exact hid_hom_a
        · exact hid_hom_a
        · exact hmap_a2
        · exact vid_heq hid_hom_a
      have hc2 : HEq
          (V.comp
            ((F.fiber a).comp x ((F.reindex (C.id a)).obj fy) ((F.reindex (C.id a)).obj ((F.reindex (C.id a)).obj fgz)))
            (V.tensorHom ((F.reindex (C.id a)).map fy ((F.reindex (C.id a)).obj fgz))
              (V.id ((F.fiber a).hom x ((F.reindex (C.id a)).obj fy)))))
          (V.comp
            ((F.fiber a).comp x fy fgz)
            (V.tensorHom (V.id ((F.fiber a).hom fy fgz)) (V.id ((F.fiber a).hom x fy)))) := by
        apply vcomp_heq
        · rw [hid_fgz, hid_hom_a]
        · rw [hid_fy, hid_fgz, hid_fgz]
        · rw [hid_fgz, hid_fgz]
        · exact hcomp_id_a
        · exact hten_id_a
      refine hc2.trans ?_
      rw [V.tensor_id, V.comp_id]
    have hBody : HEq
        (Eq.ndrec
          (motive := fun w =>
            V.Hom
              (V.tensor ((F.fiber b).hom y ((F.reindex (C.id b)).obj gz))
                ((F.fiber a).hom x ((F.reindex (C.id a)).obj fy)))
              ((F.fiber a).hom x ((F.reindex (C.id a)).obj w)))
          (V.comp
            (Eq.ndrec
              (motive := fun h =>
                V.Hom
                  (V.tensor
                    ((F.fiber a).hom fy ((F.reindex (C.id a)).obj fgz))
                    ((F.fiber a).hom x ((F.reindex (C.id a)).obj fy)))
                  ((F.fiber a).hom x ((F.reindex h).obj fgz)))
              (grothComp (F.fiber a) (F.fiber a) (F.fiber a)
                (F.reindex (C.id a)) (F.reindex (C.id a)) (F.reindex (C.comp (C.id a) (C.id a)))
                (F.reindex_comp (C.id a) (C.id a)) x fy fgz)
              (C.id_comp (C.id a)))
            (V.tensorHom
              (V.comp
                (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) fy gz).inv
                (V.comp
                  (Eq.ndrec
                    (motive := fun h =>
                      V.Hom
                        (V.tensor ((F.fiber b).hom y ((F.reindex (C.id b)).obj gz))
                          ((F.fiber a).hom fy fy))
                        ((F.fiber a).hom fy ((F.reindex h).obj gz)))
                    (grothComp (F.fiber a) (F.fiber b) (F.fiber b)
                      (F.reindex f) (F.reindex (C.id b)) (F.reindex (C.comp (C.id b) f))
                      (F.reindex_comp (C.id b) f) fy y gz)
                    (C.id_comp f))
                  (V.comp
                    (V.tensorHom
                      (V.id ((F.fiber b).hom y ((F.reindex (C.id b)).obj gz)))
                      (V.comp
                        (grothCartIso (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex f) fy y).hom
                        (grothId (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) fy)))
                    (V.runitInv ((F.fiber b).hom y ((F.reindex (C.id b)).obj gz))))))
              (V.id ((F.fiber a).hom x ((F.reindex (C.id a)).obj fy)))))
          (by rw [F.reindex_comp]; rfl : (F.reindex (C.comp g f)).obj z = fgz).symm)
        target := by
      refine (vhom_ndrec_heq (fun w => (F.fiber a).hom x ((F.reindex (C.id a)).obj w))
        (by rw [F.reindex_comp]; rfl : (F.reindex (C.comp g f)).obj z = fgz).symm _).trans ?_
      exact vcomp_heq (by rw [hid_hom_b, hid_hom_a]) (by rw [hid_hom_af, hid_hom_a]) hid_hom_xf
        hCompA (vtensor_heq hid_hom_b hid_hom_af hid_hom_a hid_hom_a hInner (vid_heq hid_hom_a))
    have hOuter := vcomp_heq (by rw [hid_hom_b, hid_hom_a]) hid_hom_gf
      (congrArg (fun u => (F.fiber a).hom x u) hgfz)
      ((grothCartIso_hom_heq (F.fiber a) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex (C.comp g f)) x z).trans
        (vid_heq (congrArg (fun u => (F.fiber a).hom x u) hgfz)))
      hBody
    refine hOuter.trans ?_
    rw [V.id_comp]
  exact hLHS.trans hRHS.symm

def grothV {V : VBase} (C : SmallCat) (F : IndexedVCat V C) : GradedVFibration V C where
  FiberOb c := (F.fiber c).Ob
  hom f x y := (F.fiber _).hom x ((F.reindex f).obj y)
  id c x := grothId (F.fiber c) (F.reindex (C.id c)) (F.reindex_id c) x
  comp g f x y z :=
    grothComp (F.fiber _) (F.fiber _) (F.fiber _)
      (F.reindex f) (F.reindex g) (F.reindex (C.comp g f)) (F.reindex_comp g f) x y z
  id_comp f x y := groth_id_comp F f x y
  comp_id f x y := groth_comp_id F f x y
  comp_assoc h g f w x y z := groth_comp_assoc F h g f w x y z
  pb f y := (F.reindex f).obj y
  pb_id c x := by rw [F.reindex_id]; rfl
  pb_comp g f z := by rw [F.reindex_comp]; rfl
  cartIso f x y := grothCartIso (F.fiber _) (F.reindex (C.id _)) (F.reindex_id _) (F.reindex f) x y
  cartIso_id c x y := by
    apply eq_of_heq
    refine (grothCartIso_hom_heq (F.fiber c) (F.reindex (C.id c)) (F.reindex_id c)
      (F.reindex (C.id c)) x y).trans ?_
    have h1 := vhom_ndrec_dom_heq (fun z => (F.fiber c).hom x ((F.reindex (C.id c)).obj z))
      (by rw [F.reindex_id c]; rfl : (F.reindex (C.id c)).obj y = y).symm
      (V.id ((F.fiber c).hom x ((F.reindex (C.id c)).obj y)))
    exact h1.symm
  cartIso_comp g f x y z := groth_cartIso_comp F g f x y z

def unGrothFiber {V : VBase} {C : SmallCat} (E : GradedVFibration V C) (c : C.Obj) : VCat V where
  Ob := E.FiberOb c
  hom x y := E.hom (C.id c) x y
  id x := E.id c x
  comp x y z :=
    Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id c) y z) (E.hom (C.id c) x y)) (E.hom h x z))
      (E.comp (C.id c) (C.id c) x y z) (C.id_comp (C.id c))
  id_comp x y := by
    apply eq_of_heq
    have h1 : HEq
        (V.comp
          (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id c) y y) (E.hom (C.id c) x y)) (E.hom h x y))
            (E.comp (C.id c) (C.id c) x y y) (C.id_comp (C.id c)))
          (V.tensorHom (E.id c y) (V.id (E.hom (C.id c) x y))))
        (V.comp (E.comp (C.id c) (C.id c) x y y)
          (V.tensorHom (E.id c y) (V.id (E.hom (C.id c) x y)))) :=
      vcomp_heq rfl rfl (by rw [C.id_comp (C.id c)])
        (vhom_ndrec_heq (fun h => E.hom h x y) (C.id_comp (C.id c)) (E.comp (C.id c) (C.id c) x y y))
        (HEq.refl (V.tensorHom (E.id c y) (V.id (E.hom (C.id c) x y))))
    have h2 := E.id_comp (C.id c) x y
    have h3 := vhom_ndrec_heq (fun h => E.hom h x y) (C.id_comp (C.id c)).symm (V.lunit (E.hom (C.id c) x y))
    exact h1.trans ((heq_of_eq h2).trans h3)
  comp_id x y := by
    apply eq_of_heq
    have h1 : HEq
        (V.comp
          (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id c) x y) (E.hom (C.id c) x x)) (E.hom h x y))
            (E.comp (C.id c) (C.id c) x x y) (C.id_comp (C.id c)))
          (V.tensorHom (V.id (E.hom (C.id c) x y)) (E.id c x)))
        (V.comp (E.comp (C.id c) (C.id c) x x y)
          (V.tensorHom (V.id (E.hom (C.id c) x y)) (E.id c x))) :=
      vcomp_heq rfl rfl (by rw [C.id_comp (C.id c)])
        (vhom_ndrec_heq (fun h => E.hom h x y) (C.id_comp (C.id c)) (E.comp (C.id c) (C.id c) x x y))
        (HEq.refl (V.tensorHom (V.id (E.hom (C.id c) x y)) (E.id c x)))
    have h2 := E.comp_id (C.id c) x y
    have h3 := vhom_ndrec_heq (fun h => E.hom h x y) (C.id_comp (C.id c)).symm (V.runit (E.hom (C.id c) x y))
    exact h1.trans ((heq_of_eq h2).trans h3)
  comp_assoc w x y z := by
    apply eq_of_heq
    have hk : C.comp (C.id c) (C.id c) = C.id c := C.id_comp (C.id c)
    have hec1 : HEq (E.comp (C.id c) (C.id c) w y z) (E.comp (C.id c) (C.comp (C.id c) (C.id c)) w y z) := by
      have aux : ∀ (h : C.Hom c c), C.id c = h →
          HEq (E.comp (C.id c) (C.id c) w y z) (E.comp (C.id c) h w y z) := by
        intro h hh; cases hh; exact HEq.rfl
      exact aux (C.comp (C.id c) (C.id c)) hk.symm
    have hec2 : HEq (E.comp (C.id c) (C.id c) w x z) (E.comp (C.comp (C.id c) (C.id c)) (C.id c) w x z) := by
      have aux : ∀ (h : C.Hom c c), C.id c = h →
          HEq (E.comp (C.id c) (C.id c) w x z) (E.comp h (C.id c) w x z) := by
        intro h hh; cases hh; exact HEq.rfl
      exact aux (C.comp (C.id c) (C.id c)) hk.symm
    have hL : HEq
        (V.comp
          (V.comp
            (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id c) y z) (E.hom (C.id c) w y)) (E.hom h w z))
              (E.comp (C.id c) (C.id c) w y z) hk)
            (V.tensorHom (V.id (E.hom (C.id c) y z))
              (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id c) x y) (E.hom (C.id c) w x)) (E.hom h w y))
                (E.comp (C.id c) (C.id c) w x y) hk)))
          (V.assoc (E.hom (C.id c) y z) (E.hom (C.id c) x y) (E.hom (C.id c) w x)))
        (V.comp
          (V.comp (E.comp (C.id c) (C.comp (C.id c) (C.id c)) w y z)
            (V.tensorHom (V.id (E.hom (C.id c) y z)) (E.comp (C.id c) (C.id c) w x y)))
          (V.assoc (E.hom (C.id c) y z) (E.hom (C.id c) x y) (E.hom (C.id c) w x))) := by
      refine vcomp_heq rfl rfl (by rw [hk, hk]) ?_ (HEq.refl _)
      refine vcomp_heq rfl (by rw [hk]) (by rw [hk, hk]) ?_ ?_
      · exact (vhom_ndrec_heq (fun h => E.hom h w z) hk (E.comp (C.id c) (C.id c) w y z)).trans hec1
      · exact vtensor_heq rfl rfl rfl (by rw [hk]) (HEq.refl _)
          (vhom_ndrec_heq (fun h => E.hom h w y) hk (E.comp (C.id c) (C.id c) w x y))
    have hR : HEq
        (V.comp
          (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id c) x z) (E.hom (C.id c) w x)) (E.hom h w z))
            (E.comp (C.id c) (C.id c) w x z) hk)
          (V.tensorHom
            (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id c) y z) (E.hom (C.id c) x y)) (E.hom h x z))
              (E.comp (C.id c) (C.id c) x y z) hk)
            (V.id (E.hom (C.id c) w x))))
        (V.comp (E.comp (C.comp (C.id c) (C.id c)) (C.id c) w x z)
          (V.tensorHom (E.comp (C.id c) (C.id c) x y z) (V.id (E.hom (C.id c) w x)))) := by
      refine vcomp_heq rfl (by rw [hk]) (by rw [hk, hk]) ?_ ?_
      · exact (vhom_ndrec_heq (fun h => E.hom h w z) hk (E.comp (C.id c) (C.id c) w x z)).trans hec2
      · apply vtensor_heq
        · rfl
        · rw [hk]
        · rfl
        · rfl
        · exact vhom_ndrec_heq (fun h => E.hom h x z) hk (E.comp (C.id c) (C.id c) x y z)
        · exact HEq.rfl
    have hE := E.comp_assoc (C.id c) (C.id c) (C.id c) w x y z
    have hN := vhom_ndrec_heq (fun k => E.hom k w z) (C.comp_assoc (C.id c) (C.id c) (C.id c))
      (V.comp (E.comp (C.comp (C.id c) (C.id c)) (C.id c) w x z)
        (V.tensorHom (E.comp (C.id c) (C.id c) x y z) (V.id (E.hom (C.id c) w x))))
    exact hL.trans ((heq_of_eq hE).trans (hN.trans hR.symm))

def pbUnit {V : VBase} {C : SmallCat} (E : GradedVFibration V C)
    {c d : C.Obj} (f : C.Hom c d) (x : E.FiberOb d) :
    V.Hom V.unit (E.hom f (E.pb f x) x) :=
  V.comp (E.cartIso f (E.pb f x) x).hom (E.id c (E.pb f x))

def pbHom {V : VBase} {C : SmallCat} (E : GradedVFibration V C)
    {c d : C.Obj} (f : C.Hom c d) (x y : E.FiberOb d) :
    V.Hom (E.hom (C.id d) x y) (E.hom (C.id c) (E.pb f x) (E.pb f y)) :=
  V.comp (E.cartIso f (E.pb f x) y).inv
    (V.comp
      (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) x y) (E.hom f (E.pb f x) x))
          (E.hom h (E.pb f x) y))
        (E.comp (C.id d) f (E.pb f x) x y) (C.id_comp f))
      (V.comp
        (V.tensorHom (V.id (E.hom (C.id d) x y)) (pbUnit E f x))
        (V.runitInv (E.hom (C.id d) x y))))

lemma pbHom_id {V : VBase} {C : SmallCat} (E : GradedVFibration V C)
    {c d : C.Obj} (f : C.Hom c d) (x : E.FiberOb d) :
    V.comp (pbHom E f x x) (E.id d x) = E.id c (E.pb f x) := by
  apply viso_cancel_left (E.cartIso f (E.pb f x) x)
  unfold pbHom
  rw [← V.comp_assoc (E.cartIso f (E.pb f x) x).hom,
    ← V.comp_assoc (E.cartIso f (E.pb f x) x).hom,
    (E.cartIso f (E.pb f x) x).hom_inv, V.id_comp]
  apply eq_of_heq
  have h1 : HEq
      (V.comp
        (V.comp
          (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) x x) (E.hom f (E.pb f x) x))
              (E.hom h (E.pb f x) x))
            (E.comp (C.id d) f (E.pb f x) x x) (C.id_comp f))
          (V.comp (V.tensorHom (V.id (E.hom (C.id d) x x)) (pbUnit E f x)) (V.runitInv (E.hom (C.id d) x x))))
        (E.id d x))
      (V.comp
        (V.comp (E.comp (C.id d) f (E.pb f x) x x)
          (V.tensorHom (V.id (E.hom (C.id d) x x)) (pbUnit E f x)))
        (V.comp (V.runitInv (E.hom (C.id d) x x)) (E.id d x))) := by
    rw [V.comp_assoc _ _ (E.id d x), V.comp_assoc (V.tensorHom (V.id _) _), ← V.comp_assoc]
    refine vcomp_heq rfl rfl ?_
      (vcomp_heq rfl rfl ?_
        (vhom_ndrec_heq (fun h => E.hom h (E.pb f x) x) (C.id_comp f) (E.comp (C.id d) f (E.pb f x) x x))
        (HEq.refl _))
      (HEq.refl _) <;> rw [C.id_comp f]
  have h2 :
      V.comp
        (V.comp (E.comp (C.id d) f (E.pb f x) x x)
          (V.tensorHom (V.id (E.hom (C.id d) x x)) (pbUnit E f x)))
        (V.comp (V.runitInv (E.hom (C.id d) x x)) (E.id d x)) =
      Eq.ndrec (motive := fun h => V.Hom V.unit (E.hom h (E.pb f x) x))
        (pbUnit E f x) (C.id_comp f).symm := by
    rw [runitInv_nat, V.comp_assoc (E.comp (C.id d) f (E.pb f x) x x),
      ← V.comp_assoc (V.tensorHom _ (pbUnit E f x)), ← V.tensor_comp, V.id_comp, V.comp_id]
    have hsplit : V.tensorHom (E.id d x) (pbUnit E f x) =
        V.comp (V.tensorHom (E.id d x) (V.id (E.hom f (E.pb f x) x)))
          (V.tensorHom (V.id V.unit) (pbUnit E f x)) := by
      rw [← V.tensor_comp, V.comp_id, V.id_comp]
    rw [hsplit, V.comp_assoc (V.tensorHom (E.id d x) (V.id (E.hom f (E.pb f x) x))),
      ← V.comp_assoc (E.comp (C.id d) f (E.pb f x) x x), E.id_comp f (E.pb f x) x]
    have hnd : V.comp
        (Eq.ndrec (motive := fun h => V.Hom (V.tensor V.unit (E.hom f (E.pb f x) x)) (E.hom h (E.pb f x) x))
          (V.lunit (E.hom f (E.pb f x) x)) (C.id_comp f).symm)
        (V.comp (V.tensorHom (V.id V.unit) (pbUnit E f x)) (V.runitInv V.unit)) =
        Eq.ndrec (motive := fun h => V.Hom V.unit (E.hom h (E.pb f x) x))
          (V.comp (V.lunit (E.hom f (E.pb f x) x))
            (V.comp (V.tensorHom (V.id V.unit) (pbUnit E f x)) (V.runitInv V.unit)))
          (C.id_comp f).symm := by
      apply eq_of_heq
      refine (vcomp_heq rfl rfl ?_
        (vhom_ndrec_heq (fun h => E.hom h (E.pb f x) x) (C.id_comp f).symm (V.lunit (E.hom f (E.pb f x) x)))
        (HEq.refl _)).trans ?_
      · rw [C.id_comp f]
      · exact (vhom_ndrec_heq (fun h => E.hom h (E.pb f x) x) (C.id_comp f).symm _).symm
    rw [hnd, ← V.comp_assoc (V.lunit _), ← V.lunit_nat, V.comp_assoc (pbUnit E f x),
      V.lunit_unit, V.runit_inv_hom, V.comp_id]
  exact h1.trans ((heq_of_eq h2).trans
    (vhom_ndrec_heq (fun h => E.hom h (E.pb f x) x) (C.id_comp f).symm (pbUnit E f x)))

lemma pbHom_comp {V : VBase} {C : SmallCat} (E : GradedVFibration V C)
    {c d : C.Obj} (f : C.Hom c d) (x y z : E.FiberOb d) :
    V.comp (pbHom E f x z) ((unGrothFiber E d).comp x y z) =
      V.comp ((unGrothFiber E c).comp (E.pb f x) (E.pb f y) (E.pb f z))
        (V.tensorHom (pbHom E f y z) (pbHom E f x y)) := by
  apply viso_cancel_left (E.cartIso f (E.pb f x) z)
  have hLHS : HEq
      (V.comp (E.cartIso f (E.pb f x) z).hom (V.comp (pbHom E f x z) ((unGrothFiber E d).comp x y z)))
      (V.comp (E.comp (C.id d) f (E.pb f x) y z)
        (V.tensorHom (V.id (E.hom (C.id d) y z))
          (V.comp (E.cartIso f (E.pb f x) y).hom (pbHom E f x y)))) := by
    unfold pbHom unGrothFiber
    dsimp only
    rw [← V.comp_assoc (E.cartIso f (E.pb f x) z).hom,
      ← V.comp_assoc (E.cartIso f (E.pb f x) z).hom,
      (E.cartIso f (E.pb f x) z).hom_inv, V.id_comp]
    rw [← V.comp_assoc (E.cartIso f (E.pb f x) y).hom, (E.cartIso f (E.pb f x) y).hom_inv, V.id_comp]
    have hL1 : HEq
        (V.comp
          (V.comp
            (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) x z) (E.hom f (E.pb f x) x))
                (E.hom h (E.pb f x) z))
              (E.comp (C.id d) f (E.pb f x) x z) (C.id_comp f))
            (V.comp (V.tensorHom (V.id (E.hom (C.id d) x z)) (pbUnit E f x))
              (V.runitInv (E.hom (C.id d) x z))))
          (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y)) (E.hom h x z))
            (E.comp (C.id d) (C.id d) x y z) (C.id_comp (C.id d))))
        (V.comp
          (V.comp (E.comp (C.id d) (C.comp (C.id d) f) (E.pb f x) y z)
            (V.tensorHom (V.id (E.hom (C.id d) y z)) (E.comp (C.id d) f (E.pb f x) x y)))
          (V.comp (V.assoc (E.hom (C.id d) y z) (E.hom (C.id d) x y) (E.hom f (E.pb f x) x))
            (V.comp (V.tensorHom (V.id (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y))) (pbUnit E f x))
              (V.runitInv (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y)))))) := by
      have hid := C.id_comp (C.id d)
      have hidf := C.id_comp f
      have h0 : HEq
          (V.comp
            (V.comp
              (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) x z) (E.hom f (E.pb f x) x))
                  (E.hom h (E.pb f x) z))
                (E.comp (C.id d) f (E.pb f x) x z) hidf)
              (V.comp (V.tensorHom (V.id (E.hom (C.id d) x z)) (pbUnit E f x))
                (V.runitInv (E.hom (C.id d) x z))))
            (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y)) (E.hom h x z))
              (E.comp (C.id d) (C.id d) x y z) hid))
          (V.comp
            (V.comp (E.comp (C.comp (C.id d) (C.id d)) f (E.pb f x) x z)
              (V.tensorHom (E.comp (C.id d) (C.id d) x y z) (V.id (E.hom f (E.pb f x) x))))
            (V.comp (V.tensorHom (V.id (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y))) (pbUnit E f x))
              (V.runitInv (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y))))) := by
        have h1a : HEq
            (V.comp
              (V.comp
                (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) x z) (E.hom f (E.pb f x) x))
                    (E.hom h (E.pb f x) z))
                  (E.comp (C.id d) f (E.pb f x) x z) hidf)
                (V.comp (V.tensorHom (V.id (E.hom (C.id d) x z)) (pbUnit E f x))
                  (V.runitInv (E.hom (C.id d) x z))))
              (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y)) (E.hom h x z))
                (E.comp (C.id d) (C.id d) x y z) hid))
            (V.comp
              (V.comp (E.comp (C.comp (C.id d) (C.id d)) f (E.pb f x) x z)
                (V.comp (V.tensorHom (V.id (E.hom (C.comp (C.id d) (C.id d)) x z)) (pbUnit E f x))
                  (V.runitInv (E.hom (C.comp (C.id d) (C.id d)) x z))))
              (E.comp (C.id d) (C.id d) x y z)) := by
          have hs1 : HEq
              (V.comp
                (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) x z) (E.hom f (E.pb f x) x))
                    (E.hom h (E.pb f x) z))
                  (E.comp (C.id d) f (E.pb f x) x z) hidf)
                (V.comp (V.tensorHom (V.id (E.hom (C.id d) x z)) (pbUnit E f x))
                  (V.runitInv (E.hom (C.id d) x z))))
              (V.comp (E.comp (C.id d) f (E.pb f x) x z)
                (V.comp (V.tensorHom (V.id (E.hom (C.id d) x z)) (pbUnit E f x))
                  (V.runitInv (E.hom (C.id d) x z)))) :=
            vcomp_heq rfl rfl (by rw [hidf])
              (vhom_ndrec_heq (fun h => E.hom h (E.pb f x) z) hidf (E.comp (C.id d) f (E.pb f x) x z))
              (HEq.refl _)
          have hs2 : HEq
              (V.comp
                (V.comp (E.comp (C.id d) f (E.pb f x) x z)
                  (V.comp (V.tensorHom (V.id (E.hom (C.id d) x z)) (pbUnit E f x))
                    (V.runitInv (E.hom (C.id d) x z))))
                (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y)) (E.hom h x z))
                  (E.comp (C.id d) (C.id d) x y z) hid))
              (V.comp
                (V.comp (E.comp (C.comp (C.id d) (C.id d)) f (E.pb f x) x z)
                  (V.comp (V.tensorHom (V.id (E.hom (C.comp (C.id d) (C.id d)) x z)) (pbUnit E f x))
                    (V.runitInv (E.hom (C.comp (C.id d) (C.id d)) x z))))
                (E.comp (C.id d) (C.id d) x y z)) := by
            have aux : ∀ (u1 u2 : C.Hom d d), u1 = u2 →
                ∀ (m1 : V.Hom (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y)) (E.hom u1 x z))
                  (m2 : V.Hom (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y)) (E.hom u2 x z)),
                HEq m1 m2 →
                HEq
                  (V.comp
                    (V.comp (E.comp u1 f (E.pb f x) x z)
                      (V.comp (V.tensorHom (V.id (E.hom u1 x z)) (pbUnit E f x))
                        (V.runitInv (E.hom u1 x z))))
                    m1)
                  (V.comp
                    (V.comp (E.comp u2 f (E.pb f x) x z)
                      (V.comp (V.tensorHom (V.id (E.hom u2 x z)) (pbUnit E f x))
                        (V.runitInv (E.hom u2 x z))))
                    m2) := by
              intro u1 u2 hu m1 m2 hm
              subst hu
              cases eq_of_heq hm
              exact HEq.rfl
            exact aux (C.id d) (C.comp (C.id d) (C.id d)) hid.symm
              (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y)) (E.hom h x z))
                (E.comp (C.id d) (C.id d) x y z) hid)
              (E.comp (C.id d) (C.id d) x y z)
              (vhom_ndrec_heq (fun h => E.hom h x z) hid (E.comp (C.id d) (C.id d) x y z))
          exact (vcomp_heq rfl rfl (by rw [hidf]) hs1 (HEq.refl _)).trans hs2
        refine h1a.trans ?_
        apply heq_of_eq
        rw [V.comp_assoc (E.comp (C.comp (C.id d) (C.id d)) f (E.pb f x) x z)]
        rw [V.comp_assoc (E.comp (C.comp (C.id d) (C.id d)) f (E.pb f x) x z)]
        congr 1
        rw [V.comp_assoc (V.tensorHom _ (pbUnit E f x))]
        rw [runitInv_nat]
        rw [← V.comp_assoc (V.tensorHom _ (pbUnit E f x)),
          ← V.comp_assoc (V.tensorHom (E.comp _ _ _ _ _) _)]
        rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.comp_id, V.comp_id, V.id_comp]
      refine h0.trans ?_
      have hEA := E.comp_assoc (C.id d) (C.id d) f (E.pb f x) x y z
      have hEA' : HEq
          (V.comp (E.comp (C.comp (C.id d) (C.id d)) f (E.pb f x) x z)
            (V.tensorHom (E.comp (C.id d) (C.id d) x y z) (V.id (E.hom f (E.pb f x) x))))
          (V.comp
            (V.comp (E.comp (C.id d) (C.comp (C.id d) f) (E.pb f x) y z)
              (V.tensorHom (V.id (E.hom (C.id d) y z)) (E.comp (C.id d) f (E.pb f x) x y)))
            (V.assoc (E.hom (C.id d) y z) (E.hom (C.id d) x y) (E.hom f (E.pb f x) x))) := by
        refine (vhom_ndrec_heq (fun k => E.hom k (E.pb f x) z)
          (C.comp_assoc (C.id d) (C.id d) f) _).symm.trans ?_
        exact heq_of_eq hEA.symm
      have hc := vcomp_heq rfl rfl (by rw [C.comp_assoc (C.id d) (C.id d) f]) hEA'
        (HEq.refl (V.comp (V.tensorHom (V.id (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y))) (pbUnit E f x))
          (V.runitInv (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y)))))
      refine hc.trans ?_
      exact heq_of_eq (V.comp_assoc _ (V.assoc _ _ _) _)
    have hL2 :
        V.comp
          (V.comp (E.comp (C.id d) (C.comp (C.id d) f) (E.pb f x) y z)
            (V.tensorHom (V.id (E.hom (C.id d) y z)) (E.comp (C.id d) f (E.pb f x) x y)))
          (V.comp (V.assoc (E.hom (C.id d) y z) (E.hom (C.id d) x y) (E.hom f (E.pb f x) x))
            (V.comp (V.tensorHom (V.id (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y))) (pbUnit E f x))
              (V.runitInv (V.tensor (E.hom (C.id d) y z) (E.hom (C.id d) x y))))) =
        V.comp (E.comp (C.id d) (C.comp (C.id d) f) (E.pb f x) y z)
          (V.tensorHom (V.id (E.hom (C.id d) y z))
            (V.comp (E.comp (C.id d) f (E.pb f x) x y)
              (V.comp (V.tensorHom (V.id (E.hom (C.id d) x y)) (pbUnit E f x))
                (V.runitInv (E.hom (C.id d) x y))))) := by
      rw [← V.comp_assoc (V.assoc _ _ _),
        ← V.tensor_id (E.hom (C.id d) y z) (E.hom (C.id d) x y), ← V.assoc_nat]
      rw [V.comp_assoc _ (V.assoc _ _ _), assoc_runitInv]
      rw [V.comp_assoc (E.comp _ _ _ _ _), ← V.comp_assoc (V.tensorHom _ _), ← V.tensor_comp, V.id_comp]
      rw [← V.tensor_comp, V.id_comp, V.comp_assoc (E.comp (C.id d) f (E.pb f x) x y)]
    refine hL1.trans ((heq_of_eq hL2).trans ?_)
    have hc1 : HEq (E.comp (C.id d) (C.comp (C.id d) f) (E.pb f x) y z) (E.comp (C.id d) f (E.pb f x) y z) := by
      have aux : ∀ (h : C.Hom c d), h = f →
          HEq (E.comp (C.id d) h (E.pb f x) y z) (E.comp (C.id d) f (E.pb f x) y z) := by
        intro h hh; rw [hh]
      exact aux (C.comp (C.id d) f) (C.id_comp f)
    have hcomp_inner : HEq
        (V.comp (E.comp (C.id d) f (E.pb f x) x y)
          (V.comp (V.tensorHom (V.id (E.hom (C.id d) x y)) (pbUnit E f x)) (V.runitInv (E.hom (C.id d) x y))))
        (V.comp
          (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) x y) (E.hom f (E.pb f x) x))
              (E.hom h (E.pb f x) y))
            (E.comp (C.id d) f (E.pb f x) x y) (C.id_comp f))
          (V.comp (V.tensorHom (V.id (E.hom (C.id d) x y)) (pbUnit E f x)) (V.runitInv (E.hom (C.id d) x y)))) :=
      (vcomp_heq rfl rfl (by rw [C.id_comp f])
        (vhom_ndrec_heq (fun h => E.hom h (E.pb f x) y) (C.id_comp f) (E.comp (C.id d) f (E.pb f x) x y))
        (HEq.refl (V.comp (V.tensorHom (V.id (E.hom (C.id d) x y)) (pbUnit E f x))
          (V.runitInv (E.hom (C.id d) x y))))).symm
    exact vcomp_heq rfl (by rw [C.id_comp f])
      (congrArg (fun h => E.hom h (E.pb f x) z) (C.id_comp (C.comp (C.id d) f))) hc1
      (vtensor_heq rfl rfl rfl (by rw [C.id_comp f]) (HEq.refl (V.id (E.hom (C.id d) y z))) hcomp_inner)
  have hCart := E.cartIso_comp (C.id d) f (E.pb f x) y z
  have hRHS := congrArg (fun m => V.comp m (V.tensorHom (V.id (E.hom (C.id d) y (E.pb (C.id d) z))) (pbHom E f x y))) hCart
  dsimp only at hRHS
  apply eq_of_heq
  have hL : HEq
      (V.comp (E.comp (C.id d) f (E.pb f x) y z)
        (V.tensorHom (V.id (E.hom (C.id d) y z)) (V.comp (E.cartIso f (E.pb f x) y).hom (pbHom E f x y))))
      (V.comp (V.comp (E.comp (C.id d) f (E.pb f x) y z)
        (V.tensorHom (E.cartIso (C.id d) y z).hom (E.cartIso f (E.pb f x) y).hom))
        (V.tensorHom (V.id (E.hom (C.id d) y (E.pb (C.id d) z))) (pbHom E f x y))) := by
    have hpbz : E.pb (C.id d) z = z := E.pb_id d z
    have hci : HEq (E.cartIso (C.id d) y z).hom (V.id (E.hom (C.id d) y z)) := by
      rw [E.cartIso_id d y z]
      exact vhom_ndrec_dom_heq (fun w => E.hom (C.id d) y w) (E.pb_id d z).symm (V.id (E.hom (C.id d) y z))
    have hten1 : HEq
        (V.tensorHom (V.id (E.hom (C.id d) y z)) (V.comp (E.cartIso f (E.pb f x) y).hom (pbHom E f x y)))
        (V.comp (V.tensorHom (E.cartIso (C.id d) y z).hom (E.cartIso f (E.pb f x) y).hom)
          (V.tensorHom (V.id (E.hom (C.id d) y (E.pb (C.id d) z))) (pbHom E f x y))) := by
      have ht : HEq
          (V.tensorHom (V.comp (E.cartIso (C.id d) y z).hom (V.id (E.hom (C.id d) y (E.pb (C.id d) z))))
            (V.comp (E.cartIso f (E.pb f x) y).hom (pbHom E f x y)))
          (V.tensorHom (V.id (E.hom (C.id d) y z)) (V.comp (E.cartIso f (E.pb f x) y).hom (pbHom E f x y))) :=
        vtensor_heq (by rw [hpbz]) rfl rfl rfl
          (by rw [V.comp_id]; exact hci)
          (HEq.refl _)
      rw [V.tensor_comp] at ht
      exact ht.symm
    refine (vcomp_heq (by rw [hpbz]) rfl rfl (HEq.refl (E.comp (C.id d) f (E.pb f x) y z)) hten1).trans ?_
    exact heq_of_eq (V.comp_assoc _ _ _).symm
  have hR : HEq
      (V.comp
        (V.comp (E.cartIso (C.comp (C.id d) f) (E.pb f x) z).hom
          (Eq.ndrec
            (motive := fun w =>
              V.Hom (V.tensor (E.hom (C.id d) y (E.pb (C.id d) z)) (E.hom (C.id c) (E.pb f x) (E.pb f y)))
                (E.hom (C.id c) (E.pb f x) w))
            (V.comp
              (Eq.ndrec
                (motive := fun h =>
                  V.Hom (V.tensor (E.hom (C.id c) (E.pb f y) (E.pb f (E.pb (C.id d) z)))
                      (E.hom (C.id c) (E.pb f x) (E.pb f y)))
                    (E.hom h (E.pb f x) (E.pb f (E.pb (C.id d) z))))
                (E.comp (C.id c) (C.id c) (E.pb f x) (E.pb f y) (E.pb f (E.pb (C.id d) z)))
                (C.id_comp (C.id c)))
              (V.tensorHom
                (V.comp (E.cartIso f (E.pb f y) (E.pb (C.id d) z)).inv
                  (V.comp (Eq.ndrec
                    (motive := fun h =>
                      V.Hom (V.tensor (E.hom (C.id d) y (E.pb (C.id d) z)) (E.hom f (E.pb f y) y))
                        (E.hom h (E.pb f y) (E.pb (C.id d) z)))
                    (E.comp (C.id d) f (E.pb f y) y (E.pb (C.id d) z))
                    (C.id_comp f))
                    (V.comp
                      (V.tensorHom (V.id (E.hom (C.id d) y (E.pb (C.id d) z)))
                        (V.comp (E.cartIso f (E.pb f y) y).hom (E.id c (E.pb f y))))
                      (V.runitInv (E.hom (C.id d) y (E.pb (C.id d) z))))))
                (V.id (E.hom (C.id c) (E.pb f x) (E.pb f y)))))
            (E.pb_comp (C.id d) f z).symm))
        (V.tensorHom (V.id (E.hom (C.id d) y (E.pb (C.id d) z))) (pbHom E f x y)))
      (V.comp (E.cartIso f (E.pb f x) z).hom
        (V.comp ((unGrothFiber E c).comp (E.pb f x) (E.pb f y) (E.pb f z))
          (V.tensorHom (pbHom E f y z) (pbHom E f x y)))) := by
    have hpbz : E.pb (C.id d) z = z := E.pb_id d z
    have hfpbz : E.pb f (E.pb (C.id d) z) = E.pb f z := by rw [hpbz]
    have hpbcf : E.pb (C.comp (C.id d) f) z = E.pb f z := by rw [C.id_comp f]
    have hcf_hom : HEq (E.cartIso (C.comp (C.id d) f) (E.pb f x) z).hom
        (E.cartIso f (E.pb f x) z).hom := by
      rw [C.id_comp f]
    have hpbHom_z : HEq
        (V.comp (E.cartIso f (E.pb f y) (E.pb (C.id d) z)).inv
          (V.comp (Eq.ndrec
            (motive := fun h =>
              V.Hom (V.tensor (E.hom (C.id d) y (E.pb (C.id d) z)) (E.hom f (E.pb f y) y))
                (E.hom h (E.pb f y) (E.pb (C.id d) z)))
            (E.comp (C.id d) f (E.pb f y) y (E.pb (C.id d) z))
            (C.id_comp f))
            (V.comp
              (V.tensorHom (V.id (E.hom (C.id d) y (E.pb (C.id d) z)))
                (V.comp (E.cartIso f (E.pb f y) y).hom (E.id c (E.pb f y))))
              (V.runitInv (E.hom (C.id d) y (E.pb (C.id d) z))))))
        (pbHom E f y z) := by
      rw [hpbz]; rfl
    have hcomp_c : HEq
        (Eq.ndrec
          (motive := fun h =>
            V.Hom (V.tensor (E.hom (C.id c) (E.pb f y) (E.pb f (E.pb (C.id d) z)))
                (E.hom (C.id c) (E.pb f x) (E.pb f y)))
              (E.hom h (E.pb f x) (E.pb f (E.pb (C.id d) z))))
          (E.comp (C.id c) (C.id c) (E.pb f x) (E.pb f y) (E.pb f (E.pb (C.id d) z)))
          (C.id_comp (C.id c)))
        ((unGrothFiber E c).comp (E.pb f x) (E.pb f y) (E.pb f z)) := by
      rw [hpbz]; rfl
    let hIn_term : V.Hom
        (V.tensor (E.hom (C.id d) y (E.pb (C.id d) z)) (E.hom (C.id c) (E.pb f x) (E.pb f y)))
        (E.hom (C.id c) (E.pb f x) (E.pb f (E.pb (C.id d) z))) :=
      V.comp
        (Eq.ndrec
          (motive := fun h =>
            V.Hom (V.tensor (E.hom (C.id c) (E.pb f y) (E.pb f (E.pb (C.id d) z)))
                (E.hom (C.id c) (E.pb f x) (E.pb f y)))
              (E.hom h (E.pb f x) (E.pb f (E.pb (C.id d) z))))
          (E.comp (C.id c) (C.id c) (E.pb f x) (E.pb f y) (E.pb f (E.pb (C.id d) z)))
          (C.id_comp (C.id c)))
        (V.tensorHom
          (V.comp (E.cartIso f (E.pb f y) (E.pb (C.id d) z)).inv
            (V.comp (Eq.ndrec
              (motive := fun h =>
                V.Hom (V.tensor (E.hom (C.id d) y (E.pb (C.id d) z)) (E.hom f (E.pb f y) y))
                  (E.hom h (E.pb f y) (E.pb (C.id d) z)))
              (E.comp (C.id d) f (E.pb f y) y (E.pb (C.id d) z))
              (C.id_comp f))
              (V.comp
                (V.tensorHom (V.id (E.hom (C.id d) y (E.pb (C.id d) z)))
                  (V.comp (E.cartIso f (E.pb f y) y).hom (E.id c (E.pb f y))))
                (V.runitInv (E.hom (C.id d) y (E.pb (C.id d) z))))))
          (V.id (E.hom (C.id c) (E.pb f x) (E.pb f y))))
    have hnd := vhom_ndrec_heq (fun w => E.hom (C.id c) (E.pb f x) w)
      (E.pb_comp (C.id d) f z).symm hIn_term
    have hIn : HEq
        (Eq.ndrec
          (motive := fun w =>
            V.Hom (V.tensor (E.hom (C.id d) y (E.pb (C.id d) z)) (E.hom (C.id c) (E.pb f x) (E.pb f y)))
              (E.hom (C.id c) (E.pb f x) w))
          hIn_term (E.pb_comp (C.id d) f z).symm)
        (V.comp ((unGrothFiber E c).comp (E.pb f x) (E.pb f y) (E.pb f z))
          (V.tensorHom (pbHom E f y z) (V.id (E.hom (C.id c) (E.pb f x) (E.pb f y))))) := by
      refine hnd.trans ?_
      exact vcomp_heq (by rw [hpbz]) (by rw [hfpbz]; rfl) (by rw [hfpbz]; rfl) hcomp_c
        (vtensor_heq (by rw [hpbz]) (by rw [hfpbz]; rfl) rfl rfl hpbHom_z (HEq.refl _))
    have hMid := vcomp_heq (by rw [hpbz]) (by rw [hpbcf]) (by rw [C.id_comp f]) hcf_hom hIn
    have ht_rhs : HEq
        (V.tensorHom (V.id (E.hom (C.id d) y (E.pb (C.id d) z))) (pbHom E f x y))
        (V.tensorHom (V.id (E.hom (C.id d) y z)) (pbHom E f x y)) := by
      apply vtensor_heq
      · rw [hpbz]
      · rw [hpbz]
      · rfl
      · rfl
      · apply vid_heq; rw [hpbz]
      · exact HEq.rfl
    have hFull := vcomp_heq (by rw [hpbz]) (by rw [hpbz]) (by rw [C.id_comp f]) hMid ht_rhs
    refine hFull.trans ?_
    apply heq_of_eq
    have hfin : ∀ {A1 A2 B1 B2 C1 D1 : V.Obj} (h0 : V.Hom C1 D1) (k : V.Hom (V.tensor B1 B2) C1)
        (g1 : V.Hom A1 B1) (g2 : V.Hom A2 B2),
        V.comp (V.comp h0 (V.comp k (V.tensorHom g1 (V.id B2)))) (V.tensorHom (V.id A1) g2) =
        V.comp h0 (V.comp k (V.tensorHom g1 g2)) := by
      intro A1 A2 B1 B2 C1 D1 h0 k g1 g2
      rw [V.comp_assoc h0, V.comp_assoc k, ← V.tensor_comp, V.comp_id, V.id_comp]
    exact hfin (E.cartIso f (E.pb f x) z).hom
      ((unGrothFiber E c).comp (E.pb f x) (E.pb f y) (E.pb f z))
      (pbHom E f y z) (pbHom E f x y)
  exact hLHS.trans (hL.trans ((heq_of_eq hRHS).trans hR))

def unGrothReindex {V : VBase} {C : SmallCat} (E : GradedVFibration V C)
    {c d : C.Obj} (f : C.Hom c d) :
    VFunctor (unGrothFiber E d) (unGrothFiber E c) where
  obj := E.pb f
  map := pbHom E f
  map_id := pbHom_id E f
  map_comp := pbHom_comp E f

lemma unGroth_reindex_id {V : VBase} {C : SmallCat} (E : GradedVFibration V C) (c : C.Obj) :
    unGrothReindex E (C.id c) = VFunctor.id (unGrothFiber E c) := by
  apply eq_of_heq
  refine vfunctor_heq rfl rfl _ _ (heq_of_eq (funext (E.pb_id c))) ?_
  have hH : (fun x y => (unGrothFiber E c).hom x y) = (fun x y => (unGrothFiber E c).hom x y) := rfl
  have hK : (fun x y => (unGrothFiber E c).hom (E.pb (C.id c) x) (E.pb (C.id c) y)) =
      (fun x y => (unGrothFiber E c).hom x y) := by
    funext x y; rw [E.pb_id c x, E.pb_id c y]
  refine vhom_fun2_heq hH hK _ _ (fun x y => ?_)
  dsimp only [unGrothFiber] at x y
  have hpx : E.pb (C.id c) x = x := E.pb_id c x
  have hpy : E.pb (C.id c) y = y := E.pb_id c y
  have hc_x_hom : HEq (E.cartIso (C.id c) (E.pb (C.id c) x) x).hom (V.id (E.hom (C.id c) x x)) := by
    have aux : ∀ (u : E.FiberOb c), u = x →
        HEq (E.cartIso (C.id c) u x).hom (V.id (E.hom (C.id c) x x)) := by
      intro u hu; rw [hu]
      exact (heq_of_eq (E.cartIso_id c x x)).trans
        (vhom_ndrec_dom_heq (fun z => E.hom (C.id c) x z) (E.pb_id c x).symm (V.id (E.hom (C.id c) x x)))
    exact aux (E.pb (C.id c) x) hpx
  have hc_inv : HEq (E.cartIso (C.id c) (E.pb (C.id c) x) y).inv
      (V.id (E.hom (C.id c) x y)) := by
    have h_hom_id : (E.cartIso (C.id c) x y).hom =
        Eq.ndrec (motive := fun z => V.Hom (E.hom (C.id c) x z) (E.hom (C.id c) x y))
          (V.id (E.hom (C.id c) x y)) hpy.symm :=
      E.cartIso_id c x y
    have hc_y : HEq (E.cartIso (C.id c) x y).hom (V.id (E.hom (C.id c) x y)) :=
      (heq_of_eq h_hom_id).trans (vhom_ndrec_dom_heq _ hpy.symm _)
    have h_inv_y : HEq (E.cartIso (C.id c) x y).inv (V.id (E.hom (C.id c) x y)) := by
      have h_eq : V.comp (E.cartIso (C.id c) x y).inv (E.cartIso (C.id c) x y).hom =
          V.id (E.hom (C.id c) x (E.pb (C.id c) y)) := (E.cartIso (C.id c) x y).inv_hom
      have h_id_comp : HEq (V.comp (E.cartIso (C.id c) x y).inv (E.cartIso (C.id c) x y).hom)
          (V.comp (E.cartIso (C.id c) x y).inv (V.id (E.hom (C.id c) x y))) := by
        refine vcomp_heq ?_ rfl rfl (HEq.refl _) hc_y
        rw [hpy]
      have h_left : HEq (V.comp (E.cartIso (C.id c) x y).inv (V.id (E.hom (C.id c) x y)))
          (V.id (E.hom (C.id c) x y)) := by
        refine h_id_comp.symm.trans ?_
        exact (heq_of_eq h_eq).trans (vid_heq (by rw [hpy]))
      rw [V.comp_id] at h_left
      exact h_left
    have h_inv_iso : HEq (E.cartIso (C.id c) (E.pb (C.id c) x) y).inv (E.cartIso (C.id c) x y).inv := by
      have aux : ∀ (u : E.FiberOb c), u = x →
          HEq (E.cartIso (C.id c) u y).inv (E.cartIso (C.id c) x y).inv := by
        intro u hu; subst hu; rfl
      exact aux (E.pb (C.id c) x) hpx
    exact h_inv_iso.trans h_inv_y
  have hpb_u : HEq (pbUnit E (C.id c) x) (E.id c x) := by
    unfold pbUnit
    have heid : HEq (E.id c (E.pb (C.id c) x)) (E.id c x) := by rw [hpx]
    have h1 := vcomp_heq rfl (by rw [hpx]) (by rw [hpx]) hc_x_hom heid
    refine h1.trans ?_
    rw [V.id_comp]
  dsimp only [unGrothReindex, VFunctor.id]
  unfold pbHom
  have hBody : HEq
      (V.comp
        (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id c) x y) (E.hom (C.id c) (E.pb (C.id c) x) x))
            (E.hom h (E.pb (C.id c) x) y))
          (E.comp (C.id c) (C.id c) (E.pb (C.id c) x) x y) (C.id_comp (C.id c)))
        (V.comp (V.tensorHom (V.id (E.hom (C.id c) x y)) (pbUnit E (C.id c) x))
          (V.runitInv (E.hom (C.id c) x y))))
      (V.id (E.hom (C.id c) x y)) := by
    have hnd_comp := vhom_ndrec_heq (fun h => E.hom h (E.pb (C.id c) x) y) (C.id_comp (C.id c))
      (E.comp (C.id c) (C.id c) (E.pb (C.id c) x) x y)
    have h_pbx : HEq (E.comp (C.id c) (C.id c) (E.pb (C.id c) x) x y) (E.comp (C.id c) (C.id c) x x y) := by
      rw [hpx]
    have h_right : HEq
        (V.comp (V.tensorHom (V.id (E.hom (C.id c) x y)) (pbUnit E (C.id c) x))
          (V.runitInv (E.hom (C.id c) x y)))
        (V.comp (V.tensorHom (V.id (E.hom (C.id c) x y)) (E.id c x))
          (V.runitInv (E.hom (C.id c) x y))) :=
      vcomp_heq rfl rfl (by rw [hpx])
        (vtensor_heq rfl rfl rfl (by rw [hpx]) (HEq.refl (V.id (E.hom (C.id c) x y))) hpb_u)
        (HEq.refl (V.runitInv (E.hom (C.id c) x y)))
    have h1 := vcomp_heq rfl (by rw [hpx]) (by rw [hpx, C.id_comp (C.id c)]) (hnd_comp.trans h_pbx) h_right
    refine h1.trans ?_
    rw [← V.comp_assoc, E.comp_id (C.id c) x y]
    have hnd := vhom_ndrec_heq (fun h => E.hom h x y) (C.id_comp (C.id c)).symm (V.runit (E.hom (C.id c) x y))
    have h2 := vcomp_heq rfl rfl (by rw [C.id_comp (C.id c)]) hnd (HEq.refl (V.runitInv (E.hom (C.id c) x y)))
    refine h2.trans ?_
    rw [V.runit_inv_hom]
  have hFull := vcomp_heq rfl (by rw [hpx]) (by rw [hpx, hpy]) hc_inv hBody
  refine hFull.trans ?_
  rw [V.id_comp]
  exact HEq.rfl

lemma unGroth_reindex_comp {V : VBase} {C : SmallCat} (E : GradedVFibration V C)
    {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) :
    unGrothReindex E (C.comp g f) = VFunctor.comp (unGrothReindex E f) (unGrothReindex E g) := by
  apply eq_of_heq
  refine vfunctor_heq rfl rfl _ _ (heq_of_eq (funext (E.pb_comp g f))) ?_
  have hH : (fun x y => (unGrothFiber E c).hom x y) = (fun x y => (unGrothFiber E c).hom x y) := rfl
  have hK : (fun x y => (unGrothFiber E a).hom (E.pb (C.comp g f) x) (E.pb (C.comp g f) y)) =
      (fun x y => (unGrothFiber E a).hom (E.pb f (E.pb g x)) (E.pb f (E.pb g y))) := by
    funext x y; rw [E.pb_comp g f x, E.pb_comp g f y]
  refine vhom_fun2_heq hH hK _ _ (fun x y => ?_)
  dsimp only [unGrothFiber] at x y
  have hpx : E.pb (C.comp g f) x = E.pb f (E.pb g x) := E.pb_comp g f x
  have hpy : E.pb (C.comp g f) y = E.pb f (E.pb g y) := E.pb_comp g f y
  have hUnit : HEq (pbUnit E (C.comp g f) x)
      (V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) x)
        (V.comp (V.tensorHom (pbUnit E g x) (pbUnit E f (E.pb g x))) (V.runitInv V.unit))) := by
    have hC := E.cartIso_comp g f (E.pb f (E.pb g x)) (E.pb g x) x
    have hC' := congrArg
      (fun m => V.comp m (V.comp (V.tensorHom (E.id b (E.pb g x)) (E.id a (E.pb f (E.pb g x)))) (V.runitInv V.unit)))
      hC
    dsimp only at hC'
    have hCL :
        V.comp
          (V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) x)
            (V.tensorHom (E.cartIso g (E.pb g x) x).hom (E.cartIso f (E.pb f (E.pb g x)) (E.pb g x)).hom))
          (V.comp (V.tensorHom (E.id b (E.pb g x)) (E.id a (E.pb f (E.pb g x)))) (V.runitInv V.unit)) =
        V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) x)
          (V.comp (V.tensorHom (pbUnit E g x) (pbUnit E f (E.pb g x))) (V.runitInv V.unit)) := by
      rw [V.comp_assoc (E.comp g f _ _ _), ← V.comp_assoc (V.tensorHom _ _), ← V.tensor_comp]
      rfl
    rw [hCL] at hC'
    have hCR : HEq
        (V.comp
          (V.comp (E.cartIso (C.comp g f) (E.pb f (E.pb g x)) x).hom
            (Eq.ndrec
              (motive := fun w =>
                V.Hom (V.tensor (E.hom (C.id b) (E.pb g x) (E.pb g x))
                    (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
                  (E.hom (C.id a) (E.pb f (E.pb g x)) w))
              (V.comp
                (Eq.ndrec
                  (motive := fun h =>
                    V.Hom (V.tensor (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)))
                        (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
                      (E.hom h (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
                  (E.comp (C.id a) (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)))
                  (C.id_comp (C.id a)))
                (V.tensorHom (pbHom E f (E.pb g x) (E.pb g x))
                  (V.id (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))))
              (E.pb_comp g f x).symm))
          (V.comp (V.tensorHom (E.id b (E.pb g x)) (E.id a (E.pb f (E.pb g x)))) (V.runitInv V.unit)))
        (pbUnit E (C.comp g f) x) := by
      have h1 : HEq
          (V.comp
            (Eq.ndrec
              (motive := fun w =>
                V.Hom (V.tensor (E.hom (C.id b) (E.pb g x) (E.pb g x))
                    (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
                  (E.hom (C.id a) (E.pb f (E.pb g x)) w))
              (V.comp
                (Eq.ndrec
                  (motive := fun h =>
                    V.Hom (V.tensor (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)))
                        (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
                      (E.hom h (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
                  (E.comp (C.id a) (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)))
                  (C.id_comp (C.id a)))
                (V.tensorHom (pbHom E f (E.pb g x) (E.pb g x))
                  (V.id (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))))
              (E.pb_comp g f x).symm)
            (V.comp (V.tensorHom (E.id b (E.pb g x)) (E.id a (E.pb f (E.pb g x)))) (V.runitInv V.unit)))
          (E.id a (E.pb f (E.pb g x))) := by
        have hnd := vhom_ndrec_heq (fun w => E.hom (C.id a) (E.pb f (E.pb g x)) w)
          (E.pb_comp g f x).symm
          (V.comp
            (Eq.ndrec
              (motive := fun h =>
                V.Hom (V.tensor (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)))
                    (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
                  (E.hom h (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
              (E.comp (C.id a) (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)))
              (C.id_comp (C.id a)))
            (V.tensorHom (pbHom E f (E.pb g x) (E.pb g x))
              (V.id (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))))
        refine HEq.trans (vcomp_heq rfl rfl (by rw [hpx]) hnd (HEq.refl _)) ?_
        apply heq_of_eq
        rw [V.comp_assoc, ← V.comp_assoc (V.tensorHom (pbHom E f _ _) _), ← V.tensor_comp,
          pbHom_id E f (E.pb g x), V.id_comp]
        have haux : ∀ (K : VCat V) (z : K.Ob),
            V.comp (K.comp z z z) (V.comp (V.tensorHom (K.id z) (K.id z)) (V.runitInv V.unit)) = K.id z := by
          intro K z
          have hsplit : V.tensorHom (K.id z) (K.id z) =
              V.comp (V.tensorHom (V.id (K.hom z z)) (K.id z)) (V.tensorHom (K.id z) (V.id V.unit)) := by
            rw [← V.tensor_comp, V.comp_id, V.id_comp]
          rw [hsplit, V.comp_assoc (V.tensorHom (V.id (K.hom z z)) (K.id z)),
            ← V.comp_assoc (K.comp z z z), K.comp_id, ← V.comp_assoc (V.runit (K.hom z z)),
            ← V.runit_nat, V.comp_assoc (K.id z), V.runit_inv_hom, V.comp_id]
        exact haux (unGrothFiber E a) (E.pb f (E.pb g x))
      have hc_eq : HEq (E.cartIso (C.comp g f) (E.pb f (E.pb g x)) x).hom
          (E.cartIso (C.comp g f) (E.pb (C.comp g f) x) x).hom := by
        have aux : ∀ (u : E.FiberOb a), u = E.pb f (E.pb g x) →
            HEq (E.cartIso (C.comp g f) (E.pb f (E.pb g x)) x).hom (E.cartIso (C.comp g f) u x).hom := by
          intro u hu; subst hu; rfl
        exact aux (E.pb (C.comp g f) x) hpx
      have hid_eq : HEq (E.id a (E.pb f (E.pb g x))) (E.id a (E.pb (C.comp g f) x)) := by
        have aux : ∀ (u : E.FiberOb a), u = E.pb f (E.pb g x) →
            HEq (E.id a (E.pb f (E.pb g x))) (E.id a u) := by
          intro u hu; subst hu; rfl
        exact aux (E.pb (C.comp g f) x) hpx
      have h2 : HEq
          (V.comp (E.cartIso (C.comp g f) (E.pb f (E.pb g x)) x).hom
            (V.comp
              (Eq.ndrec
                (motive := fun w =>
                  V.Hom (V.tensor (E.hom (C.id b) (E.pb g x) (E.pb g x))
                      (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
                    (E.hom (C.id a) (E.pb f (E.pb g x)) w))
                (V.comp
                  (Eq.ndrec
                    (motive := fun h =>
                      V.Hom (V.tensor (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)))
                          (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
                        (E.hom h (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
                    (E.comp (C.id a) (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)))
                    (C.id_comp (C.id a)))
                  (V.tensorHom (pbHom E f (E.pb g x) (E.pb g x))
                    (V.id (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))))
                (E.pb_comp g f x).symm)
              (V.comp (V.tensorHom (E.id b (E.pb g x)) (E.id a (E.pb f (E.pb g x)))) (V.runitInv V.unit))))
          (pbUnit E (C.comp g f) x) := by
        refine vcomp_heq rfl ?_ ?_ hc_eq (h1.trans hid_eq)
        · rw [hpx]
        · rw [hpx]
      rw [V.comp_assoc]
      exact h2
    exact ((heq_of_eq hC').trans hCR).symm
  have hLHS1 : HEq
      (V.comp (E.cartIso (C.comp g f) (E.pb (C.comp g f) x) y).hom (pbHom E (C.comp g f) x y))
      (V.comp (E.comp (C.id c) (C.comp g f) (E.pb f (E.pb g x)) x y)
        (V.comp
          (V.tensorHom (V.id (E.hom (C.id c) x y))
            (V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) x)
              (V.comp (V.tensorHom (pbUnit E g x) (pbUnit E f (E.pb g x))) (V.runitInv V.unit))))
          (V.runitInv (E.hom (C.id c) x y)))) := by
    unfold pbHom
    rw [← V.comp_assoc (E.cartIso (C.comp g f) _ _).hom, (E.cartIso (C.comp g f) _ _).hom_inv, V.id_comp]
    have hcomp_c : HEq (E.comp (C.id c) (C.comp g f) (E.pb (C.comp g f) x) x y)
        (E.comp (C.id c) (C.comp g f) (E.pb f (E.pb g x)) x y) := by
      rw [hpx]
    have hnd := vhom_ndrec_heq
      (fun h => E.hom h (E.pb (C.comp g f) x) y) (C.id_comp (C.comp g f))
      (E.comp (C.id c) (C.comp g f) (E.pb (C.comp g f) x) x y)
    refine vcomp_heq rfl (by rw [hpx]) (by rw [hpx, C.id_comp (C.comp g f)]) (hnd.trans hcomp_c) ?_
    exact vcomp_heq rfl rfl (by rw [hpx]) (vtensor_heq rfl rfl rfl (by rw [hpx]) (HEq.refl _) hUnit) (HEq.refl _)
  have hAssocStep :
      V.comp (E.comp (C.id c) (C.comp g f) (E.pb f (E.pb g x)) x y)
        (V.comp
          (V.tensorHom (V.id (E.hom (C.id c) x y))
            (V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) x)
              (V.comp (V.tensorHom (pbUnit E g x) (pbUnit E f (E.pb g x))) (V.runitInv V.unit))))
          (V.runitInv (E.hom (C.id c) x y))) =
      Eq.ndrec (motive := fun k => V.Hom (E.hom (C.id c) x y) (E.hom k (E.pb f (E.pb g x)) y))
        (V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) y)
          (V.comp
            (V.tensorHom
              (V.comp (E.cartIso g (E.pb g x) y).hom (pbHom E g x y))
              (pbUnit E f (E.pb g x)))
            (V.runitInv (E.hom (C.id c) x y))))
        (C.id_comp (C.comp g f)).symm := by
    have h1 :
        V.comp
          (V.tensorHom (V.id (E.hom (C.id c) x y))
            (V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) x)
              (V.comp (V.tensorHom (pbUnit E g x) (pbUnit E f (E.pb g x))) (V.runitInv V.unit))))
          (V.runitInv (E.hom (C.id c) x y)) =
        V.comp
          (V.tensorHom (V.id (E.hom (C.id c) x y)) (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) x))
          (V.comp (V.assoc (E.hom (C.id c) x y) (E.hom g (E.pb g x) x) (E.hom f (E.pb f (E.pb g x)) (E.pb g x)))
            (V.comp
              (V.tensorHom
                (V.comp (V.tensorHom (V.id (E.hom (C.id c) x y)) (pbUnit E g x))
                  (V.runitInv (E.hom (C.id c) x y)))
                (pbUnit E f (E.pb g x)))
              (V.runitInv (E.hom (C.id c) x y)))) := by
      let X := E.hom (C.id c) x y
      have hs1 : V.tensorHom (V.id X)
          (V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) x)
            (V.comp (V.tensorHom (pbUnit E g x) (pbUnit E f (E.pb g x))) (V.runitInv V.unit))) =
          V.comp (V.tensorHom (V.id X) (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) x))
            (V.tensorHom (V.id X)
              (V.comp (V.tensorHom (pbUnit E g x) (pbUnit E f (E.pb g x))) (V.runitInv V.unit))) := by
        rw [← V.tensor_comp, V.id_comp]
      have hs2 : V.tensorHom (V.id X)
          (V.comp (V.tensorHom (pbUnit E g x) (pbUnit E f (E.pb g x))) (V.runitInv V.unit)) =
          V.comp (V.tensorHom (V.id X) (V.tensorHom (pbUnit E g x) (pbUnit E f (E.pb g x))))
            (V.tensorHom (V.id X) (V.runitInv V.unit)) := by
        rw [← V.tensor_comp, V.id_comp]
      rw [hs1, hs2, V.comp_assoc (V.tensorHom (V.id X) (E.comp _ _ _ _ _))]
      congr 1
      rw [V.comp_assoc (V.tensorHom (V.id X) (V.tensorHom _ _)), ← assoc_runitInv X V.unit]
      rw [V.comp_assoc (V.assoc X V.unit V.unit)]
      rw [← V.comp_assoc (V.tensorHom (V.id X) (V.tensorHom _ _)) (V.assoc _ _ _)]
      rw [V.assoc_nat, V.comp_assoc (V.assoc _ _ _), runitInv_tensor_unit]
      rw [← V.comp_assoc (V.tensorHom (V.tensorHom (V.id X) (pbUnit E g x)) _), ← V.tensor_comp, V.comp_id]
    rw [h1, ← V.comp_assoc (E.comp (C.id c) (C.comp g f) _ _ _),
      ← V.comp_assoc (V.comp (E.comp (C.id c) (C.comp g f) _ _ _) (V.tensorHom _ _)) (V.assoc _ _ _)]
    rw [E.comp_assoc (C.id c) g f (E.pb f (E.pb g x)) (E.pb g x) x y]
    apply eq_of_heq
    have hnd1 := vhom_ndrec_heq (fun k => E.hom k (E.pb f (E.pb g x)) y) (C.comp_assoc (C.id c) g f)
      (V.comp (E.comp (C.comp (C.id c) g) f (E.pb f (E.pb g x)) (E.pb g x) y)
        (V.tensorHom (E.comp (C.id c) g (E.pb g x) x y) (V.id (E.hom f (E.pb f (E.pb g x)) (E.pb g x)))))
    have hnd2 := vhom_ndrec_heq (fun k => E.hom k (E.pb f (E.pb g x)) y)
      (C.id_comp (C.comp g f)).symm
      (V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) y)
        (V.comp
          (V.tensorHom (V.comp (E.cartIso g (E.pb g x) y).hom (pbHom E g x y)) (pbUnit E f (E.pb g x)))
          (V.runitInv (E.hom (C.id c) x y))))
    refine (vcomp_heq rfl rfl (by rw [C.comp_assoc (C.id c) g f]) hnd1 (HEq.refl _)).trans ?_
    refine HEq.trans ?_ hnd2.symm
    rw [V.comp_assoc (E.comp (C.comp (C.id c) g) f _ _ _)]
    rw [← V.comp_assoc (V.tensorHom (E.comp _ _ _ _ _) _)]
    rw [← V.tensor_comp, V.id_comp]
    have hcomp_gf : HEq (E.comp (C.comp (C.id c) g) f (E.pb f (E.pb g x)) (E.pb g x) y)
        (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) y) := by
      rw [C.id_comp g]
    have hpb_g_hom : HEq
        (V.comp (E.comp (C.id c) g (E.pb g x) x y)
          (V.comp (V.tensorHom (V.id (E.hom (C.id c) x y)) (pbUnit E g x))
            (V.runitInv (E.hom (C.id c) x y))))
        (V.comp (E.cartIso g (E.pb g x) y).hom (pbHom E g x y)) := by
      unfold pbHom
      rw [← V.comp_assoc (E.cartIso g (E.pb g x) y).hom, (E.cartIso g (E.pb g x) y).hom_inv, V.id_comp]
      exact vcomp_heq rfl rfl (by rw [C.id_comp g])
        (vhom_ndrec_heq (fun k => E.hom k (E.pb g x) y) (C.id_comp g) (E.comp (C.id c) g (E.pb g x) x y)).symm
        (HEq.refl _)
    refine vcomp_heq rfl ?_ ?_ hcomp_gf ?_
    · rw [C.id_comp g]
    · rw [C.id_comp g]
    · refine vcomp_heq rfl rfl ?_ ?_ (HEq.refl _)
      · rw [C.id_comp g]
      · refine vtensor_heq rfl ?_ rfl rfl hpb_g_hom (HEq.refl _)
        rw [C.id_comp g]
  have hRHS_step :
      V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) y)
        (V.comp
          (V.tensorHom
            (V.comp (E.cartIso g (E.pb g x) y).hom (pbHom E g x y))
            (pbUnit E f (E.pb g x)))
          (V.runitInv (E.hom (C.id c) x y))) =
      V.comp (E.cartIso (C.comp g f) (E.pb f (E.pb g x)) y).hom
        (Eq.ndrec (motive := fun w => V.Hom (E.hom (C.id c) x y) (E.hom (C.id a) (E.pb f (E.pb g x)) w))
          (V.comp (pbHom E f (E.pb g x) (E.pb g y)) (pbHom E g x y))
          hpy.symm) := by
    have hCart := E.cartIso_comp g f (E.pb f (E.pb g x)) (E.pb g x) y
    have hCart' := congrArg
      (fun m => V.comp m (V.comp (V.tensorHom (pbHom E g x y) (E.id a (E.pb f (E.pb g x))))
        (V.runitInv (E.hom (C.id c) x y))))
      hCart
    dsimp only at hCart'
    have hCL :
        V.comp
          (V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) y)
            (V.tensorHom (E.cartIso g (E.pb g x) y).hom (E.cartIso f (E.pb f (E.pb g x)) (E.pb g x)).hom))
          (V.comp (V.tensorHom (pbHom E g x y) (E.id a (E.pb f (E.pb g x))))
            (V.runitInv (E.hom (C.id c) x y))) =
        V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) y)
          (V.comp
            (V.tensorHom
              (V.comp (E.cartIso g (E.pb g x) y).hom (pbHom E g x y))
              (pbUnit E f (E.pb g x)))
            (V.runitInv (E.hom (C.id c) x y))) := by
      rw [V.comp_assoc (E.comp g f _ _ _), ← V.comp_assoc (V.tensorHom _ _), ← V.tensor_comp]
      rfl
    rw [hCL] at hCart'
    rw [hCart', V.comp_assoc (E.cartIso (C.comp g f) _ _).hom]
    congr 1
    apply eq_of_heq
    let hL_term : V.Hom
        (V.tensor (E.hom (C.id b) (E.pb g x) (E.pb g y))
          (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
        (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g y))) :=
      V.comp
        (Eq.ndrec
          (motive := fun h =>
            V.Hom (V.tensor (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g y)))
                (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x))))
              (E.hom h (E.pb f (E.pb g x)) (E.pb f (E.pb g y))))
          (E.comp (C.id a) (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)) (E.pb f (E.pb g y)))
          (C.id_comp (C.id a)))
        (V.tensorHom (pbHom E f (E.pb g x) (E.pb g y))
          (V.id (E.hom (C.id a) (E.pb f (E.pb g x)) (E.pb f (E.pb g x)))))
    have hnd := vhom_ndrec_heq (fun w => E.hom (C.id a) (E.pb f (E.pb g x)) w)
      (E.pb_comp g f y).symm hL_term
    have hstep := vcomp_heq rfl rfl (by rw [hpy]) hnd
      (HEq.refl (V.comp (V.tensorHom (pbHom E g x y) (E.id a (E.pb f (E.pb g x))))
        (V.runitInv (E.hom (C.id c) x y))))
    have hR_strip := (vhom_ndrec_heq (fun w => E.hom (C.id a) (E.pb f (E.pb g x)) w)
      hpy.symm (V.comp (pbHom E f (E.pb g x) (E.pb g y)) (pbHom E g x y))).symm
    refine hstep.trans (HEq.trans ?_ hR_strip)
    apply heq_of_eq
    rw [V.comp_assoc, ← V.comp_assoc (V.tensorHom (pbHom E f _ _) _), ← V.tensor_comp, V.id_comp]
    have haux : ∀ (K : VCat V) (z w : K.Ob) {B : V.Obj} (m : V.Hom B (K.hom z w)),
        V.comp (K.comp z z w) (V.comp (V.tensorHom m (K.id z)) (V.runitInv B)) = m := by
      intro K z w B m
      have hsplit : V.tensorHom m (K.id z) =
          V.comp (V.tensorHom (V.id (K.hom z w)) (K.id z)) (V.tensorHom m (V.id V.unit)) := by
        rw [← V.tensor_comp, V.id_comp, V.comp_id]
      rw [hsplit, V.comp_assoc (V.tensorHom (V.id (K.hom z w)) (K.id z)),
        ← V.comp_assoc (K.comp z z w), K.comp_id, ← V.comp_assoc (V.runit (K.hom z w)),
        ← V.runit_nat, V.comp_assoc m, V.runit_inv_hom, V.comp_id]
    exact haux (unGrothFiber E a) (E.pb f (E.pb g x)) (E.pb f (E.pb g y))
      (V.comp (pbHom E f (E.pb g x) (E.pb g y)) (pbHom E g x y))
  have hFinal : HEq
      (V.comp (E.cartIso (C.comp g f) (E.pb (C.comp g f) x) y).hom (pbHom E (C.comp g f) x y))
      (V.comp (E.cartIso (C.comp g f) (E.pb (C.comp g f) x) y).hom
        (Eq.ndrec (motive := fun w => V.Hom (E.hom (C.id c) x y) (E.hom (C.id a) (E.pb (C.comp g f) x) w))
          (Eq.ndrec (motive := fun u => V.Hom (E.hom (C.id c) x y) (E.hom (C.id a) u (E.pb f (E.pb g y))))
            (V.comp (pbHom E f (E.pb g x) (E.pb g y)) (pbHom E g x y))
            hpx.symm)
          hpy.symm)) := by
    have hndA := vhom_ndrec_heq (fun k => E.hom k (E.pb f (E.pb g x)) y)
      (C.id_comp (C.comp g f)).symm
      (V.comp (E.comp g f (E.pb f (E.pb g x)) (E.pb g x) y)
        (V.comp
          (V.tensorHom
            (V.comp (E.cartIso g (E.pb g x) y).hom (pbHom E g x y))
            (pbUnit E f (E.pb g x)))
          (V.runitInv (E.hom (C.id c) x y))))
    have hFinal_rhs :
        HEq
          (V.comp (E.cartIso (C.comp g f) (E.pb f (E.pb g x)) y).hom
            (Eq.ndrec (motive := fun w => V.Hom (E.hom (C.id c) x y) (E.hom (C.id a) (E.pb f (E.pb g x)) w))
              (V.comp (pbHom E f (E.pb g x) (E.pb g y)) (pbHom E g x y))
              hpy.symm))
          (V.comp (E.cartIso (C.comp g f) (E.pb (C.comp g f) x) y).hom
            (Eq.ndrec (motive := fun w => V.Hom (E.hom (C.id c) x y) (E.hom (C.id a) (E.pb (C.comp g f) x) w))
              (Eq.ndrec (motive := fun u => V.Hom (E.hom (C.id c) x y) (E.hom (C.id a) u (E.pb f (E.pb g y))))
                (V.comp (pbHom E f (E.pb g x) (E.pb g y)) (pbHom E g x y))
                hpx.symm)
              hpy.symm)) := by
      have aux : ∀ (u : E.FiberOb a) (hu : u = E.pb f (E.pb g x)),
          HEq
            (V.comp (E.cartIso (C.comp g f) (E.pb f (E.pb g x)) y).hom
              (Eq.ndrec (motive := fun w => V.Hom (E.hom (C.id c) x y) (E.hom (C.id a) (E.pb f (E.pb g x)) w))
                (V.comp (pbHom E f (E.pb g x) (E.pb g y)) (pbHom E g x y))
                hpy.symm))
            (V.comp (E.cartIso (C.comp g f) u y).hom
              (Eq.ndrec (motive := fun w => V.Hom (E.hom (C.id c) x y) (E.hom (C.id a) u w))
                (Eq.ndrec (motive := fun u' => V.Hom (E.hom (C.id c) x y) (E.hom (C.id a) u' (E.pb f (E.pb g y))))
                  (V.comp (pbHom E f (E.pb g x) (E.pb g y)) (pbHom E g x y))
                  hu.symm)
                hpy.symm)) := by
        intro u hu; subst hu; rfl
      exact aux (E.pb (C.comp g f) x) hpx
    exact hLHS1.trans ((heq_of_eq hAssocStep).trans (hndA.trans ((heq_of_eq hRHS_step).trans hFinal_rhs)))
  have hFinalEq := eq_of_heq hFinal
  have hCancelled := viso_cancel_left (E.cartIso (C.comp g f) (E.pb (C.comp g f) x) y) hFinalEq
  change pbHom E (C.comp g f) x y ≍ V.comp (pbHom E f (E.pb g x) (E.pb g y)) (pbHom E g x y)
  rw [hCancelled]
  refine (vhom_ndrec_heq (fun w => E.hom (C.id a) (E.pb (C.comp g f) x) w) hpy.symm _).trans ?_
  exact vhom_ndrec_heq (fun u => E.hom (C.id a) u (E.pb f (E.pb g y))) hpx.symm _

def unGrothV {V : VBase} (C : SmallCat) (E : GradedVFibration V C) : IndexedVCat V C where
  fiber := unGrothFiber E
  reindex := unGrothReindex E
  reindex_id := unGroth_reindex_id E
  reindex_comp := unGroth_reindex_comp E

lemma unGroth_groth_fiber {V : VBase} {C : SmallCat} (F : IndexedVCat V C) (c : C.Obj) :
    unGrothFiber (grothV C F) c = F.fiber c := by
  refine vcat_ext rfl ?_ ?_ ?_
  · exact heq_of_eq (by funext x y; change (F.fiber c).hom x ((F.reindex (C.id c)).obj y) = (F.fiber c).hom x y; rw [F.reindex_id c]; rfl)
  · exact grothId_fun_heq (F.fiber c) (F.reindex (C.id c)) (F.reindex_id c)
  · have hH : (unGrothFiber (grothV C F) c).hom = (F.fiber c).hom := by
      funext x y; change (F.fiber c).hom x ((F.reindex (C.id c)).obj y) = (F.fiber c).hom x y
      rw [F.reindex_id c]; rfl
    refine vhom_fun3_heq hH _ _ (fun x y z => ?_)
    have hnd := vhom_ndrec_heq (fun h => (F.fiber c).hom x ((F.reindex h).obj z)) (C.id_comp (C.id c))
      (grothComp (F.fiber c) (F.fiber c) (F.fiber c)
        (F.reindex (C.id c)) (F.reindex (C.id c)) (F.reindex (C.comp (C.id c) (C.id c)))
        (F.reindex_comp (C.id c) (C.id c)) x y z)
    have hgc := grothComp_heq (F.fiber c) (F.fiber c) (F.fiber c)
      (F.reindex (C.id c)) (F.reindex (C.id c)) (F.reindex (C.comp (C.id c) (C.id c)))
      (F.reindex_comp (C.id c) (C.id c)) x y z
    have hstep : HEq
        (V.comp ((F.fiber c).comp x ((F.reindex (C.id c)).obj y) ((F.reindex (C.id c)).obj ((F.reindex (C.id c)).obj z)))
          (V.tensorHom ((F.reindex (C.id c)).map y ((F.reindex (C.id c)).obj z))
            (V.id ((F.fiber c).hom x ((F.reindex (C.id c)).obj y)))))
        (V.comp ((F.fiber c).comp x y z) (V.tensorHom (V.id ((F.fiber c).hom y z)) (V.id ((F.fiber c).hom x y)))) := by
      have aux : ∀ (G : VFunctor (F.fiber c) (F.fiber c)), G = VFunctor.id (F.fiber c) →
          HEq
            (V.comp ((F.fiber c).comp x (G.obj y) (G.obj (G.obj z)))
              (V.tensorHom (G.map y (G.obj z)) (V.id ((F.fiber c).hom x (G.obj y)))))
            (V.comp ((F.fiber c).comp x y z) (V.tensorHom (V.id ((F.fiber c).hom y z)) (V.id ((F.fiber c).hom x y)))) := by
        intro G hG; subst hG; rfl
      exact aux (F.reindex (C.id c)) (F.reindex_id c)
    refine hnd.trans (hgc.trans (hstep.trans ?_))
    rw [V.tensor_id, V.comp_id]

lemma unGroth_groth {V : VBase} {C : SmallCat} (F : IndexedVCat V C) :
    unGrothV C (grothV C F) = F := by
  refine indexedVCat_ext (funext (unGroth_groth_fiber F)) (fun c d f => ?_)
  refine vfunctor_heq (unGroth_groth_fiber F d) (unGroth_groth_fiber F c) _ _ (HEq.refl _) ?_
  have hH : (fun x y => (unGrothFiber (grothV C F) d).hom x y) = (fun x y => (F.fiber d).hom x y) := by
    funext x y; change (F.fiber d).hom x ((F.reindex (C.id d)).obj y) = (F.fiber d).hom x y
    rw [F.reindex_id d]; rfl
  have hK : (fun x y => (unGrothFiber (grothV C F) c).hom ((F.reindex f).obj x) ((F.reindex f).obj y)) =
      (fun x y => (F.fiber c).hom ((F.reindex f).obj x) ((F.reindex f).obj y)) := by
    funext x y; change (F.fiber c).hom ((F.reindex f).obj x) ((F.reindex (C.id c)).obj ((F.reindex f).obj y)) = _
    rw [F.reindex_id c]; rfl
  refine vhom_fun2_heq hH hK _ _ (fun x y => ?_)
  dsimp only [unGrothFiber] at x y
  let fx := (F.reindex f).obj x
  let fy := (F.reindex f).obj y
  have hid_y : (F.reindex (C.id d)).obj y = y := by rw [F.reindex_id d]; rfl
  have hid_fx : (F.reindex (C.id c)).obj fx = fx := by rw [F.reindex_id c]; rfl
  have hid_fy : (F.reindex (C.id c)).obj fy = fy := by rw [F.reindex_id c]; rfl
  have hf_idy : (F.reindex f).obj ((F.reindex (C.id d)).obj y) = fy := by rw [hid_y]
  have hmap_f : HEq ((F.reindex f).map x ((F.reindex (C.id d)).obj y)) ((F.reindex f).map x y) := by
    rw [hid_y]
  have hcomp_c : HEq ((F.fiber c).comp fx fx ((F.reindex f).obj ((F.reindex (C.id d)).obj y)))
      ((F.fiber c).comp fx fx fy) := by
    rw [hid_y]
  have hpbU : HEq (pbUnit (grothV C F) f x) ((F.fiber c).id fx) := by
    unfold pbUnit
    have hc := vcomp_heq rfl (by rw [hid_fx]) rfl
      (grothCartIso_hom_heq (F.fiber c) (F.reindex (C.id c)) (F.reindex_id c) (F.reindex f) fx x)
      (grothId_heq (F.fiber c) (F.reindex (C.id c)) (F.reindex_id c) fx)
    refine hc.trans ?_
    rw [V.id_comp]
  change pbHom (grothV C F) f x y ≍ (F.reindex f).map x y
  unfold pbHom
  have hMid : HEq
      (V.comp
        (Eq.ndrec (motive := fun h => V.Hom (V.tensor ((F.fiber d).hom x ((F.reindex (C.id d)).obj y))
            ((F.fiber c).hom fx ((F.reindex f).obj x)))
            ((F.fiber c).hom fx ((F.reindex h).obj y)))
          (grothComp (F.fiber c) (F.fiber d) (F.fiber d)
            (F.reindex f) (F.reindex (C.id d)) (F.reindex (C.comp (C.id d) f))
            (F.reindex_comp (C.id d) f) fx x y)
          (C.id_comp f))
        (V.comp (V.tensorHom (V.id ((F.fiber d).hom x ((F.reindex (C.id d)).obj y))) (pbUnit (grothV C F) f x))
          (V.runitInv ((F.fiber d).hom x ((F.reindex (C.id d)).obj y)))))
      ((F.reindex f).map x y) := by
    have hnd := vhom_ndrec_heq (fun h => (F.fiber c).hom fx ((F.reindex h).obj y)) (C.id_comp f)
      (grothComp (F.fiber c) (F.fiber d) (F.fiber d)
        (F.reindex f) (F.reindex (C.id d)) (F.reindex (C.comp (C.id d) f))
        (F.reindex_comp (C.id d) f) fx x y)
    have hgc := grothComp_heq (F.fiber c) (F.fiber d) (F.fiber d)
      (F.reindex f) (F.reindex (C.id d)) (F.reindex (C.comp (C.id d) f))
      (F.reindex_comp (C.id d) f) fx x y
    have hstep1 : HEq
        (V.comp ((F.fiber c).comp fx fx ((F.reindex f).obj ((F.reindex (C.id d)).obj y)))
          (V.tensorHom ((F.reindex f).map x ((F.reindex (C.id d)).obj y)) (V.id ((F.fiber c).hom fx fx))))
        (V.comp ((F.fiber c).comp fx fx fy)
          (V.tensorHom ((F.reindex f).map x y) (V.id ((F.fiber c).hom fx fx)))) := by
      have aux : ∀ (y' : (F.fiber d).Ob), y' = y →
          HEq
            (V.comp ((F.fiber c).comp fx fx ((F.reindex f).obj y'))
              (V.tensorHom ((F.reindex f).map x y') (V.id ((F.fiber c).hom fx fx))))
            (V.comp ((F.fiber c).comp fx fx fy)
              (V.tensorHom ((F.reindex f).map x y) (V.id ((F.fiber c).hom fx fx)))) := by
        intro y' hy'; subst hy'; rfl
      exact aux ((F.reindex (C.id d)).obj y) hid_y
    have hstep2 : HEq
        (V.comp (V.tensorHom (V.id ((F.fiber d).hom x ((F.reindex (C.id d)).obj y))) (pbUnit (grothV C F) f x))
          (V.runitInv ((F.fiber d).hom x ((F.reindex (C.id d)).obj y))))
        (V.comp (V.tensorHom (V.id ((F.fiber d).hom x y)) ((F.fiber c).id fx))
          (V.runitInv ((F.fiber d).hom x y))) := by
      have aux : ∀ (y' : (F.fiber d).Ob) (u' : V.Hom V.unit ((F.fiber c).hom fx ((F.reindex f).obj x))),
          y' = y → HEq u' ((F.fiber c).id fx) →
          HEq
            (V.comp (V.tensorHom (V.id ((F.fiber d).hom x y')) u')
              (V.runitInv ((F.fiber d).hom x y')))
            (V.comp (V.tensorHom (V.id ((F.fiber d).hom x y)) ((F.fiber c).id fx))
              (V.runitInv ((F.fiber d).hom x y))) := by
        intro y' u' hy' hu'; subst hy'; cases hu'; rfl
      exact aux ((F.reindex (C.id d)).obj y) (pbUnit (grothV C F) f x) hid_y hpbU
    have hcomb : HEq
        (V.comp
          (Eq.ndrec (motive := fun h => V.Hom (V.tensor ((F.fiber d).hom x ((F.reindex (C.id d)).obj y))
              ((F.fiber c).hom fx ((F.reindex f).obj x)))
              ((F.fiber c).hom fx ((F.reindex h).obj y)))
            (grothComp (F.fiber c) (F.fiber d) (F.fiber d)
              (F.reindex f) (F.reindex (C.id d)) (F.reindex (C.comp (C.id d) f))
              (F.reindex_comp (C.id d) f) fx x y)
            (C.id_comp f))
          (V.comp (V.tensorHom (V.id ((F.fiber d).hom x ((F.reindex (C.id d)).obj y))) (pbUnit (grothV C F) f x))
            (V.runitInv ((F.fiber d).hom x ((F.reindex (C.id d)).obj y)))))
        (V.comp
          (V.comp ((F.fiber c).comp fx fx fy)
            (V.tensorHom ((F.reindex f).map x y) (V.id ((F.fiber c).hom fx fx))))
          (V.comp (V.tensorHom (V.id ((F.fiber d).hom x y)) ((F.fiber c).id fx))
            (V.runitInv ((F.fiber d).hom x y)))) := by
      refine vcomp_heq ?_ ?_ rfl (hnd.trans (hgc.trans hstep1)) hstep2
      · rw [hid_y]
      · rw [hid_y]
    refine hcomb.trans ?_
    apply heq_of_eq
    calc V.comp
          (V.comp ((F.fiber c).comp fx fx fy)
            (V.tensorHom ((F.reindex f).map x y) (V.id ((F.fiber c).hom fx fx))))
          (V.comp (V.tensorHom (V.id ((F.fiber d).hom x y)) ((F.fiber c).id fx))
            (V.runitInv ((F.fiber d).hom x y)))
        = V.comp
            (V.comp ((F.fiber c).comp fx fx fy)
              (V.tensorHom ((F.reindex f).map x y) ((F.fiber c).id fx)))
            (V.runitInv ((F.fiber d).hom x y)) := by
          rw [← V.comp_assoc, V.comp_assoc ((F.fiber c).comp fx fx fy), ← V.tensor_comp, V.comp_id, V.id_comp]
      _ = V.comp
            (V.comp ((F.fiber c).comp fx fx fy)
              (V.comp (V.tensorHom (V.id ((F.fiber c).hom fx fy)) ((F.fiber c).id fx))
                (V.tensorHom ((F.reindex f).map x y) (V.id V.unit))))
            (V.runitInv ((F.fiber d).hom x y)) := by
          rw [← V.tensor_comp, V.id_comp, V.comp_id]
      _ = V.comp (V.comp (V.runit ((F.fiber c).hom fx fy)) (V.tensorHom ((F.reindex f).map x y) (V.id V.unit)))
            (V.runitInv ((F.fiber d).hom x y)) := by
          rw [← V.comp_assoc, (F.fiber c).comp_id]
      _ = V.comp (V.comp ((F.reindex f).map x y) (V.runit ((F.fiber d).hom x y)))
            (V.runitInv ((F.fiber d).hom x y)) := by
          rw [V.runit_nat]
      _ = (F.reindex f).map x y := by
          rw [V.comp_assoc, V.runit_inv_hom, V.comp_id]
  have hOuter := vcomp_heq (by rw [hid_y]) rfl (by rw [hid_fy])
    (grothCartIso_inv_heq (F.fiber c) (F.reindex (C.id c)) (F.reindex_id c) (F.reindex f) fx y)
    hMid
  refine hOuter.trans ?_
  rw [V.id_comp]

lemma groth_unGroth {V : VBase} {C : SmallCat} (E : GradedVFibration V C) :
    Nonempty (GradedVFibIso (grothV C (unGrothV C E)) E) := by
  have h_id : ∀ (c : C.Obj) (x : E.FiberOb c),
      V.comp (E.cartIso (C.id c) x x).hom ((grothV C (unGrothV C E)).id c x) = E.id c x := by
    intro c x
    apply eq_of_heq
    have hc : (E.cartIso (C.id c) x x).hom =
        Eq.ndrec (motive := fun z => V.Hom (E.hom (C.id c) x z) (E.hom (C.id c) x x))
          (V.id (E.hom (C.id c) x x)) (E.pb_id c x).symm :=
      E.cartIso_id c x x
    have hc_heq : HEq (E.cartIso (C.id c) x x).hom (V.id (E.hom (C.id c) x x)) :=
      (heq_of_eq hc).trans (vhom_ndrec_dom_heq _ _ _)
    have hid_heq : HEq ((grothV C (unGrothV C E)).id c x) (E.id c x) :=
      grothId_heq (unGrothFiber E c) (unGrothReindex E (C.id c)) (unGroth_reindex_id E c) x
    have hcomp := vcomp_heq rfl (by rw [E.pb_id c x]) rfl hc_heq hid_heq
    refine hcomp.trans ?_
    rw [V.id_comp]
  have h_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
      (x : E.FiberOb a) (y : E.FiberOb b) (z : E.FiberOb c),
      V.comp (E.comp g f x y z) (V.tensorHom (E.cartIso g y z).hom (E.cartIso f x y).hom) =
        V.comp (E.cartIso (C.comp g f) x z).hom ((grothV C (unGrothV C E)).comp g f x y z) := by
    intro a b c g f x y z
    rw [E.cartIso_comp g f x y z]
    congr 1
    apply eq_of_heq
    have hnd := vhom_ndrec_heq (fun w => E.hom (C.id a) x w) (E.pb_comp g f z).symm
      (V.comp
        (Eq.ndrec
          (motive := fun h =>
            V.Hom (V.tensor (E.hom (C.id a) (E.pb f y) (E.pb f (E.pb g z)))
                (E.hom (C.id a) x (E.pb f y)))
              (E.hom h x (E.pb f (E.pb g z))))
          (E.comp (C.id a) (C.id a) x (E.pb f y) (E.pb f (E.pb g z)))
          (C.id_comp (C.id a)))
        (V.tensorHom
          (V.comp (E.cartIso f (E.pb f y) (E.pb g z)).inv
            (V.comp (Eq.ndrec
              (motive := fun h =>
                V.Hom (V.tensor (E.hom (C.id b) y (E.pb g z)) (E.hom f (E.pb f y) y))
                  (E.hom h (E.pb f y) (E.pb g z)))
              (E.comp (C.id b) f (E.pb f y) y (E.pb g z))
              (C.id_comp f))
              (V.comp
                (V.tensorHom (V.id (E.hom (C.id b) y (E.pb g z)))
                  (V.comp (E.cartIso f (E.pb f y) y).hom (E.id a (E.pb f y))))
                (V.runitInv (E.hom (C.id b) y (E.pb g z))))))
          (V.id (E.hom (C.id a) x (E.pb f y)))))
    have hgc := grothComp_heq (unGrothFiber E a) (unGrothFiber E b) (unGrothFiber E c)
      (unGrothReindex E f) (unGrothReindex E g) (unGrothReindex E (C.comp g f))
      (unGroth_reindex_comp E g f) x y z
    exact hnd.trans hgc.symm
  exact ⟨⟨rfl, fun f x y => E.cartIso f x y, h_id, h_comp⟩⟩

/-! ### Section 3: Part 2 - Total V-Category and Free V-Category -/

abbrev totHomFam {V : VBaseWithCoprod} {C : SmallCat} (F : IndexedVCat V.toVBase C)
    (p q : Σ c : C.Obj, (F.fiber c).Ob) (f : C.Hom p.1 q.1) : V.Obj :=
  (F.fiber p.1).hom p.2 ((F.reindex f).obj q.2)

def totVCat (V : VBaseWithCoprod) (C : SmallCat) (F : IndexedVCat V.toVBase C) : VCat V.toVBase where
  Ob := Σ c : C.Obj, (F.fiber c).Ob
  hom p q := V.coprod (C.Hom p.1 q.1) (totHomFam F p q)
  id p := V.comp (V.inj (X := totHomFam F p p) (C.id p.1))
    (grothId (F.fiber p.1) (F.reindex (C.id p.1)) (F.reindex_id p.1) p.2)
  comp p q r := V.tensorDesc (fun g f =>
    V.comp (V.inj (X := totHomFam F p r) (C.comp g f))
      (grothComp (F.fiber p.1) (F.fiber q.1) (F.fiber r.1)
        (F.reindex f) (F.reindex g) (F.reindex (C.comp g f)) (F.reindex_comp g f) p.2 q.2 r.2))
  id_comp p q := by
    apply V.tensorLeft_uniq
    intro f
    have hLHS :
        V.comp
          (V.comp
            (V.tensorDesc (fun g f' =>
              V.comp (V.inj (X := totHomFam F p q) (C.comp g f'))
                (grothComp (F.fiber p.1) (F.fiber q.1) (F.fiber q.1)
                  (F.reindex f') (F.reindex g) (F.reindex (C.comp g f')) (F.reindex_comp g f') p.2 q.2 q.2)))
            (V.tensorHom
              (V.comp (V.inj (X := totHomFam F q q) (C.id q.1))
                (grothId (F.fiber q.1) (F.reindex (C.id q.1)) (F.reindex_id q.1) q.2))
              (V.id _)))
          (V.tensorHom (V.id V.unit) (V.inj (X := totHomFam F p q) f)) =
        V.comp (V.inj (X := totHomFam F p q) f) (V.lunit (totHomFam F p q f)) := by
      rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp]
      have hsplit :
          V.tensorHom
            (V.comp (V.inj (X := totHomFam F q q) (C.id q.1))
              (grothId (F.fiber q.1) (F.reindex (C.id q.1)) (F.reindex_id q.1) q.2))
            (V.inj (X := totHomFam F p q) f) =
          V.comp (V.tensorHom (V.inj (X := totHomFam F q q) (C.id q.1)) (V.inj (X := totHomFam F p q) f))
            (V.tensorHom (grothId (F.fiber q.1) (F.reindex (C.id q.1)) (F.reindex_id q.1) q.2)
              (V.id (totHomFam F p q f))) := by
        rw [← V.tensor_comp, V.comp_id]
      rw [hsplit, ← V.comp_assoc (V.tensorDesc _), V.tensorDesc_inj,
        V.comp_assoc (V.inj (X := totHomFam F p q) (C.comp (C.id q.1) f))]
      rw [groth_id_comp F f p.2 q.2]
      apply eq_of_heq
      have hinj : HEq (V.inj (X := totHomFam F p q) (C.comp (C.id q.1) f))
          (V.inj (X := totHomFam F p q) f) := by
        rw [C.id_comp f]
      have hnd := vhom_ndrec_heq (fun h => totHomFam F p q h)
        (C.id_comp f).symm (V.lunit (totHomFam F p q f))
      exact vcomp_heq rfl (by rw [C.id_comp f]) rfl hinj hnd
    rw [hLHS, V.lunit_nat]
  comp_id p q := by
    apply V.tensorRight_uniq
    intro f
    have hLHS :
        V.comp
          (V.comp
            (V.tensorDesc (fun g f' =>
              V.comp (V.inj (X := totHomFam F p q) (C.comp g f'))
                (grothComp (F.fiber p.1) (F.fiber p.1) (F.fiber q.1)
                  (F.reindex f') (F.reindex g) (F.reindex (C.comp g f')) (F.reindex_comp g f') p.2 p.2 q.2)))
            (V.tensorHom
              (V.id _)
              (V.comp (V.inj (X := totHomFam F p p) (C.id p.1))
                (grothId (F.fiber p.1) (F.reindex (C.id p.1)) (F.reindex_id p.1) p.2))))
          (V.tensorHom (V.inj (X := totHomFam F p q) f) (V.id V.unit)) =
        V.comp (V.inj (X := totHomFam F p q) f) (V.runit (totHomFam F p q f)) := by
      rw [V.comp_assoc, ← V.tensor_comp, V.id_comp, V.comp_id]
      have hsplit :
          V.tensorHom (V.inj (X := totHomFam F p q) f)
            (V.comp (V.inj (X := totHomFam F p p) (C.id p.1))
              (grothId (F.fiber p.1) (F.reindex (C.id p.1)) (F.reindex_id p.1) p.2)) =
          V.comp (V.tensorHom (V.inj (X := totHomFam F p q) f) (V.inj (X := totHomFam F p p) (C.id p.1)))
            (V.tensorHom (V.id (totHomFam F p q f))
              (grothId (F.fiber p.1) (F.reindex (C.id p.1)) (F.reindex_id p.1) p.2)) := by
        rw [← V.tensor_comp, V.comp_id]
      rw [hsplit, ← V.comp_assoc (V.tensorDesc _), V.tensorDesc_inj,
        V.comp_assoc (V.inj (X := totHomFam F p q) (C.comp f (C.id p.1)))]
      rw [groth_comp_id F f p.2 q.2]
      apply eq_of_heq
      have hinj : HEq (V.inj (X := totHomFam F p q) (C.comp f (C.id p.1)))
          (V.inj (X := totHomFam F p q) f) := by
        rw [C.comp_id f]
      have hnd := vhom_ndrec_heq (fun h => totHomFam F p q h)
        (C.comp_id f).symm (V.runit (totHomFam F p q f))
      exact vcomp_heq rfl (by rw [C.comp_id f]) rfl hinj hnd
    rw [hLHS, V.runit_nat]
  comp_assoc o p q r := by
    apply V.tensor3_uniq
    intro h g f
    have hLHS :
        V.comp
          (V.comp
            (V.comp
              (V.tensorDesc (fun k' j' =>
                V.comp (V.inj (X := totHomFam F o r) (C.comp k' j'))
                  (grothComp (F.fiber o.1) (F.fiber q.1) (F.fiber r.1)
                    (F.reindex j') (F.reindex k') (F.reindex (C.comp k' j')) (F.reindex_comp k' j') o.2 q.2 r.2)))
              (V.tensorHom (V.id _)
                (V.tensorDesc (fun g' f' =>
                  V.comp (V.inj (X := totHomFam F o q) (C.comp g' f'))
                    (grothComp (F.fiber o.1) (F.fiber p.1) (F.fiber q.1)
                      (F.reindex f') (F.reindex g') (F.reindex (C.comp g' f')) (F.reindex_comp g' f') o.2 p.2 q.2)))))
            (V.assoc _ _ _))
          (V.tensorHom (V.tensorHom (V.inj (X := totHomFam F q r) h) (V.inj (X := totHomFam F p q) g))
            (V.inj (X := totHomFam F o p) f)) =
        V.comp (V.inj (X := totHomFam F o r) (C.comp h (C.comp g f)))
          (V.comp
            (V.comp
              (grothComp (F.fiber o.1) (F.fiber q.1) (F.fiber r.1)
                (F.reindex (C.comp g f)) (F.reindex h) (F.reindex (C.comp h (C.comp g f)))
                (F.reindex_comp h (C.comp g f)) o.2 q.2 r.2)
              (V.tensorHom (V.id (totHomFam F q r h))
                (grothComp (F.fiber o.1) (F.fiber p.1) (F.fiber q.1)
                  (F.reindex f) (F.reindex g) (F.reindex (C.comp g f))
                  (F.reindex_comp g f) o.2 p.2 q.2)))
            (V.assoc (totHomFam F q r h) (totHomFam F p q g) (totHomFam F o p f))) := by
      rw [V.comp_assoc _ (V.assoc _ _ _), ← V.assoc_nat]
      rw [← V.comp_assoc (V.comp (V.tensorDesc _) _), V.comp_assoc (V.tensorDesc _)]
      rw [← V.tensor_comp, V.id_comp, V.tensorDesc_inj]
      have hsplit :
          V.tensorHom (V.inj (X := totHomFam F q r) h)
            (V.comp (V.inj (X := totHomFam F o q) (C.comp g f))
              (grothComp (F.fiber o.1) (F.fiber p.1) (F.fiber q.1)
                (F.reindex f) (F.reindex g) (F.reindex (C.comp g f)) (F.reindex_comp g f) o.2 p.2 q.2)) =
          V.comp (V.tensorHom (V.inj (X := totHomFam F q r) h) (V.inj (X := totHomFam F o q) (C.comp g f)))
            (V.tensorHom (V.id (totHomFam F q r h))
              (grothComp (F.fiber o.1) (F.fiber p.1) (F.fiber q.1)
                (F.reindex f) (F.reindex g) (F.reindex (C.comp g f)) (F.reindex_comp g f) o.2 p.2 q.2)) := by
        rw [← V.tensor_comp, V.comp_id]
      rw [hsplit, ← V.comp_assoc (V.tensorDesc _), V.tensorDesc_inj]
      rw [V.comp_assoc (V.inj (X := totHomFam F o r) (C.comp h (C.comp g f))),
        V.comp_assoc (V.inj (X := totHomFam F o r) (C.comp h (C.comp g f)))]
    have hRHS :
        V.comp
          (V.comp
            (V.tensorDesc (fun k' j' =>
              V.comp (V.inj (X := totHomFam F o r) (C.comp k' j'))
                (grothComp (F.fiber o.1) (F.fiber p.1) (F.fiber r.1)
                  (F.reindex j') (F.reindex k') (F.reindex (C.comp k' j')) (F.reindex_comp k' j') o.2 p.2 r.2)))
            (V.tensorHom
              (V.tensorDesc (fun h' g' =>
                V.comp (V.inj (X := totHomFam F p r) (C.comp h' g'))
                  (grothComp (F.fiber p.1) (F.fiber q.1) (F.fiber r.1)
                    (F.reindex g') (F.reindex h') (F.reindex (C.comp h' g')) (F.reindex_comp h' g') p.2 q.2 r.2)))
              (V.id _)))
          (V.tensorHom (V.tensorHom (V.inj (X := totHomFam F q r) h) (V.inj (X := totHomFam F p q) g))
            (V.inj (X := totHomFam F o p) f)) =
        V.comp (V.inj (X := totHomFam F o r) (C.comp (C.comp h g) f))
          (V.comp
            (grothComp (F.fiber o.1) (F.fiber p.1) (F.fiber r.1)
              (F.reindex f) (F.reindex (C.comp h g)) (F.reindex (C.comp (C.comp h g) f))
              (F.reindex_comp (C.comp h g) f) o.2 p.2 r.2)
            (V.tensorHom
              (grothComp (F.fiber p.1) (F.fiber q.1) (F.fiber r.1)
                (F.reindex g) (F.reindex h) (F.reindex (C.comp h g))
                (F.reindex_comp h g) p.2 q.2 r.2)
              (V.id (totHomFam F o p f)))) := by
      rw [V.comp_assoc, ← V.tensor_comp, V.id_comp, V.tensorDesc_inj]
      have hsplit :
          V.tensorHom
            (V.comp (V.inj (X := totHomFam F p r) (C.comp h g))
              (grothComp (F.fiber p.1) (F.fiber q.1) (F.fiber r.1)
                (F.reindex g) (F.reindex h) (F.reindex (C.comp h g)) (F.reindex_comp h g) p.2 q.2 r.2))
            (V.inj (X := totHomFam F o p) f) =
          V.comp (V.tensorHom (V.inj (X := totHomFam F p r) (C.comp h g)) (V.inj (X := totHomFam F o p) f))
            (V.tensorHom
              (grothComp (F.fiber p.1) (F.fiber q.1) (F.fiber r.1)
                (F.reindex g) (F.reindex h) (F.reindex (C.comp h g)) (F.reindex_comp h g) p.2 q.2 r.2)
              (V.id (totHomFam F o p f))) := by
        rw [← V.tensor_comp, V.comp_id]
      rw [hsplit, ← V.comp_assoc (V.tensorDesc _), V.tensorDesc_inj]
      rw [V.comp_assoc (V.inj (X := totHomFam F o r) (C.comp (C.comp h g) f))]
    rw [hLHS, hRHS, groth_comp_assoc F h g f o.2 p.2 q.2 r.2]
    apply eq_of_heq
    have hinj : HEq
        (V.inj (X := totHomFam F o r) (C.comp h (C.comp g f)))
        (V.inj (X := totHomFam F o r) (C.comp (C.comp h g) f)) := by
      rw [C.comp_assoc h g f]
    have hnd := vhom_ndrec_heq (fun k => totHomFam F o r k)
      (C.comp_assoc h g f)
      (V.comp
        (grothComp (F.fiber o.1) (F.fiber p.1) (F.fiber r.1)
          (F.reindex f) (F.reindex (C.comp h g)) (F.reindex (C.comp (C.comp h g) f))
          (F.reindex_comp (C.comp h g) f) o.2 p.2 r.2)
        (V.tensorHom
          (grothComp (F.fiber p.1) (F.fiber q.1) (F.fiber r.1)
            (F.reindex g) (F.reindex h) (F.reindex (C.comp h g))
            (F.reindex_comp h g) p.2 q.2 r.2)
          (V.id (totHomFam F o p f))))
    exact vcomp_heq rfl (by rw [C.comp_assoc h g f]) rfl hinj hnd

def freeVCat (V : VBaseWithCoprod) (C : SmallCat) : VCat V.toVBase where
  Ob := C.Obj
  hom a b := V.coprod (C.Hom a b) (fun _ => V.unit)
  id a := V.inj (X := fun _ => V.unit) (C.id a)
  comp a b c := V.tensorDesc (fun g f => V.comp (V.inj (X := fun _ => V.unit) (C.comp g f)) (V.lunit V.unit))
  id_comp a b := by
    apply V.tensorLeft_uniq
    intro f
    rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp, V.tensorDesc_inj,
      C.id_comp f, V.lunit_nat]
  comp_id a b := by
    apply V.tensorRight_uniq
    intro f
    rw [V.comp_assoc, ← V.tensor_comp, V.id_comp, V.comp_id, V.tensorDesc_inj,
      C.comp_id f, V.lunit_unit, V.runit_nat]
  comp_assoc a b c d := by
    apply V.tensor3_uniq
    intro h g f
    rw [V.comp_assoc _ (V.assoc _ _ _), ← V.assoc_nat]
    rw [← V.comp_assoc (V.comp (V.tensorDesc _) _), V.comp_assoc (V.tensorDesc _)]
    rw [← V.tensor_comp, V.id_comp, V.tensorDesc_inj]
    have hsplitL :
        V.tensorHom (V.inj (X := fun _ => V.unit) h)
          (V.comp (V.inj (X := fun _ => V.unit) (C.comp g f)) (V.lunit V.unit)) =
        V.comp (V.tensorHom (V.inj (X := fun _ => V.unit) h) (V.inj (X := fun _ => V.unit) (C.comp g f)))
          (V.tensorHom (V.id V.unit) (V.lunit V.unit)) := by
      rw [← V.tensor_comp, V.comp_id]
    rw [hsplitL, ← V.comp_assoc (V.tensorDesc _), V.tensorDesc_inj]
    rw [V.comp_assoc (V.inj (X := fun _ => V.unit) (C.comp h (C.comp g f))),
      V.comp_assoc (V.inj (X := fun _ => V.unit) (C.comp h (C.comp g f))),
      V.comp_assoc (V.lunit V.unit)]
    rw [V.triangle V.unit V.unit, ← V.lunit_unit]
    rw [V.comp_assoc (V.tensorDesc _), ← V.tensor_comp, V.id_comp, V.tensorDesc_inj]
    have hsplitR :
        V.tensorHom (V.comp (V.inj (X := fun _ => V.unit) (C.comp h g)) (V.lunit V.unit))
          (V.inj (X := fun _ => V.unit) f) =
        V.comp (V.tensorHom (V.inj (X := fun _ => V.unit) (C.comp h g)) (V.inj (X := fun _ => V.unit) f))
          (V.tensorHom (V.lunit V.unit) (V.id V.unit)) := by
      rw [← V.tensor_comp, V.comp_id]
    rw [hsplitR, ← V.comp_assoc (V.tensorDesc _), V.tensorDesc_inj]
    rw [V.comp_assoc (V.inj (X := fun _ => V.unit) (C.comp (C.comp h g) f)), C.comp_assoc h g f]

lemma part2_proof (V : VBaseWithCoprod) (C : SmallCat) (F : IndexedVCat V.toVBase C) :
    ∃ (tot free : VCat V.toVBase)
      (eTot : TypeEquiv tot.Ob (Σ c : C.Obj, (F.fiber c).Ob))
      (eFree : TypeEquiv free.Ob C.Obj),
      (∀ p q : tot.Ob,
        tot.hom p q = V.coprod (C.Hom (eTot.toFun p).1 (eTot.toFun q).1)
          (fun f => (F.fiber (eTot.toFun p).1).hom (eTot.toFun p).2
            ((F.reindex f).obj (eTot.toFun q).2))) ∧
      (∀ a b : free.Ob,
        free.hom a b = V.coprod (C.Hom (eFree.toFun a) (eFree.toFun b)) (fun _ => V.unit)) ∧
      (IsTerminalUnit V.toVBase →
        ∃ π : VFunctor tot free, ∀ p : tot.Ob, eFree.toFun (π.obj p) = (eTot.toFun p).1) := by
  refine ⟨totVCat V C F, freeVCat V C,
    ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro hTerm
  let term : ∀ X : V.Obj, V.Hom X V.unit := fun X => Classical.choice (hTerm X).1
  have hterm : ∀ (X : V.Obj) (t₁ t₂ : V.Hom X V.unit), t₁ = t₂ := fun X => (hTerm X).2
  let totMap : ∀ (p q : Σ c : C.Obj, (F.fiber c).Ob),
      V.Hom ((totVCat V C F).hom p q) ((freeVCat V C).hom p.1 q.1) :=
    fun p q => V.desc (fun f => V.comp (V.inj (X := fun _ => V.unit) f) (term _))
  have h_map_id : ∀ p : Σ c : C.Obj, (F.fiber c).Ob,
      V.comp (totMap p p) ((totVCat V C F).id p) = (freeVCat V C).id p.1 := by
    intro p
    change V.comp (V.desc (fun f => V.comp (V.inj (X := fun _ => V.unit) f) (term _)))
      (V.comp (V.inj (X := totHomFam F p p) (C.id p.1))
        (grothId (F.fiber p.1) (F.reindex (C.id p.1)) (F.reindex_id p.1) p.2)) =
      V.inj (X := fun _ => V.unit) (C.id p.1)
    rw [← V.comp_assoc, V.desc_inj, V.comp_assoc]
    have hid : V.comp (term _) (grothId (F.fiber p.1) (F.reindex (C.id p.1)) (F.reindex_id p.1) p.2) =
        V.id V.unit := hterm V.unit _ _
    rw [hid, V.comp_id]
  have h_map_comp : ∀ p q r : Σ c : C.Obj, (F.fiber c).Ob,
      V.comp (totMap p r) ((totVCat V C F).comp p q r) =
        V.comp ((freeVCat V C).comp p.1 q.1 r.1) (V.tensorHom (totMap q r) (totMap p q)) := by
    intro p q r
    change V.comp (V.desc (fun f => V.comp (V.inj (X := fun _ => V.unit) f) (term _)))
      (V.tensorDesc (fun g f => V.comp (V.inj (X := totHomFam F p r) (C.comp g f))
        (grothComp (F.fiber p.1) (F.fiber q.1) (F.fiber r.1)
          (F.reindex f) (F.reindex g) (F.reindex (C.comp g f)) (F.reindex_comp g f) p.2 q.2 r.2))) =
      V.comp (V.tensorDesc (fun g f => V.comp (V.inj (X := fun _ => V.unit) (C.comp g f)) (V.lunit V.unit)))
        (V.tensorHom
          (V.desc (fun f => V.comp (V.inj (X := fun _ => V.unit) f) (term _)))
          (V.desc (fun f => V.comp (V.inj (X := fun _ => V.unit) f) (term _))))
    apply V.tensorDesc_uniq
    intro g f
    rw [V.comp_assoc (V.desc _), V.tensorDesc_inj, ← V.comp_assoc (V.desc _), V.desc_inj]
    rw [V.comp_assoc (V.inj (X := fun _ => V.unit) (C.comp g f))]
    rw [V.comp_assoc (V.tensorDesc _), ← V.tensor_comp, V.desc_inj, V.desc_inj]
    have hsplit :
        V.tensorHom (V.comp (V.inj (X := fun _ => V.unit) g) (term (totHomFam F q r g)))
          (V.comp (V.inj (X := fun _ => V.unit) f) (term (totHomFam F p q f))) =
        V.comp (V.tensorHom (V.inj (X := fun _ => V.unit) g) (V.inj (X := fun _ => V.unit) f))
          (V.tensorHom (term (totHomFam F q r g)) (term (totHomFam F p q f))) := by
      rw [← V.tensor_comp]
    rw [hsplit, ← V.comp_assoc (V.tensorDesc _), V.tensorDesc_inj,
      V.comp_assoc (V.inj (X := fun _ => V.unit) (C.comp g f))]
    congr 1
    exact hterm _ _ _
  refine ⟨{
    obj := fun p => p.1
    map := totMap
    map_id := h_map_id
    map_comp := h_map_comp
  }, fun _ => rfl⟩

/-! ### Section 4: Part 3 - Concrete Separation between Set and FinVect_{F₂} -/

lemma xorSum_false : ∀ {n : Nat}, xorSum (fun _ : Fin n => false) = false
  | 0 => rfl
  | _ + 1 => by unfold xorSum; rw [xorSum_false]; rfl

lemma xorSum_zero (f : Fin 0 → Bool) : xorSum f = false := rfl

lemma xorSum_succ {n : Nat} (f : Fin (n + 1) → Bool) :
    xorSum f = xor (f ⟨0, Nat.zero_lt_succ n⟩) (xorSum (fun i : Fin n => f i.succ)) := rfl

lemma xorSum_eq_false_of_zero {n : Nat} (h : n = 0) (f : Fin n → Bool) : xorSum f = false := by
  subst h; rfl

lemma xorSum_cast {n m : Nat} (h : n = m) (f : Fin m → Bool) :
    xorSum (fun i : Fin n => f ⟨i.val, h ▸ i.isLt⟩) = xorSum f := by
  subst h; rfl

lemma xorSum_xor : ∀ {n : Nat} (f g : Fin n → Bool),
    xorSum (fun i => xor (f i) (g i)) = xor (xorSum f) (xorSum g)
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    rw [xorSum_succ, xorSum_succ, xorSum_succ, xorSum_xor]
    have hbool : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
    exact hbool _ _ _ _

lemma xorSum_and_left {n : Nat} (c : Bool) (f : Fin n → Bool) :
    (c && xorSum f) = xorSum (fun i => c && f i) := by
  cases c
  · exact xorSum_false.symm
  · rfl

lemma xorSum_and_right {n : Nat} (f : Fin n → Bool) (c : Bool) :
    (xorSum f && c) = xorSum (fun i => f i && c) := by
  cases c
  · simp [Bool.and_false, xorSum_false]
  · simp [Bool.and_true]

lemma xorSum_comm : ∀ {n m : Nat} (f : Fin n → Fin m → Bool),
    xorSum (fun i => xorSum (fun j => f i j)) = xorSum (fun j => xorSum (fun i => f i j))
  | 0, _, _ => by rw [xorSum_zero]; exact xorSum_false.symm
  | _ + 1, _, f => by
    rw [xorSum_succ, xorSum_comm, ← xorSum_xor]
    congr 1

lemma xorSum_single_left : ∀ {n : Nat} (j : Fin n) (f : Fin n → Bool),
    xorSum (fun i => decide (i = j) && f i) = f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
    refine Fin.cases ?_ ?_ j
    · rw [xorSum_succ]
      have htail : xorSum (fun i : Fin n => decide (i.succ = (0 : Fin (n + 1))) && f i.succ) = false := by
        have hfun : (fun i : Fin n => decide (i.succ = (0 : Fin (n + 1))) && f i.succ) = fun _ => false := by
          funext i
          have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
          simp [hne]
        rw [hfun, xorSum_false]
      rw [htail]
      simp
    · intro k
      rw [xorSum_succ]
      have h0 : decide ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = k.succ) = false := by
        simp [Fin.ext_iff]
      have htail : (fun i : Fin n => decide (i.succ = k.succ) && f i.succ) =
          (fun i : Fin n => decide (i = k) && f i.succ) := by
        funext i
        have : (i.succ = k.succ) ↔ (i = k) := Fin.succ_inj
        simp [this]
      rw [htail, xorSum_single_left k (fun i => f i.succ), h0, Bool.false_and, Bool.false_xor]

lemma xorSum_single_right : ∀ {n : Nat} (j : Fin n) (f : Fin n → Bool),
    xorSum (fun i => f i && decide (i = j)) = f j := by
  intro n j f
  have hfun : (fun i => f i && decide (i = j)) = (fun i => decide (i = j) && f i) := by
    funext i; exact Bool.and_comm _ _
  rw [hfun, xorSum_single_left]

lemma xorSum_add : ∀ {a b : Nat} (f : Fin (a + b) → Bool),
    xorSum f = xor
      (xorSum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
      (xorSum (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩))
  | 0, b, f => by
    rw [xorSum_zero, Bool.false_xor]
    have h1 : (fun j : Fin b => f ⟨0 + j.val, Nat.add_lt_add_left j.isLt 0⟩) =
        (fun j : Fin b => f ⟨j.val, (Nat.zero_add b).symm ▸ j.isLt⟩) := by
      funext j; congr 1; apply Fin.ext; exact Nat.zero_add j.val
    rw [h1, xorSum_cast (Nat.zero_add b).symm f]
  | a + 1, b, f => by
    have hadd : (a + 1) + b = (a + b) + 1 := Nat.succ_add a b
    let g : Fin ((a + b) + 1) → Bool := fun i => f ⟨i.val, hadd.symm ▸ i.isLt⟩
    have hg : xorSum f = xorSum g := (xorSum_cast hadd.symm f).symm
    rw [hg, xorSum_succ]
    have ih := xorSum_add (fun i : Fin (a + b) => g i.succ)
    rw [ih]
    have h0 : g ⟨0, Nat.zero_lt_succ (a + b)⟩ =
        f ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ a) (Nat.le_add_right (a + 1) b)⟩ := rfl
    have h1 : (fun i : Fin a => g (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ : Fin (a + b)).succ) =
        (fun i : Fin a => f ⟨i.succ.val, Nat.lt_of_lt_of_le i.succ.isLt (Nat.le_add_right (a + 1) b)⟩) := by
      funext i; rfl
    have h2 : (fun j : Fin b => g (⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + b)).succ) =
        (fun j : Fin b => f ⟨(a + 1) + j.val, Nat.add_lt_add_left j.isLt (a + 1)⟩) := by
      funext j; apply congrArg f; apply Fin.ext; exact (Nat.succ_add a j.val).symm
    rw [h0, h1, h2]
    have hL : xorSum (fun i : Fin (a + 1) => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (a + 1) b)⟩) =
        xor (f ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ a) (Nat.le_add_right (a + 1) b)⟩)
          (xorSum (fun i : Fin a => f ⟨i.succ.val, Nat.lt_of_lt_of_le i.succ.isLt (Nat.le_add_right (a + 1) b)⟩)) :=
      xorSum_succ _
    rw [hL, Bool.xor_assoc]

lemma xorSum_mul : ∀ {n m : Nat} (f : Fin (n * m) → Bool),
    xorSum f = xorSum (fun i : Fin n => xorSum (fun j : Fin m =>
      f ⟨i.val * m + j.val, by
        calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
          _ ≤ n * m := Nat.mul_le_mul_right m i.isLt⟩))
  | 0, m, f => xorSum_eq_false_of_zero (Nat.zero_mul m) f
  | n + 1, m, f => by
    have hmul : (n + 1) * m = m + n * m := by rw [Nat.succ_mul, Nat.add_comm]
    let g : Fin (m + n * m) → Bool := fun k => f ⟨k.val, hmul.symm ▸ k.isLt⟩
    have hfg : xorSum f = xorSum g := by
      have aux : ∀ (a b : Nat) (h : a = b) (p : Fin a → Bool),
          xorSum p = xorSum (fun k : Fin b => p ⟨k.val, h.symm ▸ k.isLt⟩) := by
        intro a b h p; subst h; rfl
      exact aux ((n + 1) * m) (m + n * m) hmul f
    rw [hfg, xorSum_add g]
    have ih := xorSum_mul (fun k : Fin (n * m) => g ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩)
    rw [ih, xorSum_succ]
    congr 1
    · congr 1; funext j; apply congrArg f; apply Fin.ext; simp
    · congr 1; funext i; congr 1; funext j; apply congrArg f; apply Fin.ext
      dsimp; rw [Nat.succ_mul]; omega

def f2CastId {n m : Nat} (_ : n = m) : Fin n → Fin m → Bool :=
  fun i j => decide (i.val = j.val)

lemma f2CastId_rfl (n : Nat) : f2CastId (rfl : n = n) = f2IdMat n := by
  funext i j
  unfold f2CastId f2IdMat
  simp [Fin.ext_iff]

lemma fin_elim_eq_zero {n : Nat} (h : n = 0) (i : Fin n) {P : Prop} : P := by
  subst h; exact Fin.elim0 i

lemma f2CastId_eq_id {n : Nat} (h : n = n) : f2CastId h = f2IdMat n :=
  f2CastId_rfl n

lemma nat_div_mod_assoc_div (x a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (x % (a * b)) / b = (x / b) % a := by
  have h1 : x = (a * b) * (x / (a * b)) + x % (a * b) := (Nat.div_add_mod x (a * b)).symm
  have h2 : x % (a * b) = b * ((x % (a * b)) / b) + (x % (a * b)) % b :=
    (Nat.div_add_mod (x % (a * b)) b).symm
  have hlt : (x % (a * b)) % b < b := Nat.mod_lt _ hb
  have hlt2 : (x % (a * b)) / b < a := by
    have hlt_mod : x % (a * b) < b * a := Nat.mul_comm a b ▸ Nat.mod_lt x (Nat.mul_pos ha hb)
    exact Nat.div_lt_of_lt_mul hlt_mod
  have hm (q : Nat) : (a * b) * q = b * (a * q) := by rw [Nat.mul_comm a b, Nat.mul_assoc]
  have h3a : (a * b) * (x / (a * b)) + x % (a * b) = b * (a * (x / (a * b))) + x % (a * b) := by
    rw [hm]
  have h3b : b * (a * (x / (a * b))) + x % (a * b) =
      b * (a * (x / (a * b))) + (b * ((x % (a * b)) / b) + (x % (a * b)) % b) :=
    congrArg (b * (a * (x / (a * b))) + ·) h2
  have h3 : x = b * (a * (x / (a * b)) + (x % (a * b)) / b) + (x % (a * b)) % b := by
    calc x = (a * b) * (x / (a * b)) + x % (a * b) := h1
      _ = b * (a * (x / (a * b))) + x % (a * b) := h3a
      _ = b * (a * (x / (a * b))) + (b * ((x % (a * b)) / b) + (x % (a * b)) % b) := h3b
      _ = b * (a * (x / (a * b)) + (x % (a * b)) / b) + (x % (a * b)) % b := by
          rw [Nat.mul_add, Nat.add_assoc]
  have hdiv : x / b = a * (x / (a * b)) + (x % (a * b)) / b := by
    calc x / b = (b * (a * (x / (a * b)) + (x % (a * b)) / b) + (x % (a * b)) % b) / b := by
          rw [← h3]
      _ = ((x % (a * b)) % b + (a * (x / (a * b)) + (x % (a * b)) / b) * b) / b := by
          rw [Nat.add_comm, Nat.mul_comm b]
      _ = (x % (a * b)) % b / b + (a * (x / (a * b)) + (x % (a * b)) / b) :=
          Nat.add_mul_div_right _ _ hb
      _ = a * (x / (a * b)) + (x % (a * b)) / b := by
          rw [Nat.div_eq_of_lt hlt, Nat.zero_add]
  calc (x % (a * b)) / b
      = ((x % (a * b)) / b) % a := (Nat.mod_eq_of_lt hlt2).symm
    _ = ((x % (a * b)) / b + (x / (a * b)) * a) % a := (Nat.add_mul_mod_self_right _ _ _).symm
    _ = (a * (x / (a * b)) + (x % (a * b)) / b) % a := by
          rw [Nat.add_comm ((x % (a * b)) / b), Nat.mul_comm (x / (a * b)) a]
    _ = (x / b) % a := by rw [← hdiv]

lemma nat_div_mod_assoc_mod (x a b : Nat) :
    (x % (a * b)) % b = x % b := by
  have h1 : x = x % (a * b) + b * (a * (x / (a * b))) := by
    calc x = (a * b) * (x / (a * b)) + x % (a * b) := (Nat.div_add_mod x (a * b)).symm
      _ = b * (a * (x / (a * b))) + x % (a * b) := by rw [Nat.mul_comm a b, Nat.mul_assoc]
      _ = x % (a * b) + b * (a * (x / (a * b))) := Nat.add_comm _ _
  calc (x % (a * b)) % b
      = (x % (a * b) + b * (a * (x / (a * b)))) % b := (Nat.add_mul_mod_self_left _ _ _).symm
    _ = x % b := by rw [← h1]

lemma f2MatMul_castId_left {n m k : Nat} (h : m = k) (B : Fin n → Fin m → Bool) :
    f2MatMul (f2CastId h) B = fun i j => B i ⟨j.val, h.symm ▸ j.isLt⟩ := by
  funext i j
  unfold f2MatMul f2CastId
  let j' : Fin m := ⟨j.val, h.symm ▸ j.isLt⟩
  have hfun : (fun r : Fin m => B i r && decide (r.val = j.val)) =
      (fun r : Fin m => B i r && decide (r = j')) := by
    funext r; simp [j', Fin.ext_iff]
  rw [hfun, xorSum_single_right]

lemma f2MatMul_castId_right {n m k : Nat} (h : n = m) (A : Fin m → Fin k → Bool) :
    f2MatMul A (f2CastId h) = fun i j => A ⟨i.val, h ▸ i.isLt⟩ j := by
  funext i j
  unfold f2MatMul f2CastId
  let i' : Fin m := ⟨i.val, h ▸ i.isLt⟩
  have hfun : (fun r : Fin m => decide (i.val = r.val) && A r j) =
      (fun r : Fin m => decide (r = i') && A r j) := by
    funext r; simp [i', Fin.ext_iff, eq_comm]
  rw [hfun, xorSum_single_left]

lemma f2MatMul_castId_castId {n m k : Nat} (h₁ : n = m) (h₂ : m = k) :
    f2MatMul (f2CastId h₂) (f2CastId h₁) = f2CastId (h₁.trans h₂) := by
  rw [f2MatMul_castId_left h₂]
  funext i j
  rfl

lemma f2MatMul_id_left {n m : Nat} (f : Fin n → Fin m → Bool) :
    f2MatMul (f2IdMat m) f = f := by
  rw [← f2CastId_rfl m, f2MatMul_castId_left]

lemma f2MatMul_id_right {n m : Nat} (f : Fin n → Fin m → Bool) :
    f2MatMul f (f2IdMat n) = f := by
  rw [← f2CastId_rfl n, f2MatMul_castId_right]

lemma f2MatMul_assoc {a b c d : Nat}
    (h : Fin c → Fin d → Bool) (g : Fin b → Fin c → Bool) (f : Fin a → Fin b → Bool) :
    f2MatMul (f2MatMul h g) f = f2MatMul h (f2MatMul g f) := by
  funext i l
  unfold f2MatMul
  have h1 : (fun r : Fin b => f i r && xorSum (fun s : Fin c => g r s && h s l)) =
      (fun r : Fin b => xorSum (fun s : Fin c => f i r && (g r s && h s l))) := by
    funext r; exact xorSum_and_left (f i r) _
  have h2 : (fun s : Fin c => xorSum (fun r : Fin b => f i r && g r s) && h s l) =
      (fun s : Fin c => xorSum (fun r : Fin b => (f i r && g r s) && h s l)) := by
    funext s; exact xorSum_and_right _ (h s l)
  rw [h1, h2, xorSum_comm]
  congr 1; funext s; congr 1; funext r
  exact (Bool.and_assoc _ _ _).symm

lemma f2Kron_apply {n₁ m₁ n₂ m₂ : Nat} (hn₂ : 0 < n₂) (hm₂ : 0 < m₂)
    (A : Fin n₁ → Fin m₁ → Bool) (B : Fin n₂ → Fin m₂ → Bool)
    (i : Fin (n₁ * n₂)) (j : Fin (m₁ * m₂)) :
    f2Kron A B i j =
      (A ⟨i.val / n₂, Nat.div_lt_of_lt_mul (Nat.mul_comm n₁ n₂ ▸ i.isLt)⟩
         ⟨j.val / m₂, Nat.div_lt_of_lt_mul (Nat.mul_comm m₁ m₂ ▸ j.isLt)⟩ &&
       B ⟨i.val % n₂, Nat.mod_lt _ hn₂⟩
         ⟨j.val % m₂, Nat.mod_lt _ hm₂⟩) := by
  unfold f2Kron
  rw [dif_neg (Nat.ne_of_gt hn₂), dif_neg (Nat.ne_of_gt hm₂)]

lemma f2Kron_id (n m : Nat) :
    f2Kron (f2IdMat n) (f2IdMat m) = f2IdMat (n * m) := by
  funext i j
  by_cases hm : m = 0
  · subst hm; exact Fin.elim0 i
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    rw [f2Kron_apply hm' hm']
    unfold f2IdMat
    simp only [Fin.ext_iff]
    by_cases hij : i.val = j.val
    · simp [hij]
    · have hneq : ¬ (i.val / m = j.val / m ∧ i.val % m = j.val % m) := by
        intro ⟨hd, hmod⟩
        apply hij
        rw [← Nat.div_add_mod i.val m, ← Nat.div_add_mod j.val m, hd, hmod]
      cases h1 : decide (i.val / m = j.val / m) <;>
        cases h2 : decide (i.val % m = j.val % m) <;>
        simp_all

lemma f2Kron_comp {n₁ m₁ k₁ n₂ m₂ k₂ : Nat}
    (g₁ : Fin m₁ → Fin k₁ → Bool) (f₁ : Fin n₁ → Fin m₁ → Bool)
    (g₂ : Fin m₂ → Fin k₂ → Bool) (f₂ : Fin n₂ → Fin m₂ → Bool) :
    f2Kron (f2MatMul g₁ f₁) (f2MatMul g₂ f₂) =
      f2MatMul (f2Kron g₁ g₂) (f2Kron f₁ f₂) := by
  funext i j
  by_cases hn₂ : n₂ = 0
  · subst hn₂; exact Fin.elim0 i
  · by_cases hk₂ : k₂ = 0
    · subst hk₂; exact Fin.elim0 j
    · by_cases hm₂ : m₂ = 0
      · subst hm₂
        have hn2 : 0 < n₂ := Nat.pos_of_ne_zero hn₂
        have hk2 : 0 < k₂ := Nat.pos_of_ne_zero hk₂
        rw [f2Kron_apply hn2 hk2]
        unfold f2MatMul
        have hm0 : ∀ (x : Fin n₂) (y : Fin k₂),
            xorSum (fun r : Fin 0 => f₂ x r && g₂ r y) = false := fun _ _ => rfl
        rw [hm0]
        simp only [Bool.and_false]
        exact (xorSum_eq_false_of_zero (Nat.mul_zero m₁) _).symm
      · have hn2 : 0 < n₂ := Nat.pos_of_ne_zero hn₂
        have hm2 : 0 < m₂ := Nat.pos_of_ne_zero hm₂
        have hk2 : 0 < k₂ := Nat.pos_of_ne_zero hk₂
        rw [f2Kron_apply hn2 hk2]
        unfold f2MatMul
        rw [xorSum_mul]
        have hfun :
            (fun r₁ : Fin m₁ => xorSum (fun r₂ : Fin m₂ =>
              f2Kron f₁ f₂ i ⟨r₁.val * m₂ + r₂.val, by
                calc r₁.val * m₂ + r₂.val < r₁.val * m₂ + m₂ := Nat.add_lt_add_left r₂.isLt _
                  _ = (r₁.val + 1) * m₂ := (Nat.succ_mul r₁.val m₂).symm
                  _ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ r₁.isLt⟩ &&
              f2Kron g₁ g₂ ⟨r₁.val * m₂ + r₂.val, by
                calc r₁.val * m₂ + r₂.val < r₁.val * m₂ + m₂ := Nat.add_lt_add_left r₂.isLt _
                  _ = (r₁.val + 1) * m₂ := (Nat.succ_mul r₁.val m₂).symm
                  _ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ r₁.isLt⟩ j)) =
            (fun r₁ : Fin m₁ =>
              (f₁ ⟨i.val / n₂, Nat.div_lt_of_lt_mul (Nat.mul_comm n₁ n₂ ▸ i.isLt)⟩ r₁ && g₁ r₁ ⟨j.val / k₂, Nat.div_lt_of_lt_mul (Nat.mul_comm k₁ k₂ ▸ j.isLt)⟩) &&
              xorSum (fun r₂ : Fin m₂ =>
                f₂ ⟨i.val % n₂, Nat.mod_lt _ hn2⟩ r₂ && g₂ r₂ ⟨j.val % k₂, Nat.mod_lt _ hk2⟩)) := by
          funext r₁
          rw [xorSum_and_left]
          congr 1; funext r₂
          rw [f2Kron_apply hn2 hm2, f2Kron_apply hm2 hk2]
          have hlt_r : r₁.val * m₂ + r₂.val < m₁ * m₂ := by
            calc r₁.val * m₂ + r₂.val < r₁.val * m₂ + m₂ := Nat.add_lt_add_left r₂.isLt _
              _ = (r₁.val + 1) * m₂ := (Nat.succ_mul r₁.val m₂).symm
              _ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ r₁.isLt
          have hdiv : (r₁.val * m₂ + r₂.val) / m₂ = r₁.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm2, Nat.div_eq_of_lt r₂.isLt, Nat.zero_add]
          have hmod : (r₁.val * m₂ + r₂.val) % m₂ = r₂.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₂.isLt]
          have hr1a : (⟨(r₁.val * m₂ + r₂.val) / m₂,
              Nat.div_lt_of_lt_mul (Nat.mul_comm m₁ m₂ ▸ hlt_r)⟩ : Fin m₁) = r₁ := Fin.ext hdiv
          have hr2a : (⟨(r₁.val * m₂ + r₂.val) % m₂, Nat.mod_lt _ hm2⟩ : Fin m₂) = r₂ := Fin.ext hmod
          simp only [hr1a, hr2a]
          cases f₁ _ _ <;> cases f₂ _ _ <;> cases g₁ _ _ <;> cases g₂ _ _ <;> rfl
        rw [hfun, ← xorSum_and_right]

lemma f2Kron_id_castId (a : Nat) {b c : Nat} (h : b = c) :
    f2Kron (f2IdMat a) (f2CastId h) = f2CastId (congrArg (a * ·) h) := by
  funext i j
  by_cases hb : b = 0
  · subst hb; exact Fin.elim0 i
  · have hc : c ≠ 0 := h ▸ hb
    have hb' : 0 < b := Nat.pos_of_ne_zero hb
    have hc' : 0 < c := Nat.pos_of_ne_zero hc
    rw [f2Kron_apply hb' hc']
    unfold f2IdMat f2CastId
    simp only [Fin.ext_iff]
    subst h
    by_cases hij : i.val = j.val
    · simp [hij]
    · have hneq : ¬ (i.val / b = j.val / b ∧ i.val % b = j.val % b) := by
        intro ⟨hd, hmod⟩
        apply hij
        rw [← Nat.div_add_mod i.val b, ← Nat.div_add_mod j.val b, hd, hmod]
      cases h1 : decide (i.val / b = j.val / b) <;>
        cases h2 : decide (i.val % b = j.val % b) <;>
        simp_all

lemma f2Kron_castId_id {a b : Nat} (h : a = b) (c : Nat) :
    f2Kron (f2CastId h) (f2IdMat c) = f2CastId (congrArg (· * c) h) := by
  funext i j
  by_cases hc : c = 0
  · subst hc; exact Fin.elim0 i
  · have hc' : 0 < c := Nat.pos_of_ne_zero hc
    rw [f2Kron_apply hc' hc']
    unfold f2IdMat f2CastId
    simp only [Fin.ext_iff]
    subst h
    by_cases hij : i.val = j.val
    · simp [hij]
    · have hneq : ¬ (i.val / c = j.val / c ∧ i.val % c = j.val % c) := by
        intro ⟨hd, hmod⟩
        apply hij
        rw [← Nat.div_add_mod i.val c, ← Nat.div_add_mod j.val c, hd, hmod]
      cases h1 : decide (i.val / c = j.val / c) <;>
        cases h2 : decide (i.val % c = j.val % c) <;>
        simp_all

def finVectF2 : VBase where
  Obj := ULift.{1} Nat
  Hom X Y := Fin X.down → Fin Y.down → Bool
  id X := f2IdMat X.down
  comp A B := f2MatMul A B
  id_comp f := f2MatMul_id_left f
  comp_id f := f2MatMul_id_right f
  comp_assoc h g f := f2MatMul_assoc h g f
  unit := ULift.up 1
  tensor X Y := ULift.up (X.down * Y.down)
  tensorHom A B := f2Kron A B
  tensor_id X Y := f2Kron_id X.down Y.down
  tensor_comp g₁ f₁ g₂ f₂ := f2Kron_comp g₁ f₁ g₂ f₂
  lunit X := f2CastId (Nat.one_mul X.down)
  runit X := f2CastId (Nat.mul_one X.down)
  runitInv X := f2CastId (Nat.mul_one X.down).symm
  assoc X Y Z := f2CastId (Nat.mul_assoc X.down Y.down Z.down)
  assocInv X Y Z := f2CastId (Nat.mul_assoc X.down Y.down Z.down).symm
  runit_inv_hom X :=
    (f2MatMul_castId_castId (Nat.mul_one X.down).symm (Nat.mul_one X.down)).trans (f2CastId_eq_id _)
  runit_hom_inv X :=
    (f2MatMul_castId_castId (Nat.mul_one X.down) (Nat.mul_one X.down).symm).trans (f2CastId_eq_id _)
  assoc_inv_hom X Y Z :=
    (f2MatMul_castId_castId (Nat.mul_assoc X.down Y.down Z.down).symm
      (Nat.mul_assoc X.down Y.down Z.down)).trans (f2CastId_eq_id _)
  assoc_hom_inv X Y Z :=
    (f2MatMul_castId_castId (Nat.mul_assoc X.down Y.down Z.down)
      (Nat.mul_assoc X.down Y.down Z.down).symm).trans (f2CastId_eq_id _)
  lunit_nat {X Y} f := by
    rw [f2MatMul_castId_right (Nat.one_mul X.down) f]
    rw [f2MatMul_castId_left (Nat.one_mul Y.down)]
    funext i j
    by_cases hx : X.down = 0
    · exact fin_elim_eq_zero (by rw [hx, Nat.mul_zero]) i
    · by_cases hy : Y.down = 0
      · exact fin_elim_eq_zero hy j
      · have hx' : 0 < X.down := Nat.pos_of_ne_zero hx
        have hy' : 0 < Y.down := Nat.pos_of_ne_zero hy
        rw [f2Kron_apply hx' hy']
        unfold f2IdMat
        have hi0 : i.val / X.down = 0 := Nat.div_eq_of_lt (by simpa [Nat.one_mul] using i.isLt)
        have hj0 : j.val / Y.down = 0 := Nat.div_eq_of_lt j.isLt
        have hi1 : i.val % X.down = i.val := Nat.mod_eq_of_lt (by simpa [Nat.one_mul] using i.isLt)
        have hj1 : j.val % Y.down = j.val := Nat.mod_eq_of_lt j.isLt
        simp only [hi0, hj0, decide_true, Bool.true_and]
        congr 1 <;> exact Fin.ext (by first | exact hi1 | exact hi1.symm | exact hj1 | exact hj1.symm)
  runit_nat {X Y} f := by
    rw [f2MatMul_castId_right (Nat.mul_one X.down) f]
    rw [f2MatMul_castId_left (Nat.mul_one Y.down)]
    funext i j
    rw [f2Kron_apply Nat.zero_lt_one Nat.zero_lt_one]
    unfold f2IdMat
    simp only [Nat.div_one, Nat.mod_one, decide_true, Bool.and_true]
  assoc_nat {X₁ Y₁ X₂ Y₂ X₃ Y₃} f₁ f₂ f₃ := by
    rw [f2MatMul_castId_right (Nat.mul_assoc X₁.down X₂.down X₃.down)]
    rw [f2MatMul_castId_left (Nat.mul_assoc Y₁.down Y₂.down Y₃.down)]
    funext i j
    by_cases hx₂ : X₂.down = 0
    · exact fin_elim_eq_zero (by rw [hx₂, Nat.mul_zero, Nat.zero_mul]) i
    · by_cases hx₃ : X₃.down = 0
      · exact fin_elim_eq_zero (by rw [hx₃, Nat.mul_zero]) i
      · by_cases hy₂ : Y₂.down = 0
        · exact fin_elim_eq_zero (by rw [hy₂, Nat.zero_mul, Nat.mul_zero]) j
        · by_cases hy₃ : Y₃.down = 0
          · exact fin_elim_eq_zero (by rw [hy₃, Nat.mul_zero, Nat.mul_zero]) j
          · have hx2 : 0 < X₂.down := Nat.pos_of_ne_zero hx₂
            have hx3 : 0 < X₃.down := Nat.pos_of_ne_zero hx₃
            have hy2 : 0 < Y₂.down := Nat.pos_of_ne_zero hy₂
            have hy3 : 0 < Y₃.down := Nat.pos_of_ne_zero hy₃
            have hx23 : 0 < X₂.down * X₃.down := Nat.mul_pos hx2 hx3
            have hy23 : 0 < Y₂.down * Y₃.down := Nat.mul_pos hy2 hy3
            rw [f2Kron_apply hx23 hy23, f2Kron_apply hx3 hy3, f2Kron_apply hx3 hy3, f2Kron_apply hx2 hy2]
            rw [Bool.and_assoc]
            congr 1
            · congr 1
              · apply Fin.ext; dsimp; rw [Nat.div_div_eq_div_mul, Nat.mul_comm X₃.down X₂.down]
              · apply Fin.ext; dsimp; rw [Nat.div_div_eq_div_mul, Nat.mul_comm Y₃.down Y₂.down]
            · congr 1
              · congr 1
                · apply Fin.ext; dsimp
                  exact nat_div_mod_assoc_div i.val X₂.down X₃.down hx2 hx3
                · apply Fin.ext; dsimp
                  exact nat_div_mod_assoc_div j.val Y₂.down Y₃.down hy2 hy3
              · congr 1
                · apply Fin.ext; dsimp; exact nat_div_mod_assoc_mod i.val X₂.down X₃.down
                · apply Fin.ext; dsimp; exact nat_div_mod_assoc_mod j.val Y₂.down Y₃.down
  lunit_unit := rfl
  triangle X Y := by
    rw [f2Kron_id_castId X.down (Nat.one_mul Y.down)]
    rw [f2MatMul_castId_castId (Nat.mul_assoc X.down 1 Y.down) (congrArg (X.down * ·) (Nat.one_mul Y.down))]
    rw [f2Kron_castId_id (Nat.mul_one X.down) Y.down]
  runit_tensor X Y := by
    rw [f2Kron_id_castId X.down (Nat.mul_one Y.down)]
    rw [f2MatMul_castId_castId (Nat.mul_assoc X.down Y.down 1) (congrArg (X.down * ·) (Nat.mul_one Y.down))]

lemma part3_proof :
    IsTerminalUnit setVBase.toVBase ∧
      ∃ (V : VBase),
        IsFinVectF2 V ∧
        ¬ IsTerminalUnit V ∧
        ∃ (Z U : VCat V),
          Z.Ob = PUnit ∧ U.Ob = PUnit ∧
          (∀ x y, Z.hom x y ≠ V.unit) ∧
          (∀ x y, U.hom x y = V.unit) ∧
          Nonempty (GradedVFibration V unitSmallCat) ∧
          ¬ Nonempty (VFunctor Z U) := by
  refine ⟨fun _ => ⟨⟨fun _ => PUnit.unit⟩, fun _ _ => funext fun _ => rfl⟩,
    finVectF2, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    ?_, ?_⟩
  · intro hTerm
    have h2 := (hTerm (ULift.up 1)).2 (fun _ _ => true) (fun _ _ => false)
    have htf := congrFun (congrFun h2 ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩
    exact Bool.noConfusion htf
  · let Z : VCat finVectF2 := {
      Ob := PUnit
      hom := fun _ _ => ULift.up 0
      id := fun _ _ j => Fin.elim0 j
      comp := fun _ _ _ _ j => Fin.elim0 j
      id_comp := fun _ _ => funext fun _ => funext fun j => Fin.elim0 j
      comp_id := fun _ _ => funext fun _ => funext fun j => Fin.elim0 j
      comp_assoc := fun _ _ _ _ => funext fun _ => funext fun j => Fin.elim0 j
    }
    let U : VCat finVectF2 := {
      Ob := PUnit
      hom := fun _ _ => ULift.up 1
      id := fun _ => f2IdMat 1
      comp := fun _ _ _ => f2CastId (Nat.one_mul 1)
      id_comp := fun _ _ => by
        funext a b
        have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
        have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp b.isLt)
        subst ha; subst hb; rfl
      comp_id := fun _ _ => by
        funext a b
        have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
        have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp b.isLt)
        subst ha; subst hb; rfl
      comp_assoc := fun _ _ _ _ => by
        funext a b
        have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
        have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp b.isLt)
        subst ha; subst hb; rfl
    }
    refine ⟨Z, U, rfl, rfl, ?_, fun _ _ => rfl, ?_, ?_⟩
    · intro _ _ h
      have h0 := congrArg ULift.down h
      exact Nat.noConfusion h0
    · let F : IndexedVCat finVectF2 unitSmallCat := {
        fiber := fun _ => U
        reindex := fun _ => VFunctor.id U
        reindex_id := fun _ => rfl
        reindex_comp := fun _ _ => by
          apply eq_of_heq
          refine vfunctor_heq rfl rfl _ _ (HEq.refl _) ?_
          refine vhom_fun2_heq rfl rfl _ _ (fun x y => ?_)
          exact heq_of_eq (finVectF2.id_comp _).symm
      }
      exact ⟨grothV unitSmallCat F⟩
    · rintro ⟨G⟩
      have hid := G.map_id PUnit.unit
      have h00 := congrFun (congrFun hid ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩
      exact Bool.noConfusion h00

end OMA.P_mo_515429

theorem OMA.solution : type_of% @OMA.S_mo_515429.main :=
  ⟨fun _ C => ⟨OMA.P_mo_515429.grothV C, OMA.P_mo_515429.unGrothV C,
      OMA.P_mo_515429.unGroth_groth, OMA.P_mo_515429.groth_unGroth⟩,
   fun V C F => OMA.P_mo_515429.part2_proof V C F,
   OMA.P_mo_515429.part3_proof⟩
