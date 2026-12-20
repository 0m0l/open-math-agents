import OMAStatements.S_mo_173530
import Mathlib

-- Problem: mo-173530
-- Upstream: https://mathoverflow.net/questions/173530
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_173530
open CategoryTheory AlgebraicGeometry OMA.S_mo_173530
open scoped Classical
noncomputable section
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}

lemma atPut (x : Γ(M,U)) : put M U x U = x := Pi.single_eq_same _ _
lemma offPut (x : Γ(M,U)) (h : V ≠ U) : put M U x V = 0 := Pi.single_eq_of_ne h _

lemma gen (M : X.Modules) (i : U ⟶ V) (a : Γ(X,U)) (x : Families M) :
    act M (FreeRing.of (⟨U,V,i,a⟩ : Label X)) x =
      put M U (a • M.presheaf.map i.op (x V)) := by
  rw [act, FreeRing.lift_of]
  rfl

lemma diag (M : X.Modules) (a : Γ(X,U)) (x : Families M) :
    act M (FreeRing.of (⟨U,U,𝟙 U,a⟩ : Label X)) x = put M U (a • x U) := by
  rw [gen, op_id, CategoryTheory.Functor.map_id]
  rfl

def point (f : M ⟶ N) : Families M →+ Families N :=
  AddMonoidHom.mk' (fun x U => f.app U (x U)) (by intros; funext U; simp)

lemma pointPut (f : M ⟶ N) (x : Γ(M,U)) :
    point f (put M U x) = put N U (f.app U x) := by
  funext V
  change f.app V (put M U x V) = _
  by_cases h : V = U
  · subst V; rw [atPut, atPut]
  rw [offPut x h, offPut _ h, map_zero]

lemma comm (f : M ⟶ N) (r : R X) (x : Families M) :
    point f (act M r x) = act N r (point f x) := by
  induction r using FreeRing.induction_on generalizing x with
  | hn1 => rw [map_neg, map_neg, map_one, map_one]; exact map_neg (point f) x
  | ha r s hr hs =>
    rw [map_add, map_add (act N)]
    exact (map_add (point f) _ _).trans (congrArg₂ (· + ·) (hr x) (hs x))
  | hm r s hr hs => simp [hr, hs]
  | hb g =>
    obtain ⟨U,V,i,a⟩ := g
    rw [gen, gen, pointPut, f.app_smul]
    have h := ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op) (x V)
    exact congrArg (fun z : Γ(N,U) => put N U (a • z)) h

def send (f : M ⟶ N) : view M ⟶ view N :=
  ModuleCat.ofHom (X := view M) (Y := view N)
    { toFun := point f
      map_add' := map_add _
      map_smul' := comm f }

def embed (X : Scheme.{u}) : X.Modules ⥤ ModuleCat.{u} (R X) where
  obj := view
  map := send
  map_id _ := rfl
  map_comp _ _ := rfl

variable (t : view M ⟶ view N)

lemma equivGen (i : U ⟶ V) (a : Γ(X,U)) (x : Families M) :
    t.hom (put M U (a • M.presheaf.map i.op (x V))) U =
      a • N.presheaf.map i.op (t.hom x V) := by
  let r := FreeRing.of (⟨U,V,i,a⟩ : Label X)
  have h : t.hom (act M r x) = act N r (t.hom x) := t.hom.map_smul r x
  unfold r at h
  erw [gen, gen] at h
  exact (congrFun h U).trans (atPut _)

lemma proj (a : Γ(X,U)) (x : Families M) :
    t.hom (put M U (a • x U)) U = a • t.hom x U := by
  have h := equivGen t (𝟙 U) a x
  erw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
  exact h

lemma coord (x : Families M) (U : X.Opens) :
    t.hom (put M U (x U)) U = t.hom x U := by
  simpa only [one_smul] using proj t (U := U) 1 x

def back : M ⟶ N :=
  ⟨{ app := fun W => ModuleCat.ofHom
       { toFun := fun x => t.hom (put M W.unop x) W.unop
         map_add' := by
           intro x y
           erw [put, Pi.single_add, map_add]
           rfl
         map_smul' := by
           intro a x
           have h := proj t (U := W.unop) a (put M W.unop x)
           erw [atPut] at h
           exact h }
     naturality := by
       intro A B i
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       have h := equivGen t i.unop 1 (put M A.unop x)
       erw [atPut, one_smul, one_smul] at h
       exact h }⟩

lemma full (X : Scheme.{u}) : (embed X).Full := by
  constructor
  intro M N t
  refine ⟨back t, ModuleCat.hom_ext (LinearMap.ext ?_)⟩
  intro x
  exact funext (coord t x)

lemma faithful (X : Scheme.{u}) : (embed X).Faithful := by
  constructor
  intro M N f g h
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  have e : f.app U (put M U x U) = g.app U (put M U x U) :=
    congrArg (fun k : view M ⟶ view N => k.hom (put M U x) U) h
  rw [atPut] at e
  exact e

lemma additive (X : Scheme.{u}) : (embed X).Additive := by
  constructor
  intro M N f g
  rfl

def Below (U : X.Opens) (M : X.Modules) (x : Families M) :=
  ∀ W : X.Opens, ¬ W ≤ U → x W = 0

lemma belowPut (U : X.Opens) (x : Γ(M,U)) : Below U M (put M U x) := by
  intro W h
  exact offPut x (fun e => h e.le)

lemma coeff (U : X.Opens) (r : R X) :
    ∃ a : Γ(X,U), ∀ (M : X.Modules) (x : Families M), Below U M x →
      Below U M (act M r x) ∧ act M r x U = a • x U := by
  induction r using FreeRing.induction_on with
  | hn1 =>
    refine ⟨-1, fun M x hx => ?_⟩
    rw [map_neg, map_one]
    change Below U M (-x) ∧ -x U = _
    exact ⟨fun W h => show -x W = 0 by rw [hx W h, neg_zero], (neg_one_smul _ _).symm⟩
  | ha r s hr hs =>
    obtain ⟨a,ha⟩ := hr
    obtain ⟨b,hb⟩ := hs
    refine ⟨a+b, fun M x hx => ?_⟩
    obtain ⟨h,e⟩ := ha M x hx
    obtain ⟨k,d⟩ := hb M x hx
    rw [map_add]
    change Below U M (act M r x + act M s x) ∧ act M r x U + act M s x U = _
    constructor
    · intro W hw
      rw [Pi.add_apply, h W hw, k W hw, add_zero]
    rw [e,d,add_smul]
  | hm r s hr hs =>
    obtain ⟨a,ha⟩ := hr
    obtain ⟨b,hb⟩ := hs
    refine ⟨a*b, fun M x hx => ?_⟩
    obtain ⟨k,d⟩ := hb M x hx
    obtain ⟨h,e⟩ := ha M _ k
    rw [map_mul]
    exact ⟨h, e.trans (by rw [d,mul_smul])⟩
  | hb g =>
    obtain ⟨W,V,i,a⟩ := g
    by_cases hv : V ≤ U
    · have hw : W ≤ U := le_trans (leOfHom i) hv
      by_cases he : U = W
      · subst W
        have ev : V = U := le_antisymm hv (leOfHom i)
        subst V
        have ei : i = 𝟙 U := Subsingleton.elim _ _
        subst i
        refine ⟨a, fun M x _ => ?_⟩
        rw [diag]
        exact ⟨belowPut _ _, atPut _⟩
      refine ⟨0, fun M x _ => ?_⟩
      rw [gen, zero_smul]
      exact ⟨fun Z hz => offPut _ (fun e => hz (e.le.trans hw)), offPut _ he⟩
    refine ⟨0, fun M x hx => ?_⟩
    rw [gen, hx V hv, map_zero, smul_zero, zero_smul]
    simp [put, Below]

lemma unique (U : X.Opens) (r : R X) : ∃! a : Γ(X,U), Corner U r a := by
  obtain ⟨a,h⟩ := coeff U r
  have ha : Corner U r a := by
    intro M x
    exact (h M _ (belowPut U x)).2.trans (by rw [atPut])
  refine ⟨a, ha, fun b hb => ?_⟩
  let L : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have e : b * 1 = a * 1 := (hb L (1 : Γ(X,U))).symm.trans (ha L (1 : Γ(X,U)))
  simpa using e

end
end OMA.Aux_mo_173530

open OMA.Aux_mo_173530 OMA.S_mo_173530 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_173530.main := by
  intro X
  refine ⟨⟨embed X, full X, faithful X, additive X, fun M => Iso.refl _, ?_⟩, ?_⟩
  · intros
    rfl
  intro U
  refine ⟨unique U, fun a => ⟨FreeRing.of (⟨U,U,𝟙 U,a⟩ : Label X), ?_⟩⟩
  intro M x
  rw [diag, atPut, atPut]
