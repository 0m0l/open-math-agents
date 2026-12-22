import Mathlib

/-!
# An automorphism of a presheaf topos with ordinary Lefschetz number one

Source: https://mathoverflow.net/questions/415566

We use the geometric points of the presheaf topos on the face poset of
the two-sided infinite path. The proposed universal criterion uses ordinary
rational cohomology, without supports. A fixed point means a geometric point
isomorphic to its image under the automorphism.
-/

open CategoryTheory Opposite
open CategoryTheory.Limits hiding pullback

namespace OMA.S_mo_415566

inductive Cell where
  | vertex : ℤ → Cell
  | edge : ℤ → Cell
  deriving DecidableEq

def incidence : Cell → Cell → Prop
  | .vertex i, .vertex j => i = j
  | .edge i, .edge j => i = j
  | .vertex i, .edge j => i = j ∨ i = j+1
  | .edge _, .vertex _ => False

instance : PartialOrder Cell where
  le := incidence
  le_refl a := by cases a <;> rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [incidence]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [incidence]

def move (k : ℤ) : Cell → Cell
  | .vertex i => .vertex (i+k)
  | .edge i => .edge (i+k)

def shiftOrder (k : ℤ) : Cell ≃o Cell where
  toFun := move k
  invFun := move (-k)
  left_inv a := by cases a <;> simp [move]
  right_inv a := by cases a <;> simp [move]
  map_rel_iff' := by
    intro a b
    change incidence (move k a) (move k b) ↔ incidence a b
    cases a <;> cases b <;> simp only [move, incidence] <;> omega

def shiftSite (k : ℤ) : Cell ⥤ Cell where
  obj := move k
  map f := homOfLE ((shiftOrder k).monotone (leOfHom f))

abbrev Presheaves := Cellᵒᵖ ⥤ Type
abbrev QPresheaves := Cellᵒᵖ ⥤ ModuleCat.{0} ℚ

def pullback (k : ℤ) : Presheaves ⥤ Presheaves :=
  (Functor.whiskeringLeft Cellᵒᵖ Cellᵒᵖ (Type)).obj (shiftSite k).op

def shiftRational (k : ℤ) : QPresheaves ⥤ QPresheaves :=
  (Functor.whiskeringLeft Cellᵒᵖ Cellᵒᵖ (ModuleCat.{0} ℚ)).obj (shiftSite k).op

def forgetRational : QPresheaves ⥤ Presheaves :=
  (Functor.whiskeringRight Cellᵒᵖ (ModuleCat.{0} ℚ) (Type)).obj (forget (ModuleCat.{0} ℚ))

abbrev rationalUnit : QPresheaves := (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- A global section is a family compatible with all restriction maps. -/
def GlobalSections (F : QPresheaves) :=
  {s : ∀ x : Cellᵒᵖ, F.obj x // ∀ {x y : Cellᵒᵖ} (u : x ⟶ y), F.map u (s x) = s y}

/-- Evaluating a map out of the constant free rank-one module at its generator. -/
def evalOne (F : QPresheaves) (f : rationalUnit ⟶ F) : GlobalSections F :=
  ⟨fun x => f.app x (1 : ℚ), fun {x y} u => by
    have h : f.app y = f.app x ≫ F.map u := by
      simpa only [rationalUnit, Functor.const_obj_obj, Functor.const_obj_map,
        Category.id_comp] using f.naturality u
    exact (congrArg (fun m : rationalUnit.obj y ⟶ F.obj y => m (1 : ℚ)) h).symm⟩

def scalarMap (a : ℚ) : rationalUnit ⟶ rationalUnit :=
  (Functor.const _).map (ModuleCat.ofHom (a • LinearMap.id))

/-- The identity and translation have the same ordinary rational cohomology
data. Yet there are geometric points, and translation has no geometric point
fixed up to isomorphism. The natural representation of global sections by the
constant free rank-one module identifies their right derived functors with the
Ext groups in the statement. -/
theorem main :
    (pullback 3).IsEquivalence ∧
    (pullback 3).IsLeftAdjoint ∧ PreservesFiniteLimits (pullback 3) ∧
    shiftRational 3 ⋙ forgetRational = forgetRational ⋙ pullback 3 ∧
    (∃ P : Presheaves ⥤ Type, P.IsLeftAdjoint ∧ PreservesFiniteLimits P) ∧
    (∀ P : Presheaves ⥤ Type, P.IsLeftAdjoint → PreservesFiniteLimits P →
      IsEmpty (P ≅ pullback 3 ⋙ P)) ∧
    (∀ F : QPresheaves, Function.Bijective (evalOne F)) ∧
    (∀ {F G : QPresheaves} (m : F ⟶ G) (f : rationalUnit ⟶ F) (x : Cellᵒᵖ),
      (evalOne G (f ≫ m)).val x = m.app x ((evalOne F f).val x)) ∧
    (∃ e : ℚ ≃ₗ[ℚ] (rationalUnit ⟶ rationalUnit),
      (∀ a : ℚ, e a = scalarMap a) ∧
      ∃ t : ℚ →ₗ[ℚ] ℚ,
        (∀ a : ℚ, t a = e.symm ((shiftRational 3).map (e a))) ∧
        t = LinearMap.id ∧ LinearMap.trace ℚ ℚ t = 1) ∧
    (∃ h : HasExt.{0} QPresheaves, letI := h
      ∀ n : ℕ, Subsingleton (Abelian.Ext.{0} rationalUnit rationalUnit (n+1))) := by
  sorry

end OMA.S_mo_415566
