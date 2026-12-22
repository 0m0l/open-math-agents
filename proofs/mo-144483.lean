import OMAStatements.S_mo_144483
import Mathlib

-- Problem: mo-144483
-- Upstream: https://mathoverflow.net/questions/144483
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_144483

open CategoryTheory CategoryTheory.Limits MonoidalCategory

abbrev GA : Type := Multiplicative (ZMod 2)
abbrev GV : Type := Discrete GA

instance gvSub (a b : GV) : Subsingleton (a ⟶ b) := inferInstance

instance gvSymm : SymmetricCategory GV where
  braiding a b := Discrete.eqToIso (mul_comm a.as b.as)
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _
  symmetry _ _ := Subsingleton.elim _ _

def gvAdj (a : GV) : tensorLeft a ⊣ tensorLeft (Discrete.mk (a.as⁻¹) : GV) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x y =>
        { toFun := fun f => Discrete.eqToHom (by
            have h : a.as * x.as = y.as := Discrete.eq_of_hom f
            change x.as = a.as⁻¹ * y.as
            rw [← h]; simp)
          invFun := fun f => Discrete.eqToHom (by
            have h : x.as = a.as⁻¹ * y.as := Discrete.eq_of_hom f
            change a.as * x.as = y.as
            rw [h]; simp)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

instance gvClosed : MonoidalClosed GV where
  closed a := { rightAdj := _, adj := gvAdj a }

/-- The enriched category on `X` whose hom objects are differences of `f`. -/
abbrev mkCat(X : Type) (f : X → GA) : EnrichedCategory GV X where
  Hom x y := Discrete.mk ((f x)⁻¹ * f y)
  id x := Discrete.eqToHom (by change (1 : GA) = (f x)⁻¹ * f x; simp)
  comp x y z := Discrete.eqToHom (by
    change ((f x)⁻¹ * f y) * ((f y)⁻¹ * f z) = (f x)⁻¹ * f z
    simp [mul_assoc])
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

def mkC (X : Type) (f : X → GA) : EnrichedCat.{0, 0, 0} GV :=
  letI := mkCat X f
  EnrichedCat.of GV X

def pt (X : Type) (f : X → GA) (x : X) :
    EnrichedFunctor GV (mkC Unit fun _ => 1) (mkC X f) where
  obj _ := x
  map _ _ := Discrete.eqToHom (by
    change (1 : GA)⁻¹ * 1 = (f x)⁻¹ * f x
    simp)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

theorem key (h : HasColimitsOfSize.{0, 0} (EnrichedCat.{0, 0, 0} GV)) : False := by
  let P : EnrichedCat.{0, 0, 0} GV := mkC Unit fun _ => 1
  have : HasColimitsOfShape (Discrete WalkingPair) (EnrichedCat.{0, 0, 0} GV) :=
    h.has_colimits_of_shape _
  let i : P ⟶ P ⨿ P := coprod.inl
  let j : P ⟶ P ⨿ P := coprod.inr
  let i' : EnrichedFunctor GV P (P ⨿ P : EnrichedCat.{0, 0, 0} GV) := i
  let j' : EnrichedFunctor GV P (P ⨿ P : EnrichedCat.{0, 0, 0} GV) := j
  have main : ∀ f : Bool → GA,
      (EnrichedCategory.Hom (V := GV) (i'.obj ()) (j'.obj ())).as = (f false)⁻¹ * f true := by
    intro f
    let a : P ⟶ mkC Bool f := pt Bool f false
    let b : P ⟶ mkC Bool f := pt Bool f true
    let d : P ⨿ P ⟶ mkC Bool f := coprod.desc a b
    let d' : EnrichedFunctor GV (P ⨿ P : EnrichedCat.{0, 0, 0} GV) (mkC Bool f) := d
    have h1 : i ≫ d = a := coprod.inl_desc a b
    have h2 : j ≫ d = b := coprod.inr_desc a b
    have e1 : d'.obj (i'.obj ()) = false :=
      congrArg (fun F : EnrichedFunctor GV P (mkC Bool f) => F.obj ()) h1
    have e2 : d'.obj (j'.obj ()) = true :=
      congrArg (fun F : EnrichedFunctor GV P (mkC Bool f) => F.obj ()) h2
    have e3 := Discrete.eq_of_hom (d'.map (i'.obj ()) (j'.obj ()))
    rw [e1, e2] at e3
    exact e3
  have q := (main fun _ => 1).symm.trans
    (main fun x => if x then Multiplicative.ofAdd 1 else 1)
  revert q
  decide +kernel


end OMA.S_mo_144483

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144483.main) := fun h =>
  OMA.S_mo_144483.key (h OMA.S_mo_144483.GV)
