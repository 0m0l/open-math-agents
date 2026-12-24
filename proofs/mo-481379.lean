import OMAStatements.S_mo_481379
import Mathlib
open CategoryTheory AlgebraicGeometry OMA.S_mo_481379
universe u
private theorem cone_ext {B : Scheme.{u}} {G P U T S : Over B} {D : Data G P U T} {c d : Cone D S} (ht : c.t = d.t) (hx : c.x = d.x) (he : ∀ {R} (h : R ⟶ S) a, (c.iso h a).1 = (d.iso h a).1) : c = d := by
  cases c; cases d; cases ht; cases hx; congr 1
  funext R h
  exact Equiv.ext (fun a => Subtype.ext (he h a))

theorem OMA.solution : type_of% @OMA.S_mo_481379.main := by
  classical
  intro B G P U T D S
  letI (R : Over B) : Group (Pt G R) := D.grp R
  let make (p : Pt P S) : Cone D S := {
    t := p ≫ D.base
    x := p ≫ D.f
    iso := fun h => Equiv.ofBijective (fun a => ⟨D.act (h ≫ p) a, by rw [D.invariant, Category.assoc]⟩) (by
      constructor
      · intro a b hab
        have hh := D.torsor (h ≫ p) (D.act (h ≫ p) b) (D.invariant _ _).symm
        exact hh.unique (congrArg Subtype.val hab) rfl
      · intro q
        obtain ⟨a,ha,_⟩ := D.torsor (h ≫ p) q.1 (by rw [Category.assoc, q.2])
        exact ⟨a, Subtype.ext ha⟩)
    naturality := fun h k a => by
      change k ≫ D.act (h ≫ p) a = D.act ((k ≫ h) ≫ p) _
      rw [Category.assoc, D.nat_act]
    linear := fun h a b => (D.mul_act _ _ _).symm
    overU := fun h a => by
      change D.act (h ≫ p) a ≫ D.f = D.targetAct (h ≫ p ≫ D.f) a
      simpa using D.equivariant (h ≫ p) a }
  let ev (c : Cone D S) := (c.iso (𝟙 S) 1).1
  have unitres {R : Over B} (h : R ⟶ S) : h ≫ (1 : Pt G S) = (1 : Pt G R) := by
    have eqn := D.res h 1 1
    change h ≫ ((1 : Pt G S) * 1) = (h ≫ (1 : Pt G S)) * (h ≫ (1 : Pt G S)) at eqn
    simpa using (mul_left_cancel (show (h ≫ (1 : Pt G S)) * 1 = (h ≫ (1 : Pt G S)) * (h ≫ (1 : Pt G S)) by simpa using eqn)).symm
  refine ⟨⟨make, ev, fun p => ?_, fun c => ?_⟩, fun p => ⟨rfl,rfl,fun h a => rfl⟩⟩
  · change D.act (𝟙 S ≫ p) 1 = p
    exact (D.one_act _).trans (Category.id_comp p)
  · apply cone_ext
    · simpa [make,ev] using (c.iso (𝟙 S) 1).2
    · change ev c ≫ D.f = c.x
      calc
        ev c ≫ D.f = D.targetAct (𝟙 S ≫ c.x) 1 := by
          simpa [ev] using c.overU (𝟙 S) 1
        _ = c.x := by
          rw [Category.id_comp]
          exact D.one_target c.x
    · intro R h a
      change D.act (h ≫ (c.iso (𝟙 S) 1).1) a = _
      rw [c.naturality, Category.comp_id, unitres]
      rw [← c.linear h 1 a]
      exact congrArg (fun z => (c.iso h z).1) (one_mul a)
