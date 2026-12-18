import OMAStatements.S_mo_404337
import Mathlib

-- Problem: mo-404337
-- Upstream: https://mathoverflow.net/questions/404337
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_404337
open OMA.S_mo_404337
universe u v
variable {A : KripkeFrame.{u}} {B : KripkeFrame.{v}}

lemma pull (f : BoundedMorphism A B) (V : Nat → B.World → Prop)
    (p : ModalFormula) (x : A.World) :
    satisfies A (fun n y => V n (f.toFun y)) x p ↔ satisfies B V (f.toFun x) p := by
  induction p generalizing x with
  | var | bot => rfl
  | imp _ _ ih ik => simp only [satisfies, ih, ik]
  | box p ih =>
    simp only [satisfies]
    constructor
    · intro h z hz
      obtain ⟨y, hy, rfl⟩ := f.back x z hz
      exact (ih y).mp (h y hy)
    · intro h y hy
      exact (ih y).mpr (h _ (f.forth x y hy))

lemma restrictValid (f : BoundedMorphism A B) (hf : Function.Injective f.toFun)
    {p : ModalFormula} (h : frameValid B p) : frameValid A p := by
  intro V x
  let W := fun n z => ∃ y, f.toFun y = z ∧ V n y
  have e : (fun n y => W n (f.toFun y)) = V := by
    funext n y
    simp [W, hf.eq_iff]
  exact e ▸ (pull f W p x).mpr (h W _)

lemma ontoValid (f : BoundedMorphism A B) (hf : Function.Surjective f.toFun)
    (p : ModalFormula) (h : frameValid A p) : frameValid B p := by
  intro V z
  obtain ⟨x, rfl⟩ := hf z
  exact (pull f V p x).mp (h _ x)

def inc (F : KripkeFrame.{1}) (w : F.World) : BoundedMorphism (genSubframe F w) F where
  toFun x := x.val
  forth _ _ h := h
  back x y h := ⟨⟨y, x.property.tail h⟩, h, rfl⟩

lemma generated (F : KripkeFrame.{1}) (p : ModalFormula) :
    frameValid F p ↔ ∀ w, frameValid (genSubframe F w) p := by
  constructor
  · exact fun h w => restrictValid (inc F w) (fun _ _ => Subtype.ext) h
  · intro h V w
    exact (pull (inc F w) V p ⟨w, .refl⟩).mp (h w _ _)

def component {I : Type} (F : I → KripkeFrame.{0}) (i : I) :
    BoundedMorphism (F i) (disjointUnion F) where
  toFun x := ⟨i, x⟩
  forth _ _ h := ⟨rfl, h⟩
  back := by
    rintro x ⟨j,y⟩ ⟨e,h⟩
    change i = j at e
    subst j
    exact ⟨y,h,rfl⟩

lemma unionLaw (I : Type) (F : I → KripkeFrame.{0}) (p : ModalFormula) :
    frameValid (disjointUnion F) p ↔ ∀ i, frameValid (F i) p := by
  constructor
  · intro h i
    apply restrictValid (component F i) _ h
    intro x y e
    change (⟨i,x⟩ : Σ j, (F j).World) = ⟨i,y⟩ at e
    cases e
    rfl
  · rintro h V ⟨i,x⟩
    exact (pull (component F i) V p x).mp (h i _ x)

def layer (F : KripkeFrame.{1}) (w : F.World) : ℕ → Set F.World
  | 0 => Set.range (fun _ : Unit => w)
  | n+1 => ⋃ x : layer F w n, {y | F.rel x.val y}

lemma localSmall (F : KripkeFrame.{1})
    (h : ∀ w, Small.{0} {x // F.rel w x}) (w : F.World) :
    Small.{0} (genSubframe F w).World := by
  have hs : ∀ n, Small.{0} (layer F w n) := by
    intro n
    induction n with
    | zero => rw [layer]; infer_instance
    | succ n ih =>
      rw [layer]
      exact @small_iUnion _ _ ih _ (fun x => h x.val)
  change Small.{0} (↥{x | Relation.ReflTransGen F.rel w x})
  apply small_subset (s := ⋃ n, layer F w n)
  intro x hx
  change Relation.ReflTransGen F.rel w x at hx
  induction hx with
  | refl => exact Set.mem_iUnion.mpr ⟨0, by rw [layer]; exact ⟨(),rfl⟩⟩
  | tail _ hy ih =>
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ih
    exact Set.mem_iUnion.mpr ⟨n+1, by rw [layer]; exact Set.mem_iUnion.mpr ⟨⟨_,hn⟩,hy⟩⟩

lemma reduceFrame (F : KripkeFrame.{1}) [Small.{0} F.World] :
    ∃ G : KripkeFrame.{0}, ∀ p, frameValid G p ↔ frameValid F p := by
  let e := (equivShrink.{0} F.World).symm
  let G : KripkeFrame.{0} := ⟨Shrink.{0} F.World, fun x y => F.rel (e x) (e y)⟩
  let f : BoundedMorphism G F :=
    { toFun := e
      forth := fun _ _ h => h
      back := by
        intro x z hz
        obtain ⟨y,rfl⟩ := e.surjective z
        exact ⟨y,hz,rfl⟩ }
  exact ⟨G, fun p => ⟨ontoValid f e.surjective p, restrictValid f e.injective⟩⟩

lemma reduction (F : KripkeFrame.{1}) (h : ∀ w, Small.{0} {x // F.rel w x}) :
    ∃ G : KripkeFrame.{0}, ∀ p, frameValid G p ↔ frameValid F p := by
  classical
  let I := {p // ¬ frameValid F p}
  have witness : ∀ i : I, ∃ w, ¬ frameValid (genSubframe F w) i.val := by
    intro i
    exact not_forall.mp (mt (generated F i.val).mpr i.property)
  choose w hw using witness
  have sm := localSmall F h
  choose G hG using fun i : I => @reduceFrame (genSubframe F (w i)) (sm (w i))
  refine ⟨disjointUnion G, fun p => ?_⟩
  rw [unionLaw]
  constructor
  · intro hp
    by_contra hn
    let i : I := ⟨p,hn⟩
    exact hw i ((hG i p).mp (hp i))
  · exact fun hp i => (hG i p).mpr ((generated F p).mp hp (w i))

end OMA.Aux_mo_404337

open OMA.Aux_mo_404337 in
theorem OMA.solution : type_of% @OMA.S_mo_404337.main := by
  exact ⟨generated, unionLaw, fun _ _ f => ontoValid f, reduction⟩
