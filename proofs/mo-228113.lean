import OMAStatements.S_mo_228113
import Mathlib
open OMA.S_mo_228113
namespace Model
open Classical
lemma map_cons {X Y : Type} {n : Nat} (f : X → Y) (x : X) (v : Fin n → X) :
    (fun i : Fin (n+1) => f (Fin.cons (α := fun _ => X) x v i)) = Fin.cons (α := fun _ => Y) (f x) (fun i => f (v i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma truth {X S : Type} [Semigroup S] (r : X → X → Prop) (t e : S)
    (f : X → S) (inj : Function.Injective f)
    (rel : ∀ x y, r x y ↔ f x * f y = e)
    (dom : ∀ s, s * t = e ↔ ∃ x, f x = s)
    {n} (p : F MemAt n) (v : Fin n → X) :
    Holds (mi r) p v ↔ Holds (si t e) (tr p) (fun i => f (v i)) := by
  induction p with
  | a a =>
    cases a with
    | eq i j => exact ⟨congrArg f, fun h => inj h⟩
    | mem i j => exact rel _ _
  | bot => rfl
  | imp p q hp hq => simp only [Holds, tr, hp, hq]
  | all p ih =>
    simp only [Holds, tr, si, Fin.cons_zero]
    constructor
    · intro h s hs
      obtain ⟨x, rfl⟩ := (dom s).mp hs
      have hx := (ih (v := Fin.cons (α := fun _ => X) x v)).mp (h x)
      simpa only [map_cons] using hx
    · intro h x
      apply (ih (v := Fin.cons (α := fun _ => X) x v)).mpr
      simpa only [map_cons] using h (f x) ((dom _).mpr ⟨x,rfl⟩)

inductive Carrier (X : Type) where
| val : X → Carrier X
| tag : Carrier X
| hit : Carrier X
| zero : Carrier X
open Carrier
noncomputable def mul {X : Type} (r : X → X → Prop) : Carrier X → Carrier X → Carrier X
| val x, val y => if r x y then hit else zero
| val _, tag => hit
| _, _ => zero

noncomputable def sg {X : Type} (r : X → X → Prop) : Semigroup (Carrier X) where
  mul := mul r
  mul_assoc := by
    intro a b c
    change mul r (mul r a b) c = mul r a (mul r b c)
    cases a <;> cases b <;> cases c <;> simp [mul]
    all_goals split_ifs <;> rfl

lemma model_rel {X : Type} (r : X → X → Prop) (x y : X) :
    r x y ↔ @HMul.hMul (Carrier X) _ _ (@instHMul _ (sg r).toMul) (val x) (val y) = hit := by
  change r x y ↔ (if r x y then hit else zero : Carrier X) = hit
  classical
  by_cases h : r x y <;> simp [h]

lemma model_dom {X : Type} (r : X → X → Prop) (s : Carrier X) :
    @HMul.hMul (Carrier X) _ _ (@instHMul _ (sg r).toMul) s tag = hit ↔ ∃ x, val x = s := by
  change mul r s tag = hit ↔ ∃ x, val x = s
  cases s <;> simp [mul]
end Model

theorem OMA.solution : type_of% @OMA.S_mo_228113.main := by
  classical
  intro T
  constructor
  · rintro ⟨X, ne, r, hr⟩
    letI := Model.sg r
    refine ⟨Model.Carrier X, inferInstance, .tag, .hit, ?_, ?_⟩
    · obtain ⟨x⟩ := ne
      exact ⟨.val x, rfl⟩
    · intro p hp
      have h := (Model.truth r Model.Carrier.tag Model.Carrier.hit Model.Carrier.val
        (fun _ _ h => Model.Carrier.val.inj h) (Model.model_rel r) (Model.model_dom r) p Fin.elim0).mp (hr p hp)
      convert h using 1
  · rintro ⟨S, sg, t, e, ne, hr⟩
    letI := sg
    let X := {x : S // x * t = e}
    let r : X → X → Prop := fun x y => x.val * y.val = e
    refine ⟨X, ?_, r, ?_⟩
    · obtain ⟨x,hx⟩ := ne
      exact ⟨⟨x,hx⟩⟩
    · intro p hp
      apply (Model.truth r t e Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
        (fun s => ⟨fun h => ⟨⟨s,h⟩,rfl⟩, fun ⟨x,h⟩ => h ▸ x.property⟩) p Fin.elim0).mpr
      convert hr p hp using 1
