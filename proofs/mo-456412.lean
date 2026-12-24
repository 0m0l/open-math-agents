import OMAStatements.S_mo_456412
import Mathlib
namespace OMA_H_S
open OMA.S_mo_456412

variable {X I : Type} {D : I → DG X} {E : I → I → Type}

abbrev C (F : ∀ i j, E i j → Map (D i) (D j)) (x y : X) (n : Int) : Type :=
  {h : ∀ i, (D i).H x y n // ∀ i j e, (F i j e).f (h i) = h j}

theorem fc (F : ∀ i j, E i j → Map (D i) (D j)) (i j : I) (e : E i j) {x y : X} {n m : Int}
    (h : n = m) (a : (D i).H x y n) : (F i j e).f (h ▸ a) = h ▸ (F i j e).f a := by
  subst h; rfl

theorem cv (F : ∀ i j, E i j → Map (D i) (D j)) {x y : X} {n m : Int}
    (h : n = m) (a : C F x y n) (i : I) : (h ▸ a : C F x y m).1 i = h ▸ a.1 i := by
  subst h; rfl

def L (F : ∀ i j, E i j → Map (D i) (D j)) : DG X where
  H := C F
  z := ⟨fun i => (D i).z, fun i j e => (F i j e).zero _ _ _⟩
  add a b := ⟨fun i => (D i).add (a.1 i) (b.1 i), fun i j e => by
    rw [(F i j e).add, a.2, b.2]⟩
  unit x := ⟨fun i => (D i).unit x, fun i j e => (F i j e).unit x⟩
  mul a b := ⟨fun i => (D i).mul (a.1 i) (b.1 i), fun i j e => by
    rw [(F i j e).mul, a.2, b.2]⟩
  d a := ⟨fun i => (D i).d (a.1 i), fun i j e => by rw [(F i j e).d, a.2]⟩
  az a := Subtype.ext (funext fun i => (D i).az _)
  aa a := Subtype.ext (funext fun i => (D i).aa _)
  ac a b := Subtype.ext (funext fun i => (D i).ac _ _)
  asoc a b c := Subtype.ext (funext fun i => (D i).asoc _ _ _)
  dl a b := Subtype.ext (funext fun i => (D i).dl _ _)
  dd a := Subtype.ext (funext fun i => (D i).dd _)
  left a b c := Subtype.ext (funext fun i => (D i).left _ _ _)
  right a b c := Subtype.ext (funext fun i => (D i).right _ _ _)
  lu a := by
    apply Subtype.ext; funext i
    rw [cv]; exact (D i).lu (a.1 i)
  ru a := by
    apply Subtype.ext; funext i
    rw [cv]; exact (D i).ru (a.1 i)
  assoc a b c := by
    apply Subtype.ext; funext i
    rw [cv]; exact (D i).assoc (a.1 i) (b.1 i) (c.1 i)
  deriv a b := by
    apply Subtype.ext; funext i
    refine ((D i).deriv (a.1 i) (b.1 i)).trans ?_
    dsimp only
    rw [cv, cv]

theorem mext {A B : DG X} (u v : Map A B)
    (h : ∀ x y n (a : A.H x y n), u.f a = v.f a) : u = v := by
  cases u; cases v
  congr
  funext x y n a
  exact h x y n a

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_456412.main := by
  intro X I D E F
  refine ⟨OMA_H_S.L F, fun i =>
    { f := fun a => a.1 i
      zero := fun _ _ _ => rfl
      add := fun _ _ => rfl
      unit := fun _ => rfl
      mul := fun _ _ => rfl
      d := fun _ => rfl }, ?_, ?_⟩
  · intro i j e x y n a
    exact a.2 i j e
  · intro A q hq
    refine ⟨{ f := fun a => ⟨fun i => (q i).f a, fun i j e => hq i j e _ _ _ a⟩
              zero := fun x y n => Subtype.ext (funext fun i => (q i).zero x y n)
              add := fun a b => Subtype.ext (funext fun i => (q i).add a b)
              unit := fun x => Subtype.ext (funext fun i => (q i).unit x)
              mul := fun a b => Subtype.ext (funext fun i => (q i).mul a b)
              d := fun a => Subtype.ext (funext fun i => (q i).d a) }, ?_, ?_⟩
    · intro i x y n a
      rfl
    · intro u hu
      apply OMA_H_S.mext
      intro x y n a
      apply Subtype.ext
      funext i
      exact hu i x y n a
