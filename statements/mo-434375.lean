import Mathlib

/-!
# Equivariant K-theory for products of groups?

Source: https://mathoverflow.net/questions/434375

We use the orbit/character presentation of complex equivariant K⁰ of a finite
set for elementary abelian 2-groups. An equivariant bundle on an orbit is
specified by its stabilizer representation on one fiber. The stabilizer is
constant on the orbit (the group is abelian); its complex irreducibles are
characters with values in {+1,-1}, written additively in Fin 2. Virtual
bundles thus have one integer multiplicity per orbit and stabilizer character.
-/
namespace OMA.S_mo_434375

structure Action (G X : Type) [AddCommGroup G] where
  act : G → X → X
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ g h x, act (g+h) x = act g (act h x)

variable {G X : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]

def orbits (A : Action G X) : Finset (Finset X) :=
  Finset.univ.image (fun x => Finset.univ.image (fun g => A.act g x))

def stab (A : Action G X) (s : Finset X) : Finset G :=
  Finset.univ.filter (fun g => ∀ x ∈ s, A.act g x = x)

/-- Encode a stabilizer character by its extension by zero off the stabilizer. -/
def chars (S : Finset G) : Finset (G → Fin 2) := Finset.univ.filter (fun f =>
  (∀ g, g ∉ S → f g = 0) ∧ f 0 = 0 ∧ ∀ g ∈ S, ∀ h ∈ S, f (g+h) = f g + f h)

def basis (A : Action G X) := (orbits A).sigma (fun s => chars (stab A s))

abbrev C := Fin 2
abbrev V := C × C

/-- Additive group in the finite-orbit, stabilizer-character model. -/
abbrev K0 (A : Action V V) := ↥(basis A) → ℤ

theorem main : ∃ A B : Action V V,
    (∃ e : V ≃ V, ∀ (g : C) x, e (A.act (g,0) x) = B.act (g,0) (e x)) ∧
    (∃ e : V ≃ V, ∀ (h : C) x, e (A.act (0,h) x) = B.act (0,h) (e x)) ∧
    Module.finrank ℤ (K0 A) = 1 ∧ Module.finrank ℤ (K0 B) = 4 ∧
    ¬ Nonempty (K0 A ≃+ K0 B) := by sorry

end OMA.S_mo_434375
