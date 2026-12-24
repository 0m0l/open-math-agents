import Mathlib.Init

/-!
The unrestricted assertion is false. Let C be any smooth projective
complex curve of genus two, take distinct a,b, and blow up (a,b) in
C × C. Conjugate factor exchange by the blowup. This involution sends
the point over (b,a) towards the missing exceptional curve.

We use the closed-point description of the blowup: off the center
one point over each point, and a projective line P over the center.
The irreducible curves are E and the strict transforms of curves D
on the product. d₁,d₂ are the degrees of the projections from the
normalization (zero for a constant projection). At least one is positive.
The blowup formula K_X = π* K + E, E² = −1 and deg K_C = 2 give
the intersection table below. The contribution m from E on each
strict transform is the nonnegative multiplicity at the center.
Closure fixes E since E is closed.

For the last step we use only separatedness: two morphisms to the
product agreeing on the open complement of the two points agree on
the whole punctured product. In particular no regular representative
on the requested open can evade the obstruction by changing its value
at the extra point. This counterexample has divisorial F and does
not address the stronger codimension restriction.
-/
namespace OMA.S_mo_429624

abbrev X {C : Type} (a b : C) (P : Type) := Sum {z : C × C // z ≠ (a,b)} P

def exc {C P : Type} (a b : C) : X a b P → Prop
  | .inl _ => False
  | .inr _ => True

def incident {C P D : Type} (a b : C) (lies : D → X a b P → Prop) :
    Option D → X a b P → Prop
  | none => exc a b
  | some d => lies d

def degree {D : Type} (d₁ d₂ m : D → Nat) : Option D → Int
  | none => -1
  | some d => 2 * (d₁ d : Int) + 2 * (d₂ d : Int) + (m d : Int)

theorem main :
    ∀ {C P D : Type} (a b : C), a ≠ b →
    ∀ (d₁ d₂ m : D → Nat), (∀ d, 0 < d₁ d + d₂ d) →
    ∀ (lies : D → X a b P → Prop) (cl : (X a b P → Prop) → X a b P → Prop),
      cl (exc a b) = exc a b →
    ∀ (regular : ((C × C) → (C × C)) → Prop),
    (∀ f, regular f → (∀ z, z ≠ (a,b) → z ≠ (b,a) → f z = z.swap) →
      ∀ z, z ≠ (a,b) → f z = z.swap) →
    let F := cl (fun x => ∃ d, incident a b lies d x ∧ degree d₁ d₂ m d ≤ 0)
    F = exc a b ∧ (∃ x, ¬ F x) ∧
    (∀ z : C × C, z ≠ (a,b) → z ≠ (b,a) →
      z.swap ≠ (a,b) ∧ z.swap ≠ (b,a) ∧ z.swap.swap = z) ∧
    ¬ ∃ f, regular f ∧ (∀ z, z ≠ (a,b) → f z ≠ (a,b)) ∧
      ∀ z, z ≠ (a,b) → z ≠ (b,a) → f z = z.swap := by
  sorry

end OMA.S_mo_429624
