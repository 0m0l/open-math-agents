import Mathlib

/-!
Source: https://mathoverflow.net/questions/461307

The second question explicitly asks whether e is a visually constructible
number. We use the stated set of initial points C ∪ L: L is included as
its underlying point set. The initial point set is stage zero, as in the
post. This is the literal set interpretation of C ∪ L.
-/
namespace OMA.S_mo_461307

open Set
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

def dot (p q : Plane) : ℝ := p 0 * q 0 + p 1 * q 1

def det (p q : Plane) : ℝ := p 0 * q 1 - p 1 * q 0

inductive Primitive (S : Set Plane) : Set Plane → (Plane → Plane) → Prop
  | line (p q : Plane) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
      Primitive S {x | det (q - p) (x - p) = 0}
        (fun _ => point (-(q - p) 1) ((q - p) 0))
  | circle (p q : Plane) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
      Primitive S {x | dot (x - p) (x - p) = dot (q - p) (q - p)}
        (fun x => x - p)

def next (S : Set Plane) : Set Plane :=
  {x | ∃ A B : Set Plane, ∃ nA nB : Plane → Plane,
    Primitive S A nA ∧ Primitive S B nB ∧ x ∈ A ∧ x ∈ B ∧ det (nA x) (nB x) ≠ 0}

def stage (S : Set Plane) : ℕ → Set Plane
  | 0 => S
  | n + 1 => next (stage S n)

def closureOf (S : Set Plane) : Set Plane := ⋃ n : ℕ, stage S n

def constructible : Set Plane := closureOf {point (-1) 0, point 1 0}

def line (p q : Plane) : Set Plane := {x | det (q - p) (x - p) = 0}

def VisuallyConstructible (r : ℝ) : Prop :=
  ∃ b > (0 : ℝ), ∃ γ : ℝ → Plane,
    ContinuousOn γ (Icc 0 b) ∧ γ 0 ∈ constructible ∧ γ b ∈ constructible ∧
    eVariationOn γ (Icc 0 b) = ENNReal.ofReal r ∧
    ∀ p q : Plane, p ≠ q →
      γ '' Icc 0 b ∩ line p q ⊆ closureOf (constructible ∪ line p q)

/-- Euler's number belongs to the visually constructible numbers
under the stated point-set reading of C ∪ L. -/
theorem main : VisuallyConstructible (Real.exp 1) := by
  sorry

end
end OMA.S_mo_461307
