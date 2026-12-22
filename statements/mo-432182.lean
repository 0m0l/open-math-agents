import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# An object-level chain rule for conditional perplexity
Source: https://mathoverflow.net/questions/432182
GeoffChurch. Credit: @PianothShaveck

One categorification in FinMeas, with the finite group specialization.
Keep a family of weighted finite sets over the output, not just a number.
Compose families by dependent sum, multiplying weights along a path.
The comparison with the family of the composite must preserve the actual
input and intermediate value, so is canonical. Empty or null fibers carry
zero weights and contribute nothing. A finite measure-preserving map is
specified by its input distribution and function, with output the pushforward.

The numerical valuation is the weighted geometric mean of the perplexities
of the fibers. We use exp of Shannon entropy to avoid a choice of base.
For uniform finite groups the value is the size of the kernel. A symmetry
of a four-element group obstructs replacing dependent composition by a
natural Cartesian splitting into the two kernels, even as plain sets.
See Baez, Fritz and Leinster as cited in the question, and Tom Leinster's
comment on diversity of order one. No uniqueness or historical claim.
-/

noncomputable section
namespace OMA.S_mo_432182
open scoped Classical
open Real

variable {X Y Z : Type}
abbrev Fib (f : X → Y) (y : Y) := {x // f x = y}

def mass [Fintype X] (p : X → ℝ) (f : X → Y) (y : Y) :=
  ∑ x : Fib f y, p x.val

def post [Fintype X] (p : X → ℝ) (f : X → Y) (y : Y) (x : Fib f y) :=
  p x.val / mass p f y

def entropy [Fintype X] (p : X → ℝ) := -∑ x, p x * log (p x)

def pp [Fintype X] (p : X → ℝ) := exp (entropy p)

def loss [Fintype X] [Fintype Y] (p : X → ℝ) (f : X → Y) :=
  exp (∑ y, mass p f y * entropy (post p f y))

abbrev Bit := ZMod 2
abbrev Four := Bit × Bit

theorem main :
    (∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (p : X → ℝ),
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → ∀ (f : X → Y) (g : Y → Z),
      (∀ z, ∃ e : Fib (g ∘ f) z ≃ (Σ y : Fib g z, Fib f y.val),
        ∀ x, (e x).1.val = f x.val ∧ (e x).2.val = x.val ∧
        post p (g ∘ f) z x =
          post (mass p f) g z (e x).1 * post p f (e x).1.val (e x).2) ∧
      pp p = loss p f * pp (mass p f) ∧
      loss p (g ∘ f) = loss p f * loss (mass p f) g) ∧
    (∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] (f : G →* H),
      loss (fun _ : G => (Fintype.card G : ℝ)⁻¹) f = (Nat.card f.ker : ℝ)) ∧
    (∃ σ : Four ≃+ Four, (∀ x, (σ x).1 = x.1) ∧ (∀ b, σ (0,b) = (0,b)) ∧
      ¬ ∃ e : Four ≃ Bit × Bit, ∀ x, e (σ x) = e x) := by
  sorry

end OMA.S_mo_432182
