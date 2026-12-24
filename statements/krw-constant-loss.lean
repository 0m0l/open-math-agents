import Mathlib

/-!
# KRW conjecture for formula size (constant loss)

Source: M. Karchmer, R. Raz and A. Wigderson, Super-logarithmic depth lower bounds via the direct
sum in communication complexity, Comput. Complexity 5 (1995); D. Gavinsky, O. Meir, O. Weinstein
and A. Wigderson, Toward better formula lower bounds: an information complexity approach to the
KRW composition conjecture, STOC 2014.
Problem: https://lefttosolve.com/cs/p/krw-constant-loss
Credit: @nlhoahiep

Is there an absolute constant `α > 0` such that for all nonconstant Boolean functions `f` on `n`
bits and `g` on `m` bits, the De Morgan formula size (number of leaves) of the composition `g ∘ f`
(`g` applied to `m` disjoint copies of `f`) is at least `α · L(g) · L(f)`?

Conventions:
* A De Morgan formula over a set of variables has the constants and the literals `xᵥ`, `¬xᵥ` at
  its leaves and fan-in-2 AND and OR gates inside; its size is the number of leaves. `L(h)` is the
  least size of a formula computing `h`.
* `g ∘ f` has the variables `(i, j)` for `i < m`, `j < n`; it maps `x` to
  `g (fun i => f (fun j => x (i, j)))`.
* Since `L(g) ≤ size G` for every formula `G` computing `g`, the bound `L(g ∘ f) ≥ α L(g) L(f)` is
  stated as: every formula computing `g ∘ f` has size at least `α · size G · size F` for some
  formulas `G`, `F` computing `g`, `f`.
* `main` states that such an `α` exists. Its negation answers the question too.
-/

namespace OMA.S_krw_constant_loss

/-- De Morgan formulas over variables `V`: constants and literals at the leaves, fan-in-2 AND and
OR gates inside (negations only at the leaves). -/
inductive Formula (V : Type)
  | const (b : Bool)
  | lit (v : V) (positive : Bool)
  | and (F G : Formula V)
  | or (F G : Formula V)

/-- The value of a formula at `x`. -/
def Formula.eval {V : Type} (x : V → Bool) : Formula V → Bool
  | .const b => b
  | .lit v pos => if pos then x v else !x v
  | .and F G => F.eval x && G.eval x
  | .or F G => F.eval x || G.eval x

/-- The size: the number of leaves. -/
def Formula.leaves {V : Type} : Formula V → ℕ
  | .const _ => 1
  | .lit _ _ => 1
  | .and F G => F.leaves + G.leaves
  | .or F G => F.leaves + G.leaves

/-- `h` is not constant. -/
def Nonconstant {V : Type} (h : (V → Bool) → Bool) : Prop :=
  ∃ x y, h x ≠ h y

/-- The block composition `g ∘ f`: `g` applied to `m` disjoint copies of `f`. -/
def compose {m n : ℕ} (g : (Fin m → Bool) → Bool) (f : (Fin n → Bool) → Bool) :
    (Fin m × Fin n → Bool) → Bool :=
  fun x => g fun i => f fun j => x (i, j)

/-- Formula size is almost multiplicative under block composition: some absolute `α > 0` has
`L(g ∘ f) ≥ α · L(g) · L(f)` for all nonconstant `f`, `g`. (A proof of the negation answers the
question too.) -/
theorem main : ∃ α : ℝ, 0 < α ∧ ∀ (m n : ℕ) (g : (Fin m → Bool) → Bool) (f : (Fin n → Bool) → Bool),
    Nonconstant g → Nonconstant f → ∀ H : Formula (Fin m × Fin n), (∀ x, H.eval x = compose g f x) →
      ∃ (G : Formula (Fin m)) (F : Formula (Fin n)), (∀ x, G.eval x = g x) ∧ (∀ x, F.eval x = f x) ∧
        α * G.leaves * F.leaves ≤ H.leaves := by
  sorry

end OMA.S_krw_constant_loss
