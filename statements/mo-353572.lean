import Mathlib

/-!
# The geometry of lambda calculus (MathOverflow 353572)

A geometric / optimal-control structure on untyped lambda calculus (in de Bruijn
notation): each term is represented as a Dirac point mass in `Term → ℝ`, each
one-step β-reduction `BetaStep a b` defines a contraction velocity
`vel a b = dirac b - dirac a`, and a finite control combines finitely many
contraction velocities with nonnegative weights whose total rate is at most `L`.

A trip of speed at most `L` from `x` to `y` is a finitely supported continuous
trajectory `γ : ℝ → Term → ℝ` on `[0, 1]` from `dirac x` to `dirac y` whose
velocity at every time is produced by a control of total rate at most `L`.

The main theorem states that such a trip exists if and only if `x` β-reduces
to `y` in at most `L` contractions.
-/

namespace OMA.S_mo_353572

/-- Untyped lambda calculus terms in de Bruijn notation. -/
inductive Term : Type where
  | var : ℕ → Term
  | app : Term → Term → Term
  | abs : Term → Term
  deriving DecidableEq

/-- Shift free variables `≥ c` up by `1`. -/
def shift (c : ℕ) : Term → Term
  | .var n => .var (if n < c then n else n + 1)
  | .app t u => .app (shift c t) (shift c u)
  | .abs t => .abs (shift (c + 1) t)

/-- Capture-avoiding substitution `t[k := u]`, shifting down free variables `> k`. -/
def subst (k : ℕ) (u : Term) : Term → Term
  | .var n =>
      if n < k then .var n
      else if n = k then u
      else .var (n - 1)
  | .app t₁ t₂ => .app (subst k u t₁) (subst k u t₂)
  | .abs t => .abs (subst (k + 1) (shift 0 u) t)

/-- One-step β-reduction on untyped lambda terms. -/
inductive BetaStep : Term → Term → Prop where
  | beta (t u : Term) : BetaStep (.app (.abs t) u) (subst 0 u t)
  | appL {t t' : Term} (u : Term) : BetaStep t t' → BetaStep (.app t u) (.app t' u)
  | appR (t : Term) {u u' : Term} : BetaStep u u' → BetaStep (.app t u) (.app t u')
  | abs {t t' : Term} : BetaStep t t' → BetaStep (.abs t) (.abs t')

/-- `ReducesIn n x y` means `x` β-reduces to `y` in at most `n` contractions. -/
inductive ReducesIn : ℕ → Term → Term → Prop where
  | refl (n : ℕ) (x : Term) : ReducesIn n x x
  | step {n : ℕ} {x y z : Term} : BetaStep x y → ReducesIn n y z → ReducesIn (n + 1) x z

/-- Dirac point mass concentrated at term `x`. -/
def dirac (x : Term) : Term → ℝ :=
  fun z => if z = x then 1 else 0

/-- Velocity vector moving a unit mass from `a` to `b`. -/
def vel (a b : Term) : Term → ℝ :=
  fun z => dirac b z - dirac a z

/-- A finite control combining contraction velocities with nonnegative rates. -/
structure Control where
  size : ℕ
  edge : Fin size → Term × Term
  weight : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  isStep : ∀ i, BetaStep (edge i).1 (edge i).2

/-- Total firing rate of a control. -/
def Control.totalRate (c : Control) : ℝ :=
  ∑ i, c.weight i

/-- Velocity field produced by a control. -/
def Control.velocity (c : Control) : Term → ℝ :=
  fun z => ∑ i, c.weight i * vel (c.edge i).1 (c.edge i).2 z

/-- Existence of a finitely supported continuous trip from `dirac x` to `dirac y`
over `[0, 1]` driven at every time by a control of total rate at most `L`. -/
def HasTrip (L : ℕ) (x y : Term) : Prop :=
  ∃ (S : Finset Term) (γ : ℝ → Term → ℝ),
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∉ S, γ t z = 0) ∧
    γ 0 = dirac x ∧
    γ 1 = dirac y ∧
    (∀ z : Term, ContinuousOn (fun t => γ t z) (Set.Icc 0 1)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c : Control,
      c.totalRate ≤ L ∧
      ∀ z : Term, HasDerivWithinAt (fun s => γ s z) (c.velocity z) (Set.Icc 0 1) t)

/-- A trip of speed at most `L` exists between `dirac x` and `dirac y` if and only if
`x` β-reduces to `y` in at most `L` contractions. -/
theorem main : ∀ (L : ℕ) (x y : Term), HasTrip L x y ↔ ReducesIn L x y := by
  sorry

end OMA.S_mo_353572
