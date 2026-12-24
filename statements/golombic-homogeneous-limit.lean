import Mathlib

namespace OMA.S_golombic_homogeneous_limit

open Filter
open scoped Topology

/-- Each pair records a letter and its exponent. Zero powers are omitted. -/
abbrev Word := List (ℤ × ℤ)

/-- The integer units `s` and `b` give the exponent sign and letter sign. -/
def Homogeneous (w : Word) (s b : ℤˣ) : Prop :=
  ∀ p ∈ w, 0 ≤ (b : ℤ) * p.1 ∧ 0 < (s : ℤ) * p.2

structure State where
  entries : List ℕ
  expSign : ℤˣ
  letterSign : ℤˣ

/-- Expand absolute exponents into repetitions of absolute letters. -/
def expand (w : Word) (s b : ℤˣ) : State :=
  ⟨w.flatMap (fun p => List.replicate p.2.natAbs p.1.natAbs), s, b⟩

/-- One Golombic deployment, including the simultaneous sign update. -/
def deploy (x : State) : State :=
  let c : ℕ := if x.expSign = 1 then 1 else 0
  let entries := x.entries.zipIdx.flatMap fun p => List.replicate p.1 (p.2 + c)
  ⟨entries, x.expSign * x.letterSign, x.expSign⟩

/-- Signed length after `n - 1` deployments, with the initial word at index 1. -/
def γ (x : State) (n : ℕ) : ℤ :=
  let y := deploy^[n - 1] x
  (y.expSign : ℤ) * (y.entries.length : ℤ)

/-
Informal argument for the limit.

Write Lₙ = |γₙ|. The sign update gives sₙ₊₂ = sₙ₊₁ sₙ, so the signed
ratio equals rₙ = Lₙ₊₂ / (Lₙ Lₙ₊₁). Suppose the lengths are unbounded.
Then none vanish, since an empty list stays empty.

For n ≥ 2 the entries aᵢ are nondecreasing. Their sum is Lₙ₊₁, and
Lₙ₊₂ = ∑ᵢ (i+c) aᵢ ≥ (Lₙ-1) Lₙ₊₁ / 2 by pairing opposite indices.
Thus Lₙ₊₂ ≥ Lₙ₊₁ / 2 even when Lₙ = 1, since then c must be 1.
Once Lₙ₊₁ ≥ 10, two consecutive lengths are at least 5, so subsequent
lengths at least double. Hence Lₙ → ∞ and eventually rₙ ≥ 1/3.

Let Fₙ linearly interpolate the prefix sums of the entries divided by
Lₙ₊₁ at the points j/Lₙ, including both endpoints. It is convex for n ≥ 2.
Put T(F)(x) = ∫₀¹ max(x - F(u), 0) du. Each boundary after j entries
raises the deployed label by one at position Fₙ(j/Lₙ) in normalized
coordinates, even when several boundaries coincide. Consequently
  rₙ Fₙ₊₁(x) = (c x + ∑_{j=1}^{Lₙ-1} max(x - Fₙ(j/Lₙ), 0)) / Lₙ.
This is a left or right sum for T(Fₙ)(x), with error at most 1/Lₙ.

For t,x ∈ [0,1], start with Fₙ(tx) ≤ t Fₙ(x) by convexity. A bound
Fₙ(tx) ≤ t^p Fₙ(x) + o(1) uniform in t,x for fixed p > 0 gives
  T(Fₙ)(tx) ≥ t^(1+1/p) T(Fₙ)(x) - o(1)
by substituting u = t^(1/p) v on [0,t^(1/p)]. A lower bound gives
the reverse inequality up to o(1), since on the remaining interval
Fₙ(u) ≥ Fₙ(t^(1/p)) ≥ t - o(1). The sum estimate and rₙ ≥ 1/3
therefore transfer each bound to Fₙ₊₁ with reversed direction and
exponent 1+1/p. For each fixed number of iterations the error still
tends uniformly to zero. Taking x = 1 gives alternating bounds on Fₙ(t)
whose exponents are consecutive Fibonacci ratios tending to φ = (1+√5)/2.
Thus Fₙ(t) → t^φ. At x = 1 the sum estimate and dominated convergence
give rₙ → ∫₀¹ (1 - u^φ) du = (√5 - 1)/2.
-/

/-- The ratio is indexed by its middle term `n + 2`, starting at 2. -/
theorem main :
    ∀ (w : Word) (s b : ℤˣ), Homogeneous w s b →
      let x := expand w s b
      (∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → (γ x n).natAbs ≤ B) ∨
        Tendsto (fun n : ℕ =>
          (γ x (n + 3) : ℝ) / ((γ x (n + 2) : ℝ) * (γ x (n + 1) : ℝ)))
          atTop (𝓝 ((Real.sqrt 5 - 1) / 2)) := by sorry

end OMA.S_golombic_homogeneous_limit
