import Mathlib

/-!
# Dyadic Calderón–Zygmund decomposition via a stopping time

Source: https://mathoverflow.net/questions/256770
Credit: @Faisven22

Scope. The question asks for the simple probabilistic stopping-time argument behind the
Calderón–Zygmund decomposition (without invoking the Lebesgue differentiation theorem).
We formalize the finite dyadic filtration on the uniform probability space `Ω_N = Fin N → Bool`
of depth `N`, where level-`k` dyadic cubes are cylinders fixing the first `k` coordinates.

For any real-valued function `f` on `Ω_N` and threshold `λ > 0` with `E[|f|] ≤ λ`, define the
first-hitting stopping time `τ(ω) = inf { k ≤ N : E_k(|f|)(ω) > λ }` (or `N + 1` if never hit),
the stopped martingale `g(ω) = E_{min(τ(ω), N)}(f)(ω)` (good part), and `b(ω) = f(ω) - g(ω)`
(bad part). The theorem states all six Calderón–Zygmund properties directly from the stopping
time:
1. Decomposition `f = g + b`.
2. Uniform good-part bound `|g(ω)| ≤ 2λ`.
3. Bad part vanishes outside the stopped set `B = {ω : τ(ω) ≤ N}`.
4. Weak-`L¹` stopping measure bound `λ · P(B) ≤ E[|f|]`.
5. Zero conditional mean of `b` on every stopped dyadic cylinder `E_{τ(ω)}(b)(ω) = 0`.
6. `L¹` bounds `E[|g|] ≤ E[|f|]` and `E[|b|] ≤ 2 E[|f|]`.

Not formalized: the continuum limit `N → ∞` on `[0, 1]` or `ℝ^d`, and the separate
sub-questions on Roth's theorem / energy increment.
-/

open scoped BigOperators

namespace OMA.S_mo_256770

/-- The level-`k` dyadic cylinder containing `ω : Fin N → Bool` (points agreeing with `ω`
on the first `k` coordinates). -/
def cylinder {N : ℕ} (k : ℕ) (ω : Fin N → Bool) : Finset (Fin N → Bool) :=
  Finset.univ.filter (fun ω' => ∀ i : Fin N, i.val < k → ω' i = ω i)

/-- Expectation of `f` under the uniform probability measure on `Fin N → Bool`. -/
noncomputable def expectation {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ ω : Fin N → Bool, f ω) / (Fintype.card (Fin N → Bool) : ℝ)

/-- Dyadic conditional expectation of `f` at level `k` evaluated at `ω`. -/
noncomputable def condExp {N : ℕ} (f : (Fin N → Bool) → ℝ) (k : ℕ) (ω : Fin N → Bool) : ℝ :=
  (∑ ω' ∈ cylinder k ω, f ω') / ((cylinder k ω).card : ℝ)

/-- First level `k ≤ N` where the dyadic conditional expectation of `|f|` strictly exceeds `lam`,
or `N + 1` if no such level exists. -/
noncomputable def stoppingTime {N : ℕ} (f : (Fin N → Bool) → ℝ) (lam : ℝ)
    (ω : Fin N → Bool) : ℕ := by
  classical
  exact if h : ∃ k ≤ N, lam < condExp (fun x => |f x|) k ω then Nat.find h else N + 1

/-- The good part `g(ω) = E_{min(τ(ω), N)}(f)(ω)` (the martingale stopped at `τ`). -/
noncomputable def goodPart {N : ℕ} (f : (Fin N → Bool) → ℝ) (lam : ℝ) (ω : Fin N → Bool) : ℝ :=
  condExp f (min (stoppingTime f lam ω) N) ω

/-- The bad part `b(ω) = f(ω) - g(ω)`. -/
noncomputable def badPart {N : ℕ} (f : (Fin N → Bool) → ℝ) (lam : ℝ) (ω : Fin N → Bool) : ℝ :=
  f ω - goodPart f lam ω

/-- Stopping-time Calderón–Zygmund decomposition on the finite dyadic filtration `Fin N → Bool`. -/
theorem main :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (lam : ℝ),
      0 < lam →
      expectation (fun ω => |f ω|) ≤ lam →
      let τ := stoppingTime f lam
      let g := goodPart f lam
      let b := badPart f lam
      let B := Finset.univ.filter (fun ω => τ ω ≤ N)
      (∀ ω, f ω = g ω + b ω) ∧
      (∀ ω, |g ω| ≤ 2 * lam) ∧
      (∀ ω, ω ∉ B → b ω = 0) ∧
      lam * ((B.card : ℝ) / (Fintype.card (Fin N → Bool) : ℝ)) ≤ expectation (fun ω => |f ω|) ∧
      (∀ ω ∈ B, condExp b (τ ω) ω = 0) ∧
      expectation (fun ω => |g ω|) ≤ expectation (fun ω => |f ω|) ∧
      expectation (fun ω => |b ω|) ≤ 2 * expectation (fun ω => |f ω|) := by
  sorry

end OMA.S_mo_256770
