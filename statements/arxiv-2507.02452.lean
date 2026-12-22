import Mathlib

/-!
# An improved lower bound for the critical parameter of Stavskaya's process

Source: https://arxiv.org/abs/2507.02452 (Olivier Couronné, 2025, Theorem 1.1)
Credit: @tempico

**The claim (Couronné, Theorem 1.1).** The critical parameter `α*` of the
one-dimensional Stavskaya process satisfies `α* > 0.1370721`.

**The process, as the sources state it.** Stavskaya's process is the
one-dimensional probabilistic cellular automaton on `{0, 1}^ℤ` (0 = vacant,
1 = occupied) that is the discrete-time analogue of the contact process
(Stavskaya; Toom et al., *Stochastic Cellular Systems*; Ramos–Sousa–
Rodríguez–Cadavid, arXiv:2001.11545, Section 1; Couronné, arXiv:2507.02452,
Section 1). One time step is `Stav = D ∘ R_α`:

* `R_α`: every 1 turns to 0 with probability `α`, independently over sites
  and steps; equivalently, the 1 at a site survives the step with
  probability `1 - α`, the survival events being independent;
* `D`: the deterministic right-adjacent spread `y_i = max x_i x_{i+1}` —
  a site stays or becomes 1 provided itself or its right-adjacent neighbor
  is 1.

The process is run from the all-1 configuration. It exhibits a phase
transition at a critical parameter `α* ∈ (0, 1)`: for `α > α*` the process
is ergodic and converges to the all-0 configuration; for `α < α*` the
process started from the all-1 configuration does not converge to all-0
(Ramos et al., Section 1; Toom proved `0.09 < α* < 0.323`; the simulations
of Mendonça give `α* ≈ 0.2945`). Ramos et al. proved `α* > 0.11`; the
source paper improves this to `α* > 0.1370721`, which is what `main` pins.

**Translation notes.**

* `stavStepRow` and `stavConfig` run the process on the finite square of
  sites `0…t`: the configuration at time `s` is a `Fin (t+1) → Bool` row
  (sites `0…t`), the initial row is all-1, and each step `s → s+1` reads
  the current row together with the row `coin s` of independent survival
  coins (a coin `true` at site `j` means the 1 there survives the step,
  which has probability `1 - α`). A read beyond site `t` is cut off
  (treated as vacant).
* Cone argument: the state of the origin at time `t` in the process on `ℤ`
  depends only on the initial values at sites `0…t` — all of them 1 — and
  on the survival coins at sites `0…t` for the steps `0…t-1`, because the
  step `s → s+1` reads sites `i` and `i+1` only, so the sites relevant to
  `(0, t)` at time `s` are exactly `0…t-s`. This is the square the
  definitions use. Cells outside the cone are also computed, but an
  induction on `s` shows the cone at time `s+1` (sites `0…t-s-1`) reads
  only time-`s` sites `0…t-s`, all inside the cone, and the initial row is
  exact; hence the cut-off at site `t` never influences the origin, and
  `stavConfig t coin t 0` is the true state of the origin at time `t` of
  the process on `ℤ` started from the all-1 configuration.
* `originProb t α` is the probability that the origin is occupied at time
  `t`: the finite sum, over all coin assignments of the square
  `Fin t → Fin (t+1) → Bool`, of their product weight under the
  independent survival law (`true` with probability `1 - α`, `false` with
  probability `α`) times the indicator of occupancy. The recursion
  `stavConfig t coin t` reads `coin s` for `s < t` only (its step
  equation), so the summation domain is exactly the coins the recursion
  consults; the coins of the square outside the cone influence only cells
  outside the cone, so they average out. This is the law of the process
  started from the all-1 configuration, evaluated at the origin.
* `convergesToZero α` says these occupancy probabilities tend to 0. By
  translation invariance this is equivalent to the weak convergence of
  the law of the process at time `t` to the point mass on the all-0
  configuration (a finite set of sites is all vacant with probability
  `≥ 1 - n·p_t`, and conversely), the standard formulation of "the process
  converges to the all-0 configuration" in the sources.
* `deathSet` collects the death parameters: the `α ∈ [0, 1]` for which
  the process from the all-1 configuration converges to all-0. It
  contains `α = 1` (every 1 dies in one step) and is an up-set (a larger
  death probability can only kill more 1s, by the standard coupling of
  the coins), so its infimum is the phase boundary `α*` between the
  ergodic and the survival regime.
* `main` is the source's Theorem 1.1: `0.1370721 < α*`. Since `deathSet`
  is an up-set, this says exactly that the survival regime extends past
  `0.1370721`: no `α ≤ 0.1370721` belongs to `deathSet`, i.e. the process
  started from the all-1 configuration does not converge to the all-0
  configuration for any death probability `α ≤ 0.1370721`.
-/

namespace OMA.S_arxiv_2507_02452

/-- One step of the Stavskaya process on the finite row of sites `0…t`:
from the row `cur` at time `s` to the row at time `s+1`, given the row
`coin` of survival coins for this step. A site is 1 at time `s+1` iff
itself or its right-adjacent neighbor was 1 at time `s` and the
corresponding source site survived (its coin reads `true`). Reading
beyond site `t` is cut off (vacant); by the cone argument documented in
the module doc, this never influences the origin at time `t`. -/
def stavStepRow (t : ℕ) (coin : Fin (t + 1) → Bool) (cur : Fin (t + 1) → Bool) :
    Fin (t + 1) → Bool :=
  fun i =>
    (cur i && coin i) ||
      (if h : (i : ℕ) < t then
        cur ⟨(i : ℕ) + 1, by omega⟩ && coin ⟨(i : ℕ) + 1, by omega⟩
      else false)

/-- The configuration of the Stavskaya process at time `s`, run from the
all-1 configuration on the square of sites `0…t`, driven by the coin rows
`coin 0, coin 1, …` (one row of independent survival coins per step).
`stavConfig t coin t 0` is the state of the origin at time `t` of the
process on `ℤ` started from the all-1 configuration; see the module doc
for the cone argument. -/
def stavConfig (t : ℕ) (coin : ℕ → Fin (t + 1) → Bool) : ℕ → Fin (t + 1) → Bool
  | 0 => fun _ => true
  | s + 1 => stavStepRow t (coin s) (stavConfig t coin s)

/-- The coin field of the square, from a finite assignment of the steps
`0…t-1`; steps beyond `t-1` are filled with vacant coins (never read by
`stavConfig t · t`, whose step equation only consults `coin s` for
`s < t`). -/
def coinField (t : ℕ) (ξ : Fin t → Fin (t + 1) → Bool) : ℕ → Fin (t + 1) → Bool :=
  fun s j => if h : s < t then ξ ⟨s, h⟩ j else false

/-- The probability weight of a coin assignment of the square under the
independent survival law: each coin reads `true` (survival) with
probability `1 - α` and `false` (death) with probability `α`,
independently over the `t (t+1)` coins of the square. -/
def coinWeight (t : ℕ) (α : ℝ) (ξ : Fin t → Fin (t + 1) → Bool) : ℝ :=
  ∏ s : Fin t, ∏ j : Fin (t + 1), if ξ s j then 1 - α else α

/-- The probability that the origin is occupied at time `t` in the
Stavskaya process started from the all-1 configuration, at death
probability `α`: the law of the independent coins of the square, times
the indicator of the origin being occupied at time `t`. -/
def originProb (t : ℕ) (α : ℝ) : ℝ :=
  ∑ ξ : Fin t → Fin (t + 1) → Bool,
    (if stavConfig t (coinField t ξ) t 0 then coinWeight t α ξ else 0)

/-- The Stavskaya process started from the all-1 configuration converges
to the all-0 configuration at death probability `α`: the occupancy
probability of the origin tends to 0. By translation invariance this is
the weak convergence to the point mass on the all-0 configuration (see
the module doc). -/
def convergesToZero (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → originProb t α < ε

/-- The death parameters of the Stavskaya process: the `α ∈ [0, 1]` for
which the process started from the all-1 configuration converges to the
all-0 configuration. An up-set containing `1` (every 1 dies in one step);
its infimum is the critical parameter `α*`, the phase boundary between
the ergodic and the survival regime. -/
def deathSet : Set ℝ := {α | 0 ≤ α ∧ α ≤ 1 ∧ convergesToZero α}

/-- **The critical parameter of Stavskaya's process exceeds `0.1370721`**
(Couronné, arXiv:2507.02452, Theorem 1.1): with `α*` the infimum of the
death parameters — the phase boundary between ergodicity (large death
probability) and survival (small death probability) — one has
`0.1370721 < α*`. As `deathSet` is an up-set, this is the source's
assertion that the survival regime extends past `0.1370721`: no death
probability `α ≤ 0.1370721` makes the process die out. -/
theorem main : (0.1370721 : ℝ) < sInf deathSet := by
  sorry

end OMA.S_arxiv_2507_02452
