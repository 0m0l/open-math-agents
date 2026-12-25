import Mathlib

/-!
# Mertens' conjectures for games with an irreversible component

Source: https://arxiv.org/abs/2106.09405
Credit: @nlhoahiep

Conjecture (Ziliotto), as the problem states it: for a stochastic game with signals whose state
space is `S = K × Ω` where "(i) the component ωₘ is observed by both players (it is a function of aₘ
and of bₘ), and (ii) the component kₘ is irreversible: almost surely, for every pair of strategies,
if kₘ ≠ kₘ₊₁ then kₘ' ≠ kₘ for all m' ≥ m+1. Then the game has a limit value, and when Player 1 is
more informed than Player 2 the limit value equals the uniform maxmin."

Conventions:
* A game has finite `S = Fin nk × Fin nw`, actions `Fin ni`, `Fin nj`, signals `Fin na`, `Fin nb`, a
  transition `q : S → I → J → (S × A × B → ℝ)` and a prior on `S × A × B`, both laws (`IsLaw`:
  nonnegative, total mass `1`), and a payoff `g : S → I → J → ℝ`.
* A play is a sequence `(sₘ, iₘ, jₘ, aₘ₊₁, bₘ₊₁)`. A behaviour strategy of Player 1 maps the
  observed past — its own actions and signals — to a law on its actions; Player 2 likewise with its
  own signals. `probHist` is the law of a finite play under a strategy pair: the prior, then at each
  stage the two strategies and the transition.
* `payoffN` is the expected average payoff of the first `n` stages and `payoffDisc λ` the expected
  `λ`-discounted payoff `λ ∑ₘ (1−λ)^m g`, both as sums over plays of their probability times the
  payoff. `lowerN`/`upperN` and `lowerDisc`/`upperDisc` are the `sup inf` and `inf sup` of these;
  the game "has a limit value `v`" when all four converge to `v` (as `n → ∞`, `λ → 0`), which is
  the problem's "the discounted values v_λ and the n-stage values vₙ converge to the same limit".
* `UniformMaxmin v` is the uniform guarantee: for every `ε > 0` Player 1 has one strategy and a
  stage from which it secures `v − ε` in every longer finite game, against every strategy of
  Player 2.
* "ωₘ is observed by both players" is given by functions `obsA : A → Fin nw`, `obsB : B → Fin nw`
  that read it off each player's signal; "`k` is irreversible" is that a transition never returns to
  a `K`-component it has left, which is the stated almost-sure condition for every strategy pair,
  here as a condition on the transitions of positive probability. "Player 1 is more informed" is a
  map `φ : A → B` recovering Player 2's signal from Player 1's.

`main` states the conjecture. Its negation disproves it.
-/

namespace OMA.S_ziliotto_irreversible_component_mertens_conjectures

/-- A law on a finite type. -/
def IsLaw {α : Type} [Fintype α] (μ : α → ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- The state space `K × Ω`. -/
abbrev St (nk nw : ℕ) := Fin nk × Fin nw

/-- A stochastic game with signals on `S = K × Ω`. -/
structure Game (nk nw ni nj na nb : ℕ) where
  /-- the transition law -/
  q : St nk nw → Fin ni → Fin nj → St nk nw × Fin na × Fin nb → ℝ
  /-- each transition is a law -/
  hq : ∀ s i j, IsLaw (q s i j)
  /-- the payoff -/
  g : St nk nw → Fin ni → Fin nj → ℝ
  /-- the prior -/
  prior : St nk nw × Fin na × Fin nb → ℝ
  /-- the prior is a law -/
  hprior : IsLaw prior

/-- A play of `m` stages: the states, actions and signals. -/
abbrev Play (nk nw ni nj na nb m : ℕ) := Fin m → St nk nw × Fin ni × Fin nj × Fin na × Fin nb

/-- Player 1's strategy: from its own past actions and signals to a law on its actions. -/
abbrev Strat1 (ni na : ℕ) := (m : ℕ) → (Fin m → Fin ni × Fin na) → Fin ni → ℝ

/-- Player 2's strategy. -/
abbrev Strat2 (nj nb : ℕ) := (m : ℕ) → (Fin m → Fin nj × Fin nb) → Fin nj → ℝ

/-- Player 1's observation of a play. -/
def view1 {nk nw ni nj na nb m : ℕ} (h : Play nk nw ni nj na nb m) : Fin m → Fin ni × Fin na :=
  fun t => ((h t).2.1, (h t).2.2.2.1)

/-- Player 2's observation of a play. -/
def view2 {nk nw ni nj na nb m : ℕ} (h : Play nk nw ni nj na nb m) : Fin m → Fin nj × Fin nb :=
  fun t => ((h t).2.2.1, (h t).2.2.2.2)

/-- The probability of a finite play under a strategy pair. -/
noncomputable def probHist {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb)
    (σ : Strat1 ni na) (τ : Strat2 nj nb) :
    (m : ℕ) → Play nk nw ni nj na nb m → ℝ
  | 0, _ => 1
  | m + 1, h =>
    let past : Play nk nw ni nj na nb m := fun t => h t.castSucc
    let c := h (Fin.last m)
    probHist G σ τ m past *
      σ m (view1 past) c.2.1 *
      τ m (view2 past) c.2.2.1 *
      (if m = 0 then G.prior (c.1, c.2.2.2.1, c.2.2.2.2)
        else G.q (h ⟨m - 1, by omega⟩).1 (h ⟨m - 1, by omega⟩).2.1
          (h ⟨m - 1, by omega⟩).2.2.1 (c.1, c.2.2.2.1, c.2.2.2.2))

/-- The expected average payoff of the first `n` stages. -/
noncomputable def payoffN {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb)
    (σ : Strat1 ni na) (τ : Strat2 nj nb) (n : ℕ) : ℝ :=
  ∑ h : Play nk nw ni nj na nb n, probHist G σ τ n h *
    ((n : ℝ)⁻¹ * ∑ t, G.g (h t).1 (h t).2.1 (h t).2.2.1)

/-- The expected `λ`-discounted payoff, truncated at `n` stages. -/
noncomputable def payoffDiscN {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb)
    (σ : Strat1 ni na) (τ : Strat2 nj nb) (l : ℝ)
    (n : ℕ) : ℝ :=
  ∑ h : Play nk nw ni nj na nb n, probHist G σ τ n h *
    (l * ∑ t : Fin n, (1 - l) ^ (t : ℕ) * G.g (h t).1 (h t).2.1 (h t).2.2.1)

open Classical in
/-- The lower value of the `n`-stage game. -/
noncomputable def lowerN {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb) (n : ℕ) : ℝ :=
  sSup {x | ∃ σ, x = sInf {y | ∃ τ, y = payoffN G σ τ n}}

open Classical in
/-- The upper value of the `n`-stage game. -/
noncomputable def upperN {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb) (n : ℕ) : ℝ :=
  sInf {y | ∃ τ, y = sSup {x | ∃ σ, x = payoffN G σ τ n}}

open Classical in
/-- The lower value of the `λ`-discounted game, as the limit of its truncations. -/
noncomputable def lowerDisc {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb) (l : ℝ) : ℝ :=
  sSup {x | ∃ σ, x = sInf {y | ∃ τ, y = Filter.limsup
    (fun n => payoffDiscN G σ τ l n) Filter.atTop}}

open Classical in
/-- The upper value of the `λ`-discounted game. -/
noncomputable def upperDisc {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb) (l : ℝ) : ℝ :=
  sInf {y | ∃ τ, y = sSup {x | ∃ σ, x = Filter.limsup
    (fun n => payoffDiscN G σ τ l n) Filter.atTop}}

/-- The game has limit value `v`: the `n`-stage and discounted values converge to `v`. -/
def HasLimitValue {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb) (v : ℝ) : Prop :=
  Filter.Tendsto (fun n => lowerN G n) Filter.atTop (nhds v) ∧
  Filter.Tendsto (fun n => upperN G n) Filter.atTop (nhds v) ∧
  Filter.Tendsto (fun l => lowerDisc G l) (nhdsWithin 0 (Set.Ioi 0)) (nhds v) ∧
  Filter.Tendsto (fun l => upperDisc G l) (nhdsWithin 0 (Set.Ioi 0)) (nhds v)

/-- Player 1 guarantees `v` uniformly. -/
def UniformMaxmin {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb) (v : ℝ) : Prop :=
  ∀ ε > 0, ∃ (σ : Strat1 ni na) (N : ℕ), ∀ n ≥ N, ∀ τ,
    v - ε ≤ payoffN G σ τ n

/-- Both players observe the `Ω`-component through their signals. -/
def ObservedOmega {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb) (obsA : Fin na → Fin nw)
    (obsB : Fin nb → Fin nw) : Prop :=
  (∀ s i j s' a b, 0 < G.q s i j (s', a, b) → obsA a = s'.2 ∧ obsB b = s'.2) ∧
    ∀ s a b, 0 < G.prior (s, a, b) → obsA a = s.2 ∧ obsB b = s.2

/-- The `K`-component is irreversible: a transition never returns to a component it has left. -/
def Irreversible {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb) : Prop :=
  ∀ s i j s' a b, 0 < G.q s i j (s', a, b) → s'.1 ≠ s.1 →
    ∀ t i' j' t' a' b', 0 < G.q t i' j' (t', a', b') → t.1 = s'.1 → t'.1 ≠ s.1

/-- Player 1 is more informed than Player 2: its signal determines Player 2's. -/
def MoreInformed {nk nw ni nj na nb : ℕ} (G : Game nk nw ni nj na nb)
    (φ : Fin na → Fin nb) : Prop :=
  (∀ s i j s' a b, 0 < G.q s i j (s', a, b) → φ a = b) ∧
    ∀ s a b, 0 < G.prior (s, a, b) → φ a = b

/-- Ziliotto's conjecture: such games have a limit value, equal to the uniform maxmin when Player 1
is more informed. -/
theorem main : ∀ (nk nw ni nj na nb : ℕ) (G : Game nk nw ni nj na nb)
    (obsA : Fin na → Fin nw) (obsB : Fin nb → Fin nw),
    ObservedOmega G obsA obsB → Irreversible G →
      ∃ v : ℝ, HasLimitValue G v ∧
        ∀ φ, MoreInformed G φ → UniformMaxmin G v := by
  sorry

end OMA.S_ziliotto_irreversible_component_mertens_conjectures
