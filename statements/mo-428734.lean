import Mathlib.Data.Real.Basic

/-!
# Continuous-Time Germ Automata: Foundations, Time-Reparametrization Invariance,
# Equivalence with DFAs on Step Signals, and Necessity of Dedekind Completeness (mo-428734)

This file formalizes from first principles the theory of nondeterministic continuous-time
"germ" automata proposed in MathOverflow question 428734:

1. **Left and right germs**: Over any linear order `T` (instantiated at `ℝ` and `ℚ`), two
   functions `f, g : T → S` have the same right germ at `x` if they agree on some `[x, a)`
   with `x < a`, and the same strict left/right germ if they agree on `(a, x)` / `(x, a)`.
   These form equivalence relations and yield unique constant left/right germs when defined.
2. **Germ automata**: An automaton over alphabet `Σ` and state set `Q` is specified by a
   local transition relation `delta qL aL a aR q qR` constraining the left germ of the run,
   the left germ / value / right germ of the input, and the value / right germ of the run
   at every point `x : T`.
3. **Order-automorphism invariance & Boolean closure**: Germ runs are invariant under every
   strictly increasing bijection `φ : ℝ → ℝ` (time shifts and stretches), and closed under
   product (intersection) and disjoint-union (union) constructions.
4. **Dedekind completeness & exact DFA equivalence over `ℝ`**: Over `ℝ`, any function that
   is locally germ-constant on `[a, b]` is constant on `[a, b]`. Consequently, every classical
   DFA `(Q, Σ, step, q₀)` embeds faithfully as a germ automaton `dfaGermDelta step` whose
   valid runs on any stutter-free real-time step signal `piecewiseStep base w ts` exist,
   are **unique** given the initial state before the first breakpoint, and reach the exact
   discrete DFA state `dfaRun step q₀ w` after the last breakpoint.
5. **Failure of determinism over `ℚ`**: In sharp contrast, over `ℚ` (which lacks Dedekind
   completeness), even the stationary germ automaton admits two distinct valid germ runs
   agreeing on `(-∞, 0]` (splitting at `√2 ∉ ℚ`).
-/

namespace OMA.S_mo_428734

/-! ## Section 1: Germs and Germ Automata over a Linear Order -/

/-- Two functions `f, g : T → S` have the same right germ at `x` if they agree on some
half-open interval `[x, a)` with `x < a`. -/
def SameRightGerm {T S : Type} [LinearOrder T] (f g : T → S) (x : T) : Prop :=
  ∃ a : T, x < a ∧ ∀ t : T, x ≤ t → t < a → f t = g t

/-- Two functions `f, g : T → S` have the same strict left germ at `x` if they agree on
some open interval `(a, x)` with `a < x`. -/
def SameStrictLeftGerm {T S : Type} [LinearOrder T] (f g : T → S) (x : T) : Prop :=
  ∃ a : T, a < x ∧ ∀ t : T, a < t → t < x → f t = g t

/-- Two functions `f, g : T → S` have the same strict right germ at `x` if they agree on
some open interval `(x, a)` with `x < a`. -/
def SameStrictRightGerm {T S : Type} [LinearOrder T] (f g : T → S) (x : T) : Prop :=
  ∃ a : T, x < a ∧ ∀ t : T, x < t → t < a → f t = g t

/-- `f` has constant strict left germ `s` at `x` (the "previous value" before `x`). -/
def HasLeftGerm {T S : Type} [LinearOrder T] (f : T → S) (x : T) (s : S) : Prop :=
  SameStrictLeftGerm f (fun _ => s) x

/-- `f` has constant strict right germ `s` at `x` (the "next value" after `x`). -/
def HasRightGerm {T S : Type} [LinearOrder T] (f : T → S) (x : T) (s : S) : Prop :=
  SameStrictRightGerm f (fun _ => s) x

/-- A valid run `r : T → Q` of a nondeterministic germ automaton with transition relation
`delta qL aL a aR q qR` on continuous-time input `i : T → Σ`. -/
def IsGermRun {T A Q : Type} [LinearOrder T]
    (delta : Q → A → A → A → Q → Q → Prop) (i : T → A) (r : T → Q) : Prop :=
  ∀ x : T, ∃ qL qR : Q, ∃ aL aR : A,
    HasLeftGerm r x qL ∧ HasRightGerm r x qR ∧
    HasLeftGerm i x aL ∧ HasRightGerm i x aR ∧
    delta qL aL (i x) aR (r x) qR

/-- Product germ automaton transition relation (intersection). -/
def prodGermDelta {A Q₁ Q₂ : Type}
    (d₁ : Q₁ → A → A → A → Q₁ → Q₁ → Prop)
    (d₂ : Q₂ → A → A → A → Q₂ → Q₂ → Prop) :
    (Q₁ × Q₂) → A → A → A → (Q₁ × Q₂) → (Q₁ × Q₂) → Prop :=
  fun qL aL a aR q qR => d₁ qL.1 aL a aR q.1 qR.1 ∧ d₂ qL.2 aL a aR q.2 qR.2

/-- Disjoint-union germ automaton transition relation (union). -/
def sumGermDelta {A Q₁ Q₂ : Type}
    (d₁ : Q₁ → A → A → A → Q₁ → Q₁ → Prop)
    (d₂ : Q₂ → A → A → A → Q₂ → Q₂ → Prop) :
    (Q₁ ⊕ Q₂) → A → A → A → (Q₁ ⊕ Q₂) → (Q₁ ⊕ Q₂) → Prop :=
  fun qL aL a aR q qR =>
    match qL, q, qR with
    | Sum.inl pL, Sum.inl p, Sum.inl pR => d₁ pL aL a aR p pR
    | Sum.inr pL, Sum.inr p, Sum.inr pR => d₂ pL aL a aR p pR
    | _, _, _ => False

/-! ## Section 2: Classical DFAs, Real-Time Step Signals, and Stationary Germ Automata -/

/-- Discrete DFA transition fold. -/
def dfaRun {A Q : Type} (step : Q → A → Q) : Q → List A → Q
  | q, [] => q
  | q, a :: ws => dfaRun step (step q a) ws

/-- Sequence of intermediate DFA states after each input letter. -/
def dfaTrace {A Q : Type} (step : Q → A → Q) : Q → List A → List Q
  | _, [] => []
  | q, a :: ws => step q a :: dfaTrace step (step q a) ws

/-- Germ automaton embedding of a classical DFA: stay constant on constant-input intervals,
and perform a right-continuous DFA transition at every input jump. -/
def dfaGermDelta {A Q : Type} (step : Q → A → Q) :
    Q → A → A → A → Q → Q → Prop :=
  fun qL aL a aR q qR =>
    (aL = a ∧ a = aR ∧ qL = q ∧ q = qR) ∨
    (a = aR ∧ aL ≠ aR ∧ q = step qL aR ∧ qR = q)

/-- Stationary germ automaton: requires the run to be locally germ-constant everywhere. -/
def stationaryDelta {A Q : Type} : Q → A → A → A → Q → Q → Prop :=
  fun qL _ _ _ q qR => qL = q ∧ q = qR

/-- Strictly increasing list of breakpoints. -/
def StrictlyInc : List ℝ → Prop
  | [] => True
  | [_] => True
  | t₀ :: t₁ :: ts => t₀ < t₁ ∧ StrictlyInc (t₁ :: ts)

/-- Stutter-free word relative to an initial background symbol `prev`:
every letter differs from its immediate predecessor. -/
def StutterFree {A : Type} : A → List A → Prop
  | _, [] => True
  | prev, a :: ws => prev ≠ a ∧ StutterFree a ws

/-- Piecewise-constant right-continuous step signal over `ℝ`: takes value `init` on
`(-∞, t₀)`, value `w[k]` on `[t_k, t_{k+1})`, and the last value on `[t_{m-1}, +∞)`. -/
noncomputable def piecewiseStep {α : Type} (init : α) : List α → List ℝ → ℝ → α
  | [], _, _ => init
  | _, [], _ => init
  | a :: ws, t₀ :: ts, t =>
    open Classical in
    if t < t₀ then init else piecewiseStep a ws ts t

/-- Canonical real-time DFA run on the breakpoints `ts`. -/
noncomputable def dfaStepRun {A Q : Type} (step : Q → A → Q) (q₀ : Q)
    (w : List A) (ts : List ℝ) : ℝ → Q :=
  piecewiseStep q₀ (dfaTrace step q₀ w) ts

/-! ## Main Theorem -/

theorem main :
    -- (1) Germs are equivalence relations and constant left/right germs are unique on ℝ
    (∀ (S : Type) (x : ℝ),
      (∀ f : ℝ → S, SameRightGerm f f x) ∧
      (∀ f g : ℝ → S, SameRightGerm f g x → SameRightGerm g f x) ∧
      (∀ f g h : ℝ → S, SameRightGerm f g x → SameRightGerm g h x → SameRightGerm f h x) ∧
      (∀ f : ℝ → S, SameStrictLeftGerm f f x) ∧
      (∀ f g : ℝ → S, SameStrictLeftGerm f g x → SameStrictLeftGerm g f x) ∧
      (∀ f g h : ℝ → S, SameStrictLeftGerm f g x → SameStrictLeftGerm g h x →
        SameStrictLeftGerm f h x) ∧
      (∀ (f : ℝ → S) (s₁ s₂ : S), HasLeftGerm f x s₁ → HasLeftGerm f x s₂ → s₁ = s₂) ∧
      (∀ (f : ℝ → S) (s₁ s₂ : S), HasRightGerm f x s₁ → HasRightGerm f x s₂ → s₁ = s₂)) ∧
    -- (2) Order-automorphism (time-reparametrization) invariance of germ runs on ℝ
    (∀ (A Q : Type) (delta : Q → A → A → A → Q → Q → Prop)
      (i : ℝ → A) (r : ℝ → Q) (φ : ℝ → ℝ),
      (∀ x y : ℝ, x < y → φ x < φ y) → Function.Bijective φ →
      (IsGermRun delta i r ↔ IsGermRun delta (i ∘ φ) (r ∘ φ))) ∧
    -- (3) Boolean closure under product (intersection) and disjoint union (union)
    (∀ (A Q₁ Q₂ : Type)
      (d₁ : Q₁ → A → A → A → Q₁ → Q₁ → Prop)
      (d₂ : Q₂ → A → A → A → Q₂ → Q₂ → Prop)
      (i : ℝ → A) (r₁ : ℝ → Q₁) (r₂ : ℝ → Q₂),
      (IsGermRun (prodGermDelta d₁ d₂) i (fun t => (r₁ t, r₂ t)) ↔
        IsGermRun d₁ i r₁ ∧ IsGermRun d₂ i r₂) ∧
      (IsGermRun d₁ i r₁ → IsGermRun (sumGermDelta d₁ d₂) i (Sum.inl ∘ r₁)) ∧
      (IsGermRun d₂ i r₂ → IsGermRun (sumGermDelta d₁ d₂) i (Sum.inr ∘ r₂))) ∧
    -- (4) Dedekind completeness implies interval constancy of germ-constant runs on ℝ
    (∀ (Q : Type) (r : ℝ → Q) (a b : ℝ),
      a ≤ b →
      (∀ x : ℝ, a ≤ x → x ≤ b → HasLeftGerm r x (r x) ∧ HasRightGerm r x (r x)) →
      ∀ x : ℝ, a ≤ x → x ≤ b → r x = r a) ∧
    -- (5) Exact equivalence (existence & uniqueness) of DFA germ runs on real-time step signals
    (∀ (A Q : Type) (step : Q → A → Q) (q₀ : Q) (base : A) (w : List A) (ts : List ℝ),
      ts.length = w.length →
      StrictlyInc ts →
      StutterFree base w →
      let i := piecewiseStep base w ts
      let r := dfaStepRun step q₀ w ts
      IsGermRun (dfaGermDelta step) i r ∧
      (∀ t : ℝ, (∀ t₀ ∈ ts, t < t₀) → r t = q₀) ∧
      (∀ t : ℝ, (∀ t₀ ∈ ts, t₀ ≤ t) → r t = dfaRun step q₀ w) ∧
      (∀ r' : ℝ → Q, IsGermRun (dfaGermDelta step) i r' →
        (∃ M : ℝ, ∀ t : ℝ, t < M → r' t = q₀) →
        ∀ t : ℝ, r' t = r t)) ∧
    -- (6) Failure of germ determinism over ℚ (splitting at √2 ∉ ℚ)
    (∃ r₁ r₂ : ℚ → Bool,
      IsGermRun (stationaryDelta (A := Unit) (Q := Bool)) (fun _ => ()) r₁ ∧
      IsGermRun (stationaryDelta (A := Unit) (Q := Bool)) (fun _ => ()) r₂ ∧
      (∀ q : ℚ, q ≤ 0 → r₁ q = false ∧ r₂ q = false) ∧
      r₁ 2 ≠ r₂ 2) := by
  sorry

end OMA.S_mo_428734
