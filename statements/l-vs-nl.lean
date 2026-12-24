import Mathlib

/-!
# L versus NL

Source: W. J. Savitch, Relationships between nondeterministic and deterministic tape complexities,
JCSS 4 (1970); N. Immerman, Nondeterministic space is closed under complementation, SIAM J.
Comput. 17 (1988); R. Szelepcsényi, The method of forced enumeration for nondeterministic
automata, Acta Inform. 26 (1988).
Reference: TCS500,
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Finite.lean#L22
Problem: https://lefttosolve.com/cs/p/l-vs-nl
Credit: @nlhoahiep

Is every language decidable by a nondeterministic machine with a read-only input and `O(log n)`
work space also decidable by a deterministic machine with `O(log n)` work space, i.e. is
`NL = L`? (`L ⊆ NL` is immediate.)

Conventions:
* Machines have finitely many states, a read-only two-way input head on the input bit string
  (reading `none` past its end; it cannot move left of position `0`) and one binary work tape,
  unbounded to the right, starting blank (`false`) with both heads at `0`. From a state, the
  input symbol and the work symbol, an action either halts with a verdict or gives the next
  state, the bit to write and the two head moves. The space of a configuration is its work-head
  position. Space bounds are `c · (⌈log₂ (n + 2)⌉ + 1)` on inputs of length `n`.
* `InL L`: a deterministic machine (one action at each point) halts on every input with verdict
  `L x`, within the space bound.
* `InNL L`: a nondeterministic machine (a finite list of possible actions at each point) has
  every reachable configuration within the space bound, and `L x` holds exactly when some
  reachable configuration has an action halting with verdict `true`.
* `main` states `NL ⊆ L`. Its negation (some language in NL is not in L) answers the question too.
-/

namespace OMA.S_l_vs_nl

/-- Head moves. -/
inductive Move
  | left | stay | right
  deriving DecidableEq

/-- Move a head position (it cannot go left of `0`). -/
def Move.apply : Move → ℕ → ℕ
  | .left, i => i - 1
  | .stay, i => i
  | .right, i => i + 1

/-- An action: halt with a verdict, or (next state, bit to write, input move, work move). -/
abbrev Action (q : ℕ) := Bool ⊕ (Fin q × Bool × Move × Move)

/-- A configuration: state, input head, work tape and work head. -/
structure Config (q : ℕ) where
  state : Fin q
  inHead : ℕ
  work : ℕ → Bool
  workHead : ℕ

/-- The initial configuration from state `s`. -/
def Config.init {q : ℕ} (s : Fin q) : Config q :=
  ⟨s, 0, fun _ => false, 0⟩

/-- The configuration after a non-halting action. -/
def Config.next {q : ℕ} (c : Config q) (s : Fin q) (b : Bool) (mi mw : Move) : Config q :=
  ⟨s, mi.apply c.inHead, Function.update c.work c.workHead b, mw.apply c.workHead⟩

/-- The input symbol and work symbol a configuration reads. -/
def Config.reads {q : ℕ} (x : List Bool) (c : Config q) : Option Bool × Bool :=
  (x[c.inHead]?, c.work c.workHead)

/-! ### Deterministic logspace -/

/-- A deterministic machine with `q` states. -/
structure DMachine (q : ℕ) where
  start : Fin q
  δ : Fin q → Option Bool → Bool → Action q

/-- Run for at most `t` steps: `some (b, m)` if the machine halts with verdict `b` within `t`
steps, `m` the largest work-head position of the configurations it went through. -/
def DMachine.run {q : ℕ} (M : DMachine q) (x : List Bool) : ℕ → Config q → Option (Bool × ℕ)
  | 0, _ => none
  | t + 1, c =>
    match M.δ c.state (c.reads x).1 (c.reads x).2 with
    | .inl b => some (b, c.workHead)
    | .inr (s, b, mi, mw) =>
        (M.run x t (c.next s b mi mw)).map fun r => (r.1, max c.workHead r.2)

/-- `L` is decidable in deterministic logarithmic space. -/
def InL (L : List Bool → Prop) : Prop :=
  ∃ (q : ℕ) (M : DMachine q) (c : ℕ), ∀ x : List Bool, ∃ (t : ℕ) (b : Bool) (m : ℕ),
    M.run x t (Config.init M.start) = some (b, m) ∧ (b = true ↔ L x) ∧
      m ≤ c * (Nat.clog 2 (x.length + 2) + 1)

/-! ### Nondeterministic logspace -/

/-- A nondeterministic machine with `q` states: a finite list of possible actions. -/
structure NMachine (q : ℕ) where
  start : Fin q
  δ : Fin q → Option Bool → Bool → List (Action q)

/-- One nondeterministic step from `c` to `c'` on input `x`. -/
def NMachine.Step {q : ℕ} (M : NMachine q) (x : List Bool) (c c' : Config q) : Prop :=
  ∃ s b mi mw, (.inr (s, b, mi, mw) : Action q) ∈ M.δ c.state (c.reads x).1 (c.reads x).2 ∧
    c' = c.next s b mi mw

/-- The configurations reachable on input `x`. -/
def NMachine.Reachable {q : ℕ} (M : NMachine q) (x : List Bool) (c : Config q) : Prop :=
  Relation.ReflTransGen (M.Step x) (Config.init M.start) c

/-- Some computation on input `x` accepts. -/
def NMachine.Accepts {q : ℕ} (M : NMachine q) (x : List Bool) : Prop :=
  ∃ c, M.Reachable x c ∧ (.inl true : Action q) ∈ M.δ c.state (c.reads x).1 (c.reads x).2

/-- `L` is decidable in nondeterministic logarithmic space. -/
def InNL (L : List Bool → Prop) : Prop :=
  ∃ (q : ℕ) (M : NMachine q) (c : ℕ), ∀ x : List Bool,
    (∀ cfg, M.Reachable x cfg → cfg.workHead ≤ c * (Nat.clog 2 (x.length + 2) + 1)) ∧
      (L x ↔ M.Accepts x)

/-- `NL ⊆ L`, i.e. `L = NL`. (A proof of the negation answers the question too.) -/
theorem main : ∀ L : List Bool → Prop, InNL L → InL L := by
  sorry

end OMA.S_l_vs_nl
