import Mathlib.Init

/-!
# Reverse Mathematics of Infinite Time Turing Machines (MO 507499)

MathOverflow 507499 investigates the reverse-mathematical strength of **ITTM Coding**
(the existence of a real coding the transfinite computation of an Infinite Time Turing
Machine `M` on input `y` until it halts or enters a repeating loop) and its bounded-time
analogue (existence of a computation code of length `α` for a given well-order `α`).

We formalize from first principles (sole import `Mathlib.Init`, zero `Classical.choice`)
the Hamkins–Lewis semantics of Infinite Time Turing Machines and five core structural
theorems underlying the reverse mathematics of ITTM Coding:

1. **Determinism & Initial-Segment Coherence**:
   - Along any well-ordered stage index `O : StageOrder`, valid ITTM computations of `M`
     on input `y` are unique (`cfg₁ = cfg₂`).
   - Along any initial-segment embedding `e : InitSeg O₁ O₂`, valid computations agree
     pointwise (`cfg₂ (e.toFun x) = cfg₁ x`), and halting persists for all later stages.
2. **Hamkins–Lewis Repeating Snapshot Stability vs. Naive-Repeat Counterexample**:
   - At the supremum `lim` of a periodic sequence of blocks whose first block forms a
     **strong repeat** (`IsStrongRepeat`, where every cell that is `false` at `seq 0`
     remains `false` throughout `[seq 0, seq 1)`), the limit configuration equals the
     starting snapshot (`cfg lim = cfg (seq 0)`) and no halt occurs anywhere up to `lim`.
   - Conversely, naive configuration equality at two limit stages does NOT imply looping:
     the concrete 4-state machine `flashMachine` on `ω² + 2` (`omega2Plus2Order`) has
     identical configurations at limit stages `ω` and `ω · 2`, yet flashes cell `0` to
     `true` at every `ω · a + 1`, causing cell `0` to flip to `true` at `ω²` and the
     machine to **halt** at `ω² + 1`.
3. **Bounded-Time ITTM Coding Collapse (`Σ¹₁ ↔ Π¹₁`, i.e., `Δ¹₁`)**:
   Whenever a fixed well-order `O` admits a valid computation of `M` on `y`, any property
   `P` of the stage-`t` configuration satisfies existential-universal equivalence
   `(∃ cfg, IsValidComp M y O cfg ∧ P (cfg t)) ↔ (∀ cfg, IsValidComp M y O cfg → P (cfg t))`.
4. **Full ITTM Coding Collapse (`Σ¹₂ ↔ Π¹₂`, i.e., `Δ¹₂`)**:
   Whenever `O` admits a terminating computation code (either halting or strongly repeating
   up to the top limit `lim` without halting), halting on `O` is equivalent to the absence
   of any strong-repeat non-halting computation code on `O`.
5. **Constructive `Σ⁰₁` Decidability / Turing Jump `0'` in `ω` Steps**:
   The concrete 3-state ITTM `searchMachine` on `ω + 1` (`omegaPlus1Order`) admits a valid
   computation on every input `y : Nat → Bool`, halts at stage `ω`, and outputs
   `(cfg top).tape 0 = true ↔ ∃ n : Nat, y n = true`.
-/

namespace OMA.S_mo_507499

/-! ## Section 1: Infinite Time Turing Machines -/

/-- Head movement of an Infinite Time Turing Machine. -/
inductive Move : Type where
  | left
  | stay
  | right
  deriving DecidableEq

/-- An Infinite Time Turing Machine with `nState > 0` states, initial state `q0`,
limit state `qLim`, halting state `qHalt`, and transition function `step`. -/
structure ITTM : Type where
  nState : Nat
  hPos : 0 < nState
  q0 : Fin nState
  qLim : Fin nState
  qHalt : Fin nState
  step : Fin nState → Bool → Fin nState × Bool × Move

/-- A machine configuration: current state, head position, and infinite binary tape. -/
structure Cfg (M : ITTM) : Type where
  state : Fin M.nState
  head : Nat
  tape : Nat → Bool

/-- Update a single cell of a binary tape. -/
def writeTape (tape : Nat → Bool) (pos : Nat) (val : Bool) : Nat → Bool :=
  fun i => if i = pos then val else tape i

/-- Move the head position on `Nat` (saturating at `0` on `left`). -/
def moveHead (pos : Nat) : Move → Nat
  | .left => pos - 1
  | .stay => pos
  | .right => pos + 1

/-- Single successor-step transition of an ITTM (halted configurations remain fixed). -/
def stepCfg (M : ITTM) (c : Cfg M) : Cfg M :=
  if c.state = M.qHalt then
    c
  else
    let res := M.step c.state (c.tape c.head)
    { state := res.1
      head := moveHead c.head res.2.2
      tape := writeTape c.tape c.head res.2.1 }

/-- Initial configuration of `M` on input tape `y`. -/
def initCfg (M : ITTM) (y : Nat → Bool) : Cfg M :=
  { state := M.q0, head := 0, tape := y }

/-! ## Section 2: Well-Ordered Stage Indices & Valid Computations -/

/-- A well-ordered set of transfinite computation stages with a least element `zero`. -/
structure StageOrder : Type 1 where
  α : Type
  lt : α → α → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  trichotomy : ∀ x y, lt x y ∨ x = y ∨ lt y x
  wf : WellFounded lt
  zero : α
  zero_le : ∀ x, x = zero ∨ lt zero x

/-- Non-strict order on a `StageOrder`. -/
def StageOrder.le (O : StageOrder) (x y : O.α) : Prop :=
  x = y ∨ O.lt x y

/-- `t` is the immediate successor of `s` in `O`. -/
def IsSucc (O : StageOrder) (s t : O.α) : Prop :=
  O.lt s t ∧ ∀ u, O.lt s u → ¬ O.lt u t

/-- `t` is a limit stage in `O` (non-zero and not an immediate successor). -/
def IsLimit (O : StageOrder) (t : O.α) : Prop :=
  t ≠ O.zero ∧ ∀ s, ¬ IsSucc O s t

/-- Hamkins–Lewis `limsup` tape rule at a limit stage `t`: cell `i` is `true` iff
it is `true` cofinally often below `t`. -/
def IsLimSupTape (O : StageOrder) {M : ITTM} (cfg : O.α → Cfg M) (t : O.α)
    (tape : Nat → Bool) : Prop :=
  ∀ i : Nat, tape i = true ↔
    ∀ s, O.lt s t → ∃ u, O.le s u ∧ O.lt u t ∧ (cfg u).tape i = true

/-- A valid transfinite computation of `M` on input `y` along `O`. -/
def IsValidComp (M : ITTM) (y : Nat → Bool) (O : StageOrder) (cfg : O.α → Cfg M) : Prop :=
  cfg O.zero = initCfg M y ∧
  (∀ s t, IsSucc O s t → cfg t = stepCfg M (cfg s)) ∧
  (∀ t, IsLimit O t →
    (cfg t).state = M.qLim ∧
    (cfg t).head = 0 ∧
    IsLimSupTape O cfg t (cfg t).tape)

/-- An initial-segment embedding between two `StageOrder`s. -/
structure InitSeg (O₁ O₂ : StageOrder) : Type where
  toFun : O₁.α → O₂.α
  strictMono : ∀ {x y}, O₁.lt x y → O₂.lt (toFun x) (toFun y)
  downClosed : ∀ {x : O₁.α} {z : O₂.α}, O₂.lt z (toFun x) → ∃ y : O₁.α, toFun y = z

/-! ## Section 3: Strong Repeating Snapshots & Periodic Block Sequences -/

/-- A strong repeat `(lam₁, lam₂)` in a computation: identical limit configurations
and no cell that is `false` at `lam₁` ever flashes `true` in `[lam₁, lam₂)`. -/
def IsStrongRepeat (M : ITTM) (O : StageOrder) (cfg : O.α → Cfg M)
    (lam₁ lam₂ : O.α) : Prop :=
  IsLimit O lam₁ ∧
  IsLimit O lam₂ ∧
  O.lt lam₁ lam₂ ∧
  cfg lam₁ = cfg lam₂ ∧
  ∀ i : Nat, (cfg lam₁).tape i = false →
    ∀ u, O.le lam₁ u → O.lt u lam₂ → (cfg u).tape i = false

/-- A strictly increasing `ω`-sequence of stages cofinal in a limit stage `lim`. -/
def IsPeriodicBlockSeq (O : StageOrder) (seq : Nat → O.α) (lim : O.α) : Prop :=
  (∀ k, O.lt (seq k) (seq (k + 1))) ∧
  (∀ k, O.lt (seq k) lim) ∧
  (∀ s, O.lt s lim → ∃ k, O.lt s (seq k))

/-- Every block `[seq k, seq (k + 1))` repeats the snapshot at `seq 0` and only
visits tape/state pairs already occurring in `[seq 0, seq 1)`. -/
def RepeatsFirstBlock (M : ITTM) (O : StageOrder) (cfg : O.α → Cfg M)
    (seq : Nat → O.α) : Prop :=
  ∀ k, cfg (seq k) = cfg (seq 0) ∧
    ∀ u, O.le (seq k) u → O.lt u (seq (k + 1)) →
      ∃ v, O.le (seq 0) v ∧ O.lt v (seq 1) ∧
        (cfg u).tape = (cfg v).tape ∧ (cfg u).state = (cfg v).state

/-! ## Section 4: Concrete Well-Orders `ω + 1` and `ω² + 2` -/

/-- Carrier for the ordinal `ω + 1`. -/
inductive OmegaPlus1 : Type where
  | fin (n : Nat)
  | top
  deriving DecidableEq

/-- Strict order on `ω + 1`. -/
def omegaPlus1Lt : OmegaPlus1 → OmegaPlus1 → Prop
  | .fin m, .fin n => m < n
  | .fin _, .top => True
  | .top, _ => False

/-- `StageOrder` instance for `ω + 1`. -/
def omegaPlus1Order : StageOrder where
  α := OmegaPlus1
  lt := omegaPlus1Lt
  irrefl := fun x hx => by
    cases x with
    | fin n => exact Nat.lt_irrefl n hx
    | top => exact hx
  trans := fun {x y z} hxy hyz => by
    cases x with
    | fin m =>
      cases y with
      | fin n =>
        cases z with
        | fin k => exact Nat.lt_trans hxy hyz
        | top => trivial
      | top =>
        cases z with
        | fin _ => exact False.elim hyz
        | top => exact False.elim hyz
    | top => exact False.elim hxy
  trichotomy := fun x y => by
    cases x with
    | fin m =>
      cases y with
      | fin n =>
        rcases Nat.lt_trichotomy m n with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (congrArg OmegaPlus1.fin h))
        · exact Or.inr (Or.inr h)
      | top => exact Or.inl trivial
    | top =>
      cases y with
      | fin _ => exact Or.inr (Or.inr trivial)
      | top => exact Or.inr (Or.inl rfl)
  wf := by
    have accFin : ∀ n : Nat, Acc omegaPlus1Lt (.fin n) := fun n => by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        exact Acc.intro (OmegaPlus1.fin n) (fun y hy => by
          cases y with
          | fin m => exact ih m hy
          | top => exact False.elim hy)
    exact WellFounded.intro fun x => by
      cases x with
      | fin n => exact accFin n
      | top =>
        exact Acc.intro OmegaPlus1.top (fun y hy => by
          cases y with
          | fin n => exact accFin n
          | top => exact False.elim hy)
  zero := .fin 0
  zero_le := fun x => by
    cases x with
    | fin n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (Nat.zero_lt_succ k)
    | top => exact Or.inr trivial

/-- Carrier for the ordinal `ω² + 2`. -/
inductive Omega2Plus2 : Type where
  | pair (a b : Nat)
  | top0
  | top1
  deriving DecidableEq

/-- Strict order on `ω² + 2`. -/
def omega2Plus2Lt : Omega2Plus2 → Omega2Plus2 → Prop
  | .pair a₁ b₁, .pair a₂ b₂ => a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂)
  | .pair _ _, .top0 => True
  | .pair _ _, .top1 => True
  | .top0, .top1 => True
  | _, _ => False

/-- `StageOrder` instance for `ω² + 2`. -/
def omega2Plus2Order : StageOrder where
  α := Omega2Plus2
  lt := omega2Plus2Lt
  irrefl := fun x hx => by
    cases x with
    | pair a b =>
      rcases hx with h | ⟨_, h⟩
      · exact Nat.lt_irrefl a h
      · exact Nat.lt_irrefl b h
    | top0 => exact hx
    | top1 => exact hx
  trans := fun {x y z} hxy hyz => by
    cases x with
    | pair a₁ b₁ =>
      cases y with
      | pair a₂ b₂ =>
        cases z with
        | pair a₃ b₃ =>
          rcases hxy with ha1 | ⟨rfl, hb1⟩
          · rcases hyz with ha2 | ⟨rfl, _⟩
            · exact Or.inl (Nat.lt_trans ha1 ha2)
            · exact Or.inl ha1
          · rcases hyz with ha2 | ⟨rfl, hb2⟩
            · exact Or.inl ha2
            · exact Or.inr ⟨rfl, Nat.lt_trans hb1 hb2⟩
        | top0 => trivial
        | top1 => trivial
      | top0 =>
        cases z with
        | pair _ _ => exact False.elim hyz
        | top0 => exact False.elim hyz
        | top1 => trivial
      | top1 => exact False.elim hyz
    | top0 =>
      cases y with
      | pair _ _ => exact False.elim hxy
      | top0 => exact False.elim hxy
      | top1 => exact False.elim hyz
    | top1 => exact False.elim hxy
  trichotomy := fun x y => by
    cases x with
    | pair a₁ b₁ =>
      cases y with
      | pair a₂ b₂ =>
        rcases Nat.lt_trichotomy a₁ a₂ with ha | rfl | ha
        · exact Or.inl (Or.inl ha)
        · rcases Nat.lt_trichotomy b₁ b₂ with hb | rfl | hb
          · exact Or.inl (Or.inr ⟨rfl, hb⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, hb⟩))
        · exact Or.inr (Or.inr (Or.inl ha))
      | top0 => exact Or.inl trivial
      | top1 => exact Or.inl trivial
    | top0 =>
      cases y with
      | pair _ _ => exact Or.inr (Or.inr trivial)
      | top0 => exact Or.inr (Or.inl rfl)
      | top1 => exact Or.inl trivial
    | top1 =>
      cases y with
      | pair _ _ => exact Or.inr (Or.inr trivial)
      | top0 => exact Or.inr (Or.inr trivial)
      | top1 => exact Or.inr (Or.inl rfl)
  wf := by
    have accPair : ∀ a b : Nat, Acc omega2Plus2Lt (.pair a b) := fun a => by
      induction a using Nat.strongRecOn with
      | ind a iha =>
        intro b
        induction b using Nat.strongRecOn with
        | ind b ihb =>
          exact Acc.intro (Omega2Plus2.pair a b) (fun y hy => by
            cases y with
            | pair a' b' =>
              rcases hy with ha | ⟨rfl, hb⟩
              · exact iha a' ha b'
              · exact ihb b' hb
            | top0 => exact False.elim hy
            | top1 => exact False.elim hy)
    have accTop0 : Acc omega2Plus2Lt .top0 :=
      Acc.intro Omega2Plus2.top0 (fun y hy => by
        cases y with
        | pair a b => exact accPair a b
        | top0 => exact False.elim hy
        | top1 => exact False.elim hy)
    exact WellFounded.intro fun x => by
      cases x with
      | pair a b => exact accPair a b
      | top0 => exact accTop0
      | top1 =>
        exact Acc.intro Omega2Plus2.top1 (fun y hy => by
          cases y with
          | pair a b => exact accPair a b
          | top0 => exact accTop0
          | top1 => exact False.elim hy)
  zero := .pair 0 0
  zero_le := fun x => by
    cases x with
    | pair a b =>
      cases a with
      | zero =>
        cases b with
        | zero => exact Or.inl rfl
        | succ b' => exact Or.inr (Or.inr ⟨rfl, Nat.zero_lt_succ b'⟩)
      | succ a' => exact Or.inr (Or.inl (Nat.zero_lt_succ a'))
    | top0 => exact Or.inr trivial
    | top1 => exact Or.inr trivial

/-! ## Section 5: Concrete Machines (`flashMachine` and `searchMachine`) -/

/-- A 4-state ITTM (`0 = q0 = qLim`, `1 = qReset`, `2 = qIdle`, `3 = qHalt`) that
flashes cell `0` to `true` at `ω · a + 1`, resets it to `false` at `ω · a + 2`,
exhibits identical configurations at `ω` and `ω · 2`, and halts at `ω² + 1`. -/
def flashMachine : ITTM where
  nState := 4
  hPos := by decide
  q0 := ⟨0, by decide⟩
  qLim := ⟨0, by decide⟩
  qHalt := ⟨3, by decide⟩
  step := fun q b =>
    match q.val, b with
    | 0, false => (⟨1, by decide⟩, true, .stay)
    | 0, true  => (⟨3, by decide⟩, true, .stay)
    | 1, _     => (⟨2, by decide⟩, false, .stay)
    | 2, b     => (⟨2, by decide⟩, b, .stay)
    | _, b     => (⟨3, by decide⟩, b, .stay)

/-- A 3-state ITTM (`0 = qScan`, `1 = qFillLeft`, `2 = qLim = qHalt`) that scans
right for a `true` bit on the input tape, fills cells back down to `0` once found,
and halts at stage `ω` with cell `0` equal to `true` iff `∃ n, y n = true`. -/
def searchMachine : ITTM where
  nState := 3
  hPos := by decide
  q0 := ⟨0, by decide⟩
  qLim := ⟨2, by decide⟩
  qHalt := ⟨2, by decide⟩
  step := fun q b =>
    match q.val, b with
    | 0, false => (⟨0, by decide⟩, false, .right)
    | 0, true  => (⟨1, by decide⟩, true, .left)
    | 1, _     => (⟨1, by decide⟩, true, .left)
    | _, b     => (⟨2, by decide⟩, b, .stay)

/-! ## Section 6: Halting & Terminating Computation Codes -/

/-- `M` halts on input `y` within well-order `O`. -/
def HaltsOnOrder (M : ITTM) (y : Nat → Bool) (O : StageOrder) : Prop :=
  ∃ cfg, IsValidComp M y O cfg ∧ ∃ t, (cfg t).state = M.qHalt

/-- A non-halting strong-repeat loop code for `M` on `y` along `O`. -/
def IsLoopCode (M : ITTM) (y : Nat → Bool) (O : StageOrder) (cfg : O.α → Cfg M) : Prop :=
  IsValidComp M y O cfg ∧
  ∃ seq lim,
    IsStrongRepeat M O cfg (seq 0) (seq 1) ∧
    IsPeriodicBlockSeq O seq lim ∧
    RepeatsFirstBlock M O cfg seq ∧
    (∀ u, O.lt u (seq 1) → (cfg u).state ≠ M.qHalt) ∧
    (∀ u, O.le u lim)

/-- `O` carries a terminating ITTM computation code (either halting or strongly repeating). -/
def HasTerminatingCode (M : ITTM) (y : Nat → Bool) (O : StageOrder) : Prop :=
  HaltsOnOrder M y O ∨ ∃ cfg, IsLoopCode M y O cfg

/-! ## Main Theorem -/

/-- Core structural theorems for the reverse mathematics of Infinite Time Turing Machines
(MO 507499):
1. Determinism of valid ITTM computations on any well-order `O`, initial-segment agreement,
   and persistence of halting;
2. Hamkins–Lewis strong-repeat stability at the `ω`-limit `lim` and non-halting up to `lim`,
   contrasted with the concrete 4-state naive-repeat counterexample `flashMachine` halting
   at stage `ω² + 1`;
3. Bounded-time ITTM coding `Δ¹₁` collapse (`Σ¹₁ ↔ Π¹₁`);
4. Full ITTM coding `Δ¹₂` halting classification (`HaltsOnOrder ↔ ¬ ∃ cfg, IsLoopCode`);
5. Constructive `Σ⁰₁` decidability (Turing jump `0'`) in `ω` steps via `searchMachine`. -/
theorem main :
    -- (1a) Uniqueness of valid ITTM computations along any well-order
    (∀ (M : ITTM) (y : Nat → Bool) (O : StageOrder) (cfg₁ cfg₂ : O.α → Cfg M),
      IsValidComp M y O cfg₁ → IsValidComp M y O cfg₂ → ∀ t, cfg₁ t = cfg₂ t) ∧
    -- (1b) Agreement along any initial-segment embedding
    (∀ (M : ITTM) (y : Nat → Bool) (O₁ O₂ : StageOrder) (e : InitSeg O₁ O₂)
      (cfg₁ : O₁.α → Cfg M) (cfg₂ : O₂.α → Cfg M),
      IsValidComp M y O₁ cfg₁ → IsValidComp M y O₂ cfg₂ →
      ∀ x, cfg₂ (e.toFun x) = cfg₁ x) ∧
    -- (2a) Strong-repeat stability & non-halting up to the ω-limit
    (∀ (M : ITTM) (y : Nat → Bool) (O : StageOrder) (cfg : O.α → Cfg M)
      (seq : Nat → O.α) (lim : O.α),
      IsValidComp M y O cfg →
      IsStrongRepeat M O cfg (seq 0) (seq 1) →
      IsPeriodicBlockSeq O seq lim →
      RepeatsFirstBlock M O cfg seq →
      cfg lim = cfg (seq 0) ∧
      ((∀ u, O.lt u (seq 1) → (cfg u).state ≠ M.qHalt) →
        ∀ u, O.le u lim → (cfg u).state ≠ M.qHalt)) ∧
    -- (2b) Explicit naive-repeat counterexample: flashMachine repeats at ω and ω·2, yet halts at ω²+1
    (∃ cfg : Omega2Plus2 → Cfg flashMachine,
      IsValidComp flashMachine (fun _ => false) omega2Plus2Order cfg ∧
      IsLimit omega2Plus2Order (.pair 1 0) ∧
      IsLimit omega2Plus2Order (.pair 2 0) ∧
      cfg (.pair 1 0) = cfg (.pair 2 0) ∧
      (cfg .top1).state = flashMachine.qHalt) ∧
    -- (3) Bounded-time ITTM coding Δ¹₁ collapse
    (∀ (M : ITTM) (y : Nat → Bool) (O : StageOrder) (t : O.α) (P : Cfg M → Prop),
      (∃ cfg, IsValidComp M y O cfg) →
      ((∃ cfg, IsValidComp M y O cfg ∧ P (cfg t)) ↔
       (∀ cfg, IsValidComp M y O cfg → P (cfg t)))) ∧
    -- (4) Full ITTM coding Δ¹₂ halting classification
    (∀ (M : ITTM) (y : Nat → Bool) (O : StageOrder),
      HasTerminatingCode M y O →
      (HaltsOnOrder M y O ↔ ∀ cfg, ¬ IsLoopCode M y O cfg)) ∧
    -- (5) Constructive Σ⁰₁ decidability / Turing jump in ω steps
    (∀ y : Nat → Bool,
      ∃ cfg : OmegaPlus1 → Cfg searchMachine,
        IsValidComp searchMachine y omegaPlus1Order cfg ∧
        (cfg .top).state = searchMachine.qHalt ∧
        ((cfg .top).tape 0 = true ↔ ∃ n : Nat, y n = true)) := by
  sorry

end OMA.S_mo_507499
