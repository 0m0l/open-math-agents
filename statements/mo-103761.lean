import Mathlib.Logic.Equiv.Defs

/-!
# MO-103761: Fast-Growing Hierarchy, Turing Machine Size, and Busy Beaver Lower Bounds

Formalizes the constructive bridge between the Fast-Growing Hierarchy (FGH) up to
and including the Fefferman-Schuette ordinal Gamma_0, explicit binary Turing machine
state complexity, and Busy Beaver lower bounds:
1. Tree ordinals (`TreeOrd`) with canonical fundamental sequences, ordinal arithmetic
   (`ordAdd`, `ordMul`, `ordExpOmega`), Veblen hierarchy `veblen` (phi_alpha(beta)),
   epsilon_0 (`ordEps0`), Fefferman-Schuette ordinal Gamma_0 (`ordGamma0`), and the
   canonical Fast-Growing Hierarchy `fgh`:
   - Exact closed forms: f_0(n) = n + 1, f_1(n) = 2 * n, f_2(n) = 2 ^ n * n,
     f_omega(n) = f_n(n).
   - Universal strict growth and successor domination for every tree ordinal alpha
     (including epsilon_0 and Gamma_0): n < f_alpha(n) for n >= 1,
     f_alpha(n) <= f_{alpha+1}(n) for n >= 1, and f_alpha(n) < f_{alpha+1}(n) for n >= 2.
2. Canonical 1-tape binary deterministic Turing machines (`TM`) on finite-support zipper
   tapes (`Tape`), unary encoding `unaryTape`, halting semantics `haltsAt`, FGH
   computability `tmComputes`, Busy Beaver upper-bound predicates `IsBBStepBound` and
   `IsBBOnesBound`, and the explicit prefix-composition construction `composePrefix`:
   - Tape-ones step bound: any TM halting from `blankTape` in t steps leaves <= t ones.
   - Main size-to-Busy-Beaver bridge: for ANY tree ordinal alpha (in particular Gamma_0),
     if a k-state TM M computes `fgh alpha`, then `composePrefix M m` has k + m states,
     starts on `blankTape`, and halts in T >= f_alpha(m) steps with exactly f_alpha(m)
     ones, so every `IsBBStepBound (k + m) B` and `IsBBOnesBound (k + m) B` satisfies
     f_alpha(m) <= B.
3. Concrete tightly-coupled positive and negative TM witnesses:
   - Explicit 2-state binary TM `tmF0` computing f_0(n) = n + 1 for all n.
   - Explicit 8-state binary TM `tmF1` computing f_1(n) = 2 * n for all n.
   - Concrete Busy Beaver lower-bound refutations: for every m >= 1,
     not IsBBStepBound (2 + m) m and not IsBBStepBound (8 + m) (2 * m - 1).
   - Negative non-halting witness: explicit 1-state TM `tmLoop` that never halts from
     `blankTape`.
-/

namespace OMA.S_mo_103761

/-- Brouwer-Kleene tree ordinals carrying canonical fundamental sequences. -/
inductive TreeOrd where
  | zero : TreeOrd
  | succ : TreeOrd → TreeOrd
  | lim : (Nat → TreeOrd) → TreeOrd

/-- Natural-number embedding into `TreeOrd`. -/
def ordNat : Nat → TreeOrd
  | 0 => .zero
  | n + 1 => .succ (ordNat n)

/-- First infinite ordinal omega with canonical fundamental sequence n |-> n. -/
def ordOmega : TreeOrd := .lim ordNat

/-- Right-recursive ordinal addition. -/
def ordAdd (a : TreeOrd) : TreeOrd → TreeOrd
  | .zero => a
  | .succ b => .succ (ordAdd a b)
  | .lim g => .lim (fun n => ordAdd a (g n))

/-- Right-recursive ordinal multiplication. -/
def ordMul (a : TreeOrd) : TreeOrd → TreeOrd
  | .zero => .zero
  | .succ b => ordAdd (ordMul a b) a
  | .lim g => .lim (fun n => ordMul a (g n))

/-- Base-omega ordinal exponentiation. -/
def ordExpOmega : TreeOrd → TreeOrd
  | .zero => .succ .zero
  | .succ b => ordMul (ordExpOmega b) ordOmega
  | .lim g => .lim (fun n => ordExpOmega (g n))

/-- k-fold function iteration. -/
def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

/-- First epsilon number epsilon_0 = sup_n omega^{omega^{...}}. -/
def ordEps0 : TreeOrd := .lim (fun n => iterFn ordExpOmega n .zero)

/-- Helper for successor Veblen level phi_{alpha+1} from phi_alpha. -/
def veblenStep (prev : TreeOrd → TreeOrd) : TreeOrd → TreeOrd
  | .zero => .lim (fun n => iterFn prev n .zero)
  | .succ b => .lim (fun n => iterFn prev n (.succ (veblenStep prev b)))
  | .lim g => .lim (fun n => veblenStep prev (g n))

/-- Helper for limit Veblen level phi_lambda from (phi_{lambda[n]})_n. -/
def veblenLim (seq : Nat → TreeOrd → TreeOrd) : TreeOrd → TreeOrd
  | .zero => .lim (fun n => seq n .zero)
  | .succ b => .lim (fun n => seq n (.succ (veblenLim seq b)))
  | .lim g => .lim (fun n => veblenLim seq (g n))

/-- Binary Veblen hierarchy phi_alpha(beta). -/
def veblen : TreeOrd → TreeOrd → TreeOrd
  | .zero => ordExpOmega
  | .succ a => veblenStep (veblen a)
  | .lim f => veblenLim (fun n => veblen (f n))

/-- Fefferman-Schuette ordinal Gamma_0 = sup_n (alpha |-> phi_alpha(0))^n(0). -/
def ordGamma0 : TreeOrd := .lim (fun n => iterFn (fun x => veblen x .zero) n .zero)

/-- Canonical Fast-Growing Hierarchy f_alpha(n). -/
def fgh : TreeOrd → Nat → Nat
  | .zero, n => n + 1
  | .succ a, n => iterFn (fgh a) n n
  | .lim g, n => fgh (g n) n

/-- Head movement direction for a 1-tape Turing machine. -/
inductive Dir where
  | L : Dir
  | R : Dir
deriving DecidableEq

/-- Finite-support bidirectional binary tape represented as a zipper. -/
structure Tape where
  left : List Bool
  cur : Bool
  right : List Bool
deriving DecidableEq

/-- All-zero blank tape. -/
def blankTape : Tape := ⟨[], false, []⟩

/-- Move tape head one cell left. -/
def moveLeft (t : Tape) : Tape :=
  match t.left with
  | [] => ⟨[], false, t.cur :: t.right⟩
  | b :: bs => ⟨bs, b, t.cur :: t.right⟩

/-- Move tape head one cell right. -/
def moveRight (t : Tape) : Tape :=
  match t.right with
  | [] => ⟨t.cur :: t.left, false, []⟩
  | b :: bs => ⟨t.cur :: t.left, b, bs⟩

/-- Write symbol b at the current cell and move head in direction d. -/
def writeAndMove (t : Tape) (b : Bool) (d : Dir) : Tape :=
  let t' : Tape := ⟨t.left, b, t.right⟩
  match d with
  | .L => moveLeft t'
  | .R => moveRight t'

/-- Count of `true` symbols in a list. -/
def listOnes : List Bool → Nat
  | [] => 0
  | true :: xs => listOnes xs + 1
  | false :: xs => listOnes xs

/-- Total number of `true` (1) cells on the tape. -/
def tapeOnes (t : Tape) : Nat :=
  listOnes t.left + (if t.cur then 1 else 0) + listOnes t.right

/-- Canonical unary encoding of n: head at the 0 immediately left of n ones. -/
def unaryTape (n : Nat) : Tape := ⟨[], false, List.replicate n true⟩

/-- 1-tape binary deterministic Turing machine with `states` control states. -/
structure TM where
  states : Nat
  start : Fin states
  trans : Fin states → Bool → Option (Fin states × Bool × Dir)

/-- Instantaneous configuration of a Turing machine. -/
structure Config (M : TM) where
  state : Fin M.states
  tape : Tape

/-- Single transition step (`none` means halt). -/
def step (M : TM) (c : Config M) : Option (Config M) :=
  match M.trans c.state c.tape.cur with
  | none => none
  | some (q', b, d) => some ⟨q', writeAndMove c.tape b d⟩

/-- `haltsAt M t c out` holds iff `M` starting at `c` halts after exactly `t` steps
    with final tape `out`. -/
def haltsAt (M : TM) : Nat → Config M → Tape → Prop
  | 0, c, out => M.trans c.state c.tape.cur = none ∧ out = c.tape
  | t + 1, c, out =>
      match step M c with
      | none => False
      | some c' => haltsAt M t c' out

/-- `M` computes `f : Nat -> Nat` in unary if for every n, starting on `unaryTape n`,
    `M` halts with `f n` ones on the tape. -/
def tmComputes (M : TM) (f : Nat → Nat) : Prop :=
  ∀ n : Nat, ∃ t : Nat, ∃ out : Tape,
    haltsAt M t ⟨M.start, unaryTape n⟩ out ∧ tapeOnes out = f n

/-- `B` is a Busy Beaver step upper bound for k-state binary Turing machines. -/
def IsBBStepBound (k B : Nat) : Prop :=
  ∀ M : TM, M.states = k → ∀ t : Nat, ∀ out : Tape,
    haltsAt M t ⟨M.start, blankTape⟩ out → t ≤ B

/-- `B` is a Busy Beaver ones (Sigma) upper bound for k-state binary Turing machines. -/
def IsBBOnesBound (k B : Nat) : Prop :=
  ∀ M : TM, M.states = k → ∀ t : Nat, ∀ out : Tape,
    haltsAt M t ⟨M.start, blankTape⟩ out → tapeOnes out ≤ B

/-- Canonical prefix-composition machine: prepends m unary-writing states to M,
    producing a machine of size `M.states + m` that writes `unaryTape m` from
    `blankTape` and then executes M. -/
def composePrefix (M : TM) (m : Nat) : TM where
  states := M.states + m
  start :=
    if h : m = 0 then
      ⟨M.start.val, Nat.lt_of_lt_of_le M.start.isLt (Nat.le_add_right M.states m)⟩
    else
      ⟨M.states, Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h)⟩
  trans := fun q b =>
    if hq : q.val < M.states then
      match M.trans ⟨q.val, hq⟩ b with
      | none => none
      | some (q', w, d) =>
          some (⟨q'.val, Nat.lt_of_lt_of_le q'.isLt (Nat.le_add_right M.states m)⟩, w, d)
    else
      if hnext : q.val + 1 < M.states + m then
        some (⟨q.val + 1, hnext⟩, true, .L)
      else
        some (⟨M.start.val, Nat.lt_of_lt_of_le M.start.isLt (Nat.le_add_right M.states m)⟩, true, .L)

/-- Concrete 2-state binary TM computing f_0(n) = n + 1 on `unaryTape n`. -/
def tmF0 : TM where
  states := 2
  start := ⟨0, by decide⟩
  trans := fun q _ =>
    if q.val = 0 then some (⟨1, by decide⟩, true, .R) else none

/-- Concrete 8-state binary TM computing f_1(n) = 2 * n on `unaryTape n`. -/
def tmF1 : TM where
  states := 8
  start := ⟨0, by decide⟩
  trans := fun q b =>
    match q.val, b with
    | 0, _     => some (⟨1, by decide⟩, false, .R)
    | 1, false => none
    | 1, true  => some (⟨2, by decide⟩, false, .R)
    | 2, true  => some (⟨2, by decide⟩, true, .R)
    | 2, false => some (⟨3, by decide⟩, false, .R)
    | 3, true  => some (⟨3, by decide⟩, true, .R)
    | 3, false => some (⟨4, by decide⟩, true, .R)
    | 4, false => some (⟨5, by decide⟩, true, .L)
    | 5, true  => some (⟨5, by decide⟩, true, .L)
    | 5, false => some (⟨6, by decide⟩, false, .L)
    | 6, false => some (⟨1, by decide⟩, false, .R)
    | 6, true  => some (⟨7, by decide⟩, true, .L)
    | 7, true  => some (⟨7, by decide⟩, true, .L)
    | 7, false => some (⟨1, by decide⟩, false, .R)
    | _, _     => none

/-- Concrete 1-state non-halting binary TM (negative witness). -/
def tmLoop : TM where
  states := 1
  start := ⟨0, by decide⟩
  trans := fun _ b => some (⟨0, by decide⟩, b, .R)

/-- Part 1: Fast-Growing Hierarchy closed forms and universal growth up to Gamma_0. -/
def part1_fgh_growth : Prop :=
  (∀ n : Nat, fgh (ordNat 0) n = n + 1) ∧
  (∀ n : Nat, fgh (ordNat 1) n = 2 * n) ∧
  (∀ n : Nat, fgh (ordNat 2) n = 2 ^ n * n) ∧
  (∀ n : Nat, fgh ordOmega n = fgh (ordNat n) n) ∧
  (∀ α : TreeOrd, ∀ n : Nat, 1 ≤ n → n < fgh α n) ∧
  (∀ α : TreeOrd, ∀ n : Nat, 1 ≤ n → fgh α n ≤ fgh (.succ α) n) ∧
  (∀ α : TreeOrd, ∀ n : Nat, 2 ≤ n → fgh α n < fgh (.succ α) n) ∧
  (∀ n : Nat, 1 ≤ n → n < fgh ordEps0 n ∧ n < fgh ordGamma0 n)

/-- Part 2: General TM-size to Busy Beaver lower-bound theorem via `composePrefix`. -/
def part2_tm_bb_bridge : Prop :=
  (∀ M : TM, ∀ t : Nat, ∀ out : Tape,
    haltsAt M t ⟨M.start, blankTape⟩ out → tapeOnes out ≤ t) ∧
  (∀ α : TreeOrd, ∀ M : TM, tmComputes M (fgh α) → ∀ m : Nat,
    (composePrefix M m).states = M.states + m ∧
    (∃ t : Nat, ∃ out : Tape,
      haltsAt (composePrefix M m) t ⟨(composePrefix M m).start, blankTape⟩ out ∧
      tapeOnes out = fgh α m ∧
      fgh α m ≤ t) ∧
    (∀ B : Nat, IsBBOnesBound (M.states + m) B → fgh α m ≤ B) ∧
    (∀ B : Nat, IsBBStepBound (M.states + m) B → fgh α m ≤ B))

/-- Part 3: Concrete explicit TM witnesses for f_0, f_1, BB lower-bound refutations,
    and a non-halting TM negative witness. -/
def part3_witnesses : Prop :=
  tmF0.states = 2 ∧
  tmComputes tmF0 (fgh (ordNat 0)) ∧
  tmF1.states = 8 ∧
  tmComputes tmF1 (fgh (ordNat 1)) ∧
  (∀ m : Nat, ¬ IsBBStepBound (2 + m) m) ∧
  (∀ m : Nat, 1 ≤ m → ¬ IsBBStepBound (8 + m) (2 * m - 1)) ∧
  (∀ m : Nat, 1 ≤ m → ¬ IsBBOnesBound (8 + m) (2 * m - 1)) ∧
  (tmLoop.states = 1 ∧ ∀ t : Nat, ∀ out : Tape, ¬ haltsAt tmLoop t ⟨tmLoop.start, blankTape⟩ out)

theorem main : part1_fgh_growth ∧ part2_tm_bb_bridge ∧ part3_witnesses := by
  sorry

end OMA.S_mo_103761
