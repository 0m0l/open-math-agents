import Mathlib.Init

/-!
# Infinite Time Turing Machines with Higher Types (mo-357397)

First-principles formalization of Infinite Time Turing Machines (ITTMs) augmented with
`n` higher types (tapes of types `1` through `n + 1`, where a type-1 tape is a subset of `ω`,
a type-2 tape is a subset of `P(ω)`, and inductively a type-`(i + 1)` tape is a subset of
type-`i` objects), running over arbitrary transfinite well-ordered time with `liminf` behavior
at limit stages and head reset on type-1 tapes:

1. **Transfinite determinism and limit laws**: for every `n`, every higher-type ITTM `M`,
   and every well-order `W`, the transfinite `liminf` run is uniquely determined; at every
   limit stage `liminf` implies `limsup`, eventually constant predicates stabilize to their
   eventual truth value under both `liminf` and `limsup`, and monotone (never-erased) tapes
   have `liminf` equal to the union of all earlier stages.
2. **Type-2 tape compression (number of type-2 tapes is immaterial when nonzero)**:
   prefix-tagging `tagReal k : Fin k → TapeObj 1 → TapeObj 1` is injective across all
   `(j, r)`, its packing `packType2 k` commutes exactly with both `liminf` and `limsup` at
   every limit stage of every well-order, and for every `k ≥ 1` and `j : Fin k` there is a
   genuine higher-type ITTM that computes `tagReal k j r` on a scratch type-1 tape at stage `ω`.
3. **`liminf` / `limsup` duality**: at every limit stage of every well-order,
   `LimInfAt W (¬ P) a ↔ ¬ LimSupAt W P a` and `LimSupAt W P a ↔ ¬ LimInfAt W (¬ P) a`.
4. **General Hamkins–Lewis–Welch transfinite looping theorem (all finite types `n`)**:
   if a non-halting run segment over any limit well-order `Wδ` starts at `c₀`, remains
   pointwise `≥ c₀` in state and every higher-type tape, and returns to `c₀` as its `liminf`
   over `Wδ`, then for every repetition well-order `WQ` the periodic extension is a valid
   non-halting `liminf` run over the entire lexicographic product `WQ × Wδ`.
5. **Type-2 vs. type-1 finite-time separation (real equality oracle)**:
   there is a concrete 1-type-2-tape ITTM that decides equality `r₁ = r₂` of two type-1
   reals in 3 steps, whereas no type-1-only ITTM (`n = 0`) can decide `r₁ = r₂` in any
   uniform finite number of steps `K`.
-/

namespace OMA.S_mo_357397

/-- Objects of type `i`: `TapeObj 0 = Nat`, and `TapeObj (i + 1) = TapeObj i → Prop`
    (subsets of type-`i` objects, all living in `Type`). -/
def TapeObj : Nat → Type
  | 0 => Nat
  | i + 1 => TapeObj i → Prop

/-- The initially empty tape of type `i + 1`. -/
def emptyTape (i : Nat) : TapeObj (i + 1) :=
  fun _ => False

/-- Add (`b = true`) or remove (`b = false`) an element `addr : TapeObj i` on a type-`(i + 1)` tape. -/
def setBit {i : Nat} (T : TapeObj (i + 1)) (addr : TapeObj i) (b : Bool) : TapeObj (i + 1) :=
  if b then (fun x => x = addr ∨ T x) else (fun x => x ≠ addr ∧ T x)

/-- Head movement on a type-1 tape. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Apply a head movement to a type-1 tape head position (clamped at `0`). -/
def applyMove (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

/-- Instructions of an ITTM with `n` higher types (tapes of types `1` through `n + 1`).
    A bit `S` of a type-`(i + 2)` tape `dst` is tested or modified by storing `S` in a
    type-`(i + 1)` tape `src`. -/
inductive Instr (n numStates : Nat) (tapeCount : Fin (n + 1) → Nat)
    (hTape0 : 0 < tapeCount ⟨0, Nat.zero_lt_succ n⟩) where
  | halt
  | branchType1 (t : Fin (tapeCount ⟨0, Nat.zero_lt_succ n⟩))
      (sTrue sFalse : Fin numStates)
  | writeType1 (t : Fin (tapeCount ⟨0, Nat.zero_lt_succ n⟩))
      (b : Bool) (mv : Move) (sNext : Fin numStates)
  | branchHigher (i : Fin n)
      (src : Fin (tapeCount ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩))
      (dst : Fin (tapeCount ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      (sTrue sFalse : Fin numStates)
  | writeHigher (i : Fin n)
      (src : Fin (tapeCount ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩))
      (dst : Fin (tapeCount ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      (b : Bool) (sNext : Fin numStates)

/-- An Infinite Time Turing Machine with `n` higher types. -/
structure HigherITTM (n : Nat) where
  numStates : Nat
  hStates : 0 < numStates
  tapeCount : Fin (n + 1) → Nat
  hTape0 : 0 < tapeCount ⟨0, Nat.zero_lt_succ n⟩
  prog : Fin numStates → Instr n numStates tapeCount hTape0

/-- Instantaneous configuration of a higher-type ITTM. -/
structure Config {n : Nat} (M : HigherITTM n) where
  state : Fin M.numStates
  heads : Fin (M.tapeCount ⟨0, Nat.zero_lt_succ n⟩) → Nat
  tapes : (i : Fin (n + 1)) → Fin (M.tapeCount i) → TapeObj (i.val + 1)

/-- Initial configuration with `input` on type-1 tape `0`, all other tapes empty,
    all heads at `0`, and internal state `0`. -/
def initConfig {n : Nat} (M : HigherITTM n) (input : TapeObj 1) : Config M where
  state := ⟨0, M.hStates⟩
  heads := fun _ => 0
  tapes := fun i t =>
    if hi : i.val = 0 then
      if t.val = 0 then (hi ▸ input) else emptyTape i.val
    else
      emptyTape i.val

/-- Initial configuration with two type-1 inputs `r₁` on tape `0` and `r₂` on tape `1`
    (for machines with at least two type-1 tapes), all other tapes empty. -/
def initConfig2 {n : Nat} (M : HigherITTM n) (r₁ r₂ : TapeObj 1) : Config M where
  state := ⟨0, M.hStates⟩
  heads := fun _ => 0
  tapes := fun i t =>
    if hi : i.val = 0 then
      if t.val = 0 then (hi ▸ r₁)
      else if t.val = 1 then (hi ▸ r₂)
      else emptyTape i.val
    else
      emptyTape i.val

/-- A configuration is halted iff its current state's instruction is `Instr.halt`. -/
def IsHalted {n : Nat} (M : HigherITTM n) (c : Config M) : Prop :=
  M.prog c.state = .halt

/-- Helper to update a single head position on a type-1 tape. -/
def updateHead {m : Nat} (hs : Fin m → Nat) (t : Fin m) (h : Nat) : Fin m → Nat :=
  fun t' => if t' = t then h else hs t'

/-- Helper to update a single tape at level `i` and index `t`. -/
def updateTape {n : Nat} {M : HigherITTM n}
    (tapes : (i : Fin (n + 1)) → Fin (M.tapeCount i) → TapeObj (i.val + 1))
    (i : Fin (n + 1)) (t : Fin (M.tapeCount i)) (T : TapeObj (i.val + 1)) :
    (j : Fin (n + 1)) → Fin (M.tapeCount j) → TapeObj (j.val + 1) :=
  fun j s =>
    if hj : j = i then
      if s = (hj ▸ t) then (hj ▸ T) else tapes j s
    else
      tapes j s

/-- Single-step transition relation of `M` (halted configurations remain stationary). -/
def Step {n : Nat} (M : HigherITTM n) (c c' : Config M) : Prop :=
  match M.prog c.state with
  | .halt => c' = c
  | .branchType1 t sTrue sFalse =>
      (c.tapes ⟨0, Nat.zero_lt_succ n⟩ t (c.heads t) ∧ c' = { c with state := sTrue }) ∨
      (¬ c.tapes ⟨0, Nat.zero_lt_succ n⟩ t (c.heads t) ∧ c' = { c with state := sFalse })
  | .writeType1 t b mv sNext =>
      c' = {
        state := sNext
        heads := updateHead c.heads t (applyMove (c.heads t) mv)
        tapes := updateTape c.tapes ⟨0, Nat.zero_lt_succ n⟩ t
          (setBit (i := 0) (c.tapes ⟨0, Nat.zero_lt_succ n⟩ t) (c.heads t) b)
      }
  | .branchHigher i src dst sTrue sFalse =>
      let S : TapeObj (i.val + 1) :=
        c.tapes ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩ src
      let T : TapeObj (i.val + 2) :=
        c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
      (T S ∧ c' = { c with state := sTrue }) ∨
      (¬ T S ∧ c' = { c with state := sFalse })
  | .writeHigher i src dst b sNext =>
      let S : TapeObj (i.val + 1) :=
        c.tapes ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩ src
      let T : TapeObj (i.val + 2) :=
        c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
      c' = {
        state := sNext
        heads := c.heads
        tapes := updateTape c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
          (setBit (i := i.val + 1) T S b)
      }

/-- A strict well-ordering on `α`, modeling an arbitrary ordinal time axis. -/
structure WellOrder (α : Type) where
  lt : α → α → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  wf : WellFounded lt

/-- `a` is the least element (stage `0`) of `W`. -/
def IsZero {α : Type} (W : WellOrder α) (a : α) : Prop :=
  ∀ b, ¬ W.lt b a

/-- `a` is the immediate successor of `b` in `W`. -/
def IsSuccOf {α : Type} (W : WellOrder α) (b a : α) : Prop :=
  W.lt b a ∧ ∀ c, W.lt b c → ¬ W.lt c a

/-- `a` is a limit stage in `W` (non-zero and without an immediate predecessor). -/
def IsLimit {α : Type} (W : WellOrder α) (a : α) : Prop :=
  (∃ b, W.lt b a) ∧ ∀ b, W.lt b a → ∃ c, W.lt b c ∧ W.lt c a

/-- Pointwise `liminf` of a predicate `P : α → Prop` approaching a limit stage `a`:
    `∃ λ < a, ∀ β ∈ [λ, a), P β`. -/
def LimInfAt {α : Type} (W : WellOrder α) (P : α → Prop) (a : α) : Prop :=
  ∃ lam, W.lt lam a ∧ ∀ β, ¬ W.lt β lam → W.lt β a → P β

/-- Pointwise `limsup` of a predicate `P : α → Prop` approaching a limit stage `a`:
    `∀ λ < a, ∃ β ∈ (λ, a), P β`. -/
def LimSupAt {α : Type} (W : WellOrder α) (P : α → Prop) (a : α) : Prop :=
  ∀ lam, W.lt lam a → ∃ β, W.lt lam β ∧ W.lt β a ∧ P β

/-- `c` is the `liminf` limit configuration of `run` at limit stage `a`:
    state is `liminf` of earlier states (eventually `≥ s` and cofinally `= s`),
    all type-1 heads reset to `0`, and every tape bit is the pointwise `liminf`. -/
def IsLimitConfig {n : Nat} {α : Type} (W : WellOrder α) (M : HigherITTM n)
    (run : α → Config M) (a : α) (c : Config M) : Prop :=
  (∃ lam, W.lt lam a ∧ ∀ β, ¬ W.lt β lam → W.lt β a → c.state.val ≤ (run β).state.val) ∧
  (∀ lam, W.lt lam a → ∃ β, W.lt lam β ∧ W.lt β a ∧ (run β).state = c.state) ∧
  (∀ t, c.heads t = 0) ∧
  (∀ (i : Fin (n + 1)) (t : Fin (M.tapeCount i)) (x : TapeObj i.val),
    c.tapes i t x ↔ LimInfAt W (fun β => (run β).tapes i t x) a)

/-- `run : α → Config M` is a valid transfinite `liminf` computation of `M`
    starting from initial configuration `c₀` over the well-order `W`. -/
def ValidRunFrom {n : Nat} {α : Type} (W : WellOrder α) (M : HigherITTM n)
    (c₀ : Config M) (run : α → Config M) : Prop :=
  (∀ a, IsZero W a → run a = c₀) ∧
  (∀ b a, IsSuccOf W b a → Step M (run b) (run a)) ∧
  (∀ a, IsLimit W a → IsLimitConfig W M run a (run a))

/-- Pointwise order on configurations: `c₁ ≤ c₂` iff `c₁.state ≤ c₂.state` and every
    bit set to `1` on any tape of `c₁` is also set to `1` on `c₂`. -/
def ConfigLe {n : Nat} {M : HigherITTM n} (c₁ c₂ : Config M) : Prop :=
  c₁.state.val ≤ c₂.state.val ∧
  ∀ (i : Fin (n + 1)) (t : Fin (M.tapeCount i)) (x : TapeObj i.val),
    c₁.tapes i t x → c₂.tapes i t x

/-- Global `liminf` of a segment `seg : δ → Config M` over an entire limit well-order `Wδ`
    (with no greatest element): equals `c`. -/
def IsGlobalLimitConfig {n : Nat} {δ : Type} (Wδ : WellOrder δ) (M : HigherITTM n)
    (seg : δ → Config M) (c : Config M) : Prop :=
  (∃ lam, ∀ β, ¬ Wδ.lt β lam → c.state.val ≤ (seg β).state.val) ∧
  (∀ lam, ∃ β, Wδ.lt lam β ∧ (seg β).state = c.state) ∧
  (∀ t, c.heads t = 0) ∧
  (∀ (i : Fin (n + 1)) (t : Fin (M.tapeCount i)) (x : TapeObj i.val),
    c.tapes i t x ↔ ∃ lam, ∀ β, ¬ Wδ.lt β lam → (seg β).tapes i t x)

/-- Prefix-tagging injection `Fin k × P(ω) ↪ P(ω)` encoding `k` type-2 tapes into one. -/
def tagReal (k : Nat) (j : Fin k) (r : TapeObj 1) : TapeObj 1 :=
  fun (m : Nat) => m = j.val ∨ (k ≤ m ∧ r (m - k))

/-- Packing `k` evolving type-2 tapes into a single type-2 tape via `tagReal k`. -/
def packType2 (k : Nat) {α : Type} (T : α → Fin k → TapeObj 2) (a : α) : TapeObj 2 :=
  fun s => ∃ (j : Fin k) (r : TapeObj 1), s = tagReal k j r ∧ T a j r

theorem main :
    -- (1) Transfinite determinism and limit laws (all finite types n and all well-orders W)
    (∀ (n : Nat) (M : HigherITTM n) (α : Type) (W : WellOrder α)
        (c₀ : Config M) (run₁ run₂ : α → Config M),
      ValidRunFrom W M c₀ run₁ → ValidRunFrom W M c₀ run₂ → ∀ a, run₁ a = run₂ a) ∧
    (∀ (α : Type) (W : WellOrder α) (P : α → Prop) (a : α),
      IsLimit W a →
        (LimInfAt W P a → LimSupAt W P a) ∧
        (∀ Q : Prop, (∃ lam, W.lt lam a ∧ ∀ β, ¬ W.lt β lam → W.lt β a → (P β ↔ Q)) →
          (LimInfAt W P a ↔ Q) ∧ (LimSupAt W P a ↔ Q)) ∧
        ((∀ β₁ β₂, W.lt β₁ β₂ → W.lt β₂ a → P β₁ → P β₂) →
          (LimInfAt W P a ↔ ∃ β, W.lt β a ∧ P β))) ∧
    -- (2) Type-2 tape compression: prefix-tagging injectivity, exact liminf/limsup commutation,
    --     and an explicit type-1 ITTM computing tagReal k j r at stage ω
    (∀ (k : Nat) (j₁ j₂ : Fin k) (r₁ r₂ : TapeObj 1),
      tagReal k j₁ r₁ = tagReal k j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂) ∧
    (∀ (k : Nat) (α : Type) (W : WellOrder α) (T : α → Fin k → TapeObj 2)
        (a : α) (j : Fin k) (r : TapeObj 1),
      (LimInfAt W (fun β => packType2 k T β (tagReal k j r)) a ↔
        LimInfAt W (fun β => T β j r) a) ∧
      (LimSupAt W (fun β => packType2 k T β (tagReal k j r)) a ↔
        LimSupAt W (fun β => T β j r) a)) ∧
    (∀ (k : Nat) (j : Fin k) (Wω : WellOrder (Option Nat)),
      (∀ m n, Wω.lt (some m) (some n) ↔ m < n) →
      (∀ m, Wω.lt (some m) none) →
      ∃ (M : HigherITTM 0) (ht1 : 1 < M.tapeCount ⟨0, Nat.zero_lt_succ 0⟩),
        ∀ (r : TapeObj 1),
          ∃ run : Option Nat → Config M,
            ValidRunFrom Wω M (initConfig M r) run ∧
            (run none).tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, ht1⟩ = tagReal k j r) ∧
    -- (3) liminf / limsup De Morgan duality at limit stages
    (∀ (α : Type) (W : WellOrder α) (P : α → Prop) (a : α),
      IsLimit W a →
        (LimInfAt W (fun β => ¬ P β) a ↔ ¬ LimSupAt W P a) ∧
        (LimSupAt W P a ↔ ¬ LimInfAt W (fun β => ¬ P β) a)) ∧
    -- (4) General Hamkins-Lewis-Welch transfinite snapshot looping theorem (all finite types n)
    (∀ (n : Nat) (M : HigherITTM n) (Q δ : Type)
        (WQ : WellOrder Q) (Wδ : WellOrder δ) (W : WellOrder (Q × δ)),
      (∀ p₁ p₂, W.lt p₁ p₂ ↔ WQ.lt p₁.1 p₂.1 ∨ (p₁.1 = p₂.1 ∧ Wδ.lt p₁.2 p₂.2)) →
      (∃ z : δ, IsZero Wδ z) →
      (∀ r : δ, ∃ r' : δ, Wδ.lt r r') →
      ∀ (c₀ : Config M) (seg : δ → Config M),
        ValidRunFrom Wδ M c₀ seg →
        (∀ r : δ, ConfigLe c₀ (seg r)) →
        IsGlobalLimitConfig Wδ M seg c₀ →
        (∀ r : δ, ¬ IsHalted M (seg r)) →
        ValidRunFrom W M c₀ (fun p => seg p.2) ∧
        (∀ p : Q × δ, ¬ IsHalted M (seg p.2))) ∧
    -- (5) Type-2 vs. type-1 finite-time separation: 3-step real equality decision vs. impossibility
    (∃ (M : HigherITTM 1) (sAcc sRej : Fin M.numStates),
      sAcc ≠ sRej ∧
      (∀ (W : WellOrder Nat), (∀ a b, W.lt a b ↔ a < b) →
        ∀ (r₁ r₂ : TapeObj 1),
          ∃ run : Nat → Config M,
            ValidRunFrom W M (initConfig2 M r₁ r₂) run ∧
            IsHalted M (run 3) ∧
            ((run 3).state = sAcc ↔ r₁ = r₂) ∧
            ((run 3).state = sRej ↔ r₁ ≠ r₂))) ∧
    (∀ (M : HigherITTM 0) (K : Nat) (sAcc : Fin M.numStates) (W : WellOrder Nat),
      (∀ a b, W.lt a b ↔ a < b) →
      ¬ (∀ (r₁ r₂ : TapeObj 1) (run : Nat → Config M),
          ValidRunFrom W M (initConfig2 M r₁ r₂) run →
          ((run K).state = sAcc ↔ r₁ = r₂))) := by
  sorry

end OMA.S_mo_357397
