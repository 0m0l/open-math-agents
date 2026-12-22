import Mathlib.Init

/-!
# Kleene T-Predicate and Arithmetical Hierarchy for Koepke's Ordinal Computability (MO 221628)

This file formalizes Koepke's Ordinal Turing Machines (OTMs) over arbitrary
well-ordered ordinal models and establishes the ordinal analogue of Kleene's
T-predicate and Kleene hierarchy:

1. **Determinism / Uniqueness of the Ordinal Kleene T-Predicate**: Every valid
   halting OTM computation transcript `H` witnessing `OTMKleeneT M P α H` is
   uniquely determined in halting time, states, head positions, and tape cells
   across both successor and limit-ordinal (`liminf`) stages.
2. **Absoluteness across Initial-Segment Embeddings**: `OTMKleeneT` is absolute
   under initial-segment embeddings `e : OrdinalEmbedding M₁ M₂` (reflecting
   Δ₀-absoluteness and non-independence from ZFC).
3. **Ordinal Kleene Hierarchy and Strictness**: From `OTMKleeneT`, we define
   OTM-decidable (`Δ₀`), OTM-semidecidable (`Σ₁`), co-OTM-semidecidable (`Π₁`),
   and the alternating quantifier hierarchy `EvalQ` on `M.Ord`. We prove:
   - OTM-decidable sets are closed under complement (via an explicit OTM program
     transformation handling both successor and limit halting times);
   - Every OTM-decidable set is both OTM-semidecidable and co-OTM-semidecidable;
   - No OTM decides the diagonal self-halting predicate `HaltsOnSelf` for any
     surjective program enumeration (strict separation of level 1 from level 0);
   - The alternating ordinal quantifier hierarchy `EvalQ` is cumulative and
     satisfies constructive duality.
4. **Genuine Transfinite Witness**: There exists a well-ordered ordinal model
   with a limit ordinal `lim` and an OTM computation witnessing `OTMKleeneT` that
   halts strictly past `lim` (at `lim + 1`), exercising genuine transfinite `liminf`
   transitions.
-/

namespace OMA.S_mo_221628

/-- Strict order on booleans (`false < true`) used for Koepke's tape `liminf` rule. -/
def BoolLt (a b : Bool) : Prop :=
  a = false ∧ b = true

/-- A well-ordered model of ordinals with zero and successor. -/
structure OrdinalModel where
  Ord : Type
  lt : Ord → Ord → Prop
  zero : Ord
  succ : Ord → Ord
  lt_irrefl : ∀ α, ¬ lt α α
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ
  lt_trichotomy : ∀ α β, lt α β ∨ α = β ∨ lt β α
  wf : WellFounded lt
  zero_le : ∀ α, α = zero ∨ lt zero α
  lt_succ : ∀ α, lt α (succ α)
  succ_le_of_lt : ∀ {α β}, lt α β → succ α = β ∨ lt (succ α) β

/-- Non-strict order `α ≤ β` in an ordinal model. -/
def OrdinalModel.le (M : OrdinalModel) (α β : M.Ord) : Prop :=
  M.lt α β ∨ α = β

/-- A limit ordinal is a non-zero ordinal that is not a successor. -/
def OrdinalModel.IsLimit (M : OrdinalModel) (lim : M.Ord) : Prop :=
  lim ≠ M.zero ∧ ∀ α, lim ≠ M.succ α

/-- An initial-segment embedding between two ordinal models. -/
structure OrdinalEmbedding (M₁ M₂ : OrdinalModel) where
  toFun : M₁.Ord → M₂.Ord
  map_zero : toFun M₁.zero = M₂.zero
  map_succ : ∀ α, toFun (M₁.succ α) = M₂.succ (toFun α)
  map_lt : ∀ {α β}, M₁.lt α β → M₂.lt (toFun α) (toFun β)
  downward_closed : ∀ α y, M₂.lt y (toFun α) → ∃ β, M₁.lt β α ∧ toFun β = y

/-- First-order characterization of `liminf_{τ < lim} f(τ) = v` in a strict linear order `ltX`. -/
def IsLimInf (M : OrdinalModel) {X : Type} (ltX : X → X → Prop)
    (lim : M.Ord) (f : M.Ord → X) (v : X) : Prop :=
  (∀ u, ltX u v → ∃ α, M.lt α lim ∧ ∀ τ, M.le α τ → M.lt τ lim → ltX u (f τ)) ∧
  (∀ α, M.lt α lim → ∃ τ, M.le α τ ∧ M.lt τ lim ∧ (ltX (f τ) v ∨ f τ = v))

/-- Head movement directions of a Koepke Ordinal Turing Machine. -/
inductive MoveDir where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A single OTM instruction: write a bit, move the head, transition to a state. -/
structure OTMInstr where
  write : Bool
  dir : MoveDir
  nextState : Nat

/-- A Koepke Ordinal Turing Machine program with working states `0 .. numStates - 1`.
States `≥ numStates` are halting states (`numStates` = accept, `> numStates` = reject). -/
structure OTMProgram where
  numStates : Nat
  step : Nat → Bool → OTMInstr

/-- Koepke's head movement relation: right moves `ξ ↦ ξ + 1`; left moves `β + 1 ↦ β`
and resets `0` or any limit ordinal to `0`. -/
def MoveHead (M : OrdinalModel) (d : MoveDir) (ξ ξ' : M.Ord) : Prop :=
  match d with
  | MoveDir.stay => ξ' = ξ
  | MoveDir.right => ξ' = M.succ ξ
  | MoveDir.left => (∃ β, ξ = M.succ β ∧ ξ' = β) ∨ ((∀ β, ξ ≠ M.succ β) ∧ ξ' = M.zero)

/-- A transfinite computation transcript up to halting time `haltTime`. -/
structure OTMTranscript (M : OrdinalModel) where
  haltTime : M.Ord
  state : M.Ord → Nat
  head : M.Ord → M.Ord
  tape : M.Ord → M.Ord → Bool

/-- Koepke's Ordinal Kleene T-predicate: `H` is a valid halting OTM computation
transcript of program `P` on ordinal input `input` (encoded as the unique `true`
cell on the initial tape). -/
def OTMKleeneT (M : OrdinalModel) (P : OTMProgram) (input : M.Ord)
    (H : OTMTranscript M) : Prop :=
  H.state M.zero = 0 ∧
  H.head M.zero = M.zero ∧
  (∀ ξ, H.tape M.zero ξ = true ↔ ξ = input) ∧
  (∀ τ, M.lt τ H.haltTime → H.state τ < P.numStates) ∧
  P.numStates ≤ H.state H.haltTime ∧
  (∀ τ, M.lt τ H.haltTime →
    let instr := P.step (H.state τ) (H.tape τ (H.head τ))
    H.state (M.succ τ) = instr.nextState ∧
    MoveHead M instr.dir (H.head τ) (H.head (M.succ τ)) ∧
    H.tape (M.succ τ) (H.head τ) = instr.write ∧
    (∀ ξ, ξ ≠ H.head τ → H.tape (M.succ τ) ξ = H.tape τ ξ)) ∧
  (∀ lim, M.IsLimit lim → M.le lim H.haltTime →
    IsLimInf M Nat.lt lim H.state (H.state lim) ∧
    IsLimInf M M.lt lim H.head (H.head lim) ∧
    (∀ ξ, IsLimInf M BoolLt lim (fun τ => H.tape τ ξ) (H.tape lim ξ)))

/-- An OTM decides `S` if it halts on every ordinal input with state `P.numStates`
precisely when `S α` holds. -/
def OTMDecides (M : OrdinalModel) (P : OTMProgram) (S : M.Ord → Prop) : Prop :=
  ∀ α, ∃ H : OTMTranscript M,
    OTMKleeneT M P α H ∧ (H.state H.haltTime = P.numStates ↔ S α)

/-- Level 0 (`Δ₀`): OTM-decidable sets of ordinals. -/
def OTMDecidable (M : OrdinalModel) (S : M.Ord → Prop) : Prop :=
  ∃ P : OTMProgram, OTMDecides M P S

/-- Level 1 (`Σ₁`): OTM-semidecidable sets of ordinals, defined via `OTMKleeneT`. -/
def OTMSemiDecidable (M : OrdinalModel) (S : M.Ord → Prop) : Prop :=
  ∃ P : OTMProgram, ∀ α, S α ↔ ∃ H : OTMTranscript M, OTMKleeneT M P α H

/-- Level 1 (`Π₁`): co-OTM-semidecidable sets of ordinals, defined via `OTMKleeneT`. -/
def OTMCoSemiDecidable (M : OrdinalModel) (S : M.Ord → Prop) : Prop :=
  ∃ P : OTMProgram, ∀ α, S α ↔ ¬ ∃ H : OTMTranscript M, OTMKleeneT M P α H

/-- The diagonal self-halting set for an enumeration `enum : M.Ord → OTMProgram`. -/
def HaltsOnSelf (M : OrdinalModel) (enum : M.Ord → OTMProgram) (e : M.Ord) : Prop :=
  ∃ H : OTMTranscript M, OTMKleeneT M (enum e) e H

/-- Prepending an element to a finite tuple `Fin n → A`. -/
def finCons {A : Type} {n : Nat} (a : A) (v : Fin n → A) : Fin (n + 1) → A :=
  fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨k + 1, h⟩ => v ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Dropping the first element of a finite tuple `Fin (n + 1) → A`. -/
def finTail {A : Type} {n : Nat} (v : Fin (n + 1) → A) : Fin n → A :=
  fun i => v ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

/-- Alternating ordinal quantifier block `EvalQ b n R` (`b = true` starts with `∃`,
`b = false` starts with `∀`) defining higher levels of the ordinal Kleene hierarchy. -/
def EvalQ (M : OrdinalModel) : Bool → (n : Nat) → ((Fin n → M.Ord) → Prop) → Prop
  | _, 0, R => R Fin.elim0
  | true, n + 1, R => ∃ β : M.Ord, EvalQ M false n (fun v => R (finCons β v))
  | false, n + 1, R => ∀ β : M.Ord, EvalQ M true n (fun v => R (finCons β v))

/-- Main theorem establishing Koepke's ordinal Kleene T-predicate, its determinism
and Δ₀-absoluteness across ordinal models, the ordinal Kleene hierarchy (complement
closure of decidable sets, embedding into Σ₁ ∩ Π₁, strictness via halting-set
diagonalization, and cumulative alternating quantifier structure), and a genuine
transfinite witness halting strictly past a limit ordinal. -/
theorem main :
    (∀ (M : OrdinalModel) (P : OTMProgram) (α : M.Ord) (H₁ H₂ : OTMTranscript M),
      OTMKleeneT M P α H₁ → OTMKleeneT M P α H₂ →
      H₁.haltTime = H₂.haltTime ∧
      ∀ τ, M.le τ H₁.haltTime →
        H₁.state τ = H₂.state τ ∧
        H₁.head τ = H₂.head τ ∧
        ∀ ξ, H₁.tape τ ξ = H₂.tape τ ξ) ∧
    (∀ (M₁ M₂ : OrdinalModel) (e : OrdinalEmbedding M₁ M₂)
      (P : OTMProgram) (α : M₁.Ord) (H₁ : OTMTranscript M₁) (H₂ : OTMTranscript M₂),
      OTMKleeneT M₁ P α H₁ → OTMKleeneT M₂ P (e.toFun α) H₂ →
      e.toFun H₁.haltTime = H₂.haltTime ∧
      H₁.state H₁.haltTime = H₂.state H₂.haltTime ∧
      e.toFun (H₁.head H₁.haltTime) = H₂.head H₂.haltTime) ∧
    (∀ (M : OrdinalModel),
      (∀ (S : M.Ord → Prop),
        OTMDecidable M S →
          OTMDecidable M (fun α => ¬ S α) ∧
          OTMSemiDecidable M S ∧
          OTMCoSemiDecidable M S) ∧
      (∀ (enum : M.Ord → OTMProgram),
        (∀ P, ∃ e, enum e = P) →
        ¬ OTMDecidable M (HaltsOnSelf M enum)) ∧
      (∀ (b : Bool) (n : Nat) (R : (Fin n → M.Ord) → Prop),
        (EvalQ M b n R ↔ EvalQ M (!b) (n + 1) (fun v => R (finTail v))) ∧
        (EvalQ M (!b) n (fun v => ¬ R v) → ¬ EvalQ M b n R))) ∧
    (∃ (M : OrdinalModel) (lim : M.Ord) (P : OTMProgram) (H : OTMTranscript M),
      M.IsLimit lim ∧ OTMKleeneT M P lim H ∧ M.lt lim H.haltTime ∧ H.head H.haltTime = lim) := by
  sorry

end OMA.S_mo_221628
