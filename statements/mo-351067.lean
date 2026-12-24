import Mathlib.Algebra.Ring.Int.Defs

/-!
# Upper and Lower Bounds for Reidemeister II Moves

Formalizes exact quantitative upper and lower bounds on the number of Reidemeister
type II (`Ω₂`) moves connecting two knot or link diagrams with `c₁` and `c₂` crossings:

1. **Crossing and writhe balance laws** for general Reidemeister move sequences
   (`Ω₁±`, `Ω₂±`, `Ω₃`): exact crossing-count and writhe conservation, the writhe
   lower bound `|w₂ - w₁| ≤ k₁`, and the crossing-difference lower bound
   `|c₂ - c₁| ≤ k₁ + 2 k₂` (sharpening to `|c₂ - c₁| ≤ 2 k₂` under regular isotopy).
2. **Unconditional `Ω₂` lower bound for 2-component links**: since `Ω₁` acts only on
   self-crossings and `Ω₃` preserves the multiset of mixed crossings, every Reidemeister
   sequence preserves the linking number `mp - mn` and mixed-crossing parity, and uses
   at least `|m₂ - m₁| / 2` Reidemeister II moves regardless of how many `Ω₁` or `Ω₃`
   moves are used.
3. **Exact linear upper bound and optimality for `Ω₂` moves on braid words**: any two
   Artin braid diagrams `w₁, w₂` with equal free reduction are connected by an explicit
   sequence of `k` Reidemeister II moves satisfying `2 k + 2 |red(w₁)| = |w₁| + |w₂|`
   (in particular `2 k ≤ c₁ + c₂`), and every `Ω₂`-path preserves free reduction and
   satisfies `|c₁ - c₂| ≤ 2 k`.
4. **Zero-`Ω₂` invariance under `Ω₃` moves**: Artin braid relations and far commutations
   preserve crossing count, writhe, and positivity with zero `Ω₂` moves.
-/

namespace OMA.S_mo_351067

/-- Crossing counts `(pos, neg)` of an oriented knot diagram. -/
structure DiagState where
  pos : Nat
  neg : Nat

/-- Total crossing number `c = pos + neg`. -/
def DiagState.crossings (d : DiagState) : Nat :=
  d.pos + d.neg

/-- Writhe `w = pos - neg` of an oriented knot diagram. -/
def DiagState.writhe (d : DiagState) : Int :=
  (d.pos : Int) - (d.neg : Int)

/-- Elementary Reidemeister move types on an oriented knot diagram. -/
inductive RMove where
  | r1PosAdd : RMove
  | r1PosDel : RMove
  | r1NegAdd : RMove
  | r1NegDel : RMove
  | r2Add : RMove
  | r2Del : RMove
  | r3 : RMove

/-- Single valid Reidemeister transition on crossing counts. -/
inductive RStep : RMove → DiagState → DiagState → Prop where
  | r1PosAdd (d : DiagState) : RStep RMove.r1PosAdd d ⟨d.pos + 1, d.neg⟩
  | r1PosDel (d : DiagState) : RStep RMove.r1PosDel ⟨d.pos + 1, d.neg⟩ d
  | r1NegAdd (d : DiagState) : RStep RMove.r1NegAdd d ⟨d.pos, d.neg + 1⟩
  | r1NegDel (d : DiagState) : RStep RMove.r1NegDel ⟨d.pos, d.neg + 1⟩ d
  | r2Add (d : DiagState) : RStep RMove.r2Add d ⟨d.pos + 1, d.neg + 1⟩
  | r2Del (d : DiagState) : RStep RMove.r2Del ⟨d.pos + 1, d.neg + 1⟩ d
  | r3 (d : DiagState) : RStep RMove.r3 d d

/-- Valid Reidemeister move sequence transforming `d₁` into `d₂`. -/
inductive RSeq : List RMove → DiagState → DiagState → Prop where
  | nil (d : DiagState) : RSeq [] d d
  | cons {m : RMove} {ms : List RMove} {d1 d2 d3 : DiagState} :
      RStep m d1 d2 → RSeq ms d2 d3 → RSeq (m :: ms) d1 d3

/-- Number of `Ω₁` moves in a move list. -/
def countR1 : List RMove → Nat
  | [] => 0
  | RMove.r1PosAdd :: ms => countR1 ms + 1
  | RMove.r1PosDel :: ms => countR1 ms + 1
  | RMove.r1NegAdd :: ms => countR1 ms + 1
  | RMove.r1NegDel :: ms => countR1 ms + 1
  | _ :: ms => countR1 ms

/-- Number of `Ω₂` moves in a move list. -/
def countR2 : List RMove → Nat
  | [] => 0
  | RMove.r2Add :: ms => countR2 ms + 1
  | RMove.r2Del :: ms => countR2 ms + 1
  | _ :: ms => countR2 ms

/-- Crossing counts of a 2-component oriented link diagram, separating self-crossings
from mixed crossings `(mpos, mneg)` between the two components. -/
structure LinkState where
  spos : Nat
  sneg : Nat
  mpos : Nat
  mneg : Nat

/-- Total number of mixed crossings between the two components. -/
def LinkState.mixed (L : LinkState) : Nat :=
  L.mpos + L.mneg

/-- Twice the linking number `2 · lk = mpos - mneg`. -/
def LinkState.twiceLk (L : LinkState) : Int :=
  (L.mpos : Int) - (L.mneg : Int)

/-- Elementary Reidemeister moves on a 2-component link diagram. -/
inductive LinkMove where
  | r1SelfPosAdd : LinkMove
  | r1SelfPosDel : LinkMove
  | r1SelfNegAdd : LinkMove
  | r1SelfNegDel : LinkMove
  | r2SelfAdd : LinkMove
  | r2SelfDel : LinkMove
  | r2MixedAdd : LinkMove
  | r2MixedDel : LinkMove
  | r3 : LinkMove

/-- Single valid Reidemeister transition on a 2-component link diagram. -/
inductive LinkStep : LinkMove → LinkState → LinkState → Prop where
  | r1SelfPosAdd (L : LinkState) :
      LinkStep LinkMove.r1SelfPosAdd L ⟨L.spos + 1, L.sneg, L.mpos, L.mneg⟩
  | r1SelfPosDel (L : LinkState) :
      LinkStep LinkMove.r1SelfPosDel ⟨L.spos + 1, L.sneg, L.mpos, L.mneg⟩ L
  | r1SelfNegAdd (L : LinkState) :
      LinkStep LinkMove.r1SelfNegAdd L ⟨L.spos, L.sneg + 1, L.mpos, L.mneg⟩
  | r1SelfNegDel (L : LinkState) :
      LinkStep LinkMove.r1SelfNegDel ⟨L.spos, L.sneg + 1, L.mpos, L.mneg⟩ L
  | r2SelfAdd (L : LinkState) :
      LinkStep LinkMove.r2SelfAdd L ⟨L.spos + 1, L.sneg + 1, L.mpos, L.mneg⟩
  | r2SelfDel (L : LinkState) :
      LinkStep LinkMove.r2SelfDel ⟨L.spos + 1, L.sneg + 1, L.mpos, L.mneg⟩ L
  | r2MixedAdd (L : LinkState) :
      LinkStep LinkMove.r2MixedAdd L ⟨L.spos, L.sneg, L.mpos + 1, L.mneg + 1⟩
  | r2MixedDel (L : LinkState) :
      LinkStep LinkMove.r2MixedDel ⟨L.spos, L.sneg, L.mpos + 1, L.mneg + 1⟩ L
  | r3 (L : LinkState) :
      LinkStep LinkMove.r3 L L

/-- Valid Reidemeister move sequence on a 2-component link diagram. -/
inductive LinkSeq : List LinkMove → LinkState → LinkState → Prop where
  | nil (L : LinkState) : LinkSeq [] L L
  | cons {m : LinkMove} {ms : List LinkMove} {L1 L2 L3 : LinkState} :
      LinkStep m L1 L2 → LinkSeq ms L2 L3 → LinkSeq (m :: ms) L1 L3

/-- Number of `Ω₂` moves (self or mixed) in a link move list. -/
def countLinkR2 : List LinkMove → Nat
  | [] => 0
  | LinkMove.r2SelfAdd :: ms => countLinkR2 ms + 1
  | LinkMove.r2SelfDel :: ms => countLinkR2 ms + 1
  | LinkMove.r2MixedAdd :: ms => countLinkR2 ms + 1
  | LinkMove.r2MixedDel :: ms => countLinkR2 ms + 1
  | _ :: ms => countLinkR2 ms

/-- A signed Artin braid generator `(i, true) = σᵢ` or `(i, false) = σᵢ⁻¹`. -/
abbrev BraidLetter := Nat × Bool

/-- A braid word representing a closed-braid knot/link diagram with `w.length` crossings. -/
abbrev BraidWord := List BraidLetter

/-- Writhe (exponent sum) of a braid word. -/
def braidWrithe : BraidWord → Int
  | [] => 0
  | (_, true) :: w => braidWrithe w + 1
  | (_, false) :: w => braidWrithe w - 1

/-- Positivity of a braid word (no negative crossings `σᵢ⁻¹`). -/
def IsPositive (w : BraidWord) : Prop :=
  ∀ l : BraidLetter, l ∈ w → l.2 = true

/-- Canonical free reduction of a braid word by cancelling adjacent inverse pairs `σᵢ σᵢ⁻¹`. -/
def freeRed : BraidWord → BraidWord
  | [] => []
  | (i, b) :: w =>
    match freeRed w with
    | (j, c) :: rest => if i = j ∧ b = !c then rest else (i, b) :: (j, c) :: rest
    | [] => [(i, b)]

/-- Single Reidemeister II move on a braid word (inserting or deleting `σᵢ σᵢ⁻¹` or `σᵢ⁻¹ σᵢ`). -/
inductive R2Step : BraidWord → BraidWord → Prop where
  | add (u v : BraidWord) (i : Nat) (b : Bool) :
      R2Step (u ++ v) (u ++ (i, b) :: (i, !b) :: v)
  | del (u v : BraidWord) (i : Nat) (b : Bool) :
      R2Step (u ++ (i, b) :: (i, !b) :: v) (u ++ v)

/-- Sequence of exactly `k` Reidemeister II moves on braid words. -/
inductive R2Path : Nat → BraidWord → BraidWord → Prop where
  | nil (w : BraidWord) : R2Path 0 w w
  | cons {k : Nat} {w1 w2 w3 : BraidWord} :
      R2Step w1 w2 → R2Path k w2 w3 → R2Path (k + 1) w1 w3

/-- Single Reidemeister III (Artin braid or far-commutation) move on a braid word. -/
inductive R3Step : BraidWord → BraidWord → Prop where
  | braid (u v : BraidWord) (i : Nat) (b : Bool) :
      R3Step
        (u ++ (i, b) :: (i + 1, b) :: (i, b) :: v)
        (u ++ (i + 1, b) :: (i, b) :: (i + 1, b) :: v)
  | comm (u v : BraidWord) (i j : Nat) (bi bj : Bool) (hfar : i + 2 ≤ j ∨ j + 2 ≤ i) :
      R3Step (u ++ (i, bi) :: (j, bj) :: v) (u ++ (j, bj) :: (i, bi) :: v)

/-- Sequence of Reidemeister III moves on braid words. -/
inductive R3Path : BraidWord → BraidWord → Prop where
  | nil (w : BraidWord) : R3Path w w
  | cons {w1 w2 w3 : BraidWord} : R3Step w1 w2 → R3Path w2 w3 → R3Path w1 w3

/-- **Main Theorem (Upper and lower bounds for Reidemeister II moves)**:
1. For any Reidemeister sequence `RSeq ms d₁ d₂`, the writhe change is bounded by
   `countR1 ms`, the crossing difference is bounded by `countR1 ms + 2 * countR2 ms`,
   and when `countR1 ms = 0` (regular isotopy), `d₁.writhe = d₂.writhe` and
   `Int.natAbs ((d₂.crossings : Int) - d₁.crossings) ≤ 2 * countR2 ms`.
2. For any 2-component link sequence `LinkSeq ms L₁ L₂`, `L₁.twiceLk = L₂.twiceLk`,
   `L₁.mixed % 2 = L₂.mixed % 2`, and `Int.natAbs ((L₂.mixed : Int) - L₁.mixed) ≤ 2 * countLinkR2 ms`.
3. For any braid words `w₁, w₂` with `freeRed w₁ = freeRed w₂`, there exists `k` and
   `R2Path k w₁ w₂` with `2 * k + 2 * (freeRed w₁).length = w₁.length + w₂.length`
   (in particular `2 * k ≤ w₁.length + w₂.length`); conversely, any `R2Path k w₁ w₂`
   preserves `freeRed` and satisfies `Int.natAbs ((w₂.length : Int) - w₁.length) ≤ 2 * k`.
4. Any `R3Path w₁ w₂` preserves crossing count `length`, `braidWrithe`, and `IsPositive`. -/
theorem main :
    (∀ (ms : List RMove) (d1 d2 : DiagState),
      RSeq ms d1 d2 →
      Int.natAbs (d2.writhe - d1.writhe) ≤ countR1 ms ∧
      Int.natAbs ((d2.crossings : Int) - d1.crossings) ≤ countR1 ms + 2 * countR2 ms ∧
      (countR1 ms = 0 →
        d1.writhe = d2.writhe ∧
        Int.natAbs ((d2.crossings : Int) - d1.crossings) ≤ 2 * countR2 ms)) ∧
    (∀ (ms : List LinkMove) (L1 L2 : LinkState),
      LinkSeq ms L1 L2 →
      L1.twiceLk = L2.twiceLk ∧
      L1.mixed % 2 = L2.mixed % 2 ∧
      Int.natAbs ((L2.mixed : Int) - L1.mixed) ≤ 2 * countLinkR2 ms) ∧
    (∀ (w1 w2 : BraidWord),
      (freeRed w1 = freeRed w2 →
        ∃ k : Nat, R2Path k w1 w2 ∧
          2 * k + 2 * (freeRed w1).length = w1.length + w2.length) ∧
      (∀ k : Nat, R2Path k w1 w2 →
        freeRed w1 = freeRed w2 ∧
        Int.natAbs ((w2.length : Int) - w1.length) ≤ 2 * k)) ∧
    (∀ (w1 w2 : BraidWord),
      R3Path w1 w2 →
      w1.length = w2.length ∧
      braidWrithe w1 = braidWrithe w2 ∧
      (IsPositive w1 ↔ IsPositive w2)) := by
  sorry

end OMA.S_mo_351067
