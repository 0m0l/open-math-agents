import Mathlib

/-!
# Does the Angel have to be really smart?

Source: https://mathoverflow.net/questions/361935
Credit: Ville Salo, MathOverflow question 361935.

The post asks two precise yes/no questions about the 2-angel, and does not claim they have the same answer.
Both are stated below. The informal follow-up "what is the complexity?" is the same pair of questions:
the post gives no conjectured class other than polynomial time.

Reading fixed in this file, each one forced by the post rather than chosen for convenience:

* Power 2, and the angel must change squares. The post writes the landing constraint as Chebyshev
  distance at most 2. Distance 0 is excluded: the post also forbids the devil from eating the occupied
  square, so a stay would be a perpetual legal move and the 1-angel would win, contradicting the angel
  problem the post is about (a chess king move lands on a different square; Wikipedia: "a different empty
  square"). Intermediate squares may be eaten; only the landing square matters.

* The angel moves first from the empty board at the origin. The post does not name the player who opens;
  it defines the angel move first. Angel-first also makes the 0-box finitary game non-vacuous.

* List encoding, infinite board. A word is `w0 3 w1 3 ... 3 wn`, each `wi` of the form `{0,1}* 2 {0,1}*`.
  `w0` is the angel, and the later words are the eaten squares (the support), each once, in any order.
  Binary is the shortest bit string, with no leading zeros. The grammar has no sign symbol, so each
  integer is the usual bijection with a natural number: `ofNat n` maps to `2n` and `negSucc n` maps to
  `2n+1`. Any other poly-time sign convention gives the same FP predicate.

* FP is Mathlib polynomial-time multi-stack Turing computation (`Turing.TM2ComputableInPolyTime`),
  i.e. a function in FP. Time is polynomial in the length of the input word. The machine outputs the
  list encoding of the successor state (same eaten set, angel on the landing square) whenever that
  landing is legal. A winning strategy is only required to be legal on positions that actually arise;
  trapped positions have no legal state to output.

* Finitary game. For each natural number `n`, the board is the box of Chebyshev radius `n`. The devil
  eats a square in the box, other than the angel. The angel wins by landing outside the box. One
  polynomial-time function, uniform in `n`, must force an exit against every devil. The input is the
  explicit board: the `(2n+1)^2` eaten-bits in row-major order, then `3`, then the angel coordinates
  in the same binary-pair encoding. That is the 0-1 board Timothy Chow named and the poster confirmed,
  plus the angel coordinates the board bits do not record. An exit is output as `2` followed by the
  landing square; a move that stays inside is output as the explicit encoding of the successor.
-/

namespace OMA.S_mo_361935

inductive Glyph where
  | zero
  | one
  | coordSep
  | wordSep
deriving DecidableEq

abbrev Square : Type := ℤ × ℤ

def dist (a b : Square) : ℕ :=
  max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2))

def natOfInt : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

def bitsAux (n : ℕ) (acc : List Glyph) : List Glyph :=
  if h : n = 0 then
    acc
  else
    bitsAux (n / 2) ((if n % 2 = 0 then Glyph.zero else Glyph.one) :: acc)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def bits (n : ℕ) : List Glyph :=
  if n = 0 then [] else bitsAux n []

def encodeSquare (p : Square) : List Glyph :=
  bits (natOfInt p.1) ++ [Glyph.coordSep] ++ bits (natOfInt p.2)

def encodeOrdered (angel : Square) (order : List Square) : List Glyph :=
  encodeSquare angel ++ order.flatMap fun q => Glyph.wordSep :: encodeSquare q

structure Position where
  eaten : Finset Square
  angel : Square
  safe : angel ∉ eaten

def initial : Position where
  eaten := ∅
  angel := (0, 0)
  safe := by simp

abbrev legalLanding (pos : Position) (p : Square) : Prop :=
  0 < dist pos.angel p ∧ dist pos.angel p ≤ 2 ∧ p ∉ pos.eaten

def moveAngel (pos : Position) (p : Square) (hp : p ∉ pos.eaten) : Position where
  eaten := pos.eaten
  angel := p
  safe := hp

def eat (pos : Position) (q : Square) (hq : q ≠ pos.angel) : Position where
  eaten := insert q pos.eaten
  angel := pos.angel
  safe := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with hmem | hmem
    · exact hq hmem.symm
    · exact pos.safe hmem

def ValidListing (eaten : Finset Square) (order : List Square) : Prop :=
  order.Nodup ∧ ∀ q : Square, q ∈ order ↔ q ∈ eaten

def Represents (w : List Glyph) (pos : Position) : Prop :=
  ∃ order : List Square, ValidListing pos.eaten order ∧ w = encodeOrdered pos.angel order

inductive Player where
  | angel
  | devil

inductive Reachable (σ : Position → Square) : Player → Position → Prop where
  | start : Reachable σ .angel initial
  | angelMoves {pos : Position} (h : Reachable σ .angel pos) (hl : legalLanding pos (σ pos)) :
      Reachable σ .devil (moveAngel pos (σ pos) hl.2.2)
  | devilEats {pos : Position} {q : Square} (h : Reachable σ .devil pos) (hq : q ≠ pos.angel) :
      Reachable σ .angel (eat pos q hq)

def IsWinning (σ : Position → Square) : Prop :=
  ∀ pos : Position, Reachable σ .angel pos → legalLanding pos (σ pos)

def Agrees (σ : Position → Square) (f : List Glyph → List Glyph) : Prop :=
  ∀ (pos : Position) (w : List Glyph), Represents w pos →
    ∀ hl : legalLanding pos (σ pos),
      Represents (f w) (moveAngel pos (σ pos) hl.2.2)

def TuringInFP (f : List Glyph → List Glyph) : Prop :=
  Nonempty
    (Turing.TM2ComputableInPolyTime (fun w : List Glyph => w) (fun w : List Glyph => w) f)

abbrev InBox (n : ℕ) (p : Square) : Prop :=
  dist (0, 0) p ≤ n

abbrev Exits (n : ℕ) (p : Square) : Prop :=
  n < dist (0, 0) p

structure FinPos (n : ℕ) where
  eaten : Finset Square
  angel : Square
  angel_in : InBox n angel
  eaten_in : ∀ q : Square, q ∈ eaten → InBox n q
  safe : angel ∉ eaten

def finInitial (n : ℕ) : FinPos n where
  eaten := ∅
  angel := (0, 0)
  angel_in := by
    show InBox n (0, 0)
    simp [dist, InBox]
  eaten_in := by
    intro q hq
    simp at hq
  safe := by simp

abbrev legalFin (n : ℕ) (pos : FinPos n) (p : Square) : Prop :=
  0 < dist pos.angel p ∧ dist pos.angel p ≤ 2 ∧ (Exits n p ∨ p ∉ pos.eaten)

def moveFin (n : ℕ) (pos : FinPos n) (p : Square) (hl : legalFin n pos p) (he : ¬ Exits n p) :
    FinPos n where
  eaten := pos.eaten
  angel := p
  angel_in := not_lt.mp he
  eaten_in := pos.eaten_in
  safe := by
    cases hl.2.2 with
    | inl h => exact absurd h he
    | inr h => exact h

def eatFin (n : ℕ) (pos : FinPos n) (q : Square) (hq : q ≠ pos.angel) (hin : InBox n q) :
    FinPos n where
  eaten := insert q pos.eaten
  angel := pos.angel
  angel_in := pos.angel_in
  eaten_in := by
    intro r hr
    rcases Finset.mem_insert.mp hr with hr | hr
    · subst hr
      exact hin
    · exact pos.eaten_in r hr
  safe := by
    intro hr
    rcases Finset.mem_insert.mp hr with hr | hr
    · exact hq hr.symm
    · exact pos.safe hr

def side (n : ℕ) : ℕ :=
  2 * n + 1

def cell (n xShift yShift : ℕ) : Square :=
  ((xShift : ℤ) - (n : ℤ), (yShift : ℤ) - (n : ℤ))

def gridBits (n : ℕ) (eaten : Finset Square) : List Glyph :=
  ((List.range (side n)).flatMap fun yShift =>
    (List.range (side n)).map fun xShift =>
      if cell n xShift yShift ∈ eaten then Glyph.one else Glyph.zero)

def encodeFin (n : ℕ) (pos : FinPos n) : List Glyph :=
  gridBits n pos.eaten ++ Glyph.wordSep :: encodeSquare pos.angel

def encodeOutcome (n : ℕ) (pos : FinPos n) (p : Square) (hl : legalFin n pos p) : List Glyph :=
  if he : Exits n p then
    Glyph.coordSep :: encodeSquare p
  else
    encodeFin n (moveFin n pos p hl he)

inductive AngelReply (n : ℕ) where
  | exit
  | stay (pos : FinPos n)
  | illegal

def reply (n : ℕ) (σ : FinPos n → Square) (pos : FinPos n) : AngelReply n :=
  let p : Square := σ pos
  if hl : legalFin n pos p then
    if he : Exits n p then
      .exit
    else
      .stay (moveFin n pos p hl he)
  else
    .illegal

inductive Status (n : ℕ) where
  | inside (pos : FinPos n)
  | exited
  | stuck

def round (n : ℕ) (σ : FinPos n → Square) (s : Status n) (q : Square) : Status n :=
  match s with
  | .exited => .exited
  | .stuck => .stuck
  | .inside pos =>
      match reply n σ pos with
      | .exit => .exited
      | .illegal => .stuck
      | .stay posA =>
          if hq : q ≠ posA.angel ∧ InBox n q then
            .inside (eatFin n posA q hq.1 hq.2)
          else
            .stuck

def devilWasLegal (n : ℕ) (σ : FinPos n → Square) (s : Status n) (q : Square) : Prop :=
  match s with
  | .exited => True
  | .stuck => True
  | .inside pos =>
      match reply n σ pos with
      | .exit => True
      | .illegal => True
      | .stay posA => q ≠ posA.angel ∧ InBox n q

def play (n : ℕ) (σ : FinPos n → Square) (d : ℕ → Square) : ℕ → Status n
  | 0 => .inside (finInitial n)
  | t + 1 => round n σ (play n σ d t) (d t)

def AlwaysLegal (n : ℕ) (σ : FinPos n → Square) (d : ℕ → Square) : Prop :=
  ∀ t : ℕ, devilWasLegal n σ (play n σ d t) (d t)

def ForcesExit (n : ℕ) (σ : FinPos n → Square) : Prop :=
  ∀ d : ℕ → Square, AlwaysLegal n σ d → ∃ T : ℕ, play n σ d T = Status.exited

def AgreesFin (σ : (n : ℕ) → FinPos n → Square) (f : List Glyph → List Glyph) : Prop :=
  ∀ (n : ℕ) (pos : FinPos n) (hl : legalFin n pos (σ n pos)),
    f (encodeFin n pos) = encodeOutcome n pos (σ n pos) hl

theorem main :
    (∃ σ : Position → Square,
      IsWinning σ ∧ ∃ f : List Glyph → List Glyph, TuringInFP f ∧ Agrees σ f) ∧
    (∃ σ : (n : ℕ) → FinPos n → Square,
      (∀ n : ℕ, ForcesExit n (σ n)) ∧
        ∃ f : List Glyph → List Glyph, TuringInFP f ∧ AgreesFin σ f) := by
  sorry

end OMA.S_mo_361935
