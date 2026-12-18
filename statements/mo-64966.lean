import Mathlib

/-!
# Is there a chess position equivalent to the Collatz conjecture?

Source: https://mathoverflow.net/questions/64966
Credit: @mbilenko03

## Problem statement (from the source)

Suppose we have an infinite board with a finite number of chess pieces. The question is whether
white can checkmate black (without the after 50 moves it is a draw rule). Can you give an explicit
position of which you can prove that white can checkmate black if and only if the Collatz
conjecture is true?

The author (`domotorp`) further outlines the intended construction:
1. Design a position for every positive integer `n` that checks the parity of `n` and transitions
   to `n / 2` (if `n` is even) or `3 * n + 1` (if `n` is odd).
2. Devise an initial mechanism (analogous to mate-in-`ω` positions on the infinite board) letting
   Black choose the starting positive integer `n`.

## Formalization notes

* **Avoiding the classical excluded-middle trap:** As Kevin Buzzard noted in the MathOverflow
  comments (prompting the author to edit the question to ask for an *explicit* position of which
  one can *prove* the equivalence), a bare classical existential
  `∃ P, ValidPosition P ∧ (WhiteCanCheckmate P ↔ CollatzConjecture)` is trivially provable in
  classical logic via `Classical.em CollatzConjecture` (picking a mate-in-1 position if Collatz
  holds and King-vs-King if it fails).
* **Faithful non-trivial formalization:** Following the author's exact two-part specification
  (including the author's comment allowing the configuration to translate rigidly across the
  infinite board), `main` asks for a valid finite starting position `P₀` and a family of valid
  finite positions `enc : ℕ → Position` (for `n ≥ 1`), lying in pairwise distinct translation
  classes on `ℤ × ℤ`, such that:
  1. From `P₀`, White can force either checkmate or entry into some translation class `[enc n]`
     (`n ≥ 1`), while for every `n ≥ 1`, Black can avoid checkmate prior to entering `[enc n]`.
  2. From `enc 1`, White can force checkmate.
  3. For every `n ≥ 2`, from `enc n`, White can force (in at least one move) either checkmate or
     entry into `[enc (collatzStep n)]` without first entering `[enc m]` for any other `m ≥ 1`,
     while Black can avoid checkmate prior to entering `[enc (collatzStep n)]`.
  This condition directly implies `WhiteCanCheckmate P₀ ↔ CollatzConjecture` without any
  assumption on the Collatz conjecture, and cannot be bypassed by `Classical.em`.
* **Rules of infinite chess:** Standard conventions for chess on the edgeless board `ℤ × ℤ` with
  finitely many pieces (Brumleve–Hamkins–Schlicht 2012; Evans–Hamkins 2014): K, Q, R, B, N move
  as usual on `ℤ × ℤ`; White pawns step `(0, +1)` to an empty square and capture `(±1, +1)`;
  Black pawns step `(0, -1)` to an empty square and capture `(±1, -1)`; no pawn double-step,
  en passant, pawn promotion, castling, 50-move rule, or repetition draw rule. A valid position
  has finitely many pieces, exactly one king of each colour, and the non-moving side is not in
  check.
-/

namespace OMA.S_mo_64966

inductive Color where
  | white
  | black
  deriving DecidableEq

def Color.other : Color → Color
  | .white => .black
  | .black => .white

inductive Kind where
  | king
  | queen
  | rook
  | bishop
  | knight
  | pawn
  deriving DecidableEq

structure Piece where
  color : Color
  kind : Kind
  deriving DecidableEq

abbrev Square := ℤ × ℤ

abbrev Board := Square → Option Piece

def fileDist (a c : Square) : ℕ := (a.1 - c.1).natAbs

def rankDist (a c : Square) : ℕ := (a.2 - c.2).natAbs

def forward : Color → ℤ
  | .white => 1
  | .black => -1

/-- `m` lies strictly between `a` and `c` on a common rank, file, or diagonal. -/
def Between (a m c : Square) : Prop :=
  ∃ dx dy k n : ℤ, dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1 ∧ 0 < k ∧ k < n ∧
    m.1 = a.1 + k * dx ∧ m.2 = a.2 + k * dy ∧
    c.1 = a.1 + n * dx ∧ c.2 = a.2 + n * dy

/-- No piece stands strictly between `a` and `c`. -/
def Clear (b : Board) (a c : Square) : Prop :=
  ∀ m, Between a m c → b m = none

def RookLine (a c : Square) : Prop :=
  a ≠ c ∧ (a.1 = c.1 ∨ a.2 = c.2)

def BishopLine (a c : Square) : Prop :=
  a ≠ c ∧ fileDist a c = rankDist a c

def KnightJump (a c : Square) : Prop :=
  (fileDist a c = 1 ∧ rankDist a c = 2) ∨ (fileDist a c = 2 ∧ rankDist a c = 1)

def KingStep (a c : Square) : Prop :=
  a ≠ c ∧ fileDist a c ≤ 1 ∧ rankDist a c ≤ 1

/-- `c` is diagonally one step in front of `a` for a pawn of colour `col`. -/
def PawnDiagonal (col : Color) (a c : Square) : Prop :=
  fileDist a c = 1 ∧ c.2 = a.2 + forward col

/-- The piece `pc` standing on `a` attacks the square `c`. -/
def Reaches (b : Board) (pc : Piece) (a c : Square) : Prop :=
  match pc.kind with
  | .king => KingStep a c
  | .queen => (RookLine a c ∨ BishopLine a c) ∧ Clear b a c
  | .rook => RookLine a c ∧ Clear b a c
  | .bishop => BishopLine a c ∧ Clear b a c
  | .knight => KnightJump a c
  | .pawn => PawnDiagonal pc.color a c

/-- The square `c` is attacked by some piece of colour `attacker`. -/
def Attacked (b : Board) (attacker : Color) (c : Square) : Prop :=
  ∃ a pc, b a = some pc ∧ pc.color = attacker ∧ Reaches b pc a c

/-- The king of colour `col` is in check. -/
def InCheck (b : Board) (col : Color) : Prop :=
  ∃ k, b k = some ⟨col, .king⟩ ∧ Attacked b col.other k

structure Position where
  board : Board
  turn : Color

structure Move where
  src : Square
  dst : Square

/-- Pawn move on the edgeless board `ℤ × ℤ`: one square forward to an empty square, or one
square diagonally forward capturing an opponent's piece. -/
def PawnMove (p : Position) (m : Move) : Prop :=
  (m.dst.1 = m.src.1 ∧ m.dst.2 = m.src.2 + forward p.turn ∧ p.board m.dst = none) ∨
  (PawnDiagonal p.turn m.src m.dst ∧
    ∃ q, p.board m.dst = some q ∧ q.color = p.turn.other)

/-- The move obeys piece-movement rules without yet checking king safety. -/
def PseudoLegal (p : Position) (m : Move) : Prop :=
  ∃ pc, p.board m.src = some pc ∧ pc.color = p.turn ∧
    (∀ q, p.board m.dst = some q → q.color ≠ p.turn) ∧
    (if pc.kind = .pawn then PawnMove p m else Reaches p.board pc m.src m.dst)

/-- The position resulting from applying move `m` to `p`. -/
def play (p : Position) (m : Move) : Position where
  board := Function.update (Function.update p.board m.src none) m.dst (p.board m.src)
  turn := p.turn.other

/-- A legal move obeys movement rules and does not leave the moving player's king in check. -/
def Legal (p : Position) (m : Move) : Prop :=
  PseudoLegal p m ∧ ¬ InCheck (play p m).board p.turn

/-- A valid finite position on the infinite board: finitely many pieces, exactly one king of
each colour, and the non-moving player is not in check. -/
def ValidPosition (p : Position) : Prop :=
  {s : Square | p.board s ≠ none}.Finite ∧
  (∃! k, p.board k = some ⟨.white, .king⟩) ∧
  (∃! k, p.board k = some ⟨.black, .king⟩) ∧
  ¬ InCheck p.board p.turn.other

/-- The player to move is checkmated. -/
def Checkmate (p : Position) : Prop :=
  InCheck p.board p.turn ∧ ¬ ∃ m, Legal p m

/-- Rigid translation of a position by vector `v ∈ ℤ × ℤ`. -/
def translate (v : ℤ × ℤ) (p : Position) : Position where
  board s := p.board (s.1 - v.1, s.2 - v.2)
  turn := p.turn

/-- Equivalence class of positions differing from `p` by a rigid board translation. -/
def TransClass (p : Position) : Set Position :=
  {q | ∃ v : ℤ × ℤ, q = translate v p}

/-- White has a winning strategy from `p` to force checkmate in finitely many moves (without
50-move or repetition draw rules). -/
inductive WhiteCanCheckmate : Position → Prop where
  | mate {p : Position} : p.turn = .black → Checkmate p → WhiteCanCheckmate p
  | whiteMove {p : Position} (m : Move) : p.turn = .white → Legal p m →
      WhiteCanCheckmate (play p m) → WhiteCanCheckmate p
  | blackMove {p : Position} : p.turn = .black →
      (∃ m, Legal p m) →
      (∀ m, Legal p m → WhiteCanCheckmate (play p m)) → WhiteCanCheckmate p

/-- White has a strategy from `p` ensuring that every play reaches either `Target` or a
checkmate of Black, without visiting `Avoid` strictly before doing so. -/
inductive WhiteCanReachFrom (Target Avoid : Set Position) : Position → Prop where
  | hit {p : Position} : p ∈ Target → WhiteCanReachFrom Target Avoid p
  | mate {p : Position} : p.turn = .black → Checkmate p → WhiteCanReachFrom Target Avoid p
  | whiteMove {p : Position} (m : Move) : p ∉ Avoid → p.turn = .white → Legal p m →
      WhiteCanReachFrom Target Avoid (play p m) → WhiteCanReachFrom Target Avoid p
  | blackMove {p : Position} : p ∉ Avoid → p.turn = .black →
      (∃ m, Legal p m) →
      (∀ m, Legal p m → WhiteCanReachFrom Target Avoid (play p m)) →
      WhiteCanReachFrom Target Avoid p

/-- White has a strategy from `p` forcing (in at least one move) either entry into `Target` or
a checkmate of Black, without visiting `Avoid` before reaching `Target`. -/
def WhiteCanForceStep (Target Avoid : Set Position) (p : Position) : Prop :=
  (p.turn = .white ∧ ∃ m, Legal p m ∧ WhiteCanReachFrom Target Avoid (play p m)) ∨
  (p.turn = .black ∧ (Checkmate p ∨
    ((∃ m, Legal p m) ∧ ∀ m, Legal p m → WhiteCanReachFrom Target Avoid (play p m))))

/-- Black has a strategy from `p` ensuring that Black is never checkmated prior to entering
`Target` (requiring at least one move from `p`), expressed via a Black-closed safety set `S`. -/
def BlackCanAvoidMateBefore (Target : Set Position) (p : Position) : Prop :=
  ∃ S : Set Position, p ∈ S ∧
    ∀ q ∈ S, ¬ (q.turn = .black ∧ Checkmate q) ∧
      (q.turn = .white → ∀ m, Legal q m → play q m ∈ Target ∨ play q m ∈ S) ∧
      (q.turn = .black → (∃ m, Legal q m) → ∃ m, Legal q m ∧ (play q m ∈ Target ∨ play q m ∈ S))

/-- The Collatz step function on natural numbers. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- There exists a valid finite starting position `P₀` on the infinite chessboard and a family of
valid finite positions `enc n` (`n ≥ 1`), in pairwise distinct translation classes, forming a
chess Collatz automaton: Black chooses `n ≥ 1` from `P₀`, `enc 1` is winning for White, and each
`enc n` (`n ≥ 2`) forces transition to the translation class of `enc (collatzStep n)` without
passing through any other `enc m`. In particular, `WhiteCanCheckmate P₀` holds if and only if
the Collatz conjecture is true. -/
theorem main :
    ∃ (P₀ : Position) (enc : ℕ → Position),
      ValidPosition P₀ ∧
      (∀ n, 1 ≤ n → ValidPosition (enc n)) ∧
      (∀ m n, 1 ≤ m → 1 ≤ n → m ≠ n → Disjoint (TransClass (enc m)) (TransClass (enc n))) ∧
      WhiteCanForceStep (⋃ n ≥ 1, TransClass (enc n)) ∅ P₀ ∧
      (∀ n, 1 ≤ n → BlackCanAvoidMateBefore (TransClass (enc n)) P₀) ∧
      WhiteCanCheckmate (enc 1) ∧
      (∀ n, 2 ≤ n →
        WhiteCanForceStep (TransClass (enc (collatzStep n)))
          (⋃ (m ≥ 1) (_ : m ≠ collatzStep n), TransClass (enc m)) (enc n) ∧
        BlackCanAvoidMateBefore (TransClass (enc (collatzStep n))) (enc n)) := by
  sorry

end OMA.S_mo_64966
