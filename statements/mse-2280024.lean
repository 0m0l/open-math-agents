import Mathlib

open Set
open scoped BigOperators Matrix

namespace OMA.S_mse_2280024

/-!
# Optimal play in two-player Go Fish

The game uses 52 distinct cards with four suits at each of thirteen ranks. A
designated seat starts. A player must hold the rank requested. The deal is
uniform and private, with seven cards per seat. The ordered stock is hidden.
Books and transfers are public. A draw that matches the requested rank is
shown and grants another turn. Other draws after failed requests pass the
turn, even when the draw completes a book. A player whose turn begins with an
empty hand draws and then continues. The game runs until all thirteen books
are claimed. The seat with more books wins.
-/

abbrev Rank := Fin 13
abbrev Card := Rank × Fin 4
abbrev Deck := Fin 52 ≃ Card

inductive Zone where
  | stock
  | hand (player : Bool)
  | book (player : Bool)
  deriving DecidableEq, Fintype

structure Board where
  location : Card → Zone
  turn : Bool
  deriving Fintype

def zoneCards (b : Board) (z : Zone) : Finset Card :=
  Finset.univ.filter fun c => b.location c = z

def completeRank (b : Board) (p : Bool) (r : Rank) : Prop :=
  ∀ s : Fin 4, b.location (r, s) = .hand p

instance (b : Board) (p : Bool) (r : Rank) : Decidable (completeRank b p r) :=
  inferInstanceAs (Decidable (∀ s : Fin 4, b.location (r, s) = .hand p))

/-- Move each complete rank to its owner's public books. -/
def bank (b : Board) : Board :=
  { b with location := fun c => match b.location c with
      | .hand p => if completeRank b p c.1 then .book p else .hand p
      | z => z }

def transfer (b : Board) (r : Rank) : Board :=
  bank { b with location := fun c =>
    if c.1 = r ∧ b.location c = .hand (!b.turn) then .hand b.turn else b.location c }

def takeStock (b : Board) (c : Card) (keepTurn : Bool) : Board :=
  bank { location := fun a => if a = c then .hand b.turn else b.location a
         turn := if keepTurn then b.turn else !b.turn }

/-- Deal seven cards to each seat and put the other 38 cards in the stock. -/
def initial (d : Deck) (starter : Bool) : Board :=
  bank { location := fun c =>
      if (d.symm c).val < 7 then .hand false
      else if (d.symm c).val < 14 then .hand true else .stock
         turn := starter }

/-- A bound on the remaining number of transfers and stock draws. -/
def potential (b : Board) : ℕ :=
  53 * (zoneCards b .stock).card + (zoneCards b (.hand (!b.turn))).card

/-- Draw the first card still in the stock in the fixed shuffled order. -/
def nextStock (b : Board) (d : Deck) : Option Card :=
  (List.ofFn d).find? fun c => b.location c == .stock

def canAsk (b : Board) (r : Rank) : Prop :=
  ∃ c : Card, c.1 = r ∧ b.location c = .hand b.turn

def hasAnswer (b : Board) (r : Rank) : Prop :=
  ∃ c : Card, c.1 = r ∧ b.location c = .hand (!b.turn)

instance (b : Board) (r : Rank) : Decidable (canAsk b r) := inferInstanceAs
  (Decidable (∃ c : Card, c.1 = r ∧ b.location c = .hand b.turn))

instance (b : Board) (r : Rank) : Decidable (hasAnswer b r) := inferInstanceAs
  (Decidable (∃ c : Card, c.1 = r ∧ b.location c = .hand (!b.turn)))

def hasRank (hand : Finset Card) (r : Rank) : Prop :=
  ∃ c : Card, c.1 = r ∧ c ∈ hand

instance (hand : Finset Card) (r : Rank) : Decidable (hasRank hand r) :=
  inferInstanceAs (Decidable (∃ c : Card, c.1 = r ∧ c ∈ hand))

/-- Try the requested rank, with the least held rank as a default. -/
def requestFromHand (hand : Finset Card) (r : Rank) : Option Rank :=
  if hasRank hand r then some r else (List.finRange 13).find? fun a => decide (hasRank hand a)

def requestRank (b : Board) (r : Rank) : Option Rank :=
  requestFromHand (zoneCards b (.hand b.turn)) r

/-- A successful request transfers all opposing cards of that rank and retains the turn.
An empty hand forces a draw and retains the turn. A failed request draws and retains
the turn exactly when the drawn rank matches. Banking an off-rank draw does not
override the turn change. -/
def step (b : Board) (d : Deck) (r : Rank) : Option Board :=
  match requestRank b r with
  | none => (nextStock b d).map fun c => takeStock b c true
  | some a => if hasAnswer b a then some (transfer b a)
              else (nextStock b d).map fun c => takeStock b c (c.1 == a)

def bookClosed (b : Board) : Prop :=
  ∀ r s p, b.location (r, s) = .book p → ∀ t, b.location (r, t) = .book p

def normalized (b : Board) : Prop := ∀ p r, ¬ completeRank b p r

/-- A player's observation includes their own hand, the public action and books,
and any draw seen by that player. -/
structure Seen where
  actor : Bool
  request : Option Rank
  transfer : Finset Card
  draw : Option Card
  own : Finset Card
  books₀ : Finset Card
  books₁ : Finset Card
  deriving DecidableEq

abbrev SeenData := Bool × Option Rank × Finset Card × Option Card × Finset Card ×
  Finset Card × Finset Card

instance : Fintype Seen := Fintype.ofEquiv SeenData
  { toFun := fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩
    invFun := fun s => ⟨s.actor, s.request, s.transfer, s.draw, s.own, s.books₀, s.books₁⟩
    left_inv := by rintro ⟨a, b, c, d, e, f, g⟩; rfl
    right_inv := by rintro ⟨a, b, c, d, e, f, g⟩; rfl }

/-- The initial observation followed by the observations from each transition. -/
abbrev Transcript := Fin 2810 → Option Seen
abbrev Policy := Transcript → Rank

structure Session where
  board : Board
  history : Bool → Transcript

def observe (b : Board) (p actor : Bool) (r : Option Rank) (handed : Finset Card)
    (draw : Option Card) : Seen :=
  ⟨actor, r, handed, draw, zoneCards b (.hand p), zoneCards b (.book false),
    zoneCards b (.book true)⟩

def newSession (d : Deck) (p : Bool) : Session :=
  let b := initial d p
  ⟨b, fun q => Function.update (fun _ => none) (0 : Fin 2810)
    (some (observe b q p none ∅ none))⟩

/-- Append one event to each player's private transcript. A matching draw is public. -/
def follow (d : Deck) (policy : Bool → Policy) (i : ℕ) (s : Session) : Option Session :=
  let b := s.board
  let desired := policy b.turn (s.history b.turn)
  (step b d desired).map fun b' =>
    let r := requestRank b desired
    let handed := match r with
      | none => ∅
      | some a => (zoneCards b (.hand (!b.turn))).filter fun c => c.1 = a
    let drawn := if handed.Nonempty then none else nextStock b d
    ⟨b', fun q => if h : i < 2810 then Function.update (s.history q) ⟨i, h⟩
      (some (observe b' q b.turn r handed
        (drawn.filter fun c => q == b.turn || r == some c.1))) else s.history q⟩

def play (d : Deck) (policy : Bool → Policy) : ℕ → ℕ → Session → Session
  | 0, _, s => s
  | n + 1, i, s => match follow d policy i s with
    | none => s
    | some t => play d policy n (i + 1) t

def score (b : Board) (p : Bool) : ℕ := (zoneCards b (.book p)).card / 4

def payoff (d : Deck) (starter : Bool) (p₀ p₁ : Policy) : ℤ :=
  let policy : Bool → Policy := fun p => if p then p₁ else p₀
  let b := (play d policy 2809 1 (newSession d starter)).board
  if score b false > score b true then 1 else if score b false < score b true then -1 else 0

/-- The expected win/loss payoff for each pair of policies under a uniform shuffle. -/
def payoffMatrix (starter : Bool) : Matrix Policy Policy ℚ :=
  fun p q => (∑ d : Deck, (payoff d starter p q : ℚ)) / (Fintype.card Deck : ℚ)

namespace Certificate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def feasible (A : Matrix κ ι ℝ) (rhs : κ → ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, A i ⬝ᵥ x ≤ rhs i}

variable [DecidableEq ι] [DecidableEq κ]

/-- Zero out the constraints outside the chosen set of active rows. -/
def chosenRows (A : Matrix κ ι ℚ) (J : Finset κ) : Matrix κ ι ℚ :=
  fun i j => if i ∈ J then A i j else 0

def chosenRhs (rhs : κ → ℚ) (J : Finset κ) : κ → ℚ :=
  fun i => if i ∈ J then rhs i else 0

def gram (A : Matrix κ ι ℚ) (J : Finset κ) : Matrix ι ι ℚ :=
  (chosenRows A J)ᵀ * chosenRows A J

/-- Solve the selected active equations by Cramer's rule on their Gram matrix. -/
def candidate (A : Matrix κ ι ℚ) (rhs : κ → ℚ) (J : Finset κ) : ι → ℚ :=
  (gram A J).det⁻¹ • (gram A J).cramer ((chosenRows A J)ᵀ *ᵥ chosenRhs rhs J)

def realVec {α : Type*} (v : α → ℚ) : α → ℝ := fun a => v a

/-- Retain nonsingular candidates that satisfy every inequality. -/
def feasibleKeys (A : Matrix κ ι ℚ) (rhs : κ → ℚ) : Finset (Finset κ) :=
  Finset.univ.filter fun J => (gram A J).det ≠ 0 ∧ ∀ i, A i ⬝ᵥ candidate A rhs J ≤ rhs i

/-- Retain feasible candidates with the greatest objective coordinate. -/
def bestKeys (A : Matrix κ ι ℚ) (rhs : κ → ℚ) (obj : ι) : Finset (Finset κ) :=
  (feasibleKeys A rhs).filter fun J =>
    ∀ K ∈ feasibleKeys A rhs, candidate A rhs K obj ≤ candidate A rhs J obj

abbrev Constraint (m n : Type*) := m ⊕ (n ⊕ Fin 4)

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Encode nonnegative weights, bounds on the payoff, a weight sum of one,
and a guaranteed payoff against every pure opposing policy. -/
def gameRows (A : Matrix m n ℚ) : Matrix (Constraint m n) (Option m) ℚ
  | .inl i, o => if o = some i then -1 else 0
  | .inr (.inl _), none => 1
  | .inr (.inl j), some i => -A i j
  | .inr (.inr k), o =>
    if k = 0 then (if o.isSome then 1 else 0)
    else if k = 1 then (if o.isSome then -1 else 0)
    else if k = 2 then (if o.isNone then 1 else 0)
    else (if o.isNone then -1 else 0)

def gameRhs : Constraint m n → ℚ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr k) => if k = 1 then -1 else 1

def columnPayoff (A : Matrix m n ℚ) (p : m → ℝ) (j : n) : ℝ :=
  ∑ i, p i * (A i j : ℝ)

def gameFeasible (A : Matrix m n ℚ) : Set (Option m → ℝ) :=
  feasible ((gameRows A).map (Rat.castHom ℝ)) (realVec gameRhs)

def atGuarantee (p : m → ℝ) (v : ℝ) : Option m → ℝ
  | none => v
  | some i => p i

def gameBestKeys (A : Matrix m n ℚ) : Finset (Finset (Constraint m n)) :=
  bestKeys (gameRows A) gameRhs none

def valueAt (A : Matrix m n ℚ) (J : Finset (Constraint m n)) : ℚ :=
  candidate (gameRows A) gameRhs J none

def policyAt (A : Matrix m n ℚ) (J : Finset (Constraint m n)) (i : m) : ℚ :=
  candidate (gameRows A) gameRhs J (some i)

/-- All optimal keys have the same objective. Averaging gives a single rational value. -/
def certifiedValue (A : Matrix m n ℚ) : ℚ :=
  (∑ J ∈ gameBestKeys A, valueAt A J) / (gameBestKeys A).card

def expectedPayoff (A : Matrix m n ℚ) (p : m → ℝ) (q : n → ℝ) : ℝ :=
  ∑ j, q j * columnPayoff A p j

end Certificate

/-- Use seat zero's payoff to optimize that seat and its negative transpose
to optimize seat one. -/
def seatGame (starter seat : Bool) : Matrix Policy Policy ℚ :=
  if seat then -(payoffMatrix starter)ᵀ else payoffMatrix starter

/-- Compute every set of active constraints that supplies an optimal policy. -/
def optimalKeys (starter seat : Bool) :
    Finset (Finset (Certificate.Constraint Policy Policy)) :=
  Certificate.gameBestKeys (seatGame starter seat)

/-- For any returned key, draw a deterministic policy with these rational
weights and use it for the whole deal. The policy proposes a rank at every
private transcript. The request uses that proposal when held and otherwise
chooses the least rank held. -/
def policyWeight (starter seat : Bool) (key : Finset (Certificate.Constraint Policy Policy))
    (p : Policy) : ℚ :=
  Certificate.policyAt (seatGame starter seat) key p

/-- Compute the exact expected win/loss payoff from seat zero's perspective. -/
def gameValue (starter : Bool) : ℚ :=
  Certificate.certifiedValue (payoffMatrix starter)

/-- The algorithm returns an optimal mixed policy for either seat, against
every mixed opponent policy. Each play completes exactly thirteen books.
See https://math.stackexchange.com/questions/2280024/is-there-a-known-optimal-strategy-for-go-fish. -/
theorem main :
    (∀ d p starter,
      let b := (play d p 2809 1 (newSession d starter)).board
      (∀ c, ∃ seat, b.location c = .book seat) ∧ score b false + score b true = 13) ∧
    (∀ starter, (optimalKeys starter false).Nonempty ∧ (optimalKeys starter true).Nonempty ∧
      ∀ J ∈ optimalKeys starter false, ∀ K ∈ optimalKeys starter true,
        let p := Certificate.realVec (policyWeight starter false J)
        let q := Certificate.realVec (policyWeight starter true K)
        let v : ℝ := gameValue starter
        p ∈ stdSimplex ℝ Policy ∧ q ∈ stdSimplex ℝ Policy ∧
        (∀ p' ∈ stdSimplex ℝ Policy, Certificate.expectedPayoff (payoffMatrix starter) p' q ≤ v) ∧
        (∀ q' ∈ stdSimplex ℝ Policy, v ≤ Certificate.expectedPayoff (payoffMatrix starter) p q')) := by
  sorry

end OMA.S_mse_2280024
