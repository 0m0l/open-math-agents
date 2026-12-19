import Mathlib.Init

/-!
# MathOverflow 507467: Borel Determinacy of Games of Length ω · n

This file formalizes the core mathematical structure behind MathOverflow 507467:
whether ZFC establishes the determinacy of Borel games of length `ω · n`.

From first principles (using only `Mathlib.Init`), we define:
1. Two-player infinite games of length `ω` and of transfinite length `ω · n`
   on an arbitrary move alphabet `X`, with plays `Play X n`, strategies
   `LongStrat1 X n` / `LongStrat2 X n`, winning conditions, and determinacy.
2. The product Baire topology on `Play X n` (`IsOpenLong`, `IsClosedLong`),
   uniformly finitely dependent (basic clopen) payoffs (`IsFinitelyDependent`),
   and the Luzin projective hierarchy (`ProjSigma`, `ProjPi`) on Baire space `ℕ^ω`.
3. Four main results bundled in `main`:
   - **Part 1 (Block Factorization Theorem)**: Exact reduction of length-`ω · (n + 1)`
     games to length-`ω` games on the winning-slice predicate `winSlice1 A`.
   - **Part 2 (ZFC-Provable Positive Regimes)**:
     (a) The Gale-Stewart theorem for open and closed games of length `ω`;
     (b) Full determinacy of uniformly finitely dependent games of length `ω · n`
         for every finite `n`.
   - **Part 3 (Projective Determinacy Lower Bound)**:
     For every `n : Nat`, determinacy of open/closed (hence Borel) games of length
     `ω · (n + 1)` on `Nat` implies both `Π^1_n` and `Σ^1_n` determinacy for games
     of length `ω` on `Nat`. In particular, already at length `ω · 2`, open
     determinacy implies `Π^1_1` determinacy (which is well-known to exceed ZFC).
   - **Part 4 (Non-Degeneracy and Sharp Separation at Length `ω · 2`)**:
     Explicit open games of length `ω · 2` on `Nat` that are not finitely dependent,
     one won by Player I and one won by Player II.
-/

namespace OMA.S_mo_507467

/-! ## 1. Games of Length ω and Length ω · n -/

/-- The reversed history of moves after `m` plies in a length-`ω` game where
Player I uses strategy `σ` (moving at even plies) and Player II uses `τ`
(moving at odd plies). -/
def histStep {X : Type} (σ τ : List X → X) : Nat → List X
  | 0 => []
  | m + 1 =>
      let h := histStep σ τ m
      (if m % 2 = 0 then σ h else τ h) :: h

/-- The infinite play `ℕ → X` produced by strategies `σ` (Player I) and `τ`
(Player II) in a game of length `ω`. -/
def playOmega {X : Type} (σ τ : List X → X) (m : Nat) : X :=
  let h := histStep σ τ m
  if m % 2 = 0 then σ h else τ h

/-- Player I's strategy `σ` wins the length-`ω` game with payoff `B`. -/
def OmegaWins1 {X : Type} (B : (Nat → X) → Prop) (σ : List X → X) : Prop :=
  ∀ τ : List X → X, B (playOmega σ τ)

/-- Player II's strategy `τ` wins the length-`ω` game with payoff `B`. -/
def OmegaWins2 {X : Type} (B : (Nat → X) → Prop) (τ : List X → X) : Prop :=
  ∀ σ : List X → X, ¬ B (playOmega σ τ)

/-- A length-`ω` game with payoff `B` is determined if one of the players has a
winning strategy. -/
def OmegaDetermined {X : Type} (B : (Nat → X) → Prop) : Prop :=
  (∃ σ : List X → X, OmegaWins1 B σ) ∨ (∃ τ : List X → X, OmegaWins2 B τ)

/-- A play of a game of length `ω · n` on move alphabet `X`, consisting of `n`
consecutive `ω`-blocks `ℕ → X`. -/
def Play (X : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => (Nat → X) × Play X n

/-- A strategy for Player I in a game of length `ω · n`: a strategy for the
first `ω`-block together with a residual length-`ω · (n - 1)` strategy depending
on the full outcome of the first block. -/
def LongStrat1 (X : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => (List X → X) × ((Nat → X) → LongStrat1 X n)

/-- A strategy for Player II in a game of length `ω · n`. -/
def LongStrat2 (X : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => (List X → X) × ((Nat → X) → LongStrat2 X n)

/-- The play of length `ω · n` produced by strategies `σ` and `τ`. -/
def playLong {X : Type} : {n : Nat} → LongStrat1 X n → LongStrat2 X n → Play X n
  | 0, _, _ => ()
  | _ + 1, (σ, σTail), (τ, τTail) =>
      let x := playOmega σ τ
      (x, playLong (σTail x) (τTail x))

/-- Player I wins the length-`ω · n` game with payoff `A` using strategy `σ`. -/
def Wins1 {X : Type} {n : Nat} (A : Play X n → Prop) (σ : LongStrat1 X n) : Prop :=
  ∀ τ : LongStrat2 X n, A (playLong σ τ)

/-- Player II wins the length-`ω · n` game with payoff `A` using strategy `τ`. -/
def Wins2 {X : Type} {n : Nat} (A : Play X n → Prop) (τ : LongStrat2 X n) : Prop :=
  ∀ σ : LongStrat1 X n, ¬ A (playLong σ τ)

/-- Determinacy of a length-`ω · n` game with payoff `A`. -/
def Determined {X : Type} {n : Nat} (A : Play X n → Prop) : Prop :=
  (∃ σ : LongStrat1 X n, Wins1 A σ) ∨ (∃ τ : LongStrat2 X n, Wins2 A τ)

/-- Fixing the first `ω`-block `x` in a length-`ω · (n + 1)` payoff `A` yields
the residual length-`ω · n` slice game. -/
def slicePayoff {X : Type} {n : Nat} (A : Play X (n + 1) → Prop) (x : Nat → X) :
    Play X n → Prop :=
  fun r => A (x, r)

/-- The set of first-block plays `x` from which Player I has a winning strategy
in the residual length-`ω · n` slice game. -/
def winSlice1 {X : Type} {n : Nat} (A : Play X (n + 1) → Prop) : (Nat → X) → Prop :=
  fun x => ∃ σ : LongStrat1 X n, Wins1 (slicePayoff A x) σ

/-- The set of first-block plays `x` from which Player II has a winning strategy
in the residual length-`ω · n` slice game. -/
def winSlice2 {X : Type} {n : Nat} (A : Play X (n + 1) → Prop) : (Nat → X) → Prop :=
  fun x => ∃ τ : LongStrat2 X n, Wins2 (slicePayoff A x) τ

/-! ## 2. Product Baire Topology and Finitely Dependent Payoffs -/

/-- Two `ω`-sequences agree on their first `k` coordinates. -/
def AgreePrefix {X : Type} (k : Nat) (x y : Nat → X) : Prop :=
  ∀ i : Nat, i < k → x i = y i

/-- Open subsets of `X^ω` in the Baire (product of discrete) topology. -/
def IsOpenOmega {X : Type} (B : (Nat → X) → Prop) : Prop :=
  ∀ x : Nat → X, B x → ∃ k : Nat, ∀ y : Nat → X, AgreePrefix k x y → B y

/-- Closed subsets of `X^ω` (complements of open sets). -/
def IsClosedOmega {X : Type} (B : (Nat → X) → Prop) : Prop :=
  IsOpenOmega (fun x => ¬ B x)

/-- Two length-`ω · n` plays agree on the finite prefix `ks i` in each block `i`. -/
def AgreeLong {X : Type} : {n : Nat} → (Fin n → Nat) → Play X n → Play X n → Prop
  | 0, _, _, _ => True
  | _ + 1, ks, (x, r), (y, s) =>
      AgreePrefix (ks ⟨0, Nat.zero_lt_succ _⟩) x y ∧
        AgreeLong (fun i => ks i.succ) r s

/-- Open subsets of `Play X n` in the product Baire topology `(X^ω)^n`. -/
def IsOpenLong {X : Type} {n : Nat} (A : Play X n → Prop) : Prop :=
  ∀ p : Play X n, A p → ∃ ks : Fin n → Nat, ∀ q : Play X n, AgreeLong ks p q → A q

/-- Closed subsets of `Play X n` in the product Baire topology. -/
def IsClosedLong {X : Type} {n : Nat} (A : Play X n → Prop) : Prop :=
  IsOpenLong (fun p => ¬ A p)

/-- A payoff on `Play X n` is uniformly finitely dependent if a single tuple of
finite block cutoffs determines membership for all plays. -/
def IsFinitelyDependent {X : Type} {n : Nat} (A : Play X n → Prop) : Prop :=
  ∃ ks : Fin n → Nat, ∀ p q : Play X n, AgreeLong ks p q → (A p ↔ A q)

/-! ## 3. The Luzin Projective Hierarchy on Baire Space -/

/-- Appending an `ω`-sequence `y` to the end of a length-`ω · m` play. -/
def snocPlay {X : Type} : {m : Nat} → Play X m → (Nat → X) → Play X (m + 1)
  | 0, _, y => (y, ())
  | _ + 1, (x, r), y => (x, snocPlay r y)

mutual
  /-- The projective pointclass `Σ^1_k` on `(ℕ^ω)^m`, starting from open sets
  at `k = 0` and alternating real existential and universal quantifiers. -/
  def ProjSigma : (k m : Nat) → (Play Nat m → Prop) → Prop
    | 0, _, S => IsOpenLong S
    | k + 1, m, S =>
        ∃ R : Play Nat (m + 1) → Prop,
          ProjPi k (m + 1) R ∧
          ∀ p : Play Nat m, S p ↔ ∃ y : Nat → Nat, R (snocPlay p y)

  /-- The projective pointclass `Π^1_k` on `(ℕ^ω)^m`, starting from closed sets
  at `k = 0` and alternating real universal and existential quantifiers. -/
  def ProjPi : (k m : Nat) → (Play Nat m → Prop) → Prop
    | 0, _, S => IsClosedLong S
    | k + 1, m, S =>
        ∃ R : Play Nat (m + 1) → Prop,
          ProjSigma k (m + 1) R ∧
          ∀ p : Play Nat m, S p ↔ ∀ y : Nat → Nat, R (snocPlay p y)
end

/-! ## 4. Concrete Length-ω · 2 Open Games for Non-Degeneracy Separation -/

/-- An explicit open length-`ω · 2` game on `Nat` where Player I wins by
playing `0` at even plies of the second block, yet no uniform finite cutoff
determines the payoff. -/
def openGameI : Play Nat 2 → Prop :=
  fun (x, (y, ())) => y (2 * x 0) = 0

/-- An explicit open length-`ω · 2` game on `Nat` where Player II wins by
playing `1` at odd plies of the second block, yet no uniform finite cutoff
determines the payoff. -/
def openGameII : Play Nat 2 → Prop :=
  fun (x, (y, ())) => y (2 * x 0 + 1) = 0

/-! ## 5. Main Theorem -/

/-- Main theorem for MathOverflow 507467:
1. **Block Factorization**: Length-`ω · (n + 1)` winning strategies and
   determinacy factor exactly through the length-`ω` game on the winning-slice
   predicate.
2. **ZFC-Provable Regimes**: Open and closed length-`ω` games are determined
   (Gale-Stewart), and uniformly finitely dependent length-`ω · n` games are
   both open and closed and determined for every `n`.
3. **Projective Determinacy Lower Bound**: For every `n`, determinacy of open
   (resp. closed) length-`ω · (n + 1)` games on `Nat` implies `Π^1_n` and `Σ^1_n`
   determinacy for length-`ω` games; in particular, open length-`ω · 2`
   determinacy implies `Π^1_1` determinacy (transcending ZFC).
4. **Sharp Non-Degeneracy Separation**: `openGameI` and `openGameII` are open
   length-`ω · 2` games that fail to be finitely dependent, won respectively by
   Player I and Player II. -/
theorem main :
    -- Part 1: Block factorization for length-ω · (n + 1) games
    (∀ (X : Type) (_ : Nonempty X) (n : Nat) (A : Play X (n + 1) → Prop),
      ((∃ σ : LongStrat1 X (n + 1), Wins1 A σ) ↔
        (∃ σ₁ : List X → X, OmegaWins1 (winSlice1 A) σ₁)) ∧
      ((∃ τ : LongStrat2 X (n + 1), Wins2 A τ) ↔
        (∃ τ₁ : List X → X, OmegaWins2 (fun x => ¬ winSlice2 A x) τ₁)) ∧
      ((∀ x : Nat → X, Determined (slicePayoff A x)) →
        (Determined A ↔ OmegaDetermined (winSlice1 A)))) ∧
    -- Part 2: Gale-Stewart (length ω) and finitely dependent length-ω · n determinacy
    ((∀ (X : Type) (_ : Nonempty X) (B : (Nat → X) → Prop),
        (IsOpenOmega B → OmegaDetermined B) ∧
        (IsClosedOmega B → OmegaDetermined B)) ∧
     (∀ (X : Type) (_ : Nonempty X) (n : Nat) (A : Play X n → Prop),
        IsFinitelyDependent A →
          IsOpenLong A ∧ IsClosedLong A ∧ Determined A)) ∧
    -- Part 3: Projective determinacy lower bound from open/closed length-ω · (n + 1) games
    ((∀ (n : Nat),
        (∀ A : Play Nat (n + 1) → Prop,
          (if n % 2 = 1 then IsOpenLong A else IsClosedLong A) → Determined A) →
        ∀ S : Play Nat 1 → Prop, ProjPi n 1 S →
          OmegaDetermined (fun x => S (x, ()))) ∧
     (∀ (n : Nat),
        (∀ A : Play Nat (n + 1) → Prop,
          (if n % 2 = 1 then IsClosedLong A else IsOpenLong A) → Determined A) →
        ∀ S : Play Nat 1 → Prop, ProjSigma n 1 S →
          OmegaDetermined (fun x => S (x, ()))) ∧
     ((∀ A : Play Nat 2 → Prop, IsOpenLong A → Determined A) →
        ∀ S : Play Nat 1 → Prop, ProjPi 1 1 S →
          OmegaDetermined (fun x => S (x, ()))) ∧
     ((∀ A : Play Nat 2 → Prop, IsClosedLong A → Determined A) →
        ∀ S : Play Nat 1 → Prop, ProjSigma 1 1 S →
          OmegaDetermined (fun x => S (x, ())))) ∧
    -- Part 4: Non-degeneracy and strict separation between open and finitely dependent at ω · 2
    ((IsOpenLong openGameI ∧ ¬ IsFinitelyDependent openGameI ∧
        ∃ σ : LongStrat1 Nat 2, Wins1 openGameI σ) ∧
     (IsOpenLong openGameII ∧ ¬ IsFinitelyDependent openGameII ∧
        ∃ τ : LongStrat2 Nat 2, Wins2 openGameII τ)) := by
  sorry

end OMA.S_mo_507467
