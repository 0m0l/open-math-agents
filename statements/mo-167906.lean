import Mathlib.Init

/-!
# Infinite Time Game of Life (mo-167906)

Formalizes Conway's Game of Life extended to transfinite ordinal stages `ω · m + k` on the
full integer lattice `ℤ × ℤ`, taking the cellwise `limsup` at limit stages:

1. **Uniqueness and still-life persistence**: the transfinite evolution relation `HasStage`
   is deterministic at every ordinal `ω · m + k`, and every still life (`golStep C = C`)
   persists unchanged through all transfinite stages `ω · m + k`.
2. **Finite propagation speed (`c = 1`)**: if `C` is supported inside `[-R, R]²`, then
   `golStep C` is supported inside `[-(R + 1), R + 1]²`.
3. **Exact `limsup` characterization for eventually periodic configurations**: if
   `golIter (t₀ + p) C = golIter t₀ C` with `p ≥ 1`, then a cell is alive at stage `ω`
   iff it is alive at some phase `t₀ + r` (`r < p`) of the periodic cycle.
4. **Limit-stage strict union over periodic cycles**: for any non-still-life periodic
   oscillator `C` of period `p`, its `ω`-limit `E` contains every phase `golIter r C` and
   strictly expands at least one phase `r < p`.
5. **Exact transfinite stabilization time `ω · 5 + 25` of the simple blinker**: starting
   from the 3-cell horizontal blinker `{(-1, 0), (0, 0), (1, 0)}`, the transfinite evolution
   does not stabilize at any stage strictly before `ω · 5 + 25` (for any `m < 5, k : ℕ` or
   `m = 5, k < 25`), reaches a still life `S` at stage `ω · 5 + 25`, and remains equal to
   `S` at all stages `≥ ω · 5 + 25`.
-/

namespace OMA.S_mo_167906

/-- A configuration of Conway's Game of Life on the infinite lattice `ℤ × ℤ`. -/
abbrev Config : Type := Int → Int → Bool

/-- Number of live cells among the 8 Moore neighbors of `(x, y)`. -/
def neighborCount (C : Config) (x y : Int) : Nat :=
  (if C (x - 1) (y - 1) then 1 else 0) +
  (if C x       (y - 1) then 1 else 0) +
  (if C (x + 1) (y - 1) then 1 else 0) +
  (if C (x - 1) y       then 1 else 0) +
  (if C (x + 1) y       then 1 else 0) +
  (if C (x - 1) (y + 1) then 1 else 0) +
  (if C x       (y + 1) then 1 else 0) +
  (if C (x + 1) (y + 1) then 1 else 0)

/-- One step of Conway's Game of Life (B3/S23 rule) on `ℤ × ℤ`. -/
def golStep (C : Config) (x y : Int) : Bool :=
  let c := neighborCount C x y
  c == 3 || (C x y && c == 2)

/-- `n`-fold iteration of `golStep`. -/
def golIter : Nat → Config → Config
  | 0, C => C
  | n + 1, C => golStep (golIter n C)

/-- A configuration is a still life iff it is fixed by `golStep`. -/
def IsStillLife (C : Config) : Prop :=
  golStep C = C

/-- `C` is supported within the square `[-R, R] × [-R, R]`. -/
def BoundedBy (R : Nat) (C : Config) : Prop :=
  ∀ x y : Int, (Int.natAbs x > R ∨ Int.natAbs y > R) → C x y = false

/-- Cellwise `limsup` condition at a limit stage: cell `(x, y)` is alive infinitely often
    along the `ω`-orbit `t ↦ golIter t C`. -/
def LimSupAlive (C : Config) (x y : Int) : Prop :=
  ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ golIter t C x y = true

/-- Transfinite evolution relation `HasStage C m k D`: starting from `C`, the configuration
    at ordinal stage `ω · m + k` is `D`. -/
inductive HasStage (C : Config) : Nat → Nat → Config → Prop where
  | zero : HasStage C 0 0 C
  | succ {m k : Nat} {D : Config} :
      HasStage C m k D → HasStage C m (k + 1) (golStep D)
  | limit {m : Nat} {D E : Config} :
      HasStage C m 0 D →
      (∀ x y : Int, E x y = true ↔ LimSupAlive D x y) →
      HasStage C (m + 1) 0 E

/-- The 3-cell horizontal simple blinker `{(-1, 0), (0, 0), (1, 0)}`. -/
def blinker : Config := fun x y =>
  y == 0 && (x == -1 || x == 0 || x == 1)

theorem main :
    -- (1) Determinism of transfinite evolution and persistence of still lifes
    (∀ (C : Config) (m k : Nat) (D₁ D₂ : Config),
      HasStage C m k D₁ → HasStage C m k D₂ → D₁ = D₂) ∧
    (∀ (C : Config), IsStillLife C → ∀ (m k : Nat), HasStage C m k C) ∧
    -- (2) Finite propagation speed c = 1
    (∀ (R : Nat) (C : Config), BoundedBy R C → BoundedBy (R + 1) (golStep C)) ∧
    -- (3) Exact limsup characterization for eventually periodic orbits
    (∀ (C : Config) (t₀ p : Nat), 1 ≤ p → golIter (t₀ + p) C = golIter t₀ C →
      ∀ x y : Int, LimSupAlive C x y ↔ ∃ r : Nat, r < p ∧ golIter (t₀ + r) C x y = true) ∧
    -- (4) Limit-stage strict expansion over a non-still-life periodic cycle
    (∀ (C E : Config) (p : Nat), 1 ≤ p → golIter p C = C → ¬ IsStillLife C →
      (∀ x y : Int, E x y = true ↔ LimSupAlive C x y) →
      (∀ r : Nat, ∀ x y : Int, golIter r C x y = true → E x y = true) ∧
      (∃ r : Nat, r < p ∧ ∃ x y : Int, golIter r C x y = false ∧ E x y = true)) ∧
    -- (5) Simple blinker stabilizes at exact transfinite stage ω · 5 + 25
    (∃ S : Config,
      IsStillLife S ∧
      HasStage blinker 5 25 S ∧
      (∀ k : Nat, 25 ≤ k → HasStage blinker 5 k S) ∧
      (∀ m k : Nat, 6 ≤ m → HasStage blinker m k S) ∧
      (∀ m k : Nat, m < 5 → ∃ D : Config, HasStage blinker m k D ∧ ¬ IsStillLife D) ∧
      (∀ k : Nat, k < 25 → ∃ D : Config, HasStage blinker 5 k D ∧ ¬ IsStillLife D)) := by
  sorry

end OMA.S_mo_167906
