import Mathlib.Init

/-!
# Strengthening Determinacy in Constructive Set Theory

Source: https://mathoverflow.net/questions/458604

Given a game space `X` and an ordinal (well-founded game clock) `α`, the Axiom of Determinacy
`AD(X, α)` asserts that every game `S ⊆ X^α` is determined: either Alice has a winning strategy
or Bob has a winning strategy.

MathOverflow 458604 asks: Are there examples of sets `X` and ordinals `α` such that `AD(X, α)`
is inconsistent with `ZF`, yet consistent with constructive set theory (such as `IZF`,
Intuitionistic Zermelo-Fraenkel set theory)?

The answer is **NO**:
1. **Constructive Type-Theoretic Collapse**: For every game space `X` and every well-founded
   game clock `C` (with `Nonempty X ∨ (C.Carrier → False)`, i.e., the play space `X^α` is
   inhabited), `AD(X, C)` constructively implies the full Law of Excluded Middle
   `∀ P : Prop, P ∨ ¬ P` (via the constant-payoff game `S_P := fun _ => P`, whose outcome
   under any pair of strategies is constructed by well-founded transfinite recursion).
2. **First-Order Proof-Theoretic Equiconsistency (`IZF` vs `ZF`)**: Formalizing first-order
   logic in the language of set theory `{=, ∈}` with intuitionistic natural deduction (`IPrf`)
   and classical natural deduction (`CPrf = IPrf + LEM`), and the standard axioms of
   Intuitionistic Zermelo-Fraenkel set theory (`IZF`, including Full Separation, Extensionality,
   Empty Set, Pairing, Union, Power Set, Infinity, Collection, and ∈-Induction):
   for every playable game specification `G` (representing `X^α` with `IPrf IZF [] (playSetExists G)`
   and `IPrf IZF [] (playable G)`), `IZF + AD(G)` derives every instance of the Law of Excluded
   Middle in intuitionistic first-order logic, proves the exact same theorems as `ZF + AD(G)`,
   and is inconsistent in `IFOL` if and only if `ZF + AD(G)` is inconsistent in `CFOL`.
-/

universe u

namespace OMA.S_mo_458604

/-! ### Part 1: Constructive Games of Transfinite Length -/

/-- A well-founded game clock (modeling an ordinal `α` together with a turn-assignment
    specifying whether Alice or Bob moves at each stage `β < α`). -/
structure GameClock where
  Carrier : Type u
  lt : Carrier → Carrier → Prop
  wf : WellFounded lt
  isAliceTurn : Carrier → Bool

/-- A complete play of length `C` in the game space `X`. -/
def Play (X : Type u) (C : GameClock.{u}) : Type u :=
  C.Carrier → X

/-- A strategy for Alice chooses an element of `X` at each stage `β` given the history of moves
    at all earlier stages `γ < β`. -/
def AliceStrat (X : Type u) (C : GameClock.{u}) : Type u :=
  (β : C.Carrier) → ({γ : C.Carrier // C.lt γ β} → X) → X

/-- A strategy for Bob chooses an element of `X` at each stage `β` given the history of moves
    at all earlier stages `γ < β`. -/
def BobStrat (X : Type u) (C : GameClock.{u}) : Type u :=
  (β : C.Carrier) → ({γ : C.Carrier // C.lt γ β} → X) → X

/-- The unique play determined by a pair of strategies `(σ, τ)`, defined constructively by
    well-founded transfinite recursion along `C.wf`. -/
def outcome {X : Type u} {C : GameClock.{u}}
    (σ : AliceStrat X C) (τ : BobStrat X C) : Play X C :=
  C.wf.fix (fun β rec =>
    if C.isAliceTurn β then
      σ β (fun γ => rec γ.1 γ.2)
    else
      τ β (fun γ => rec γ.1 γ.2))

/-- Alice's strategy `σ` is winning for the game `S ⊆ X^α` if every counter-strategy `τ`
    for Bob produces a play in `S`. -/
def AliceWins {X : Type u} {C : GameClock.{u}}
    (S : Play X C → Prop) (σ : AliceStrat X C) : Prop :=
  ∀ τ : BobStrat X C, S (outcome σ τ)

/-- Bob's strategy `τ` is winning for the game `S ⊆ X^α` if every counter-strategy `σ`
    for Alice produces a play outside `S`. -/
def BobWins {X : Type u} {C : GameClock.{u}}
    (S : Play X C → Prop) (τ : BobStrat X C) : Prop :=
  ∀ σ : AliceStrat X C, ¬ S (outcome σ τ)

/-- A game `S ⊆ X^α` is determined if either Alice or Bob has a winning strategy. -/
def IsDetermined {X : Type u} {C : GameClock.{u}} (S : Play X C → Prop) : Prop :=
  (∃ σ : AliceStrat X C, AliceWins S σ) ∨ (∃ τ : BobStrat X C, BobWins S τ)

/-- The Axiom of Determinacy `AD(X, C)` for game space `X` and game clock `C`. -/
def AD (X : Type u) (C : GameClock.{u}) : Prop :=
  ∀ S : Play X C → Prop, IsDetermined S

/-- The standard `ω`-clock on `Nat`, where Alice plays at even stages and Bob at odd stages. -/
def omegaClock : GameClock.{0} where
  Carrier := Nat
  lt := (· < ·)
  wf := Nat.lt_wfRel.wf
  isAliceTurn := fun n => n % 2 == 0

/-! ### Part 2: First-Order Logic of Set Theory (`IFOL` vs `CFOL`) and `IZF` vs `ZF` -/

/-- First-order formulas in the language of set theory `{=, ∈}` using de Bruijn indices. -/
inductive Formula : Type where
  | bot : Formula
  | eq : Nat → Nat → Formula
  | mem : Nat → Nat → Formula
  | imp : Formula → Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | all : Formula → Formula
  | ex : Formula → Formula
  deriving DecidableEq

/-- Logical negation `¬ φ := φ → ⊥`. -/
def Formula.neg (φ : Formula) : Formula :=
  .imp φ .bot

/-- Logical biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def Formula.iff (φ ψ : Formula) : Formula :=
  .conj (.imp φ ψ) (.imp ψ φ)

/-- Law of Excluded Middle instance `φ ∨ ¬ φ`. -/
def Formula.lem (φ : Formula) : Formula :=
  .disj φ φ.neg

/-- Lift a variable renaming under a quantifier binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Capture-avoiding parallel variable renaming on de Bruijn formulas. -/
def Formula.rename (ρ : Nat → Nat) : Formula → Formula
  | .bot => .bot
  | .eq i j => .eq (ρ i) (ρ j)
  | .mem i j => .mem (ρ i) (ρ j)
  | .imp φ ψ => .imp (φ.rename ρ) (ψ.rename ρ)
  | .conj φ ψ => .conj (φ.rename ρ) (ψ.rename ρ)
  | .disj φ ψ => .disj (φ.rename ρ) (ψ.rename ρ)
  | .all φ => .all (φ.rename (liftRen ρ))
  | .ex φ => .ex (φ.rename (liftRen ρ))

/-- Shift all free variables up by 1 (weakening by one binder). -/
def shift1 (φ : Formula) : Formula :=
  φ.rename (· + 1)

/-- Instantiate de Bruijn variable `0` with variable `s`, shifting higher variables down by 1. -/
def subst0 (s : Nat) (φ : Formula) : Formula :=
  φ.rename (fun | 0 => s | n + 1 => n)

/-- All free variables of `φ` are strictly less than `n`. -/
def FreeBound : Nat → Formula → Prop
  | _, .bot => True
  | n, .eq i j => i < n ∧ j < n
  | n, .mem i j => i < n ∧ j < n
  | n, .imp φ ψ => FreeBound n φ ∧ FreeBound n ψ
  | n, .conj φ ψ => FreeBound n φ ∧ FreeBound n ψ
  | n, .disj φ ψ => FreeBound n φ ∧ FreeBound n ψ
  | n, .all φ => FreeBound (n + 1) φ
  | n, .ex φ => FreeBound (n + 1) φ

/-- Apply a 1-free-variable formula `P` (with free variable `0`) to variable `x`. -/
def app1 (P : Formula) (x : Nat) : Formula :=
  P.rename (fun | 0 => x | n + 1 => n + 1)

/-- Apply a 3-free-variable formula `R` (with free variables `0, 1, 2`) to variables `x, y, z`. -/
def app3 (R : Formula) (x y z : Nat) : Formula :=
  R.rename (fun | 0 => x | 1 => y | 2 => z | n + 3 => n + 3)

/-- Intuitionistic first-order natural deduction with equality (`IFOL=`) over a theory `T`. -/
inductive IPrf (T : Formula → Prop) : List Formula → Formula → Prop where
  | ax {Γ φ} : T φ → IPrf T Γ φ
  | hyp {Γ φ} : φ ∈ Γ → IPrf T Γ φ
  | impI {Γ φ ψ} : IPrf T (φ :: Γ) ψ → IPrf T Γ (.imp φ ψ)
  | impE {Γ φ ψ} : IPrf T Γ (.imp φ ψ) → IPrf T Γ φ → IPrf T Γ ψ
  | conjI {Γ φ ψ} : IPrf T Γ φ → IPrf T Γ ψ → IPrf T Γ (.conj φ ψ)
  | conjEL {Γ φ ψ} : IPrf T Γ (.conj φ ψ) → IPrf T Γ φ
  | conjER {Γ φ ψ} : IPrf T Γ (.conj φ ψ) → IPrf T Γ ψ
  | disjIL {Γ φ ψ} : IPrf T Γ φ → IPrf T Γ (.disj φ ψ)
  | disjIR {Γ φ ψ} : IPrf T Γ ψ → IPrf T Γ (.disj φ ψ)
  | disjE {Γ φ ψ χ} :
      IPrf T Γ (.disj φ ψ) → IPrf T (φ :: Γ) χ → IPrf T (ψ :: Γ) χ → IPrf T Γ χ
  | botE {Γ φ} : IPrf T Γ .bot → IPrf T Γ φ
  | allI {Γ φ} : IPrf T (Γ.map shift1) φ → IPrf T Γ (.all φ)
  | allE {Γ φ} (s : Nat) : IPrf T Γ (.all φ) → IPrf T Γ (subst0 s φ)
  | exI {Γ φ} (s : Nat) : IPrf T Γ (subst0 s φ) → IPrf T Γ (.ex φ)
  | exE {Γ φ ψ} : IPrf T Γ (.ex φ) → IPrf T (φ :: Γ.map shift1) (shift1 ψ) → IPrf T Γ ψ
  | eqRefl {Γ} (x : Nat) : IPrf T Γ (.eq x x)
  | eqSubst {Γ} (x y : Nat) (φ : Formula) :
      IPrf T Γ (.eq x y) → IPrf T Γ (subst0 x φ) → IPrf T Γ (subst0 y φ)

/-- Classical first-order natural deduction with equality (`CFOL=`) over a theory `T`,
    obtained by adding the Law of Excluded Middle schema `lemAx` to `IPrf`. -/
inductive CPrf (T : Formula → Prop) : List Formula → Formula → Prop where
  | ax {Γ φ} : T φ → CPrf T Γ φ
  | hyp {Γ φ} : φ ∈ Γ → CPrf T Γ φ
  | impI {Γ φ ψ} : CPrf T (φ :: Γ) ψ → CPrf T Γ (.imp φ ψ)
  | impE {Γ φ ψ} : CPrf T Γ (.imp φ ψ) → CPrf T Γ φ → CPrf T Γ ψ
  | conjI {Γ φ ψ} : CPrf T Γ φ → CPrf T Γ ψ → CPrf T Γ (.conj φ ψ)
  | conjEL {Γ φ ψ} : CPrf T Γ (.conj φ ψ) → CPrf T Γ φ
  | conjER {Γ φ ψ} : CPrf T Γ (.conj φ ψ) → CPrf T Γ ψ
  | disjIL {Γ φ ψ} : CPrf T Γ φ → CPrf T Γ (.disj φ ψ)
  | disjIR {Γ φ ψ} : CPrf T Γ ψ → CPrf T Γ (.disj φ ψ)
  | disjE {Γ φ ψ χ} :
      CPrf T Γ (.disj φ ψ) → CPrf T (φ :: Γ) χ → CPrf T (ψ :: Γ) χ → CPrf T Γ χ
  | botE {Γ φ} : CPrf T Γ .bot → CPrf T Γ φ
  | allI {Γ φ} : CPrf T (Γ.map shift1) φ → CPrf T Γ (.all φ)
  | allE {Γ φ} (s : Nat) : CPrf T Γ (.all φ) → CPrf T Γ (subst0 s φ)
  | exI {Γ φ} (s : Nat) : CPrf T Γ (subst0 s φ) → CPrf T Γ (.ex φ)
  | exE {Γ φ ψ} : CPrf T Γ (.ex φ) → CPrf T (φ :: Γ.map shift1) (shift1 ψ) → CPrf T Γ ψ
  | eqRefl {Γ} (x : Nat) : CPrf T Γ (.eq x x)
  | eqSubst {Γ} (x y : Nat) (φ : Formula) :
      CPrf T Γ (.eq x y) → CPrf T Γ (subst0 x φ) → CPrf T Γ (subst0 y φ)
  | lemAx {Γ} (φ : Formula) : CPrf T Γ φ.lem

/-! #### Axioms of Intuitionistic Zermelo-Fraenkel Set Theory (`IZF`) -/

/-- Extensionality: `∀ x, ∀ y, (∀ z, z ∈ x ↔ z ∈ y) → x = y`. -/
def axExt : Formula :=
  .all (.all (.imp (.all (Formula.iff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

/-- Empty Set: `∃ e, ∀ z, ¬ (z ∈ e)`. -/
def axEmpty : Formula :=
  .ex (.all (Formula.neg (.mem 0 1)))

/-- Pairing: `∀ x, ∀ y, ∃ p, ∀ z, z ∈ p ↔ (z = x ∨ z = y)`. -/
def axPair : Formula :=
  .all (.all (.ex (.all (Formula.iff (.mem 0 1) (.disj (.eq 0 3) (.eq 0 2))))))

/-- Union: `∀ F, ∃ U, ∀ z, z ∈ U ↔ ∃ A, A ∈ F ∧ z ∈ A`. -/
def axUnion : Formula :=
  .all (.ex (.all (Formula.iff (.mem 0 1) (.ex (.conj (.mem 0 3) (.mem 1 0))))))

/-- Power Set: `∀ x, ∃ P, ∀ y, y ∈ P ↔ (∀ z, z ∈ y → z ∈ x)`. -/
def axPower : Formula :=
  .all (.ex (.all (Formula.iff (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3))))))

/-- Infinity: `∃ I, (∃ e, e ∈ I ∧ ∀ z, ¬ (z ∈ e)) ∧ ∀ x, x ∈ I → ∃ y, y ∈ I ∧ ∀ z, z ∈ y ↔ (z ∈ x ∨ z = x)`. -/
def axInf : Formula :=
  .ex (.conj
    (.ex (.conj (.mem 0 1) (.all (Formula.neg (.mem 0 1)))))
    (.all (.imp (.mem 0 1)
      (.ex (.conj (.mem 0 2)
        (.all (Formula.iff (.mem 0 1) (.disj (.mem 0 2) (.eq 0 2)))))))))

/-- Full Separation Schema for any formula `φ` (where `0` is the element variable and
    higher indices are free parameters):
    `∀ A, ∃ S, ∀ x, x ∈ S ↔ (x ∈ A ∧ φ(x, params))`. -/
def axSep (φ : Formula) : Formula :=
  .all (.ex (.all (Formula.iff (.mem 0 1)
    (.conj (.mem 0 2) (φ.rename (fun | 0 => 0 | n + 1 => n + 3))))))

/-- Collection Schema for any formula `φ` (where `0` is `y`, `1` is `x`, and higher indices
    are free parameters):
    `∀ A, (∀ x, x ∈ A → ∃ y, φ(y, x)) → ∃ B, ∀ x, x ∈ A → ∃ y, y ∈ B ∧ φ(y, x)`. -/
def axColl (φ : Formula) : Formula :=
  .all (.imp
    (.all (.imp (.mem 0 1) (.ex (φ.rename (fun | 0 => 0 | 1 => 1 | n + 2 => n + 3)))))
    (.ex (.all (.imp (.mem 0 2)
      (.ex (.conj (.mem 0 2) (φ.rename (fun | 0 => 0 | 1 => 1 | n + 2 => n + 4))))))))

/-- Set (`∈`-)Induction Schema for any formula `φ` (where `0` is the induction variable):
    `(∀ x, (∀ y, y ∈ x → φ(y)) → φ(x)) → ∀ x, φ(x)`. -/
def axFound (φ : Formula) : Formula :=
  .imp
    (.all (.imp (.all (.imp (.mem 0 1) (φ.rename (fun | 0 => 0 | n + 1 => n + 2)))) φ))
    (.all φ)

/-- The non-logical axioms of Intuitionistic Zermelo-Fraenkel set theory (`IZF`).
    Under `IPrf` this is `IZF`; under `CPrf` this is classical `ZF`. -/
def IZF : Formula → Prop := fun ψ =>
  ψ = axExt ∨ ψ = axEmpty ∨ ψ = axPair ∨ ψ = axUnion ∨ ψ = axPower ∨ ψ = axInf ∨
  (∃ φ, ψ = axSep φ) ∨ (∃ φ, ψ = axColl φ) ∨ (∃ φ, ψ = axFound φ)

/-! #### Formal Game Specification and `AD(X, α)` in `IZF` -/

/-- A first-order specification of a game `(X, α)` in `ℒ_∈`:
    - `playMem` (1 free var): membership in the play space `X^α`
    - `aliceStratMem` (1 free var): membership in Alice's strategies
    - `bobStratMem` (1 free var): membership in Bob's strategies
    - `outcomeRel` (3 free vars `σ, τ, f`): `f` is the outcome play of `(σ, τ)`. -/
structure GameSpec where
  playMem : Formula
  aliceStratMem : Formula
  bobStratMem : Formula
  outcomeRel : Formula
  playMem_bound : FreeBound 1 playMem
  aliceStratMem_bound : FreeBound 1 aliceStratMem
  bobStratMem_bound : FreeBound 1 bobStratMem
  outcomeRel_bound : FreeBound 3 outcomeRel

/-- The play space `X^α` exists as a set: `∃ P, ∀ f, f ∈ P ↔ playMem(f)`. -/
def playSetExists (G : GameSpec) : Formula :=
  .ex (.all (Formula.iff (.mem 0 1) (app1 G.playMem 0)))

/-- The game is playable: Alice and Bob each have at least one strategy, and every pair
    `(σ, τ)` of strategies determines an outcome play `f ∈ X^α`. -/
def playable (G : GameSpec) : Formula :=
  .conj
    (.conj (.ex (app1 G.aliceStratMem 0)) (.ex (app1 G.bobStratMem 0)))
    (.all (.imp (app1 G.aliceStratMem 0)
      (.all (.imp (app1 G.bobStratMem 0)
        (.ex (.conj (app1 G.playMem 0) (app3 G.outcomeRel 2 1 0)))))))

/-- The Axiom of Determinacy `AD(G)` for `G`: every game `S ⊆ X^α` has either a winning
    strategy for Alice or a winning strategy for Bob. -/
def AD_axiom (G : GameSpec) : Formula :=
  .all (.imp
    (.all (.imp (.mem 0 1) (app1 G.playMem 0)))
    (.disj
      (.ex (.conj (app1 G.aliceStratMem 0)
        (.all (.imp (app1 G.bobStratMem 0)
          (.all (.imp (app1 G.playMem 0)
            (.imp (app3 G.outcomeRel 2 1 0) (.mem 0 3))))))))
      (.ex (.conj (app1 G.bobStratMem 0)
        (.all (.imp (app1 G.aliceStratMem 0)
          (.all (.imp (app1 G.playMem 0)
            (.imp (app3 G.outcomeRel 1 2 0) (Formula.neg (.mem 0 3)))))))))))

/-- The theory `IZF + AD(G)`. Under `IPrf` this is `IZF + AD(G)`; under `CPrf` this is
    `ZF + AD(G)`. -/
def IZF_plus_AD (G : GameSpec) : Formula → Prop := fun ψ =>
  IZF ψ ∨ ψ = AD_axiom G

/-- **Main Theorem (Negative Answer to MathOverflow 458604)**:
    1. Constructively, for every game space `X` and well-founded game clock `C` with
       `Nonempty X ∨ (C.Carrier → False)`, `outcome σ τ` satisfies the alternating move equation
       at every stage `β`, and `AD X C` entails the full Law of Excluded Middle `∀ P, P ∨ ¬ P`
       (in particular for `omegaClock` and any inhabited `X`).
    2. Proof-theoretically in first-order set theory, for every game specification `G` whose
       play set exists and is playable in `IZF`:
       - `IZF + AD(G)` derives every instance of the Law of Excluded Middle in `IFOL`;
       - `ZF + AD(G)` and `IZF + AD(G)` prove the exact same formulas;
       - `ZF + AD(G)` is inconsistent if and only if `IZF + AD(G)` is inconsistent.
       Consequently, no such `(X, α)` can make `AD(X, α)` inconsistent with `ZF` while
       consistent with `IZF`. -/
theorem main :
    (∀ (X : Type u) (C : GameClock.{u}) (σ : AliceStrat X C) (τ : BobStrat X C) (β : C.Carrier),
      outcome σ τ β =
        if C.isAliceTurn β then
          σ β (fun γ => outcome σ τ γ.1)
        else
          τ β (fun γ => outcome σ τ γ.1)) ∧
    (∀ (X : Type u) (C : GameClock.{u}),
      (Nonempty X ∨ (C.Carrier → False)) → AD X C → ∀ P : Prop, P ∨ ¬ P) ∧
    (∀ (X : Type 0), Nonempty X → AD X omegaClock → ∀ P : Prop, P ∨ ¬ P) ∧
    (∀ (G : GameSpec),
      IPrf IZF [] (playSetExists G) →
      IPrf IZF [] (playable G) →
      (∀ φ : Formula, IPrf (IZF_plus_AD G) [] φ.lem) ∧
      (∀ ψ : Formula, CPrf (IZF_plus_AD G) [] ψ ↔ IPrf (IZF_plus_AD G) [] ψ) ∧
      (CPrf (IZF_plus_AD G) [] .bot ↔ IPrf (IZF_plus_AD G) [] .bot)) := by
  sorry

end OMA.S_mo_458604
