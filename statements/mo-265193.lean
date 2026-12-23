import Mathlib.Logic.Equiv.Defs

/-!
# Anti-Foundational Set Theory with a Universal Set (`mo-265193`)

MathOverflow 265193 asks for an alternative set theory combining anti-foundation
and/or a universal set in which the domain equation
$$S \cong B \times \mathcal{P}(S)^A$$
(with nonempty $A$ and infinite $B$) has a solution, contrasting it with the
simplified equation $S \cong B \times S^A$ (solvable in ZFA) and the size
obstruction caused by the full powerset $\mathcal{P}$.

We formalize the complete structural picture in **pure constructive Lean 4**
(only `import Mathlib.Logic.Equiv.Defs`, zero `Classical.choice`):
1. **Cantor's Size Obstruction for Full Powerset**: For any nonempty `A, B` and
   any `S`, there is no surjection `S → B × (A → (S → Prop))` (and hence no
   bijection `S ≃ B × (A → (S → Prop))`), independent of Foundation/Anti-Foundation.
2. **Empty-Exponent Boundary Case**: When `A` is empty (`A → False`), `S := B`
   trivially solves `B ≃ B × (A → (B → Prop))`.
3. **Anti-Foundational Final Coalgebra for $S \cong B \times S^A$**: For all `A, B`,
   the type `CoalgTree A B := List A → B` satisfies `CoalgTree A B ≃ B × (A → CoalgTree A B)`
   and is the unique final coalgebra for `X ↦ B × (A → X)` (Aczel's Anti-Foundation
   unique decoration theorem for this functor).
4. **Universal-Set Comprehension Obstruction**: No set-theoretic structure `(U, mem)`
   can satisfy unrestricted comprehension (Russell's diagonalization), and any
   internal powerset family `(P_int, ev)` that represents all predicates `S → Prop`
   still blocks `S ≃ B × (A → P_int)` for nonempty `A, B`.
5. **Concrete Non-Degenerate Positive Witness (Anti-Foundational Universal-Set Model)**:
   The countable Boolean algebra `FinCofin := Bool × Nat` of finite and cofinite
   subsets of `Nat` induces an extensional set universe `(Nat, univMem)` containing
   a self-membering universal set `u` (`∀ x, univMem x u`, hence `univMem u u`,
   violating Foundation), closed under `∅`, `U`, complement, union, intersection,
   and all singletons, strictly omitting the non-FinCofin even-number predicate,
   and solving `Nat ≃ Nat × (Fin 2 → FinCofin)` for infinite `B = Nat` and nonempty
   `A = Fin 2`.
-/

namespace OMA.S_mo_265193

/-! ### 1. Final Coalgebra Definitions for $S \cong B \times S^A$ -/

/-- Infinite `A`-branching, `B`-labeled trees represented by path evaluations. -/
abbrev CoalgTree (A B : Type) : Type := List A → B

/-- Unfolding map `CoalgTree A B → B × (A → CoalgTree A B)`. -/
def coalgStep {A B : Type} (t : CoalgTree A B) : B × (A → CoalgTree A B) :=
  (t [], fun a p => t (a :: p))

/-- Coalgebra homomorphism into the final coalgebra `(CoalgTree A B, coalgStep)`. -/
def IsCoalgHom {A B X : Type} (step : X → B × (A → X)) (h : X → CoalgTree A B) : Prop :=
  ∀ x : X, coalgStep (h x) = ((step x).1, fun a => h ((step x).2 a))

/-! ### 2. Set-Theoretic Comprehension & Universal-Set Predicates -/

/-- Full unrestricted comprehension for a membership relation `mem` on `U`. -/
def HasFullComprehension (U : Type) (mem : U → U → Prop) : Prop :=
  ∀ P : U → Prop, ∃ s : U, ∀ x : U, mem x s ↔ P x

/-- An internal powerset representation `(P, ev)` of subsets of `S` is full if
every predicate `S → Prop` is represented by some code in `P`. -/
def IsFullPowerset {S P : Type} (ev : P → S → Prop) : Prop :=
  ∀ Q : S → Prop, ∃ p : P, ∀ x : S, ev p x ↔ Q x

/-! ### 3. Concrete Anti-Foundational Universal-Set Model (`FinCofin`) -/

/-- Constructive representation of finite `(false, n)` and cofinite `(true, n)`
subsets of `Nat`, using binary bitmasks `Nat.testBit n k`. -/
abbrev FinCofin : Type := Bool × Nat

/-- Membership relation for finite/cofinite subsets of `Nat`. -/
def fcMem : FinCofin → Nat → Prop
  | (false, n), k => Nat.testBit n k = true
  | (true, n), k  => Nat.testBit n k = false

/-- Empty subset of `Nat`. -/
def fcEmpty : FinCofin := (false, 0)

/-- Universal subset of `Nat`. -/
def fcUniv : FinCofin := (true, 0)

/-- Boolean complement in `FinCofin`. -/
def fcCompl (s : FinCofin) : FinCofin := (!s.1, s.2)

/-- Singleton subset `{k}` in `FinCofin`. -/
def fcSingle (k : Nat) : FinCofin := (false, 2 ^ k)

/-- Binary union in `FinCofin`. -/
def fcUnion : FinCofin → FinCofin → FinCofin
  | (false, n), (false, m) => (false, n ||| m)
  | (false, n), (true, m)  => (true, (m ||| n) ^^^ n)
  | (true, n), (false, m)  => (true, (n ||| m) ^^^ m)
  | (true, n), (true, m)   => (true, n &&& m)

/-- Binary intersection in `FinCofin`. -/
def fcInter (s t : FinCofin) : FinCofin :=
  fcCompl (fcUnion (fcCompl s) (fcCompl t))

/-- Decoding a natural number as a finite/cofinite subset code. -/
def fcDecode (n : Nat) : FinCofin := (n % 2 == 1, n / 2)

/-- Membership relation on the universe `Nat` induced by `fcDecode`. -/
def univMem (x y : Nat) : Prop := fcMem (fcDecode y) x

/-! ### Main Theorem (`OMA.S_mo_265193.main`) -/

/-- Complete constructive characterization of the equation $S \cong B \times \mathcal{P}(S)^A$
across full powersets, empty exponents, anti-foundational coalgebras, unrestricted
comprehension obstructions, and a concrete anti-foundational universal-set model. -/
theorem main :
    -- (1) Cantor's size obstruction: no surjection onto `B × (A → (S → Prop))`
    --     for nonempty `A, B`, regardless of Foundation or Anti-Foundation.
    (∀ (S A B : Type), Nonempty A → Nonempty B →
      ¬ ∃ f : S → B × (A → (S → Prop)), Function.Surjective f) ∧
    -- (2) Empty-exponent boundary case: `A` empty yields a solution `S := B`.
    (∀ (A B : Type), (A → False) →
      Nonempty (B ≃ B × (A → (B → Prop)))) ∧
    -- (3) Anti-foundational final coalgebra for `S ≃ B × S^A`: existence of the
    --     fixed point and Aczel-style unique coalgebra homomorphism (finality).
    (∀ (A B : Type),
      Nonempty (CoalgTree A B ≃ B × (A → CoalgTree A B)) ∧
      ∀ (X : Type) (step : X → B × (A → X)),
        ∃ h : X → CoalgTree A B,
          IsCoalgHom step h ∧
          ∀ h' : X → CoalgTree A B, IsCoalgHom step h' → h' = h) ∧
    -- (4) Comprehension obstruction: unrestricted comprehension is inconsistent
    --     on any `(U, mem)`, and any full internal powerset still blocks
    --     `S ≃ B × (A → P)` for nonempty `A, B`.
    ((∀ (U : Type) (mem : U → U → Prop), ¬ HasFullComprehension U mem) ∧
     (∀ (S A B P : Type) (ev : P → S → Prop),
       Nonempty A → Nonempty B → IsFullPowerset ev →
       ¬ Nonempty (S ≃ B × (A → P)))) ∧
    -- (5) Concrete non-degenerate positive witness: `(Nat, univMem)` is an
    --     extensional, anti-foundational universal-set universe (`∃ u, ∀ x, x ∈ u`
    --     and `u ∈ u`) whose internal powerset `FinCofin` is a Boolean algebra
    --     containing `∅`, `U`, and all singletons, strictly omitting the even-number
    --     predicate, and solving `Nat ≃ Nat × (Fin 2 → FinCofin)`.
    ((∀ y₁ y₂ : Nat, (∀ x : Nat, univMem x y₁ ↔ univMem x y₂) → y₁ = y₂) ∧
     (∃ u : Nat, (∀ x : Nat, univMem x u) ∧ univMem u u) ∧
     (∀ k : Nat, ¬ fcMem fcEmpty k) ∧
     (∀ k : Nat, fcMem fcUniv k) ∧
     (∀ (s : FinCofin) (k : Nat), fcMem (fcCompl s) k ↔ ¬ fcMem s k) ∧
     (∀ (s t : FinCofin) (k : Nat), fcMem (fcUnion s t) k ↔ (fcMem s k ∨ fcMem t k)) ∧
     (∀ (s t : FinCofin) (k : Nat), fcMem (fcInter s t) k ↔ (fcMem s k ∧ fcMem t k)) ∧
     (∀ (j k : Nat), fcMem (fcSingle j) k ↔ k = j) ∧
     (∃ Q : Nat → Prop, ∀ s : FinCofin, ¬ ∀ k : Nat, fcMem s k ↔ Q k) ∧
     Nonempty (Nat ≃ Nat × (Fin 2 → FinCofin))) := by
  sorry

end OMA.S_mo_265193
