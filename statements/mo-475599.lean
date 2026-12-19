import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #475599: Eilenberg–Schützenberger Minimal Descriptions of Pseudovarieties

Reference:
  Noah Schweber, "Which pseudovarieties have (Eilenberg/Schutzenberger) minimal descriptions?",
  MathOverflow #475599 (2024),
  https://mathoverflow.net/questions/475599
  (following Benjamin Steinberg's remarks on MO #475437 regarding defining sequences for
  pseudovarieties of finite semigroups).

Given a class of finite structures `M`, a discrete set of equations `Eq` (`[DecidableEq Eq]`),
and a satisfaction relation `sat : M → Eq → Prop`, a pair `(E, F)` of equation sets
(`Eq → Bool`) defines the class `ModES sat E F` of structures satisfying all equations in `E`
and cofinitely many equations in `F`.
`(E, F)` is a **minimal ES-description** of `V` if `ModES sat E F = V` and whenever
`E' ⊆ E`, `F' ⊆ F` satisfy `ModES sat E' F' = V`, we have `E' = E` and `F \ F'` is finite.

We formalize:
1. **Finite-Modification Invariance & Vacuity of Finite `F`**:
   - Modifying `F` by finitely many equations preserves `ModES sat E F`; in particular,
     finite `F` is vacuous (`ModES sat E F = ModES sat E ∅`).
2. **Sufficiency & Necessity for Minimal ES-Descriptions**:
   - Finite-`F` irredundancy sufficiency: when `F` is finite and `ModES sat E F = V`,
     irredundancy of every `e ∈ E` guarantees `IsMinimalES sat V E F`.
   - General necessity: if `IsMinimalES sat V E F`, then dropping any `e ∈ E` or any
     infinite subset `D ⊆ F` strictly changes `ModES`.
3. **Upward-Stable Sequence Obstruction (Steinberg's Criterion)**:
   - For any sequence `seq : Nat → Eq` with left inverse `idx : Eq → Nat` that is
     upward-stable (`∀ m n, sat m (seq n) → sat m (seq (n+1))`), the even subsequence
     `Feven = {seq (2k)}` removes infinitely many equations from `F = {seq n}` while
     defining the exact same class `ModES sat E Feven = ModES sat E F`; hence `(E, F)`
     is **never** a minimal ES-description.
4. **Concrete Non-Degenerate Witnesses in Finite Semigroups (`FinSemigroup`)**:
   - Positive witness: `({eqComm}, ∅)` is a minimal ES-description of finite commutative
     semigroups (`sgZ2` is in, `sgL2` is out).
   - Negative witness: the classic Eilenberg–Schützenberger group-defining sequence
     `eqGroup n` (`x^{(n+1)!} y = y ∧ y x^{(n+1)!} = y`) is upward-stable, defines a
     non-trivial proper pseudovariety (`sgZ2` is in, `sgL2` is out), and
     `(∅, {eqGroup n | n ∈ ℕ})` is **not** a minimal ES-description.
-/

namespace OMA.S_mo_475599

/-! ### 1. Eilenberg–Schützenberger Descriptions and Minimality -/

/-- Empty set of equations. -/
def emptySet {α : Type} : α → Bool := fun _ => false

/-- Subset relation on Boolean equation sets. -/
def SubSet {α : Type} (A B : α → Bool) : Prop :=
  ∀ x, A x = true → B x = true

/-- Set difference `A \ B` on Boolean equation sets. -/
def diffSet {α : Type} (A B : α → Bool) : α → Bool :=
  fun x => A x && !B x

/-- Remove a single element `e` from `E`. -/
def eraseSet {α : Type} [DecidableEq α] (E : α → Bool) (e : α) : α → Bool :=
  fun x => E x && decide (x ≠ e)

/-- `S` is finite if contained in some finite list. -/
def IsFinite {α : Type} (S : α → Bool) : Prop :=
  ∃ L : List α, ∀ x, S x = true → x ∈ L

/-- `S` is infinite if no finite list contains all of `S`. -/
def IsInfinite {α : Type} (S : α → Bool) : Prop :=
  ∀ L : List α, ∃ x, S x = true ∧ x ∉ L

/-- `A` is contained in `B` up to finitely many exceptions (equivalently `A \ B` is finite). -/
def AlmostSub {α : Type} (A B : α → Bool) : Prop :=
  ∃ L : List α, ∀ x, A x = true → x ∉ L → B x = true

/-- Property `P` holds for cofinitely many elements of `F` (all outside a finite list `L`). -/
def SatCofinite {α : Type} (F : α → Bool) (P : α → Prop) : Prop :=
  ∃ L : List α, ∀ x, F x = true → x ∉ L → P x

/-- Eilenberg–Schützenberger class defined by `(E, F)`:
    all structures satisfying every equation in `E` and cofinitely many equations in `F`. -/
def ModES {M Eq : Type} (sat : M → Eq → Prop) (E F : Eq → Bool) : M → Prop :=
  fun m => (∀ e, E e = true → sat m e) ∧ SatCofinite F (sat m)

/-- Pointwise equivalence of two classes of structures. -/
def ClassEq {M : Type} (U V : M → Prop) : Prop :=
  ∀ m, U m ↔ V m

/-- `(E, F)` is an Eilenberg–Schützenberger minimal description of `V` (MO #475599):
    1. `ModES sat E F` coincides with `V`;
    2. for any `E' ⊆ E` and `F' ⊆ F` with `ModES sat E' F' = V`, we have `E' = E`
       pointwise and `F \ F'` is finite (`AlmostSub F F'`). -/
def IsMinimalES {M Eq : Type} (sat : M → Eq → Prop)
    (V : M → Prop) (E F : Eq → Bool) : Prop :=
  ClassEq (ModES sat E F) V ∧
  ∀ (E' F' : Eq → Bool), SubSet E' E → SubSet F' F →
    ClassEq (ModES sat E' F') V →
    (∀ e, E e = E' e) ∧ AlmostSub F F'

/-! ### 2. Concrete Finite Semigroups and Semigroup Equations -/

/-- A nonempty finite semigroup on `Fin size`. -/
structure FinSemigroup where
  size : Nat
  pos : 0 < size
  mul : Fin size → Fin size → Fin size
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

/-- Positive power `x^{k+1}` in a finite semigroup. -/
def FinSemigroup.powSucc (S : FinSemigroup) (x : Fin S.size) : Nat → Fin S.size
  | 0 => x
  | k + 1 => S.mul (S.powSucc x k) x

/-- Factorial `n!`. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Equations for finite semigroups:
    - `eqComm`: `x * y = y * x`
    - `eqGroup n`: `x^{(n+1)!} * y = y ∧ y * x^{(n+1)!} = y` (Eilenberg–Schützenberger sequence) -/
inductive SemigroupEq : Type
  | eqComm : SemigroupEq
  | eqGroup : Nat → SemigroupEq
  deriving DecidableEq

/-- Satisfaction of `SemigroupEq` in a finite semigroup. -/
def sgSat (S : FinSemigroup) : SemigroupEq → Prop
  | SemigroupEq.eqComm => ∀ x y : Fin S.size, S.mul x y = S.mul y x
  | SemigroupEq.eqGroup n =>
      ∀ x y : Fin S.size,
        S.mul (S.powSucc x (natFact (n + 1) - 1)) y = y ∧
        S.mul y (S.powSucc x (natFact (n + 1) - 1)) = y

/-- Concrete finite semigroup `ℤ₂` (order-2 cyclic group). -/
def sgZ2 : FinSemigroup where
  size := 2
  pos := by decide
  mul a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  mul_assoc a b c := by
    apply Fin.ext
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- Concrete 2-element left-zero semigroup `L₂` (`x * y = x`). -/
def sgL2 : FinSemigroup where
  size := 2
  pos := by decide
  mul a _ := a
  mul_assoc _ _ _ := rfl

/-- The equation set `{eqComm}`. -/
def eqSetComm : SemigroupEq → Bool
  | SemigroupEq.eqComm => true
  | SemigroupEq.eqGroup _ => false

/-- The infinite Eilenberg–Schützenberger group-defining sequence `{eqGroup n | n ∈ ℕ}`. -/
def eqSetGroupSeq : SemigroupEq → Bool
  | SemigroupEq.eqComm => false
  | SemigroupEq.eqGroup _ => true

/-! ### 3. Main Theorem -/

/--
**Main Theorem (MO #475599)**:
1. **Finite-Modification Invariance & Vacuity of Finite `F`**:
   - If `AlmostSub F₁ F₂` and `AlmostSub F₂ F₁`, then `ModES sat E F₁ = ModES sat E F₂`.
   - If `IsFinite F`, then `ModES sat E F = ModES sat E ∅`.
2. **Sufficiency & Necessity for Minimal ES-Descriptions**:
   - Finite-`F` irredundancy sufficiency: if `IsFinite F`, `ModES sat E F = V`, and every
     `e ∈ E` has a counterexample outside `V` satisfying `E \ {e}`, then `IsMinimalES sat V E F`.
   - General necessity: if `IsMinimalES sat V E F`, then neither any `e ∈ E` nor any
     infinite subset `D ⊆ F` can be removed without changing `ModES`.
3. **Upward-Stable Sequence Obstruction (Steinberg's Criterion)**:
   - For any sequence `seq : Nat → Eq` with left inverse `idx : Eq → Nat` that is
     upward-stable (`∀ m n, sat m (seq n) → sat m (seq (n+1))`), setting
     `F e := decide (seq (idx e) = e)` and `Feven e := decide (seq (idx e) = e ∧ idx e % 2 = 0)`,
     we have `SubSet Feven F`, `IsInfinite (diffSet F Feven)`,
     `ClassEq (ModES sat E Feven) (ModES sat E F)`, and `¬ IsMinimalES sat (ModES sat E F) E F`.
4. **Concrete Non-Degenerate Witnesses in `FinSemigroup`**:
   - Positive: `({eqComm}, ∅)` is a minimal ES-description of finite commutative semigroups,
     containing `sgZ2` and excluding `sgL2`.
   - Negative: `eqGroup` is upward-stable, `(∅, eqSetGroupSeq)` defines a non-trivial proper
     pseudovariety containing `sgZ2` and excluding `sgL2`, and
     `¬ IsMinimalES sgSat (ModES sgSat emptySet eqSetGroupSeq) emptySet eqSetGroupSeq`.
-/
theorem main :
    -- Part 1: Finite-modification invariance & vacuity of finite F
    (∀ {M Eq : Type} (sat : M → Eq → Prop) (E F₁ F₂ : Eq → Bool),
      AlmostSub F₁ F₂ → AlmostSub F₂ F₁ →
      ClassEq (ModES sat E F₁) (ModES sat E F₂)) ∧
    (∀ {M Eq : Type} (sat : M → Eq → Prop) (E F : Eq → Bool),
      IsFinite F → ClassEq (ModES sat E F) (ModES sat E emptySet)) ∧
    -- Part 2: Finite-F sufficiency & general necessity for minimal ES-descriptions
    (∀ {M Eq : Type} [DecidableEq Eq] (sat : M → Eq → Prop) (V : M → Prop) (E F : Eq → Bool),
      IsFinite F →
      ClassEq (ModES sat E F) V →
      (∀ e, E e = true → ∃ m, ¬ V m ∧ ∀ x, E x = true → x ≠ e → sat m x) →
      IsMinimalES sat V E F) ∧
    (∀ {M Eq : Type} [DecidableEq Eq] (sat : M → Eq → Prop) (V : M → Prop) (E F : Eq → Bool),
      IsMinimalES sat V E F →
      (∀ e, E e = true → ¬ ClassEq (ModES sat (eraseSet E e) F) V) ∧
      (∀ D : Eq → Bool, SubSet D F → IsInfinite D →
        ¬ ClassEq (ModES sat E (diffSet F D)) V)) ∧
    -- Part 3: Upward-stable sequence obstruction (Steinberg's criterion)
    (∀ {M Eq : Type} [DecidableEq Eq] (sat : M → Eq → Prop) (E : Eq → Bool)
      (seq : Nat → Eq) (idx : Eq → Nat),
      (∀ n, idx (seq n) = n) →
      (∀ m n, sat m (seq n) → sat m (seq (n + 1))) →
      let F : Eq → Bool := fun e => decide (seq (idx e) = e)
      let Feven : Eq → Bool := fun e => decide (seq (idx e) = e ∧ idx e % 2 = 0)
      SubSet Feven F ∧
      IsInfinite (diffSet F Feven) ∧
      ClassEq (ModES sat E Feven) (ModES sat E F) ∧
      ¬ IsMinimalES sat (ModES sat E F) E F) ∧
    -- Part 4: Concrete positive & negative witnesses on FinSemigroup
    (ModES sgSat eqSetComm emptySet sgZ2 ∧
     ¬ ModES sgSat eqSetComm emptySet sgL2 ∧
     IsMinimalES sgSat (ModES sgSat eqSetComm emptySet) eqSetComm emptySet ∧
     (∀ (S : FinSemigroup) (n : Nat),
       sgSat S (SemigroupEq.eqGroup n) → sgSat S (SemigroupEq.eqGroup (n + 1))) ∧
     ModES sgSat emptySet eqSetGroupSeq sgZ2 ∧
     ¬ ModES sgSat emptySet eqSetGroupSeq sgL2 ∧
     ¬ IsMinimalES sgSat (ModES sgSat emptySet eqSetGroupSeq) emptySet eqSetGroupSeq) := by
  sorry

end OMA.S_mo_475599
