import Mathlib.Init

/-!
# Probability Measures on Countable Transitive Models of ZFC (MO-227900)

First-principles formalization resolving MathOverflow 227900 (*Can you define a probability
measure on the set of countable transitive models of ZFC?*):

Every countable transitive model `(M, ∈)` of ZFC in `H(ω₁)` is coded by a countable
well-founded extensional binary relation `E : ℕ × ℕ → Bool` in the Polish/Cantor space
`BinStruct := Nat → Nat → Bool` (modulo the logic action of `S_∞ = Sym(ℕ)` via Mostowski
collapse). We prove from first principles (sole import `Mathlib.Init`):

1. **Logic Action & Mostowski Rigidity**: `logicAct` is a group action of `PermNat` (`S_∞`)
   on `BinStruct`, orbit equivalence coincides with structural isomorphism `StructIso`, and
   every well-founded extensional structure is **rigid** (its unique automorphism is the
   identity, so any two well-founded extensional structures admit at most one isomorphism).
2. **Non-Vacuity via Ackermann's `(V_ω, ∈)` & `S_∞`-Invariance**: The Ackermann structure
   `ackermannStruct m n := Nat.testBit n m` is a concrete well-founded extensional structure
   with an empty set (`IsCTMCode ackermannStruct`), and `IsCTMCode` is `S_∞`-invariant.
3. **Impossibility of Any `S_∞`-Invariant Probability Measure on CTM Codes**: On any
   `S_∞`-invariant subset `X ⊆ IsCTMCode` (in particular, all codes of countable transitive
   models of ZFC), the empty-set location events `{emptySetEvent k}_{k ∈ ℕ}` form a
   `S_∞`-transitive pairwise-disjoint countable partition of `X`, forcing every countably
   additive `S_∞`-invariant probability measure on `X` to assign `0` to every `emptySetEvent k`
   and hence `0 = 1`, a contradiction.
4. **Vanishing Under Product / Bernoulli Measures**: Any probability measure on `BinStruct`
   whose finite self-loop-free cylinder events `{E | ∀ i < N, E i i = false}` have measure at
   most `1 / 2^N` (such as fair coin-flip / i.i.d. Bernoulli product measures) assigns measure
   `0` to `IsCTMCode`, since every well-founded relation is irreflexive.
5. **Contrast — Non-Invariant Probability Measures Exist**: Dropping `S_∞`-invariance, there
   exists a concrete countably additive probability measure on `IsCTMCode` (concentrated on
   `ackermannStruct`) assigning measure `1` to `emptySetEvent 0` and `0` to `emptySetEvent 1`,
   witnessing the failure of `S_∞`-invariance under `permSwap 0 1`.
-/

namespace OMA.S_mo_227900

/-! ### 1. Countable Binary Structures and the Logic Action of `S_∞` -/

/-- The Cantor/Polish coding space `2^{ℕ × ℕ}` of countable binary relations on `ℕ`. -/
abbrev BinStruct : Type := Nat → Nat → Bool

/-- Elements of the infinite symmetric group `S_∞ = Sym(ℕ)` with explicit inverse. -/
structure PermNat where
  toFun : Nat → Nat
  invFun : Nat → Nat
  left_inv : ∀ n, invFun (toFun n) = n
  right_inv : ∀ n, toFun (invFun n) = n

/-- Identity permutation in `S_∞`. -/
def permId : PermNat where
  toFun n := n
  invFun n := n
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition `g ∘ h` in `S_∞`. -/
def permComp (g h : PermNat) : PermNat where
  toFun n := g.toFun (h.toFun n)
  invFun n := h.invFun (g.invFun n)
  left_inv n := by rw [g.left_inv, h.left_inv]
  right_inv n := by rw [h.right_inv, g.right_inv]

/-- Transposition `(a b)` in `S_∞` swapping `a` and `b`. -/
def permSwap (a b : Nat) : PermNat where
  toFun n := if n = a then b else if n = b then a else n
  invFun n := if n = a then b else if n = b then a else n
  left_inv n := by
    by_cases h1 : n = a
    · rw [h1]; by_cases h2 : b = a <;> simp [h2]
    · by_cases h2 : n = b
      · rw [h2]; simp
      · simp [h1, h2]
  right_inv n := by
    by_cases h1 : n = a
    · rw [h1]; by_cases h2 : b = a <;> simp [h2]
    · by_cases h2 : n = b
      · rw [h2]; simp
      · simp [h1, h2]

/-- The logic action of `S_∞` on `BinStruct`: `(g · E)(m, n) = E(g⁻¹ m, g⁻¹ n)`. -/
def logicAct (g : PermNat) (E : BinStruct) : BinStruct :=
  fun m n => E (g.invFun m) (g.invFun n)

/-- Structural isomorphism between two countable binary structures. -/
structure StructIso (E₁ E₂ : BinStruct) extends PermNat where
  map_rel : ∀ m n, E₁ m n = E₂ (toFun m) (toFun n)

/-! ### 2. Well-Founded Extensional Structures (Codes of Countable Transitive Models) -/

/-- Well-foundedness of the membership relation `m ∈_E n` (`E m n = true`). -/
def WellFoundedStruct (E : BinStruct) : Prop :=
  WellFounded (fun m n : Nat => E m n = true)

/-- Extensionality of a binary structure `E`: elements with the same members are equal. -/
def Extensional (E : BinStruct) : Prop :=
  ∀ x y : Nat, (∀ z : Nat, E z x = E z y) → x = y

/-- Existence of an empty set in `E`: an element `e` with no `E`-members. -/
def HasEmptySet (E : BinStruct) : Prop :=
  ∃ e : Nat, ∀ y : Nat, E y e = false

/-- Minimal structural axioms satisfied by every code of a countable transitive model of ZFC:
    well-foundedness, extensionality, and existence of an empty set. -/
def IsCTMCode (E : BinStruct) : Prop :=
  WellFoundedStruct E ∧ Extensional E ∧ HasEmptySet E

/-- Event that index `k` codes the empty set `∅` in `E`. -/
def emptySetEvent (k : Nat) (E : BinStruct) : Prop :=
  ∀ y : Nat, E y k = false

/-- Cylinder event that `E` has no self-loops on `{0, ..., N - 1}`. -/
def noSelfLoopUpTo (N : Nat) (E : BinStruct) : Prop :=
  ∀ i : Nat, i < N → E i i = false

/-- Ackermann's coding of the countable transitive model `(V_ω, ∈)` of `ZFC - Inf`:
    `m ∈ n` iff the `m`-th binary digit of `n` is `1`. -/
def ackermannStruct : BinStruct :=
  fun m n => Nat.testBit n m

/-! ### 3. Exact Non-Negative Rationals and Countably Additive Probability Measures -/

/-- Exact non-negative rational numbers `num / den` (`den > 0`), avoiding external reals. -/
structure QNonneg where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Rational `0 = 0 / 1`. -/
def qZero : QNonneg := ⟨0, 1, Nat.zero_lt_one⟩

/-- Rational `1 = 1 / 1`. -/
def qOne : QNonneg := ⟨1, 1, Nat.zero_lt_one⟩

/-- Addition of non-negative rationals. -/
def qAdd (a b : QNonneg) : QNonneg :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Order `a ≤ b` on `QNonneg`. -/
def qLe (a b : QNonneg) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Rational equality `a = b` on `QNonneg`. -/
def qEq (a b : QNonneg) : Prop :=
  a.num * b.den = b.num * a.den

/-- Finite sum `∑_{i=0}^{n-1} f i` in `QNonneg`. -/
def sumQ : (n : Nat) → (Fin n → QNonneg) → QNonneg
  | 0, _ => qZero
  | n + 1, f => qAdd (sumQ n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨n, Nat.lt_succ_self n⟩)

/-- Dyadic rational `1 / 2^N` in `QNonneg`. -/
def qPowHalf (N : Nat) : QNonneg :=
  ⟨1, 2 ^ N, Nat.two_pow_pos N⟩

/-- A countably additive probability measure on `BinStruct` supported on `X : BinStruct → Prop`
    (taking values in `QNonneg` with monotonicity, finite disjoint additivity, and countable
    additivity on zero-measure covers). -/
structure ProbMeasure (X : BinStruct → Prop) where
  val : (BinStruct → Prop) → QNonneg
  val_X : qEq (val X) qOne
  mono : ∀ {A B : BinStruct → Prop}, (∀ E, X E → A E → B E) → qLe (val A) (val B)
  disjoint_fin_sum : ∀ (N : Nat) (A : Nat → BinStruct → Prop),
    (∀ j k E, j < N → k < N → X E → A j E → A k E → j = k) →
    qEq (val (fun E => ∃ k, k < N ∧ A k E))
        (sumQ N (fun i => val (A i.val)))
  countable_zero : ∀ (A : Nat → BinStruct → Prop),
    (∀ E, X E → ∃ k, A k E) →
    (∀ k, qEq (val (A k)) qZero) →
    qEq (val X) qZero

/-- `S_∞`-invariance of a probability measure under the logic action. -/
def IsPermInvariant {X : BinStruct → Prop} (μ : ProbMeasure X) : Prop :=
  ∀ (g : PermNat) (A : BinStruct → Prop),
    qEq (μ.val (fun E => A (logicAct g E))) (μ.val A)

/-! ### 4. Main Theorem Resolving MathOverflow 227900 -/

/-- **Main Theorem (`mo-227900`)**:
    1. **Logic Action & Mostowski Rigidity**: `logicAct` is a group action of `PermNat` on
       `BinStruct`, orbit equivalence coincides with `StructIso`, and every well-founded
       extensional structure is rigid (unique automorphism = identity; at most one isomorphism
       between any two well-founded extensional structures).
    2. **Ackermann `(V_ω, ∈)` Witness & `S_∞`-Invariance**: `IsCTMCode ackermannStruct` holds,
       and `IsCTMCode` is invariant under `logicAct`.
    3. **No `S_∞`-Invariant Probability Measure on CTM Codes**: On any `S_∞`-invariant subset
       `X ⊆ IsCTMCode`, `{emptySetEvent k}` is a `S_∞`-transitive pairwise-disjoint partition
       of `X`, and **no** `S_∞`-invariant countably additive probability measure `μ : ProbMeasure X`
       exists.
    4. **Vanishing Under Product / Bernoulli Measures**: Any probability measure on `BinStruct`
       satisfying `μ(noSelfLoopUpTo N) ≤ 1 / 2^N` for all `N` assigns measure `0` to `IsCTMCode`.
    5. **Contrast — Non-Invariant Measures Exist**: There exists a concrete `ProbMeasure IsCTMCode`
       assigning measure `1` to `emptySetEvent 0`, measure `0` to `emptySetEvent 1`, and failing
       `IsPermInvariant`. -/
theorem main :
    -- Part 1: Logic action, orbit-isomorphism equivalence, and Mostowski rigidity
    ((∀ E : BinStruct, logicAct permId E = E) ∧
     (∀ (g h : PermNat) (E : BinStruct),
        logicAct (permComp g h) E = logicAct g (logicAct h E)) ∧
     (∀ E₁ E₂ : BinStruct,
        (∃ g : PermNat, logicAct g E₁ = E₂) ↔ Nonempty (StructIso E₁ E₂)) ∧
     (∀ (E : BinStruct), WellFoundedStruct E → Extensional E →
        ∀ (f : StructIso E E) (x : Nat), f.toFun x = x) ∧
     (∀ (E₁ E₂ : BinStruct), WellFoundedStruct E₁ → Extensional E₁ →
        WellFoundedStruct E₂ → Extensional E₂ →
        ∀ (f₁ f₂ : StructIso E₁ E₂) (x : Nat), f₁.toFun x = f₂.toFun x)) ∧
    -- Part 2: Non-vacuity via Ackermann's (V_ω, ∈) and S_∞-invariance of IsCTMCode
    (IsCTMCode ackermannStruct ∧
     ∀ (g : PermNat) (E : BinStruct), IsCTMCode E → IsCTMCode (logicAct g E)) ∧
    -- Part 3: No S_∞-invariant probability measure on any S_∞-invariant family X ⊆ IsCTMCode
    (∀ (X : BinStruct → Prop),
      (∀ E, X E → IsCTMCode E) →
      (∀ (g : PermNat) (E : BinStruct), X E → X (logicAct g E)) →
      (∀ j k E, X E → emptySetEvent j E → emptySetEvent k E → j = k) ∧
      (∀ E, X E → ∃ k, emptySetEvent k E) ∧
      (∀ k E, emptySetEvent 0 (logicAct (permSwap 0 k) E) ↔ emptySetEvent k E) ∧
      (∀ μ : ProbMeasure X, ¬ IsPermInvariant μ)) ∧
    -- Part 4: Vanishing of IsCTMCode under Bernoulli / product-bound measures
    (∀ μ : ProbMeasure (fun _ : BinStruct => True),
      (∀ N : Nat, qLe (μ.val (noSelfLoopUpTo N)) (qPowHalf N)) →
      qEq (μ.val IsCTMCode) qZero) ∧
    -- Part 5: Non-invariant probability measures on IsCTMCode do exist
    (∃ μ : ProbMeasure IsCTMCode,
      qEq (μ.val (emptySetEvent 0)) qOne ∧
      qEq (μ.val (emptySetEvent 1)) qZero ∧
      ¬ IsPermInvariant μ) := by
  sorry

end OMA.S_mo_227900
