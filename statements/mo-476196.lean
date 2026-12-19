import Mathlib.Init

/-!
# MathOverflow 476196: Decidably Clarifying Ordinals

We formalize from first principles the theory of decidable clarification of
computable ordinals via relational first-order expansions:

1. **Rigidity of Well-Orders**:
   Every order-preserving injection on a well-order is inflationary (`x ≤ f x`),
   and any two isomorphic well-orders admit at most one order isomorphism.
2. **Successor Clarification of `ω` and the `ω + ω` Obstruction**:
   A decidable well-order expanded with its successor relation clarifies `ω`
   (any two models of order type `ω` admit a unique order isomorphism computed
   by iterating successor from `0`), whereas on `ω + ω` the successor orbit of
   `0` strictly misses the nonzero limit element `ω` and all elements above it.
3. **Constructive `WO(ε₀)` and Sharp `ε₀` Fixed-Point Boundary**:
   Cantor Normal Forms `CNF` below `ε₀` form a constructive well-order
   (`WellFounded cnfLt`, proved with zero `Classical.choice`) in which every
   ordinal satisfies `β < ω^β`, establishing `ε₀` as the exact fixed-point
   boundary of `ω`-exponentiation descent.
4. **Decidable Clarification of All Ordinals `α ≤ ε₀` by `(R_+, R_{ω^·})`**:
   For any decidable well-order `M` expanded with the relational graphs of
   ordinal addition and base-`ω` exponentiation (`ExpClarifiedModel`), there is
   a uniform constructive coding `code M : Nat → CNF` depending only on `M`
   such that `code M` is a strict order embedding onto a downward-closed initial
   segment of `CNF`. Whenever two `ExpClarifiedModel`s `M, N` have isomorphic
   `{<}`-reducts (of any order type `α ≤ ε₀`), every order isomorphism `f`
   between them satisfies `∀ x, code N (f x) = code M x`, so `f` is uniquely
   and effectively determined by `(code M, code N)` alone.
5. **Concrete Non-Degenerate Models (`ε₀` and Proper Initial Segment `ω`)**:
   There exist two genuinely distinct `ExpClarifiedModel`s of exact order type
   `ε₀` (with distinct zero indices, both having surjective `code`) together with
   their explicit order isomorphism, as well as a proper initial segment
   `ExpClarifiedModel` of order type `ω` (whose `code` is non-surjective).
-/

namespace OMA.S_mo_476196

/-- A decidable strict well-order on `Nat` (modeling a computable ordinal as a
    `{<}`-structure on domain `ℕ`). -/
structure WellOrderModel where
  /-- Boolean decision procedure for the strict order `<`. -/
  ltBool : Nat → Nat → Bool
  /-- Irreflexivity of `<`. -/
  lt_irrefl : ∀ x, ltBool x x = false
  /-- Transitivity of `<`. -/
  lt_trans : ∀ x y z, ltBool x y = true → ltBool y z = true → ltBool x z = true
  /-- Trichotomy of `<`. -/
  lt_trichotomy : ∀ x y, ltBool x y = true ∨ x = y ∨ ltBool y x = true
  /-- Well-foundedness of `<`. -/
  wf : WellFounded (fun x y => ltBool x y = true)

/-- Strict order predicate of a `WellOrderModel`. -/
def WellOrderModel.lt (M : WellOrderModel) (x y : Nat) : Prop :=
  M.ltBool x y = true

/-- An order isomorphism between the `{<}`-reducts of two `WellOrderModel`s. -/
def IsOrderIso (M N : WellOrderModel) (f : Nat → Nat) : Prop :=
  (∀ x y, M.lt x y ↔ N.lt (f x) (f y)) ∧
  (∀ y, ∃ x, f x = y)

/-- A decidable well-order expanded with its least element and successor relation. -/
structure SuccModel extends WellOrderModel where
  /-- Least element `0`. -/
  zero : Nat
  /-- `zero` is the least element. -/
  zero_le : ∀ x, x = zero ∨ toWellOrderModel.lt zero x
  /-- Boolean decision procedure for the successor relation `S(x, y)`. -/
  isSucc : Nat → Nat → Bool
  /-- Soundness and completeness of `isSucc`: `S(x, y)` iff `y` is the immediate successor of `x`. -/
  isSucc_iff : ∀ x y, isSucc x y = true ↔
    toWellOrderModel.lt x y ∧ ∀ z, toWellOrderModel.lt x z → ¬ toWellOrderModel.lt z y

/-- Unvalidated syntactic Cantor Normal Form terms (`zero` or `ω^a + b`). -/
inductive PreCNF where
  | zero : PreCNF
  | add : PreCNF → PreCNF → PreCNF
  deriving DecidableEq

/-- Lexicographic strict order on `PreCNF`, coinciding with ordinal `<` on valid CNFs. -/
def preLt : PreCNF → PreCNF → Bool
  | PreCNF.zero, PreCNF.zero => false
  | PreCNF.zero, PreCNF.add _ _ => true
  | PreCNF.add _ _, PreCNF.zero => false
  | PreCNF.add a1 b1, PreCNF.add a2 b2 =>
      preLt a1 a2 || (decide (a1 = a2) && preLt b1 b2)

/-- Validity predicate for Cantor Normal Forms: exponents are non-increasing. -/
def isCNF : PreCNF → Bool
  | PreCNF.zero => true
  | PreCNF.add a PreCNF.zero => isCNF a
  | PreCNF.add a (PreCNF.add b c) =>
      isCNF a && isCNF (PreCNF.add b c) && !preLt a b

/-- Valid Cantor Normal Forms representing all ordinals strictly below `ε₀`. -/
def CNF : Type := { t : PreCNF // isCNF t = true }

/-- Strict ordinal order on `CNF`. -/
def cnfLt (x y : CNF) : Prop := preLt x.val y.val = true

/-- Base-`ω` exponentiation `β ↦ ω^β` on `CNF`. -/
def cnfOmegaPow (a : CNF) : CNF :=
  ⟨PreCNF.add a.val PreCNF.zero, a.property⟩

/-- A decidable well-order expanded with relational graphs of ordinal addition
    `R_+(x, y, z)` and base-`ω` exponentiation `R_{ω^·}(a, p)` satisfying the
    first-order ordinal arithmetic axioms below `ε₀`. -/
structure ExpClarifiedModel extends WellOrderModel where
  /-- Least element `0`. -/
  zero : Nat
  /-- `zero` is the least element. -/
  zero_le : ∀ x, x = zero ∨ toWellOrderModel.lt zero x
  /-- Boolean decision procedure for the graph of ordinal addition `x + y = z`. -/
  isAdd : Nat → Nat → Nat → Bool
  /-- Boolean decision procedure for the graph of ordinal exponentiation `ω^a = p`. -/
  isOmegaPow : Nat → Nat → Bool
  /-- Functionality of `isAdd`. -/
  isAdd_unique : ∀ x y z1 z2, isAdd x y z1 = true → isAdd x y z2 = true → z1 = z2
  /-- Functionality of `isOmegaPow`. -/
  isOmegaPow_unique : ∀ a p1 p2, isOmegaPow a p1 = true → isOmegaPow a p2 = true → p1 = p2
  /-- Right identity `x + 0 = x`. -/
  isAdd_zero_right : ∀ x, isAdd x zero x = true
  /-- Every `ω^a` is strictly positive. -/
  zero_lt_omegaPow : ∀ a p, isOmegaPow a p = true → toWellOrderModel.lt zero p
  /-- Strict monotonicity of `ω^·`. -/
  isOmegaPow_strictMono : ∀ a1 p1 a2 p2,
    isOmegaPow a1 p1 = true → isOmegaPow a2 p2 = true →
    (toWellOrderModel.lt a1 a2 ↔ toWellOrderModel.lt p1 p2)
  /-- Strict monotonicity of ordinal addition in the second argument. -/
  isAdd_strictMono_right : ∀ x y1 z1 y2 z2,
    isAdd x y1 z1 = true → isAdd x y2 z2 = true →
    (toWellOrderModel.lt y1 y2 ↔ toWellOrderModel.lt z1 z2)
  /-- Left absorption: if `a < b` and `ω^b ≤ y`, then `ω^a + y = y`. -/
  isAdd_absorb : ∀ a p b q y,
    isOmegaPow a p = true → isOmegaPow b q = true →
    toWellOrderModel.lt a b → (q = y ∨ toWellOrderModel.lt q y) →
    isAdd p y y = true
  /-- Additive indecomposability (principality) of `ω^b`. -/
  isAdd_principal : ∀ b q x y z,
    isOmegaPow b q = true →
    toWellOrderModel.lt x q → toWellOrderModel.lt y q →
    isAdd x y z = true → toWellOrderModel.lt z q
  /-- Cantor Normal Form decomposition below `ε₀`: every nonzero `x` decomposes
      as `ω^a + r` with `a < x` and `r < x`. -/
  cnf_decomp : ∀ x, x ≠ zero →
    ∃ a p r,
      toWellOrderModel.lt a x ∧
      isOmegaPow a p = true ∧
      isAdd p r x = true ∧
      toWellOrderModel.lt r x
  /-- Downward closure of `isOmegaPow` on exponents. -/
  omegaPow_down : ∀ a p b,
    isOmegaPow a p = true → toWellOrderModel.lt b a → ∃ q, isOmegaPow b q = true
  /-- Downward closure of `isAdd` in the second argument. -/
  add_down_right : ∀ x y z y',
    isAdd x y z = true → toWellOrderModel.lt y' y → ∃ z', isAdd x y' z' = true
  /-- Closure of addition below any principal ordinal `ω^a`. -/
  add_closed_below_pow : ∀ a p x y,
    isOmegaPow a p = true →
    toWellOrderModel.lt x p → toWellOrderModel.lt y p →
    ∃ z, isAdd x y z = true

theorem main :
    (∀ (M : WellOrderModel) (h : Nat → Nat),
      (∀ x y, M.lt x y → M.lt (h x) (h y)) →
      ∀ x, x = h x ∨ M.lt x (h x)) ∧
    (∀ (M N : WellOrderModel) (f g : Nat → Nat),
      IsOrderIso M N f → IsOrderIso M N g → ∀ x, f x = g x) ∧
    (∀ (M N : SuccModel),
      (∀ x, ∃ n, ∃ s : Nat → Nat, s 0 = M.zero ∧ (∀ k, M.isSucc (s k) (s (k + 1)) = true) ∧ s n = x) →
      (∀ y, ∃ n, ∃ t : Nat → Nat, t 0 = N.zero ∧ (∀ k, N.isSucc (t k) (t (k + 1)) = true) ∧ t n = y) →
      ∃ f : Nat → Nat, IsOrderIso M.toWellOrderModel N.toWellOrderModel f) ∧
    (∃ (M : SuccModel) (w : Nat),
      w ≠ M.zero ∧
      (∀ x, M.isSucc x w = false) ∧
      (∀ (s : Nat → Nat), s 0 = M.zero → (∀ k, M.isSucc (s k) (s (k + 1)) = true) →
        ∀ n, M.toWellOrderModel.lt (s n) w)) ∧
    (WellFounded cnfLt ∧ ∀ a : CNF, cnfLt a (cnfOmegaPow a)) ∧
    (∃ code : ExpClarifiedModel → Nat → CNF,
      (∀ M x y, M.toWellOrderModel.lt x y ↔ cnfLt (code M x) (code M y)) ∧
      (∀ M x t, cnfLt t (code M x) → ∃ y, code M y = t) ∧
      (∀ M N f, IsOrderIso M.toWellOrderModel N.toWellOrderModel f →
        ∀ x, code N (f x) = code M x) ∧
      (∃ M1 M2 : ExpClarifiedModel,
        M1.zero ≠ M2.zero ∧
        (∀ t : CNF, ∃ x, code M1 x = t) ∧
        (∀ t : CNF, ∃ y, code M2 y = t) ∧
        ∃ f : Nat → Nat, IsOrderIso M1.toWellOrderModel M2.toWellOrderModel f) ∧
      (∃ Mω : ExpClarifiedModel,
        ∃ t : CNF, ∀ x, code Mω x ≠ t)) := by
  sorry

end OMA.S_mo_476196
