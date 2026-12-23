import Mathlib.Init

/-!
# MathOverflow 470112: Effective Gaps in the c.e. Degrees

We formalize from first principles the order-theoretic and effective structure of
gaps, chains, and antichains in an indexed preorder `(W_e)_{e ∈ ℕ}` (modeling the
c.e. sets under Turing reducibility `≤_T`, which is reflexive and transitive,
neither linear nor antisymmetric on indices):

1. **Structural Theory of Unfilled Gaps**:
   For any `IndexedPreorder` and any unfilled gap `(c, d)` (`c_i < c_{i+1} < d_{i+1} < d_i`
   with no `e` satisfying `∀ i, c_i < e < d_i`):
   - Global strict monotonicity (`i < j → c_i < c_j`, `i < j → d_j < d_i`, `∀ i j, c_i < d_j`);
   - Endpoint-sufficient interval containment (`a < c_0` and `d_0 < b` implies `(a, b)`-gap);
   - Invariance under every strictly increasing subsequence `(c ∘ f, d ∘ f)`;
   - Cofinal non-filling: no `e` lies strictly between `c_i` and `d_i` for infinitely many `i`.
2. **Effective Density of `(a, b)`-Gaps**:
   For any `EffectiveDensePreorder` (an indexed preorder equipped with a Boolean decision
   procedure `leBool` for `≤` and a uniform density witness `mid`), every open interval
   `a < b` admits an explicit primitive-recursive unfilled `(a, b)`-gap.
3. **No Finite Maximal Chains in Dense Open Intervals**:
   In any dense `IndexedPreorder` with `a < b`, no finite list of indices can form a
   maximal chain inside `(a, b)`.
4. **Effective Maximal Chains & Maximal Antichains (EDIT of MO 470112)**:
   For any `EffectiveDensePreorder` and any seed index `a`, explicit primitive-recursive
   greedy selection constructs both a maximal chain containing `a` and a maximal antichain
   containing `a`. Moreover, in any `IndexedPreorder`, any maximal antichain containing an
   element `a` that has an incomparable element `b` must contain at least two mutually
   incomparable, inequivalent elements.
5. **Concrete Non-Degenerate, Non-Linear, Non-Antisymmetric Instantiation**:
   Pairs of dyadic rationals indexed by `ℕ` via Cantor pairing form an
   `EffectiveDensePreorder` with strictly incomparable elements, distinct indices sharing
   the same degree, explicit unfilled `(a, b)`-gaps, and nontrivial maximal antichains.
-/

namespace OMA.S_mo_470112

/-- An indexed preorder on natural-number indices, modeling an indexed family
    `(W_e)_{e ∈ ℕ}` under Turing reducibility (reflexive and transitive,
    neither linear nor antisymmetric on indices). -/
structure IndexedPreorder where
  /-- The preorder relation `x ≤ y` on indices. -/
  le : Nat → Nat → Prop
  /-- Reflexivity of the preorder. -/
  le_refl : ∀ x, le x x
  /-- Transitivity of the preorder. -/
  le_trans : ∀ x y z, le x y → le y z → le x z

/-- Strict order induced by an indexed preorder: `x < y` iff `x ≤ y` and `¬ y ≤ x`. -/
def IndexedPreorder.lt (P : IndexedPreorder) (x y : Nat) : Prop :=
  P.le x y ∧ ¬ P.le y x

/-- Degree equivalence induced by an indexed preorder: `x ≡ y` iff `x ≤ y` and `y ≤ x`. -/
def IndexedPreorder.equiv (P : IndexedPreorder) (x y : Nat) : Prop :=
  P.le x y ∧ P.le y x

/-- Comparability in an indexed preorder: `x ≤ y` or `y ≤ x`. -/
def IndexedPreorder.comp (P : IndexedPreorder) (x y : Nat) : Prop :=
  P.le x y ∨ P.le y x

/-- Density of the strict order induced by an indexed preorder (as in Sacks
    density for the c.e. Turing degrees). -/
def IsDense (P : IndexedPreorder) : Prop :=
  ∀ x y, P.lt x y → ∃ z, P.lt x z ∧ P.lt z y

/-- An unfilled gap in an indexed preorder: a pair of sequences `(c_i), (d_i)`
    with `c_i < c_{i+1} < d_{i+1} < d_i` for all `i`, and no index `e` satisfying
    `c_i < e < d_i` for all `i`. -/
def IsGap (P : IndexedPreorder) (c d : Nat → Nat) : Prop :=
  (∀ i, P.lt (c i) (c (i + 1)) ∧ P.lt (c (i + 1)) (d (i + 1)) ∧ P.lt (d (i + 1)) (d i)) ∧
  ¬ ∃ e, ∀ i, P.lt (c i) e ∧ P.lt e (d i)

/-- An unfilled `(a, b)`-gap: an unfilled gap whose sequences lie strictly inside
    the open interval `(a, b)`. -/
def IsIntervalGap (P : IndexedPreorder) (a b : Nat) (c d : Nat → Nat) : Prop :=
  IsGap P c d ∧ ∀ i, P.lt a (c i) ∧ P.lt (d i) b

/-- A chain of indices in an indexed preorder. -/
def IsChain (P : IndexedPreorder) (S : Nat → Prop) : Prop :=
  ∀ x y, S x → S y → P.comp x y

/-- A maximal chain of indices: any index comparable with all members of `S`
    is degree-equivalent to some member of `S`. -/
def IsMaximalChain (P : IndexedPreorder) (S : Nat → Prop) : Prop :=
  IsChain P S ∧ ∀ e, (∀ x, S x → P.comp x e) → ∃ x, S x ∧ P.equiv x e

/-- A chain contained in the open interval `(a, b)`. -/
def IsIntervalChain (P : IndexedPreorder) (a b : Nat) (S : Nat → Prop) : Prop :=
  (∀ x, S x → P.lt a x ∧ P.lt x b) ∧ IsChain P S

/-- A maximal chain inside the open interval `(a, b)`. -/
def IsMaximalIntervalChain (P : IndexedPreorder) (a b : Nat) (S : Nat → Prop) : Prop :=
  IsIntervalChain P a b S ∧
  ∀ e, P.lt a e → P.lt e b → (∀ x, S x → P.comp x e) → ∃ x, S x ∧ P.equiv x e

/-- An antichain of indices: comparable members must be degree-equivalent. -/
def IsAntichain (P : IndexedPreorder) (S : Nat → Prop) : Prop :=
  ∀ x y, S x → S y → P.comp x y → P.equiv x y

/-- A maximal antichain of indices: every index is comparable with some member
    of `S`. -/
def IsMaximalAntichain (P : IndexedPreorder) (S : Nat → Prop) : Prop :=
  IsAntichain P S ∧ ∀ e, ∃ x, S x ∧ P.comp x e

/-- An indexed preorder equipped with a Boolean decision procedure for `≤` and
    a uniform density witness function `mid`. -/
structure EffectiveDensePreorder extends IndexedPreorder where
  /-- Boolean decision procedure for the preorder relation `≤`. -/
  leBool : Nat → Nat → Bool
  /-- Soundness and completeness of `leBool`. -/
  leBool_iff : ∀ x y, leBool x y = true ↔ le x y
  /-- Uniform density witness: maps `x < y` to an index strictly between them. -/
  mid : Nat → Nat → Nat
  /-- Correctness of the uniform density witness. -/
  mid_spec : ∀ x y, toIndexedPreorder.lt x y → toIndexedPreorder.lt x (mid x y) ∧ toIndexedPreorder.lt (mid x y) y

theorem main :
    (∀ (P : IndexedPreorder) (c d : Nat → Nat),
      IsGap P c d →
        ((∀ i j, i < j → P.lt (c i) (c j)) ∧
         (∀ i j, i < j → P.lt (d j) (d i)) ∧
         (∀ i j, P.lt (c i) (d j))) ∧
        (∀ a b, P.lt a (c 0) → P.lt (d 0) b → IsIntervalGap P a b c d) ∧
        (∀ a b (f : Nat → Nat),
          IsIntervalGap P a b c d →
          (∀ i, f i < f (i + 1)) →
          IsIntervalGap P a b (fun i => c (f i)) (fun i => d (f i))) ∧
        (¬ ∃ e, ∀ n, ∃ i, n ≤ i ∧ P.lt (c i) e ∧ P.lt e (d i))) ∧
    (∀ (P : EffectiveDensePreorder) (a b : Nat),
      P.lt a b → ∃ c d, IsIntervalGap P.toIndexedPreorder a b c d) ∧
    (∀ (P : IndexedPreorder),
      IsDense P →
      ∀ a b, P.lt a b →
        ¬ ∃ L : List Nat, IsMaximalIntervalChain P a b (fun x => x ∈ L)) ∧
    (∀ (P : EffectiveDensePreorder) (a : Nat),
      (∃ C : Nat → Bool,
        C a = true ∧ IsMaximalChain P.toIndexedPreorder (fun x => C x = true)) ∧
      (∃ A : Nat → Bool,
        A a = true ∧ IsMaximalAntichain P.toIndexedPreorder (fun x => A x = true))) ∧
    (∀ (P : IndexedPreorder) (S : Nat → Prop) (a b : Nat),
      IsMaximalAntichain P S → S a → ¬ P.comp a b →
        ∃ y, S y ∧ ¬ P.equiv a y ∧ ¬ P.comp a y) ∧
    (∃ P : EffectiveDensePreorder,
      (∃ a b, ¬ P.comp a b) ∧
      (∃ i j, i ≠ j ∧ P.equiv i j) ∧
      (∃ a b, P.lt a b ∧ ∃ c d, IsIntervalGap P.toIndexedPreorder a b c d) ∧
      (∃ A : Nat → Bool,
        IsMaximalAntichain P.toIndexedPreorder (fun x => A x = true) ∧
        ∃ x y, A x = true ∧ A y = true ∧ ¬ P.comp x y)) := by
  sorry

end OMA.S_mo_470112
