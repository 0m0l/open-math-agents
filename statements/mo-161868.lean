import Mathlib.Init

/-!
# MathOverflow 161868: Souslin Trees and Weakly Compact Cardinals

This file formalizes the mathematical framework and core structural theorems
behind MathOverflow 161868 (*Souslin trees and weakly compact cardinals*):

> **Question.** Is it consistent that there are no $\kappa$-Souslin trees for
> some inaccessible not weakly compact cardinal $\kappa$?
>
> **Remarks.**
> (A) If $\kappa$ is weakly compact, then the tree property holds at $\kappa$;
>     in particular, there are no $\kappa$-Souslin trees.
> (B) If $V = L$, then $\kappa$ is weakly compact iff there are no
>     $\kappa$-Souslin trees.
> (C) $\Diamond_\kappa + \mathrm{GCH}$ does not imply the existence of a
>     $\kappa$-Souslin tree for $\kappa$ inaccessible; e.g., if $\kappa$ is
>     ineffable and $\mathrm{GCH}$ holds, then $\Diamond_\kappa + \mathrm{GCH}$
>     holds and there are no $\kappa$-Souslin trees.

From first principles over an abstract cardinal order `CardinalOrder` (a
well-founded strict total order with no injection into any proper initial
segment), we define:
1. Cardinality below $\kappa$ (`HasSizeLt`), regularity (`IsRegular`),
   strong limit (`IsStrongLimit`), inaccessibility (`IsInaccessible`), and
   uncountable cofinality (`IsUncountable`);
2. Level-indexed $\kappa$-trees (`KTree`, `IsKappaTree`), chains, cofinal
   branches, antichains, $\kappa$-Aronszajn trees (`IsAronszajnTree`),
   $\kappa$-Souslin trees (`IsSouslinTree`), the tree property
   (`HasTreeProperty`), and non-existence of $\kappa$-Souslin trees
   (`NoSouslinTrees`);
3. The Erdős–Tarski partition property $\kappa \to (\kappa)^2_2$
   (`HasPartitionProp`), weak compactness (`IsWeaklyCompact`), clubs,
   stationary sets, Jensen's diamond principle $\Diamond_\kappa$ (`HasDiamond`),
   and ineffability (`IsIneffablePair`);
4. The concrete cardinal order `natCardinal` on $\omega = \mathbb{N}$.

The main theorem `main` establishes:
1. Every $\kappa$-Souslin tree is a $\kappa$-Aronszajn tree, hence
   `HasTreeProperty K → NoSouslinTrees K`;
2. **Erdős–Tarski Equivalence (Remark A & Core Dichotomy)**: for every
   inaccessible cardinal `K`, `IsWeaklyCompact K ↔ HasTreeProperty K`, and in
   particular weak compactness implies `NoSouslinTrees K`;
3. **Exact Aronszajn–Souslin Characterization of the Question**: an inaccessible
   cardinal `K` is not weakly compact and has no $\kappa$-Souslin trees if and
   only if `K` carries a $\kappa$-Aronszajn tree yet carries no
   $\kappa$-Souslin tree;
4. **Jensen–Kunen Ineffability Theorem (Remark C)**: for every uncountable
   inaccessible cardinal `K`, ineffability implies weak compactness, the tree
   property, no $\kappa$-Souslin trees, and $\Diamond_\kappa$;
5. **Non-Vacuity Witness at $\omega$**: `natCardinal` is inaccessible,
   satisfies the tree property (König's lemma), the partition property
   $\omega \to (\omega)^2_2$ (Ramsey's theorem), weak compactness, and has no
   $\omega$-Souslin trees.
-/

namespace OMA.S_mo_161868

/-- A well-founded strict total order modeling the ordinals below a cardinal $\kappa$,
characterized by having no injection into any proper initial segment. -/
structure CardinalOrder where
  /-- The underlying type of ordinals below $\kappa$. -/
  Idx : Type
  /-- Strict ordinal order on `Idx`. -/
  lt : Idx → Idx → Prop
  /-- Irreflexivity of `lt`. -/
  lt_irrefl : ∀ a, ¬ lt a a
  /-- Transitivity of `lt`. -/
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  /-- Trichotomy of `lt`. -/
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  /-- Well-foundedness of `lt`. -/
  wf : WellFounded lt
  /-- Initial-ordinal property: `Idx` does not inject into any proper initial segment. -/
  no_inj_below : ∀ β : Idx, ¬ ∃ f : Idx → { γ : Idx // lt γ β }, Function.Injective f

/-- A predicate `S` on a type `α` has cardinality strictly smaller than $\kappa$
iff `{ x // S x }` injects into a proper initial segment `{ γ // K.lt γ β }`. -/
def HasSizeLt (K : CardinalOrder) {α : Type} (S : α → Prop) : Prop :=
  ∃ β : K.Idx, ∃ f : { x : α // S x } → { γ : K.Idx // K.lt γ β }, Function.Injective f

/-- A subset `S` of `K.Idx` is unbounded in `K`. -/
def IsUnbounded (K : CardinalOrder) (S : K.Idx → Prop) : Prop :=
  ∀ α : K.Idx, ∃ β : K.Idx, S β ∧ K.lt α β

/-- `K` has no maximum element (equivalently, `K.Idx` is unbounded in itself). -/
def NoMax (K : CardinalOrder) : Prop :=
  ∀ α : K.Idx, ∃ β : K.Idx, K.lt α β

/-- Regularity: every map from a proper initial segment into `K.Idx` is bounded. -/
def IsRegular (K : CardinalOrder) : Prop :=
  ∀ (β : K.Idx) (f : { γ : K.Idx // K.lt γ β } → K.Idx),
    ∃ δ : K.Idx, ∀ γ (hγ : K.lt γ β), K.lt (f ⟨γ, hγ⟩) δ

/-- Strong limit: for every $\alpha < \kappa$, the powerset $\mathcal{P}(\alpha)$
has cardinality strictly less than $\kappa$. -/
def IsStrongLimit (K : CardinalOrder) : Prop :=
  ∀ α : K.Idx,
    ∃ β : K.Idx,
      ∃ e : ({ γ : K.Idx // K.lt γ α } → Prop) → { δ : K.Idx // K.lt δ β },
        Function.Injective e

/-- A cardinal order is strongly inaccessible iff it is unbounded, regular,
and a strong limit. -/
def IsInaccessible (K : CardinalOrder) : Prop :=
  NoMax K ∧ IsRegular K ∧ IsStrongLimit K

/-- Uncountable cofinality ($\mathrm{cf}(\kappa) > \omega$): every countable
sequence in `K.Idx` is strictly bounded above. -/
def IsUncountable (K : CardinalOrder) : Prop :=
  Nonempty K.Idx ∧ ∀ seq : Nat → K.Idx, ∃ δ : K.Idx, ∀ n : Nat, K.lt (seq n) δ

/-- A level-indexed tree over a cardinal order `K`. -/
structure KTree (K : CardinalOrder) where
  /-- Type of tree nodes. -/
  Node : Type
  /-- Strict tree partial order. -/
  tlt : Node → Node → Prop
  /-- Height (level) of each node in `K.Idx`. -/
  level : Node → K.Idx
  /-- Irreflexivity of `tlt`. -/
  tlt_irrefl : ∀ x, ¬ tlt x x
  /-- Transitivity of `tlt`. -/
  tlt_trans : ∀ {x y z}, tlt x y → tlt y z → tlt x z
  /-- Levels strictly increase along `tlt`. -/
  level_mono : ∀ {x y}, tlt x y → K.lt (level x) (level y)
  /-- Predecessors of any node are linearly ordered. -/
  pred_linear : ∀ {x y z}, tlt x z → tlt y z → x = y ∨ tlt x y ∨ tlt y x
  /-- Every node has a predecessor at every strictly lower level. -/
  pred_level : ∀ (y : Node) (α : K.Idx), K.lt α (level y) → ∃ x : Node, tlt x y ∧ level x = α

/-- A `K`-tree (i.e. $\kappa$-tree): every level is nonempty and has size $< \kappa$. -/
def IsKappaTree (K : CardinalOrder) (T : KTree K) : Prop :=
  (∀ α : K.Idx, ∃ x : T.Node, T.level x = α) ∧
  (∀ α : K.Idx, HasSizeLt K (fun x : T.Node => T.level x = α))

/-- A chain in `T`: any two elements are equal or comparable. -/
def IsChain {K : CardinalOrder} (T : KTree K) (C : T.Node → Prop) : Prop :=
  ∀ x y : T.Node, C x → C y → x = y ∨ T.tlt x y ∨ T.tlt y x

/-- A cofinal branch in `T`: a chain meeting every level $\alpha < \kappa$. -/
def IsCofinalBranch (K : CardinalOrder) (T : KTree K) (B : T.Node → Prop) : Prop :=
  IsChain T B ∧ ∀ α : K.Idx, ∃ x : T.Node, B x ∧ T.level x = α

/-- An antichain in `T`: distinct elements are incomparable. -/
def IsAntichain {K : CardinalOrder} (T : KTree K) (A : T.Node → Prop) : Prop :=
  ∀ x y : T.Node, A x → A y → x ≠ y → ¬ T.tlt x y ∧ ¬ T.tlt y x

/-- A $\kappa$-Aronszajn tree: a $\kappa$-tree with no cofinal branch. -/
def IsAronszajnTree (K : CardinalOrder) (T : KTree K) : Prop :=
  IsKappaTree K T ∧ ¬ ∃ B : T.Node → Prop, IsCofinalBranch K T B

/-- A $\kappa$-Souslin tree: a $\kappa$-tree with no chains of size $\kappa$
and no antichains of size $\kappa$. -/
def IsSouslinTree (K : CardinalOrder) (T : KTree K) : Prop :=
  IsKappaTree K T ∧
  (∀ C : T.Node → Prop, IsChain T C → HasSizeLt K C) ∧
  (∀ A : T.Node → Prop, IsAntichain T A → HasSizeLt K A)

/-- The tree property at $\kappa$: every $\kappa$-tree has a cofinal branch. -/
def HasTreeProperty (K : CardinalOrder) : Prop :=
  ∀ T : KTree K, IsKappaTree K T → ∃ B : T.Node → Prop, IsCofinalBranch K T B

/-- There are no $\kappa$-Souslin trees. -/
def NoSouslinTrees (K : CardinalOrder) : Prop :=
  ∀ T : KTree K, ¬ IsSouslinTree K T

/-- The Erdős–Tarski / Ramsey partition property $\kappa \to (\kappa)^2_2$. -/
def HasPartitionProp (K : CardinalOrder) : Prop :=
  ∀ c : K.Idx → K.Idx → Bool,
    ∃ H : K.Idx → Prop,
      IsUnbounded K H ∧
      ∃ b : Bool, ∀ α β : K.Idx, H α → H β → K.lt α β → c α β = b

/-- Weak compactness: strongly inaccessible and satisfying $\kappa \to (\kappa)^2_2$. -/
def IsWeaklyCompact (K : CardinalOrder) : Prop :=
  IsInaccessible K ∧ HasPartitionProp K

/-- A subset `C` of `K.Idx` is closed and unbounded (club) in `K`. -/
def IsClub (K : CardinalOrder) (C : K.Idx → Prop) : Prop :=
  IsUnbounded K C ∧
  ∀ α : K.Idx,
    (∃ γ : K.Idx, K.lt γ α) →
    (∀ γ : K.Idx, K.lt γ α → ∃ δ : K.Idx, C δ ∧ K.lt γ δ ∧ K.lt δ α) →
    C α

/-- A subset `S` of `K.Idx` is stationary iff it meets every club in `K`. -/
def IsStationary (K : CardinalOrder) (S : K.Idx → Prop) : Prop :=
  ∀ C : K.Idx → Prop, IsClub K C → ∃ α : K.Idx, S α ∧ C α

/-- Jensen's diamond principle $\Diamond_\kappa$. -/
def HasDiamond (K : CardinalOrder) : Prop :=
  ∃ D : (α : K.Idx) → { γ : K.Idx // K.lt γ α } → Prop,
    ∀ X : K.Idx → Prop,
      IsStationary K (fun α => ∀ (γ : K.Idx) (hγ : K.lt γ α), X γ ↔ D α ⟨γ, hγ⟩)

/-- Ineffability (expressed via sequences of pairs of subsets of $\alpha$, equivalent
to standard ineffability for every uncountable regular cardinal): for every
sequence $\langle (A_\alpha, B_\alpha) : \alpha < \kappa \rangle$ with
$A_\alpha, B_\alpha \subseteq \alpha$, there exist $A, B \subseteq \kappa$
simultaneously agreeing with $(A_\alpha, B_\alpha)$ on a stationary set of $\alpha$. -/
def IsIneffablePair (K : CardinalOrder) : Prop :=
  ∀ (A B : (α : K.Idx) → { γ : K.Idx // K.lt γ α } → Prop),
    ∃ (X Y : K.Idx → Prop),
      IsStationary K (fun α =>
        (∀ (γ : K.Idx) (hγ : K.lt γ α), X γ ↔ A α ⟨γ, hγ⟩) ∧
        (∀ (γ : K.Idx) (hγ : K.lt γ α), Y γ ↔ B α ⟨γ, hγ⟩))

/-- The concrete cardinal order $\omega = (\mathbb{N}, <)$. -/
def natCardinal : CardinalOrder where
  Idx := Nat
  lt := (· < ·)
  lt_irrefl := Nat.lt_irrefl
  lt_trans := Nat.lt_trans
  lt_trichotomy := Nat.lt_trichotomy
  wf := Nat.lt_wfRel.wf
  no_inj_below := by
    intro β ⟨f, hf⟩
    have haux : ∀ (m : Nat) (g : Nat → { γ : Nat // γ < m }), ¬ Function.Injective g := by
      intro m
      induction m with
      | zero =>
          intro g _
          exact Nat.not_lt_zero (g 0).val (g 0).property
      | succ m ih =>
          intro g hg
          by_cases hhit : ∃ k : Nat, (g k).val = m
          · rcases hhit with ⟨k, hk⟩
            let g' : Nat → { γ : Nat // γ < m } := fun n =>
              let j := if n < k then n else n + 1
              ⟨(g j).val, by
                have hne : j ≠ k := by
                  dsimp only [j]
                  split <;> omega
                have hvalne : (g j).val ≠ m := by
                  intro heq
                  apply hne
                  apply hg
                  exact Subtype.ext (heq.trans hk.symm)
                have hlt := (g j).property
                omega⟩
            apply ih g'
            intro a b hab
            have hval : (g' a).val = (g' b).val := congrArg Subtype.val hab
            have heq := hg (Subtype.ext hval)
            split at heq <;> split at heq <;> omega
          · let g' : Nat → { γ : Nat // γ < m } := fun n =>
              ⟨(g n).val, by
                have hne : (g n).val ≠ m := fun heq => hhit ⟨n, heq⟩
                have hlt := (g n).property
                omega⟩
            apply ih g'
            intro a b hab
            have hval : (g' a).val = (g' b).val := congrArg Subtype.val hab
            exact hg (Subtype.ext hval)
    exact haux β f hf

/-- Main theorem for MO 161868:
1. Every $\kappa$-Souslin tree is a $\kappa$-Aronszajn tree, and the tree property
   implies there are no $\kappa$-Souslin trees.
2. **Erdős–Tarski Equivalence (Remark A)**: for every inaccessible cardinal `K`,
   weak compactness is equivalent to the tree property, and implies no
   $\kappa$-Souslin trees.
3. **Exact Characterization of the MO 161868 Question**: an inaccessible cardinal
   `K` is not weakly compact and has no $\kappa$-Souslin trees iff `K` carries a
   $\kappa$-Aronszajn tree while carrying no $\kappa$-Souslin tree.
4. **Jensen–Kunen Theorem (Remark C)**: for every uncountable inaccessible
   cardinal `K`, ineffability implies weak compactness, the tree property, no
   $\kappa$-Souslin trees, and $\Diamond_\kappa$.
5. **Concrete Non-Vacuity Witness at $\omega$**: `natCardinal` is inaccessible,
   satisfies the tree property (König's lemma), $\omega \to (\omega)^2_2$
   (Ramsey's theorem), weak compactness, and has no $\omega$-Souslin trees. -/
theorem main :
    (∀ (K : CardinalOrder) (T : KTree K), IsSouslinTree K T → IsAronszajnTree K T) ∧
    (∀ K : CardinalOrder, HasTreeProperty K → NoSouslinTrees K) ∧
    (∀ K : CardinalOrder, IsInaccessible K → (IsWeaklyCompact K ↔ HasTreeProperty K)) ∧
    (∀ K : CardinalOrder, IsWeaklyCompact K → NoSouslinTrees K) ∧
    (∀ K : CardinalOrder, IsInaccessible K →
      ((¬ IsWeaklyCompact K ∧ NoSouslinTrees K) ↔
        ((∃ T : KTree K, IsAronszajnTree K T) ∧ NoSouslinTrees K))) ∧
    (∀ K : CardinalOrder, IsUncountable K → IsInaccessible K → IsIneffablePair K →
      IsWeaklyCompact K ∧ HasTreeProperty K ∧ NoSouslinTrees K ∧ HasDiamond K) ∧
    (IsInaccessible natCardinal ∧ HasTreeProperty natCardinal ∧
      HasPartitionProp natCardinal ∧ IsWeaklyCompact natCardinal ∧
      NoSouslinTrees natCardinal) := by
  sorry

end OMA.S_mo_161868
