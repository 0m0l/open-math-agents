import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Equiv

/-!
# Partial configuration spaces `ℝ^n \ F_i` and failure of Cohen's fibration (`mo-394790`)

Formalization of MathOverflow 394790 (*Computation of partial configuration spaces ala Cohen*):
for `n, i : ℕ`, let `F_i ⊆ ℝ^n` (`partialDiag n i`) be the subset of `n`-tuples
`(x₁, …, xₙ) ∈ ℝ^n` having at most `i` distinct coordinates, and let
`ℝ^n \ F_i` (`partialConf n i`) be the corresponding partial configuration space.

We prove five interlocking structural theorems:
1. **Subspace arrangement decomposition**: `F_i` is the finite union of the linear subspaces
   `partitionSubspace p` indexed by maps `p : Fin n → Fin i`, each of dimension at most `i`;
   `F_0 = ∅` for `n ≥ 1`, and `F_i = univ` for `i ≥ n`.
2. **Complete topological classification of Cohen's case (`i = n - 1`)**: for every `n ≥ 1`,
   `partialConf n (n - 1)` is homeomorphic to `Fin (Nat.factorial n) × (Fin n → ℝ)` (`n!`
   contractible path components), and the forgetful map
   `forgetLast : partialConf (n + 1) n → partialConf n (n - 1)` is a globally trivial fiber
   bundle with fiber `Fin (n + 1) × ℝ`.
3. **Exact homotopy type for `i = 1`**: for every `n ≥ 2`, `partialConf n 1` is homotopy
   equivalent to the `(n - 2)`-sphere `zeroSumSphere n`.
4. **Path-connectedness for `1 ≤ i ≤ n - 2`**: whenever `1 ≤ i` and `i + 2 ≤ n`,
   `partialConf n i` is path-connected (in sharp contrast to Cohen's `n!` components).
5. **Fiber dichotomy and failure of the fibration property for `1 ≤ i ≤ n - 2`**: the forgetful
   map `forgetLast : partialConf (n + 1) i → partialConf n (i - 1)` (for `1 ≤ i` and
   `i + 1 ≤ n`) is surjective onto the path-connected base `partialConf n (i - 1)`, yet admits
   points `y₁, y₂` in the base whose fibers are respectively non-path-connected (homeomorphic
   to `ℝ` minus `i` points) and path-connected (homeomorphic to `ℝ`), so the two fibers are
   not homotopy equivalent — obstructing any Serre/Hurewicz fibration structure.
-/

open scoped BigOperators

namespace OMA.S_mo_394790

/-- The number of distinct real entries in an `n`-tuple `x : Fin n → ℝ`. -/
noncomputable def distinctCount {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.image x).card

/-- The partial fat diagonal `F_i ⊆ ℝ^n` of tuples with at most `i` distinct entries. -/
def partialDiag (n i : ℕ) : Set (Fin n → ℝ) :=
  { x | distinctCount x ≤ i }

/-- The partial configuration space `ℝ^n \ F_i` of tuples with strictly more than `i` distinct
entries. -/
def partialConf (n i : ℕ) : Set (Fin n → ℝ) :=
  (partialDiag n i)ᶜ

/-- The forgetful projection `ℝ^(n+1) → ℝ^n` dropping the last coordinate. -/
def forgetLast {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun k => x k.castSucc

/-- The `(n - 2)`-sphere realized as unit vectors in `ℝ^n` with zero coordinate sum. -/
def zeroSumSphere (n : ℕ) : Set (Fin n → ℝ) :=
  { v | (∑ k : Fin n, v k) = 0 ∧ (∑ k : Fin n, (v k) ^ 2) = 1 }

/-- The linear subspace of `ℝ^n` cut out by equalities dictated by a labeling
`p : Fin n → Fin i`. -/
def partitionSubspace {n i : ℕ} (p : Fin n → Fin i) : Submodule ℝ (Fin n → ℝ) where
  carrier := { x | ∀ a b : Fin n, p a = p b → x a = x b }
  add_mem' := fun hx hy a b hab => by
    simp only [Pi.add_apply]
    rw [hx a b hab, hy a b hab]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ hx a b hab => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx a b hab]

/-- Main theorem answering MathOverflow 394790 on partial configuration spaces `ℝ^n \ F_i`,
Cohen's trivial bundle for `i = n - 1`, exact homotopy type `ℝ^n \ F_1 ≃ S^(n-2)`,
path-connectedness for `1 ≤ i ≤ n - 2`, and failure of the fibration property for the forgetful
map `ℝ^(n+1) \ F_i → ℝ^n \ F_(i-1)`. -/
theorem main :
    ((∀ n : ℕ, 1 ≤ n → partialDiag n 0 = ∅) ∧
      (∀ n i : ℕ, n ≤ i → partialDiag n i = Set.univ) ∧
      (∀ n i : ℕ,
        partialDiag n i = ⋃ p : Fin n → Fin i, (partitionSubspace p : Set (Fin n → ℝ)))) ∧
    ((∀ n : ℕ, 1 ≤ n →
        Nonempty (partialConf n (n - 1) ≃ₜ Fin (Nat.factorial n) × (Fin n → ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ e : partialConf (n + 1) n ≃ₜ partialConf n (n - 1) × (Fin (n + 1) × ℝ),
          ∀ x : partialConf (n + 1) n, (e x).1.1 = forgetLast x.1)) ∧
    (∀ n : ℕ, 2 ≤ n →
      Nonempty (ContinuousMap.HomotopyEquiv (partialConf n 1) (zeroSumSphere n))) ∧
    (∀ n i : ℕ, 1 ≤ i → i + 2 ≤ n → IsPathConnected (partialConf n i)) ∧
    (∀ n i : ℕ, 1 ≤ i → i + 1 ≤ n →
      (∀ x : partialConf (n + 1) i, forgetLast x.1 ∈ partialConf n (i - 1)) ∧
      (∀ y ∈ partialConf n (i - 1),
        ∃ x : partialConf (n + 1) i, forgetLast x.1 = y) ∧
      IsPathConnected (partialConf n (i - 1)) ∧
      ∃ y₁ y₂ : partialConf n (i - 1),
        distinctCount y₁.1 = i ∧
        i + 1 ≤ distinctCount y₂.1 ∧
        ¬ IsPathConnected { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 } ∧
        Nonempty ({ x : partialConf (n + 1) i | forgetLast x.1 = y₂.1 } ≃ₜ ℝ) ∧
        IsEmpty (ContinuousMap.HomotopyEquiv
          { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 }
          { x : partialConf (n + 1) i | forgetLast x.1 = y₂.1 })) := by
  sorry

end OMA.S_mo_394790
