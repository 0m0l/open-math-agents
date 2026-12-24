import Mathlib

/-!
# Hodge-Tate Weights of Abelian Varieties: Regularity vs Weak Regularity for `d > 2`

Source: https://mathoverflow.net/questions/375826 (question body explaining that
automorphic forms from coherent cohomology of Siegel modular varieties do not
capture abelian varieties of dimension `d > 2` because their Hodge-Tate weights
are neither regular nor weakly regular, i.e., a weight appears more than twice;
comment `[0]` noting that the Hodge-Tate weights of a `d`-dimensional abelian
variety consist of `d` ones and `d` zeros).

This statement formalizes four exact combinatorial/representation-theoretic
pillars directly from the question and comment `[0]`:

1. **Exact Hodge-Tate weight multiset of a `d`-dimensional abelian variety:**
   `HT(d) := Multiset.replicate d 0 + Multiset.replicate d 1` has cardinality
   `2 * d`, sum of weights `d` (matching `H^1` purity weight `1`!), and exact
   multiplicity `d` at `0` and `1` (and `0` elsewhere).
2. **Regularity vs weak-regularity classification (exact `d > 2` threshold!):**
   - `HT(d)` is **regular** (all multiplicities `≤ 1`) **iff** `d ≤ 1` (for `d ≥ 1`,
     uniquely `d = 1`, elliptic curves!);
   - `HT(d)` is **weakly regular** (all multiplicities `≤ 2`) **iff** `d ≤ 2`
     (elliptic curves `d = 1` and abelian surfaces `d = 2`!);
   - `HT(d)` fails weak regularity (some weight has multiplicity `> 2`) **iff** `d > 2`!
3. **Comparison with regular cohomological weights `(0, 1, ..., 2d - 1)`:**
   the strictly increasing tuple `k ↦ k` (`k : Fin (2 * d)`) has all
   multiplicities `≤ 1` (regular!) and sum `d * (2 * d - 1)`, strictly exceeding
   the abelian variety weight sum `d` for all `d ≥ 2`!
4. **Symmetric-power regularity:** for a 2-dimensional representation with
   weights `(0, 1)`, `Sym^k` has weights `(0, 1, ..., k)`, which are always
   pairwise distinct (regular!) for every `k : ℕ` (matching regular discrete
   series for modular forms of weight `k + 2`).

What is not formalized: coherent cohomology of Shimura varieties, limits of
discrete series, or Franke's theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_375826

/-- Hodge-Tate weight multiset of a `d`-dimensional abelian variety: `d` zeros and `d` ones. -/
def abVarHT (d : ℕ) : Multiset ℕ :=
  Multiset.replicate d 0 + Multiset.replicate d 1

theorem main :
    (∀ d : ℕ,
      (abVarHT d).card = 2 * d ∧
      (abVarHT d).sum = d ∧
      (abVarHT d).count 0 = d ∧
      (abVarHT d).count 1 = d ∧
      (∀ w : ℕ, w ≠ 0 → w ≠ 1 → (abVarHT d).count w = 0)) ∧
    (∀ d : ℕ,
      ((∀ w : ℕ, (abVarHT d).count w ≤ 1) ↔ d ≤ 1) ∧
      ((∀ w : ℕ, (abVarHT d).count w ≤ 2) ↔ d ≤ 2) ∧
      ((∃ w : ℕ, 2 < (abVarHT d).count w) ↔ 2 < d)) ∧
    (∀ d : ℕ, 2 ≤ d →
      (∑ k ∈ Finset.range (2 * d), k) = d * (2 * d - 1) ∧
      d < d * (2 * d - 1)) ∧
    (∀ k : ℕ, Function.Injective (fun i : Fin (k + 1) ↦ i.1) ∧
      ((Finset.range (k + 1)).image id).card = k + 1) := by
  sorry

end OMA.S_mo_375826
