import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Max

/-!
Source: https://mathoverflow.net/questions/57990

Coordinates are counts of pairs (i,j), (i,k), and (j,k). Each new row is
the triple giving the smallest squared discrepancy against the requested
pair totals at that sample size, breaking ties arbitrarily. The target a is
in probability units: for a sample of size N > 0, multiply each source
table by its omitted dimension and divide by N before running the scan. A scan needs
only three coordinate lookups per candidate after dropping the common
quadratic term. The comparison law p serves solely to bound the error:
the algorithm receives only the requested pair tables. Shuffling the rows
preserves all counts; drawing a uniform row samples their empirical law.
-/
namespace OMA.S_mo_57990

abbrev Triple (i j k : ℕ) := Fin (i+1) × Fin (j+1) × Fin (k+1)
abbrev PairIndex (i j k : ℕ) := (Fin (i+1) × Fin (j+1)) ⊕
  ((Fin (i+1) × Fin (k+1)) ⊕ (Fin (j+1) × Fin (k+1)))
abbrev Tables (i j k : ℕ) := EuclideanSpace ℝ (PairIndex i j k)

def pairs {i j k} (x : Triple i j k) : Finset (PairIndex i j k) :=
  {Sum.inl (x.1,x.2.1), Sum.inr (Sum.inl (x.1,x.2.2)), Sum.inr (Sum.inr x.2)}

noncomputable def row {i j k} (x : Triple i j k) : Tables i j k :=
  WithLp.toLp 2 fun z => if z ∈ pairs x then 1 else 0

noncomputable def counts {i j k} (xs : List (Triple i j k)) : Tables i j k :=
  (xs.map row).sum

noncomputable def pick {i j k} (cost : Triple i j k → ℝ) : Triple i j k :=
  (Finset.exists_min_image Finset.univ cost Finset.univ_nonempty).choose

noncomputable def sample {i j k} (a : Tables i j k) : ℕ → List (Triple i j k)
  | 0 => []
  | n+1 =>
    let xs := sample a n
    pick (fun x => ‖(counts xs - (n+1 : ℝ) • a) + row x‖^2) :: xs

theorem main : ∀ (i j k N : ℕ) (a : Tables i j k) (p : Triple i j k → ℝ),
    (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
    let u := ∑ x, p x • row x
    (sample a N).length = N ∧
      ‖counts (sample a N) - (N : ℝ) • a‖ ≤
        (N : ℝ) * ‖u-a‖ + Real.sqrt (3*(N : ℝ)) := by
  sorry

end OMA.S_mo_57990
