import Mathlib

/-!
# Densest safe disk packing

Source: https://mathoverflow.net/questions/355954
Credit: @dr-jun

What is stated: Inspired by COVID-19 physical distancing rules with a minimal inter-group
distance `R > 0` and maximum group size `k ≥ 1`, Manfred Weis asks how many non-overlapping
unit disks (radius `1`, diameter `2`) can be maximally packed into a square of sidelength
`a = n * R` under the constraint that for every disk, the `k`-th nearest other disk lies at
distance at least `R` (equivalently, at most `k - 1` other disks lie at Euclidean
center-to-center distance strictly less than `R`).

We define:
- `SafePacking a R k s`: finite collections `s` of unit-disk centers in `[1, a - 1]^2`
  with pairwise Euclidean distance at least `2` and at most `k - 1` other centers within
  strict distance `R` of each disk.
- `PointPacking L c`: scale-free finite collections `c` of points in `[0, L]^2` with
  pairwise Euclidean distance at least `1`.
- `maxSafePacking a R k` and `maxPointPacking L`: the exact maximal cardinalities.

The main theorem establishes the exact structural characterization, bounds, and large-`R`
asymptotics of `maxSafePacking (n * R) R k` for all `R > 0`, `n > 0`, and `k ≥ 1`:
1. Exact attainment (`IsGreatest`) for `maxSafePacking (n * R) R k` and `maxPointPacking L`.
2. Universal `k`-coloring bound `maxSafePacking (n * R) R k ≤ k * maxSafePacking (n * R) R 1`,
   settling the MathOverflow thread question that no `k`-safe packing can exceed `k` times
   the optimal `k = 1` packing.
3. Scale-free reduction `maxSafePacking (n * R) R k ≤ k * maxPointPacking (n - 2 / R)` and
   `maxSafePacking (n * R) R k ≤ k * maxPointPacking n`, together with the Euclidean
   disk-area bound `(maxSafePacking (n * R) R k : ℝ) * Real.pi ≤ (n * R) ^ 2` and the
   scale-free quadratic bounds `(Nat.floor L + 1) ^ 2 ≤ maxPointPacking L` and
   `(maxPointPacking L : ℝ) * (Real.pi / 4) ≤ (L + 1) ^ 2` for all `L ≥ 0`.
4. Asymptotic sharpness as `R → ∞`: for every `n > 0`, `k ≥ 1`, and `0 < ε < n`, there exists
   `R₀ > 0` such that `k * maxPointPacking (n - ε) ≤ maxSafePacking (n * R) R k` for all
   `R ≥ R₀`.
5. Exact closed forms in boundary regimes:
   - `n * R < 2 → maxSafePacking (n * R) R k = 0`;
   - `R ≤ 2 → maxSafePacking (n * R) R k = maxSafePacking (n * R) 2 1`;
   - `2 * (k : ℝ) ≤ n * R ∧ Real.sqrt 2 * (n * R - 2) < R → maxSafePacking (n * R) R k = k`.
-/

namespace OMA.S_mo_355954

/-- A finite set of non-overlapping unit-disk centers packed in `[0, a]^2` such that each disk
has at most `k - 1` other disks strictly closer than `R`. -/
noncomputable def SafePacking (a R : ℝ) (k : ℕ)
    (s : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  letI := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  letI : ∀ p : EuclideanSpace ℝ (Fin 2),
      DecidablePred (fun q : EuclideanSpace ℝ (Fin 2) => q ≠ p ∧ dist p q < R) :=
    fun _ => Classical.decPred _
  (∀ p ∈ s, ∀ i : Fin 2, 1 ≤ p i ∧ p i ≤ a - 1) ∧
  (∀ p ∈ s, ∀ q ∈ s, p ≠ q → 2 ≤ dist p q) ∧
  (∀ p ∈ s, (s.filter (fun q => q ≠ p ∧ dist p q < R)).card ≤ k - 1)

/-- Scale-free `1`-separated point packing inside the closed square `[0, L]^2`. -/
def PointPacking (L : ℝ) (c : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ p ∈ c, ∀ i : Fin 2, 0 ≤ p i ∧ p i ≤ L) ∧
  (∀ p ∈ c, ∀ q ∈ c, p ≠ q → 1 ≤ dist p q)

/-- Maximal number of unit disks in a safe packing in `[0, a]^2` for threshold `R` and
group size `k`. -/
noncomputable def maxSafePacking (a R : ℝ) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ s : Finset (EuclideanSpace ℝ (Fin 2)), SafePacking a R k s ∧ s.card = m}

/-- Maximal number of `1`-separated points in `[0, L]^2`. -/
noncomputable def maxPointPacking (L : ℝ) : ℕ :=
  sSup {m : ℕ | ∃ c : Finset (EuclideanSpace ℝ (Fin 2)), PointPacking L c ∧ c.card = m}

theorem main :
    (∀ (R n : ℝ) (k : ℕ), 0 < R → 0 < n → 0 < k →
      let a := n * R
      IsGreatest {m : ℕ | ∃ s, SafePacking a R k s ∧ s.card = m} (maxSafePacking a R k) ∧
      maxSafePacking a R k ≤ k * maxSafePacking a R 1 ∧
      maxSafePacking a R k ≤ k * maxPointPacking (n - 2 / R) ∧
      maxSafePacking a R k ≤ k * maxPointPacking n ∧
      (maxSafePacking a R k : ℝ) * Real.pi ≤ a ^ 2 ∧
      (a < 2 → maxSafePacking a R k = 0) ∧
      (R ≤ 2 → maxSafePacking a R k = maxSafePacking a 2 1) ∧
      (2 * (k : ℝ) ≤ a ∧ Real.sqrt 2 * (a - 2) < R → maxSafePacking a R k = k)) ∧
    (∀ L : ℝ, 0 ≤ L →
      IsGreatest {m : ℕ | ∃ c, PointPacking L c ∧ c.card = m} (maxPointPacking L) ∧
      (Nat.floor L + 1) ^ 2 ≤ maxPointPacking L ∧
      (maxPointPacking L : ℝ) * (Real.pi / 4) ≤ (L + 1) ^ 2) ∧
    (∀ (n ε : ℝ) (k : ℕ), 0 < n → 0 < ε → ε < n → 0 < k →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        k * maxPointPacking (n - ε) ≤ maxSafePacking (n * R) R k) := by
  sorry

end OMA.S_mo_355954
