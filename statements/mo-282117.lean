import Mathlib

/-!
# Counting rare events in Diophantine approximation - distributional estimates?

Source: https://mathoverflow.net/questions/282117
Credit: @bufoproover

The upper-tail measure question asks how large the set of x in [0, 1] is
for which at least log N of the integers n with 1 ≤ n ≤ N satisfy
‖nx‖ ≤ 1/N. Here N is a positive integer, log is the natural logarithm,
and ‖y‖ is the distance to the nearest integer. Each n counts once,
including when two integers tie for nearest. Size means Lebesgue measure.

The source also asks about changing the threshold, for example to
√(log N), or changing the tolerance, for example to 1/(N log N) for N > 1.
It notes the usual estimates at threshold 1 and suggests a Poisson
heuristic if the events are treated as roughly independent.

The statement gives the upper-tail measure for every real threshold t
and nonnegative tolerance ε, which may both vary with N. The effective
integer threshold k is the ceiling of t truncated below at zero.
For k ≥ 3 and ε ≤ 1/N, the measure is (2ε/k) times the sum of φ(q)/q
over 1 ≤ q ≤ floor(N/k), where φ is Euler's totient. This gives the
asymptotic 12/(π²(log N)²) for the displayed choice. For the other
positive thresholds and tolerances, the formula uses finite
inclusion-exclusion: for each j from k to N, sum the lengths of the
common intersections of j approximation intervals in [0, 1], with
coefficient (−1)^(j−k) times the binomial coefficient choosing k−1 from
j−1. These intervals are indexed by pairs (n, m) with 1 ≤ n ≤ N and
0 ≤ m ≤ n, and have endpoints (m ± min(ε, 1/2))/n. Clipping the
tolerance at 1/2 does not change the count; overlaps between intervals
with the same n at that tolerance have measure zero.
-/

namespace OMA.S_mo_282117

open scoped BigOperators

noncomputable def hitCount (N : ℕ) (ε x : ℝ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧
    |(n : ℝ) * x - (round ((n : ℝ) * x) : ℝ)| ≤ ε}

noncomputable def tailMeasure (N : ℕ) (ε t : ℝ) : ℝ :=
  (MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
    t ≤ (hitCount N ε x : ℝ)}).toReal

noncomputable def intersectionLength (δ : ℝ) (s : Finset (ℕ × ℕ)) : ℝ :=
  let u := insert ((0, 0) : ℕ × ℕ) s
  let hu : u.Nonempty := ⟨(0, 0), by simp [u]⟩
  let upper := u.inf' hu (fun p =>
    if p.1 = 0 then 1 else ((p.2 : ℝ) + δ) / (p.1 : ℝ))
  let lower := u.sup' hu (fun p =>
    if p.1 = 0 then 0 else ((p.2 : ℝ) - δ) / (p.1 : ℝ))
  max 0 (upper - lower)

noncomputable def intervalTail (N : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  let δ := min ε (1 / 2 : ℝ)
  let pairs := ((Finset.Icc 1 N).product (Finset.range (N + 1))).filter
    (fun p => p.2 ≤ p.1)
  ∑ j ∈ Finset.Icc k N,
    (-1 : ℝ) ^ (j - k) * (Nat.choose (j - 1) (k - 1) : ℝ) *
      (∑ s ∈ pairs.powersetCard j, intersectionLength δ s)

theorem main :
    ∀ (N : ℕ), 0 < N → ∀ (ε t : ℝ), 0 ≤ ε →
      let k := Nat.ceil t
      tailMeasure N ε t =
        if k = 0 then 1
        else if 3 ≤ k ∧ ε ≤ 1 / (N : ℝ) then
          (2 * ε / (k : ℝ)) *
            (∑ q ∈ Finset.Icc 1 (N / k), (Nat.totient q : ℝ) / (q : ℝ))
        else intervalTail N ε k := by
  sorry

end OMA.S_mo_282117
