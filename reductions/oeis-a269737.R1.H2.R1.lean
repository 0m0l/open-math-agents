import OMAReductions.R_oeis_a269737_R1

-- Credit: @Falcury

/-!
For n ≥ 1 use the normalized score S(n)/√n and harmonic weight 1/n.
The first input is one-sided centering along a subsequence, expressed as
a linear statistic of gap comparisons. The other two are sign-invariant:
nondegenerate second moment and bounded fourth moment.

Together these imply more than a negative value somewhere: along the same
subsequence a fixed positive fraction of the harmonic weight consists of
excursions below a fixed negative multiple of √n. No probabilistic model
is used. The three estimates for the actual primes remain open.
-/

namespace OMA.R_oeis_a269737_R1_H2_R1

open Finset Filter OMA.S_oeis_a269737

/-- Swap the prefix sums with a general weight. -/
theorem prefix_kernel (N : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ range N, (gapStep j : ℝ) * ∑ i ∈ range N, if j ≤ i then g i else 0) =
    ∑ i ∈ range N, (a092243 (i+1) : ℝ) * g i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have eq : ((range N).filter fun j => j ≤ i) = range (i+1) := by
    ext j
    simp only [mem_filter, mem_range]
    have := mem_range.mp hi
    omega
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, eq, ← Finset.sum_mul, a092243,
    Int.cast_sum]

/-- A quartic majorant with a charge only on the negative tail. -/
private theorem pointwise (x R d : ℝ) (hr : 0 < R) (hd : 0 < d) (hle : d ≤ R) :
    R^2 * x^2 ≤ R^3 * x + x^4 + 2*R^3*d +
      2*R^4 * (if x < -d then (1:ℝ) else 0) := by
  split_ifs with h
  · nlinarith only [sq_nonneg (x^2-R^2), sq_nonneg (R*x+R^2/2),
      show 0 ≤ R^4 by positivity, show 0 ≤ R^3*d by positivity]
  rcases le_total x 0 with hx | hx
  · have key := mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ x+R by linarith)
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) key,
      mul_nonneg (show 0 ≤ R^3 by positivity) (show 0 ≤ x+d by linarith),
      show 0 ≤ x^4 by positivity]
  rcases le_total x R with hxr | hxr
  · nlinarith only [mul_le_mul_of_nonneg_left hxr (show 0 ≤ R^2*x by positivity),
      show 0 ≤ R^3*d by positivity, show 0 ≤ x^4 by positivity]
  · nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hxr 2) (sq_nonneg x),
      show 0 ≤ R^3*x by positivity, show 0 ≤ R^3*d by positivity]

/-- Quantitative lower bound for the weight of large negative excursions. -/
theorem negative_mass (N : ℕ) (w z : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c C R d : ℝ) (hr : 0 < R) (hd : 0 < d) (hle : d ≤ R)
    (hC : 4*C ≤ c*R^2) (hc : 8*R*d ≤ c)
    (h1 : (∑ i ∈ range N, w i * z i) ≤ d * ∑ i ∈ range N, w i)
    (h2 : c * (∑ i ∈ range N, w i) ≤ ∑ i ∈ range N, w i * z i ^ 2)
    (h4 : (∑ i ∈ range N, w i * z i ^ 4) ≤ C * ∑ i ∈ range N, w i) :
    c * (∑ i ∈ range N, w i) ≤ 8*R^2 *
      ∑ i ∈ range N, if z i < -d then w i else 0 := by
  have bound : R^2 * (∑ i ∈ range N, w i * z i ^ 2) ≤
      R^3 * (∑ i ∈ range N, w i * z i) + (∑ i ∈ range N, w i * z i ^ 4) +
      (2*R^3*d) * (∑ i ∈ range N, w i) +
      2*R^4 * (∑ i ∈ range N, if z i < -d then w i else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_left (pointwise (z i) R d hr hd hle) (hw i)
    split_ifs at * <;> linarith only [h]
  have hw' : 0 ≤ ∑ i ∈ range N, w i := Finset.sum_nonneg fun i _ => hw i
  have tail : 0 ≤ ∑ i ∈ range N, if z i < -d then w i else 0 :=
    Finset.sum_nonneg fun i _ => by split <;> simp [hw]
  apply le_of_mul_le_mul_left _ (show 0 < R^2 by positivity)
  linarith only [bound,h4,mul_nonneg (show 0 ≤ R^4 by positivity) tail,mul_le_mul_of_nonneg_left h1 (show 0 ≤ R^3 by positivity),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg R),mul_le_mul_of_nonneg_right hC hw',
    mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg R) hw')]

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    (∑ j ∈ range N, (gapStep j : ℝ) * ∑ i ∈ range N,
      if j ≤ i then (1 / ((i:ℝ)+1)) / Real.sqrt ((i:ℝ)+1) else 0)
    ≤ ε * ∑ i ∈ range N, (1 / ((i:ℝ)+1))

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * (∑ i ∈ range N, 1 / ((i:ℝ)+1)) ≤
      ∑ i ∈ range N, (1 / ((i:ℝ)+1)) *
        ((a092243 (i+1) : ℝ) / Real.sqrt ((i:ℝ)+1))^2

def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (∑ i ∈ range N, (1 / ((i:ℝ)+1)) *
      ((a092243 (i+1) : ℝ) / Real.sqrt ((i:ℝ)+1))^4) ≤
      C * ∑ i ∈ range N, 1 / ((i:ℝ)+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a269737_R1.H2 := by
  rintro h1 ⟨c,hc,h2⟩ ⟨C,hC,h4⟩
  let R := 1 + 4*C/c
  have hr : 0 < R := by unfold R; positivity
  have big : 4*C ≤ c*R^2 := by
    have e : 4*C/c ≤ R^2 := by unfold R; nlinarith [sq_nonneg (4*C/c),show 0 < 4*C/c by positivity]
    simpa [mul_comm] using (div_le_iff₀ hc).mp e
  let d := min R (c/(8*R))
  have hd : 0 < d := lt_min hr (by positivity)
  have small : 8*R*d ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*R)).mp (min_le_right _ _)
  let w := fun i : ℕ => 1 / ((i:ℝ)+1)
  let z := fun i : ℕ => (a092243 (i+1) : ℝ) / Real.sqrt ((i:ℝ)+1)
  have hw (i) : 0 ≤ w i := by unfold w; positivity
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,hB⟩
  let D := 8*R^2 * ∑ i ∈ range B, w i
  have high : ∀ᶠ N : ℕ in atTop, D/c < ∑ i ∈ range N, w i :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop (D/c))
  obtain ⟨L,hL⟩ := eventually_atTop.1 (high.and (h2.and h4))
  obtain ⟨N,hN,drift⟩ := h1 d hd (max L B)
  obtain ⟨hdc,second,fourth⟩ := hL N (le_trans (le_max_left _ _) hN)
  rw [prefix_kernel N (fun i => (1 / ((i:ℝ)+1)) / Real.sqrt ((i:ℝ)+1))] at drift
  have mean : (∑ i ∈ range N, w i * z i) ≤ d * ∑ i ∈ range N, w i := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) drift
    dsimp [w,z]
    ring
  have lower := negative_mass N w z hw c C R d hr hd (min_le_left _ _) big small mean second fourth
  have upper : (∑ i ∈ range N, if z i < -d then w i else 0) ≤ ∑ i ∈ range B, w i := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)
    intro i hi
    have neg := (Finset.mem_filter.mp hi).2
    have score : a092243 (i+1) < 0 := by
      by_contra! h
      have : 0 ≤ z i := div_nonneg (by exact_mod_cast h) (Real.sqrt_nonneg _)
      linarith
    have le : i+1 ≤ B := hB (show i+1 ∈ {n : ℕ | 1 ≤ n ∧ a092243 n < 0} from ⟨by omega,score⟩)
    exact Finset.mem_range.mpr (by omega)
  have endBound : c * (∑ i ∈ range N, w i) ≤ D :=
    lower.trans (mul_le_mul_of_nonneg_left upper (by positivity))
  exact (not_lt_of_ge endBound) (by simpa [mul_comm] using (div_lt_iff₀ hc).mp hdc)

end OMA.R_oeis_a269737_R1_H2_R1
