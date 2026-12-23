import OMAStatements.S_mo_343425

/-!
MO 343425. Separate the analytic enclosure for the differentiated Dirichlet
series from an arithmetic question involving only finite sums. For N ≥ 2 the
proposed error is the integral of log(t)/t² from N to infinity. The two steps
use the same normalization: the positive series represents minus ζ'(k).
-/

namespace OMA.R_mo_343425_R1

open OMA.S_mo_343425
open Filter Topology

-- Differentiate in the open half-plane of absolute convergence, then
-- identify each complex Dirichlet coefficient with its real counterpart.
private lemma zeta_series (k : ℕ) (hk : 2 ≤ k) : ∃ x : ℝ,
    HasSum (fun n : ℕ => Real.log n / (n : ℝ)^k) x ∧
    deriv riemannZeta (k : ℂ) = ((-x : ℝ) : ℂ) := by
  let f : ℕ → ℝ := fun n => Real.log n / (n : ℝ)^k
  have hs : 1 < (k : ℂ).re := by simp; exact_mod_cast (by omega : 1 < k)
  have hab : LSeries.abscissaOfAbsConv 1 < (k : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs
  have term : LSeries.term (LSeries.logMul 1) (k : ℂ) = fun n => (f n : ℂ) := by
    funext n
    by_cases hn : n = 0
    · simp [hn,f]
    · simp [LSeries.term_of_ne_zero hn, LSeries.logMul, f, Complex.natCast_log]
  have hsum := LSeriesSummable_logMul_of_lt_re hab
  change Summable (LSeries.term (LSeries.logMul 1) (k : ℂ)) at hsum
  rw [term] at hsum
  refine ⟨∑' n, f n, (Complex.summable_ofReal.mp hsum).hasSum, ?_⟩
  have eqn : riemannZeta =ᶠ[nhds (k : ℂ)] LSeries 1 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  rw [eqn.deriv_eq, LSeries_deriv hab, LSeries, term, Complex.ofReal_neg, Complex.ofReal_tsum]

/-- Uniform integral-test error bound for the positive real series. -/
def H1 : Prop := ∀ k N : ℕ, 2 ≤ k → 2 ≤ N →
    (∑' n : ℕ, Real.log n / (n : ℝ)^k) ≤
    (∑ n ∈ Finset.range (N+1), Real.log n / (n : ℝ)^k) + (Real.log N + 1) / N

/-- For one exponent, finite truncations exclude each rational from its enclosure. -/
def H2 : Prop := ∃ k : ℕ, 2 ≤ k ∧ ∀ q : ℚ, ∃ N : ℕ, 2 ≤ N ∧
  let S := ∑ n ∈ Finset.range (N+1), Real.log n / (n : ℝ)^k
  (q : ℝ) < S ∨ S + (Real.log N + 1) / N < (q : ℝ)

private lemma term_nonneg (n k : ℕ) : 0 ≤ Real.log n / (n : ℝ)^k := by
  cases n with
  | zero => simp
  | succ n =>
    apply div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) (by positivity)

private lemma distinct_sums {x y : ℝ}
    (hx : HasSum (fun n : ℕ => Real.log n / (n : ℝ)^2) x)
    (hy : HasSum (fun n : ℕ => Real.log n / (n : ℝ)^3) y) : y < x := by
  rw [← hx.tsum_eq, ← hy.tsum_eq]
  apply Summable.tsum_lt_tsum (i := 2) _ _ hy.summable hx.summable
  · intro n
    rcases n with _ | n
    · simp
    · have h : 1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n+1)
      apply div_le_div_of_nonneg_left (Real.log_nonneg h) (by positivity)
      exact pow_le_pow_right₀ h (by decide)
  · norm_num only [Nat.cast_ofNat]
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_343425.main := by
  intro analytic arithmetic
  obtain ⟨k,hk,exclude⟩ := arithmetic
  obtain ⟨x,hx,hder⟩ := zeta_series k hk
  have hirr : Irrational x := by
    rintro ⟨q, rfl⟩
    obtain ⟨N,hN,lo | hi⟩ := exclude q
    · have lower := hx.summable.sum_le_tsum (Finset.range (N+1))
          (fun n _ => term_nonneg n k)
      rw [hx.tsum_eq] at lower
      exact (not_lt_of_ge lower) lo
    · have hu := analytic k N hk hN
      rw [hx.tsum_eq] at hu
      exact (not_lt_of_ge hu) hi
  obtain ⟨a,ha,da⟩ := zeta_series 2 (by decide)
  obtain ⟨b,hb,db⟩ := zeta_series 3 (by decide)
  have ne : -a ≠ -b := by linarith [distinct_sums ha hb]
  have hm : ({-a, -b} : Set ℝ) ⊆ derivativeValues := by
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact ⟨2, by decide, da⟩
    · obtain rfl := Set.mem_singleton_iff.mp hv
      exact ⟨3, by decide, db⟩
  refine ⟨derivativeValues, Set.Subset.rfl, ?_, 1, by decide, ?_⟩
  · simpa only [Set.encard_pair ne] using Set.encard_le_encard hm
  · exact Set.one_le_encard_iff_nonempty.mpr ⟨-x, ⟨k,hk,hder⟩, hirr.neg⟩

end OMA.R_mo_343425_R1
