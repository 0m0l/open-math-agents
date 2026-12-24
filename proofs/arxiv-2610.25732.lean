import OMAStatements.S_arxiv_2610_25732
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25732.main := by
  show OMA.S_arxiv_2610_25732.MainClaim
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ d c hc
    have h1 : OMA.S_arxiv_2610_25732.chernPoly d c = Polynomial.X ^ d +
        ∑ i ∈ Finset.range d, Polynomial.C (c (i+1)) * Polynomial.X ^ (d - (i+1)) := by
      unfold OMA.S_arxiv_2610_25732.chernPoly
      rw [Finset.sum_range_succ', hc]
      simp [add_comm]
    have h2 : (∑ i ∈ Finset.range d, Polynomial.C (c (i+1)) * Polynomial.X ^ (d - (i+1))).degree < (d : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 ?_
      intro i hi
      rw [Finset.mem_range] at hi
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact Nat.cast_lt.2 (Nat.sub_lt (by omega) (Nat.succ_pos i))
    have hm : (OMA.S_arxiv_2610_25732.chernPoly d c).Monic := by
      rw [h1]
      exact Polynomial.monic_X_pow_add h2
    have hn : (OMA.S_arxiv_2610_25732.chernPoly d c).natDegree = d := by
      apply Polynomial.natDegree_eq_of_degree_eq_some
      rw [h1, Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
      rwa [Polynomial.degree_X_pow]
    have hcc : PowerSeries.constantCoeff (OMA.S_arxiv_2610_25732.chernRev d c) = 1 := by
      unfold OMA.S_arxiv_2610_25732.chernRev
      rw [map_sum, Finset.sum_range_succ']
      simp [hc]
    have hu : IsUnit (OMA.S_arxiv_2610_25732.chernRev d c) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hcc]
      exact isUnit_one
    refine ⟨hm, hn, ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hu.exists_right_inv
      exact ⟨s, hs, fun t ht => hu.mul_left_cancel (ht.trans hs.symm)⟩
    · intro s hs
      constructor
      · have := congrArg PowerSeries.constantCoeff hs
        rw [map_mul, hcc, one_mul, map_one] at this
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact this
      · intro k hk
        have := congrArg (PowerSeries.coeff k) hs
        unfold OMA.S_arxiv_2610_25732.chernRev at this
        rw [Finset.sum_mul, map_sum, PowerSeries.coeff_one, if_neg (by omega)] at this
        simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', mul_ite, mul_zero] at this
        rw [← Finset.sum_filter] at this
        have e : (Finset.range (d+1)).filter (fun i => i ≤ k) = Finset.range (min k d + 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rwa [e] at this
  · intro R _ n b c β Γ hc h
    have key : ∀ j, j ≤ n → b j = c (n - j) + (if j < n then β j else 0) := by
      intro j hj
      have := congrArg (fun p => Polynomial.coeff p j) h
      simp only [Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow] at this
      rw [Finset.sum_ite_eq, Finset.sum_ite_eq] at this
      rw [if_pos (Finset.mem_range.2 (by omega))] at this
      simp only [Finset.mem_range] at this
      rw [this]
      congr 1
      rw [Finset.sum_eq_single (n - j)]
      · rw [if_pos (by omega)]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [if_neg (by omega)]
      · intro h'
        exact absurd (Finset.mem_range.2 (by omega)) h'
    refine ⟨?_, fun j hj => ?_⟩
    · rw [key n le_rfl]
      simp [hc]
    · rw [key j hj.le, if_pos hj]
  · intro Obj A _ cc zero tri h0 hadd
    refine ⟨?_, ?_, ?_⟩
    · intro x y z ht hx
      rw [hadd x y z ht, hx, zero_add]
    · intro x y z ht hz
      rw [hadd x y z ht, hz, add_zero]
    · intro k F G hF ht
      induction k with
      | zero => simp [hF, h0]
      | succ k ih =>
        rw [hadd _ _ _ (ht k (by omega)), ih (fun i hi => ht i (by omega)), Finset.sum_range_succ]
