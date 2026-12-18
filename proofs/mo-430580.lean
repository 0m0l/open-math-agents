import OMAStatements.S_mo_430580
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430580.main := by
  intro p hp k hk ⟨L, hL⟩
  set P := fun N : ℕ => ∏ q ∈ Finset.range N, if q.Prime ∧ q ≠ p then (1 - (q : ℚ_[p]) ^ k)⁻¹ else 1
  have H q (hq : q.Prime) (hne : q ≠ p) : 1 ≤ ‖(1 - (q : ℚ_[p]) ^ k)⁻¹‖ ∧ 1 ≤ ‖(1 - (q : ℚ_[p]) ^ k)⁻¹ - 1‖ := by
    have h1 : ‖(q : ℚ_[p]) ^ k‖ = 1 := by
      simp [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out hq).2 hne.symm)]
    have h0 : 1 - (q : ℚ_[p]) ^ k ≠ 0 := fun h => (one_lt_pow₀ hq.one_lt hk.ne').ne' (by exact_mod_cast (sub_eq_zero.1 h).symm)
    have h2 := (one_le_inv₀ (norm_pos_iff.2 h0)).2 (by simpa [← sub_eq_add_neg, h1] using IsUltrametricDist.norm_add_le_max (1 : ℚ_[p]) (-(q : ℚ_[p]) ^ k))
    rw [norm_inv, show (1 - (q : ℚ_[p]) ^ k)⁻¹ - 1 = (q : ℚ_[p]) ^ k * (1 - (q : ℚ_[p]) ^ k)⁻¹ by field_simp; ring,
      norm_mul, h1, one_mul, norm_inv]
    exact ⟨h2, h2⟩
  have hb N : 1 ≤ ‖P N‖ := by
    induction N with
    | zero => simp [P]
    | succ N ih =>
      simp only [P, Finset.prod_range_succ, norm_mul] at ih ⊢
      split_ifs with h
      · exact one_le_mul_of_one_le_of_one_le ih (H N h.1 h.2).1
      · simpa using ih
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (1 / 2) (by norm_num)
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes (max N (p + 1))
  have hqp : q ≠ p := by have := (le_max_right N (p + 1)).trans hqN; omega
  have hlo : 1 ≤ ‖P (q + 1) - P q‖ := by
    simp only [P, Finset.prod_range_succ, if_pos (And.intro hq hqp), ← mul_sub_one, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (hb q) (H q hq hqp).2
  have := dist_triangle (P (q + 1)) L (P q)
  rw [dist_comm L, dist_eq_norm] at this
  linarith [hN q ((le_max_left _ _).trans hqN), hN (q + 1) (by omega)]
