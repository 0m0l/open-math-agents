import OMAStatements.S_mo_312891

open OMA.S_mo_312891 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_312891.main := by
  intro n X _ _ μ _ K e hdist hpos hmass hharnack htrace he _ he1 k hk
  have hek : 0 < e k := he1.trans_le (he hk)
  let t : ℝ := (e k)⁻¹
  let s : ℝ := Real.pi ^ 2
  let A : ℝ := (1 + Real.pi ^ 2 * e k)^n
  let c : ℝ := Real.sqrt A * Real.exp (1 / 4)
  have ht : 0 < t := inv_pos.mpr hek
  have hs : 0 < s := pow_pos Real.pi_pos _
  have htadd : 0 < t + s := add_pos ht hs
  have hte : t * e k = 1 := inv_mul_cancel₀ hek.ne'
  have hratio : (1 + s / t)^n = A := by
    simp [s, t, A, div_eq_mul_inv]
  obtain ⟨hdiag, hsum⟩ := htrace t ht
  have hpoint (x y : X) : K t x x ≤ c * K (t + s) x y := by
    have hsq : dist x y ^ 2 ≤ s := by
      dsimp [s]
      gcongr
      exact hdist x y
    have harg : dist x y ^ 2 / (4 * s) ≤ 1 / 4 := by
      apply (div_le_iff₀ (mul_pos (by norm_num) hs)).2
      linarith
    have h := hharnack t s ht hs x y
    rw [hratio] at h
    exact h.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (Real.sqrt_nonneg _))
        (hpos _ htadd x y))
  have hpoint' (x : X) : K t x x ≤ c := by
    obtain ⟨hint, hnorm⟩ := hmass _ htadd x
    have h := integral_mono (integrable_const (K t x x)) (hint.const_mul c) (hpoint x)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hnorm, mul_one] using h
  have hupper : (∫ x, K t x x ∂μ) ≤ c := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono hdiag (integrable_const c) hpoint'
  have hlower : ((k : ℝ) + 1) * Real.exp (-1) ≤ (∫ x, K t x x ∂μ) := by
    calc
      _ = ∑ j ∈ Finset.range (k + 1), Real.exp (-1) := by simp
      _ ≤ ∑ j ∈ Finset.range (k + 1), Real.exp (-(t * e j)) := by
        apply Finset.sum_le_sum
        intro j hj
        apply Real.exp_le_exp.mpr
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h := mul_le_mul_of_nonneg_left (he hjk) ht.le
        linarith
      _ ≤ _ := by
        rw [← hsum.tsum_eq]
        exact Summable.sum_le_tsum _ (fun j _ => (Real.exp_pos _).le) hsum.summable
  have hcancel : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hbound : (k : ℝ) + 1 ≤ Real.sqrt A * Real.exp (5 / 4) := by
    have h := mul_le_mul_of_nonneg_right (hlower.trans hupper) (Real.exp_pos 1).le
    rw [mul_assoc, hcancel, mul_one] at h
    dsimp [c] at h
    rw [mul_assoc, ← Real.exp_add] at h
    have hquarter : (1 / 4 : ℝ) + 1 = 5 / 4 := by norm_num
    simpa only [hquarter] using h
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hexp : Real.exp (5 / 4) ^ 2 = Real.exp (5 / 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    norm_num
  calc
    _ ≤ (Real.sqrt A * Real.exp (5 / 4))^2 := by
      gcongr
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt hA, hexp, mul_comm]
