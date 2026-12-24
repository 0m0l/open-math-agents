import OMAStatements.S_mo_293141

/-!
Source: https://mathoverflow.net/questions/293141
Credit: @Kay0k1

Sharp conditional exponent test for SL_n. For each positive q,
take M(q,k) to be the q-mass of a matrix coefficient on shell k.
Assume exponential upper and lower estimates with arbitrarily small
exponential losses at the model rate n-1-q/2 (Haar growth n-1,
decay 1/2). Then the threshold for summability at every p+epsilon
is exactly 2(n-1), and p=2 works precisely at n=2. This does not
establish the estimates for the arithmetic quotient or identify its
spectrum. No convergence assumption at the critical exponent is used.
-/

open OMA.S_mo_293141

theorem OMA.solution : type_of% @OMA.S_mo_293141.main := by
  intro n M hn h
  have test (p : ℝ) (hp : 0 ≤ p) : Above M p ↔ 2 * ((n : ℝ)-1) ≤ p := by
    constructor
    · intro hs
      by_contra! hlt
      let q := (p + 2 * ((n : ℝ)-1))/2
      have pq : p < q := by dsimp [q]; linarith
      let δ := ((n : ℝ)-1-q/2)/2
      have hd : 0 < δ := by dsimp [δ,q]; linarith
      obtain ⟨c,C,hc,b⟩ := h q (hp.trans_lt pq) δ hd
      have low : Summable (fun k : ℕ => Real.exp (k * ((n : ℝ)-1-q/2-δ))) := by
        apply ((hs q pq).mul_left c⁻¹).of_nonneg_of_le (fun _ => Real.exp_nonneg _)
        intro k
        exact (le_inv_mul_iff₀ hc).mpr (b k).1
      have bad := Real.summable_exp_nat_mul_iff.mp low
      dsimp [δ] at bad hd
      linarith
    · intro bound q pq
      let δ := (q/2 - ((n : ℝ)-1))/2
      have hd : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨c,C,hc,b⟩ := h q (hp.trans_lt pq) δ hd
      have neg : (n : ℝ)-1-q/2+δ < 0 := by dsimp [δ]; linarith
      apply ((Real.summable_exp_nat_mul_iff.mpr neg).mul_left C).of_nonneg_of_le
      · intro k
        exact (mul_nonneg hc.le (Real.exp_nonneg _)).trans (b k).1
      · exact fun k => (b k).2
  refine ⟨test, ?_⟩
  rw [test 2 (by norm_num)]
  constructor
  · intro h2
    have le : (n : ℝ) ≤ 2 := by linarith
    exact le_antisymm (by exact_mod_cast le) hn
  · rintro rfl
    norm_num
