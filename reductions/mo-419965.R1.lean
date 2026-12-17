import OMAStatements.S_mo_419965

/-!
Credit: @bigdegenenergy

The range `t ≤ 1/2`, `d ≤ 0` has a uniform geometric bound on consecutive
absolute summands: the exponential factor alone contributes a ratio at most
`exp (-1)`, and the coefficient contributes a ratio at most `2`. Pairing
consecutive terms then proves strict positivity without rearranging a
conditionally convergent series. The other parameter pairs and the total
mass are separated into two remaining questions.
-/

namespace OMA.R_mo_419965_R1

open OMA.S_mo_419965

/-- Geometrically decreasing alternating summands give the local result in the lower tail. -/
def H1 : Prop :=
  ∀ (t : ℝ) (d : ℤ), 0 < t → t ≤ 1 / 2 → d ≤ 0 →
    Summable (term t d) ∧ 0 < f t d

/-- Pointwise convergence and positivity on the complementary parameter pairs. -/
def H2 : Prop :=
  ∀ (t : ℝ) (d : ℤ), 0 < t → t < 1 → ((1 / 2 : ℝ) < t ∨ 0 < d) →
    Summable (term t d) ∧ 0 < f t d

/-- The global normalization, separate from the pointwise estimates. -/
def H3 : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → HasSum (f t) 1

private lemma finite_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (n : ℕ) :
    0 < qPochhammer t n := by
  unfold qPochhammer
  apply Finset.prod_pos
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  exact sub_pos.mpr (pow_lt_one₀ ht.le ht1 (by omega))

private lemma infinite_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    0 < qPochhammerInf t := by
  have hp (n : ℕ) : 0 < 1 - t ^ (n + 1) :=
    sub_pos.mpr (pow_lt_one₀ ht.le ht1 (Nat.succ_ne_zero n))
  have hg : Summable (fun n : ℕ => t ^ (n + 1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one ht.le ht1).mul_left t
  have hn : Summable (fun n : ℕ => ‖-(t ^ (n + 1))‖) := by
    simpa only [norm_neg, Real.norm_of_nonneg (pow_nonneg ht.le _)] using hg
  have hz : (∏' n : ℕ, (1 - t ^ (n + 1))) ≠ 0 := by
    simpa only [← sub_eq_add_neg] using
      (tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(t ^ (n + 1)))
        (fun n => by simpa only [← sub_eq_add_neg] using (hp n).ne') hn)
  exact lt_of_le_of_ne (tprod_nonneg fun n => (hp n).le) (Ne.symm hz)

lemma prove_H1 : H1 := by
  intro t d ht htHalf hd
  have ht1 : t < 1 := by linarith
  let x := fun k : ℕ => t ^ (d - (k : ℤ))
  let a := fun k : ℕ => t ^ (k.choose 2) / qPochhammer t k * Real.exp (-x k)
  have haPos (k : ℕ) : 0 < a k :=
    mul_pos (div_pos (pow_pos ht _) (finite_pos ht ht1 k)) (Real.exp_pos _)
  have hnorm (k : ℕ) : ‖term t d k‖ = a k := by
    change _ = t ^ (k.choose 2) / qPochhammer t k * Real.exp (-x k)
    rw [term, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    simp only [Real.norm_of_nonneg (pow_nonneg ht.le _),
      Real.norm_of_nonneg (finite_pos ht ht1 k).le, Real.norm_of_nonneg (Real.exp_pos _).le, x]
  have hsign (k : ℕ) : term t d k = (-1 : ℝ) ^ k * a k := by
    unfold term a x
    ring
  let r : ℝ := 2 * Real.exp (-1)
  have hr : r < 1 := by
    dsimp [r]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one₀ (Real.exp_pos _)]
    exact Real.exp_one_gt_two
  have hratio (k : ℕ) : a (k + 1) ≤ r * a k := by
    have hx : 1 ≤ x k :=
      one_le_zpow_of_nonpos₀ ht ht1.le (sub_nonpos.mpr (le_trans hd (Int.natCast_nonneg k)))
    have hxNext : x (k + 1) = x k * t⁻¹ := by
      dsimp only [x]
      rw [show d - ((k + 1 : ℕ) : ℤ) = (d - (k : ℤ)) + (-1) by push_cast; ring,
        zpow_add₀ ht.ne', zpow_neg_one]
    have hinv : 2 ≤ t⁻¹ := by
      rw [← one_div, le_div_iff₀ ht]
      linarith
    have hdiff : x k + 1 ≤ x (k + 1) := calc
      x k + 1 ≤ x k * 2 := by linarith
      _ ≤ x k * t⁻¹ := mul_le_mul_of_nonneg_left hinv (by linarith)
      _ = x (k + 1) := hxNext.symm
    have he : Real.exp (x k - x (k + 1)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpow : t ^ (k + 1) ≤ t := by
      rw [pow_succ]
      exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht1.le)
    have hp : 0 < 1 - t ^ (k + 1) := by linarith
    have hc : t ^ k / (1 - t ^ (k + 1)) ≤ 2 := by
      apply (div_le_iff₀ hp).2
      linarith [pow_le_one₀ (n := k) ht.le ht1.le]
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_right (k + 1) 1 (Nat.succ_pos k)]
      simp [Nat.choose_one_right, Nat.add_comm]
    have hP : qPochhammer t (k + 1) = qPochhammer t k * (1 - t ^ (k + 1)) := by
      unfold qPochhammer
      exact Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)) _
    have hstep : a (k + 1) = a k * (t ^ k / (1 - t ^ (k + 1))) *
        Real.exp (x k - x (k + 1)) := by
      rw [show x k - x (k + 1) = -x (k + 1) - -x k by ring, Real.exp_sub]
      dsimp only [a]
      rw [hchoose, pow_add, hP]
      field_simp [(finite_pos ht ht1 k).ne', hp.ne', (Real.exp_pos (-x k)).ne']
    rw [hstep]
    calc
      a k * (t ^ k / (1 - t ^ (k + 1))) * Real.exp (x k - x (k + 1))
          ≤ (a k * 2) * Real.exp (-1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc (haPos k).le) he
          (Real.exp_pos _).le (mul_nonneg (haPos k).le (by norm_num))
      _ = r * a k := by dsimp [r]; ring
  have hs : Summable (term t d) :=
    summable_of_ratio_norm_eventually_le hr (Filter.Eventually.of_forall fun k => by
      rw [hnorm, hnorm]
      exact hratio k)
  refine ⟨hs, ?_⟩
  -- Each paired sum is strictly positive, since its even term has larger magnitude.
  have hpair (k : ℕ) : 0 < term t d (2 * k) + term t d (2 * k + 1) := by
    have hlt : a (2 * k + 1) < a (2 * k) :=
      (hratio (2 * k)).trans_lt (mul_lt_of_lt_one_left (haPos _ ) hr)
    have hEvenSign : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hOddSign : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hEvenSign, one_mul]
    rw [hsign, hsign, hEvenSign, hOddSign]
    linarith
  have hEven : Summable (fun k : ℕ => term t d (2 * k)) :=
    hs.comp_injective (i := fun k : ℕ => 2 * k) (by intro a b h; dsimp at h; omega)
  have hOdd : Summable (fun k : ℕ => term t d (2 * k + 1)) :=
    hs.comp_injective (i := fun k : ℕ => 2 * k + 1) (by intro a b h; dsimp at h; omega)
  have htsum : 0 < ∑' k : ℕ, term t d k := by
    rw [← tsum_even_add_odd hEven hOdd, ← hEven.tsum_add hOdd]
    exact (hEven.add hOdd).tsum_pos (fun k => (hpair k).le) 0 (hpair 0)
  exact mul_pos (one_div_pos.mpr (infinite_pos ht ht1)) htsum

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_419965.main := by
  intro h1 h2 h3 t ht ht1
  have hlocal (d : ℤ) : Summable (term t d) ∧ 0 < f t d := by
    by_cases h : t ≤ 1 / 2 ∧ d ≤ 0
    · exact h1 t d ht h.1 h.2
    · by_cases htHalf : t ≤ 1 / 2
      · exact h2 t d ht ht1 (Or.inr (lt_of_not_ge fun hd => h ⟨htHalf, hd⟩))
      · exact h2 t d ht ht1 (Or.inl (lt_of_not_ge htHalf))
  exact ⟨fun d => (hlocal d).1, fun d => (hlocal d).2, h3 t ht ht1⟩

end OMA.R_mo_419965_R1
