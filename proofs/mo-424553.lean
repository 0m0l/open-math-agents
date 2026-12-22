import OMAStatements.S_mo_424553

open Filter Asymptotics Finset
open OMA.S_mo_424553

namespace OMA

private theorem tv_add_overlap {n : ℕ} (p q : Dist n) :
    tv n p q + overlap n p q = 1 := by
  have h (i : Fin n) : |p i - q i| = p i + q i - 2 * min (p i) (q i) := by
    rcases le_total (p i) (q i) with hi | hi
    · rw [min_eq_left hi, abs_of_nonpos (sub_nonpos.mpr hi)]
      ring
    · rw [min_eq_right hi, abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
  unfold tv overlap
  simp_rw [h]
  have hp : (∑ i : Fin n, p i) = 1 := p.2.2
  have hq : (∑ i : Fin n, q i) = 1 := q.2.2
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq]
  ring

private noncomputable def empirical {n k : ℕ} (hk : 0 < k) (x : Fin k → Fin n) :
    Dist n := by
  classical
  refine ⟨fun i => (∑ j, if x j = i then (1 : ℝ) else 0) / k, ?_, ?_⟩
  · intro i
    exact div_nonneg (Finset.sum_nonneg fun j _ => by split <;> norm_num) (by positivity)
  · rw [← Finset.sum_div, Finset.sum_comm]
    have h (j : Fin k) : (∑ i : Fin n, if x j = i then (1 : ℝ) else 0) = 1 := by
      simp [eq_comm]
    simp [h, Nat.ne_of_gt hk]

private theorem min_sum_le_sum_min {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {a : ℝ} (ha : 0 ≤ a) :
    min (∑ i ∈ s, f i) a ≤ ∑ i ∈ s, min (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ha]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    by_cases hi' : a ≤ f i
    · rw [min_eq_right hi']
      exact (min_le_right _ _).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => le_min (hf j) ha))
    · rw [min_eq_left (le_of_not_ge hi')]
      by_cases hs : a ≤ ∑ j ∈ s, f j
      · rw [min_eq_right hs] at ih
        exact (min_le_right _ _).trans (by linarith only [hf i, ih])
      · rw [min_eq_left (le_of_not_ge hs)] at ih
        exact (min_le_left _ _).trans (add_le_add_right ih _)

private theorem empirical_overlap_le {n k : ℕ} (hk : 0 < k)
    (x : Fin k → Fin n) (q : Dist n) :
    (k : ℝ) * overlap n (empirical hk x) q ≤
      ∑ j, min 1 ((k : ℝ) * q (x j)) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold overlap
  rw [Finset.mul_sum]
  calc
    _ = ∑ i : Fin n, min (∑ j, if x j = i then (1 : ℝ) else 0) ((k : ℝ) * q i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_min_of_nonneg _ _ hk'.le]
      change min ((k : ℝ) * ((∑ j, if x j = i then (1 : ℝ) else 0) / k)) _ = _
      rw [mul_div_cancel₀ _ hk'.ne']
    _ ≤ ∑ i : Fin n, ∑ j : Fin k,
          min (if x j = i then (1 : ℝ) else 0) ((k : ℝ) * q i) := by
      exact Finset.sum_le_sum fun i _ =>
        min_sum_le_sum_min _ _ (fun j => by split <;> norm_num)
          (mul_nonneg hk'.le (q.2.1 i))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (x j)]
      · simp
      · intro i _ hi
        rw [if_neg (Ne.symm hi)]
        exact min_eq_left (mul_nonneg hk'.le (q.2.1 i))
      · simp

private noncomputable def score {n k : ℕ} (q : Dist n) (x : Fin k → Fin n) : ℝ :=
  ∑ j, min 1 ((k : ℝ) * q (x j))

private theorem exp_le_one_add {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    Real.exp t ≤ 1 + Real.exp 1 * t := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr h₁) h₀ (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  linarith

/-- The exponential sum over empirical samples factors into one sum for each draw. -/
private theorem score_sum_bound {n k : ℕ} (hn : 0 < n)
    (hk : k * k ≤ n) (q : Dist n) :
    (∑ x : Fin k → Fin n, Real.exp (score q x)) ≤
      (n : ℝ)^k * Real.exp (Real.exp 1) := by
  classical
  let b := Real.exp 1
  let w (i : Fin n) := Real.exp (min 1 ((k : ℝ) * q i))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (∑ i : Fin n, q i) = 1 := q.2.2
  have hw : (∑ i, w i) ≤ (n : ℝ) + b * k := calc
    _ ≤ ∑ i : Fin n, (1 + b * ((k : ℝ) * q i)) := by
      apply Finset.sum_le_sum
      intro i _
      have ht : 0 ≤ (k : ℝ) * q i := mul_nonneg (by positivity) (q.2.1 i)
      exact (exp_le_one_add (le_min zero_le_one ht) (min_le_left _ _)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos 1).le) _)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq]
      simp
  have hw' : (∑ i, w i) ≤ (n : ℝ) * Real.exp (b * k / n) := calc
    _ ≤ (n : ℝ) + b * k := hw
    _ = (n : ℝ) * (b * k / n + 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn'.le
  have hk' : (k : ℝ) * k ≤ n := by exact_mod_cast hk
  calc
    (∑ x : Fin k → Fin n, Real.exp (score q x)) = (∑ i, w i)^k := by
      simp_rw [score, Real.exp_sum]
      simpa [w] using (Finset.sum_pow' Finset.univ w k).symm
    _ ≤ ((n : ℝ) * Real.exp (b * k / n))^k :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hw' _
    _ = (n : ℝ)^k * Real.exp ((k : ℝ) * (b * k / n)) := by
      rw [mul_pow, Real.exp_nat_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [← mul_div_assoc, div_le_iff₀ hn']
      calc
        (k : ℝ) * (b * k) = b * ((k : ℝ) * k) := by ring
        _ ≤ b * n := mul_le_mul_of_nonneg_left hk' (Real.exp_pos _).le

/-- Summing over samples and centers bounds the size of a cover. -/
private theorem card_of_cover {n k d : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk₂ : k * k ≤ n) (δ : ℝ)
    (hδ : Real.exp 1 + (d : ℝ) * Real.log n ≤ (k : ℝ) * δ)
    (C : Finset (Dist n)) (hC : Cover n (1 - δ) C) :
    n^d ≤ C.card := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let b := Real.exp 1
  have hpoint (x : Fin k → Fin n) :
      (n : ℝ)^d * Real.exp b ≤ ∑ q ∈ C, Real.exp (score q x) := by
    obtain ⟨q, hq, htv⟩ := hC (empirical hk x)
    have hov : δ ≤ overlap n (empirical hk x) q := by
      linarith only [htv, tv_add_overlap (empirical hk x) q]
    have hscore : b + (d : ℝ) * Real.log n ≤ score q x :=
      hδ.trans ((mul_le_mul_of_nonneg_left hov (by positivity)).trans
        (empirical_overlap_le hk x q))
    have hexp := Real.exp_le_exp.mpr hscore
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hn', mul_comm] at hexp
    exact hexp.trans (Finset.single_le_sum (f := fun q => Real.exp (score q x))
      (fun _ _ => (Real.exp_pos _).le) hq)
  have htotal :
      (n : ℝ)^k * ((n : ℝ)^d * Real.exp b) ≤ (C.card : ℝ) * ((n : ℝ)^k * Real.exp b) :=
    calc
      _ = ∑ _ : Fin k → Fin n, (n : ℝ)^d * Real.exp b := by
        simp [Fintype.card_pi, Finset.prod_const]
      _ ≤ ∑ x : Fin k → Fin n, ∑ q ∈ C, Real.exp (score q x) :=
        Finset.sum_le_sum fun x _ => hpoint x
      _ = ∑ q ∈ C, ∑ x : Fin k → Fin n, Real.exp (score q x) := Finset.sum_comm
      _ ≤ ∑ _q ∈ C, (n : ℝ)^k * Real.exp b :=
        Finset.sum_le_sum fun q _ => score_sum_bound hn hk₂ q
      _ = _ := by simp
  rw [mul_left_comm] at htotal
  have hreal := le_of_mul_le_mul_right htotal (by positivity : 0 < (n : ℝ)^k * Real.exp b)
  exact_mod_cast hreal

-- adapted from `polylog_small` in Erdos1099.erdos_1099.variants.lcm.R1.H1.R1.H2.lean.
private theorem eventually_score_threshold (α : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp 1 + (d : ℝ) * Real.log n ≤ (n.sqrt : ℝ) * Real.log (n : ℝ) ^ (-α) := by
  let A : ℝ := (d : ℝ) + Real.exp 1
  have hA : 0 < 2 * A := by dsimp [A]; positivity
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop (α + 1)
    (show 0 < (1 / 2 : ℝ) by norm_num)).comp_tendsto hnat
  filter_upwards [hsmall.bound (inv_pos.mpr hA),
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with n hbound hlog hn
  change ‖Real.log (n : ℝ) ^ (α + 1)‖ ≤ (2 * A)⁻¹ * ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ at hbound
  change 1 ≤ Real.log (n : ℝ) at hlog
  have hlog' : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog'.le _), ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hbound
  have hpoly := (le_inv_mul_iff₀ hA).mp hbound
  have hsq : (n : ℝ) < ((n.sqrt : ℝ) + 1) * ((n.sqrt : ℝ) + 1) := by
    exact_mod_cast Nat.lt_succ_sqrt n
  have hk : (1 : ℝ) ≤ n.sqrt := by
    exact_mod_cast Nat.sqrt_pos.mpr hn
  have hk' : (n.sqrt : ℝ) + 1 ≤ 2 * (n.sqrt : ℝ) := by linarith
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * (n.sqrt : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hsq.le.trans ?_⟩
    simpa only [pow_two] using mul_self_le_mul_self (by positivity) hk'
  have hprod := hpoly.trans hsqrt
  rw [Real.rpow_add hlog', Real.rpow_one] at hprod
  rw [Real.rpow_neg hlog'.le, ← div_eq_mul_inv]
  calc
    Real.exp 1 + (d : ℝ) * Real.log n ≤ A * Real.log n := by
      dsimp [A]
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (Real.exp_pos 1).le]
    _ ≤ _ := (le_div_iff₀ (Real.rpow_pos_of_pos hlog' _)).mpr (by nlinarith only [hprod])

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_424553.main := by
  intro α _ d
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℕ)).and (eventually_score_threshold α d))
  refine ⟨N, fun n hn C hC => ?_⟩
  obtain ⟨hn₀, hδ⟩ := hN n hn
  exact card_of_cover hn₀ (Nat.sqrt_pos.mpr hn₀) (Nat.sqrt_le n) _ hδ C hC
