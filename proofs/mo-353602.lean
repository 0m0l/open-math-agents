import OMAStatements.S_mo_353602
import Mathlib

namespace OMA.S_mo_353602

private lemma ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, 0 < (ascPochhammer ℝ n).eval x
  | 0 => by simp
  | n + 1 => by
    rw [ascPochhammer_succ_eval]
    have h1 := ascPochhammer_eval_pos hx n
    positivity

private lemma ascPochhammer_three_halves :
    ∀ n : ℕ, (ascPochhammer ℝ n).eval (3 / 2 : ℝ) =
      (2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ)
  | 0 => by simp
  | n + 1 => by
    simp only [ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one]
    rw [ascPochhammer_three_halves n]
    ring

private lemma coeff_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 < ordinaryHypergeometricCoefficient a b c n := by
  unfold ordinaryHypergeometricCoefficient
  have h1 := ascPochhammer_eval_pos ha n
  have h2 := ascPochhammer_eval_pos hb n
  have h3 := ascPochhammer_eval_pos hc n
  positivity

private lemma coeff_zero (a b c : ℝ) :
    ordinaryHypergeometricCoefficient a b c 0 = 1 := by
  simp [ordinaryHypergeometricCoefficient]

private lemma coeff_three_halves (r : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient (3 / 2 : ℝ) (1 + r) (1 / 2 + r) n =
      (2 * (n : ℝ) + 1) *
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 + r) (1 / 2 + r) n := by
  unfold ordinaryHypergeometricCoefficient
  rw [ascPochhammer_three_halves n]
  ring

private lemma coeff_succ_eq {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 + r) (1 / 2 + r) (n + 1) *
        (((n : ℝ) + 1) * (1 / 2 + r + (n : ℝ))) =
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 + r) (1 / 2 + r) n *
        ((1 / 2 + (n : ℝ)) * (1 + r + (n : ℝ))) := by
  unfold ordinaryHypergeometricCoefficient
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    ascPochhammer_succ_eval]
  have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpc : (ascPochhammer ℝ n).eval (1 / 2 + r) ≠ 0 :=
    ne_of_gt (ascPochhammer_eval_pos (by linarith) n)
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 1 / 2 + r + (n : ℝ) ≠ 0 := by positivity
  field_simp [hfac, hpc, h1, h2]

private lemma coeff_diff_eq {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ordinaryHypergeometricCoefficient (3 / 2 : ℝ) (1 + r) (1 / 2 + r) (n + 1) -
      ordinaryHypergeometricCoefficient (3 / 2 : ℝ) (1 + r) (1 / 2 + r) n =
      (1 + ((n : ℝ) + 1) / (r + (n : ℝ) + 1)) *
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 + r) (1 / 2 + r) (n + 1) := by
  rw [coeff_three_halves r (n + 1), coeff_three_halves r n]
  simp only [Nat.cast_add, Nat.cast_one]
  have hrel := coeff_succ_eq hr n
  set c0 := ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 + r) (1 / 2 + r) n
  set c1 := ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 + r) (1 / 2 + r) (n + 1)
  have hden : r + (n : ℝ) + 1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  have hdiv : ((n : ℝ) + 1) / (r + (n : ℝ) + 1) * (r + (n : ℝ) + 1) = (n : ℝ) + 1 :=
    div_mul_cancel₀ _ hden
  have hcn : (2 * (n : ℝ) + 1) * c0 * (r + (n : ℝ) + 1) =
      2 * ((n : ℝ) + 1) * (1 / 2 + r + (n : ℝ)) * c1 := by
    nlinarith
  have hrhs : (1 + ((n : ℝ) + 1) / (r + (n : ℝ) + 1)) * c1 * (r + (n : ℝ) + 1) =
      (r + 2 * (n : ℝ) + 2) * c1 := by
    calc (1 + ((n : ℝ) + 1) / (r + (n : ℝ) + 1)) * c1 * (r + (n : ℝ) + 1)
        = (r + (n : ℝ) + 1 + ((n : ℝ) + 1) / (r + (n : ℝ) + 1) * (r + (n : ℝ) + 1)) * c1 := by
            ring
      _ = (r + 2 * (n : ℝ) + 2) * c1 := by rw [hdiv]; ring
  rw [hrhs]
  nlinarith

private lemma summable_hyp {a b c z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hz0 : 0 < z) (hz1 : z < 1) :
    Summable (fun n : ℕ => ordinaryHypergeometricCoefficient a b c n * z ^ n) := by
  have habc : ∀ kn : ℕ, (kn : ℝ) ≠ -a ∧ (kn : ℝ) ≠ -b ∧ (kn : ℝ) ≠ -c := fun kn =>
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) kn],
     by linarith [Nat.cast_nonneg (α := ℝ) kn],
     by linarith [Nat.cast_nonneg (α := ℝ) kn]⟩
  have hrad : (ordinaryHypergeometricSeries ℝ a b c).radius = 1 :=
    ordinaryHypergeometricSeries_radius_eq_one ℝ a b c habc
  have hz_mem : z ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
    rw [Metric.mem_eball, hrad, edist_dist, dist_zero_right, Real.norm_of_nonneg hz0.le,
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hz1
  have hsum := (ordinaryHypergeometricSeries ℝ a b c).summable hz_mem
  simpa only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul] using hsum

private lemma hyp_eq_tsum (a b c z : ℝ) :
    ordinaryHypergeometric a b c z =
      ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * z ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [ordinaryHypergeometricCoefficient, smul_eq_mul]

private lemma hyp_pos {a b c z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hz0 : 0 < z) (hz1 : z < 1) :
    0 < ordinaryHypergeometric a b c z := by
  rw [hyp_eq_tsum]
  have hsum := summable_hyp ha hb hc hz0 hz1
  have hnonneg : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient a b c n * z ^ n := fun n =>
    mul_nonneg (coeff_pos ha hb hc n).le (pow_nonneg hz0.le n)
  have h0 : (1 : ℝ) ≤ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * z ^ n := by
    have := hsum.le_tsum 0 (fun n _ => hnonneg n)
    simpa [coeff_zero] using this
  linarith

private lemma key_bound {r z : ℝ} (hr : 0 < r) (hz0 : 0 < z) (hz1 : z < 1) :
    (1 - z) * ordinaryHypergeometric (3 / 2 : ℝ) (1 + r) (1 / 2 + r) z ≤
      (1 - 1 / (2 * r)) * ordinaryHypergeometric (1 / 2 : ℝ) (1 + r) (1 / 2 + r) z +
      (1 / (2 * r)) * ordinaryHypergeometric (3 / 2 : ℝ) (1 + r) (1 / 2 + r) z := by
  set c : ℕ → ℝ := ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 + r) (1 / 2 + r)
  set d : ℕ → ℝ := ordinaryHypergeometricCoefficient (3 / 2 : ℝ) (1 + r) (1 / 2 + r)
  have hc_sum : Summable (fun n => c n * z ^ n) :=
    summable_hyp (by norm_num) (by linarith) (by linarith) hz0 hz1
  have hd_sum : Summable (fun n => d n * z ^ n) :=
    summable_hyp (by norm_num) (by linarith) (by linarith) hz0 hz1
  have hc_shift : Summable (fun n => c (n + 1) * z ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 hc_sum
  have hd_shift : Summable (fun n => d (n + 1) * z ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 hd_sum
  have hdz_sum : Summable (fun n => d n * z ^ (n + 1)) := by
    have := hd_sum.mul_left z
    refine this.congr (fun n => ?_)
    rw [pow_succ']
    ring
  have hdiff_sum : Summable (fun n => (d (n + 1) - d n) * z ^ (n + 1)) := by
    have := hd_shift.sub hdz_sum
    refine this.congr (fun n => ?_)
    ring
  have hrhs_shift : Summable (fun n =>
      ((1 - 1 / (2 * r)) * (c (n + 1) * z ^ (n + 1)) +
        (1 / (2 * r)) * (d (n + 1) * z ^ (n + 1)))) :=
    (hc_shift.mul_left (1 - 1 / (2 * r))).add (hd_shift.mul_left (1 / (2 * r)))
  have hterm_le : ∀ n : ℕ,
      (d (n + 1) - d n) * z ^ (n + 1) ≤
        (1 - 1 / (2 * r)) * (c (n + 1) * z ^ (n + 1)) +
          (1 / (2 * r)) * (d (n + 1) * z ^ (n + 1)) := by
    intro n
    have hdiff := coeff_diff_eq hr n
    have hd_eq := coeff_three_halves r (n + 1)
    have hcn_pos : 0 < c (n + 1) := coeff_pos (by norm_num) (by linarith) (by linarith) (n + 1)
    have hz_pos : 0 < z ^ (n + 1) := pow_pos hz0 (n + 1)
    have hfrac : ((n : ℝ) + 1) / (r + (n : ℝ) + 1) ≤ ((n : ℝ) + 1) / r := by
      apply div_le_div_of_nonneg_left (by positivity) hr (by linarith)
    have hcomb : (1 + ((n : ℝ) + 1) / r) * c (n + 1) =
        (1 - 1 / (2 * r)) * c (n + 1) + (1 / (2 * r)) * d (n + 1) := by
      change (1 + ((n : ℝ) + 1) / r) * c (n + 1) =
        (1 - 1 / (2 * r)) * c (n + 1) + (1 / (2 * r)) * d (n + 1)
      rw [show d (n + 1) = (2 * ((n + 1 : ℕ) : ℝ) + 1) * c (n + 1) from hd_eq]
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [ne_of_gt hr]
      ring
    calc (d (n + 1) - d n) * z ^ (n + 1)
        = (1 + ((n : ℝ) + 1) / (r + (n : ℝ) + 1)) * c (n + 1) * z ^ (n + 1) := by rw [hdiff]
      _ ≤ (1 + ((n : ℝ) + 1) / r) * c (n + 1) * z ^ (n + 1) := by
          gcongr
      _ = ((1 - 1 / (2 * r)) * c (n + 1) + (1 / (2 * r)) * d (n + 1)) * z ^ (n + 1) := by
          rw [hcomb]
      _ = (1 - 1 / (2 * r)) * (c (n + 1) * z ^ (n + 1)) +
            (1 / (2 * r)) * (d (n + 1) * z ^ (n + 1)) := by ring
  have htsum_le := hdiff_sum.tsum_le_tsum hterm_le hrhs_shift
  have hA : ordinaryHypergeometric (3 / 2 : ℝ) (1 + r) (1 / 2 + r) z = ∑' n, d n * z ^ n :=
    hyp_eq_tsum _ _ _ _
  have hB : ordinaryHypergeometric (1 / 2 : ℝ) (1 + r) (1 / 2 + r) z = ∑' n, c n * z ^ n :=
    hyp_eq_tsum _ _ _ _
  have hA_split : ∑' n, d n * z ^ n = 1 + ∑' n, d (n + 1) * z ^ (n + 1) := by
    rw [hd_sum.tsum_eq_zero_add]
    simp [d, coeff_zero]
  have hB_split : ∑' n, c n * z ^ n = 1 + ∑' n, c (n + 1) * z ^ (n + 1) := by
    rw [hc_sum.tsum_eq_zero_add]
    simp [c, coeff_zero]
  have hzA : z * (∑' n, d n * z ^ n) = ∑' n, d n * z ^ (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    rw [pow_succ']
    ring
  have hlhs_eq : (1 - z) * (∑' n, d n * z ^ n) =
      1 + ∑' n, (d (n + 1) - d n) * z ^ (n + 1) := by
    have hsub : (∑' n, d (n + 1) * z ^ (n + 1)) - (∑' n, d n * z ^ (n + 1)) =
        ∑' n, (d (n + 1) - d n) * z ^ (n + 1) := by
      rw [← hd_shift.tsum_sub hdz_sum]
      refine tsum_congr (fun n => ?_)
      ring
    calc (1 - z) * (∑' n, d n * z ^ n)
        = (∑' n, d n * z ^ n) - z * (∑' n, d n * z ^ n) := by ring
      _ = (1 + ∑' n, d (n + 1) * z ^ (n + 1)) - ∑' n, d n * z ^ (n + 1) := by
          rw [hzA, hA_split]
      _ = 1 + ((∑' n, d (n + 1) * z ^ (n + 1)) - ∑' n, d n * z ^ (n + 1)) := by ring
      _ = 1 + ∑' n, (d (n + 1) - d n) * z ^ (n + 1) := by rw [hsub]
  have hrhs_eq : ∑' n, ((1 - 1 / (2 * r)) * (c (n + 1) * z ^ (n + 1)) +
        (1 / (2 * r)) * (d (n + 1) * z ^ (n + 1))) =
      (1 - 1 / (2 * r)) * (∑' n, c (n + 1) * z ^ (n + 1)) +
        (1 / (2 * r)) * (∑' n, d (n + 1) * z ^ (n + 1)) := by
    rw [(hc_shift.mul_left _).tsum_add (hd_shift.mul_left _), tsum_mul_left, tsum_mul_left]
  rw [hA, hB, hlhs_eq]
  rw [hrhs_eq] at htsum_le
  rw [hB_split, hA_split]
  linarith

end OMA.S_mo_353602

theorem OMA.solution : type_of% @OMA.S_mo_353602.main := by
  intro w hw k hk
  rcases hw with ⟨hw0, hw1⟩
  rcases hk with ⟨hk0, hk1⟩
  set r : ℝ := 1 / k
  set z : ℝ := (1 - w) / (1 + w)
  have hr5 : 5 < r := by
    rw [show r = 1 / k from rfl]
    rw [lt_div_iff₀ hk0]
    linarith
  have hr0 : 0 < r := by linarith
  have hw_add : 0 < 1 + w := by linarith
  have hz0 : 0 < z := div_pos (by linarith) hw_add
  have hz1 : z < 1 := by
    rw [show z = (1 - w) / (1 + w) from rfl, div_lt_one hw_add]
    linarith
  have h1mz : 1 - z = 2 * w / (1 + w) := by
    rw [show z = (1 - w) / (1 + w) from rfl]
    field_simp [ne_of_gt hw_add]
    ring
  have hk_eq : k / (k - 1) = -(1 / (r - 1)) := by
    have hk_ne : k - 1 ≠ 0 := by linarith
    have hr_ne : r - 1 ≠ 0 := by linarith
    have hkr : r * k = 1 := by
      rw [show r = 1 / k from rfl]
      exact one_div_mul_cancel (ne_of_gt hk0)
    rw [div_eq_iff hk_ne]
    apply mul_right_cancel₀ hr_ne
    calc k * (r - 1) = r * k - k := by ring
      _ = 1 - k := by rw [hkr]
      _ = -(1 / (r - 1) * (r - 1)) * (k - 1) := by rw [one_div_mul_cancel hr_ne]; ring
      _ = -(1 / (r - 1)) * (k - 1) * (r - 1) := by ring
  have h1k : 1 + 1 / k = 1 + r := rfl
  have h2k : 1 / 2 + 1 / k = 1 / 2 + r := rfl
  set A : ℝ := ordinaryHypergeometric (3 / 2 : ℝ) (1 + r) (1 / 2 + r) z
  set B : ℝ := ordinaryHypergeometric (1 / 2 : ℝ) (1 + r) (1 / 2 + r) z
  have hA_pos : 0 < A := OMA.S_mo_353602.hyp_pos (by norm_num) (by linarith) (by linarith) hz0 hz1
  have hB_pos : 0 < B := OMA.S_mo_353602.hyp_pos (by norm_num) (by linarith) (by linarith) hz0 hz1
  have hh_eq : OMA.S_mo_353602.h k w + 1 =
      (A / B) * (1 / (1 + w) * (w * (1 - w) - 1 / (r - 1))) := by
    unfold OMA.S_mo_353602.h
    rw [h1k, h2k, hk_eq]
    change A / B * (1 / (1 + w) * (-(1 / (r - 1)) + w * (1 - w))) - 1 + 1 = _
    ring
  have hmain_lt : OMA.S_mo_353602.h k w + 1 < (1 - w) / 2 := by
    rw [hh_eq]
    by_cases hsign : w * (1 - w) ≤ 1 / (r - 1)
    · have hfac : w * (1 - w) - 1 / (r - 1) ≤ 0 := by linarith
      have hprod : (A / B) * (1 / (1 + w) * (w * (1 - w) - 1 / (r - 1))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_pos hA_pos hB_pos).le
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac)
      linarith
    · push_neg at hsign
      have hfac_pos : 0 < w * (1 - w) - 1 / (r - 1) := by linarith
      have hkey := OMA.S_mo_353602.key_bound hr0 hz0 hz1
      have hkey' : (1 - z - 1 / (2 * r)) * A ≤ (1 - 1 / (2 * r)) * B := by
        change (1 - z) * A ≤ (1 - 1 / (2 * r)) * B + (1 / (2 * r)) * A at hkey
        linarith
      have hwr : 1 / (r - 1) < w := by
        have : w * (1 - w) < w := by nlinarith
        linarith
      have hden_pos : 0 < 1 - z - 1 / (2 * r) := by
        rw [h1mz]
        have h1 : w < 2 * w / (1 + w) := by
          rw [lt_div_iff₀ hw_add]
          nlinarith
        have h2 : 1 / (2 * r) < 1 / (r - 1) := by
          apply one_div_lt_one_div_of_lt (by linarith) (by linarith)
        linarith
      have hAB_le : A / B ≤ (1 - 1 / (2 * r)) / (1 - z - 1 / (2 * r)) := by
        rw [div_le_div_iff₀ hB_pos hden_pos]
        linarith
      have hstep1 : (A / B) * (1 / (1 + w) * (w * (1 - w) - 1 / (r - 1))) ≤
          ((1 - 1 / (2 * r)) / (1 - z - 1 / (2 * r))) *
            (1 / (1 + w) * (w * (1 - w) - 1 / (r - 1))) := by
        apply mul_le_mul_of_nonneg_right hAB_le
        positivity
      have hstep2 : ((1 - 1 / (2 * r)) / (1 - z - 1 / (2 * r))) *
            (1 / (1 + w) * (w * (1 - w) - 1 / (r - 1))) < (1 - w) / 2 := by
        have hpos_mul : 0 < 2 * (1 + w) * (1 - z - 1 / (2 * r)) := by positivity
        rw [← sub_pos]
        have hrew : (1 - w) / 2 - ((1 - 1 / (2 * r)) / (1 - z - 1 / (2 * r))) *
              (1 / (1 + w) * (w * (1 - w) - 1 / (r - 1))) =
            ((4 * r - 2) - (r - 1) * (1 - w) ^ 2) /
              (4 * r * (r - 1) * (1 + w) * (1 - z - 1 / (2 * r))) := by
          have hr1_ne : r - 1 ≠ 0 := by linarith
          have h2r_ne : 2 * r ≠ 0 := by positivity
          have hw_ne : 1 + w ≠ 0 := by linarith
          have hden_ne : 1 - z - 1 / (2 * r) ≠ 0 := ne_of_gt hden_pos
          have hbig_ne : 4 * r * (r - 1) * (1 + w) * (1 - z - 1 / (2 * r)) ≠ 0 := by positivity
          rw [eq_div_iff hbig_ne]
          have hcancel1 : (1 - 1 / (2 * r)) / (1 - z - 1 / (2 * r)) *
              (1 / (1 + w) * (w * (1 - w) - 1 / (r - 1))) *
              (4 * r * (r - 1) * (1 + w) * (1 - z - 1 / (2 * r))) =
              2 * (2 * r - 1) * ((r - 1) * w * (1 - w) - 1) := by
            have h1 : (1 - 1 / (2 * r)) * (2 * r) = 2 * r - 1 := by
              rw [sub_mul, one_div_mul_cancel h2r_ne, one_mul]
            have h2 : (w * (1 - w) - 1 / (r - 1)) * (r - 1) = (r - 1) * w * (1 - w) - 1 := by
              rw [sub_mul, one_div_mul_cancel hr1_ne]; ring
            have h3 : (1 - z - 1 / (2 * r))⁻¹ * (1 - z - 1 / (2 * r)) = 1 :=
              inv_mul_cancel₀ hden_ne
            have h4 : (1 + w)⁻¹ * (1 + w) = 1 := inv_mul_cancel₀ hw_ne
            calc (1 - 1 / (2 * r)) / (1 - z - 1 / (2 * r)) *
                  (1 / (1 + w) * (w * (1 - w) - 1 / (r - 1))) *
                  (4 * r * (r - 1) * (1 + w) * (1 - z - 1 / (2 * r)))
                = 2 * ((1 - 1 / (2 * r)) * (2 * r)) *
                  ((w * (1 - w) - 1 / (r - 1)) * (r - 1)) *
                  ((1 - z - 1 / (2 * r))⁻¹ * (1 - z - 1 / (2 * r))) *
                  ((1 + w)⁻¹ * (1 + w)) := by rw [div_eq_mul_inv, one_div]; ring
              _ = 2 * (2 * r - 1) * ((r - 1) * w * (1 - w) - 1) := by rw [h1, h2, h3, h4]; ring
          have hcancel2 : (1 - w) / 2 * (4 * r * (r - 1) * (1 + w) * (1 - z - 1 / (2 * r))) =
              (r - 1) * (1 - w) * (4 * r * w - (1 + w)) := by
            have h5 : (1 + w) * (1 - z - 1 / (2 * r)) * (2 * r) = 4 * r * w - (1 + w) := by
              rw [h1mz]
              have ha : (1 + w) * (2 * w / (1 + w)) = 2 * w := mul_div_cancel₀ _ hw_ne
              have hb : (1 / (2 * r)) * (2 * r) = 1 := one_div_mul_cancel h2r_ne
              calc (1 + w) * (2 * w / (1 + w) - 1 / (2 * r)) * (2 * r)
                  = ((1 + w) * (2 * w / (1 + w))) * (2 * r) -
                    (1 + w) * ((1 / (2 * r)) * (2 * r)) := by ring
                _ = 2 * w * (2 * r) - (1 + w) * 1 := by rw [ha, hb]
                _ = 4 * r * w - (1 + w) := by ring
            calc (1 - w) / 2 * (4 * r * (r - 1) * (1 + w) * (1 - z - 1 / (2 * r)))
                = (r - 1) * (1 - w) * ((1 + w) * (1 - z - 1 / (2 * r)) * (2 * r)) := by ring
              _ = (r - 1) * (1 - w) * (4 * r * w - (1 + w)) := by rw [h5]
          rw [sub_mul, hcancel1, hcancel2]
          ring
        rw [hrew]
        apply div_pos
        · have hsq : (1 - w) ^ 2 < 1 := by nlinarith
          nlinarith
        · have hr1_pos : 0 < r - 1 := by linarith
          positivity
      linarith
  have h12 : (1 - w) / 2 < 1 / 2 := by linarith
  exact ⟨by linarith, hmain_lt, h12⟩
