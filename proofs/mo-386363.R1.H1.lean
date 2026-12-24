import OMAReductions.R_mo_386363_R1

-- Step H1 of reduction R1 for mo-386363. Credit: @bigdegenenergy.

namespace OMA.P_mo_386363_R1_H1

open OMA.S_mo_386363

lemma psqrt_sq (z : ℂ) : principalSqrt z ^ 2 = z := by
  unfold principalSqrt
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow z 2

lemma psqrt_re_nonneg (z : ℂ) : 0 ≤ (principalSqrt z).re := by
  unfold principalSqrt
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    have : (Complex.log z * ((1 : ℂ) / 2)).im = Complex.arg z / 2 := by
      have e : (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
      ring
    rw [this]; constructor <;> linarith

lemma psqrt_cone {z : ℂ} (hz : 0 < z.re) :
    |(principalSqrt z).im| < (principalSqrt z).re := by
  have h := psqrt_sq z
  have h0 := psqrt_re_nonneg z
  set x := principalSqrt z
  have hre : z.re = x.re ^ 2 - x.im ^ 2 := by
    rw [← h]; simp [sq, Complex.mul_re]
  apply abs_lt_of_sq_lt_sq _ h0
  linarith

lemma key {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) :
    principalSqrt (A * B) = principalSqrt A * principalSqrt B ∧
    0 < (principalSqrt A * principalSqrt B).re ∧
    ‖principalSqrt A - principalSqrt B‖ < ‖principalSqrt A + principalSqrt B‖ ∧
    0 < (principalSqrt A).re ∧ 0 < (principalSqrt B).re := by
  have cx := psqrt_cone hA
  have cy := psqrt_cone hB
  set x := principalSqrt A with hx
  set y := principalSqrt B with hy
  have hxr : 0 < x.re := lt_of_le_of_lt (abs_nonneg _) cx
  have hyr : 0 < y.re := lt_of_le_of_lt (abs_nonneg _) cy
  have hii : |x.im * y.im| < x.re * y.re := by
    rw [abs_mul]
    exact mul_lt_mul'' cx cy (abs_nonneg _) (abs_nonneg _)
  have hii1 := le_abs_self (x.im * y.im)
  have hii2 := neg_abs_le (x.im * y.im)
  have hxy : 0 < (x * y).re := by
    rw [Complex.mul_re]; linarith
  refine ⟨?_, hxy, ?_, hxr, hyr⟩
  · have hw := psqrt_sq (A * B)
    have hw0 := psqrt_re_nonneg (A * B)
    set w := principalSqrt (A * B)
    have e : (w - x * y) * (w + x * y) = 0 := by
      have h1 : w ^ 2 = (x * y) ^ 2 := by
        rw [hw, mul_pow, hx, hy, psqrt_sq, psqrt_sq]
      linear_combination h1
    rcases mul_eq_zero.mp e with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have : w = -(x * y) := eq_neg_of_add_eq_zero_left h
      rw [this, Complex.neg_re] at hw0
      linarith
  · apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im]
    nlinarith

lemma ratio_le (x y : ℂ) (h : ‖x - y‖ ≤ ‖x + y‖) :
    ‖x - y‖ * ‖x ^ 2 + y ^ 2‖ ≤ ‖x ^ 2 - y ^ 2‖ * ‖x + y‖ := by
  have e1 : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
  have e2 : x ^ 2 + y ^ 2 = ((x + y) ^ 2 + (x - y) ^ 2) / 2 := by ring
  have h2 : ‖x ^ 2 + y ^ 2‖ ≤ ‖x + y‖ ^ 2 := by
    rw [e2, norm_div, Complex.norm_two]
    have := norm_add_le ((x + y) ^ 2) ((x - y) ^ 2)
    rw [norm_pow, norm_pow] at this
    have : ‖x - y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith
  rw [e1, norm_mul]
  have := norm_nonneg (x - y)
  calc ‖x - y‖ * ‖x ^ 2 + y ^ 2‖ ≤ ‖x - y‖ * ‖x + y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h2 this
    _ = ‖x - y‖ * ‖x + y‖ * ‖x + y‖ := by ring

def Good (p : ℂ × ℂ) : Prop := 0 < p.1.re ∧ 0 < p.2.re

lemma step_good {p : ℂ × ℂ} (hp : Good p) : Good (agpStep p) ∧ agoStep p = agpStep p := by
  obtain ⟨h1, h2, h3, -, -⟩ := key hp.1 hp.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show 0 < ((p.1 + p.2) / 2).re
    have := hp.1; have := hp.2
    simp [Complex.div_re]
    linarith
  · show 0 < (principalSqrt (p.1 * p.2)).re
    rw [h1]; exact h2
  · have hR : IsRightChoice ((p.1 + p.2) / 2) (principalSqrt (p.1 * p.2)) := by
      left
      rw [h1]
      set x := principalSqrt p.1 with hx
      set y := principalSqrt p.2 with hy
      have ex : p.1 = x ^ 2 := by rw [hx, psqrt_sq]
      have ey : p.2 = y ^ 2 := by rw [hy, psqrt_sq]
      rw [ex, ey]
      have e1 : (x ^ 2 + y ^ 2) / 2 - x * y = (x - y) ^ 2 / 2 := by ring
      have e2 : (x ^ 2 + y ^ 2) / 2 + x * y = (x + y) ^ 2 / 2 := by ring
      rw [e1, e2, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_two]
      have := pow_lt_pow_left₀ h3 (norm_nonneg _) (two_ne_zero)
      linarith
    simp only [agoStep, agpStep, optimalSqrt]
    rw [if_pos hR]

lemma converge (P : ℕ → ℂ × ℂ) (hP : ∀ n, Good (P n))
    (hs : ∀ n, P (n+1) = agpStep (P n)) : ∃ L : ℂ, L ≠ 0 ∧ HasAGM P L := by
  set A : ℕ → ℂ := fun n => (P n).1 with hA
  set B : ℕ → ℂ := fun n => (P n).2 with hB
  set X : ℕ → ℂ := fun n => principalSqrt (A n) with hX
  set Y : ℕ → ℂ := fun n => principalSqrt (B n) with hY
  have hA1 : ∀ n, A (n+1) = (A n + B n) / 2 := fun n => by
    show (P (n+1)).1 = ((P n).1 + (P n).2) / 2
    rw [hs]; rfl
  have hB1 : ∀ n, B (n+1) = X n * Y n := fun n => by
    show (P (n+1)).2 = principalSqrt (P n).1 * principalSqrt (P n).2
    rw [hs]; exact (key (hP n).1 (hP n).2).1
  have hXs : ∀ n, X n ^ 2 = A n := fun n => psqrt_sq _
  have hYs : ∀ n, Y n ^ 2 = B n := fun n => psqrt_sq _
  have hlt : ∀ n, ‖X n - Y n‖ < ‖X n + Y n‖ := fun n => (key (hP n).1 (hP n).2).2.2.1
  have htpos : ∀ n, 0 < ‖X n + Y n‖ := fun n => lt_of_le_of_lt (norm_nonneg _) (hlt n)
  set r : ℕ → ℝ := fun n => ‖X n - Y n‖ / ‖X n + Y n‖ with hr
  have hr0 : ∀ n, 0 ≤ r n := fun n => div_nonneg (norm_nonneg _) (htpos n).le
  have hr1 : ∀ n, r n < 1 := fun n => (div_lt_one (htpos n)).mpr (hlt n)
  have hD1 : ∀ n, A (n+1) - B (n+1) = (X n - Y n) ^ 2 / 2 := fun n => by
    rw [hA1, hB1, ← hXs, ← hYs]; ring
  have hS1 : ∀ n, A (n+1) + B (n+1) = (X n + Y n) ^ 2 / 2 := fun n => by
    rw [hA1, hB1, ← hXs, ← hYs]; ring
  have nD1 : ∀ n, ‖A (n+1) - B (n+1)‖ = ‖X n - Y n‖ ^ 2 / 2 := fun n => by
    rw [hD1, norm_div, norm_pow, Complex.norm_two]
  have nS1 : ∀ n, ‖A (n+1) + B (n+1)‖ = ‖X n + Y n‖ ^ 2 / 2 := fun n => by
    rw [hS1, norm_div, norm_pow, Complex.norm_two]
  have hrr : ∀ n, r (n+1) ≤ r n ^ 2 := by
    intro n
    have h := ratio_le (X (n+1)) (Y (n+1)) (hlt (n+1)).le
    rw [hXs, hYs, nD1, nS1] at h
    have t := htpos n
    have t' := htpos (n+1)
    simp only [hr]
    rw [div_pow, div_le_div_iff₀ t' (by positivity)]
    nlinarith
  have hrpow : ∀ n, r n ≤ r 0 ^ (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc r (n+1) ≤ r n ^ 2 := hrr n
        _ ≤ (r 0 ^ (n+1)) ^ 2 := pow_le_pow_left₀ (hr0 n) ih 2
        _ = r 0 ^ (2*n+2) := by ring
        _ ≤ r 0 ^ (n+1+1) := pow_le_pow_of_le_one (hr0 0) (hr1 0).le (by omega)
  set M : ℝ := max ‖A 0‖ ‖B 0‖ with hMdef
  have hM : ∀ n, ‖A n‖ ≤ M ∧ ‖B n‖ ≤ M := by
    intro n
    induction n with
    | zero => exact ⟨le_max_left _ _, le_max_right _ _⟩
    | succ n ih =>
      constructor
      · rw [hA1, norm_div, Complex.norm_two]
        have := norm_add_le (A n) (B n)
        linarith [ih.1, ih.2]
      · rw [hB1, norm_mul]
        have e1 : ‖X n‖ ^ 2 = ‖A n‖ := by rw [← norm_pow, hXs]
        have e2 : ‖Y n‖ ^ 2 = ‖B n‖ := by rw [← norm_pow, hYs]
        have hM0 : 0 ≤ M := le_trans (norm_nonneg _) ih.1
        have hp : 0 ≤ ‖X n‖ * ‖Y n‖ := by positivity
        have hsq : (‖X n‖ * ‖Y n‖) ^ 2 ≤ M ^ 2 := by
          rw [mul_pow, e1, e2, sq]
          exact mul_le_mul ih.1 ih.2 (norm_nonneg _) hM0
        nlinarith
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0).1
  have hDb : ∀ n, ‖A n - B n‖ ≤ 2 * M * r 0 ^ n := by
    intro n
    cases n with
    | zero =>
      have := norm_sub_le (A 0) (B 0)
      simp only [pow_zero, mul_one]
      linarith [(hM 0).1, (hM 0).2]
    | succ n =>
      have e : ‖A (n+1) - B (n+1)‖ = r n ^ 2 * ‖A (n+1) + B (n+1)‖ := by
        rw [nD1, nS1]
        simp only [hr]
        have := (htpos n).ne'
        field_simp
      have hS : ‖A (n+1) + B (n+1)‖ ≤ 2 * M := by
        have := norm_add_le (A (n+1)) (B (n+1))
        linarith [(hM (n+1)).1, (hM (n+1)).2]
      have hr2 : r n ^ 2 ≤ r 0 ^ (n+1) := by
        have : r n ^ 2 ≤ r n := by
          rw [sq]; exact mul_le_of_le_one_left (hr0 n) (hr1 n).le
        linarith [hrpow n]
      rw [e]
      calc r n ^ 2 * ‖A (n+1) + B (n+1)‖ ≤ r 0 ^ (n+1) * (2 * M) :=
            mul_le_mul hr2 hS (norm_nonneg _) (pow_nonneg (hr0 0) _)
        _ = 2 * M * r 0 ^ (n+1) := by ring
  have hdist : ∀ n, dist (A n) (A (n+1)) ≤ M * r 0 ^ n := by
    intro n
    have e : A n - A (n+1) = (A n - B n) / 2 := by rw [hA1]; ring
    rw [dist_eq_norm, e, norm_div, Complex.norm_two]
    linarith [hDb n]
  have hcs : CauchySeq A := cauchySeq_of_le_geometric (r 0) M (hr1 0) hdist
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  have hD0 : Filter.Tendsto (fun n => A n - B n) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm hDb
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hr0 0) (hr1 0)).const_mul (2 * M)
  have hBL : Filter.Tendsto B Filter.atTop (nhds L) := by
    have := hL.sub hD0
    rw [sub_zero] at this
    refine this.congr ?_
    intro n; simp
  -- lower bound
  have hstep : ∀ n, ‖A (n+1)‖ ≤ ‖A (n+2)‖ * Real.exp (r 0 ^ (n+1)) := by
    intro n
    have e1 : A (n+1) = A (n+2) + (A (n+1) - B (n+1)) / 2 := by
      rw [hA1 (n+1)]; ring
    have e2 : ‖A (n+1) - B (n+1)‖ = r n ^ 2 * (2 * ‖A (n+2)‖) := by
      rw [nD1, hA1 (n+1), norm_div, Complex.norm_two, nS1]
      simp only [hr]
      have := (htpos n).ne'
      field_simp
    have h1 : ‖A (n+1)‖ ≤ ‖A (n+2)‖ + ‖A (n+1) - B (n+1)‖ / 2 := by
      conv_lhs => rw [e1]
      calc ‖A (n+2) + (A (n+1) - B (n+1)) / 2‖ ≤ ‖A (n+2)‖ + ‖(A (n+1) - B (n+1)) / 2‖ :=
            norm_add_le _ _
        _ = ‖A (n+2)‖ + ‖A (n+1) - B (n+1)‖ / 2 := by
            rw [norm_div, Complex.norm_two]
    have hr2 : r n ^ 2 ≤ r 0 ^ (n+1) := by
      have : r n ^ 2 ≤ r n := by
        rw [sq]; exact mul_le_of_le_one_left (hr0 n) (hr1 n).le
      linarith [hrpow n]
    have hexp := Real.add_one_le_exp (r 0 ^ (n+1))
    have hn := norm_nonneg (A (n+2))
    rw [e2] at h1
    calc ‖A (n+1)‖ ≤ ‖A (n+2)‖ * (1 + r n ^ 2) := by linarith
      _ ≤ ‖A (n+2)‖ * Real.exp (r 0 ^ (n+1)) := by
        apply mul_le_mul_of_nonneg_left _ hn; linarith
  have hρ1 : 0 < 1 - r 0 := by linarith [hr1 0]
  set E : ℕ → ℝ := fun n => r 0 * (1 - r 0 ^ n) / (1 - r 0) with hE
  have hEs : ∀ n, E (n+1) = E n + r 0 ^ (n+1) := by
    intro n
    simp only [hE]
    field_simp
    ring
  have hlow : ∀ n, ‖A 1‖ * Real.exp (-E n) ≤ ‖A (n+1)‖ := by
    intro n
    induction n with
    | zero => simp [hE]
    | succ n ih =>
      have h := hstep n
      calc ‖A 1‖ * Real.exp (-E (n+1))
          = ‖A 1‖ * Real.exp (-E n) * Real.exp (-(r 0 ^ (n+1))) := by
            rw [hEs, neg_add, Real.exp_add]; ring
        _ ≤ ‖A (n+1)‖ * Real.exp (-(r 0 ^ (n+1))) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ ≤ ‖A (n+2)‖ * Real.exp (r 0 ^ (n+1)) * Real.exp (-(r 0 ^ (n+1))) :=
            mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
        _ = ‖A (n+1+1)‖ := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  set m : ℝ := ‖A 1‖ * Real.exp (-(r 0 / (1 - r 0))) with hm
  have hA1pos : 0 < ‖A 1‖ := by
    apply norm_pos_iff.mpr
    intro h0
    have := (hP 1).1
    have h' : (P 1).1 = 0 := h0
    rw [h'] at this
    simp at this
  have hmpos : 0 < m := mul_pos hA1pos (Real.exp_pos _)
  have hml : ∀ n, m ≤ ‖A (n+1)‖ := by
    intro n
    refine le_trans ?_ (hlow n)
    apply mul_le_mul_of_nonneg_left _ hA1pos.le
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    simp only [hE]
    apply div_le_div_of_nonneg_right _ hρ1.le
    apply mul_le_of_le_one_right (hr0 0)
    have := pow_nonneg (hr0 0) n
    linarith
  have hLm : m ≤ ‖L‖ := by
    have ht : Filter.Tendsto (fun n => ‖A (n+1)‖) Filter.atTop (nhds ‖L‖) :=
      (hL.comp (Filter.tendsto_add_atTop_nat 1)).norm
    exact ge_of_tendsto' ht hml
  refine ⟨L, ?_, hL, hBL⟩
  intro h0
  rw [h0, norm_zero] at hLm
  linarith

end OMA.P_mo_386363_R1_H1

open OMA.S_mo_386363 OMA.P_mo_386363_R1_H1 in
theorem OMA.solution : OMA.R_mo_386363_R1.H1 := by
  intro a b ha hb hab hab' hra hrb
  have hsucc : ∀ n, agpSeq a b (n+1) = agpStep (agpSeq a b n) := fun n => by
    simp only [agpSeq]; exact Function.iterate_succ_apply' _ _ _
  have hgood : ∀ n, Good (agpSeq a b n) ∧ agoSeq a b n = agpSeq a b n := by
    intro n
    induction n with
    | zero => exact ⟨⟨hra, hrb⟩, rfl⟩
    | succ n ih =>
      have hs := step_good ih.1
      refine ⟨by rw [hsucc]; exact hs.1, ?_⟩
      have : agoSeq a b (n+1) = agoStep (agoSeq a b n) := by
        simp only [agoSeq]; exact Function.iterate_succ_apply' _ _ _
      rw [this, ih.2, hs.2, hsucc]
  have hseq : agoSeq a b = agpSeq a b := funext fun n => (hgood n).2
  obtain ⟨L, hL0, hconv⟩ := converge (agpSeq a b) (fun n => (hgood n).1) hsucc
  refine ⟨L, L, hL0, hL0, hconv, by rw [hseq]; exact hconv, ?_, ?_⟩
  · simp only [true_iff]
    rw [hseq]
    exact ⟨Or.inl (hgood 1).1.2, Or.inl (hgood _).1.2⟩
  · simp only [true_iff]
    rw [hseq]
    intro n _
    exact Or.inl (hgood n).1.2
