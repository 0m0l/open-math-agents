import OMAReductions.R_mo_386363_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Cauchy

-- Credit: @GusEllerm

namespace OMA.P_mo_386363_R1_H3

open OMA.S_mo_386363

private def IsQ1Closed (z : ℂ) : Prop :=
  0 ≤ z.re ∧ 0 ≤ z.im ∧ z ≠ 0

private def IsQ1 (z : ℂ) : Prop :=
  0 < z.re ∧ 0 < z.im

private def cross (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

private def dot (a b : ℂ) : ℝ :=
  a.re * b.re + a.im * b.im

private lemma isQ1Closed_of_isQ1 {z : ℂ} (hz : IsQ1 z) : IsQ1Closed z :=
  ⟨hz.1.le, hz.2.le, fun h => by rw [h] at hz; exact lt_irrefl 0 hz.1⟩

private lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma principalSqrt_sq {z : ℂ} (hz : z ≠ 0) : principalSqrt z ^ 2 = z := by
  unfold principalSqrt
  rw [sq, ← Complex.cpow_add _ _ hz]
  norm_num

private lemma norm_principalSqrt_sq {z : ℂ} (hz : z ≠ 0) : ‖principalSqrt z‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, principalSqrt_sq hz]

private lemma principalSqrt_isQ1 {z : ℂ} (hz : 0 < z.im) : IsQ1 (principalSqrt z) := by
  have hz_ne : z ≠ 0 := fun h => by simp [h] at hz
  have hsin_pos : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos hz (norm_pos_iff.mpr hz_ne)
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have harg_le : z.arg ≤ Real.pi := Complex.arg_le_pi z
  have harg_pos : 0 < z.arg := by
    by_contra hle
    have hsin_le : Real.sin z.arg ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) harg_gt.le
    linarith
  have harg_ne_pi : z.arg ≠ Real.pi := by
    intro hpi
    rw [hpi, Real.sin_pi] at hsin_pos
    exact lt_irrefl 0 hsin_pos
  have harg_lt : z.arg < Real.pi := lt_of_le_of_ne harg_le harg_ne_pi
  unfold principalSqrt
  rw [Complex.cpow_def_of_ne_zero hz_ne]
  have him : (Complex.log z * ((1 : ℂ) / 2)).im = z.arg / 2 := by
    simp [div_eq_mul_inv, Complex.log_im]
  constructor
  · rw [Complex.exp_re, him]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [Complex.exp_im, him]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

private lemma isRightChoice_of_dot_pos {a b : ℂ} (h : 0 < dot a b) : IsRightChoice a b := by
  left
  have hsq : ‖a - b‖ ^ 2 < ‖a + b‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    unfold dot at h
    nlinarith
  nlinarith [norm_nonneg (a - b), norm_nonneg (a + b)]

private lemma isRightChoice_mul_left {c : ℂ} (hc : c ≠ 0) (a b : ℂ) :
    IsRightChoice (c * a) (c * b) ↔ IsRightChoice a b := by
  unfold IsRightChoice
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1 : ‖c * a - c * b‖ = ‖c‖ * ‖a - b‖ := by rw [← mul_sub, norm_mul]
  have h2 : ‖c * a + c * b‖ = ‖c‖ * ‖a + b‖ := by rw [← mul_add, norm_mul]
  have h3 : (c * b) / (c * a) = b / a := mul_div_mul_left b a hc
  rw [h1, h2, h3]
  constructor
  · rintro (hlt | ⟨heq, him⟩)
    · exact Or.inl (lt_of_mul_lt_mul_left hlt hcpos.le)
    · exact Or.inr ⟨mul_left_cancel₀ hcpos.ne' heq, him⟩
  · rintro (hlt | ⟨heq, him⟩)
    · exact Or.inl (mul_lt_mul_of_pos_left hlt hcpos)
    · exact Or.inr ⟨by rw [heq], him⟩

private lemma not_isRightChoice_neg {a w : ℂ}
    (h : IsRightChoice a w) : ¬ IsRightChoice a (-w) := by
  unfold IsRightChoice at h ⊢
  have hsub : ‖a - -w‖ = ‖a + w‖ := by ring_nf
  have hadd : ‖a + -w‖ = ‖a - w‖ := by ring_nf
  have hdiv : (-w / a).im = -(w / a).im := by rw [neg_div, Complex.neg_im]
  rw [hsub, hadd, hdiv]
  rcases h with hlt | ⟨heq, him⟩
  · rintro (h1 | ⟨h2, _⟩) <;> linarith
  · rintro (h1 | ⟨_, h2⟩) <;> linarith

private lemma isRightChoice_or_neg {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) :
    IsRightChoice a w ∨ IsRightChoice a (-w) := by
  rcases lt_trichotomy ‖a - w‖ ‖a + w‖ with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have hdot : dot a w = 0 := by
      have hsq : ‖a - w‖ ^ 2 = ‖a + w‖ ^ 2 := by rw [heq]
      rw [norm_sq_eq, norm_sq_eq] at hsq
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at hsq
      unfold dot; linarith
    have hre0 : (w / a).re = 0 := by
      rw [Complex.div_re, ← add_div]
      have : w.re * a.re + w.im * a.im = dot a w := by unfold dot; ring
      rw [this, hdot, zero_div]
    have hdiv_ne : w / a ≠ 0 := div_ne_zero hw ha
    have him_ne : (w / a).im ≠ 0 := by
      intro him0
      apply hdiv_ne
      exact Complex.ext hre0 him0
    rcases lt_or_gt_of_ne him_ne with hneg | hpos
    · right
      right
      refine ⟨by ring_nf; exact heq.symm, ?_⟩
      rw [neg_div, Complex.neg_im]
      linarith
    · exact Or.inl (Or.inr ⟨heq, hpos⟩)
  · right
    left
    have hsub : ‖a - -w‖ = ‖a + w‖ := by ring_nf
    have hadd : ‖a + -w‖ = ‖a - w‖ := by ring_nf
    rw [hsub, hadd]
    exact hgt

private lemma optimalSqrt_eq_of_sq {a prod v : ℂ} (hp : prod ≠ 0)
    (hvsq : v ^ 2 = prod) (hrc : IsRightChoice a v) : optimalSqrt a prod = v := by
  unfold optimalSqrt
  dsimp only
  set w := principalSqrt prod
  have hwsq : w ^ 2 = prod := principalSqrt_sq hp
  have hcases : w = v ∨ w = -v := sq_eq_sq_iff_eq_or_eq_neg.mp (hwsq.trans hvsq.symm)
  rcases hcases with rfl | hneg
  · rw [if_pos hrc]
  · have hnot : ¬ IsRightChoice a w := by
      rw [hneg]
      exact not_isRightChoice_neg hrc
    rw [if_neg hnot, hneg, neg_neg]

private lemma optimalSqrt_mul {c a prod : ℂ} (hc : c ≠ 0) (ha : a ≠ 0) (hp : prod ≠ 0) :
    optimalSqrt (c * a) (c ^ 2 * prod) = c * optimalSqrt a prod := by
  set v := optimalSqrt a prod
  have hvsq : v ^ 2 = prod := by
    unfold v optimalSqrt
    dsimp only
    split_ifs <;> simp [principalSqrt_sq hp]
  have hvrc : IsRightChoice a v := by
    unfold v optimalSqrt
    dsimp only
    have hw_ne : principalSqrt prod ≠ 0 := fun h => hp (by
      have := principalSqrt_sq hp; rw [h] at this; simpa using this.symm)
    split_ifs with h
    · exact h
    · exact (isRightChoice_or_neg ha hw_ne).resolve_left h
  apply optimalSqrt_eq_of_sq (mul_ne_zero (pow_ne_zero 2 hc) hp)
  · rw [mul_pow, hvsq]
  · exact (isRightChoice_mul_left hc a v).mpr hvrc

private lemma agoSeq_mul {c a b : ℂ} (hc : c ≠ 0)
    (hne : ∀ n : ℕ, (agoSeq a b n).1 ≠ 0 ∧ (agoSeq a b n).2 ≠ 0 ∧
      (agoSeq a b n).1 + (agoSeq a b n).2 ≠ 0) :
    ∀ n : ℕ, agoSeq (c * a) (c * b) n = (c * (agoSeq a b n).1, c * (agoSeq a b n).2)
  | 0 => rfl
  | n + 1 => by
    have ih := agoSeq_mul hc hne n
    have hsucc1 : agoSeq (c * a) (c * b) (n + 1) = agoStep (agoSeq (c * a) (c * b) n) :=
      Function.iterate_succ_apply' agoStep n (c * a, c * b)
    have hsucc2 : agoSeq a b (n + 1) = agoStep (agoSeq a b n) :=
      Function.iterate_succ_apply' agoStep n (a, b)
    rw [hsucc1, hsucc2, ih]
    obtain ⟨ha, hb, hab⟩ := hne n
    unfold agoStep
    dsimp only
    have hmean : (c * (agoSeq a b n).1 + c * (agoSeq a b n).2) / 2 =
        c * (((agoSeq a b n).1 + (agoSeq a b n).2) / 2) := by ring
    have hprod : (c * (agoSeq a b n).1) * (c * (agoSeq a b n).2) =
        c ^ 2 * ((agoSeq a b n).1 * (agoSeq a b n).2) := by ring
    rw [hmean, hprod]
    congr 1
    exact optimalSqrt_mul hc (div_ne_zero hab two_ne_zero) (mul_ne_zero ha hb)

private lemma mul_im_pos_of_q1Closed {a b : ℂ} (ha : IsQ1Closed a) (hb : IsQ1Closed b)
    (h : (0 < a.re ∧ 0 < b.im) ∨ (0 < a.im ∧ 0 < b.re)) : 0 < (a * b).im := by
  rw [Complex.mul_im]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [ha.2.1, hb.1]
  · nlinarith [ha.1, hb.2.1]

private lemma agoStep_eq_agpStep_of_q1 {a b : ℂ}
    (him : 0 < (a * b).im)
    (hre : 0 < a.re + b.re) (him2 : 0 < a.im + b.im) :
    agoStep (a, b) = ((a + b) / 2, principalSqrt (a * b)) ∧
    IsQ1 ((a + b) / 2) ∧ IsQ1 (principalSqrt (a * b)) := by
  have ha' : IsQ1 ((a + b) / 2) := by
    constructor <;> simp <;> linarith
  have hw : IsQ1 (principalSqrt (a * b)) := principalSqrt_isQ1 him
  have hrc : IsRightChoice ((a + b) / 2) (principalSqrt (a * b)) :=
    isRightChoice_of_dot_pos (by unfold dot; nlinarith [ha'.1, ha'.2, hw.1, hw.2])
  refine ⟨?_, ha', hw⟩
  unfold agoStep optimalSqrt
  simp [hrc]

private lemma agoSeq_one_mul_I_isQ1 {r : ℝ} (hr : 0 < r) :
    ∀ n : ℕ, (n = 0 → agoSeq 1 (r * Complex.I) 0 = (1, r * Complex.I)) ∧
      (0 < n → IsQ1 (agoSeq 1 (r * Complex.I) n).1 ∧ IsQ1 (agoSeq 1 (r * Complex.I) n).2) ∧
      agoSeq 1 (r * Complex.I) (n + 1) =
        (((agoSeq 1 (r * Complex.I) n).1 + (agoSeq 1 (r * Complex.I) n).2) / 2,
          principalSqrt ((agoSeq 1 (r * Complex.I) n).1 * (agoSeq 1 (r * Complex.I) n).2))
  | 0 => by
    have him : 0 < ((1 : ℂ) * (r * Complex.I)).im := by simp [hr]
    have hstep := agoStep_eq_agpStep_of_q1 him (by simp) (by simp [hr])
    refine ⟨fun _ => rfl, fun h => (Nat.not_lt_zero 0 h).elim, ?_⟩
    simpa [agoSeq] using hstep.1
  | n + 1 => by
    have ih := agoSeq_one_mul_I_isQ1 hr n
    have hq : IsQ1 (agoSeq 1 (r * Complex.I) (n + 1)).1 ∧
        IsQ1 (agoSeq 1 (r * Complex.I) (n + 1)).2 := by
      cases n with
      | zero =>
        have hstep := agoStep_eq_agpStep_of_q1 (a := (1 : ℂ)) (b := r * Complex.I)
          (by simp [hr]) (by simp) (by simp [hr])
        rw [ih.2.2]
        exact ⟨hstep.2.1, hstep.2.2⟩
      | succ m =>
        obtain ⟨ha1, hb1⟩ := ih.2.1 (Nat.succ_pos m)
        have hstep := agoStep_eq_agpStep_of_q1
          (mul_im_pos_of_q1Closed (isQ1Closed_of_isQ1 ha1) (isQ1Closed_of_isQ1 hb1)
            (Or.inl ⟨ha1.1, hb1.2⟩))
          (by linarith [ha1.1, hb1.1]) (by linarith [ha1.2, hb1.2])
        rw [ih.2.2]
        exact ⟨hstep.2.1, hstep.2.2⟩
    have hnext := agoStep_eq_agpStep_of_q1
      (mul_im_pos_of_q1Closed (isQ1Closed_of_isQ1 hq.1) (isQ1Closed_of_isQ1 hq.2)
        (Or.inl ⟨hq.1.1, hq.2.2⟩))
      (by linarith [hq.1.1, hq.2.1]) (by linarith [hq.1.2, hq.2.2])
    refine ⟨fun h => absurd h (Nat.succ_ne_zero n), fun _ => hq, ?_⟩
    simpa [agoSeq, Function.iterate_succ_apply'] using hnext.1

private lemma agoSeq_one_mul_I_q1Closed {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IsQ1Closed (agoSeq 1 (r * Complex.I) n).1 ∧ IsQ1Closed (agoSeq 1 (r * Complex.I) n).2 := by
  cases n with
  | zero =>
    simp only [agoSeq, Function.iterate_zero, id_eq]
    exact ⟨⟨by norm_num, by norm_num, one_ne_zero⟩,
      ⟨by simp, by simp [hr.le],
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero⟩⟩
  | succ m =>
    have h := (agoSeq_one_mul_I_isQ1 hr (m + 1)).2.1 (Nat.succ_pos m)
    exact ⟨isQ1Closed_of_isQ1 h.1, isQ1Closed_of_isQ1 h.2⟩

private lemma agoSeq_one_mul_I_continuousOn (n : ℕ) :
    ContinuousOn (fun r : ℝ => agoSeq 1 (r * Complex.I) n) (Set.Ioi 0) := by
  induction n with
  | zero =>
    have hc : Continuous (fun r : ℝ => ((1 : ℂ), (r : ℂ) * Complex.I)) :=
      continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)
    exact hc.continuousOn
  | succ n ih =>
    intro r hr
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds r := isOpen_Ioi.mem_nhds hr
    have heq : (fun t : ℝ => agoSeq 1 (t * Complex.I) (n + 1)) =ᶠ[nhds r]
        (fun t : ℝ =>
          (((agoSeq 1 (t * Complex.I) n).1 + (agoSeq 1 (t * Complex.I) n).2) / 2,
            principalSqrt ((agoSeq 1 (t * Complex.I) n).1 * (agoSeq 1 (t * Complex.I) n).2))) := by
      filter_upwards [hmem] with t ht
      exact (agoSeq_one_mul_I_isQ1 ht n).2.2
    refine (ContinuousAt.congr ?_ heq.symm).continuousWithinAt
    have hih : ContinuousAt (fun t : ℝ => agoSeq 1 (t * Complex.I) n) r :=
      (ih r hr).continuousAt hmem
    have h1 : ContinuousAt (fun t : ℝ => (agoSeq 1 (t * Complex.I) n).1) r :=
      continuous_fst.continuousAt.comp hih
    have h2 : ContinuousAt (fun t : ℝ => (agoSeq 1 (t * Complex.I) n).2) r :=
      continuous_snd.continuousAt.comp hih
    have hmean : ContinuousAt
        (fun t : ℝ => ((agoSeq 1 (t * Complex.I) n).1 + (agoSeq 1 (t * Complex.I) n).2) / 2) r :=
      (h1.add h2).div_const 2
    have hprod : ContinuousAt
        (fun t : ℝ => (agoSeq 1 (t * Complex.I) n).1 * (agoSeq 1 (t * Complex.I) n).2) r :=
      h1.mul h2
    have hsqrt : ContinuousAt
        (fun t : ℝ => principalSqrt ((agoSeq 1 (t * Complex.I) n).1 * (agoSeq 1 (t * Complex.I) n).2)) r := by
      let p : ℝ → ℂ := fun t => (agoSeq 1 (t * Complex.I) n).1 * (agoSeq 1 (t * Complex.I) n).2
      have heq_sqrt : (fun t : ℝ => principalSqrt (p t)) =ᶠ[nhds r]
          (fun t : ℝ => (Real.sqrt ((‖p t‖ + (p t).re) / 2) : ℂ) +
            (Real.sqrt ((‖p t‖ - (p t).re) / 2) : ℂ) * Complex.I) := by
        filter_upwards [hmem] with t ht
        have him_t : 0 < (p t).im := by
          cases n with
          | zero => simpa [p, agoSeq] using ht
          | succ m =>
            have hq := (agoSeq_one_mul_I_isQ1 ht (m + 1)).2.1 (Nat.succ_pos m)
            exact mul_im_pos_of_q1Closed (isQ1Closed_of_isQ1 hq.1) (isQ1Closed_of_isQ1 hq.2)
              (Or.inl ⟨hq.1.1, hq.2.2⟩)
        have hw : IsQ1 (principalSqrt (p t)) := principalSqrt_isQ1 him_t
        have hp_ne : p t ≠ 0 := fun h => by simp [h] at him_t
        have hwsq : principalSqrt (p t) ^ 2 = p t := principalSqrt_sq hp_ne
        have hre_sq : (principalSqrt (p t)).re ^ 2 - (principalSqrt (p t)).im ^ 2 = (p t).re := by
          have := congrArg Complex.re hwsq
          simpa [sq, Complex.mul_re] using this
        have hnorm_sq : (principalSqrt (p t)).re ^ 2 + (principalSqrt (p t)).im ^ 2 = ‖p t‖ := by
          rw [← norm_sq_eq, norm_principalSqrt_sq hp_ne]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          have h1 : (‖p t‖ + (p t).re) / 2 = (principalSqrt (p t)).re ^ 2 := by linarith
          rw [h1, Real.sqrt_sq hw.1.le]
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
            Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
          have h2 : (‖p t‖ - (p t).re) / 2 = (principalSqrt (p t)).im ^ 2 := by linarith
          rw [h2, Real.sqrt_sq hw.2.le]
      refine ContinuousAt.congr ?_ heq_sqrt.symm
      have hre_c : ContinuousAt (fun t : ℝ => (p t).re) r :=
        Complex.continuous_re.continuousAt.comp hprod
      have hnorm_c : ContinuousAt (fun t : ℝ => ‖p t‖) r :=
        continuous_norm.continuousAt.comp hprod
      have hc1 : ContinuousAt (fun t : ℝ => (Real.sqrt ((‖p t‖ + (p t).re) / 2) : ℂ)) r :=
        Complex.continuous_ofReal.continuousAt.comp
          (Real.continuous_sqrt.continuousAt.comp ((hnorm_c.add hre_c).div_const 2))
      have hc2 : ContinuousAt (fun t : ℝ => (Real.sqrt ((‖p t‖ - (p t).re) / 2) : ℂ)) r :=
        Complex.continuous_ofReal.continuousAt.comp
          (Real.continuous_sqrt.continuousAt.comp ((hnorm_c.sub hre_c).div_const 2))
      exact hc1.add (hc2.mul continuousAt_const)
    exact hmean.prodMk hsqrt

private lemma step_cross_identities {a b : ℂ} (ha : IsQ1Closed a) (hb : IsQ1Closed b)
    (him : 0 < (a * b).im) :
    let w := principalSqrt (a * b)
    0 < dot a w ∧ 0 < dot b w ∧
    2 * cross a w * dot a w = ‖a‖ ^ 2 * cross a b ∧
    2 * cross w b * dot b w = ‖b‖ ^ 2 * cross a b ∧
    dot a w * ‖b‖ = dot b w * ‖a‖ := by
  intro w
  have hw : IsQ1 w := principalSqrt_isQ1 him
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha.2.2 hb.2.2
  have hwsq : w ^ 2 = a * b := principalSqrt_sq hab_ne
  have hre_sq : w.re ^ 2 - w.im ^ 2 = a.re * b.re - a.im * b.im := by
    have := congrArg Complex.re hwsq
    simpa [sq, Complex.mul_re] using this
  have him_sq : 2 * w.re * w.im = a.re * b.im + a.im * b.re := by
    have := congrArg Complex.im hwsq
    have h1 : (w ^ 2).im = 2 * w.re * w.im := by rw [sq, Complex.mul_im]; ring
    rw [h1, Complex.mul_im] at this
    exact this
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha.2.2
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb.2.2
  have ha_or : 0 < a.re ∨ 0 < a.im := by
    by_contra h
    push Not at h
    exact ha.2.2 (Complex.ext (le_antisymm h.1 ha.1) (le_antisymm h.2 ha.2.1))
  have hb_or : 0 < b.re ∨ 0 < b.im := by
    by_contra h
    push Not at h
    exact hb.2.2 (Complex.ext (le_antisymm h.1 hb.1) (le_antisymm h.2 hb.2.1))
  have hdaw : 0 < dot a w := by
    unfold dot
    rcases ha_or with h1 | h2 <;> nlinarith [ha.1, ha.2.1, hw.1, hw.2]
  have hdbw : 0 < dot b w := by
    unfold dot
    rcases hb_or with h1 | h2 <;> nlinarith [hb.1, hb.2.1, hw.1, hw.2]
  have hca : 2 * cross a w * dot a w = ‖a‖ ^ 2 * cross a b := by
    rw [norm_sq_eq]
    unfold cross dot
    linear_combination (a.re ^ 2 - a.im ^ 2) * him_sq - 2 * a.re * a.im * hre_sq
  have hcb : 2 * cross w b * dot b w = ‖b‖ ^ 2 * cross a b := by
    rw [norm_sq_eq]
    unfold cross dot
    linear_combination (b.im ^ 2 - b.re ^ 2) * him_sq + 2 * b.re * b.im * hre_sq
  have hnorm_w : w.re ^ 2 + w.im ^ 2 = ‖a‖ * ‖b‖ := by
    rw [← norm_sq_eq, norm_principalSqrt_sq hab_ne, norm_mul]
  have hsq_a : 2 * dot a w ^ 2 = ‖a‖ ^ 2 * (‖a‖ * ‖b‖ + dot a b) := by
    have hsum : dot a w ^ 2 + cross a w ^ 2 = ‖a‖ ^ 2 * (‖a‖ * ‖b‖) := by
      rw [norm_sq_eq, ← hnorm_w]; unfold dot cross; ring
    have hdiff : dot a w ^ 2 - cross a w ^ 2 = ‖a‖ ^ 2 * dot a b := by
      rw [norm_sq_eq]; unfold dot cross
      linear_combination (a.re ^ 2 - a.im ^ 2) * hre_sq + 2 * a.re * a.im * him_sq
    linarith
  have hsq_b : 2 * dot b w ^ 2 = ‖b‖ ^ 2 * (‖a‖ * ‖b‖ + dot a b) := by
    have hsum : dot b w ^ 2 + cross w b ^ 2 = ‖b‖ ^ 2 * (‖a‖ * ‖b‖) := by
      rw [norm_sq_eq, ← hnorm_w]; unfold dot cross; ring
    have hdiff : dot b w ^ 2 - cross w b ^ 2 = ‖b‖ ^ 2 * dot a b := by
      rw [norm_sq_eq]; unfold dot cross
      linear_combination (b.re ^ 2 - b.im ^ 2) * hre_sq + 2 * b.re * b.im * him_sq
    linarith
  have heq_sq : (dot a w * ‖b‖) ^ 2 = (dot b w * ‖a‖) ^ 2 := by
    nlinarith [hsq_a, hsq_b]
  have hratio : dot a w * ‖b‖ = dot b w * ‖a‖ := by
    nlinarith [heq_sq, mul_pos hdaw hb_pos, mul_pos hdbw ha_pos]
  exact ⟨hdaw, hdbw, hca, hcb, hratio⟩

private lemma cross_step_sign {a b : ℂ} (ha : IsQ1Closed a) (hb : IsQ1Closed b)
    (him : 0 < (a * b).im) :
    let w := principalSqrt (a * b)
    let a' := (a + b) / 2
    4 * dot a w * dot b w * cross a' w = (dot b w * ‖a‖) * (‖a‖ - ‖b‖) * cross a b := by
  intro w a'
  obtain ⟨_, _, hca, hcb, hratio⟩ := step_cross_identities ha hb him
  have hlin : 2 * cross a' w = cross a w - cross w b := by
    unfold a' cross
    simp
    ring
  calc 4 * dot a w * dot b w * cross a' w
      = dot b w * (2 * cross a w * dot a w) - dot a w * (2 * cross w b * dot b w) := by
        linear_combination 2 * dot a w * dot b w * hlin
    _ = dot b w * (‖a‖ ^ 2 * cross a b) - dot a w * (‖b‖ ^ 2 * cross a b) := by
        rw [hca, hcb]
    _ = (dot b w * ‖a‖) * (‖a‖ - ‖b‖) * cross a b := by
        linear_combination -‖b‖ * cross a b * hratio

private lemma norm_mean_lt_sqrt_of_eq_norm {a b : ℂ} (ha : IsQ1Closed a) (hb : IsQ1Closed b)
    (heq : ‖a‖ = ‖b‖) (hcross : 0 < cross a b) :
    ‖(a + b) / 2‖ < ‖principalSqrt (a * b)‖ := by
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha.2.2 hb.2.2
  have hcs : ‖a‖ ^ 2 * ‖b‖ ^ 2 - dot a b ^ 2 = cross a b ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    unfold dot cross
    ring
  have hdot_nonneg : 0 ≤ dot a b := by
    unfold dot
    nlinarith [ha.1, ha.2.1, hb.1, hb.2.1]
  have hdot_lt : dot a b < ‖a‖ ^ 2 := by
    have hsq_lt : dot a b ^ 2 < (‖a‖ ^ 2) ^ 2 := by
      rw [← heq] at hcs
      nlinarith [sq_pos_of_pos hcross]
    nlinarith [sq_nonneg ‖a‖]
  have hmean_sq : 4 * ‖(a + b) / 2‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * dot a b := by
    have hdiv : ‖(a + b) / 2‖ = ‖a + b‖ / 2 := by rw [norm_div]; norm_num
    rw [hdiv]
    have h1 : 4 * (‖a + b‖ / 2) ^ 2 = ‖a + b‖ ^ 2 := by ring
    rw [h1, norm_sq_eq]
    have ha2 := norm_sq_eq a
    have hb2 := norm_sq_eq b
    rw [← heq] at hb2
    simp only [Complex.add_re, Complex.add_im]
    unfold dot
    linear_combination -ha2 - hb2
  have hw_sq : 4 * ‖principalSqrt (a * b)‖ ^ 2 = 4 * ‖a‖ ^ 2 := by
    rw [norm_principalSqrt_sq hab_ne, norm_mul, ← heq]
    ring
  nlinarith [norm_nonneg ((a + b) / 2), norm_nonneg (principalSqrt (a * b))]

private lemma q1_small_r_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∀ j : ℕ, ‖(agoSeq 1 (r * Complex.I) j).1‖ ≤ 1 ∧
      ‖(agoSeq 1 (r * Complex.I) j).2‖ ≤ 1 ∧
      (1 / 2 : ℝ) ^ j ≤ (agoSeq 1 (r * Complex.I) j).1.re ∧
      ‖(agoSeq 1 (r * Complex.I) j).2‖ ^ (2 ^ j) ≤ r
  | 0 => by
    simp only [agoSeq, Function.iterate_zero, id_eq, norm_one, Complex.one_re, pow_zero, pow_one,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_I, mul_one]
    exact ⟨le_rfl, hr1, le_rfl, le_rfl⟩
  | j + 1 => by
    obtain ⟨ha1, hb1, hre, hbp⟩ := q1_small_r_bounds hr0 hr1 j
    have hstep := (agoSeq_one_mul_I_isQ1 hr0 j).2.2
    have hcl := agoSeq_one_mul_I_q1Closed hr0 j
    set a := (agoSeq 1 (r * Complex.I) j).1
    set b := (agoSeq 1 (r * Complex.I) j).2
    rw [hstep]
    have hab_ne : a * b ≠ 0 := mul_ne_zero hcl.1.2.2 hcl.2.2.2
    have ha'_le : ‖(a + b) / 2‖ ≤ 1 := by
      rw [norm_div]; norm_num
      have := norm_add_le a b
      linarith
    have hw_sq : ‖principalSqrt (a * b)‖ ^ 2 = ‖a‖ * ‖b‖ := by
      rw [norm_principalSqrt_sq hab_ne, norm_mul]
    have hw_le : ‖principalSqrt (a * b)‖ ≤ 1 := by
      have : ‖principalSqrt (a * b)‖ ^ 2 ≤ 1 := by
        rw [hw_sq]
        nlinarith [norm_nonneg a, norm_nonneg b]
      nlinarith [norm_nonneg (principalSqrt (a * b))]
    have hre' : (1 / 2 : ℝ) ^ (j + 1) ≤ ((a + b) / 2).re := by
      rw [pow_succ]
      simp only [Complex.div_ofNat_re, Complex.add_re]
      linarith [hcl.2.1]
    have hbp' : ‖principalSqrt (a * b)‖ ^ (2 ^ (j + 1)) ≤ r := by
      have hexp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      rw [hexp, pow_mul, hw_sq]
      calc (‖a‖ * ‖b‖) ^ (2 ^ j) ≤ (1 * ‖b‖) ^ (2 ^ j) := by
              gcongr
        _ = ‖b‖ ^ (2 ^ j) := by rw [one_mul]
        _ ≤ r := hbp
    exact ⟨ha'_le, hw_le, hre', hbp'⟩

private lemma cross_chain {r : ℝ} (hr : 0 < r) :
    ∀ m : ℕ, (∀ j < m, ‖(agoSeq 1 (r * Complex.I) j).2‖ < ‖(agoSeq 1 (r * Complex.I) j).1‖) →
      0 < cross (agoSeq 1 (r * Complex.I) m).1 (agoSeq 1 (r * Complex.I) m).2
  | 0, _ => by
    simp [agoSeq, cross, hr]
  | m + 1, hlt => by
    have hprev := cross_chain hr m (fun j hj => hlt j (Nat.lt_succ_of_lt hj))
    have hstep := (agoSeq_one_mul_I_isQ1 hr m).2.2
    have hcl := agoSeq_one_mul_I_q1Closed hr m
    set a := (agoSeq 1 (r * Complex.I) m).1
    set b := (agoSeq 1 (r * Complex.I) m).2
    have him : 0 < (a * b).im := by
      cases m with
      | zero => simp [a, b, agoSeq, hr]
      | succ k =>
        have hq := (agoSeq_one_mul_I_isQ1 hr (k + 1)).2.1 (Nat.succ_pos k)
        exact mul_im_pos_of_q1Closed hcl.1 hcl.2 (Or.inl ⟨hq.1.1, hq.2.2⟩)
    obtain ⟨hdaw, hdbw, _, _, _⟩ := step_cross_identities hcl.1 hcl.2 him
    have hcs := cross_step_sign hcl.1 hcl.2 him
    have hlt_m := hlt m (Nat.lt_succ_self m)
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr hcl.1.2.2
    rw [hstep]
    have hprod_pos : 0 < 4 * dot a (principalSqrt (a * b)) * dot b (principalSqrt (a * b)) *
        cross ((a + b) / 2) (principalSqrt (a * b)) := by
      rw [hcs]
      exact mul_pos (mul_pos (mul_pos hdbw ha_pos) (sub_pos.mpr hlt_m)) hprev
    have hden_pos : 0 < 4 * dot a (principalSqrt (a * b)) * dot b (principalSqrt (a * b)) := by
      positivity
    exact pos_of_mul_pos_right hprod_pos hden_pos.le

private lemma exists_swap_param :
    ∀ K : ℕ, ∃ r : ℝ, 0 < r ∧
      (∀ j < K, ‖(agoSeq 1 (r * Complex.I) j).2‖ < ‖(agoSeq 1 (r * Complex.I) j).1‖) ∧
      ‖(agoSeq 1 (r * Complex.I) K).1‖ < ‖(agoSeq 1 (r * Complex.I) K).2‖
  | 0 => by
    refine ⟨2, by norm_num, fun j hj => (Nat.not_lt_zero j hj).elim, ?_⟩
    simp [agoSeq]
  | K + 1 => by
    obtain ⟨rK, hrK_pos, hK_lt, hK_swap⟩ := exists_swap_param K
    let r_lo : ℝ := min (min (rK / 2) (1 / 2)) ((1 / 2 : ℝ) ^ (K * 2 ^ K + 1))
    have hr_lo_pos : 0 < r_lo := by
      dsimp only [r_lo]
      exact lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
    have hr_lo_lt : r_lo < rK := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
    have hr_lo_le1 : r_lo ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
    have hr_lo_pow : r_lo ≤ (1 / 2 : ℝ) ^ (K * 2 ^ K + 1) := min_le_right _ _
    have hlo_all : ∀ j ≤ K, ‖(agoSeq 1 (r_lo * Complex.I) j).2‖ < ‖(agoSeq 1 (r_lo * Complex.I) j).1‖ := by
      intro j hj
      obtain ⟨_, _, hre, hbp⟩ := q1_small_r_bounds hr_lo_pos hr_lo_le1 j
      have ha_ge : (1 / 2 : ℝ) ^ j ≤ ‖(agoSeq 1 (r_lo * Complex.I) j).1‖ :=
        hre.trans (Complex.re_le_norm _)
      have hexp_le : j * 2 ^ j < K * 2 ^ K + 1 := by
        have h1 : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hj
        have h2 : j * 2 ^ j ≤ K * 2 ^ K := Nat.mul_le_mul hj h1
        omega
      have hr_strict : r_lo < ((1 / 2 : ℝ) ^ j) ^ (2 ^ j) := by
        rw [← pow_mul]
        calc r_lo ≤ (1 / 2 : ℝ) ^ (K * 2 ^ K + 1) := hr_lo_pow
          _ < (1 / 2 : ℝ) ^ (j * 2 ^ j) :=
              pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hexp_le
      have hpow_lt : ‖(agoSeq 1 (r_lo * Complex.I) j).2‖ ^ (2 ^ j) <
          ‖(agoSeq 1 (r_lo * Complex.I) j).1‖ ^ (2 ^ j) := by
        calc ‖(agoSeq 1 (r_lo * Complex.I) j).2‖ ^ (2 ^ j) ≤ r_lo := hbp
          _ < ((1 / 2 : ℝ) ^ j) ^ (2 ^ j) := hr_strict
          _ ≤ ‖(agoSeq 1 (r_lo * Complex.I) j).1‖ ^ (2 ^ j) :=
              pow_le_pow_left₀ (by positivity) ha_ge (2 ^ j)
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (norm_nonneg _) hge (2 ^ j)
      linarith
    let f : ℕ → ℝ → ℝ := fun j r =>
      ‖(agoSeq 1 (r * Complex.I) j).1‖ - ‖(agoSeq 1 (r * Complex.I) j).2‖
    have hf_cont : ∀ j : ℕ, ContinuousOn (f j) (Set.Ioi 0) := fun j =>
      ((continuous_norm.comp continuous_fst).comp_continuousOn (agoSeq_one_mul_I_continuousOn j)).sub
        ((continuous_norm.comp continuous_snd).comp_continuousOn (agoSeq_one_mul_I_continuousOn j))
    have hne_range : (Finset.range (K + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
    let F : ℝ → ℝ := fun r => (Finset.range (K + 1)).inf' hne_range (fun j => f j r)
    have hF_cont : ContinuousOn F (Set.Ioi 0) := by
      have hgen : ∀ (s : Finset ℕ) (hs : s.Nonempty),
          ContinuousOn (fun r => s.inf' hs (fun j => f j r)) (Set.Ioi 0) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => exact (Finset.not_nonempty_empty hs).elim
        | cons a t ha ih =>
          by_cases ht : t.Nonempty
          · have heq : (fun r => (Finset.cons a t ha).inf' hs (fun j => f j r)) =
                fun r => min (f a r) (t.inf' ht (fun j => f j r)) := by
              funext r
              exact Finset.inf'_cons (f := fun j => f j r) ht
            rw [heq]
            exact (hf_cont a).inf (ih ht)
          · rw [Finset.not_nonempty_iff_eq_empty] at ht
            subst ht
            simpa using hf_cont a
      exact hgen (Finset.range (K + 1)) hne_range
    have hF_lo : 0 < F r_lo := by
      dsimp only [F]
      rw [Finset.lt_inf'_iff]
      intro j hj
      exact sub_pos.mpr (hlo_all j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hF_rK : F rK < 0 := by
      have hle : F rK ≤ f K rK :=
        Finset.inf'_le (fun j => f j rK) (Finset.mem_range.mpr (Nat.lt_succ_self K))
      have : f K rK < 0 := sub_neg.mpr hK_swap
      linarith
    let S : Set ℝ := { r ∈ Set.Icc r_lo rK | F r ≤ 0 }
    have hS_ne : S.Nonempty := ⟨rK, ⟨hr_lo_lt.le, le_rfl⟩, hF_rK.le⟩
    have hS_bdd : BddBelow S := ⟨r_lo, fun r hr => hr.1.1⟩
    let rstar : ℝ := sInf S
    have hrstar_ge : r_lo ≤ rstar := le_csInf hS_ne (fun r hr => hr.1.1)
    have hrstar_le : rstar ≤ rK := csInf_le hS_bdd ⟨⟨hr_lo_lt.le, le_rfl⟩, hF_rK.le⟩
    have hrstar_pos : 0 < rstar := lt_of_lt_of_le hr_lo_pos hrstar_ge
    have hF_cont_rstar : ContinuousAt F rstar :=
      (hF_cont rstar hrstar_pos).continuousAt (isOpen_Ioi.mem_nhds hrstar_pos)
    have hS_closed : IsClosed S := by
      have hsub : Set.Icc r_lo rK ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le hr_lo_pos hr.1
      exact (hF_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hrstar_mem : rstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hrstar_gt_lo : r_lo < rstar := by
      by_contra hle
      have heq : rstar = r_lo := le_antisymm (not_lt.mp hle) hrstar_ge
      rw [heq] at hrstar_mem
      linarith [hrstar_mem.2]
    have hF_rstar_eq : F rstar = 0 := by
      apply le_antisymm hrstar_mem.2
      by_contra hneg
      push Not at hneg
      have hnhds : ∀ᶠ r in nhds rstar, F r < 0 :=
        hF_cont_rstar.eventually (isOpen_Iio.mem_nhds hneg)
      rw [Metric.eventually_nhds_iff] at hnhds
      obtain ⟨ε, hε, hball⟩ := hnhds
      let r' := rstar - min ((rstar - r_lo) / 2) (ε / 2)
      have hr'_lt : r' < rstar := by
        dsimp only [r']
        have : 0 < min ((rstar - r_lo) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
        linarith
      have hr'_ge : r_lo ≤ r' := by
        dsimp only [r']
        have : min ((rstar - r_lo) / 2) (ε / 2) ≤ (rstar - r_lo) / 2 := min_le_left _ _
        linarith
      have hdist : dist r' rstar < ε := by
        rw [Real.dist_eq]
        have h1 : min ((rstar - r_lo) / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
        have h2 : 0 < min ((rstar - r_lo) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
        dsimp only [r']
        rw [abs_of_neg (by linarith)]
        linarith
      have hr'_mem : r' ∈ S := ⟨⟨hr'_ge, hr'_lt.le.trans hrstar_le⟩, (hball hdist).le⟩
      have : rstar ≤ r' := csInf_le hS_bdd hr'_mem
      linarith
    have hrstar_ge_all : ∀ j ≤ K, ‖(agoSeq 1 (rstar * Complex.I) j).2‖ ≤
        ‖(agoSeq 1 (rstar * Complex.I) j).1‖ := by
      intro j hj
      have hle : F rstar ≤ f j rstar :=
        Finset.inf'_le (fun i => f i rstar) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      dsimp only [f] at hle
      linarith [hF_rstar_eq]
    have hex_eq : ∃ m : ℕ, m ≤ K ∧ ‖(agoSeq 1 (rstar * Complex.I) m).1‖ =
        ‖(agoSeq 1 (rstar * Complex.I) m).2‖ := by
      obtain ⟨m, hm, hfm⟩ := Finset.exists_mem_eq_inf' hne_range (fun j => f j rstar)
      refine ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), ?_⟩
      change F rstar = f m rstar at hfm
      dsimp only [f] at hfm
      linarith [hF_rstar_eq]
    classical
    let m := Nat.find hex_eq
    have hm_spec : m ≤ K ∧ ‖(agoSeq 1 (rstar * Complex.I) m).1‖ =
        ‖(agoSeq 1 (rstar * Complex.I) m).2‖ := Nat.find_spec hex_eq
    have hm_lt : ∀ j < m, ‖(agoSeq 1 (rstar * Complex.I) j).2‖ <
        ‖(agoSeq 1 (rstar * Complex.I) j).1‖ := by
      intro j hj
      have hne : ¬ (j ≤ K ∧ ‖(agoSeq 1 (rstar * Complex.I) j).1‖ =
          ‖(agoSeq 1 (rstar * Complex.I) j).2‖) := Nat.find_min hex_eq hj
      have hjK : j ≤ K := hj.le.trans hm_spec.1
      have hle := hrstar_ge_all j hjK
      exact lt_of_le_of_ne hle (fun heq => hne ⟨hjK, heq.symm⟩)
    have hm_cross : 0 < cross (agoSeq 1 (rstar * Complex.I) m).1
        (agoSeq 1 (rstar * Complex.I) m).2 := cross_chain hrstar_pos m hm_lt
    have hm_drop : ‖(agoSeq 1 (rstar * Complex.I) (m + 1)).1‖ <
        ‖(agoSeq 1 (rstar * Complex.I) (m + 1)).2‖ := by
      rw [(agoSeq_one_mul_I_isQ1 hrstar_pos m).2.2]
      have hcl := agoSeq_one_mul_I_q1Closed hrstar_pos m
      exact norm_mean_lt_sqrt_of_eq_norm hcl.1 hcl.2 hm_spec.2 hm_cross
    have hm_eq_K : m = K := by
      apply le_antisymm hm_spec.1
      by_contra hlt
      push Not at hlt
      have hle := hrstar_ge_all (m + 1) hlt
      linarith
    have hK1_drop : f (K + 1) rstar < 0 := by
      dsimp only [f]
      rw [← hm_eq_K]
      exact sub_neg.mpr hm_drop
    have hfK1_cont : ContinuousAt (f (K + 1)) rstar :=
      (hf_cont (K + 1) rstar hrstar_pos).continuousAt (isOpen_Ioi.mem_nhds hrstar_pos)
    have hnhds : ∀ᶠ r in nhds rstar, f (K + 1) r < 0 :=
      hfK1_cont.eventually (isOpen_Iio.mem_nhds hK1_drop)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hball⟩ := hnhds
    let r_next := rstar - min ((rstar - r_lo) / 2) (δ / 2)
    have hr_next_lt : r_next < rstar := by
      dsimp only [r_next]
      have : 0 < min ((rstar - r_lo) / 2) (δ / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hr_next_ge : r_lo ≤ r_next := by
      dsimp only [r_next]
      have : min ((rstar - r_lo) / 2) (δ / 2) ≤ (rstar - r_lo) / 2 := min_le_left _ _
      linarith
    have hr_next_pos : 0 < r_next := lt_of_lt_of_le hr_lo_pos hr_next_ge
    have hdist : dist r_next rstar < δ := by
      rw [Real.dist_eq]
      have h1 : min ((rstar - r_lo) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      have h2 : 0 < min ((rstar - r_lo) / 2) (δ / 2) := lt_min (by linarith) (by linarith)
      dsimp only [r_next]
      rw [abs_of_neg (by linarith)]
      linarith
    have hF_next_pos : 0 < F r_next := by
      by_contra hle
      push Not at hle
      have hmem : r_next ∈ S := ⟨⟨hr_next_ge, hr_next_lt.le.trans hrstar_le⟩, hle⟩
      have : rstar ≤ r_next := csInf_le hS_bdd hmem
      linarith
    refine ⟨r_next, hr_next_pos, fun j hj => ?_, sub_neg.mp (hball hdist)⟩
    have hle : F r_next ≤ f j r_next :=
      Finset.inf'_le (fun i => f i r_next) (Finset.mem_range.mpr hj)
    dsimp only [f] at hle
    linarith

private lemma q1_step_contraction {a b : ℂ} (ha : IsQ1 a) (hb : IsQ1 b) :
    let a' := (a + b) / 2
    let w := principalSqrt (a * b)
    ‖a' - w‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ ∧
    min a.re b.re ≤ a'.re ∧ min a.re b.re ≤ w.re := by
  intro a' w
  have him : 0 < (a * b).im := mul_im_pos_of_q1Closed (isQ1Closed_of_isQ1 ha) (isQ1Closed_of_isQ1 hb)
    (Or.inl ⟨ha.1, hb.2⟩)
  have hab_ne : a * b ≠ 0 := mul_ne_zero (isQ1Closed_of_isQ1 ha).2.2 (isQ1Closed_of_isQ1 hb).2.2
  have hw : IsQ1 w := principalSqrt_isQ1 him
  have ha' : IsQ1 a' := ⟨by simp [a']; linarith [ha.1, hb.1], by simp [a']; linarith [ha.2, hb.2]⟩
  have hprod_id : (a' - w) * (a' + w) = ((a - b) / 2) ^ 2 := by
    have hwsq : w ^ 2 = a * b := principalSqrt_sq hab_ne
    calc (a' - w) * (a' + w) = a' ^ 2 - w ^ 2 := by ring
      _ = ((a + b) / 2) ^ 2 - a * b := by rw [hwsq]
      _ = ((a - b) / 2) ^ 2 := by ring
  have hnorm_id : ‖a' - w‖ * ‖a' + w‖ = ‖a - b‖ ^ 2 / 4 := by
    have h1 := congrArg norm hprod_id
    rw [norm_mul, norm_pow, norm_div] at h1
    norm_num at h1
    linarith
  have hsub_le_add : ‖a - b‖ ≤ 2 * ‖a'‖ := by
    have h2 : 2 * ‖a'‖ = ‖a + b‖ := by
      dsimp only [a']; rw [norm_div]; norm_num; ring
    rw [h2]
    have hsq : ‖a - b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      nlinarith [ha.1, ha.2, hb.1, hb.2]
    nlinarith [norm_nonneg (a - b), norm_nonneg (a + b)]
  have ha'_le_sum : ‖a'‖ ≤ ‖a' + w‖ := by
    have hsq : ‖a'‖ ^ 2 ≤ ‖a' + w‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]
      simp only [Complex.add_re, Complex.add_im]
      nlinarith [ha'.1, ha'.2, hw.1, hw.2]
    nlinarith [norm_nonneg a', norm_nonneg (a' + w)]
  have hha'_pos : 0 < ‖a'‖ := norm_pos_iff.mpr (isQ1Closed_of_isQ1 ha').2.2
  have hcontr : ‖a' - w‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ := by
    have h1 : ‖a' - w‖ * ‖a'‖ ≤ ‖a' - w‖ * ‖a' + w‖ :=
      mul_le_mul_of_nonneg_left ha'_le_sum (norm_nonneg _)
    have h2 : ‖a - b‖ ^ 2 / 4 ≤ (1 / 2 : ℝ) * ‖a - b‖ * ‖a'‖ := by
      nlinarith [norm_nonneg (a - b), hsub_le_add]
    nlinarith [hnorm_id, h1, h2]
  have hre_a' : min a.re b.re ≤ a'.re := by
    simp only [a', Complex.div_ofNat_re, Complex.add_re]
    linarith [min_le_left a.re b.re, min_le_right a.re b.re]
  have hre_w : min a.re b.re ≤ w.re := by
    have hwsq : w ^ 2 = a * b := principalSqrt_sq hab_ne
    have hre_sq : w.re ^ 2 - w.im ^ 2 = a.re * b.re - a.im * b.im := by
      have := congrArg Complex.re hwsq
      simpa [sq, Complex.mul_re] using this
    have hnorm_w : w.re ^ 2 + w.im ^ 2 = ‖a‖ * ‖b‖ := by
      rw [← norm_sq_eq, norm_principalSqrt_sq hab_ne, norm_mul]
    have hcs : a.re * b.re + a.im * b.im ≤ ‖a‖ * ‖b‖ := by
      have h1 : (a.re * b.re + a.im * b.im) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
        rw [mul_pow, norm_sq_eq, norm_sq_eq]
        nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
      nlinarith [norm_nonneg a, norm_nonneg b, ha.1, ha.2, hb.1, hb.2]
    have hw_ge_gm : a.re * b.re ≤ w.re ^ 2 := by linarith
    have hmin_sq : (min a.re b.re) ^ 2 ≤ a.re * b.re := by
      have hmin_pos : 0 ≤ min a.re b.re := le_min ha.1.le hb.1.le
      have h1 : min a.re b.re ≤ a.re := min_le_left _ _
      have h2 : min a.re b.re ≤ b.re := min_le_right _ _
      nlinarith
    nlinarith [hw.1, le_min ha.1.le hb.1.le]
  exact ⟨hcontr, hre_a', hre_w⟩

private lemma exists_agm_q1 {r : ℝ} (hr : 0 < r) :
    ∃ L : ℂ, HasAGM (agoSeq 1 (r * Complex.I)) L ∧ 0 < L.re := by
  let a : ℕ → ℂ := fun n => (agoSeq 1 (r * Complex.I) n).1
  let b : ℕ → ℂ := fun n => (agoSeq 1 (r * Complex.I) n).2
  have hdiff : ∀ k : ℕ, ‖a (k + 1) - b (k + 1)‖ ≤ ‖a 1 - b 1‖ * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hq := (agoSeq_one_mul_I_isQ1 hr (k + 1)).2.1 (Nat.succ_pos k)
      have hstep := (agoSeq_one_mul_I_isQ1 hr (k + 1)).2.2
      have hc := (q1_step_contraction hq.1 hq.2).1
      have ha_eq : a (k + 2) = (a (k + 1) + b (k + 1)) / 2 := congrArg Prod.fst hstep
      have hb_eq : b (k + 2) = principalSqrt (a (k + 1) * b (k + 1)) := congrArg Prod.snd hstep
      rw [ha_eq, hb_eq]
      calc ‖(a (k + 1) + b (k + 1)) / 2 - principalSqrt (a (k + 1) * b (k + 1))‖
          ≤ (1 / 2 : ℝ) * ‖a (k + 1) - b (k + 1)‖ := hc
        _ ≤ (1 / 2 : ℝ) * (‖a 1 - b 1‖ * (1 / 2 : ℝ) ^ k) := by gcongr
        _ = ‖a 1 - b 1‖ * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hstep_a : ∀ k : ℕ, dist (a (k + 1)) (a (k + 2)) ≤ (‖a 1 - b 1‖ / 2) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hstep := (agoSeq_one_mul_I_isQ1 hr (k + 1)).2.2
    have ha_eq : a (k + 2) = (a (k + 1) + b (k + 1)) / 2 := congrArg Prod.fst hstep
    rw [dist_eq_norm, ha_eq]
    have hsub : a (k + 1) - (a (k + 1) + b (k + 1)) / 2 = (a (k + 1) - b (k + 1)) / 2 := by ring
    rw [hsub, norm_div]; norm_num
    linarith [hdiff k]
  have hcauchy : CauchySeq (fun k => a (k + 1)) :=
    cauchySeq_of_le_geometric (1 / 2) (‖a 1 - b 1‖ / 2) (by norm_num) hstep_a
  obtain ⟨L, hLa_shift⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLa : Filter.Tendsto a Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hLa_shift
  have hdiff_zero : Filter.Tendsto (fun k => a (k + 1) - b (k + 1)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hgeo : Filter.Tendsto (fun k : ℕ => ‖a 1 - b 1‖ * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul ‖a 1 - b 1‖
    exact squeeze_zero (fun _ => norm_nonneg _) hdiff hgeo
  have hLb_shift : Filter.Tendsto (fun k => b (k + 1)) Filter.atTop (nhds L) := by
    have hsub : Filter.Tendsto (fun k => a (k + 1) - (a (k + 1) - b (k + 1))) Filter.atTop (nhds (L - 0)) :=
      hLa_shift.sub hdiff_zero
    simpa using hsub
  have hLb : Filter.Tendsto b Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hLb_shift
  have hre_lb : ∀ k : ℕ, min (a 1).re (b 1).re ≤ (a (k + 1)).re ∧
      min (a 1).re (b 1).re ≤ (b (k + 1)).re := by
    intro k
    induction k with
    | zero => exact ⟨min_le_left _ _, min_le_right _ _⟩
    | succ k ih =>
      have hq := (agoSeq_one_mul_I_isQ1 hr (k + 1)).2.1 (Nat.succ_pos k)
      have hstep := (agoSeq_one_mul_I_isQ1 hr (k + 1)).2.2
      have hmin_step := q1_step_contraction hq.1 hq.2
      have ha_eq : a (k + 2) = (a (k + 1) + b (k + 1)) / 2 := congrArg Prod.fst hstep
      have hb_eq : b (k + 2) = principalSqrt (a (k + 1) * b (k + 1)) := congrArg Prod.snd hstep
      have hle : min (a 1).re (b 1).re ≤ min (a (k + 1)).re (b (k + 1)).re := le_min ih.1 ih.2
      rw [ha_eq, hb_eq]
      exact ⟨hle.trans hmin_step.2.1, hle.trans hmin_step.2.2⟩
  have hre_tendsto : Filter.Tendsto (fun k => (a (k + 1)).re) Filter.atTop (nhds L.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hLa_shift
  have hL_re_ge : min (a 1).re (b 1).re ≤ L.re :=
    ge_of_tendsto' hre_tendsto (fun k => (hre_lb k).1)
  have hq1 := (agoSeq_one_mul_I_isQ1 hr 1).2.1 (Nat.succ_pos 0)
  have hmin_pos : 0 < min (a 1).re (b 1).re := lt_min hq1.1.1 hq1.2.1
  exact ⟨L, ⟨hLa, hLb⟩, lt_of_lt_of_le hmin_pos hL_re_ge⟩

private lemma slope_step_lower_bound {m0 : ℝ} {a b : ℂ} (ha : IsQ1 a) (hb : IsQ1 b)
    (hma : m0 * a.re ≤ a.im) (hmb : m0 * b.re ≤ b.im) :
    m0 * ((a + b) / 2).re ≤ ((a + b) / 2).im ∧
    m0 * (principalSqrt (a * b)).re ≤ (principalSqrt (a * b)).im := by
  constructor
  · simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
    linarith
  · have hcl_a := isQ1Closed_of_isQ1 ha
    have hcl_b := isQ1Closed_of_isQ1 hb
    have him : 0 < (a * b).im := mul_im_pos_of_q1Closed hcl_a hcl_b (Or.inl ⟨ha.1, hb.2⟩)
    obtain ⟨hdaw, hdbw, hca, hcb, _⟩ := step_cross_identities hcl_a hcl_b him
    set w := principalSqrt (a * b)
    have hw : IsQ1 w := principalSqrt_isQ1 him
    rcases le_total 0 (cross a b) with hpos | hneg
    · have hcw : 0 ≤ cross a w := by
        have h1 : 0 ≤ 2 * cross a w * dot a w := by
          rw [hca]; exact mul_nonneg (sq_nonneg _) hpos
        nlinarith [hdaw]
      unfold cross at hcw
      nlinarith [ha.1, hw.1]
    · have hcw : 0 ≤ cross b w := by
        have h1 : 0 ≤ 2 * cross b w * dot b w := by
          have : cross b w = -cross w b := by unfold cross; ring
          rw [this]
          have h2 : 2 * (-cross w b) * dot b w = -(‖b‖ ^ 2 * cross a b) := by linarith [hcb]
          rw [h2]
          exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg)
        nlinarith [hdbw]
      unfold cross at hcw
      nlinarith [hb.1, hw.1]

end OMA.P_mo_386363_R1_H3

theorem OMA.solution : OMA.R_mo_386363_R1.H3 := by
  open OMA.S_mo_386363 OMA.P_mo_386363_R1_H3 in
  intro K
  obtain ⟨r, hr, hlt, hswap⟩ := exists_swap_param K
  let seq := agoSeq 1 (r * Complex.I)
  have hcross_K : 0 < cross (seq K).1 (seq K).2 := cross_chain hr K hlt
  have hcross_b_step : ∀ j ≤ K, 0 < cross (seq (j + 1)).2 (seq j).2 := by
    intro j hj
    have hstep := (agoSeq_one_mul_I_isQ1 hr j).2.2
    have hcl := agoSeq_one_mul_I_q1Closed hr j
    have him : 0 < ((seq j).1 * (seq j).2).im := by
      cases j with
      | zero => simp [seq, agoSeq, hr]
      | succ m =>
        have hq := (agoSeq_one_mul_I_isQ1 hr (m + 1)).2.1 (Nat.succ_pos m)
        exact mul_im_pos_of_q1Closed hcl.1 hcl.2 (Or.inl ⟨hq.1.1, hq.2.2⟩)
    obtain ⟨_, hdbw, _, hcb, _⟩ := step_cross_identities hcl.1 hcl.2 him
    have hcj : 0 < cross (seq j).1 (seq j).2 :=
      cross_chain hr j (fun i hi => hlt i (lt_of_lt_of_le hi hj))
    have hb_pos : 0 < ‖(seq j).2‖ := norm_pos_iff.mpr hcl.2.2.2
    change 0 < cross (agoSeq 1 (r * Complex.I) (j + 1)).2 (seq j).2
    rw [hstep]
    have hpos : 0 < 2 * cross (principalSqrt ((seq j).1 * (seq j).2)) (seq j).2 *
        dot (seq j).2 (principalSqrt ((seq j).1 * (seq j).2)) := by
      rw [hcb]
      exact mul_pos (sq_pos_of_pos hb_pos) hcj
    nlinarith [hdbw]
  have hslope_dec : ∀ n : ℕ, 1 ≤ n → n ≤ K →
      (seq (K + 1)).2.im / (seq (K + 1)).2.re < (seq n).2.im / (seq n).2.re := by
    intro n hn1 hnK
    have hstep_slope : ∀ j : ℕ, 1 ≤ j → j ≤ K →
        (seq (j + 1)).2.im / (seq (j + 1)).2.re < (seq j).2.im / (seq j).2.re := by
      intro j hj1 hjK
      have hqj := (agoSeq_one_mul_I_isQ1 hr j).2.1 (by omega)
      have hqj1 := (agoSeq_one_mul_I_isQ1 hr (j + 1)).2.1 (Nat.succ_pos j)
      have hc := hcross_b_step j hjK
      unfold cross at hc
      rw [div_lt_div_iff₀ hqj1.2.1 hqj.2.1]
      linarith
    have hchain : ∀ d : ℕ, n + d ≤ K + 1 →
        (seq (n + d)).2.im / (seq (n + d)).2.re ≤ (seq n).2.im / (seq n).2.re := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := ih (by omega)
        have h2 := hstep_slope (n + d) (by omega) (by omega)
        have h3 : n + (d + 1) = (n + d) + 1 := by omega
        rw [h3]
        linarith
    have hK_le := hchain (K - n) (by omega)
    have hK_eq : n + (K - n) = K := by omega
    rw [hK_eq] at hK_le
    have hlast := hstep_slope K (by omega) le_rfl
    linarith
  have hswap_cross : 0 < cross (seq (K + 1)).2 (seq (K + 1)).1 := by
    have hstep := (agoSeq_one_mul_I_isQ1 hr K).2.2
    have hcl := agoSeq_one_mul_I_q1Closed hr K
    have him : 0 < ((seq K).1 * (seq K).2).im := by
      cases K with
      | zero => simp [seq, agoSeq, hr]
      | succ m =>
        have hq := (agoSeq_one_mul_I_isQ1 hr (m + 1)).2.1 (Nat.succ_pos m)
        exact mul_im_pos_of_q1Closed hcl.1 hcl.2 (Or.inl ⟨hq.1.1, hq.2.2⟩)
    obtain ⟨hdaw, hdbw, _, _, _⟩ := step_cross_identities hcl.1 hcl.2 him
    have hcs := cross_step_sign hcl.1 hcl.2 him
    have ha_pos : 0 < ‖(seq K).1‖ := norm_pos_iff.mpr hcl.1.2.2
    change 0 < cross (agoSeq 1 (r * Complex.I) (K + 1)).2 (agoSeq 1 (r * Complex.I) (K + 1)).1
    rw [hstep]
    have hneg : 4 * dot (seq K).1 (principalSqrt ((seq K).1 * (seq K).2)) *
        dot (seq K).2 (principalSqrt ((seq K).1 * (seq K).2)) *
        cross (((seq K).1 + (seq K).2) / 2) (principalSqrt ((seq K).1 * (seq K).2)) < 0 := by
      change 4 * dot (agoSeq 1 (r * Complex.I) K).1 _ * dot (agoSeq 1 (r * Complex.I) K).2 _ * _ < 0
      rw [hcs]
      have h1 : 0 < dot (agoSeq 1 (r * Complex.I) K).2
          (principalSqrt ((agoSeq 1 (r * Complex.I) K).1 * (agoSeq 1 (r * Complex.I) K).2)) *
          ‖(agoSeq 1 (r * Complex.I) K).1‖ := mul_pos hdbw ha_pos
      have h2 : ‖(agoSeq 1 (r * Complex.I) K).1‖ - ‖(agoSeq 1 (r * Complex.I) K).2‖ < 0 :=
        sub_neg.mpr hswap
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) hcross_K
    have hden : 0 < 4 * dot (seq K).1 (principalSqrt ((seq K).1 * (seq K).2)) *
        dot (seq K).2 (principalSqrt ((seq K).1 * (seq K).2)) := by positivity
    have hlt0 : cross (((seq K).1 + (seq K).2) / 2) (principalSqrt ((seq K).1 * (seq K).2)) < 0 :=
      by nlinarith
    unfold cross at hlt0 ⊢
    linarith
  have hqK1 := (agoSeq_one_mul_I_isQ1 hr (K + 1)).2.1 (Nat.succ_pos K)
  have hqK2 := (agoSeq_one_mul_I_isQ1 hr (K + 2)).2.1 (Nat.succ_pos (K + 1))
  have hK2_a_gt : (seq (K + 1)).2.im / (seq (K + 1)).2.re <
      (seq (K + 2)).1.im / (seq (K + 2)).1.re := by
    have hstep := (agoSeq_one_mul_I_isQ1 hr (K + 1)).2.2
    have ha2 : (seq (K + 2)).1 = ((seq (K + 1)).1 + (seq (K + 1)).2) / 2 := congrArg Prod.fst hstep
    rw [div_lt_div_iff₀ hqK1.2.1 hqK2.1.1, ha2]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
    unfold cross at hswap_cross
    linarith
  have hK2_b_gt : (seq (K + 1)).2.im / (seq (K + 1)).2.re <
      (seq (K + 2)).2.im / (seq (K + 2)).2.re := by
    have hstep := (agoSeq_one_mul_I_isQ1 hr (K + 1)).2.2
    have hb2 : (seq (K + 2)).2 = principalSqrt ((seq (K + 1)).1 * (seq (K + 1)).2) :=
      congrArg Prod.snd hstep
    have hcl1 := isQ1Closed_of_isQ1 hqK1.1
    have hcl2 := isQ1Closed_of_isQ1 hqK1.2
    have him : 0 < ((seq (K + 1)).1 * (seq (K + 1)).2).im :=
      mul_im_pos_of_q1Closed hcl1 hcl2 (Or.inl ⟨hqK1.1.1, hqK1.2.2⟩)
    obtain ⟨_, hdbw, _, hcb, _⟩ := step_cross_identities hcl1 hcl2 him
    have hcross_b : 0 < cross (seq (K + 1)).2 (seq (K + 2)).2 := by
      rw [hb2]
      have hcb' : 2 * cross (seq (K + 1)).2 (principalSqrt ((seq (K + 1)).1 * (seq (K + 1)).2)) *
          dot (seq (K + 1)).2 (principalSqrt ((seq (K + 1)).1 * (seq (K + 1)).2)) =
          ‖(seq (K + 1)).2‖ ^ 2 * cross (seq (K + 1)).2 (seq (K + 1)).1 := by
        have h1 : cross (seq (K + 1)).2 (principalSqrt ((seq (K + 1)).1 * (seq (K + 1)).2)) =
            -cross (principalSqrt ((seq (K + 1)).1 * (seq (K + 1)).2)) (seq (K + 1)).2 := by
          unfold cross; ring
        have h2 : cross (seq (K + 1)).2 (seq (K + 1)).1 =
            -cross (seq (K + 1)).1 (seq (K + 1)).2 := by unfold cross; ring
        rw [h1, h2]
        linarith [hcb]
      have hb_pos : 0 < ‖(seq (K + 1)).2‖ := norm_pos_iff.mpr hcl2.2.2
      have hpos : 0 < 2 * cross (seq (K + 1)).2 (principalSqrt ((seq (K + 1)).1 * (seq (K + 1)).2)) *
          dot (seq (K + 1)).2 (principalSqrt ((seq (K + 1)).1 * (seq (K + 1)).2)) := by
        rw [hcb']
        exact mul_pos (sq_pos_of_pos hb_pos) hswap_cross
      nlinarith [hdbw]
    rw [div_lt_div_iff₀ hqK1.2.1 hqK2.2.1]
    unfold cross at hcross_b
    linarith
  let m0 : ℝ := min ((seq (K + 2)).1.im / (seq (K + 2)).1.re)
      ((seq (K + 2)).2.im / (seq (K + 2)).2.re)
  have hm0_gt : (seq (K + 1)).2.im / (seq (K + 1)).2.re < m0 := lt_min hK2_a_gt hK2_b_gt
  have hcone_tail : ∀ d : ℕ, m0 * (seq (K + 2 + d)).1.re ≤ (seq (K + 2 + d)).1.im ∧
      m0 * (seq (K + 2 + d)).2.re ≤ (seq (K + 2 + d)).2.im := by
    intro d
    induction d with
    | zero =>
      simp only [add_zero]
      constructor
      · have h1 : m0 ≤ (seq (K + 2)).1.im / (seq (K + 2)).1.re := min_le_left _ _
        exact (le_div_iff₀ hqK2.1.1).mp h1
      · have h2 : m0 ≤ (seq (K + 2)).2.im / (seq (K + 2)).2.re := min_le_right _ _
        exact (le_div_iff₀ hqK2.2.1).mp h2
    | succ d ih =>
      have hq := (agoSeq_one_mul_I_isQ1 hr (K + 2 + d)).2.1 (by omega)
      have hstep := (agoSeq_one_mul_I_isQ1 hr (K + 2 + d)).2.2
      have hidx : K + 2 + (d + 1) = (K + 2 + d) + 1 := by omega
      rw [hidx]
      change m0 * (agoSeq 1 (r * Complex.I) ((K + 2 + d) + 1)).1.re ≤
          (agoSeq 1 (r * Complex.I) ((K + 2 + d) + 1)).1.im ∧
        m0 * (agoSeq 1 (r * Complex.I) ((K + 2 + d) + 1)).2.re ≤
          (agoSeq 1 (r * Complex.I) ((K + 2 + d) + 1)).2.im
      rw [hstep]
      exact slope_step_lower_bound hq.1 hq.2 ih.1 ih.2
  obtain ⟨L0, hL0_agm, hL0_re⟩ := exists_agm_q1 hr
  have hL0_cone : m0 * L0.re ≤ L0.im := by
    have hshift : Filter.Tendsto (fun d => (seq (K + 2 + d)).1) Filter.atTop (nhds L0) := by
      have h1 : (fun d => (seq (K + 2 + d)).1) = (fun d => (seq (d + (K + 2))).1) := by
        funext d; congr 2; omega
      rw [h1]
      exact (Filter.tendsto_add_atTop_iff_nat (K + 2)).mpr hL0_agm.1
    have hre_t : Filter.Tendsto (fun d => m0 * (seq (K + 2 + d)).1.re) Filter.atTop (nhds (m0 * L0.re)) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hshift).const_mul m0
    have him_t : Filter.Tendsto (fun d => (seq (K + 2 + d)).1.im) Filter.atTop (nhds L0.im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hshift
    exact le_of_tendsto_of_tendsto' hre_t him_t (fun d => (hcone_tail d).1)
  have hL0_slope : (seq (K + 1)).2.im / (seq (K + 1)).2.re < L0.im / L0.re := by
    calc (seq (K + 1)).2.im / (seq (K + 1)).2.re < m0 := hm0_gt
      _ ≤ L0.im / L0.re := (le_div_iff₀ hL0_re).mpr hL0_cone
  let m_bad : ℝ := (seq (K + 1)).2.im / (seq (K + 1)).2.re
  let M_good : ℝ := if K = 0 then L0.im / L0.re else min (L0.im / L0.re) ((seq K).2.im / (seq K).2.re)
  have hM_gt : m_bad < M_good := by
    dsimp only [M_good, m_bad]
    split_ifs with hK0
    · exact hL0_slope
    · exact lt_min hL0_slope (hslope_dec K (by omega) le_rfl)
  let t : ℝ := (m_bad + M_good) / 2
  have ht_gt : m_bad < t := by dsimp only [t]; linarith
  have ht_lt : t < M_good := by dsimp only [t]; linarith
  let c : ℂ := (-t : ℂ) - Complex.I
  have hc_ne : c ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp [c] at this
  have hne_all : ∀ n : ℕ, (seq n).1 ≠ 0 ∧ (seq n).2 ≠ 0 ∧ (seq n).1 + (seq n).2 ≠ 0 := by
    intro n
    have hcl := agoSeq_one_mul_I_q1Closed hr n
    refine ⟨hcl.1.2.2, hcl.2.2.2, ?_⟩
    cases n with
    | zero =>
      intro h0
      have := congrArg Complex.re h0
      simp [seq, agoSeq] at this
    | succ m =>
      have hq := (agoSeq_one_mul_I_isQ1 hr (m + 1)).2.1 (Nat.succ_pos m)
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re] at this
      linarith [hq.1.1, hq.2.1]
  have hscale : ∀ n : ℕ, agoSeq (c * 1) (c * (r * Complex.I)) n = (c * (seq n).1, c * (seq n).2) :=
    agoSeq_mul hc_ne hne_all
  have hcre : ∀ z : ℂ, (c * z).re = z.im - t * z.re := by
    intro z
    simp [c, Complex.mul_re]
    ring
  refine ⟨c * 1, c * (r * Complex.I), mul_ne_zero hc_ne one_ne_zero,
    mul_ne_zero hc_ne (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h1 := mul_left_cancel₀ hc_ne heq
    have := congrArg Complex.re h1
    simp at this
  · intro heq
    have h1 : (1 : ℂ) = -(r * Complex.I) := mul_left_cancel₀ hc_ne (by simpa [mul_neg] using heq)
    have := congrArg Complex.re h1
    simp at this
  · intro n hn1 hnK
    rw [hscale n]
    left
    rw [hcre]
    have hqn := (agoSeq_one_mul_I_isQ1 hr n).2.1 (by omega)
    have hK_ne : K ≠ 0 := by omega
    have hM_le_K : M_good ≤ (seq K).2.im / (seq K).2.re := by
      dsimp only [M_good]; simp [hK_ne]
    have hK_le_n : (seq K).2.im / (seq K).2.re ≤ (seq n).2.im / (seq n).2.re := by
      by_cases hEq : n = K
      · rw [hEq]
      · have hstep_slope : ∀ j : ℕ, 1 ≤ j → j < K →
            (seq (j + 1)).2.im / (seq (j + 1)).2.re < (seq j).2.im / (seq j).2.re := by
          intro j hj1 hjK
          have hqj := (agoSeq_one_mul_I_isQ1 hr j).2.1 (by omega)
          have hqj1 := (agoSeq_one_mul_I_isQ1 hr (j + 1)).2.1 (Nat.succ_pos j)
          have hc := hcross_b_step j hjK.le
          unfold cross at hc
          rw [div_lt_div_iff₀ hqj1.2.1 hqj.2.1]
          linarith
        have hch : ∀ d : ℕ, n + d ≤ K →
            (seq (n + d)).2.im / (seq (n + d)).2.re ≤ (seq n).2.im / (seq n).2.re := by
          intro d hd
          induction d with
          | zero => simp
          | succ d ih =>
            have h1 := ih (by omega)
            have h2 := hstep_slope (n + d) (by omega) (by omega)
            have h3 : n + (d + 1) = (n + d) + 1 := by omega
            rw [h3]
            linarith
        have := hch (K - n) (by omega)
        have hke : n + (K - n) = K := by omega
        rwa [hke] at this
    have ht_lt_n : t < (seq n).2.im / (seq n).2.re := lt_of_lt_of_le (lt_of_lt_of_le ht_lt hM_le_K) hK_le_n
    have := (lt_div_iff₀ hqn.2.1).mp ht_lt_n
    linarith
  · refine ⟨c * L0, ⟨?_, ?_⟩, ?_⟩
    · have hfun : (fun n => (agoSeq (c * 1) (c * (r * Complex.I)) n).1) = fun n => c * (seq n).1 := by
        funext n; rw [hscale n]
      rw [hfun]
      exact hL0_agm.1.const_mul c
    · have hfun : (fun n => (agoSeq (c * 1) (c * (r * Complex.I)) n).2) = fun n => c * (seq n).2 := by
        funext n; rw [hscale n]
      rw [hfun]
      exact hL0_agm.2.const_mul c
    · left
      rw [hcre]
      have hM_le_L : M_good ≤ L0.im / L0.re := by
        dsimp only [M_good]
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      have ht_lt_L : t < L0.im / L0.re := lt_of_lt_of_le ht_lt hM_le_L
      have := (lt_div_iff₀ hL0_re).mp ht_lt_L
      linarith
  · rw [hscale (K + 1)]
    intro hphp
    have hre_neg : (c * (seq (K + 1)).2).re < 0 := by
      rw [hcre]
      have := (div_lt_iff₀ hqK1.2.1).mp ht_gt
      linarith
    rcases hphp with hpos | ⟨hzero, _⟩ <;> linarith
