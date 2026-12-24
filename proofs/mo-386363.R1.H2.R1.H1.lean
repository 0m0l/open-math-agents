import OMAReductions.R_mo_386363_R1_H2_R1

open OMA.S_mo_386363
open Filter Topology

namespace OMA.Proof_mo_386363_R1_H2_R1_H1

private lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma div_two_re (z : ℂ) : (z / 2).re = z.re / 2 := by
  have h : (z / 2) * 2 = z := by ring
  have hr := congr_arg Complex.re h
  rw [Complex.mul_re, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num] at hr
  linarith

private lemma div_two_im (z : ℂ) : (z / 2).im = z.im / 2 := by
  have h : (z / 2) * 2 = z := by ring
  have hi := congr_arg Complex.im h
  rw [Complex.mul_im, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num] at hi
  linarith

private lemma two_re_sq (w : ℂ) : 2 * w.re ^ 2 = ‖w‖ ^ 2 + (w ^ 2).re := by
  rw [norm_sq_eq, show (w ^ 2).re = w.re ^ 2 - w.im ^ 2 by rw [sq, Complex.mul_re]; ring]
  ring

private lemma two_im_sq (w : ℂ) : 2 * w.im ^ 2 = ‖w‖ ^ 2 - (w ^ 2).re := by
  rw [norm_sq_eq, show (w ^ 2).re = w.re ^ 2 - w.im ^ 2 by rw [sq, Complex.mul_re]; ring]
  ring

private lemma norm_lt_of_inner_pos {a b : ℂ} (h : 0 < a.re * b.re + a.im * b.im) :
    ‖a - b‖ < ‖a + b‖ := by
  have hsq : ‖a - b‖ ^ 2 < ‖a + b‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    nlinarith
  nlinarith [norm_nonneg (a - b), norm_nonneg (a + b)]

private lemma principalSqrt_sq (z : ℂ) : principalSqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [principalSqrt, hz]
  · rw [principalSqrt, Complex.cpow_def_of_ne_zero hz, sq, ← Complex.exp_add]
    have h : Complex.log z * ((1 : ℂ) / 2) + Complex.log z * ((1 : ℂ) / 2) = Complex.log z := by
      ring
    rw [h, Complex.exp_log hz]

private lemma principalSqrt_norm_sq (z : ℂ) : ‖principalSqrt z‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, principalSqrt_sq]

private lemma principalSqrt_re_im {z : ℂ} (hz : z ≠ 0) :
    (principalSqrt z).re = Real.exp ((Complex.log z).re / 2) * Real.cos (z.arg / 2) ∧
    (principalSqrt z).im = Real.exp ((Complex.log z).re / 2) * Real.sin (z.arg / 2) := by
  have hcp : principalSqrt z = Complex.exp (Complex.log z * ((1 : ℂ) / 2)) :=
    Complex.cpow_def_of_ne_zero hz ((1 : ℂ) / 2)
  have hhalf : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hre : (Complex.log z * ((1 : ℂ) / 2)).re = (Complex.log z).re / 2 := by
    rw [hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (Complex.log z * ((1 : ℂ) / 2)).im = z.arg / 2 := by
    rw [hhalf, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  constructor
  · rw [hcp, Complex.exp_re, hre, him]
  · rw [hcp, Complex.exp_im, hre, him]

private lemma principalSqrt_re_nonneg (z : ℂ) : 0 ≤ (principalSqrt z).re := by
  by_cases hz : z = 0
  · simp [principalSqrt, hz]
  · have hr := (principalSqrt_re_im hz).1
    have harg := Complex.arg_mem_Ioc z
    have hcos : 0 ≤ Real.cos (z.arg / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [harg.1], by linarith [harg.2]⟩
    rw [hr]
    exact mul_nonneg (Real.exp_pos _).le hcos

private lemma inPrincipalHalfPlane_principalSqrt {z : ℂ} (hz : z ≠ 0) :
    inPrincipalHalfPlane (principalSqrt z) := by
  obtain ⟨hr, hi⟩ := principalSqrt_re_im hz
  have harg := Complex.arg_mem_Ioc z
  have hexp : 0 < Real.exp ((Complex.log z).re / 2) := Real.exp_pos _
  rcases eq_or_lt_of_le harg.2 with hpi | hlt
  · right
    rw [hr, hi, hpi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    exact ⟨by ring, by linarith⟩
  · left
    rw [hr]
    have hcos : 0 < Real.cos (z.arg / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1], by linarith⟩
    exact mul_pos hexp hcos

private lemma principalSqrt_ofReal_pos {t : ℝ} (ht : 0 < t) :
    (principalSqrt (t : ℂ)).re = Real.sqrt t ∧ (principalSqrt (t : ℂ)).im = 0 := by
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hsq := principalSqrt_sq (t : ℂ)
  have hhp := inPrincipalHalfPlane_principalSqrt hz
  have hr : (principalSqrt (t : ℂ)).re ^ 2 - (principalSqrt (t : ℂ)).im ^ 2 = t := by
    have := congr_arg Complex.re hsq
    simp [sq, Complex.mul_re] at this
    nlinarith
  have hi : 2 * (principalSqrt (t : ℂ)).re * (principalSqrt (t : ℂ)).im = 0 := by
    have := congr_arg Complex.im hsq
    simp [sq, Complex.mul_im] at this
    linarith
  have hre_pos : 0 < (principalSqrt (t : ℂ)).re := by
    rcases hhp with h | ⟨h0, _⟩
    · exact h
    · exfalso; rw [h0] at hr; nlinarith
  have him_zero : (principalSqrt (t : ℂ)).im = 0 := by nlinarith
  refine ⟨?_, him_zero⟩
  have hreq : (principalSqrt (t : ℂ)).re ^ 2 = (Real.sqrt t) ^ 2 := by
    rw [Real.sq_sqrt ht.le]; nlinarith
  nlinarith [Real.sqrt_nonneg t]

private lemma principalSqrt_ofReal_neg {t : ℝ} (ht : 0 < t) :
    (principalSqrt (-(t : ℂ))).re = 0 ∧ (principalSqrt (-(t : ℂ))).im = Real.sqrt t := by
  have hz : -(t : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne')
  have hsq := principalSqrt_sq (-(t : ℂ))
  have hhp := inPrincipalHalfPlane_principalSqrt hz
  have hr : (principalSqrt (-(t : ℂ))).re ^ 2 - (principalSqrt (-(t : ℂ))).im ^ 2 = -t := by
    have := congr_arg Complex.re hsq
    simp [sq, Complex.mul_re] at this
    nlinarith
  have hi : 2 * (principalSqrt (-(t : ℂ))).re * (principalSqrt (-(t : ℂ))).im = 0 := by
    have := congr_arg Complex.im hsq
    simp [sq, Complex.mul_im] at this
    linarith
  have hre_zero : (principalSqrt (-(t : ℂ))).re = 0 := by
    by_contra hne
    have him0 : (principalSqrt (-(t : ℂ))).im = 0 :=
      (mul_eq_zero.mp hi).resolve_left (mul_ne_zero (by norm_num) hne)
    rw [him0] at hr
    nlinarith
  have him_pos : 0 < (principalSqrt (-(t : ℂ))).im := by
    rcases hhp with h | ⟨_, h⟩
    · linarith
    · exact h
  refine ⟨hre_zero, ?_⟩
  have hieq : (principalSqrt (-(t : ℂ))).im ^ 2 = (Real.sqrt t) ^ 2 := by
    rw [Real.sq_sqrt ht.le]; nlinarith
  nlinarith [Real.sqrt_nonneg t]

private lemma div_pure_imag_im (w a : ℂ) (_hw : w.im = 0) (ha : a.re = 0) (hai : a.im ≠ 0) :
    (w / a).im = -w.re / a.im := by
  have hane : a ≠ 0 := by intro h0; apply hai; simp [h0]
  have h : (w / a) * a = w := div_mul_cancel₀ w hane
  have hr := congr_arg Complex.re h
  rw [Complex.mul_re, ha] at hr
  field_simp [hai]
  linarith

private lemma optimalSqrt_eq_of_right {a prod : ℂ}
    (h : IsRightChoice a (principalSqrt prod)) :
    optimalSqrt a prod = principalSqrt prod := by
  unfold optimalSqrt
  dsimp only
  exact if_pos h

private lemma optimalSqrt_eq_of_not_right {a prod : ℂ}
    (h : ¬ IsRightChoice a (principalSqrt prod)) :
    optimalSqrt a prod = -principalSqrt prod := by
  unfold optimalSqrt
  dsimp only
  exact if_neg h

private lemma optimalSqrt_sq (a prod : ℂ) : optimalSqrt a prod ^ 2 = prod := by
  unfold optimalSqrt
  dsimp only
  split_ifs
  · exact principalSqrt_sq prod
  · simp [principalSqrt_sq]

private lemma isRightChoice_neg_iff {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) :
    IsRightChoice (-a) w ↔ ¬ IsRightChoice a w := by
  have hsub : ‖(-a) - w‖ = ‖a + w‖ := by
    rw [show (-a) - w = -(a + w) by ring, norm_neg]
  have hadd : ‖(-a) + w‖ = ‖a - w‖ := by
    rw [show (-a) + w = -(a - w) by ring, norm_neg]
  have hdiv : (w / (-a)).im = -(w / a).im := by
    rw [div_neg, Complex.neg_im]
  have hne_zero_of_eq : ‖a - w‖ = ‖a + w‖ → (w / a).im ≠ 0 := by
    intro heq him
    have hsq : ‖a - w‖ ^ 2 = ‖a + w‖ ^ 2 := by rw [heq]
    have hinner : a.re * w.re + a.im * w.im = 0 := by
      rw [norm_sq_eq, norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
        at hsq
      nlinarith
    have hmul : (w / a) * a = w := div_mul_cancel₀ w ha
    have hre_div : (w / a).re = 0 := by
      have hr := congr_arg Complex.re hmul
      have hi := congr_arg Complex.im hmul
      rw [Complex.mul_re, him] at hr
      rw [Complex.mul_im, him] at hi
      have hnorm : 0 < a.re ^ 2 + a.im ^ 2 := by
        rw [← norm_sq_eq]
        exact sq_pos_of_pos (norm_pos_iff.mpr ha)
      have hmul0 : (w / a).re * (a.re ^ 2 + a.im ^ 2) = 0 := by
        linear_combination a.re * hr + a.im * hi + hinner
      exact (mul_eq_zero.mp hmul0).resolve_right hnorm.ne'
    have hdiv0 : w / a = 0 := Complex.ext hre_div him
    exact hw ((div_eq_zero_iff.mp hdiv0).resolve_right ha)
  unfold IsRightChoice
  rw [hsub, hadd, hdiv]
  constructor
  · rintro (hlt | ⟨heq, him⟩) (hlt' | ⟨heq', him'⟩) <;> linarith
  · intro hnot
    rcases lt_trichotomy ‖a + w‖ ‖a - w‖ with hlt | heq | hgt
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      have hne := hne_zero_of_eq heq.symm
      by_contra hle
      have hpos : 0 < (w / a).im := lt_of_le_of_ne (by linarith) hne.symm
      exact hnot (Or.inr ⟨heq.symm, hpos⟩)
    · exfalso; exact hnot (Or.inl hgt)

private lemma optimalSqrt_neg {a prod : ℂ} (ha : a ≠ 0) (hprod : prod ≠ 0) :
    optimalSqrt (-a) prod = -optimalSqrt a prod := by
  have hw : principalSqrt prod ≠ 0 := by
    intro h0
    have := principalSqrt_sq prod
    rw [h0] at this
    exact hprod (by simpa using this.symm)
  by_cases hr : IsRightChoice a (principalSqrt prod)
  · rw [optimalSqrt_eq_of_right hr,
        optimalSqrt_eq_of_not_right (by rwa [isRightChoice_neg_iff ha hw, not_not])]
  · rw [optimalSqrt_eq_of_not_right hr,
        optimalSqrt_eq_of_right ((isRightChoice_neg_iff ha hw).mpr hr), neg_neg]

private lemma agpSeq_zero (a b : ℂ) : agpSeq a b 0 = (a, b) := rfl

private lemma agoSeq_zero (a b : ℂ) : agoSeq a b 0 = (a, b) := rfl

private lemma agpSeq_succ (a b : ℂ) (n : ℕ) :
    agpSeq a b (n + 1) = agpStep (agpSeq a b n) := by
  unfold agpSeq
  exact Function.iterate_succ_apply' agpStep n (a, b)

private lemma agoSeq_succ (a b : ℂ) (n : ℕ) :
    agoSeq a b (n + 1) = agoStep (agoSeq a b n) := by
  unfold agoSeq
  exact Function.iterate_succ_apply' agoStep n (a, b)

private lemma agpSeq_add (a b : ℂ) (k n : ℕ) :
    agpSeq a b (k + n) = agpSeq (agpSeq a b k).1 (agpSeq a b k).2 n := by
  unfold agpSeq
  rw [add_comm, Function.iterate_add_apply]

private lemma agoSeq_add (a b : ℂ) (k n : ℕ) :
    agoSeq a b (k + n) = agoSeq (agoSeq a b k).1 (agoSeq a b k).2 n := by
  unfold agoSeq
  rw [add_comm, Function.iterate_add_apply]

private def Nondeg (p : ℂ × ℂ) : Prop :=
  p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2

private lemma nondeg_step {u v a' b' : ℂ} (h : Nondeg (u, v))
    (ha' : a' = (u + v) / 2) (hb' : b' ^ 2 = u * v) : Nondeg (a', b') := by
  rcases h with ⟨hu, hv, huv, huv'⟩
  have h1 : a' ≠ 0 := by
    intro h0
    rw [ha'] at h0
    have hsum : u + v = 0 := by
      have := congr_arg (· * 2) h0
      ring_nf at this ⊢
      exact this
    exact huv' (eq_neg_of_add_eq_zero_left hsum)
  have h2 : b' ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero] at hb'
    exact mul_ne_zero hu hv hb'.symm
  have hsq : (a' - b') * (a' + b') = ((u - v) / 2) ^ 2 := by
    rw [show (a' - b') * (a' + b') = a' ^ 2 - b' ^ 2 by ring, ha', hb']
    ring
  have hdiff_ne : ((u - v) / 2) ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    intro h0
    have hsub : u - v = 0 := by
      have := congr_arg (· * 2) h0
      ring_nf at this ⊢
      exact this
    exact huv (sub_eq_zero.mp hsub)
  have h3 : a' ≠ b' := by
    intro heq
    rw [heq, sub_self, zero_mul] at hsq
    exact hdiff_ne hsq.symm
  have h4 : a' ≠ -b' := by
    intro heq
    rw [heq, neg_add_cancel, mul_zero] at hsq
    exact hdiff_ne hsq.symm
  exact ⟨h1, h2, h3, h4⟩

private lemma agpSeq_nondeg {a b : ℂ} (h : Nondeg (a, b)) :
    ∀ n : ℕ, Nondeg (agpSeq a b n)
  | 0 => h
  | n + 1 => by
    rw [agpSeq_succ]
    exact nondeg_step (agpSeq_nondeg h n) rfl (principalSqrt_sq _)

private lemma agoSeq_nondeg {a b : ℂ} (h : Nondeg (a, b)) :
    ∀ n : ℕ, Nondeg (agoSeq a b n)
  | 0 => h
  | n + 1 => by
    rw [agoSeq_succ]
    exact nondeg_step (agoSeq_nondeg h n) rfl (optimalSqrt_sq _ _)

private lemma agpSeq_b_inPrincipal {a b : ℂ} (h : Nondeg (a, b)) {n : ℕ} (hn : 1 ≤ n) :
    inPrincipalHalfPlane (agpSeq a b n).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [agpSeq_succ]
  have hnd := agpSeq_nondeg h k
  exact inPrincipalHalfPlane_principalSqrt (mul_ne_zero hnd.1 hnd.2.1)

private lemma agpSeq_b_re_nonneg {a b : ℂ} {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (agpSeq a b n).2.re := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [agpSeq_succ]
  exact principalSqrt_re_nonneg _

private lemma agoStep_neg {p : ℂ × ℂ} (h : Nondeg p) :
    agoStep (-p.1, -p.2) = (-(agoStep p).1, -(agoStep p).2) := by
  unfold agoStep
  dsimp only
  have ha1 : ((-p.1) + (-p.2)) / 2 = -((p.1 + p.2) / 2) := by ring
  have hmul : (-p.1) * (-p.2) = p.1 * p.2 := by ring
  have ha'ne : (p.1 + p.2) / 2 ≠ 0 := by
    intro h0
    have hsum : p.1 + p.2 = 0 := by
      have := congr_arg (· * 2) h0
      ring_nf at this ⊢
      exact this
    exact h.2.2.2 (eq_neg_of_add_eq_zero_left hsum)
  rw [ha1, hmul, optimalSqrt_neg ha'ne (mul_ne_zero h.1 h.2.1)]

private lemma agoSeq_neg {a b : ℂ} (h : Nondeg (a, b)) :
    ∀ n : ℕ, agoSeq (-a) (-b) n = (-(agoSeq a b n).1, -(agoSeq a b n).2)
  | 0 => rfl
  | n + 1 => by
    rw [agoSeq_succ, agoSeq_succ, agoSeq_neg h n]
    exact agoStep_neg (agoSeq_nondeg h n)

private lemma agm_diff_step_half {u v a' b' : ℂ}
    (ha' : a' = (u + v) / 2) (hb' : b' ^ 2 = u * v)
    (hle : ‖a' - b'‖ ≤ ‖a' + b'‖) :
    ‖a' - b'‖ ≤ ‖u - v‖ / 2 := by
  have hid : (a' - b') * (a' + b') = ((u - v) / 2) ^ 2 := by
    rw [show (a' - b') * (a' + b') = a' ^ 2 - b' ^ 2 by ring, ha', hb']
    ring
  have hprod : ‖a' - b'‖ * ‖a' + b'‖ = (‖u - v‖ / 2) ^ 2 := by
    rw [← norm_mul, hid, norm_pow, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hsq : ‖a' - b'‖ ^ 2 ≤ (‖u - v‖ / 2) ^ 2 := by
    nlinarith [norm_nonneg (a' - b'), norm_nonneg (a' + b')]
  nlinarith [norm_nonneg (a' - b'), norm_nonneg (u - v)]

private lemma cauchySeq_of_dist_half {f : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ n : ℕ, ‖f (n + 1) - f n‖ ≤ C * (1 / 2 : ℝ) ^ n) :
    CauchySeq f := by
  have hbound : ∀ n k : ℕ,
      ‖f (n + k) - f n‖ ≤ 2 * C * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + k)) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have htri : ‖f (n + (k + 1)) - f n‖ ≤
          ‖f (n + k + 1) - f (n + k)‖ + ‖f (n + k) - f n‖ := by
        rw [show n + (k + 1) = n + k + 1 by omega]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hs := hstep (n + k)
      have hpow : (1 / 2 : ℝ) ^ (n + k + 1) = (1 / 2 : ℝ) ^ (n + k) * (1 / 2) :=
        pow_succ _ _
      rw [show n + (k + 1) = n + k + 1 by omega] at htri
      rw [show n + (k + 1) = n + k + 1 by omega, hpow]
      linarith [show 2 * C * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + k) * (1 / 2)) =
        C * (1 / 2 : ℝ) ^ (n + k) + 2 * C * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + k)) by ring]
  have hbound' : ∀ n m : ℕ, n ≤ m → ‖f m - f n‖ ≤ 2 * C * (1 / 2 : ℝ) ^ n := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (n + k) := by positivity
    nlinarith [hbound n k]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * C + 1) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hNε : 2 * C * (1 / 2 : ℝ) ^ N < ε := by
    have hlt : (1 / 2 : ℝ) ^ N * (2 * C + 1) < ε := by
      have hpos : 0 < 2 * C + 1 := by linarith
      exact (lt_div_iff₀ hpos).mp hN
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    nlinarith
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  rcases le_total n m with hnm | hmn
  · have h1 := hbound' n m hnm
    have h2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    nlinarith
  · rw [norm_sub_rev]
    have h1 := hbound' m n hmn
    have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    nlinarith

private lemma hasAGM_of_diff_half {seq : ℕ → ℂ × ℂ}
    (ha : ∀ n : ℕ, (seq (n + 1)).1 = ((seq n).1 + (seq n).2) / 2)
    (hdiff : ∀ n : ℕ, ‖(seq (n + 1)).1 - (seq (n + 1)).2‖ ≤ ‖(seq n).1 - (seq n).2‖ / 2) :
    ∃ L : ℂ, HasAGM seq L := by
  set D : ℝ := ‖(seq 0).1 - (seq 0).2‖
  have hD : ∀ n : ℕ, ‖(seq n).1 - (seq n).2‖ ≤ D * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [D]
    | succ n ih =>
      have := hdiff n
      rw [pow_succ]
      linarith
  have hstep : ∀ n : ℕ, ‖(seq (n + 1)).1 - (seq n).1‖ ≤ (D / 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hsub : (seq (n + 1)).1 - (seq n).1 = -((seq n).1 - (seq n).2) / 2 := by
      rw [ha n]; ring
    rw [hsub, norm_div, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [hD n]
  have hcauchy : CauchySeq (fun n => (seq n).1) :=
    cauchySeq_of_dist_half (by positivity) hstep
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdiff_zero : Tendsto (fun n => (seq n).1 - (seq n).2) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun n => norm_nonneg _) hD ?_
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hp.const_mul D
  have hL2 : Tendsto (fun n => (seq n).2) atTop (nhds L) := by
    have h := hL.sub hdiff_zero
    simpa using h
  exact ⟨L, hL, hL2⟩

private lemma hasAGM_shift_agp {a b : ℂ} {k : ℕ} {L : ℂ}
    (h : HasAGM (agpSeq (agpSeq a b k).1 (agpSeq a b k).2) L) :
    HasAGM (agpSeq a b) L := by
  constructor
  · have h1 : (fun n => (agpSeq a b (n + k)).1) =
        fun n => (agpSeq (agpSeq a b k).1 (agpSeq a b k).2 n).1 :=
      funext fun n => by rw [add_comm, agpSeq_add]
    exact (Filter.tendsto_add_atTop_iff_nat k).mp (by rw [h1]; exact h.1)
  · have h2 : (fun n => (agpSeq a b (n + k)).2) =
        fun n => (agpSeq (agpSeq a b k).1 (agpSeq a b k).2 n).2 :=
      funext fun n => by rw [add_comm, agpSeq_add]
    exact (Filter.tendsto_add_atTop_iff_nat k).mp (by rw [h2]; exact h.2)

private lemma hasAGM_shift_ago {a b : ℂ} {k : ℕ} {L : ℂ}
    (h : HasAGM (agoSeq (agoSeq a b k).1 (agoSeq a b k).2) L) :
    HasAGM (agoSeq a b) L := by
  constructor
  · have h1 : (fun n => (agoSeq a b (n + k)).1) =
        fun n => (agoSeq (agoSeq a b k).1 (agoSeq a b k).2 n).1 :=
      funext fun n => by rw [add_comm, agoSeq_add]
    exact (Filter.tendsto_add_atTop_iff_nat k).mp (by rw [h1]; exact h.1)
  · have h2 : (fun n => (agoSeq a b (n + k)).2) =
        fun n => (agoSeq (agoSeq a b k).1 (agoSeq a b k).2 n).2 :=
      funext fun n => by rw [add_comm, agoSeq_add]
    exact (Filter.tendsto_add_atTop_iff_nat k).mp (by rw [h2]; exact h.2)

private lemma hasAGM_ago_neg {a b : ℂ} (hnd : Nondeg (a, b)) {L : ℂ}
    (h : HasAGM (agoSeq (-a) (-b)) L) : HasAGM (agoSeq a b) (-L) := by
  have heq : ∀ n : ℕ, agoSeq a b n = (-(agoSeq (-a) (-b) n).1, -(agoSeq (-a) (-b) n).2) := by
    intro n
    rw [agoSeq_neg hnd n]
    simp
  constructor
  · have h1 : (fun n => (agoSeq a b n).1) = fun n => -(agoSeq (-a) (-b) n).1 :=
      funext fun n => congr_arg Prod.fst (heq n)
    rw [h1]; exact h.1.neg
  · have h2 : (fun n => (agoSeq a b n).2) = fun n => -(agoSeq (-a) (-b) n).2 :=
      funext fun n => congr_arg Prod.snd (heq n)
    rw [h2]; exact h.2.neg

private lemma sqrt_re_sq_ge {u v w : ℂ} (hsq : w ^ 2 = u * v) :
    u.re * v.re ≤ w.re ^ 2 := by
  have h2 := two_re_sq w
  rw [hsq, Complex.mul_re] at h2
  have hn : ‖w‖ ^ 2 = ‖u‖ * ‖v‖ := by rw [← norm_pow, hsq, norm_mul]
  have hcs : u.re * v.re + u.im * v.im ≤ ‖u‖ * ‖v‖ := by
    have hdiff : (‖u‖ * ‖v‖) ^ 2 - (u.re * v.re + u.im * v.im) ^ 2 =
        (u.re * v.im - u.im * v.re) ^ 2 := by
      rw [mul_pow, norm_sq_eq, norm_sq_eq]; ring
    nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (u.re * v.im - u.im * v.re)]
  linarith

private lemma right_half_plane_step {u v : ℂ} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (hpos : 0 < u.re ∨ 0 < v.re) :
    let a' := (u + v) / 2
    let w := principalSqrt (u * v)
    0 < a'.re ∧ 0 < w.re ∧ IsRightChoice a' w ∧
      ‖a' - w‖ ≤ ‖u - v‖ / 2 := by
  dsimp only
  set a' := (u + v) / 2
  set w := principalSqrt (u * v)
  have hsq : w ^ 2 = u * v := principalSqrt_sq (u * v)
  have ha'_re : 0 < a'.re := by
    rw [show a' = (u + v) / 2 from rfl, div_two_re, Complex.add_re]
    rcases hpos with h | h <;> linarith
  have hw_nn : 0 ≤ w.re := principalSqrt_re_nonneg (u * v)
  have hge := sqrt_re_sq_ge hsq
  have hw_re : 0 < w.re := by
    refine lt_of_le_of_ne hw_nn (fun h0 => ?_)
    have h2 := two_re_sq w
    rw [hsq, Complex.mul_re, ← h0] at h2
    have hn : ‖w‖ ^ 2 = ‖u‖ * ‖v‖ := by rw [← norm_pow, hsq, norm_mul]
    have hprod0 : u.re * v.re = 0 := by
      have : u.re * v.re ≤ 0 := by rw [← h0] at hge; linarith
      nlinarith
    have heq_cs : ‖u‖ * ‖v‖ = u.re * v.re + u.im * v.im := by linarith
    have hdet : (u.re * v.im - u.im * v.re) ^ 2 = 0 := by
      have hdiff : (‖u‖ * ‖v‖) ^ 2 - (u.re * v.re + u.im * v.im) ^ 2 =
          (u.re * v.im - u.im * v.re) ^ 2 := by
        rw [mul_pow, norm_sq_eq, norm_sq_eq]; ring
      rw [heq_cs] at hdiff; linarith
    have hdet0 : u.re * v.im - u.im * v.re = 0 := sq_eq_zero_iff.mp hdet
    rcases mul_eq_zero.mp hprod0 with hur | hvr
    · have hvp : 0 < v.re := hpos.resolve_left (by linarith)
      have hui : u.im ≠ 0 := by
        intro hi; exact hu0 (Complex.ext hur hi)
      rw [hur, zero_mul, zero_sub, neg_eq_zero] at hdet0
      exact mul_ne_zero hui hvp.ne' hdet0
    · have hup : 0 < u.re := hpos.resolve_right (by linarith)
      have hvi : v.im ≠ 0 := by
        intro hi; exact hv0 (Complex.ext hvr hi)
      rw [hvr, mul_zero, sub_zero] at hdet0
      exact mul_ne_zero hup.ne' hvi hdet0
  have hid_u : 2 * w.re * (u.re * w.re + u.im * w.im) = u.re * ‖w‖ ^ 2 + v.re * ‖u‖ ^ 2 := by
    have hre : w.re ^ 2 - w.im ^ 2 = u.re * v.re - u.im * v.im := by
      have := congr_arg Complex.re hsq
      simp [sq, Complex.mul_re] at this; nlinarith
    have him : 2 * w.re * w.im = u.re * v.im + u.im * v.re := by
      have := congr_arg Complex.im hsq
      simp [sq, Complex.mul_im] at this; linarith
    rw [norm_sq_eq, norm_sq_eq]
    linear_combination u.re * hre + u.im * him
  have hid_v : 2 * w.re * (v.re * w.re + v.im * w.im) = v.re * ‖w‖ ^ 2 + u.re * ‖v‖ ^ 2 := by
    have hre : w.re ^ 2 - w.im ^ 2 = v.re * u.re - v.im * u.im := by
      have := congr_arg Complex.re hsq
      simp [sq, Complex.mul_re] at this; nlinarith
    have him : 2 * w.re * w.im = v.re * u.im + v.im * u.re := by
      have := congr_arg Complex.im hsq
      simp [sq, Complex.mul_im] at this; linarith
    rw [norm_sq_eq, norm_sq_eq]
    linear_combination v.re * hre + v.im * him
  have hinner : 0 < a'.re * w.re + a'.im * w.im := by
    have ha_re : a'.re = (u.re + v.re) / 2 := by
      rw [show a' = (u + v) / 2 from rfl, div_two_re, Complex.add_re]
    have ha_im : a'.im = (u.im + v.im) / 2 := by
      rw [show a' = (u + v) / 2 from rfl, div_two_im, Complex.add_im]
    have hsum_pos : 0 < (u.re + v.re) * ‖w‖ ^ 2 + v.re * ‖u‖ ^ 2 + u.re * ‖v‖ ^ 2 := by
      have hnu : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      have hnv : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      have hnw : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
      rcases hpos with h | h <;> nlinarith
    rw [ha_re, ha_im]
    nlinarith
  have hlt : ‖a' - w‖ < ‖a' + w‖ := norm_lt_of_inner_pos hinner
  exact ⟨ha'_re, hw_re, Or.inl hlt, agm_diff_step_half rfl hsq hlt.le⟩

private lemma agp_and_ago_of_open_right {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ∃ L : ℂ, 0 < L.re ∧ HasAGM (agpSeq u v) L ∧
      (∀ n : ℕ, agoSeq u v n = agpSeq u v n) ∧
      (∀ n : ℕ, min u.re v.re ≤ (agpSeq u v n).1.re ∧ min u.re v.re ≤ (agpSeq u v n).2.re) := by
  set m := min u.re v.re
  have hm : 0 < m := lt_min hu hv
  have hinv : ∀ n : ℕ,
      m ≤ (agpSeq u v n).1.re ∧ m ≤ (agpSeq u v n).2.re ∧
      agoSeq u v n = agpSeq u v n := by
    intro n
    induction n with
    | zero => exact ⟨min_le_left _ _, min_le_right _ _, rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, heq⟩ := ih
      set p := agpSeq u v n
      have hp1 : 0 < p.1.re := lt_of_lt_of_le hm h1
      have hp2 : 0 < p.2.re := lt_of_lt_of_le hm h2
      have hp1ne : p.1 ≠ 0 := by intro h0; simp [h0] at hp1
      have hp2ne : p.2 ≠ 0 := by intro h0; simp [h0] at hp2
      have hs := right_half_plane_step hp1ne hp2ne hp1.le hp2.le (Or.inl hp1)
      have ha1 : m ≤ ((p.1 + p.2) / 2).re := by
        rw [div_two_re, Complex.add_re]; linarith
      have hb1 : m ≤ (principalSqrt (p.1 * p.2)).re := by
        have hge := sqrt_re_sq_ge (principalSqrt_sq (p.1 * p.2))
        have : m ^ 2 ≤ (principalSqrt (p.1 * p.2)).re ^ 2 := by nlinarith
        nlinarith [hs.2.1]
      have hstep_eq : agoStep p = agpStep p := by
        dsimp [agoStep, agpStep]
        rw [optimalSqrt_eq_of_right hs.2.2.1]
      rw [agpSeq_succ, agoSeq_succ, heq, hstep_eq]
      exact ⟨ha1, hb1, rfl⟩
  have hdiff : ∀ n : ℕ,
      ‖(agpSeq u v (n + 1)).1 - (agpSeq u v (n + 1)).2‖ ≤
      ‖(agpSeq u v n).1 - (agpSeq u v n).2‖ / 2 := by
    intro n
    rw [agpSeq_succ]
    set p := agpSeq u v n
    have hp1 : 0 < p.1.re := lt_of_lt_of_le hm (hinv n).1
    have hp2 : 0 < p.2.re := lt_of_lt_of_le hm (hinv n).2.1
    have hp1ne : p.1 ≠ 0 := by intro h0; simp [h0] at hp1
    have hp2ne : p.2 ≠ 0 := by intro h0; simp [h0] at hp2
    exact (right_half_plane_step hp1ne hp2ne hp1.le hp2.le (Or.inl hp1)).2.2.2
  obtain ⟨L, hL⟩ := hasAGM_of_diff_half (fun n => by rw [agpSeq_succ]; rfl) hdiff
  have hLre : m ≤ L.re :=
    ge_of_tendsto ((Complex.continuous_re.tendsto L).comp hL.1)
      (Eventually.of_forall fun n => (hinv n).1)
  exact ⟨L, lt_of_lt_of_le hm hLre, hL, fun n => (hinv n).2.2,
    fun n => ⟨(hinv n).1, (hinv n).2.1⟩⟩

private lemma agp_and_ago_of_closed_right {u v : ℂ} (hnd : Nondeg (u, v))
    (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (hpos : 0 < u.re ∨ 0 < v.re) :
    ∃ L : ℂ, 0 < L.re ∧ HasAGM (agpSeq u v) L ∧
      (∀ n : ℕ, agoSeq u v n = agpSeq u v n) ∧
      (∀ n : ℕ, 1 ≤ n → 0 < (agpSeq u v n).1.re ∧ 0 < (agpSeq u v n).2.re) := by
  have hs := right_half_plane_step hnd.1 hnd.2.1 hu hv hpos
  have hstep1 : agoSeq u v 1 = agpSeq u v 1 := by
    rw [agoSeq_succ, agpSeq_succ, agoSeq_zero, agpSeq_zero]
    dsimp [agoStep, agpStep]
    rw [optimalSqrt_eq_of_right hs.2.2.1]
  have h1re : 0 < (agpSeq u v 1).1.re := hs.1
  have h2re : 0 < (agpSeq u v 1).2.re := hs.2.1
  obtain ⟨L, hLre, hL, heq, hbound⟩ := agp_and_ago_of_open_right h1re h2re
  refine ⟨L, hLre, hasAGM_shift_agp (k := 1) hL, ?_, ?_⟩
  · intro n
    cases n with
    | zero => rfl
    | succ k =>
      rw [show k + 1 = 1 + k by omega, agoSeq_add, agpSeq_add, hstep1]
      exact heq k
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [agpSeq_add]
    have hm : 0 < min (agpSeq u v 1).1.re (agpSeq u v 1).2.re := lt_min h1re h2re
    exact ⟨lt_of_lt_of_le hm (hbound k).1, lt_of_lt_of_le hm (hbound k).2⟩

private lemma pos_imag_step {u v : ℂ} (hur : u.re = 0) (hvr : v.re = 0)
    (hui : 0 < u.im) (hvi : 0 < v.im) :
    let a' := (u + v) / 2
    let w := principalSqrt (u * v)
    a'.re = 0 ∧ w.re = 0 ∧ min u.im v.im ≤ a'.im ∧ min u.im v.im ≤ w.im ∧
      IsRightChoice a' w ∧ ‖a' - w‖ ≤ ‖u - v‖ / 2 := by
  dsimp only
  set a' := (u + v) / 2
  set w := principalSqrt (u * v)
  have hprod : u * v = -(((u.im * v.im : ℝ)) : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re, hur, hvr]
    · simp [Complex.mul_im, hur, hvr]
  have hwr_wi : w.re = 0 ∧ w.im = Real.sqrt (u.im * v.im) := by
    rw [show w = principalSqrt (u * v) from rfl, hprod]
    exact principalSqrt_ofReal_neg (mul_pos hui hvi)
  have ha'_re : a'.re = 0 := by
    rw [show a' = (u + v) / 2 from rfl, div_two_re, Complex.add_re, hur, hvr]; ring
  have ha'_im : a'.im = (u.im + v.im) / 2 := by
    rw [show a' = (u + v) / 2 from rfl, div_two_im, Complex.add_im]
  have hm_a : min u.im v.im ≤ a'.im := by
    rw [ha'_im]; linarith [min_le_left u.im v.im, min_le_right u.im v.im]
  have hm_b : min u.im v.im ≤ w.im := by
    rw [hwr_wi.2]
    have h1 : min u.im v.im ≤ u.im := min_le_left _ _
    have h2 : min u.im v.im ≤ v.im := min_le_right _ _
    have h3 : 0 < min u.im v.im := lt_min hui hvi
    have hsq : (min u.im v.im) ^ 2 ≤ (Real.sqrt (u.im * v.im)) ^ 2 := by
      rw [Real.sq_sqrt (mul_pos hui hvi).le]; nlinarith
    nlinarith [Real.sqrt_nonneg (u.im * v.im)]
  have hinner : 0 < a'.re * w.re + a'.im * w.im := by
    have hpos : 0 < min u.im v.im := lt_min hui hvi
    rw [ha'_re, hwr_wi.1]; nlinarith
  have hlt : ‖a' - w‖ < ‖a' + w‖ := norm_lt_of_inner_pos hinner
  exact ⟨ha'_re, hwr_wi.1, hm_a, hm_b, Or.inl hlt,
    agm_diff_step_half rfl (principalSqrt_sq (u * v)) hlt.le⟩

private lemma agp_and_ago_of_pos_imag {u v : ℂ} (hur : u.re = 0) (hvr : v.re = 0)
    (hui : 0 < u.im) (hvi : 0 < v.im) :
    ∃ L : ℂ, L.re = 0 ∧ 0 < L.im ∧ HasAGM (agpSeq u v) L ∧
      (∀ n : ℕ, agoSeq u v n = agpSeq u v n) ∧
      (∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agpSeq u v n).2) := by
  set m := min u.im v.im
  have hm : 0 < m := lt_min hui hvi
  have hinv : ∀ n : ℕ,
      (agpSeq u v n).1.re = 0 ∧ (agpSeq u v n).2.re = 0 ∧
      m ≤ (agpSeq u v n).1.im ∧ m ≤ (agpSeq u v n).2.im ∧
      agoSeq u v n = agpSeq u v n := by
    intro n
    induction n with
    | zero => exact ⟨hur, hvr, min_le_left _ _, min_le_right _ _, rfl⟩
    | succ n ih =>
      obtain ⟨h1r, h2r, h1i, h2i, heq⟩ := ih
      set p := agpSeq u v n
      have hs := pos_imag_step h1r h2r (lt_of_lt_of_le hm h1i) (lt_of_lt_of_le hm h2i)
      have hstep_eq : agoStep p = agpStep p := by
        dsimp [agoStep, agpStep]; rw [optimalSqrt_eq_of_right hs.2.2.2.2.1]
      rw [agpSeq_succ, agoSeq_succ, heq, hstep_eq]
      exact ⟨hs.1, hs.2.1, le_trans (le_min h1i h2i) hs.2.2.1,
        le_trans (le_min h1i h2i) hs.2.2.2.1, rfl⟩
  have hdiff : ∀ n : ℕ,
      ‖(agpSeq u v (n + 1)).1 - (agpSeq u v (n + 1)).2‖ ≤
      ‖(agpSeq u v n).1 - (agpSeq u v n).2‖ / 2 := by
    intro n
    rw [agpSeq_succ]
    set p := agpSeq u v n
    obtain ⟨h1r, h2r, h1i, h2i, _⟩ := hinv n
    exact (pos_imag_step h1r h2r (lt_of_lt_of_le hm h1i) (lt_of_lt_of_le hm h2i)).2.2.2.2.2
  obtain ⟨L, hL⟩ := hasAGM_of_diff_half (fun n => by rw [agpSeq_succ]; rfl) hdiff
  have hLre : L.re = 0 := by
    have ht1 : Tendsto (fun n => (agpSeq u v n).1.re) atTop (nhds L.re) :=
      (Complex.continuous_re.tendsto L).comp hL.1
    have ht2 : Tendsto (fun n => (agpSeq u v n).1.re) atTop (nhds 0) := by
      have h0 : (fun n => (agpSeq u v n).1.re) = fun _ => (0 : ℝ) :=
        funext fun n => (hinv n).1
      rw [h0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  have hLim : m ≤ L.im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto L).comp hL.1)
      (Eventually.of_forall fun n => (hinv n).2.2.1)
  refine ⟨L, hLre, lt_of_lt_of_le hm hLim, hL, fun n => (hinv n).2.2.2.2, ?_⟩
  intro n _
  right
  exact ⟨(hinv n).2.1, lt_of_lt_of_le hm (hinv n).2.2.2.1⟩

private lemma opp_imag_neg_sum {a b : ℂ} (hnd : Nondeg (a, b))
    (har : a.re = 0) (hbr : b.re = 0) (hneg : a.im * b.im < 0) (hsum : a.im + b.im < 0) :
    ∃ L : ℂ, 0 < L.re ∧ HasAGM (agpSeq a b) L ∧
      (∀ n : ℕ, agoSeq a b n = agpSeq a b n) ∧
      (∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2) := by
  set a1 := (a + b) / 2
  set w := principalSqrt (a * b)
  have hprod : a * b = ((-(a.im * b.im) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re, har, hbr]
    · simp [Complex.mul_im, har, hbr]
  have hw : w.re = Real.sqrt (-(a.im * b.im)) ∧ w.im = 0 := by
    rw [show w = principalSqrt (a * b) from rfl, hprod]
    exact principalSqrt_ofReal_pos (by linarith)
  have hw_pos : 0 < w.re := by rw [hw.1]; exact Real.sqrt_pos.mpr (by linarith)
  have ha1_re : a1.re = 0 := by
    rw [show a1 = (a + b) / 2 from rfl, div_two_re, Complex.add_re, har, hbr]; ring
  have ha1_im : a1.im = (a.im + b.im) / 2 := by
    rw [show a1 = (a + b) / 2 from rfl, div_two_im, Complex.add_im]
  have ha1_im_neg : a1.im < 0 := by linarith
  have hnorm_eq : ‖a1 - w‖ = ‖a1 + w‖ := by
    have hsq : ‖a1 - w‖ ^ 2 = ‖a1 + w‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          ha1_re, hw.2]
      ring
    nlinarith [norm_nonneg (a1 - w), norm_nonneg (a1 + w)]
  have hdiv_pos : 0 < (w / a1).im := by
    rw [div_pure_imag_im w a1 hw.2 ha1_re ha1_im_neg.ne]
    exact div_pos_of_neg_of_neg (by linarith) ha1_im_neg
  have hstep1 : agoSeq a b 1 = agpSeq a b 1 := by
    rw [agoSeq_succ, agpSeq_succ, agoSeq_zero, agpSeq_zero]
    dsimp [agoStep, agpStep]
    rw [optimalSqrt_eq_of_right (Or.inr ⟨hnorm_eq, hdiv_pos⟩)]
  have hnd1 : Nondeg (agpSeq a b 1) := agpSeq_nondeg hnd 1
  obtain ⟨L, hLre, hL, heq, hpos_n⟩ :=
    agp_and_ago_of_closed_right hnd1
      (by change 0 ≤ a1.re; linarith [ha1_re])
      hw_pos.le (Or.inr hw_pos)
  refine ⟨L, hLre, hasAGM_shift_agp (k := 1) hL, ?_, ?_⟩
  · intro n
    cases n with
    | zero => rfl
    | succ k =>
      rw [show k + 1 = 1 + k by omega, agoSeq_add, agpSeq_add, hstep1]
      exact heq k
  · intro n hn
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        rw [hstep1]
        exact Or.inl hw_pos
      | succ j =>
        rw [show j + 1 + 1 = 1 + (j + 1) by omega, agoSeq_add, hstep1]
        have hpos_j := (hpos_n (j + 1) (by omega)).2
        have heq_j := heq (j + 1)
        exact Or.inl (by
          rw [show agoSeq (agpSeq a b 1).1 (agpSeq a b 1).2 (j + 1) =
              agpSeq (((a, b).1 + (a, b).2) / 2) (principalSqrt ((a, b).1 * (a, b).2)) (j + 1)
              from heq_j]
          exact hpos_j)

private lemma not_inPrincipal_of_re_neg {z : ℂ} (h : z.re < 0) :
    ¬ inPrincipalHalfPlane z := by
  rintro (hp | ⟨hz, _⟩) <;> linarith

private lemma opp_imag_pos_sum {a b : ℂ} (hnd : Nondeg (a, b))
    (har : a.re = 0) (hbr : b.re = 0) (hneg : a.im * b.im < 0) (hsum : 0 < a.im + b.im) :
    ∃ Lp Lo : ℂ, Lp ≠ 0 ∧ Lo ≠ 0 ∧
      HasAGM (agpSeq a b) Lp ∧ HasAGM (agoSeq a b) Lo ∧
      (Lp = Lo ↔
        inPrincipalHalfPlane (agoSeq a b 1).2 ∧
          inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2) ∧
      (Lp = Lo ↔ ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2) := by
  have hnd_neg : Nondeg (-a, -b) :=
    ⟨neg_ne_zero.mpr hnd.1, neg_ne_zero.mpr hnd.2.1,
     fun h => hnd.2.2.1 (neg_injective h),
     fun h => hnd.2.2.2 (by rw [← neg_inj]; simpa using h)⟩
  obtain ⟨L', hL're, hL'p, heq', _⟩ :=
    opp_imag_neg_sum hnd_neg (by simp [har]) (by simp [hbr])
      (by simp; linarith) (by simp; linarith)
  have hL'o : HasAGM (agoSeq (-a) (-b)) L' :=
    ⟨by simpa only [heq'] using hL'p.1, by simpa only [heq'] using hL'p.2⟩
  have hLo : HasAGM (agoSeq a b) (-L') := hasAGM_ago_neg hnd hL'o
  have hLo_re : (-L').re < 0 := by simp; linarith
  have hLo_ne : -L' ≠ 0 := fun h0 => by simp [h0] at hLo_re
  set a1 := (a + b) / 2
  set w := principalSqrt (a * b)
  have hprod : a * b = ((-(a.im * b.im) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re, har, hbr]
    · simp [Complex.mul_im, har, hbr]
  have hw : w.re = Real.sqrt (-(a.im * b.im)) ∧ w.im = 0 := by
    rw [show w = principalSqrt (a * b) from rfl, hprod]
    exact principalSqrt_ofReal_pos (by linarith)
  have hw_pos : 0 < w.re := by rw [hw.1]; exact Real.sqrt_pos.mpr (by linarith)
  have ha1_re : a1.re = 0 := by
    rw [show a1 = (a + b) / 2 from rfl, div_two_re, Complex.add_re, har, hbr]; ring
  have ha1_im_pos : 0 < a1.im := by
    rw [show a1 = (a + b) / 2 from rfl, div_two_im, Complex.add_im]; linarith
  have hnot_right : ¬ IsRightChoice a1 w := by
    have hnorm_eq : ‖a1 - w‖ = ‖a1 + w‖ := by
      have hsq : ‖a1 - w‖ ^ 2 = ‖a1 + w‖ ^ 2 := by
        rw [norm_sq_eq, norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            ha1_re, hw.2]
        ring
      nlinarith [norm_nonneg (a1 - w), norm_nonneg (a1 + w)]
    have hdiv_neg : (w / a1).im < 0 := by
      rw [div_pure_imag_im w a1 hw.2 ha1_re ha1_im_pos.ne']
      exact div_neg_of_neg_of_pos (by linarith) ha1_im_pos
    rintro (hlt | ⟨_, him⟩) <;> linarith
  have hb1_neg : ¬ inPrincipalHalfPlane (agoSeq a b 1).2 := by
    apply not_inPrincipal_of_re_neg
    rw [agoSeq_succ, agoSeq_zero]
    dsimp [agoStep]
    rw [optimalSqrt_eq_of_not_right hnot_right, Complex.neg_re]
    linarith
  obtain ⟨Lp, hLpre, hLp1, _, _⟩ :=
    agp_and_ago_of_closed_right (agpSeq_nondeg hnd 1)
      (by change 0 ≤ a1.re; linarith [ha1_re])
      (by change 0 ≤ w.re; exact hw_pos.le)
      (Or.inr (by change 0 < w.re; exact hw_pos))
  have hLp : HasAGM (agpSeq a b) Lp := hasAGM_shift_agp (k := 1) hLp1
  have hLp_ne : Lp ≠ 0 := fun h0 => by simp [h0] at hLpre
  have hne : Lp ≠ -L' := fun h => by rw [h] at hLpre; linarith
  refine ⟨Lp, -L', hLp_ne, hLo_ne, hLp, hLo, ?_, ?_⟩
  · exact ⟨fun h => absurd h hne, fun ⟨h1, _⟩ => absurd h1 hb1_neg⟩
  · exact ⟨fun h => absurd h hne, fun hall => absurd (hall 1 (by omega)) hb1_neg⟩

private lemma neg_imag_H1 {a b : ℂ} (hnd : Nondeg (a, b))
    (har : a.re = 0) (hbr : b.re = 0) (han : a.im < 0) (hbn : b.im < 0) :
    ∃ Lp Lo : ℂ, Lp ≠ 0 ∧ Lo ≠ 0 ∧
      HasAGM (agpSeq a b) Lp ∧ HasAGM (agoSeq a b) Lo ∧
      (Lp = Lo ↔
        inPrincipalHalfPlane (agoSeq a b 1).2 ∧
          inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2) ∧
      (Lp = Lo ↔ ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2) := by
  obtain ⟨L', hL're, hL'im, hL'p, heq', _⟩ :=
    agp_and_ago_of_pos_imag (u := -a) (v := -b) (by simp [har]) (by simp [hbr])
      (by simp [han]) (by simp [hbn])
  have hL'o : HasAGM (agoSeq (-a) (-b)) L' :=
    ⟨by simpa only [heq'] using hL'p.1, by simpa only [heq'] using hL'p.2⟩
  have hLo : HasAGM (agoSeq a b) (-L') := hasAGM_ago_neg hnd hL'o
  have hLo_re : (-L').re = 0 := by simp [hL're]
  have hLo_im : (-L').im < 0 := by simp; linarith
  have hLo_ne : -L' ≠ 0 := fun h0 => by simp [h0] at hLo_im
  have hb1_neg : ¬ inPrincipalHalfPlane (agoSeq a b 1).2 := by
    have h1 := agoSeq_neg hnd 1
    have hp1 : (agoSeq (-a) (-b) 1).2.re = 0 ∧ 0 < (agoSeq (-a) (-b) 1).2.im := by
      rw [heq' 1, agpSeq_succ, agpSeq_zero]
      dsimp [agpStep]
      have hprod : (-a) * (-b) = -(((a.im * b.im : ℝ)) : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re, har, hbr]
        · simp [Complex.mul_im, har, hbr]
      rw [hprod]
      have hsq := principalSqrt_ofReal_neg (mul_pos_of_neg_of_neg han hbn)
      exact ⟨hsq.1, by rw [hsq.2]; exact Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg han hbn)⟩
    have hre0 : (agoSeq a b 1).2.re = 0 := by
      have := congr_arg (fun p => p.2.re) h1
      simp at this; linarith [hp1.1]
    have himn : (agoSeq a b 1).2.im < 0 := by
      have := congr_arg (fun p => p.2.im) h1
      simp at this; linarith [hp1.2]
    rintro (hp | ⟨_, hi⟩) <;> linarith
  have hstep1 : (agpSeq a b 1).1.re = 0 ∧ (agpSeq a b 1).1.im < 0 ∧
      (agpSeq a b 1).2.re = 0 ∧ 0 < (agpSeq a b 1).2.im := by
    rw [agpSeq_succ, agpSeq_zero]; dsimp [agpStep]
    have hprod : a * b = -(((a.im * b.im : ℝ)) : ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re, har, hbr]
      · simp [Complex.mul_im, har, hbr]
    rw [hprod]
    have hsq := principalSqrt_ofReal_neg (mul_pos_of_neg_of_neg han hbn)
    refine ⟨by rw [div_two_re, Complex.add_re, har, hbr]; ring,
      by rw [div_two_im, Complex.add_im]; linarith,
      hsq.1, by rw [hsq.2]; exact Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg han hbn)⟩
  have hstep2 : (agpSeq a b 2).1.re = 0 ∧ 0 < (agpSeq a b 2).2.re := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, agpSeq_succ]; dsimp [agpStep]
    set p := agpSeq a b 1
    have hprod : p.1 * p.2 = ((-(p.1.im * p.2.im) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re, hstep1.1, hstep1.2.2.1]
      · simp [Complex.mul_im, hstep1.1, hstep1.2.2.1]
    rw [hprod]
    have hpos_p : 0 < -(p.1.im * p.2.im) := by nlinarith [hstep1.2.1, hstep1.2.2.2]
    have hsq := principalSqrt_ofReal_pos hpos_p
    exact ⟨by rw [div_two_re, Complex.add_re, hstep1.1, hstep1.2.2.1]; ring,
      by rw [hsq.1]; exact Real.sqrt_pos.mpr hpos_p⟩
  obtain ⟨Lp, hLpre, hLp2, _, _⟩ :=
    agp_and_ago_of_closed_right (agpSeq_nondeg hnd 2)
      hstep2.1.ge hstep2.2.le (Or.inr hstep2.2)
  have hLp : HasAGM (agpSeq a b) Lp := hasAGM_shift_agp (k := 2) hLp2
  have hLp_ne : Lp ≠ 0 := fun h0 => by simp [h0] at hLpre
  have hne : Lp ≠ -L' := fun h => by rw [h] at hLpre; linarith
  refine ⟨Lp, -L', hLp_ne, hLo_ne, hLp, hLo, ?_, ?_⟩
  · exact ⟨fun h => absurd h hne, fun ⟨h1, _⟩ => absurd h1 hb1_neg⟩
  · exact ⟨fun h => absurd h hne, fun hall => absurd (hall 1 (by omega)) hb1_neg⟩

private lemma imag_H1 {a b : ℂ} (hnd : Nondeg (a, b)) (har : a.re = 0) (hbr : b.re = 0) :
    ∃ Lp Lo : ℂ, Lp ≠ 0 ∧ Lo ≠ 0 ∧
      HasAGM (agpSeq a b) Lp ∧ HasAGM (agoSeq a b) Lo ∧
      (Lp = Lo ↔
        inPrincipalHalfPlane (agoSeq a b 1).2 ∧
          inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2) ∧
      (Lp = Lo ↔ ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2) := by
  have hai_ne : a.im ≠ 0 := fun hi => hnd.1 (Complex.ext har hi)
  have hbi_ne : b.im ≠ 0 := fun hi => hnd.2.1 (Complex.ext hbr hi)
  have hsum_ne : a.im + b.im ≠ 0 := by
    intro hs
    apply hnd.2.2.2
    apply Complex.ext
    · simp [har, hbr]
    · simp; linarith
  by_cases ha_pos : 0 < a.im
  · by_cases hb_pos : 0 < b.im
    · obtain ⟨L, _, hLim, hL, heq, hhp⟩ := agp_and_ago_of_pos_imag har hbr ha_pos hb_pos
      have hLne : L ≠ 0 := fun h0 => by simp [h0] at hLim
      have hLo : HasAGM (agoSeq a b) L :=
        ⟨by simpa only [heq] using hL.1, by simpa only [heq] using hL.2⟩
      refine ⟨L, L, hLne, hLne, hL, hLo, ?_, ?_⟩
      · exact ⟨fun _ => ⟨by rw [heq]; exact hhp 1 (by omega),
          by rw [heq]; exact hhp (firstCrossing a b + 1) (by omega)⟩, fun _ => rfl⟩
      · exact ⟨fun _ n hn => by rw [heq]; exact hhp n hn, fun _ => rfl⟩
    · have hb_neg : b.im < 0 := lt_of_le_of_ne (by linarith) hbi_ne
      rcases lt_or_gt_of_ne hsum_ne with hsum_neg | hsum_pos
      · obtain ⟨L, hLre, hL, heq, hhp⟩ :=
          opp_imag_neg_sum hnd har hbr (mul_neg_of_pos_of_neg ha_pos hb_neg) hsum_neg
        have hLne : L ≠ 0 := fun h0 => by simp [h0] at hLre
        have hLo : HasAGM (agoSeq a b) L :=
          ⟨by simpa only [heq] using hL.1, by simpa only [heq] using hL.2⟩
        refine ⟨L, L, hLne, hLne, hL, hLo, ?_, ?_⟩
        · exact ⟨fun _ => ⟨hhp 1 (by omega), hhp (firstCrossing a b + 1) (by omega)⟩,
            fun _ => rfl⟩
        · exact ⟨fun _ n hn => hhp n hn, fun _ => rfl⟩
      · exact opp_imag_pos_sum hnd har hbr (mul_neg_of_pos_of_neg ha_pos hb_neg) hsum_pos
  · have ha_neg : a.im < 0 := lt_of_le_of_ne (by linarith) hai_ne
    by_cases hb_pos : 0 < b.im
    · rcases lt_or_gt_of_ne hsum_ne with hsum_neg | hsum_pos
      · obtain ⟨L, hLre, hL, heq, hhp⟩ :=
          opp_imag_neg_sum hnd har hbr (mul_neg_of_neg_of_pos ha_neg hb_pos) hsum_neg
        have hLne : L ≠ 0 := fun h0 => by simp [h0] at hLre
        have hLo : HasAGM (agoSeq a b) L :=
          ⟨by simpa only [heq] using hL.1, by simpa only [heq] using hL.2⟩
        refine ⟨L, L, hLne, hLne, hL, hLo, ?_, ?_⟩
        · exact ⟨fun _ => ⟨hhp 1 (by omega), hhp (firstCrossing a b + 1) (by omega)⟩,
            fun _ => rfl⟩
        · exact ⟨fun _ n hn => hhp n hn, fun _ => rfl⟩
      · exact opp_imag_pos_sum hnd har hbr (mul_neg_of_neg_of_pos ha_neg hb_pos) hsum_pos
    · have hb_neg : b.im < 0 := lt_of_le_of_ne (by linarith) hbi_ne
      exact neg_imag_H1 hnd har hbr ha_neg hb_neg

private lemma im_sq_ge_of_left {u v w : ℂ} (hsq : w ^ 2 = u * v)
    (hu : u.re < 0) (hv : 0 ≤ v.re) (him : 0 ≤ u.im * v.im) :
    u.im * v.im ≤ w.im ^ 2 := by
  have h2 := two_im_sq w
  rw [hsq, Complex.mul_re] at h2
  have hn : ‖w‖ ^ 2 = ‖u‖ * ‖v‖ := by rw [← norm_pow, hsq, norm_mul]
  have hnorm_ge : u.im * v.im ≤ ‖u‖ * ‖v‖ := by
    have hsq_ge : (u.im * v.im) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, mul_pow, norm_sq_eq, norm_sq_eq]
      nlinarith [sq_nonneg u.re, sq_nonneg v.re, sq_nonneg u.im, sq_nonneg v.im]
    nlinarith [norm_nonneg u, norm_nonneg v]
  have hxy : 0 ≤ -(u.re * v.re) := by nlinarith
  linarith

private lemma re_sq_ge_of_im_mul_nonpos {u v w : ℂ} (hsq : w ^ 2 = u * v)
    (_him : u.im * v.im ≤ 0) :
    -(u.im * v.im) ≤ w.re ^ 2 := by
  have h2 := two_re_sq w
  rw [hsq, Complex.mul_re] at h2
  have hn : ‖w‖ ^ 2 = ‖u‖ * ‖v‖ := by rw [← norm_pow, hsq, norm_mul]
  have hcs : -(u.re * v.re + u.im * v.im) ≤ ‖u‖ * ‖v‖ := by
    have hdiff : (‖u‖ * ‖v‖) ^ 2 - (u.re * v.re + u.im * v.im) ^ 2 =
        (u.re * v.im - u.im * v.re) ^ 2 := by
      rw [mul_pow, norm_sq_eq, norm_sq_eq]; ring
    nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (u.re * v.im - u.im * v.re)]
  linarith

private lemma agp_of_always_left {a b : ℂ} (hnd : Nondeg (a, b))
    (hall : ∀ n : ℕ, 1 ≤ n → (agpSeq a b n).1.re < 0) :
    ∃ Lp : ℂ, Lp ≠ 0 ∧ 0 ≤ Lp.re ∧ HasAGM (agpSeq a b) Lp := by
  let x : ℕ → ℝ := fun n => -(agpSeq a b n).1.re
  let y : ℕ → ℝ := fun n => (agpSeq a b n).2.re
  have hx_pos : ∀ n : ℕ, 1 ≤ n → 0 < x n := fun n hn => by
    simp only [x]; linarith [hall n hn]
  have hy_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ y n := fun n hn => agpSeq_b_re_nonneg hn
  have hx_succ : ∀ n : ℕ, x (n + 1) = (x n - y n) / 2 := fun n => by
    simp only [x, y, agpSeq_succ]
    dsimp [agpStep]
    rw [div_two_re, Complex.add_re]
    ring
  have hy_lt_x : ∀ n : ℕ, 1 ≤ n → y n < x n := fun n hn => by
    have := hx_pos (n + 1) (by omega)
    rw [hx_succ] at this
    linarith
  have hx_half : ∀ n : ℕ, 1 ≤ n → x (n + 1) ≤ x n / 2 := fun n hn => by
    rw [hx_succ]; linarith [hy_nn n hn]
  have hx_mono : ∀ n m : ℕ, 1 ≤ n → n ≤ m → x m ≤ x n := by
    intro n m hn hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    clear hnm
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hx_half (n + k) (by omega)
      have hpos := hx_pos (n + k) (by omega)
      rw [show n + (k + 1) = n + k + 1 by omega]
      linarith [ih]
  have hnorm_a_ge : ∀ n : ℕ, 1 ≤ n → x n ≤ ‖(agpSeq a b n).1‖ := fun n hn => by
    have hsq : x n ^ 2 ≤ ‖(agpSeq a b n).1‖ ^ 2 := by
      rw [norm_sq_eq]; simp only [x]; nlinarith [sq_nonneg (agpSeq a b n).1.im]
    nlinarith [hx_pos n hn, norm_nonneg (agpSeq a b n).1]
  have hnorm_b_pos : ∀ n : ℕ, 0 < ‖(agpSeq a b n).2‖ := fun n =>
    norm_pos_iff.mpr (agpSeq_nondeg hnd n).2.1
  have hb_sq : ∀ n : ℕ, (agpSeq a b (n + 1)).2 ^ 2 = (agpSeq a b n).1 * (agpSeq a b n).2 :=
    fun n => by rw [agpSeq_succ]; exact principalSqrt_sq _
  -- Step 1: exists m ≥ 1 with 3 * x m ≤ ‖b_m‖
  have hex_large : ∃ m : ℕ, 1 ≤ m ∧ 3 * x m ≤ ‖(agpSeq a b m).2‖ := by
    by_contra hnone
    have hlt3 : ∀ n : ℕ, 1 ≤ n → ‖(agpSeq a b n).2‖ < 3 * x n := fun n hn =>
      lt_of_not_ge (fun hge => hnone ⟨n, hn, hge⟩)
    let r : ℕ → ℝ := fun n => ‖(agpSeq a b (n + 1)).2‖ / x (n + 1)
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n =>
      div_pos (hnorm_b_pos (n + 1)) (hx_pos (n + 1) (by omega))
    have hr_lt3 : ∀ n : ℕ, r n < 3 := fun n =>
      (div_lt_iff₀ (hx_pos (n + 1) (by omega))).mpr (hlt3 (n + 1) (by omega))
    have hr_quad : ∀ n : ℕ, 4 * r n ≤ r (n + 1) ^ 2 := fun n => by
      have hxp : 0 < x (n + 1) := hx_pos (n + 1) (by omega)
      have hx2p : 0 < x (n + 2) := hx_pos (n + 2) (by omega)
      have hxh : x (n + 2) ≤ x (n + 1) / 2 := hx_half (n + 1) (by omega)
      have hbn : ‖(agpSeq a b (n + 2)).2‖ ^ 2 =
          ‖(agpSeq a b (n + 1)).1‖ * ‖(agpSeq a b (n + 1)).2‖ := by
        rw [← norm_pow, hb_sq (n + 1), norm_mul]
      have ha_ge := hnorm_a_ge (n + 1) (by omega)
      have hnum : x (n + 1) * ‖(agpSeq a b (n + 1)).2‖ ≤ ‖(agpSeq a b (n + 2)).2‖ ^ 2 := by
        rw [hbn]; nlinarith [hnorm_b_pos (n + 1)]
      have hden : x (n + 2) ^ 2 ≤ x (n + 1) ^ 2 / 4 := by nlinarith
      simp only [r, div_pow]
      rw [mul_div_assoc', div_le_div_iff₀ hxp (sq_pos_of_pos hx2p)]
      nlinarith
    have hr_lin : ∀ n : ℕ, (4 / 3 : ℝ) * r n ≤ r (n + 1) := fun n => by
      have h94 : r n < 9 / 4 := by
        by_contra hge
        have hsq9 : 9 ≤ r (n + 1) ^ 2 := by linarith [hr_quad n]
        have := hr_lt3 (n + 1)
        nlinarith [hr_pos (n + 1)]
      have hsq : ((4 / 3 : ℝ) * r n) ^ 2 ≤ r (n + 1) ^ 2 := by
        nlinarith [hr_pos n, hr_quad n]
      nlinarith [hr_pos n, hr_pos (n + 1)]
    have hr_pow : ∀ n : ℕ, (4 / 3 : ℝ) ^ n * r 0 ≤ r n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc (4 / 3 : ℝ) ^ (n + 1) * r 0
            = (4 / 3 : ℝ) * ((4 / 3 : ℝ) ^ n * r 0) := by ring
          _ ≤ (4 / 3 : ℝ) * r n := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ r (n + 1) := hr_lin n
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (3 / r 0) (by norm_num : (1 : ℝ) < 4 / 3)
    have hgt3 : 3 < (4 / 3 : ℝ) ^ n * r 0 := (div_lt_iff₀ (hr_pos 0)).mp hn
    linarith [hr_pow n, hr_lt3 n]
  obtain ⟨m, hm1, hbm⟩ := hex_large
  -- Step 2: Claim A contrapositive gives same sign of im at m
  have him_prod_pos : 0 < (agpSeq a b m).1.im * (agpSeq a b m).2.im := by
    by_contra hle
    have him_le : (agpSeq a b m).1.im * (agpSeq a b m).2.im ≤ 0 := le_of_not_gt hle
    have h2 := two_re_sq (agpSeq a b (m + 1)).2
    rw [hb_sq m, Complex.mul_re] at h2
    have hn : ‖(agpSeq a b (m + 1)).2‖ ^ 2 = ‖(agpSeq a b m).1‖ * ‖(agpSeq a b m).2‖ := by
      rw [← norm_pow, hb_sq m, norm_mul]
    have hlow : x m * ‖(agpSeq a b m).2‖ - x m ^ 2 ≤ 2 * y (m + 1) ^ 2 := by
      have ha_ge := hnorm_a_ge m hm1
      have hy_lt := hy_lt_x m hm1
      have hy_ge := hy_nn m hm1
      have hx_gt := hx_pos m hm1
      simp only [x, y] at ha_ge hy_lt hy_ge hx_gt ⊢
      nlinarith [hnorm_b_pos m]
    have hhigh : 2 * y (m + 1) ^ 2 < x m ^ 2 / 2 := by
      have hy1 := hy_lt_x (m + 1) (by omega)
      have hxh := hx_half m hm1
      have hynn := hy_nn (m + 1) (by omega)
      nlinarith
    nlinarith [hx_pos m hm1]
  -- Step 3: Claim B and C give lower bounds on |a_m.im| and |b_m.im|
  let s : ℝ := if 0 < (agpSeq a b m).1.im then 1 else -1
  have hs_sq : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
  have hsam_pos : 0 < s * (agpSeq a b m).1.im := by
    simp only [s]; split_ifs with h
    · linarith
    · have hne : (agpSeq a b m).1.im ≠ 0 := fun h0 => by rw [h0, zero_mul] at him_prod_pos; linarith
      linarith [lt_of_le_of_ne (le_of_not_gt h) hne]
  have hsbm_pos : 0 < s * (agpSeq a b m).2.im := by
    have : (s * (agpSeq a b m).1.im) * (s * (agpSeq a b m).2.im) =
        (agpSeq a b m).1.im * (agpSeq a b m).2.im := by
      calc (s * (agpSeq a b m).1.im) * (s * (agpSeq a b m).2.im)
          = (s * s) * ((agpSeq a b m).1.im * (agpSeq a b m).2.im) := by ring
        _ = (agpSeq a b m).1.im * (agpSeq a b m).2.im := by rw [hs_sq, one_mul]
    nlinarith
  have hsam_ge : x m / 2 ≤ s * (agpSeq a b m).1.im := by
    by_contra hlt
    have hlt' : s * (agpSeq a b m).1.im < x m / 2 := lt_of_not_ge hlt
    have h2 := two_re_sq (agpSeq a b (m + 1)).2
    rw [hb_sq m, Complex.mul_re] at h2
    have hn : ‖(agpSeq a b (m + 1)).2‖ ^ 2 = ‖(agpSeq a b m).1‖ * ‖(agpSeq a b m).2‖ := by
      rw [← norm_pow, hb_sq m, norm_mul]
    have hsb_le : s * (agpSeq a b m).2.im ≤ ‖(agpSeq a b m).2‖ := by
      have hsq : (s * (agpSeq a b m).2.im) ^ 2 ≤ ‖(agpSeq a b m).2‖ ^ 2 := by
        rw [mul_pow, sq s, hs_sq, one_mul, norm_sq_eq]
        nlinarith [sq_nonneg (agpSeq a b m).2.re]
      nlinarith [norm_nonneg (agpSeq a b m).2]
    have hprod_eq : (s * (agpSeq a b m).1.im) * (s * (agpSeq a b m).2.im) =
        (agpSeq a b m).1.im * (agpSeq a b m).2.im := by
      calc (s * (agpSeq a b m).1.im) * (s * (agpSeq a b m).2.im)
          = (s * s) * ((agpSeq a b m).1.im * (agpSeq a b m).2.im) := by ring
        _ = (agpSeq a b m).1.im * (agpSeq a b m).2.im := by rw [hs_sq, one_mul]
    have hlow : x m ^ 2 / 2 ≤ 2 * y (m + 1) ^ 2 := by
      have ha_ge := hnorm_a_ge m hm1
      have hy_lt := hy_lt_x m hm1
      have hprod_le : (agpSeq a b m).1.im * (agpSeq a b m).2.im ≤
          (x m / 2) * ‖(agpSeq a b m).2‖ := by
        rw [← hprod_eq]; nlinarith
      simp only [x, y] at ha_ge hy_lt hprod_le hbm ⊢
      nlinarith [hnorm_b_pos m, hx_pos m hm1]
    have hhigh : 2 * y (m + 1) ^ 2 < x m ^ 2 / 2 := by
      have hy1 := hy_lt_x (m + 1) (by omega)
      have hxh := hx_half m hm1
      have hynn := hy_nn (m + 1) (by omega)
      nlinarith
    linarith
  have hsbm_gt : 2 * x m < s * (agpSeq a b m).2.im := by
    have hsq : (2 * x m) ^ 2 < (s * (agpSeq a b m).2.im) ^ 2 := by
      rw [mul_pow s, sq s, hs_sq, one_mul]
      have hnsq := norm_sq_eq (agpSeq a b m).2
      have hylt := hy_lt_x m hm1
      have hynn := hy_nn m hm1
      simp only [y] at hylt hynn
      nlinarith only [hbm, hnsq, hylt, hynn, hx_pos m hm1]
    nlinarith only [hsq, hx_pos m hm1, hsbm_pos]
  -- Step 4: at m + 1, both s * im > x m
  have ha1_gt : x m < s * (agpSeq a b (m + 1)).1.im := by
    rw [agpSeq_succ]; dsimp [agpStep]
    rw [div_two_im, Complex.add_im]
    linarith only [hsam_ge, hsbm_gt, hx_pos m hm1]
  have hb1_gt : x m < s * (agpSeq a b (m + 1)).2.im := by
    have him_ge := im_sq_ge_of_left (hb_sq m) (hall m hm1) (hy_nn m hm1) him_prod_pos.le
    have habs : x m < |(agpSeq a b (m + 1)).2.im| := by
      have hsq : x m ^ 2 < (agpSeq a b (m + 1)).2.im ^ 2 := by
        have hprod_eq : (s * (agpSeq a b m).1.im) * (s * (agpSeq a b m).2.im) =
            (agpSeq a b m).1.im * (agpSeq a b m).2.im := by
          calc (s * (agpSeq a b m).1.im) * (s * (agpSeq a b m).2.im)
              = (s * s) * ((agpSeq a b m).1.im * (agpSeq a b m).2.im) := by ring
            _ = (agpSeq a b m).1.im * (agpSeq a b m).2.im := by rw [hs_sq, one_mul]
        nlinarith only [him_ge, hprod_eq, hsam_ge, hsbm_gt, hx_pos m hm1]
      rw [← sq_abs (agpSeq a b (m + 1)).2.im] at hsq
      nlinarith only [hsq, hx_pos m hm1, abs_nonneg (agpSeq a b (m + 1)).2.im]
    by_contra hle
    have hneg : s * (agpSeq a b (m + 1)).2.im < -x m := by
      have hsq : x m ^ 2 < (s * (agpSeq a b (m + 1)).2.im) ^ 2 := by
        rw [mul_pow s, sq s, hs_sq, one_mul, ← sq_abs (agpSeq a b (m + 1)).2.im]
        nlinarith only [habs, hx_pos m hm1, abs_nonneg (agpSeq a b (m + 1)).2.im]
      nlinarith only [hsq, hle, hx_pos m hm1]
    have him_neg : (agpSeq a b (m + 1)).1.im * (agpSeq a b (m + 1)).2.im < -(x m ^ 2) := by
      have hprod_eq : (s * (agpSeq a b (m + 1)).1.im) * (s * (agpSeq a b (m + 1)).2.im) =
          (agpSeq a b (m + 1)).1.im * (agpSeq a b (m + 1)).2.im := by
        calc (s * (agpSeq a b (m + 1)).1.im) * (s * (agpSeq a b (m + 1)).2.im)
            = (s * s) * ((agpSeq a b (m + 1)).1.im * (agpSeq a b (m + 1)).2.im) := by ring
          _ = (agpSeq a b (m + 1)).1.im * (agpSeq a b (m + 1)).2.im := by rw [hs_sq, one_mul]
      rw [← hprod_eq]
      nlinarith only [ha1_gt, hneg, hx_pos m hm1]
    have him_nonpos : (agpSeq a b (m + 1)).1.im * (agpSeq a b (m + 1)).2.im ≤ 0 := by
      linarith only [him_neg, sq_nonneg (x m)]
    have hre_ge := re_sq_ge_of_im_mul_nonpos (hb_sq (m + 1)) him_nonpos
    have hylt := hy_lt_x (m + 2) (by omega)
    have hynn := hy_nn (m + 2) (by omega)
    have hxm_ge := hx_mono m (m + 2) hm1 (by omega)
    have hysq : y (m + 2) ^ 2 ≤ x m ^ 2 := by
      nlinarith only [hylt, hynn, hxm_ge, hx_pos m hm1]
    change -((agpSeq a b (m + 1)).1.im * (agpSeq a b (m + 1)).2.im) ≤ y (m + 2) ^ 2 at hre_ge
    linarith only [hre_ge, him_neg, hysq]
  -- Step 5: persistence of μ ≤ s * im for all k = m + 1 + j
  set μ : ℝ := min (s * (agpSeq a b (m + 1)).1.im) (s * (agpSeq a b (m + 1)).2.im)
  have hμ_gt : x m < μ := lt_min ha1_gt hb1_gt
  have hμ_pos : 0 < μ := lt_trans (hx_pos m hm1) hμ_gt
  have hpersist : ∀ j : ℕ,
      μ ≤ s * (agpSeq a b (m + 1 + j)).1.im ∧ μ ≤ s * (agpSeq a b (m + 1 + j)).2.im := by
    intro j
    induction j with
    | zero => exact ⟨min_le_left _ _, min_le_right _ _⟩
    | succ j ih =>
      let k := m + 1 + j
      have hk1 : 1 ≤ k := by dsimp only [k]; omega
      have ha_next : μ ≤ s * (agpSeq a b (k + 1)).1.im := by
        rw [agpSeq_succ]; dsimp [agpStep]
        rw [div_two_im, Complex.add_im]
        linarith only [ih.1, ih.2]
      have hprod_eq : (s * (agpSeq a b k).1.im) * (s * (agpSeq a b k).2.im) =
          (agpSeq a b k).1.im * (agpSeq a b k).2.im := by
        calc (s * (agpSeq a b k).1.im) * (s * (agpSeq a b k).2.im)
            = (s * s) * ((agpSeq a b k).1.im * (agpSeq a b k).2.im) := by ring
          _ = (agpSeq a b k).1.im * (agpSeq a b k).2.im := by rw [hs_sq, one_mul]
      have him_nn : 0 ≤ (agpSeq a b k).1.im * (agpSeq a b k).2.im := by
        rw [← hprod_eq]; nlinarith only [ih.1, ih.2, hμ_pos]
      have him_ge := im_sq_ge_of_left (hb_sq k) (hall k hk1) (hy_nn k hk1) him_nn
      have hμ_sq : μ ^ 2 ≤ (s * (agpSeq a b (k + 1)).2.im) ^ 2 := by
        rw [mul_pow s, sq s, hs_sq, one_mul]
        rw [← hprod_eq] at him_ge
        nlinarith only [him_ge, ih.1, ih.2, hμ_pos]
      have hb_next : μ ≤ s * (agpSeq a b (k + 1)).2.im := by
        by_contra hlt
        have hlt' : s * (agpSeq a b (k + 1)).2.im < μ := lt_of_not_ge hlt
        have hneg : s * (agpSeq a b (k + 1)).2.im ≤ -μ := by
          nlinarith only [hμ_sq, hlt', hμ_pos]
        have hprod_eq1 : (s * (agpSeq a b (k + 1)).1.im) * (s * (agpSeq a b (k + 1)).2.im) =
            (agpSeq a b (k + 1)).1.im * (agpSeq a b (k + 1)).2.im := by
          calc (s * (agpSeq a b (k + 1)).1.im) * (s * (agpSeq a b (k + 1)).2.im)
              = (s * s) * ((agpSeq a b (k + 1)).1.im * (agpSeq a b (k + 1)).2.im) := by ring
            _ = (agpSeq a b (k + 1)).1.im * (agpSeq a b (k + 1)).2.im := by rw [hs_sq, one_mul]
        have him_neg : (agpSeq a b (k + 1)).1.im * (agpSeq a b (k + 1)).2.im ≤ -(μ ^ 2) := by
          rw [← hprod_eq1]; nlinarith only [ha_next, hneg, hμ_pos]
        have him_nonpos : (agpSeq a b (k + 1)).1.im * (agpSeq a b (k + 1)).2.im ≤ 0 := by
          linarith only [him_neg, sq_nonneg μ]
        have hre_ge := re_sq_ge_of_im_mul_nonpos (hb_sq (k + 1)) him_nonpos
        have hylt := hy_lt_x (k + 2) (by omega)
        have hynn := hy_nn (k + 2) (by omega)
        have hxm_ge := hx_mono m (k + 2) hm1 (by omega)
        have hyk2 : y (k + 2) < μ := lt_trans hylt (lt_of_le_of_lt hxm_ge hμ_gt)
        have hysq : y (k + 2) ^ 2 < μ ^ 2 := by nlinarith only [hynn, hyk2, hμ_pos]
        change -((agpSeq a b (k + 1)).1.im * (agpSeq a b (k + 1)).2.im) ≤ y (k + 2) ^ 2 at hre_ge
        linarith only [hre_ge, him_neg, hysq]
      have hidx : m + 1 + (j + 1) = k + 1 := by dsimp only [k]; omega
      rw [hidx]
      exact ⟨ha_next, hb_next⟩
  -- Step 6: geometric convergence of shifted sequence
  let seq : ℕ → ℂ × ℂ := fun j => agpSeq a b (m + 1 + j)
  have hdiff : ∀ j : ℕ, ‖(seq (j + 1)).1 - (seq (j + 1)).2‖ ≤ ‖(seq j).1 - (seq j).2‖ / 2 := by
    intro j
    have hp := hpersist (j + 1)
    set k := m + 1 + (j + 1)
    have hxm_ge := hx_mono m k hm1 (by omega)
    have hylt := hy_lt_x k (by omega)
    have hynn := hy_nn k (by omega)
    have hprod_eq : (s * (agpSeq a b k).1.im) * (s * (agpSeq a b k).2.im) =
        (agpSeq a b k).1.im * (agpSeq a b k).2.im := by
      calc (s * (agpSeq a b k).1.im) * (s * (agpSeq a b k).2.im)
          = (s * s) * ((agpSeq a b k).1.im * (agpSeq a b k).2.im) := by ring
        _ = (agpSeq a b k).1.im * (agpSeq a b k).2.im := by rw [hs_sq, one_mul]
    have hinner : 0 < (agpSeq a b k).1.re * (agpSeq a b k).2.re +
        (agpSeq a b k).1.im * (agpSeq a b k).2.im := by
      rw [← hprod_eq]
      simp only [x, y] at hxm_ge hylt hynn hμ_gt
      have hxk_lt : -(agpSeq a b k).1.re < μ := lt_of_le_of_lt hxm_ge hμ_gt
      have hyk_lt : (agpSeq a b k).2.re < μ := lt_trans hylt hxk_lt
      nlinarith [hp.1, hp.2, hμ_pos]
    have hlt := norm_lt_of_inner_pos hinner
    have ha_eq : (seq (j + 1)).1 = ((seq j).1 + (seq j).2) / 2 := by
      simp only [seq, show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega, agpSeq_succ]; rfl
    have hb_eq : (seq (j + 1)).2 ^ 2 = (seq j).1 * (seq j).2 := by
      simp only [seq, show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega]; exact hb_sq _
    exact agm_diff_step_half ha_eq hb_eq hlt.le
  obtain ⟨Lp, hLp_shift⟩ := hasAGM_of_diff_half
    (fun j => by simp only [seq, show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega, agpSeq_succ]; rfl)
    hdiff
  have hLp : HasAGM (agpSeq a b) Lp := by
    constructor
    · have h1 : (fun j => (agpSeq a b (j + (m + 1))).1) = fun j => (seq j).1 :=
        funext fun j => by simp only [seq, add_comm j (m + 1)]
      exact (Filter.tendsto_add_atTop_iff_nat (m + 1)).mp (by rw [h1]; exact hLp_shift.1)
    · have h2 : (fun j => (agpSeq a b (j + (m + 1))).2) = fun j => (seq j).2 :=
        funext fun j => by simp only [seq, add_comm j (m + 1)]
      exact (Filter.tendsto_add_atTop_iff_nat (m + 1)).mp (by rw [h2]; exact hLp_shift.2)
  have hμ_le : μ ≤ s * Lp.im :=
    ge_of_tendsto ((continuous_const.mul Complex.continuous_im).tendsto Lp |>.comp hLp_shift.1)
      (Eventually.of_forall fun j => (hpersist j).1)
  have hLp_ne : Lp ≠ 0 := fun h0 => by simp [h0] at hμ_le; linarith
  have hLp_re_nn : 0 ≤ Lp.re :=
    ge_of_tendsto ((Complex.continuous_re.tendsto Lp).comp hLp_shift.2)
      (Eventually.of_forall fun j => hy_nn (m + 1 + j) (by omega))
  exact ⟨Lp, hLp_ne, hLp_re_nn, hLp⟩

private lemma agp_exists_of_nonpos {a b : ℂ} (hnd : Nondeg (a, b)) :
    ∃ Lp : ℂ, Lp ≠ 0 ∧ 0 ≤ Lp.re ∧ HasAGM (agpSeq a b) Lp := by
  by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ 0 ≤ (agpSeq a b k).1.re
  · obtain ⟨k, hk1, hre⟩ := hex
    set u := (agpSeq a b k).1
    set v := (agpSeq a b k).2
    have hnd_k : Nondeg (u, v) := agpSeq_nondeg hnd k
    have hv_hp : inPrincipalHalfPlane v := agpSeq_b_inPrincipal hnd hk1
    have hv_nn : 0 ≤ v.re := agpSeq_b_re_nonneg hk1
    by_cases hpos : 0 < u.re ∨ 0 < v.re
    · obtain ⟨Lp, hLpre, hLp, _, _⟩ := agp_and_ago_of_closed_right hnd_k hre hv_nn hpos
      exact ⟨Lp, fun h0 => by simp [h0] at hLpre, hLpre.le, hasAGM_shift_agp (k := k) hLp⟩
    · have hur : u.re = 0 := by linarith [(not_or.mp hpos).1]
      have hvr : v.re = 0 := by linarith [(not_or.mp hpos).2]
      have hvi : 0 < v.im := by
        rcases hv_hp with hp | ⟨_, hi⟩
        · linarith
        · exact hi
      have hui_ne : u.im ≠ 0 := fun hi => hnd_k.1 (Complex.ext hur hi)
      by_cases hui : 0 < u.im
      · obtain ⟨Lp, hLpre, hLpim, hLp, _, _⟩ := agp_and_ago_of_pos_imag hur hvr hui hvi
        exact ⟨Lp, fun h0 => by simp [h0] at hLpim, by linarith, hasAGM_shift_agp (k := k) hLp⟩
      · have hui_neg : u.im < 0 := lt_of_le_of_ne (le_of_not_gt hui) hui_ne
        have hstep1 : (agpSeq u v 1).1.re = 0 ∧ 0 < (agpSeq u v 1).2.re := by
          rw [agpSeq_succ, agpSeq_zero]; dsimp [agpStep]
          have hprod : u * v = ((-(u.im * v.im) : ℝ) : ℂ) := by
            apply Complex.ext
            · simp [Complex.mul_re, hur, hvr]
            · simp [Complex.mul_im, hur, hvr]
          rw [hprod]
          have hpos_p : 0 < -(u.im * v.im) := by nlinarith
          have hsq := principalSqrt_ofReal_pos hpos_p
          exact ⟨by rw [div_two_re, Complex.add_re, hur, hvr]; ring,
            by rw [hsq.1]; exact Real.sqrt_pos.mpr hpos_p⟩
        obtain ⟨Lp, hLpre, hLp1, _, _⟩ :=
          agp_and_ago_of_closed_right (agpSeq_nondeg hnd_k 1)
            hstep1.1.ge hstep1.2.le (Or.inr hstep1.2)
        have hLp_k : HasAGM (agpSeq u v) Lp := hasAGM_shift_agp (k := 1) hLp1
        exact ⟨Lp, fun h0 => by simp [h0] at hLpre, hLpre.le, hasAGM_shift_agp (k := k) hLp_k⟩
  · have hall : ∀ n : ℕ, 1 ≤ n → (agpSeq a b n).1.re < 0 := fun n hn =>
      lt_of_not_ge (fun hge => hex ⟨n, hn, hge⟩)
    exact agp_of_always_left hnd hall

end OMA.Proof_mo_386363_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_386363_R1_H2_R1.H1 := by
  intro a b ha hb hab hab' har hbr
  have hnd : OMA.Proof_mo_386363_R1_H2_R1_H1.Nondeg (a, b) := ⟨ha, hb, hab, hab'⟩
  by_cases h0 : a.re = 0 ∧ b.re = 0
  · exact OMA.Proof_mo_386363_R1_H2_R1_H1.imag_H1 hnd h0.1 h0.2
  · have hpos_neg : 0 < (-a).re ∨ 0 < (-b).re := by
      simp only [Complex.neg_re]
      by_contra hnot
      have ha0 : a.re = 0 := by linarith [(not_or.mp hnot).1]
      have hb0 : b.re = 0 := by linarith [(not_or.mp hnot).2]
      exact h0 ⟨ha0, hb0⟩
    have hnd_neg : OMA.Proof_mo_386363_R1_H2_R1_H1.Nondeg (-a, -b) :=
      ⟨neg_ne_zero.mpr ha, neg_ne_zero.mpr hb,
       fun h => hab (neg_injective h),
       fun h => hab' (by rw [← neg_inj]; simpa using h)⟩
    obtain ⟨L', hL're, hL'p, heq', hpos'⟩ :=
      OMA.Proof_mo_386363_R1_H2_R1_H1.agp_and_ago_of_closed_right hnd_neg
        (by simp; linarith) (by simp; linarith) hpos_neg
    have hL'o : HasAGM (agoSeq (-a) (-b)) L' :=
      ⟨by simpa only [heq'] using hL'p.1, by simpa only [heq'] using hL'p.2⟩
    have hLo : HasAGM (agoSeq a b) (-L') :=
      OMA.Proof_mo_386363_R1_H2_R1_H1.hasAGM_ago_neg hnd hL'o
    have hLo_re : (-L').re < 0 := by simp; linarith
    have hLo_ne : -L' ≠ 0 := fun h => by simp [h] at hLo_re
    have hb1_neg : ¬ inPrincipalHalfPlane (agoSeq a b 1).2 := by
      apply OMA.Proof_mo_386363_R1_H2_R1_H1.not_inPrincipal_of_re_neg
      have hneg1 := OMA.Proof_mo_386363_R1_H2_R1_H1.agoSeq_neg hnd 1
      have hre1 : (agoSeq (-a) (-b) 1).2.re = (agpSeq (-a) (-b) 1).2.re := by rw [heq' 1]
      have hpos1 : 0 < (agpSeq (-a) (-b) 1).2.re := (hpos' 1 (by omega)).2
      have hval := congr_arg (fun p => p.2.re) hneg1
      simp at hval
      linarith
    obtain ⟨Lp, hLp_ne, hLp_re_nn, hLp⟩ :=
      OMA.Proof_mo_386363_R1_H2_R1_H1.agp_exists_of_nonpos hnd
    have hne : Lp ≠ -L' := fun h => by rw [h] at hLp_re_nn; linarith
    refine ⟨Lp, -L', hLp_ne, hLo_ne, hLp, hLo, ?_, ?_⟩
    · exact ⟨fun h => absurd h hne, fun ⟨h1, _⟩ => absurd h1 hb1_neg⟩
    · exact ⟨fun h => absurd h hne, fun hall => absurd (hall 1 (by omega)) hb1_neg⟩
