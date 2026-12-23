import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H1.R1.H1.R1.H2 (lower bound on abs h_n(q) when
the critical values lie on the unit circle with diameter d below 2/9).

Let b = (1 - 1/n)/2 and H = sqrt(-Gamma(-1/n) / Gamma(b)^2). Given a monic polynomial q of
degree n >= 28 whose critical values lie on the unit circle with diameter d < 2/9 attained at
a pair u, v, the midpoint m = (u + v)/2 has norm c = sqrt(1 - (d/2)^2), and every critical
value of q lies in the closed disk of center m and radius delta = d/2.
- H1 (lem:affine-second-coefficient): if q(z) = m + delta * Q(delta^(-1/n) * z) with delta > 0
  and both q, Q monic of degree n >= 28, then the contour integral for h_n(q) equals
  2 pi i b m + delta times the contour integral for h_n(Q).
- H2 (lem:exterior-parseval and cor:universal-length-bound): if Q is monic of degree n >= 28
  and every critical value of Q has norm at most 1, then abs h_n(Q) <= H.

The main theorem proves the disk containment for all critical values, handles d > 0 via
Q(z) = delta^(-1) * (q(delta^(1/n) * z) - m), and handles d = 0 by showing q = (X - C z0)^n + C m
and applying H1 and H2 to Q_eps(z) = (z - z0 / eps^(1/n))^n for arbitrarily small eps > 0.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1

open Polynomial MeasureTheory Set

private lemma midpoint_norm_and_ball {u v : ℂ} {d : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u - v‖ = d) (hd : d < 2 / 9) :
    ‖(u + v) / 2‖ = Real.sqrt (1 - (d / 2) ^ 2) ∧
    ∀ w : ℂ, ‖w‖ = 1 → ‖w - u‖ ≤ d → ‖w - v‖ ≤ d → ‖w - (u + v) / 2‖ ≤ d / 2 := by
  have hd0 : 0 ≤ d := huv ▸ norm_nonneg _
  set m : ℂ := (u + v) / 2
  have hu2 : u.re * u.re + u.im * u.im = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linarith
  have hv2 : v.re * v.re + v.im * v.im = 1 := by
    have h := congrArg (· ^ 2) hv
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linarith
  have huv2 : (u.re - v.re) * (u.re - v.re) + (u.im - v.im) * (u.im - v.im) = d ^ 2 := by
    have h := congrArg (· ^ 2) huv
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simpa [Complex.sub_re, Complex.sub_im] using h
  have hm_sq : ‖m‖ ^ 2 = 1 - (d / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [m, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
    nlinarith only [hu2, hv2, huv2]
  have hm_norm : ‖m‖ = Real.sqrt (1 - (d / 2) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg m), hm_sq]
  refine ⟨hm_norm, ?_⟩
  intro w hw hwu hwv
  set c : ℝ := ‖m‖
  have hc_pos : 0 < c := by
    have h1 : 0 < 1 - (d / 2) ^ 2 := by nlinarith only [hd0, hd]
    rw [show c = Real.sqrt (1 - (d / 2) ^ 2) from hm_norm]
    exact Real.sqrt_pos.mpr h1
  set ω : ℂ := m / (c : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    simp only [ω, norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    exact div_self hc_pos.ne'
  have hω_conj_norm : ‖starRingEnd ℂ ω‖ = 1 := by
    simpa using hω_norm
  have hm_rot : m * starRingEnd ℂ ω = (c : ℂ) := by
    have hmul : ω * starRingEnd ℂ ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
      simp
    have hmc : m = (c : ℂ) * ω := by
      simp only [ω]
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      field_simp [hc0]
    rw [hmc, mul_assoc, hmul, mul_one]
  set u' : ℂ := u * starRingEnd ℂ ω
  set v' : ℂ := v * starRingEnd ℂ ω
  set w' : ℂ := w * starRingEnd ℂ ω
  have hu'_norm : ‖u'‖ = 1 := by simp [u', hu, hω_norm]
  have hv'_norm : ‖v'‖ = 1 := by simp [v', hv, hω_norm]
  have hw'_norm : ‖w'‖ = 1 := by simp [w', hw, hω_norm]
  have huv'_sum : u' + v' = 2 * (c : ℂ) := by
    have h1 : u' + v' = (u + v) * starRingEnd ℂ ω := by ring
    have h2 : u + v = 2 * m := by simp only [m]; ring
    rw [h1, h2, mul_assoc, hm_rot]
  have hu'_sq : u'.re ^ 2 + u'.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu'_norm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linarith
  have hv'_sq : v'.re ^ 2 + v'.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hv'_norm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linarith
  have hw'_sq : w'.re ^ 2 + w'.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hw'_norm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linarith
  have hre_sum : u'.re + v'.re = 2 * c := by
    have h := congrArg Complex.re huv'_sum
    simpa [Complex.add_re, Complex.mul_re] using h
  have him_sum : u'.im + v'.im = 0 := by
    have h := congrArg Complex.im huv'_sum
    simpa [Complex.add_im, Complex.mul_im] using h
  have hv'_im : v'.im = -u'.im := by linarith
  have hre_sq : u'.re ^ 2 = v'.re ^ 2 := by
    have h1 : v'.im ^ 2 = u'.im ^ 2 := by rw [hv'_im]; ring
    linarith [hu'_sq, hv'_sq, h1]
  have hre_diff : (u'.re - v'.re) * (2 * c) = 0 := by
    calc (u'.re - v'.re) * (2 * c) = (u'.re - v'.re) * (u'.re + v'.re) := by rw [hre_sum]
      _ = u'.re ^ 2 - v'.re ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hre_sq
  have hu'_eq_v' : u'.re = v'.re :=
    sub_eq_zero.mp ((mul_eq_zero.mp hre_diff).resolve_right (by linarith))
  have hu'_re : u'.re = c := by linarith
  have hv'_re : v'.re = c := by linarith
  have hu'_im_sq : u'.im ^ 2 = (d / 2) ^ 2 := by
    have h1 : u'.re ^ 2 = c ^ 2 := by rw [hu'_re]
    linarith [hu'_sq, hm_sq, h1]
  have hwu' : ‖w' - u'‖ ≤ d := by
    have : w' - u' = (w - u) * starRingEnd ℂ ω := by ring
    rw [this, norm_mul, hω_conj_norm, mul_one]
    exact hwu
  have hwv' : ‖w' - v'‖ ≤ d := by
    have : w' - v' = (w - v) * starRingEnd ℂ ω := by ring
    rw [this, norm_mul, hω_conj_norm, mul_one]
    exact hwv
  have hwu'_sq : (w'.re - c) ^ 2 + (w'.im - u'.im) ^ 2 ≤ d ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) hd0).mpr hwu'
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, hu'_re] at h
    nlinarith only [h]
  have hwv'_sq : (w'.re - c) ^ 2 + (w'.im + u'.im) ^ 2 ≤ d ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) hd0).mpr hwv'
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, hv'_re, hv'_im, sub_neg_eq_add] at h
    nlinarith only [h]
  have h_abs_prod : 2 - 2 * w'.re * c + 2 * (|w'.im| * |u'.im|) ≤ d ^ 2 := by
    rw [← abs_mul]
    have hc_u : c ^ 2 + u'.im ^ 2 = 1 := by
      have h1 : u'.re ^ 2 = c ^ 2 := by rw [hu'_re]
      linarith [hu'_sq, h1]
    rcases le_or_gt 0 (w'.im * u'.im) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      nlinarith only [hw'_sq, hc_u, hwv'_sq]
    · rw [abs_of_neg hneg]
      nlinarith only [hw'_sq, hc_u, hwu'_sq]
  have habs_u'_im : |u'.im| = d / 2 := by
    rw [← Real.sqrt_sq_eq_abs, hu'_im_sq, Real.sqrt_sq (by linarith)]
  have hw'_re_ge : c ≤ w'.re := by
    by_contra hlt
    push Not at hlt
    rcases le_or_gt 0 w'.re with hnonneg | hneg
    · have h1 : w'.re ^ 2 < c ^ 2 := by nlinarith only [hlt, hnonneg, hc_pos]
      have h2 : (d / 2) ^ 2 < w'.im ^ 2 := by linarith [hw'_sq, hm_sq, h1]
      have h3 : d / 2 < |w'.im| := by
        rw [← Real.sqrt_sq_eq_abs]
        calc d / 2 = Real.sqrt ((d / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ < Real.sqrt (w'.im ^ 2) := Real.sqrt_lt_sqrt (by positivity) h2
      have h4 : (d / 2) ^ 2 ≤ |w'.im| * |u'.im| := by
        rw [habs_u'_im]
        nlinarith only [h3, hd0]
      nlinarith only [hlt, hc_pos, hm_sq, h4, h_abs_prod]
    · have h4 : 0 ≤ |w'.im| * |u'.im| := by positivity
      nlinarith only [hneg, hc_pos, hd0, hd, h4, h_abs_prod]
  have hwm_sq : ‖w - m‖ ^ 2 ≤ (d / 2) ^ 2 := by
    have h1 : ‖w - m‖ = ‖w' - (c : ℂ)‖ := by
      have : w' - (c : ℂ) = (w - m) * starRingEnd ℂ ω := by
        rw [sub_mul, hm_rot]
      rw [this, norm_mul, hω_conj_norm, mul_one]
    rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    nlinarith only [hw'_sq, hm_sq, hw'_re_ge, hc_pos]
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hwm_sq

private lemma rootMultiplicity_derivative_add_one_le {p : ℂ[X]} {a : ℂ}
    (hp : p ≠ 0) (ha : p.IsRoot a) :
    p.derivative.rootMultiplicity a + 1 ≤ p.rootMultiplicity a := by
  set k := p.rootMultiplicity a
  have hk_pos : 0 < k := (Polynomial.rootMultiplicity_pos hp).mpr ha
  obtain ⟨r, hr_eq, hr_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  have hderiv : p.derivative = (X - C a) ^ (k - 1) *
      (C (k : ℂ) * r + (X - C a) * r.derivative) := by
    have h1 : p.derivative =
        ((X - C a) ^ k).derivative * r + (X - C a) ^ k * r.derivative := by
      conv_lhs => rw [hr_eq]
      exact Polynomial.derivative_mul
    have h2 : ((X - C a) ^ k).derivative = C (k : ℂ) * (X - C a) ^ (k - 1) := by
      rw [Polynomial.derivative_pow]
      simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    have h3 : (X - C a) ^ k = (X - C a) ^ (k - 1) * (X - C a) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos]
      rw [pow_succ]
    rw [h1, h2, h3]
    ring
  have hndvd : ¬ (X - C a) ^ k ∣ p.derivative := by
    intro hdvd
    have hpow : (X - C a) ^ k = (X - C a) ^ (k - 1) * (X - C a) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos]
      rw [pow_succ]
    rw [hpow, hderiv] at hdvd
    have hne : (X - C a) ^ (k - 1) ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)
    have hdvd2 : (X - C a) ∣ C (k : ℂ) * r + (X - C a) * r.derivative :=
      (mul_dvd_mul_iff_left hne).mp hdvd
    have heval : (C (k : ℂ) * r + (X - C a) * r.derivative).eval a = 0 :=
      Polynomial.dvd_iff_isRoot.mp hdvd2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero] at heval
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hr0 : r.eval a = 0 := (mul_eq_zero.mp heval).resolve_left hk0
    exact hr_ndvd (Polynomial.dvd_iff_isRoot.mpr hr0)
  by_contra hlt
  push Not at hlt
  have hle : k ≤ p.derivative.rootMultiplicity a := by omega
  exact hndvd (dvd_trans (pow_dvd_pow _ hle) (Polynomial.pow_rootMultiplicity_dvd p.derivative a))

private lemma eq_pow_add_const_of_const_crit {n : ℕ} (hn : 2 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdq : q.natDegree = n) {u : ℂ}
    (hcrit : ∀ x : ℂ, q.derivative.IsRoot x → q.eval x = u) :
    ∃ z₀ : ℂ, q = (X - C z₀) ^ n + C u := by
  set p : ℂ[X] := q - C u
  have hp_deg : p.natDegree = n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hdq
    · rw [Polynomial.natDegree_C, hdq]; omega
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg,
      Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by omega : n ≠ 0), sub_zero, ← hdq]
    exact hq.leadingCoeff
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_deriv : p.derivative = q.derivative := by
    simp [p, Polynomial.derivative_sub, Polynomial.derivative_C]
  have hq'_deg : q.derivative.natDegree = n - 1 := by
    have h2 : q.derivative.coeff (n - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega]
      have hcoeff : q.coeff n = 1 := by rw [← hdq]; exact hq.leadingCoeff
      rw [hcoeff, one_mul]
      have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
        exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [hcast]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hle : q.derivative.natDegree ≤ n - 1 := by
      rw [← hdq]; exact Polynomial.natDegree_derivative_le q
    have hge : n - 1 ≤ q.derivative.natDegree := Polynomial.le_natDegree_of_ne_zero h2
    omega
  have hq'_ne : q.derivative ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hq'_deg
    omega
  have hq'_card : q.derivative.roots.card = n - 1 := by
    rw [← hq'_deg]
    exact (IsAlgClosed.splits q.derivative).natDegree_eq_card_roots.symm
  set S : Finset ℂ := q.derivative.roots.toFinset
  have hS_sub : S ⊆ p.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset] at ha ⊢
    rw [Polynomial.mem_roots hq'_ne] at ha
    rw [Polynomial.mem_roots hp_ne]
    simp only [p, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    exact hcrit a ha
  have hsum_le : ∑ a ∈ S, (q.derivative.rootMultiplicity a + 1) ≤ n := by
    calc ∑ a ∈ S, (q.derivative.rootMultiplicity a + 1)
        ≤ ∑ a ∈ S, p.rootMultiplicity a := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq'_ne] at ha
          have hpa : p.IsRoot a := by
            simp only [p, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
            exact hcrit a ha
          rw [← hp_deriv]
          exact rootMultiplicity_derivative_add_one_le hp_ne hpa
      _ = ∑ a ∈ S, p.roots.count a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          exact (Polynomial.count_roots p).symm
      _ ≤ ∑ a ∈ p.roots.toFinset, p.roots.count a :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => Nat.zero_le _)
      _ = p.roots.card := by
          rw [← Multiset.toFinset_sum_count_eq]
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ = n := hp_deg
  have hsum_q' : ∑ a ∈ S, q.derivative.rootMultiplicity a = n - 1 := by
    calc ∑ a ∈ S, q.derivative.rootMultiplicity a
        = ∑ a ∈ S, q.derivative.roots.count a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          exact (Polynomial.count_roots q.derivative).symm
      _ = q.derivative.roots.card := by
          rw [← Multiset.toFinset_sum_count_eq]
      _ = n - 1 := hq'_card
  have hS_card_le : S.card ≤ 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_q'] at hsum_le
    omega
  have hS_nonempty : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 : q.derivative.roots = 0 := by
      simpa [S] using h0
    rw [h1, Multiset.card_zero] at hq'_card
    omega
  have hS_card : S.card = 1 := le_antisymm hS_card_le (Finset.one_le_card.mpr hS_nonempty)
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hS_card
  have hmult_q' : q.derivative.rootMultiplicity z₀ = n - 1 := by
    simpa [hz₀] using hsum_q'
  have hz₀_root : p.IsRoot z₀ := by
    have h1 : z₀ ∈ S := by rw [hz₀]; exact Finset.mem_singleton_self z₀
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq'_ne] at h1
    simp only [p, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    exact hcrit z₀ h1
  have hmult_p : n ≤ p.rootMultiplicity z₀ := by
    have h1 := rootMultiplicity_derivative_add_one_le hp_ne hz₀_root
    rw [hp_deriv, hmult_q'] at h1
    omega
  have hdvd : (X - C z₀) ^ n ∣ p :=
    dvd_trans (pow_dvd_pow _ hmult_p) (Polynomial.pow_rootMultiplicity_dvd p z₀)
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact hp_ne hr
  have hpow_monic : ((X - C z₀) ^ n).Monic := (Polynomial.monic_X_sub_C z₀).pow n
  have hpow_deg : ((X - C z₀) ^ n).natDegree = n := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hr_deg : r.natDegree = 0 := by
    have h1 := Polynomial.natDegree_mul hpow_monic.ne_zero hr_ne
    rw [← hr, hp_deg, hpow_deg] at h1
    omega
  have hr_lc : r.leadingCoeff = 1 := by
    have h1 : p.leadingCoeff = ((X - C z₀) ^ n).leadingCoeff * r.leadingCoeff := by
      rw [hr, Polynomial.leadingCoeff_mul]
    rw [hp_monic.leadingCoeff, hpow_monic.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hr_one : r = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
    have : r.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hr_deg] using hr_lc
    simp [this]
  refine ⟨z₀, ?_⟩
  rw [hr_one, mul_one] at hr
  have : q = p + C u := by simp [p]
  rw [this, hr]

private lemma comp_monic_scale {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdq : q.natDegree = n) (m : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    let s : ℝ := δ ^ (1 / (n : ℝ))
    let Q : ℂ[X] := C ((δ : ℂ)⁻¹) * (q.comp (C (s : ℂ) * X) - C m)
    Q.Monic ∧ Q.natDegree = n ∧
    q = C m + C (δ : ℂ) * Q.comp (C ((δ ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) * X) ∧
    ∀ x : ℂ, Q.derivative.IsRoot x → q.derivative.IsRoot ((s : ℂ) * x) ∧
      Q.eval x = (δ : ℂ)⁻¹ * (q.eval ((s : ℂ) * x) - m) := by
  intro s Q
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hδ _
  have hs_pow : s ^ n = δ := by
    rw [show s = δ ^ (1 / (n : ℝ)) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hn0, Real.rpow_one]
  have hs_pow_c : (s : ℂ) ^ n = (δ : ℂ) := by
    exact_mod_cast hs_pow
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hlin_deg : (C (s : ℂ) * X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hs_ne, Polynomial.natDegree_X]
  have hlin_lc : (C (s : ℂ) * X).leadingCoeff = (s : ℂ) := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  have hcomp_deg : (q.comp (C (s : ℂ) * X)).natDegree = n := by
    rw [Polynomial.natDegree_comp, hdq, hlin_deg, mul_one]
  have hcomp_lc : (q.comp (C (s : ℂ) * X)).leadingCoeff = (δ : ℂ) := by
    rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; omega), hq.leadingCoeff, one_mul,
      hlin_lc, hdq, hs_pow_c]
  have hsub_deg : (q.comp (C (s : ℂ) * X) - C m).natDegree = n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hcomp_deg
    · rw [Polynomial.natDegree_C, hcomp_deg]; omega
  have hsub_lc : (q.comp (C (s : ℂ) * X) - C m).leadingCoeff = (δ : ℂ) := by
    rw [Polynomial.leadingCoeff, hsub_deg, Polynomial.coeff_sub, Polynomial.coeff_C,
      if_neg (by omega : n ≠ 0), sub_zero, ← hcomp_deg]
    exact hcomp_lc
  have hQ_deg : Q.natDegree = n := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hδ_ne), hsub_deg]
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hsub_lc, inv_mul_cancel₀ hδ_ne]
  have hs_inv : δ ^ (-(1 / (n : ℝ))) = s⁻¹ := by
    rw [Real.rpow_neg hδ.le]
  have hq_eq : q = C m + C (δ : ℂ) * Q.comp (C ((δ ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) * X) := by
    have hmul_id : (C (s : ℂ) * X).comp (C ((δ ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) * X) = X := by
      rw [hs_inv, Complex.ofReal_inv, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hs_ne, map_one, one_mul]
    simp only [Q, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp,
      Polynomial.comp_assoc, hmul_id, Polynomial.comp_X]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hδ_ne, map_one, one_mul]
    ring
  refine ⟨hQ_monic, hQ_deg, hq_eq, ?_⟩
  intro x hx
  have hQ_deriv : Q.derivative = C ((δ : ℂ)⁻¹ * (s : ℂ)) * q.derivative.comp (C (s : ℂ) * X) := by
    simp only [Q, Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C,
      sub_zero, Polynomial.derivative_comp, Polynomial.derivative_X, mul_one]
    rw [Polynomial.C_mul]
    ring
  have hroot : q.derivative.IsRoot ((s : ℂ) * x) := by
    rw [Polynomial.IsRoot, hQ_deriv, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hx
    exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (inv_ne_zero hδ_ne) hs_ne)
  refine ⟨hroot, ?_⟩
  simp [Q, Polynomial.eval_comp]

private lemma lower_bound_from_affine {n : ℕ} (hn : 28 ≤ n) {m Iq IQ : ℂ} {δ H : ℝ}
    (hδ : 0 < δ)
    (haff : Iq = 2 * Real.pi * Complex.I * (((1 - 1 / (n : ℂ)) / 2) * m) + (δ : ℂ) * IQ)
    (hub : ‖IQ‖ / (2 * Real.pi) ≤ H) :
    (1 - 1 / (n : ℝ)) / 2 * ‖m‖ - δ * H ≤ ‖Iq‖ / (2 * Real.pi) := by
  set A : ℂ := 2 * Real.pi * Complex.I * (((1 - 1 / (n : ℂ)) / 2) * m)
  have htri : ‖A‖ - ‖(δ : ℂ) * IQ‖ ≤ ‖Iq‖ := by
    have hle : ‖A‖ ≤ ‖Iq‖ + ‖(δ : ℂ) * IQ‖ := by
      have : A = Iq + -((δ : ℂ) * IQ) := by
        rw [haff]; ring
      calc ‖A‖ = ‖Iq + -((δ : ℂ) * IQ)‖ := by rw [this]
        _ ≤ ‖Iq‖ + ‖-((δ : ℂ) * IQ)‖ := norm_add_le _ _
        _ = ‖Iq‖ + ‖(δ : ℂ) * IQ‖ := by rw [norm_neg]
    linarith
  have hb_nonneg : 0 ≤ (1 - 1 / (n : ℝ)) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
    linarith
  have hA_norm : ‖A‖ = 2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2 * ‖m‖) := by
    have hb_cast : (((1 - 1 / (n : ℝ)) / 2 : ℝ) : ℂ) = (1 - 1 / (n : ℂ)) / 2 := by
      push_cast; rfl
    have hA_eq : A = ((2 * Real.pi : ℝ) : ℂ) * Complex.I *
        ((((1 - 1 / (n : ℝ)) / 2 : ℝ) : ℂ) * m) := by
      simp only [A, hb_cast]; push_cast; ring
    rw [hA_eq, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hb_nonneg]
  have hδIQ : ‖(δ : ℂ) * IQ‖ = δ * ‖IQ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [hA_norm, hδIQ] at htri
  have hdiv : (1 - 1 / (n : ℝ)) / 2 * ‖m‖ - δ * (‖IQ‖ / (2 * Real.pi)) ≤ ‖Iq‖ / (2 * Real.pi) := by
    have h1 := div_le_div_of_nonneg_right htri h2pi_pos.le
    have h2 : (2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2 * ‖m‖) - δ * ‖IQ‖) / (2 * Real.pi) =
        (1 - 1 / (n : ℝ)) / 2 * ‖m‖ - δ * (‖IQ‖ / (2 * Real.pi)) := by
      field_simp [h2pi_pos.ne']
    linarith
  nlinarith

/-- Affine shift identity for the exterior coefficient contour integral. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ q Q : ℂ[X], q.Monic → q.natDegree = n → Q.Monic → Q.natDegree = n →
    ∀ (m : ℂ) (δ : ℝ), 0 < δ →
      q = C m + C (δ : ℂ) * Q.comp (C ((δ ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) * X) →
      circleIntegral (fun z : ℂ => z ^ (n - 1) *
        (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
        (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
        (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1) =
      2 * Real.pi * Complex.I * (((1 - 1 / (n : ℂ)) / 2) * m) +
      (δ : ℂ) * circleIntegral (fun z : ℂ => z ^ (n - 1) *
        (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
        (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
        (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)

/-- Universal exterior coefficient bound for monic polynomials with critical values in the unit disk. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi) ≤
    Real.sqrt (-(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn q hq hdq hunit d hd1 hd2 hd3
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := hd1
  have hu : ‖q.eval x₀‖ = 1 := hunit x₀ hx₀
  have hv : ‖q.eval y₀‖ = 1 := hunit y₀ hy₀
  obtain ⟨hm_norm, hm_ball⟩ := midpoint_norm_and_ball hu hv hxy₀ hd3
  set m : ℂ := (q.eval x₀ + q.eval y₀) / 2
  have hd_nonneg : 0 ≤ d := hxy₀ ▸ norm_nonneg _
  rcases lt_or_eq_of_le hd_nonneg with hd_pos | hd_zero
  · have hδ_pos : 0 < d / 2 := by linarith
    obtain ⟨hQ_monic, hQ_deg, hq_eq, hQ_crit⟩ :=
      comp_monic_scale (by omega : 1 ≤ n) hq hdq m hδ_pos
    set Q : ℂ[X] := C (((d / 2 : ℝ) : ℂ)⁻¹) *
      (q.comp (C (((d / 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) - C m)
    have hQ_bound : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1 := by
      intro x hx
      obtain ⟨hroot, heval⟩ := hQ_crit x hx
      rw [heval, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hball := hm_ball (q.eval (((d / 2) ^ (1 / (n : ℝ)) : ℝ) * x))
        (hunit _ hroot) (hd2 _ _ hroot hx₀) (hd2 _ _ hroot hy₀)
      calc (d / 2)⁻¹ * ‖q.eval (((d / 2) ^ (1 / (n : ℝ)) : ℝ) * x) - m‖
          ≤ (d / 2)⁻¹ * (d / 2) := mul_le_mul_of_nonneg_left hball (inv_nonneg.mpr hδ_pos.le)
        _ = 1 := inv_mul_cancel₀ hδ_pos.ne'
    have haff := h1 n hn q Q hq hdq hQ_monic hQ_deg m (d / 2) hδ_pos hq_eq
    have hub := h2 n hn Q hQ_monic hQ_deg hQ_bound
    have hres := lower_bound_from_affine hn hδ_pos haff hub
    simpa [hm_norm] using hres
  · subst hd_zero
    have hconst : ∀ x : ℂ, q.derivative.IsRoot x → q.eval x = m := by
      intro x hx
      have hball := hm_ball (q.eval x) (hunit x hx) (hd2 x x₀ hx hx₀) (hd2 x y₀ hx hy₀)
      have h0 : ‖q.eval x - m‖ = 0 := le_antisymm (by simpa using hball) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    obtain ⟨z₀, hq_pow⟩ := eq_pow_add_const_of_const_crit (by omega : 2 ≤ n) hq hdq hconst
    set H : ℝ := Real.sqrt (-(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2))
    set Y : ℝ := ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1)‖ / (2 * Real.pi)
    have hH_nonneg : 0 ≤ H := Real.sqrt_nonneg _
    have hm_one : ‖m‖ = 1 := by simpa using hm_norm
    have hfor_eps : ∀ ε : ℝ, 0 < ε → (1 - 1 / (n : ℝ)) / 2 - ε * H ≤ Y := by
      intro ε hε
      set s : ℝ := ε ^ (1 / (n : ℝ))
      have hs_pos : 0 < s := Real.rpow_pos_of_pos hε _
      have hs_pow : s ^ n = ε := by
        rw [show s = ε ^ (1 / (n : ℝ)) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [one_div_mul_cancel hn0, Real.rpow_one]
      have hs_pow_c : (s : ℂ) ^ n = (ε : ℂ) := by exact_mod_cast hs_pow
      set Q : ℂ[X] := (X - C (z₀ / (s : ℂ))) ^ n
      have hQ_monic : Q.Monic := (Polynomial.monic_X_sub_C _).pow n
      have hQ_deg : Q.natDegree = n := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hQ_crit : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1 := by
        intro x hx
        have hQd : Q.derivative = C (n : ℂ) * (X - C (z₀ / (s : ℂ))) ^ (n - 1) := by
          simp [Q, Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C]
        rw [Polynomial.IsRoot, hQd, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hx
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hx0 : x - z₀ / (s : ℂ) = 0 :=
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left hn0)
        simp [Q, hx0, zero_pow (by omega : n ≠ 0)]
      have hq_eq : q = C m + C (ε : ℂ) * Q.comp (C ((ε ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) * X) := by
        have hs_inv : ε ^ (-(1 / (n : ℝ))) = s⁻¹ := Real.rpow_neg hε.le (1 / (n : ℝ))
        have hcomp : Q.comp (C ((ε ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) * X) =
            C (((s : ℂ)⁻¹) ^ n) * (X - C z₀) ^ n := by
          simp only [Q, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
            Polynomial.C_comp, hs_inv, Complex.ofReal_inv]
          rw [Polynomial.C_pow, ← mul_pow, mul_sub, ← Polynomial.C_mul,
            show (s : ℂ)⁻¹ * z₀ = z₀ / (s : ℂ) by ring]
        rw [hcomp, ← mul_assoc, ← Polynomial.C_mul, inv_pow, hs_pow_c,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hε.ne'), map_one, one_mul, hq_pow, add_comm]
      have haff := h1 n hn q Q hq hdq hQ_monic hQ_deg m ε hε hq_eq
      have hub := h2 n hn Q hQ_monic hQ_deg hQ_crit
      have hres := lower_bound_from_affine hn hε haff hub
      simpa [hm_one, H, Y] using hres
    have hgoal : (1 - 1 / (n : ℝ)) / 2 ≤ Y := by
      by_contra hlt
      push Not at hlt
      set ε : ℝ := ((1 - 1 / (n : ℝ)) / 2 - Y) / (2 * (H + 1))
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have h1 := hfor_eps ε hε
      have h2 : ε * H < (1 - 1 / (n : ℝ)) / 2 - Y := by
        have hH1 : 0 < H + 1 := by linarith
        have h3 : ε * H ≤ ε * (H + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        have h4 : ε * (H + 1) = ((1 - 1 / (n : ℝ)) / 2 - Y) / 2 := by
          simp only [ε]; field_simp [hH1.ne']
        linarith
      linarith
    simpa [H, Y] using hgoal

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
