import OMAStatements.S_mo_381075
import Mathlib

open Filter Topology MeasureTheory intervalIntegral OMA.S_mo_381075

namespace Disproof381075

private lemma cpow_of_pos (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ s = Complex.exp (s * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
  rw [Complex.ofReal_log hx.le, mul_comm]

private lemma norm_sub_cpow_le (σ t : ℝ) (hσ : 0 < σ) (a : ℝ) (ha : 0 < a) :
    ‖(a : ℂ) ^ (-(σ : ℂ) - t * Complex.I) - ((a + 1 : ℝ) : ℂ) ^ (-(σ : ℂ) - t * Complex.I)‖ ≤
      (σ + |t|) * a ^ (-σ - 1) := by
  set s : ℂ := -(σ : ℂ) - t * Complex.I
  set f : ℝ → ℂ := fun x => Complex.exp (s * (Real.log x : ℂ))
  have hderiv : ∀ x ∈ Set.Icc a (a + 1),
      HasDerivAt f (f x * (s * ((x : ℂ)⁻¹))) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
      (Real.hasDerivAt_log hxpos.ne').ofReal_comp
    have h2 : HasDerivAt (fun y : ℝ => s * (Real.log y : ℂ)) (s * ((x⁻¹ : ℝ) : ℂ)) x :=
      h1.const_mul s
    simpa [f, Complex.ofReal_inv] using h2.cexp
  have hbound : ∀ x ∈ Set.Icc a (a + 1), ‖deriv f x‖ ≤ (σ + |t|) * a ^ (-σ - 1) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    rw [(hderiv x hx).deriv, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxpos.le]
    have hfx : ‖f x‖ = x ^ (-σ) := by
      dsimp [f]
      rw [← cpow_of_pos x hxpos s, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      simp [s]
    have hs : ‖s‖ ≤ σ + |t| := by
      calc ‖s‖ = ‖-(σ : ℂ) + (-(t * Complex.I))‖ := by dsimp [s]; ring_nf
        _ ≤ ‖-(σ : ℂ)‖ + ‖-(t * Complex.I)‖ := norm_add_le _ _
        _ = σ + |t| := by simp [abs_of_pos hσ]
    rw [hfx]
    have hpow : x ^ (-σ) * x⁻¹ = x ^ (-σ - 1) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
      ring_nf
    have hmono : x ^ (-σ - 1) ≤ a ^ (-σ - 1) :=
      Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)
    calc x ^ (-σ) * (‖s‖ * x⁻¹) = ‖s‖ * (x ^ (-σ) * x⁻¹) := by ring
      _ = ‖s‖ * x ^ (-σ - 1) := by rw [hpow]
      _ ≤ (σ + |t|) * a ^ (-σ - 1) :=
        mul_le_mul hs hmono (Real.rpow_nonneg hxpos.le _) (by positivity)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hderiv x hx).differentiableAt) hbound (convex_Icc a (a + 1))
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have hfa : f a = (a : ℂ) ^ s := (cpow_of_pos a ha s).symm
  have hfb : f (a + 1) = ((a + 1 : ℝ) : ℂ) ^ s := (cpow_of_pos (a + 1) (by linarith) s).symm
  rw [hfa, hfb, norm_sub_rev] at hmv
  simpa [Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)] using hmv

private lemma rpow_neg_le_sub (p : ℝ) (hp : 0 < p) (k : ℝ) (hk : 1 < k) :
    k ^ (-p - 1) ≤ (1 / p) * ((k - 1) ^ (-p) - k ^ (-p)) := by
  have h1 : 0 < k - 1 := by linarith
  have hderiv : ∀ x ∈ Set.Icc (k - 1) k,
      HasDerivAt (fun y : ℝ => y ^ (-p)) (-p * x ^ (-p - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le h1 hx.1).ne')
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-p))
    (fun x => -p * x ^ (-p - 1)) (by linarith : k - 1 < k)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hc_pos : 0 < c := lt_trans h1 hc.1
  have hsub : k - (k - 1) = 1 := by ring
  rw [hsub, div_one] at hmv
  have hmono : k ^ (-p - 1) ≤ c ^ (-p - 1) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  have h2 : p * k ^ (-p - 1) ≤ (k - 1) ^ (-p) - k ^ (-p) := by
    have : (k - 1) ^ (-p) - k ^ (-p) = p * c ^ (-p - 1) := by linarith
    rw [this]
    exact mul_le_mul_of_nonneg_left hmono hp.le
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hp]
  exact h2

private lemma rpow_sub_one_le_sub (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ^ (q - 1) ≤ (1 / q) * ((k : ℝ) ^ q - ((k - 1 : ℕ) : ℝ) ^ q) := by
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hcast]
  have hderiv : ∀ x ∈ Set.Ioo ((k : ℝ) - 1) k,
      HasDerivAt (fun y : ℝ => y ^ q) (q * x ^ (q - 1)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_le_of_lt (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]) hx.1
    exact Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
  have hcont : ContinuousOn (fun y : ℝ => y ^ q) (Set.Icc ((k : ℝ) - 1) k) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x q (Or.inr hq0.le)).continuousWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ q)
    (fun x => q * x ^ (q - 1)) (by linarith : (k : ℝ) - 1 < k) hcont hderiv
  have hc_pos : 0 < c := lt_of_le_of_lt (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]) hc.1
  have hsub : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
  rw [hsub, div_one] at hmv
  have hmono : (k : ℝ) ^ (q - 1) ≤ c ^ (q - 1) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  have h2 : q * (k : ℝ) ^ (q - 1) ≤ (k : ℝ) ^ q - ((k : ℝ) - 1) ^ q := by
    rw [← hmv]
    exact mul_le_mul_of_nonneg_left hmono hq0.le
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hq0]
  exact h2

private lemma abs_integral_cos_mul_le (α a b : ℝ) (hα : 0 < α) :
    |∫ t in a..b, Real.cos (α * t)| ≤ 2 / α := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x => Real.sin (α * x) / α) (Real.cos (α * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => α * x) α t := by simpa using (hasDerivAt_id t).const_mul α
    have h2 : HasDerivAt (fun x => Real.sin (α * x)) (Real.cos (α * t) * α) t := h1.sin
    have h3 := h2.div_const α
    simpa [mul_div_cancel_right₀ _ hα.ne'] using h3
  have hint : IntervalIntegrable (fun t => Real.cos (α * t)) volume a b :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, abs_div, abs_of_pos hα]
  apply div_le_div_of_nonneg_right _ hα.le
  calc |Real.sin (α * b) - Real.sin (α * a)|
      ≤ |Real.sin (α * b)| + |Real.sin (α * a)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

private lemma sum_rpow_sub_one_le (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (M : ℕ) :
    ∑ k ∈ Finset.Ioc 0 M, (k : ℝ) ^ (q - 1) ≤ (1 / q) * (M : ℝ) ^ q := by
  induction M with
  | zero => simp [Real.zero_rpow hq0.ne']
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
    have h1 := rpow_sub_one_le_sub q hq0 hq1 (m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at h1
    linarith

private lemma sum_rpow_neg_le (p : ℝ) (hp : 0 < p) (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ioc A B, (k : ℝ) ^ (-p - 1) ≤ (1 / p) * (A : ℝ) ^ (-p) := by
  suffices h : ∑ k ∈ Finset.Ioc A B, (k : ℝ) ^ (-p - 1) ≤
      (1 / p) * ((A : ℝ) ^ (-p) - (B : ℝ) ^ (-p)) by
    have hB : 0 ≤ (B : ℝ) ^ (-p) := Real.rpow_nonneg (Nat.cast_nonneg B) _
    have hp' : 0 ≤ 1 / p := by positivity
    nlinarith
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ b hAb ih =>
    rw [Finset.sum_Ioc_succ_top hAb]
    have hb1 : (1 : ℝ) < (b + 1 : ℕ) := by exact_mod_cast (show 1 < b + 1 by omega)
    have hstep := rpow_neg_le_sub p hp ((b + 1 : ℕ) : ℝ) hb1
    have hsub : ((b + 1 : ℕ) : ℝ) - 1 = (b : ℝ) := by push_cast; ring
    rw [hsub] at hstep
    linarith

private lemma sum_Ioc_sub {α : Type*} [AddCommGroup α] (f : ℕ → α) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc 0 b, f n - ∑ n ∈ Finset.Ioc 0 a, f n = ∑ n ∈ Finset.Ioc a b, f n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le b), Finset.sum_Ioc_succ_top hab, ← ih]
    abel

private lemma partialEta_tail_bound (T : ℕ) (hT : 2 ≤ T) (t : ℝ) (ht1 : (T : ℝ) ≤ t)
    (ht2 : t ≤ 2 * (T : ℝ)) (N : ℕ) (hN : 2 * T ^ 2 ≤ N) :
    ‖partialEta (5 / 6) t N - partialEta (5 / 6) t (2 * T ^ 2)‖ ≤ 5 := by
  set σ : ℝ := 5 / 6
  set K : ℕ := T ^ 2
  set M : ℕ := 2 * K
  have hK1 : 1 ≤ K := by dsimp [K]; nlinarith
  have hdiff : partialEta σ t N - partialEta σ t M =
      ∑ n ∈ Finset.Ioc M N, (-1 : ℂ) ^ (n + 1) * (n : ℂ) ^ (-(σ : ℂ) - t * Complex.I) := by
    unfold partialEta
    exact sum_Ioc_sub _ M N hN
  rw [hdiff]
  set Q : ℕ := N / 2
  have hKQ : K ≤ Q := by omega
  have hpair : ∀ k, K < k →
      ‖(-1 : ℂ) ^ ((2 * k - 1) + 1) * ((2 * k - 1 : ℕ) : ℂ) ^ (-(σ : ℂ) - t * Complex.I) +
       (-1 : ℂ) ^ (2 * k + 1) * ((2 * k : ℕ) : ℂ) ^ (-(σ : ℂ) - t * Complex.I)‖ ≤
        (σ + |t|) * (k : ℝ) ^ (-σ - 1) := by
    intro k hk
    have h2k : 1 ≤ 2 * k := by omega
    have heven : (-1 : ℂ) ^ ((2 * k - 1) + 1) = 1 := by
      have : (2 * k - 1) + 1 = 2 * k := by omega
      rw [this, pow_mul]; norm_num
    have hodd : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [heven, hodd, one_mul, neg_one_mul, ← sub_eq_add_neg]
    have hcast : ((2 * k : ℕ) : ℂ) = (((2 * k - 1 : ℕ) : ℝ) + 1 : ℝ) := by
      push_cast [Nat.cast_sub h2k]; ring
    rw [show ((2 * k - 1 : ℕ) : ℂ) = (((2 * k - 1 : ℕ) : ℝ) : ℂ) by norm_cast, hcast]
    have hpos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := norm_sub_cpow_le σ t (by norm_num) ((2 * k - 1 : ℕ) : ℝ) hpos
    have hk_le : (k : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 2 * k - 1 by omega)
    have hmono : ((2 * k - 1 : ℕ) : ℝ) ^ (-σ - 1) ≤ (k : ℝ) ^ (-σ - 1) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) hk_le (by norm_num [σ])
    exact h1.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  have hsum_even : ∀ R, K ≤ R →
      ∑ n ∈ Finset.Ioc (2 * K) (2 * R),
        (-1 : ℂ) ^ (n + 1) * (n : ℂ) ^ (-(σ : ℂ) - t * Complex.I) =
      ∑ k ∈ Finset.Ioc K R,
        ((-1 : ℂ) ^ ((2 * k - 1) + 1) * ((2 * k - 1 : ℕ) : ℂ) ^ (-(σ : ℂ) - t * Complex.I) +
         (-1 : ℂ) ^ (2 * k + 1) * ((2 * k : ℕ) : ℂ) ^ (-(σ : ℂ) - t * Complex.I)) := by
    intro R hKR
    induction R, hKR using Nat.le_induction with
    | base => simp
    | succ r hKr ih =>
      rw [Finset.sum_Ioc_succ_top hKr, ← ih]
      have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      have h2 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [h2, h1, Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), add_assoc]
  have heven_bound :
      ‖∑ n ∈ Finset.Ioc M (2 * Q),
        (-1 : ℂ) ^ (n + 1) * (n : ℂ) ^ (-(σ : ℂ) - t * Complex.I)‖ ≤ 4 := by
    rw [hsum_even Q hKQ]
    calc ‖∑ k ∈ Finset.Ioc K Q, _‖
        ≤ ∑ k ∈ Finset.Ioc K Q,
            ‖(-1 : ℂ) ^ ((2 * k - 1) + 1) * ((2 * k - 1 : ℕ) : ℂ) ^ (-(σ : ℂ) - t * Complex.I) +
             (-1 : ℂ) ^ (2 * k + 1) * ((2 * k : ℕ) : ℂ) ^ (-(σ : ℂ) - t * Complex.I)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ioc K Q, (σ + |t|) * (k : ℝ) ^ (-σ - 1) :=
          Finset.sum_le_sum (fun k hk => hpair k (Finset.mem_Ioc.mp hk).1)
      _ = (σ + |t|) * ∑ k ∈ Finset.Ioc K Q, (k : ℝ) ^ (-σ - 1) := by rw [← Finset.mul_sum]
      _ ≤ (σ + |t|) * ((1 / σ) * (K : ℝ) ^ (-σ)) := by
          apply mul_le_mul_of_nonneg_left (sum_rpow_neg_le σ (by norm_num) K Q hK1 hKQ) (by positivity)
      _ ≤ 4 := by
          have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
          have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
          have ht_pos : 0 ≤ t := by linarith
          have hst : σ + |t| ≤ 3 * (T : ℝ) := by
            rw [abs_of_nonneg ht_pos]; dsimp [σ]; linarith
          have hKpow : (K : ℝ) ^ (-σ) ≤ (T : ℝ) ^ (-(1 : ℝ)) := by
            have hTK : (T : ℝ) ^ (2 : ℝ) = (K : ℝ) := by
              dsimp [K]; push_cast; rw [Real.rpow_two]
            rw [← hTK, ← Real.rpow_mul hTpos.le]
            exact Real.rpow_le_rpow_of_exponent_le hT1 (by dsimp [σ]; norm_num)
          rw [Real.rpow_neg_one] at hKpow
          have hmul : (σ + |t|) * ((1 / σ) * (K : ℝ) ^ (-σ)) ≤ (3 * (T : ℝ)) * ((6 / 5) * (T : ℝ)⁻¹) := by
            have h1s : (1 / σ : ℝ) = 6 / 5 := by dsimp [σ]; norm_num
            rw [h1s]
            apply mul_le_mul hst (mul_le_mul_of_nonneg_left hKpow (by norm_num)) (by positivity) (by positivity)
          have hcancel : (3 * (T : ℝ)) * ((6 / 5) * (T : ℝ)⁻¹) = 18 / 5 := by
            field_simp [hTpos.ne']; ring
          linarith
  rcases Nat.even_or_odd N with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hN2 : N = 2 * Q := by omega
    rw [hN2]; exact heven_bound.trans (by norm_num)
  · have hN2 : N = 2 * Q + 1 := by omega
    rw [hN2, Finset.sum_Ioc_succ_top (by omega)]
    calc ‖_ + _‖
        ≤ ‖∑ n ∈ Finset.Ioc M (2 * Q), (-1 : ℂ) ^ (n + 1) * (n : ℂ) ^ (-(σ : ℂ) - t * Complex.I)‖ +
          ‖(-1 : ℂ) ^ (2 * Q + 1 + 1) * ((2 * Q + 1 : ℕ) : ℂ) ^ (-(σ : ℂ) - t * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ 4 + 1 := by
          apply add_le_add heven_bound
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          rw [show ((2 * Q + 1 : ℕ) : ℂ) = (((2 * Q + 1 : ℕ) : ℝ) : ℂ) by norm_cast]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (by omega))]
          simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, sub_self]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ 2 * Q + 1 by omega)) (by dsimp [σ]; norm_num)
      _ = 5 := by norm_num

-- Step 2: Expand ‖partialEta σ t M‖^2 as a real double sum of cos(t * log(m/n))
private lemma norm_sq_partialEta (σ t : ℝ) (M : ℕ) :
    ‖partialEta σ t M‖ ^ 2 =
      ∑ n ∈ Finset.Ioc 0 M, ∑ m ∈ Finset.Ioc 0 M,
        (-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t) := by
  have h1 : ‖partialEta σ t M‖ ^ 2 = (partialEta σ t M * starRingEnd ℂ (partialEta σ t M)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1]
  unfold partialEta
  rw [map_sum, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
  rw [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hm).1
  rw [map_mul, map_pow, map_neg, map_one]
  -- Simplify ((-1)^(n+1) * n^(-σ - it)) * ((-1)^(m+1) * conj(m^(-σ - it)))
  have hsign : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (m + 1) = ((-1 : ℝ) ^ (n + m) : ℂ) := by
    rw [← pow_add, show n + 1 + (m + 1) = n + m + 2 by omega, pow_add]
    norm_num
  have hnc : (n : ℂ) ^ (-(σ : ℂ) - t * Complex.I) =
      Complex.exp ((-(σ : ℂ) - t * Complex.I) * (Real.log n : ℂ)) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast]
    exact cpow_of_pos n hn_pos _
  have hmc : starRingEnd ℂ ((m : ℂ) ^ (-(σ : ℂ) - t * Complex.I)) =
      Complex.exp ((-(σ : ℂ) + t * Complex.I) * (Real.log m : ℂ)) := by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, cpow_of_pos m hm_pos _, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_sub, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  have hprod :
      ((-1 : ℂ) ^ (n + 1) * (n : ℂ) ^ (-(σ : ℂ) - t * Complex.I)) *
      ((-1 : ℂ) ^ (m + 1) * starRingEnd ℂ ((m : ℂ) ^ (-(σ : ℂ) - t * Complex.I))) =
      ((-1 : ℝ) ^ (n + m) : ℂ) *
      Complex.exp (((-σ * Real.log n + -σ * Real.log m : ℝ) : ℂ) +
        ((Real.log ((m : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
    calc _ = ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (m + 1)) *
             ((n : ℂ) ^ (-(σ : ℂ) - t * Complex.I) * starRingEnd ℂ ((m : ℂ) ^ (-(σ : ℂ) - t * Complex.I))) := by ring
      _ = ((-1 : ℝ) ^ (n + m) : ℂ) *
          (Complex.exp ((-(σ : ℂ) - t * Complex.I) * (Real.log n : ℂ)) *
           Complex.exp ((-(σ : ℂ) + t * Complex.I) * (Real.log m : ℂ))) := by rw [hsign, hnc, hmc]
      _ = _ := by
          rw [← Complex.exp_add, Real.log_div hm_pos.ne' hn_pos.ne']
          congr 2; push_cast; ring
  rw [hprod, Complex.exp_add]
  -- Wait: rewrite using Complex.re of (real * exp(real) * exp(real*I))
  have hexp : Complex.exp (((-σ * Real.log n + -σ * Real.log m : ℝ) : ℂ)) =
      (((n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_add]
    rw [show -σ * Real.log n = Real.log n * (-σ) by ring,
        show -σ * Real.log m = Real.log m * (-σ) by ring,
        ← Real.rpow_def_of_pos hn_pos, ← Real.rpow_def_of_pos hm_pos]
  rw [hexp, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

-- Step 3: Mean square bound ∫_T^{2T} ‖partialEta (5/6) t (2*T^2)‖^2 dt ≤ 300 * T
private lemma mean_square_bound (T : ℕ) (hT : 2 ≤ T) :
    ∫ t in (T : ℝ)..(2 * (T : ℝ)), ‖partialEta (5 / 6) t (2 * T ^ 2)‖ ^ 2 ≤ 300 * (T : ℝ) := by
  set σ : ℝ := 5 / 6
  set M : ℕ := 2 * T ^ 2
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  simp_rw [norm_sq_partialEta σ _ M]
  have hint_term : ∀ n m : ℕ,
      IntervalIntegrable (fun t => (-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) *
        Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t)) volume (T : ℝ) (2 * (T : ℝ)) := by
    intro n m
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint_outer : ∀ n ∈ Finset.Ioc 0 M,
      IntervalIntegrable (fun t => ∑ m ∈ Finset.Ioc 0 M, (-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) *
        Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t)) volume (T : ℝ) (2 * (T : ℝ)) := by
    intro n _
    exact (continuous_finsetSum _ (fun m _ => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint_outer]
  have hinner : ∀ n ∈ Finset.Ioc 0 M,
      ∫ t in (T : ℝ)..(2 * (T : ℝ)), ∑ m ∈ Finset.Ioc 0 M,
        (-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t) =
      ∑ m ∈ Finset.Ioc 0 M,
        (-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) *
        ∫ t in (T : ℝ)..(2 * (T : ℝ)), Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t) := by
    intro n _
    rw [intervalIntegral.integral_finsetSum (fun m _ => hint_term n m)]
    apply Finset.sum_congr rfl
    intro m _
    exact intervalIntegral.integral_const_mul _ _
  rw [Finset.sum_congr rfl hinner]
  -- Split into diagonal (m = n) + off-diagonal (m ≠ n)
  -- Bound each term by its absolute value:
  -- if n = m: n^(-2σ) * T
  -- if n < m: n^(-σ) * m^(-σ) * (2 / log(m/n))
  -- if m < n: symmetric!
  have hterm_le : ∀ n ∈ Finset.Ioc 0 M, ∀ m ∈ Finset.Ioc 0 M,
      (-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) *
        (∫ t in (T : ℝ)..(2 * (T : ℝ)), Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t)) ≤
      if n = m then (n : ℝ) ^ (-2 * σ) * (T : ℝ)
      else if n < m then 2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ)
      else 2 * (n : ℝ) ^ (1 - σ) * (m : ℝ) ^ (-σ) / ((n - m : ℕ) : ℝ) := by
    intro n hn m hm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hm).1
    split_ifs with h1 h2
    · subst h1
      have hsign : (-1 : ℝ) ^ (n + n) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul, div_self hn_pos.ne', Real.log_one]
      simp only [zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have hpow : (n : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-2 * σ) := by
        rw [← Real.rpow_add hn_pos]; ring_nf
      rw [hpow]; ring_nf; exact le_rfl
    · -- n < m
      have hnm_pos : (0 : ℝ) < (m - n : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog : ((m - n : ℕ) : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hm_pos hn_pos)
        rw [inv_div] at h
        have heq : 1 - (n : ℝ) / (m : ℝ) = ((m - n : ℕ) : ℝ) / (m : ℝ) := by
          rw [Nat.cast_sub h2.le]; field_simp [hm_pos.ne']
        rwa [heq] at h
      have hlog_pos : 0 < Real.log ((m : ℝ) / (n : ℝ)) := lt_of_lt_of_le (div_pos hnm_pos hm_pos) hlog
      have hint := abs_integral_cos_mul_le (Real.log ((m : ℝ) / (n : ℝ))) (T : ℝ) (2 * (T : ℝ)) hlog_pos
      have habs : (-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) *
          (∫ t in (T : ℝ)..(2 * (T : ℝ)), Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t)) ≤
          (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * (2 / Real.log ((m : ℝ) / (n : ℝ))) := by
        calc _ ≤ |(-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) *
                (∫ t in (T : ℝ)..(2 * (T : ℝ)), Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t))| := le_abs_self _
          _ = (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * |∫ t in (T : ℝ)..(2 * (T : ℝ)), Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
          _ ≤ _ := mul_le_mul_of_nonneg_left hint (by positivity)
      have hdiv : 2 / Real.log ((m : ℝ) / (n : ℝ)) ≤ 2 * (m : ℝ) / ((m - n : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hlog_pos hnm_pos]
        have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
        have hcancel : 2 * (m : ℝ) * (((m - n : ℕ) : ℝ) / (m : ℝ)) = 2 * ((m - n : ℕ) : ℝ) := by
          field_simp [hm_pos.ne']
        linarith
      calc _ ≤ (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * (2 * (m : ℝ) / ((m - n : ℕ) : ℝ)) :=
            habs.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
        _ = 2 * ((m : ℝ) ^ (-σ) * (m : ℝ) ^ (1 : ℝ)) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) := by
            rw [Real.rpow_one]; ring
        _ = 2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) := by
            rw [← Real.rpow_add hm_pos]; ring_nf
    · -- m < n
      have hmn : m < n := by omega
      have hnm_pos : (0 : ℝ) < (n - m : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog : ((n - m : ℕ) : ℝ) / (n : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hm_pos)
        rw [inv_div] at h
        have heq : 1 - (m : ℝ) / (n : ℝ) = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub hmn.le]; field_simp [hn_pos.ne']
        rwa [heq] at h
      have hlog_pos : 0 < Real.log ((n : ℝ) / (m : ℝ)) := lt_of_lt_of_le (div_pos hnm_pos hn_pos) hlog
      have hcos_eq : ∀ t : ℝ, Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t) =
          Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t) := by
        intro t
        have : Real.log ((m : ℝ) / (n : ℝ)) = -Real.log ((n : ℝ) / (m : ℝ)) := by
          rw [Real.log_div hm_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hm_pos.ne']; ring
        rw [this, neg_mul, Real.cos_neg]
      simp_rw [hcos_eq]
      have hint := abs_integral_cos_mul_le (Real.log ((n : ℝ) / (m : ℝ))) (T : ℝ) (2 * (T : ℝ)) hlog_pos
      have habs : (-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) *
          (∫ t in (T : ℝ)..(2 * (T : ℝ)), Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t)) ≤
          (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * (2 / Real.log ((n : ℝ) / (m : ℝ))) := by
        calc _ ≤ |(-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) *
                (∫ t in (T : ℝ)..(2 * (T : ℝ)), Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t))| := le_abs_self _
          _ = (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * |∫ t in (T : ℝ)..(2 * (T : ℝ)), Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
          _ ≤ _ := mul_le_mul_of_nonneg_left hint (by positivity)
      have hdiv : 2 / Real.log ((n : ℝ) / (m : ℝ)) ≤ 2 * (n : ℝ) / ((n - m : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hlog_pos hnm_pos]
        have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
        have hcancel : 2 * (n : ℝ) * (((n - m : ℕ) : ℝ) / (n : ℝ)) = 2 * ((n - m : ℕ) : ℝ) := by
          field_simp [hn_pos.ne']
        linarith
      calc _ ≤ (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * (2 * (n : ℝ) / ((n - m : ℕ) : ℝ)) :=
            habs.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
        _ = 2 * ((n : ℝ) ^ (-σ) * (n : ℝ) ^ (1 : ℝ)) * (m : ℝ) ^ (-σ) / ((n - m : ℕ) : ℝ) := by
            rw [Real.rpow_one]; ring
        _ = 2 * (n : ℝ) ^ (1 - σ) * (m : ℝ) ^ (-σ) / ((n - m : ℕ) : ℝ) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
  -- Apply hterm_le and bound the 3 sums!
  have hsum_le : ∑ n ∈ Finset.Ioc 0 M, ∑ m ∈ Finset.Ioc 0 M,
        (-1 : ℝ) ^ (n + m) * (n : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) *
        (∫ t in (T : ℝ)..(2 * (T : ℝ)), Real.cos (Real.log ((m : ℝ) / (n : ℝ)) * t)) ≤
      (∑ n ∈ Finset.Ioc 0 M, (n : ℝ) ^ (-2 * σ) * (T : ℝ)) +
      2 * (∑ m ∈ Finset.Ioc 0 M, ∑ n ∈ Finset.Ioc 0 (m - 1),
        2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ)) := by
    calc _ ≤ ∑ n ∈ Finset.Ioc 0 M, ∑ m ∈ Finset.Ioc 0 M,
            (if n = m then (n : ℝ) ^ (-2 * σ) * (T : ℝ)
             else if n < m then 2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ)
             else 2 * (n : ℝ) ^ (1 - σ) * (m : ℝ) ^ (-σ) / ((n - m : ℕ) : ℝ)) :=
          Finset.sum_le_sum (fun n hn => Finset.sum_le_sum (fun m hm => hterm_le n hn m hm))
      _ = _ := by
          -- Split the if-then-else into 3 sums
          have hsplit : ∀ n ∈ Finset.Ioc 0 M, ∀ m ∈ Finset.Ioc 0 M,
              (if n = m then (n : ℝ) ^ (-2 * σ) * (T : ℝ)
               else if n < m then 2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ)
               else 2 * (n : ℝ) ^ (1 - σ) * (m : ℝ) ^ (-σ) / ((n - m : ℕ) : ℝ)) =
              (if n = m then (n : ℝ) ^ (-2 * σ) * (T : ℝ) else 0) +
              (if n < m then 2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) else 0) +
              (if m < n then 2 * (n : ℝ) ^ (1 - σ) * (m : ℝ) ^ (-σ) / ((n - m : ℕ) : ℝ) else 0) := by
            intro n _ m _
            rcases lt_trichotomy n m with h | rfl | h
            · simp [h, h.ne, not_lt.mpr h.le]
            · simp
            · simp [h, h.ne', not_lt.mpr h.le]
          rw [Finset.sum_congr rfl (fun n hn => Finset.sum_congr rfl (fun m hm => hsplit n hn m hm))]
          simp_rw [Finset.sum_add_distrib]
          have hdiag : ∑ n ∈ Finset.Ioc 0 M, ∑ m ∈ Finset.Ioc 0 M,
              (if n = m then (n : ℝ) ^ (-2 * σ) * (T : ℝ) else 0) =
              ∑ n ∈ Finset.Ioc 0 M, (n : ℝ) ^ (-2 * σ) * (T : ℝ) := by
            apply Finset.sum_congr rfl
            intro n hn; rw [Finset.sum_ite_eq, if_pos hn]
          have hupper : ∑ n ∈ Finset.Ioc 0 M, ∑ m ∈ Finset.Ioc 0 M,
              (if n < m then 2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) else 0) =
              ∑ m ∈ Finset.Ioc 0 M, ∑ n ∈ Finset.Ioc 0 (m - 1),
                2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro m hm
            rw [← Finset.sum_filter]
            congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]
            have := (Finset.mem_Ioc.mp hm).2
            omega
          have hlower : ∑ n ∈ Finset.Ioc 0 M, ∑ m ∈ Finset.Ioc 0 M,
              (if m < n then 2 * (n : ℝ) ^ (1 - σ) * (m : ℝ) ^ (-σ) / ((n - m : ℕ) : ℝ) else 0) =
              ∑ m ∈ Finset.Ioc 0 M, ∑ n ∈ Finset.Ioc 0 (m - 1),
                2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [← Finset.sum_filter]
            congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]
            have := (Finset.mem_Ioc.mp hn).2
            omega
          rw [hdiag, hupper, hlower]; ring
  -- Bound diagonal: ∑_{n=1}^M n^(-5/3) ≤ 1 + (3/2) = 5/2 ≤ 3
  have hdiag_le : ∑ n ∈ Finset.Ioc 0 M, (n : ℝ) ^ (-2 * σ) * (T : ℝ) ≤ 3 * (T : ℝ) := by
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ hTpos.le
    have hM1 : 1 ≤ M := by dsimp [M]; nlinarith
    have hsplit : ∑ n ∈ Finset.Ioc 0 M, (n : ℝ) ^ (-2 * σ) =
        (1 : ℝ) ^ (-2 * σ) + ∑ n ∈ Finset.Ioc 1 M, (n : ℝ) ^ (-2 * σ) := by
      have h := sum_Ioc_sub (fun n : ℕ => (n : ℝ) ^ (-2 * σ)) 1 M hM1
      have h1 : ∑ n ∈ (Finset.Ioc 0 1 : Finset ℕ), (n : ℝ) ^ (-2 * σ) = (1 : ℝ) ^ (-2 * σ) := by simp
      linarith
    rw [hsplit, Real.one_rpow]
    have htail := sum_rpow_neg_le (2 / 3) (by norm_num) 1 M le_rfl hM1
    have hexp : ∀ n : ℕ, (n : ℝ) ^ (-2 * σ) = (n : ℝ) ^ (-(2 / 3 : ℝ) - 1) := by
      intro n; congr 1; dsimp [σ]; norm_num
    simp_rw [hexp]
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at htail
    linarith
  -- Bound off-diagonal inner sum for each m ∈ Ioc 0 M:
  -- For 1 ≤ n < m: n^(-5/6)/(m-n) ≤ (2/m)*n^(-5/6) + (2/m)^(5/6)*(m-n)^(-5/6)
  have hoff_inner : ∀ m ∈ Finset.Ioc 0 M,
      ∑ n ∈ Finset.Ioc 0 (m - 1), 2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) ≤
      48 * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ioc.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
    have hpt : ∀ n ∈ Finset.Ioc 0 (m - 1),
        (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) ≤
        (2 / (m : ℝ)) * (n : ℝ) ^ (-σ) +
        (2 / (m : ℝ)) ^ σ * ((m - n : ℕ) : ℝ) ^ (-σ) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
      have hnm : n < m := by have := (Finset.mem_Ioc.mp hn).2; omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hmn_ge1 : (1 : ℝ) ≤ ((m - n : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hmn_pos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := by linarith
      have hcast_mn : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := by rw [Nat.cast_sub hnm.le]
      have hnonneg1 : 0 ≤ (2 / (m : ℝ)) * (n : ℝ) ^ (-σ) := by positivity
      have hnonneg2 : 0 ≤ (2 / (m : ℝ)) ^ σ * ((m - n : ℕ) : ℝ) ^ (-σ) := by positivity
      by_cases hhalf : (m : ℝ) / 2 ≤ ((m - n : ℕ) : ℝ)
      · -- Case m - n ≥ m/2: 1/(m-n) ≤ 2/m
        have h1 : (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) ≤ (2 / (m : ℝ)) * (n : ℝ) ^ (-σ) := by
          rw [div_eq_mul_inv, mul_comm ((n : ℝ) ^ (-σ))]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn_pos.le _)
          rw [inv_le_comm₀ hmn_pos (div_pos two_pos hm_pos), inv_div]
          exact hhalf
        linarith
      · -- Case n ≥ m/2: n^(-σ) ≤ (m/2)^(-σ) = (2/m)^σ, and 1/(m-n) ≤ (m-n)^(-σ)
        have hn_ge : (m : ℝ) / 2 ≤ (n : ℝ) := by linarith
        have h1 : (n : ℝ) ^ (-σ) ≤ (2 / (m : ℝ)) ^ σ := by
          calc (n : ℝ) ^ (-σ) ≤ ((m : ℝ) / 2) ^ (-σ) :=
                Real.rpow_le_rpow_of_nonpos (div_pos hm_pos two_pos) hn_ge (by dsimp [σ]; norm_num)
            _ = (((m : ℝ) / 2)⁻¹) ^ σ := by rw [Real.rpow_neg (div_pos hm_pos two_pos).le, Real.inv_rpow (div_pos hm_pos two_pos).le]
            _ = (2 / (m : ℝ)) ^ σ := by rw [inv_div]
        have h2 : (((m - n : ℕ) : ℝ))⁻¹ ≤ ((m - n : ℕ) : ℝ) ^ (-σ) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hmn_ge1 (by dsimp [σ]; norm_num)
        have h3 : (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) ≤ (2 / (m : ℝ)) ^ σ * ((m - n : ℕ) : ℝ) ^ (-σ) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul h1 h2 (inv_nonneg.mpr hmn_pos.le) (by positivity)
        linarith
    have hsum1 : ∑ n ∈ Finset.Ioc 0 (m - 1), (n : ℝ) ^ (-σ) ≤ 6 * (m : ℝ) ^ (1 / 6 : ℝ) := by
      have h := sum_rpow_sub_one_le (1 / 6) (by norm_num) (by norm_num) (m - 1)
      have hexp : ∀ k : ℕ, (k : ℝ) ^ (-σ) = (k : ℝ) ^ ((1 / 6 : ℝ) - 1) := by
        intro k; congr 1; dsimp [σ]; norm_num
      simp_rw [hexp]
      have hmono : ((m - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) ≤ (m : ℝ) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le m 1) (by norm_num)
      calc _ ≤ (1 / (1 / 6 : ℝ)) * ((m - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := h
        _ = 6 * ((m - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by norm_num
        _ ≤ 6 * (m : ℝ) ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left hmono (by norm_num)
    have hsum2 : ∑ n ∈ Finset.Ioc 0 (m - 1), ((m - n : ℕ) : ℝ) ^ (-σ) ≤ 6 * (m : ℝ) ^ (1 / 6 : ℝ) := by
      have hbij : ∑ n ∈ Finset.Ioc 0 (m - 1), ((m - n : ℕ) : ℝ) ^ (-σ) =
          ∑ k ∈ Finset.Ioc 0 (m - 1), (k : ℝ) ^ (-σ) := by
        apply Finset.sum_bij (fun n _ => m - n)
        · intro n hn; simp only [Finset.mem_Ioc] at hn ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Ioc] at ha hb; omega
        · intro k hk; refine ⟨m - k, ?_, ?_⟩
          · simp only [Finset.mem_Ioc] at hk ⊢; omega
          · simp only [Finset.mem_Ioc] at hk; omega
        · intro _ _; rfl
      rw [hbij]; exact hsum1
    have h2pow : (2 : ℝ) ^ σ ≤ 2 := by
      calc (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [σ]; norm_num)
        _ = 2 := Real.rpow_one 2
    calc ∑ n ∈ Finset.Ioc 0 (m - 1), 2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ)
        = 2 * (m : ℝ) ^ (1 - σ) * ∑ n ∈ Finset.Ioc 0 (m - 1), (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
      _ ≤ 2 * (m : ℝ) ^ (1 - σ) * ∑ n ∈ Finset.Ioc 0 (m - 1),
            ((2 / (m : ℝ)) * (n : ℝ) ^ (-σ) + (2 / (m : ℝ)) ^ σ * ((m - n : ℕ) : ℝ) ^ (-σ)) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = 2 * (m : ℝ) ^ (1 - σ) *
            ((2 / (m : ℝ)) * (∑ n ∈ Finset.Ioc 0 (m - 1), (n : ℝ) ^ (-σ)) +
             (2 / (m : ℝ)) ^ σ * (∑ n ∈ Finset.Ioc 0 (m - 1), ((m - n : ℕ) : ℝ) ^ (-σ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (m : ℝ) ^ (1 - σ) *
            ((2 / (m : ℝ)) * (6 * (m : ℝ) ^ (1 / 6 : ℝ)) +
             (2 / (m : ℝ)) ^ σ * (6 * (m : ℝ) ^ (1 / 6 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_left hsum1 (by positivity))
            (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      _ ≤ 48 * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have h1 : 2 * (m : ℝ) ^ (1 - σ) * ((2 / (m : ℝ)) * (6 * (m : ℝ) ^ (1 / 6 : ℝ))) ≤
              24 * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have heq : 2 * (m : ℝ) ^ (1 - σ) * ((2 / (m : ℝ)) * (6 * (m : ℝ) ^ (1 / 6 : ℝ))) =
                24 * (m : ℝ) ^ (-(2 / 3 : ℝ)) := by
              rw [show 2 / (m : ℝ) = 2 * (m : ℝ) ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one, div_eq_mul_inv]]
              calc _ = 24 * ((m : ℝ) ^ (1 - σ) * (m : ℝ) ^ (-(1 : ℝ)) * (m : ℝ) ^ (1 / 6 : ℝ)) := by ring
                _ = 24 * (m : ℝ) ^ ((1 - σ) + (-1) + (1 / 6 : ℝ)) := by
                    rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
                _ = 24 * (m : ℝ) ^ (-(2 / 3 : ℝ)) := by congr 2; dsimp [σ]; norm_num
            rw [heq]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)) (by norm_num)
          have h2 : 2 * (m : ℝ) ^ (1 - σ) * ((2 / (m : ℝ)) ^ σ * (6 * (m : ℝ) ^ (1 / 6 : ℝ))) ≤
              24 * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.div_rpow two_pos.le hm_pos.le]
            have heq : 2 * (m : ℝ) ^ (1 - σ) * (((2 : ℝ) ^ σ / (m : ℝ) ^ σ) * (6 * (m : ℝ) ^ (1 / 6 : ℝ))) =
                12 * (2 : ℝ) ^ σ * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
              calc _ = 12 * (2 : ℝ) ^ σ * ((m : ℝ) ^ (1 - σ) * (m : ℝ) ^ (-σ) * (m : ℝ) ^ (1 / 6 : ℝ)) := by ring
                _ = 12 * (2 : ℝ) ^ σ * (m : ℝ) ^ ((1 - σ) + (-σ) + (1 / 6 : ℝ)) := by
                    rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
                _ = 12 * (2 : ℝ) ^ σ * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by congr 2; dsimp [σ]; norm_num
            rw [heq]
            have : 12 * (2 : ℝ) ^ σ ≤ 24 := by linarith
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hm_pos.le _)
          linarith
  -- Sum over m ∈ Ioc 0 M: 2 * ∑ 48 * m^(-1/2) ≤ 96 * 2 * M^(1/2) = 192 * √2 * T ≤ 297 * T
  have hoff_le : 2 * (∑ m ∈ Finset.Ioc 0 M, ∑ n ∈ Finset.Ioc 0 (m - 1),
      2 * (m : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-σ) / ((m - n : ℕ) : ℝ)) ≤ 297 * (T : ℝ) := by
    have h1 := sum_rpow_sub_one_le (1 / 2) (by norm_num) (by norm_num) M
    have hexp : ∀ k : ℕ, (k : ℝ) ^ (-(1 / 2 : ℝ)) = (k : ℝ) ^ ((1 / 2 : ℝ) - 1) := by
      intro k; congr 1; norm_num
    have hM_sqrt : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * (T : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (M : ℝ) ≤ ((3 / 2 : ℝ) * (T : ℝ)) ^ 2 := by
        dsimp [M]; push_cast; nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
    calc 2 * (∑ m ∈ Finset.Ioc 0 M, ∑ n ∈ Finset.Ioc 0 (m - 1), _)
        ≤ 2 * (∑ m ∈ Finset.Ioc 0 M, 48 * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hoff_inner) (by norm_num)
      _ = 96 * ∑ m ∈ Finset.Ioc 0 M, (m : ℝ) ^ ((1 / 2 : ℝ) - 1) := by
          simp_rw [hexp, ← Finset.mul_sum]; ring
      _ ≤ 96 * ((1 / (1 / 2 : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 192 * (M : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ ≤ 192 * ((3 / 2 : ℝ) * (T : ℝ)) := mul_le_mul_of_nonneg_left hM_sqrt (by norm_num)
      _ = 288 * (T : ℝ) := by ring
      _ ≤ 297 * (T : ℝ) := by linarith
  exact hsum_le.trans ((add_le_add hdiag_le hoff_le).trans (by linarith))

-- Step 4: Therefore for every T ≥ 2, ∃ t ∈ [T, 2T] with ‖η t‖ ≤ 23
private lemma exists_small_eta (η : ℝ → ℂ)
    (hη : ∀ t, Tendsto (partialEta (5 / 6) t) atTop (𝓝 (η t)))
    (T : ℕ) (hT : 2 ≤ T) :
    ∃ t : ℝ, (T : ℝ) ≤ t ∧ t ≤ 2 * (T : ℝ) ∧ ‖η t‖ ≤ 23 := by
  set M : ℕ := 2 * T ^ 2
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  -- First show ∃ t ∈ [T, 2T] with ‖partialEta (5/6) t M‖ ≤ 18
  have hex : ∃ t : ℝ, (T : ℝ) ≤ t ∧ t ≤ 2 * (T : ℝ) ∧ ‖partialEta (5 / 6) t M‖ ≤ 18 := by
    by_contra hall
    push Not at hall
    have hge : ∀ t ∈ Set.Icc (T : ℝ) (2 * (T : ℝ)), (324 : ℝ) ≤ ‖partialEta (5 / 6) t M‖ ^ 2 := by
      intro t ht
      have h18 := hall t ht.1 ht.2
      nlinarith [norm_nonneg (partialEta (5 / 6) t M)]
    have hint_rhs : IntervalIntegrable (fun t => ‖partialEta (5 / 6) t M‖ ^ 2) volume (T : ℝ) (2 * (T : ℝ)) := by
      simp_rw [norm_sq_partialEta (5 / 6) _ M]
      exact (continuous_finsetSum _ (fun n _ => continuous_finsetSum _ (fun m _ =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by linarith : (T : ℝ) ≤ 2 * (T : ℝ))
      (intervalIntegrable_const (μ := volume)) hint_rhs hge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hms := mean_square_bound T hT
    linarith
  obtain ⟨t, ht1, ht2, hSM⟩ := hex
  refine ⟨t, ht1, ht2, ?_⟩
  -- Pass tail bound to the limit N → ∞
  have htail_lim : ‖η t - partialEta (5 / 6) t M‖ ≤ 5 := by
    have hlim : Tendsto (fun N => ‖partialEta (5 / 6) t N - partialEta (5 / 6) t M‖)
        atTop (𝓝 ‖η t - partialEta (5 / 6) t M‖) :=
      ((hη t).sub_const _).norm
    exact le_of_tendsto hlim (eventually_atTop.mpr ⟨M, fun N hN => partialEta_tail_bound T hT t ht1 ht2 N hN⟩)
  calc ‖η t‖ = ‖(η t - partialEta (5 / 6) t M) + partialEta (5 / 6) t M‖ := by ring_nf
    _ ≤ ‖η t - partialEta (5 / 6) t M‖ + ‖partialEta (5 / 6) t M‖ := norm_add_le _ _
    _ ≤ 5 + 18 := add_le_add htail_lim hSM
    _ = 23 := by norm_num

-- Final disproof!
theorem disproof : ¬ (∀ σ : ℝ, 0.6 < σ → σ < 0.9 →
    ∃ η : ℝ → ℂ, (∀ t, Tendsto (partialEta σ t) atTop (𝓝 (η t))) ∧
      ∃ c : ℝ, 0 < c ∧
        liminf (fun t : ℝ => ‖η t‖ / Real.sqrt (Real.log (Real.log t))) atTop = c) := by
  intro hmain
  obtain ⟨η, hη, c, hc, hlim⟩ := hmain (5 / 6) (by norm_num) (by norm_num)
  set f : ℝ → ℝ := fun t => ‖η t‖ / Real.sqrt (Real.log (Real.log t))
  have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := fun t => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hfreq : ∃ᶠ t in atTop, f t ≤ c / 2 := by
    rw [Filter.frequently_atTop]
    intro R
    -- Pick T : ℕ large enough that T ≥ max 2 R and √(log (log T)) ≥ 46 / c + 1
    have htend : Tendsto (fun x : ℝ => Real.sqrt (Real.log (Real.log x))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (max (46 / c + 1) 1))
    set T : ℕ := max 2 (max (Nat.ceil R) (Nat.ceil B))
    have hT2 : 2 ≤ T := le_max_left _ _
    have hTR : R ≤ (T : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 2 _))
    have hTB : B ≤ (T : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 2 _))
    obtain ⟨t, ht1, _, hηt⟩ := exists_small_eta η hη T hT2
    refine ⟨t, hTR.trans ht1, ?_⟩
    have hden : max (46 / c + 1) 1 ≤ Real.sqrt (Real.log (Real.log t)) := hB t (hTB.trans ht1)
    have hden_pos : 0 < Real.sqrt (Real.log (Real.log t)) := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hden)
    have hden_ge : 46 / c ≤ Real.sqrt (Real.log (Real.log t)) := by linarith [le_max_left (46 / c + 1) 1]
    dsimp [f]
    rw [div_le_iff₀ hden_pos]
    have hmul : (c / 2) * (46 / c) = 23 := by field_simp [hc.ne']; ring
    have hle : 23 ≤ (c / 2) * Real.sqrt (Real.log (Real.log t)) := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
    linarith
  have hbd : IsBoundedUnder (· ≥ ·) atTop f := ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hf_nonneg)⟩
  have hle : liminf f atTop ≤ c / 2 := Filter.liminf_le_of_frequently_le hfreq hbd
  linarith

end Disproof381075

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381075.main) :=
  Disproof381075.disproof
