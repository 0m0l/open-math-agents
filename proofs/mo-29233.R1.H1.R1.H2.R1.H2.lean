import OMAReductions.R_mo_29233_R1_H1_R1_H2_R1

/-!
Proves `OMA.R_mo_29233_R1_H1_R1_H2_R1.H2`: pointwise primary-peak ratio bounds
for `1 ≤ j ≤ 13` on `|θ| ≤ (11 / 20) / L` (`‖tD‖ ≤ bD j * ‖P0‖` and
`‖((1 - q)/(1 - q^(3j+1))) * tD‖ ≤ bE j * ‖P0‖`).
-/

namespace BorweinH2

open Finset

/-- `q`-Pochhammer symbol `(q^s; q^s)_m = ∏_{i=0}^{m-1} (1 - q^(s*(i+1)))` over any `CommRing`. -/
def qfac {R : Type*} [CommRing R] (q : R) (s m : ℕ) : R :=
  ∏ i ∈ Finset.range m, (1 - q ^ (s * (i + 1)))

lemma qfac_zero {R : Type*} [CommRing R] (q : R) (s : ℕ) : qfac q s 0 = 1 := by
  simp [qfac]

lemma qfac_succ {R : Type*} [CommRing R] (q : R) (s m : ℕ) :
    qfac q s (m + 1) = qfac q s m * (1 - q ^ (s * (m + 1))) := by
  simp [qfac, Finset.prod_range_succ]

lemma qfac_ne_zero {K : Type*} [Field K] (q : K) (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    (s m : ℕ) (hs : s ≠ 0) : qfac q s m ≠ 0 := by
  unfold qfac
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hreg _ (by positivity)

/-- Field formula `termD` matching `polyD_j`. -/
def termD {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 < n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j + 1) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

private def P0c (q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.Icc 2 (n - 1), (1 + q ^ k + q ^ (2 * k))

private lemma termD_zero (q : ℂ) (hreg : ∀ k : ℕ, k ≠ 0 → (1 : ℂ) - q ^ k ≠ 0)
    (n : ℕ) (hn : 2 ≤ n) : termD q n 0 = P0c q n := by
  unfold termD P0c
  rw [if_pos (by omega : 3 * 0 + 1 < n)]
  simp only [mul_zero, add_zero, zero_add, Nat.zero_pow (by omega : 0 < 2), pow_zero, one_mul,
    Nat.sub_zero, qfac, Finset.range_zero, Finset.prod_empty, mul_one, Finset.range_one,
    Finset.prod_singleton, pow_one]
  have hden1 : (∏ i ∈ Finset.range (n - 1), ((1 : ℂ) - q ^ (i + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hreg _ (by omega)
  have hden2 : (1 : ℂ) - q ^ 3 ≠ 0 := hreg 3 (by omega)
  rw [div_eq_iff (mul_ne_zero hden1 hden2)]
  have hfac : ∀ i : ℕ, (1 : ℂ) - q ^ (3 * (i + 1)) =
      (1 - q ^ (i + 1)) * (1 + q ^ (i + 1) + q ^ (2 * (i + 1))) := fun i => by
    rw [show 3 * (i + 1) = (i + 1) * 3 by ring, show 2 * (i + 1) = (i + 1) * 2 by ring,
      pow_mul, pow_mul]; ring
  have hprod_eq : ∏ i ∈ Finset.range (n - 1), ((1 : ℂ) - q ^ (3 * (i + 1))) =
      (∏ i ∈ Finset.range (n - 1), (1 - q ^ (i + 1))) *
      (∏ i ∈ Finset.range (n - 1), (1 + q ^ (i + 1) + q ^ (2 * (i + 1)))) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hfac i
  have hP_split : ∏ i ∈ Finset.range (n - 1), ((1 : ℂ) + q ^ (i + 1) + q ^ (2 * (i + 1))) =
      (1 + q + q ^ 2) * ∏ k ∈ Finset.Icc 2 (n - 1), (1 + q ^ k + q ^ (2 * k)) := by
    have hbij : ∏ i ∈ Finset.range (n - 1), ((1 : ℂ) + q ^ (i + 1) + q ^ (2 * (i + 1))) =
        ∏ k ∈ Finset.Icc 1 (n - 1), (1 + q ^ k + q ^ (2 * k)) := by
      apply Finset.prod_bij (fun i _ => i + 1)
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hI : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), pow_one, mul_one]
  rw [hprod_eq, hP_split]
  have h13 : (1 : ℂ) - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
  rw [h13]; ring

noncomputable def wFn (x : ℝ) : ℝ := (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2

private lemma wFn_le (x : ℝ) : wFn x ≤ 6 / 5 := by
  unfold wFn
  have hd : (0 : ℝ) < (1 + x + x ^ 2) ^ 2 := by
    have : (0 : ℝ) < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
    positivity
  rw [div_le_iff₀ hd]
  nlinarith [sq_nonneg (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2), sq_nonneg (x ^ 2)]

noncomputable def LSaddle (n : ℕ) (r : ℝ) : ℝ := (1 - r ^ n) / (1 - r)

private lemma one_add_x_add_sq_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x + x ^ 2 := by nlinarith

lemma LSaddle_eq_sum {n : ℕ} {r : ℝ} (hr : r ≠ 1) :
    LSaddle n r = ∑ k ∈ Finset.range n, r ^ k := by
  unfold LSaddle
  rw [geom_sum_eq hr]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne, hne']; ring

lemma LSaddle_ge_of_r_ge {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r)
    (hr1 : r < 1) : (206 / 10 : ℝ) ≤ LSaddle n r := by
  rw [LSaddle_eq_sum hr1.ne]
  have hsub : Finset.range 101 ⊆ Finset.range n := Finset.range_mono hn
  have hge1 : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k ≤ ∑ k ∈ Finset.range n, r ^ k := by
    calc ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range 101, r ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by norm_num) hr0 k
      _ ≤ ∑ k ∈ Finset.range n, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg (by linarith) k
  have hgeom : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k =
      (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [geom_sum_eq (by norm_num)]; ring
  have hpow : (95183 / 100000 : ℝ) ^ 101 ≤ 1 / 140 := by
    have h10 : (95183 / 100000 : ℝ) ^ 10 ≤ 611 / 1000 := by norm_num
    have h100 : (95183 / 100000 : ℝ) ^ 100 ≤ (611 / 1000 : ℝ) ^ 10 := by
      rw [show (100 : ℕ) = 10 * 10 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h10 10
    have h101 : (95183 / 100000 : ℝ) ^ 101 ≤ (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h100 (by norm_num)
    have hfin : (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) ≤ 1 / 140 := by norm_num
    linarith
  have hval : (206 / 10 : ℝ) ≤ (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 95183 / 100000)]
    linarith
  linarith

lemma r_pow_mul_k_sq_le_LSaddle_sq {n k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hk : k < n) :
    r ^ k * (k : ℝ) ^ 2 ≤ (LSaddle n r) ^ 2 := by
  have hL : LSaddle n r = ∑ i ∈ Finset.range n, r ^ i := LSaddle_eq_sum hr1.ne
  have hL_ge : ∑ i ∈ Finset.range k, r ^ i ≤ LSaddle n r := by
    rw [hL]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le) fun i _ _ => pow_nonneg hr0 i
  have hpair : (k : ℝ) * Real.sqrt (r ^ k) ≤ ∑ i ∈ Finset.range k, r ^ i := by
    have hrev : ∑ i ∈ Finset.range k, r ^ i = ∑ i ∈ Finset.range k, r ^ (k - 1 - i) := by
      exact (Finset.sum_range_reflect (fun i => r ^ i) k).symm
    have h2 : 2 * ∑ i ∈ Finset.range k, r ^ i =
        ∑ i ∈ Finset.range k, (r ^ i + r ^ (k - 1 - i)) := by
      rw [two_mul, Finset.sum_add_distrib, ← hrev]
    have hterm : ∀ i ∈ Finset.range k, 2 * Real.sqrt (r ^ k) ≤ r ^ i + r ^ (k - 1 - i) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      have hsq : 0 ≤ (Real.sqrt (r ^ i) - Real.sqrt (r ^ (k - 1 - i))) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (r ^ i) * Real.sqrt (r ^ (k - 1 - i)) = Real.sqrt (r ^ (k - 1)) := by
        rw [← Real.sqrt_mul (pow_nonneg hr0 i), ← pow_add, show i + (k - 1 - i) = k - 1 by omega]
      have hle_k : Real.sqrt (r ^ k) ≤ Real.sqrt (r ^ (k - 1)) := by
        apply Real.sqrt_le_sqrt
        have h1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        nlinarith [pow_nonneg hr0 (k - 1)]
      rw [sub_sq, Real.sq_sqrt (pow_nonneg hr0 _), Real.sq_sqrt (pow_nonneg hr0 _)] at hsq
      linarith
    have hsum_ge := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
    linarith
  have hnn : 0 ≤ (k : ℝ) * Real.sqrt (r ^ k) := by positivity
  have hle := le_trans hpair hL_ge
  have hsq := pow_le_pow_left₀ hnn hle 2
  rwa [mul_pow, Real.sq_sqrt (pow_nonneg hr0 k), mul_comm] at hsq


private lemma sin_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u := by
  have hmono : MonotoneOn (fun t => t - Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_sin).continuousOn
    · intro x _; exact ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun t => t - Real.sin t) (1 - Real.cos x) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
      rw [hd.deriv]
      linarith [Real.cos_le_one x]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  simp only [Real.sin_zero, sub_zero] at h
  linarith

lemma one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith); rwa [Real.cos_neg, neg_sq] at this
  intro t ht
  have hmono : MonotoneOn (fun x => x ^ 2 / 2 - (1 - Real.cos x)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos)).continuousOn
    · intro x _
      exact (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hd : HasDerivAt (fun y => y ^ 2 / 2 - (1 - Real.cos y)) (x - Real.sin x) x := by
        have h1 := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x))
        have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 - (0 - -Real.sin x) = x - Real.sin x := by
          norm_num
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [sin_le_self_of_nonneg (Set.mem_Ici.mp (interior_subset hx))]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  simp only [Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h
  linarith

/-- Normalized squared modulus `M_2(x, u) = |1 + x e^{iu} + x^2 e^{2iu}|^2 / (1 + x + x^2)^2`. -/
noncomputable def M2Fn (x u : ℝ) : ℝ :=
  1 - 2 * x * wFn x * (1 - Real.cos u) + 4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2


lemma norm_sq_one_add_add_sq (x u : ℝ) (hx : 0 ≤ x) :
    ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 =
      (1 + x + x ^ 2) ^ 2 * M2Fn x u := by
  have hre : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)).re =
      1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    simp [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  have him : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)).im =
      x * Real.sin u + x ^ 2 * Real.sin (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    simp [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  unfold M2Fn wFn
  have hD : (1 + x + x ^ 2) ^ 2 ≠ 0 := (pow_pos (one_add_x_add_sq_pos hx) 2).ne'
  have hc2 : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := Real.cos_two_mul u
  have hs2 : Real.sin (2 * u) = 2 * Real.sin u * Real.cos u := Real.sin_two_mul u
  have hcs : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  rw [hc2, hs2]
  field_simp [hD]
  linear_combination (x ^ 2 + 4 * x ^ 3 * Real.cos u + 4 * x ^ 4 * Real.cos u ^ 2) * hcs


lemma M2Fn_ge_63_100 {x u : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    (63 / 100 : ℝ) ≤ M2Fn x u := by
  unfold M2Fn
  have hs : 1 - Real.cos u ≤ u ^ 2 / 2 := one_sub_cos_le_half_sq u
  have hw_nn : 0 ≤ wFn x := by unfold wFn; positivity
  have hw_le : wFn x ≤ 6 / 5 := wFn_le x
  have hsq : 0 ≤ 4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2 := by positivity
  have hprod : 2 * x * wFn x * (1 - Real.cos u) ≤ x * wFn x * u ^ 2 := by
    have : 0 ≤ 2 * x * wFn x := by positivity
    nlinarith
  have hxw : x * wFn x * u ^ 2 ≤ (6 / 5 : ℝ) * (11 / 20) ^ 2 := by
    have h1 : x * wFn x * u ^ 2 = wFn x * (x * u ^ 2) := by ring
    rw [h1]
    exact mul_le_mul hw_le hxu (by positivity) (by norm_num)
  linarith


private lemma poly_H1_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 121 / 800) :
    0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * x) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * x) := by
  set v := (800 / 121 : ℝ) * x
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
  have hid : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * x) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * x) =
      (981 / 2500 : ℝ) * (1 - v) ^ 4 + (981 / 625 : ℝ) * v * (1 - v) ^ 3 +
      (717083679 / 320000000 : ℝ) * v ^ 2 * (1 - v) ^ 2 +
      (214811679 / 160000000 : ℝ) * v ^ 3 * (1 - v) +
      (285790058862261 / 1024000000000000 : ℝ) * v ^ 4 := by dsimp only [v]; ring
  rw [hid]; positivity

private lemma poly_H2_nonneg {x : ℝ} (hx0 : 121 / 800 ≤ x) :
    0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800)) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * (121 / 800)) := by
  set y := x - 121 / 800
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith
  have hid : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800)) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * (121 / 800)) =
      (285790058862261 / 1024000000000000 : ℝ) +
      (1894157709741 / 320000000000 : ℝ) * y +
      (226770063 / 800000000 : ℝ) * y ^ 2 +
      (3511101 / 500000 : ℝ) * y ^ 3 + (981 / 2500 : ℝ) * y ^ 4 := by dsimp only [y]; ring
  rw [hid]; positivity


/-- Region S(0.55) bound `|1 / (1 + z + z^2)| ≤ 6 / 5`. -/
lemma norm_inv_P_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    ‖((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))⁻¹‖ ≤ 6 / 5 := by
  rw [norm_inv]
  have hsq := norm_sq_one_add_add_sq x u hx0
  have hM := M2Fn_ge_63_100 hx0 hx1 hxu
  have hD : 1 ≤ 1 + x + x ^ 2 := by nlinarith
  have hnorm_sq : (25 / 36 : ℝ) ≤ ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 := by
    -- Actually `(1 + x + x^2)^2 * M2 ≥ (1 + x + x^2)^2 - 2*(1+4x+x^2)*(121/800) ≥ 6975/10000 > 25/36`!
    rw [hsq]
    unfold M2Fn wFn
    have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
    have hs : x * (1 - Real.cos u) ≤ 121 / 800 := by
      have := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq u) hx0
      linarith
    have hrew : (1 + x + x ^ 2) ^ 2 *
        (1 - 2 * x * ((1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2) * (1 - Real.cos u) +
          4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2) =
        (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) +
          4 * (x * (1 - Real.cos u)) ^ 2 := by
      field_simp [hD_pos.ne']
    rw [hrew]
    have h4 : 0 ≤ 4 * (x * (1 - Real.cos u)) ^ 2 := by positivity
    have hW : 0 ≤ 1 + 4 * x + x ^ 2 := by positivity
    have hlin : (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) ≤
        (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) := by nlinarith
    have hpoly : (25 / 36 : ℝ) ≤ (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) := by
      nlinarith [sq_nonneg x]
    linarith
  have hnorm_ge : (5 / 6 : ℝ) ≤ ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ := by
    have hnn := norm_nonneg ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))
    nlinarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Region S(0.55) bound `|(1 - z)^2 / (1 + z + z^2)| ≤ 118 / 100` (for `|u| ≤ π`). -/
lemma norm_one_sub_sq_div_P_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu_pi : |u| ≤ Real.pi) (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    ‖((1 : ℂ) - (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) ^ 2 /
      ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
        (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))‖ ≤ 118 / 100 := by
  set z : ℂ := (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I)
  have hnum_sq : ‖(1 : ℂ) - z‖ ^ 2 = (1 - x) ^ 2 + 2 * x * (1 - Real.cos u) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - z).re = 1 - x * Real.cos u := by
      dsimp only [z]; simp [Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - z).im = -(x * Real.sin u) := by
      dsimp only [z]; simp [Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hcs := Real.sin_sq_add_cos_sq u
    linear_combination x ^ 2 * hcs
  have hP_sq : ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 =
      (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) +
        4 * (x * (1 - Real.cos u)) ^ 2 := by
    have h1 := norm_sq_one_add_add_sq x u hx0
    have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
    rw [h1]; unfold M2Fn wFn; field_simp [hD_pos.ne']
  set s := 1 - Real.cos u
  have hs0 : 0 ≤ s := by linarith [Real.cos_le_one u]
  have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos u]
  have hxs_ub : x * s ≤ 121 / 800 := by
    have := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq u) hx0; linarith
  have hP_pos : 0 < ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ := by
    have h1 := norm_sq_one_add_add_sq x u hx0
    have hM := M2Fn_ge_63_100 hx0 hx1 hxu
    have hD : 1 ≤ 1 + x + x ^ 2 := by nlinarith
    have h2 : 0 < ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 := by
      dsimp only [z]; rw [h1]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at h2; simp at h2)
  rw [norm_div, norm_pow, div_le_iff₀ hP_pos]
  suffices hsq_ineq : (((1 - x) ^ 2 + 2 * (x * s)) ^ 2) ≤
      (118 / 100 : ℝ) ^ 2 *
        ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2) by
    have hL : (‖(1 : ℂ) - z‖ ^ 2) ^ 2 ≤ ((118 / 100 : ℝ) *
        ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖) ^ 2 := by
      rw [hnum_sq, mul_pow, hP_sq]; dsimp only [s] at hsq_ineq
      have hrew : (1 - x) ^ 2 + 2 * x * (1 - Real.cos u) = (1 - x) ^ 2 + 2 * (x * (1 - Real.cos u)) := by ring
      rw [hrew]; exact hsq_ineq
    nlinarith [sq_nonneg ‖(1 : ℂ) - z‖, hP_pos]
  by_cases hs1 : s ≤ 1
  · set t := x * s
    have ht0 : 0 ≤ t := mul_nonneg hx0 hs0
    have htx : t ≤ x := by nlinarith
    have hdrop : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t) -
        ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * t) ≤
        (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t + 4 * t ^ 2) -
        ((1 - x) ^ 2 + 2 * t) ^ 2 := by
      have : 0 ≤ ((118 / 100 : ℝ) ^ 2 - 1) * (4 * t ^ 2) := by positivity
      linarith
    suffices hlin : 0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t) -
        ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * t) by linarith
    have hslope : 0 ≤ (118 / 100 : ℝ) ^ 2 * 2 * (1 + 4 * x + x ^ 2) + 4 * (1 - x) ^ 2 := by positivity
    by_cases hx_sm : x ≤ 121 / 800
    · have h1 := mul_nonneg hslope (by linarith : 0 ≤ x - t)
      have h2 := poly_H1_nonneg hx0 hx_sm
      linarith
    · have h1 := mul_nonneg hslope (by linarith : 0 ≤ 121 / 800 - t)
      have h2 := poly_H2_nonneg (le_of_not_ge hx_sm)
      linarith
  · have hs_gt : 1 < s := lt_of_not_ge hs1
    have hcos_neg : Real.cos |u| < 0 := by
      rw [Real.cos_abs]; linarith
    have habsu_gt : Real.pi / 2 < |u| := by
      by_contra hle
      push Not at hle
      have hnn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg u, Real.pi_pos], hle⟩
      linarith
    have habsu_ge : s + 1 / 2 ≤ |u| := by
      have hsin_eq : s - 1 = Real.sin (|u| - Real.pi / 2) := by
        rw [Real.sin_sub_pi_div_two, Real.cos_abs]; dsimp only [s]; ring
      have hsin_le : Real.sin (|u| - Real.pi / 2) ≤ |u| - Real.pi / 2 :=
        sin_le_self_of_nonneg (by linarith)
      have hpi := Real.pi_gt_three
      linarith
    have hx_s : x * (s + 1 / 2) ^ 2 ≤ 121 / 400 := by
      have hsq : (s + 1 / 2) ^ 2 ≤ u ^ 2 := by
        have := pow_le_pow_left₀ (by linarith : 0 ≤ s + 1 / 2) habsu_ge 2
        rwa [sq_abs] at this
      have := mul_le_mul_of_nonneg_left hsq hx0
      linarith
    have hx_le : x ≤ 121 / 900 := by
      have h94 : (9 / 4 : ℝ) ≤ (s + 1 / 2) ^ 2 := by nlinarith only [hs_gt]
      nlinarith only [hx0, hx_s, h94]
    -- Upper bound `(1 - x)^2 + 2*x*s = 1 + x*(2*s - 2 + x) ≤ 1 + (35/100)*x*(s+1/2)^2 ≤ 1 + 4235/40000`
    have hnum_ub : (1 - x) ^ 2 + 2 * (x * s) ≤ 1106 / 1000 := by
      have h1 : 2 * s - 2 + x ≤ (35 / 100 : ℝ) * (s + 1 / 2) ^ 2 := by
        nlinarith only [hx_le, sq_nonneg (s - 33 / 14)]
      have h2 : x * (2 * s - 2 + x) ≤ (35 / 100 : ℝ) * (x * (s + 1 / 2) ^ 2) := by
        nlinarith only [hx0, h1]
      nlinarith only [hx_s, h2]
    -- Lower bound `P2 ≥ 88 / 100`
    have hP2_lb : 88 / 100 ≤ (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2 := by
      have hxs1 : 2 * x * (s - 1) ≤ (8 / 25 : ℝ) * (x * (s + 1 / 2) ^ 2) := by
        have h6 : (25 / 4 : ℝ) * (s - 1) ≤ (s + 1 / 2) ^ 2 := by
          have hprod : 0 ≤ (2 - s) * (13 / 4 - s) := mul_nonneg (by linarith only [hs2]) (by linarith only [hs2])
          nlinarith only [hprod]
        nlinarith only [hx0, h6]
      have hrew : (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2 =
          1 - 2 * x * (s - 1) + x ^ 2 * (3 - 8 * s + 4 * s ^ 2) + 2 * x ^ 3 * (1 - s) + x ^ 4 := by ring
      rw [hrew]
      have h384 : -1 ≤ 3 - 8 * s + 4 * s ^ 2 := by nlinarith only [sq_nonneg (2 * s - 2)]
      have h1ms : -1 ≤ 1 - s := by linarith only [hs2]
      have hx2 : x ^ 2 ≤ (121 / 900 : ℝ) ^ 2 := by nlinarith only [hx0, hx_le]
      have hx3 : x ^ 3 ≤ (121 / 900 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx_le 3
      have hterm2 : -(121 / 900 : ℝ) ^ 2 ≤ x ^ 2 * (3 - 8 * s + 4 * s ^ 2) := by
        nlinarith only [sq_nonneg x, hx2, h384]
      have hterm3 : -2 * (121 / 900 : ℝ) ^ 3 ≤ 2 * x ^ 3 * (1 - s) := by
        nlinarith only [pow_nonneg hx0 3, hx3, h1ms]
      nlinarith only [hx_s, hxs1, hterm2, hterm3, pow_nonneg hx0 4]
    have hnum_nn : 0 ≤ (1 - x) ^ 2 + 2 * (x * s) := by positivity
    nlinarith only [hnum_nn, hnum_ub, hP2_lb]

-- ---- Section 4D: Gaussian Integrals & Primary Peak `ε_0` Lower Bound ----


-- ---- Section 4E: Small `1 ≤ j ≤ J0` on Primary Peak (`ε_1`) ----

private lemma norm_one_sub_sq_div_P_le_all {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    ‖((1 : ℂ) - (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) ^ 2 /
      ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
        (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))‖ ≤ 118 / 100 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set k : ℤ := ⌊u / (2 * Real.pi) + 1 / 2⌋
  set u' : ℝ := u - (k : ℝ) * (2 * Real.pi)
  have hfl : (k : ℝ) ≤ u / (2 * Real.pi) + 1 / 2 := Int.floor_le _
  have hlt : u / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hu'_pi : |u'| ≤ Real.pi := by
    rw [abs_le]
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ (u / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hfl (by positivity)
    have h2 : (u / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) ≤ ((k : ℝ) + 1) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hlt.le (by positivity)
    have h3 : (u / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = u + Real.pi := by field_simp [hpi.ne']
    rw [h3] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hu'_le : |u'| ≤ |u| := by
    by_cases hk0 : k = 0
    · simp [u', hk0]
    · suffices Real.pi ≤ |u| by linarith
      by_contra hlt'
      push Not at hlt'
      have habs := abs_lt.mp hlt'
      have hdiv1 : -(1 / 2 : ℝ) < u / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith
      have hdiv2 : u / (2 * Real.pi) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith
      have hk_eq : k = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
      exact hk0 hk_eq
  have hxu' : x * u' ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
    have hsq : u' ^ 2 ≤ u ^ 2 := sq_le_sq.mpr hu'_le
    exact le_trans (mul_le_mul_of_nonneg_left hsq hx0) hxu
  have hexp1 : Complex.exp ((u' : ℂ) * Complex.I) = Complex.exp ((u : ℂ) * Complex.I) := by
    have harg : (u' : ℂ) * Complex.I = (u : ℂ) * Complex.I + (((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      dsimp only [u']; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp2 : Complex.exp (2 * (u' : ℂ) * Complex.I) = Complex.exp (2 * (u : ℂ) * Complex.I) := by
    rw [show 2 * (u' : ℂ) * Complex.I = (u' : ℂ) * Complex.I + (u' : ℂ) * Complex.I by ring,
        show 2 * (u : ℂ) * Complex.I = (u : ℂ) * Complex.I + (u : ℂ) * Complex.I by ring,
        Complex.exp_add, Complex.exp_add, hexp1]
  rw [← hexp1, ← hexp2]
  exact norm_one_sub_sq_div_P_le hx0 hx1 hu'_pi hxu'

private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx0 : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := by
    intro t ht
    have hmono : MonotoneOn (fun y : ℝ => Real.cos y - 1 + y ^ 2 / 2) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((Real.continuous_cos.sub continuous_const).add ((continuous_pow 2).div_const 2)).continuousOn
      · intro y _
        exact ((((Real.hasDerivAt_cos y).sub_const 1).add
          ((hasDerivAt_pow 2 y).div_const 2)).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun y : ℝ => Real.cos y - 1 + y ^ 2 / 2) (-Real.sin y + ↑2 * y ^ (2 - 1) / 2) y :=
          ((Real.hasDerivAt_cos y).sub_const 1).add ((hasDerivAt_pow 2 y).div_const 2)
        rw [hd.deriv]; simp only [Nat.reduceSub, pow_one]
        linarith [Real.sin_le hy.le]
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    simpa using this
  have hmono2 : MonotoneOn (fun y : ℝ => Real.sin y - y + y ^ 3 / 6) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((Real.continuous_sin.sub continuous_id).add ((continuous_pow 3).div_const 6)).continuousOn
    · intro y _
      exact ((((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add
        ((hasDerivAt_pow 3 y).div_const 6)).differentiableAt).differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun y : ℝ => Real.sin y - y + y ^ 3 / 6) (Real.cos y - 1 + ↑3 * y ^ (3 - 1) / 6) y :=
        ((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add ((hasDerivAt_pow 3 y).div_const 6)
      rw [hd.deriv]; simp only [Nat.reduceSub]
      have := h1 y hy.le; linarith
  have := hmono2 (Set.mem_Ici.mpr (le_refl 0)) hx0 hx0
  simp only [Real.sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at this
  linarith

private lemma norm_one_sub_pow_sq {r θ : ℝ} (hr0 : 0 < r) (a : ℕ) :
    ‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a‖ ^ 2 =
      4 * r ^ a * (Real.sinh ((a : ℝ) * (-(1 / 2 : ℝ) * Real.log r)) ^ 2 +
        Real.sin ((a : ℝ) * (θ / 2)) ^ 2) := by
  set u : ℝ := -(1 / 2 : ℝ) * Real.log r
  have hpow : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a =
      ((r ^ a : ℝ) : ℂ) * Complex.exp ((((a : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
  rw [hpow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
    Complex.sub_im, Complex.one_im, Complex.mul_im]
  have hsc := Real.sin_sq_add_cos_sq ((a : ℝ) * θ)
  have hcos2 : 1 - Real.cos ((a : ℝ) * θ) = 2 * Real.sin ((a : ℝ) * (θ / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul ((a : ℝ) * (θ / 2))
    have h2 := Real.sin_sq_add_cos_sq ((a : ℝ) * (θ / 2))
    rw [show 2 * ((a : ℝ) * (θ / 2)) = (a : ℝ) * θ by ring] at h1
    linarith
  have hsinh : 4 * r ^ a * Real.sinh ((a : ℝ) * u) ^ 2 = (1 - r ^ a) ^ 2 := by
    rw [Real.sinh_eq]
    have hexp_ra : Real.exp (-(2 * ((a : ℝ) * u))) = r ^ a := by
      have harg : -(2 * ((a : ℝ) * u)) = (a : ℝ) * Real.log r := by dsimp only [u]; ring
      rw [harg, Real.exp_nat_mul, Real.exp_log hr0]
    have h1 : Real.exp ((a : ℝ) * u) * Real.exp (-((a : ℝ) * u)) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp ((a : ℝ) * u)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add,
          show -(2 * ((a : ℝ) * u)) + ((a : ℝ) * u + (a : ℝ) * u) = 0 by ring, Real.exp_zero]
    have h3 : Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp (-((a : ℝ) * u))) ^ 2 = (r ^ a) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← hexp_ra, sq, ← Real.exp_add]
      congr 1; ring
    calc 4 * r ^ a * ((Real.exp ((a : ℝ) * u) - Real.exp (-((a : ℝ) * u))) / 2) ^ 2
        = Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp ((a : ℝ) * u)) ^ 2 -
            2 * r ^ a * (Real.exp ((a : ℝ) * u) * Real.exp (-((a : ℝ) * u))) +
            Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp (-((a : ℝ) * u))) ^ 2 := by
          rw [hexp_ra]; ring
      _ = 1 - 2 * r ^ a * 1 + (r ^ a) ^ 2 := by rw [h1, h2, h3]
      _ = (1 - r ^ a) ^ 2 := by ring
  have hsq_eq : (1 - r ^ a * Real.cos ((a : ℝ) * θ)) * (1 - r ^ a * Real.cos ((a : ℝ) * θ)) +
      (0 - (r ^ a * Real.sin ((a : ℝ) * θ) + 0)) * (0 - (r ^ a * Real.sin ((a : ℝ) * θ) + 0)) =
      (1 - r ^ a) ^ 2 + 2 * r ^ a * (1 - Real.cos ((a : ℝ) * θ)) +
        (r ^ a) ^ 2 * (Real.sin ((a : ℝ) * θ) ^ 2 + Real.cos ((a : ℝ) * θ) ^ 2 - 1) := by ring
  rw [hsq_eq, hsc, hcos2, ← hsinh]; ring

private lemma sinh_ge_self {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun y : ℝ => Real.sinh y - y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro y _; exact (((Real.hasDerivAt_sinh y).sub (hasDerivAt_id' y)).differentiableAt).differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun y : ℝ => Real.sinh y - y) (Real.cosh y - 1) y :=
        (Real.hasDerivAt_sinh y).sub (hasDerivAt_id' y)
      rw [hd.deriv]
      linarith [Real.one_le_cosh y]
  have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simpa using this

private lemma sinh_sq_add_sin_sq_ratio_of_le_u {a b u v : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hu : 0 < u) (hv : |v| ≤ u) :
    (Real.sinh (a * u) ^ 2 + Real.sin (a * v) ^ 2) /
      (Real.sinh (b * u) ^ 2 + Real.sin (b * v) ^ 2) ≤ (a / b) ^ 2 := by
  suffices h : ∀ w : ℝ, 0 ≤ w → w ≤ u →
      (Real.sinh (a * u) ^ 2 + Real.sin (a * w) ^ 2) /
        (Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2) ≤ (a / b) ^ 2 by
    have hsq : ∀ t : ℝ, Real.sin (t * |v|) ^ 2 = Real.sin (t * v) ^ 2 := by
      intro t; rcases le_total 0 v with hv0 | hv0
      · rw [abs_of_nonneg hv0]
      · rw [abs_of_nonpos hv0, mul_neg, Real.sin_neg, neg_sq]
    simpa [hsq] using h |v| (abs_nonneg v) hv
  intro w hw0 hwu
  have hxc : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * Real.cosh x - Real.sinh x := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · intro y _
        exact ((((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub
          (Real.hasDerivAt_sinh y)).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y)
            (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
          ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        rw [hd.deriv]
        have : 1 * Real.cosh y + y * Real.sinh y - Real.cosh y = y * Real.sinh y := by ring
        rw [this]; exact mul_nonneg hy.le (Real.sinh_nonneg_iff.mpr hy.le)
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simpa using this
  have hg1_mono : MonotoneOn (fun x : ℝ => (1 / 2 : ℝ) * x * Real.sinh x - Real.cosh x + 1) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((((continuous_const.mul continuous_id).mul Real.continuous_sinh).sub
        Real.continuous_cosh).add continuous_const).continuousOn
    · intro x _
      have hd1 := ((hasDerivAt_id' x).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh x)
      exact (((hd1.sub (Real.hasDerivAt_cosh x)).add_const 1).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x * Real.sinh x - Real.cosh x + 1)
          ((1 / 2 : ℝ) * 1 * Real.sinh x + (1 / 2 : ℝ) * x * Real.cosh x - Real.sinh x) x :=
        ((((hasDerivAt_id' x).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh x)).sub
          (Real.hasDerivAt_cosh x)).add_const 1
      rw [hd.deriv]; linarith [hxc x hx.le]
  have hk_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x * Real.cosh x - Real.sinh x) + (x * Real.cos x - Real.sin x) := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => (y * Real.cosh y - Real.sinh y) + (y * Real.cos y - Real.sin y))
        (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).add
          ((continuous_id.mul Real.continuous_cos).sub Real.continuous_sin)).continuousOn
      · intro y _
        have d1 := ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        have d2 := ((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)).sub (Real.hasDerivAt_sin y)
        exact ((d1.add d2).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun y : ℝ => (y * Real.cosh y - Real.sinh y) + (y * Real.cos y - Real.sin y))
            ((1 * Real.cosh y + y * Real.sinh y - Real.cosh y) +
              (1 * Real.cos y + y * -Real.sin y - Real.cos y)) y :=
          (((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)).add
            (((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)).sub (Real.hasDerivAt_sin y))
        rw [hd.deriv]
        have : (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) +
            (1 * Real.cos y + y * -Real.sin y - Real.cos y) = y * (Real.sinh y - Real.sin y) := by ring
        rw [this]
        exact mul_nonneg hy.le (by linarith [Real.sin_le hy.le, sinh_ge_self hy.le])
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simpa using this
  have hg12_nn : ∀ x : ℝ, 0 ≤ x →
      0 ≤ ((1 / 2 : ℝ) * x * Real.sinh x - Real.cosh x + 1) +
        ((1 / 2 : ℝ) * x * Real.sin x + Real.cos x - 1) := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => ((1 / 2 : ℝ) * y * Real.sinh y - Real.cosh y + 1) +
        ((1 / 2 : ℝ) * y * Real.sin y + Real.cos y - 1)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((((continuous_const.mul continuous_id).mul Real.continuous_sinh).sub
          Real.continuous_cosh).add continuous_const).add
          ((((continuous_const.mul continuous_id).mul Real.continuous_sin).add
          Real.continuous_cos).sub continuous_const)).continuousOn
      · intro y _
        have d1 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh y)).sub
          (Real.hasDerivAt_cosh y)).add_const 1
        have d2 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sin y)).add
          (Real.hasDerivAt_cos y)).sub_const 1
        exact ((d1.add d2).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have d1 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh y)).sub
          (Real.hasDerivAt_cosh y)).add_const 1
        have d2 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sin y)).add
          (Real.hasDerivAt_cos y)).sub_const 1
        have hd : HasDerivAt (fun y : ℝ => ((1 / 2 : ℝ) * y * Real.sinh y - Real.cosh y + 1) +
            ((1 / 2 : ℝ) * y * Real.sin y + Real.cos y - 1)) _ y := d1.add d2
        rw [hd.deriv]; linarith [hk_nn y hy.le]
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simpa using this
  have hF_mono : MonotoneOn (fun t : ℝ => (Real.sinh (t * u) ^ 2 + Real.sin (t * w) ^ 2) / t ^ 2)
      (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · apply ContinuousOn.div
      · exact (((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).pow 2).add
          ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).pow 2)).continuousOn
      · exact (continuous_pow 2).continuousOn
      · intro t ht; exact pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne'
    · intro t ht
      rw [interior_Ioi] at ht
      have d1 := ((Real.hasDerivAt_sinh (t * u)).comp t ((hasDerivAt_id' t).mul_const u)).pow 2
      have d2 := ((Real.hasDerivAt_sin (t * w)).comp t ((hasDerivAt_id' t).mul_const w)).pow 2
      exact (((d1.add d2).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht.ne')).differentiableAt).differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have htpos : 0 < t := ht
      have d1 := ((Real.hasDerivAt_sinh (t * u)).comp t ((hasDerivAt_id' t).mul_const u)).pow 2
      have d2 := ((Real.hasDerivAt_sin (t * w)).comp t ((hasDerivAt_id' t).mul_const w)).pow 2
      have hd : HasDerivAt (fun t : ℝ => (Real.sinh (t * u) ^ 2 + Real.sin (t * w) ^ 2) / t ^ 2) _ t :=
        (d1.add d2).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 htpos.ne')
      rw [hd.deriv]
      apply div_nonneg _ (sq_nonneg _)
      have hX : 0 ≤ 2 * t * w := by positivity
      have hXY : 2 * t * w ≤ 2 * t * u := by nlinarith
      have hge1 := hg1_mono hX (le_trans hX hXY) hXY
      have hge2 := hg12_nn (2 * t * w) hX
      have hsh2 := Real.sinh_two_mul (t * u)
      have hsn2 := Real.sin_two_mul (t * w)
      have hch2 := Real.cosh_two_mul (t * u)
      have hchsq := Real.cosh_sq' (t * u)
      have hcs2 := Real.cos_two_mul (t * w)
      have hscw := Real.sin_sq_add_cos_sq (t * w)
      rw [show 2 * (t * u) = 2 * t * u by ring] at hsh2 hch2
      rw [show 2 * (t * w) = 2 * t * w by ring] at hsn2 hcs2
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, Function.comp_apply, Pi.add_apply, Pi.pow_apply]
      have hch_eq : Real.cosh (2 * t * u) = 2 * Real.sinh (t * u) ^ 2 + 1 := by
        linarith only [hch2, hchsq]
      have hcs_eq : Real.cos (2 * t * w) = 1 - 2 * Real.sin (t * w) ^ 2 := by
        linarith only [hcs2, hscw]
      have hid : ((2 * Real.sinh (t * u) * (Real.cosh (t * u) * u) +
            2 * Real.sin (t * w) * (Real.cos (t * w) * w)) * t ^ 2 -
            (Real.sinh (t * u) ^ 2 + Real.sin (t * w) ^ 2) * (2 * t)) =
          t * (((1 / 2 : ℝ) * (2 * t * u) * Real.sinh (2 * t * u) - Real.cosh (2 * t * u) + 1) +
            ((1 / 2 : ℝ) * (2 * t * w) * Real.sin (2 * t * w) + Real.cos (2 * t * w) - 1)) := by
        rw [hsh2, hsn2, hch_eq, hcs_eq]; ring
      rw [hid]
      exact mul_nonneg htpos.le (by linarith)
  have hFab := hF_mono ha (lt_of_lt_of_le ha hab) hab
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hden_pos : 0 < Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2 := by
    have : 0 < Real.sinh (b * u) := Real.sinh_pos_iff.mpr (mul_pos hb_pos hu)
    positivity
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hFab (sq_nonneg a)
  have hL : a ^ 2 * ((Real.sinh (a * u) ^ 2 + Real.sin (a * w) ^ 2) / a ^ 2) =
      Real.sinh (a * u) ^ 2 + Real.sin (a * w) ^ 2 := by field_simp [ha.ne']
  have hR : a ^ 2 * ((Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2) / b ^ 2) =
      (a / b) ^ 2 * (Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2) := by ring
  linarith

private lemma sin_ratio_ge_div {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hbc : b * c < Real.pi / 2) :
    a / b ≤ Real.sin (a * c) / Real.sin (b * c) := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hsc : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → x * Real.cos x - Real.sin x ≤ 0 := by
    intro x hx0 hx1
    have hanti : AntitoneOn (fun y : ℝ => y * Real.cos y - Real.sin y) (Set.Icc 0 (Real.pi / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      · exact ((continuous_id.mul Real.continuous_cos).sub Real.continuous_sin).continuousOn
      · intro y _
        exact ((((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)).sub
          (Real.hasDerivAt_sin y)).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hd : HasDerivAt (fun y : ℝ => y * Real.cos y - Real.sin y)
            (1 * Real.cos y + y * -Real.sin y - Real.cos y) y :=
          ((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)).sub (Real.hasDerivAt_sin y)
        rw [hd.deriv]
        have hs := Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le (by linarith [hy.2, Real.pi_pos])
        nlinarith only [hy.1, hs]
    have := hanti ⟨le_refl 0, by positivity⟩ ⟨hx0, hx1⟩ hx0
    simpa using this
  have hanti : AntitoneOn (fun t : ℝ => Real.sin t / t) (Set.Ioo 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.pi / 2))
    · exact ContinuousOn.div Real.continuous_sin.continuousOn continuous_id.continuousOn
        (fun t ht => (Set.mem_Ioo.mp ht).1.ne')
    · intro t ht
      rw [interior_Ioo] at ht
      exact (((Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht.1.ne').differentiableAt).differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      have hd : HasDerivAt (fun t : ℝ => Real.sin t / t) ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht.1.ne'
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have := hsc t ht.1.le ht.2.le; linarith
  have hac_mem : a * c ∈ Set.Ioo 0 (Real.pi / 2) := ⟨mul_pos ha hc, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab hc.le) hbc⟩
  have hbc_mem : b * c ∈ Set.Ioo 0 (Real.pi / 2) := ⟨mul_pos hb_pos hc, hbc⟩
  have hle := hanti hac_mem hbc_mem (mul_le_mul_of_nonneg_right hab hc.le)
  have hsb_pos : 0 < Real.sin (b * c) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos hc) (by linarith [Real.pi_pos])
  rw [div_le_div_iff₀ hb_pos hsb_pos]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (mul_pos ha hc).le) (mul_pos hb_pos hc).le
  have hL : a * c * (Real.sin (b * c) / (b * c)) * (b * c) = a * c * Real.sin (b * c) := by
    field_simp [(mul_pos hb_pos hc).ne']
  have hR : a * c * (Real.sin (a * c) / (a * c)) * (b * c) = Real.sin (a * c) * (b * c) := by
    field_simp [(mul_pos ha hc).ne']
  rw [hL, hR] at hmul
  nlinarith

private lemma sinh_sq_add_sin_sq_ratio_of_le_c {a b u v c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hu : 0 < u) (hc : 0 < c) (hbc : b * c < Real.pi / 2) (hvc : |v| ≤ c) :
    (Real.sinh (a * u) ^ 2 + Real.sin (a * v) ^ 2) /
      (Real.sinh (b * u) ^ 2 + Real.sin (b * v) ^ 2) ≤ (Real.sin (a * c) / Real.sin (b * c)) ^ 2 := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hsb_pos : 0 < Real.sin (b * c) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos hc) (by linarith [Real.pi_pos])
  have hsa_nn : 0 ≤ Real.sin (a * c) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos ha hc).le
    (by linarith [mul_le_mul_of_nonneg_right hab hc.le, Real.pi_pos])
  set M : ℝ := Real.sin (a * c) / Real.sin (b * c)
  have hM_ge : a / b ≤ M := sin_ratio_ge_div ha hab hc hbc
  have hsinh_le : Real.sinh (a * u) ^ 2 ≤ M ^ 2 * Real.sinh (b * u) ^ 2 := by
    have h0 := sinh_sq_add_sin_sq_ratio_of_le_u ha hab hu (by simp [hu.le] : |(0 : ℝ)| ≤ u)
    simp only [mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h0
    have hsb_u : 0 < Real.sinh (b * u) ^ 2 := sq_pos_of_pos (Real.sinh_pos_iff.mpr (mul_pos hb_pos hu))
    have h1 : Real.sinh (a * u) ^ 2 ≤ (a / b) ^ 2 * Real.sinh (b * u) ^ 2 := (div_le_iff₀ hsb_u).mp h0
    have h2 : (a / b) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hM_ge 2
    nlinarith [hsb_u]
  have hsin_le : Real.sin (a * v) ^ 2 ≤ M ^ 2 * Real.sin (b * v) ^ 2 := by
    have hsq : ∀ t : ℝ, Real.sin (t * |v|) ^ 2 = Real.sin (t * v) ^ 2 := by
      intro t; rcases le_total 0 v with hv0 | hv0
      · rw [abs_of_nonneg hv0]
      · rw [abs_of_nonpos hv0, mul_neg, Real.sin_neg, neg_sq]
    rw [← hsq a, ← hsq b]
    set w : ℝ := |v|
    by_cases hw0 : w = 0
    · simp [hw0]
    have hw_pos : 0 < w := lt_of_le_of_ne (abs_nonneg v) (Ne.symm hw0)
    have hcot_anti : AntitoneOn (fun t : ℝ => t * Real.cos t / Real.sin t) (Set.Ioo 0 (Real.pi / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.pi / 2))
      · exact ContinuousOn.div (continuous_id.mul Real.continuous_cos).continuousOn
          Real.continuous_sin.continuousOn (fun t ht =>
            (Real.sin_pos_of_pos_of_lt_pi (Set.mem_Ioo.mp ht).1 (by linarith [(Set.mem_Ioo.mp ht).2, Real.pi_pos])).ne')
      · intro t ht
        rw [interior_Ioo] at ht
        have hsne := (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])).ne'
        exact ((((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).div
          (Real.hasDerivAt_sin t) hsne).differentiableAt).differentiableWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        have hsp := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
        have hd : HasDerivAt (fun t : ℝ => t * Real.cos t / Real.sin t) _ t :=
          ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).div (Real.hasDerivAt_sin t) hsp.ne'
        rw [hd.deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
        have h1 := Real.sin_sq_add_cos_sq t
        have h2 := Real.sin_le ht.1.le
        have h3 := Real.cos_le_one t
        have hnum : (1 * Real.cos t + t * -Real.sin t) * Real.sin t - t * Real.cos t * Real.cos t =
            Real.cos t * Real.sin t - t := by linear_combination -t * h1
        simp only [Pi.mul_apply]
        rw [hnum]
        nlinarith only [hsp, h2, h3]
    have hrat_mono : MonotoneOn (fun y : ℝ => Real.sin (a * y) / Real.sin (b * y)) (Set.Icc w c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc w c)
      · exact ContinuousOn.div (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
          (fun y hy => (Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos (lt_of_lt_of_le hw_pos hy.1))
            (by linarith [mul_le_mul_of_nonneg_left hy.2 hb_pos.le, Real.pi_pos])).ne')
      · intro y hy
        rw [interior_Icc] at hy
        have hy_pos : 0 < y := lt_trans hw_pos hy.1
        have hsb := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos hy_pos)
          (by linarith [mul_le_mul_of_nonneg_left hy.2.le hb_pos.le, Real.pi_pos])).ne'
        have da := (Real.hasDerivAt_sin (a * y)).comp y ((hasDerivAt_id' y).const_mul a)
        have db := (Real.hasDerivAt_sin (b * y)).comp y ((hasDerivAt_id' y).const_mul b)
        exact ((da.div db hsb).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy_pos : 0 < y := lt_trans hw_pos hy.1
        have hby_lt : b * y < Real.pi / 2 := lt_trans (mul_lt_mul_of_pos_left hy.2 hb_pos) hbc
        have hay_lt : a * y < Real.pi / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab hy_pos.le) hby_lt
        have hsa := Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hy_pos) (by linarith [Real.pi_pos])
        have hsb := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos hy_pos) (by linarith [Real.pi_pos])
        have da := (Real.hasDerivAt_sin (a * y)).comp y ((hasDerivAt_id' y).const_mul a)
        have db := (Real.hasDerivAt_sin (b * y)).comp y ((hasDerivAt_id' y).const_mul b)
        have hd : HasDerivAt (fun y : ℝ => Real.sin (a * y) / Real.sin (b * y)) _ y := da.div db hsb.ne'
        rw [hd.deriv]
        apply div_nonneg _ (sq_nonneg _)
        have hcot := hcot_anti ⟨mul_pos ha hy_pos, hay_lt⟩ ⟨mul_pos hb_pos hy_pos, hby_lt⟩
          (mul_le_mul_of_nonneg_right hab hy_pos.le)
        rw [div_le_div_iff₀ hsb hsa] at hcot
        simp only [Function.comp_apply, mul_one]
        nlinarith only [hy_pos, hcot]
    have hle := hrat_mono ⟨le_refl w, hvc⟩ ⟨hvc, le_refl c⟩ hvc
    have hsb_w : 0 < Real.sin (b * w) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos hw_pos)
      (by linarith [mul_le_mul_of_nonneg_left hvc hb_pos.le, Real.pi_pos])
    have hsa_w : 0 ≤ Real.sin (a * w) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos ha hw_pos).le
      (by linarith [mul_le_mul_of_nonneg_right hab hw_pos.le, mul_le_mul_of_nonneg_left hvc hb_pos.le, Real.pi_pos])
    have hsq_le : (Real.sin (a * w) / Real.sin (b * w)) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hsa_w hsb_w.le) hle 2
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hsb_w)] at hsq_le
    exact hsq_le
  have hden_pos : 0 < Real.sinh (b * u) ^ 2 + Real.sin (b * v) ^ 2 := by
    have := Real.sinh_pos_iff.mpr (mul_pos hb_pos hu); positivity
  rw [div_le_iff₀ hden_pos]
  linarith

private lemma one_sub_q_pow_ratio_sq_le {n a b : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * n) :
    r ^ (b - a) *
      (‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a‖ /
       ‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ b‖) ^ 2 ≤
      (Real.sin ((a : ℝ) * ((44 / 100 : ℝ) / (n : ℝ))) /
       Real.sin ((b : ℝ) * ((44 / 100 : ℝ) / (n : ℝ)))) ^ 2 := by
  have hrpos : 0 < r := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set u : ℝ := -(1 / 2 : ℝ) * Real.log r
  have hu_pos : 0 < u := by
    have := Real.log_neg hrpos hr1; dsimp only [u]; linarith
  set c : ℝ := (44 / 100 : ℝ) / (n : ℝ)
  have hc_pos : 0 < c := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hbc : (b : ℝ) * c < Real.pi / 2 := by
    have hb_r : (b : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hb
    have h1 : (b : ℝ) * c ≤ 132 / 100 := by
      calc (b : ℝ) * c ≤ (3 * (n : ℝ)) * ((44 / 100 : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hb_r hc_pos.le
        _ = 132 / 100 := by field_simp [hn_pos.ne']; ring
    linarith [Real.pi_gt_d4]
  have hrew : r ^ (b - a) *
      (‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a‖ /
       ‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ b‖) ^ 2 =
      (Real.sinh ((a : ℝ) * u) ^ 2 + Real.sin ((a : ℝ) * (θ / 2)) ^ 2) /
      (Real.sinh ((b : ℝ) * u) ^ 2 + Real.sin ((b : ℝ) * (θ / 2)) ^ 2) := by
    rw [div_pow, norm_one_sub_pow_sq hrpos a, norm_one_sub_pow_sq hrpos b]
    have hrb : r ^ b = r ^ (b - a) * r ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
    rw [hrb]
    have hra_ne : (r ^ a : ℝ) ≠ 0 := pow_ne_zero a hrpos.ne'
    have hrba_ne : (r ^ (b - a) : ℝ) ≠ 0 := pow_ne_zero (b - a) hrpos.ne'
    have hden_ne : Real.sinh ((b : ℝ) * u) ^ 2 + Real.sin ((b : ℝ) * (θ / 2)) ^ 2 ≠ 0 := by
      have : 0 < Real.sinh ((b : ℝ) * u) := Real.sinh_pos_iff.mpr (mul_pos (lt_of_lt_of_le ha_pos hab_r) hu_pos)
      positivity
    change r ^ (b - a) * (4 * r ^ a * (Real.sinh ((a : ℝ) * u) ^ 2 + Real.sin ((a : ℝ) * (θ / 2)) ^ 2) /
        (4 * (r ^ (b - a) * r ^ a) * (Real.sinh ((b : ℝ) * u) ^ 2 + Real.sin ((b : ℝ) * (θ / 2)) ^ 2))) = _
    field_simp [hra_ne, hrba_ne, hden_ne]
  rw [hrew]
  have h1mr : 1 - r ≤ 2 * u := by
    have h1 := Real.add_one_le_exp (-(2 * u))
    have h2 : Real.exp (-(2 * u)) = r := by
      have : -(2 * u) = Real.log r := by dsimp only [u]; ring
      rw [this, Real.exp_log hrpos]
    linarith
  have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 37 / 100 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hrn_eq : r ^ n = Real.exp (-(2 * (n : ℝ) * u)) := by
    have : -(2 * (n : ℝ) * u) = (n : ℝ) * Real.log r := by dsimp only [u]; ring
    rw [this, Real.exp_nat_mul, Real.exp_log hrpos]
  by_cases hcase : 1 / (2 * (n : ℝ)) < u
  · have h2nu : 1 < 2 * (n : ℝ) * u := by
      have := mul_lt_mul_of_pos_left hcase (by positivity : (0 : ℝ) < 2 * (n : ℝ))
      have heq : 2 * (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 := by field_simp [hn_pos.ne']
      linarith
    have h1mrn : (63 / 100 : ℝ) ≤ 1 - r ^ n := by
      rw [hrn_eq]
      have : Real.exp (-(2 * (n : ℝ) * u)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hL_ge : (63 / 100 : ℝ) / (2 * u) ≤ LSaddle n r := by
      unfold LSaddle
      have h1 : (63 / 100 : ℝ) / (2 * u) ≤ (63 / 100 : ℝ) / (1 - r) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) h1mr
      have h2 : (63 / 100 : ℝ) / (1 - r) ≤ (1 - r ^ n) / (1 - r) :=
        div_le_div_of_nonneg_right h1mrn (by linarith)
      linarith
    have hL_pos : 0 < LSaddle n r := lt_of_lt_of_le (by positivity) hL_ge
    have hv_le : |θ / 2| ≤ u := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hinv : 1 / LSaddle n r ≤ 2 * u / (63 / 100) := by
        rw [div_le_div_iff₀ hL_pos (by norm_num)]
        have := mul_le_mul_of_nonneg_right hL_ge (by positivity : 0 ≤ 2 * u)
        have : (63 / 100 : ℝ) / (2 * u) * (2 * u) = 63 / 100 := by field_simp [hu_pos.ne']
        linarith
      have hθ' : |θ| ≤ (11 / 20 : ℝ) * (2 * u / (63 / 100)) := by
        calc |θ| ≤ (11 / 20 : ℝ) / LSaddle n r := hθ
          _ = (11 / 20 : ℝ) * (1 / LSaddle n r) := by ring
          _ ≤ (11 / 20 : ℝ) * (2 * u / (63 / 100)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      linarith
    exact le_trans (sinh_sq_add_sin_sq_ratio_of_le_u ha_pos hab_r hu_pos hv_le)
      (pow_le_pow_left₀ (by positivity) (sin_ratio_ge_div ha_pos hab_r hc_pos hbc) 2)
  · push Not at hcase
    set t : ℝ := 2 * (n : ℝ) * u
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hcase (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      have heq : 2 * (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 := by field_simp [hn_pos.ne']
      dsimp only [t]; linarith
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
    have h1mrn : (63 / 100 : ℝ) * t ≤ 1 - r ^ n := by
      rw [hrn_eq]; dsimp only [t] at hconv ⊢; nlinarith
    have hL_ge : (63 / 100 : ℝ) * (n : ℝ) ≤ LSaddle n r := by
      unfold LSaddle
      have h1 : (63 / 100 : ℝ) * t / (2 * u) ≤ (1 - r ^ n) / (1 - r) := by
        calc (63 / 100 : ℝ) * t / (2 * u)
            ≤ (1 - r ^ n) / (2 * u) := div_le_div_of_nonneg_right h1mrn (by positivity)
          _ ≤ (1 - r ^ n) / (1 - r) := div_le_div_of_nonneg_left (by nlinarith) (by linarith) h1mr
      have heq : (63 / 100 : ℝ) * t / (2 * u) = (63 / 100 : ℝ) * (n : ℝ) := by
        dsimp only [t]; field_simp [hu_pos.ne']
      linarith
    have hL_pos : 0 < LSaddle n r := lt_of_lt_of_le (by positivity) hL_ge
    have hv_le : |θ / 2| ≤ c := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hθ1 : |θ| ≤ (11 / 20 : ℝ) / ((63 / 100 : ℝ) * (n : ℝ)) :=
        le_trans hθ (div_le_div_of_nonneg_left (by norm_num) (by positivity) hL_ge)
      have hnum : (11 / 20 : ℝ) / ((63 / 100 : ℝ) * (n : ℝ)) / 2 ≤ c := by
        dsimp only [c]
        have : (11 / 20 : ℝ) / ((63 / 100 : ℝ) * (n : ℝ)) / 2 = (55 / 126 : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
      linarith
    exact sinh_sq_add_sin_sq_ratio_of_le_c ha_pos hab_r hu_pos hc_pos hbc hv_le

private lemma sin_ratio_le_mul_inv {a b : ℕ} {c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 0 < c) (hbc : (b : ℝ) * c ≤ Real.pi / 2) :
    Real.sin ((a : ℝ) * c) / Real.sin ((b : ℝ) * c) ≤
      ((a : ℝ) / (b : ℝ)) / (1 - ((b : ℝ) * c) ^ 2 / 6) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbc_pos : 0 < (b : ℝ) * c := mul_pos hb_pos hc
  have hden_pos : 0 < 1 - ((b : ℝ) * c) ^ 2 / 6 := by
    have hpi : Real.pi / 2 < 2 := by linarith [Real.pi_lt_d4]
    nlinarith
  have hsin_lb : (b : ℝ) * c * (1 - ((b : ℝ) * c) ^ 2 / 6) ≤ Real.sin ((b : ℝ) * c) := by
    have := sin_ge_sub_cube_div_six hbc_pos.le; linarith
  have hsin_ub : Real.sin ((a : ℝ) * c) ≤ (a : ℝ) * c := Real.sin_le (by positivity)
  have hsin_b_pos : 0 < Real.sin ((b : ℝ) * c) := lt_of_lt_of_le (mul_pos hbc_pos hden_pos) hsin_lb
  calc Real.sin ((a : ℝ) * c) / Real.sin ((b : ℝ) * c)
      ≤ ((a : ℝ) * c) / ((b : ℝ) * c * (1 - ((b : ℝ) * c) ^ 2 / 6)) :=
        div_le_div₀ (by positivity) hsin_ub (mul_pos hbc_pos hden_pos) hsin_lb
    _ = ((a : ℝ) / (b : ℝ)) / (1 - ((b : ℝ) * c) ^ 2 / 6) := by
        field_simp [hb_pos.ne', hc.ne', hden_pos.ne']

private lemma termD_step_eq (q : ℂ) (hreg : ∀ k : ℕ, k ≠ 0 → (1 : ℂ) - q ^ k ≠ 0)
    {n j : ℕ} (hn : 101 ≤ n) (hj1 : 1 ≤ j) (hj13 : j ≤ 13) :
    let k := n - 3 * j + 1
    termD q n j = termD q n (j - 1) *
      (q ^ (6 * j) *
        ((1 - q ^ (3 * n - 9 * j + 3)) / (1 - q ^ (3 * n - 3 * j))) *
        ((1 - q ^ (3 * j - 1)) / (1 - q ^ (6 * j))) *
        ((1 - q ^ (3 * j + 1)) / (1 - q ^ (6 * j + 3))) *
        (((1 - q ^ (k - 1)) * (1 - q ^ (k + 1))) / (1 + q ^ k + q ^ (2 * k)))) := by
  intro k
  set m := j - 1
  have hjm : j = m + 1 := by omega
  have hPne : (1 : ℂ) + q ^ k + q ^ (2 * k) ≠ 0 := by
    intro h0
    have hmul : (1 - q ^ k) * (1 + q ^ k + q ^ (2 * k)) = 1 - q ^ (3 * k) := by
      rw [show 2 * k = k * 2 by ring, show 3 * k = k * 3 by ring, pow_mul, pow_mul]; ring
    rw [h0, mul_zero] at hmul
    exact hreg (3 * k) (by omega) hmul.symm
  unfold termD
  rw [if_pos (by omega : 3 * j + 1 < n), if_pos (by omega : 3 * (j - 1) + 1 < n)]
  have hpow : q ^ (3 * j ^ 2 + 3 * j) = q ^ (3 * m ^ 2 + 3 * m) * q ^ (6 * j) := by
    rw [← pow_add]; congr 1; rw [hjm]; ring
  have hq1 : qfac q 3 (n - m - 1) = qfac q 3 (n - j - 1) * (1 - q ^ (3 * n - 3 * j)) := by
    rw [show n - m - 1 = (n - j - 1) + 1 by omega, qfac_succ,
        show 3 * (n - j - 1 + 1) = 3 * n - 3 * j by omega]
  have hq2 : qfac q 1 (3 * j + 1) = qfac q 1 (3 * m + 1) *
      (1 - q ^ (3 * j - 1)) * (1 - q ^ (3 * j)) * (1 - q ^ (3 * j + 1)) := by
    have hl : qfac q 1 (3 * j + 1) = qfac q 1 (((3 * m + 1 + 1) + 1) + 1) := by congr 1; omega
    rw [hl, qfac_succ, qfac_succ, qfac_succ]
    simp only [one_mul]
    rw [show 3 * m + 1 + 1 = 3 * j - 1 by omega, show 3 * j - 1 + 1 = 3 * j by omega,
        show 3 * m + 3 + 1 = 3 * j + 1 by omega]
  have hq3 : qfac q 1 (n - 3 * m - 1) = qfac q 1 (n - 3 * j - 1) *
      (1 - q ^ (k - 1)) * (1 - q ^ k) * (1 - q ^ (k + 1)) := by
    have hl : qfac q 1 (n - 3 * m - 1) = qfac q 1 (((n - 3 * j - 1 + 1) + 1) + 1) := by congr 1; omega
    rw [hl, qfac_succ, qfac_succ, qfac_succ]
    simp only [one_mul]
    rw [show n - 3 * j - 1 + 1 = k - 1 by omega, show k - 1 + 1 = k by omega,
        show n - 3 * j - 1 + 2 + 1 = k + 1 by omega]
  have hq4 : qfac q 3 (2 * j + 1) = qfac q 3 (2 * m + 1) *
      (1 - q ^ (6 * j)) * (1 - q ^ (6 * j + 3)) := by
    have h1 : 2 * j + 1 = (2 * m + 1 + 1) + 1 := by omega
    rw [h1, qfac_succ, qfac_succ,
        show 3 * (2 * m + 1 + 1) = 6 * j by omega,
        show 3 * (2 * m + 1 + 1 + 1) = 6 * j + 3 by omega]
  have hq5 : qfac q 3 j = qfac q 3 m * (1 - q ^ (3 * j)) := by
    rw [hjm, qfac_succ, show 3 * (m + 1) = 3 * j by omega]
  have hcyc : 1 - q ^ (3 * n - 9 * j + 3) = (1 - q ^ k) * (1 + q ^ k + q ^ (2 * k)) := by
    rw [show 3 * n - 9 * j + 3 = k * 3 by omega, show 2 * k = k * 2 by ring, pow_mul, pow_mul]; ring
  change q ^ (3 * j ^ 2 + 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j + 1) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j) =
    q ^ (3 * m ^ 2 + 3 * m) * qfac q 3 (n - m - 1) * qfac q 1 (3 * m + 1) /
      (qfac q 1 (n - 3 * m - 1) * qfac q 3 (2 * m + 1) * qfac q 3 m) *
    (q ^ (6 * j) *
      ((1 - q ^ (3 * n - 9 * j + 3)) / (1 - q ^ (3 * n - 3 * j))) *
      ((1 - q ^ (3 * j - 1)) / (1 - q ^ (6 * j))) *
      ((1 - q ^ (3 * j + 1)) / (1 - q ^ (6 * j + 3))) *
      (((1 - q ^ (k - 1)) * (1 - q ^ (k + 1))) / (1 + q ^ k + q ^ (2 * k))))
  rw [hpow, hq1, hq2, hq3, hq4, hq5, hcyc]
  have halg : ∀ (P0 Q1 Q2 A1 A2 A3 B1 B2 B3 B4 C1 C2 C3 P q6 D1 D2 : ℂ),
      A1 ≠ 0 → A2 ≠ 0 → A3 ≠ 0 → B1 ≠ 0 → B2 ≠ 0 → B3 ≠ 0 → B4 ≠ 0 →
      C1 ≠ 0 → C2 ≠ 0 → C3 ≠ 0 → P ≠ 0 →
      P0 * q6 * Q1 * (Q2 * D1 * B4 * D2) / (A1 * (A2 * B2 * B3) * (A3 * B4)) =
      P0 * (Q1 * B1) * Q2 / (A1 * C1 * C2 * C3 * A2 * A3) *
        (q6 * (C2 * P / B1) * (D1 / B2) * (D2 / B3) * (C1 * C3 / P)) := by
    intro P0 Q1 Q2 A1 A2 A3 B1 B2 B3 B4 C1 C2 C3 P q6 D1 D2
      hA1 hA2 hA3 hB1 hB2 hB3 hB4 hC1 hC2 hC3 hP
    field_simp [hA1, hA2, hA3, hB1, hB2, hB3, hB4, hC1, hC2, hC3, hP]
  exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega))
    (qfac_ne_zero q hreg 3 (2 * m + 1) (by omega))
    (qfac_ne_zero q hreg 3 m (by omega))
    (hreg (3 * n - 3 * j) (by omega))
    (hreg (6 * j) (by omega))
    (hreg (6 * j + 3) (by omega))
    (hreg (3 * j) (by omega))
    (hreg (k - 1) (by omega))
    (hreg k (by omega))
    (hreg (k + 1) (by omega))
    hPne

private lemma norm_polyD_j_step_peak {n j : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hj1 : 1 ≤ j) (hj13 : j ≤ 13)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let c : ℝ := (44 / 100 : ℝ) / (n : ℝ)
    ‖termD q n j‖ ≤
      (1184 / 1000 : ℝ) *
        (Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) *
        (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c)) *
        ‖termD q n (j - 1)‖ := by
  intro q c
  have hrpos : 0 < r := by linarith
  have hnorm_q : ‖q‖ = r := by
    dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hreg : ∀ k : ℕ, k ≠ 0 → (1 : ℂ) - q ^ k ≠ 0 := by
    intro k hk h0
    have h1 : ‖q ^ k‖ = 1 := by
      have : q ^ k = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    rw [norm_pow, hnorm_q] at h1
    linarith [pow_lt_one₀ hrpos.le hr1 hk]
  set k : ℕ := n - 3 * j + 1
  have hk_ge : 2 ≤ k := by omega
  have hk_lt : k < n := by omega
  have hstep_eq := termD_step_eq q hreg hn hj1 hj13
  rw [hstep_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow, hnorm_q, norm_div, norm_div, norm_div]
  have hL_ge := LSaddle_ge_of_r_ge hn hr0 hr1
  have hL_pos : 0 < LSaddle n r := by linarith
  have hreg_k : r ^ k * ((k : ℝ) * θ) ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
    have hθ_sq : θ ^ 2 ≤ ((11 / 20 : ℝ) / LSaddle n r) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg θ) hθ 2; rwa [sq_abs] at this
    calc r ^ k * ((k : ℝ) * θ) ^ 2 = (r ^ k * (k : ℝ) ^ 2) * θ ^ 2 := by ring
      _ ≤ (LSaddle n r) ^ 2 * ((11 / 20 : ℝ) / LSaddle n r) ^ 2 :=
        mul_le_mul (r_pow_mul_k_sq_le_LSaddle_sq hrpos.le hr1 hk_lt) hθ_sq (sq_nonneg θ) (sq_nonneg _)
      _ = (11 / 20 : ℝ) ^ 2 := by field_simp [hL_pos.ne']
  have hfac4 : ‖((1 - q ^ (k - 1)) * (1 - q ^ (k + 1))) / (1 + q ^ k + q ^ (2 * k))‖ ≤ 1184 / 1000 := by
    have hid : (1 - q ^ (k - 1)) * (1 - q ^ (k + 1)) = (1 - q ^ k) ^ 2 - q ^ (k - 1) * (1 - q) ^ 2 := by
      have hk1 : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hk2 : q ^ (k + 1) = q ^ (k - 1) * q ^ 2 := by rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
      rw [hk1, hk2]; ring
    rw [hid, sub_div]
    have htri := norm_sub_le ((1 - q ^ k) ^ 2 / (1 + q ^ k + q ^ (2 * k)))
      (q ^ (k - 1) * (1 - q) ^ 2 / (1 + q ^ k + q ^ (2 * k)))
    have hqk1 : q ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [q]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
    have hqk2 : q ^ (2 * k) = ((r ^ k : ℝ) : ℂ) ^ 2 * Complex.exp (2 * (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [q]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast
      rw [← pow_mul, mul_comm 2 k]; congr 2; ring
    have ht1 : ‖(1 - q ^ k) ^ 2 / (1 + q ^ k + q ^ (2 * k))‖ ≤ 118 / 100 := by
      rw [hqk1, hqk2]
      exact norm_one_sub_sq_div_P_le_all (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) hreg_k
    have hinvP : ‖(1 + q ^ k + q ^ (2 * k))⁻¹‖ ≤ 6 / 5 := by
      rw [hqk1, hqk2]
      exact norm_inv_P_le (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) hreg_k
    have h1mq_sq : ‖(1 : ℂ) - q‖ ^ 2 ≤ 304 / 100000 := by
      have hsq := norm_one_sub_pow_sq (θ := θ) hrpos 1
      simp only [pow_one, Nat.cast_one, one_mul] at hsq
      have hsinh_eq : 4 * r * Real.sinh (-(1 / 2 : ℝ) * Real.log r) ^ 2 = (1 - r) ^ 2 := by
        rw [Real.sinh_eq]
        have h1 : Real.exp (-(1 / 2 : ℝ) * Real.log r) * Real.exp (-(-(1 / 2 : ℝ) * Real.log r)) = 1 := by
          rw [← Real.exp_add]; simp
        have h2 : r * Real.exp (-(1 / 2 : ℝ) * Real.log r) ^ 2 = 1 := by
          have hr_e : r = Real.exp (Real.log r) := (Real.exp_log hrpos).symm
          calc r * Real.exp (-(1 / 2 : ℝ) * Real.log r) ^ 2
              = Real.exp (Real.log r) * Real.exp (-(1 / 2 : ℝ) * Real.log r + -(1 / 2 : ℝ) * Real.log r) := by
                rw [sq, ← Real.exp_add]; congr 1
            _ = Real.exp (Real.log r + (-(1 / 2 : ℝ) * Real.log r + -(1 / 2 : ℝ) * Real.log r)) := (Real.exp_add _ _).symm
            _ = 1 := by rw [show Real.log r + (-(1 / 2 : ℝ) * Real.log r + -(1 / 2 : ℝ) * Real.log r) = 0 by ring, Real.exp_zero]
        have h3 : r * Real.exp (-(-(1 / 2 : ℝ) * Real.log r)) ^ 2 = r ^ 2 := by
          have hr_e : r = Real.exp (Real.log r) := (Real.exp_log hrpos).symm
          calc r * Real.exp (-(-(1 / 2 : ℝ) * Real.log r)) ^ 2
              = Real.exp (Real.log r) * Real.exp (-(-(1 / 2 : ℝ) * Real.log r) + -(-(1 / 2 : ℝ) * Real.log r)) := by
                rw [sq, ← Real.exp_add]; congr 1
            _ = Real.exp (Real.log r + (-(-(1 / 2 : ℝ) * Real.log r) + -(-(1 / 2 : ℝ) * Real.log r))) := (Real.exp_add _ _).symm
            _ = Real.exp (Real.log r + Real.log r) := by congr 1; ring
            _ = r ^ 2 := by rw [Real.exp_add, Real.exp_log hrpos, sq]
        calc 4 * r * ((Real.exp (-(1 / 2 : ℝ) * Real.log r) - Real.exp (-(-(1 / 2 : ℝ) * Real.log r))) / 2) ^ 2
            = r * Real.exp (-(1 / 2 : ℝ) * Real.log r) ^ 2 -
                2 * r * (Real.exp (-(1 / 2 : ℝ) * Real.log r) * Real.exp (-(-(1 / 2 : ℝ) * Real.log r))) +
                r * Real.exp (-(-(1 / 2 : ℝ) * Real.log r)) ^ 2 := by ring
          _ = 1 - 2 * r * 1 + r ^ 2 := by rw [h1, h2, h3]
          _ = (1 - r) ^ 2 := by ring
      have hsin_le : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        have := Real.abs_sin_le_abs (x := θ / 2)
        have h := pow_le_pow_left₀ (abs_nonneg _) this 2
        rwa [sq_abs, sq_abs] at h
      have hθ_ub : |θ| ≤ 11 / 412 := by
        calc |θ| ≤ (11 / 20 : ℝ) / LSaddle n r := hθ
          _ ≤ (11 / 20 : ℝ) / (206 / 10 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_ge
          _ = 11 / 412 := by norm_num
      have hθ_sq : θ ^ 2 ≤ (11 / 412 : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg θ) hθ_ub 2; rwa [sq_abs] at this
      have : ‖(1 : ℂ) - q‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
        dsimp only [q]; linarith
      nlinarith [hsin_le, hθ_sq]
    have ht2 : ‖q ^ (k - 1) * (1 - q) ^ 2 / (1 + q ^ k + q ^ (2 * k))‖ ≤ 4 / 1000 := by
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, hnorm_q]
      have hrk1 : r ^ (k - 1) ≤ 1 := pow_le_one₀ hrpos.le hr1.le
      have h1 : r ^ (k - 1) * ‖(1 : ℂ) - q‖ ^ 2 ≤ 304 / 100000 := by
        nlinarith [pow_nonneg hrpos.le (k - 1), norm_nonneg ((1 : ℂ) - q)]
      have h2 := mul_le_mul h1 hinvP (norm_nonneg _) (by norm_num)
      linarith
    linarith
  have hc_pos : 0 < c := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrat1 := one_sub_q_pow_ratio_sq_le hn hr0 hr1 hθ (by omega : 1 ≤ 3 * n - 9 * j + 3)
    (by omega : 3 * n - 9 * j + 3 ≤ 3 * n - 3 * j) (by omega : 3 * n - 3 * j ≤ 3 * n)
  have hrat2 := one_sub_q_pow_ratio_sq_le hn hr0 hr1 hθ (by omega : 1 ≤ 3 * j - 1)
    (by omega : 3 * j - 1 ≤ 6 * j) (by omega : 6 * j ≤ 3 * n)
  have hrat3 := one_sub_q_pow_ratio_sq_le hn hr0 hr1 hθ (by omega : 1 ≤ 3 * j + 1)
    (by omega : 3 * j + 1 ≤ 6 * j + 3) (by omega : 6 * j + 3 ≤ 3 * n)
  have hsin1_le : Real.sin (((3 * n - 9 * j + 3 : ℕ) : ℝ) * c) /
      Real.sin (((3 * n - 3 * j : ℕ) : ℝ) * c) ≤ 1 := by
    have hb1_le : ((3 * n - 3 * j : ℕ) : ℝ) * c ≤ Real.pi / 2 := by
      have h1 : ((3 * n - 3 * j : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (by omega : 3 * n - 3 * j ≤ 3 * n)
      have h2 : ((3 * n - 3 * j : ℕ) : ℝ) * c ≤ 132 / 100 := by
        calc ((3 * n - 3 * j : ℕ) : ℝ) * c ≤ (3 * (n : ℝ)) * ((44 / 100 : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 hc_pos.le
          _ = 132 / 100 := by field_simp [hn_pos.ne']; ring
      linarith [Real.pi_gt_d4]
    have ha1_le : ((3 * n - 9 * j + 3 : ℕ) : ℝ) * c ≤ ((3 * n - 3 * j : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * n - 9 * j + 3 ≤ 3 * n - 3 * j)) hc_pos.le
    have hsb1 : 0 < Real.sin (((3 * n - 3 * j : ℕ) : ℝ) * c) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast (by omega : 0 < 3 * n - 3 * j)) hc_pos) (by linarith [Real.pi_pos])
    rw [div_le_one hsb1]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, mul_pos (by exact_mod_cast (by omega : 0 < 3 * n - 9 * j + 3) : (0 : ℝ) < (3 * n - 9 * j + 3 : ℕ)) hc_pos])
      hb1_le ha1_le
  have hsin1_sq : (Real.sin (((3 * n - 9 * j + 3 : ℕ) : ℝ) * c) /
      Real.sin (((3 * n - 3 * j : ℕ) : ℝ) * c)) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ Real.sin (((3 * n - 9 * j + 3 : ℕ) : ℝ) * c) /
        Real.sin (((3 * n - 3 * j : ℕ) : ℝ) * c) := by
      have hb1_le : ((3 * n - 3 * j : ℕ) : ℝ) * c < Real.pi := by
        have h1 : ((3 * n - 3 * j : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (by omega : 3 * n - 3 * j ≤ 3 * n)
        have h2 : ((3 * n - 3 * j : ℕ) : ℝ) * c ≤ 132 / 100 := by
          calc ((3 * n - 3 * j : ℕ) : ℝ) * c ≤ (3 * (n : ℝ)) * ((44 / 100 : ℝ) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 hc_pos.le
            _ = 132 / 100 := by field_simp [hn_pos.ne']; ring
        linarith [Real.pi_gt_d4]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * n - 9 * j + 3 ≤ 3 * n - 3 * j) : ((3 * n - 9 * j + 3 : ℕ) : ℝ) ≤ ((3 * n - 3 * j : ℕ) : ℝ)) hc_pos.le]))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hb1_le.le)
    nlinarith
  have hrat1' : r ^ ((3 * n - 3 * j) - (3 * n - 9 * j + 3)) *
      (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) ^ 2 ≤ 1 := le_trans hrat1 hsin1_sq
  have hprod_sq : (r ^ (6 * j) *
      (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) *
      (‖1 - q ^ (3 * j - 1)‖ / ‖1 - q ^ (6 * j)‖) *
      (‖1 - q ^ (3 * j + 1)‖ / ‖1 - q ^ (6 * j + 3)‖)) ^ 2 ≤
      ((Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) *
       (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c))) ^ 2 := by
    have hexp : r ^ ((3 * n - 3 * j) - (3 * n - 9 * j + 3)) *
        r ^ (6 * j - (3 * j - 1)) * r ^ ((6 * j + 3) - (3 * j + 1)) = (r ^ (6 * j)) ^ 2 := by
      rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
    have hmul := mul_le_mul (mul_le_mul hrat1' hrat2 (by positivity) (by positivity))
      hrat3 (by positivity) (by positivity)
    calc (r ^ (6 * j) *
            (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) *
            (‖1 - q ^ (3 * j - 1)‖ / ‖1 - q ^ (6 * j)‖) *
            (‖1 - q ^ (3 * j + 1)‖ / ‖1 - q ^ (6 * j + 3)‖)) ^ 2
        = (r ^ ((3 * n - 3 * j) - (3 * n - 9 * j + 3)) *
            (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) ^ 2) *
          (r ^ (6 * j - (3 * j - 1)) *
            (‖1 - q ^ (3 * j - 1)‖ / ‖1 - q ^ (6 * j)‖) ^ 2) *
          (r ^ ((6 * j + 3) - (3 * j + 1)) *
            (‖1 - q ^ (3 * j + 1)‖ / ‖1 - q ^ (6 * j + 3)‖) ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow, ← hexp]; ring
      _ ≤ 1 * (Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) ^ 2 *
          (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c)) ^ 2 := hmul
      _ = ((Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) *
          (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c))) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) *
      (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c)) := by
    have hb3_lt : ((6 * j + 3 : ℕ) : ℝ) * c < Real.pi := by
      have h1 : ((6 * j + 3 : ℕ) : ℝ) ≤ 81 := by exact_mod_cast (by omega : 6 * j + 3 ≤ 81)
      have h2 : c ≤ 44 / 10100 := by
        dsimp only [c]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have : ((6 * j + 3 : ℕ) : ℝ) * c ≤ 81 * (44 / 10100) := mul_le_mul h1 h2 hc_pos.le (by norm_num)
      linarith [Real.pi_gt_d4]
    have hle1 : ((3 * j - 1 : ℕ) : ℝ) * c ≤ ((6 * j + 3 : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * j - 1 ≤ 6 * j + 3)) hc_pos.le
    have hle2 : ((6 * j : ℕ) : ℝ) * c ≤ ((6 * j + 3 : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 6 * j ≤ 6 * j + 3)) hc_pos.le
    have hle3 : ((3 * j + 1 : ℕ) : ℝ) * c ≤ ((6 * j + 3 : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * j + 1 ≤ 6 * j + 3)) hc_pos.le
    exact mul_nonneg
      (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)))
      (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hb3_lt.le))
  have hprod : r ^ (6 * j) *
      (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) *
      (‖1 - q ^ (3 * j - 1)‖ / ‖1 - q ^ (6 * j)‖) *
      (‖1 - q ^ (3 * j + 1)‖ / ‖1 - q ^ (6 * j + 3)‖) ≤
      (Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) *
      (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c)) := by
    nlinarith only [hprod_sq, hrhs_nn, show 0 ≤ r ^ (6 * j) *
      (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) *
      (‖1 - q ^ (3 * j - 1)‖ / ‖1 - q ^ (6 * j)‖) *
      (‖1 - q ^ (3 * j + 1)‖ / ‖1 - q ^ (6 * j + 3)‖) by positivity]
  have hcomb := mul_le_mul hprod hfac4 (norm_nonneg _) hrhs_nn
  have hfin := mul_le_mul_of_nonneg_left hcomb (norm_nonneg (termD q n (j - 1)))
  linarith

private lemma norm_polyD_j_step_num {n m : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hm1 : 1 ≤ m) (hm13 : m ≤ 13)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖termD q n m‖ ≤
      (if m = 1 then (176 / 1000 : ℝ)
       else if m = 2 then 231 / 1000
       else if m = 3 then 252 / 1000
       else if m = 4 then 263 / 1000
       else 31 / 100) * ‖termD q n (m - 1)‖ := by
  intro q
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set c : ℝ := (44 / 100 : ℝ) / (n : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc_ub : c ≤ 44 / 10100 := by
    dsimp only [c]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hst := norm_polyD_j_step_peak hn hm1 hm13 hr0 hr1 hθ
  have hm_le_pi : ((6 * m + 3 : ℕ) : ℝ) * c ≤ Real.pi / 2 := by
    have h1 : ((6 * m + 3 : ℕ) : ℝ) ≤ 81 := by exact_mod_cast (by omega : 6 * m + 3 ≤ 81)
    have := mul_le_mul h1 hc_ub hc_pos.le (by norm_num)
    linarith [Real.pi_gt_d4]
  have h6m_le_pi : ((6 * m : ℕ) : ℝ) * c ≤ Real.pi / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 6 * m ≤ 6 * m + 3)) hc_pos.le) hm_le_pi
  have hr2 := sin_ratio_le_mul_inv (by omega : 1 ≤ 3 * m - 1) (by omega : 3 * m - 1 ≤ 6 * m) hc_pos h6m_le_pi
  have hr3 := sin_ratio_le_mul_inv (by omega : 1 ≤ 3 * m + 1) (by omega : 3 * m + 1 ≤ 6 * m + 3) hc_pos hm_le_pi
  have hsr3_nn : 0 ≤ Real.sin (((3 * m + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * m + 3 : ℕ) : ℝ) * c) :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * m + 1 ≤ 6 * m + 3) : ((3 * m + 1 : ℕ) : ℝ) ≤ ((6 * m + 3 : ℕ) : ℝ)) hc_pos.le, Real.pi_pos]))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
  have hprod_r : (1184 / 1000 : ℝ) *
      (Real.sin (((3 * m - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * m : ℕ) : ℝ) * c)) *
      (Real.sin (((3 * m + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * m + 3 : ℕ) : ℝ) * c)) ≤
      (if m = 1 then (176 / 1000 : ℝ)
       else if m = 2 then 231 / 1000
       else if m = 3 then 252 / 1000
       else if m = 4 then 263 / 1000
       else 31 / 100) := by
    by_cases hm_eq1 : m = 1
    · subst hm_eq1; simp only [↓reduceIte, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] at hr2 hr3 hsr3_nn ⊢
      have hd1 : (999 / 1000 : ℝ) ≤ 1 - ((6 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
      have hd2 : (999 / 1000 : ℝ) ≤ 1 - ((9 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
      have h2' := le_trans hr2 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1)
      have h3' := le_trans hr3 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2)
      have hmul := mul_le_mul h2' h3' hsr3_nn (by norm_num)
      linarith only [hmul]
    · by_cases hm_eq2 : m = 2
      · subst hm_eq2; simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] at hr2 hr3 hsr3_nn ⊢
        have hd1 : (999 / 1000 : ℝ) ≤ 1 - ((12 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
        have hd2 : (999 / 1000 : ℝ) ≤ 1 - ((15 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
        have h2' := le_trans hr2 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1)
        have h3' := le_trans hr3 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2)
        have hmul := mul_le_mul h2' h3' hsr3_nn (by norm_num)
        linarith only [hmul]
      · by_cases hm_eq3 : m = 3
        · subst hm_eq3; simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] at hr2 hr3 hsr3_nn ⊢
          have hd1 : (998 / 1000 : ℝ) ≤ 1 - ((18 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
          have hd2 : (998 / 1000 : ℝ) ≤ 1 - ((21 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
          have h2' := le_trans hr2 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1)
          have h3' := le_trans hr3 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2)
          have hmul := mul_le_mul h2' h3' hsr3_nn (by norm_num)
          linarith only [hmul]
        · by_cases hm_eq4 : m = 4
          · subst hm_eq4; simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] at hr2 hr3 hsr3_nn ⊢
            have hd1 : (997 / 1000 : ℝ) ≤ 1 - ((24 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
            have hd2 : (997 / 1000 : ℝ) ≤ 1 - ((27 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
            have h2' := le_trans hr2 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1)
            have h3' := le_trans hr3 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2)
            have hmul := mul_le_mul h2' h3' hsr3_nn (by norm_num)
            linarith only [hmul]
          · rw [if_neg hm_eq1, if_neg hm_eq2, if_neg hm_eq3, if_neg hm_eq4]
            have hb3_ub : ((6 * m + 3 : ℕ) : ℝ) * c ≤ 36 / 100 := by
              have h1 : ((6 * m + 3 : ℕ) : ℝ) ≤ 81 := by exact_mod_cast (by omega : 6 * m + 3 ≤ 81)
              have := mul_le_mul h1 hc_ub hc_pos.le (by norm_num); linarith only [this]
            have hb2_ub : ((6 * m : ℕ) : ℝ) * c ≤ 36 / 100 :=
              le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 6 * m ≤ 6 * m + 3)) hc_pos.le) hb3_ub
            have hd1 : (978 / 1000 : ℝ) ≤ 1 - (((6 * m : ℕ) : ℝ) * c) ^ 2 / 6 := by
              nlinarith only [hb2_ub, show (0 : ℝ) ≤ ((6 * m : ℕ) : ℝ) * c by positivity]
            have hd2 : (978 / 1000 : ℝ) ≤ 1 - (((6 * m + 3 : ℕ) : ℝ) * c) ^ 2 / 6 := by
              nlinarith only [hb3_ub, show (0 : ℝ) ≤ ((6 * m + 3 : ℕ) : ℝ) * c by positivity]
            have hf2 : ((3 * m - 1 : ℕ) : ℝ) / ((6 * m : ℕ) : ℝ) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]
              have h' : (2 : ℝ) * ((3 * m - 1 : ℕ) : ℝ) ≤ ((6 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * (3 * m - 1) ≤ 6 * m)
              linarith only [h']
            have hf3 : ((3 * m + 1 : ℕ) : ℝ) / ((6 * m + 3 : ℕ) : ℝ) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]
              have h' : (2 : ℝ) * ((3 * m + 1 : ℕ) : ℝ) ≤ ((6 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * (3 * m + 1) ≤ 6 * m + 3)
              linarith only [h']
            have h2' := le_trans hr2 (div_le_div₀ (by norm_num) hf2 (by norm_num) hd1)
            have h3' := le_trans hr3 (div_le_div₀ (by norm_num) hf3 (by norm_num) hd2)
            have hmul := mul_le_mul h2' h3' hsr3_nn (by norm_num)
            linarith only [hmul]
  exact le_trans hst (mul_le_mul_of_nonneg_right hprod_r (norm_nonneg _))

private lemma norm_polyD_j_peak_le {n j : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hj1 : 1 ≤ j) (hj13 : j ≤ 13)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let boundD : ℕ → ℝ := fun m =>
      if m = 1 then 176 / 1000
      else if m = 2 then 40656 / 1000000
      else if m = 3 then 10246 / 1000000
      else (2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (m - 4)
    ‖termD q n j‖ ≤ boundD j * ‖P0c q n‖ := by
  intro q boundD
  induction j with
  | zero => omega
  | succ m ih =>
    have hst := norm_polyD_j_step_num hn (by omega : 1 ≤ m + 1) hj13 hr0 hr1 hθ
    simp only [Nat.add_sub_cancel] at hst
    by_cases hm0 : m = 0
    · subst hm0
      have hrpos : 0 < r := by linarith
      have hreg : ∀ k : ℕ, k ≠ 0 → (1 : ℂ) - q ^ k ≠ 0 := by
        intro k hk h0
        have h1 : ‖q ^ k‖ = 1 := by
          have : q ^ k = 1 := (sub_eq_zero.mp h0).symm
          rw [this, norm_one]
        rw [norm_pow] at h1
        have hq : ‖q‖ = r := by
          dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hq] at h1
        linarith [pow_lt_one₀ hrpos.le hr1 hk]
      have h0eq : termD q n 0 = P0c q n := termD_zero q hreg n (by omega)
      change ‖termD q n 1‖ ≤ (176 / 1000 : ℝ) * ‖termD q n 0‖ at hst
      rw [h0eq] at hst
      simpa [boundD] using hst
    · have ih' := ih (by omega) (by omega)
      have hP0_nn := norm_nonneg (P0c q n)
      by_cases hm1 : m = 1
      · subst hm1; simp only [boundD, Nat.reduceAdd, OfNat.ofNat_ne_one, ↓reduceIte] at hst ih' ⊢
        linarith only [hst, ih', hP0_nn]
      · by_cases hm2 : m = 2
        · subst hm2; simp only [boundD, Nat.reduceAdd, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at hst ih' ⊢
          linarith only [hst, ih', hP0_nn]
        · by_cases hm3 : m = 3
          · subst hm3; simp only [boundD, Nat.reduceAdd, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte,
              Nat.sub_self, pow_zero, mul_one] at hst ih' ⊢
            linarith only [hst, ih', hP0_nn]
          · have hne1 : m + 1 ≠ 1 := by omega
            have hne2 : m + 1 ≠ 2 := by omega
            have hne3 : m + 1 ≠ 3 := by omega
            have hne4 : m + 1 ≠ 4 := by omega
            rw [if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4] at hst
            dsimp only [boundD] at ih' ⊢
            rw [if_neg (by omega : m ≠ 1), if_neg (by omega : m ≠ 2), if_neg (by omega : m ≠ 3)] at ih'
            rw [if_neg hne1, if_neg hne2, if_neg hne3]
            have hpow : (2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (m + 1 - 4) =
                (31 / 100 : ℝ) * ((2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (m - 4)) := by
              rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ']; ring
            rw [hpow]
            exact le_trans hst (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih' (by norm_num))

private lemma norm_polyE_j_peak_le {n j : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hj1 : 1 ≤ j) (hj13 : j ≤ 13)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let boundE : ℕ → ℝ := fun m =>
      if m = 1 then 4788 / 100000
      else if m = 2 then 684 / 100000
      else if m = 3 then 131 / 100000
      else (284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (m - 4)
    ‖((1 - q) / (1 - q ^ (3 * j + 1))) * termD q n j‖ ≤ boundE j * ‖P0c q n‖ := by
  intro q boundE
  have hrpos : 0 < r := by linarith
  rw [norm_mul, norm_div]
  set c : ℝ := (44 / 100 : ℝ) / (n : ℝ)
  have hc_pos : 0 < c := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_ub : c ≤ 44 / 10100 := by
    dsimp only [c]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrat := one_sub_q_pow_ratio_sq_le hn hr0 hr1 hθ (by omega : 1 ≤ 1)
    (by omega : 1 ≤ 3 * j + 1) (by omega : 3 * j + 1 ≤ 3 * n)
  simp only [pow_one, Nat.add_sub_cancel] at hrat
  have hr3_lb : (1000 / 1078 : ℝ) ^ 2 ≤ r ^ 3 := by
    have h1 : (95183 / 100000 : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr0 3
    linarith [show (1000 / 1078 : ℝ) ^ 2 ≤ (95183 / 100000 : ℝ) ^ 3 by norm_num]
  have hr3j_lb : (1000 / 1078 : ℝ) ^ (2 * j) ≤ r ^ (3 * j) := by
    rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) hr3_lb j
  have hratio_le : ‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖ ≤
      (1078 / 1000 : ℝ) ^ j * (Real.sin c / Real.sin (((3 * j + 1 : ℕ) : ℝ) * c)) := by
    have h1 : (1000 / 1078 : ℝ) ^ (2 * j) * (‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖) ^ 2 ≤
        (Real.sin c / Real.sin (((3 * j + 1 : ℕ) : ℝ) * c)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hr3j_lb (sq_nonneg (‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖))
      simpa using le_trans hmul hrat
    have h2 : (‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖) ^ 2 ≤
        ((1078 / 1000 : ℝ) ^ j * (Real.sin c / Real.sin (((3 * j + 1 : ℕ) : ℝ) * c))) ^ 2 := by
      have hinv : (1078 / 1000 : ℝ) ^ (2 * j) * (1000 / 1078 : ℝ) ^ (2 * j) = 1 := by
        rw [← mul_pow]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1078 / 1000 : ℝ) ^ (2 * j))
      rw [← mul_assoc, hinv, one_mul] at hmul
      have hpow2 : ((1078 / 1000 : ℝ) ^ j) ^ 2 = (1078 / 1000 : ℝ) ^ (2 * j) := by
        rw [← pow_mul, mul_comm]
      rw [mul_pow ((1078 / 1000 : ℝ) ^ j), hpow2]
      exact hmul
    have hsin_nn : 0 ≤ Real.sin c / Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) := by
      have hb_lt : ((3 * j + 1 : ℕ) : ℝ) * c < Real.pi := by
        have h1 : ((3 * j + 1 : ℕ) : ℝ) ≤ 40 := by exact_mod_cast (by omega : 3 * j + 1 ≤ 40)
        have := mul_le_mul h1 hc_ub hc_pos.le (by norm_num)
        linarith [Real.pi_gt_d4]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hc_pos.le (by linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ 3 * j + 1) : (1 : ℝ) ≤ ((3 * j + 1 : ℕ) : ℝ)) hc_pos.le]))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hb_lt.le)
    nlinarith only [h2, div_nonneg (norm_nonneg (1 - q)) (norm_nonneg (1 - q ^ (3 * j + 1))),
      mul_nonneg (by positivity : 0 ≤ (1078 / 1000 : ℝ) ^ j) hsin_nn]
  have hb_ub : ((3 * j + 1 : ℕ) : ℝ) * c ≤ 18 / 100 := by
    have h1 : ((3 * j + 1 : ℕ) : ℝ) ≤ 40 := by exact_mod_cast (by omega : 3 * j + 1 ≤ 40)
    have := mul_le_mul h1 hc_ub hc_pos.le (by norm_num); linarith
  have hsin_le : Real.sin c / Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) ≤
      (1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000) := by
    have hr := sin_ratio_le_mul_inv (by omega : 1 ≤ 1) (by omega : 1 ≤ 3 * j + 1) hc_pos
      (by linarith [Real.pi_gt_d4])
    simp only [Nat.cast_one, one_mul] at hr
    have hd : (994 / 1000 : ℝ) ≤ 1 - (((3 * j + 1 : ℕ) : ℝ) * c) ^ 2 / 6 := by
      nlinarith only [hb_ub, show (0 : ℝ) ≤ ((3 * j + 1 : ℕ) : ℝ) * c by positivity]
    exact le_trans hr (div_le_div_of_nonneg_left (by positivity) (by norm_num) hd)
  have hrat_num : ‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖ ≤
      (1078 / 1000 : ℝ) ^ j * ((1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000)) :=
    le_trans hratio_le (mul_le_mul_of_nonneg_left hsin_le (by positivity))
  have hD := norm_polyD_j_peak_le hn hj1 hj13 hr0 hr1 hθ
  have hcomb := mul_le_mul hrat_num hD (norm_nonneg _) (by positivity)
  have hP0_nn : 0 ≤ ‖P0c q n‖ := norm_nonneg _
  dsimp only [boundE]
  by_cases hj_eq1 : j = 1
  · subst hj_eq1; simp only [↓reduceIte, pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at hcomb ⊢
    linarith only [hcomb, hP0_nn]
  · by_cases hj_eq2 : j = 2
    · subst hj_eq2; simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at hcomb ⊢
      linarith only [hcomb, hP0_nn]
    · by_cases hj_eq3 : j = 3
      · subst hj_eq3; simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at hcomb ⊢
        linarith only [hcomb, hP0_nn]
      · dsimp only at hcomb
        rw [if_neg hj_eq1, if_neg hj_eq2, if_neg hj_eq3] at hcomb ⊢
        have h13 : (13 : ℝ) ≤ ((3 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 13 ≤ 3 * j + 1)
        have hinv13 : 1 / ((3 * j + 1 : ℕ) : ℝ) ≤ 1 / 13 :=
          one_div_le_one_div_of_le (by norm_num) h13
        have hcoeff : (1078 / 1000 : ℝ) ^ j * ((1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000)) *
            ((2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4)) ≤
            (284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (j - 4) := by
          have hpowj : (1078 / 1000 : ℝ) ^ j = (1078 / 1000 : ℝ) ^ 4 * (1078 / 1000 : ℝ) ^ (j - 4) := by
            rw [← pow_add, show 4 + (j - 4) = j by omega]
          have hmul_p : (1078 / 1000 : ℝ) ^ (j - 4) * (31 / 100 : ℝ) ^ (j - 4) ≤
              (335 / 1000 : ℝ) ^ (j - 4) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) (j - 4)
          have hnum : (1078 / 1000 : ℝ) ^ 4 * ((1 / 13 : ℝ) / (994 / 1000)) * (2695 / 1000000 : ℝ) ≤
              284 / 1000000 := by norm_num
          have hstep1 : (1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000) ≤ (1 / 13 : ℝ) / (994 / 1000) :=
            div_le_div_of_nonneg_right hinv13 (by norm_num)
          calc (1078 / 1000 : ℝ) ^ j * ((1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000)) *
                ((2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4))
              ≤ (1078 / 1000 : ℝ) ^ j * ((1 / 13 : ℝ) / (994 / 1000)) *
                ((2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4)) := by
                gcongr
            _ = ((1078 / 1000 : ℝ) ^ 4 * ((1 / 13 : ℝ) / (994 / 1000)) * (2695 / 1000000 : ℝ)) *
                ((1078 / 1000 : ℝ) ^ (j - 4) * (31 / 100 : ℝ) ^ (j - 4)) := by rw [hpowj]; ring
            _ ≤ (284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (j - 4) :=
                mul_le_mul hnum hmul_p (by positivity) (by norm_num)
        calc ‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖ * ‖termD q n j‖
            ≤ ((1078 / 1000 : ℝ) ^ j * ((1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000)) *
                ((2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4))) * ‖P0c q n‖ := by
              linarith
          _ ≤ ((284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (j - 4)) * ‖P0c q n‖ :=
              mul_le_mul_of_nonneg_right hcoeff hP0_nn


end BorweinH2

theorem OMA.solution : OMA.R_mo_29233_R1_H1_R1_H2_R1.H2 := by
  intro n j r θ hn hj1 hj13 hr0 hr1 hθ
  have h1 := BorweinH2.norm_polyD_j_peak_le hn hj1 hj13 hr0 hr1 hθ
  have h2 := BorweinH2.norm_polyE_j_peak_le hn hj1 hj13 hr0 hr1 hθ
  have hlt : 3 * j + 1 < n := by omega
  dsimp only at h1 h2 ⊢
  unfold BorweinH2.termD at h1 h2
  rw [if_pos hlt] at h1 h2
  exact ⟨h1, h2⟩
