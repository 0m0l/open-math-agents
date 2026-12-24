import OMAReductions.R_mo_29233_R1_H1_R1_H2_R1

/-!
Proves `OMA.R_mo_29233_R1_H1_R1_H2_R1.H3`: outer-tail bounds for `j > J_0(L)` (Case 1,
Case 2, and weighted `j ≥ 21` sum) and the `dW` domination `tD1 j ≤ dW j * P_0(r)`
for `101 ≤ n ≤ 7000` and `r ∈ [95183/100000, 1)`.
-/

namespace BorweinH3

open Finset

/-- `q`-Pochhammer symbol `(q^s; q^s)_m = ∏_{i=0}^{m-1} (1 - q^(s*(i+1)))` over any `CommRing`. -/
def qfac {R : Type*} [CommRing R] (q : R) (s m : ℕ) : R :=
  ∏ i ∈ Finset.range m, (1 - q ^ (s * (i + 1)))

lemma qfac_zero {R : Type*} [CommRing R] (q : R) (s : ℕ) : qfac q s 0 = 1 := by
  simp [qfac]

lemma qfac_succ {R : Type*} [CommRing R] (q : R) (s m : ℕ) :
    qfac q s (m + 1) = qfac q s m * (1 - q ^ (s * (m + 1))) := by
  simp [qfac, Finset.prod_range_succ]


private noncomputable def P0r (n : ℕ) (r : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k))

private noncomputable def tD1 (n j : ℕ) (r : ℝ) : ℝ :=
  r ^ (3 * j ^ 2 + 3 * j) *
    (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
    (qfac r 3 (3 * j + 1) / (qfac r 3 j * qfac r 3 (2 * j + 1))) *
    (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))

private noncomputable def tD2 (n j : ℕ) (r : ℝ) : ℝ :=
  let M := (n - 1) / 3
  r ^ (3 * j ^ 2 + 3 * j) *
    (qfac r 3 (M + j + 1) / (qfac r 3 (2 * j + 1) * qfac r 3 (M - j))) *
    (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
    (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k))

private lemma tD1_zero (n : ℕ) {r : ℝ} (hn : 2 ≤ n) (hr0 : 0 < r) (hr1 : r < 1) :
    tD1 n 0 r = P0r n r := by
  unfold tD1 P0r
  have hempty : Finset.Icc (n - 3 * 0) (n - 0 - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty, Finset.prod_empty, mul_one]
  have h1 : (1 : ℝ) - r ^ 3 ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 ≠ 0)]
  simp only [mul_zero, add_zero, zero_add, Nat.zero_pow (by omega : 0 < 2), pow_zero, one_mul,
    Nat.sub_zero, qfac, Finset.range_zero, Finset.prod_empty, Finset.range_one,
    Finset.prod_singleton, mul_one]
  rw [div_self h1, mul_one]

private lemma tD2_nonneg {n j : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 ≤ tD2 n j r := by
  unfold tD2; dsimp only
  have hqf : ∀ m : ℕ, 0 ≤ qfac r 3 m := fun m => by
    unfold qfac; exact Finset.prod_nonneg fun i _ => by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * (i + 1))]
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
    (div_nonneg (hqf _) (mul_nonneg (hqf _) (hqf _))))
    (Finset.prod_nonneg fun _ _ => by positivity))
    (Finset.prod_nonneg fun _ _ => by positivity)

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

noncomputable def wFn (x : ℝ) : ℝ := (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2

noncomputable def gSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)

noncomputable def LSaddle (n : ℕ) (r : ℝ) : ℝ := (1 - r ^ n) / (1 - r)

noncomputable def Xp (n p : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ p * r ^ k

private lemma one_add_x_add_sq_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x + x ^ 2 := by nlinarith

lemma wFn_le (x : ℝ) : wFn x ≤ 6 / 5 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := by
    have : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
    positivity
  rw [div_le_iff₀ hden]
  have hsos : 6 * (1 + x + x ^ 2) ^ 2 - 5 * (1 + 4 * x + x ^ 2) =
      (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by ring
  have hnn : 0 ≤ (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by positivity
  linarith

lemma mul_wFn_le {x : ℝ} (hx : 0 ≤ x) : x * wFn x ≤ 2 / 3 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := pow_pos (one_add_x_add_sq_pos hx) 2
  rw [mul_div_assoc', div_le_iff₀ hden]
  have hid : 2 * (1 + x + x ^ 2) ^ 2 - 3 * (x * (1 + 4 * x + x ^ 2)) =
      (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by ring
  have hnn : 0 ≤ (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by positivity
  linarith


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

lemma Xp_two_le_two_LSaddle_cube {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Xp n 2 r ≤ 2 * (LSaddle n r) ^ 3 := by
  rw [LSaddle_eq_sum hr1.ne]
  -- Combinatorial bound: `(∑_{a < n} r^a)^3 ≥ ∑_{k < n} ((k+1)(k+2)/2) r^k ≥ (1/2) Xp n 2 r`
  have hcube : (∑ a ∈ Finset.range n, r ^ a) ^ 3 =
      ∑ x ∈ (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n,
        r ^ (x.1.1 + x.1.2 + x.2) := by
    rw [pow_three, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_product, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [pow_add, pow_add]; ring
  set S3 := (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n
  set S3_lt := S3.filter (fun x => x.1.1 + x.1.2 + x.2 < n)
  have hge1 : ∑ x ∈ S3_lt, r ^ (x.1.1 + x.1.2 + x.2) ≤ ∑ x ∈ S3, r ^ (x.1.1 + x.1.2 + x.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => pow_nonneg hr0 _
  have hfib : ∑ x ∈ S3_lt, r ^ (x.1.1 + x.1.2 + x.2) =
      ∑ k ∈ Finset.range n, ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n) (g := fun x : (ℕ × ℕ) × ℕ => x.1.1 + x.1.2 + x.2)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    apply Finset.sum_congr rfl; intro k _
    have hcongr : ∑ x ∈ S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k), r ^ (x.1.1 + x.1.2 + x.2) =
        ∑ _x ∈ S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k), r ^ k :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ k ∈ Finset.range n,
      ((k + 1) * (k + 2) / 2 : ℕ) ≤ (S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card := by
    intro k hk; simp only [Finset.mem_range] at hk
    -- Map `(a, b)` with `a ≤ k`, `b ≤ k - a` injectively into `((a, b), k - a - b)`
    set P := (Finset.range (k + 1)).sigma (fun a => Finset.range (k + 1 - a))
    have hinj : Finset.card P ≤ (S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card := by
      apply Finset.card_le_card_of_injOn (fun p => ((p.1, p.2), k - p.1 - p.2))
      · intro p hp
        simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_coe, S3_lt, S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext heq.1.1 (heq_of_eq heq.1.2)
    have hPcard : P.card = (k + 1) * (k + 2) / 2 := by
      simp only [P, Finset.card_sigma, Finset.card_range]
      have hrev : ∑ a ∈ Finset.range (k + 1), (k + 1 - a) = ∑ a ∈ Finset.range (k + 1), (a + 1) := by
        have := Finset.sum_range_reflect (fun a => a + 1) (k + 1)
        rw [← this]; apply Finset.sum_congr rfl; intro a ha
        simp only [Finset.mem_range] at ha; omega
      rw [hrev]
      have hid := Finset.sum_range_id (k + 2)
      rw [Finset.sum_range_succ'] at hid
      simp only [Nat.add_zero] at hid
      have h2 : (k + 2) * (k + 2 - 1) / 2 = (k + 1) * (k + 2) / 2 := by
        rw [show k + 2 - 1 = k + 1 by omega]; congr 1; ring
      omega
    omega
  have hge2 : (1 / 2 : ℝ) * Xp n 2 r ≤
      ∑ k ∈ Finset.range n, ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
    unfold Xp
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
            ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
          apply Finset.sum_le_sum; intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk_lt : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
          have hc : (k ^ 2 : ℝ) ≤ 2 * ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) := by
            have h1 := hcard k hk_lt
            have h2 : k ^ 2 ≤ 2 * ((k + 1) * (k + 2) / 2) := by
              have hev : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := two_mul_tri (k + 1)
              nlinarith
            exact_mod_cast le_trans h2 (Nat.mul_le_mul_left 2 h1)
          nlinarith [pow_nonneg hr0 k]
      _ ≤ ∑ k ∈ Finset.range n,
            ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  linarith

lemma gSaddle_le_L3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    gSaddle n r ≤ (12 / 5 : ℝ) * (LSaddle n r) ^ 3 := by
  have h1 : gSaddle n r ≤ (6 / 5 : ℝ) * Xp n 2 r := by
    unfold gSaddle Xp
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_le (r ^ k)
    have hnn : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  have h2 := Xp_two_le_two_LSaddle_cube (n := n) hr0 hr1
  linarith

lemma gSaddle_le_n3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    gSaddle n r ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by
  unfold gSaddle
  have h1 : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) ≤
      (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          have hw := mul_wFn_le (pow_nonneg hr0 k)
          nlinarith [sq_nonneg (k : ℝ)]
      _ = (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  have hsq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
    have h6 : 6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 3 := by
      clear h1
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    linarith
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

private lemma geom_sum_tail_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ i ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne]
  have h1 : q ^ m - 1 ≥ -1 := by linarith [pow_nonneg hq0 m]
  rw [show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by
    have : q - 1 ≠ 0 := by linarith
    have : 1 - q ≠ 0 := by linarith
    field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 m]) (by linarith)

-- ---- Section 4F: Remainders `j > J0(L)` over `[-π, π]` (`ε_3`) ----

noncomputable def J0OfL (L : ℝ) : ℕ :=
  if L ≤ 26 then 6
  else if L ≤ 54 then 7
  else if L ≤ 120 then 8
  else if L ≤ 400 then 10
  else if L ≤ 1500 then 11
  else 13

lemma J0OfL_le_13 (L : ℝ) : J0OfL L ≤ 13 := by
  unfold J0OfL; split_ifs <;> omega

lemma J0OfL_ge_6 (L : ℝ) : 6 ≤ J0OfL L := by
  unfold J0OfL; split_ifs <;> omega

private noncomputable def dSeq : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ)) /
        (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ)) * dSeq j

private lemma dSeq_nonneg (j : ℕ) : 0 ≤ dSeq j := by
  induction j with
  | zero => simp [dSeq]
  | succ j ih => unfold dSeq; positivity

private lemma dSeq_step_le_quarter (j : ℕ) : dSeq (j + 1) ≤ (1 / 4 : ℝ) * dSeq j := by
  change (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ)) /
      (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ)) * dSeq j ≤ (1 / 4 : ℝ) * dSeq j
  apply mul_le_mul_of_nonneg_right _ (dSeq_nonneg j)
  rw [div_le_iff₀ (by positivity)]
  have h1 : (((3 * (j + 1) - 1 : ℕ) : ℝ)) = 3 * (j : ℝ) + 2 := by
    have : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
    rw [this]; push_cast; ring
  have h2 : (((3 * (j + 1) + 1 : ℕ) : ℝ)) = 3 * (j : ℝ) + 4 := by push_cast; ring
  have h3 : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
  have h4 : (((2 * (j + 1) + 1 : ℕ) : ℝ)) = 2 * (j : ℝ) + 3 := by push_cast; ring
  rw [h1, h2, h3, h4]
  nlinarith [sq_nonneg (j : ℝ)]

private lemma dSeq_le_quarter_pow {k j : ℕ} (hkj : k ≤ j) :
    dSeq j ≤ dSeq k * (1 / 4 : ℝ) ^ (j - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, pow_succ]
    calc dSeq (k + m + 1) ≤ (1 / 4 : ℝ) * dSeq (k + m) := dSeq_step_le_quarter (k + m)
      _ ≤ (1 / 4 : ℝ) * (dSeq k * (1 / 4 : ℝ) ^ m) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = dSeq k * ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ)) := by ring

private lemma dSeq_bounds :
    dSeq 7 ≤ 164 / 10 ^ 7 ∧
    dSeq 8 ≤ 383 / 10 ^ 8 ∧
    dSeq 9 ≤ 906 / 10 ^ 9 ∧
    dSeq 11 ≤ 515 / 10 ^ 10 ∧
    dSeq 12 ≤ 124 / 10 ^ 10 ∧
    dSeq 14 ≤ 72 / 10 ^ 11 ∧
    dSeq 16 ≤ 42 / 10 ^ 12 ∧
    dSeq 21 ≤ 42 / 10 ^ 15 := by
  have h0 : dSeq 0 = 1 := rfl
  have h1 : dSeq 1 = 8 / 54 := by simp [dSeq]; norm_num
  have h2 : dSeq 2 = (35 / 180) * dSeq 1 := by simp only [dSeq]; norm_num
  have h3 : dSeq 3 = (80 / 378) * dSeq 2 := by simp only [dSeq]; norm_num
  have h4 : dSeq 4 = (143 / 648) * dSeq 3 := by simp only [dSeq]; norm_num
  have h5 : dSeq 5 = (224 / 990) * dSeq 4 := by simp only [dSeq]; norm_num
  have h6 : dSeq 6 = (323 / 1404) * dSeq 5 := by simp only [dSeq]; norm_num
  have h7 : dSeq 7 = (440 / 1890) * dSeq 6 := by simp only [dSeq]; norm_num
  have h8 : dSeq 8 = (575 / 2448) * dSeq 7 := by simp only [dSeq]; norm_num
  have h9 : dSeq 9 = (728 / 3078) * dSeq 8 := by simp only [dSeq]; norm_num
  have h10 : dSeq 10 = (899 / 3780) * dSeq 9 := by simp only [dSeq]; norm_num
  have h11 : dSeq 11 = (1088 / 4554) * dSeq 10 := by simp only [dSeq]; norm_num
  have h12 : dSeq 12 = (1295 / 5400) * dSeq 11 := by simp only [dSeq]; norm_num
  have h13 : dSeq 13 = (1520 / 6318) * dSeq 12 := by simp only [dSeq]; norm_num
  have h14 : dSeq 14 = (1763 / 7308) * dSeq 13 := by simp only [dSeq]; norm_num
  have h15 : dSeq 15 = (2024 / 8370) * dSeq 14 := by simp only [dSeq]; norm_num
  have h16 : dSeq 16 = (2303 / 9504) * dSeq 15 := by simp only [dSeq]; norm_num
  have hb7 : dSeq 7 ≤ 164 / 10 ^ 7 := by rw [h7, h6, h5, h4, h3, h2, h1]; norm_num
  have hb8 : dSeq 8 ≤ 383 / 10 ^ 8 := by rw [h8]; linarith [hb7, dSeq_nonneg 7]
  have hb9 : dSeq 9 ≤ 906 / 10 ^ 9 := by rw [h9]; linarith [hb8, dSeq_nonneg 8]
  have hb11 : dSeq 11 ≤ 515 / 10 ^ 10 := by rw [h11, h10]; linarith [hb9, dSeq_nonneg 9]
  have hb12 : dSeq 12 ≤ 124 / 10 ^ 10 := by rw [h12]; linarith [hb11, dSeq_nonneg 11]
  have hb14 : dSeq 14 ≤ 72 / 10 ^ 11 := by rw [h14, h13]; linarith [hb12, dSeq_nonneg 12]
  have hb16 : dSeq 16 ≤ 42 / 10 ^ 12 := by rw [h16, h15]; linarith [hb14, dSeq_nonneg 14]
  have hb21 : dSeq 21 ≤ 42 / 10 ^ 15 := by
    have hq := dSeq_le_quarter_pow (show 16 ≤ 21 by omega)
    norm_num at hq; linarith
  exact ⟨hb7, hb8, hb9, hb11, hb12, hb14, hb16, hb21⟩

private lemma r_pow_one_sub_ratio_sq_le {a b : ℕ} {r : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ (b - a) * ((1 - r ^ a) / (1 - r ^ b)) ^ 2 ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
  set u : ℝ := -(1 / 2 : ℝ) * Real.log r
  have hu : 0 < u := by have := Real.log_neg hr0 hr1; dsimp only [u]; linarith
  have h1 := norm_one_sub_pow_sq (θ := 0) hr0 a
  have h2 := norm_one_sub_pow_sq (θ := 0) hr0 b
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zero_div, mul_zero,
    Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1 h2
  have hn_a : ‖(1 : ℂ) - ((r : ℂ)) ^ a‖ ^ 2 = (1 - r ^ a) ^ 2 := by
    have hcast : ((1 : ℂ) - (r : ℂ) ^ a) = (((1 - r ^ a : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith [pow_le_one₀ hr0.le hr1.le (n := a)])]
  have hn_b : ‖(1 : ℂ) - ((r : ℂ)) ^ b‖ ^ 2 = (1 - r ^ b) ^ 2 := by
    have hcast : ((1 : ℂ) - (r : ℂ) ^ b) = (((1 - r ^ b : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith [pow_le_one₀ hr0.le hr1.le (n := b)])]
  rw [hn_a] at h1; rw [hn_b] at h2
  have hrat := sinh_sq_add_sin_sq_ratio_of_le_u (a := (a : ℝ)) (b := (b : ℝ)) (u := u) (v := 0)
    (by positivity) (by exact_mod_cast hab) hu (by simp [hu.le])
  simp only [mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hrat
  have hrew : r ^ (b - a) * ((1 - r ^ a) / (1 - r ^ b)) ^ 2 =
      Real.sinh ((a : ℝ) * u) ^ 2 / Real.sinh ((b : ℝ) * u) ^ 2 := by
    rw [div_pow, h1, h2]
    have hrb : r ^ b = r ^ (b - a) * r ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
    rw [hrb]
    have hra_ne : (r ^ a : ℝ) ≠ 0 := pow_ne_zero a hr0.ne'
    have hrba_ne : (r ^ (b - a) : ℝ) ≠ 0 := pow_ne_zero (b - a) hr0.ne'
    change r ^ (b - a) * (4 * r ^ a * Real.sinh ((a : ℝ) * u) ^ 2 /
        (4 * (r ^ (b - a) * r ^ a) * Real.sinh ((b : ℝ) * u) ^ 2)) = _
    have hsh_ne : Real.sinh ((b : ℝ) * u) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos (by exact_mod_cast (by omega : 0 < b)) hu)).ne'
    field_simp [hra_ne, hrba_ne, hsh_ne]
  rw [hrew]; exact hrat

private lemma one_sub_pow_div_nat_anti {a b : ℕ} {r : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - r ^ b) / (1 - r ^ a) ≤ (b : ℝ) / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have h1a : 0 < 1 - r ^ a := by linarith [pow_lt_one₀ hr0 hr1 (by omega : a ≠ 0)]
  rw [div_le_div_iff₀ h1a ha_pos]
  have hga : 1 - r ^ a = (1 - r) * ∑ i ∈ Finset.range a, r ^ i := by
    have := geom_sum_mul r a; linarith
  have hgb : 1 - r ^ b = (1 - r) * ∑ i ∈ Finset.range b, r ^ i := by
    have := geom_sum_mul r b; linarith
  rw [hga, hgb]
  suffices h : (a : ℝ) * ∑ i ∈ Finset.range b, r ^ i ≤ (b : ℝ) * ∑ i ∈ Finset.range a, r ^ i by
    nlinarith [show 0 < 1 - r by linarith]
  have hsplit : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hle1 : ∑ i ∈ Finset.Ico a b, r ^ i ≤ ((b - a : ℕ) : ℝ) * r ^ a := by
    calc ∑ i ∈ Finset.Ico a b, r ^ i ≤ ∑ _i ∈ Finset.Ico a b, r ^ a :=
          Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one hr0 hr1.le (Finset.mem_Ico.mp hi).1
      _ = ((b - a : ℕ) : ℝ) * r ^ a := by simp [Nat.card_Ico]
  have hle2 : (a : ℝ) * r ^ a ≤ ∑ i ∈ Finset.range a, r ^ i := by
    calc (a : ℝ) * r ^ a = ∑ _i ∈ Finset.range a, r ^ a := by simp
      _ ≤ ∑ i ∈ Finset.range a, r ^ i :=
          Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one hr0 hr1.le (Finset.mem_range.mp hi).le
  have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by rw [Nat.cast_sub hab]
  rw [hcast] at hle1
  have hba_nn : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  nlinarith

private lemma wang_abcd_sq_le {a b c d : ℕ} {r : ℝ} (hb : 1 ≤ b) (_hbd : b ≤ d) (hdc : d ≤ c)
    (hca : c ≤ a) (he : a < c + d) (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ ((c + d - a) - b) * (((1 - r ^ a) * (1 - r ^ b)) / ((1 - r ^ c) * (1 - r ^ d))) ^ 2 ≤
      ((b : ℝ) / ((c + d - a : ℕ) : ℝ)) ^ 2 := by
  set e : ℕ := c + d - a
  have he_pos : 1 ≤ e := by omega
  have h1a : 0 < 1 - r ^ a := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : a ≠ 0)]
  have h1b : 0 < 1 - r ^ b := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : b ≠ 0)]
  have h1c : 0 < 1 - r ^ c := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : c ≠ 0)]
  have h1d : 0 < 1 - r ^ d := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : d ≠ 0)]
  have h1e : 0 < 1 - r ^ e := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : e ≠ 0)]
  have hprod_le : (1 - r ^ a) * (1 - r ^ e) ≤ (1 - r ^ c) * (1 - r ^ d) := by
    have hsub : (1 - r ^ c) * (1 - r ^ d) - (1 - r ^ a) * (1 - r ^ e) =
        r ^ e * (1 - r ^ (a - c)) * (1 - r ^ (a - d)) := by
      have hp1 : r ^ e * r ^ (a - c) = r ^ d := by rw [← pow_add]; congr 1; omega
      have hp2 : r ^ e * r ^ (a - d) = r ^ c := by rw [← pow_add]; congr 1; omega
      have hp3 : r ^ e * r ^ (a - c) * r ^ (a - d) = r ^ a := by rw [← pow_add, ← pow_add]; congr 1; omega
      have hp4 : r ^ c * r ^ d = r ^ a * r ^ e := by rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination hp1 + hp2 - hp3 + hp4
    have hnn1 : 0 ≤ 1 - r ^ (a - c) := by linarith [pow_le_one₀ hr0.le hr1.le (n := a - c)]
    have hnn2 : 0 ≤ 1 - r ^ (a - d) := by linarith [pow_le_one₀ hr0.le hr1.le (n := a - d)]
    have hnn : 0 ≤ r ^ e * (1 - r ^ (a - c)) * (1 - r ^ (a - d)) := by positivity
    linarith
  have hsplit_eq : ((1 - r ^ a) * (1 - r ^ b)) / ((1 - r ^ c) * (1 - r ^ d)) =
      (((1 - r ^ a) * (1 - r ^ e)) / ((1 - r ^ c) * (1 - r ^ d))) * ((1 - r ^ b) / (1 - r ^ e)) := by
    field_simp [h1c.ne', h1d.ne', h1e.ne']
  have hfac1 : (((1 - r ^ a) * (1 - r ^ e)) / ((1 - r ^ c) * (1 - r ^ d))) ^ 2 ≤ 1 := by
    have hle1 : ((1 - r ^ a) * (1 - r ^ e)) / ((1 - r ^ c) * (1 - r ^ d)) ≤ 1 :=
      (div_le_one (mul_pos h1c h1d)).mpr hprod_le
    nlinarith [div_nonneg (mul_nonneg h1a.le h1e.le) (mul_nonneg h1c.le h1d.le)]
  have hfac2 : r ^ (e - b) * ((1 - r ^ b) / (1 - r ^ e)) ^ 2 ≤ ((b : ℝ) / (e : ℝ)) ^ 2 := by
    by_cases hbe : b ≤ e
    · exact r_pow_one_sub_ratio_sq_le hb hbe hr0 hr1
    · have h0 : e - b = 0 := by omega
      rw [h0, pow_zero, one_mul]
      exact pow_le_pow_left₀ (by positivity) (one_sub_pow_div_nat_anti he_pos (by omega) hr0.le hr1) 2
  rw [hsplit_eq, mul_pow]
  calc r ^ (e - b) * ((((1 - r ^ a) * (1 - r ^ e)) / ((1 - r ^ c) * (1 - r ^ d))) ^ 2 *
          ((1 - r ^ b) / (1 - r ^ e)) ^ 2)
      = (((1 - r ^ a) * (1 - r ^ e)) / ((1 - r ^ c) * (1 - r ^ d))) ^ 2 *
          (r ^ (e - b) * ((1 - r ^ b) / (1 - r ^ e)) ^ 2) := by ring
    _ ≤ 1 * ((b : ℝ) / (e : ℝ)) ^ 2 := mul_le_mul hfac1 hfac2 (by positivity) (by norm_num)
    _ = ((b : ℝ) / (e : ℝ)) ^ 2 := one_mul _

private lemma r_pow_one_add_ratio_sq_le {a b : ℕ} {r : ℝ} (hab : a ≤ b)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ (b - a) * ((1 + r ^ a) / (1 + r ^ b)) ^ 2 ≤ 1 := by
  have hpos : 0 < (1 + r ^ b) ^ 2 := by positivity
  rw [div_pow, mul_div_assoc', div_le_one hpos]
  have hid : (1 + r ^ b) ^ 2 - r ^ (b - a) * (1 + r ^ a) ^ 2 =
      (1 - r ^ (b - a)) * (1 - r ^ (a + b)) := by
    have hp1 : r ^ (b - a) * r ^ a = r ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
    have hp2 : r ^ (b - a) * (r ^ a) ^ 2 = r ^ (a + b) := by
      rw [sq, ← mul_assoc, hp1, ← pow_add, add_comm]
    have hp3 : r ^ (b - a) * r ^ (a + b) = (r ^ b) ^ 2 := by
      rw [← pow_add, sq, ← pow_add]; congr 1; omega
    linear_combination -2 * hp1 - hp2 - hp3
  have hnn1 : 0 ≤ 1 - r ^ (b - a) := by linarith [pow_le_one₀ hr0 hr1 (n := b - a)]
  have hnn2 : 0 ≤ 1 - r ^ (a + b) := by linarith [pow_le_one₀ hr0 hr1 (n := a + b)]
  nlinarith

private lemma five_one_add_pow6_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * x * (1 + x) ≤ 5 * (1 + x ^ 6) := by
  have hid : 5 * (1 + x ^ 6) - 4 * x * (1 + x) =
      5 * (x ^ 3 - 1 / 2) ^ 2 + (5 * x + 4) * (x - 4 / 5) ^ 2 + (119 / 100 - 4 / 5 * x) := by ring
  nlinarith [sq_nonneg (x ^ 3 - 1 / 2), sq_nonneg (x - 4 / 5)]

private lemma tildeD_step_prod2_le {n j : ℕ} {r : ℝ} (hj : 1 ≤ j) (hle : 6 * j + 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) ≤
      ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
       (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
       (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) *
      (∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 + r ^ (3 * k))) := by
  have h13_le : ∀ t : ℕ, 1 + r ^ (3 * t) ≤ 1 + r ^ t + r ^ (2 * t) := by
    intro t
    have : r ^ (3 * t) ≤ r ^ t := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have : 0 ≤ r ^ (2 * t) := by positivity
    linarith
  by_cases hj1 : j = 1
  · subst hj1
    have hI1 : Finset.Icc (n - 3 * 1) (n - 1 - 1) = {n - 3, n - 2} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have hI0 : Finset.Icc (n - 3 * (1 - 1)) (n - (1 - 1) - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hI1, hI0, Finset.prod_empty, mul_one,
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]
    have h1 := h13_le (n - 3)
    have h2 := h13_le (n - 2)
    have h3 : (1 : ℝ) ≤ 1 + r ^ (n - 3 * 1 + 2) + r ^ (2 * (n - 3 * 1 + 2)) := by
      have : 0 ≤ r ^ (n - 3 * 1 + 2) := by positivity
      have : 0 ≤ r ^ (2 * (n - 3 * 1 + 2)) := by positivity
      linarith
    have h1' : 1 + r ^ (3 * (n - 3)) ≤ 1 + r ^ (n - 3 * 1) + r ^ (2 * (n - 3 * 1)) := by
      simpa [show n - 3 * 1 = n - 3 by omega] using h1
    have h2' : 1 + r ^ (3 * (n - 2)) ≤ 1 + r ^ (n - 3 * 1 + 1) + r ^ (2 * (n - 3 * 1 + 1)) := by
      simpa [show n - 3 * 1 + 1 = n - 2 by omega] using h2
    have hm := mul_le_mul h1' h2' (by positivity) (by positivity)
    have hnn : 0 ≤ (1 + r ^ (n - 3 * 1) + r ^ (2 * (n - 3 * 1))) *
        (1 + r ^ (n - 3 * 1 + 1) + r ^ (2 * (n - 3 * 1 + 1))) := by positivity
    nlinarith only [hm, h3, hnn]
  · have hI1 : Finset.Icc (n - 3 * j) (n - j - 1) =
        {n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} ∪ Finset.Icc (n - 3 * j + 3) (n - j - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hd1 : Disjoint ({n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} : Finset ℕ) (Finset.Icc (n - 3 * j + 3) (n - j - 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
    have hI2 : Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1) =
        insert (n - j) (Finset.Icc (n - 3 * j + 3) (n - j - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI1, Finset.prod_union hd1, hI2,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.prod_singleton,
        Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have hm := mul_le_mul (mul_le_mul (h13_le (n - 3 * j)) (h13_le (n - 3 * j + 1)) (by positivity) (by positivity))
      (h13_le (n - 3 * j + 2)) (by positivity) (by positivity)
    have h4 : (1 : ℝ) ≤ 1 + r ^ (3 * (n - j)) := by linarith [pow_nonneg hr0.le (3 * (n - j))]
    have hnn1 : 0 ≤ (1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
        (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
        (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))) := by positivity
    have hbr : (1 + r ^ (3 * (n - 3 * j))) * ((1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2)))) ≤
        ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
         (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
         (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) * (1 + r ^ (3 * (n - j))) := by
      have hm' : (1 + r ^ (3 * (n - 3 * j))) * ((1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2)))) ≤
          (1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
          (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
          (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))) := by
        have hassoc : (1 + r ^ (3 * (n - 3 * j))) * ((1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2)))) =
            (1 + r ^ (3 * (n - 3 * j))) * (1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2))) := by ring
        rw [hassoc]; exact hm
      nlinarith only [hm', h4, hnn1]
    have hP_nn : 0 ≤ ∏ k ∈ Finset.Icc (n - 3 * j + 3) (n - j - 1), (1 + r ^ (3 * k)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hmul := mul_le_mul_of_nonneg_right hbr hP_nn
    have hrhs : (((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
         (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
         (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) * (1 + r ^ (3 * (n - j)))) *
        (∏ k ∈ Finset.Icc (n - 3 * j + 3) (n - j - 1), (1 + r ^ (3 * k))) =
        ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
         (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
         (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) *
        ((1 + r ^ (3 * (n - j))) * ∏ k ∈ Finset.Icc (n - 3 * j + 3) (n - j - 1), (1 + r ^ (3 * k))) := by ring
    exact le_trans hmul hrhs.le

private lemma tildeD_step_rat_le {j : ℕ} {r : ℝ} (hj : 1 ≤ j) (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
      ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) ≤
      (((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) := by
  have hrat_sq : (r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
      ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3)))) ^ 2 ≤
      ((((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ))) ^ 2 := by
    have hr1_b := r_pow_one_sub_ratio_sq_le (by omega : 1 ≤ 3 * j - 1) (by omega : 3 * j - 1 ≤ 6 * j) hr0 hr1
    have hr2_b := r_pow_one_sub_ratio_sq_le (by omega : 1 ≤ 3 * j + 1) (by omega : 3 * j + 1 ≤ 6 * j + 3) hr0 hr1
    have hpow_le : (r ^ (6 * j)) ^ 2 ≤ r ^ (6 * j - (3 * j - 1)) * r ^ ((6 * j + 3) - (3 * j + 1)) := by
      rw [← pow_mul, ← pow_add]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have hmul := mul_le_mul hr1_b hr2_b (by positivity) (by positivity)
    have hrhs_eq : (((3 * j - 1 : ℕ) : ℝ) / ((6 * j : ℕ) : ℝ)) ^ 2 *
        (((3 * j + 1 : ℕ) : ℝ) / ((6 * j + 3 : ℕ) : ℝ)) ^ 2 =
        ((((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
          (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ))) ^ 2 := by
      have h6 : ((6 * j : ℕ) : ℝ) = 6 * (j : ℝ) := by push_cast; ring
      have h63 : ((6 * j + 3 : ℕ) : ℝ) = 3 * ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h6, h63]; ring
    rw [hrhs_eq] at hmul
    calc (r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
            ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3)))) ^ 2
        = (r ^ (6 * j)) ^ 2 * (((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) ^ 2 *
            ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) ^ 2) := by ring
      _ ≤ (r ^ (6 * j - (3 * j - 1)) * r ^ ((6 * j + 3) - (3 * j + 1))) *
            (((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) ^ 2 *
            ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (r ^ (6 * j - (3 * j - 1)) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) ^ 2) *
          (r ^ ((6 * j + 3) - (3 * j + 1)) * ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) ^ 2) := by ring
      _ ≤ _ := hmul
  have h1 : 0 ≤ 1 - r ^ (3 * j - 1) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * j - 1)]
  have h2 : 0 ≤ 1 - r ^ (3 * j + 1) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * j + 1)]
  have h3 : 0 ≤ 1 - r ^ (6 * j) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * j)]
  have h4 : 0 ≤ 1 - r ^ (6 * j + 3) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * j + 3)]
  nlinarith only [hrat_sq, show 0 ≤ r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
    ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) by positivity,
    show (0 : ℝ) ≤ (((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
      (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) by positivity]

private lemma tildeD_step_case1 {n j : ℕ} {r : ℝ} (hj : 1 ≤ j) (hle : 6 * j + 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    tD1 n j r ≤
      (((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) * tD1 n (j - 1) r := by
  set m := j - 1
  have hjm : j = m + 1 := by omega
  unfold tD1
  have hqb_m : qfac r 3 (3 * (j - 1) + 1) / (qfac r 3 (j - 1) * qfac r 3 (2 * (j - 1) + 1)) =
      qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1)) := by
    rw [show 3 * (j - 1) + 1 = 3 * m + 1 by omega, show j - 1 = m by omega,
        show 2 * (j - 1) + 1 = 2 * m + 1 by omega]
  rw [hqb_m]
  have hIcc1 : Finset.Icc (3 * (j - 1) + 2) (n - 3 * (j - 1) - 1) =
      ({3 * j - 1, 3 * j, 3 * j + 1} ∪ Finset.Icc (3 * j + 2) (n - 3 * j - 1)) ∪
        {n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
  have hdisjA : Disjoint ({3 * j - 1, 3 * j, 3 * j + 1} : Finset ℕ) (Finset.Icc (3 * j + 2) (n - 3 * j - 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
  have hdisjB : Disjoint ({3 * j - 1, 3 * j, 3 * j + 1} ∪ Finset.Icc (3 * j + 2) (n - 3 * j - 1))
      ({n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} : Finset ℕ) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
  have hprod1 : ∏ k ∈ Finset.Icc (3 * (j - 1) + 2) (n - 3 * (j - 1) - 1), (1 + r ^ k + r ^ (2 * k)) =
      ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
       (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
       (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1)))) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
       (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
       (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) := by
    rw [hIcc1, Finset.prod_union hdisjB, Finset.prod_union hdisjA]
    have hbot : ∏ k ∈ ({3 * j - 1, 3 * j, 3 * j + 1} : Finset ℕ), (1 + r ^ k + r ^ (2 * k)) =
        (1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
        (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
        (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1))) := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]; ring
    have htop : ∏ k ∈ ({n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} : Finset ℕ), (1 + r ^ k + r ^ (2 * k)) =
        (1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
        (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
        (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))) := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]; ring
    rw [hbot, htop]
  have hprod2_le := tildeD_step_prod2_le hj hle hr0 hr1
  have hrat_le := tildeD_step_rat_le hj hr0 hr1
  have hqf_top : qfac r 3 (3 * j + 1) = qfac r 3 (3 * m + 1) *
      (1 - r ^ (3 * (3 * j - 1))) * (1 - r ^ (3 * (3 * j))) * (1 - r ^ (3 * (3 * j + 1))) := by
    have hl : qfac r 3 (3 * j + 1) = qfac r 3 (((3 * m + 1 + 1) + 1) + 1) := by congr 1; omega
    rw [hl, qfac_succ, qfac_succ, qfac_succ]
    rw [show 3 * m + 1 + 1 = 3 * j - 1 by omega, show 3 * j - 1 + 1 = 3 * j by omega,
        show 3 * m + 3 + 1 = 3 * j + 1 by omega]
  have hqf_j : qfac r 3 j = qfac r 3 m * (1 - r ^ (3 * j)) := by
    rw [hjm, qfac_succ, show 3 * (m + 1) = 3 * j by omega]
  have hqf_2j : qfac r 3 (2 * j + 1) = qfac r 3 (2 * m + 1) *
      (1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)) := by
    have hl : qfac r 3 (2 * j + 1) = qfac r 3 ((2 * m + 1 + 1) + 1) := by congr 1; omega
    rw [hl, qfac_succ, qfac_succ,
        show 3 * (2 * m + 1 + 1) = 6 * j by omega, show 3 * (2 * m + 1 + 1 + 1) = 6 * j + 3 by omega]
  have hcyc : ∀ t : ℕ, 1 - r ^ (3 * t) = (1 - r ^ t) * (1 + r ^ t + r ^ (2 * t)) := by
    intro t; rw [show 3 * t = t * 3 by ring, show 2 * t = t * 2 by ring, pow_mul, pow_mul]; ring
  have hpow : r ^ (3 * j ^ 2 + 3 * j) = r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) * r ^ (6 * j) := by
    rw [← pow_add]; congr 1; rw [show j - 1 = m by omega, hjm]; ring
  have hqf_eq : qfac r 3 (3 * j + 1) / (qfac r 3 j * qfac r 3 (2 * j + 1)) =
      (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1))) *
      ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
       (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
       (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1)))) *
      ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
      ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) := by
    rw [hqf_top, hqf_j, hqf_2j, hcyc (3 * j - 1), hcyc (3 * j), hcyc (3 * j + 1)]
    have hn1 : 1 - r ^ (3 * j) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * j ≠ 0)]
    have hn2 : 1 - r ^ (6 * j) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 6 * j ≠ 0)]
    have hn3 : 1 - r ^ (6 * j + 3) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 6 * j + 3 ≠ 0)]
    have hq2 : qfac r 3 m ≠ 0 := (by unfold qfac; exact (Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]).ne')
    have hq3 : qfac r 3 (2 * m + 1) ≠ 0 := (by unfold qfac; exact (Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]).ne')
    have halg : ∀ (Q1 Q2 Q3 D1 D2 D3 E1 E2 E3 F1 F2 : ℝ),
        D2 ≠ 0 → F1 ≠ 0 → F2 ≠ 0 → Q2 ≠ 0 → Q3 ≠ 0 →
        Q1 * (D1 * E1) * (D2 * E2) * (D3 * E3) / (Q2 * D2 * (Q3 * F1 * F2)) =
        (Q1 / (Q2 * Q3)) * (E1 * E2 * E3) * (D1 / F1) * (D3 / F2) := by
      intro Q1 Q2 Q3 D1 D2 D3 E1 E2 E3 F1 F2 hD2 hF1 hF2 hQ2 hQ3
      field_simp [hD2, hF1, hF2, hQ2, hQ3]
    exact halg _ _ _ _ _ _ _ _ _ _ _ hn1 hn2 hn3 hq2 hq3
  have hbase_nn : 0 ≤ r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1))) *
      ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
       (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
       (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1)))) := by
    have hq1 : 0 < qfac r 3 (3 * m + 1) := by
      unfold qfac; exact Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
    have hq2 : 0 < qfac r 3 m := by
      unfold qfac; exact Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
    have hq3 : 0 < qfac r 3 (2 * m + 1) := by
      unfold qfac; exact Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (Finset.prod_nonneg fun _ _ => by positivity)) (div_nonneg hq1.le (mul_nonneg hq2.le hq3.le))) (by positivity)
  have hstep := mul_le_mul_of_nonneg_left
    (mul_le_mul hrat_le hprod2_le (Finset.prod_nonneg fun _ _ => by positivity)
      (by positivity : (0 : ℝ) ≤ (((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)))) hbase_nn
  rw [hpow, hqf_eq, hprod1]
  have hlhs : r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) * r ^ (6 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1)) *
        ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
         (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
         (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1)))) *
        ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
        ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3)))) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) =
      (r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
        (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1))) *
        ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
         (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
         (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1))))) *
      ((r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
        ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3)))) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))) := by ring
  have hrhs : (r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
        (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1))) *
        ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
         (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
         (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1))))) *
      ((((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) *
        (((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
          (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
          (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) *
          (∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 + r ^ (3 * k))))) =
      (((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) *
        (r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
          (((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
            (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
            (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1)))) *
            (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
            ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
             (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
             (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))))) *
          (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1))) *
          (∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 + r ^ (3 * k)))) := by ring
  rw [hlhs, ← hrhs]
  exact hstep

private lemma tildeD_case1_le {n j : ℕ} {r : ℝ} (hn : 2 ≤ n) (hle : 6 * j + 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    tD1 n j r ≤ dSeq j * P0r n r := by
  induction j with
  | zero => simp [dSeq, tD1_zero n hn hr0 hr1]
  | succ m ih =>
    have hst := tildeD_step_case1 (by omega : 1 ≤ m + 1) hle hr0 hr1
    simp only [Nat.add_sub_cancel] at hst
    have ih' := ih (by omega)
    have hfac_nn : (0 : ℝ) ≤ (((3 * (m + 1) - 1 : ℕ) : ℝ) * ((3 * (m + 1) + 1 : ℕ) : ℝ)) /
        (18 * ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1) + 1 : ℕ) : ℝ)) := by positivity
    calc tD1 n (m + 1) r
        ≤ (((3 * (m + 1) - 1 : ℕ) : ℝ) * ((3 * (m + 1) + 1 : ℕ) : ℝ)) /
            (18 * ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1) + 1 : ℕ) : ℝ)) * tD1 n m r := hst
      _ ≤ (((3 * (m + 1) - 1 : ℕ) : ℝ) * ((3 * (m + 1) + 1 : ℕ) : ℝ)) /
            (18 * ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1) + 1 : ℕ) : ℝ)) * (dSeq m * P0r n r) :=
          mul_le_mul_of_nonneg_left ih' hfac_nn
      _ = dSeq (m + 1) * P0r n r := by
          rw [show dSeq (m + 1) = (((3 * (m + 1) - 1 : ℕ) : ℝ) * ((3 * (m + 1) + 1 : ℕ) : ℝ)) /
            (18 * ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1) + 1 : ℕ) : ℝ)) * dSeq m from rfl]
          ring


private lemma tD2_M6_le_tildeD {n : ℕ} {r : ℝ} (hn : 8 ≤ n) (hr0 : 0 < r) (hr1 : r < 1) :
    tD2 n ((n - 2) / 6) r ≤ tD1 n ((n - 2) / 6) r := by
  set M6 := (n - 2) / 6
  set M := (n - 1) / 3
  set d := M - 2 * M6
  have hd_le : d ≤ 2 := by omega
  have hM_eq : M = 2 * M6 + d := by omega
  unfold tD2 tD1
  dsimp only
  have hempty : Finset.Icc (n - 3 * M6) (3 * M6 + 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty, Finset.filter_empty, Finset.prod_empty, mul_one,
      show M - M6 = M6 + d by omega]
  have hIcc_s1 : Finset.Icc (3 * M6 + 2) (n - 3 * M6 - 1) =
      Finset.Icc (3 * M6 + 2) (M + M6 + 1) ∪ Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc (3 * M6 + 2) (M + M6 + 1)) (Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hIcc_s2 : Finset.Icc (M + M6 + 2) (n - M6 - 1) =
      Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1) ∪ Finset.Icc (n - 3 * M6) (n - M6 - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj2 : Disjoint (Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1)) (Finset.Icc (n - 3 * M6) (n - M6 - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hIcc_s1, Finset.prod_union hdisj1, hIcc_s2, Finset.prod_union hdisj2]
  have hpart2 : ∏ k ∈ Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1), (1 + r ^ (3 * k)) ≤
      ∏ k ∈ Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1), (1 + r ^ k + r ^ (2 * k)) := by
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro k _; linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : k ≤ 3 * k), pow_nonneg hr0.le (2 * k)]
  have hqf_pos : ∀ k, 0 < qfac r 3 k := fun k => by
    unfold qfac; exact Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
  have hpart1 : qfac r 3 (M + M6 + 1) / (qfac r 3 (2 * M6 + 1) * qfac r 3 (M6 + d)) ≤
      (∏ k ∈ Finset.Icc (3 * M6 + 2) (M + M6 + 1), (1 + r ^ k + r ^ (2 * k))) *
        (qfac r 3 (3 * M6 + 1) / (qfac r 3 M6 * qfac r 3 (2 * M6 + 1))) := by
    have hcyc : ∀ t : ℕ, 1 - r ^ (3 * t) = (1 - r ^ t) * (1 + r ^ t + r ^ (2 * t)) := by
      intro t; rw [show 3 * t = t * 3 by ring, show 2 * t = t * 2 by ring, pow_mul, pow_mul]; ring
    interval_cases d
    · have h1 : M + M6 + 1 = 3 * M6 + 1 := by omega
      have hI : Finset.Icc (3 * M6 + 2) (3 * M6 + 1) = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [h1, hI, Finset.prod_empty, one_mul, mul_comm (qfac r 3 (2 * M6 + 1))]
      simp only [Nat.add_zero]; exact le_refl _
    · have h1 : M + M6 + 1 = 3 * M6 + 2 := by omega
      have hI : Finset.Icc (3 * M6 + 2) (3 * M6 + 2) = {3 * M6 + 2} := by ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      have hql : qfac r 3 (3 * M6 + 2) = qfac r 3 ((3 * M6 + 1) + 1) := by congr 1
      rw [h1, hI, Finset.prod_singleton, hql, qfac_succ r 3 (3 * M6 + 1), qfac_succ r 3 M6,
          show 3 * M6 + 1 + 1 = 3 * M6 + 2 by omega, hcyc (3 * M6 + 2)]
      have hle_f : 1 - r ^ (3 * M6 + 2) ≤ 1 - r ^ (3 * (M6 + 1)) := by
        linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 3 * M6 + 2 ≤ 3 * (M6 + 1))]
      have h1d : 0 < 1 - r ^ (3 * (M6 + 1)) := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (M6 + 1) ≠ 0)]
      have halg : ∀ (Q1 Q2 Q3 A B C : ℝ), Q2 ≠ 0 → Q3 ≠ 0 → C ≠ 0 →
          Q1 * (A * B) / (Q3 * (Q2 * C)) = (A / C) * (B * (Q1 / (Q2 * Q3))) := by
        intro Q1 Q2 Q3 A B C h2 h3 hC; field_simp [h2, h3, hC]
      rw [halg _ _ _ _ _ _ (hqf_pos M6).ne' (hqf_pos (2 * M6 + 1)).ne' h1d.ne']
      exact mul_le_of_le_one_left
        (mul_nonneg (by positivity) (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le)))
        ((div_le_one h1d).mpr hle_f)
    · have h1 : M + M6 + 1 = 3 * M6 + 3 := by omega
      have hI : Finset.Icc (3 * M6 + 2) (3 * M6 + 3) = {3 * M6 + 2, 3 * M6 + 3} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      have hql1 : qfac r 3 (3 * M6 + 3) = qfac r 3 (((3 * M6 + 1) + 1) + 1) := by congr 1
      have hql2 : qfac r 3 (M6 + 2) = qfac r 3 ((M6 + 1) + 1) := by congr 1
      rw [h1, hI, Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton,
          hql1, qfac_succ r 3 (3 * M6 + 1 + 1), qfac_succ r 3 (3 * M6 + 1),
          hql2, qfac_succ r 3 (M6 + 1), qfac_succ r 3 M6,
          show 3 * M6 + 1 + 1 = 3 * M6 + 2 by omega, show 3 * M6 + 2 + 1 = 3 * M6 + 3 by omega,
          hcyc (3 * M6 + 2), hcyc (3 * M6 + 3)]
      have hle_f1 : 1 - r ^ (3 * M6 + 2) ≤ 1 - r ^ (3 * (M6 + 1)) := by
        linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 3 * M6 + 2 ≤ 3 * (M6 + 1))]
      have hle_f2 : 1 - r ^ (3 * M6 + 3) ≤ 1 - r ^ (3 * (M6 + 1 + 1)) := by
        linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 3 * M6 + 3 ≤ 3 * (M6 + 1 + 1))]
      have h1d1 : 0 < 1 - r ^ (3 * (M6 + 1)) := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (M6 + 1) ≠ 0)]
      have h1d2 : 0 < 1 - r ^ (3 * (M6 + 1 + 1)) := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (M6 + 1 + 1) ≠ 0)]
      have halg : ∀ (Q1 Q2 Q3 A1 B1 A2 B2 C1 C2 : ℝ), Q2 ≠ 0 → Q3 ≠ 0 → C1 ≠ 0 → C2 ≠ 0 →
          Q1 * (A1 * B1) * (A2 * B2) / (Q3 * (Q2 * C1 * C2)) =
          ((A1 / C1) * (A2 / C2)) * (B1 * B2 * (Q1 / (Q2 * Q3))) := by
        intro Q1 Q2 Q3 A1 B1 A2 B2 C1 C2 h2 h3 hC1 hC2; field_simp [h2, h3, hC1, hC2]
      rw [halg _ _ _ _ _ _ _ _ _ (hqf_pos M6).ne' (hqf_pos (2 * M6 + 1)).ne' h1d1.ne' h1d2.ne']
      have hle12 : ((1 - r ^ (3 * M6 + 2)) / (1 - r ^ (3 * (M6 + 1)))) *
          ((1 - r ^ (3 * M6 + 3)) / (1 - r ^ (3 * (M6 + 1 + 1)))) ≤ 1 := by
        have ha1 := (div_le_one h1d1).mpr hle_f1
        have ha2 := (div_le_one h1d2).mpr hle_f2
        have hnn1 : 0 ≤ (1 - r ^ (3 * M6 + 2)) / (1 - r ^ (3 * (M6 + 1))) :=
          div_nonneg (by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * M6 + 2)]) h1d1.le
        have hnn2 : 0 ≤ (1 - r ^ (3 * M6 + 3)) / (1 - r ^ (3 * (M6 + 1 + 1))) :=
          div_nonneg (by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * M6 + 3)]) h1d2.le
        nlinarith only [ha1, ha2, hnn1, hnn2]
      exact mul_le_of_le_one_left
        (mul_nonneg (by positivity) (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le)))
        hle12
  have hbase_nn : 0 ≤ r ^ (3 * M6 ^ 2 + 3 * M6) *
      ∏ k ∈ Finset.Icc (n - 3 * M6) (n - M6 - 1), (1 + r ^ (3 * k)) :=
    mul_nonneg (pow_nonneg hr0.le _) (Finset.prod_nonneg fun _ _ => by positivity)
  have hpart1_nn : 0 ≤ (∏ k ∈ Finset.Icc (3 * M6 + 2) (M + M6 + 1), (1 + r ^ k + r ^ (2 * k))) *
      (qfac r 3 (3 * M6 + 1) / (qfac r 3 M6 * qfac r 3 (2 * M6 + 1))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le))
  have h12 := mul_le_mul hpart1 hpart2 (Finset.prod_nonneg fun _ _ => by positivity) hpart1_nn
  have hfin := mul_le_mul_of_nonneg_left h12 hbase_nn
  linarith

private lemma tD2_step_le {n j : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hj_lo : (n - 2) / 6 + 1 ≤ j) (hj_hi : 3 * j + 1 < n) (hr0 : 0 < r) (hr1 : r < 1) :
    let M := (n - 1) / 3
    tD2 n j r ≤ 5 * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) * tD2 n (j - 1) r := by
  intro M
  set m := j - 1
  have hjm : j = m + 1 := by omega
  have hqf_pos : ∀ k, 0 < qfac r 3 k := fun k => by
    unfold qfac; exact Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
  unfold tD2
  simp only []
  rw [show M - (j - 1) = M - j + 1 by omega,
      show M + (j - 1) + 1 = M + j by omega,
      show 2 * (j - 1) + 1 = 2 * m + 1 by omega]
  have hqf_a : qfac r 3 (M + j + 1) = qfac r 3 (M + j) * (1 - r ^ (3 * (M + j + 1))) := by
    rw [qfac_succ]
  have hqf_b : qfac r 3 (M - j + 1) = qfac r 3 (M - j) * (1 - r ^ (3 * (M - j + 1))) := by
    rw [qfac_succ]
  have hqf_c : qfac r 3 (2 * j + 1) = qfac r 3 (2 * m + 1) * (1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)) := by
    have hl : qfac r 3 (2 * j + 1) = qfac r 3 ((2 * m + 1 + 1) + 1) := by congr 1; omega
    rw [hl, qfac_succ, qfac_succ,
        show 3 * (2 * m + 1 + 1) = 6 * j by omega, show 3 * (2 * m + 1 + 1 + 1) = 6 * j + 3 by omega]
  have hp2_m : ∏ k ∈ Finset.Icc (M + (j - 1) + 2) (n - (j - 1) - 1), (1 + r ^ (3 * k)) =
      (1 + r ^ (3 * (M + j + 1))) * (1 + r ^ (3 * (n - j))) *
      ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k)) := by
    have hI : Finset.Icc (M + (j - 1) + 2) (n - (j - 1) - 1) =
        insert (M + j + 1) (insert (n - j) (Finset.Icc (M + j + 2) (n - j - 1))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega)]; ring
  have hp3_le : ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) ≤
      4 * (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) *
      ∏ k ∈ (Finset.Icc (n - 3 * (j - 1)) (3 * (j - 1) + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) := by
    set S_j := (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k)
    set S_m := (Finset.Icc (n - 3 * (j - 1)) (3 * (j - 1) + 1)).filter (fun k => ¬3 ∣ k)
    have hsub : S_m ⊆ S_j := by
      intro k hk; simp only [S_m, S_j, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; exact ⟨⟨by omega, by omega⟩, hk.2⟩
    rw [← Finset.prod_sdiff hsub]
    have hsdiff_sub : S_j \ S_m ⊆
        ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪ {3 * j - 1, 3 * j + 1} := by
      intro k hk
      simp only [Finset.mem_sdiff, S_j, S_m, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      by_cases h1 : k ≤ n - 3 * j + 2
      · exact Or.inl ⟨⟨hk.1.1.1, h1⟩, hk.1.2⟩
      · right; omega
    have hprod_sdiff : ∏ k ∈ S_j \ S_m, (1 + r ^ k) ≤
        ∏ k ∈ ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪ {3 * j - 1, 3 * j + 1}, (1 + r ^ k) := by
      rw [← Finset.prod_sdiff hsdiff_sub]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.one_le_prod fun k _ => by linarith [pow_nonneg hr0.le k])
    have hprod_union : ∏ k ∈ ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪ {3 * j - 1, 3 * j + 1}, (1 + r ^ k) ≤
        (∏ k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) *
        (∏ k ∈ ({3 * j - 1, 3 * j + 1} : Finset ℕ), (1 + r ^ k)) := by
      have hsub_u : (((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪ {3 * j - 1, 3 * j + 1}) =
          ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪
            ({3 * j - 1, 3 * j + 1} \ ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k))) := by
        ext k; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hsub_u, Finset.prod_union disjoint_sdiff_self_right]
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => by positivity)
      rw [← Finset.prod_sdiff (Finset.sdiff_subset (s := ({3 * j - 1, 3 * j + 1} : Finset ℕ))
        (t := (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)))]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.one_le_prod fun k _ => by linarith [pow_nonneg hr0.le k])
    have hcard_le : ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)).card ≤ 2 := by
      have h3 : (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).card = 3 := by simp; omega
      have hdiv_mem : ∃ t ∈ Finset.Icc (n - 3 * j) (n - 3 * j + 2), 3 ∣ t := by
        set a := n - 3 * j
        rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h | h
        · exact ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨a + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rcases hdiv_mem with ⟨t, ht1, ht2⟩
      have hlt : ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)).card <
          (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have : t ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k) := by rw [heq]; exact ht1
        exact (Finset.mem_filter.mp this).2 ht2
      omega
    have hlow_le : ∏ k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) ≤ 4 := by
      calc ∏ k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)
          ≤ ∏ _k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (2 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun k _ => by linarith [pow_le_one₀ hr0.le hr1.le (n := k)])
        _ = (2 : ℝ) ^ ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)).card := by simp
        _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard_le
        _ = 4 := by norm_num
    have htop_eq : ∏ k ∈ ({3 * j - 1, 3 * j + 1} : Finset ℕ), (1 + r ^ k) =
        (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) := by
      rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]
    have hcomb : ∏ k ∈ S_j \ S_m, (1 + r ^ k) ≤ 4 * ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1))) := by
      calc ∏ k ∈ S_j \ S_m, (1 + r ^ k)
          ≤ ∏ k ∈ ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪ {3 * j - 1, 3 * j + 1}, (1 + r ^ k) := hprod_sdiff
        _ ≤ (∏ k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) *
            (∏ k ∈ ({3 * j - 1, 3 * j + 1} : Finset ℕ), (1 + r ^ k)) := hprod_union
        _ = (∏ k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) *
            ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1))) := by rw [htop_eq]
        _ ≤ 4 * ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1))) := mul_le_mul_of_nonneg_right hlow_le (by positivity)
    have hfin := mul_le_mul_of_nonneg_right hcomb
      (Finset.prod_nonneg (s := S_m) (f := fun k => 1 + r ^ k) fun _ _ => by positivity)
    have hassoc : (4 * ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)))) * (∏ k ∈ S_m, (1 + r ^ k)) =
        4 * (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) * (∏ k ∈ S_m, (1 + r ^ k)) := by ring
    exact le_trans hfin hassoc.le
  have habcd := wang_abcd_sq_le (a := 3 * (M + j + 1)) (b := 3 * (M - j + 1)) (c := 6 * j + 3) (d := 6 * j)
    (by omega) (by omega) (by omega) (by omega) (by omega) hr0 hr1
  have habcd_rhs : (((3 * (M - j + 1) : ℕ) : ℝ) / (((6 * j + 3) + 6 * j - 3 * (M + j + 1) : ℕ) : ℝ)) ^ 2 =
      (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) ^ 2 := by
    have h1 : ((3 * (M - j + 1) : ℕ) : ℝ) = 3 * ((M - j + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : (((6 * j + 3) + 6 * j - 3 * (M + j + 1) : ℕ) : ℝ) = 3 * ((3 * j - M : ℕ) : ℝ) := by
      have : (6 * j + 3) + 6 * j - 3 * (M + j + 1) = 3 * (3 * j - M) := by omega
      rw [this]; push_cast; ring
    rw [h1, h2]; congr 1; ring
  rw [habcd_rhs] at habcd
  have hpair1 := r_pow_one_add_ratio_sq_le (a := 3 * j - 1) (b := 3 * (M + j + 1)) (by omega) hr0.le hr1.le
  have hpair2 : r ^ (3 * M - 4) * ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    set x := Real.sqrt (r ^ (3 * M - 4))
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hx1 : x ≤ 1 := Real.sqrt_le_one.mpr (pow_le_one₀ hr0.le hr1.le)
    have hx_sq : x ^ 2 = r ^ (3 * M - 4) := Real.sq_sqrt (pow_nonneg hr0.le _)
    have hnum_le : r ^ (3 * j + 1) ≤ x := by
      have hsq : (r ^ (3 * j + 1)) ^ 2 ≤ x ^ 2 := by
        rw [hx_sq, ← pow_mul]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
      nlinarith only [hsq, hx0, pow_nonneg hr0.le (3 * j + 1)]
    have hden_ge : x ^ 6 ≤ r ^ (3 * (n - j)) := by
      have hx6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
      rw [hx6, hx_sq, ← pow_mul]
      exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have hlin : x * (1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j))) ≤ 5 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := five_one_add_pow6_ge hx0 hx1
      have h2 : x * (1 + r ^ (3 * j + 1)) ≤ x * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) hx0
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    rw [div_pow, mul_pow, hx_sq] at hsq
    simpa [div_pow, mul_div_assoc'] using hsq
  have htot_sq : (r ^ (6 * j) *
      (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
      ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) *
      ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j))))) ^ 2 ≤
      ((5 / 4 : ℝ) * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ))) ^ 2 := by
    have hexp_le : (r ^ (6 * j)) ^ 2 ≤
        r ^ (((6 * j + 3) + 6 * j - 3 * (M + j + 1)) - 3 * (M - j + 1)) *
        r ^ (3 * (M + j + 1) - (3 * j - 1)) * r ^ (3 * M - 4) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have hmul := mul_le_mul (mul_le_mul habcd hpair1 (by positivity) (by positivity))
      hpair2 (by positivity) (by positivity)
    calc (r ^ (6 * j) *
            (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
              ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
            ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) *
            ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j))))) ^ 2
        = (r ^ (6 * j)) ^ 2 *
          ((((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
            ((1 - r ^ (6 * j + 3)) * (1 - r ^ (6 * j)))) ^ 2 *
          ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) ^ 2 *
          ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) ^ 2) := by ring
      _ ≤ (r ^ (((6 * j + 3) + 6 * j - 3 * (M + j + 1)) - 3 * (M - j + 1)) *
            r ^ (3 * (M + j + 1) - (3 * j - 1)) * r ^ (3 * M - 4)) *
          ((((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
            ((1 - r ^ (6 * j + 3)) * (1 - r ^ (6 * j)))) ^ 2 *
          ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) ^ 2 *
          ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (r ^ (((6 * j + 3) + 6 * j - 3 * (M + j + 1)) - 3 * (M - j + 1)) *
            (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
              ((1 - r ^ (6 * j + 3)) * (1 - r ^ (6 * j)))) ^ 2) *
          (r ^ (3 * (M + j + 1) - (3 * j - 1)) * ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) ^ 2) *
          (r ^ (3 * M - 4) * ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) ^ 2) := by ring
      _ ≤ (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) ^ 2 * 1 * (5 / 4 : ℝ) ^ 2 := hmul
      _ = ((5 / 4 : ℝ) * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ))) ^ 2 := by ring
  have htot_le : r ^ (6 * j) *
      (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
      ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) *
      ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) ≤
      (5 / 4 : ℝ) * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) := by
    have hnn_l : 0 ≤ r ^ (6 * j) *
        (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
          ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
        ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) *
        ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) := by
      have ha : 0 ≤ 1 - r ^ (3 * (M + j + 1)) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * (M + j + 1))]
      have hb : 0 ≤ 1 - r ^ (3 * (M - j + 1)) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * (M - j + 1))]
      have hc : 0 ≤ 1 - r ^ (6 * j) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * j)]
      have hd : 0 ≤ 1 - r ^ (6 * j + 3) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * j + 3)]
      positivity
    nlinarith only [htot_sq, hnn_l, show (0 : ℝ) ≤ (5 / 4 : ℝ) * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) by positivity]
  have hpow : r ^ (3 * j ^ 2 + 3 * j) = r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) * r ^ (6 * j) := by
    rw [← pow_add]; congr 1; rw [show j - 1 = m by omega, hjm]; ring
  have hA_nn : 0 ≤ r ^ (3 * j ^ 2 + 3 * j) *
      (qfac r 3 (M + j + 1) / (qfac r 3 (2 * j + 1) * qfac r 3 (M - j))) *
      (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) :=
    mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le)))
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hstep1 := mul_le_mul_of_nonneg_left hp3_le hA_nn
  have hrew : r ^ (3 * j ^ 2 + 3 * j) *
      (qfac r 3 (M + j + 1) / (qfac r 3 (2 * j + 1) * qfac r 3 (M - j))) *
      (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
      (4 * (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) *
        ∏ k ∈ (Finset.Icc (n - 3 * (j - 1)) (3 * (j - 1) + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) =
      4 * (r ^ (6 * j) *
        (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
          ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
        ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) *
        ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j))))) *
      (r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
        (qfac r 3 (M + j) / (qfac r 3 (2 * m + 1) * qfac r 3 (M - j + 1))) *
        (∏ k ∈ Finset.Icc (M + (j - 1) + 2) (n - (j - 1) - 1), (1 + r ^ (3 * k))) *
        ∏ k ∈ (Finset.Icc (n - 3 * (j - 1)) (3 * (j - 1) + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) := by
    rw [hpow, hqf_a, hqf_b, hqf_c, hp2_m]
    have hn1 : 1 - r ^ (6 * j) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 6 * j ≠ 0)]
    have hn2 : 1 - r ^ (6 * j + 3) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 6 * j + 3 ≠ 0)]
    have hn3 : 1 - r ^ (3 * (M - j + 1)) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (M - j + 1) ≠ 0)]
    have hp1 : 1 + r ^ (3 * (M + j + 1)) ≠ 0 := by positivity
    have hp2 : 1 + r ^ (3 * (n - j)) ≠ 0 := by positivity
    have halg1 : ∀ (Q1 Q2 Q3 A1 A2 B1 B2 : ℝ),
        Q2 ≠ 0 → Q3 ≠ 0 → B1 ≠ 0 → B2 ≠ 0 → A2 ≠ 0 →
        Q1 * A1 / (Q2 * B1 * B2 * Q3) = (A1 * A2 / (B1 * B2)) * (Q1 / (Q2 * (Q3 * A2))) := by
      intro Q1 Q2 Q3 A1 A2 B1 B2 hQ2 hQ3 hB1 hB2 hA2; field_simp [hQ2, hQ3, hB1, hB2, hA2]
    have halg2 : ∀ (C1 C2 D1 D2 : ℝ), D1 ≠ 0 → D2 ≠ 0 →
        C1 * C2 = (C1 / D1) * (C2 / D2) * (D1 * D2) := by
      intro C1 C2 D1 D2 hD1 hD2; field_simp [hD1, hD2]
    rw [halg1 _ _ _ _ _ _ _ (hqf_pos (2 * m + 1)).ne' (hqf_pos (M - j)).ne' hn1 hn2 hn3,
        show (4 * (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1))) = 4 * ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1))) by ring,
        halg2 (1 + r ^ (3 * j - 1)) (1 + r ^ (3 * j + 1)) (1 + r ^ (3 * (M + j + 1))) (1 + r ^ (3 * (n - j))) hp1 hp2]
    ring
  have hprev_nn : 0 ≤ r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
      (qfac r 3 (M + j) / (qfac r 3 (2 * m + 1) * qfac r 3 (M - j + 1))) *
      (∏ k ∈ Finset.Icc (M + (j - 1) + 2) (n - (j - 1) - 1), (1 + r ^ (3 * k))) *
      ∏ k ∈ (Finset.Icc (n - 3 * (j - 1)) (3 * (j - 1) + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le)))
      (Finset.prod_nonneg fun _ _ => by positivity))
      (Finset.prod_nonneg fun _ _ => by positivity)
  rw [hrew] at hstep1
  have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htot_le (by norm_num : (0 : ℝ) ≤ 4)) hprev_nn
  linarith

-- Pure-integer Case 2 sum checker for `101 ≤ n ≤ 219` (scale `10^15`)
private def c2DSeqStep (u j : ℕ) : ℕ :=
  let den := 18 * j * (2 * j + 1)
  (u * (3 * j - 1) * (3 * j + 1) + den - 1) / den

private def c2DSeqNat : ℕ → ℕ
  | 0 => 10 ^ 15
  | j + 1 => c2DSeqStep (c2DSeqNat j) (j + 1)

private def c2SumGo (n M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, j, u, acc =>
      if 3 * j + 1 < n then
        let den := 3 * j - M
        let u' := (u * 5 * (M - j + 1) + den - 1) / den
        c2SumGo n M rem (j + 1) u' (acc + u')
      else acc

private def c2CheckOne (n : ℕ) : Bool :=
  let M := (n - 1) / 3
  let M6 := (n - 2) / 6
  let tot := c2SumGo n M (M - M6) (M6 + 1) (c2DSeqNat M6) 0
  14 * n ^ 3 * tot ^ 2 ≤ 10 * (12 * 10 ^ 11) ^ 2

private def c2CheckRange : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, n => c2CheckOne n && c2CheckRange rem (n + 1)

private lemma c2CheckRange_ok : c2CheckRange 119 101 = true := by decide

private lemma c2CheckRange_mem {rem start n : ℕ} (h : c2CheckRange rem start = true)
    (h1 : start ≤ n) (h2 : n < start + rem) : c2CheckOne n = true := by
  induction rem generalizing start with
  | zero => omega
  | succ rem ih =>
    unfold c2CheckRange at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : n = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

private lemma c2DSeqNat_sound (j : ℕ) : dSeq j ≤ (c2DSeqNat j : ℝ) / (10 ^ 15 : ℝ) := by
  induction j with
  | zero => simp [dSeq, c2DSeqNat]; norm_num
  | succ j ih =>
    unfold dSeq c2DSeqNat c2DSeqStep
    set den : ℕ := 18 * (j + 1) * (2 * (j + 1) + 1)
    have hden_pos : 0 < den := by positivity
    have hdiv : ((c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) : ℕ) : ℝ) / (den : ℝ) ≤
        (((c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) + den - 1) / den : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) ≤
          ((c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) + den - 1) / den) * den := by
        have hq := Nat.div_add_mod (c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) + den - 1) den
        rw [mul_comm] at hq
        have hm := Nat.mod_lt (c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) + den - 1) hden_pos
        omega
      exact_mod_cast hnat
    have hfac_nn : (0 : ℝ) ≤ (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ)) /
        (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ)) := by positivity
    have hden_eq : (den : ℝ) = 18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ) := by
      dsimp only [den]; push_cast; ring
    calc (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ)) /
            (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ)) * dSeq j
        ≤ (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ)) /
            (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ)) * ((c2DSeqNat j : ℝ) / (10 ^ 15 : ℝ)) :=
          mul_le_mul_of_nonneg_left ih hfac_nn
      _ = (((c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) : ℕ) : ℝ) / (den : ℝ)) / (10 ^ 15 : ℝ) := by
          rw [hden_eq]; push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hdiv (by positivity)

private lemma c2SumGo_sound {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : 0 < r) (hr1 : r < 1)
    (rem j u acc : ℕ) (hj_lo : (n - 2) / 6 + 1 ≤ j)
    (hu : tD2 n (j - 1) r ≤ (u : ℝ) / (10 ^ 15 : ℝ) * P0r n r) :
    ((acc : ℝ) / (10 ^ 15 : ℝ) * P0r n r) +
      (∑ k ∈ Finset.Icc j (j + rem - 1), if 3 * k + 1 < n then tD2 n k r else 0) ≤
      ((c2SumGo n ((n - 1) / 3) rem j u acc : ℝ) / (10 ^ 15 : ℝ)) * P0r n r := by
  have hP0_nn : 0 ≤ P0r n r := by
    unfold P0r; exact Finset.prod_nonneg fun _ _ => by positivity
  induction rem generalizing j u acc with
  | zero =>
    have hI : Finset.Icc j (j + 0 - 1) = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hI]; simp only [c2SumGo, Finset.sum_empty, add_zero]; exact le_refl _
  | succ rem ih =>
    unfold c2SumGo
    set M := (n - 1) / 3
    by_cases hlt : 3 * j + 1 < n
    · rw [if_pos hlt]
      set den : ℕ := 3 * j - M
      have hden_pos : 0 < den := by omega
      set u' : ℕ := (u * 5 * (M - j + 1) + den - 1) / den
      have hst := tD2_step_le hn hj_lo hlt hr0 hr1
      have hdiv : ((u * 5 * (M - j + 1) : ℕ) : ℝ) / (den : ℝ) ≤ (u' : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hnat : u * 5 * (M - j + 1) ≤ u' * den := by
          have hq := Nat.div_add_mod (u * 5 * (M - j + 1) + den - 1) den
          rw [mul_comm] at hq
          have hm := Nat.mod_lt (u * 5 * (M - j + 1) + den - 1) hden_pos
          dsimp only [u']; omega
        exact_mod_cast hnat
      have hu' : tD2 n j r ≤ (u' : ℝ) / (10 ^ 15 : ℝ) * P0r n r := by
        have hfac_nn : (0 : ℝ) ≤ 5 * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) := by positivity
        calc tD2 n j r
            ≤ 5 * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) * tD2 n (j - 1) r := hst
          _ ≤ 5 * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) *
                ((u : ℝ) / (10 ^ 15 : ℝ) * P0r n r) :=
              mul_le_mul_of_nonneg_left hu hfac_nn
          _ = (((u * 5 * (M - j + 1) : ℕ) : ℝ) / (den : ℝ)) / (10 ^ 15 : ℝ) * P0r n r := by
              dsimp only [den]; push_cast; ring
          _ ≤ (u' : ℝ) / (10 ^ 15 : ℝ) * P0r n r :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiv (by positivity)) hP0_nn
      have hsplit : Finset.Icc j (j + (rem + 1) - 1) = insert j (Finset.Icc (j + 1) (j + 1 + rem - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), if_pos hlt]
      have hih := ih (j + 1) u' (acc + u') (by omega) (by simpa using hu')
      have hacc : (((acc + u' : ℕ) : ℝ) / (10 ^ 15 : ℝ)) * P0r n r =
          (acc : ℝ) / (10 ^ 15 : ℝ) * P0r n r +
            (u' : ℝ) / (10 ^ 15 : ℝ) * P0r n r := by push_cast; ring
      linarith
    · rw [if_neg hlt]
      have hzero : ∑ k ∈ Finset.Icc j (j + (rem + 1) - 1), (if 3 * k + 1 < n then tD2 n k r else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [if_neg (by omega)]
      rw [hzero, add_zero]

private lemma tildeD_case2_sum_le {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : 0 < r) (hr1 : r < 1) :
    Real.sqrt (2 * Real.pi * gSaddle n r) *
      (∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), if 3 * j + 1 < n then tD2 n j r else 0) ≤
      (12 / 10000 : ℝ) * P0r n r := by
  set M := (n - 1) / 3
  set M6 := (n - 2) / 6
  have hP0_nn : 0 ≤ P0r n r := by
    unfold P0r; exact Finset.prod_nonneg fun _ _ => by positivity
  have hg_ub : 2 * Real.pi * gSaddle n r ≤ (14 / 10 : ℝ) * (n : ℝ) ^ 3 := by
    have hg := gSaddle_le_n3 (n := n) hr0.le
    have hpi := Real.pi_lt_d4
    have h1 : 2 * Real.pi * gSaddle n r ≤ 2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    have h2 : 2 * Real.pi * (2 / 9 : ℝ) ≤ 14 / 10 := by linarith
    have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg n) 3
    nlinarith only [h1, h2, hn3_nn]

  have hM6_le : tD2 n M6 r ≤ dSeq M6 * P0r n r :=
    le_trans (tD2_M6_le_tildeD (by omega) hr0 hr1) (tildeD_case1_le (by omega) (by omega) hr0 hr1)
  by_cases hn_small : n ≤ 219
  · have hchk : c2CheckOne n = true := c2CheckRange_mem c2CheckRange_ok hn (by omega)
    unfold c2CheckOne at hchk
    simp only [decide_eq_true_eq] at hchk
    set tot := c2SumGo n M (M - M6) (M6 + 1) (c2DSeqNat M6) 0
    have hbase : tD2 n M6 r ≤ (c2DSeqNat M6 : ℝ) / (10 ^ 15 : ℝ) * P0r n r :=
      le_trans hM6_le (mul_le_mul_of_nonneg_right (c2DSeqNat_sound M6) hP0_nn)
    have hgo := c2SumGo_sound hn hr0 hr1 (M - M6) (M6 + 1) (c2DSeqNat M6) 0 (le_refl _) (by simpa using hbase)
    rw [show M6 + 1 + (M - M6) - 1 = M by omega, Nat.cast_zero, zero_div, zero_mul, zero_add] at hgo
    have htot_sq : (14 / 10 : ℝ) * (n : ℝ) ^ 3 * ((tot : ℝ) / (10 ^ 15 : ℝ)) ^ 2 ≤ (12 / 10000 : ℝ) ^ 2 := by
      have hchk_r : (14 : ℝ) * (n : ℝ) ^ 3 * (tot : ℝ) ^ 2 ≤ 10 * (12 * (10 : ℝ) ^ 11) ^ 2 := by
        exact_mod_cast hchk
      rw [div_pow]; rw [show (14 / 10 : ℝ) * (n : ℝ) ^ 3 * ((tot : ℝ) ^ 2 / ((10 : ℝ) ^ 15) ^ 2) =
          ((14 : ℝ) * (n : ℝ) ^ 3 * (tot : ℝ) ^ 2) / (10 * ((10 : ℝ) ^ 15) ^ 2) by ring]
      rw [div_le_iff₀ (by positivity)]
      have hnum : 10 * (12 * (10 : ℝ) ^ 11) ^ 2 = (12 / 10000 : ℝ) ^ 2 * (10 * ((10 : ℝ) ^ 15) ^ 2) := by norm_num
      linarith
    have hsq_le : Real.sqrt (2 * Real.pi * gSaddle n r) * ((tot : ℝ) / (10 ^ 15 : ℝ)) ≤ 12 / 10000 := by
      have h1 : (Real.sqrt (2 * Real.pi * gSaddle n r) * ((tot : ℝ) / (10 ^ 15 : ℝ))) ^ 2 ≤ (12 / 10000 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by
          have : 0 ≤ gSaddle n r := by
            unfold gSaddle; exact Finset.sum_nonneg fun _ _ => by unfold wFn; positivity
          positivity)]
        exact le_trans (mul_le_mul_of_nonneg_right hg_ub (sq_nonneg _)) htot_sq
      have hnn := mul_nonneg (Real.sqrt_nonneg (2 * Real.pi * gSaddle n r)) (by positivity : (0 : ℝ) ≤ (tot : ℝ) / (10 ^ 15 : ℝ))
      nlinarith only [h1, hnn]
    calc Real.sqrt (2 * Real.pi * gSaddle n r) *
            (∑ j ∈ Finset.Icc (M6 + 1) M, if 3 * j + 1 < n then tD2 n j r else 0)
        ≤ Real.sqrt (2 * Real.pi * gSaddle n r) * (((tot : ℝ) / (10 ^ 15 : ℝ)) * P0r n r) :=
          mul_le_mul_of_nonneg_left hgo (Real.sqrt_nonneg _)
      _ = (Real.sqrt (2 * Real.pi * gSaddle n r) * ((tot : ℝ) / (10 ^ 15 : ℝ))) * P0r n r := by ring
      _ ≤ (12 / 10000 : ℝ) * P0r n r := mul_le_mul_of_nonneg_right hsq_le hP0_nn
  · push Not at hn_small
    set kcut : ℕ := (6 * M + 4) / 8
    have hstep_bnd : ∀ j : ℕ, M6 + 1 ≤ j → 3 * j + 1 < n →
        tD2 n j r ≤ (if j = M6 + 1 then (6 : ℝ) else if j ≤ kcut then 5 else 1) * tD2 n (j - 1) r := by
      intro j hj1 hj2
      have hst := tD2_step_le hn hj1 hj2 hr0 hr1
      have hnn_prev : 0 ≤ tD2 n (j - 1) r := by
        unfold tD2
        have hqf_pos : ∀ m : ℕ, 0 < qfac r 3 m := fun m =>
          Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
        exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
          (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le)))
          (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => by positivity)
      refine le_trans hst (mul_le_mul_of_nonneg_right ?_ hnn_prev)
      have hden_pos : (0 : ℝ) < ((3 * j - M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * j - M)
      split_ifs with heq hle_c
      · rw [mul_div_assoc', div_le_iff₀ hden_pos]
        have : 5 * (M - j + 1) ≤ 6 * (3 * j - M) := by omega
        exact_mod_cast this
      · rw [mul_div_assoc', div_le_iff₀ hden_pos]
        have : 5 * (M - j + 1) ≤ 5 * (3 * j - M) := by omega
        exact_mod_cast this
      · rw [mul_div_assoc', div_le_iff₀ hden_pos]
        have : 5 * (M - j + 1) ≤ 1 * (3 * j - M) := by omega
        exact_mod_cast this
    have hterm_le : ∀ j : ℕ, M6 + 1 ≤ j → 3 * j + 1 < n →
        tD2 n j r ≤ 6 * (5 : ℝ) ^ (M6 / 2 + 1) * tD2 n M6 r := by
      have hind : ∀ t : ℕ, 3 * (M6 + t) + 1 < n →
          tD2 n (M6 + t) r ≤
            (if t = 0 then (1 : ℝ) else 6 * (5 : ℝ) ^ (min (M6 + t) kcut - (M6 + 1))) * tD2 n M6 r := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro hlt
          have hst := hstep_bnd (M6 + t + 1) (by omega) hlt
          simp only [Nat.add_sub_cancel] at hst
          have hih := ih (by omega)
          have hD2_nn : 0 ≤ tD2 n M6 r := tD2_nonneg hr0 hr1
          by_cases ht0 : t = 0
          · subst ht0
            simp only [add_zero, ↓reduceIte, Nat.add_eq_left, one_ne_zero, min_eq_left (by omega : M6 + 1 ≤ kcut),
              Nat.sub_self, pow_zero, mul_one] at hst ⊢
            exact hst
          · rw [if_neg (by omega : M6 + t + 1 ≠ M6 + 1)] at hst
            rw [if_neg ht0] at hih
            rw [if_neg (by omega : t + 1 ≠ 0)]
            by_cases hc : M6 + t + 1 ≤ kcut
            · rw [if_pos hc] at hst
              have hexp : min (M6 + (t + 1)) kcut - (M6 + 1) = (min (M6 + t) kcut - (M6 + 1)) + 1 := by omega
              rw [hexp, pow_succ']
              calc tD2 n (M6 + t + 1) r ≤ 5 * tD2 n (M6 + t) r := hst
                _ ≤ 5 * (6 * (5 : ℝ) ^ (min (M6 + t) kcut - (M6 + 1)) * tD2 n M6 r) :=
                    mul_le_mul_of_nonneg_left hih (by norm_num)
                _ = 6 * (5 * (5 : ℝ) ^ (min (M6 + t) kcut - (M6 + 1))) * tD2 n M6 r := by ring
            · rw [if_neg hc, one_mul] at hst
              have hexp : min (M6 + (t + 1)) kcut - (M6 + 1) = min (M6 + t) kcut - (M6 + 1) := by omega
              rw [hexp]; exact le_trans hst hih
      intro j hj1 hj2
      have h1 := hind (j - M6) (by omega)
      rw [show M6 + (j - M6) = j by omega, if_neg (by omega : j - M6 ≠ 0)] at h1
      have hexp : min j kcut - (M6 + 1) ≤ M6 / 2 + 1 := by omega
      have hpow : (5 : ℝ) ^ (min j kcut - (M6 + 1)) ≤ (5 : ℝ) ^ (M6 / 2 + 1) :=
        pow_le_pow_right₀ (by norm_num) hexp
      have hD2_nn : 0 ≤ tD2 n M6 r := tD2_nonneg hr0 hr1
      exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hD2_nn)
    set k : ℕ := M6 / 2
    have hk18 : 18 ≤ k := by omega
    have hsum_le : (∑ j ∈ Finset.Icc (M6 + 1) M, if 3 * j + 1 < n then tD2 n j r else 0) ≤
        ((2 * k + 3 : ℕ) : ℝ) * (30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ)) *
          P0r n r := by
      have hdM6 : dSeq M6 ≤ (42 / 10 ^ 12 : ℝ) * (4 : ℝ) ^ 16 * (1 / 16 : ℝ) ^ k := by
        have h1 := dSeq_le_quarter_pow (show 16 ≤ M6 by omega)
        have h2 := dSeq_bounds.2.2.2.2.2.2.1
        have h3 : (1 / 4 : ℝ) ^ (M6 - 16) = (4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ M6 := by
          have hpow16 : (4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ 16 = 1 := by rw [← mul_pow]; norm_num
          calc (1 / 4 : ℝ) ^ (M6 - 16) = ((4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ 16) * (1 / 4 : ℝ) ^ (M6 - 16) := by rw [hpow16, one_mul]
            _ = (4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ (16 + (M6 - 16)) := by rw [pow_add]; ring
            _ = (4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ M6 := by rw [show 16 + (M6 - 16) = M6 by omega]
        have h4 : (1 / 4 : ℝ) ^ M6 ≤ (1 / 16 : ℝ) ^ k := by
          have : (1 / 16 : ℝ) ^ k = (1 / 4 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
          rw [this]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h5 : dSeq M6 ≤ (42 / 10 ^ 12 : ℝ) * ((4 : ℝ) ^ 16 * (1 / 16 : ℝ) ^ k) := by
          calc dSeq M6 ≤ dSeq 16 * (1 / 4 : ℝ) ^ (M6 - 16) := h1
            _ ≤ (42 / 10 ^ 12 : ℝ) * ((4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ M6) := by
                rw [← h3]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
            _ ≤ (42 / 10 ^ 12 : ℝ) * ((4 : ℝ) ^ 16 * (1 / 16 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
        linarith
      have hterm_each : ∀ j ∈ Finset.Icc (M6 + 1) M,
          (if 3 * j + 1 < n then tD2 n j r else 0) ≤
            30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r := by
        intro j hj; simp only [Finset.mem_Icc] at hj
        split_ifs with hlt
        · have h1 := hterm_le j hj.1 hlt
          have h2 : 6 * (5 : ℝ) ^ (k + 1) * (dSeq M6 * P0r n r) ≤
              30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r := by
            have hpow5 : 6 * (5 : ℝ) ^ (k + 1) = 30 * (5 : ℝ) ^ k := by rw [pow_succ]; ring
            have h516 : (5 : ℝ) ^ k * (1 / 16 : ℝ) ^ k = (5 / 16 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdM6 hP0_nn) (by positivity : (0 : ℝ) ≤ 30 * (5 : ℝ) ^ k)
            rw [hpow5]
            calc 30 * (5 : ℝ) ^ k * (dSeq M6 * P0r n r)
                ≤ 30 * (5 : ℝ) ^ k * ((42 / 10 ^ 12 : ℝ) * (4 : ℝ) ^ 16 * (1 / 16 : ℝ) ^ k * P0r n r) := hm
              _ = 30 * ((5 : ℝ) ^ k * (1 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r := by ring
              _ = 30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r := by rw [h516]
          exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hM6_le (by positivity)) h2)
        · exact mul_nonneg (by positivity) hP0_nn
      calc (∑ j ∈ Finset.Icc (M6 + 1) M, if 3 * j + 1 < n then tD2 n j r else 0)
          ≤ ∑ _j ∈ Finset.Icc (M6 + 1) M,
              (30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r) :=
            Finset.sum_le_sum hterm_each
        _ = ((Finset.Icc (M6 + 1) M).card : ℝ) *
              (30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r) := by simp
        _ ≤ ((2 * k + 3 : ℕ) : ℝ) *
              (30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hP0_nn)
            have hcard : (Finset.Icc (M6 + 1) M).card ≤ 2 * k + 3 := by simp only [Nat.card_Icc]; omega
            exact_mod_cast hcard
        _ = _ := by ring
    have hmono_k : ((12 * k + 13 : ℕ) : ℝ) ^ 2 * ((2 * k + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ k ≤
        (229 : ℝ) ^ 2 * 39 * (5 / 16 : ℝ) ^ 18 := by
      suffices hgen : ∀ t : ℕ, 18 ≤ t → ((12 * t + 13 : ℕ) : ℝ) ^ 2 * ((2 * t + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ t ≤
          (229 : ℝ) ^ 2 * 39 * (5 / 16 : ℝ) ^ 18 from hgen k hk18
      intro t_in ht_in
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht_in
      clear ht_in
      induction m with
      | zero => norm_num
      | succ m ih =>
        set t := 18 + m
        have ht : 18 ≤ t := by omega
        have hstep : ((12 * (t + 1) + 13 : ℕ) : ℝ) ^ 2 * ((2 * (t + 1) + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ (t + 1) ≤
            ((12 * t + 13 : ℕ) : ℝ) ^ 2 * ((2 * t + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ t := by
          rw [pow_succ]
          have h1 : ((12 * (t + 1) + 13 : ℕ) : ℝ) ≤ (241 / 229 : ℝ) * ((12 * t + 13 : ℕ) : ℝ) := by
            have ht_r : (18 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
            push_cast; linarith
          have h2 : ((2 * (t + 1) + 3 : ℕ) : ℝ) ≤ (41 / 39 : ℝ) * ((2 * t + 3 : ℕ) : ℝ) := by
            have ht_r : (18 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
            push_cast; linarith
          have h1sq := pow_le_pow_left₀ (by positivity) h1 2
          have hmul := mul_le_mul h1sq h2 (by positivity) (by positivity)
          have hnum : (241 / 229 : ℝ) ^ 2 * (41 / 39 : ℝ) * (5 / 16 : ℝ) ≤ 1 := by norm_num
          have hnn : 0 ≤ ((12 * t + 13 : ℕ) : ℝ) ^ 2 * ((2 * t + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ t := by positivity
          calc ((12 * (t + 1) + 13 : ℕ) : ℝ) ^ 2 * ((2 * (t + 1) + 3 : ℕ) : ℝ) * ((5 / 16 : ℝ) ^ t * (5 / 16 : ℝ))
              ≤ (((241 / 229 : ℝ) * ((12 * t + 13 : ℕ) : ℝ)) ^ 2 *
                  ((41 / 39 : ℝ) * ((2 * t + 3 : ℕ) : ℝ))) * ((5 / 16 : ℝ) ^ t * (5 / 16 : ℝ)) :=
                mul_le_mul_of_nonneg_right hmul (by positivity)
            _ = ((241 / 229 : ℝ) ^ 2 * (41 / 39 : ℝ) * (5 / 16 : ℝ)) *
                (((12 * t + 13 : ℕ) : ℝ) ^ 2 * ((2 * t + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ t) := by ring
            _ ≤ 1 * (((12 * t + 13 : ℕ) : ℝ) ^ 2 * ((2 * t + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ t) :=
                mul_le_mul_of_nonneg_right hnum hnn
            _ = _ := one_mul _
        rw [show 18 + (m + 1) = t + 1 by dsimp only [t]; omega]
        exact le_trans hstep ih
    have hsqg_ub : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ (12 / 140 : ℝ) * ((12 * k + 13 : ℕ) : ℝ) ^ 2 := by
      have hn_le : (n : ℝ) ≤ ((12 * k + 13 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 12 * k + 13)
      have hn_ge : (220 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 220 ≤ n)
      have hsq : 2 * Real.pi * gSaddle n r ≤ ((12 / 140 : ℝ) * ((12 * k + 13 : ℕ) : ℝ) ^ 2) ^ 2 := by
        have h1 : (14 / 10 : ℝ) * (n : ℝ) ^ 3 ≤ ((12 / 140 : ℝ) * (n : ℝ) ^ 2) ^ 2 := by
          have h1a : (14 / 10 : ℝ) ≤ (12 / 140 : ℝ) ^ 2 * (n : ℝ) := by linarith only [hn_ge]
          have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg n) 3
          nlinarith only [h1a, hn3_nn]
        have h2 : ((12 / 140 : ℝ) * (n : ℝ) ^ 2) ^ 2 ≤ ((12 / 140 : ℝ) * ((12 * k + 13 : ℕ) : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2) (by norm_num)) 2
        linarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hnum_final : (12 / 140 : ℝ) * ((229 : ℝ) ^ 2 * 39 * (5 / 16 : ℝ) ^ 18) *
        (30 * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ)) ≤ 12 / 10000 := by norm_num
    calc Real.sqrt (2 * Real.pi * gSaddle n r) *
            (∑ j ∈ Finset.Icc (M6 + 1) M, if 3 * j + 1 < n then tD2 n j r else 0)
        ≤ ((12 / 140 : ℝ) * ((12 * k + 13 : ℕ) : ℝ) ^ 2) *
            (((2 * k + 3 : ℕ) : ℝ) * (30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ)) *
              P0r n r) :=
          mul_le_mul hsqg_ub hsum_le (Finset.sum_nonneg fun j _ => by
            split_ifs
            · exact tD2_nonneg hr0 hr1
            · rfl) (by positivity)
      _ = ((12 / 140 : ℝ) * (((12 * k + 13 : ℕ) : ℝ) ^ 2 * ((2 * k + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ k) *
            (30 * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ))) * P0r n r := by ring
      _ ≤ ((12 / 140 : ℝ) * ((229 : ℝ) ^ 2 * 39 * (5 / 16 : ℝ) ^ 18) *
            (30 * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ))) * P0r n r := by
          apply mul_le_mul_of_nonneg_right _ hP0_nn
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hmono_k (by norm_num)
      _ ≤ (12 / 10000 : ℝ) * P0r n r := mul_le_mul_of_nonneg_right hnum_final hP0_nn

private lemma case1_D_sum_le {n : ℕ} {r : ℝ} (hn1 : 101 ≤ n) (hn2 : n ≤ 7000)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let J0 := J0OfL (LSaddle n r)
    Real.sqrt (2 * Real.pi * gSaddle n r) *
      (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tD1 n j r) ≤
      (113 / 10000 : ℝ) * P0r n r := by
  intro J0
  have hrpos : 0 < r := by linarith
  have hP0_nn : 0 ≤ P0r n r := by
    unfold P0r; exact Finset.prod_nonneg fun _ _ => by positivity
  have hsum_d : ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tD1 n j r ≤
      (4 / 3 : ℝ) * dSeq (J0 + 1) * P0r n r := by
    calc ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tD1 n j r
        ≤ ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6),
            dSeq (J0 + 1) * (1 / 4 : ℝ) ^ (j - (J0 + 1)) * P0r n r := by
          apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
          exact le_trans (tildeD_case1_le (by omega) (by omega) hrpos hr1)
            (mul_le_mul_of_nonneg_right (dSeq_le_quarter_pow hj.1) hP0_nn)
      _ = (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), (1 / 4 : ℝ) ^ (j - (J0 + 1))) *
            (dSeq (J0 + 1) * P0r n r) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
      _ ≤ (4 / 3 : ℝ) * (dSeq (J0 + 1) * P0r n r) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (dSeq_nonneg _) hP0_nn)
          by_cases hemp : (n - 2) / 6 < J0 + 1
          · have hI : Finset.Icc (J0 + 1) ((n - 2) / 6) = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hI, Finset.sum_empty]; norm_num
          · have hbij : ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), (1 / 4 : ℝ) ^ (j - (J0 + 1)) =
                ∑ i ∈ Finset.range ((n - 2) / 6 - J0), (1 / 4 : ℝ) ^ i := by
              apply Finset.sum_bij (fun j _ => j - (J0 + 1))
              · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
              · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
              · intro i hi; simp only [Finset.mem_range] at hi
                exact ⟨i + (J0 + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [hbij]
            have hg := geom_sum_tail_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) ((n - 2) / 6 - J0)
            norm_num at hg; exact hg
      _ = (4 / 3 : ℝ) * dSeq (J0 + 1) * P0r n r := by ring
  have hgL := gSaddle_le_L3 (n := n) hrpos.le hr1
  have hgn := gSaddle_le_n3 (n := n) hrpos.le
  have hL_nn : 0 ≤ LSaddle n r := by linarith [LSaddle_ge_of_r_ge hn1 hr0 hr1]
  have hpi := Real.pi_lt_d4
  have hdb := dSeq_bounds
  have hband : Real.sqrt (2 * Real.pi * gSaddle n r) * ((4 / 3 : ℝ) * dSeq (J0 + 1)) ≤ 113 / 10000 := by
    dsimp only [J0]; unfold J0OfL
    by_cases h1 : LSaddle n r ≤ 26
    · rw [if_pos h1]
      have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 516 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        have hL3 : (LSaddle n r) ^ 3 ≤ 26 ^ 3 := pow_le_pow_left₀ hL_nn h1 3
        have hg1 : gSaddle n r ≤ (12 / 5 : ℝ) * 26 ^ 3 := by linarith
        nlinarith only [Real.pi_pos, hpi, hg1]
      have hd := hdb.1
      have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
        (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
      linarith
    · rw [if_neg h1]
      by_cases h2 : LSaddle n r ≤ 54
      · rw [if_pos h2]
        have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 1542 := by
          refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
          have hL3 : (LSaddle n r) ^ 3 ≤ 54 ^ 3 := pow_le_pow_left₀ hL_nn h2 3
          have hg1 : gSaddle n r ≤ (12 / 5 : ℝ) * 54 ^ 3 := by linarith
          nlinarith only [Real.pi_pos, hpi, hg1]
        have hd := hdb.2.1
        have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
          (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
        linarith
      · rw [if_neg h2]
        by_cases h3 : LSaddle n r ≤ 120
        · rw [if_pos h3]
          have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 5106 := by
            refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
            have hL3 : (LSaddle n r) ^ 3 ≤ 120 ^ 3 := pow_le_pow_left₀ hL_nn h3 3
            have hg1 : gSaddle n r ≤ (12 / 5 : ℝ) * 120 ^ 3 := by linarith
            nlinarith only [Real.pi_pos, hpi, hg1]
          have hd := hdb.2.2.1
          have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
            (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
          linarith
        · rw [if_neg h3]
          by_cases h4 : LSaddle n r ≤ 400
          · rw [if_pos h4]
            have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 31070 := by
              refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
              have hL3 : (LSaddle n r) ^ 3 ≤ 400 ^ 3 := pow_le_pow_left₀ hL_nn h4 3
              have hg1 : gSaddle n r ≤ (12 / 5 : ℝ) * 400 ^ 3 := by linarith
              nlinarith only [Real.pi_pos, hpi, hg1]
            have hd := hdb.2.2.2.1
            have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
              (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
            linarith
          · rw [if_neg h4]
            by_cases h5 : LSaddle n r ≤ 1500
            · rw [if_pos h5]
              have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 225600 := by
                refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
                have hL3 : (LSaddle n r) ^ 3 ≤ 1500 ^ 3 := pow_le_pow_left₀ hL_nn h5 3
                have hg1 : gSaddle n r ≤ (12 / 5 : ℝ) * 1500 ^ 3 := by linarith
                nlinarith only [Real.pi_pos, hpi, hg1]
              have hd := hdb.2.2.2.2.1
              have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
                (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
              linarith
            · rw [if_neg h5]
              have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 692100 := by
                refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
                have hn_r : (n : ℝ) ≤ 7000 := by exact_mod_cast hn2
                have hn3 : (n : ℝ) ^ 3 ≤ 7000 ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_r 3
                have hg1 : gSaddle n r ≤ (2 / 9 : ℝ) * 7000 ^ 3 := by linarith
                nlinarith only [Real.pi_pos, hpi, hg1]
              have hd := hdb.2.2.2.2.2.1
              have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
                (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
              linarith
  calc Real.sqrt (2 * Real.pi * gSaddle n r) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tD1 n j r)
      ≤ Real.sqrt (2 * Real.pi * gSaddle n r) * ((4 / 3 : ℝ) * dSeq (J0 + 1) * P0r n r) :=
        mul_le_mul_of_nonneg_left hsum_d (Real.sqrt_nonneg _)
    _ = (Real.sqrt (2 * Real.pi * gSaddle n r) * ((4 / 3 : ℝ) * dSeq (J0 + 1))) * P0r n r := by ring
    _ ≤ (113 / 10000 : ℝ) * P0r n r := mul_le_mul_of_nonneg_right hband hP0_nn


private lemma dSeq_eq_dW (j : ℕ) :
    dSeq j = ∏ i ∈ Finset.Icc 1 j,
      (((3 * i - 1 : ℕ) : ℝ) * ((3 * i + 1 : ℕ) : ℝ) / (18 * (i : ℝ) * ((2 * i + 1 : ℕ) : ℝ))) := by
  induction j with
  | zero => simp [dSeq]
  | succ m ih =>
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), ← ih]
    rfl

private lemma j21_sum_le {n : ℕ} {r : ℝ} (hn1 : 101 ≤ n) (hn2 : n ≤ 7000)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    Real.sqrt (2 * Real.pi * gSaddle n r) *
      (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 n j r)) ≤
      (14 / 10000 : ℝ) * P0r n r := by
  have hrpos : 0 < r := by linarith
  have hP0_nn : 0 ≤ P0r n r := by unfold P0r; exact Finset.prod_nonneg fun _ _ => by positivity
  have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 692100 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hn_r : (n : ℝ) ≤ 7000 := by exact_mod_cast hn2
    have hn3 : (n : ℝ) ^ 3 ≤ 7000 ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_r 3
    have hg1 : gSaddle n r ≤ (2 / 9 : ℝ) * 7000 ^ 3 := by linarith [gSaddle_le_n3 (n := n) hrpos.le]
    nlinarith only [Real.pi_lt_d4, Real.pi_pos, hg1]
  have hsum : ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 n j r) ≤
      (28000 : ℝ) * dSeq 21 * P0r n r := by
    calc ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 n j r)
        ≤ ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), (21000 : ℝ) * (dSeq 21 * (1 / 4 : ℝ) ^ (j - 21) * P0r n r) := by
          apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
          have h1 : tD1 n j r ≤ dSeq 21 * (1 / 4 : ℝ) ^ (j - 21) * P0r n r :=
            le_trans (tildeD_case1_le (by omega) (by omega) hrpos hr1)
              (mul_le_mul_of_nonneg_right (dSeq_le_quarter_pow hj.1) hP0_nn)
          have h6j : ((6 * j + 1 : ℕ) : ℝ) ≤ 7000 := by exact_mod_cast (by omega : 6 * j + 1 ≤ 7000)
          have hnn : 0 ≤ dSeq 21 * (1 / 4 : ℝ) ^ (j - 21) * P0r n r := by
            have := dSeq_nonneg 21; positivity
          have h3 : ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 n j r) ≤ ((6 * j + 1 : ℕ) : ℝ) * (3 * (dSeq 21 * (1 / 4 : ℝ) ^ (j - 21) * P0r n r)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          nlinarith only [h3, h6j, hnn]
      _ = (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), (1 / 4 : ℝ) ^ (j - 21)) * (21000 * dSeq 21 * P0r n r) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
      _ ≤ (4 / 3 : ℝ) * (21000 * dSeq 21 * P0r n r) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg (by norm_num) (dSeq_nonneg 21)) hP0_nn)
          by_cases hemp : (n - 2) / 6 < 21
          · have hI : Finset.Icc 21 ((n - 2) / 6) = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hI, Finset.sum_empty]; norm_num
          · have hbij : ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), (1 / 4 : ℝ) ^ (j - 21) =
                ∑ i ∈ Finset.range ((n - 2) / 6 - 20), (1 / 4 : ℝ) ^ i := by
              apply Finset.sum_bij (fun j _ => j - 21)
              · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
              · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
              · intro i hi; simp only [Finset.mem_range] at hi
                exact ⟨i + 21, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [hbij]
            have hg := geom_sum_tail_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) ((n - 2) / 6 - 20)
            norm_num at hg; exact hg
      _ = 28000 * dSeq 21 * P0r n r := by ring
  have hd21 : dSeq 21 ≤ 42 / 10 ^ 15 := dSeq_bounds.2.2.2.2.2.2.2
  have hcoef : Real.sqrt (2 * Real.pi * gSaddle n r) * (28000 * dSeq 21) ≤ 14 / 10000 := by
    have h1 := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd21 (by norm_num : (0 : ℝ) ≤ 28000))
      (mul_nonneg (by norm_num) (dSeq_nonneg 21)) (by norm_num)
    have hnum : (692100 : ℝ) * (28000 * (42 / 10 ^ 15)) ≤ 14 / 10000 := by norm_num
    linarith
  calc Real.sqrt (2 * Real.pi * gSaddle n r) *
        (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 n j r))
      ≤ Real.sqrt (2 * Real.pi * gSaddle n r) * (28000 * dSeq 21 * P0r n r) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = (Real.sqrt (2 * Real.pi * gSaddle n r) * (28000 * dSeq 21)) * P0r n r := by ring
    _ ≤ (14 / 10000 : ℝ) * P0r n r := mul_le_mul_of_nonneg_right hcoef hP0_nn

end BorweinH3

theorem OMA.solution : OMA.R_mo_29233_R1_H1_R1_H2_R1.H3 := by
  intro n r hn1 hn2 hr0 hr1
  have hrpos : 0 < r := by linarith
  refine ⟨BorweinH3.case1_D_sum_le hn1 hn2 hr0 hr1,
          BorweinH3.tildeD_case2_sum_le hn1 hrpos hr1,
          BorweinH3.j21_sum_le hn1 hn2 hr0 hr1, ?_⟩
  intro j hle
  dsimp only
  rw [← BorweinH3.dSeq_eq_dW j]
  exact BorweinH3.tildeD_case1_le (by omega) hle hrpos hr1
