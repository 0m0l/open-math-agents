import OMAReductions.R_mo_29233_R1_H1_R1_H2_R1

/-!
Proves `OMA.R_mo_29233_R1_H1_R1_H2_R1.H4`: uniform mid-tail integral bounds (`ε_2`)
for `0 ≤ j ≤ J_0(L)` over `[θ_0, π]` for all `101 ≤ n ≤ 7000` and `r ∈ [95183/100000, 1)`.
Combines the pointwise exponential decay `‖1 + x e^{iu} + x^2 e^{2iu}‖ / (1 + x + x^2) ≤ exp(-(2x/(1+x^2)) sin^2(u/2))`,
a two-zone Abel-summation direct sine bound, a geometric-sum Cauchy-Schwarz bound,
and a proved-sound 36-bin integer kernel certificate over the 6 `L`-bands × 10 `r^n`-intervals.
-/

namespace BorweinH4

open Finset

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

private noncomputable def dW (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 j,
    (((3 * i - 1 : ℕ) : ℝ) * ((3 * i + 1 : ℕ) : ℝ) / (18 * (i : ℝ) * ((2 * i + 1 : ℕ) : ℝ)))

private noncomputable def Gfn (n j : ℕ) (r θ : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
    (‖(1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))

private lemma gSaddle_pos {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr : 0 < r) : 0 < gSaddle n r := by
  unfold gSaddle
  apply Finset.sum_pos
  · intro k hk
    have hk2 : 0 < (k : ℝ) := by simp only [Finset.mem_Icc] at hk; exact_mod_cast (by omega : 0 < k)
    unfold wFn; positivity
  · exact ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩

private lemma Gfn_continuous (n j : ℕ) (r : ℝ) : Continuous (Gfn n j r) := by
  unfold Gfn
  exact continuous_finsetProd _ fun k _ => Continuous.div_const (continuous_norm.comp
    ((continuous_const.add ((continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).pow k)).add
      ((continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).pow (2 * k)))) _

private lemma Gfn_nonneg (n j : ℕ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : 0 ≤ Gfn n j r θ := by
  unfold Gfn; exact Finset.prod_nonneg fun k _ => by positivity

private lemma dW_nonneg (j : ℕ) : 0 ≤ dW j := by
  unfold dW; exact Finset.prod_nonneg fun i _ => by positivity

private lemma LSaddle_le_n {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    LSaddle n r ≤ (n : ℝ) := by
  rw [LSaddle_eq_sum hr1.ne]
  calc ∑ i ∈ Finset.range n, r ^ i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ hr0 hr1.le
    _ = (n : ℝ) := by simp

-- =========================================================================
-- Section 4G.1: Pointwise Exponential Decay of Cyclotomic Factors
-- =========================================================================

private lemma norm_sq_cyclo3 (x u : ℝ) :
    ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 =
    (1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) * Real.sin (u / 2) ^ 2 +
      16 * x ^ 2 * Real.sin (u / 2) ^ 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h2u : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2u]
  have hre : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (((2 * u : ℝ) : ℂ) * Complex.I)).re =
      1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u) := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have him : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (((2 * u : ℝ) : ℂ) * Complex.I)).im =
      x * Real.sin u + x ^ 2 * Real.sin (2 * u) := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_add]
  rw [hre, him]
  have hcos_u : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (u / 2)
    have h2 := Real.sin_sq_add_cos_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h1
    linarith
  have hcos_2u : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := Real.cos_two_mul u
  have hsin_2u : Real.sin (2 * u) = 2 * Real.sin u * Real.cos u := Real.sin_two_mul u
  have hcs : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  rw [hcos_2u, hsin_2u]
  have hpoly : (1 + x * Real.cos u + x ^ 2 * (2 * Real.cos u ^ 2 - 1)) *
        (1 + x * Real.cos u + x ^ 2 * (2 * Real.cos u ^ 2 - 1)) +
      (x * Real.sin u + x ^ 2 * (2 * Real.sin u * Real.cos u)) *
        (x * Real.sin u + x ^ 2 * (2 * Real.sin u * Real.cos u)) =
      (1 + x + x ^ 2) ^ 2 - 2 * x * (1 + 4 * x + x ^ 2) * (1 - Real.cos u) +
        4 * x ^ 2 * (1 - Real.cos u) ^ 2 +
      (x ^ 2 + 4 * x ^ 3 * Real.cos u + 4 * x ^ 4 * Real.cos u ^ 2) * (Real.sin u ^ 2 - (1 - Real.cos u ^ 2)) := by ring
  rw [hpoly, hcs, sub_self, mul_zero, add_zero, hcos_u]
  ring

private lemma two_sub_mul_exp_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 - t) * Real.exp t ≤ 2 + t := by
  have hanti : AntitoneOn (fun y : ℝ => (2 - y) * Real.exp y - (2 + y)) (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (((continuous_const.sub continuous_id).mul Real.continuous_exp).sub
        (continuous_const.add continuous_id)).continuousOn
    · intro y _
      exact ((((hasDerivAt_const y 2).sub (hasDerivAt_id y)).mul (Real.hasDerivAt_exp y)).sub
        ((hasDerivAt_const y 2).add (hasDerivAt_id y))).differentiableAt.differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun z : ℝ => (2 - z) * Real.exp z - (2 + z))
          ((1 - y) * Real.exp y - 1) y := by
        have h1 := (((hasDerivAt_const y 2).sub (hasDerivAt_id y)).mul (Real.hasDerivAt_exp y)).sub
          ((hasDerivAt_const y 2).add (hasDerivAt_id y))
        exact h1.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
      rw [hd.deriv]
      have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      linarith
  have h := hanti ⟨le_refl 0, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [sub_zero, Real.exp_zero, mul_one, add_zero, sub_self] at h
  linarith

private lemma norm_cyclo3_div_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (u : ℝ) :
    ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ / (1 + x + x ^ 2) ≤
    Real.exp (-(2 * x / (1 + x ^ 2)) * Real.sin (u / 2) ^ 2) := by
  have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
  set c : ℝ := 4 * x / (1 + x ^ 2)
  set s0 : ℝ := Real.sin (u / 2) ^ 2
  have hs0_0 : 0 ≤ s0 := sq_nonneg _
  have hs0_1 : s0 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq (u / 2)
    nlinarith [sq_nonneg (Real.cos (u / 2))]
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  set f : ℝ → ℝ := fun s =>
    ((1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) * s + 16 * x ^ 2 * s ^ 2) * Real.exp (c * s)
  have hf_le : f s0 ≤ (1 + x + x ^ 2) ^ 2 := by
    set A : ℝ := 16 * x ^ 2 * c
    set B : ℝ := 32 * x ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) * c
    set C : ℝ := c * (1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2)
    have hA_nn : 0 ≤ A := by positivity
    have hC_np : C ≤ 0 := by
      have h1x2 : 0 < 1 + x ^ 2 := by positivity
      dsimp only [C, c]
      have hid : 4 * x / (1 + x ^ 2) * (1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) =
          -(4 * x ^ 2 * (2 - x + 2 * x ^ 2)) / (1 + x ^ 2) := by
        field_simp [h1x2.ne']; ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x, sq_nonneg (1 - x), sq_nonneg (x * (1 - x))]) h1x2.le
    have hf_deriv : ∀ s : ℝ, HasDerivAt f ((A * s ^ 2 + B * s + C) * Real.exp (c * s)) s := by
      intro s
      have hp : HasDerivAt (fun y => (1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) * y + 16 * x ^ 2 * y ^ 2)
          (0 - 4 * x * (1 + 4 * x + x ^ 2) * 1 + 16 * x ^ 2 * (2 * s ^ 1)) s :=
        (((hasDerivAt_const s _).sub ((hasDerivAt_id s).const_mul _)).add ((hasDerivAt_pow 2 s).const_mul _))
      have he : HasDerivAt (fun y => Real.exp (c * y)) (Real.exp (c * s) * (c * 1)) s :=
        (Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)
      exact (hp.mul he).congr_deriv (by dsimp only [A, B, C]; ring)
    have hf0 : f 0 = (1 + x + x ^ 2) ^ 2 := by dsimp only [f]; simp
    have hf1 : f 1 ≤ (1 + x + x ^ 2) ^ 2 := by
      dsimp only [f]
      have hsub : (1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) * 1 + 16 * x ^ 2 * 1 ^ 2 =
          (1 - x + x ^ 2) ^ 2 := by ring
      rw [hsub, mul_one]
      set t : ℝ := 2 * x / (1 + x ^ 2)
      have ht0 : 0 ≤ t := by dsimp only [t]; positivity
      have ht1 : t ≤ 1 := by
        dsimp only [t]; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - x)]
      have h2t := two_sub_mul_exp_le ht0 ht1
      have h1x2 : 0 < 1 + x ^ 2 := by positivity
      have heq1 : (1 - x + x ^ 2) * Real.exp t = ((1 + x ^ 2) / 2) * ((2 - t) * Real.exp t) := by
        dsimp only [t]; field_simp [h1x2.ne']; ring
      have heq2 : 1 + x + x ^ 2 = ((1 + x ^ 2) / 2) * (2 + t) := by
        dsimp only [t]; field_simp [h1x2.ne']; ring
      have hle1 : (1 - x + x ^ 2) * Real.exp t ≤ 1 + x + x ^ 2 := by
        rw [heq1, heq2]; exact mul_le_mul_of_nonneg_left h2t (by positivity)
      have hnn1 : 0 ≤ (1 - x + x ^ 2) * Real.exp t := by
        have : 0 ≤ 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
        positivity
      have hsq := pow_le_pow_left₀ hnn1 hle1 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq
      have hc2t : (2 : ℕ) * t = c := by dsimp only [t, c]; push_cast; ring
      rwa [hc2t] at hsq
    by_cases hA0 : A = 0
    · have hx0' : x = 0 := by
        dsimp only [A, c] at hA0
        have h1x2 : 1 + x ^ 2 ≠ 0 := by positivity
        have h4 : 64 * x ^ 3 = 0 := by
          have : 16 * x ^ 2 * (4 * x / (1 + x ^ 2)) = 64 * x ^ 3 / (1 + x ^ 2) := by ring
          rw [this, div_eq_zero_iff] at hA0
          exact hA0.resolve_right h1x2
        exact eq_zero_of_pow_eq_zero (by linarith : x ^ 3 = 0)
      subst hx0'; dsimp only [f, c]; simp
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hdisc_nn : 0 ≤ B ^ 2 - 4 * A * C := by nlinarith [sq_nonneg B]
      set r1 : ℝ := (-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)
      set r2 : ℝ := (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)
      have hQ_fac : ∀ s : ℝ, A * s ^ 2 + B * s + C = A * (s - r1) * (s - r2) := by
        have hquad : ∀ (a b c s : ℝ), a ≠ 0 → 0 ≤ b ^ 2 - 4 * a * c →
            a * s ^ 2 + b * s + c =
              a * (s - (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) *
                  (s - (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by
          intro a b c s ha hd
          have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hd
          have h1 : a * (s - (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) *
              (s - (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) =
              a * s ^ 2 + b * s + (b ^ 2 - Real.sqrt (b ^ 2 - 4 * a * c) ^ 2) / (4 * a) := by
            field_simp [ha]; try ring
          rw [h1, hsq, show b ^ 2 - (b ^ 2 - 4 * a * c) = (4 * a) * c by ring,
            mul_div_cancel_left₀ c (mul_ne_zero (by norm_num) ha)]
        intro s
        exact hquad A B C s hA_pos.ne' hdisc_nn
      have hr1_np : r1 ≤ 0 := by
        dsimp only [r1]
        rw [div_nonpos_iff]; right
        refine ⟨?_, by positivity⟩
        have hsq : B ^ 2 ≤ (Real.sqrt (B ^ 2 - 4 * A * C)) ^ 2 := by rw [Real.sq_sqrt hdisc_nn]; nlinarith
        have hle : |B| ≤ Real.sqrt (B ^ 2 - 4 * A * C) := by
          nlinarith [hsq, sq_abs B, Real.sqrt_nonneg (B ^ 2 - 4 * A * C), abs_nonneg B]
        linarith [neg_abs_le B, le_abs_self B]
      have hr2_nn : 0 ≤ r2 := by
        dsimp only [r2]
        apply div_nonneg _ (by positivity)
        have hsq : B ^ 2 ≤ (Real.sqrt (B ^ 2 - 4 * A * C)) ^ 2 := by rw [Real.sq_sqrt hdisc_nn]; nlinarith
        have hle : |B| ≤ Real.sqrt (B ^ 2 - 4 * A * C) := by
          nlinarith [sq_abs B, Real.sqrt_nonneg (B ^ 2 - 4 * A * C), abs_nonneg B]
        linarith [neg_abs_le B, le_abs_self B]
      set s_star : ℝ := min 1 r2
      have hss0 : 0 ≤ s_star := le_min (by norm_num) hr2_nn
      have hss1 : s_star ≤ 1 := min_le_left _ _
      by_cases hle_ss : s0 ≤ s_star
      · have hanti : AntitoneOn f (Set.Icc 0 s_star) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s_star)
          · intro y _; exact (hf_deriv y).continuousAt.continuousWithinAt
          · intro y _; exact (hf_deriv y).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [(hf_deriv y).deriv, hQ_fac y]
            have hy0 := (interior_subset hy).1
            have hy1 := le_trans (interior_subset hy).2 (min_le_right 1 r2)
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA_pos.le (by linarith)) (by linarith))
              (Real.exp_pos _).le
        have h := hanti ⟨le_refl 0, hss0⟩ ⟨hs0_0, hle_ss⟩ hs0_0
        linarith [hf0]
      · have hmono : MonotoneOn f (Set.Icc s_star 1) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc s_star 1)
          · intro y _; exact (hf_deriv y).continuousAt.continuousWithinAt
          · intro y _; exact (hf_deriv y).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [(hf_deriv y).deriv, hQ_fac y]
            have hlt1 : r2 < 1 := by
              by_contra hc; push Not at hc
              have : s_star = 1 := min_eq_left hc
              linarith
            have hss_eq : s_star = r2 := min_eq_right hlt1.le
            have hy_ge : r2 ≤ y := by linarith [(interior_subset hy).1]
            exact mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le (by linarith)) (by linarith)) (Real.exp_pos _).le
        have h := hmono ⟨le_of_not_ge hle_ss, hs0_1⟩ ⟨hss1, le_refl 1⟩ hs0_1
        linarith [hf1]
  have hsq_le : (‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ / (1 + x + x ^ 2)) ^ 2 ≤
      (Real.exp (-(2 * x / (1 + x ^ 2)) * s0)) ^ 2 := by
    rw [div_pow, norm_sq_cyclo3 x u, ← Real.exp_nat_mul]
    have hexp_eq : (2 : ℕ) * (-(2 * x / (1 + x ^ 2)) * s0) = -(c * s0) := by dsimp only [c]; push_cast; ring
    rw [hexp_eq, Real.exp_neg, div_le_iff₀ (pow_pos hD_pos 2)]
    conv_rhs => rw [mul_comm, ← div_eq_mul_inv]
    rw [le_div_iff₀ (Real.exp_pos _)]
    simpa only [f, s0, ← pow_mul] using hf_le
  have hL_nn : 0 ≤ ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ / (1 + x + x ^ 2) := by positivity
  nlinarith only [hsq_le, hL_nn, (Real.exp_pos (-(2 * x / (1 + x ^ 2)) * s0)).le]

private lemma Gfn_le_exp {n j : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    Gfn n j r θ ≤ Real.exp (-∑ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
      (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2) := by
  unfold Gfn
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro k _
  have h1 := norm_cyclo3_div_le_exp (pow_nonneg hr0 k) (pow_le_one₀ hr0 hr1) ((k : ℝ) * θ)
  have hq : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k =
      ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hq2 : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k) =
      ((r ^ k : ℝ) : ℂ) ^ 2 * Complex.exp (2 * (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, Complex.ofReal_pow, ← pow_mul, show k * 2 = 2 * k by ring, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hr2k : (r ^ k) ^ 2 = r ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [hq, hq2, ← hr2k]
  simpa [neg_mul] using h1

-- =========================================================================
-- Section 4G.2: Two-Zone Sine Bound, Abel Summation, and Geometric-Sum CS Bound
-- =========================================================================

private lemma sin_sq_half_ge_min {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 44 / 10) :
    min ((3 / 16 : ℝ) * u ^ 2) (3 / 5 : ℝ) ≤ Real.sin (u / 2) ^ 2 := by
  have hsin_895 : (775 / 1000 : ℝ) ≤ Real.sin (179 / 200 : ℝ) := by
    have h := sin_ge_sub_cube_div_six (by norm_num : (0 : ℝ) ≤ 179 / 200)
    linarith [show (775 / 1000 : ℝ) ≤ 179 / 200 - (179 / 200) ^ 3 / 6 by norm_num]
  by_cases h1 : u ≤ 179 / 100
  · refine le_trans (min_le_left _ _) ?_
    have hs := sin_ge_sub_cube_div_six (by linarith : 0 ≤ u / 2)
    have hfac : (4332 / 10000 : ℝ) * u ≤ Real.sin (u / 2) := by
      have hu2 : (u / 2) ^ 2 ≤ (179 / 200 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hmul := mul_le_mul_of_nonneg_left hu2 (by linarith : 0 ≤ u / 2)
      have hnum : (4332 / 10000 : ℝ) * u ≤ u / 2 - (u / 2) * (179 / 200 : ℝ) ^ 2 / 6 := by nlinarith
      nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) hfac 2
    nlinarith [sq_nonneg u]
  · refine le_trans (min_le_right _ _) ?_
    have hmono : MonotoneOn Real.sin (Set.Icc 0 (Real.pi / 2)) :=
      Real.strictMonoOn_sin.monotoneOn.mono (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos]))
    by_cases h2 : u ≤ Real.pi
    · have hs := hmono ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨by linarith, by linarith⟩ (by linarith : (179 / 200 : ℝ) ≤ u / 2)
      have hle : (775 / 1000 : ℝ) ≤ Real.sin (u / 2) := le_trans hsin_895 hs
      have hsq := pow_le_pow_left₀ (by norm_num) hle 2
      linarith
    · have hsym : Real.sin (u / 2) = Real.sin (Real.pi - u / 2) := (Real.sin_pi_sub (u / 2)).symm
      rw [hsym]
      have hge : (179 / 200 : ℝ) ≤ Real.pi - u / 2 := by linarith [Real.pi_gt_d4]
      have hle_pi : Real.pi - u / 2 ≤ Real.pi / 2 := by linarith
      have hs := hmono ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨by linarith, hle_pi⟩ hge
      have hle : (775 / 1000 : ℝ) ≤ Real.sin (Real.pi - u / 2) := le_trans hsin_895 hs
      have hsq := pow_le_pow_left₀ (by norm_num) hle 2
      linarith

private lemma sum_range_sq_exact (N : ℕ) :
    6 * ∑ m ∈ Finset.range (N + 1), (m : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_sq_Icc_ge {a N : ℕ} {x : ℝ} (_hx : 0 ≤ x) (hN : x - 1 ≤ (N : ℝ)) (ha : a ≤ N + 1) :
    x ^ 3 / 3 - x ^ 2 / 2 - (a : ℝ) ^ 3 / 3 ≤ ∑ m ∈ Finset.Icc a N, (m : ℝ) ^ 2 := by
  have hsp : Finset.range (N + 1) = Finset.range a ∪ Finset.Icc a N := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdj : Disjoint (Finset.range a) (Finset.Icc a N) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have hdiff : ∑ m ∈ Finset.Icc a N, (m : ℝ) ^ 2 =
      (∑ m ∈ Finset.range (N + 1), (m : ℝ) ^ 2) - ∑ m ∈ Finset.range a, (m : ℝ) ^ 2 := by
    rw [hsp, Finset.sum_union hdj, add_sub_cancel_left]
  have htop : x ^ 3 / 3 - x ^ 2 / 2 ≤ ∑ m ∈ Finset.range (N + 1), (m : ℝ) ^ 2 := by
    have h6 := sum_range_sq_exact N
    by_cases hx1 : 1 ≤ x
    · have hN1 : (x - 1) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hN 3
      have hN2 : (x - 1) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hN 2
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith only [h6, hN1, hN2, hN0]
    · have hnn : 0 ≤ ∑ m ∈ Finset.range (N + 1), (m : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [sq_nonneg x]
  have hbot : ∑ m ∈ Finset.range a, (m : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 / 3 := by
    cases a with
    | zero => simp
    | succ a' =>
      have h6 := sum_range_sq_exact a'
      have ha0 : (0 : ℝ) ≤ (a' : ℝ) := Nat.cast_nonneg a'
      push_cast; nlinarith only [h6, ha0, sq_nonneg (a' : ℝ)]
  linarith

private noncomputable def abelSum (a : ℕ) (f : ℕ → ℝ) : List (ℕ × ℝ) → ℝ
  | [] => 0
  | [(m, w)] => w * ∑ k ∈ Finset.Icc a m, f k
  | (m1, w1) :: (m2, w2) :: rest =>
      (w1 - w2) * (∑ k ∈ Finset.Icc a m1, f k) + abelSum a f ((m2, w2) :: rest)

private noncomputable def stepFn : List (ℕ × ℝ) → ℕ → ℝ
  | [], _ => 0
  | [(m, w)], k => if k ≤ m then w else 0
  | (m1, w1) :: (m2, w2) :: rest, k =>
      (if k ≤ m1 then w1 - w2 else 0) + stepFn ((m2, w2) :: rest) k

private lemma abelSum_eq_sum_stepFn (a M : ℕ) (f : ℕ → ℝ) :
    ∀ pts : List (ℕ × ℝ), (∀ p ∈ pts, p.1 ≤ M) →
      abelSum a f pts = ∑ k ∈ Finset.Icc a M, stepFn pts k * f k := by
  intro pts
  induction pts with
  | nil => intro _; simp [abelSum, stepFn]
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro hM
      have hp : p.1 ≤ M := hM p (by simp)
      simp only [abelSum, stepFn, Finset.mul_sum]
      have hrew : ∑ k ∈ Finset.Icc a M, (if k ≤ p.1 then p.2 else 0) * f k =
          ∑ k ∈ Finset.Icc a M, if k ≤ p.1 then p.2 * f k else 0 :=
        Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hrew, ← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    | cons p2 rest2 =>
      intro hM
      have hp1 : p.1 ≤ M := hM p (by simp)
      have hih := ih (fun q hq => hM q (List.mem_cons_of_mem p hq))
      simp only [abelSum, stepFn]
      rw [hih]
      have h1 : (p.2 - p2.2) * ∑ k ∈ Finset.Icc a p.1, f k =
          ∑ k ∈ Finset.Icc a M, (if k ≤ p.1 then p.2 - p2.2 else 0) * f k := by
        rw [Finset.mul_sum]
        have hrew : ∑ k ∈ Finset.Icc a M, (if k ≤ p.1 then p.2 - p2.2 else 0) * f k =
            ∑ k ∈ Finset.Icc a M, if k ≤ p.1 then (p.2 - p2.2) * f k else 0 :=
          Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [hrew, ← Finset.sum_filter]
        congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring

private lemma stepFn_le {a M : ℕ} {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∀ pts : List (ℕ × ℝ),
      (∀ p ∈ pts, ∀ k ∈ Finset.Icc a p.1, p.2 ≤ g k) →
      pts.IsChain (fun p q => p.1 ≤ q.1) →
      (∀ k ∈ Finset.Icc a M, stepFn pts k ≤ g k) ∧
      (∀ p rest, pts = p :: rest → ∀ k ≤ p.1, stepFn pts k = p.2) := by
  intro pts
  induction pts with
  | nil =>
    intro _ _
    exact ⟨fun k _ => by simp [stepFn, hg k], fun _ _ h => by cases h⟩
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro hbound _
      refine ⟨fun k hk => ?_, fun p' r' heq k hk => ?_⟩
      · simp only [stepFn]
        split_ifs with hkm
        · exact hbound p (by simp) k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm⟩)
        · exact hg k
      · cases heq; simp [stepFn, hk]
    | cons p2 rest2 =>
      intro hbound hch
      have hle12 : p.1 ≤ p2.1 := (List.isChain_cons_cons.mp hch).1
      have hch' : (p2 :: rest2).IsChain (fun x y => x.1 ≤ y.1) := (List.isChain_cons_cons.mp hch).2
      have hih := ih (fun q hq => hbound q (List.mem_cons_of_mem p hq)) hch'
      have hhead : ∀ k ≤ p.1, stepFn (p :: p2 :: rest2) k = p.2 := by
        intro k hk
        simp only [stepFn, if_pos hk]
        rw [hih.2 p2 rest2 rfl k (le_trans hk hle12)]
        ring
      refine ⟨fun k hk => ?_, fun p' r' heq k hk => by cases heq; exact hhead k hk⟩
      by_cases hkm : k ≤ p.1
      · rw [hhead k hkm]
        exact hbound p (by simp) k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm⟩)
      · simp only [stepFn, if_neg hkm, zero_add]
        exact hih.1 k hk

private lemma abelSum_le {a M : ℕ} {g f : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (hf : ∀ k, 0 ≤ f k)
    (pts : List (ℕ × ℝ))
    (hM : ∀ p ∈ pts, p.1 ≤ M)
    (hbound : ∀ p ∈ pts, ∀ k ∈ Finset.Icc a p.1, p.2 ≤ g k)
    (hch : pts.IsChain (fun p q => p.1 ≤ q.1)) :
    abelSum a f pts ≤ ∑ k ∈ Finset.Icc a M, g k * f k := by
  rw [abelSum_eq_sum_stepFn a M f pts hM]
  exact Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_right ((stepFn_le hg pts hbound hch).1 k hk) (hf k)

private lemma sum_r_pow_sin_sq_ge {a b : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    (r ^ a / (1 + r ^ (2 * a))) *
      ((1 - r ^ (b + 1 - a)) / (1 - r) -
        (1 + r ^ (b + 1 - a)) / ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) ≤
    ∑ k ∈ Finset.Icc a b, (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
  set q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hq_norm : ‖q‖ = r := by
    dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1mq_ne : (1 : ℂ) - q ≠ 0 := by
    intro h0; have : ‖q‖ = 1 := by rw [← (sub_eq_zero.mp h0), norm_one]
    linarith
  have h1mq_pos : 0 < ‖(1 : ℂ) - q‖ := norm_pos_iff.mpr h1mq_ne
  by_cases hab : b < a
  · have hemp : Finset.Icc a b = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have h0 : b + 1 - a = 0 := by omega
    rw [hemp, Finset.sum_empty, h0, pow_zero, sub_self, zero_div, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [div_pos (by norm_num : (0 : ℝ) < 1 + 1) h1mq_pos])
  · set m : ℕ := b + 1 - a
    have hpull : (1 / (1 + r ^ (2 * a))) * ∑ k ∈ Finset.Icc a b, r ^ k * (1 - Real.cos ((k : ℝ) * θ)) ≤
        ∑ k ∈ Finset.Icc a b, (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro k hk; simp only [Finset.mem_Icc] at hk
      have h2sin : 2 * Real.sin ((k : ℝ) * θ / 2) ^ 2 = 1 - Real.cos ((k : ℝ) * θ) := by
        have h1 := Real.cos_two_mul ((k : ℝ) * θ / 2)
        have h2 := Real.sin_sq_add_cos_sq ((k : ℝ) * θ / 2)
        rw [show 2 * ((k : ℝ) * θ / 2) = (k : ℝ) * θ by ring] at h1
        linarith
      have hden : 1 + r ^ (2 * k) ≤ 1 + r ^ (2 * a) := by
        linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 2 * a ≤ 2 * k)]
      have hinv : 1 / (1 + r ^ (2 * a)) ≤ 1 / (1 + r ^ (2 * k)) :=
        one_div_le_one_div_of_le (by positivity) hden
      have hnn : 0 ≤ r ^ k * (1 - Real.cos ((k : ℝ) * θ)) :=
        mul_nonneg (pow_nonneg hr0.le k) (by linarith [Real.cos_le_one ((k : ℝ) * θ)])
      have heq : (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2 =
          (1 / (1 + r ^ (2 * k))) * (r ^ k * (1 - Real.cos ((k : ℝ) * θ))) := by
        rw [← h2sin]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hinv hnn
    have hbij : ∑ k ∈ Finset.Icc a b, r ^ k * (1 - Real.cos ((k : ℝ) * θ)) =
        (∑ i ∈ Finset.range m, r ^ (a + i)) - (∑ i ∈ Finset.range m, r ^ (a + i) * Real.cos (((a + i : ℕ) : ℝ) * θ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_bij (fun k _ => k - a)
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
      · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨a + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        rw [show a + (k - a) = k by omega]; ring
    have hgeom_r : ∑ i ∈ Finset.range m, r ^ (a + i) = r ^ a * ((1 - r ^ m) / (1 - r)) := by
      have h1 : ∑ i ∈ Finset.range m, r ^ (a + i) = r ^ a * ∑ i ∈ Finset.range m, r ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => pow_add r a i
      rw [h1, geom_sum_eq hr1.ne]
      congr 1; have : r - 1 ≠ 0 := by linarith
      have : 1 - r ≠ 0 := by linarith
      field_simp; ring
    have hgeom_c : ∑ i ∈ Finset.range m, r ^ (a + i) * Real.cos (((a + i : ℕ) : ℝ) * θ) =
        r ^ a * (Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * ((1 - q ^ m) / (1 - q))).re := by
      have hre_term : ∀ i : ℕ, r ^ (a + i) * Real.cos (((a + i : ℕ) : ℝ) * θ) =
          (((r ^ a : ℝ) : ℂ) * Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * q ^ i).re := by
        intro i
        have hqi : q ^ i = ((r ^ i : ℝ) : ℂ) * Complex.exp (((i : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
          dsimp only [q]; rw [mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; ring
        rw [hqi]
        have hmul : ((r ^ a : ℝ) : ℂ) * Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
            (((r ^ i : ℝ) : ℂ) * Complex.exp (((i : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) =
            ((r ^ (a + i) : ℝ) : ℂ) * Complex.exp (((((a + i : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          rw [pow_add, Complex.ofReal_mul]
          calc ((r ^ a : ℝ) : ℂ) * Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                (((r ^ i : ℝ) : ℂ) * Complex.exp (((i : ℕ) : ℂ) * (θ : ℂ) * Complex.I))
              = ((r ^ a : ℝ) : ℂ) * ((r ^ i : ℝ) : ℂ) *
                (Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                  Complex.exp (((i : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) := by ring
            _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
        rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
        ring
      simp_rw [hre_term]
      rw [← Complex.re_sum, ← Finset.mul_sum]
      have hq_ne1 : q ≠ 1 := fun h => h1mq_ne (by rw [h, sub_self])
      rw [geom_sum_eq hq_ne1]
      have hdiv_eq : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
        have h1 : q - 1 = -(1 - q) := by ring
        have h2 : q ^ m - 1 = -(1 - q ^ m) := by ring
        rw [h1, h2, neg_div_neg_eq]
      rw [hdiv_eq, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre_ub : (Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * ((1 - q ^ m) / (1 - q))).re ≤
        (1 + r ^ m) / ‖(1 : ℂ) - q‖ := by
      calc _ ≤ ‖Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * ((1 - q ^ m) / (1 - q))‖ :=
            Complex.re_le_norm _
        _ = ‖Complex.exp ((((a : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ * (‖(1 : ℂ) - q ^ m‖ / ‖(1 : ℂ) - q‖) := by
            rw [norm_mul, norm_div]; congr 3; push_cast; ring
        _ = ‖(1 : ℂ) - q ^ m‖ / ‖(1 : ℂ) - q‖ := by rw [Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ (1 + r ^ m) / ‖(1 : ℂ) - q‖ := by
            apply div_le_div_of_nonneg_right _ h1mq_pos.le
            calc ‖(1 : ℂ) - q ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ m‖ := norm_sub_le _ _
              _ = 1 + r ^ m := by rw [norm_one, norm_pow, hq_norm]
    have hsum_ge : r ^ a * ((1 - r ^ m) / (1 - r) - (1 + r ^ m) / ‖(1 : ℂ) - q‖) ≤
        ∑ k ∈ Finset.Icc a b, r ^ k * (1 - Real.cos ((k : ℝ) * θ)) := by
      rw [hbij, hgeom_r, hgeom_c, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0.le a)
    have hfin := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (1 + r ^ (2 * a)))
    calc (r ^ a / (1 + r ^ (2 * a))) * ((1 - r ^ m) / (1 - r) - (1 + r ^ m) / ‖(1 : ℂ) - q‖)
        = (1 / (1 + r ^ (2 * a))) * (r ^ a * ((1 - r ^ m) / (1 - r) - (1 + r ^ m) / ‖(1 : ℂ) - q‖)) := by ring
      _ ≤ (1 / (1 + r ^ (2 * a))) * ∑ k ∈ Finset.Icc a b, r ^ k * (1 - Real.cos ((k : ℝ) * θ)) := hfin
      _ ≤ _ := hpull

private lemma norm_one_sub_q_sq (r θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - r * Real.cos θ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = -(r * Real.sin θ) := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hcs := Real.sin_sq_add_cos_sq θ
  have hid : (1 - r * Real.cos θ) * (1 - r * Real.cos θ) + -(r * Real.sin θ) * -(r * Real.sin θ) =
      (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) + r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) := by ring
  rw [hid, hcs, sub_self, mul_zero, add_zero, hcos]; ring

private lemma sin_half_ge_of_ge {L ρ θ : ℝ} (hL : 206 / 10 ≤ L) (hρ0 : 0 ≤ ρ) (hρ12 : ρ ≤ 12)
    (hθ_lo : ρ / L ≤ θ) (hθ_hi : θ ≤ Real.pi) :
    (11 / 24 : ℝ) * (ρ / L) ≤ Real.sin (θ / 2) := by
  have hL_pos : 0 < L := by linarith
  set x0 : ℝ := ρ / (2 * L)
  have hx0_nn : 0 ≤ x0 := by positivity
  have hx0_ub : x0 ≤ 12 / (412 / 10) := by
    dsimp only [x0]
    exact div_le_div₀ (by norm_num) hρ12 (by norm_num) (by linarith)
  have hx0_pi : x0 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hmono : MonotoneOn Real.sin (Set.Icc 0 (Real.pi / 2)) :=
    Real.strictMonoOn_sin.monotoneOn.mono (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos]))
  have h1 : Real.sin x0 ≤ Real.sin (θ / 2) :=
    hmono ⟨hx0_nn, hx0_pi⟩ ⟨by linarith [div_nonneg hρ0 hL_pos.le], by linarith⟩ (by
      dsimp only [x0]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h := (div_le_iff₀ hL_pos).mp hθ_lo
      linarith [show θ * (2 * L) = 2 * (θ * L) by ring])
  have h2 := sin_ge_sub_cube_div_six hx0_nn
  have h3 : x0 ^ 2 / 6 ≤ 1 / 12 := by nlinarith [sq_nonneg x0]
  have h4 : (11 / 12 : ℝ) * x0 ≤ x0 - x0 ^ 3 / 6 := by nlinarith [hx0_nn, h3]
  have h5 : (11 / 24 : ℝ) * (ρ / L) = (11 / 12 : ℝ) * x0 := by dsimp only [x0]; ring
  linarith

-- =========================================================================
-- Section 4G.3: Exponential, Logarithm, and Peak Monotonicity Helpers
-- =========================================================================

private lemma exp_ge_quad {t : ℝ} (ht : 0 ≤ t) : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
  have hmono : MonotoneOn (fun y : ℝ => Real.exp y - (1 + y + y ^ 2 / 2)) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (Real.continuous_exp.sub ((continuous_const.add continuous_id).add ((continuous_pow 2).div_const 2))).continuousOn
    · intro y _
      exact ((Real.hasDerivAt_exp y).sub (((hasDerivAt_const y 1).add (hasDerivAt_id y)).add
        ((hasDerivAt_pow 2 y).div_const 2))).differentiableAt.differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun z : ℝ => Real.exp z - (1 + z + z ^ 2 / 2)) (Real.exp y - (1 + y)) y :=
        ((Real.hasDerivAt_exp y).sub (((hasDerivAt_const y 1).add (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [Real.add_one_le_exp y]
  have h := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  simp only [Real.exp_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h
  linarith

private lemma exp_ge_cubic {t : ℝ} (ht : 0 ≤ t) : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
  have hmono : MonotoneOn (fun y : ℝ => Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (Real.continuous_exp.sub (((continuous_const.add continuous_id).add ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 3).div_const 6))).continuousOn
    · intro y _
      exact ((Real.hasDerivAt_exp y).sub ((((hasDerivAt_const y 1).add (hasDerivAt_id y)).add
        ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 3 y).div_const 6))).differentiableAt.differentiableWithinAt
    · intro y hy
      have hd : HasDerivAt (fun z : ℝ => Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6))
          (Real.exp y - (1 + y + y ^ 2 / 2)) y :=
        ((Real.hasDerivAt_exp y).sub ((((hasDerivAt_const y 1).add (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [exp_ge_quad (interior_subset hy).1]
  have h := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  simp only [Real.exp_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h
  linarith

private lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hmono : MonotoneOn (fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y)) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn
    · intro y _
      exact ((((hasDerivAt_const y 1).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)).sub
        ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).differentiableAt.differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - Real.exp (-z)) (Real.exp (-y) - (1 - y)) y :=
        ((((hasDerivAt_const y 1).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)).sub
          ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [Real.add_one_le_exp (-y)]
  have h := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    neg_zero, Real.exp_zero, sub_self] at h
  linarith

private lemma exp_neg_ge_cubic {t : ℝ} (ht : 0 ≤ t) : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  have hmono : MonotoneOn (fun y : ℝ => Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6)) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact ((Real.continuous_exp.comp continuous_neg).sub (((continuous_const.sub continuous_id).add
        ((continuous_pow 2).div_const 2)).sub ((continuous_pow 3).div_const 6))).continuousOn
    · intro y _
      exact (((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).sub ((((hasDerivAt_const y 1).sub
        (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)).sub
        ((hasDerivAt_pow 3 y).div_const 6))).differentiableAt.differentiableWithinAt
    · intro y hy
      have hd : HasDerivAt (fun z : ℝ => Real.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6))
          ((1 - y + y ^ 2 / 2) - Real.exp (-y)) y :=
        (((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).sub ((((hasDerivAt_const y 1).sub
          (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)).sub
          ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [exp_neg_le_quad (interior_subset hy).1]
  have h := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h
  linarith

private lemma one_sub_exp_div_anti {z1 z2 : ℝ} (hz1 : 0 < z1) (h12 : z1 ≤ z2) :
    (1 - Real.exp (-z2)) / z2 ≤ (1 - Real.exp (-z1)) / z1 := by
  have hanti : AntitoneOn (fun z : ℝ => (1 - Real.exp (-z)) / z) (Set.Icc z1 z2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc z1 z2)
    · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn).div
        continuousOn_id (fun y hy => (lt_of_lt_of_le hz1 hy.1).ne')
    · intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hz1 (interior_subset hy).1
      exact (((hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).div
        (hasDerivAt_id y) hy_pos.ne').differentiableAt.differentiableWithinAt
    · intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hz1 (interior_subset hy).1
      have hd : HasDerivAt (fun z : ℝ => (1 - Real.exp (-z)) / z)
          (((1 + y) * Real.exp (-y) - 1) / y ^ 2) y :=
        (((hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).div
          (hasDerivAt_id y) hy_pos.ne').congr_deriv (by simp only [Pi.sub_apply, Function.comp_apply, id_eq]; ring)
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg y)
      have h1 := Real.add_one_le_exp y
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-y)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
      linarith
  exact hanti ⟨le_refl z1, h12⟩ ⟨h12, le_refl z2⟩ h12

private lemma one_sub_exp_beta_div_mono {β z1 z2 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hz1 : 0 < z1) (h12 : z1 ≤ z2) :
    (1 - Real.exp (-(β * z1))) / (1 - Real.exp (-z1)) ≤
    (1 - Real.exp (-(β * z2))) / (1 - Real.exp (-z2)) := by
  have hmono : MonotoneOn (fun z : ℝ => (1 - Real.exp (-(β * z))) / (1 - Real.exp (-z))) (Set.Icc z1 z2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc z1 z2)
    · apply ContinuousOn.div
      · exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
      · exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
      · intro y hy
        have : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith [lt_of_lt_of_le hz1 hy.1])
        linarith
    · intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hz1 (interior_subset hy).1
      have hden : 1 - Real.exp (-y) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -y < 0)]
      have dn := (hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-(β * y))).comp y (((hasDerivAt_id y).const_mul β).neg))
      have dd := (hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))
      exact (dn.div dd hden).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hz1 (interior_subset hy).1
      have hden : 1 - Real.exp (-y) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -y < 0)]
      have dn := (hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-(β * y))).comp y (((hasDerivAt_id y).const_mul β).neg))
      have dd := (hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))
      have hd : HasDerivAt (fun z : ℝ => (1 - Real.exp (-(β * z))) / (1 - Real.exp (-z)))
          ((Real.exp (-(β * y)) * Real.exp (-y) * (β * (Real.exp y - 1) - (Real.exp (β * y) - 1))) /
            (1 - Real.exp (-y)) ^ 2) y := by
        refine (dn.div dd hden).congr_deriv ?_
        congr 1
        have h1 : Real.exp (-(β * y)) * Real.exp (-y) * (β * (Real.exp y - 1)) =
            β * Real.exp (-(β * y)) * (1 - Real.exp (-y)) := by
          have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc Real.exp (-(β * y)) * Real.exp (-y) * (β * (Real.exp y - 1))
              = β * Real.exp (-(β * y)) * (Real.exp (-y) * Real.exp y - Real.exp (-y)) := by ring
            _ = _ := by rw [this]
        have h2 : Real.exp (-(β * y)) * Real.exp (-y) * (Real.exp (β * y) - 1) =
            (1 - Real.exp (-(β * y))) * Real.exp (-y) := by
          have : Real.exp (-(β * y)) * Real.exp (β * y) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc Real.exp (-(β * y)) * Real.exp (-y) * (Real.exp (β * y) - 1)
              = (Real.exp (-(β * y)) * Real.exp (β * y) - Real.exp (-(β * y))) * Real.exp (-y) := by ring
            _ = _ := by rw [this]
        conv_rhs => rw [mul_sub, h1, h2]
        simp only [Pi.sub_apply, Function.comp_apply, Pi.neg_apply, id_eq]
        ring
      rw [hd.deriv]
      apply div_nonneg _ (sq_nonneg _)
      apply mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ y)
        (by linarith : 0 ≤ 1 - β) hβ0 (by ring : (1 - β) + β = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      linarith
  exact hmono ⟨le_refl z1, h12⟩ ⟨h12, le_refl z2⟩ h12

private lemma one_sub_exp_beta_ge {β z : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    β * (1 - Real.exp (-z)) ≤ 1 - Real.exp (-(β * z)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-z))
    (by linarith : 0 ≤ 1 - β) hβ0 (by ring : (1 - β) + β = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at hconv
  linarith

-- =========================================================================
-- Section 4G.4: Integer Arithmetic Soundness & Exact `nlog` / Peak Bounds
-- =========================================================================

private lemma nat_div_le_real (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  Nat.cast_div_le

private lemma real_le_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at h1; omega
  have hr : (a : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (b : ℝ))).mpr hr

private def isqrtFloorGo (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
      if hi ≤ lo + 1 then lo
      else
        let mid := (lo + hi) / 2
        if mid * mid ≤ n then isqrtFloorGo n mid hi fuel
        else isqrtFloorGo n lo mid fuel

private def isqrtFloor (n : ℕ) : ℕ :=
  let hi := if n < 1048576 then 1024 else if n < 16777216 then 4096
            else if n < 268435456 then 16384 else if n < 17179869184 then 131072
            else if n < 17592186044416 then 4194304 else 1099511627776
  isqrtFloorGo n 0 hi 42

private lemma isqrtFloorGo_sq_le (n : ℕ) :
    ∀ (fuel lo hi : ℕ), lo * lo ≤ n → isqrtFloorGo n lo hi fuel * isqrtFloorGo n lo hi fuel ≤ n
  | 0, _, _, hlo => hlo
  | fuel + 1, lo, hi, hlo => by
      unfold isqrtFloorGo; dsimp only
      split_ifs with hstop hmid
      · exact hlo
      · exact isqrtFloorGo_sq_le n fuel ((lo + hi) / 2) hi hmid
      · exact isqrtFloorGo_sq_le n fuel lo ((lo + hi) / 2) hlo

private lemma isqrtFloor_sq_le (n : ℕ) : isqrtFloor n * isqrtFloor n ≤ n :=
  isqrtFloorGo_sq_le n 42 0 _ (by omega)

private def isqrtCeilGo (n lo hi : ℕ) : ℕ → ℕ
  | 0 => hi
  | fuel + 1 =>
      if hi ≤ lo + 1 then hi
      else
        let mid := (lo + hi) / 2
        if n ≤ mid * mid then isqrtCeilGo n lo mid fuel
        else isqrtCeilGo n mid hi fuel

private def isqrtCeil (n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    let hi := if n ≤ 268435456 then 16384 else if n ≤ 17592186044416 then 4194304
              else if n ≤ 1208925819614629174706176 then 1099511627776 else n
    isqrtCeilGo n 0 hi 42

private lemma le_isqrtCeilGo_sq (n : ℕ) :
    ∀ (fuel lo hi : ℕ), n ≤ hi * hi → n ≤ isqrtCeilGo n lo hi fuel * isqrtCeilGo n lo hi fuel
  | 0, _, _, hhi => hhi
  | fuel + 1, lo, hi, hhi => by
      unfold isqrtCeilGo; dsimp only
      split_ifs with hstop hmid
      · exact hhi
      · exact le_isqrtCeilGo_sq n fuel lo ((lo + hi) / 2) hmid
      · exact le_isqrtCeilGo_sq n fuel ((lo + hi) / 2) hi hhi

private lemma le_isqrtCeil_sq (n : ℕ) : n ≤ isqrtCeil n * isqrtCeil n := by
  unfold isqrtCeil; dsimp only
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [if_neg (by simp [h0])]
    apply le_isqrtCeilGo_sq
    split_ifs
    · omega
    · omega
    · omega
    · exact Nat.le_mul_self n

private lemma sqrt_le_isqrtCeil (n : ℕ) {x : ℝ} (_hx : 0 ≤ x) (h : x ≤ (n : ℝ)) :
    Real.sqrt x ≤ (isqrtCeil n : ℝ) := by
  rw [Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg _, le_trans h ?_⟩
  have hr : (n : ℝ) ≤ (isqrtCeil n : ℝ) * (isqrtCeil n : ℝ) := by exact_mod_cast le_isqrtCeil_sq n
  linarith [sq (isqrtCeil n : ℝ)]

private def sqFloor (b : ℕ) : ℕ := (b * b) / 10000

private lemma sqFloor_le (b : ℕ) : ((sqFloor b : ℕ) : ℝ) / 10000 ≤ ((b : ℝ) / 10000) ^ 2 := by
  unfold sqFloor
  have h1 : (((b * b) / 10000 : ℕ) : ℝ) ≤ ((b * b : ℕ) : ℝ) / 10000 := nat_div_le_real (b * b) 10000
  push_cast at h1
  calc (((b * b) / 10000 : ℕ) : ℝ) / 10000 ≤ ((b : ℝ) * (b : ℝ) / 10000) / 10000 := by linarith
    _ = ((b : ℝ) / 10000) ^ 2 := by ring

private def expPosLb (a : ℕ) : ℕ :=
  let t := a / 16
  let b0 := 10000 + t + (t * t) / 20000
  sqFloor (sqFloor (sqFloor (sqFloor b0)))

private lemma expPosLb_pos (a : ℕ) : 0 < expPosLb a := by
  unfold expPosLb; dsimp only
  have hsq : ∀ b : ℕ, 10000 ≤ b → 10000 ≤ sqFloor b := fun b hb => by
    unfold sqFloor; exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
  have hb0 : 10000 ≤ 10000 + a / 16 + (a / 16) * (a / 16) / 20000 := by omega
  have h4 := hsq _ (hsq _ (hsq _ (hsq _ hb0)))
  omega

private lemma expPosLb_sound (a : ℕ) : ((expPosLb a : ℕ) : ℝ) / 10000 ≤ Real.exp ((a : ℝ) / 10000) := by
  unfold expPosLb; dsimp only
  set t := a / 16
  set b0 := 10000 + t + (t * t) / 20000
  have hb0 : (b0 : ℝ) / 10000 ≤ Real.exp ((t : ℝ) / 10000) := by
    have hq : (((t * t) / 20000 : ℕ) : ℝ) ≤ ((t * t : ℕ) : ℝ) / 20000 := nat_div_le_real (t * t) 20000
    push_cast at hq
    have h1 : (b0 : ℝ) / 10000 ≤ 1 + (t : ℝ) / 10000 + ((t : ℝ) / 10000) ^ 2 / 2 := by
      dsimp only [b0]; push_cast; linarith
    exact le_trans h1 (exp_ge_quad (by positivity))
  have hstep : ∀ x u : ℝ, 0 ≤ x → x ≤ Real.exp u → x ^ 2 ≤ Real.exp (2 * u) := fun x u hx h => by
    calc x ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hx h 2
      _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : ((sqFloor b0 : ℕ) : ℝ) / 10000 ≤ Real.exp (2 * ((t : ℝ) / 10000)) :=
    le_trans (sqFloor_le b0) (hstep _ _ (by positivity) hb0)
  have h2 : ((sqFloor (sqFloor b0) : ℕ) : ℝ) / 10000 ≤ Real.exp (2 * (2 * ((t : ℝ) / 10000))) :=
    le_trans (sqFloor_le _) (hstep _ _ (by positivity) h1)
  have h3 : ((sqFloor (sqFloor (sqFloor b0)) : ℕ) : ℝ) / 10000 ≤ Real.exp (2 * (2 * (2 * ((t : ℝ) / 10000)))) :=
    le_trans (sqFloor_le _) (hstep _ _ (by positivity) h2)
  have h4 : ((sqFloor (sqFloor (sqFloor (sqFloor b0))) : ℕ) : ℝ) / 10000 ≤ Real.exp (16 * ((t : ℝ) / 10000)) := by
    have := le_trans (sqFloor_le _) (hstep _ _ (by positivity) h3)
    simpa [show 2 * (2 * (2 * (2 * ((t : ℝ) / 10000)))) = 16 * ((t : ℝ) / 10000) by ring] using this
  have hta : 16 * ((t : ℝ) / 10000) ≤ (a : ℝ) / 10000 := by
    have : 16 * t ≤ a := Nat.mul_div_le a 16
    have hr : (16 : ℝ) * (t : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
    linarith
  exact le_trans h4 (Real.exp_le_exp.mpr hta)

private def expNegUb (a : ℕ) : ℕ :=
  let e := expPosLb a
  (100000000 + e - 1) / e

private lemma expNegUb_sound (a : ℕ) : Real.exp (-((a : ℝ) / 10000)) ≤ ((expNegUb a : ℕ) : ℝ) / 10000 := by
  unfold expNegUb; dsimp only
  set e := expPosLb a
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast expPosLb_pos a
  have h1 : Real.exp (-((a : ℝ) / 10000)) ≤ 10000 / (e : ℝ) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) he_pos]
    have := expPosLb_sound a; linarith
  have h2 := real_le_ceil_div 100000000 e (expPosLb_pos a)
  push_cast at h2
  have h3 : (10000 : ℝ) / (e : ℝ) = ((100000000 : ℝ) / (e : ℝ)) / 10000 := by ring
  linarith

private def expNegLb (a : ℕ) : ℕ :=
  let t := (a + 31) / 32
  if 10000 ≤ t then 0
  else
    let b0 := 10000 - t
    sqFloor (sqFloor (sqFloor (sqFloor (sqFloor b0))))

private lemma expNegLb_sound (a : ℕ) : ((expNegLb a : ℕ) : ℝ) / 10000 ≤ Real.exp (-((a : ℝ) / 10000)) := by
  unfold expNegLb; dsimp only
  set t := (a + 31) / 32
  split_ifs with ht
  · simp only [Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
  · set b0 := 10000 - t
    have hb0 : (b0 : ℝ) / 10000 ≤ Real.exp (-((t : ℝ) / 10000)) := by
      have hcast : (b0 : ℝ) = 10000 - (t : ℝ) := by dsimp only [b0]; rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast]; linarith [Real.add_one_le_exp (-((t : ℝ) / 10000))]
    have hstep : ∀ x u : ℝ, 0 ≤ x → x ≤ Real.exp u → x ^ 2 ≤ Real.exp (2 * u) := fun x u hx h => by
      calc x ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hx h 2
        _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
    have h1 := le_trans (sqFloor_le b0) (hstep _ _ (by positivity) hb0)
    have h2 := le_trans (sqFloor_le _) (hstep _ _ (by positivity) h1)
    have h3 := le_trans (sqFloor_le _) (hstep _ _ (by positivity) h2)
    have h4 := le_trans (sqFloor_le _) (hstep _ _ (by positivity) h3)
    have h5 := le_trans (sqFloor_le _) (hstep _ _ (by positivity) h4)
    have h32 : a ≤ 32 * t := by
      have h1 := Nat.div_add_mod (a + 31) 32
      have h2 := Nat.mod_lt (a + 31) (by norm_num : 0 < 32)
      omega
    have hr32 : (a : ℝ) ≤ 32 * (t : ℝ) := by exact_mod_cast h32
    exact le_trans h5 (Real.exp_le_exp.mpr (by linarith))

-- High-precision 6-squaring (`M = 10^8`) certificate for all 18 `nlog` bounds + `exp(1/2), exp(3/2)`
private def sqFloor8 (b : ℕ) : ℕ := (b * b) / 100000000

private lemma sqFloor8_le (b : ℕ) : ((sqFloor8 b : ℕ) : ℝ) / 100000000 ≤ ((b : ℝ) / 100000000) ^ 2 := by
  unfold sqFloor8
  have h1 := nat_div_le_real (b * b) 100000000
  push_cast at h1
  calc (((b * b) / 100000000 : ℕ) : ℝ) / 100000000 ≤ ((b : ℝ) * (b : ℝ) / 100000000) / 100000000 := by linarith
    _ = ((b : ℝ) / 100000000) ^ 2 := by ring

private def expPosLb64 (a : ℕ) : ℕ :=
  let t := (a * 10000) / 64
  let b0 := 100000000 + t + (t * t) / 200000000 + (t * t * t) / 60000000000000000
  sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 b0)))))

private lemma expPosLb64_sound (a : ℕ) : ((expPosLb64 a : ℕ) : ℝ) / 100000000 ≤ Real.exp ((a : ℝ) / 10000) := by
  unfold expPosLb64; dsimp only
  set t := (a * 10000) / 64
  set b0 := 100000000 + t + (t * t) / 200000000 + (t * t * t) / 60000000000000000
  have hb0 : (b0 : ℝ) / 100000000 ≤ Real.exp ((t : ℝ) / 100000000) := by
    have hq2 := nat_div_le_real (t * t) 200000000
    have hq3 := nat_div_le_real (t * t * t) 60000000000000000
    push_cast at hq2 hq3
    have h1 : (b0 : ℝ) / 100000000 ≤ 1 + (t : ℝ) / 100000000 + ((t : ℝ) / 100000000) ^ 2 / 2 + ((t : ℝ) / 100000000) ^ 3 / 6 := by
      dsimp only [b0]; push_cast; linarith
    exact le_trans h1 (exp_ge_cubic (by positivity))
  have hstep : ∀ x u : ℝ, 0 ≤ x → x ≤ Real.exp u → x ^ 2 ≤ Real.exp (2 * u) := fun x u hx h => by
    calc x ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hx h 2
      _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
  have h1 := le_trans (sqFloor8_le b0) (hstep _ _ (by positivity) hb0)
  have h2 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h1)
  have h3 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h2)
  have h4 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h3)
  have h5 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h4)
  have h6 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h5)
  have hta : 64 * t ≤ a * 10000 := Nat.mul_div_le (a * 10000) 64
  have hr : (64 : ℝ) * (t : ℝ) ≤ (a : ℝ) * 10000 := by exact_mod_cast hta
  exact le_trans h6 (Real.exp_le_exp.mpr (by linarith))

private def expNegLb64 (a : ℕ) : ℕ :=
  let t := (a * 10000 + 63) / 64
  let c3 := (t * t * t + 59999999999999999) / 60000000000000000
  let pos := 100000000 + (t * t) / 200000000
  if pos ≤ t + c3 then 0
  else
    let b0 := pos - (t + c3)
    sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 b0)))))

private lemma expNegLb64_sound (a : ℕ) : ((expNegLb64 a : ℕ) : ℝ) / 100000000 ≤ Real.exp (-((a : ℝ) / 10000)) := by
  unfold expNegLb64; dsimp only
  set t := (a * 10000 + 63) / 64
  set c3 := (t * t * t + 59999999999999999) / 60000000000000000
  set pos := 100000000 + (t * t) / 200000000
  split_ifs with hle
  · simp only [Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
  · set b0 := pos - (t + c3)
    have hb0 : (b0 : ℝ) / 100000000 ≤ Real.exp (-((t : ℝ) / 100000000)) := by
      have hcast : (b0 : ℝ) = (pos : ℝ) - ((t : ℝ) + (c3 : ℝ)) := by
        dsimp only [b0]; rw [Nat.cast_sub (by omega : t + c3 ≤ pos), Nat.cast_add t c3]
      have hq2 := nat_div_le_real (t * t) 200000000
      have hq3 := real_le_ceil_div (t * t * t) 60000000000000000 (by norm_num)
      push_cast at hq2 hq3
      have hpos_le : (pos : ℝ) ≤ 100000000 + ((t : ℝ) * (t : ℝ)) / 200000000 := by
        dsimp only [pos]; push_cast; linarith only [hq2]
      have hc3_ge : ((t : ℝ) * (t : ℝ) * (t : ℝ)) / 60000000000000000 ≤ (c3 : ℝ) := by
        dsimp only [c3]; exact hq3
      have h1 : (b0 : ℝ) / 100000000 ≤ 1 - (t : ℝ) / 100000000 + ((t : ℝ) / 100000000) ^ 2 / 2 - ((t : ℝ) / 100000000) ^ 3 / 6 := by
        rw [hcast]
        have halg : (100000000 + ((t : ℝ) * (t : ℝ)) / 200000000 - ((t : ℝ) + ((t : ℝ) * (t : ℝ) * (t : ℝ)) / 60000000000000000)) / 100000000 =
            1 - (t : ℝ) / 100000000 + ((t : ℝ) / 100000000) ^ 2 / 2 - ((t : ℝ) / 100000000) ^ 3 / 6 := by ring
        linarith only [hpos_le, hc3_ge, halg]
      exact le_trans h1 (exp_neg_ge_cubic (by positivity))
    have hstep : ∀ x u : ℝ, 0 ≤ x → x ≤ Real.exp u → x ^ 2 ≤ Real.exp (2 * u) := fun x u hx h => by
      calc x ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hx h 2
        _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
    have h1 := le_trans (sqFloor8_le b0) (hstep _ _ (by positivity) hb0)
    have h2 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h1)
    have h3 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h2)
    have h4 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h3)
    have h5 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h4)
    have h6 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h5)
    have hta : a * 10000 ≤ 64 * t := by
      have h1 := Nat.div_add_mod (a * 10000 + 63) 64
      have h2 := Nat.mod_lt (a * 10000 + 63) (by norm_num : 0 < 64)
      omega
    have hr : (a : ℝ) * 10000 ≤ (64 : ℝ) * (t : ℝ) := by exact_mod_cast hta
    exact le_trans h6 (Real.exp_le_exp.mpr (by linarith))

private lemma neg_log_ge_of_cert {p q a : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcert : p * 100000000 ≤ q * expNegLb64 a) :
    (a : ℝ) / 10000 ≤ -Real.log ((p : ℝ) / (q : ℝ)) := by
  have hp_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hq_r : (0 : ℝ) < (q : ℝ) := by positivity
  have hr : (p : ℝ) * 100000000 ≤ (q : ℝ) * ((expNegLb64 a : ℕ) : ℝ) := by exact_mod_cast hcert
  have hdiv : (p : ℝ) / (q : ℝ) ≤ ((expNegLb64 a : ℕ) : ℝ) / 100000000 := by
    rw [div_le_div_iff₀ hq_r (by norm_num)]; linarith
  have hexp : (p : ℝ) / (q : ℝ) ≤ Real.exp (-((a : ℝ) / 10000)) := le_trans hdiv (expNegLb64_sound a)
  have hlog := Real.log_le_log (div_pos hp_r hq_r) hexp
  rw [Real.log_exp] at hlog; linarith

private lemma neg_log_le_of_cert {p q b : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcert : q * 100000000 ≤ p * expPosLb64 b) :
    -Real.log ((p : ℝ) / (q : ℝ)) ≤ (b : ℝ) / 10000 := by
  have hp_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hq_r : (0 : ℝ) < (q : ℝ) := by positivity
  have hr : (q : ℝ) * 100000000 ≤ (p : ℝ) * ((expPosLb64 b : ℕ) : ℝ) := by exact_mod_cast hcert
  have hdiv : (q : ℝ) / (p : ℝ) ≤ ((expPosLb64 b : ℕ) : ℝ) / 100000000 := by
    rw [div_le_div_iff₀ hp_r (by norm_num)]; linarith
  have hexp : (q : ℝ) / (p : ℝ) ≤ Real.exp ((b : ℝ) / 10000) := le_trans hdiv (expPosLb64_sound b)
  have hlog := Real.log_le_log (div_pos hq_r hp_r) hexp
  rw [Real.log_exp, Real.log_div hq_r.ne' hp_r.ne'] at hlog
  rw [Real.log_div hp_r.ne' hq_r.ne']; linarith

private lemma exp_half_ge : (16487 / 10000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
  have hcert : 164870000 ≤ expPosLb64 5000 := by decide
  have hr : (164870000 : ℝ) ≤ ((expPosLb64 5000 : ℕ) : ℝ) := by exact_mod_cast hcert
  have hs := expPosLb64_sound 5000
  push_cast at hs
  rw [show (5000 : ℝ) / 10000 = 1 / 2 by norm_num] at hs
  linarith

private lemma exp_three_halves_ge : (44816 / 10000 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
  have hcert : 448160000 ≤ expPosLb64 15000 := by decide
  have hr : (448160000 : ℝ) ≤ ((expPosLb64 15000 : ℕ) : ℝ) := by exact_mod_cast hcert
  have hs := expPosLb64_sound 15000
  push_cast at hs
  rw [show (15000 : ℝ) / 10000 = 3 / 2 by norm_num] at hs
  linarith

private lemma sqrt_mul_exp_peak_le {L L_lo L_hi c : ℝ} (hL_lo : 0 < L_lo) (h1 : L_lo ≤ L) (h2 : L ≤ L_hi)
    (hc : 0 ≤ c) :
    Real.sqrt L * Real.exp (-(c * L)) ≤
      if 1 / 2 ≤ c * L_lo then Real.sqrt L_lo / Real.exp (c * L_lo)
      else if c * L_hi ≤ 1 / 2 then Real.sqrt L_hi / Real.exp (c * L_hi)
      else Real.sqrt (1 / (2 * c)) / (16487 / 10000 : ℝ) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hL_lo h1
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => Real.sqrt y * Real.exp (-(c * y)))
      ((1 - 2 * c * x) / (2 * Real.sqrt x) * Real.exp (-(c * x))) x := by
    intro x hx
    have d1 := Real.hasDerivAt_sqrt hx.ne'
    have d2 := (Real.hasDerivAt_exp (-(c * x))).comp x (((hasDerivAt_id x).const_mul c).neg)
    refine (d1.mul d2).congr_deriv ?_
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    simp only [Function.comp_apply, Pi.neg_apply, id_eq, mul_one]
    have h1 : 1 / (2 * Real.sqrt x) * Real.exp (-(c * x)) + Real.sqrt x * (Real.exp (-(c * x)) * -c) =
        (1 - 2 * c * (Real.sqrt x * Real.sqrt x)) / (2 * Real.sqrt x) * Real.exp (-(c * x)) := by
      have hne : (2 : ℝ) * Real.sqrt x ≠ 0 := mul_ne_zero (by norm_num) hsq_ne
      apply mul_left_cancel₀ hne
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hne]
      conv_rhs => rw [← mul_assoc, mul_div_cancel₀ _ hne]
      ring
    rw [h1, hsq]
  have hf_cont : ContinuousOn (fun y : ℝ => Real.sqrt y * Real.exp (-(c * y))) (Set.Ioi 0) :=
    (Real.continuous_sqrt.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
  split_ifs with hdec hinc
  · have hanti : AntitoneOn (fun y : ℝ => Real.sqrt y * Real.exp (-(c * y))) (Set.Icc L_lo L_hi) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc L_lo L_hi)
      · exact hf_cont.mono fun y hy => lt_of_lt_of_le hL_lo hy.1
      · intro y hy; exact (hf_deriv y (lt_of_lt_of_le hL_lo (interior_subset hy).1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hL_lo (interior_subset hy).1
        rw [(hf_deriv y hy_pos).deriv]
        have hcy : 1 / 2 ≤ c * y := le_trans hdec (mul_le_mul_of_nonneg_left (interior_subset hy).1 hc)
        exact mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
    have h := hanti ⟨le_refl L_lo, le_trans h1 h2⟩ ⟨h1, h2⟩ h1
    dsimp only at h
    rw [Real.exp_neg (c * L_lo), ← div_eq_mul_inv] at h
    exact h
  · have hmono : MonotoneOn (fun y : ℝ => Real.sqrt y * Real.exp (-(c * y))) (Set.Icc L_lo L_hi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc L_lo L_hi)
      · exact hf_cont.mono fun y hy => lt_of_lt_of_le hL_lo hy.1
      · intro y hy; exact (hf_deriv y (lt_of_lt_of_le hL_lo (interior_subset hy).1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hL_lo (interior_subset hy).1
        rw [(hf_deriv y hy_pos).deriv]
        have hcy : c * y ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left (interior_subset hy).2 hc) hinc
        exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
    have h := hmono ⟨h1, h2⟩ ⟨le_trans h1 h2, le_refl L_hi⟩ h2
    dsimp only at h
    rw [Real.exp_neg (c * L_hi), ← div_eq_mul_inv] at h
    exact h
  · push Not at hdec hinc
    have hc_pos : 0 < c := by
      by_contra h0; push Not at h0
      have : c = 0 := le_antisymm h0 hc
      subst this; linarith
    -- Global maximum of √L * exp(-c L) on (0, ∞) is at L* = 1/(2c):
    -- Wait: √(2 c L) ≤ exp(c L - 1/2) ↔ 2 c L ≤ exp(2 c L - 1), which is LITERALLY `Real.add_one_le_exp (2*c*L - 1)`!!
    have hexp_1 : 2 * c * L ≤ Real.exp (2 * c * L - 1) := by linarith [Real.add_one_le_exp (2 * c * L - 1)]
    have hsq_1 : Real.sqrt (2 * c * L) ≤ Real.exp (c * L - 1 / 2) := by
      rw [Real.sqrt_le_iff]; refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (c * L - 1 / 2) = 2 * c * L - 1 by push_cast; ring]
      exact hexp_1
    have hdiv_1 : Real.sqrt L * Real.exp (-(c * L)) ≤ Real.sqrt (1 / (2 * c)) / Real.exp (1 / 2) := by
      have hL_eq : Real.sqrt L = Real.sqrt (1 / (2 * c)) * Real.sqrt (2 * c * L) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hc_pos.ne']
      rw [hL_eq, mul_assoc, Real.exp_neg, ← div_eq_mul_inv]
      have hstep : Real.sqrt (2 * c * L) / Real.exp (c * L) ≤ 1 / Real.exp (1 / 2) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), one_mul]
        have := mul_le_mul_of_nonneg_right hsq_1 (Real.exp_pos (1 / 2 : ℝ)).le
        rwa [← Real.exp_add, show c * L - 1 / 2 + 1 / 2 = c * L by ring] at this
      calc Real.sqrt (1 / (2 * c)) * (Real.sqrt (2 * c * L) / Real.exp (c * L))
          ≤ Real.sqrt (1 / (2 * c)) * (1 / Real.exp (1 / 2)) := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)
        _ = Real.sqrt (1 / (2 * c)) / Real.exp (1 / 2) := by ring
    exact le_trans hdiv_1 (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) exp_half_ge)

private lemma L32_mul_exp_peak_le {L L_lo L_hi c : ℝ} (hL_lo : 0 < L_lo) (h1 : L_lo ≤ L) (h2 : L ≤ L_hi)
    (hc : 0 ≤ c) :
    L * Real.sqrt L * Real.exp (-(c * L)) ≤
      if 3 / 2 ≤ c * L_lo then L_lo * Real.sqrt L_lo / Real.exp (c * L_lo)
      else if c * L_hi ≤ 3 / 2 then L_hi * Real.sqrt L_hi / Real.exp (c * L_hi)
      else (3 / (2 * c)) * Real.sqrt (3 / (2 * c)) / (44816 / 10000 : ℝ) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hL_lo h1
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y * Real.sqrt y * Real.exp (-(c * y)))
      ((3 / 2 - c * x) * Real.sqrt x * Real.exp (-(c * x))) x := by
    intro x hx
    have d0 := (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx.ne')
    have d2 := (Real.hasDerivAt_exp (-(c * x))).comp x (((hasDerivAt_id x).const_mul c).neg)
    refine (d0.mul d2).congr_deriv ?_
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, id_eq, mul_one, one_mul]
    have h1 : Real.sqrt x / 2 = Real.sqrt x * Real.sqrt x * (1 / (2 * Real.sqrt x)) := by
      field_simp [hsq_ne]
    rw [hsq] at h1
    rw [← h1]; ring
  have hf_cont : ContinuousOn (fun y : ℝ => y * Real.sqrt y * Real.exp (-(c * y))) (Set.Ioi 0) :=
    ((continuous_id.mul Real.continuous_sqrt).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
  split_ifs with hdec hinc
  · have hanti : AntitoneOn (fun y : ℝ => y * Real.sqrt y * Real.exp (-(c * y))) (Set.Icc L_lo L_hi) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc L_lo L_hi)
      · exact hf_cont.mono fun y hy => lt_of_lt_of_le hL_lo hy.1
      · intro y hy; exact (hf_deriv y (lt_of_lt_of_le hL_lo (interior_subset hy).1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hL_lo (interior_subset hy).1
        rw [(hf_deriv y hy_pos).deriv]
        have hcy : 3 / 2 ≤ c * y := le_trans hdec (mul_le_mul_of_nonneg_left (interior_subset hy).1 hc)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg y)) (Real.exp_pos _).le
    have h := hanti ⟨le_refl L_lo, le_trans h1 h2⟩ ⟨h1, h2⟩ h1
    dsimp only at h
    rw [Real.exp_neg (c * L_lo), ← div_eq_mul_inv] at h
    exact h
  · have hmono : MonotoneOn (fun y : ℝ => y * Real.sqrt y * Real.exp (-(c * y))) (Set.Icc L_lo L_hi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc L_lo L_hi)
      · exact hf_cont.mono fun y hy => lt_of_lt_of_le hL_lo hy.1
      · intro y hy; exact (hf_deriv y (lt_of_lt_of_le hL_lo (interior_subset hy).1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hL_lo (interior_subset hy).1
        rw [(hf_deriv y hy_pos).deriv]
        have hcy : c * y ≤ 3 / 2 := le_trans (mul_le_mul_of_nonneg_left (interior_subset hy).2 hc) hinc
        exact mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg y)) (Real.exp_pos _).le
    have h := hmono ⟨h1, h2⟩ ⟨le_trans h1 h2, le_refl L_hi⟩ h2
    dsimp only at h
    rw [Real.exp_neg (c * L_hi), ← div_eq_mul_inv] at h
    exact h
  · push Not at hdec hinc
    have hc_pos : 0 < c := by
      by_contra h0; push Not at h0
      have : c = 0 := le_antisymm h0 hc
      subst this; linarith
    -- `(2/3 c L) ≤ exp((2/3) c L - 1)` -> `(2/3 c L)^(3/2) ≤ exp(c L - 3/2)`!
    have hexp_1 : (2 / 3 : ℝ) * c * L ≤ Real.exp ((2 / 3 : ℝ) * c * L - 1) := by
      linarith [Real.add_one_le_exp ((2 / 3 : ℝ) * c * L - 1)]
    have hpow3 : ((2 / 3 : ℝ) * c * L) ^ 3 ≤ (Real.exp ((2 / 3 : ℝ) * c * L - 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hexp_1 3
    rw [← Real.exp_nat_mul] at hpow3
    have hsq_3 : (2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L) ≤ Real.exp (c * L - 3 / 2) := by
      have hsq_eq : ((2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L)) ^ 2 = ((2 / 3 : ℝ) * c * L) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hR_eq : (Real.exp (c * L - 3 / 2)) ^ 2 = Real.exp ((3 : ℕ) * ((2 / 3 : ℝ) * c * L - 1)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      nlinarith only [hpow3, hsq_eq, hR_eq,
        show 0 ≤ (2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L) by positivity,
        (Real.exp_pos (c * L - 3 / 2)).le]
    have hdiv_1 : L * Real.sqrt L * Real.exp (-(c * L)) ≤ (3 / (2 * c)) * Real.sqrt (3 / (2 * c)) / Real.exp (3 / 2) := by
      have hL_eq : L * Real.sqrt L =
          ((3 / (2 * c)) * Real.sqrt (3 / (2 * c))) * ((2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L)) := by
        have hsq : Real.sqrt (3 / (2 * c)) * Real.sqrt ((2 / 3 : ℝ) * c * L) = Real.sqrt L := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hc_pos.ne']
        calc L * Real.sqrt L = ((3 / (2 * c)) * ((2 / 3 : ℝ) * c * L)) * (Real.sqrt (3 / (2 * c)) * Real.sqrt ((2 / 3 : ℝ) * c * L)) := by
              rw [hsq]; field_simp [hc_pos.ne']
          _ = _ := by ring
      rw [hL_eq, mul_assoc, Real.exp_neg, ← div_eq_mul_inv]
      have hstep : ((2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L)) / Real.exp (c * L) ≤ 1 / Real.exp (3 / 2) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), one_mul]
        have := mul_le_mul_of_nonneg_right hsq_3 (Real.exp_pos (3 / 2 : ℝ)).le
        rwa [← Real.exp_add, show c * L - 3 / 2 + 3 / 2 = c * L by ring] at this
      calc ((3 / (2 * c)) * Real.sqrt (3 / (2 * c))) * (((2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L)) / Real.exp (c * L))
          ≤ ((3 / (2 * c)) * Real.sqrt (3 / (2 * c))) * (1 / Real.exp (3 / 2)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (3 / (2 * c)) * Real.sqrt (3 / (2 * c)) / Real.exp (3 / 2) := by ring
    exact le_trans hdiv_1 (div_le_div_of_nonneg_left (by positivity) (by norm_num) exp_three_halves_ge)


-- =========================================================================
-- Section 4G.5: Pure-Integer Kernel Checker & 6 Band Certificates
-- =========================================================================

private def edges36 : List ℕ :=
  [5500, 5992, 6527, 7111, 7747, 8439, 9194, 10016, 10911, 11887, 12950, 14107,
   15369, 16743, 18240, 19870, 21647, 23582, 25690, 27987, 30490, 33215, 36185,
   39420, 42945, 46784, 50967, 55523, 60488, 65895, 71787, 78205, 85197, 92814,
   101112, 110152, 120000]

private def wDTab : ℕ → ℕ
  | 0 => 10000 | 1 => 1482 | 2 => 289 | 3 => 61 | 4 => 14 | 5 => 4
  | _ => 1

private lemma dW_succ (j : ℕ) :
    dW (j + 1) = (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ) /
      (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ))) * dW j := by
  unfold dW
  have hI : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]

private lemma dW_step_le_quarter (j : ℕ) : dW (j + 1) ≤ (1 / 4 : ℝ) * dW j := by
  rw [dW_succ]
  apply mul_le_mul_of_nonneg_right _ (dW_nonneg j)
  rw [div_le_iff₀ (by positivity)]
  have h1 : (((3 * (j + 1) - 1 : ℕ) : ℝ)) = 3 * (j : ℝ) + 2 := by
    rw [show 3 * (j + 1) - 1 = 3 * j + 2 by omega]; push_cast; ring
  rw [h1]; push_cast; nlinarith [sq_nonneg (j : ℝ)]

private lemma dW_le_wDTab (j : ℕ) : dW j ≤ (wDTab j : ℝ) / 10000 := by
  have h0 : dW 0 = 1 := by simp [dW]
  have h1 : dW 1 = 8 / 54 := by rw [dW_succ, h0]; norm_num
  have h2 : dW 2 = (35 / 180) * dW 1 := by rw [dW_succ]; norm_num
  have h3 : dW 3 = (80 / 378) * dW 2 := by rw [dW_succ]; norm_num
  have h4 : dW 4 = (143 / 648) * dW 3 := by rw [dW_succ]; norm_num
  have h5 : dW 5 = (224 / 990) * dW 4 := by rw [dW_succ]; norm_num
  have h6 : dW 6 = (323 / 1404) * dW 5 := by rw [dW_succ]; norm_num
  have hb6 : dW 6 ≤ 1 / 10000 := by rw [h6, h5, h4, h3, h2, h1]; norm_num
  by_cases hj : j ≤ 5
  · interval_cases j
    · simp [wDTab, h0]
    · simp [wDTab, h1]; norm_num
    · simp [wDTab, h2, h1]; norm_num
    · simp [wDTab, h3, h2, h1]; norm_num
    · simp [wDTab, h4, h3, h2, h1]; norm_num
    · simp [wDTab, h5, h4, h3, h2, h1]; norm_num
  · have hw1 : wDTab j = 1 := by
      cases j with
      | zero => omega
      | succ j1 => cases j1 with
        | zero => omega
        | succ j2 => cases j2 with
          | zero => omega
          | succ j3 => cases j3 with
            | zero => omega
            | succ j4 => cases j4 with
              | zero => omega
              | succ j5 => cases j5 with
                | zero => omega
                | succ _ => rfl
    rw [hw1]; push_cast
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ j by omega)
    clear hj hw1
    induction d with
    | zero => simpa using hb6
    | succ d ih =>
      rw [show 6 + (d + 1) = (6 + d) + 1 by omega]
      linarith [dW_step_le_quarter (6 + d), ih, dW_nonneg (6 + d)]

private def FDivLLb (t t_lo r_lo L_lo_s : ℕ) : ℕ :=
  if t ≤ t_lo then 0
  else
    let t1 := (17888 * 10000) / r_lo
    let t2 := (17889 * 10000 + r_lo - 1) / r_lo
    let t_quad := min t t1
    let part1 :=
      if t_lo < t_quad then
        let cube_diff := (t_quad * t_quad * t_quad - t_lo * t_lo * t_lo) / (3 * 10000 * 10000)
        let pen1 := (t_quad * t_quad + 2 * L_lo_s - 1) / (2 * L_lo_s)
        let vol := cube_diff - pen1
        (3 * r_lo * r_lo * vol) / (16 * 10000 * 10000)
      else 0
    let t_start := max t_lo t2
    let part2 :=
      if t_start < t then
        let pen2 := (10000 * 10000 + L_lo_s - 1) / L_lo_s
        (3 * (t - t_start - pen2)) / 5
      else 0
    part1 + part2

private def abelNodes (t_lo t_hi : ℕ) : List ℕ :=
  (List.range 12).map fun i => t_lo + ((t_hi - t_lo) * (i + 1)) / 12

private def w2OfT (p_lo q_lo r_min_s ti : ℕ) : ℕ :=
  let arg_ub := (ti * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s)
  let x_lb := expNegLb arg_ub
  (2 * x_lb * 10000 * 10000) / (10000 * 10000 + x_lb * x_lb)

private def abelCalcGo (t_lo r_lo L_lo_s : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(ti, wi)] => (wi * FDivLLb ti t_lo r_lo L_lo_s) / 10000
  | (t1, w1) :: (t2, w2) :: rest =>
      ((w1 - w2) * FDivLLb t1 t_lo r_lo L_lo_s) / 10000 + abelCalcGo t_lo r_lo L_lo_s ((t2, w2) :: rest)

private def cDirCalc (p_lo q_lo r_min_s n_over_L_s L_lo_s j r_lo r_hi : ℕ) : ℕ :=
  let a := 3 * j + 2
  let t_lo_0 := (a * 10000 * 10000 + L_lo_s - 1) / L_lo_s
  let t_cap1 := n_over_L_s - ((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s
  let t_cap2 := (44000 * 10000) / r_hi
  let t_hi_0 := min t_cap1 t_cap2
  if t_lo_0 < t_hi_0 then
    let pts := (abelNodes t_lo_0 t_hi_0).map fun ti => (ti, w2OfT p_lo q_lo r_min_s ti)
    abelCalcGo t_lo_0 r_lo L_lo_s pts
  else 0

private def cCsCalc (r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo : ℕ) : ℕ :=
  let term_sin := (121 * r_min_s * r_lo * r_lo) / (144 * 10000)
  let den_lb := isqrtFloor (om_lo_s * om_lo_s + term_sin)
  if 0 < den_lb then
    let sub_cs := ((10000 + rb_max_s) * 10000 + den_lb - 1) / den_lb
    let s_lb := ratio_b_n_s - sub_cs
    (ra_fac_s * s_lb) / 10000
  else 0

private def binContrib (L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s r_lo r_hi c_bin : ℕ) : ℕ :=
  let (sqL_ub, den_e) :=
    if 50000000 ≤ c_bin * L_lo_s then
      (sqL_lo, expPosLb ((c_bin * L_lo_s) / 10000))
    else if c_bin * L_hi_s ≤ 50000000 then
      (sqL_hi, expPosLb ((c_bin * L_hi_s) / 10000))
    else
      let L_pk_ub := (100000000 + 2 * c_bin - 1) / (2 * c_bin)
      (isqrtCeil (L_pk_ub * 10000), 16487)
  let num_b := sqrt_fac_s * 2 * (r_hi - r_lo) * sqL_ub
  let den_b := 10000 * den_e
  (num_b + den_b - 1) / den_b

private def tailContrib (L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s c_tail : ℕ) : ℕ :=
  let (L32_ub, den_e_t) :=
    if 150000000 ≤ c_tail * L_lo_s then
      ((L_lo_s * sqL_lo + 9999) / 10000, expPosLb ((c_tail * L_lo_s) / 10000))
    else if c_tail * L_hi_s ≤ 150000000 then
      ((L_hi_s * sqL_hi + 9999) / 10000, expPosLb ((c_tail * L_hi_s) / 10000))
    else
      let L_pk_ub := (300000000 + 2 * c_tail - 1) / (2 * c_tail)
      ((L_pk_ub * isqrtCeil (L_pk_ub * 10000) + 9999) / 10000, 44816)
  let num_t := sqrt_fac_s * 62832 * L32_ub
  let den_t := 10000 * den_e_t
  (num_t + den_t - 1) / den_t

private def sumBinsGo (p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s j : ℕ) :
    List ℕ → ℕ
  | [] => 0
  | [r_cut] =>
      let c_tail := cCsCalc r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_cut
      tailContrib L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s c_tail
  | r_lo :: r_hi :: rest =>
      let c_cs := cCsCalc r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo
      let c_bin :=
        if 800000000 ≤ c_cs * L_lo_s then c_cs
        else max (cDirCalc p_lo q_lo r_min_s n_over_L_s L_lo_s j r_lo r_hi) c_cs
      binContrib L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s r_lo r_hi c_bin +
        sumBinsGo p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s j (r_hi :: rest)

private def powFloor (r_s : ℕ) : ℕ → ℕ
  | 0 => 10000
  | a + 1 => (powFloor r_s a * r_s) / 10000

private lemma powFloor_le (r_s : ℕ) (a : ℕ) :
    ((powFloor r_s a : ℕ) : ℝ) / 10000 ≤ ((r_s : ℝ) / 10000) ^ a := by
  induction a with
  | zero => simp [powFloor]
  | succ a ih =>
    unfold powFloor
    have h1 := nat_div_le_real (powFloor r_s a * r_s) 10000
    push_cast at h1
    have h2 : (((powFloor r_s a * r_s) / 10000 : ℕ) : ℝ) / 10000 ≤
        (((powFloor r_s a : ℕ) : ℝ) / 10000) * ((r_s : ℝ) / 10000) := by linarith
    calc _ ≤ (((powFloor r_s a : ℕ) : ℝ) / 10000) * ((r_s : ℝ) / 10000) := h2
      _ ≤ ((r_s : ℝ) / 10000) ^ a * ((r_s : ℝ) / 10000) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ((r_s : ℝ) / 10000) ^ (a + 1) := by rw [pow_succ]

private def cellTj (p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s n_min_s p_hi q_hi nlog_lb_hi j : ℕ) : ℕ :=
  let a := 3 * j + 2
  let sub_b := ((6 * j + 2) * 10000 * 10000 + n_min_s - 1) / n_min_s
  let b_rat_s := 10000 - sub_b
  let ra_lb := powFloor r_min_s a
  let ra_fac_s := (ra_lb * 10000 * 10000) / (10000 * 10000 + ra_lb * ra_lb)
  let (rb_max_s, ratio_b_n_s) :=
    if p_hi < q_hi then
      let rb := min 10000 (expNegUb ((b_rat_s * nlog_lb_hi) / 10000))
      (rb, ((10000 - rb) * q_hi) / (q_hi - p_hi))
    else (10000, b_rat_s)
  sumBinsGo p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s j edges36

private def cellLoop (m : ℕ) (f : ℕ → ℕ) : ℕ × ℕ :=
  (List.range m).foldl (fun (acc : ℕ × ℕ) j =>
    let tj := f j
    let wE := if j == 0 then 10000 else 3 * wDTab j
    (acc.1 + (wDTab j * tj + 9999) / 10000, acc.2 + (wE * tj + 9999) / 10000)) (0, 0)

private def checkCell (L_lo_0 L_hi_s J0 p_lo q_lo nlog_ub_lo p_hi q_hi nlog_lb_hi : ℕ) : Bool :=
  let L_from_y := if 0 < p_lo then (101 * 10000 * (q_lo - p_lo) * 10000) / (q_lo * nlog_ub_lo) else 0
  if L_hi_s < L_from_y then true
  else
    let L_lo_s := max L_lo_0 L_from_y
    let one_m_r_ub := ((q_lo - p_lo) * 10000 * 10000 + q_lo * L_lo_s - 1) / (q_lo * L_lo_s)
    let r_min_s := max 9518 (10000 - one_m_r_ub)
    let n_over_L_s :=
      if p_hi < q_hi then (r_min_s * nlog_lb_hi * q_hi) / (10000 * (q_hi - p_hi))
      else 10000
    let n_min_s := max 1010000 ((n_over_L_s * L_lo_s) / 10000)
    let g_c_s :=
      if 0 < p_lo then
        let rat_ub := (nlog_ub_lo * q_lo + (q_lo - p_lo) - 1) / (q_lo - p_lo)
        let g_c_2 := (2 * rat_ub * rat_ub * rat_ub + 900000000 - 1) / 900000000
        min 24000 g_c_2
      else 24000
    let sqrt_fac_s := isqrtCeil ((g_c_s * 100000000 + 62830) / 62831)
    let om_lo_s := ((q_hi - p_hi) * 10000) / q_hi
    let sqL_lo := isqrtCeil (L_lo_s * 10000)
    let sqL_hi := isqrtCeil (L_hi_s * 10000)
    let (totD, totE) := cellLoop (J0 + 1)
      (cellTj p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s n_min_s p_hi q_hi nlog_lb_hi)
    (totD ≤ 2450) && (totE ≤ 3400)

-- All 10 `y`-cells `(p_lo, q_lo, nlog_ub_lo, p_hi, q_hi, nlog_lb_hi)`
private def yCells : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (0, 1, 0,     1, 64, 41587),
    (1, 64, 41590, 1, 16, 27724),
    (1, 16, 27727, 1, 8,  20793),
    (1, 8,  20796, 1, 4,  13861),
    (1, 4,  13864, 3, 8,  9807),
    (3, 8,  9810,  1, 2,  6930),
    (1, 2,  6933,  5, 8,  4699),
    (5, 8,  4702,  3, 4,  2875),
    (3, 4,  2878,  7, 8,  1334),
    (7, 8,  1337,  1, 1,  0) ]

private def checkBand (L_lo_0 L_hi_s J0 : ℕ) : Bool :=
  yCells.all fun (p_lo, q_lo, nlog_ub_lo, p_hi, q_hi, nlog_lb_hi) =>
    checkCell L_lo_0 L_hi_s J0 p_lo q_lo nlog_ub_lo p_hi q_hi nlog_lb_hi

private lemma checkBand_of_cells {L_lo_0 L_hi_s J0 : ℕ}
    (h0 : checkCell L_lo_0 L_hi_s J0 0 1 0 1 64 41587 = true)
    (h1 : checkCell L_lo_0 L_hi_s J0 1 64 41590 1 16 27724 = true)
    (h2 : checkCell L_lo_0 L_hi_s J0 1 16 27727 1 8 20793 = true)
    (h3 : checkCell L_lo_0 L_hi_s J0 1 8 20796 1 4 13861 = true)
    (h4 : checkCell L_lo_0 L_hi_s J0 1 4 13864 3 8 9807 = true)
    (h5 : checkCell L_lo_0 L_hi_s J0 3 8 9810 1 2 6930 = true)
    (h6 : checkCell L_lo_0 L_hi_s J0 1 2 6933 5 8 4699 = true)
    (h7 : checkCell L_lo_0 L_hi_s J0 5 8 4702 3 4 2875 = true)
    (h8 : checkCell L_lo_0 L_hi_s J0 3 4 2878 7 8 1334 = true)
    (h9 : checkCell L_lo_0 L_hi_s J0 7 8 1337 1 1 0 = true) :
    checkBand L_lo_0 L_hi_s J0 = true := by
  unfold checkBand yCells
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.and_true]

private lemma checkBand0_ok : checkBand 206000 260000 6 = true := by decide
private lemma checkBand1_ok : checkBand 260000 540000 7 = true := by decide

private lemma checkBand2_c0 : checkCell 540000 1200000 8 0 1 0 1 64 41587 = true := by decide
private lemma checkBand2_c1 : checkCell 540000 1200000 8 1 64 41590 1 16 27724 = true := by decide
private lemma checkBand2_c2 : checkCell 540000 1200000 8 1 16 27727 1 8 20793 = true := by decide
private lemma checkBand2_c3 : checkCell 540000 1200000 8 1 8 20796 1 4 13861 = true := by decide
private lemma checkBand2_c4 : checkCell 540000 1200000 8 1 4 13864 3 8 9807 = true := by decide
private lemma checkBand2_c5 : checkCell 540000 1200000 8 3 8 9810 1 2 6930 = true := by decide
private lemma checkBand2_c6 : checkCell 540000 1200000 8 1 2 6933 5 8 4699 = true := by decide
private lemma checkBand2_c7 : checkCell 540000 1200000 8 5 8 4702 3 4 2875 = true := by decide
private lemma checkBand2_c8 : checkCell 540000 1200000 8 3 4 2878 7 8 1334 = true := by decide
private lemma checkBand2_c9 : checkCell 540000 1200000 8 7 8 1337 1 1 0 = true := by decide
private lemma checkBand2_ok : checkBand 540000 1200000 8 = true :=
  checkBand_of_cells checkBand2_c0 checkBand2_c1 checkBand2_c2 checkBand2_c3 checkBand2_c4
    checkBand2_c5 checkBand2_c6 checkBand2_c7 checkBand2_c8 checkBand2_c9

private lemma checkBand3_c0 : checkCell 1200000 4000000 10 0 1 0 1 64 41587 = true := by decide
private lemma checkBand3_c1 : checkCell 1200000 4000000 10 1 64 41590 1 16 27724 = true := by decide
private lemma checkBand3_c2 : checkCell 1200000 4000000 10 1 16 27727 1 8 20793 = true := by decide
private lemma checkBand3_c3 : checkCell 1200000 4000000 10 1 8 20796 1 4 13861 = true := by decide
private lemma checkBand3_c4 : checkCell 1200000 4000000 10 1 4 13864 3 8 9807 = true := by decide
private lemma checkBand3_c5 : checkCell 1200000 4000000 10 3 8 9810 1 2 6930 = true := by decide
private lemma checkBand3_c6 : checkCell 1200000 4000000 10 1 2 6933 5 8 4699 = true := by decide
private lemma checkBand3_c7 : checkCell 1200000 4000000 10 5 8 4702 3 4 2875 = true := by decide
private lemma checkBand3_c8 : checkCell 1200000 4000000 10 3 4 2878 7 8 1334 = true := by decide
private lemma checkBand3_c9 : checkCell 1200000 4000000 10 7 8 1337 1 1 0 = true := by decide
private lemma checkBand3_ok : checkBand 1200000 4000000 10 = true :=
  checkBand_of_cells checkBand3_c0 checkBand3_c1 checkBand3_c2 checkBand3_c3 checkBand3_c4
    checkBand3_c5 checkBand3_c6 checkBand3_c7 checkBand3_c8 checkBand3_c9

private lemma checkBand4_c0 : checkCell 4000000 15000000 11 0 1 0 1 64 41587 = true := by decide
private lemma checkBand4_c1 : checkCell 4000000 15000000 11 1 64 41590 1 16 27724 = true := by decide
private lemma checkBand4_c2 : checkCell 4000000 15000000 11 1 16 27727 1 8 20793 = true := by decide
private lemma checkBand4_c3 : checkCell 4000000 15000000 11 1 8 20796 1 4 13861 = true := by decide
private lemma checkBand4_c4 : checkCell 4000000 15000000 11 1 4 13864 3 8 9807 = true := by decide
private lemma checkBand4_c5 : checkCell 4000000 15000000 11 3 8 9810 1 2 6930 = true := by decide
private lemma checkBand4_c6 : checkCell 4000000 15000000 11 1 2 6933 5 8 4699 = true := by decide
private lemma checkBand4_c7 : checkCell 4000000 15000000 11 5 8 4702 3 4 2875 = true := by decide
private lemma checkBand4_c8 : checkCell 4000000 15000000 11 3 4 2878 7 8 1334 = true := by decide
private lemma checkBand4_c9 : checkCell 4000000 15000000 11 7 8 1337 1 1 0 = true := by decide
private lemma checkBand4_ok : checkBand 4000000 15000000 11 = true :=
  checkBand_of_cells checkBand4_c0 checkBand4_c1 checkBand4_c2 checkBand4_c3 checkBand4_c4
    checkBand4_c5 checkBand4_c6 checkBand4_c7 checkBand4_c8 checkBand4_c9

private lemma checkBand5_c0 : checkCell 15000000 70000000 13 0 1 0 1 64 41587 = true := by decide
private lemma checkBand5_c1 : checkCell 15000000 70000000 13 1 64 41590 1 16 27724 = true := by decide
private lemma checkBand5_c2 : checkCell 15000000 70000000 13 1 16 27727 1 8 20793 = true := by decide
private lemma checkBand5_c3 : checkCell 15000000 70000000 13 1 8 20796 1 4 13861 = true := by decide
private lemma checkBand5_c4 : checkCell 15000000 70000000 13 1 4 13864 3 8 9807 = true := by decide
private lemma checkBand5_c5 : checkCell 15000000 70000000 13 3 8 9810 1 2 6930 = true := by decide
private lemma checkBand5_c6 : checkCell 15000000 70000000 13 1 2 6933 5 8 4699 = true := by decide
private lemma checkBand5_c7 : checkCell 15000000 70000000 13 5 8 4702 3 4 2875 = true := by decide
private lemma checkBand5_c8 : checkCell 15000000 70000000 13 3 4 2878 7 8 1334 = true := by decide
private lemma checkBand5_c9 : checkCell 15000000 70000000 13 7 8 1337 1 1 0 = true := by decide
private lemma checkBand5_ok : checkBand 15000000 70000000 13 = true :=
  checkBand_of_cells checkBand5_c0 checkBand5_c1 checkBand5_c2 checkBand5_c3 checkBand5_c4
    checkBand5_c5 checkBand5_c6 checkBand5_c7 checkBand5_c8 checkBand5_c9

-- Verify all 18 `nlog` bounds via `expPosLb64` / `expNegLb64` in one kernel check!
private def checkNLogs : Bool :=
  let pts : List (ℕ × ℕ × ℕ × ℕ) :=
    [ (1, 64, 41587, 41590), (1, 16, 27724, 27727), (1, 8, 20793, 20796),
      (1, 4, 13861, 13864),  (3, 8, 9807, 9810),    (1, 2, 6930, 6933),
      (5, 8, 4699, 4702),    (3, 4, 2875, 2878),    (7, 8, 1334, 1337) ]
  pts.all fun (p, q, lb, ub) => (p * 100000000 ≤ q * expNegLb64 lb) && (q * 100000000 ≤ p * expPosLb64 ub)

private lemma checkNLogs_ok : checkNLogs = true := by decide


private lemma nat_div_le_nat_div_of_cross {a b c d : ℕ} (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [Nat.le_div_iff_mul_le hd]
    have h1 : (a / b) * b ≤ a := by rw [mul_comm]; exact Nat.mul_div_le a b
    have h2 : (a / b) * d * b ≤ c * b := by
      calc (a / b) * d * b = ((a / b) * b) * d := by ring
        _ ≤ a * d := Nat.mul_le_mul_right d h1
        _ ≤ c * b := h
    exact Nat.le_of_mul_le_mul_right h2 (Nat.pos_of_ne_zero hb)

private lemma sqFloor_mono {a b : ℕ} (h : a ≤ b) : sqFloor a ≤ sqFloor b :=
  Nat.div_le_div_right (Nat.mul_le_mul h h)

private lemma sqFloor_le_10000 {a : ℕ} (h : a ≤ 10000) : sqFloor a ≤ 10000 := by
  unfold sqFloor; exact Nat.div_le_of_le_mul (by nlinarith)

private lemma expNegLb_le_10000 (a : ℕ) : expNegLb a ≤ 10000 := by
  unfold expNegLb; dsimp only; split_ifs
  · omega
  · exact sqFloor_le_10000 (sqFloor_le_10000 (sqFloor_le_10000 (sqFloor_le_10000 (sqFloor_le_10000 (by omega)))))

private lemma expNegLb_anti {a b : ℕ} (h : a ≤ b) : expNegLb b ≤ expNegLb a := by
  unfold expNegLb; dsimp only
  have ht : (a + 31) / 32 ≤ (b + 31) / 32 := Nat.div_le_div_right (by omega)
  split_ifs with h1 h2
  · omega
  · omega
  · omega
  · exact sqFloor_mono (sqFloor_mono (sqFloor_mono (sqFloor_mono (sqFloor_mono (by omega)))))

private lemma w2OfT_anti (p_lo q_lo r_min_s : ℕ) {t1 t2 : ℕ} (h : t1 ≤ t2) :
    w2OfT p_lo q_lo r_min_s t2 ≤ w2OfT p_lo q_lo r_min_s t1 := by
  unfold w2OfT; dsimp only
  have harg : (t1 * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s) ≤
      (t2 * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _) _)
  set x1 := expNegLb ((t1 * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s))
  set x2 := expNegLb ((t2 * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s))
  have hx : x2 ≤ x1 := expNegLb_anti harg
  have hx1_le : x1 ≤ 10000 := expNegLb_le_10000 _
  have hx2_le : x2 ≤ 10000 := le_trans hx hx1_le
  apply nat_div_le_nat_div_of_cross (by positivity)
  have h12 : x1 * x2 ≤ 10000 * 10000 := Nat.mul_le_mul hx1_le hx2_le
  zify [hx, h12]
  nlinarith


-- =========================================================================
-- Section 4G.6: Soundness of `FDivLLb`, `cDirCalc`, `cCsCalc`, `sumBinsGo`, `checkCell`
-- =========================================================================

private lemma FDivLLb_sound {a t t_lo r_lo L_lo_s : ℕ} {L θ : ℝ}
    (hr_lo_pos : 0 < r_lo) (hL_lo_pos : 0 < L_lo_s)
    (hL_ge : (L_lo_s : ℝ) / 10000 ≤ L)
    (ha_le : (a : ℝ) ≤ (t_lo : ℝ) / 10000 * L)
    (hθ_lo : ((r_lo : ℝ) / 10000) / L ≤ θ)
    (hθ_hi_N : ∀ k ≤ Nat.floor ((t : ℝ) / 10000 * L), (k : ℝ) * θ ≤ 44 / 10) :
    ((FDivLLb t t_lo r_lo L_lo_s : ℕ) : ℝ) / 10000 * L ≤
      ∑ k ∈ Finset.Icc a (Nat.floor ((t : ℝ) / 10000 * L)), Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hθ_nn : 0 ≤ θ := le_trans (by positivity) hθ_lo
  unfold FDivLLb
  split_ifs with hle
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · dsimp only
    set N := Nat.floor ((t : ℝ) / 10000 * L)
    set t1 := (17888 * 10000) / r_lo
    set t2 := (17889 * 10000 + r_lo - 1) / r_lo
    set t_quad := min t t1
    set t_start := max t_lo t2
    have ht1_lt_t2 : t1 < t2 := by
      have h1 : t1 * r_lo ≤ 17888 * 10000 := by
        dsimp only [t1]; rw [mul_comm]; exact Nat.mul_div_le _ _
      have h2 : 17889 * 10000 ≤ t2 * r_lo := by
        dsimp only [t2]
        have ha := Nat.div_add_mod (17889 * 10000 + r_lo - 1) r_lo
        have hb := Nat.mod_lt (17889 * 10000 + r_lo - 1) hr_lo_pos
        rw [mul_comm] at ha; omega
      nlinarith
    set N1 := Nat.floor ((t_quad : ℝ) / 10000 * L)
    set N2 := Nat.floor ((t_start : ℝ) / 10000 * L)
    have hN1_le_N : N1 ≤ N := Nat.floor_mono (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left t t1) (by norm_num)) hL_pos.le)
    have hN1_le_N2 : N1 ≤ N2 := Nat.floor_mono (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (min_le_right t t1) (le_trans ht1_lt_t2.le (le_max_right t_lo t2)))
        (by norm_num)) hL_pos.le)
    have ha_le_N2 : a ≤ N2 := by
      have h1 : (a : ℝ) ≤ (t_start : ℝ) / 10000 * L :=
        le_trans ha_le (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left t_lo t2) (by norm_num)) hL_pos.le)
      exact Nat.le_floor h1
    have hsub : Finset.Icc a N1 ∪ Finset.Icc (N2 + 1) N ⊆ Finset.Icc a N := by
      intro k hk; simp only [Finset.mem_union, Finset.mem_Icc] at hk ⊢
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hdj : Disjoint (Finset.Icc a N1) (Finset.Icc (N2 + 1) N) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsplit : (∑ k ∈ Finset.Icc a N1, Real.sin ((k : ℝ) * θ / 2) ^ 2) +
        (∑ k ∈ Finset.Icc (N2 + 1) N, Real.sin ((k : ℝ) * θ / 2) ^ 2) ≤
        ∑ k ∈ Finset.Icc a N, Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
      rw [← Finset.sum_union hdj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    -- Part 1 bound on `Icc a N1`
    have hpart1 : ((if t_lo < t_quad then
          (3 * r_lo * r_lo * ((t_quad * t_quad * t_quad - t_lo * t_lo * t_lo) / (3 * 10000 * 10000) -
            (t_quad * t_quad + 2 * L_lo_s - 1) / (2 * L_lo_s))) / (16 * 10000 * 10000)
        else 0 : ℕ) : ℝ) / 10000 * L ≤ ∑ k ∈ Finset.Icc a N1, Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
      split_ifs with hlt
      · set cd := (t_quad * t_quad * t_quad - t_lo * t_lo * t_lo) / (3 * 10000 * 10000)
        set pen1 := (t_quad * t_quad + 2 * L_lo_s - 1) / (2 * L_lo_s)
        by_cases hvol : cd ≤ pen1
        · have hz : cd - pen1 = 0 := by omega
          rw [hz, mul_zero, Nat.zero_div]; simp only [Nat.cast_zero, zero_div, zero_mul]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        · have hpt : ∀ k ∈ Finset.Icc a N1,
              (3 / 16 : ℝ) * (((r_lo : ℝ) / 10000) / L) ^ 2 * (k : ℝ) ^ 2 ≤ Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
            intro k hk; simp only [Finset.mem_Icc] at hk
            have hk_le : (k : ℝ) ≤ (t1 : ℝ) / 10000 * L := by
              have h1 : (k : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hk.2
              have h2 : (N1 : ℝ) ≤ (t_quad : ℝ) / 10000 * L := Nat.floor_le (by positivity)
              have h3 : (t_quad : ℝ) ≤ (t1 : ℝ) := by exact_mod_cast min_le_right t t1
              nlinarith
            have hku_le : (k : ℝ) * (((r_lo : ℝ) / 10000) / L) ≤ 17888 / 10000 := by
              have h1 : (t1 : ℝ) * (r_lo : ℝ) ≤ 17888 * 10000 := by
                have : t1 * r_lo ≤ 17888 * 10000 := by dsimp only [t1]; rw [mul_comm]; exact Nat.mul_div_le _ _
                exact_mod_cast this
              calc (k : ℝ) * (((r_lo : ℝ) / 10000) / L)
                  ≤ ((t1 : ℝ) / 10000 * L) * (((r_lo : ℝ) / 10000) / L) :=
                    mul_le_mul_of_nonneg_right hk_le (by positivity)
                _ = ((t1 : ℝ) * (r_lo : ℝ)) / (10000 * 10000) := by field_simp [hL_pos.ne']
                _ ≤ (17888 * 10000 : ℝ) / (10000 * 10000) := by linarith
                _ = 17888 / 10000 := by norm_num
            have hmin_eq : (3 / 16 : ℝ) * ((k : ℝ) * (((r_lo : ℝ) / 10000) / L)) ^ 2 ≤ 3 / 5 := by
              have hsq := pow_le_pow_left₀ (by positivity) hku_le 2
              norm_num at hsq; linarith
            have hku_ge : (k : ℝ) * (((r_lo : ℝ) / 10000) / L) ≤ (k : ℝ) * θ :=
              mul_le_mul_of_nonneg_left hθ_lo (Nat.cast_nonneg k)
            have hsq_mono : (3 / 16 : ℝ) * ((k : ℝ) * (((r_lo : ℝ) / 10000) / L)) ^ 2 ≤
                min ((3 / 16 : ℝ) * ((k : ℝ) * θ) ^ 2) (3 / 5) :=
              le_min (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hku_ge 2) (by norm_num)) hmin_eq
            have hs := sin_sq_half_ge_min (by positivity) (hθ_hi_N k (le_trans hk.2 hN1_le_N))
            have hrew : (3 / 16 : ℝ) * (((r_lo : ℝ) / 10000) / L) ^ 2 * (k : ℝ) ^ 2 =
                (3 / 16 : ℝ) * ((k : ℝ) * (((r_lo : ℝ) / 10000) / L)) ^ 2 := by ring
            rw [hrew]; exact le_trans hsq_mono hs
          have hsum_k2 : ((t_quad : ℝ) / 10000 * L) ^ 3 / 3 - ((t_quad : ℝ) / 10000 * L) ^ 2 / 2 -
              ((t_lo : ℝ) / 10000 * L) ^ 3 / 3 ≤ ∑ k ∈ Finset.Icc a N1, (k : ℝ) ^ 2 := by
            have ha_N1 : a ≤ N1 + 1 := by
              have h1 : (a : ℝ) ≤ (t_quad : ℝ) / 10000 * L :=
                le_trans ha_le (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by norm_num)) hL_pos.le)
              have : a ≤ N1 := Nat.le_floor h1
              omega
            have hsq := sum_sq_Icc_ge (a := a) (N := N1) (x := (t_quad : ℝ) / 10000 * L)
              (by positivity) (by linarith [Nat.lt_floor_add_one ((t_quad : ℝ) / 10000 * L)]) ha_N1
            have ha3 : (a : ℝ) ^ 3 ≤ ((t_lo : ℝ) / 10000 * L) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 3
            linarith
          have hvol_le : ((cd - pen1 : ℕ) : ℝ) / 10000 ≤
              ((t_quad : ℝ) / 10000) ^ 3 / 3 - ((t_lo : ℝ) / 10000) ^ 3 / 3 - ((t_quad : ℝ) / 10000) ^ 2 / (2 * L) := by
            have hcd : (cd : ℝ) ≤ ((t_quad : ℝ) ^ 3 - (t_lo : ℝ) ^ 3) / (3 * 10000 * 10000) := by
              have hle3 : t_lo * t_lo * t_lo ≤ t_quad * t_quad * t_quad :=
                Nat.mul_le_mul (Nat.mul_le_mul hlt.le hlt.le) hlt.le
              have h1 : (cd : ℝ) ≤ ((t_quad * t_quad * t_quad - t_lo * t_lo * t_lo : ℕ) : ℝ) / ((3 * 10000 * 10000 : ℕ) : ℝ) :=
                nat_div_le_real _ _
              rw [Nat.cast_sub hle3] at h1; push_cast at h1
              have hrew : ((t_quad : ℝ) * (t_quad : ℝ) * (t_quad : ℝ) - (t_lo : ℝ) * (t_lo : ℝ) * (t_lo : ℝ)) / (3 * 10000 * 10000) =
                  ((t_quad : ℝ) ^ 3 - (t_lo : ℝ) ^ 3) / (3 * 10000 * 10000) := by ring
              linarith
            have hpen : (t_quad : ℝ) ^ 2 / (2 * (L_lo_s : ℝ)) ≤ (pen1 : ℝ) := by
              have h1 := real_le_ceil_div (t_quad * t_quad) (2 * L_lo_s) (by omega)
              push_cast at h1; simpa [sq] using h1
            have hpenL : ((t_quad : ℝ) / 10000) ^ 2 / (2 * L) ≤ (pen1 : ℝ) / 10000 := by
              have hL1 : (t_quad : ℝ) ^ 2 / (2 * (L * 10000)) ≤ (t_quad : ℝ) ^ 2 / (2 * (L_lo_s : ℝ)) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
              have heq : ((t_quad : ℝ) / 10000) ^ 2 / (2 * L) = ((t_quad : ℝ) ^ 2 / (2 * (L * 10000))) / 10000 := by
                field_simp [hL_pos.ne']
              rw [heq]; linarith
            rw [Nat.cast_sub (by omega : pen1 ≤ cd)]
            have hcd_div : (cd : ℝ) / 10000 ≤ ((t_quad : ℝ) / 10000) ^ 3 / 3 - ((t_lo : ℝ) / 10000) ^ 3 / 3 := by
              have heq : (((t_quad : ℝ) ^ 3 - (t_lo : ℝ) ^ 3) / (3 * 10000 * 10000)) / 10000 =
                  ((t_quad : ℝ) / 10000) ^ 3 / 3 - ((t_lo : ℝ) / 10000) ^ 3 / 3 := by ring
              linarith
            linarith
          have hnum_le : (((3 * r_lo * r_lo * (cd - pen1)) / (16 * 10000 * 10000) : ℕ) : ℝ) / 10000 ≤
              (3 / 16 : ℝ) * ((r_lo : ℝ) / 10000) ^ 2 * (((cd - pen1 : ℕ) : ℝ) / 10000) := by
            have h1 := nat_div_le_real (3 * r_lo * r_lo * (cd - pen1)) (16 * 10000 * 10000)
            push_cast at h1
            calc _ ≤ (3 * (r_lo : ℝ) * (r_lo : ℝ) * ((cd - pen1 : ℕ) : ℝ) / (16 * 10000 * 10000)) / 10000 := by linarith
              _ = _ := by ring
          calc (((3 * r_lo * r_lo * (cd - pen1)) / (16 * 10000 * 10000) : ℕ) : ℝ) / 10000 * L
              ≤ ((3 / 16 : ℝ) * ((r_lo : ℝ) / 10000) ^ 2 * (((cd - pen1 : ℕ) : ℝ) / 10000)) * L :=
                mul_le_mul_of_nonneg_right hnum_le hL_pos.le
            _ ≤ ((3 / 16 : ℝ) * ((r_lo : ℝ) / 10000) ^ 2 *
                  (((t_quad : ℝ) / 10000) ^ 3 / 3 - ((t_lo : ℝ) / 10000) ^ 3 / 3 - ((t_quad : ℝ) / 10000) ^ 2 / (2 * L))) * L :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_le (by positivity)) hL_pos.le
            _ = (3 / 16 : ℝ) * (((r_lo : ℝ) / 10000) / L) ^ 2 *
                  (((t_quad : ℝ) / 10000 * L) ^ 3 / 3 - ((t_quad : ℝ) / 10000 * L) ^ 2 / 2 - ((t_lo : ℝ) / 10000 * L) ^ 3 / 3) := by
                field_simp [hL_pos.ne']; ring
            _ ≤ (3 / 16 : ℝ) * (((r_lo : ℝ) / 10000) / L) ^ 2 * ∑ k ∈ Finset.Icc a N1, (k : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hsum_k2 (by positivity)
            _ = ∑ k ∈ Finset.Icc a N1, (3 / 16 : ℝ) * (((r_lo : ℝ) / 10000) / L) ^ 2 * (k : ℝ) ^ 2 := by
                rw [Finset.mul_sum]
            _ ≤ ∑ k ∈ Finset.Icc a N1, Real.sin ((k : ℝ) * θ / 2) ^ 2 := Finset.sum_le_sum hpt
      · simp only [Nat.cast_zero, zero_div, zero_mul]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    -- Part 2 bound on `Icc (N2 + 1) N`
    have hpart2 : ((if t_start < t then
          (3 * (t - t_start - (10000 * 10000 + L_lo_s - 1) / L_lo_s)) / 5
        else 0 : ℕ) : ℝ) / 10000 * L ≤ ∑ k ∈ Finset.Icc (N2 + 1) N, Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
      split_ifs with hlt
      · set pen2 := (10000 * 10000 + L_lo_s - 1) / L_lo_s
        by_cases hdiff : t - t_start ≤ pen2
        · have hz : t - t_start - pen2 = 0 := by omega
          rw [hz, mul_zero, Nat.zero_div]; simp only [Nat.cast_zero, zero_div, zero_mul]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        · have hpt : ∀ k ∈ Finset.Icc (N2 + 1) N, (3 / 5 : ℝ) ≤ Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
            intro k hk; simp only [Finset.mem_Icc] at hk
            have hk_gt : (t2 : ℝ) / 10000 * L < (k : ℝ) := by
              have h1 : (t_start : ℝ) / 10000 * L < (N2 : ℝ) + 1 := Nat.lt_floor_add_one _
              have h2 : (t2 : ℝ) ≤ (t_start : ℝ) := by exact_mod_cast le_max_right t_lo t2
              have h3 : ((N2 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
              push_cast at h3; nlinarith
            have hku_ge : 17889 / 10000 ≤ (k : ℝ) * θ := by
              have h1 : (17889 * 10000 : ℝ) ≤ (t2 : ℝ) * (r_lo : ℝ) := by
                have ha := Nat.div_add_mod (17889 * 10000 + r_lo - 1) r_lo
                have hb := Nat.mod_lt (17889 * 10000 + r_lo - 1) hr_lo_pos
                have hn : 17889 * 10000 ≤ t2 * r_lo := by dsimp only [t2]; rw [mul_comm] at ha; omega
                exact_mod_cast hn
              calc (17889 / 10000 : ℝ) = (17889 * 10000 : ℝ) / (10000 * 10000) := by norm_num
                _ ≤ ((t2 : ℝ) * (r_lo : ℝ)) / (10000 * 10000) := by linarith
                _ = ((t2 : ℝ) / 10000 * L) * (((r_lo : ℝ) / 10000) / L) := by field_simp [hL_pos.ne']
                _ ≤ (k : ℝ) * (((r_lo : ℝ) / 10000) / L) := mul_le_mul_of_nonneg_right hk_gt.le (by positivity)
                _ ≤ (k : ℝ) * θ := mul_le_mul_of_nonneg_left hθ_lo (Nat.cast_nonneg k)
            have hmin_eq : (3 / 5 : ℝ) ≤ (3 / 16 : ℝ) * ((k : ℝ) * θ) ^ 2 := by
              have hsq := pow_le_pow_left₀ (by norm_num) hku_ge 2
              norm_num at hsq; linarith
            exact le_trans (le_min hmin_eq (le_refl _)) (sin_sq_half_ge_min (by positivity) (hθ_hi_N k hk.2))
          have hpen2 : 1 / L ≤ (pen2 : ℝ) / 10000 := by
            have h1 := real_le_ceil_div (10000 * 10000) L_lo_s hL_lo_pos
            push_cast at h1
            have h2 : (10000 : ℝ) / L ≤ (10000 * 10000 : ℝ) / (L_lo_s : ℝ) := by
              rw [div_le_div_iff₀ hL_pos (by positivity)]; linarith
            have h3 : 1 / L = ((10000 : ℝ) / L) / 10000 := by ring
            linarith
          have hcard : ((t - t_start - pen2 : ℕ) : ℝ) / 10000 * L ≤ ((N - N2 : ℕ) : ℝ) := by
            have hN_ge : (t : ℝ) / 10000 * L - 1 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one ((t : ℝ) / 10000 * L)]
            have hN2_le : (N2 : ℝ) ≤ (t_start : ℝ) / 10000 * L := Nat.floor_le (by positivity)
            have hN2_le_N : N2 ≤ N := Nat.floor_mono (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by norm_num)) hL_pos.le)
            rw [Nat.cast_sub hN2_le_N, Nat.cast_sub (by omega : pen2 ≤ t - t_start), Nat.cast_sub hlt.le]
            have h1 : (pen2 : ℝ) / 10000 * L ≥ 1 := by
              have := mul_le_mul_of_nonneg_right hpen2 hL_pos.le
              rwa [one_div_mul_cancel hL_pos.ne'] at this
            nlinarith
          have hdiv5 := nat_div_le_real (3 * (t - t_start - pen2)) 5
          push_cast at hdiv5
          calc (((3 * (t - t_start - pen2)) / 5 : ℕ) : ℝ) / 10000 * L
              ≤ (3 / 5 : ℝ) * (((t - t_start - pen2 : ℕ) : ℝ) / 10000 * L) := by
                have := mul_le_mul_of_nonneg_right hdiv5 (by positivity : 0 ≤ L / 10000)
                linarith
            _ ≤ (3 / 5 : ℝ) * ((N - N2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hcard (by norm_num)
            _ = ∑ _k ∈ Finset.Icc (N2 + 1) N, (3 / 5 : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show N + 1 - (N2 + 1) = N - N2 by omega]; ring
            _ ≤ ∑ k ∈ Finset.Icc (N2 + 1) N, Real.sin ((k : ℝ) * θ / 2) ^ 2 := Finset.sum_le_sum hpt
      · simp only [Nat.cast_zero, zero_div, zero_mul]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Nat.cast_add, add_div, add_mul]; linarith only [hpart1, hpart2, hsplit]

private lemma w2_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    2 * x / (1 + x ^ 2) ≤ 2 * y / (1 + y ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 2 * y * (1 + x ^ 2) - 2 * x * (1 + y ^ 2) = 2 * (y - x) * (1 - x * y) := by ring
  have h1 : 0 ≤ 1 - x * y := by nlinarith
  nlinarith

private lemma cDirCalc_sound {n j p_lo q_lo r_min_s n_over_L_s L_lo_s r_lo r_hi : ℕ} {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hL_lo_pos : 0 < L_lo_s) (hr_lo_pos : 0 < r_lo) (hr_hi_pos : 0 < r_hi)
    (hq_lo_pos : 0 < q_lo) (hr_min_pos : 0 < r_min_s)
    (hL_ge : (L_lo_s : ℝ) / 10000 ≤ LSaddle n r)
    (hr_ge : (r_min_s : ℝ) / 10000 ≤ r)
    (hy_lo : (p_lo : ℝ) / (q_lo : ℝ) ≤ r ^ n)
    (hn_L : (n_over_L_s : ℝ) / 10000 ≤ (n : ℝ) / LSaddle n r)
    (hθ_lo : ((r_lo : ℝ) / 10000) / LSaddle n r ≤ θ)
    (hθ_hi : θ ≤ ((r_hi : ℝ) / 10000) / LSaddle n r) :
    ((cDirCalc p_lo q_lo r_min_s n_over_L_s L_lo_s j r_lo r_hi : ℕ) : ℝ) / 10000 * LSaddle n r ≤
      ∑ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
        (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
  set L := LSaddle n r
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  unfold cDirCalc; dsimp only
  set a := 3 * j + 2
  set t_lo_0 := (a * 10000 * 10000 + L_lo_s - 1) / L_lo_s
  set t_cap1 := n_over_L_s - ((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s
  set t_cap2 := (44000 * 10000) / r_hi
  set t_hi_0 := min t_cap1 t_cap2
  split_ifs with hlt
  · set ts := abelNodes t_lo_0 t_hi_0
    set pts_n := ts.map fun ti => (ti, w2OfT p_lo q_lo r_min_s ti)
    set pts_r := pts_n.map fun p => (Nat.floor ((p.1 : ℝ) / 10000 * L), ((p.2 : ℕ) : ℝ) / 10000)
    have ha_le : (a : ℝ) ≤ (t_lo_0 : ℝ) / 10000 * L := by
      have h1 := real_le_ceil_div (a * 10000 * 10000) L_lo_s hL_lo_pos
      push_cast at h1
      have h2 : (a : ℝ) / L ≤ (t_lo_0 : ℝ) / 10000 := by
        have hL1 : (a : ℝ) * 10000 / L ≤ (a : ℝ) * 10000 * 10000 / (L_lo_s : ℝ) := by
          rw [div_le_div_iff₀ hL_pos (by positivity)]; nlinarith
        have hrew : (a : ℝ) / L = ((a : ℝ) * 10000 / L) / 10000 := by ring
        linarith
      exact (div_le_iff₀ hL_pos).mp h2
    have hlog_r : -Real.log r ≤ (1 - r) / r := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
      rw [Real.log_inv] at h1
      have h2 : r⁻¹ - 1 = (1 - r) / r := by field_simp [hr0.ne']
      linarith
    have hL_log : L * (-Real.log r) ≤ ((q_lo - p_lo : ℕ) : ℝ) / ((q_lo : ℝ) * ((r_min_s : ℝ) / 10000)) := by
      have hpq : p_lo ≤ q_lo := by
        have h1 : (p_lo : ℝ) / (q_lo : ℝ) ≤ 1 := le_trans hy_lo (pow_le_one₀ hr0.le hr1.le)
        have h2 : (p_lo : ℝ) ≤ (q_lo : ℝ) := (div_le_one (by positivity)).mp h1
        exact_mod_cast h2
      have h1mrn : 1 - r ^ n ≤ ((q_lo - p_lo : ℕ) : ℝ) / (q_lo : ℝ) := by
        rw [Nat.cast_sub hpq, sub_div, div_self (by positivity : (q_lo : ℝ) ≠ 0)]; linarith
      have h1 : L * (-Real.log r) ≤ (1 - r ^ n) / r := by
        have hL1 : L * (1 - r) = 1 - r ^ n := by unfold L LSaddle; exact div_mul_cancel₀ _ (by linarith)
        calc L * (-Real.log r) ≤ L * ((1 - r) / r) := mul_le_mul_of_nonneg_left hlog_r hL_pos.le
          _ = (L * (1 - r)) / r := by ring
          _ = (1 - r ^ n) / r := by rw [hL1]
      have h2 := le_trans h1 (div_le_div₀ (by positivity) h1mrn (by positivity) hr_ge)
      rwa [div_div] at h2
    have hti_bound : ∀ ti ∈ ts, ti ≤ t_hi_0 := by
      intro ti hti; simp only [ts, abelNodes, List.mem_map, List.mem_range] at hti
      obtain ⟨i, hi, rfl⟩ := hti
      have h1 : ((t_hi_0 - t_lo_0) * (i + 1)) / 12 ≤ t_hi_0 - t_lo_0 := by
        exact Nat.div_le_of_le_mul (by nlinarith)
      omega
    have hti_cap1 : ∀ ti ≤ t_hi_0, Nat.floor ((ti : ℝ) / 10000 * L) ≤ n - 3 * j - 1 := by
      intro ti hti
      have hle_c1 : ti ≤ t_cap1 := le_trans hti (min_le_left _ _)
      have h3j : ((3 * j + 1 : ℕ) : ℝ) ≤ (((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s : ℕ) / 10000 * L := by
        have h1 := real_le_ceil_div ((3 * j + 1) * 10000 * 10000) L_lo_s hL_lo_pos
        push_cast at h1
        have hL1 : ((3 * j + 1 : ℕ) : ℝ) * 10000 / L ≤ ((3 * j + 1 : ℕ) : ℝ) * 10000 * 10000 / (L_lo_s : ℝ) := by
          rw [div_le_div_iff₀ hL_pos (by positivity)]; nlinarith
        have hrew : ((3 * j + 1 : ℕ) : ℝ) / L = (((3 * j + 1 : ℕ) : ℝ) * 10000 / L) / 10000 := by ring
        have hdiv : ((3 * j + 1 : ℕ) : ℝ) / L ≤ (((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s : ℕ) / 10000 := by
          push_cast at hL1 hrew ⊢; linarith
        exact (div_le_iff₀ hL_pos).mp hdiv
      have hsub_nat : ((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s ≤ n_over_L_s := by
        by_contra hc; push Not at hc
        have htc : t_cap1 = 0 := by dsimp only [t_cap1]; omega
        have hth : t_hi_0 = 0 := by dsimp only [t_hi_0]; rw [htc]; exact Nat.zero_min _
        exact Nat.not_lt_zero t_lo_0 (hth ▸ hlt)
      have hn_ge : (n_over_L_s : ℝ) / 10000 * L ≤ (n : ℝ) := (le_div_iff₀ hL_pos).mp hn_L
      have hti_le : (ti : ℝ) / 10000 * L + ((3 * j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hti_r : (ti : ℝ) + ((((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s : ℕ) : ℝ) ≤ (n_over_L_s : ℝ) := by
          have : ti + ((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s ≤ n_over_L_s := by dsimp only [t_cap1] at hle_c1; omega
          exact_mod_cast this
        nlinarith
      have hfloor_lt : Nat.floor ((ti : ℝ) / 10000 * L) + (3 * j + 1) ≤ n := by
        have h1 : (Nat.floor ((ti : ℝ) / 10000 * L) : ℝ) ≤ (ti : ℝ) / 10000 * L := Nat.floor_le (by positivity)
        have h2 : ((Nat.floor ((ti : ℝ) / 10000 * L) + (3 * j + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
          push_cast at hti_le ⊢; linarith
        exact_mod_cast h2
      have hge1 : 3 * j + 1 < n := by
        by_cases h0 : Nat.floor ((ti : ℝ) / 10000 * L) = 0
        · have h1 : (a : ℝ) < (t_hi_0 : ℝ) / 10000 * L := by
            have : (t_lo_0 : ℝ) < (t_hi_0 : ℝ) := by exact_mod_cast hlt
            nlinarith
          have hhi_r : (t_hi_0 : ℝ) + ((((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s : ℕ) : ℝ) ≤ (n_over_L_s : ℝ) := by
            have : t_hi_0 + ((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s ≤ n_over_L_s := by
              have := min_le_left t_cap1 t_cap2; dsimp only [t_hi_0, t_cap1] at *; omega
            exact_mod_cast this
          have hlt_n : ((3 * j + 2 : ℕ) : ℝ) + ((3 * j + 1 : ℕ) : ℝ) < (n : ℝ) := by dsimp only [a] at h1; nlinarith
          have : 3 * j + 2 + (3 * j + 1) < n := by exact_mod_cast (by push_cast at hlt_n ⊢; linarith : ((3 * j + 2 + (3 * j + 1) : ℕ) : ℝ) < (n : ℝ))
          omega
        · omega
      omega
    have hti_cap2 : ∀ ti ≤ t_hi_0, ∀ k ≤ Nat.floor ((ti : ℝ) / 10000 * L), (k : ℝ) * θ ≤ 44 / 10 := by
      intro ti hti k hk
      have hle_c2 : ti ≤ t_cap2 := le_trans hti (min_le_right _ _)
      have htr : (ti : ℝ) * (r_hi : ℝ) ≤ 44000 * 10000 := by
        have h1 : t_cap2 * r_hi ≤ 44000 * 10000 := by dsimp only [t_cap2]; rw [mul_comm]; exact Nat.mul_div_le _ _
        have h2 : ti * r_hi ≤ 44000 * 10000 := le_trans (Nat.mul_le_mul_right r_hi hle_c2) h1
        exact_mod_cast h2
      have hk_r : (k : ℝ) ≤ (ti : ℝ) / 10000 * L := le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
      calc (k : ℝ) * θ ≤ ((ti : ℝ) / 10000 * L) * (((r_hi : ℝ) / 10000) / L) :=
            mul_le_mul hk_r hθ_hi (le_trans (by positivity) hθ_lo) (by positivity)
        _ = ((ti : ℝ) * (r_hi : ℝ)) / (10000 * 10000) := by field_simp [hL_pos.ne']
        _ ≤ (44000 * 10000 : ℝ) / (10000 * 10000) := by linarith
        _ = 44 / 10 := by norm_num
    have hw2_le : ∀ ti : ℕ, ∀ k ≤ Nat.floor ((ti : ℝ) / 10000 * L),
        ((w2OfT p_lo q_lo r_min_s ti : ℕ) : ℝ) / 10000 ≤ 2 * r ^ k / (1 + r ^ (2 * k)) := by
      intro ti k hk
      unfold w2OfT; dsimp only
      set arg_ub := (ti * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s)
      set x_lb := expNegLb arg_ub
      have hx_le_rk : ((x_lb : ℕ) : ℝ) / 10000 ≤ r ^ k := by
        have harg : (k : ℝ) * (-Real.log r) ≤ (arg_ub : ℝ) / 10000 := by
          have hk_r : (k : ℝ) ≤ (ti : ℝ) / 10000 * L := le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
          have h1 : (k : ℝ) * (-Real.log r) ≤ ((ti : ℝ) / 10000) * (L * (-Real.log r)) := by
            have hlog_nn : 0 ≤ -Real.log r := by linarith [Real.log_neg hr0 hr1]
            nlinarith
          have h2 := mul_le_mul_of_nonneg_left hL_log (by positivity : 0 ≤ (ti : ℝ) / 10000)
          have hceil := real_le_ceil_div (ti * (q_lo - p_lo) * 10000) (q_lo * r_min_s) (Nat.mul_pos hq_lo_pos hr_min_pos)
          push_cast at hceil
          have hrew : ((ti : ℝ) / 10000) * (((q_lo - p_lo : ℕ) : ℝ) / ((q_lo : ℝ) * ((r_min_s : ℝ) / 10000))) =
              (((ti : ℝ) * ((q_lo - p_lo : ℕ) : ℝ) * 10000) / ((q_lo : ℝ) * (r_min_s : ℝ))) / 10000 := by
            have hq_ne : (q_lo : ℝ) ≠ 0 := by positivity
            have hr_ne : (r_min_s : ℝ) ≠ 0 := by positivity
            field_simp [hq_ne, hr_ne]
          linarith
        have hexp_rk : Real.exp (-((arg_ub : ℝ) / 10000)) ≤ r ^ k := by
          have hrk : r ^ k = Real.exp (-((k : ℝ) * (-Real.log r))) := by
            rw [show -((k : ℝ) * (-Real.log r)) = (k : ℝ) * Real.log r by ring, Real.exp_nat_mul, Real.exp_log hr0]
          rw [hrk]; exact Real.exp_le_exp.mpr (by linarith)
        exact le_trans (expNegLb_sound arg_ub) hexp_rk
      have hdiv_le : (((2 * x_lb * 10000 * 10000) / (10000 * 10000 + x_lb * x_lb) : ℕ) : ℝ) / 10000 ≤
          2 * (((x_lb : ℕ) : ℝ) / 10000) / (1 + (((x_lb : ℕ) : ℝ) / 10000) ^ 2) := by
        have h1 := nat_div_le_real (2 * x_lb * 10000 * 10000) (10000 * 10000 + x_lb * x_lb)
        push_cast at h1
        have hden : (0 : ℝ) < 10000 * 10000 + (x_lb : ℝ) * (x_lb : ℝ) := by positivity
        have hrew : (2 * (x_lb : ℝ) * 10000 * 10000 / (10000 * 10000 + (x_lb : ℝ) * (x_lb : ℝ))) / 10000 =
            2 * ((x_lb : ℝ) / 10000) / (1 + ((x_lb : ℝ) / 10000) ^ 2) := by field_simp [hden.ne']; try ring
        linarith
      have hr2k : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hr2k]
      exact le_trans hdiv_le (w2_mono (by positivity) hx_le_rk (pow_le_one₀ hr0.le hr1.le))
    -- Chain property of `abelNodes`
    have hch_ts : ts.IsChain (fun t1 t2 => t1 ≤ t2) := by
      have hmap : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ i j, i ≤ j → f i ≤ f j) →
          ((List.range m).map f).IsChain (fun x y => x ≤ y) := by
        intro m f hf
        rw [List.isChain_iff_getElem]
        intro i hi
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range]
        exact hf i (i + 1) (by omega)
      exact hmap 12 _ fun i j hij => Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) _
    have hch_pts_r : pts_r.IsChain (fun p q => p.1 ≤ q.1) := by
      have hcomp : pts_r = ts.map (fun (ti : ℕ) => (Nat.floor ((ti : ℝ) / 10000 * L), ((w2OfT p_lo q_lo r_min_s ti : ℕ) : ℝ) / 10000)) := by
        dsimp only [pts_r, pts_n]; rw [List.map_map]; rfl
      rw [hcomp, List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have h1 : ts[i] ≤ ts[i + 1] := List.isChain_iff_getElem.mp hch_ts i hi
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast h1) (by norm_num)) hL_pos.le)
    -- Connect `abelCalcGo` to `abelSum`
    have hcalc_le : ((abelCalcGo t_lo_0 r_lo L_lo_s pts_n : ℕ) : ℝ) / 10000 * L ≤
        abelSum a (fun k => Real.sin ((k : ℝ) * θ / 2) ^ 2) pts_r := by
      have hgen : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 ≤ t_hi_0) → l.IsChain (fun p q => q.2 ≤ p.2) →
          ((abelCalcGo t_lo_0 r_lo L_lo_s l : ℕ) : ℝ) / 10000 * L ≤
          abelSum a (fun k => Real.sin ((k : ℝ) * θ / 2) ^ 2)
            (l.map fun p => (Nat.floor ((p.1 : ℝ) / 10000 * L), ((p.2 : ℕ) : ℝ) / 10000)) := by
        intro l
        induction l with
        | nil => intro _ _; simp [abelCalcGo, abelSum]
        | cons p rest ih =>
          cases rest with
          | nil =>
            intro hle_l _
            simp only [abelCalcGo, abelSum, List.map_cons, List.map_nil]
            have hF := FDivLLb_sound (a := a) (t := p.1) (t_lo := t_lo_0) (r_lo := r_lo) (L_lo_s := L_lo_s)
              hr_lo_pos hL_lo_pos hL_ge ha_le hθ_lo (hti_cap2 p.1 (hle_l p (by simp)))
            have hdiv := nat_div_le_real (p.2 * FDivLLb p.1 t_lo_0 r_lo L_lo_s) 10000
            push_cast at hdiv
            calc (((p.2 * FDivLLb p.1 t_lo_0 r_lo L_lo_s) / 10000 : ℕ) : ℝ) / 10000 * L
                ≤ ((p.2 : ℝ) / 10000) * (((FDivLLb p.1 t_lo_0 r_lo L_lo_s : ℕ) : ℝ) / 10000 * L) := by
                  have := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ L / 10000); linarith
              _ ≤ ((p.2 : ℝ) / 10000) * ∑ k ∈ Finset.Icc a (Nat.floor ((p.1 : ℝ) / 10000 * L)), Real.sin ((k : ℝ) * θ / 2) ^ 2 :=
                  mul_le_mul_of_nonneg_left hF (by positivity)
          | cons p2 rest2 =>
            intro hle_l hch_w
            have hih := ih (fun q hq => hle_l q (List.mem_cons_of_mem p hq)) (List.isChain_cons_cons.mp hch_w).2
            simp only [abelCalcGo, abelSum, List.map_cons] at hih ⊢
            have hF := FDivLLb_sound (a := a) (t := p.1) (t_lo := t_lo_0) (r_lo := r_lo) (L_lo_s := L_lo_s)
              hr_lo_pos hL_lo_pos hL_ge ha_le hθ_lo (hti_cap2 p.1 (hle_l p (by simp)))
            have hdiv := nat_div_le_real ((p.2 - p2.2) * FDivLLb p.1 t_lo_0 r_lo L_lo_s) 10000
            push_cast at hdiv
            have hw21 : p2.2 ≤ p.2 := (List.isChain_cons_cons.mp hch_w).1
            have hterm1 : ((((p.2 - p2.2) * FDivLLb p.1 t_lo_0 r_lo L_lo_s) / 10000 : ℕ) : ℝ) / 10000 * L ≤
                ((p.2 : ℝ) / 10000 - (p2.2 : ℝ) / 10000) * ∑ k ∈ Finset.Icc a (Nat.floor ((p.1 : ℝ) / 10000 * L)), Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
              have hsub : ((p.2 - p2.2 : ℕ) : ℝ) / 10000 = (p.2 : ℝ) / 10000 - (p2.2 : ℝ) / 10000 := by
                rw [Nat.cast_sub hw21]; ring
              calc ((((p.2 - p2.2) * FDivLLb p.1 t_lo_0 r_lo L_lo_s) / 10000 : ℕ) : ℝ) / 10000 * L
                  ≤ (((p.2 - p2.2 : ℕ) : ℝ) / 10000) * (((FDivLLb p.1 t_lo_0 r_lo L_lo_s : ℕ) : ℝ) / 10000 * L) := by
                    have := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ L / 10000); linarith
                _ = ((p.2 : ℝ) / 10000 - (p2.2 : ℝ) / 10000) * (((FDivLLb p.1 t_lo_0 r_lo L_lo_s : ℕ) : ℝ) / 10000 * L) := by rw [hsub]
                _ ≤ ((p.2 : ℝ) / 10000 - (p2.2 : ℝ) / 10000) * ∑ k ∈ Finset.Icc a (Nat.floor ((p.1 : ℝ) / 10000 * L)), Real.sin ((k : ℝ) * θ / 2) ^ 2 :=
                    mul_le_mul_of_nonneg_left hF (by rw [← hsub]; positivity)
            push_cast; linarith
      have hch_pts_n : pts_n.IsChain (fun p q => q.2 ≤ p.2) := by
        rw [show pts_n = ts.map (fun ti => (ti, w2OfT p_lo q_lo r_min_s ti)) from rfl, List.isChain_iff_getElem]
        intro i hi; simp only [List.length_map] at hi; simp only [List.getElem_map]
        exact w2OfT_anti p_lo q_lo r_min_s (List.isChain_iff_getElem.mp hch_ts i hi)
      exact hgen pts_n (fun p hp => by
        simp only [pts_n, List.mem_map] at hp; obtain ⟨ti, hti, rfl⟩ := hp; exact hti_bound ti hti) hch_pts_n
    exact le_trans hcalc_le (abelSum_le (fun _ => by positivity) (fun _ => sq_nonneg _) pts_r
      (fun p hp => by
        simp only [pts_r, pts_n, List.mem_map] at hp
        obtain ⟨_, ⟨ti, hti, rfl⟩, rfl⟩ := hp
        exact hti_cap1 ti (hti_bound ti hti))
      (fun p hp k hk => by
        simp only [pts_r, pts_n, List.mem_map] at hp
        obtain ⟨_, ⟨ti, hti, rfl⟩, rfl⟩ := hp
        exact hw2_le ti k (Finset.mem_Icc.mp hk).2)
      hch_pts_r)
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity


private lemma cCsCalc_sound {n j r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo : ℕ} {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hL_ge : 206 / 10 ≤ LSaddle n r)
    (hr_lo_le : (r_lo : ℝ) / 10000 ≤ 12)
    (hθ_lo : ((r_lo : ℝ) / 10000) / LSaddle n r ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hr_ge : (r_min_s : ℝ) / 10000 ≤ r)
    (hom_le : (om_lo_s : ℝ) / 10000 ≤ 1 - r ^ n)
    (hra_le : (ra_fac_s : ℝ) / 10000 ≤ r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2))))
    (hrb_ge : r ^ (n - 3 * j - 1 + 1 - (3 * j + 2)) ≤ (rb_max_s : ℝ) / 10000)
    (hrat_le : (ratio_b_n_s : ℝ) / 10000 ≤ (1 - r ^ (n - 3 * j - 1 + 1 - (3 * j + 2))) / (1 - r ^ n)) :
    ((cCsCalc r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo : ℕ) : ℝ) / 10000 * LSaddle n r ≤
      ∑ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
        (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
  set L := LSaddle n r
  have hL_pos : 0 < L := by linarith
  have h1mr : 0 < 1 - r := by linarith
  have h1mrn : 0 < 1 - r ^ n := by
    have : 0 < L * (1 - r) := mul_pos hL_pos h1mr
    have hL1 : L * (1 - r) = 1 - r ^ n := by unfold L LSaddle; exact div_mul_cancel₀ _ h1mr.ne'
    linarith
  unfold cCsCalc; dsimp only
  set term_sin := (121 * r_min_s * r_lo * r_lo) / (144 * 10000)
  set den_lb := isqrtFloor (om_lo_s * om_lo_s + term_sin)
  split_ifs with hden_pos
  · set sub_cs := ((10000 + rb_max_s) * 10000 + den_lb - 1) / den_lb
    by_cases hs0 : ratio_b_n_s ≤ sub_cs
    · have hz : ratio_b_n_s - sub_cs = 0 := by omega
      rw [hz, mul_zero, Nat.zero_div]; simp only [Nat.cast_zero, zero_div, zero_mul]
      exact Finset.sum_nonneg fun _ _ => by positivity
    · set m := n - 3 * j - 1 + 1 - (3 * j + 2)
      have hq_lb : (den_lb : ℝ) / 10000 ≤ L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
        have hsin := sin_half_ge_of_ge hL_ge (by positivity) hr_lo_le hθ_lo hθ_hi
        have hLsin : (11 / 24 : ℝ) * ((r_lo : ℝ) / 10000) ≤ L * Real.sin (θ / 2) := by
          have := mul_le_mul_of_nonneg_left hsin hL_pos.le
          have hrew : L * ((11 / 24 : ℝ) * ((r_lo : ℝ) / 10000 / L)) = (11 / 24 : ℝ) * ((r_lo : ℝ) / 10000) := by
            field_simp [hL_pos.ne']
          linarith
        have hsq_eq : (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) ^ 2 =
            (1 - r ^ n) ^ 2 + 4 * r * (L * Real.sin (θ / 2)) ^ 2 := by
          rw [mul_pow, norm_one_sub_q_sq r θ]
          have hL1 : L * (1 - r) = 1 - r ^ n := by unfold L LSaddle; exact div_mul_cancel₀ _ h1mr.ne'
          calc L ^ 2 * ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)
              = (L * (1 - r)) ^ 2 + 4 * r * (L * Real.sin (θ / 2)) ^ 2 := by ring
            _ = _ := by rw [hL1]
        have hts_le : (term_sin : ℝ) / (10000 * 10000) ≤ 4 * r * (L * Real.sin (θ / 2)) ^ 2 := by
          have h1 := nat_div_le_real (121 * r_min_s * r_lo * r_lo) (144 * 10000)
          push_cast at h1
          have h2 : 4 * ((r_min_s : ℝ) / 10000) * ((11 / 24 : ℝ) * ((r_lo : ℝ) / 10000)) ^ 2 ≤
              4 * r * (L * Real.sin (θ / 2)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_ge (by norm_num))
              (pow_le_pow_left₀ (by positivity) hLsin 2) (by positivity) (by positivity)
          have hrew : (121 * (r_min_s : ℝ) * (r_lo : ℝ) * (r_lo : ℝ) / (144 * 10000)) / (10000 * 10000) =
              4 * ((r_min_s : ℝ) / 10000) * ((11 / 24 : ℝ) * ((r_lo : ℝ) / 10000)) ^ 2 := by ring
          linarith
        have hom_sq : ((om_lo_s : ℝ) / 10000) ^ 2 ≤ (1 - r ^ n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hom_le 2
        have hden_sq : ((den_lb : ℝ) / 10000) ^ 2 ≤ (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) ^ 2 := by
          have h1 : (den_lb : ℝ) ^ 2 ≤ ((om_lo_s * om_lo_s + term_sin : ℕ) : ℝ) := by
            have : den_lb * den_lb ≤ om_lo_s * om_lo_s + term_sin := isqrtFloor_sq_le _
            have hr : (den_lb : ℝ) * (den_lb : ℝ) ≤ ((om_lo_s * om_lo_s + term_sin : ℕ) : ℝ) := by exact_mod_cast this
            linarith [sq (den_lb : ℝ)]
          push_cast at h1
          rw [hsq_eq, div_pow]
          have hrew : ((om_lo_s : ℝ) * (om_lo_s : ℝ) + (term_sin : ℝ)) / 10000 ^ 2 =
              ((om_lo_s : ℝ) / 10000) ^ 2 + (term_sin : ℝ) / (10000 * 10000) := by ring
          linarith
        nlinarith only [hden_sq, show 0 ≤ (den_lb : ℝ) / 10000 by positivity,
          mul_nonneg hL_pos.le (norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))]
      have hsub_ge : (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) ≤
          (sub_cs : ℝ) / 10000 := by
        have h1 : (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) ≤
            ((10000 + rb_max_s : ℕ) : ℝ) / 10000 / ((den_lb : ℝ) / 10000) := by
          apply div_le_div₀ (by positivity) _ (by positivity) hq_lb
          push_cast; linarith
        have hceil := real_le_ceil_div ((10000 + rb_max_s) * 10000) den_lb hden_pos
        push_cast at hceil
        have hrew : ((10000 + (rb_max_s : ℝ)) / 10000) / ((den_lb : ℝ) / 10000) =
            (((10000 + (rb_max_s : ℝ)) * 10000) / (den_lb : ℝ)) / 10000 := by field_simp [(by positivity : (den_lb : ℝ) ≠ 0)]
        push_cast at h1; linarith
      have hs_le : ((ratio_b_n_s - sub_cs : ℕ) : ℝ) / 10000 ≤
          (1 - r ^ m) / (1 - r ^ n) - (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) := by
        rw [Nat.cast_sub (by omega : sub_cs ≤ ratio_b_n_s)]; linarith
      have hdiv := nat_div_le_real (ra_fac_s * (ratio_b_n_s - sub_cs)) 10000
      push_cast at hdiv
      have hprod_le : (((ra_fac_s * (ratio_b_n_s - sub_cs)) / 10000 : ℕ) : ℝ) / 10000 ≤
          (r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2)))) *
            ((1 - r ^ m) / (1 - r ^ n) - (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖)) := by
        calc _ ≤ ((ra_fac_s : ℝ) / 10000) * (((ratio_b_n_s - sub_cs : ℕ) : ℝ) / 10000) := by linarith
          _ ≤ (r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2)))) *
                ((1 - r ^ m) / (1 - r ^ n) - (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖)) :=
              mul_le_mul hra_le hs_le (by positivity) (by positivity)
      have hmul_L := mul_le_mul_of_nonneg_right hprod_le hL_pos.le
      have hrew_L : (r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2)))) *
            ((1 - r ^ m) / (1 - r ^ n) - (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖)) * L =
          (r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2)))) *
            ((1 - r ^ m) / (1 - r) - (1 + r ^ m) / ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) := by
        have hL1 : L / (1 - r ^ n) = 1 / (1 - r) := by
          unfold L LSaddle; field_simp [h1mr.ne', h1mrn.ne']
        have hq_ne : ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≠ 0 := by
          have : 0 < L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := lt_of_lt_of_le (by positivity) hq_lb
          intro h0; rw [h0, mul_zero] at this; linarith
        calc _ = (r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2)))) *
              ((1 - r ^ m) * (L / (1 - r ^ n)) - (1 + r ^ m) * (L / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖))) := by ring
          _ = _ := by rw [hL1]; field_simp [hL_pos.ne', hq_ne]
      rw [hrew_L] at hmul_L
      exact le_trans hmul_L (sum_r_pow_sin_sq_ge hr0 hr1 θ)
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity

private lemma binContrib_sound {L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s r_lo r_hi c_bin : ℕ} {L : ℝ}
    (hL_lo_pos : 0 < L_lo_s) (hr_le : r_lo ≤ r_hi)
    (hsqL_lo : sqL_lo = isqrtCeil (L_lo_s * 10000)) (hsqL_hi : sqL_hi = isqrtCeil (L_hi_s * 10000))
    (hL_lo : (L_lo_s : ℝ) / 10000 ≤ L) (hL_hi : L ≤ (L_hi_s : ℝ) / 10000) :
    ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) *
      (2 * (((r_hi : ℝ) / 10000 - (r_lo : ℝ) / 10000) / L) * Real.exp (-((c_bin : ℝ) / 10000 * L))) ≤
      ((binContrib L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s r_lo r_hi c_bin : ℕ) : ℝ) / 10000 := by
  subst hsqL_lo hsqL_hi
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  have hcancel : ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) *
      (2 * (((r_hi : ℝ) / 10000 - (r_lo : ℝ) / 10000) / L) * Real.exp (-((c_bin : ℝ) / 10000 * L))) =
      ((sqrt_fac_s : ℝ) / 10000) * 2 * (((r_hi - r_lo : ℕ) : ℝ) / 10000) *
        (Real.sqrt L * Real.exp (-((c_bin : ℝ) / 10000 * L))) := by
    rw [Nat.cast_sub hr_le]; field_simp [hL_pos.ne']
  rw [hcancel]
  have hpk := sqrt_mul_exp_peak_le (by positivity : (0 : ℝ) < (L_lo_s : ℝ) / 10000) hL_lo hL_hi (by positivity : (0 : ℝ) ≤ (c_bin : ℝ) / 10000)
  unfold binContrib; dsimp only
  have hcond1 : (50000000 ≤ c_bin * L_lo_s) ↔ (1 / 2 ≤ ((c_bin : ℝ) / 10000) * ((L_lo_s : ℝ) / 10000)) := by
    constructor
    · intro h; have : (50000000 : ℝ) ≤ (c_bin : ℝ) * (L_lo_s : ℝ) := by exact_mod_cast h
      linarith
    · intro h; have : (50000000 : ℝ) ≤ (c_bin : ℝ) * (L_lo_s : ℝ) := by linarith
      exact_mod_cast this
  have hcond2 : (c_bin * L_hi_s ≤ 50000000) ↔ (((c_bin : ℝ) / 10000) * ((L_hi_s : ℝ) / 10000) ≤ 1 / 2) := by
    constructor
    · intro h; have : (c_bin : ℝ) * (L_hi_s : ℝ) ≤ 50000000 := by exact_mod_cast h
      linarith
    · intro h; have : (c_bin : ℝ) * (L_hi_s : ℝ) ≤ 50000000 := by linarith
      exact_mod_cast this
  have hfinish : ∀ (sqL_ub den_e : ℕ), 0 < den_e →
      Real.sqrt L * Real.exp (-((c_bin : ℝ) / 10000 * L)) ≤ ((sqL_ub : ℝ) / 10000) / ((den_e : ℝ) / 10000) →
      ((sqrt_fac_s : ℝ) / 10000) * 2 * (((r_hi - r_lo : ℕ) : ℝ) / 10000) *
        (Real.sqrt L * Real.exp (-((c_bin : ℝ) / 10000 * L))) ≤
      (((sqrt_fac_s * 2 * (r_hi - r_lo) * sqL_ub + 10000 * den_e - 1) / (10000 * den_e) : ℕ) : ℝ) / 10000 := by
    intro sqL_ub den_e hde hle_pk
    have hceil := real_le_ceil_div (sqrt_fac_s * 2 * (r_hi - r_lo) * sqL_ub) (10000 * den_e) (by positivity)
    push_cast at hceil
    calc _ ≤ ((sqrt_fac_s : ℝ) / 10000) * 2 * (((r_hi - r_lo : ℕ) : ℝ) / 10000) * (((sqL_ub : ℝ) / 10000) / ((den_e : ℝ) / 10000)) :=
          mul_le_mul_of_nonneg_left hle_pk (by positivity)
      _ = ((sqrt_fac_s : ℝ) * 2 * ((r_hi - r_lo : ℕ) : ℝ) * (sqL_ub : ℝ) / (10000 * (den_e : ℝ))) / 10000 := by
          field_simp [(by positivity : (den_e : ℝ) ≠ 0)]
      _ ≤ _ := by linarith
  by_cases h1 : 50000000 ≤ c_bin * L_lo_s
  · rw [if_pos h1]
    rw [if_pos (hcond1.mp h1)] at hpk
    apply hfinish _ _ (expPosLb_pos _)
    refine le_trans hpk (div_le_div₀ (by positivity) ?_ (div_pos (by exact_mod_cast expPosLb_pos _) (by norm_num)) ?_)
    · have hs := sqrt_le_isqrtCeil (L_lo_s * 10000) (x := (L_lo_s : ℝ) * 10000) (by positivity) (by push_cast; exact le_refl _)
      have heq : Real.sqrt ((L_lo_s : ℝ) / 10000) = Real.sqrt ((L_lo_s : ℝ) * 10000) / 10000 := by
        rw [show (L_lo_s : ℝ) / 10000 = ((L_lo_s : ℝ) * 10000) / (10000 ^ 2) by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
      rw [heq]; linarith
    · refine le_trans (expPosLb_sound _) (Real.exp_le_exp.mpr ?_)
      have hdiv := nat_div_le_real (c_bin * L_lo_s) 10000; push_cast at hdiv; linarith
  · rw [if_neg h1]
    rw [if_neg (mt hcond1.mpr h1)] at hpk
    by_cases h2 : c_bin * L_hi_s ≤ 50000000
    · rw [if_pos h2]
      rw [if_pos (hcond2.mp h2)] at hpk
      apply hfinish _ _ (expPosLb_pos _)
      refine le_trans hpk (div_le_div₀ (by positivity) ?_ (div_pos (by exact_mod_cast expPosLb_pos _) (by norm_num)) ?_)
      · have hs := sqrt_le_isqrtCeil (L_hi_s * 10000) (x := (L_hi_s : ℝ) * 10000) (by positivity) (by push_cast; exact le_refl _)
        have heq : Real.sqrt ((L_hi_s : ℝ) / 10000) = Real.sqrt ((L_hi_s : ℝ) * 10000) / 10000 := by
          rw [show (L_hi_s : ℝ) / 10000 = ((L_hi_s : ℝ) * 10000) / (10000 ^ 2) by ring,
            Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
        rw [heq]; linarith
      · refine le_trans (expPosLb_sound _) (Real.exp_le_exp.mpr ?_)
        have hdiv := nat_div_le_real (c_bin * L_hi_s) 10000; push_cast at hdiv; linarith
    · rw [if_neg h2]
      rw [if_neg (mt hcond2.mpr h2)] at hpk
      have hc_pos : 0 < c_bin := by
        by_contra h0; push Not at h0; have : c_bin = 0 := by omega
        subst this; simp at h2
      apply hfinish _ _ (by norm_num)
      refine le_trans hpk (div_le_div_of_nonneg_right ?_ (by norm_num))
      set L_pk_ub := (100000000 + 2 * c_bin - 1) / (2 * c_bin)
      have hpk_le : 1 / (2 * ((c_bin : ℝ) / 10000)) ≤ (L_pk_ub : ℝ) / 10000 := by
        have hceil := real_le_ceil_div 100000000 (2 * c_bin) (by omega)
        push_cast at hceil
        have hrew : 1 / (2 * ((c_bin : ℝ) / 10000)) = (100000000 / (2 * (c_bin : ℝ))) / 10000 := by
          field_simp [(by positivity : (c_bin : ℝ) ≠ 0)]; try ring
        linarith
      have h1 : Real.sqrt (1 / (2 * ((c_bin : ℝ) / 10000))) ≤ Real.sqrt ((L_pk_ub : ℝ) / 10000) :=
        Real.sqrt_le_sqrt hpk_le
      have hs := sqrt_le_isqrtCeil (L_pk_ub * 10000) (x := (L_pk_ub : ℝ) * 10000) (by positivity) (by push_cast; exact le_refl _)
      have heq : Real.sqrt ((L_pk_ub : ℝ) / 10000) = Real.sqrt ((L_pk_ub : ℝ) * 10000) / 10000 := by
        rw [show (L_pk_ub : ℝ) / 10000 = ((L_pk_ub : ℝ) * 10000) / (10000 ^ 2) by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
      linarith

private lemma tailContrib_sound {L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s c_tail : ℕ} {L : ℝ}
    (hL_lo_pos : 0 < L_lo_s)
    (hsqL_lo : sqL_lo = isqrtCeil (L_lo_s * 10000)) (hsqL_hi : sqL_hi = isqrtCeil (L_hi_s * 10000))
    (hL_lo : (L_lo_s : ℝ) / 10000 ≤ L) (hL_hi : L ≤ (L_hi_s : ℝ) / 10000) :
    ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) * (2 * Real.pi * Real.exp (-((c_tail : ℝ) / 10000 * L))) ≤
      ((tailContrib L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s c_tail : ℕ) : ℝ) / 10000 := by
  subst hsqL_lo hsqL_hi
  have hpi : 2 * Real.pi ≤ 62832 / 10000 := by linarith [Real.pi_lt_d4]
  have hpk := L32_mul_exp_peak_le (by positivity : (0 : ℝ) < (L_lo_s : ℝ) / 10000) hL_lo hL_hi (by positivity : (0 : ℝ) ≤ (c_tail : ℝ) / 10000)
  unfold tailContrib; dsimp only
  have hcond1 : (150000000 ≤ c_tail * L_lo_s) ↔ (3 / 2 ≤ ((c_tail : ℝ) / 10000) * ((L_lo_s : ℝ) / 10000)) := by
    constructor
    · intro h; have : (150000000 : ℝ) ≤ (c_tail : ℝ) * (L_lo_s : ℝ) := by exact_mod_cast h
      linarith
    · intro h; have : (150000000 : ℝ) ≤ (c_tail : ℝ) * (L_lo_s : ℝ) := by linarith
      exact_mod_cast this
  have hcond2 : (c_tail * L_hi_s ≤ 150000000) ↔ (((c_tail : ℝ) / 10000) * ((L_hi_s : ℝ) / 10000) ≤ 3 / 2) := by
    constructor
    · intro h; have : (c_tail : ℝ) * (L_hi_s : ℝ) ≤ 150000000 := by exact_mod_cast h
      linarith
    · intro h; have : (c_tail : ℝ) * (L_hi_s : ℝ) ≤ 150000000 := by linarith
      exact_mod_cast this
  have hL32_ub : ∀ X : ℕ, ((X : ℝ) / 10000) * Real.sqrt ((X : ℝ) / 10000) ≤
      (((X * isqrtCeil (X * 10000) + 9999) / 10000 : ℕ) : ℝ) / 10000 := by
    intro X
    have hs := sqrt_le_isqrtCeil (X * 10000) (x := (X : ℝ) * 10000) (by positivity) (by push_cast; exact le_refl _)
    have heq : Real.sqrt ((X : ℝ) / 10000) = Real.sqrt ((X : ℝ) * 10000) / 10000 := by
      rw [show (X : ℝ) / 10000 = ((X : ℝ) * 10000) / (10000 ^ 2) by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    have hceil := real_le_ceil_div (X * isqrtCeil (X * 10000)) 10000 (by norm_num)
    push_cast at hceil
    calc ((X : ℝ) / 10000) * Real.sqrt ((X : ℝ) / 10000)
        ≤ ((X : ℝ) / 10000) * ((isqrtCeil (X * 10000) : ℝ) / 10000) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); rw [heq]; linarith
      _ = (((X : ℝ) * (isqrtCeil (X * 10000) : ℝ)) / 10000) / 10000 := by ring
      _ ≤ _ := by linarith
  have hfinish : ∀ (L32_ub den_e_t : ℕ), 0 < den_e_t →
      L * Real.sqrt L * Real.exp (-((c_tail : ℝ) / 10000 * L)) ≤ ((L32_ub : ℝ) / 10000) / ((den_e_t : ℝ) / 10000) →
      ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) * (2 * Real.pi * Real.exp (-((c_tail : ℝ) / 10000 * L))) ≤
      (((sqrt_fac_s * 62832 * L32_ub + 10000 * den_e_t - 1) / (10000 * den_e_t) : ℕ) : ℝ) / 10000 := by
    intro L32_ub den_e_t hde hle_pk
    have hceil := real_le_ceil_div (sqrt_fac_s * 62832 * L32_ub) (10000 * den_e_t) (by positivity)
    push_cast at hceil
    have hL_nn : 0 ≤ L := le_trans (by positivity) hL_lo
    calc ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) * (2 * Real.pi * Real.exp (-((c_tail : ℝ) / 10000 * L)))
        = ((sqrt_fac_s : ℝ) / 10000) * (2 * Real.pi) * (L * Real.sqrt L * Real.exp (-((c_tail : ℝ) / 10000 * L))) := by ring
      _ ≤ ((sqrt_fac_s : ℝ) / 10000) * (62832 / 10000) * (((L32_ub : ℝ) / 10000) / ((den_e_t : ℝ) / 10000)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpi (by positivity)) hle_pk (by positivity) (by positivity)
      _ = ((sqrt_fac_s : ℝ) * 62832 * (L32_ub : ℝ) / (10000 * (den_e_t : ℝ))) / 10000 := by
          field_simp [(by positivity : (den_e_t : ℝ) ≠ 0)]
      _ ≤ _ := by linarith
  by_cases h1 : 150000000 ≤ c_tail * L_lo_s
  · rw [if_pos h1]
    rw [if_pos (hcond1.mp h1)] at hpk
    apply hfinish _ _ (expPosLb_pos _)
    refine le_trans hpk (div_le_div₀ (by positivity) (hL32_ub L_lo_s) (div_pos (by exact_mod_cast expPosLb_pos _) (by norm_num)) ?_)
    refine le_trans (expPosLb_sound _) (Real.exp_le_exp.mpr ?_)
    have hdiv := nat_div_le_real (c_tail * L_lo_s) 10000; push_cast at hdiv; linarith
  · rw [if_neg h1]
    rw [if_neg (mt hcond1.mpr h1)] at hpk
    by_cases h2 : c_tail * L_hi_s ≤ 150000000
    · rw [if_pos h2]
      rw [if_pos (hcond2.mp h2)] at hpk
      apply hfinish _ _ (expPosLb_pos _)
      refine le_trans hpk (div_le_div₀ (by positivity) (hL32_ub L_hi_s) (div_pos (by exact_mod_cast expPosLb_pos _) (by norm_num)) ?_)
      refine le_trans (expPosLb_sound _) (Real.exp_le_exp.mpr ?_)
      have hdiv := nat_div_le_real (c_tail * L_hi_s) 10000; push_cast at hdiv; linarith
    · rw [if_neg h2]
      rw [if_neg (mt hcond2.mpr h2)] at hpk
      have hc_pos : 0 < c_tail := by
        by_contra h0; push Not at h0; have : c_tail = 0 := by omega
        subst this; simp at h2
      apply hfinish _ _ (by norm_num)
      refine le_trans hpk (div_le_div_of_nonneg_right ?_ (by norm_num))
      set L_pk_ub := (300000000 + 2 * c_tail - 1) / (2 * c_tail)
      have hpk_le : 3 / (2 * ((c_tail : ℝ) / 10000)) ≤ (L_pk_ub : ℝ) / 10000 := by
        have hceil := real_le_ceil_div 300000000 (2 * c_tail) (by omega)
        push_cast at hceil
        have hrew : 3 / (2 * ((c_tail : ℝ) / 10000)) = (300000000 / (2 * (c_tail : ℝ))) / 10000 := by
          field_simp [(by positivity : (c_tail : ℝ) ≠ 0)]; try ring
        linarith
      exact le_trans (mul_le_mul hpk_le (Real.sqrt_le_sqrt hpk_le) (Real.sqrt_nonneg _) (by positivity)) (hL32_ub L_pk_ub)

private lemma sumBinsGo_sound {n j p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hL_lo_pos : 0 < L_lo_s) (hq_lo_pos : 0 < q_lo) (hr_min_pos : 0 < r_min_s)
    (hsqL_lo : sqL_lo = isqrtCeil (L_lo_s * 10000)) (hsqL_hi : sqL_hi = isqrtCeil (L_hi_s * 10000))
    (hL_206 : 206 / 10 ≤ LSaddle n r)
    (hL_lo : (L_lo_s : ℝ) / 10000 ≤ LSaddle n r) (hL_hi : LSaddle n r ≤ (L_hi_s : ℝ) / 10000)
    (hr_ge : (r_min_s : ℝ) / 10000 ≤ r)
    (hy_lo : (p_lo : ℝ) / (q_lo : ℝ) ≤ r ^ n)
    (hn_L : (n_over_L_s : ℝ) / 10000 ≤ (n : ℝ) / LSaddle n r)
    (hom_le : (om_lo_s : ℝ) / 10000 ≤ 1 - r ^ n)
    (hra_le : (ra_fac_s : ℝ) / 10000 ≤ r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2))))
    (hrb_ge : r ^ (n - 3 * j - 1 + 1 - (3 * j + 2)) ≤ (rb_max_s : ℝ) / 10000)
    (hrat_le : (ratio_b_n_s : ℝ) / 10000 ≤ (1 - r ^ (n - 3 * j - 1 + 1 - (3 * j + 2))) / (1 - r ^ n)) :
    ∀ (es : List ℕ) (e0 : ℕ) (rest : List ℕ), es = e0 :: rest →
      (∀ e ∈ es, 0 < e ∧ e ≤ 120000) →
      es.IsChain (fun a b => a ≤ b) →
      ((sqrt_fac_s : ℝ) / 10000) * (LSaddle n r * Real.sqrt (LSaddle n r)) *
        (2 * ∫ θ in (((e0 : ℝ) / 10000) / LSaddle n r)..Real.pi, Gfn n j r θ) ≤
      ((sumBinsGo p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s j es : ℕ) : ℝ) / 10000 := by
  set L := LSaddle n r
  have hL_pos : 0 < L := by linarith
  intro es
  induction es with
  | nil => intro _ _ h; cases h
  | cons r_lo rest ih =>
    intro e0 rest' heq hmem hch
    cases heq
    cases rest with
    | nil =>
      simp only [sumBinsGo]
      set c_tail := cCsCalc r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo
      have hr_lo_le : (r_lo : ℝ) / 10000 ≤ 12 := by
        have h1 := (hmem r_lo (by simp)).2
        have h2 : (r_lo : ℝ) ≤ 120000 := by exact_mod_cast h1
        linarith
      have hr_lo_pi : ((r_lo : ℝ) / 10000) / L ≤ Real.pi := by
        have h1 : ((r_lo : ℝ) / 10000) / L ≤ 12 / (206 / 10) := div_le_div₀ (by norm_num) hr_lo_le (by norm_num) hL_206
        linarith [Real.pi_gt_three]
      have hpt : ∀ θ ∈ Set.Icc (((r_lo : ℝ) / 10000) / L) Real.pi,
          Gfn n j r θ ≤ Real.exp (-((c_tail : ℝ) / 10000 * L)) := by
        intro θ hθ
        refine le_trans (Gfn_le_exp hr0.le hr1.le θ) (Real.exp_le_exp.mpr ?_)
        have hcs := cCsCalc_sound hr0 hr1 hL_206 hr_lo_le hθ.1 hθ.2 hr_ge hom_le hra_le hrb_ge hrat_le
        linarith
      have hint := intervalIntegral.integral_mono_on hr_lo_pi
        ((Gfn_continuous n j r).intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      have h2int : 2 * ∫ θ in (((r_lo : ℝ) / 10000) / L)..Real.pi, Gfn n j r θ ≤
          2 * Real.pi * Real.exp (-((c_tail : ℝ) / 10000 * L)) := by
        have h1 : Real.pi - ((r_lo : ℝ) / 10000) / L ≤ Real.pi := by linarith [show (0 : ℝ) ≤ ((r_lo : ℝ) / 10000) / L by positivity]
        nlinarith [Real.exp_pos (-((c_tail : ℝ) / 10000 * L))]
      exact le_trans (mul_le_mul_of_nonneg_left h2int (by positivity))
        (tailContrib_sound hL_lo_pos hsqL_lo hsqL_hi hL_lo hL_hi)
    | cons r_hi rest2 =>
      have hle12 : r_lo ≤ r_hi := (List.isChain_cons_cons.mp hch).1
      have hih := ih r_hi rest2 rfl (fun e he => hmem e (List.mem_cons_of_mem r_lo he)) (List.isChain_cons_cons.mp hch).2
      have hr_lo_pos : 0 < r_lo := (hmem r_lo (by simp)).1
      have hr_hi_pos : 0 < r_hi := (hmem r_hi (by simp)).1
      have hr_lo_le : (r_lo : ℝ) / 10000 ≤ 12 := by
        have h1 := (hmem r_lo (by simp)).2
        have h2 : (r_lo : ℝ) ≤ 120000 := by exact_mod_cast h1
        linarith
      have hr_hi_pi : ((r_hi : ℝ) / 10000) / L ≤ Real.pi := by
        have h1 : (r_hi : ℝ) / 10000 ≤ 12 := by
          have h1a := (hmem r_hi (by simp)).2
          have h1b : (r_hi : ℝ) ≤ 120000 := by exact_mod_cast h1a
          linarith
        have h2 : ((r_hi : ℝ) / 10000) / L ≤ 12 / (206 / 10) := div_le_div₀ (by norm_num) h1 (by norm_num) hL_206
        linarith [Real.pi_gt_three]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        ((Gfn_continuous n j r).intervalIntegrable (((r_lo : ℝ) / 10000) / L) (((r_hi : ℝ) / 10000) / L))
        ((Gfn_continuous n j r).intervalIntegrable (((r_hi : ℝ) / 10000) / L) Real.pi)
      set c_cs := cCsCalc r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo
      set c_bin := if 800000000 ≤ c_cs * L_lo_s then c_cs
        else max (cDirCalc p_lo q_lo r_min_s n_over_L_s L_lo_s j r_lo r_hi) c_cs
      have hpt : ∀ θ ∈ Set.Icc (((r_lo : ℝ) / 10000) / L) (((r_hi : ℝ) / 10000) / L),
          Gfn n j r θ ≤ Real.exp (-((c_bin : ℝ) / 10000 * L)) := by
        intro θ hθ
        refine le_trans (Gfn_le_exp hr0.le hr1.le θ) (Real.exp_le_exp.mpr ?_)
        have h2 := cCsCalc_sound hr0 hr1 hL_206 hr_lo_le hθ.1 (le_trans hθ.2 hr_hi_pi)
          hr_ge hom_le hra_le hrb_ge hrat_le
        dsimp only [c_bin]; split_ifs
        · linarith
        · have h1 := cDirCalc_sound (j := j) hr0 hr1 hL_lo_pos hr_lo_pos hr_hi_pos hq_lo_pos hr_min_pos
            hL_lo hr_ge hy_lo hn_L hθ.1 hθ.2
          rw [Nat.cast_max]
          rcases max_choice ((cDirCalc p_lo q_lo r_min_s n_over_L_s L_lo_s j r_lo r_hi : ℕ) : ℝ) (c_cs : ℝ) with h | h <;> rw [h] <;> linarith
      have hint := intervalIntegral.integral_mono_on
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hle12) (by norm_num)) hL_pos.le)
        ((Gfn_continuous n j r).intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      have hsub_eq : ((r_hi : ℝ) / 10000) / L - ((r_lo : ℝ) / 10000) / L = ((r_hi : ℝ) / 10000 - (r_lo : ℝ) / 10000) / L := by ring
      rw [hsub_eq] at hint
      have hbin := le_trans (mul_le_mul_of_nonneg_left (by linarith : 2 * ∫ θ in (((r_lo : ℝ) / 10000) / L)..(((r_hi : ℝ) / 10000) / L), Gfn n j r θ ≤
        2 * (((r_hi : ℝ) / 10000 - (r_lo : ℝ) / 10000) / L) * Real.exp (-((c_bin : ℝ) / 10000 * L)))
        (by positivity : (0 : ℝ) ≤ ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L)))
        (binContrib_sound (sqrt_fac_s := sqrt_fac_s) (c_bin := c_bin) hL_lo_pos hle12 hsqL_lo hsqL_hi hL_lo hL_hi)
      simp only [sumBinsGo]
      rw [Nat.cast_add, add_div, ← hsplit, mul_add, mul_add]
      exact add_le_add hbin hih

private lemma cellLoop_eq (f : ℕ → ℕ) (m : ℕ) :
    (cellLoop m f).1 = ∑ j ∈ Finset.range m, (wDTab j * f j + 9999) / 10000 ∧
    (cellLoop m f).2 = ∑ j ∈ Finset.range m, ((if j == 0 then 10000 else 3 * wDTab j) * f j + 9999) / 10000 := by
  have hgen : ∀ (k : ℕ) (a b : ℕ),
      ((List.range k).foldl (fun (acc : ℕ × ℕ) j =>
        let tj := f j
        let wE := if j == 0 then 10000 else 3 * wDTab j
        (acc.1 + (wDTab j * tj + 9999) / 10000, acc.2 + (wE * tj + 9999) / 10000)) (a, b)) =
      (a + ∑ j ∈ Finset.range k, (wDTab j * f j + 9999) / 10000,
       b + ∑ j ∈ Finset.range k, ((if j == 0 then 10000 else 3 * wDTab j) * f j + 9999) / 10000) := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only
      exact Prod.ext (by omega) (by omega)
  have h0 := hgen m 0 0
  unfold cellLoop
  rw [h0]
  exact ⟨by omega, by omega⟩

private lemma cellTj_sound {n p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s n_min_s p_hi q_hi nlog_lb_hi j : ℕ} {r : ℝ}
    (hrpos : 0 < r) (hr1 : r < 1)
    (hL_lo_s_pos : 0 < L_lo_s) (hq_lo_pos : 0 < q_lo) (hq_hi_pos : 0 < q_hi)
    (hr_min_pos : 0 < r_min_s) (hn_min_pos : 0 < n_min_s)
    (hsqL_lo : sqL_lo = isqrtCeil (L_lo_s * 10000)) (hsqL_hi : sqL_hi = isqrtCeil (L_hi_s * 10000))
    (hL_206 : 206 / 10 ≤ LSaddle n r)
    (hL_lo_eff : (L_lo_s : ℝ) / 10000 ≤ LSaddle n r) (hL_hi : LSaddle n r ≤ (L_hi_s : ℝ) / 10000)
    (hr_ge : (r_min_s : ℝ) / 10000 ≤ r)
    (hy_lo : (p_lo : ℝ) / (q_lo : ℝ) ≤ r ^ n) (hy_hi : r ^ n ≤ (p_hi : ℝ) / (q_hi : ℝ))
    (hlog_hi : p_hi < q_hi → (nlog_lb_hi : ℝ) / 10000 ≤ -Real.log ((p_hi : ℝ) / (q_hi : ℝ)))
    (hn_L : (n_over_L_s : ℝ) / 10000 ≤ (n : ℝ) / LSaddle n r)
    (hn_ge : (n_min_s : ℝ) / 10000 ≤ (n : ℝ))
    (hsqrt_g : Real.sqrt (gSaddle n r / (2 * Real.pi)) ≤ ((sqrt_fac_s : ℝ) / 10000) * (LSaddle n r * Real.sqrt (LSaddle n r)))
    (hom_le : (om_lo_s : ℝ) / 10000 ≤ 1 - r ^ n) :
    Real.sqrt (gSaddle n r / (2 * Real.pi)) * (2 * ∫ θ in ((11 / 20 : ℝ) / LSaddle n r)..Real.pi, Gfn n j r θ) ≤
      (cellTj p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s n_min_s p_hi q_hi nlog_lb_hi j : ℝ) / 10000 := by
  set L := LSaddle n r
  set θ0 := (11 / 20 : ℝ) / L
  have hL_pos : 0 < L := by linarith
  have hrn_pos : 0 < r ^ n := pow_pos hrpos n
  have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hrpos.le hr1 (by
    by_contra h0
    subst h0; simp at hn_ge; linarith [show (0 : ℝ) < (n_min_s : ℝ) / 10000 by positivity])
  set z : ℝ := -Real.log (r ^ n)
  have hz_pos : 0 < z := by dsimp only [z]; linarith [Real.log_neg hrn_pos hrn_lt1]
  have hexp_z : Real.exp (-z) = r ^ n := by dsimp only [z]; rw [neg_neg, Real.exp_log hrn_pos]
  have hz_eq : z = (n : ℝ) * (-Real.log r) := by dsimp only [z]; rw [Real.log_pow]; ring
  have hed_mem : ∀ e ∈ edges36, 0 < e ∧ e ≤ 120000 := by decide
  have hed_ch : edges36.IsChain (fun a b => a ≤ b) := by decide
  unfold cellTj; dsimp only
  set a := 3 * j + 2
  set sub_b := ((6 * j + 2) * 10000 * 10000 + n_min_s - 1) / n_min_s
  set b_rat_s := 10000 - sub_b
  set ra_lb := powFloor r_min_s a
  set ra_fac_s := (ra_lb * 10000 * 10000) / (10000 * 10000 + ra_lb * ra_lb)
  have hra_le : (ra_fac_s : ℝ) / 10000 ≤ r ^ a / (1 + r ^ (2 * a)) := by
    have h1 : (ra_lb : ℝ) / 10000 ≤ r ^ a :=
      le_trans (powFloor_le r_min_s a) (pow_le_pow_left₀ (by positivity) hr_ge a)
    have hdiv := nat_div_le_real (ra_lb * 10000 * 10000) (10000 * 10000 + ra_lb * ra_lb)
    push_cast at hdiv
    have hden : (0 : ℝ) < 10000 * 10000 + (ra_lb : ℝ) * (ra_lb : ℝ) := by positivity
    have hrew : ((ra_lb : ℝ) * 10000 * 10000 / (10000 * 10000 + (ra_lb : ℝ) * (ra_lb : ℝ))) / 10000 =
        ((ra_lb : ℝ) / 10000) / (1 + ((ra_lb : ℝ) / 10000) ^ 2) := by field_simp [hden.ne']; try ring
    have h2 := w2_mono (by positivity : (0 : ℝ) ≤ (ra_lb : ℝ) / 10000) h1 (pow_le_one₀ hrpos.le hr1.le)
    have h2' : ((ra_lb : ℝ) / 10000) / (1 + ((ra_lb : ℝ) / 10000) ^ 2) ≤ r ^ a / (1 + (r ^ a) ^ 2) := by
      linarith [mul_div_assoc 2 ((ra_lb : ℝ) / 10000) (1 + ((ra_lb : ℝ) / 10000) ^ 2),
        mul_div_assoc 2 (r ^ a) (1 + (r ^ a) ^ 2)]
    rw [show r ^ (2 * a) = (r ^ a) ^ 2 by rw [← pow_mul, mul_comm]]
    linarith
  set m := n - 3 * j - 1 + 1 - (3 * j + 2)
  have hb_rat_le : (b_rat_s : ℝ) / 10000 ≤ (m : ℝ) / (n : ℝ) := by
    by_cases hsub : 10000 ≤ sub_b
    · have : b_rat_s = 0 := by dsimp only [b_rat_s]; omega
      rw [this]; simp only [Nat.cast_zero, zero_div]; positivity
    · have hm_eq : 6 * j + 2 ≤ n := by
        have hceil := real_le_ceil_div ((6 * j + 2) * 10000 * 10000) n_min_s hn_min_pos
        push_cast at hceil
        have hlt1 : ((6 * j + 2 : ℕ) : ℝ) < (n_min_s : ℝ) / 10000 := by
          have hsub_lt : (sub_b : ℝ) < 10000 := by exact_mod_cast (by omega : sub_b < 10000)
          have h1 : ((6 * j + 2 : ℕ) : ℝ) * 10000 * 10000 / (n_min_s : ℝ) < 10000 := by push_cast; linarith
          rw [div_lt_iff₀ (by positivity)] at h1; linarith
        have : ((6 * j + 2 : ℕ) : ℝ) < (n : ℝ) := lt_of_lt_of_le hlt1 hn_ge
        exact_mod_cast this.le
      have hm_val : m = n - (6 * j + 2) := by dsimp only [m]; omega
      have hn_pos : 0 < n := by omega
      rw [hm_val, Nat.cast_sub hm_eq, sub_div, div_self (by positivity : (n : ℝ) ≠ 0)]
      rw [show (b_rat_s : ℝ) / 10000 = 1 - (sub_b : ℝ) / 10000 by
        dsimp only [b_rat_s]; rw [Nat.cast_sub (by omega : sub_b ≤ 10000)]; push_cast; ring]
      have hceil := real_le_ceil_div ((6 * j + 2) * 10000 * 10000) n_min_s hn_min_pos
      push_cast at hceil
      have h1 : ((6 * j + 2 : ℕ) : ℝ) / (n : ℝ) ≤ ((6 * j + 2 : ℕ) : ℝ) / ((n_min_s : ℝ) / 10000) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hn_ge
      have hrew : ((6 * j + 2 : ℕ) : ℝ) / ((n_min_s : ℝ) / 10000) =
          (((6 * j + 2 : ℕ) : ℝ) * 10000 * 10000 / (n_min_s : ℝ)) / 10000 := by
        field_simp [(by positivity : (n_min_s : ℝ) ≠ 0)]; try ring
      push_cast at h1 hrew ⊢; linarith
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    subst this; simp at hn_ge; linarith [(by positivity : (0 : ℝ) < (n_min_s : ℝ) / 10000)]
  have hb_rat_le1 : (m : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by dsimp only [m]; omega : m ≤ n)
  have hrm_exp : r ^ m = Real.exp (-(((m : ℝ) / (n : ℝ)) * z)) := by
    have : -(((m : ℝ) / (n : ℝ)) * z) = (m : ℝ) * Real.log r := by
      rw [hz_eq]; field_simp [(by positivity : (n : ℝ) ≠ 0)]; try ring
    rw [this, Real.exp_nat_mul, Real.exp_log hrpos]
  have hint_nn : 0 ≤ 2 * ∫ θ in θ0..Real.pi, Gfn n j r θ := by
    have hθ0_pi : θ0 ≤ Real.pi := by
      have h1 : θ0 ≤ (11 / 20 : ℝ) / (206 / 10) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_206
      linarith [Real.pi_gt_three]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hθ0_pi fun θ _ => Gfn_nonneg n j hrpos.le θ)
  have hθ0_eq : θ0 = ((5500 : ℝ) / 10000) / L := by dsimp only [θ0]; congr 1; norm_num
  have hstep1 := mul_le_mul_of_nonneg_right hsqrt_g hint_nn
  rw [hθ0_eq] at hstep1 ⊢
  refine le_trans hstep1 ?_
  split_ifs with hlt
  · set rb := min 10000 (expNegUb ((b_rat_s * nlog_lb_hi) / 10000))
    have hlog_lb := hlog_hi hlt
    set z1 := -Real.log ((p_hi : ℝ) / (q_hi : ℝ))
    have hp_hi_pos : 0 < p_hi := by
      by_contra h0; push Not at h0; have : p_hi = 0 := by omega
      subst this; simp at hy_hi; linarith
    have hz1_pos : 0 < z1 := by
      dsimp only [z1]
      have hlt1 : (p_hi : ℝ) / (q_hi : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)
      linarith [Real.log_neg (div_pos (by positivity) (by positivity)) hlt1]
    have hz1_le_z : z1 ≤ z := by dsimp only [z, z1]; linarith [Real.log_le_log hrn_pos hy_hi]
    have harg_le : (((b_rat_s * nlog_lb_hi) / 10000 : ℕ) : ℝ) / 10000 ≤ ((m : ℝ) / (n : ℝ)) * z1 := by
      have hdiv := nat_div_le_real (b_rat_s * nlog_lb_hi) 10000; push_cast at hdiv
      calc _ ≤ ((b_rat_s : ℝ) / 10000) * ((nlog_lb_hi : ℝ) / 10000) := by linarith
        _ ≤ ((m : ℝ) / (n : ℝ)) * z1 := mul_le_mul hb_rat_le hlog_lb (by positivity) (by positivity)
    have hrb_z1 : Real.exp (-(((m : ℝ) / (n : ℝ)) * z1)) ≤ (rb : ℝ) / 10000 := by
      dsimp only [rb]; rcases min_choice 10000 (expNegUb ((b_rat_s * nlog_lb_hi) / 10000)) with hmin | hmin <;> rw [hmin]
      · rw [show ((10000 : ℕ) : ℝ) / 10000 = 1 by norm_num, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (by positivity) hz1_pos.le)
      · exact le_trans (Real.exp_le_exp.mpr (by linarith)) (expNegUb_sound _)
    have hrb_ge : r ^ m ≤ (rb : ℝ) / 10000 := by
      rw [hrm_exp]
      exact le_trans (Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity])) hrb_z1
    have hrat_le : ((((10000 - rb) * q_hi) / (q_hi - p_hi) : ℕ) : ℝ) / 10000 ≤ (1 - r ^ m) / (1 - r ^ n) := by
      rw [hrm_exp, ← hexp_z]
      have hmono := one_sub_exp_beta_div_mono (by positivity : (0 : ℝ) ≤ (m : ℝ) / (n : ℝ)) hb_rat_le1 hz1_pos hz1_le_z
      have hexp_z1 : Real.exp (-z1) = (p_hi : ℝ) / (q_hi : ℝ) := by
        dsimp only [z1]; rw [neg_neg, Real.exp_log (div_pos (by positivity) (by positivity))]
      rw [hexp_z1] at hmono
      have h1m : 0 < 1 - (p_hi : ℝ) / (q_hi : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hlt
      have hnum : 1 - (rb : ℝ) / 10000 ≤ 1 - Real.exp (-(((m : ℝ) / (n : ℝ)) * z1)) := by linarith
      have hrb_le : rb ≤ 10000 := min_le_left _ _
      have hdiv := nat_div_le_real ((10000 - rb) * q_hi) (q_hi - p_hi)
      push_cast at hdiv
      rw [Nat.cast_sub hrb_le, Nat.cast_sub hlt.le] at hdiv
      push_cast at hdiv
      have hrew : (1 - (rb : ℝ) / 10000) / (1 - (p_hi : ℝ) / (q_hi : ℝ)) =
          (((10000 - (rb : ℝ)) * (q_hi : ℝ)) / ((q_hi : ℝ) - (p_hi : ℝ))) / 10000 := by
        have hne : (q_hi : ℝ) - (p_hi : ℝ) ≠ 0 := by
          have : (p_hi : ℝ) < (q_hi : ℝ) := by exact_mod_cast hlt
          linarith
        field_simp [(by positivity : (q_hi : ℝ) ≠ 0), hne]; try ring
      exact le_trans (by linarith) (le_trans (div_le_div_of_nonneg_right hnum h1m.le) hmono)
    exact sumBinsGo_sound hrpos hr1 hL_lo_s_pos hq_lo_pos hr_min_pos hsqL_lo hsqL_hi hL_206 hL_lo_eff hL_hi
      hr_ge hy_lo hn_L hom_le hra_le hrb_ge hrat_le edges36 5500 edges36.tail rfl hed_mem hed_ch
  · have hrb_ge : r ^ m ≤ (10000 : ℝ) / 10000 := by
      rw [show (10000 : ℝ) / 10000 = 1 by norm_num]; exact pow_le_one₀ hrpos.le hr1.le
    have hrat_le : (b_rat_s : ℝ) / 10000 ≤ (1 - r ^ m) / (1 - r ^ n) := by
      rw [hrm_exp, ← hexp_z]
      have h1 := one_sub_exp_beta_ge (z := z) (by positivity : (0 : ℝ) ≤ (m : ℝ) / (n : ℝ)) hb_rat_le1
      have h2 : (m : ℝ) / (n : ℝ) ≤ (1 - Real.exp (-(((m : ℝ) / (n : ℝ)) * z))) / (1 - Real.exp (-z)) :=
        (le_div_iff₀ (by rw [hexp_z]; linarith)).mpr h1
      exact le_trans hb_rat_le h2
    exact sumBinsGo_sound hrpos hr1 hL_lo_s_pos hq_lo_pos hr_min_pos hsqL_lo hsqL_hi hL_206 hL_lo_eff hL_hi
      hr_ge hy_lo hn_L hom_le hra_le hrb_ge hrat_le edges36 5500 edges36.tail rfl hed_mem hed_ch

private lemma checkCell_g_bound {n p_lo q_lo nlog_ub_lo : ℕ} {r : ℝ}
    (hrpos : 0 < r) (hr1 : r < 1)
    (hq_lo_pos : 0 < q_lo) (hpq_lo : p_lo < q_lo)
    (hy_lo : (p_lo : ℝ) / (q_lo : ℝ) ≤ r ^ n)
    (hlog_lo : 0 < p_lo → 0 < nlog_ub_lo ∧ -Real.log ((p_lo : ℝ) / (q_lo : ℝ)) ≤ (nlog_ub_lo : ℝ) / 10000)
    (hL_pos : 0 < LSaddle n r)
    (hn1 : 101 ≤ n) :
    let g_c_s := if 0 < p_lo then
        let rat_ub := (nlog_ub_lo * q_lo + (q_lo - p_lo) - 1) / (q_lo - p_lo)
        let g_c_2 := (2 * rat_ub * rat_ub * rat_ub + 900000000 - 1) / 900000000
        min 24000 g_c_2
      else 24000
    let sqrt_fac_s := isqrtCeil ((g_c_s * 100000000 + 62830) / 62831)
    Real.sqrt (gSaddle n r / (2 * Real.pi)) ≤ ((sqrt_fac_s : ℝ) / 10000) * (LSaddle n r * Real.sqrt (LSaddle n r)) := by
  intro g_c_s sqrt_fac_s
  set L := LSaddle n r
  set g := gSaddle n r
  have hrn_pos : 0 < r ^ n := pow_pos hrpos n
  have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hrpos.le hr1 (by omega)
  have h1mr : 0 < 1 - r := by linarith
  have h1mrn : 0 < 1 - r ^ n := by linarith
  set z : ℝ := -Real.log (r ^ n)
  have hz_pos : 0 < z := by dsimp only [z]; linarith [Real.log_neg hrn_pos hrn_lt1]
  have hexp_z : Real.exp (-z) = r ^ n := by dsimp only [z]; rw [neg_neg, Real.exp_log hrn_pos]
  have hz_eq : z = (n : ℝ) * (-Real.log r) := by dsimp only [z]; rw [Real.log_pow]; ring
  have h1mr_le_log : 1 - r ≤ -Real.log r := by
    have h1 := Real.add_one_le_exp (Real.log r); rw [Real.exp_log hrpos] at h1; linarith
  have hg_le_c : g ≤ ((g_c_s : ℝ) / 10000) * L ^ 3 := by
    have h24 : g ≤ (24000 / 10000 : ℝ) * L ^ 3 := by
      have := gSaddle_le_L3 (n := n) hrpos.le hr1; linarith
    dsimp only [g_c_s]; split_ifs with hp
    · obtain ⟨hnub_pos, hlog_ub⟩ := hlog_lo hp
      set rat_ub := (nlog_ub_lo * q_lo + (q_lo - p_lo) - 1) / (q_lo - p_lo)
      set g_c_2 := (2 * rat_ub * rat_ub * rat_ub + 900000000 - 1) / 900000000
      rcases min_choice 24000 g_c_2 with hmin | hmin <;> rw [hmin]
      · push_cast; exact h24
      · set z0 := -Real.log ((p_lo : ℝ) / (q_lo : ℝ))
        have hz0_pos : 0 < z0 := by
          dsimp only [z0]
          have hlt1 : (p_lo : ℝ) / (q_lo : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hpq_lo)
          linarith [Real.log_neg (div_pos (by positivity) (by positivity)) hlt1]
        have hz_le_z0 : z ≤ z0 := by
          dsimp only [z, z0]; linarith [Real.log_le_log (div_pos (by positivity) (by positivity)) hy_lo]
        have hanti := one_sub_exp_div_anti hz_pos hz_le_z0
        rw [hexp_z, show Real.exp (-z0) = (p_lo : ℝ) / (q_lo : ℝ) by dsimp only [z0]; rw [neg_neg, Real.exp_log (div_pos (by positivity) (by positivity))]] at hanti
        have hnL_le : (n : ℝ) / L ≤ (rat_ub : ℝ) / 10000 := by
          have h1 : (n : ℝ) / L ≤ z / (1 - r ^ n) := by
            have hrew : (n : ℝ) / L = (n : ℝ) * (1 - r) / (1 - r ^ n) := by unfold L LSaddle; field_simp [h1mr.ne', h1mrn.ne']
            rw [hrew]; apply div_le_div_of_nonneg_right _ h1mrn.le
            rw [hz_eq]; exact mul_le_mul_of_nonneg_left h1mr_le_log (Nat.cast_nonneg n)
          have h1m : 0 < 1 - (p_lo : ℝ) / (q_lo : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hpq_lo
          have h2 : z / (1 - r ^ n) ≤ z0 / (1 - (p_lo : ℝ) / (q_lo : ℝ)) := by
            rw [div_le_div_iff₀ h1mrn h1m]; rw [div_le_div_iff₀ hz0_pos hz_pos] at hanti; linarith
          have h3 : z0 / (1 - (p_lo : ℝ) / (q_lo : ℝ)) ≤ ((nlog_ub_lo : ℝ) / 10000) / (1 - (p_lo : ℝ) / (q_lo : ℝ)) :=
            div_le_div_of_nonneg_right hlog_ub h1m.le
          have hceil := real_le_ceil_div (nlog_ub_lo * q_lo) (q_lo - p_lo) (by omega)
          push_cast [Nat.cast_sub hpq_lo.le] at hceil
          have hrew : ((nlog_ub_lo : ℝ) / 10000) / (1 - (p_lo : ℝ) / (q_lo : ℝ)) =
              ((nlog_ub_lo : ℝ) * (q_lo : ℝ) / ((q_lo : ℝ) - (p_lo : ℝ))) / 10000 := by
            have hne : (q_lo : ℝ) - (p_lo : ℝ) ≠ 0 := by
              have : (p_lo : ℝ) < (q_lo : ℝ) := by exact_mod_cast hpq_lo
              linarith
            field_simp [(by positivity : (q_lo : ℝ) ≠ 0), hne]; try ring
          linarith
        have hn_le : (n : ℝ) ≤ ((rat_ub : ℝ) / 10000) * L := (div_le_iff₀ hL_pos).mp hnL_le
        have hg3 : g ≤ (2 / 9 : ℝ) * (((rat_ub : ℝ) / 10000) * L) ^ 3 :=
          le_trans (gSaddle_le_n3 hrpos.le) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 3) (by norm_num))
        have hceil : ((2 * rat_ub * rat_ub * rat_ub : ℕ) : ℝ) / (900000000 : ℕ) ≤ (g_c_2 : ℝ) :=
          real_le_ceil_div (2 * rat_ub * rat_ub * rat_ub) 900000000 (by norm_num)
        push_cast at hceil
        have hcoef : (2 / 9 : ℝ) * ((rat_ub : ℝ) / 10000) ^ 3 ≤ (g_c_2 : ℝ) / 10000 := by
          have hrew : (2 / 9 : ℝ) * ((rat_ub : ℝ) / 10000) ^ 3 =
              (2 * (rat_ub : ℝ) * (rat_ub : ℝ) * (rat_ub : ℝ) / 900000000) / 10000 := by ring
          linarith
        rw [mul_pow, ← mul_assoc] at hg3
        exact le_trans hg3 (mul_le_mul_of_nonneg_right hcoef (by positivity))
    · push_cast; exact h24
  have h2pi : (62831 / 10000 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d6]
  have hg_div : g / (2 * Real.pi) ≤ (((g_c_s : ℝ) / 10000) / (62831 / 10000)) * L ^ 3 := by
    calc g / (2 * Real.pi) ≤ (((g_c_s : ℝ) / 10000) * L ^ 3) / (62831 / 10000) :=
          div_le_div₀ (by positivity) hg_le_c (by norm_num) h2pi
      _ = (((g_c_s : ℝ) / 10000) / (62831 / 10000)) * L ^ 3 := by ring
  have hceil := real_le_ceil_div (g_c_s * 100000000) 62831 (by norm_num)
  push_cast at hceil
  have hcoef_le : ((g_c_s : ℝ) / 10000) / (62831 / 10000) ≤ ((sqrt_fac_s : ℝ) / 10000) ^ 2 := by
    have hsq : (((g_c_s * 100000000 + 62830) / 62831 : ℕ) : ℝ) ≤ (sqrt_fac_s : ℝ) ^ 2 := by
      have hr : (((g_c_s * 100000000 + 62830) / 62831 : ℕ) : ℝ) ≤ (sqrt_fac_s : ℝ) * (sqrt_fac_s : ℝ) := by
        exact_mod_cast le_isqrtCeil_sq ((g_c_s * 100000000 + 62830) / 62831)
      linarith [sq (sqrt_fac_s : ℝ)]
    rw [div_pow]
    have hrew : ((g_c_s : ℝ) / 10000) / (62831 / 10000) = ((g_c_s : ℝ) * 100000000 / 62831) / 10000 ^ 2 := by ring
    linarith
  have hsq_rhs : Real.sqrt (((sqrt_fac_s : ℝ) / 10000) ^ 2 * L ^ 3) = ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      show L ^ 3 = L ^ 2 * L by ring, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL_pos.le]
  rw [← hsq_rhs]
  exact Real.sqrt_le_sqrt (le_trans hg_div (mul_le_mul_of_nonneg_right hcoef_le (by positivity)))

private lemma checkCell_finish {n J0 : ℕ} {r : ℝ} (tjOf : ℕ → ℕ)
    (hrpos : 0 < r) (hL_206 : 206 / 10 ≤ LSaddle n r) (hg_pos : 0 < gSaddle n r)
    (htj_sound : ∀ j : ℕ, Real.sqrt (gSaddle n r / (2 * Real.pi)) * (2 * ∫ θ in ((11 / 20 : ℝ) / LSaddle n r)..Real.pi, Gfn n j r θ) ≤
      (tjOf j : ℝ) / 10000)
    (hchk_loop : ((cellLoop (J0 + 1) tjOf).1 ≤ 2450) ∧ ((cellLoop (J0 + 1) tjOf).2 ≤ 3400)) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    let g := gSaddle n r
    (∑ j ∈ Finset.Icc 0 J0, dW j * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤ (245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc 0 J0, (if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤
      (340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
  intro θ0 g
  have hloop := cellLoop_eq tjOf (J0 + 1)
  have hIcc_range : Finset.Icc 0 J0 = Finset.range (J0 + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  have hmul_cancel : ∀ X C : ℝ, Real.sqrt (g / (2 * Real.pi)) * X ≤ C → X ≤ C * Real.sqrt (2 * Real.pi / g) := by
    intro X C h
    have hm := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (2 * Real.pi / g))
    have hsq1 : Real.sqrt (g / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / g) = 1 := by
      have hg_ne : g ≠ 0 := hg_pos.ne'
      rw [← Real.sqrt_mul (by positivity), show g / (2 * Real.pi) * (2 * Real.pi / g) = 1 by
        field_simp [hg_ne, Real.pi_pos.ne'], Real.sqrt_one]
    calc X = 1 * X := (one_mul X).symm
      _ = (Real.sqrt (g / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / g)) * X := by rw [hsq1]
      _ = Real.sqrt (g / (2 * Real.pi)) * X * Real.sqrt (2 * Real.pi / g) := by ring
      _ ≤ C * Real.sqrt (2 * Real.pi / g) := hm
  have hint_nn : ∀ j : ℕ, 0 ≤ 2 * ∫ θ in θ0..Real.pi, Gfn n j r θ := fun j => by
    have hθ0_pi : θ0 ≤ Real.pi := by
      have h1 : θ0 ≤ (11 / 20 : ℝ) / (206 / 10) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_206
      linarith [Real.pi_gt_three]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hθ0_pi fun θ _ => Gfn_nonneg n j hrpos.le θ)
  constructor
  · apply hmul_cancel
    rw [hIcc_range, Finset.mul_sum]
    have hsum_le : ∑ j ∈ Finset.range (J0 + 1), Real.sqrt (g / (2 * Real.pi)) * (dW j * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤
        ((∑ j ∈ Finset.range (J0 + 1), (wDTab j * tjOf j + 9999) / 10000 : ℕ) : ℝ) / 10000 := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum; intro j _
      have h1 := dW_le_wDTab j
      have h2 := htj_sound j
      have hceil := real_le_ceil_div (wDTab j * tjOf j) 10000 (by norm_num)
      push_cast at hceil
      calc Real.sqrt (g / (2 * Real.pi)) * (dW j * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ))
          = dW j * (Real.sqrt (g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) := by ring
        _ ≤ ((wDTab j : ℝ) / 10000) * ((tjOf j : ℝ) / 10000) :=
            mul_le_mul h1 h2 (mul_nonneg (Real.sqrt_nonneg _) (hint_nn j)) (by positivity)
        _ = (((wDTab j : ℝ) * (tjOf j : ℝ)) / 10000) / 10000 := by ring
        _ ≤ _ := by linarith
    have htotD : ((∑ j ∈ Finset.range (J0 + 1), (wDTab j * tjOf j + 9999) / 10000 : ℕ) : ℝ) ≤ 2450 := by
      rw [← hloop.1]; exact_mod_cast hchk_loop.1
    linarith
  · apply hmul_cancel
    rw [hIcc_range, Finset.mul_sum]
    have hsum_le : ∑ j ∈ Finset.range (J0 + 1), Real.sqrt (g / (2 * Real.pi)) * ((if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤
        ((∑ j ∈ Finset.range (J0 + 1), ((if j == 0 then 10000 else 3 * wDTab j) * tjOf j + 9999) / 10000 : ℕ) : ℝ) / 10000 := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum; intro j _
      set wE_j : ℕ := if j == 0 then 10000 else 3 * wDTab j
      have hwE : (if j = 0 then (1 : ℝ) else 3 * dW j) ≤ (wE_j : ℝ) / 10000 := by
        dsimp only [wE_j]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [if_neg hj0, if_neg (by simp [hj0])]; push_cast; linarith [dW_le_wDTab j]
      have h2 := htj_sound j
      have hceil := real_le_ceil_div (wE_j * tjOf j) 10000 (by norm_num)
      push_cast at hceil
      calc Real.sqrt (g / (2 * Real.pi)) * ((if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ))
          = (if j = 0 then (1 : ℝ) else 3 * dW j) * (Real.sqrt (g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) := by ring
        _ ≤ ((wE_j : ℝ) / 10000) * ((tjOf j : ℝ) / 10000) :=
            mul_le_mul hwE h2 (mul_nonneg (Real.sqrt_nonneg _) (hint_nn j)) (by positivity)
        _ = (((wE_j : ℝ) * (tjOf j : ℝ)) / 10000) / 10000 := by ring
        _ ≤ _ := by linarith
    have htotE : ((∑ j ∈ Finset.range (J0 + 1), ((if j == 0 then 10000 else 3 * wDTab j) * tjOf j + 9999) / 10000 : ℕ) : ℝ) ≤ 3400 := by
      rw [← hloop.2]; exact_mod_cast hchk_loop.2
    linarith

private lemma checkCell_sound {n L_lo_0 L_hi_s J0 p_lo q_lo nlog_ub_lo p_hi q_hi nlog_lb_hi : ℕ} {r : ℝ}
    (hn1 : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hL_lo_0_pos : 0 < L_lo_0) (hq_lo_pos : 0 < q_lo) (hq_hi_pos : 0 < q_hi)
    (hpq_lo : p_lo < q_lo) (hpq_hi : p_hi ≤ q_hi)
    (hL_lo : (L_lo_0 : ℝ) / 10000 ≤ LSaddle n r) (hL_hi : LSaddle n r ≤ (L_hi_s : ℝ) / 10000)
    (hy_lo : (p_lo : ℝ) / (q_lo : ℝ) ≤ r ^ n) (hy_hi : r ^ n ≤ (p_hi : ℝ) / (q_hi : ℝ))
    (hlog_lo : 0 < p_lo → 0 < nlog_ub_lo ∧ -Real.log ((p_lo : ℝ) / (q_lo : ℝ)) ≤ (nlog_ub_lo : ℝ) / 10000)
    (hlog_hi : p_hi < q_hi → (nlog_lb_hi : ℝ) / 10000 ≤ -Real.log ((p_hi : ℝ) / (q_hi : ℝ)))
    (hchk : checkCell L_lo_0 L_hi_s J0 p_lo q_lo nlog_ub_lo p_hi q_hi nlog_lb_hi = true) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    let g := gSaddle n r
    (∑ j ∈ Finset.Icc 0 J0, dW j * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤ (245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc 0 J0, (if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤
      (340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
  set L := LSaddle n r
  have hrpos : 0 < r := by linarith
  have hL_206 : 206 / 10 ≤ L := LSaddle_ge_of_r_ge hn1 hr0 hr1
  have hL_pos : 0 < L := by linarith
  have hg_pos : 0 < gSaddle n r := gSaddle_pos hn1 hrpos
  have hrn_pos : 0 < r ^ n := pow_pos hrpos n
  have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hrpos.le hr1 (by omega)
  have h1mr : 0 < 1 - r := by linarith
  have h1mrn : 0 < 1 - r ^ n := by linarith
  set z : ℝ := -Real.log (r ^ n)
  have hz_pos : 0 < z := by dsimp only [z]; linarith [Real.log_neg hrn_pos hrn_lt1]
  have hexp_z : Real.exp (-z) = r ^ n := by dsimp only [z]; rw [neg_neg, Real.exp_log hrn_pos]
  have hz_eq : z = (n : ℝ) * (-Real.log r) := by dsimp only [z]; rw [Real.log_pow]; ring
  have h1mr_le_log : 1 - r ≤ -Real.log r := by
    have h1 := Real.add_one_le_exp (Real.log r); rw [Real.exp_log hrpos] at h1; linarith
  have hr_log_le_1mr : r * (-Real.log r) ≤ 1 - r := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hrpos.le
    rw [mul_sub, mul_inv_cancel₀ hrpos.ne', mul_one] at h2; linarith
  -- Effective `L_from_y`
  set L_from_y := if 0 < p_lo then (101 * 10000 * (q_lo - p_lo) * 10000) / (q_lo * nlog_ub_lo) else 0
  have hL_from_y : (L_from_y : ℝ) / 10000 ≤ L := by
    dsimp only [L_from_y]; split_ifs with hp
    · obtain ⟨hnub_pos, hlog_ub⟩ := hlog_lo hp
      set z0 := -Real.log ((p_lo : ℝ) / (q_lo : ℝ))
      have hz0_pos : 0 < z0 := by
        dsimp only [z0]
        have hlt1 : (p_lo : ℝ) / (q_lo : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hpq_lo)
        linarith [Real.log_neg (div_pos (by positivity) (by positivity)) hlt1]
      have hz_le_z0 : z ≤ z0 := by
        dsimp only [z, z0]; linarith [Real.log_le_log (div_pos (by positivity) (by positivity)) hy_lo]
      have hanti := one_sub_exp_div_anti hz_pos hz_le_z0
      rw [hexp_z, show Real.exp (-z0) = (p_lo : ℝ) / (q_lo : ℝ) by dsimp only [z0]; rw [neg_neg, Real.exp_log (div_pos (by positivity) (by positivity))]] at hanti
      have h1 : (n : ℝ) * ((1 - r ^ n) / z) ≤ L := by
        have h2 : (n : ℝ) * (1 - r) ≤ z := by rw [hz_eq]; exact mul_le_mul_of_nonneg_left h1mr_le_log (Nat.cast_nonneg n)
        have h3 : (n : ℝ) * (1 - r ^ n) / z ≤ (1 - r ^ n) / (1 - r) := by
          rw [div_le_div_iff₀ hz_pos h1mr]; nlinarith
        unfold L LSaddle; linarith [show (n : ℝ) * ((1 - r ^ n) / z) = (n : ℝ) * (1 - r ^ n) / z by ring]
      have h2 : (101 : ℝ) * ((1 - (p_lo : ℝ) / (q_lo : ℝ)) / ((nlog_ub_lo : ℝ) / 10000)) ≤ (n : ℝ) * ((1 - r ^ n) / z) := by
        have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have h1m_nn : 0 ≤ 1 - (p_lo : ℝ) / (q_lo : ℝ) := by
          rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hpq_lo.le
        have hdiv : (1 - (p_lo : ℝ) / (q_lo : ℝ)) / ((nlog_ub_lo : ℝ) / 10000) ≤ (1 - (p_lo : ℝ) / (q_lo : ℝ)) / z0 :=
          div_le_div_of_nonneg_left h1m_nn hz0_pos hlog_ub
        exact mul_le_mul hn101 (le_trans hdiv hanti) (div_nonneg h1m_nn (by positivity)) (Nat.cast_nonneg n)
      have hdiv := nat_div_le_real (101 * 10000 * (q_lo - p_lo) * 10000) (q_lo * nlog_ub_lo)
      push_cast [Nat.cast_sub hpq_lo.le] at hdiv
      have hrew : (101 : ℝ) * ((1 - (p_lo : ℝ) / (q_lo : ℝ)) / ((nlog_ub_lo : ℝ) / 10000)) =
          (101 * 10000 * ((q_lo : ℝ) - (p_lo : ℝ)) * 10000 / ((q_lo : ℝ) * (nlog_ub_lo : ℝ))) / 10000 := by
        field_simp [(by positivity : (q_lo : ℝ) ≠ 0), (by positivity : (nlog_ub_lo : ℝ) ≠ 0)]; try ring
      linarith
    · simp only [Nat.cast_zero, zero_div]; exact hL_pos.le
  by_cases hemp : L_hi_s < L_from_y
  · exfalso
    have hlt : (L_hi_s : ℝ) < (L_from_y : ℝ) := by exact_mod_cast hemp
    linarith
  · set L_lo_s := max L_lo_0 L_from_y
    have hL_lo_s_pos : 0 < L_lo_s := lt_of_lt_of_le hL_lo_0_pos (le_max_left _ _)
    have hL_lo_eff : (L_lo_s : ℝ) / 10000 ≤ L := by
      dsimp only [L_lo_s]; rcases max_choice L_lo_0 L_from_y with h | h <;> rw [h]
      · exact hL_lo
      · exact hL_from_y
    set one_m_r_ub := ((q_lo - p_lo) * 10000 * 10000 + q_lo * L_lo_s - 1) / (q_lo * L_lo_s)
    set r_min_s := max 9518 (10000 - one_m_r_ub)
    have hr_min_pos : 0 < r_min_s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr_ge : (r_min_s : ℝ) / 10000 ≤ r := by
      dsimp only [r_min_s]; rcases max_choice 9518 (10000 - one_m_r_ub) with h | h <;> rw [h]
      · linarith
      · by_cases hbig : 10000 ≤ one_m_r_ub
        · have : 10000 - one_m_r_ub = 0 := by omega
          rw [this]; simp only [Nat.cast_zero, zero_div]; exact hrpos.le
        · rw [Nat.cast_sub (by omega : one_m_r_ub ≤ 10000)]
          have h1mr_eq : 1 - r = (1 - r ^ n) / L := by unfold L LSaddle; field_simp [h1mr.ne', h1mrn.ne']
          have h1mr_ub : 1 - r ≤ ((q_lo - p_lo : ℕ) : ℝ) / (q_lo : ℝ) / ((L_lo_s : ℝ) / 10000) := by
            rw [h1mr_eq]
            apply div_le_div₀ (by positivity) _ (by positivity) hL_lo_eff
            rw [Nat.cast_sub hpq_lo.le, sub_div, div_self (by positivity : (q_lo : ℝ) ≠ 0)]; linarith
          have hceil := real_le_ceil_div ((q_lo - p_lo) * 10000 * 10000) (q_lo * L_lo_s) (Nat.mul_pos hq_lo_pos hL_lo_s_pos)
          push_cast at hceil
          have hrew : ((q_lo - p_lo : ℕ) : ℝ) / (q_lo : ℝ) / ((L_lo_s : ℝ) / 10000) =
              (((q_lo - p_lo : ℕ) : ℝ) * 10000 * 10000 / ((q_lo : ℝ) * (L_lo_s : ℝ))) / 10000 := by
            field_simp [(by positivity : (q_lo : ℝ) ≠ 0), (by positivity : (L_lo_s : ℝ) ≠ 0)]; try ring
          push_cast; linarith
    set n_over_L_s := if p_hi < q_hi then (r_min_s * nlog_lb_hi * q_hi) / (10000 * (q_hi - p_hi)) else 10000
    have hn_L : (n_over_L_s : ℝ) / 10000 ≤ (n : ℝ) / L := by
      dsimp only [n_over_L_s]; split_ifs with hlt
      · have hlog_lb := hlog_hi hlt
        set z1 := -Real.log ((p_hi : ℝ) / (q_hi : ℝ))
        have hp_hi_pos : 0 < p_hi := by
          by_contra h0; push Not at h0; have : p_hi = 0 := by omega
          subst this; simp at hy_hi; linarith
        have hz1_pos : 0 < z1 := by
          dsimp only [z1]
          have hlt1 : (p_hi : ℝ) / (q_hi : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)
          linarith [Real.log_neg (div_pos (by positivity) (by positivity)) hlt1]
        have hz1_le_z : z1 ≤ z := by
          dsimp only [z, z1]; linarith [Real.log_le_log hrn_pos hy_hi]
        have hanti := one_sub_exp_div_anti hz1_pos hz1_le_z
        rw [hexp_z, show Real.exp (-z1) = (p_hi : ℝ) / (q_hi : ℝ) by dsimp only [z1]; rw [neg_neg, Real.exp_log (div_pos (by positivity) (by positivity))]] at hanti
        have h1 : r * (z / (1 - r ^ n)) ≤ (n : ℝ) / L := by
          have h2 : r * z ≤ (n : ℝ) * (1 - r) := by rw [hz_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n, hr_log_le_1mr]
          have h3 : r * z / (1 - r ^ n) ≤ (n : ℝ) * (1 - r) / (1 - r ^ n) := div_le_div_of_nonneg_right h2 h1mrn.le
          have hrew : (n : ℝ) / L = (n : ℝ) * (1 - r) / (1 - r ^ n) := by unfold L LSaddle; field_simp [h1mr.ne', h1mrn.ne']
          rw [hrew]; linarith [show r * (z / (1 - r ^ n)) = r * z / (1 - r ^ n) by ring]
        have h2 : z1 / (1 - (p_hi : ℝ) / (q_hi : ℝ)) ≤ z / (1 - r ^ n) := by
          have h1m : 0 < 1 - (p_hi : ℝ) / (q_hi : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hlt
          rw [div_le_div_iff₀ h1m h1mrn]
          rw [div_le_div_iff₀ hz_pos hz1_pos] at hanti; linarith
        have h3 : ((r_min_s : ℝ) / 10000) * (((nlog_lb_hi : ℝ) / 10000) / (1 - (p_hi : ℝ) / (q_hi : ℝ))) ≤ r * (z / (1 - r ^ n)) := by
          have h1m : 0 < 1 - (p_hi : ℝ) / (q_hi : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hlt
          exact mul_le_mul hr_ge (le_trans (div_le_div_of_nonneg_right hlog_lb h1m.le) h2) (by positivity) hrpos.le
        have hdiv := nat_div_le_real (r_min_s * nlog_lb_hi * q_hi) (10000 * (q_hi - p_hi))
        push_cast [Nat.cast_sub hlt.le] at hdiv
        have hrew : ((r_min_s : ℝ) / 10000) * (((nlog_lb_hi : ℝ) / 10000) / (1 - (p_hi : ℝ) / (q_hi : ℝ))) =
            ((r_min_s : ℝ) * (nlog_lb_hi : ℝ) * (q_hi : ℝ) / (10000 * ((q_hi : ℝ) - (p_hi : ℝ)))) / 10000 := by
          have hne : (q_hi : ℝ) - (p_hi : ℝ) ≠ 0 := by
            have : (p_hi : ℝ) < (q_hi : ℝ) := by exact_mod_cast hlt
            linarith
          field_simp [(by positivity : (q_hi : ℝ) ≠ 0), hne]; try ring
        linarith
      · norm_num
        exact (one_le_div hL_pos).mpr (LSaddle_le_n hrpos.le hr1)
    set n_min_s := max 1010000 ((n_over_L_s * L_lo_s) / 10000)
    have hn_min_pos : 0 < n_min_s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hn_ge : (n_min_s : ℝ) / 10000 ≤ (n : ℝ) := by
      dsimp only [n_min_s]; rcases max_choice 1010000 ((n_over_L_s * L_lo_s) / 10000) with h | h <;> rw [h]
      · have : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        push_cast; linarith
      · have hdiv := nat_div_le_real (n_over_L_s * L_lo_s) 10000; push_cast at hdiv
        have h1 : ((n_over_L_s : ℝ) / 10000) * ((L_lo_s : ℝ) / 10000) ≤ ((n : ℝ) / L) * L :=
          mul_le_mul hn_L hL_lo_eff (by positivity) (by positivity)
        rw [div_mul_cancel₀ _ hL_pos.ne'] at h1
        have hrew : ((n_over_L_s : ℝ) * (L_lo_s : ℝ) / 10000) / 10000 =
            ((n_over_L_s : ℝ) / 10000) * ((L_lo_s : ℝ) / 10000) := by ring
        linarith
    set g_c_s := if 0 < p_lo then
        let rat_ub := (nlog_ub_lo * q_lo + (q_lo - p_lo) - 1) / (q_lo - p_lo)
        let g_c_2 := (2 * rat_ub * rat_ub * rat_ub + 900000000 - 1) / 900000000
        min 24000 g_c_2
      else 24000
    set sqrt_fac_s := isqrtCeil ((g_c_s * 100000000 + 62830) / 62831)
    have hsqrt_g : Real.sqrt (gSaddle n r / (2 * Real.pi)) ≤ ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) :=
      checkCell_g_bound hrpos hr1 hq_lo_pos hpq_lo hy_lo hlog_lo hL_pos hn1
    set om_lo_s := ((q_hi - p_hi) * 10000) / q_hi
    have hom_le : (om_lo_s : ℝ) / 10000 ≤ 1 - r ^ n := by
      have hdiv := nat_div_le_real ((q_hi - p_hi) * 10000) q_hi
      push_cast [Nat.cast_sub hpq_hi] at hdiv
      have h1 : (((q_hi : ℝ) - (p_hi : ℝ)) * 10000 / (q_hi : ℝ)) / 10000 = 1 - (p_hi : ℝ) / (q_hi : ℝ) := by
        field_simp [(by positivity : (q_hi : ℝ) ≠ 0)]; try ring
      linarith
    set sqL_lo := isqrtCeil (L_lo_s * 10000)
    set sqL_hi := isqrtCeil (L_hi_s * 10000)
    set tjOf : ℕ → ℕ := cellTj p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s n_min_s p_hi q_hi nlog_lb_hi
    have htj_sound : ∀ j : ℕ, Real.sqrt (gSaddle n r / (2 * Real.pi)) * (2 * ∫ θ in ((11 / 20 : ℝ) / LSaddle n r)..Real.pi, Gfn n j r θ) ≤
        (tjOf j : ℝ) / 10000 := fun j =>
      cellTj_sound hrpos hr1 hL_lo_s_pos hq_lo_pos hq_hi_pos hr_min_pos hn_min_pos rfl rfl hL_206
        hL_lo_eff hL_hi hr_ge hy_lo hy_hi hlog_hi hn_L hn_ge hsqrt_g hom_le
    have hchk_loop : ((cellLoop (J0 + 1) tjOf).1 ≤ 2450) ∧ ((cellLoop (J0 + 1) tjOf).2 ≤ 3400) := by
      have hdef : checkCell L_lo_0 L_hi_s J0 p_lo q_lo nlog_ub_lo p_hi q_hi nlog_lb_hi =
          if L_hi_s < L_from_y then true
          else ((cellLoop (J0 + 1) tjOf).1 ≤ 2450) && ((cellLoop (J0 + 1) tjOf).2 ≤ 3400) := rfl
      rw [hdef, if_neg hemp] at hchk
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hchk
    exact checkCell_finish tjOf hrpos hL_206 hg_pos htj_sound hchk_loop

private lemma checkBand_sound {n L_lo_0 L_hi_s J0 : ℕ} {r : ℝ}
    (hn1 : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hL_lo_0_pos : 0 < L_lo_0)
    (hL_lo : (L_lo_0 : ℝ) / 10000 ≤ LSaddle n r) (hL_hi : LSaddle n r ≤ (L_hi_s : ℝ) / 10000)
    (hband : checkBand L_lo_0 L_hi_s J0 = true) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    let g := gSaddle n r
    (∑ j ∈ Finset.Icc 0 J0, dW j * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤ (245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc 0 J0, (if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤
      (340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
  have hcells : ∀ c ∈ yCells, checkCell L_lo_0 L_hi_s J0 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 = true := by
    intro c hc
    have := List.all_eq_true.mp hband c hc
    exact this
  have hnlog : ∀ (p q lb ub : ℕ), (p, q, lb, ub) ∈
      [ (1, 64, 41587, 41590), (1, 16, 27724, 27727), (1, 8, 20793, 20796),
        (1, 4, 13861, 13864),  (3, 8, 9807, 9810),    (1, 2, 6930, 6933),
        (5, 8, 4699, 4702),    (3, 4, 2875, 2878),    (7, 8, 1334, 1337) ] →
      0 < p → 0 < q →
      (lb : ℝ) / 10000 ≤ -Real.log ((p : ℝ) / (q : ℝ)) ∧ -Real.log ((p : ℝ) / (q : ℝ)) ≤ (ub : ℝ) / 10000 := by
    intro p q lb ub hm hp hq
    have h := List.all_eq_true.mp checkNLogs_ok (p, q, lb, ub) hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨neg_log_ge_of_cert hp hq h.1, neg_log_le_of_cert hp hq h.2⟩
  have hrpos : 0 < r := by linarith
  have hy0 : 0 ≤ r ^ n := pow_nonneg hrpos.le n
  have hy1 : r ^ n ≤ 1 := pow_le_one₀ hrpos.le hr1.le
  by_cases h1 : r ^ n ≤ 1 / 64
  · exact checkCell_sound (p_lo := 0) (q_lo := 1) (nlog_ub_lo := 0) (p_hi := 1) (q_hi := 64) (nlog_lb_hi := 41587)
      hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
      (by norm_num; exact hy0) (by norm_num; exact h1) (fun h => by omega)
      (fun _ => (hnlog 1 64 41587 41590 (by simp) (by omega) (by omega)).1)
      (hcells (0, 1, 0, 1, 64, 41587) (by simp [yCells]))
  · by_cases h2 : r ^ n ≤ 1 / 16
    · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
        (by norm_num; linarith) (by norm_num; exact h2)
        (fun _ => ⟨by omega, (hnlog 1 64 41587 41590 (by simp) (by omega) (by omega)).2⟩)
        (fun _ => (hnlog 1 16 27724 27727 (by simp) (by omega) (by omega)).1)
        (hcells (1, 64, 41590, 1, 16, 27724) (by simp [yCells]))
    · by_cases h3 : r ^ n ≤ 1 / 8
      · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
          (by norm_num; linarith) (by norm_num; exact h3)
          (fun _ => ⟨by omega, (hnlog 1 16 27724 27727 (by simp) (by omega) (by omega)).2⟩)
          (fun _ => (hnlog 1 8 20793 20796 (by simp) (by omega) (by omega)).1)
          (hcells (1, 16, 27727, 1, 8, 20793) (by simp [yCells]))
      · by_cases h4 : r ^ n ≤ 1 / 4
        · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
            (by norm_num; linarith) (by norm_num; exact h4)
            (fun _ => ⟨by omega, (hnlog 1 8 20793 20796 (by simp) (by omega) (by omega)).2⟩)
            (fun _ => (hnlog 1 4 13861 13864 (by simp) (by omega) (by omega)).1)
            (hcells (1, 8, 20796, 1, 4, 13861) (by simp [yCells]))
        · by_cases h5 : r ^ n ≤ 3 / 8
          · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
              (by norm_num; linarith) (by norm_num; exact h5)
              (fun _ => ⟨by omega, (hnlog 1 4 13861 13864 (by simp) (by omega) (by omega)).2⟩)
              (fun _ => (hnlog 3 8 9807 9810 (by simp) (by omega) (by omega)).1)
              (hcells (1, 4, 13864, 3, 8, 9807) (by simp [yCells]))
          · by_cases h6 : r ^ n ≤ 1 / 2
            · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
                (by norm_num; linarith) (by norm_num; exact h6)
                (fun _ => ⟨by omega, (hnlog 3 8 9807 9810 (by simp) (by omega) (by omega)).2⟩)
                (fun _ => (hnlog 1 2 6930 6933 (by simp) (by omega) (by omega)).1)
                (hcells (3, 8, 9810, 1, 2, 6930) (by simp [yCells]))
            · by_cases h7 : r ^ n ≤ 5 / 8
              · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
                  (by norm_num; linarith) (by norm_num; exact h7)
                  (fun _ => ⟨by omega, (hnlog 1 2 6930 6933 (by simp) (by omega) (by omega)).2⟩)
                  (fun _ => (hnlog 5 8 4699 4702 (by simp) (by omega) (by omega)).1)
                  (hcells (1, 2, 6933, 5, 8, 4699) (by simp [yCells]))
              · by_cases h8 : r ^ n ≤ 3 / 4
                · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
                    (by norm_num; linarith) (by norm_num; exact h8)
                    (fun _ => ⟨by omega, (hnlog 5 8 4699 4702 (by simp) (by omega) (by omega)).2⟩)
                    (fun _ => (hnlog 3 4 2875 2878 (by simp) (by omega) (by omega)).1)
                    (hcells (5, 8, 4702, 3, 4, 2875) (by simp [yCells]))
                · by_cases h9 : r ^ n ≤ 7 / 8
                  · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
                      (by norm_num; linarith) (by norm_num; exact h9)
                      (fun _ => ⟨by omega, (hnlog 3 4 2875 2878 (by simp) (by omega) (by omega)).2⟩)
                      (fun _ => (hnlog 7 8 1334 1337 (by simp) (by omega) (by omega)).1)
                      (hcells (3, 4, 2878, 7, 8, 1334) (by simp [yCells]))
                  · exact checkCell_sound (p_lo := 7) (q_lo := 8) (nlog_ub_lo := 1337) (p_hi := 1) (q_hi := 1) (nlog_lb_hi := 0)
                      hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
                      (by norm_num; linarith) (by norm_num; exact hy1)
                      (fun _ => ⟨by omega, (hnlog 7 8 1334 1337 (by simp) (by omega) (by omega)).2⟩)
                      (fun h => by omega)
                      (hcells (7, 8, 1337, 1, 1, 0) (by simp [yCells]))

end BorweinH4

theorem OMA.solution : OMA.R_mo_29233_R1_H1_R1_H2_R1.H4 := by
  intro n r hn1 hn2 hr0 hr1
  have hrpos : 0 < r := by linarith
  have hL_ge := BorweinH4.LSaddle_ge_of_r_ge hn1 hr0 hr1
  have hL_le : BorweinH4.LSaddle n r ≤ 7000 :=
    le_trans (BorweinH4.LSaddle_le_n hrpos.le hr1) (by exact_mod_cast hn2)
  dsimp only
  change (∑ j ∈ Finset.Icc 0 (if BorweinH4.LSaddle n r ≤ 26 then 6 else if BorweinH4.LSaddle n r ≤ 54 then 7
        else if BorweinH4.LSaddle n r ≤ 120 then 8 else if BorweinH4.LSaddle n r ≤ 400 then 10
        else if BorweinH4.LSaddle n r ≤ 1500 then 11 else 13),
      BorweinH4.dW j * (2 * ∫ θ in ((11 / 20 : ℝ) / BorweinH4.LSaddle n r)..Real.pi, BorweinH4.Gfn n j r θ)) ≤
      (245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / BorweinH4.gSaddle n r) ∧
    (∑ j ∈ Finset.Icc 0 (if BorweinH4.LSaddle n r ≤ 26 then 6 else if BorweinH4.LSaddle n r ≤ 54 then 7
        else if BorweinH4.LSaddle n r ≤ 120 then 8 else if BorweinH4.LSaddle n r ≤ 400 then 10
        else if BorweinH4.LSaddle n r ≤ 1500 then 11 else 13),
      (if j = 0 then (1 : ℝ) else 3 * BorweinH4.dW j) *
        (2 * ∫ θ in ((11 / 20 : ℝ) / BorweinH4.LSaddle n r)..Real.pi, BorweinH4.Gfn n j r θ)) ≤
      (340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / BorweinH4.gSaddle n r)
  by_cases h1 : BorweinH4.LSaddle n r ≤ 26
  · rw [if_pos h1]
    exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by linarith) (by norm_num; exact h1) BorweinH4.checkBand0_ok
  · rw [if_neg h1]
    by_cases h2 : BorweinH4.LSaddle n r ≤ 54
    · rw [if_pos h2]
      exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by norm_num; linarith) (by norm_num; exact h2) BorweinH4.checkBand1_ok
    · rw [if_neg h2]
      by_cases h3 : BorweinH4.LSaddle n r ≤ 120
      · rw [if_pos h3]
        exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by norm_num; linarith) (by norm_num; exact h3) BorweinH4.checkBand2_ok
      · rw [if_neg h3]
        by_cases h4 : BorweinH4.LSaddle n r ≤ 400
        · rw [if_pos h4]
          exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by norm_num; linarith) (by norm_num; exact h4) BorweinH4.checkBand3_ok
        · rw [if_neg h4]
          by_cases h5 : BorweinH4.LSaddle n r ≤ 1500
          · rw [if_pos h5]
            exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by norm_num; linarith) (by norm_num; exact h5) BorweinH4.checkBand4_ok
          · rw [if_neg h5]
            exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by norm_num; linarith) (by norm_num; exact hL_le) BorweinH4.checkBand5_ok
