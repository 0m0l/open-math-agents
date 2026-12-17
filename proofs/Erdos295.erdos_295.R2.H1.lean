import OMAReductions.R_Erdos295_erdos_295_R2
import Mathlib

-- Credit: @zy32tang
/-
Count primes in (N, 5N/2] by their logarithmic weight. A prime which
occurs as a denominator forces another multiple at least 3N, since the
terms 1/p and 1/(2p) alone cannot cancel the p in the denominator.
Thus every such prime divides the product of the missing small numbers
and the large denominators. Comparing the reciprocal sum to the window
[N, floor(eN)] bounds the number of factors by the additive excess.
-/

open Finset Filter

namespace EgyptianExcess

private lemma egypt_theta : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    c * (N : ℝ) ≤ ∑ p ∈ (Ioc N (5*N/2)).filter Nat.Prime, Real.log (p : ℝ) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 4, by positivity, ?_⟩
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).def
      (show 0 < Real.log 2 / 50 by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max R 50)] with N hN
  obtain ⟨hNR, hN₅₀⟩ := max_le_iff.mp hN
  let x := 5 * (N : ℝ) / 2
  have hx : 50 ≤ x := by unfold x; linarith
  have hx₁ : 1 ≤ x := by linarith
  have hlog := hR x (by unfold x; linarith)
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hx₁), abs_of_nonneg (Real.sqrt_nonneg x)] at hlog
  have hsmall : Real.sqrt x * Real.log x ≤ x * Real.log 2 / 50 := by
    calc
      _ ≤ Real.sqrt x * (Real.log 2 / 50 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
      _ = (Real.sqrt x)^2 * Real.log 2 / 50 := by ring
      _ = _ := by rw [Real.sq_sqrt (by linarith : 0 ≤ x)]
  have hshift : Real.log (x + 2) ≤ 2 * (Real.sqrt x * Real.log x) := by
    calc
      _ ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by
        have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx₁
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.log_nonneg hx₁) hs)
          (by norm_num)
  have lower : 9 / 10 * x * Real.log 2 ≤ Chebyshev.theta x := by
    linarith only [Chebyshev.theta_ge' hx₁, hsmall, hshift,
      mul_le_mul_of_nonneg_right hx h₂.le]
  have upper := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) N)
  have h₄ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h₄] at upper
  have hf : ⌊x⌋₊ = 5 * N / 2 := by
    simpa [x] using Nat.floor_div_eq_div (K := ℝ) (5 * N) 2
  have split : Chebyshev.theta x = Chebyshev.theta N +
      ∑ p ∈ (Ioc N (5*N/2)).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    rw [hf, Nat.floor_natCast, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le N) (by omega : N ≤ 5*N/2)]
    simp only [sum_filter, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  unfold x at lower split
  linarith only [lower, upper, split]

private lemma egypt_prime {N p : ℕ} (S : Finset ℕ) (hN : 5 ≤ N) (hs : ∀ y ∈ S, N ≤ y)
    (one : (∑ y ∈ S, 1 / (y : ℝ)) = 1) (hp : p.Prime) (hpn : N ≤ p) (mem : p ∈ S) :
    ∃ y ∈ S, 3 * N ≤ y ∧ p ∣ y := by
  by_contra none
  let T := (S.erase p).erase (2 * p)
  let M := ∏ y ∈ T, y
  have rest (y : ℕ) (hy : y ∈ T) : y ∈ S :=
    mem_of_mem_erase (mem_of_mem_erase hy)
  have no_dvd : ¬ p ∣ M := by
    apply hp.prime.not_dvd_finsetProd
    intro y hy hd
    have yl := hs y (rest y hy)
    have yu : y < 3 * N := lt_of_not_ge fun h => none ⟨y, rest y hy, h, hd⟩
    obtain ⟨h2, hy'⟩ := mem_erase.mp hy
    have h1 := (mem_erase.mp hy').1
    obtain ⟨k, hk⟩ := hd
    change y = p * k at hk
    have : k < 3 := by
      by_contra! h
      have := Nat.mul_le_mul hpn h
      nlinarith
    interval_cases k <;> simp [mul_two] at hk <;> omega
  let g := fun y : ℕ => 1 / (y : ℝ)
  let A := ∑ y ∈ T, M / y
  have clearDen : (M : ℝ) * (∑ y ∈ T, g y) = (A : ℝ) := by
    unfold A
    rw [Finset.mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun y hy => ?_
    have hy0 : (y : ℝ) ≠ 0 := by
      have := hs y (rest y hy)
      exact_mod_cast (show y ≠ 0 by omega)
    have hd : y ∣ M := Finset.dvd_prod_of_mem (fun a => a) hy
    rw [show g y = 1 / (y : ℝ) from rfl, mul_one_div, div_eq_iff hy0]
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ep : 2 * (p : ℝ) * g p = 2 := by unfold g; field_simp
  change (∑ y ∈ S, g y) = 1 at one
  rw [← sum_erase_add S g mem] at one
  have sc := congrArg (fun x : ℝ => 2 * (p : ℝ) * x) one
  rw [mul_add, ep, mul_one] at sc
  have split : ∃ k : ℕ, 2 ≤ k ∧ k ≤ 3 ∧
      2 * (p : ℝ) * (∑ y ∈ T, g y) + k = 2 * p := by
    by_cases h2 : 2 * p ∈ S.erase p
    · have ep2 : 2 * (p : ℝ) * g (2 * p) = 1 := by unfold g; push_cast; field_simp
      rw [← sum_erase_add _ g h2, mul_add, ep2] at sc
      refine ⟨3, by decide, le_rfl, ?_⟩
      unfold T
      push_cast
      linarith
    · refine ⟨2, le_rfl, by decide, ?_⟩
      simpa only [T, erase_eq_of_notMem h2, Nat.cast_ofNat] using sc
  obtain ⟨k, hk, hk', eq⟩ := split
  have key : 2 * p * A + k * M = 2 * p * M := by
    have realEq : 2 * (p : ℝ) * A + k * (M : ℝ) = 2 * p * (M : ℝ) := by
      rw [← clearDen]
      linear_combination (M : ℝ) * eq
    exact_mod_cast realEq
  have div : p ∣ k * M := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left p 2) A)).mp
    rw [key]
    exact dvd_mul_of_dvd_left (dvd_mul_left p 2) M
  have := Nat.le_of_dvd (by omega : 0 < k) ((hp.dvd_mul.mp div).resolve_right no_dvd)
  omega

private lemma egypt_cover {N Y : ℕ} (S : Finset ℕ) (hN : 5 ≤ N) (hY : N ≤ Y)
    (hs : ∀ y ∈ S, N ≤ y ∧ y ≤ Y)
    (h : ∀ p : ℕ, p.Prime → N ≤ p → p ∈ S → ∃ y ∈ S, 3 * N ≤ y ∧ p ∣ y) :
    (∑ p ∈ (Ioc N (5 * N / 2)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (((Icc N (5 * N / 2) \ S).card : ℝ) + ((S.filter (fun y => 3 * N ≤ y)).card : ℝ)) *
        Real.log (3 * (Y : ℝ)) := by
  let P := (Ioc N (5 * N / 2)).filter Nat.Prime
  let A := Icc N (5 * N / 2) \ S
  let B := S.filter (fun y => 3 * N ≤ y)
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have hd : (∏ p ∈ P, p) ∣ (∏ x ∈ A, x) * (∏ y ∈ B, y) := by
    refine prod_primes_dvd _ (fun p hp => (hP p hp).prime) ?_
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    by_cases hpS : p ∈ S
    · obtain ⟨y, hy, hy₁, hy₂⟩ := h p (hP p hp) hp₁.le hpS
      have hyB : y ∈ B := mem_filter.mpr ⟨hy, hy₁⟩
      exact dvd_mul_of_dvd_right (hy₂.trans (dvd_prod_of_mem (fun x => x) hyB)) _
    · have hpA : p ∈ A := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hp₁.le, hp₂⟩, hpS⟩
      exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun x => x) hpA) _
  have bound (T : Finset ℕ) (ht : ∀ t ∈ T, 0 < t ∧ t ≤ 3 * Y) :
      0 < (∏ t ∈ T, t) ∧ (∏ t ∈ T, t) ≤ (3 * Y) ^ T.card :=
    ⟨prod_pos (fun t ht' => (ht t ht').1), prod_le_pow_card _ _ _ (fun t ht' => (ht t ht').2)⟩
  have hA := bound A fun x hx => by
    obtain ⟨_, _⟩ := mem_Icc.mp (mem_sdiff.mp hx).1
    omega
  have hB := bound B fun y hy => by
    obtain ⟨_, _⟩ := hs y (mem_filter.mp hy).1
    omega
  have hle : (∏ p ∈ P, p) ≤ (3 * Y) ^ (A.card + B.card) := by
    rw [pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos hA.1 hB.1) hd).trans (Nat.mul_le_mul hA.2 hB.2)
  have hpos : ∀ p ∈ P, 0 < (p : ℝ) := fun p hp => by exact_mod_cast (hP p hp).pos
  have hle' : (∏ p ∈ P, (p : ℝ)) ≤ (3 * (Y : ℝ)) ^ (A.card + B.card) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hle
  have hlog := Real.log_le_log (prod_pos hpos) hle'
  rw [Real.log_prod (fun p hp => (hpos p hp).ne'), Real.log_pow, Nat.cast_add] at hlog
  exact hlog

private lemma reciprocal_window {N M : ℕ} (hN : 0 < N) (hm : N ≤ M) :
    (∑ j ∈ Icc N M, 1 / (j : ℝ)) ≤ 1 / N + Real.log (M : ℝ) - Real.log N := by
  induction M, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have pos : 0 < (m : ℝ) := by exact_mod_cast hN.trans_le hm
    have cut : Icc N (m+1) = insert (m+1) (Icc N m) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have step := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / (m+1) by positivity)
    rw [Real.log_div pos.ne' (by positivity)] at step
    have split : (m : ℝ) / (m + 1) + 1 / (m + 1) = 1 := by
      rw [← add_div, div_self (by positivity)]
    rw [cut, sum_insert (by simp), Nat.cast_succ]
    linarith

/-- The linear penalty at the cutoff eN vanishes there. Missing small
denominators and present large denominators each cost at least 1/20. -/
private lemma egypt_balance {N : ℕ} (S : Finset ℕ) (hN : 5 ≤ N)
    (hs : ∀ y ∈ S, N ≤ y) (one : (∑ y ∈ S, 1 / (y : ℝ)) = 1) :
    (((Icc N (5*N/2) \ S).card : ℝ) + ((S.filter (fun y => 3*N ≤ y)).card : ℝ)) ≤
      20 * ((S.card : ℝ) - (Real.exp 1 - 1) * N + 4) := by
  let e := Real.exp 1
  have el : 27 / 10 ≤ e := by unfold e; linarith [Real.exp_one_gt_d9]
  have eu : e ≤ 28 / 10 := by unfold e; linarith [Real.exp_one_lt_d9]
  have pn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let m := ⌊e * N⌋₊
  let T := Icc N m
  let w (y : ℕ) := e * N / (y : ℝ) - 1
  have hm : N ≤ m := Nat.le_floor (by nlinarith)
  have floor : (m : ℝ) ≤ e * N := Nat.floor_le (by nlinarith)
  have pos (y : ℕ) (h : N ≤ y) : 0 < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have sum (U : Finset ℕ) : (∑ y ∈ U, w y) =
      e * N * (∑ y ∈ U, 1 / (y : ℝ)) - U.card := by
    simp only [w, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum, ← mul_div_assoc]
  have upper : (∑ y ∈ T, w y) ≤ (N : ℝ) + 4 := by
    have logs : Real.log (m : ℝ) ≤ 1 + Real.log N := by
      rw [Real.log_le_iff_le_exp (pos m hm), Real.exp_add, Real.exp_log pn]
      exact floor
    have harm : (∑ y ∈ T, 1 / (y : ℝ)) ≤ 1 / N + 1 := by
      exact (reciprocal_window (by omega) hm).trans (by linarith)
    have many : e * N - N ≤ (T.card : ℝ) := by
      unfold T
      rw [Nat.card_Icc, Nat.cast_sub (by omega : N ≤ m+1), Nat.cast_add, Nat.cast_one]
      linarith [show e * N < (m : ℝ) + 1 from Nat.lt_floor_add_one _]
    have mul := mul_le_mul_of_nonneg_left harm (show 0 ≤ e * N by nlinarith)
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one, mul_div_cancel_right₀ _ pn.ne'] at mul
    rw [sum]
    linarith
  have miss : (((Icc N (5*N/2) \ S).card : ℝ) / 20) ≤ ∑ y ∈ T \ S, w y := by
    let A := Icc N (5*N/2) \ S
    have sub : A ⊆ T \ S := by
      intro y hy
      obtain ⟨h, hn⟩ := mem_sdiff.mp hy
      obtain ⟨lo, up⟩ := mem_Icc.mp h
      have he : 2 * (y : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast (by omega : 2*y ≤ 5*N)
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨lo, Nat.le_floor (by nlinarith)⟩, hn⟩
    calc
      _ = ∑ _y ∈ A, (1 / 20 : ℝ) := by simp [A, div_eq_mul_inv]
      _ ≤ ∑ y ∈ A, w y := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨lo, up⟩ := mem_Icc.mp (mem_sdiff.mp hy).1
        have he : 2 * (y : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast (by omega : 2*y ≤ 5*N)
        apply le_sub_iff_add_le.mpr
        apply (le_div_iff₀ (pos y lo)).mpr
        nlinarith
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg sub ?_
        intro y hy _
        obtain ⟨lo, up⟩ := mem_Icc.mp (mem_sdiff.mp hy).1
        exact sub_nonneg.mpr ((one_le_div (pos y lo)).mpr ((Nat.cast_le.mpr up).trans floor))
  have tail : (((S.filter (fun y => 3*N ≤ y)).card : ℝ) / 20) ≤ -(∑ y ∈ S \ T, w y) := by
    let A := S.filter (fun y => 3*N ≤ y)
    have sub : A ⊆ S \ T := by
      intro y hy
      obtain ⟨hyS, lo⟩ := mem_filter.mp hy
      have he : 3 * (N : ℝ) ≤ y := by exact_mod_cast lo
      refine mem_sdiff.mpr ⟨hyS, fun h => ?_⟩
      have up : (y : ℝ) ≤ m := Nat.cast_le.mpr (mem_Icc.mp h).2
      nlinarith
    rw [← sum_neg_distrib]
    calc
      _ = ∑ _y ∈ A, (1 / 20 : ℝ) := by simp [A, div_eq_mul_inv]
      _ ≤ ∑ y ∈ A, -w y := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨hyS, lo⟩ := mem_filter.mp hy
        have he : 3 * (N : ℝ) ≤ y := by exact_mod_cast lo
        unfold w
        rw [neg_sub, le_sub_comm]
        apply (div_le_iff₀ (pos y (hs y hyS))).mpr
        nlinarith
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg sub ?_
        intro y hy _
        obtain ⟨hyS, ht⟩ := mem_sdiff.mp hy
        have h : m < y := lt_of_not_ge fun h => ht (mem_Icc.mpr ⟨hs y hyS, h⟩)
        have he : e * N < (y : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (show m+1 ≤ y from h))
        exact neg_nonneg.mpr (sub_nonpos.mpr ((div_le_one (pos y (hs y hyS))).mpr he.le))
  have ht := sum_inter_add_sum_sdiff T S w
  have hsum := sum_inter_add_sum_sdiff S T w
  rw [inter_comm S T, sum S, one, mul_one] at hsum
  change _ ≤ 20 * ((S.card : ℝ) - (e - 1) * N + 4)
  linarith only [upper, miss, tail, ht, hsum]

end EgyptianExcess

open EgyptianExcess

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R2.H1 := by
  obtain ⟨c, hc, lower⟩ := egypt_theta
  refine ⟨c / 20, by positivity, ?_⟩
  filter_upwards [lower, eventually_ge_atTop 5] with N mass hN
  intro Y S hY bounds one
  have hs : ∀ y ∈ S, N ≤ y := fun y h => (bounds y h).1
  have cover := egypt_cover S hN hY bounds (fun p hp hn mem => egypt_prime S hN hs one hp hn mem)
  have count := egypt_balance S hN hs one
  have logpos : 0 ≤ Real.log (3 * (Y : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Y by omega))
  linarith only [mass.trans cover, mul_le_mul_of_nonneg_right count logpos]
