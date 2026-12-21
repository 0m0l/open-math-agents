import OMAReductions.R_mo_107534_R3

/-!
# Proof of mo-107534.R3.H1

Uniform proof for all n >= 4 and 0 <= x <= 1 via fourth-order Euler-Maclaurin
on [1/N, 1] (N = n + 1), where the logarithmic power integrands are smooth with
no singularity at 0.
-/

namespace Mo107534H1

open Finset MeasureTheory intervalIntegral

noncomputable def F (p A B C t : ℝ) : ℝ :=
  t ^ p * (A * (Real.log t) ^ 2 + B * Real.log t + C)

def prod4 (p : ℝ) : ℝ := p * (p - 1) * (p - 2) * (p - 3)

def prod4' (p : ℝ) : ℝ :=
  (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
  p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)

def prod4'' (p : ℝ) : ℝ :=
  2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
       p * (p - 3) + p * (p - 2) + p * (p - 1))

noncomputable def fourthF (p A B C : ℝ) : ℝ → ℝ :=
  F (p - 4) (prod4 p * A) (prod4 p * B + 2 * prod4' p * A)
    (prod4 p * C + prod4' p * B + prod4'' p * A)

lemma contOn_F_pos (p A B C a b : ℝ) (ha : 0 < a) :
    ContinuousOn (F p A B C) (Set.Icc a b) := by
  have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht => (lt_of_lt_of_le ha ht.1).ne'
  have hr : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc a b) :=
    ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (hne t ht))
  have hl : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono (fun t ht => hne t ht)
  exact hr.mul (((continuousOn_const.mul (hl.pow 2)).add
    (continuousOn_const.mul hl)).add continuousOn_const)

lemma hasDerivAt_F (p A B C t : ℝ) (ht : 0 < t) :
    HasDerivAt (F p A B C) (F (p - 1) (p * A) (2 * A + p * B) (B + p * C) t) t :=
  PowerSumCurvatureRegion.derivF p A B C t ht

lemma integral_F_pos (p A B C r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hp : p + 1 ≠ 0) :
    let s := p + 1
    let a := A / s
    let b := (B - 2 * a) / s
    let c := (C - b) / s
    (∫ t in r..1, F p A B C t) = c - F s a b c r := by
  intro s a b c
  have hs : s ≠ 0 := hp
  have hderiv : ∀ t ∈ Set.Ioo r 1, HasDerivAt (F s a b c) (F p A B C t) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hr ht.1
    have h := hasDerivAt_F s a b c t ht0
    have e0 : s - 1 = p := by dsimp [s]; ring
    have e1 : s * a = A := by dsimp [a]; field_simp [hs]
    have e2 : 2 * a + s * b = B := by dsimp [b]; field_simp [hs]; ring
    have e3 : b + s * c = C := by dsimp [c]; field_simp [hs]; ring
    simpa [e0, e1, e2, e3] using h
  have hint : IntervalIntegrable (F p A B C) volume r 1 :=
    (contOn_F_pos p A B C r 1 hr).intervalIntegrable_of_Icc hr1
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hr1
    (contOn_F_pos s a b c r 1 hr) hderiv hint
  have h1 : F s a b c 1 = c := by simp [F]
  simpa [h1] using hftc

lemma integral_F0 (x N : ℝ) (hN : 1 ≤ N) (hx : 0 ≤ x) :
    (∫ t in (1 / N)..1, F x 0 0 1 t) = (1 - (1 / N) ^ (x + 1)) / (x + 1) := by
  have hN0 : 0 < N := by linarith
  have hr : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hs : x + 1 ≠ 0 := by linarith
  rw [integral_F_pos x 0 0 1 (1 / N) hr hr1 hs]
  dsimp only [F]
  field_simp [hs]
  ring

lemma integral_F1 (x N : ℝ) (hN : 1 ≤ N) (hx : 0 ≤ x) :
    (∫ t in (1 / N)..1, F x 0 (-1) 0 t) =
      (1 - (1 / N) ^ (x + 1)) / (x + 1) ^ 2 - (1 / N) ^ (x + 1) * Real.log N / (x + 1) := by
  have hN0 : 0 < N := by linarith
  have hr : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hs : x + 1 ≠ 0 := by linarith
  rw [integral_F_pos x 0 (-1) 0 (1 / N) hr hr1 hs]
  dsimp only [F]
  rw [Real.log_div one_ne_zero hN0.ne', Real.log_one, zero_sub]
  field_simp [hs]
  ring

lemma integral_F2 (x N : ℝ) (hN : 1 ≤ N) (hx : 0 ≤ x) :
    (∫ t in (1 / N)..1, F x 1 0 0 t) =
      2 * (1 - (1 / N) ^ (x + 1)) / (x + 1) ^ 3 -
      2 * (1 / N) ^ (x + 1) * Real.log N / (x + 1) ^ 2 -
      (1 / N) ^ (x + 1) * (Real.log N) ^ 2 / (x + 1) := by
  have hN0 : 0 < N := by linarith
  have hr : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hs : x + 1 ≠ 0 := by linarith
  rw [integral_F_pos x 1 0 0 (1 / N) hr hr1 hs]
  dsimp only [F]
  rw [Real.log_div one_ne_zero hN0.ne', Real.log_one, zero_sub]
  field_simp [hs]
  ring

lemma integral_rpow_x_sub_4_le (x N : ℝ) (hN : 1 ≤ N) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ t in (1 / N)..1, t ^ (x - 4)) ≤ N ^ 4 * (1 / N) ^ (x + 1) / 2 := by
  have hN0 : 0 < N := by linarith
  have hr : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hs : x - 4 + 1 ≠ 0 := by linarith
  have hF : (fun t : ℝ => t ^ (x - 4)) = F (x - 4) 0 0 1 := by
    funext t; simp [F]
  rw [hF, integral_F_pos (x - 4) 0 0 1 (1 / N) hr hr1 hs]
  dsimp only [F]
  have hpow : (1 / N) ^ (x - 4 + 1) = N ^ 4 * (1 / N) ^ (x + 1) := by
    have h1 : (1 / N) ^ (x + 1) = N ^ (-(x + 1)) := by
      rw [one_div, Real.inv_rpow hN0.le, ← Real.rpow_neg hN0.le]
    have h2 : (1 / N) ^ (x - 4 + 1) = N ^ (-(x - 4 + 1)) := by
      rw [one_div, Real.inv_rpow hN0.le, ← Real.rpow_neg hN0.le]
    rw [h1, h2, ← Real.rpow_natCast N 4, ← Real.rpow_add hN0]
    congr 1; push_cast; ring
  have hval : (1 - (0 - 2 * (0 / (x - 4 + 1))) / (x - 4 + 1)) / (x - 4 + 1) -
      (1 / N) ^ (x - 4 + 1) * (0 / (x - 4 + 1) * Real.log (1 / N) ^ 2 +
        (0 - 2 * (0 / (x - 4 + 1))) / (x - 4 + 1) * Real.log (1 / N) +
        (1 - (0 - 2 * (0 / (x - 4 + 1))) / (x - 4 + 1)) / (x - 4 + 1)) =
      (N ^ 4 * (1 / N) ^ (x + 1) - 1) / (3 - x) := by
    rw [hpow]
    have h3x : 3 - x ≠ 0 := by linarith
    have heq : x - 4 + 1 = -(3 - x) := by ring
    rw [heq]
    field_simp [h3x]
    ring
  rw [hval]
  have h3x : (2 : ℝ) ≤ 3 - x := by linarith
  have hpos : 0 < N ^ 4 * (1 / N) ^ (x + 1) := by positivity
  calc
    (N ^ 4 * (1 / N) ^ (x + 1) - 1) / (3 - x)
        ≤ N ^ 4 * (1 / N) ^ (x + 1) / (3 - x) := by
          apply div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ ≤ N ^ 4 * (1 / N) ^ (x + 1) / 2 :=
          div_le_div_of_nonneg_left hpos.le (by norm_num) h3x

lemma sum_trap_endpoints (f : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Icc 1 n, (f i + f (i + 1)) / 2) =
      (∑ k ∈ Icc 1 n, f k) + f (n + 1) / 2 - f 1 / 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp; ring
    · have hm1 : 1 ≤ m := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih hm1]
      ring

lemma sum_telescope_Icc (f : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Icc 1 n, (f (i + 1) - f i)) = f (n + 1) - f 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih (by omega)]
      ring

lemma intervalIntegrable_Icc (g : ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hi : ∀ i ∈ Icc 1 n, IntervalIntegrable g volume (a i) (a (i + 1))) :
    IntervalIntegrable g volume (a 1) (a (n + 1)) := by
  revert hi
  induction n with
  | zero => omega
  | succ m ih =>
    intro hi
    by_cases hm : m = 0
    · subst hm; exact hi 1 (by simp)
    · exact (ih (by omega) (fun i h => hi i (mem_Icc.mpr ⟨(mem_Icc.mp h).1,
        by have := (mem_Icc.mp h).2; omega⟩))).trans
        (hi (m + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩))

lemma sum_integral_Icc (g : ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hi : ∀ i ∈ Icc 1 n, IntervalIntegrable g volume (a i) (a (i + 1))) :
    (∑ i ∈ Icc 1 n, ∫ t in a i..a (i + 1), g t) = ∫ t in a 1..a (n + 1), g t := by
  revert hi
  induction n with
  | zero => omega
  | succ m ih =>
    intro hi
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hsub : ∀ i ∈ Icc 1 m, IntervalIntegrable g volume (a i) (a (i + 1)) :=
        fun i h => hi i (mem_Icc.mpr ⟨(mem_Icc.mp h).1, le_trans (mem_Icc.mp h).2 (Nat.le_succ m)⟩)
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih hm1 hsub]
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_Icc g a m hm1 hsub)
        (hi (m + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩))

lemma fourth_error_tail (n : ℕ) (hn : 1 ≤ n) (p A B C : ℝ) :
    let N : ℝ := (n : ℝ) + 1
    let rem : ℝ :=
      ((∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) + C / 2) / N -
        ((∫ t in (1 / N)..1, F p A B C t) + F p A B C (1 / N) / (2 * N) +
          (F (p - 1) (p * A) (2 * A + p * B) (B + p * C) 1 -
           F (p - 1) (p * A) (2 * A + p * B) (B + p * C) (1 / N)) / (12 * N ^ 2))
    |rem| ≤ (∫ t in (1 / N)..1, |fourthF p A B C t|) / (384 * N ^ 4) := by
  intro N rem
  let M : ℕ := n + 1
  have hM : 0 < M := Nat.succ_pos n
  have hMN : (M : ℝ) = N := by dsimp [M, N]; push_cast; ring
  have hN0 : 0 < N := by dsimp [N]; positivity
  have hr0 : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr (by dsimp [N]; linarith)
  let a1 := p * A
  let b1 := 2 * A + p * B
  let c1 := B + p * C
  let a2 := (p - 1) * a1
  let b2 := 2 * a1 + (p - 1) * b1
  let c2 := b1 + (p - 1) * c1
  let a3 := (p - 1 - 1) * a2
  let b3 := 2 * a2 + (p - 1 - 1) * b2
  let c3 := b2 + (p - 1 - 1) * c2
  let a4 := (p - 1 - 1 - 1) * a3
  let b4 := 2 * a3 + (p - 1 - 1 - 1) * b3
  let c4 := b3 + (p - 1 - 1 - 1) * c3
  have h4eq : F (p - 1 - 1 - 1 - 1) a4 b4 c4 = fourthF p A B C := by
    funext t
    dsimp [F, fourthF, prod4, prod4', prod4'', a4, b4, c4, a3, b3, c3, a2, b2, c2, a1, b1, c1]
    rw [show p - 1 - 1 - 1 - 1 = p - 4 by ring]
    ring
  let f0 := F p A B C
  let f1 := F (p - 1) a1 b1 c1
  let f2 := F (p - 1 - 1) a2 b2 c2
  let f3 := F (p - 1 - 1 - 1) a3 b3 c3
  let f4 := fourthF p A B C
  have hc0 : ContinuousOn f0 (Set.Icc (1 / N) 1) := contOn_F_pos _ _ _ _ _ _ hr0
  have hc1 : ContinuousOn f1 (Set.Icc (1 / N) 1) := contOn_F_pos _ _ _ _ _ _ hr0
  have hc2 : ContinuousOn f2 (Set.Icc (1 / N) 1) := contOn_F_pos _ _ _ _ _ _ hr0
  have hc3 : ContinuousOn f3 (Set.Icc (1 / N) 1) := contOn_F_pos _ _ _ _ _ _ hr0
  have hc4 : ContinuousOn f4 (Set.Icc (1 / N) 1) := contOn_F_pos _ _ _ _ _ _ hr0
  have hi4 : IntervalIntegrable f4 volume (1 / N) 1 := hc4.intervalIntegrable_of_Icc hr1
  have hi0 : IntervalIntegrable f0 volume (1 / N) 1 := hc0.intervalIntegrable_of_Icc hr1
  let pt : ℕ → ℝ := fun i => (i : ℝ) / N
  have hpt_mem : ∀ i, 1 ≤ i → i ≤ n + 1 → pt i ∈ Set.Icc (1 / N) 1 := by
    intro i hi1 hin
    refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi1) hN0.le,
      (div_le_one hN0).mpr (by dsimp [N]; exact_mod_cast hin)⟩
  have hstep : ∀ i : ℕ, pt (i + 1) - pt i = 1 / N := by
    intro i; dsimp [pt]; push_cast; ring
  have hpt_le : ∀ i : ℕ, pt i ≤ pt (i + 1) := by
    intro i; rw [← sub_nonneg, hstep]; positivity
  let K : ℝ → ℝ := fun t => (Int.fract (N * t)) ^ 2 * (1 - Int.fract (N * t)) ^ 2
  have hKc : Continuous K := by
    have h := TrapezoidFourth.kernel_continuous
    exact h.comp (continuous_const.mul continuous_id)
  have hK4i : IntervalIntegrable (fun t => K t * f4 t) volume (1 / N) 1 :=
    hi4.continuousOn_mul hKc.continuousOn
  have hint_sub : ∀ (g : ℝ → ℝ), IntervalIntegrable g volume (1 / N) 1 →
      ∀ i ∈ Icc 1 n, IntervalIntegrable g volume (pt i) (pt (i + 1)) := by
    intro g hg i hi
    have hi1 := (mem_Icc.mp hi).1
    have hin := (mem_Icc.mp hi).2
    apply hg.mono _ le_rfl
    rw [Set.uIcc_of_le (hpt_le i), Set.uIcc_of_le hr1]
    exact Set.Icc_subset_Icc (hpt_mem i hi1 (by omega)).1 (hpt_mem (i + 1) (by omega) (by omega)).2
  have hcell : ∀ i ∈ Icc 1 n,
      (1 / (2 * N)) * (f0 (pt i) + f0 (pt (i + 1))) - ∫ t in pt i..pt (i + 1), f0 t =
        (f1 (pt (i + 1)) - f1 (pt i)) / (12 * N ^ 2) -
        (1 / (24 * N ^ 4)) * ∫ t in pt i..pt (i + 1), K t * f4 t := by
    intro i hi
    have hi1 := (mem_Icc.mp hi).1
    have hin := (mem_Icc.mp hi).2
    have hsub : Set.Icc (pt i) (pt (i + 1)) ⊆ Set.Icc (1 / N) 1 :=
      Set.Icc_subset_Icc (hpt_mem i hi1 (by omega)).1 (hpt_mem (i + 1) (by omega) (by omega)).2
    have hsubo : ∀ t ∈ Set.Ioo (pt i) (pt (i + 1)), 0 < t := fun t ht =>
      lt_of_lt_of_le hr0 (lt_of_le_of_lt (hpt_mem i hi1 (by omega)).1 ht.1).le
    have hloc := TrapezoidFourth.local_error (pt i) (pt (i + 1)) (hpt_le i) f0 f1 f2 f3 f4
      (hc0.mono hsub) (hc1.mono hsub) (hc2.mono hsub) (hc3.mono hsub)
      (fun t ht => hasDerivAt_F _ _ _ _ t (hsubo t ht))
      (fun t ht => hasDerivAt_F _ _ _ _ t (hsubo t ht))
      (fun t ht => hasDerivAt_F _ _ _ _ t (hsubo t ht))
      (fun t ht => by
        have h := hasDerivAt_F (p - 1 - 1 - 1) a3 b3 c3 t (hsubo t ht)
        have h4t : F (p - 1 - 1 - 1 - 1) a4 b4 c4 t = f4 t := congrFun h4eq t
        simpa [f3, h4t, a4, b4, c4] using h)
      (hint_sub f4 hi4 i hi)
    have htrap : trapezoidal_error f0 1 (pt i) (pt (i + 1)) =
        (1 / (2 * N)) * (f0 (pt i) + f0 (pt (i + 1))) - ∫ t in pt i..pt (i + 1), f0 t := by
      unfold trapezoidal_error
      rw [trapezoidal_integral_one, hstep i]
      ring
    have hker : (∫ t in pt i..pt (i + 1), (t - pt i) ^ 2 * (t - pt (i + 1)) ^ 2 * f4 t) =
        (1 / N ^ 4) * ∫ t in pt i..pt (i + 1), K t * f4 t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (pt i) (pt (i + 1)) := by simpa only [Set.uIcc_of_le (hpt_le i)] using ht
      have hk := TrapezoidFourth.uniform_cell_kernel M hM i t
        (by simpa [pt, hMN] using ht'.1) (by simpa [pt, hMN, Nat.cast_add, Nat.cast_one] using ht'.2)
      simp only [hMN] at hk
      change (t - pt i) ^ 2 * (t - pt (i + 1)) ^ 2 * f4 t = (1 / N ^ 4) * (K t * f4 t)
      have hk' : (t - pt i) ^ 2 * (t - pt (i + 1)) ^ 2 = K t / N ^ 4 := by
        simpa [pt, K, Nat.cast_add, Nat.cast_one] using hk
      rw [hk']; ring
    rw [htrap, hstep i, hker] at hloc
    rw [hloc]; ring
  have hsum := Finset.sum_congr rfl hcell
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, ← mul_sum] at hsum
  have hpt1 : pt 1 = 1 / N := by simp [pt]
  have hptN : pt (n + 1) = 1 := by
    dsimp [pt, N]; push_cast; exact div_self hN0.ne'
  have hL1 : (∑ i ∈ Icc 1 n, (f0 (pt i) + f0 (pt (i + 1)))) =
      2 * ((∑ k ∈ Icc 1 n, f0 (pt k)) + f0 1 / 2 - f0 (1 / N) / 2) := by
    have h := sum_trap_endpoints (fun i => f0 (pt i)) n hn
    rw [← sum_div, hpt1, hptN] at h
    linarith
  have hL2 : (∑ i ∈ Icc 1 n, ∫ t in pt i..pt (i + 1), f0 t) = ∫ t in (1 / N)..1, f0 t := by
    simpa [hpt1, hptN] using sum_integral_Icc f0 pt n hn (hint_sub f0 hi0)
  have hR1 : (∑ i ∈ Icc 1 n, (f1 (pt (i + 1)) - f1 (pt i))) = f1 1 - f1 (1 / N) := by
    simpa [hpt1, hptN] using sum_telescope_Icc (fun i => f1 (pt i)) n hn
  have hR2 : (∑ i ∈ Icc 1 n, ∫ t in pt i..pt (i + 1), K t * f4 t) =
      ∫ t in (1 / N)..1, K t * f4 t := by
    simpa [hpt1, hptN] using sum_integral_Icc (fun t => K t * f4 t) pt n hn (hint_sub _ hK4i)
  rw [hL1, hL2, hR1, hR2] at hsum
  have hf01 : f0 1 = C := by simp [f0, F]
  have hrem : rem = -(1 / (24 * N ^ 4)) * ∫ t in (1 / N)..1, K t * f4 t := by
    dsimp [rem, f0, f1, a1, b1, c1, pt] at hsum hf01 ⊢
    rw [hf01] at hsum
    have : 1 / (2 * N) * (2 * ((∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) + C / 2 -
        F p A B C (1 / N) / 2)) =
        ((∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) + C / 2) / N - F p A B C (1 / N) / (2 * N) := by
      field_simp [hN0.ne']
    linarith
  rw [hrem, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (24 * N ^ 4))]
  have hKbound : ∀ t : ℝ, |K t| ≤ 1 / 16 := by
    intro t
    let z := Int.fract (N * t)
    have hz0 : 0 ≤ z := Int.fract_nonneg (N * t)
    have hz1 : z < 1 := Int.fract_lt_one (N * t)
    have hprod0 : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.mpr hz1.le)
    have hprod1 : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
    change |z ^ 2 * (1 - z) ^ 2| ≤ 1 / 16
    rw [show z ^ 2 * (1 - z) ^ 2 = (z * (1 - z)) ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hint_abs : |∫ t in (1 / N)..1, K t * f4 t| ≤
      (1 / 16) * ∫ t in (1 / N)..1, |f4 t| := by
    refine (abs_integral_le_integral_abs hr1).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hr1 hK4i.abs (hi4.abs.const_mul _)
      (fun t _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hKbound t) (abs_nonneg _))
  calc
    1 / (24 * N ^ 4) * |∫ t in (1 / N)..1, K t * f4 t|
        ≤ 1 / (24 * N ^ 4) * ((1 / 16) * ∫ t in (1 / N)..1, |f4 t|) :=
          mul_le_mul_of_nonneg_left hint_abs (by positivity)
    _ = (∫ t in (1 / N)..1, |f4 t|) / (384 * N ^ 4) := by ring

lemma prod4_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |prod4 x| ≤ 1 ∧ |prod4' x| ≤ 6 ∧ |prod4'' x| ≤ 22 := by
  have hy : 0 ≤ 1 - x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]
    have h1 : prod4 x = (x ^ 2 - 3 * x + 1) ^ 2 - 1 := by dsimp [prod4]; ring
    have h2 : -1 ≤ x ^ 2 - 3 * x + 1 := by nlinarith
    have h3 : x ^ 2 - 3 * x + 1 ≤ 1 := by nlinarith
    constructor <;> nlinarith [sq_nonneg (x ^ 2 - 3 * x + 1)]
  · rw [abs_le]
    have hlo : 6 + prod4' x =
        22 * x * (1 - x) ^ 2 + 26 * x ^ 2 * (1 - x) + 8 * x ^ 3 := by
      dsimp [prod4']; ring
    have hhi : 6 - prod4' x =
        12 * (1 - x) ^ 3 + 14 * x * (1 - x) ^ 2 + 10 * x ^ 2 * (1 - x) + 4 * x ^ 3 := by
      dsimp [prod4']; ring
    constructor <;> linarith [show 0 ≤ 6 + prod4' x by rw [hlo]; positivity,
                              show 0 ≤ 6 - prod4' x by rw [hhi]; positivity]
  · rw [abs_le]
    have hdef : prod4'' x = 12 * x ^ 2 - 36 * x + 22 := by dsimp [prod4'']; ring
    rw [hdef]
    constructor <;> nlinarith [sq_nonneg (x - 3 / 2)]

lemma log_five_ge : (8 / 5 : ℝ) ≤ Real.log 5 := by
  have h45 : Real.exp (4 / 5 : ℝ) ≤ 223 / 100 := by
    have hb := Real.exp_bound (x := (4 / 5 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
    norm_num [Nat.factorial] at hb
    linarith [(abs_le.mp hb).2]
  have h85 : Real.exp (8 / 5 : ℝ) ≤ 5 := by
    have heq : Real.exp (8 / 5 : ℝ) = Real.exp (4 / 5 : ℝ) * Real.exp (4 / 5 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [heq]
    nlinarith [Real.exp_pos (4 / 5 : ℝ)]
  calc
    (8 / 5 : ℝ) = Real.log (Real.exp (8 / 5 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 5 := Real.log_le_log (Real.exp_pos _) h85

lemma q_mul_log_le (N s : ℝ) (hN : 5 ≤ N) (hs1 : 1 ≤ s) :
    (1 / N) ^ s * Real.log N ≤ 2 / 5 := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hexp := Real.sum_le_exp_of_nonneg hL0 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, Real.exp_log hN0] at hexp
  norm_num [Nat.factorial] at hexp
  have hpoly : 5 * Real.log N ≤ 2 * N := by
    nlinarith [sq_nonneg (Real.log N - 1),
               mul_nonneg (sq_nonneg (Real.log N - 1)) (show 0 ≤ Real.log N + 2 by linarith)]
  have hq : (1 / N) ^ s ≤ 1 / N := by
    calc
      (1 / N) ^ s ≤ (1 / N) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos zero_lt_one hN0)
          ((div_le_one hN0).mpr (by linarith)) hs1
      _ = 1 / N := Real.rpow_one _
  calc
    (1 / N) ^ s * Real.log N ≤ (1 / N) * Real.log N :=
      mul_le_mul_of_nonneg_right hq hL0
    _ = Real.log N / N := by ring
    _ ≤ 2 / 5 := (div_le_iff₀ hN0).mpr (by linarith)

lemma remainder_bounds_H1 (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let N : ℝ := (n : ℝ) + 1
    let L : ℝ := Real.log N
    let q : ℝ := (1 / N) ^ (x + 1)
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log N))
    let g := fun k : ℕ => Real.log N - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    let M1 := ∑ k ∈ Icc 1 n, w k * g k
    let M2 := ∑ k ∈ Icc 1 n, w k * g k ^ 2
    let s : ℝ := x + 1
    let t : ℝ := 1 / N ^ 2
    let A0 := (1 - q) / s + q * (7 - s) / 12 + (s - 1) * t / 12
    let B0 := (1 - q) / s ^ 2 - q * L / s + q * ((7 - s) * L + 1) / 12 - t / 12
    let C0 := 2 * (1 - q) / s ^ 3 - 2 * q * L / s ^ 2 - q * L ^ 2 / s +
              q * ((7 - s) * L ^ 2 + 2 * L) / 12
    |(S + 1 / 2) / N - A0| ≤ q / 768 ∧
    |M1 / N - B0| ≤ q * (L + 6) / 768 ∧
    |M2 / N - C0| ≤ q * (L ^ 2 + 12 * L + 22) / 768 := by
  intro N L q w g S M1 M2 s t A0 B0 C0
  have hn1 : 1 ≤ n := by omega
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN1
  have hL0 : 0 ≤ L := Real.log_nonneg hN1
  have ⟨hp4, hp4', hp4''⟩ := prod4_bounds x hx0 hx1
  have hI4 := integral_rpow_x_sub_4_le x N hN1 hx0 hx1
  have hInt_bound : ∀ (U V W : ℝ), 0 ≤ U → 0 ≤ V → 0 ≤ W →
      ∀ (A B C : ℝ), |prod4 x * A| ≤ U → |prod4 x * B + 2 * prod4' x * A| ≤ V →
        |prod4 x * C + prod4' x * B + prod4'' x * A| ≤ W →
      (∫ u in (1 / N)..1, |fourthF x A B C u|) / (384 * N ^ 4) ≤
        q * (U * L ^ 2 + V * L + W) / 768 := by
    intro U V W hU hV hW A B C hA hB hC
    have hpt : ∀ u ∈ Set.Icc (1 / N) 1,
        |fourthF x A B C u| ≤ (U * L ^ 2 + V * L + W) * u ^ (x - 4) := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hr0 hu.1
      have hlog_le : -Real.log u ≤ L := by
        have h := Real.log_le_log hr0 hu.1
        rw [Real.log_div one_ne_zero hN0.ne', Real.log_one, zero_sub] at h
        linarith
      have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu0.le hu.2)
      dsimp only [fourthF, F]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _), mul_comm (u ^ (x - 4))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu0.le _)
      calc
        |(prod4 x * A) * Real.log u ^ 2 + (prod4 x * B + 2 * prod4' x * A) * Real.log u +
            (prod4 x * C + prod4' x * B + prod4'' x * A)|
            ≤ |(prod4 x * A) * Real.log u ^ 2| +
              |(prod4 x * B + 2 * prod4' x * A) * Real.log u| +
              |prod4 x * C + prod4' x * B + prod4'' x * A| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |prod4 x * A| * (-Real.log u) ^ 2 +
            |prod4 x * B + 2 * prod4' x * A| * (-Real.log u) +
            |prod4 x * C + prod4' x * B + prod4'' x * A| := by
              rw [abs_mul (prod4 x * A) (Real.log u ^ 2),
                  abs_mul (prod4 x * B + 2 * prod4' x * A) (Real.log u),
                  abs_of_nonneg (sq_nonneg (Real.log u)),
                  show Real.log u ^ 2 = (-Real.log u) ^ 2 by ring,
                  ← abs_neg (Real.log u), abs_of_nonneg hlog_nn]
        _ ≤ U * L ^ 2 + V * L + W := by
              have hsq : (-Real.log u) ^ 2 ≤ L ^ 2 := by nlinarith
              have h1 : |prod4 x * A| * (-Real.log u) ^ 2 ≤ U * L ^ 2 :=
                mul_le_mul hA hsq (sq_nonneg _) hU
              have h2 : |prod4 x * B + 2 * prod4' x * A| * (-Real.log u) ≤ V * L :=
                mul_le_mul hB hlog_le hlog_nn hV
              linarith
    have hi_lhs : IntervalIntegrable (fun u => |fourthF x A B C u|) volume (1 / N) 1 :=
      (contOn_F_pos _ _ _ _ _ _ hr0).intervalIntegrable_of_Icc hr1 |>.abs
    have hi_rhs : IntervalIntegrable (fun u => (U * L ^ 2 + V * L + W) * u ^ (x - 4))
        volume (1 / N) 1 := by
      have hc : ContinuousOn (fun u : ℝ => (U * L ^ 2 + V * L + W) * u ^ (x - 4))
          (Set.Icc (1 / N) 1) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          (fun u hu => Or.inl (lt_of_lt_of_le hr0 hu.1).ne'))
      exact hc.intervalIntegrable_of_Icc hr1
    have hmono := intervalIntegral.integral_mono_on hr1 hi_lhs hi_rhs hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hconst_nn : 0 ≤ U * L ^ 2 + V * L + W := by positivity
    calc
      (∫ u in (1 / N)..1, |fourthF x A B C u|) / (384 * N ^ 4)
          ≤ ((U * L ^ 2 + V * L + W) * ∫ u in (1 / N)..1, u ^ (x - 4)) / (384 * N ^ 4) :=
            div_le_div_of_nonneg_right hmono (by positivity)
      _ ≤ ((U * L ^ 2 + V * L + W) * (N ^ 4 * q / 2)) / (384 * N ^ 4) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI4 hconst_nn) (by positivity)
      _ = q * (U * L ^ 2 + V * L + W) / 768 := by field_simp [hN0.ne']; ring
  have hlogr : Real.log (1 / N) = -L := by
    rw [Real.log_div one_ne_zero hN0.ne', Real.log_one, zero_sub]
  have hrpow_x : (1 / N) ^ x = N * q := by
    dsimp [q]
    rw [Real.rpow_add hr0, Real.rpow_one]
    field_simp [hN0.ne']
  have hrpow_xm1 : (1 / N) ^ (x - 1) = N ^ 2 * q := by
    dsimp [q]
    have h1 : (1 / N) ^ (x + 1) = (1 / N) ^ (x - 1) * (1 / N) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    rw [h1, show (1 / N) ^ (2 : ℝ) = 1 / N ^ 2 by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    field_simp [hN0.ne']
  have hgrid : ∀ A B C : ℝ,
      (∑ k ∈ Icc 1 n, F x A B C ((k : ℝ) / N)) =
        ∑ k ∈ Icc 1 n, w k * (A * g k ^ 2 - B * g k + C) := by
    intro A B C
    simpa [F, w, g, N] using (PowerSumCurvatureRegion.raw_grid n x A B C).symm
  refine ⟨?_, ?_, ?_⟩
  · have he := fourth_error_tail n hn1 x 0 0 1
    dsimp only at he
    have hS_eq : (∑ k ∈ Icc 1 n, F x 0 0 1 ((k : ℝ) / N)) = S := by
      rw [hgrid]; apply sum_congr rfl; intro k _; ring
    have hA_eq : (∫ u in (1 / N)..1, F x 0 0 1 u) + F x 0 0 1 (1 / N) / (2 * N) +
        (F (x - 1) (x * 0) (2 * 0 + x * 0) (0 + x * 1) 1 -
         F (x - 1) (x * 0) (2 * 0 + x * 0) (0 + x * 1) (1 / N)) / (12 * N ^ 2) = A0 := by
      rw [integral_F0 x N hN1 hx0]
      dsimp only [F, A0, s, t]
      rw [hrpow_x, hrpow_xm1, hlogr, Real.log_one, Real.one_rpow]
      change (1 - q) / (x + 1) + N * q * (0 * (-L) ^ 2 + 0 * -L + 1) / (2 * N) +
        (1 * (x * 0 * 0 ^ 2 + (2 * 0 + x * 0) * 0 + (0 + x * 1)) -
         N ^ 2 * q * (x * 0 * (-L) ^ 2 + (2 * 0 + x * 0) * -L + (0 + x * 1))) / (12 * N ^ 2) =
        (1 - q) / (x + 1) + q * (7 - (x + 1)) / 12 + (x + 1 - 1) * (1 / N ^ 2) / 12
      have hs0 : x + 1 ≠ 0 := by linarith
      field_simp [hN0.ne', hs0]
      ring
    rw [hS_eq, hA_eq] at he
    exact he.trans (by
      simpa using hInt_bound 0 0 1 (by norm_num) (by norm_num) (by norm_num) 0 0 1
        (by simp) (by simp) (by simpa using hp4))
  · have he := fourth_error_tail n hn1 x 0 (-1) 0
    dsimp only at he
    have hM1_eq : (∑ k ∈ Icc 1 n, F x 0 (-1) 0 ((k : ℝ) / N)) = M1 := by
      rw [hgrid]; apply sum_congr rfl; intro k _; ring
    have hB_eq : (∫ u in (1 / N)..1, F x 0 (-1) 0 u) + F x 0 (-1) 0 (1 / N) / (2 * N) +
        (F (x - 1) (x * 0) (2 * 0 + x * (-1)) (-1 + x * 0) 1 -
         F (x - 1) (x * 0) (2 * 0 + x * (-1)) (-1 + x * 0) (1 / N)) / (12 * N ^ 2) = B0 := by
      rw [integral_F1 x N hN1 hx0]
      dsimp only [F, B0, s, t]
      rw [hrpow_x, hrpow_xm1, hlogr, Real.log_one, Real.one_rpow]
      change (1 - q) / (x + 1) ^ 2 - q * L / (x + 1) +
        N * q * (0 * (-L) ^ 2 + -1 * -L + 0) / (2 * N) +
        (1 * (x * 0 * 0 ^ 2 + (2 * 0 + x * -1) * 0 + (-1 + x * 0)) -
         N ^ 2 * q * (x * 0 * (-L) ^ 2 + (2 * 0 + x * -1) * -L + (-1 + x * 0))) / (12 * N ^ 2) =
        (1 - q) / (x + 1) ^ 2 - q * L / (x + 1) +
        q * ((7 - (x + 1)) * L + 1) / 12 - 1 / N ^ 2 / 12
      have hs0 : x + 1 ≠ 0 := by linarith
      field_simp [hN0.ne', hs0]
      ring
    rw [hM1_eq, zero_div, add_zero, hB_eq] at he
    exact he.trans (by
      simpa using hInt_bound 0 1 6 (by norm_num) (by norm_num) (by norm_num) 0 (-1) 0
        (by simp) (by simpa using hp4) (by simpa using hp4'))
  · have he := fourth_error_tail n hn1 x 1 0 0
    dsimp only at he
    have hM2_eq : (∑ k ∈ Icc 1 n, F x 1 0 0 ((k : ℝ) / N)) = M2 := by
      rw [hgrid]; apply sum_congr rfl; intro k _; ring
    have hC_eq : (∫ u in (1 / N)..1, F x 1 0 0 u) + F x 1 0 0 (1 / N) / (2 * N) +
        (F (x - 1) (x * 1) (2 * 1 + x * 0) (0 + x * 0) 1 -
         F (x - 1) (x * 1) (2 * 1 + x * 0) (0 + x * 0) (1 / N)) / (12 * N ^ 2) = C0 := by
      rw [integral_F2 x N hN1 hx0]
      dsimp only [F, C0, s, t]
      rw [hrpow_x, hrpow_xm1, hlogr, Real.log_one, Real.one_rpow]
      change 2 * (1 - q) / (x + 1) ^ 3 - 2 * q * L / (x + 1) ^ 2 - q * L ^ 2 / (x + 1) +
        N * q * (1 * (-L) ^ 2 + 0 * -L + 0) / (2 * N) +
        (1 * (x * 1 * 0 ^ 2 + (2 * 1 + x * 0) * 0 + (0 + x * 0)) -
         N ^ 2 * q * (x * 1 * (-L) ^ 2 + (2 * 1 + x * 0) * -L + (0 + x * 0))) / (12 * N ^ 2) =
        2 * (1 - q) / (x + 1) ^ 3 - 2 * q * L / (x + 1) ^ 2 - q * L ^ 2 / (x + 1) +
        q * ((7 - (x + 1)) * L ^ 2 + 2 * L) / 12
      have hs0 : x + 1 ≠ 0 := by linarith
      field_simp [hN0.ne', hs0]
      ring
    rw [hM2_eq, zero_div, add_zero, hC_eq] at he
    exact he.trans (by
      simpa [mul_assoc] using hInt_bound 1 12 22 (by norm_num) (by norm_num) (by norm_num) 1 0 0
        (by simpa using hp4)
        (by
          calc
            |prod4 x * 0 + 2 * prod4' x * 1| = 2 * |prod4' x| := by
              rw [mul_zero, zero_add, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 12 := by linarith)
        (by simpa using hp4''))

set_option maxHeartbeats 800000 in
lemma H1_algebra (x L q t r0 r1 r2 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hL : 8 / 5 ≤ L)
    (hq0 : 0 < q) (hq5 : q ≤ 1 / 5)
    (ht0 : 0 < t) (htq : t ≤ q) (ht25 : t ≤ 1 / 25)
    (hqL : q * L ≤ 2 / 5)
    (hr0 : |r0| ≤ q / 768)
    (hr1 : |r1| ≤ q * (L + 6) / 768)
    (hr2 : |r2| ≤ q * (L ^ 2 + 12 * L + 22) / 768) :
    let s : ℝ := x + 1
    let k : ℝ := (3 - s) * (4 - s) / 12
    let b : ℝ := 1 - s ^ 2 / 12
    let u := q * k - t * s * (s - 1) / 12 - s * r0
    let v := q * (k * s * L + b) + t * s ^ 2 / 12 - s ^ 2 * r1
    let w := q * (k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2) - s ^ 3 * r2
    let eps := s ^ 2 * t / 4
    0 ≤ 2 * (1 - u) * (1 - v) ^ 2 - ((1 - u) ^ 2 - eps) * (2 - w) := by
  intro s k b u v w eps
  have hs1 : 1 ≤ s := by dsimp [s]; linarith only [hx0]
  have hs2 : s ≤ 2 := by dsimp [s]; linarith only [hx1]
  have hy : 0 ≤ 1 - x := by linarith only [hx1]
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hk_lo : 1 / 6 ≤ k := by dsimp [k]; nlinarith only [hs1, hs2]
  have hk_hi : k ≤ 1 / 2 := by dsimp [k]; nlinarith only [hs1, hs2]
  have hb_lo : 2 / 3 ≤ b := by dsimp [b]; nlinarith only [hs1, hs2]
  have hb_hi : b ≤ 11 / 12 := by dsimp [b]; nlinarith only [hs1, hs2]
  have hks_le : k * s ≤ 3 / 5 := by
    have h : 3 / 5 - k * s =
        (1 / 10 : ℝ) * (1 - x) ^ 3 + (13 / 60 : ℝ) * x * (1 - x) ^ 2 +
        (7 / 15 : ℝ) * x ^ 2 * (1 - x) + (4 / 15 : ℝ) * x ^ 3 := by
      dsimp [k, s]; ring
    linarith only [show 0 ≤ 3 / 5 - k * s by rw [h]; positivity]
  have hks2_le : k * s ^ 2 ≤ 3 / 4 := by
    have h : 3 / 4 - k * s ^ 2 =
        (1 / 4 : ℝ) * (1 - x) ^ 4 + (5 / 12 : ℝ) * x * (1 - x) ^ 3 +
        (1 / 12 : ℝ) * x ^ 4 := by
      dsimp [k, s]; ring
    linarith only [show 0 ≤ 3 / 4 - k * s ^ 2 by rw [h]; positivity]
  have hbs2_le : 2 * b * s ≤ 8 / 3 := by
    have h : 8 / 3 - 2 * b * s =
        (5 / 6 : ℝ) * (1 - x) ^ 3 + (1 : ℝ) * x * (1 - x) ^ 2 := by
      dsimp [b, s]; ring
    linarith only [show 0 ≤ 8 / 3 - 2 * b * s by rw [h]; positivity]
  let um := q * k - t * s * (s - 1) / 12
  let vm := q * (k * s * L + b) + t * s ^ 2 / 12
  let wm := q * (k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2)
  let eu := s * r0
  let ev := s ^ 2 * r1
  let ew := s ^ 3 * r2
  have hu_eq : u = um - eu := rfl
  have hv_eq : v = vm - ev := rfl
  have hw_eq : w = wm - ew := rfl
  have hum_lo : q * (2 - s) / 2 ≤ um := by
    have hss : 0 ≤ s * (s - 1) / 12 := by nlinarith only [hs1]
    have h1 : t * s * (s - 1) / 12 ≤ q * s * (s - 1) / 12 := by
      have := mul_le_mul_of_nonneg_right htq hss
      linarith only [this]
    have h2 : q * k - q * s * (s - 1) / 12 = q * (2 - s) / 2 := by dsimp [k]; ring
    dsimp [um]; linarith only [h1, h2]
  have hum_nn : 0 ≤ um := le_trans (by nlinarith only [hq0, hs2]) hum_lo
  have hum_hi : um ≤ q * k := by
    have hss : 0 ≤ t * (s * (s - 1) / 12) := mul_nonneg ht0.le (by nlinarith only [hs1])
    dsimp [um]; linarith only [hss]
  have hvm_lo : q * b ≤ vm := by
    have h1 : 0 ≤ q * (k * s * L) := by positivity
    have h2 : 0 ≤ t * s ^ 2 / 12 := by positivity
    dsimp [vm]; linarith only [h1, h2]
  have hvm_hi : vm ≤ q * (3 / 5 * L + 1) := by
    have h1 : t * s ^ 2 / 12 ≤ q * s ^ 2 / 12 := by
      have := mul_le_mul_of_nonneg_right htq (show 0 ≤ s ^ 2 / 12 by positivity)
      linarith only [this]
    have h2 : q * (k * s * L + b) + q * s ^ 2 / 12 = q * (k * s * L + 1) := by dsimp [b]; ring
    have h3 : q * (k * s * L + 1) ≤ q * (3 / 5 * L + 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hks_le, hL0]) hq0.le
    dsimp [vm]; linarith only [h1, h2, h3]
  have hwm_nn : 0 ≤ wm := by dsimp [wm]; positivity
  have hwm_hi : wm ≤ q * (3 / 4 * L ^ 2 + 8 / 3 * L + 2) := by
    dsimp [wm]
    apply mul_le_mul_of_nonneg_left _ hq0.le
    nlinarith only [hks2_le, hbs2_le, hL0, sq_nonneg L]
  have heu : |eu| ≤ q * s / 768 := by
    dsimp [eu]
    rw [abs_mul, abs_of_nonneg (by linarith only [hs1] : 0 ≤ s)]
    calc s * |r0| ≤ s * (q / 768) := mul_le_mul_of_nonneg_left hr0 (by linarith only [hs1])
      _ = q * s / 768 := by ring
  have hev : |ev| ≤ q * s ^ 2 * (L + 6) / 768 := by
    dsimp [ev]
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    calc s ^ 2 * |r1| ≤ s ^ 2 * (q * (L + 6) / 768) := mul_le_mul_of_nonneg_left hr1 (sq_nonneg s)
      _ = q * s ^ 2 * (L + 6) / 768 := by ring
  have hew : |ew| ≤ q * s ^ 3 * (L ^ 2 + 12 * L + 22) / 768 := by
    dsimp [ew]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 3)]
    calc s ^ 3 * |r2| ≤ s ^ 3 * (q * (L ^ 2 + 12 * L + 22) / 768) :=
          mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ = q * s ^ 3 * (L ^ 2 + 12 * L + 22) / 768 := by ring
  have hs2_le4 : s ^ 2 ≤ 4 := by nlinarith only [hs1, hs2]
  have hs3_le8 : s ^ 3 ≤ 8 := by nlinarith only [hs1, hs2, hs2_le4]
  have hv_nn : 0 ≤ v := by
    have h1 : 1 / 6 ≤ k * s := by nlinarith only [hk_lo, hs1]
    have h2 : ev ≤ q * (4 * (L + 6) / 768) := by
      have ha := (abs_le.mp hev).2
      have hb := mul_le_mul_of_nonneg_right hs2_le4 (show 0 ≤ q * (L + 6) / 768 by positivity)
      linarith only [ha, hb]
    have h3 : 0 ≤ q * (k * s * L + b - 4 * (L + 6) / 768) :=
      mul_nonneg hq0.le (by nlinarith only [h1, hL0, hb_lo])
    have h4 : 0 ≤ t * s ^ 2 / 12 := by positivity
    have h5 : v = q * (k * s * L + b) + t * s ^ 2 / 12 - ev := rfl
    linarith only [h2, h3, h4, h5]
  have hv_le1 : v ≤ 1 := by
    have h1 : -ev ≤ q * (4 * (L + 6) / 768) := by
      have ha := (abs_le.mp hev).1
      have hb := mul_le_mul_of_nonneg_right hs2_le4 (show 0 ≤ q * (L + 6) / 768 by positivity)
      linarith only [ha, hb]
    have h2 : vm ≤ 3 / 5 * (q * L) + q := by linarith only [hvm_hi]
    have h3 : q * (4 * (L + 6) / 768) = (q * L) / 192 + q / 32 := by ring
    linarith only [hv_eq, h1, h2, h3, hqL, hq5]
  have hw_nn : 0 ≤ w := by
    have hks2_lo : 1 / 6 ≤ k * s ^ 2 := by
      have hs2_ge1 : 1 ≤ s ^ 2 := by nlinarith only [hs1]
      nlinarith only [hk_lo, hs2_ge1]
    have h2bs_lo : 4 / 3 ≤ 2 * b * s := by nlinarith only [hb_lo, hs1]
    have h1 : ew ≤ q * (8 * (L ^ 2 + 12 * L + 22) / 768) := by
      have ha := (abs_le.mp hew).2
      have hb := mul_le_mul_of_nonneg_right hs3_le8
        (show 0 ≤ q * (L ^ 2 + 12 * L + 22) / 768 by positivity)
      linarith only [ha, hb]
    have h2 : 0 ≤ q * (k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2 - 8 * (L ^ 2 + 12 * L + 22) / 768) :=
      mul_nonneg hq0.le (by nlinarith only [hks2_lo, h2bs_lo, hL0, sq_nonneg L])
    have h3 : w = q * (k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2) - ew := rfl
    linarith only [h1, h2, h3]
  have hid : 2 * (1 - u) * (1 - v) ^ 2 - ((1 - u) ^ 2 - eps) * (2 - w) =
      (2 * u - 4 * v + w + 2 * eps) - eps * w +
      2 * (v ^ 2 - u * w + u * v * (2 - v) - u ^ 2) + u ^ 2 * w := by ring
  rw [hid]
  have hcub_nn : 0 ≤ u ^ 2 * w := mul_nonneg (sq_nonneg u) hw_nn
  have hvm0 : 0 ≤ vm := le_trans (by positivity) hvm_lo
  -- Main quadratic part >= 0
  have hBmain : 0 ≤ vm ^ 2 - um * wm + um * vm - um ^ 2 := by
    have hPB : 0 ≤ b ^ 2 - 2 * k - k ^ 2 + (2 - s) / 2 * b := by
      have h : b ^ 2 - 2 * k - k ^ 2 + (2 - s) / 2 * b =
          (7 / 144 : ℝ) * (1 - x) ^ 4 + (43 / 72 : ℝ) * x * (1 - x) ^ 3 +
          (143 / 144 : ℝ) * x ^ 2 * (1 - x) ^ 2 + (19 / 36 : ℝ) * x ^ 3 * (1 - x) +
          (1 / 12 : ℝ) * x ^ 4 := by
        dsimp [b, k, s]; ring
      rw [h]; positivity
    have h1 : vm ^ 2 - (q * k) * wm =
        2 * q * k * s * L * (t * s ^ 2 / 12) +
        (2 * q * b * (t * s ^ 2 / 12) + (t * s ^ 2 / 12) ^ 2) +
        q ^ 2 * (b ^ 2 - 2 * k) := by
      dsimp [vm, wm]; ring
    have h2 : vm ^ 2 - um * wm ≥ q ^ 2 * (b ^ 2 - 2 * k) := by
      have hdu : um * wm ≤ (q * k) * wm := mul_le_mul_of_nonneg_right hum_hi hwm_nn
      have hpos1 : 0 ≤ 2 * q * k * s * L * (t * s ^ 2 / 12) := by positivity
      have hpos2 : 0 ≤ 2 * q * b * (t * s ^ 2 / 12) + (t * s ^ 2 / 12) ^ 2 := by positivity
      linarith only [h1, hdu, hpos1, hpos2]
    have h3 : um * vm ≥ q ^ 2 * ((2 - s) / 2 * b) := by
      have hmul := mul_le_mul hum_lo hvm_lo (by positivity) hum_nn
      linarith only [hmul]
    have h4 : um ^ 2 ≤ q ^ 2 * k ^ 2 := by
      have hmul := mul_le_mul hum_hi hum_hi hum_nn (by positivity)
      linarith only [hmul]
    have h5 : 0 ≤ q ^ 2 * (b ^ 2 - 2 * k - k ^ 2 + (2 - s) / 2 * b) :=
      mul_nonneg (sq_nonneg q) hPB
    linarith only [h2, h3, h4, h5]
  -- Perturbation of quadratic part
  have hBpert : (v ^ 2 - u * w + u * v * (2 - v) - u ^ 2) ≥
      (vm ^ 2 - um * wm + um * vm - um ^ 2) -
      ((2 * vm + um) * |ev| + |eu| * (wm + 2 * vm + 2 * um + 2 * |ev| + |eu|) +
       (um + |eu|) * |ew|) := by
    have h1 : v ^ 2 ≥ vm ^ 2 - 2 * vm * |ev| := by
      have h := mul_le_mul_of_nonneg_left (le_abs_self ev) hvm0
      nlinarith only [hv_eq, h, sq_nonneg ev]
    have h2 : -(u * w) ≥ -(um * wm) - |eu| * wm - um * |ew| - |eu| * |ew| := by
      have ha := mul_le_mul_of_nonneg_right (neg_le_abs eu) hwm_nn
      have hb := mul_le_mul_of_nonneg_left (neg_le_abs ew) hum_nn
      have hc : eu * ew ≤ |eu| * |ew| := by
        rw [← abs_mul]; exact le_abs_self _
      have heq : -(u * w) = -(um * wm) + eu * wm + um * ew - eu * ew := by
        rw [hu_eq, hw_eq]; ring
      linarith only [ha, hb, hc, heq]
    have h3 : -(u ^ 2) ≥ -(um ^ 2) - 2 * um * |eu| - |eu| ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (neg_le_abs eu) hum_nn
      have heq : -(u ^ 2) = -(um ^ 2) + 2 * um * eu - eu ^ 2 := by rw [hu_eq]; ring
      have hsq : eu ^ 2 = |eu| ^ 2 := (sq_abs eu).symm
      linarith only [h, heq, hsq]
    have h4 : u * v * (2 - v) ≥ um * vm - um * |ev| - 2 * |eu| * (vm + |ev|) := by
      have h2v_lo : 1 ≤ 2 - v := by linarith only [hv_le1]
      have h2v_hi : 2 - v ≤ 2 := by linarith only [hv_nn]
      have ha : um * v * (2 - v) ≥ um * v := by
        have := mul_le_mul_of_nonneg_left h2v_lo (mul_nonneg hum_nn hv_nn)
        linarith only [this]
      have hb : um * v ≥ um * vm - um * |ev| := by
        have := mul_le_mul_of_nonneg_left (le_abs_self ev) hum_nn
        linarith only [hv_eq, this]
      have hc : -(eu * v * (2 - v)) ≥ -2 * |eu| * (vm + |ev|) := by
        have hv_hi : v ≤ vm + |ev| := by linarith only [hv_eq, neg_le_abs ev]
        have h1 : |eu * v * (2 - v)| ≤ 2 * |eu| * (vm + |ev|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hv_nn, abs_of_nonneg (by linarith only [hv_le1] : 0 ≤ 2 - v)]
          have h1a : |eu| * v ≤ |eu| * (vm + |ev|) := mul_le_mul_of_nonneg_left hv_hi (abs_nonneg _)
          have h1b : |eu| * (vm + |ev|) * (2 - v) ≤ |eu| * (vm + |ev|) * 2 :=
            mul_le_mul_of_nonneg_left h2v_hi (mul_nonneg (abs_nonneg _) (by linarith only [hvm0, abs_nonneg ev]))
          have h1c : |eu| * v * (2 - v) ≤ |eu| * (vm + |ev|) * (2 - v) :=
            mul_le_mul_of_nonneg_right h1a (by linarith only [hv_le1])
          linarith only [h1b, h1c]
        linarith only [(abs_le.mp h1).2]
      have heq : u * v * (2 - v) = um * v * (2 - v) - eu * v * (2 - v) := by rw [hu_eq]; ring
      linarith only [ha, hb, hc, heq]
    linarith only [h1, h2, h3, h4]
  -- Upper bound on 2 * B_pert_err in terms of q * s^2
  have hBerr_le : 2 * ((2 * vm + um) * |ev| + |eu| * (wm + 2 * vm + 2 * um + 2 * |ev| + |eu|) +
      (um + |eu|) * |ew|) ≤ q * s ^ 2 * (1 / 40 + L / 60 + L ^ 2 / 500) := by
    have heu_s2 : |eu| ≤ q * s ^ 2 / 768 := by
      have hs_sq : s ≤ s ^ 2 := by nlinarith only [hs1]
      have := mul_le_mul_of_nonneg_left hs_sq (show 0 ≤ q / 768 by positivity)
      linarith only [heu, this]
    have heu_c : |eu| ≤ q / 384 := by
      have := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ q / 768 by positivity)
      linarith only [heu, this]
    have hev_c : |ev| ≤ q * (L + 6) / 192 := by
      have := mul_le_mul_of_nonneg_right hs2_le4 (show 0 ≤ q * (L + 6) / 768 by positivity)
      linarith only [hev, this]
    have hew_s2 : |ew| ≤ q * s ^ 2 * (L ^ 2 + 12 * L + 22) / 384 := by
      have hss : s ^ 3 ≤ 2 * s ^ 2 := by nlinarith only [hs1, hs2]
      have := mul_le_mul_of_nonneg_right hss (show 0 ≤ q * (L ^ 2 + 12 * L + 22) / 768 by positivity)
      linarith only [hew, this]
    have hum_q : um ≤ q / 2 := by
      have := mul_le_mul_of_nonneg_left hk_hi hq0.le
      linarith only [hum_hi, this]
    have h1 : (2 * vm + um) * |ev| ≤
        q ^ 2 * s ^ 2 * ((2 * (3 / 5 * L + 1) + 1 / 2) * ((L + 6) / 768)) := by
      have ha : 2 * vm + um ≤ q * (2 * (3 / 5 * L + 1) + 1 / 2) := by linarith only [hvm_hi, hum_q]
      have hb : 0 ≤ 2 * vm + um := by linarith only [hvm0, hum_nn]
      have hc := mul_le_mul ha hev (abs_nonneg _) (by positivity)
      linarith only [hc]
    have h2 : |eu| * (wm + 2 * vm + 2 * um + 2 * |ev| + |eu|) ≤
        q ^ 2 * s ^ 2 * ((1 / 768) * ((3 / 4 * L ^ 2 + 8 / 3 * L + 2) +
          2 * (3 / 5 * L + 1) + 1 + (4 * L + 25) / 384)) := by
      have ha : wm + 2 * vm + 2 * um + 2 * |ev| + |eu| ≤
          q * ((3 / 4 * L ^ 2 + 8 / 3 * L + 2) + 2 * (3 / 5 * L + 1) + 1 + (4 * L + 25) / 384) := by
        linarith only [hwm_hi, hvm_hi, hum_q, hev_c, heu_c]
      have hb : 0 ≤ wm + 2 * vm + 2 * um + 2 * |ev| + |eu| := by positivity
      have hc := mul_le_mul heu_s2 ha hb (by positivity)
      linarith only [hc]
    have h3 : (um + |eu|) * |ew| ≤
        q ^ 2 * s ^ 2 * ((193 / 384) * ((L ^ 2 + 12 * L + 22) / 384)) := by
      have ha : um + |eu| ≤ q * (193 / 384) := by linarith only [hum_q, heu_c]
      have hb : 0 ≤ um + |eu| := add_nonneg hum_nn (abs_nonneg _)
      have hc := mul_le_mul ha hew_s2 (abs_nonneg _) (by positivity)
      linarith only [hc]
    have hpoly : 2 * ((2 * (3 / 5 * L + 1) + 1 / 2) * ((L + 6) / 768) +
        (1 / 768) * ((3 / 4 * L ^ 2 + 8 / 3 * L + 2) + 2 * (3 / 5 * L + 1) + 1 + (4 * L + 25) / 384) +
        (193 / 384) * ((L ^ 2 + 12 * L + 22) / 384)) ≤
        5 * (1 / 40 + L / 60 + L ^ 2 / 500) := by
      nlinarith only [hL0, sq_nonneg L]
    have hsum123 : 2 * ((2 * vm + um) * |ev| + |eu| * (wm + 2 * vm + 2 * um + 2 * |ev| + |eu|) +
        (um + |eu|) * |ew|) ≤
        q ^ 2 * s ^ 2 * (5 * (1 / 40 + L / 60 + L ^ 2 / 500)) := by
      have := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ q ^ 2 * s ^ 2 by positivity)
      linarith only [h1, h2, h3, this]
    have hq2 : q ^ 2 * s ^ 2 * (5 * (1 / 40 + L / 60 + L ^ 2 / 500)) ≤
        q * s ^ 2 * (1 / 40 + L / 60 + L ^ 2 / 500) := by
      have hfac : 0 ≤ q * s ^ 2 * (1 / 40 + L / 60 + L ^ 2 / 500) := by positivity
      have := mul_le_mul_of_nonneg_right (show 5 * q ≤ 1 by linarith only [hq5]) hfac
      linarith only [this]
    linarith only [hsum123, hq2]
  -- Upper bound on eps * w
  have hepsw_le : eps * w ≤ q * s ^ 2 * (9 / 400 + 3 / 100 * L + 4 / 500 * L ^ 2) := by
    have heps_le : eps ≤ s ^ 2 / 100 := by
      have := mul_le_mul_of_nonneg_left ht25 (show 0 ≤ s ^ 2 / 4 by positivity)
      dsimp [eps]; linarith only [this]
    have hew_c : |ew| ≤ q * (8 * (L ^ 2 + 12 * L + 22) / 768) := by
      have := mul_le_mul_of_nonneg_right hs3_le8
        (show 0 ≤ q * (L ^ 2 + 12 * L + 22) / 768 by positivity)
      linarith only [hew, this]
    have hw_hi : w ≤ q * (9 / 4 + 3 * L + 4 / 5 * L ^ 2) := by
      have h1 : -ew ≤ q * (8 * (L ^ 2 + 12 * L + 22) / 768) := by linarith only [(abs_le.mp hew_c).1]
      have h2 : (3 / 4 * L ^ 2 + 8 / 3 * L + 2) + 8 * (L ^ 2 + 12 * L + 22) / 768 ≤
          9 / 4 + 3 * L + 4 / 5 * L ^ 2 := by nlinarith only [hL0, sq_nonneg L]
      have h3 : q * ((3 / 4 * L ^ 2 + 8 / 3 * L + 2) + 8 * (L ^ 2 + 12 * L + 22) / 768) ≤
          q * (9 / 4 + 3 * L + 4 / 5 * L ^ 2) := mul_le_mul_of_nonneg_left h2 hq0.le
      linarith only [hw_eq, hwm_hi, h1, h3]
    have hmul := mul_le_mul heps_le hw_hi hw_nn (by positivity)
    linarith only [hmul]
  -- Linear term
  have hlin_id : 2 * um - 4 * vm + wm + 2 * eps =
      s * t / 6 + q * (k * s ^ 2 * L ^ 2 + s * (-2 + 7 / 3 * s - s ^ 2 / 2) * L +
        s * (-7 / 6 + s / 2)) := by
    dsimp [um, vm, wm, eps, k, b]; ring
  have hlin_lo : 2 * u - 4 * v + w + 2 * eps ≥
      q * (k * s ^ 2 * L ^ 2 + s * (-2 + 7 / 3 * s - s ^ 2 / 2) * L + s * (-7 / 6 + s / 2) -
        (2 * s + 4 * s ^ 2 * (L + 6) + s ^ 3 * (L ^ 2 + 12 * L + 22)) / 768) := by
    have hst : 0 ≤ s * t / 6 := by positivity
    have ha : -2 * eu ≥ -2 * (q * s / 768) := by linarith only [(abs_le.mp heu).2]
    have hb : 4 * ev ≥ -4 * (q * s ^ 2 * (L + 6) / 768) := by linarith only [(abs_le.mp hev).1]
    have hc : -ew ≥ -(q * s ^ 3 * (L ^ 2 + 12 * L + 22) / 768) := by linarith only [(abs_le.mp hew).2]
    have hdiff : 2 * u - 4 * v + w + 2 * eps =
        (2 * um - 4 * vm + wm + 2 * eps) - 2 * eu + 4 * ev - ew := by
      rw [hu_eq, hv_eq, hw_eq]; ring
    rw [hdiff, hlin_id]
    linarith only [hst, ha, hb, hc]
  -- Final positivity via Bernstein polynomials in x in [0, 1] and z = L - 8/5 >= 0
  let z : ℝ := L - 8 / 5
  have hz : 0 ≤ z := by dsimp [z]; linarith only [hL]
  have hcomb : (k * s ^ 2 * L ^ 2 + s * (-2 + 7 / 3 * s - s ^ 2 / 2) * L + s * (-7 / 6 + s / 2) -
      (2 * s + 4 * s ^ 2 * (L + 6) + s ^ 3 * (L ^ 2 + 12 * L + 22)) / 768) -
      s ^ 2 * (1 / 20 + L / 20 + L ^ 2 / 100) =
      ((9383 / 19200 : ℝ) * (1 - x) ^ 4 + (16091 / 6400 : ℝ) * x * (1 - x) ^ 3 +
       (13909 / 3200 : ℝ) * x ^ 2 * (1 - x) ^ 2 + (13699 / 4800 : ℝ) * x ^ 3 * (1 - x) +
       (493 / 800 : ℝ) * x ^ 4) * z ^ 2 +
      ((3979 / 3000 : ℝ) * (1 - x) ^ 4 + (64839 / 8000 : ℝ) * x * (1 - x) ^ 3 +
       (129947 / 8000 : ℝ) * x ^ 2 * (1 - x) ^ 2 + (36473 / 3000 : ℝ) * x ^ 3 * (1 - x) +
       (5919 / 2000 : ℝ) * x ^ 4) * z +
      ((919 / 10000 : ℝ) * (1 - x) ^ 4 + (119881 / 40000 : ℝ) * x * (1 - x) ^ 3 +
       (741351 / 80000 : ℝ) * x ^ 2 * (1 - x) ^ 2 + (2019197 / 240000 : ℝ) * x ^ 3 * (1 - x) +
       (271787 / 120000 : ℝ) * x ^ 4) := by
    dsimp [s, k, z]; ring
  have hcomb_nn : 0 ≤ q * ((k * s ^ 2 * L ^ 2 + s * (-2 + 7 / 3 * s - s ^ 2 / 2) * L +
      s * (-7 / 6 + s / 2) -
      (2 * s + 4 * s ^ 2 * (L + 6) + s ^ 3 * (L ^ 2 + 12 * L + 22)) / 768) -
      s ^ 2 * (1 / 20 + L / 20 + L ^ 2 / 100)) := by
    apply mul_nonneg hq0.le
    rw [hcomb]
    positivity
  have hEB : q * s ^ 2 * (9 / 400 + 3 / 100 * L + 4 / 500 * L ^ 2) +
      q * s ^ 2 * (1 / 40 + L / 60 + L ^ 2 / 500) ≤
      q * s ^ 2 * (1 / 20 + L / 20 + L ^ 2 / 100) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [hL0, sq_nonneg L]
  linarith only [hcub_nn, hBmain, hBpert, hBerr_le, hepsw_le, hlin_lo, hcomb_nn, hEB]

end Mo107534H1

theorem OMA.solution : OMA.R_mo_107534_R3.H1 := by
  intro n hn x hx0 hx1
  dsimp only
  let N : ℝ := (n : ℝ) + 1
  let L : ℝ := Real.log N
  let s : ℝ := x + 1
  let q : ℝ := (1 / N) ^ s
  let t : ℝ := 1 / N ^ 2
  let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log N))
  let g := fun k : ℕ => Real.log N - Real.log k
  let S := ∑ k ∈ Finset.Icc 1 n, w k
  let M1 := ∑ k ∈ Finset.Icc 1 n, w k * g k
  let M2 := ∑ k ∈ Finset.Icc 1 n, w k * g k ^ 2
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hs1 : 1 ≤ s := by dsimp [s]; linarith
  have hs2 : s ≤ 2 := by dsimp [s]; linarith
  have hs0 : 0 < s := by linarith
  have hL : 8 / 5 ≤ L :=
    Mo107534H1.log_five_ge.trans (Real.log_le_log (by norm_num) hN5)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (div_pos zero_lt_one hN0) s
  have hq5 : q ≤ 1 / 5 := by
    have h1 : (1 / N) ^ s ≤ 1 / N := by
      calc (1 / N) ^ s ≤ (1 / N) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (div_pos zero_lt_one hN0)
              ((div_le_one hN0).mpr (by linarith)) hs1
        _ = 1 / N := Real.rpow_one _
    have h2 : 1 / N ≤ 1 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN5
    exact h1.trans h2
  have ht0 : 0 < t := by dsimp [t]; positivity
  have htq : t ≤ q := by
    dsimp [t, q]
    calc 1 / N ^ 2 = (1 / N) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ (1 / N) ^ s :=
          Real.rpow_le_rpow_of_exponent_ge (div_pos zero_lt_one hN0)
            ((div_le_one hN0).mpr (by linarith)) hs2
  have ht25 : t ≤ 1 / 25 := by
    dsimp [t]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hqL : q * L ≤ 2 / 5 := Mo107534H1.q_mul_log_le N s hN5 hs1
  have ⟨hr0, hr1, hr2⟩ := Mo107534H1.remainder_bounds_H1 n hn x hx0 hx1
  let A0 := (1 - q) / s + q * (7 - s) / 12 + (s - 1) * t / 12
  let B0 := (1 - q) / s ^ 2 - q * L / s + q * ((7 - s) * L + 1) / 12 - t / 12
  let C0 := 2 * (1 - q) / s ^ 3 - 2 * q * L / s ^ 2 - q * L ^ 2 / s +
            q * ((7 - s) * L ^ 2 + 2 * L) / 12
  let r0 := (S + 1 / 2) / N - A0
  let r1 := M1 / N - B0
  let r2 := M2 / N - C0
  have halg := Mo107534H1.H1_algebra x L q t r0 r1 r2 hx0 hx1 hL hq0 hq5 ht0 htq ht25 hqL
    hr0 hr1 hr2
  have hscale : s ^ 5 / N ^ 3 * ((1 + 2 * S) * M1 ^ 2 - S * (1 + S) * M2) =
      let k : ℝ := (3 - s) * (4 - s) / 12
      let b : ℝ := 1 - s ^ 2 / 12
      let u := q * k - t * s * (s - 1) / 12 - s * r0
      let v := q * (k * s * L + b) + t * s ^ 2 / 12 - s ^ 2 * r1
      let w' := q * (k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2) - s ^ 3 * r2
      let eps := s ^ 2 * t / 4
      2 * (1 - u) * (1 - v) ^ 2 - ((1 - u) ^ 2 - eps) * (2 - w') := by
    dsimp only [r0, r1, r2, A0, B0, C0, t]
    field_simp [hN0.ne', hs0.ne']
    ring
  have hpos : 0 < s ^ 5 / N ^ 3 := by positivity
  exact nonneg_of_mul_nonneg_right (hscale ▸ halg) hpos
