import OMAReductions.R_mo_107534_R3

/-!
# Proof of mo-107534.R3.H2

Uniform proof for all n >= 4 and 1 < x < 7/2 via centered fourth-order
Euler-Maclaurin on [1/N, 1] (N = n + 1), extracting the B4-type boundary
term -(f3(1) - f3(1/N)) / (768 N^4) and halving the Peano remainder bound.
-/

namespace Mo107534H2

open Finset MeasureTheory intervalIntegral

noncomputable def F (p A B C t : ℝ) : ℝ :=
  t ^ p * (A * (Real.log t) ^ 2 + B * Real.log t + C)

def prod3 (p : ℝ) : ℝ := p * (p - 1) * (p - 2)
def prod3' (p : ℝ) : ℝ := 3 * p ^ 2 - 6 * p + 2
def prod3'' (p : ℝ) : ℝ := 6 * p - 6

def prod4 (p : ℝ) : ℝ := p * (p - 1) * (p - 2) * (p - 3)
def prod4' (p : ℝ) : ℝ :=
  (p - 1) * (p - 2) * (p - 3) + p * (p - 2) * (p - 3) +
  p * (p - 1) * (p - 3) + p * (p - 1) * (p - 2)
def prod4'' (p : ℝ) : ℝ :=
  2 * ((p - 2) * (p - 3) + (p - 1) * (p - 3) + (p - 1) * (p - 2) +
       p * (p - 3) + p * (p - 2) + p * (p - 1))

noncomputable def thirdF (p A B C : ℝ) : ℝ → ℝ :=
  F (p - 3) (prod3 p * A) (prod3 p * B + 2 * prod3' p * A)
    (prod3 p * C + prod3' p * B + prod3'' p * A)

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
  have hs : x + 1 ≠ 0 := by linarith
  rw [integral_F_pos x 0 0 1 (1 / N) (div_pos zero_lt_one hN0) ((div_le_one hN0).mpr hN) hs]
  dsimp only [F]; field_simp [hs]; ring

lemma integral_F1 (x N : ℝ) (hN : 1 ≤ N) (hx : 0 ≤ x) :
    (∫ t in (1 / N)..1, F x 0 (-1) 0 t) =
      (1 - (1 / N) ^ (x + 1)) / (x + 1) ^ 2 - (1 / N) ^ (x + 1) * Real.log N / (x + 1) := by
  have hN0 : 0 < N := by linarith
  have hs : x + 1 ≠ 0 := by linarith
  rw [integral_F_pos x 0 (-1) 0 (1 / N) (div_pos zero_lt_one hN0) ((div_le_one hN0).mpr hN) hs]
  dsimp only [F]
  rw [Real.log_div one_ne_zero hN0.ne', Real.log_one, zero_sub]
  field_simp [hs]; ring

lemma integral_F2 (x N : ℝ) (hN : 1 ≤ N) (hx : 0 ≤ x) :
    (∫ t in (1 / N)..1, F x 1 0 0 t) =
      2 * (1 - (1 / N) ^ (x + 1)) / (x + 1) ^ 3 -
      2 * (1 / N) ^ (x + 1) * Real.log N / (x + 1) ^ 2 -
      (1 / N) ^ (x + 1) * (Real.log N) ^ 2 / (x + 1) := by
  have hN0 : 0 < N := by linarith
  have hs : x + 1 ≠ 0 := by linarith
  rw [integral_F_pos x 1 0 0 (1 / N) (div_pos zero_lt_one hN0) ((div_le_one hN0).mpr hN) hs]
  dsimp only [F]
  rw [Real.log_div one_ne_zero hN0.ne', Real.log_one, zero_sub]
  field_simp [hs]; ring

lemma integral_rpow_strip1 (x N : ℝ) (hN : 1 ≤ N) (hx2 : x ≤ 2) :
    (∫ t in (1 / N)..1, t ^ (x - 4)) ≤ N ^ 4 * (1 / N) ^ (x + 1) := by
  have hN0 : 0 < N := by linarith
  have hr : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hs : x - 4 + 1 ≠ 0 := by linarith
  have hF : (fun t : ℝ => t ^ (x - 4)) = F (x - 4) 0 0 1 := by funext t; simp [F]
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
    rw [heq]; field_simp [h3x]; ring
  rw [hval]
  have h3x : (1 : ℝ) ≤ 3 - x := by linarith
  have hpos : 0 < N ^ 4 * (1 / N) ^ (x + 1) := by positivity
  calc
    (N ^ 4 * (1 / N) ^ (x + 1) - 1) / (3 - x)
        ≤ N ^ 4 * (1 / N) ^ (x + 1) / (3 - x) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ ≤ N ^ 4 * (1 / N) ^ (x + 1) / 1 :=
          div_le_div_of_nonneg_left hpos.le (by norm_num) h3x
    _ = N ^ 4 * (1 / N) ^ (x + 1) := div_one _

lemma integral_log_pow_div (N : ℝ) (hN : 1 ≤ N) (k : ℕ) :
    (∫ t in (1 / N)..1, (-Real.log t) ^ k / t) = (Real.log N) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hN0 : 0 < N := by linarith
  have hr : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  let G : ℝ → ℝ := fun t => -((-Real.log t) ^ (k + 1) / ((k : ℝ) + 1))
  have hGcont : ContinuousOn G (Set.Icc (1 / N) 1) := by
    have hl : ContinuousOn Real.log (Set.Icc (1 / N) 1) :=
      Real.continuousOn_log.mono (fun t ht => (lt_of_lt_of_le hr ht.1).ne')
    exact ((hl.neg.pow (k + 1)).div_const _).neg
  have hderiv : ∀ t ∈ Set.Ioo (1 / N) 1, HasDerivAt G ((-Real.log t) ^ k / t) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hr ht.1
    have hd1 : HasDerivAt (fun u => -Real.log u) (-t⁻¹) t := (Real.hasDerivAt_log ht0.ne').neg
    have hd2 : HasDerivAt (fun u => (-Real.log u) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (-Real.log t) ^ k * (-t⁻¹)) t := by
      have h := (hasDerivAt_pow (k + 1) (-Real.log t)).comp t hd1
      rw [Nat.add_sub_cancel] at h
      exact h
    have hd3 := (hd2.div_const ((k : ℝ) + 1)).neg
    have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
    refine hd3.congr_deriv ?_
    push_cast
    field_simp [hk0, ht0.ne']
  have hint : IntervalIntegrable (fun t => (-Real.log t) ^ k / t) volume (1 / N) 1 := by
    have hc : ContinuousOn (fun t => (-Real.log t) ^ k / t) (Set.Icc (1 / N) 1) := by
      have hl : ContinuousOn Real.log (Set.Icc (1 / N) 1) :=
        Real.continuousOn_log.mono (fun t ht => (lt_of_lt_of_le hr ht.1).ne')
      exact (hl.neg.pow k).div continuousOn_id (fun t ht => (lt_of_lt_of_le hr ht.1).ne')
    exact hc.intervalIntegrable_of_Icc hr1
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hr1 hGcont hderiv hint
  rw [hftc]
  dsimp only [G]
  rw [Real.log_one, neg_zero, zero_pow (Nat.succ_ne_zero k), zero_div, neg_zero, zero_sub, neg_neg,
      Real.log_div one_ne_zero hN0.ne', Real.log_one, zero_sub, neg_neg]

lemma integral_rpow_m34_five :
    (∫ t in (1 / 5 : ℝ)..1, t ^ (-(3 / 4 : ℝ))) ≤ 4 / 3 := by
  have hr : (0 : ℝ) < 1 / 5 := by norm_num
  have hr1 : (1 / 5 : ℝ) ≤ 1 := by norm_num
  have hs : -(3 / 4 : ℝ) + 1 ≠ 0 := by norm_num
  have hF : (fun t : ℝ => t ^ (-(3 / 4 : ℝ))) = F (-(3 / 4)) 0 0 1 := by funext t; simp [F]
  rw [hF, integral_F_pos (-(3 / 4)) 0 0 1 (1 / 5) hr hr1 hs]
  dsimp only [F]
  have hpow : (2 / 3 : ℝ) ≤ (1 / 5 : ℝ) ^ (-(3 / 4 : ℝ) + 1) := by
    rw [show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num]
    have h1 : (2 / 3 : ℝ) = ((2 / 3 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
    rw [h1]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hval : (1 - (0 - 2 * (0 / (-(3 / 4 : ℝ) + 1))) / (-(3 / 4) + 1)) / (-(3 / 4) + 1) -
      (1 / 5 : ℝ) ^ (-(3 / 4 : ℝ) + 1) * (0 / (-(3 / 4) + 1) * Real.log (1 / 5) ^ 2 +
        (0 - 2 * (0 / (-(3 / 4) + 1))) / (-(3 / 4) + 1) * Real.log (1 / 5) +
        (1 - (0 - 2 * (0 / (-(3 / 4) + 1))) / (-(3 / 4) + 1)) / (-(3 / 4) + 1)) =
      4 * (1 - (1 / 5 : ℝ) ^ (-(3 / 4 : ℝ) + 1)) := by ring
  rw [hval]; linarith

lemma sum_trap_endpoints (f : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Icc 1 n, (f i + f (i + 1)) / 2) =
      (∑ k ∈ Icc 1 n, f k) + f (n + 1) / 2 - f 1 / 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp; ring
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih (by omega)]; ring

lemma sum_telescope_Icc (f : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Icc 1 n, (f (i + 1) - f i)) = f (n + 1) - f 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih (by omega)]; ring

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

lemma fourth_error_tail_centered (n : ℕ) (hn : 1 ≤ n) (p A B C : ℝ) :
    let N : ℝ := (n : ℝ) + 1
    let rem : ℝ :=
      ((∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) + C / 2) / N -
        ((∫ t in (1 / N)..1, F p A B C t) + F p A B C (1 / N) / (2 * N) +
          (F (p - 1) (p * A) (2 * A + p * B) (B + p * C) 1 -
           F (p - 1) (p * A) (2 * A + p * B) (B + p * C) (1 / N)) / (12 * N ^ 2) -
          (thirdF p A B C 1 - thirdF p A B C (1 / N)) / (768 * N ^ 4))
    |rem| ≤ (∫ t in (1 / N)..1, |fourthF p A B C t|) / (768 * N ^ 4) := by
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
  have h3eq : F (p - 1 - 1 - 1) a3 b3 c3 = thirdF p A B C := by
    funext t
    dsimp [F, thirdF, prod3, prod3', prod3'', a3, b3, c3, a2, b2, c2, a1, b1, c1]
    rw [show p - 1 - 1 - 1 = p - 3 by ring]; ring
  have h4eq : F (p - 1 - 1 - 1 - 1) a4 b4 c4 = fourthF p A B C := by
    funext t
    dsimp [F, fourthF, prod4, prod4', prod4'', a4, b4, c4, a3, b3, c3, a2, b2, c2, a1, b1, c1]
    rw [show p - 1 - 1 - 1 - 1 = p - 4 by ring]; ring
  let f0 := F p A B C
  let f1 := F (p - 1) a1 b1 c1
  let f2 := F (p - 1 - 1) a2 b2 c2
  let f3 := thirdF p A B C
  let f4 := fourthF p A B C
  have hc0 : ContinuousOn f0 (Set.Icc (1 / N) 1) := contOn_F_pos _ _ _ _ _ _ hr0
  have hc1 : ContinuousOn f1 (Set.Icc (1 / N) 1) := contOn_F_pos _ _ _ _ _ _ hr0
  have hc2 : ContinuousOn f2 (Set.Icc (1 / N) 1) := contOn_F_pos _ _ _ _ _ _ hr0
  have hc3 : ContinuousOn f3 (Set.Icc (1 / N) 1) := contOn_F_pos _ _ _ _ _ _ hr0
  have hc4 : ContinuousOn f4 (Set.Icc (1 / N) 1) := contOn_F_pos _ _ _ _ _ _ hr0
  have hi4 : IntervalIntegrable f4 volume (1 / N) 1 := hc4.intervalIntegrable_of_Icc hr1
  have hi0 : IntervalIntegrable f0 volume (1 / N) 1 := hc0.intervalIntegrable_of_Icc hr1
  have hd34_pos : ∀ t : ℝ, 0 < t → HasDerivAt f3 (f4 t) t := by
    intro t ht
    have h := hasDerivAt_F (p - 1 - 1 - 1) a3 b3 c3 t ht
    rw [h3eq, show F (p - 1 - 1 - 1 - 1) _ _ _ t = f4 t from congrFun h4eq t] at h
    exact h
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
  have hKc : Continuous K :=
    TrapezoidFourth.kernel_continuous.comp (continuous_const.mul continuous_id)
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
      (fun t ht => by
        have h := hasDerivAt_F (p - 1 - 1) a2 b2 c2 t (hsubo t ht)
        have h3t : F (p - 1 - 1 - 1) a3 b3 c3 t = f3 t := congrFun h3eq t
        simpa [f2, h3t, a3, b3, c3] using h)
      (fun t ht => hd34_pos t (hsubo t ht))
      (hint_sub f4 hi4 i hi)
    have htrap : trapezoidal_error f0 1 (pt i) (pt (i + 1)) =
        (1 / (2 * N)) * (f0 (pt i) + f0 (pt (i + 1))) - ∫ t in pt i..pt (i + 1), f0 t := by
      unfold trapezoidal_error; rw [trapezoidal_integral_one, hstep i]; ring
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
  have hptN : pt (n + 1) = 1 := by dsimp [pt, N]; push_cast; exact div_self hN0.ne'
  have hL1 : (∑ i ∈ Icc 1 n, (f0 (pt i) + f0 (pt (i + 1)))) =
      2 * ((∑ k ∈ Icc 1 n, f0 (pt k)) + f0 1 / 2 - f0 (1 / N) / 2) := by
    have h := sum_trap_endpoints (fun i => f0 (pt i)) n hn
    rw [← sum_div, hpt1, hptN] at h; linarith
  have hL2 : (∑ i ∈ Icc 1 n, ∫ t in pt i..pt (i + 1), f0 t) = ∫ t in (1 / N)..1, f0 t := by
    simpa [hpt1, hptN] using sum_integral_Icc f0 pt n hn (hint_sub f0 hi0)
  have hR1 : (∑ i ∈ Icc 1 n, (f1 (pt (i + 1)) - f1 (pt i))) = f1 1 - f1 (1 / N) := by
    simpa [hpt1, hptN] using sum_telescope_Icc (fun i => f1 (pt i)) n hn
  have hR2 : (∑ i ∈ Icc 1 n, ∫ t in pt i..pt (i + 1), K t * f4 t) =
      ∫ t in (1 / N)..1, K t * f4 t := by
    simpa [hpt1, hptN] using sum_integral_Icc (fun t => K t * f4 t) pt n hn (hint_sub _ hK4i)
  rw [hL1, hL2, hR1, hR2] at hsum
  have hf01 : f0 1 = C := by simp [f0, F]
  have hftc3 : (∫ t in (1 / N)..1, f4 t) = f3 1 - f3 (1 / N) :=
    integral_eq_sub_of_hasDerivAt_of_le hr1 hc3 (fun t ht => hd34_pos t (lt_trans hr0 ht.1)) hi4
  have hKc2 : Continuous (fun t => K t - 1 / 32) := hKc.sub continuous_const
  have hK2i : IntervalIntegrable (fun t => (K t - 1 / 32) * f4 t) volume (1 / N) 1 :=
    hi4.continuousOn_mul hKc2.continuousOn
  have hsplit : (∫ t in (1 / N)..1, K t * f4 t) =
      (1 / 32) * (f3 1 - f3 (1 / N)) + ∫ t in (1 / N)..1, (K t - 1 / 32) * f4 t := by
    rw [← hftc3, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi4.const_mul _) hK2i]
    apply intervalIntegral.integral_congr
    intro t _; ring
  have hrem : rem = -(1 / (24 * N ^ 4)) * ∫ t in (1 / N)..1, (K t - 1 / 32) * f4 t := by
    dsimp [rem, f0, f1, f3, a1, b1, c1, pt] at hsum hf01 hsplit ⊢
    rw [hf01, hsplit] at hsum
    have h1 : 1 / (2 * N) * (2 * ((∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) + C / 2 -
        F p A B C (1 / N) / 2)) =
        ((∑ k ∈ Icc 1 n, F p A B C ((k : ℝ) / N)) + C / 2) / N - F p A B C (1 / N) / (2 * N) := by
      field_simp [hN0.ne']
    have h2 : 1 / (24 * N ^ 4) * ((1 / 32) * (thirdF p A B C 1 - thirdF p A B C (1 / N)) +
        ∫ t in (1 / N)..1, (K t - 1 / 32) * f4 t) =
        (thirdF p A B C 1 - thirdF p A B C (1 / N)) / (768 * N ^ 4) +
        (1 / (24 * N ^ 4)) * ∫ t in (1 / N)..1, (K t - 1 / 32) * f4 t := by ring
    linarith only [hsum, h1, h2]
  rw [hrem, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (24 * N ^ 4))]
  have hKbound : ∀ t : ℝ, |K t - 1 / 32| ≤ 1 / 32 := by
    intro t
    let z := Int.fract (N * t)
    have hz0 : 0 ≤ z := Int.fract_nonneg (N * t)
    have hz1 : z < 1 := Int.fract_lt_one (N * t)
    have hprod0 : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.mpr hz1.le)
    have hprod1 : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
    have hK0 : 0 ≤ K t := by
      change 0 ≤ z ^ 2 * (1 - z) ^ 2; positivity
    have hK1 : K t ≤ 1 / 16 := by
      change z ^ 2 * (1 - z) ^ 2 ≤ 1 / 16
      rw [show z ^ 2 * (1 - z) ^ 2 = (z * (1 - z)) ^ 2 by ring]
      nlinarith
    rw [abs_le]; constructor <;> linarith
  have hint_abs : |∫ t in (1 / N)..1, (K t - 1 / 32) * f4 t| ≤
      (1 / 32) * ∫ t in (1 / N)..1, |f4 t| := by
    refine (abs_integral_le_integral_abs hr1).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hr1 hK2i.abs (hi4.abs.const_mul _)
      (fun t _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hKbound t) (abs_nonneg _))
  calc
    1 / (24 * N ^ 4) * |∫ t in (1 / N)..1, (K t - 1 / 32) * f4 t|
        ≤ 1 / (24 * N ^ 4) * ((1 / 32) * ∫ t in (1 / N)..1, |f4 t|) :=
          mul_le_mul_of_nonneg_left hint_abs (by positivity)
    _ = (∫ t in (1 / N)..1, |f4 t|) / (768 * N ^ 4) := by ring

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
    rw [heq]; nlinarith [Real.exp_pos (4 / 5 : ℝ)]
  calc
    (8 / 5 : ℝ) = Real.log (Real.exp (8 / 5 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 5 := Real.log_le_log (Real.exp_pos _) h85

lemma log_five_le : Real.log 5 ≤ 161 / 100 := by
  have h1 : (22361 / 10000 : ℝ) ≤ Real.exp (161 / 200 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 161 / 200) 6
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero] at hs
    norm_num [Nat.factorial] at hs
    linarith
  have h2 : (5 : ℝ) ≤ Real.exp (161 / 100 : ℝ) := by
    have heq : Real.exp (161 / 100 : ℝ) = Real.exp (161 / 200 : ℝ) * Real.exp (161 / 200 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [heq]; nlinarith
  calc
    Real.log 5 ≤ Real.log (Real.exp (161 / 100 : ℝ)) := Real.log_le_log (by norm_num) h2
    _ = 161 / 100 := Real.log_exp _

lemma log_six_ge : (7 / 4 : ℝ) ≤ Real.log 6 := by
  have h78 : Real.exp (7 / 8 : ℝ) ≤ 24 / 10 := by
    have hb := Real.exp_bound (x := (7 / 8 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero] at hb
    norm_num [Nat.factorial] at hb
    linarith [(abs_le.mp hb).2]
  have h74 : Real.exp (7 / 4 : ℝ) ≤ 6 := by
    have heq : Real.exp (7 / 4 : ℝ) = Real.exp (7 / 8 : ℝ) * Real.exp (7 / 8 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [heq]; nlinarith [Real.exp_pos (7 / 8 : ℝ)]
  calc
    (7 / 4 : ℝ) = Real.log (Real.exp (7 / 4 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 6 := Real.log_le_log (Real.exp_pos _) h74

lemma poly5_le_N (N : ℝ) (hN : 1 ≤ N) :
    let L := Real.log N
    1 + L + L ^ 2 / 2 + L ^ 3 / 6 + L ^ 4 / 24 + L ^ 5 / 120 ≤ N := by
  intro L
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hN
  have hs := Real.sum_le_exp_of_nonneg hL0 6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, Real.exp_log hN0] at hs
  norm_num [Nat.factorial] at hs
  linarith

lemma exp5_bounds_5 (N : ℝ) (hN : 5 ≤ N) :
    let L := Real.log N
    L / N ≤ 1 / 3 ∧ L ^ 2 / N ≤ 14 / 25 ∧ L ^ 3 / N ≤ 8 / 5 ∧
    L / N ^ 2 ≤ 67 / 1000 ∧ L ^ 2 / N ^ 2 ≤ 11 / 100 ∧ L ^ 3 / N ^ 2 ≤ 17 / 100 := by
  intro L
  have hN0 : 0 < N := by linarith
  have hL : 8 / 5 ≤ L := log_five_ge.trans (Real.log_le_log (by norm_num) hN)
  let P := 1 + L + L ^ 2 / 2 + L ^ 3 / 6 + L ^ 4 / 24 + L ^ 5 / 120
  have hP : P ≤ N := poly5_le_N N (by linarith)
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hP2 : P ^ 2 ≤ N ^ 2 := by nlinarith only [hP, hP0, hN0]
  let z := L - 8 / 5
  have hz : 0 ≤ z := by dsimp [z]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hN0]
    have h1 : 1 / 3 * P - L = (5771/140625:ℝ) + (3442/5625:ℝ) * z + (1711/2250:ℝ) * z^2 + (97/450:ℝ) * z^3 + (13/360:ℝ) * z^4 + (1/360:ℝ) * z^5 := by dsimp [P, z]; ring
    have h2 : 0 ≤ 1 / 3 * P - L := by rw [h1]; positivity
    linarith only [h2, hP]
  · rw [div_le_iff₀ hN0]
    have h1 : 14 / 25 * P - L ^ 2 =
        (7 / 1500 : ℝ) * z ^ 3 * (z - 1 / 2) ^ 2 + (49 / 750 : ℝ) * z ^ 2 * (z - 1 / 2) ^ 2 +
        (4263 / 10000 : ℝ) * z * (z - 1 / 2) ^ 2 + (103127 / 150000 : ℝ) * (z - 1 / 2) ^ 2 +
        (626647 / 25000000 : ℝ) + (88949 / 1000000 : ℝ) * z := by dsimp [P, z]; ring
    have h2 : 0 ≤ 14 / 25 * P - L ^ 2 := by rw [h1]; positivity
    linarith only [h2, hP]
  · rw [div_le_iff₀ hN0]
    have h1 : 8 / 5 * P - L ^ 3 =
        (1 / 75 : ℝ) * z ^ 3 * (z - 9 / 5) ^ 2 + (83 / 375 : ℝ) * z ^ 2 * (z - 9 / 5) ^ 2 +
        (1478 / 1875 : ℝ) * z * (z - 9 / 5) ^ 2 + (9101 / 9375 : ℝ) * (z - 9 / 5) ^ 2 +
        (148987 / 234375 : ℝ) + (9356 / 9375 : ℝ) * z := by dsimp [P, z]; ring
    have h2 : 0 ≤ 8 / 5 * P - L ^ 3 := by rw [h1]; positivity
    linarith only [h2, hP]
  · rw [div_le_iff₀ (sq_pos_of_pos hN0)]
    have h1 : 67 / 1000 * P ^ 2 - L = (52477047547/2197265625000:ℝ) + (96245531519/43945312500:ℝ) * z + (26997704471/8789062500:ℝ) * z^2 + (1674212281/878906250:ℝ) * z^3 + (98343739/117187500:ℝ) * z^4 + (96110629/351562500:ℝ) * z^5 + (14970413/225000000:ℝ) * z^6 + (11189/937500:ℝ) * z^7 + (108607/72000000:ℝ) * z^8 + (871/7200000:ℝ) * z^9 + (67/14400000:ℝ) * z^10 := by dsimp [P, z]; ring
    have h2 : 0 ≤ 67 / 1000 * P ^ 2 - L := by rw [h1]; positivity
    linarith only [h2, hP2]
  · rw [div_le_iff₀ (sq_pos_of_pos hN0)]
    have h1 : 11 / 100 * P ^ 2 - L ^ 2 = (23307798851/219726562500:ℝ) + (8953907227/4394531250:ℝ) * z + (3553552693/878906250:ℝ) * z^2 + (274870673/87890625:ℝ) * z^3 + (16145987/11718750:ℝ) * z^4 + (15779357/35156250:ℝ) * z^5 + (2457829/22500000:ℝ) * z^6 + (1837/93750:ℝ) * z^7 + (17831/7200000:ℝ) * z^8 + (143/720000:ℝ) * z^9 + (11/1440000:ℝ) * z^10 := by dsimp [P, z]; ring
    have h2 : 0 ≤ 11 / 100 * P ^ 2 - L ^ 2 := by rw [h1]; positivity
    linarith only [h2, hP2]
  · rw [div_le_iff₀ (sq_pos_of_pos hN0)]
    have h1 : 17 / 100 * P ^ 2 - L ^ 3 = (5339325497/219726562500:ℝ) + (1820811169/4394531250:ℝ) * z + (2631413821/878906250:ℝ) * z^2 + (336909506/87890625:ℝ) * z^3 + (24952889/11718750:ℝ) * z^4 + (24386279/35156250:ℝ) * z^5 + (3798463/22500000:ℝ) * z^6 + (2839/93750:ℝ) * z^7 + (27557/7200000:ℝ) * z^8 + (221/720000:ℝ) * z^9 + (17/1440000:ℝ) * z^10 := by dsimp [P, z]; ring
    have h2 : 0 ≤ 17 / 100 * P ^ 2 - L ^ 3 := by rw [h1]; positivity
    linarith only [h2, hP2]

lemma exp5_bounds_6 (N : ℝ) (hN : 6 ≤ N) :
    let L := Real.log N
    L / N ^ 2 ≤ 54 / 1000 ∧ L ^ 2 / N ^ 2 ≤ 95 / 1000 ∧ L ^ 3 / N ^ 2 ≤ 165 / 1000 := by
  intro L
  have hN0 : 0 < N := by linarith
  have hL : 7 / 4 ≤ L := log_six_ge.trans (Real.log_le_log (by norm_num) hN)
  let P := 1 + L + L ^ 2 / 2 + L ^ 3 / 6 + L ^ 4 / 24 + L ^ 5 / 120
  have hP : P ≤ N := poly5_le_N N (by linarith)
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hP2 : P ^ 2 ≤ N ^ 2 := by nlinarith only [hP, hP0, hN0]
  let z := L - 7 / 4
  have hz : 0 ≤ z := by dsimp [z]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (sq_pos_of_pos hN0)]
    have h1 : 54 / 1000 * P ^ 2 - L = (4796334667/838860800000:ℝ) + (50902200193/20971520000:ℝ) * z + (34244122683/10485760000:ℝ) * z^2 + (653548251/327680000:ℝ) * z^3 + (282100311/327680000:ℝ) * z^4 + (55988463/204800000:ℝ) * z^5 + (1321359/20480000:ℝ) * z^6 + (14283/1280000:ℝ) * z^7 + (3459/2560000:ℝ) * z^8 + (33/320000:ℝ) * z^9 + (3/800000:ℝ) * z^10 := by dsimp [P, z]; ring
    have h2 : 0 ≤ 54 / 1000 * P ^ 2 - L := by rw [h1]; positivity
    linarith only [h2, hP2]
  · rw [div_le_iff₀ (sq_pos_of_pos hN0)]
    have h1 : 95 / 1000 * P ^ 2 - L ^ 2 = (79310332891/3019898880000:ℝ) + (190959075889/75497472000:ℝ) * z + (179130707659/37748736000:ℝ) * z^2 + (4139138923/1179648000:ℝ) * z^3 + (595545101/393216000:ℝ) * z^4 + (354593599/737280000:ℝ) * z^5 + (8368607/73728000:ℝ) * z^6 + (10051/512000:ℝ) * z^7 + (21907/9216000:ℝ) * z^8 + (209/1152000:ℝ) * z^9 + (19/2880000:ℝ) * z^10 := by dsimp [P, z]; ring
    have h2 : 0 ≤ 95 / 1000 * P ^ 2 - L ^ 2 := by rw [h1]; positivity
    linarith only [h2, hP2]
  · rw [div_le_iff₀ (sq_pos_of_pos hN0)]
    have h1 : 165 / 1000 * P ^ 2 - L ^ 3 = (5353173779/1006632960000:ℝ) + (32325966041/25165824000:ℝ) * z + (59501495171/12582912000:ℝ) * z^2 + (2003127587/393216000:ℝ) * z^3 + (344789269/131072000:ℝ) * z^4 + (205291031/245760000:ℝ) * z^5 + (4844983/24576000:ℝ) * z^6 + (17457/512000:ℝ) * z^7 + (12683/3072000:ℝ) * z^8 + (121/384000:ℝ) * z^9 + (11/960000:ℝ) * z^10 := by dsimp [P, z]; ring
    have h2 : 0 ≤ 165 / 1000 * P ^ 2 - L ^ 3 := by rw [h1]; positivity
    linarith only [h2, hP2]

lemma centered_em_eq (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    let N : ℝ := (n : ℝ) + 1
    let L : ℝ := Real.log N
    let s : ℝ := x + 1
    let q : ℝ := (1 / N) ^ s
    let t : ℝ := 1 / N ^ 2
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log N))
    let g := fun k : ℕ => Real.log N - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    let M1 := ∑ k ∈ Icc 1 n, w k * g k
    let M2 := ∑ k ∈ Icc 1 n, w k * g k ^ 2
    let A0 := (1 - q) / s + q * (7 - s) / 12 + (s - 1) * t / 12 -
              (t ^ 2 - q) * prod3 x / 768
    let B0 := (1 - q) / s ^ 2 - q * L / s + q * ((7 - s) * L + 1) / 12 - t / 12 +
              (t ^ 2 * prod3' x + q * (prod3 x * L - prod3' x)) / 768
    let C0 := 2 * (1 - q) / s ^ 3 - 2 * q * L / s ^ 2 - q * L ^ 2 / s +
              q * ((7 - s) * L ^ 2 + 2 * L) / 12 -
              (t ^ 2 * prod3'' x - q * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x)) / 768
    |(S + 1 / 2) / N - A0| ≤ (∫ u in (1 / N)..1, |fourthF x 0 0 1 u|) / (768 * N ^ 4) ∧
    |M1 / N - B0| ≤ (∫ u in (1 / N)..1, |fourthF x 0 (-1) 0 u|) / (768 * N ^ 4) ∧
    |M2 / N - C0| ≤ (∫ u in (1 / N)..1, |fourthF x 1 0 0 u|) / (768 * N ^ 4) := by
  intro N L s q t w g S M1 M2 A0 B0 C0
  have hN1 : (1 : ℝ) ≤ N := by dsimp [N]; linarith
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < 1 / N := div_pos zero_lt_one hN0
  have hs0 : x + 1 ≠ 0 := by linarith
  have hlogr : Real.log (1 / N) = -L := by
    rw [Real.log_div one_ne_zero hN0.ne', Real.log_one, zero_sub]
  have hrpow_x : (1 / N) ^ x = N * q := by
    dsimp [q, s]; rw [Real.rpow_add hr0, Real.rpow_one]; field_simp [hN0.ne']
  have hrpow_xm1 : (1 / N) ^ (x - 1) = N ^ 2 * q := by
    dsimp [q, s]
    have h1 : (1 / N) ^ (x + 1) = (1 / N) ^ (x - 1) * (1 / N) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    rw [h1, show (1 / N) ^ (2 : ℝ) = 1 / N ^ 2 by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    field_simp [hN0.ne']
  have hrpow_xm3 : (1 / N) ^ (x - 3) = N ^ 4 * q := by
    dsimp [q, s]
    have h1 : (1 / N) ^ (x + 1) = (1 / N) ^ (x - 3) * (1 / N) ^ (4 : ℝ) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    rw [h1, show (1 / N) ^ (4 : ℝ) = 1 / N ^ 4 by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    field_simp [hN0.ne']
  have hgrid : ∀ A B C : ℝ,
      (∑ k ∈ Icc 1 n, F x A B C ((k : ℝ) / N)) =
        ∑ k ∈ Icc 1 n, w k * (A * g k ^ 2 - B * g k + C) := by
    intro A B C
    simpa [F, w, g, N] using (PowerSumCurvatureRegion.raw_grid n x A B C).symm
  refine ⟨?_, ?_, ?_⟩
  · have he := fourth_error_tail_centered n hn x 0 0 1
    dsimp only at he
    have hS : (∑ k ∈ Icc 1 n, F x 0 0 1 ((k : ℝ) / N)) = S := by
      rw [hgrid]; apply sum_congr rfl; intro k _; ring
    have hA : (∫ u in (1 / N)..1, F x 0 0 1 u) + F x 0 0 1 (1 / N) / (2 * N) +
        (F (x - 1) (x * 0) (2 * 0 + x * 0) (0 + x * 1) 1 -
         F (x - 1) (x * 0) (2 * 0 + x * 0) (0 + x * 1) (1 / N)) / (12 * N ^ 2) -
        (thirdF x 0 0 1 1 - thirdF x 0 0 1 (1 / N)) / (768 * N ^ 4) = A0 := by
      rw [integral_F0 x N hN1 hx]
      dsimp only [thirdF, F, A0, s, t]
      rw [hrpow_x, hrpow_xm1, hrpow_xm3, hlogr, Real.log_one, Real.one_rpow, Real.one_rpow]
      change (1 - q) / (x + 1) + N * q * (0 * (-L) ^ 2 + 0 * -L + 1) / (2 * N) +
        (1 * (x * 0 * 0 ^ 2 + (2 * 0 + x * 0) * 0 + (0 + x * 1)) -
         N ^ 2 * q * (x * 0 * (-L) ^ 2 + (2 * 0 + x * 0) * -L + (0 + x * 1))) / (12 * N ^ 2) -
        (1 * (prod3 x * 0 * 0 ^ 2 + (prod3 x * 0 + 2 * prod3' x * 0) * 0 +
              (prod3 x * 1 + prod3' x * 0 + prod3'' x * 0)) -
         N ^ 4 * q * (prod3 x * 0 * (-L) ^ 2 + (prod3 x * 0 + 2 * prod3' x * 0) * -L +
              (prod3 x * 1 + prod3' x * 0 + prod3'' x * 0))) / (768 * N ^ 4) =
        (1 - q) / (x + 1) + q * (7 - (x + 1)) / 12 + (x + 1 - 1) * (1 / N ^ 2) / 12 -
        ((1 / N ^ 2) ^ 2 - q) * prod3 x / 768
      field_simp [hN0.ne', hs0]; ring
    rw [hS, hA] at he; exact he
  · have he := fourth_error_tail_centered n hn x 0 (-1) 0
    dsimp only at he
    have hM1 : (∑ k ∈ Icc 1 n, F x 0 (-1) 0 ((k : ℝ) / N)) = M1 := by
      rw [hgrid]; apply sum_congr rfl; intro k _; ring
    have hB : (∫ u in (1 / N)..1, F x 0 (-1) 0 u) + F x 0 (-1) 0 (1 / N) / (2 * N) +
        (F (x - 1) (x * 0) (2 * 0 + x * (-1)) (-1 + x * 0) 1 -
         F (x - 1) (x * 0) (2 * 0 + x * (-1)) (-1 + x * 0) (1 / N)) / (12 * N ^ 2) -
        (thirdF x 0 (-1) 0 1 - thirdF x 0 (-1) 0 (1 / N)) / (768 * N ^ 4) = B0 := by
      rw [integral_F1 x N hN1 hx]
      dsimp only [thirdF, F, B0, s, t]
      rw [hrpow_x, hrpow_xm1, hrpow_xm3, hlogr, Real.log_one, Real.one_rpow, Real.one_rpow]
      change (1 - q) / (x + 1) ^ 2 - q * L / (x + 1) +
        N * q * (0 * (-L) ^ 2 + -1 * -L + 0) / (2 * N) +
        (1 * (x * 0 * 0 ^ 2 + (2 * 0 + x * -1) * 0 + (-1 + x * 0)) -
         N ^ 2 * q * (x * 0 * (-L) ^ 2 + (2 * 0 + x * -1) * -L + (-1 + x * 0))) / (12 * N ^ 2) -
        (1 * (prod3 x * 0 * 0 ^ 2 + (prod3 x * -1 + 2 * prod3' x * 0) * 0 +
              (prod3 x * 0 + prod3' x * -1 + prod3'' x * 0)) -
         N ^ 4 * q * (prod3 x * 0 * (-L) ^ 2 + (prod3 x * -1 + 2 * prod3' x * 0) * -L +
              (prod3 x * 0 + prod3' x * -1 + prod3'' x * 0))) / (768 * N ^ 4) =
        (1 - q) / (x + 1) ^ 2 - q * L / (x + 1) + q * ((7 - (x + 1)) * L + 1) / 12 - 1 / N ^ 2 / 12 +
        ((1 / N ^ 2) ^ 2 * prod3' x + q * (prod3 x * L - prod3' x)) / 768
      field_simp [hN0.ne', hs0]; ring
    rw [hM1, zero_div, add_zero, hB] at he; exact he
  · have he := fourth_error_tail_centered n hn x 1 0 0
    dsimp only at he
    have hM2 : (∑ k ∈ Icc 1 n, F x 1 0 0 ((k : ℝ) / N)) = M2 := by
      rw [hgrid]; apply sum_congr rfl; intro k _; ring
    have hC : (∫ u in (1 / N)..1, F x 1 0 0 u) + F x 1 0 0 (1 / N) / (2 * N) +
        (F (x - 1) (x * 1) (2 * 1 + x * 0) (0 + x * 0) 1 -
         F (x - 1) (x * 1) (2 * 1 + x * 0) (0 + x * 0) (1 / N)) / (12 * N ^ 2) -
        (thirdF x 1 0 0 1 - thirdF x 1 0 0 (1 / N)) / (768 * N ^ 4) = C0 := by
      rw [integral_F2 x N hN1 hx]
      dsimp only [thirdF, F, C0, s, t]
      rw [hrpow_x, hrpow_xm1, hrpow_xm3, hlogr, Real.log_one, Real.one_rpow, Real.one_rpow]
      change 2 * (1 - q) / (x + 1) ^ 3 - 2 * q * L / (x + 1) ^ 2 - q * L ^ 2 / (x + 1) +
        N * q * (1 * (-L) ^ 2 + 0 * -L + 0) / (2 * N) +
        (1 * (x * 1 * 0 ^ 2 + (2 * 1 + x * 0) * 0 + (0 + x * 0)) -
         N ^ 2 * q * (x * 1 * (-L) ^ 2 + (2 * 1 + x * 0) * -L + (0 + x * 0))) / (12 * N ^ 2) -
        (1 * (prod3 x * 1 * 0 ^ 2 + (prod3 x * 0 + 2 * prod3' x * 1) * 0 +
              (prod3 x * 0 + prod3' x * 0 + prod3'' x * 1)) -
         N ^ 4 * q * (prod3 x * 1 * (-L) ^ 2 + (prod3 x * 0 + 2 * prod3' x * 1) * -L +
              (prod3 x * 0 + prod3' x * 0 + prod3'' x * 1))) / (768 * N ^ 4) =
        2 * (1 - q) / (x + 1) ^ 3 - 2 * q * L / (x + 1) ^ 2 - q * L ^ 2 / (x + 1) +
        q * ((7 - (x + 1)) * L ^ 2 + 2 * L) / 12 -
        ((1 / N ^ 2) ^ 2 * prod3'' x - q * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x)) / 768
      field_simp [hN0.ne', hs0]; ring
    rw [hM2, zero_div, add_zero, hC] at he; exact he

lemma fourthF_int_le_rpow (x N U V W : ℝ) (hN : 1 ≤ N) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (A B C : ℝ)
    (hpt : ∀ u : ℝ, 0 ≤ u → u ≤ Real.log N →
      |(prod4 x * A) * u ^ 2 - (prod4 x * B + 2 * prod4' x * A) * u +
       (prod4 x * C + prod4' x * B + prod4'' x * A)| ≤ U * u ^ 2 + V * u + W) :
    ∀ (f_dom : ℝ → ℝ), ContinuousOn f_dom (Set.Icc (1 / N) 1) →
      (∀ t ∈ Set.Icc (1 / N) 1, t ^ (x - 4) ≤ f_dom t) →
      (∫ t in (1 / N)..1, |fourthF x A B C t|) ≤
        ∫ t in (1 / N)..1, (U * (-Real.log t) ^ 2 + V * (-Real.log t) + W) * f_dom t := by
  intro f_dom hfc hdom
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hi_lhs : IntervalIntegrable (fun t => |fourthF x A B C t|) volume (1 / N) 1 :=
    (contOn_F_pos _ _ _ _ _ _ hr0).intervalIntegrable_of_Icc hr1 |>.abs
  have hl : ContinuousOn Real.log (Set.Icc (1 / N) 1) :=
    Real.continuousOn_log.mono (fun t ht => (lt_of_lt_of_le hr0 ht.1).ne')
  have hi_rhs : IntervalIntegrable
      (fun t => (U * (-Real.log t) ^ 2 + V * (-Real.log t) + W) * f_dom t) volume (1 / N) 1 :=
    ((((continuousOn_const.mul (hl.neg.pow 2)).add (continuousOn_const.mul hl.neg)).add
      continuousOn_const).mul hfc).intervalIntegrable_of_Icc hr1
  apply intervalIntegral.integral_mono_on hr1 hi_lhs hi_rhs
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le hr0 ht.1
  have hu0 : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2)
  have huL : -Real.log t ≤ Real.log N := by
    have h := Real.log_le_log hr0 ht.1
    rw [Real.log_div one_ne_zero hN0.ne', Real.log_one, zero_sub] at h; linarith
  have h1 := hpt (-Real.log t) hu0 huL
  have h2 : (prod4 x * A) * (-Real.log t) ^ 2 - (prod4 x * B + 2 * prod4' x * A) * (-Real.log t) +
      (prod4 x * C + prod4' x * B + prod4'' x * A) =
      (prod4 x * A) * Real.log t ^ 2 + (prod4 x * B + 2 * prod4' x * A) * Real.log t +
      (prod4 x * C + prod4' x * B + prod4'' x * A) := by ring
  rw [h2] at h1
  have hpoly_nn : 0 ≤ U * (-Real.log t) ^ 2 + V * (-Real.log t) + W := by positivity
  dsimp only [fourthF, F]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _), mul_comm (t ^ (x - 4))]
  exact mul_le_mul h1 (hdom t ht) (Real.rpow_nonneg ht0.le _) hpoly_nn

lemma int_poly_div_t (N U V W : ℝ) (hN : 1 ≤ N) :
    (∫ t in (1 / N)..1, (U * (-Real.log t) ^ 2 + V * (-Real.log t) + W) * (1 / t)) =
      U * (Real.log N) ^ 3 / 3 + V * (Real.log N) ^ 2 / 2 + W * Real.log N := by
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hl : ContinuousOn Real.log (Set.Icc (1 / N) 1) :=
    Real.continuousOn_log.mono (fun t ht => (lt_of_lt_of_le hr0 ht.1).ne')
  have hinv : ContinuousOn (fun t : ℝ => 1 / t) (Set.Icc (1 / N) 1) :=
    continuousOn_const.div continuousOn_id (fun t ht => (lt_of_lt_of_le hr0 ht.1).ne')
  have hi2 : IntervalIntegrable (fun t => U * ((-Real.log t) ^ 2 / t)) volume (1 / N) 1 :=
    (continuousOn_const.mul ((hl.neg.pow 2).div continuousOn_id
      (fun t ht => (lt_of_lt_of_le hr0 ht.1).ne'))).intervalIntegrable_of_Icc hr1
  have hi1 : IntervalIntegrable (fun t => V * ((-Real.log t) ^ 1 / t)) volume (1 / N) 1 :=
    (continuousOn_const.mul ((hl.neg.pow 1).div continuousOn_id
      (fun t ht => (lt_of_lt_of_le hr0 ht.1).ne'))).intervalIntegrable_of_Icc hr1
  have hi0 : IntervalIntegrable (fun t => W * ((-Real.log t) ^ 0 / t)) volume (1 / N) 1 :=
    (continuousOn_const.mul ((hl.neg.pow 0).div continuousOn_id
      (fun t ht => (lt_of_lt_of_le hr0 ht.1).ne'))).intervalIntegrable_of_Icc hr1
  have heq : (fun t : ℝ => (U * (-Real.log t) ^ 2 + V * (-Real.log t) + W) * (1 / t)) =
      fun t => (U * ((-Real.log t) ^ 2 / t) + V * ((-Real.log t) ^ 1 / t)) +
               W * ((-Real.log t) ^ 0 / t) := by
    funext t; ring
  rw [heq, intervalIntegral.integral_add (hi2.add hi1) hi0, intervalIntegral.integral_add hi2 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_log_pow_div N hN 2, integral_log_pow_div N hN 1, integral_log_pow_div N hN 0]
  norm_num; ring

lemma P_split_lower (u0 v0 eps du dv dw Au Av Aw Cu Cv Cw M1u M1v : ℝ)
    (hdu : |du| ≤ Au) (hdv : |dv| ≤ Av) (hdw : |dw| ≤ Aw)
    (hCu : |-4 * u0 + 4 * v0 - 2 * v0 ^ 2| ≤ Cu)
    (hCv : |4 * u0 + 4 * v0 - 4 * u0 * v0| ≤ Cv)
    (hCw : |-2 * u0 - eps + u0 ^ 2| ≤ Cw)
    (hM1u : |1 - u0| ≤ M1u) (hM1v : |1 - v0| ≤ M1v) :
    2 * (1 - (u0 + du)) * (1 - (v0 + dv)) ^ 2 - ((1 - (u0 + du)) ^ 2 - eps) * (2 - dw) ≥
      (2 * (1 - u0) * (1 - v0) ^ 2 - ((1 - u0) ^ 2 - eps) * 2) + (2 * du - 4 * dv + dw) -
      (Cu * Au + Cv * Av + Cw * Aw +
       2 * M1u * Av ^ 2 + 4 * M1v * Au * Av + 2 * Au ^ 2 + 2 * M1u * Au * Aw +
       2 * Au * Av ^ 2 + Au ^ 2 * Aw) := by
  have hAu : 0 ≤ Au := le_trans (abs_nonneg _) hdu
  have hAv : 0 ≤ Av := le_trans (abs_nonneg _) hdv
  have hAw : 0 ≤ Aw := le_trans (abs_nonneg _) hdw
  have hM1u0 : 0 ≤ M1u := le_trans (abs_nonneg _) hM1u
  have hM1v0 : 0 ≤ M1v := le_trans (abs_nonneg _) hM1v
  have hid : 2 * (1 - (u0 + du)) * (1 - (v0 + dv)) ^ 2 - ((1 - (u0 + du)) ^ 2 - eps) * (2 - dw) -
      ((2 * (1 - u0) * (1 - v0) ^ 2 - ((1 - u0) ^ 2 - eps) * 2) + (2 * du - 4 * dv + dw)) =
      (-4 * u0 + 4 * v0 - 2 * v0 ^ 2) * du +
      (4 * u0 + 4 * v0 - 4 * u0 * v0) * dv +
      (-2 * u0 - eps + u0 ^ 2) * dw +
      2 * (1 - u0) * dv ^ 2 + 4 * (1 - v0) * du * dv - 2 * du ^ 2 -
      2 * (1 - u0) * du * dw - 2 * du * dv ^ 2 + du ^ 2 * dw := by ring
  have b1 : |(-4 * u0 + 4 * v0 - 2 * v0 ^ 2) * du| ≤ Cu * Au := by
    rw [abs_mul]; exact mul_le_mul hCu hdu (abs_nonneg _) (le_trans (abs_nonneg _) hCu)
  have b2 : |(4 * u0 + 4 * v0 - 4 * u0 * v0) * dv| ≤ Cv * Av := by
    rw [abs_mul]; exact mul_le_mul hCv hdv (abs_nonneg _) (le_trans (abs_nonneg _) hCv)
  have b3 : |(-2 * u0 - eps + u0 ^ 2) * dw| ≤ Cw * Aw := by
    rw [abs_mul]; exact mul_le_mul hCw hdw (abs_nonneg _) (le_trans (abs_nonneg _) hCw)
  have hdv2 : dv ^ 2 ≤ Av ^ 2 := by
    rw [← sq_abs dv, sq, sq]; exact mul_le_mul hdv hdv (abs_nonneg _) hAv
  have hdu2 : du ^ 2 ≤ Au ^ 2 := by
    rw [← sq_abs du, sq, sq]; exact mul_le_mul hdu hdu (abs_nonneg _) hAu
  have b4 : |2 * (1 - u0) * dv ^ 2| ≤ 2 * M1u * Av ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg dv)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hM1u (by norm_num : (0 : ℝ) ≤ 2)) hdv2 (sq_nonneg _) (by positivity)
    linarith only [h1]
  have b5 : |4 * (1 - v0) * du * dv| ≤ 4 * M1v * Au * Av := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hM1v (by norm_num : (0 : ℝ) ≤ 4)) hdu (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hdv (abs_nonneg _) (by positivity)
    linarith only [h2]
  have b6 : |2 * (1 - u0) * du * dw| ≤ 2 * M1u * Au * Aw := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hM1u (by norm_num : (0 : ℝ) ≤ 2)) hdu (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hdw (abs_nonneg _) (by positivity)
    linarith only [h2]
  have b7 : |2 * du * dv ^ 2| ≤ 2 * Au * Av ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg dv)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hdu (by norm_num : (0 : ℝ) ≤ 2)) hdv2 (sq_nonneg _) (by positivity)
    linarith only [h1]
  have b8 : |du ^ 2 * dw| ≤ Au ^ 2 * Aw := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg du)]
    exact mul_le_mul hdu2 hdw (abs_nonneg _) (sq_nonneg Au)
  linarith only [hid, (abs_le.mp b1).1, (abs_le.mp b2).1, (abs_le.mp b3).1,
                 (abs_le.mp b4).1, (abs_le.mp b5).1, hdu2, (abs_le.mp b6).2,
                 (abs_le.mp b7).2, (abs_le.mp b8).1]

lemma ut_vt_bounds (s t t_max Cu_t Cv_t Cw_t : ℝ)
    (hs2 : 2 ≤ s) (hs92 : s ≤ 9 / 2) (ht0 : 0 < t) (ht : t ≤ t_max) (htm : t_max ≤ 1 / 25)
    (hCu_c : s * (2 * s - 1) / 3 ≤ Cu_t)
    (hCv_c : s / 3 + t_max * s ^ 3 * (s - 1) / 36 ≤ Cv_t)
    (hCw_c : s * (s + 2) / 12 ≤ Cw_t) :
    let u0 := -t * s * (s - 1) / 12
    let v0 := t * s ^ 2 / 12
    let eps := s ^ 2 * t / 4
    |-4 * u0 + 4 * v0 - 2 * v0 ^ 2| ≤ Cu_t * t ∧
    |4 * u0 + 4 * v0 - 4 * u0 * v0| ≤ Cv_t * t ∧
    |-2 * u0 - eps + u0 ^ 2| ≤ Cw_t * t ∧
    |1 - u0| ≤ 11 / 10 ∧ |1 - v0| ≤ 1 := by
  intro u0 v0 eps
  have ht25 : t ≤ 1 / 25 := ht.trans htm
  have hss1_nn : 0 ≤ s * (s - 1) := by nlinarith only [hs2]
  have hss1_hi : s * (s - 1) ≤ (9 / 2) * (7 / 2) := by nlinarith only [hs2, hs92]
  have hu0_le : u0 ≤ 0 := by dsimp [u0]; nlinarith only [hss1_nn, ht0]
  have hu0_lo : -1 / 10 ≤ u0 := by dsimp [u0]; nlinarith only [hss1_nn, hss1_hi, ht0, ht25]
  have hv0_nn : 0 ≤ v0 := by dsimp [v0]; positivity
  have hv0_hi : v0 ≤ 1 / 10 := by dsimp [v0]; nlinarith only [hs2, hs92, ht0, ht25]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    have heq : -4 * u0 + 4 * v0 - 2 * v0 ^ 2 = t * (s * (2 * s - 1) / 3 - 2 * t * s ^ 4 / 144) := by
      dsimp [u0, v0]; ring
    have h1 : s * (2 * s - 1) / 3 ≤ Cu_t := hCu_c
    have h2 : 0 ≤ 2 * t * s ^ 4 / 144 := by positivity
    have hlin : 2 ≤ s * (2 * s - 1) / 3 := by nlinarith only [hs2]
    have h3 : 2 * t * s ^ 4 / 144 ≤ s * (2 * s - 1) / 3 := by
      have hs2_le : s ^ 2 ≤ (9 / 2) ^ 2 := by nlinarith only [hs2, hs92]
      have hs4 : s ^ 4 ≤ (9 / 2) ^ 4 := by nlinarith only [hs2_le, sq_nonneg s]
      have hts4 : 2 * t * s ^ 4 / 144 ≤ 2 * (1 / 25) * (9 / 2) ^ 4 / 144 := by
        have := mul_le_mul ht25 hs4 (by positivity) (by norm_num)
        linarith only [this]
      linarith only [hts4, hlin]
    constructor
    · rw [heq]; nlinarith only [ht0, h1, h3, hlin]
    · rw [heq]; nlinarith only [ht0, h1, h2]
  · rw [abs_le]
    have heq : 4 * u0 + 4 * v0 - 4 * u0 * v0 = t * (s / 3 + t * s ^ 3 * (s - 1) / 36) := by
      dsimp [u0, v0]; ring
    have hpos : 0 ≤ s / 3 + t * s ^ 3 * (s - 1) / 36 := by
      have : 0 ≤ s - 1 := by linarith only [hs2]
      positivity
    have hle : s / 3 + t * s ^ 3 * (s - 1) / 36 ≤ Cv_t := by
      have hs3 : 0 ≤ s ^ 3 * (s - 1) / 36 := by
        have : 0 ≤ s - 1 := by linarith only [hs2]
        positivity
      have := mul_le_mul_of_nonneg_right ht hs3
      linarith only [this, hCv_c]
    rw [heq]; constructor <;> nlinarith only [ht0, hpos, hle]
  · rw [abs_le]
    have heq : -2 * u0 - eps + u0 ^ 2 = t * (-s * (s + 2) / 12 + t * s ^ 2 * (s - 1) ^ 2 / 144) := by
      dsimp [u0, eps]; ring
    have hpos : 0 ≤ t * s ^ 2 * (s - 1) ^ 2 / 144 := by positivity
    have hle : t * s ^ 2 * (s - 1) ^ 2 / 144 ≤ s * (s + 2) / 12 := by
      have hs2_le : s ^ 2 ≤ (9 / 2) ^ 2 := by nlinarith only [hs2, hs92]
      have hsm1 : (s - 1) ^ 2 ≤ (7 / 2) ^ 2 := by nlinarith only [hs2, hs92]
      have hprod : s ^ 2 * (s - 1) ^ 2 ≤ (9 / 2) ^ 2 * (7 / 2) ^ 2 :=
        mul_le_mul hs2_le hsm1 (sq_nonneg _) (by positivity)
      have htprod := mul_le_mul ht25 hprod (by positivity) (by norm_num)
      have hlin : 2 / 3 ≤ s * (s + 2) / 12 := by nlinarith only [hs2]
      linarith only [htprod, hlin]
    rw [heq]; constructor <;> nlinarith only [ht0, hpos, hle, hCw_c]
  · rw [abs_le]; constructor <;> linarith only [hu0_le, hu0_lo]
  · rw [abs_le]; constructor <;> linarith only [hv0_nn, hv0_hi]

lemma c2_nonpos (s : ℝ) (hs2 : 2 ≤ s) (hs92 : s ≤ 9 / 2) :
    (-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 + (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s ≤ 0 := by
  have ha : 0 ≤ s - 2 := by linarith only [hs2]
  have hb : 0 ≤ 9 / 2 - s := by linarith only [hs92]
  have h : -((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 + (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) =
      (11/5625:ℝ) * ((9/2:ℝ) - s)^4 + (349/15000:ℝ) * (s - (2:ℝ)) * ((9/2:ℝ) - s)^3 + (16177/180000:ℝ) * (s - (2:ℝ))^2 * ((9/2:ℝ) - s)^2 + (693/5000:ℝ) * (s - (2:ℝ))^3 * ((9/2:ℝ) - s) + (2871/40000:ℝ) * (s - (2:ℝ))^4 := by ring
  linarith only [show 0 ≤ -((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
      (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) by rw [h]; positivity]

lemma P0_from_const (s t t_max P0_t : ℝ) (hs2 : 2 ≤ s) (hs92 : s ≤ 9 / 2)
    (ht0 : 0 < t) (ht : t ≤ t_max)
    (hP0_c : P0_t ≤ s / 6 + t_max * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
      (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s)) :
    P0_t * t ≤ s * t / 6 +
      t ^ 2 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) +
      t ^ 3 * s ^ 5 * (s - 1) / 864 := by
  have ht3 : 0 ≤ t ^ 3 * s ^ 5 * (s - 1) / 864 := by
    have : 0 ≤ s - 1 := by linarith only [hs2]
    positivity
  have hc2 := c2_nonpos s hs2 hs92
  have hstep := mul_le_mul_of_nonpos_right ht hc2
  have h1 : P0_t ≤ s / 6 + t * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
      (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) := by linarith only [hP0_c, hstep]
  have h2 := mul_le_mul_of_nonneg_right h1 ht0.le
  have h3 : (s / 6 + t * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
      (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s)) * t =
      s * t / 6 + t ^ 2 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) := by ring
  linarith only [h2, h3, ht3]

lemma pow3_le (s b : ℝ) (hs0 : 0 ≤ s) (hsb : s ≤ b) : s ^ 3 ≤ b ^ 3 := by
  have h2 : s ^ 2 ≤ b ^ 2 := by nlinarith only [hs0, hsb]
  nlinarith only [hs0, hsb, h2]

lemma abs_add_sub_le (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| :=
  (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

lemma prod3_abs_le (x a b M : ℝ) (h2 : 2 ≤ a) (ha : a ≤ x) (hb : x ≤ b)
    (hM : b * (b - 1) * (b - 2) ≤ M) : |prod3 x| ≤ M := by
  have hx0 : 0 ≤ x := by linarith only [h2, ha]
  have hx1 : 0 ≤ x - 1 := by linarith only [h2, ha]
  have hx2 : 0 ≤ x - 2 := by linarith only [h2, ha]
  have hnn : 0 ≤ prod3 x := by dsimp [prod3]; positivity
  rw [abs_of_nonneg hnn]
  have h12 : x * (x - 1) ≤ b * (b - 1) := by nlinarith only [h2, ha, hb]
  have h123 : x * (x - 1) * (x - 2) ≤ b * (b - 1) * (b - 2) :=
    mul_le_mul h12 (by linarith only [hb]) hx2 (by nlinarith only [h2, ha, hb])
  dsimp [prod3]; linarith only [h123, hM]

def H2_goal (n : ℕ) (x : ℝ) : Prop :=
  let N : ℝ := (n : ℝ) + 1
  let L : ℝ := Real.log N
  let s : ℝ := x + 1
  let q : ℝ := (1 / N) ^ s
  let t : ℝ := 1 / N ^ 2
  let r0 := ((∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log N))) + 1 / 2) / N -
    ((1 - q) / s + q * (7 - s) / 12 + (s - 1) * t / 12 - (t ^ 2 - q) * prod3 x / 768)
  let r1 := (∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log N)) * (Real.log N - Real.log k)) / N -
    ((1 - q) / s ^ 2 - q * L / s + q * ((7 - s) * L + 1) / 12 - t / 12 +
     (t ^ 2 * prod3' x + q * (prod3 x * L - prod3' x)) / 768)
  let r2 := (∑ k ∈ Icc 1 n, Real.exp (x * (Real.log k - Real.log N)) * (Real.log N - Real.log k) ^ 2) / N -
    (2 * (1 - q) / s ^ 3 - 2 * q * L / s ^ 2 - q * L ^ 2 / s + q * ((7 - s) * L ^ 2 + 2 * L) / 12 -
     (t ^ 2 * prod3'' x - q * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x)) / 768)
  let u0 := -t * s * (s - 1) / 12
  let v0 := t * s ^ 2 / 12
  let eps := s ^ 2 * t / 4
  let k := (3 - s) * (4 - s) / 12
  let b := 1 - s ^ 2 / 12
  let du := t ^ 2 * s * prod3 x / 768 + q * (k - s * prod3 x / 768) - s * r0
  let dv := -t ^ 2 * s ^ 2 * prod3' x / 768 + q * (k * s * L + b - s ^ 2 * (prod3 x * L - prod3' x) / 768) - s ^ 2 * r1
  let dw := t ^ 2 * s ^ 3 * prod3'' x / 768 + q * (k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2 -
            s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768) - s ^ 3 * r2
  0 ≤ 2 * (1 - (u0 + du)) * (1 - (v0 + dv)) ^ 2 - ((1 - (u0 + du)) ^ 2 - eps) * (2 - dw)

lemma H2_scale_identity (N s L q S M1 M2 p3 p3' p3'' : ℝ) (hN : N ≠ 0) (hs : s ≠ 0) :
    let t : ℝ := 1 / N ^ 2
    let r0 := (S + 1 / 2) / N -
      ((1 - q) / s + q * (7 - s) / 12 + (s - 1) * t / 12 - (t ^ 2 - q) * p3 / 768)
    let r1 := M1 / N -
      ((1 - q) / s ^ 2 - q * L / s + q * ((7 - s) * L + 1) / 12 - t / 12 +
       (t ^ 2 * p3' + q * (p3 * L - p3')) / 768)
    let r2 := M2 / N -
      (2 * (1 - q) / s ^ 3 - 2 * q * L / s ^ 2 - q * L ^ 2 / s + q * ((7 - s) * L ^ 2 + 2 * L) / 12 -
       (t ^ 2 * p3'' - q * (p3 * L ^ 2 - 2 * p3' * L + p3'')) / 768)
    let u0 := -t * s * (s - 1) / 12
    let v0 := t * s ^ 2 / 12
    let eps := s ^ 2 * t / 4
    let k := (3 - s) * (4 - s) / 12
    let b := 1 - s ^ 2 / 12
    let du := t ^ 2 * s * p3 / 768 + q * (k - s * p3 / 768) - s * r0
    let dv := -t ^ 2 * s ^ 2 * p3' / 768 + q * (k * s * L + b - s ^ 2 * (p3 * L - p3') / 768) - s ^ 2 * r1
    let dw := t ^ 2 * s ^ 3 * p3'' / 768 + q * (k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2 -
              s ^ 3 * (p3 * L ^ 2 - 2 * p3' * L + p3'') / 768) - s ^ 3 * r2
    s ^ 5 / N ^ 3 * ((1 + 2 * S) * M1 ^ 2 - S * (1 + S) * M2) =
      2 * (1 - (u0 + du)) * (1 - (v0 + dv)) ^ 2 - ((1 - (u0 + du)) ^ 2 - eps) * (2 - dw) := by
  intro t r0 r1 r2 u0 v0 eps k b du dv dw
  have hu : 1 - (u0 + du) = s * (S + 1 / 2) / N := by dsimp [u0, du, r0, k, t]; field_simp [hN, hs]; ring
  have hv : 1 - (v0 + dv) = s ^ 2 * M1 / N := by dsimp [v0, dv, r1, k, b, t]; field_simp [hN, hs]; ring
  have hw : 2 - dw = s ^ 3 * M2 / N := by dsimp [dw, r2, k, b, t]; field_simp [hN, hs]; ring
  rw [hu, hv, hw]
  dsimp only [eps, t]
  field_simp [hN, hs]
  ring

lemma H2_of_goal (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (h : H2_goal n x) :
    let N : ℝ := (n : ℝ) + 1
    let w := fun k : ℕ => Real.exp (x * (Real.log k - Real.log N))
    let g := fun k : ℕ => Real.log N - Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    let M1 := ∑ k ∈ Icc 1 n, w k * g k
    let M2 := ∑ k ∈ Icc 1 n, w k * g k ^ 2
    0 ≤ (1 + 2 * S) * M1 ^ 2 - S * (1 + S) * M2 := by
  intro N w g S M1 M2
  have hN0 : 0 < N := by dsimp [N]; positivity
  have hs0 : 0 < x + 1 := by linarith
  have hscale := H2_scale_identity N (x + 1) (Real.log N) ((1 / N) ^ (x + 1)) S M1 M2
    (prod3 x) (prod3' x) (prod3'' x) hN0.ne' hs0.ne'
  have hpos : 0 < (x + 1) ^ 5 / N ^ 3 := by positivity
  exact nonneg_of_mul_nonneg_right (hscale ▸ h) hpos

lemma master_t_pos (s t t_max du dv dw P0_t neg_qr_t Au_t Av_t Aw_t Cu_t Cv_t Cw_t : ℝ)
    (hs2 : 2 ≤ s) (hs92 : s ≤ 9 / 2)
    (ht0 : 0 < t) (ht : t ≤ t_max) (htm : t_max ≤ 1 / 25)
    (hCu_c : s * (2 * s - 1) / 3 ≤ Cu_t)
    (hCv_c : s / 3 + t_max * s ^ 3 * (s - 1) / 36 ≤ Cv_t)
    (hCw_c : s * (s + 2) / 12 ≤ Cw_t)
    (hdu : |du| ≤ Au_t * t) (hdv : |dv| ≤ Av_t * t) (hdw : |dw| ≤ Aw_t * t)
    (hP0 : P0_t * t ≤ s * t / 6 +
      t ^ 2 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 + (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) +
      t ^ 3 * s ^ 5 * (s - 1) / 864)
    (hqr : -neg_qr_t * t ≤ (2 * du - 4 * dv + dw) -
      t ^ 2 * (2 * s * prod3 (s - 1) + 4 * s ^ 2 * prod3' (s - 1) + s ^ 3 * prod3'' (s - 1)) / 768)
    (hnum : neg_qr_t + t_max * (Cu_t * Au_t + Cv_t * Av_t + Cw_t * Aw_t +
      11 / 5 * Av_t ^ 2 + 4 * Au_t * Av_t + 2 * Au_t ^ 2 + 11 / 5 * Au_t * Aw_t +
      2 * t_max * Au_t * Av_t ^ 2 + t_max * Au_t ^ 2 * Aw_t) ≤ P0_t) :
    let u0 := -t * s * (s - 1) / 12
    let v0 := t * s ^ 2 / 12
    let eps := s ^ 2 * t / 4
    0 ≤ 2 * (1 - (u0 + du)) * (1 - (v0 + dv)) ^ 2 - ((1 - (u0 + du)) ^ 2 - eps) * (2 - dw) := by
  intro u0 v0 eps
  have ⟨hCu, hCv, hCw, hM1u, hM1v⟩ := ut_vt_bounds s t t_max Cu_t Cv_t Cw_t hs2 hs92 ht0 ht htm
    hCu_c hCv_c hCw_c
  have hsp := P_split_lower u0 v0 eps du dv dw (Au_t * t) (Av_t * t) (Aw_t * t)
    (Cu_t * t) (Cv_t * t) (Cw_t * t) (11 / 10) 1 hdu hdv hdw hCu hCv hCw hM1u hM1v
  have hAu0 : 0 ≤ Au_t := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hdu) ht0
  have hAv0 : 0 ≤ Av_t := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hdv) ht0
  have hAw0 : 0 ≤ Aw_t := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hdw) ht0
  have hCu0 : 0 ≤ Cu_t := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hCu) ht0
  have hCv0 : 0 ≤ Cv_t := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hCv) ht0
  have hCw0 : 0 ≤ Cw_t := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hCw) ht0
  have hbase : (2 * (1 - u0) * (1 - v0) ^ 2 - ((1 - u0) ^ 2 - eps) * 2) +
      t ^ 2 * (2 * s * prod3 (s - 1) + 4 * s ^ 2 * prod3' (s - 1) + s ^ 3 * prod3'' (s - 1)) / 768 =
      s * t / 6 +
      t ^ 2 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 + (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) +
      t ^ 3 * s ^ 5 * (s - 1) / 864 := by
    dsimp [u0, v0, eps, prod3, prod3', prod3'']; ring
  have hrp_eq : Cu_t * t * (Au_t * t) + Cv_t * t * (Av_t * t) + Cw_t * t * (Aw_t * t) +
      2 * (11 / 10) * (Av_t * t) ^ 2 + 4 * 1 * (Au_t * t) * (Av_t * t) + 2 * (Au_t * t) ^ 2 +
      2 * (11 / 10) * (Au_t * t) * (Aw_t * t) + 2 * (Au_t * t) * (Av_t * t) ^ 2 +
      (Au_t * t) ^ 2 * (Aw_t * t) =
      t * (t * (Cu_t * Au_t + Cv_t * Av_t + Cw_t * Aw_t + 11 / 5 * Av_t ^ 2 +
        4 * Au_t * Av_t + 2 * Au_t ^ 2 + 11 / 5 * Au_t * Aw_t +
        2 * t * Au_t * Av_t ^ 2 + t * Au_t ^ 2 * Aw_t)) := by ring
  have hinner_le : t * (Cu_t * Au_t + Cv_t * Av_t + Cw_t * Aw_t + 11 / 5 * Av_t ^ 2 +
        4 * Au_t * Av_t + 2 * Au_t ^ 2 + 11 / 5 * Au_t * Aw_t +
        2 * t * Au_t * Av_t ^ 2 + t * Au_t ^ 2 * Aw_t) ≤
      t_max * (Cu_t * Au_t + Cv_t * Av_t + Cw_t * Aw_t + 11 / 5 * Av_t ^ 2 +
        4 * Au_t * Av_t + 2 * Au_t ^ 2 + 11 / 5 * Au_t * Aw_t +
        2 * t_max * Au_t * Av_t ^ 2 + t_max * Au_t ^ 2 * Aw_t) := by
    have h1 : 2 * t * Au_t * Av_t ^ 2 + t * Au_t ^ 2 * Aw_t ≤
        2 * t_max * Au_t * Av_t ^ 2 + t_max * Au_t ^ 2 * Aw_t := by
      have ha := mul_le_mul_of_nonneg_right ht (show 0 ≤ 2 * Au_t * Av_t ^ 2 by positivity)
      have hb := mul_le_mul_of_nonneg_right ht (show 0 ≤ Au_t ^ 2 * Aw_t by positivity)
      linarith only [ha, hb]
    exact mul_le_mul ht (by linarith only [h1]) (by positivity) (by linarith only [ht0, ht])
  have hrp_le := mul_le_mul_of_nonneg_left hinner_le ht0.le
  have hnum_t := mul_le_mul_of_nonneg_right hnum ht0.le
  linarith only [hsp, hbase, hP0, hqr, hrp_eq, hrp_le, hnum_t]

lemma lin_q_id (s L q : ℝ) :
    let x := s - 1
    let k := (3 - s) * (4 - s) / 12
    let b := 1 - s ^ 2 / 12
    let duq := q * (k - s * prod3 x / 768)
    let dvq := q * (k * s * L + b - s ^ 2 * (prod3 x * L - prod3' x) / 768)
    let dwq := q * (k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2 -
                    s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768)
    2 * duq - 4 * dvq + dwq =
      q * ((k * s ^ 2 - s ^ 3 * prod3 x / 768) * L ^ 2 +
           (-4 * k * s + 2 * b * s + (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) * L +
           (2 * k - 4 * b + 2 - (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768)) := by
  dsimp only [prod3, prod3', prod3'']; ring

-- Strip 1: 1 <= x <= 2, n >= 4
set_option maxHeartbeats 800000 in
lemma solve_strip1 (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    H2_goal n x := by
  unfold H2_goal
  intro N L s q t r0 r1 r2 u0 v0 eps k b du dv dw
  have hn1 : 1 ≤ n := by omega
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hs2 : 2 ≤ s := by dsimp [s]; linarith
  have hs3 : s ≤ 3 := by dsimp [s]; linarith
  have hL : 8 / 5 ≤ L := log_five_ge.trans (Real.log_le_log (by norm_num) hN5)
  have hL0 : 0 ≤ L := by linarith
  have hq0 : 0 < q := Real.rpow_pos_of_pos (div_pos zero_lt_one hN0) s
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht25 : t ≤ 1 / 25 := by
    dsimp [t]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hqt : q ≤ t := by
    dsimp [q, t]
    calc (1 / N) ^ s ≤ (1 / N) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (div_pos zero_lt_one hN0) ((div_le_one hN0).mpr hN1) hs2
      _ = 1 / N ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have ⟨_, _, _, hLN2, hL2N2, _⟩ := exp5_bounds_5 N hN5
  have hqL : q * L ≤ 67 / 1000 := by
    calc q * L ≤ t * L := mul_le_mul_of_nonneg_right hqt hL0
      _ = L / N ^ 2 := by dsimp [t]; ring
      _ ≤ 67 / 1000 := hLN2
  have hqL2 : q * L ^ 2 ≤ 11 / 100 := by
    calc q * L ^ 2 ≤ t * L ^ 2 := mul_le_mul_of_nonneg_right hqt (sq_nonneg L)
      _ = L ^ 2 / N ^ 2 := by dsimp [t]; ring
      _ ≤ 11 / 100 := hL2N2
  -- Polynomial bounds on [1, 2]
  have hx1' : 0 ≤ x - 1 := by linarith
  have hx2' : 0 ≤ 2 - x := by linarith
  have hs2' : 0 ≤ s - 2 := by linarith
  have hs3' : 0 ≤ 3 - s := by linarith
  have hp4_nn : 0 ≤ prod4 x := by
    rw [show prod4 x = (x * (x - 1)) * ((x - 2) * (x - 3)) by dsimp [prod4]; ring]
    exact mul_nonneg (by nlinarith only [hx1]) (by nlinarith only [hx1, hx2])
  have hp4_le : |prod4 x| ≤ 2 * (3 - s) := by
    rw [abs_of_nonneg hp4_nn]
    have h : 4 - 2 * x - prod4 x = (2:ℝ) * ((2:ℝ) - x)^4 + (4:ℝ) * (x - (1:ℝ)) * ((2:ℝ) - x)^3 + (1:ℝ) * (x - (1:ℝ))^2 * ((2:ℝ) - x)^2 := by dsimp [prod4]; ring
    have : 0 ≤ 4 - 2 * x - prod4 x := by rw [h]; positivity
    dsimp [s]; linarith only [this]
  have hp4p_le : |prod4' x| ≤ 2 := by
    rw [abs_le]
    have hhi : 2 - prod4' x = (2:ℝ) * (x - (1:ℝ)) * ((2:ℝ) - x)^2 + (10:ℝ) * (x - (1:ℝ))^2 * ((2:ℝ) - x) + (4:ℝ) * (x - (1:ℝ))^3 := by dsimp [prod4']; ring
    have hlo : prod4' x - (-2) = (4:ℝ) * ((2:ℝ) - x)^3 + (10:ℝ) * (x - (1:ℝ)) * ((2:ℝ) - x)^2 + (2:ℝ) * (x - (1:ℝ))^2 * ((2:ℝ) - x) := by dsimp [prod4']; ring
    constructor <;> linarith only [show 0 ≤ 2 - prod4' x by rw [hhi]; positivity,
                                   show 0 ≤ prod4' x - (-2) by rw [hlo]; positivity]
  have hp4pp_le : |prod4'' x| ≤ 5 := by
    rw [abs_le]
    have hd : prod4'' x = 12 * x ^ 2 - 36 * x + 22 := by dsimp [prod4'']; ring
    rw [hd]; constructor <;> nlinarith only [hx1, hx2, sq_nonneg (x - 3 / 2)]
  have hp3_le : |prod3 x| ≤ 1 / 2 := by
    rw [abs_le]
    have hhi : 1 / 2 - prod3 x = (1/2:ℝ) * ((2:ℝ) - x)^3 + (5/2:ℝ) * (x - (1:ℝ)) * ((2:ℝ) - x)^2 + (7/2:ℝ) * (x - (1:ℝ))^2 * ((2:ℝ) - x) + (1/2:ℝ) * (x - (1:ℝ))^3 := by dsimp [prod3]; ring
    have hlo : prod3 x - (-1 / 2) = (1/2:ℝ) * ((2:ℝ) - x)^4 + (1:ℝ) * (x - (1:ℝ)) * ((2:ℝ) - x)^3 + (1/2:ℝ) * (x - (1:ℝ))^4 := by dsimp [prod3]; ring
    constructor <;> linarith only [show 0 ≤ 1 / 2 - prod3 x by rw [hhi]; positivity,
                                   show 0 ≤ prod3 x - (-1 / 2) by rw [hlo]; positivity]
  have hp3_3ms : |prod3 x| ≤ 2 * (3 - s) := by
    have hneg : prod3 x ≤ 0 := by
      have : 0 ≤ x * (x - 1) := by nlinarith only [hx1]
      dsimp [prod3]; nlinarith only [hx2, this]
    rw [abs_of_nonpos hneg]
    have : x * (x - 1) ≤ 2 := by nlinarith only [hx1, hx2]
    have : -prod3 x = x * (x - 1) * (2 - x) := by dsimp [prod3]; ring
    dsimp [s]; nlinarith only [this, hx2', ‹x * (x - 1) ≤ 2›]
  have hp3p_le : |prod3' x| ≤ 2 := by
    rw [abs_le]; dsimp [prod3']; constructor <;> nlinarith only [hx1, hx2, sq_nonneg (x - 1)]
  have hp3pp_le : |prod3'' x| ≤ 6 := by
    rw [abs_le]; dsimp [prod3'']; constructor <;> linarith only [hx1, hx2]
  -- Centered EM remainder bounds on Strip 1
  have ⟨hr0_int, hr1_int, hr2_int⟩ := centered_em_eq n hn1 x (by linarith)
  have hI4 := integral_rpow_strip1 x N hN1 hx2
  have hrem_aux : ∀ (A B C U V W : ℝ), 0 ≤ U → 0 ≤ V → 0 ≤ W →
      |prod4 x * A| ≤ U → |prod4 x * B + 2 * prod4' x * A| ≤ V →
      |prod4 x * C + prod4' x * B + prod4'' x * A| ≤ W →
      (∫ u in (1 / N)..1, |fourthF x A B C u|) / (768 * N ^ 4) ≤
        q * (U * L ^ 2 + V * L + W) / 768 := by
    intro A B C U V W hU hV hW hA hB hC
    have hdom := fourthF_int_le_rpow x N 0 0 (U * L ^ 2 + V * L + W) hN1
      (by norm_num) (by norm_num) (by positivity) A B C
      (fun u hu0 huL => by
        simp only [zero_mul, zero_add]
        calc |(prod4 x * A) * u ^ 2 - (prod4 x * B + 2 * prod4' x * A) * u +
              (prod4 x * C + prod4' x * B + prod4'' x * A)|
            ≤ |(prod4 x * A) * u ^ 2| + |(prod4 x * B + 2 * prod4' x * A) * u| +
              |prod4 x * C + prod4' x * B + prod4'' x * A| :=
              (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          _ = |prod4 x * A| * u ^ 2 + |prod4 x * B + 2 * prod4' x * A| * u +
              |prod4 x * C + prod4' x * B + prod4'' x * A| := by
              rw [abs_mul (prod4 x * A), abs_mul (prod4 x * B + 2 * prod4' x * A),
                  abs_of_nonneg (sq_nonneg u), abs_of_nonneg hu0]
          _ ≤ U * L ^ 2 + V * L + W := by
              have hsq : u ^ 2 ≤ L ^ 2 := by nlinarith only [hu0, huL]
              have h1 := mul_le_mul hA hsq (sq_nonneg u) hU
              have h2 := mul_le_mul hB huL hu0 hV
              linarith only [h1, h2, hC])
      (fun t => t ^ (x - 4))
      (ContinuousOn.rpow_const continuousOn_id
        (fun t ht => Or.inl (lt_of_lt_of_le (div_pos zero_lt_one hN0) ht.1).ne'))
      (fun _ _ => le_rfl)
    simp only [zero_mul, zero_add] at hdom
    rw [intervalIntegral.integral_const_mul] at hdom
    have hmul := mul_le_mul_of_nonneg_left hI4 (show 0 ≤ U * L ^ 2 + V * L + W by positivity)
    calc (∫ u in (1 / N)..1, |fourthF x A B C u|) / (768 * N ^ 4)
        ≤ ((U * L ^ 2 + V * L + W) * (N ^ 4 * q)) / (768 * N ^ 4) :=
          div_le_div_of_nonneg_right (hdom.trans hmul) (by positivity)
      _ = q * (U * L ^ 2 + V * L + W) / 768 := by field_simp [hN0.ne']
  have hr0 : |r0| ≤ q * (2 * (3 - s)) / 768 := by
    have h1 := hr0_int.trans (hrem_aux 0 0 1 0 0 (2 * (3 - s)) (by norm_num) (by norm_num)
      (by linarith) (by simp) (by simp) (by simpa using hp4_le))
    simpa only [zero_mul, zero_add] using h1
  have hr1 : |r1| ≤ q * (2 * (3 - s) * L + 2) / 768 := by
    have h1 := hr1_int.trans (hrem_aux 0 (-1) 0 0 (2 * (3 - s)) 2 (by norm_num) (by linarith)
      (by norm_num) (by simp) (by simpa using hp4_le) (by simpa using hp4p_le))
    simpa only [zero_mul, zero_add] using h1
  have hr2 : |r2| ≤ q * (2 * (3 - s) * L ^ 2 + 4 * L + 5) / 768 := by
    exact hr2_int.trans (hrem_aux 1 0 0 (2 * (3 - s)) 4 5 (by linarith) (by norm_num)
      (by norm_num) (by simpa using hp4_le)
      (by rw [mul_zero, zero_add, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      (by simpa using hp4pp_le))
  -- Perturbation bounds Au, Av, Aw
  have hAu : |du| ≤ q / 5 + t ^ 2 / 500 := by
    dsimp only [du]
    have h1 : |t ^ 2 * s * prod3 x / 768| ≤ t ^ 2 / 500 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < t ^ 2),
          abs_of_pos (by linarith : 0 < s), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
      have ha := mul_le_mul hs3 hp3_le (abs_nonneg _) (by norm_num)
      have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
      have hc : t ^ 2 * s * |prod3 x| = t ^ 2 * (s * |prod3 x|) := by ring
      linarith only [hb, hc, sq_nonneg t]
    have h2 : |q * (k - s * prod3 x / 768)| ≤ q * (1 / 6 + 3 * (1 / 2) / 768) := by
      rw [abs_mul, abs_of_pos hq0]
      apply mul_le_mul_of_nonneg_left _ hq0.le
      have hk0 : 0 ≤ k := by dsimp [k]; nlinarith only [hs2, hs3]
      have hk1 : k ≤ 1 / 6 := by dsimp [k]; nlinarith only [hs2, hs3]
      have hsp : |s * prod3 x / 768| ≤ 3 * (1 / 2) / 768 := by
        rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < s), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
        have := mul_le_mul hs3 hp3_le (abs_nonneg _) (by norm_num)
        linarith only [this]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hk0]; linarith only [hk1, hsp])
    have h3 : |s * r0| ≤ q * (6 / 768) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < s)]
      have h23 : 2 * (3 - s) ≤ 2 := by linarith only [hs2]
      have hr0' : |r0| ≤ q * 2 / 768 := hr0.trans (by nlinarith only [hq0, h23])
      have := mul_le_mul hs3 hr0' (abs_nonneg _) (by norm_num)
      linarith only [this]
    refine (abs_add_sub_le _ _ _).trans ?_
    linarith only [h1, h2, h3, hq0]
  have hAv : |dv| ≤ q * (2 / 5 * L + 3 / 4) + t ^ 2 / 40 := by
    dsimp only [dv]
    have hs2_le : s ^ 2 ≤ 9 := by nlinarith only [hs2, hs3]
    have h1 : |-t ^ 2 * s ^ 2 * prod3' x / 768| ≤ t ^ 2 / 40 := by
      rw [show -t ^ 2 * s ^ 2 * prod3' x / 768 = -(t ^ 2 * s ^ 2 * prod3' x / 768) by ring,
          abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht0),
          abs_of_nonneg (sq_nonneg s), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
      have ha := mul_le_mul hs2_le hp3p_le (abs_nonneg _) (by norm_num)
      have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
      have hc : t ^ 2 * s ^ 2 * |prod3' x| = t ^ 2 * (s ^ 2 * |prod3' x|) := by ring
      linarith only [hb, hc, sq_nonneg t]
    have h2 : |q * (k * s * L + b - s ^ 2 * (prod3 x * L - prod3' x) / 768)| ≤
        q * ((1 / 3 + 9 * (1 / 2) / 768) * L + (2 / 3 + 9 * 2 / 768)) := by
      rw [abs_mul, abs_of_pos hq0]
      apply mul_le_mul_of_nonneg_left _ hq0.le
      have hk0 : 0 ≤ k := by dsimp [k]; nlinarith only [hs2, hs3]
      have hks0 : 0 ≤ k * s := mul_nonneg hk0 (by linarith only [hs2])
      have hks1 : k * s ≤ 1 / 3 := by
        have : 1 / 3 - k * s = (1 / 3 : ℝ) * (s - 2) * (3 - s) ^ 2 + (3 / 4 : ℝ) * (s - 2) ^ 2 * (3 - s) +
            (1 / 3 : ℝ) * (s - 2) ^ 3 := by dsimp [k]; ring
        linarith only [show 0 ≤ 1 / 3 - k * s by rw [this]; positivity]
      have hb0 : 0 ≤ b := by dsimp [b]; nlinarith only [hs2, hs3]
      have hb1 : b ≤ 2 / 3 := by dsimp [b]; nlinarith only [hs2, hs3]
      have hsp : |s ^ 2 * (prod3 x * L - prod3' x) / 768| ≤ 9 * (1 / 2 * L + 2) / 768 := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
        have ha : |prod3 x * L - prod3' x| ≤ 1 / 2 * L + 2 := by
          refine (abs_sub _ _).trans (add_le_add ?_ hp3p_le)
          rw [abs_mul, abs_of_nonneg hL0]; exact mul_le_mul_of_nonneg_right hp3_le hL0
        have := mul_le_mul hs2_le ha (abs_nonneg _) (by norm_num)
        linarith only [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ k * s * L + b)]
      nlinarith only [hks1, hb1, hsp, hL0]
    have h3 : |s ^ 2 * r1| ≤ q * (9 * (2 * L + 2) / 768) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      have h23 : 2 * (3 - s) ≤ 2 := by linarith only [hs2]
      have hr1' : |r1| ≤ q * (2 * L + 2) / 768 := hr1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith only [h23, hL0]) hq0.le) (by norm_num))
      have := mul_le_mul hs2_le hr1' (abs_nonneg _) (by norm_num)
      linarith only [this]
    have hq_lin : q * ((1 / 3 + 9 * (1 / 2) / 768) * L + (2 / 3 + 9 * 2 / 768)) +
        q * (9 * (2 * L + 2) / 768) ≤ q * (2 / 5 * L + 3 / 4) := by
      rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hq0.le; linarith only [hL0]
    refine (abs_add_sub_le _ _ _).trans ?_
    linarith only [h1, h2, h3, hq_lin]
  have hAw : |dw| ≤ q * ((3 - s) * L ^ 2 + 16 / 5 * L + 27 / 10) + t ^ 2 / 4 := by
    dsimp only [dw]
    have hs3_le : s ^ 3 ≤ 27 := by
      have := pow3_le s 3 (by linarith only [hs2]) hs3; linarith only [this]
    have h1 : |t ^ 2 * s ^ 3 * prod3'' x / 768| ≤ t ^ 2 / 4 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht0),
          abs_of_pos (by positivity : 0 < s ^ 3), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
      have ha := mul_le_mul hs3_le hp3pp_le (abs_nonneg _) (by norm_num)
      have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
      have hc : t ^ 2 * s ^ 3 * |prod3'' x| = t ^ 2 * (s ^ 3 * |prod3'' x|) := by ring
      linarith only [hb, hc, sq_nonneg t]
    have h2 : |q * (k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2 -
        s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768)| ≤
        q * (7 / 8 * (3 - s) * L ^ 2 + 3 * L + 5 / 2) := by
      rw [abs_mul, abs_of_pos hq0]
      apply mul_le_mul_of_nonneg_left _ hq0.le
      have hk0 : 0 ≤ k := by dsimp [k]; nlinarith only [hs2, hs3]
      have hks2_0 : 0 ≤ k * s ^ 2 := mul_nonneg hk0 (sq_nonneg s)
      have hks2_le : k * s ^ 2 ≤ 4 / 5 * (3 - s) := by
        have h4s : (4 - s) * s ^ 2 ≤ 48 / 5 := by
          have : 48 / 5 - (4 - s) * s ^ 2 = (s - 8 / 3) ^ 2 * (s + 4 / 3) + 16 / 135 := by ring
          have hpos : 0 ≤ (s - 8 / 3) ^ 2 * (s + 4 / 3) + 16 / 135 := by
            have : 0 ≤ s + 4 / 3 := by linarith only [hs2]
            positivity
          linarith only [this, hpos]
        have : k * s ^ 2 = (3 - s) * ((4 - s) * s ^ 2 / 12) := by dsimp [k]; ring
        rw [this]; nlinarith only [hs3', h4s]
      have hbs_0 : 0 ≤ 2 * b * s := by dsimp [b]; nlinarith only [hs2, hs3]
      have hbs_le : 2 * b * s ≤ 8 / 3 := by
        have : 8 / 3 - 2 * b * s = (s - 2) ^ 2 * (s + 4) / 6 := by dsimp [b]; ring
        have hpos : 0 ≤ (s - 2) ^ 2 * (s + 4) / 6 := by
          have : 0 ≤ s + 4 := by linarith only [hs2]
          positivity
        linarith only [this, hpos]
      have hsp : |s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768| ≤
          27 * (2 * (3 - s) * L ^ 2 + 4 * L + 6) / 768 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < s ^ 3), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
        have ha : |prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x| ≤ 2 * (3 - s) * L ^ 2 + 4 * L + 6 := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) hp3pp_le)
          · rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
            exact mul_le_mul_of_nonneg_right hp3_3ms (sq_nonneg L)
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hL0]
            nlinarith only [hp3p_le, hL0]
        have := mul_le_mul hs3_le ha (abs_nonneg _) (by norm_num)
        linarith only [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2)]
      nlinarith only [hks2_le, hbs_le, hsp, hL0, sq_nonneg L, hs3']
    have h3 : |s ^ 3 * r2| ≤ q * (27 * (2 * (3 - s) * L ^ 2 + 4 * L + 5) / 768) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 3)]
      have := mul_le_mul hs3_le hr2 (abs_nonneg _) (by norm_num)
      linarith only [this]
    have hq_lin : q * (7 / 8 * (3 - s) * L ^ 2 + 3 * L + 5 / 2) +
        q * (27 * (2 * (3 - s) * L ^ 2 + 4 * L + 5) / 768) ≤
        q * ((3 - s) * L ^ 2 + 16 / 5 * L + 27 / 10) := by
      rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hq0.le
      nlinarith only [hL0, sq_nonneg L, hs3']
    refine (abs_add_sub_le _ _ _).trans ?_
    linarith only [h1, h2, h3, hq_lin]
  -- Constant upper bounds Au <= 1/120, Av <= 3/50, Aw <= 1/2
  let Au := q / 5 + t ^ 2 / 500
  let Av := q * (2 / 5 * L + 3 / 4) + t ^ 2 / 40
  let Aw := q * ((3 - s) * L ^ 2 + 16 / 5 * L + 27 / 10) + t ^ 2 / 4
  have hAu_nn : 0 ≤ Au := by dsimp [Au]; positivity
  have hAv_nn : 0 ≤ Av := by dsimp [Av]; positivity
  have hAw_nn : 0 ≤ Aw := by dsimp [Aw]; positivity
  have hq25 : q ≤ 1 / 25 := hqt.trans ht25
  have ht2_le : t ^ 2 ≤ 1 / 625 := by nlinarith only [ht0, ht25]
  have hAu_c : Au ≤ 1 / 120 := by dsimp [Au]; linarith only [hq25, ht2_le]
  have hAv_c : Av ≤ 3 / 50 := by
    have : q * (2 / 5 * L + 3 / 4) = 2 / 5 * (q * L) + 3 / 4 * q := by ring
    dsimp [Av]; linarith only [this, hqL, hq25, ht2_le]
  have hAw_c : Aw ≤ 1 / 2 := by
    have h3s1 : 3 - s ≤ 1 := by linarith only [hs2]
    have h1 : q * ((3 - s) * L ^ 2) ≤ q * L ^ 2 := by
      have : (3 - s) * L ^ 2 ≤ L ^ 2 := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h3s1 (sq_nonneg L)
      exact mul_le_mul_of_nonneg_left this hq0.le
    have h2 : q * ((3 - s) * L ^ 2 + 16 / 5 * L + 27 / 10) =
        q * ((3 - s) * L ^ 2) + 16 / 5 * (q * L) + 27 / 10 * q := by ring
    dsimp [Aw]; linarith only [h1, h2, hqL2, hqL, hq25, ht2_le]
  -- Apply P_split_lower
  have ⟨hCu, hCv, hCw, hM1u, hM1v⟩ := ut_vt_bounds s t (1 / 25) 5 (6 / 5) (5 / 4)
    hs2 (by linarith) ht0 ht25 le_rfl (by nlinarith only [hs2, hs3])
    (by have : s ^ 3 ≤ 27 := by have := pow3_le s 3 (by linarith only [hs2]) hs3; linarith only [this]
        nlinarith only [hs2, hs3, this])
    (by nlinarith only [hs2, hs3])
  have hsp := P_split_lower u0 v0 eps du dv dw Au Av Aw (5 * t) (6 / 5 * t) (5 / 4 * t) (11 / 10) 1
    hAu hAv hAw hCu hCv hCw hM1u hM1v
  -- Bound perturbation by (1/4)*Au + (1/4)*Av + (1/14)*Aw
  have hrp_le : 5 * t * Au + 6 / 5 * t * Av + 5 / 4 * t * Aw +
      2 * (11 / 10) * Av ^ 2 + 4 * 1 * Au * Av + 2 * Au ^ 2 + 2 * (11 / 10) * Au * Aw +
      2 * Au * Av ^ 2 + Au ^ 2 * Aw ≤ 1 / 4 * Au + 1 / 4 * Av + 1 / 14 * Aw := by
    have c1 : 5 * t * Au ≤ 1 / 5 * Au := by nlinarith only [ht25, hAu_nn]
    have c2 : 6 / 5 * t * Av ≤ 6 / 125 * Av := by nlinarith only [ht25, hAv_nn]
    have c3 : 5 / 4 * t * Aw ≤ 1 / 20 * Aw := by nlinarith only [ht25, hAw_nn]
    have c4 : 2 * (11 / 10) * Av ^ 2 ≤ 33 / 250 * Av := by nlinarith only [hAv_c, hAv_nn]
    have c5 : 4 * 1 * Au * Av ≤ 1 / 30 * Av := by nlinarith only [hAu_c, hAv_nn]
    have c6 : 2 * Au ^ 2 ≤ 1 / 60 * Au := by nlinarith only [hAu_c, hAu_nn]
    have c7 : 2 * (11 / 10) * Au * Aw ≤ 11 / 600 * Aw := by nlinarith only [hAu_c, hAw_nn]
    have c8 : 2 * Au * Av ^ 2 ≤ 1 / 1000 * Av := by
      have : 2 * Au * Av ≤ 1 / 1000 := by nlinarith only [hAu_c, hAv_c, hAu_nn, hAv_nn]
      nlinarith only [this, hAv_nn]
    have c9 : Au ^ 2 * Aw ≤ 1 / 14400 * Aw := by
      have : Au ^ 2 ≤ 1 / 14400 := by nlinarith only [hAu_c, hAu_nn]
      nlinarith only [this, hAw_nn]
    linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, hAu_nn, hAv_nn, hAw_nn]
  -- Base t-part >= (33/100)*t
  have hP0 : 33 / 100 * t ≤ (2 * (1 - u0) * (1 - v0) ^ 2 - ((1 - u0) ^ 2 - eps) * 2) +
      t ^ 2 * (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 := by
    have heq : (2 * (1 - u0) * (1 - v0) ^ 2 - ((1 - u0) ^ 2 - eps) * 2) +
        t ^ 2 * (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 =
        s * t / 6 + t ^ 2 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
          (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) + t ^ 3 * s ^ 5 * (s - 1) / 864 := by
      dsimp [u0, v0, eps, prod3, prod3', prod3'', s]; ring
    rw [heq]
    have hP0b : 33 / 100 ≤ s / 6 + (1 / 25 : ℝ) * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) := by
      have h : (s / 6 + (1 / 25 : ℝ) * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
          (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s)) - 33 / 100 = (1/3600:ℝ) * ((3:ℝ) - s)^4 + (253/1600:ℝ) * (s - (2:ℝ)) * ((3:ℝ) - s)^3 + (2677/5760:ℝ) * (s - (2:ℝ))^2 * ((3:ℝ) - s)^2 + (109/240:ℝ) * (s - (2:ℝ))^3 * ((3:ℝ) - s) + (471/3200:ℝ) * (s - (2:ℝ))^4 := by ring
      linarith only [show 0 ≤ (s / 6 + (1 / 25 : ℝ) * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
          (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s)) - 33 / 100 by rw [h]; positivity]
    exact P0_from_const s t (1 / 25) (33 / 100) hs2 (by linarith only [hs3]) ht0 ht25 hP0b
  -- Linear q minus r >= q * ((1/10)*(3-s)*L^2 + (6/5)*L - 1/2)
  have hlin_qr : q * (1 / 10 * (3 - s) * L ^ 2 + 6 / 5 * L - 1 / 2) ≤
      (2 * du - 4 * dv + dw) -
      t ^ 2 * (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 := by
    have hlq := lin_q_id s L q
    have hx_eq : s - 1 = x := by dsimp [s]; ring
    rw [hx_eq] at hlq
    have hdiff : (2 * du - 4 * dv + dw) -
        t ^ 2 * (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 =
        q * ((k * s ^ 2 - s ^ 3 * prod3 x / 768) * L ^ 2 +
             (-4 * k * s + 2 * b * s + (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) * L +
             (2 * k - 4 * b + 2 - (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768)) -
        2 * s * r0 + 4 * s ^ 2 * r1 - s ^ 3 * r2 := by
      dsimp only [du, dv, dw]
      linarith only [hlq]
    rw [hdiff]
    have ha : -2 * s * r0 ≥ -q * (4 * s * (3 - s) / 768) := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp hr0).2 (show 0 ≤ 2 * s by linarith only [hs2])
      linarith only [this]
    have hb : 4 * s ^ 2 * r1 ≥ -q * (8 * s ^ 2 * (3 - s) * L / 768 + 8 * s ^ 2 / 768) := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp hr1).1 (show 0 ≤ 4 * s ^ 2 by positivity)
      linarith only [this]
    have hc : -(s ^ 3 * r2) ≥ -q * (2 * s ^ 3 * (3 - s) * L ^ 2 / 768 + 4 * s ^ 3 * L / 768 + 5 * s ^ 3 / 768) := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp hr2).2 (show 0 ≤ s ^ 3 by positivity)
      linarith only [this]
    have hcL2 : 1 / 10 * (3 - s) ≤ (k * s ^ 2 - s ^ 3 * prod3 x / 768) - 2 * s ^ 3 * (3 - s) / 768 := by
      have h : (k * s ^ 2 - s ^ 3 * prod3 x / 768) - 2 * s ^ 3 * (3 - s) / 768 - 1 / 10 * (3 - s) =
          (131/240:ℝ) * ((3:ℝ) - s)^6 + (73/24:ℝ) * (s - (2:ℝ)) * ((3:ℝ) - s)^5 + (629/96:ℝ) * (s - (2:ℝ))^2 * ((3:ℝ) - s)^4 + (653/96:ℝ) * (s - (2:ℝ))^3 * ((3:ℝ) - s)^3 + (869/256:ℝ) * (s - (2:ℝ))^4 * ((3:ℝ) - s)^2 + (13/20:ℝ) * (s - (2:ℝ))^5 * ((3:ℝ) - s) := by dsimp [k, prod3, s]; ring
      linarith only [show 0 ≤ (k * s ^ 2 - s ^ 3 * prod3 x / 768) - 2 * s ^ 3 * (3 - s) / 768 -
          1 / 10 * (3 - s) by rw [h]; positivity]
    have hcL1 : 6 / 5 ≤ (-4 * k * s + 2 * b * s + (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) -
        (8 * s ^ 2 * (3 - s) + 4 * s ^ 3) / 768 := by
      have h : (-4 * k * s + 2 * b * s + (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) -
          (8 * s ^ 2 * (3 - s) + 4 * s ^ 3) / 768 - 6 / 5 = (7/240:ℝ) * ((3:ℝ) - s)^5 + (131/96:ℝ) * (s - (2:ℝ)) * ((3:ℝ) - s)^4 + (869/192:ℝ) * (s - (2:ℝ))^2 * ((3:ℝ) - s)^3 + (2033/384:ℝ) * (s - (2:ℝ))^3 * ((3:ℝ) - s)^2 + (153/64:ℝ) * (s - (2:ℝ))^4 * ((3:ℝ) - s) + (3/10:ℝ) * (s - (2:ℝ))^5 := by
        dsimp [k, b, prod3, prod3', s]; ring
      linarith only [show 0 ≤ (-4 * k * s + 2 * b * s + (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) -
          (8 * s ^ 2 * (3 - s) + 4 * s ^ 3) / 768 - 6 / 5 by rw [h]; positivity]
    have hcL0 : -1 / 2 ≤ (2 * k - 4 * b + 2 - (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768) -
        (4 * s * (3 - s) + 8 * s ^ 2 + 5 * s ^ 3) / 768 := by
      have h : (2 * k - 4 * b + 2 - (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768) -
          (4 * s * (3 - s) + 8 * s ^ 2 + 5 * s ^ 3) / 768 - (-1 / 2) = (1/12:ℝ) * ((3:ℝ) - s)^4 + (65/64:ℝ) * (s - (2:ℝ)) * ((3:ℝ) - s)^3 + (137/48:ℝ) * (s - (2:ℝ))^2 * ((3:ℝ) - s)^2 + (2207/768:ℝ) * (s - (2:ℝ))^3 * ((3:ℝ) - s) + (237/256:ℝ) * (s - (2:ℝ))^4 := by
        dsimp [k, b, prod3, prod3', prod3'', s]; ring
      linarith only [show 0 ≤ (2 * k - 4 * b + 2 - (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768) -
          (4 * s * (3 - s) + 8 * s ^ 2 + 5 * s ^ 3) / 768 - (-1 / 2) by rw [h]; positivity]
    have hpoly : 1 / 10 * (3 - s) * L ^ 2 + 6 / 5 * L - 1 / 2 ≤
        ((k * s ^ 2 - s ^ 3 * prod3 x / 768) - 2 * s ^ 3 * (3 - s) / 768) * L ^ 2 +
        ((-4 * k * s + 2 * b * s + (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) -
         (8 * s ^ 2 * (3 - s) + 4 * s ^ 3) / 768) * L +
        ((2 * k - 4 * b + 2 - (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768) -
         (4 * s * (3 - s) + 8 * s ^ 2 + 5 * s ^ 3) / 768) := by
      have h1 := mul_le_mul_of_nonneg_right hcL2 (sq_nonneg L)
      have h2 := mul_le_mul_of_nonneg_right hcL1 hL0
      linarith only [h1, h2, hcL0]
    have hqpoly := mul_le_mul_of_nonneg_left hpoly hq0.le
    linarith only [hqpoly, ha, hb, hc]
  -- Combine q-budget and t-budget
  have hbudget : 1 / 4 * Au + 1 / 4 * Av + 1 / 14 * Aw ≤
      33 / 100 * t + q * (1 / 10 * (3 - s) * L ^ 2 + 6 / 5 * L - 1 / 2) := by
    have hq_part : q * (1 / 20 + 1 / 4 * (2 / 5 * L + 3 / 4) +
        1 / 14 * ((3 - s) * L ^ 2 + 16 / 5 * L + 27 / 10)) ≤
        q * (1 / 10 * (3 - s) * L ^ 2 + 6 / 5 * L - 1 / 2) := by
      apply mul_le_mul_of_nonneg_left _ hq0.le
      have h1 : 0 ≤ (1 / 10 - 1 / 14) * ((3 - s) * L ^ 2) := by positivity
      linarith only [h1, hL]
    have ht_part : (1 / 4 * (1 / 500) + 1 / 4 * (1 / 40) + 1 / 14 * (1 / 4)) * t ^ 2 ≤ 33 / 100 * t := by
      have : t ^ 2 ≤ 1 / 25 * t := by nlinarith only [ht0, ht25]
      linarith only [this, ht0]
    have heq : 1 / 4 * Au + 1 / 4 * Av + 1 / 14 * Aw =
        q * (1 / 20 + 1 / 4 * (2 / 5 * L + 3 / 4) +
          1 / 14 * ((3 - s) * L ^ 2 + 16 / 5 * L + 27 / 10)) +
        (1 / 4 * (1 / 500) + 1 / 4 * (1 / 40) + 1 / 14 * (1 / 4)) * t ^ 2 := by
      dsimp [Au, Av, Aw]; ring
    linarith only [heq, hq_part, ht_part]
  linarith only [hsp, hrp_le, hP0, hlin_qr, hbudget]

-- Shared Strip II remainder bound helper (2 <= x <= 3)
lemma rem_strip2_aux (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx2 : 2 ≤ x) (hx3 : x ≤ 3)
    (B4' B4'' : ℝ) (hB4' : |prod4' x| ≤ B4') (hB4'' : |prod4'' x| ≤ B4'') :
    let N : ℝ := (n : ℝ) + 1
    let L : ℝ := Real.log N
    let q : ℝ := (1 / N) ^ (x + 1)
    (∫ u in (1 / N)..1, |fourthF x 0 0 1 u|) / (768 * N ^ 4) ≤ q * L / 768 ∧
    (∫ u in (1 / N)..1, |fourthF x 0 (-1) 0 u|) / (768 * N ^ 4) ≤ q * (L ^ 2 / 2 + B4' * L) / 768 ∧
    (∫ u in (1 / N)..1, |fourthF x 1 0 0 u|) / (768 * N ^ 4) ≤
      q * (L ^ 3 / 3 + B4' * L ^ 2 + B4'' * L) / 768 := by
  intro N L q
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < 1 / N := div_pos zero_lt_one hN0
  have hB4'0 : 0 ≤ B4' := le_trans (abs_nonneg _) hB4'
  have hB4''0 : 0 ≤ B4'' := le_trans (abs_nonneg _) hB4''
  have hp4 : |prod4 x| ≤ 1 := by
    rw [abs_le]
    have h1 : prod4 x = (x ^ 2 - 3 * x + 1) ^ 2 - 1 := by dsimp [prod4]; ring
    have h2 : -1 ≤ x ^ 2 - 3 * x + 1 := by nlinarith only [hx2, hx3]
    have h3 : x ^ 2 - 3 * x + 1 ≤ 1 := by nlinarith only [hx2, hx3]
    constructor <;> nlinarith only [h1, h2, h3, sq_nonneg (x ^ 2 - 3 * x + 1)]
  have hdom : ∀ u ∈ Set.Icc (1 / N) 1, u ^ (x - 4) ≤ (N ^ 4 * q) * (1 / u) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hr0 hu.1
    have hpow : u ^ (x - 4) = u ^ (x - 3) * (1 / u) := by
      rw [show x - 4 = (x - 3) + (-1 : ℝ) by ring, Real.rpow_add hu0, Real.rpow_neg_one, one_div]
    have hle : u ^ (x - 3) ≤ (1 / N) ^ (x - 3) := by
      have hx3' : x - 3 ≤ 0 := by linarith
      have : (1 / N) ^ (3 - x) ≤ u ^ (3 - x) :=
        Real.rpow_le_rpow hr0.le hu.1 (by linarith)
      rw [show x - 3 = -(3 - x) by ring, Real.rpow_neg hu0.le, Real.rpow_neg hr0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr0 _) this
    have hrpow_xm3 : (1 / N) ^ (x - 3) = N ^ 4 * q := by
      dsimp [q]
      have h1 : (1 / N) ^ (x + 1) = (1 / N) ^ (x - 3) * (1 / N) ^ (4 : ℝ) := by
        rw [← Real.rpow_add hr0]; congr 1; ring
      rw [h1, show (1 / N) ^ (4 : ℝ) = 1 / N ^ 4 by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
      field_simp [hN0.ne']
    rw [hpow, ← hrpow_xm3]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hfc : ContinuousOn (fun u : ℝ => (N ^ 4 * q) * (1 / u)) (Set.Icc (1 / N) 1) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun u hu => (lt_of_lt_of_le hr0 hu.1).ne'))
  have hmain : ∀ (A B C U V W : ℝ), 0 ≤ U → 0 ≤ V → 0 ≤ W →
      |prod4 x * A| ≤ U → |prod4 x * B + 2 * prod4' x * A| ≤ V →
      |prod4 x * C + prod4' x * B + prod4'' x * A| ≤ W →
      (∫ u in (1 / N)..1, |fourthF x A B C u|) / (768 * N ^ 4) ≤
        q * (U * L ^ 3 / 3 + V * L ^ 2 / 2 + W * L) / 768 := by
    intro A B C U V W hU hV hW hA hB hC
    have h1 := fourthF_int_le_rpow x N U V W hN1 hU hV hW A B C
      (fun u hu0 _ => by
        calc |(prod4 x * A) * u ^ 2 - (prod4 x * B + 2 * prod4' x * A) * u +
              (prod4 x * C + prod4' x * B + prod4'' x * A)|
            ≤ |(prod4 x * A) * u ^ 2| + |(prod4 x * B + 2 * prod4' x * A) * u| +
              |prod4 x * C + prod4' x * B + prod4'' x * A| :=
              (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          _ = |prod4 x * A| * u ^ 2 + |prod4 x * B + 2 * prod4' x * A| * u +
              |prod4 x * C + prod4' x * B + prod4'' x * A| := by
              rw [abs_mul (prod4 x * A), abs_mul (prod4 x * B + 2 * prod4' x * A),
                  abs_of_nonneg (sq_nonneg u), abs_of_nonneg hu0]
          _ ≤ U * u ^ 2 + V * u + W := by
              have ha := mul_le_mul_of_nonneg_right hA (sq_nonneg u)
              have hb := mul_le_mul_of_nonneg_right hB hu0
              linarith only [ha, hb, hC])
      (fun u => (N ^ 4 * q) * (1 / u)) hfc hdom
    have h2 : (∫ u in (1 / N)..1, (U * (-Real.log u) ^ 2 + V * (-Real.log u) + W) *
        ((N ^ 4 * q) * (1 / u))) =
        (N ^ 4 * q) * (U * L ^ 3 / 3 + V * L ^ 2 / 2 + W * L) := by
      have : (fun u : ℝ => (U * (-Real.log u) ^ 2 + V * (-Real.log u) + W) * ((N ^ 4 * q) * (1 / u))) =
          fun u => (N ^ 4 * q) * ((U * (-Real.log u) ^ 2 + V * (-Real.log u) + W) * (1 / u)) := by
        funext u; ring
      rw [this, intervalIntegral.integral_const_mul, int_poly_div_t N U V W hN1]
    rw [h2] at h1
    calc (∫ u in (1 / N)..1, |fourthF x A B C u|) / (768 * N ^ 4)
        ≤ ((N ^ 4 * q) * (U * L ^ 3 / 3 + V * L ^ 2 / 2 + W * L)) / (768 * N ^ 4) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = q * (U * L ^ 3 / 3 + V * L ^ 2 / 2 + W * L) / 768 := by field_simp [hN0.ne']
  refine ⟨?_, ?_, ?_⟩
  · simpa only [zero_mul, zero_div, zero_add, one_mul] using
      hmain 0 0 1 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp) (by simpa using hp4)
  · simpa only [zero_mul, zero_div, zero_add, one_mul] using
      hmain 0 (-1) 0 0 1 B4' (by norm_num) (by norm_num) hB4'0 (by simp) (by simpa using hp4)
        (by simpa using hB4')
  · have h := hmain 1 0 0 1 (2 * B4') B4'' (by norm_num) (by positivity) hB4''0
      (by simpa using hp4)
      (by rw [mul_zero, zero_add, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      (by simpa using hB4'')
    convert h using 2; ring

-- Shared Strip III remainder bound helper (3 <= x <= 7/2)
lemma rem_strip3_aux (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx3 : 3 ≤ x) (_hx72 : x ≤ 7 / 2)
    (B4 B4' B4'' M2 : ℝ) (hB4 : prod4 x ≤ B4) (hB4' : prod4' x ≤ B4') (hB4'' : prod4'' x ≤ B4'')
    (hquad1 : B4 ^ 2 ≤ 2 * (B4' + 6))
    (hquad2 : B4' ^ 2 ≤ M2 * (B4'' + 22))
    (hM2 : B4 ≤ M2)
    (I0_hi : ℝ) (hI0 : (∫ u in (1 / ((n : ℝ) + 1))..1, u ^ (x - 4)) ≤ I0_hi) :
    let N : ℝ := (n : ℝ) + 1
    let L : ℝ := Real.log N
    let t : ℝ := 1 / N ^ 2
    (∫ u in (1 / N)..1, |fourthF x 0 0 1 u|) / (768 * N ^ 4) ≤ B4 * I0_hi * t ^ 2 / 768 ∧
    (∫ u in (1 / N)..1, |fourthF x 0 (-1) 0 u|) / (768 * N ^ 4) ≤
      (B4' * I0_hi + L ^ 3 / 6) * t ^ 2 / 768 ∧
    (∫ u in (1 / N)..1, |fourthF x 1 0 0 u|) / (768 * N ^ 4) ≤
      (B4'' * I0_hi + M2 * L ^ 3 / 3) * t ^ 2 / 768 := by
  intro N L t
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN1
  have hp4_nn : 0 ≤ prod4 x := by
    rw [show prod4 x = (x * (x - 1)) * ((x - 2) * (x - 3)) by dsimp [prod4]; ring]
    exact mul_nonneg (by nlinarith only [hx3]) (by nlinarith only [hx3])
  have hp4'_ge6 : 6 ≤ prod4' x := by
    have : prod4' x - 6 = (x - 3) * (4 * x ^ 2 - 6 * x + 4) := by dsimp [prod4']; ring
    have h1 : 0 ≤ 4 * x ^ 2 - 6 * x + 4 := by nlinarith only [sq_nonneg (2 * x - 3 / 2)]
    linarith only [this, mul_nonneg (show 0 ≤ x - 3 by linarith) h1]
  have hp4''_ge22 : 22 ≤ prod4'' x := by
    have : prod4'' x - 22 = 12 * x * (x - 3) := by dsimp [prod4'']; ring
    linarith only [this, mul_nonneg (show 0 ≤ 12 * x by linarith) (show 0 ≤ x - 3 by linarith)]
  have hB4_nn : 0 ≤ B4 := hp4_nn.trans hB4
  have hB4'_nn : 0 ≤ B4' := by linarith
  have hB4''_nn : 0 ≤ B4'' := by linarith
  have hM2_nn : 0 ≤ M2 := hB4_nn.trans hM2
  have hdom_div : ∀ u ∈ Set.Icc (1 / N) 1, u ^ (x - 4) ≤ 1 / u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hr0 hu.1
    rw [show x - 4 = (x - 3) + (-1 : ℝ) by ring, Real.rpow_add hu0, Real.rpow_neg_one, one_div]
    have h1 : u ^ (x - 3) ≤ 1 := Real.rpow_le_one hu0.le hu.2 (by linarith)
    nlinarith only [h1, inv_pos.mpr hu0]
  have hI2 : (∫ u in (1 / N)..1, (-Real.log u) ^ 2 * u ^ (x - 4)) ≤ L ^ 3 / 3 := by
    have hl : ContinuousOn Real.log (Set.Icc (1 / N) 1) :=
      Real.continuousOn_log.mono (fun u hu => (lt_of_lt_of_le hr0 hu.1).ne')
    have hi_l : IntervalIntegrable (fun u => (-Real.log u) ^ 2 * u ^ (x - 4)) volume (1 / N) 1 :=
      ((hl.neg.pow 2).mul (ContinuousOn.rpow_const continuousOn_id
        (fun u hu => Or.inl (lt_of_lt_of_le hr0 hu.1).ne'))).intervalIntegrable_of_Icc hr1
    have hi_r : IntervalIntegrable (fun u => (-Real.log u) ^ 2 / u) volume (1 / N) 1 :=
      ((hl.neg.pow 2).div continuousOn_id
        (fun u hu => (lt_of_lt_of_le hr0 hu.1).ne')).intervalIntegrable_of_Icc hr1
    have h1 : (∫ u in (1 / N)..1, (-Real.log u) ^ 2 * u ^ (x - 4)) ≤
        ∫ u in (1 / N)..1, (-Real.log u) ^ 2 / u := by
      apply intervalIntegral.integral_mono_on hr1 hi_l hi_r
      intro u hu
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hdom_div u hu) (sq_nonneg _)
    exact h1.trans (by rw [integral_log_pow_div N hN1 2]; dsimp only [L]; norm_num)
  have hmain : ∀ (A B C U W : ℝ), 0 ≤ U → 0 ≤ W →
      (∀ u : ℝ, 0 ≤ u →
        |(prod4 x * A) * u ^ 2 - (prod4 x * B + 2 * prod4' x * A) * u +
         (prod4 x * C + prod4' x * B + prod4'' x * A)| ≤ U * u ^ 2 + W) →
      (∫ u in (1 / N)..1, |fourthF x A B C u|) / (768 * N ^ 4) ≤
        (W * I0_hi + U * L ^ 3 / 3) * t ^ 2 / 768 := by
    intro A B C U W hU hW hpt
    have h1 := fourthF_int_le_rpow x N U 0 W hN1 hU (by norm_num) hW A B C
      (fun u hu0 _ => by simpa only [zero_mul, add_zero] using hpt u hu0)
      (fun u => u ^ (x - 4))
      (ContinuousOn.rpow_const continuousOn_id
        (fun u hu => Or.inl (lt_of_lt_of_le hr0 hu.1).ne'))
      (fun _ _ => le_rfl)
    have hl : ContinuousOn Real.log (Set.Icc (1 / N) 1) :=
      Real.continuousOn_log.mono (fun u hu => (lt_of_lt_of_le hr0 hu.1).ne')
    have hrp_c : ContinuousOn (fun u : ℝ => u ^ (x - 4)) (Set.Icc (1 / N) 1) :=
      ContinuousOn.rpow_const continuousOn_id
        (fun u hu => Or.inl (lt_of_lt_of_le hr0 hu.1).ne')
    have hi1 : IntervalIntegrable (fun u => U * ((-Real.log u) ^ 2 * u ^ (x - 4))) volume (1 / N) 1 :=
      (continuousOn_const.mul ((hl.neg.pow 2).mul hrp_c)).intervalIntegrable_of_Icc hr1
    have hi2 : IntervalIntegrable (fun u => W * u ^ (x - 4)) volume (1 / N) 1 :=
      (continuousOn_const.mul hrp_c).intervalIntegrable_of_Icc hr1
    have heq : (fun u : ℝ => (U * (-Real.log u) ^ 2 + 0 * -Real.log u + W) * u ^ (x - 4)) =
        fun u => U * ((-Real.log u) ^ 2 * u ^ (x - 4)) + W * u ^ (x - 4) := by
      funext u; ring
    rw [heq, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    have h2 : U * (∫ u in (1 / N)..1, (-Real.log u) ^ 2 * u ^ (x - 4)) +
        W * (∫ u in (1 / N)..1, u ^ (x - 4)) ≤ W * I0_hi + U * L ^ 3 / 3 := by
      have ha := mul_le_mul_of_nonneg_left hI2 hU
      have hb := mul_le_mul_of_nonneg_left hI0 hW
      linarith only [ha, hb]
    have h3 : (∫ u in (1 / N)..1, |fourthF x A B C u|) / (768 * N ^ 4) ≤
        (W * I0_hi + U * L ^ 3 / 3) / (768 * N ^ 4) :=
      div_le_div_of_nonneg_right (h1.trans h2) (by positivity)
    have h4 : (W * I0_hi + U * L ^ 3 / 3) / (768 * N ^ 4) =
        (W * I0_hi + U * L ^ 3 / 3) * t ^ 2 / 768 := by dsimp [t]; field_simp [hN0.ne']
    linarith only [h3, h4]
  refine ⟨?_, ?_, ?_⟩
  · have h := hmain 0 0 1 0 B4 (by norm_num) hB4_nn (fun u _ => by
      simp only [mul_zero, zero_mul, sub_zero, zero_add, mul_one, add_zero]
      rw [abs_of_nonneg hp4_nn]; exact hB4)
    simpa only [zero_mul, zero_div, add_zero] using h
  · have h := hmain 0 (-1) 0 (1 / 2) B4' (by norm_num) hB4'_nn (fun u hu0 => by
      rw [abs_le]
      have heq : prod4 x * 0 * u ^ 2 - (prod4 x * -1 + 2 * prod4' x * 0) * u +
          (prod4 x * 0 + prod4' x * -1 + prod4'' x * 0) = prod4 x * u - prod4' x := by ring
      rw [heq]; constructor
      · nlinarith only [hp4_nn, hu0, hB4', sq_nonneg u]
      · have hsq : 0 ≤ (u - prod4 x) ^ 2 / 2 := by positivity
        have hp4_sq : prod4 x ^ 2 ≤ B4 ^ 2 := by nlinarith only [hp4_nn, hB4]
        linarith only [hsq, hp4_sq, hquad1, hp4'_ge6])
    convert h using 2; ring
  · have h := hmain 1 0 0 M2 B4'' hM2_nn hB4''_nn (fun u hu0 => by
      rw [abs_le]
      have heq : prod4 x * 1 * u ^ 2 - (prod4 x * 0 + 2 * prod4' x * 1) * u +
          (prod4 x * 0 + prod4' x * 0 + prod4'' x * 1) =
          prod4 x * u ^ 2 - 2 * prod4' x * u + prod4'' x := by ring
      rw [heq]; constructor
      · have h1 : (M2 + prod4 x) * u ^ 2 - 2 * prod4' x * u + (B4'' + prod4'' x) ≥ 0 := by
          have hB4'_ge6 : 6 ≤ B4' := hp4'_ge6.trans hB4'
          have hM2_pos : 0 < M2 + prod4 x := by nlinarith only [hB4'_ge6, hquad2, hB4''_nn, hp4_nn]
          have hsq : 0 ≤ ((M2 + prod4 x) * u - prod4' x) ^ 2 := sq_nonneg _
          have hp4'_sq : prod4' x ^ 2 ≤ B4' ^ 2 := by nlinarith only [hp4'_ge6, hB4']
          have hdisc : prod4' x ^ 2 ≤ (M2 + prod4 x) * (B4'' + prod4'' x) := by
            nlinarith only [hp4'_sq, hquad2, hp4_nn, hM2_nn, hp4''_ge22, hB4''_nn]
          have hscaled : 0 ≤ (M2 + prod4 x) * ((M2 + prod4 x) * u ^ 2 - 2 * prod4' x * u + (B4'' + prod4'' x)) := by
            have hid : (M2 + prod4 x) * ((M2 + prod4 x) * u ^ 2 - 2 * prod4' x * u + (B4'' + prod4'' x)) =
                ((M2 + prod4 x) * u - prod4' x) ^ 2 +
                ((M2 + prod4 x) * (B4'' + prod4'' x) - prod4' x ^ 2) := by ring
            linarith only [hid, hsq, hdisc]
          exact nonneg_of_mul_nonneg_right hscaled hM2_pos
        linarith only [h1]
      · have h1 : 0 ≤ (M2 - prod4 x) * u ^ 2 := mul_nonneg (by linarith only [hB4, hM2]) (sq_nonneg u)
        have h2 : 0 ≤ 2 * prod4' x * u := by nlinarith only [hp4'_ge6, hu0]
        linarith only [h1, h2, hB4''])
    exact h

-- Shared Strip II sub-strip solver (handles 2a, 2b1, 2b2 via master_t_pos!)
set_option maxHeartbeats 800000 in
lemma solve_strip2_sub (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx2 : 2 ≤ x) (hx3 : x ≤ 3)
    (sb B4' B4'' p3_m p3p_m p3pp_m k_m b_m q2_lo q1_lo P0_t Cu_t Cv_t Cw_t q_t qL_t qL2_t qL3_t : ℝ)
    (hsb : x + 1 ≤ sb)
    (hB4' : |prod4' x| ≤ B4') (hB4'' : |prod4'' x| ≤ B4'')
    (hp3 : |prod3 x| ≤ p3_m) (hp3p : |prod3' x| ≤ p3p_m) (hp3pp : |prod3'' x| ≤ p3pp_m)
    (hk : |(3 - (x + 1)) * (4 - (x + 1)) / 12| ≤ k_m) (hb : |1 - (x + 1) ^ 2 / 12| ≤ b_m)
    (hq2 : q2_lo ≤ (3 - (x + 1)) * (4 - (x + 1)) / 12 * (x + 1) ^ 2 - (x + 1) ^ 3 * prod3 x / 768)
    (hq1 : q1_lo ≤ -4 * ((3 - (x + 1)) * (4 - (x + 1)) / 12) * (x + 1) +
        2 * (1 - (x + 1) ^ 2 / 12) * (x + 1) +
        (4 * (x + 1) ^ 2 * prod3 x + 2 * (x + 1) ^ 3 * prod3' x) / 768)
    (hq0_ge : 0 ≤ 2 * ((3 - (x + 1)) * (4 - (x + 1)) / 12) - 4 * (1 - (x + 1) ^ 2 / 12) + 2 -
        (2 * (x + 1) * prod3 x + 4 * (x + 1) ^ 2 * prod3' x + (x + 1) ^ 3 * prod3'' x) / 768)
    (hP0_c : P0_t ≤ (x + 1) / 6 + (1 / 25 : ℝ) * ((-1 / 576 : ℝ) * (x + 1) ^ 4 +
        (-11 / 288 : ℝ) * (x + 1) ^ 3 + (83 / 1152 : ℝ) * (x + 1) ^ 2 + (-1 / 64 : ℝ) * (x + 1)))
    (hCu_c : (x + 1) * (2 * (x + 1) - 1) / 3 ≤ Cu_t)
    (hCv_c : (x + 1) / 3 + (1 / 25 : ℝ) * (x + 1) ^ 3 * ((x + 1) - 1) / 36 ≤ Cv_t)
    (hCw_c : (x + 1) * ((x + 1) + 2) / 12 ≤ Cw_t)
    (hq_le : (1 / ((n : ℝ) + 1)) ^ (x + 1) ≤ q_t * (1 / ((n : ℝ) + 1) ^ 2))
    (hqL_le : (1 / ((n : ℝ) + 1)) ^ (x + 1) * Real.log ((n : ℝ) + 1) ≤ qL_t * (1 / ((n : ℝ) + 1) ^ 2))
    (hqL2_le : (1 / ((n : ℝ) + 1)) ^ (x + 1) * (Real.log ((n : ℝ) + 1)) ^ 2 ≤ qL2_t * (1 / ((n : ℝ) + 1) ^ 2))
    (hqL3_le : (1 / ((n : ℝ) + 1)) ^ (x + 1) * (Real.log ((n : ℝ) + 1)) ^ 3 ≤ qL3_t * (1 / ((n : ℝ) + 1) ^ 2))
    (hneg2 : 0 ≤ -q2_lo + (2 * sb ^ 2 + sb ^ 3 * B4') / 768)
    (hneg1_c : ℝ) (hneg1_0 : 0 ≤ hneg1_c)
    (hneg1_ge : -q1_lo + (2 * sb + 4 * sb ^ 2 * B4' + sb ^ 3 * B4'') / 768 ≤ hneg1_c)
    (hnum : let neg_qr_t := (sb ^ 3 / 2304) * qL3_t +
              (-q2_lo + (2 * sb ^ 2 + sb ^ 3 * B4') / 768) * qL2_t + hneg1_c * qL_t
            let eu_t := sb * qL_t / 768
            let ev_t := sb ^ 2 * (qL2_t / 2 + B4' * qL_t) / 768
            let ew_t := sb ^ 3 * (qL3_t / 3 + B4' * qL2_t + B4'' * qL_t) / 768
            let Au_t := 1 / 25 * sb * p3_m / 768 + q_t * (k_m + sb * p3_m / 768) + eu_t
            let Av_t := 1 / 25 * sb ^ 2 * p3p_m / 768 + k_m * sb * qL_t + b_m * q_t +
                        sb ^ 2 * (p3_m * qL_t + p3p_m * q_t) / 768 + ev_t
            let Aw_t := 1 / 25 * sb ^ 3 * p3pp_m / 768 + k_m * sb ^ 2 * qL2_t +
                        2 * b_m * sb * qL_t + 2 * q_t +
                        sb ^ 3 * (p3_m * qL2_t + 2 * p3p_m * qL_t + p3pp_m * q_t) / 768 + ew_t
            neg_qr_t + 1 / 25 * (Cu_t * Au_t + Cv_t * Av_t + Cw_t * Aw_t +
              11 / 5 * Av_t ^ 2 + 4 * Au_t * Av_t + 2 * Au_t ^ 2 + 11 / 5 * Au_t * Aw_t +
              2 * (1 / 25) * Au_t * Av_t ^ 2 + (1 / 25) * Au_t ^ 2 * Aw_t) ≤ P0_t) :
    H2_goal n x := by
  unfold H2_goal
  intro N L s q t r0 r1 r2 u0 v0 eps k b du dv dw
  have hn1 : 1 ≤ n := by omega
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith only [hN5]
  have hs3 : 3 ≤ s := by dsimp [s]; linarith only [hx2]
  have hs4 : s ≤ 4 := by dsimp [s]; linarith only [hx3]
  have hs0 : 0 < s := by linarith only [hs3]
  have hsb0 : 0 < sb := lt_of_lt_of_le hs0 hsb
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith only [hN5])
  have hq0 : 0 < q := Real.rpow_pos_of_pos (div_pos zero_lt_one hN0) s
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht25 : t ≤ 1 / 25 := by
    dsimp [t]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hN5])
  have hB4'0 : 0 ≤ B4' := le_trans (abs_nonneg _) hB4'
  have hB4''0 : 0 ≤ B4'' := le_trans (abs_nonneg _) hB4''
  have hp3_0 : 0 ≤ p3_m := le_trans (abs_nonneg _) hp3
  have hp3p_0 : 0 ≤ p3p_m := le_trans (abs_nonneg _) hp3p
  have hp3pp_0 : 0 ≤ p3pp_m := le_trans (abs_nonneg _) hp3pp
  have hk_0 : 0 ≤ k_m := le_trans (abs_nonneg _) hk
  have hb_0 : 0 ≤ b_m := le_trans (abs_nonneg _) hb
  have hs2_le : s ^ 2 ≤ sb ^ 2 := by nlinarith only [hs0, hsb]
  have hs3_le : s ^ 3 ≤ sb ^ 3 := by nlinarith only [hs0, hsb, hs2_le]
  have ⟨hr0_int, hr1_int, hr2_int⟩ := centered_em_eq n hn1 x (by linarith only [hx2])
  have ⟨hr0_b, hr1_b, hr2_b⟩ := rem_strip2_aux n hn x hx2 hx3 B4' B4'' hB4' hB4''
  have hr0 : |r0| ≤ q * L / 768 := hr0_int.trans hr0_b
  have hr1 : |r1| ≤ q * (L ^ 2 / 2 + B4' * L) / 768 := hr1_int.trans hr1_b
  have hr2 : |r2| ≤ q * (L ^ 3 / 3 + B4' * L ^ 2 + B4'' * L) / 768 := hr2_int.trans hr2_b
  have heu_le : |s * r0| ≤ (sb * qL_t / 768) * t := by
    rw [abs_mul, abs_of_pos hs0]
    have h1 := mul_le_mul hsb hr0 (abs_nonneg _) hsb0.le
    have h2 : sb * (q * L / 768) ≤ (sb * qL_t / 768) * t := by
      have := mul_le_mul_of_nonneg_left hqL_le (show 0 ≤ sb / 768 by positivity)
      linarith only [this]
    exact h1.trans h2
  have hev_le : |s ^ 2 * r1| ≤ (sb ^ 2 * (qL2_t / 2 + B4' * qL_t) / 768) * t := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    have h1 := mul_le_mul hs2_le hr1 (abs_nonneg _) (sq_nonneg sb)
    have h2 : q * (L ^ 2 / 2 + B4' * L) ≤ (qL2_t / 2 + B4' * qL_t) * t := by
      have ha : q * L ^ 2 / 2 ≤ qL2_t * t / 2 := by linarith only [hqL2_le]
      have hb : B4' * (q * L) ≤ B4' * (qL_t * t) := mul_le_mul_of_nonneg_left hqL_le hB4'0
      linarith only [ha, hb]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ sb ^ 2 / 768 by positivity)
    linarith only [h1, h3]
  have hew_le : |s ^ 3 * r2| ≤ (sb ^ 3 * (qL3_t / 3 + B4' * qL2_t + B4'' * qL_t) / 768) * t := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 3)]
    have h1 := mul_le_mul hs3_le hr2 (abs_nonneg _) (by positivity)
    have h2 : q * (L ^ 3 / 3 + B4' * L ^ 2 + B4'' * L) ≤
        (qL3_t / 3 + B4' * qL2_t + B4'' * qL_t) * t := by
      have ha : q * L ^ 3 / 3 ≤ qL3_t * t / 3 := by linarith only [hqL3_le]
      have hb : B4' * (q * L ^ 2) ≤ B4' * (qL2_t * t) := mul_le_mul_of_nonneg_left hqL2_le hB4'0
      have hc : B4'' * (q * L) ≤ B4'' * (qL_t * t) := mul_le_mul_of_nonneg_left hqL_le hB4''0
      linarith only [ha, hb, hc]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ sb ^ 3 / 768 by positivity)
    linarith only [h1, h3]
  have hdu_b : |du| ≤ (1 / 25 * sb * p3_m / 768 + q_t * (k_m + sb * p3_m / 768) + sb * qL_t / 768) * t := by
    dsimp only [du]
    have h1 : |t ^ 2 * s * prod3 x / 768| ≤ (1 / 25 * sb * p3_m / 768) * t := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht0), abs_of_pos hs0,
          abs_of_pos (by norm_num : (0 : ℝ) < 768)]
      have ha := mul_le_mul hsb hp3 (abs_nonneg _) hsb0.le
      have hb := mul_le_mul ht25 ha (by positivity) (by norm_num)
      have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ t / 768 by positivity)
      linarith only [hc]
    have h2 : |q * (k - s * prod3 x / 768)| ≤ (q_t * (k_m + sb * p3_m / 768)) * t := by
      rw [abs_mul, abs_of_pos hq0]
      have ha : |k - s * prod3 x / 768| ≤ k_m + sb * p3_m / 768 := by
        refine (abs_sub _ _).trans (add_le_add hk ?_)
        rw [abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 768)]
        have := mul_le_mul hsb hp3 (abs_nonneg _) hsb0.le
        linarith only [this]
      have hb := mul_le_mul hq_le ha (abs_nonneg _) (hq0.le.trans hq_le)
      linarith only [hb]
    refine (abs_add_sub_le _ _ _).trans ?_
    linarith only [h1, h2, heu_le]
  have hdv_b : |dv| ≤ (1 / 25 * sb ^ 2 * p3p_m / 768 + k_m * sb * qL_t + b_m * q_t +
      sb ^ 2 * (p3_m * qL_t + p3p_m * q_t) / 768 + sb ^ 2 * (qL2_t / 2 + B4' * qL_t) / 768) * t := by
    dsimp only [dv]
    have h1 : |-t ^ 2 * s ^ 2 * prod3' x / 768| ≤ (1 / 25 * sb ^ 2 * p3p_m / 768) * t := by
      rw [show -t ^ 2 * s ^ 2 * prod3' x / 768 = -(t ^ 2 * s ^ 2 * prod3' x / 768) by ring,
          abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht0),
          abs_of_nonneg (sq_nonneg s), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
      have ha := mul_le_mul hs2_le hp3p (abs_nonneg _) (sq_nonneg sb)
      have hb := mul_le_mul ht25 ha (by positivity) (by norm_num)
      have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ t / 768 by positivity)
      linarith only [hc]
    have h2 : |q * (k * s * L + b - s ^ 2 * (prod3 x * L - prod3' x) / 768)| ≤
        (k_m * sb * qL_t + b_m * q_t + sb ^ 2 * (p3_m * qL_t + p3p_m * q_t) / 768) * t := by
      rw [abs_mul, abs_of_pos hq0]
      have ha : |k * s * L + b - s ^ 2 * (prod3 x * L - prod3' x) / 768| ≤
          k_m * sb * L + b_m + sb ^ 2 * (p3_m * L + p3p_m) / 768 := by
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hb)) ?_)
        · rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg hL0]
          exact mul_le_mul_of_nonneg_right (mul_le_mul hk hsb hs0.le hk_0) hL0
        · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
          have hc : |prod3 x * L - prod3' x| ≤ p3_m * L + p3p_m := by
            refine (abs_sub _ _).trans (add_le_add ?_ hp3p)
            rw [abs_mul, abs_of_nonneg hL0]; exact mul_le_mul_of_nonneg_right hp3 hL0
          have := mul_le_mul hs2_le hc (abs_nonneg _) (sq_nonneg sb)
          linarith only [this]
      have hb1 := mul_le_mul_of_nonneg_left ha hq0.le
      have hc1 : q * (k_m * sb * L + b_m + sb ^ 2 * (p3_m * L + p3p_m) / 768) =
          (k_m * sb + sb ^ 2 * p3_m / 768) * (q * L) + (b_m + sb ^ 2 * p3p_m / 768) * q := by ring
      have hd1 := mul_le_mul_of_nonneg_left hqL_le (show 0 ≤ k_m * sb + sb ^ 2 * p3_m / 768 by positivity)
      have hd2 := mul_le_mul_of_nonneg_left hq_le (show 0 ≤ b_m + sb ^ 2 * p3p_m / 768 by positivity)
      linarith only [hb1, hc1, hd1, hd2]
    refine (abs_add_sub_le _ _ _).trans ?_
    linarith only [h1, h2, hev_le]
  have hdw_b : |dw| ≤ (1 / 25 * sb ^ 3 * p3pp_m / 768 + k_m * sb ^ 2 * qL2_t +
      2 * b_m * sb * qL_t + 2 * q_t +
      sb ^ 3 * (p3_m * qL2_t + 2 * p3p_m * qL_t + p3pp_m * q_t) / 768 +
      sb ^ 3 * (qL3_t / 3 + B4' * qL2_t + B4'' * qL_t) / 768) * t := by
    dsimp only [dw]
    have h1 : |t ^ 2 * s ^ 3 * prod3'' x / 768| ≤ (1 / 25 * sb ^ 3 * p3pp_m / 768) * t := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht0),
          abs_of_pos (by positivity : 0 < s ^ 3), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
      have ha := mul_le_mul hs3_le hp3pp (abs_nonneg _) (by positivity)
      have hb := mul_le_mul ht25 ha (by positivity) (by norm_num)
      have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ t / 768 by positivity)
      linarith only [hc]
    have h2 : |q * (k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2 -
        s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768)| ≤
        (k_m * sb ^ 2 * qL2_t + 2 * b_m * sb * qL_t + 2 * q_t +
         sb ^ 3 * (p3_m * qL2_t + 2 * p3p_m * qL_t + p3pp_m * q_t) / 768) * t := by
      rw [abs_mul, abs_of_pos hq0]
      have ha : |k * s ^ 2 * L ^ 2 + 2 * b * s * L + 2 -
          s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768| ≤
          k_m * sb ^ 2 * L ^ 2 + 2 * b_m * sb * L + 2 +
          sb ^ 3 * (p3_m * L ^ 2 + 2 * p3p_m * L + p3pp_m) / 768 := by
        refine (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
            (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]))) ?_)
        · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_nonneg (sq_nonneg L)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul hk hs2_le (sq_nonneg s) hk_0) (sq_nonneg L)
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos hs0, abs_of_nonneg hL0]
          have := mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)) hsb hs0.le (by positivity)
          exact mul_le_mul_of_nonneg_right this hL0
        · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < s ^ 3),
              abs_of_pos (by norm_num : (0 : ℝ) < 768)]
          have hc : |prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x| ≤
              p3_m * L ^ 2 + 2 * p3p_m * L + p3pp_m := by
            refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) hp3pp)
            · rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
              exact mul_le_mul_of_nonneg_right hp3 (sq_nonneg L)
            · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hL0]
              nlinarith only [hp3p, hL0]
          have := mul_le_mul hs3_le hc (abs_nonneg _) (by positivity)
          linarith only [this]
      have hb1 := mul_le_mul_of_nonneg_left ha hq0.le
      have hc1 : q * (k_m * sb ^ 2 * L ^ 2 + 2 * b_m * sb * L + 2 +
            sb ^ 3 * (p3_m * L ^ 2 + 2 * p3p_m * L + p3pp_m) / 768) =
          (k_m * sb ^ 2 + sb ^ 3 * p3_m / 768) * (q * L ^ 2) +
          (2 * b_m * sb + 2 * sb ^ 3 * p3p_m / 768) * (q * L) +
          (2 + sb ^ 3 * p3pp_m / 768) * q := by ring
      have hd1 := mul_le_mul_of_nonneg_left hqL2_le (show 0 ≤ k_m * sb ^ 2 + sb ^ 3 * p3_m / 768 by positivity)
      have hd2 := mul_le_mul_of_nonneg_left hqL_le (show 0 ≤ 2 * b_m * sb + 2 * sb ^ 3 * p3p_m / 768 by positivity)
      have hd3 := mul_le_mul_of_nonneg_left hq_le (show 0 ≤ 2 + sb ^ 3 * p3pp_m / 768 by positivity)
      linarith only [hb1, hc1, hd1, hd2, hd3]
    refine (abs_add_sub_le _ _ _).trans ?_
    linarith only [h1, h2, hew_le]
  have hP0 : P0_t * t ≤ s * t / 6 +
      t ^ 2 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 + (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) +
      t ^ 3 * s ^ 5 * (s - 1) / 864 :=
    P0_from_const s t (1 / 25) P0_t (by linarith only [hs3]) (by linarith only [hs4]) ht0 ht25 hP0_c
  have hqr : -((sb ^ 3 / 2304) * qL3_t +
        (-q2_lo + (2 * sb ^ 2 + sb ^ 3 * B4') / 768) * qL2_t + hneg1_c * qL_t) * t ≤
      (2 * du - 4 * dv + dw) -
      t ^ 2 * (2 * s * prod3 (s - 1) + 4 * s ^ 2 * prod3' (s - 1) + s ^ 3 * prod3'' (s - 1)) / 768 := by
    have hlq := lin_q_id s L q
    have hx_eq : s - 1 = x := by dsimp [s]; ring
    rw [hx_eq] at hlq ⊢
    have hdiff : (2 * du - 4 * dv + dw) -
        t ^ 2 * (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 =
        q * ((k * s ^ 2 - s ^ 3 * prod3 x / 768) * L ^ 2 +
             (-4 * k * s + 2 * b * s + (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) * L +
             (2 * k - 4 * b + 2 - (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768)) -
        2 * s * r0 + 4 * s ^ 2 * r1 - s ^ 3 * r2 := by
      dsimp only [du, dv, dw]; linarith only [hlq]
    rw [hdiff]
    have ha : -2 * s * r0 ≥ -q * (2 * sb * L / 768) := by
      have h1 := mul_le_mul hsb hr0 (abs_nonneg _) hsb0.le
      have h2 := (abs_le.mp (show |s * r0| ≤ sb * (q * L / 768) by rw [abs_mul, abs_of_pos hs0]; exact h1)).2
      linarith only [h2]
    have hb : 4 * s ^ 2 * r1 ≥ -q * (4 * sb ^ 2 * (L ^ 2 / 2 + B4' * L) / 768) := by
      have h1 := mul_le_mul hs2_le hr1 (abs_nonneg _) (sq_nonneg sb)
      have h2 := (abs_le.mp (show |s ^ 2 * r1| ≤ sb ^ 2 * (q * (L ^ 2 / 2 + B4' * L) / 768) by
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]; exact h1)).1
      linarith only [h2]
    have hc : -(s ^ 3 * r2) ≥ -q * (sb ^ 3 * (L ^ 3 / 3 + B4' * L ^ 2 + B4'' * L) / 768) := by
      have h1 := mul_le_mul hs3_le hr2 (abs_nonneg _) (by positivity)
      have h2 := (abs_le.mp (show |s ^ 3 * r2| ≤ sb ^ 3 * (q * (L ^ 3 / 3 + B4' * L ^ 2 + B4'' * L) / 768) by
        rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 3)]; exact h1)).2
      linarith only [h2]
    have hq_lo : q * (q2_lo * L ^ 2 + q1_lo * L) ≤
        q * ((k * s ^ 2 - s ^ 3 * prod3 x / 768) * L ^ 2 +
             (-4 * k * s + 2 * b * s + (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) * L +
             (2 * k - 4 * b + 2 - (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768)) := by
      apply mul_le_mul_of_nonneg_left _ hq0.le
      have h1 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg L)
      have h2 := mul_le_mul_of_nonneg_right hq1 hL0
      dsimp only [k, b, s] at h1 h2 ⊢
      linarith only [h1, h2, hq0_ge]
    have hcomb : -((sb ^ 3 / 2304) * (q * L ^ 3) +
        (-q2_lo + (2 * sb ^ 2 + sb ^ 3 * B4') / 768) * (q * L ^ 2) + hneg1_c * (q * L)) ≤
        q * (q2_lo * L ^ 2 + q1_lo * L) - q * (2 * sb * L / 768) -
        q * (4 * sb ^ 2 * (L ^ 2 / 2 + B4' * L) / 768) -
        q * (sb ^ 3 * (L ^ 3 / 3 + B4' * L ^ 2 + B4'' * L) / 768) := by
      have h1 := mul_le_mul_of_nonneg_right hneg1_ge (mul_nonneg hq0.le hL0)
      linarith only [h1]
    have hd3 := mul_le_mul_of_nonneg_left hqL3_le (show 0 ≤ sb ^ 3 / 2304 by positivity)
    have hd2 := mul_le_mul_of_nonneg_left hqL2_le hneg2
    have hd1 := mul_le_mul_of_nonneg_left hqL_le hneg1_0
    linarith only [ha, hb, hc, hq_lo, hcomb, hd3, hd2, hd1]
  exact master_t_pos s t (1 / 25) du dv dw P0_t _ _ _ _ Cu_t Cv_t Cw_t
    (by linarith only [hs3]) (by linarith only [hs4]) ht0 ht25 le_rfl hCu_c hCv_c hCw_c hdu_b hdv_b hdw_b hP0 hqr hnum

-- Shared Strip III sub-strip solver (handles 3a, 3b_ge5, 3b_n4 via master_t_pos!)
set_option maxHeartbeats 800000 in
lemma solve_strip3_sub (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx3 : 3 ≤ x) (hx72 : x ≤ 7 / 2)
    (sb t_max B4 B4' B4'' M2 p3_m p3p_m p3pp_m P0_t Cu_t Cv_t Cw_t
     I0_N2 L3_N2 neg_q_t duq_t dvq_t dwq_t : ℝ)
    (hsb : x + 1 ≤ sb) (ht_le : 1 / ((n : ℝ) + 1) ^ 2 ≤ t_max) (htm : t_max ≤ 1 / 25)
    (hB4 : prod4 x ≤ B4) (hB4' : prod4' x ≤ B4') (hB4'' : prod4'' x ≤ B4'')
    (hquad1 : B4 ^ 2 ≤ 2 * (B4' + 6)) (hquad2 : B4' ^ 2 ≤ M2 * (B4'' + 22)) (hM2 : B4 ≤ M2)
    (hI0 : (∫ u in (1 / ((n : ℝ) + 1))..1, u ^ (x - 4)) ≤ I0_N2 * ((n : ℝ) + 1) ^ 2)
    (hL3 : (Real.log ((n : ℝ) + 1)) ^ 3 / ((n : ℝ) + 1) ^ 2 ≤ L3_N2)
    (hp3 : |prod3 x| ≤ p3_m) (hp3p : |prod3' x| ≤ p3p_m) (hp3pp : |prod3'' x| ≤ p3pp_m)
    (hP0 : P0_t * (1 / ((n : ℝ) + 1) ^ 2) ≤ (x + 1) * (1 / ((n : ℝ) + 1) ^ 2) / 6 +
      (1 / ((n : ℝ) + 1) ^ 2) ^ 2 * ((-1 / 576 : ℝ) * (x + 1) ^ 4 + (-11 / 288 : ℝ) * (x + 1) ^ 3 +
        (83 / 1152 : ℝ) * (x + 1) ^ 2 + (-1 / 64 : ℝ) * (x + 1)) +
      (1 / ((n : ℝ) + 1) ^ 2) ^ 3 * (x + 1) ^ 5 * ((x + 1) - 1) / 864)
    (hCu_c : (x + 1) * (2 * (x + 1) - 1) / 3 ≤ Cu_t)
    (hCv_c : (x + 1) / 3 + t_max * (x + 1) ^ 3 * ((x + 1) - 1) / 36 ≤ Cv_t)
    (hCw_c : (x + 1) * ((x + 1) + 2) / 12 ≤ Cw_t)
    (hduq : let N : ℝ := (n : ℝ) + 1; let s := x + 1; let q := (1 / N) ^ s;
            |q * ((3 - s) * (4 - s) / 12 - s * prod3 x / 768)| ≤ duq_t * (1 / N ^ 2))
    (hdvq : let N : ℝ := (n : ℝ) + 1; let L := Real.log N; let s := x + 1; let q := (1 / N) ^ s;
            |q * ((3 - s) * (4 - s) / 12 * s * L + (1 - s ^ 2 / 12) -
                  s ^ 2 * (prod3 x * L - prod3' x) / 768)| ≤ dvq_t * (1 / N ^ 2))
    (hdwq : let N : ℝ := (n : ℝ) + 1; let L := Real.log N; let s := x + 1; let q := (1 / N) ^ s;
            |q * ((3 - s) * (4 - s) / 12 * s ^ 2 * L ^ 2 + 2 * (1 - s ^ 2 / 12) * s * L + 2 -
                  s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768)| ≤ dwq_t * (1 / N ^ 2))
    (hlq : let N : ℝ := (n : ℝ) + 1; let L := Real.log N; let s := x + 1; let q := (1 / N) ^ s;
           let k := (3 - s) * (4 - s) / 12; let b := 1 - s ^ 2 / 12;
           -neg_q_t * (1 / N ^ 2) ≤
             q * ((k * s ^ 2 - s ^ 3 * prod3 x / 768) * L ^ 2 +
                  (-4 * k * s + 2 * b * s + (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) * L +
                  (2 * k - 4 * b + 2 - (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768)))
    (hnum : let eu_t := sb * B4 * I0_N2 / 768
            let ev_t := sb ^ 2 * (B4' * I0_N2 + L3_N2 / 6) / 768
            let ew_t := sb ^ 3 * (B4'' * I0_N2 + M2 * L3_N2 / 3) / 768
            let neg_qr_t := 2 * eu_t + 4 * ev_t + ew_t + neg_q_t
            let Au_t := t_max * sb * p3_m / 768 + duq_t + eu_t
            let Av_t := t_max * sb ^ 2 * p3p_m / 768 + dvq_t + ev_t
            let Aw_t := t_max * sb ^ 3 * p3pp_m / 768 + dwq_t + ew_t
            neg_qr_t + t_max * (Cu_t * Au_t + Cv_t * Av_t + Cw_t * Aw_t +
              11 / 5 * Av_t ^ 2 + 4 * Au_t * Av_t + 2 * Au_t ^ 2 + 11 / 5 * Au_t * Aw_t +
              2 * t_max * Au_t * Av_t ^ 2 + t_max * Au_t ^ 2 * Aw_t) ≤ P0_t) :
    H2_goal n x := by
  unfold H2_goal
  intro N L s q t r0 r1 r2 u0 v0 eps k b du dv dw
  have hn1 : 1 ≤ n := by omega
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith only [hN5]
  have hs4 : 4 ≤ s := by dsimp [s]; linarith only [hx3]
  have hs92 : s ≤ 9 / 2 := by dsimp [s]; linarith only [hx72]
  have hs0 : 0 < s := by linarith only [hs4]
  have hsb0 : 0 < sb := lt_of_lt_of_le hs0 hsb
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hs2_le : s ^ 2 ≤ sb ^ 2 := by nlinarith only [hs0, hsb]
  have hs3_le : s ^ 3 ≤ sb ^ 3 := by nlinarith only [hs0, hsb, hs2_le]
  have hB4_nn : 0 ≤ B4 := by
    have hp4 : 0 ≤ prod4 x := by
      rw [show prod4 x = (x * (x - 1)) * ((x - 2) * (x - 3)) by dsimp [prod4]; ring]
      exact mul_nonneg (by nlinarith only [hx3]) (by nlinarith only [hx3])
    exact hp4.trans hB4
  have hB4'_nn : 0 ≤ B4' := by
    have : prod4' x ≥ 6 := by
      have : prod4' x - 6 = (x - 3) * (4 * x ^ 2 - 6 * x + 4) := by dsimp [prod4']; ring
      linarith only [this, mul_nonneg (show 0 ≤ x - 3 by linarith only [hx3])
        (show 0 ≤ 4 * x ^ 2 - 6 * x + 4 by nlinarith only [sq_nonneg (2 * x - 3 / 2)])]
    linarith only [this, hB4']
  have hB4''_nn : 0 ≤ B4'' := by
    have : prod4'' x ≥ 22 := by
      have : prod4'' x - 22 = 12 * x * (x - 3) := by dsimp [prod4'']; ring
      linarith only [this, mul_nonneg (show 0 ≤ 12 * x by linarith only [hx3]) (show 0 ≤ x - 3 by linarith only [hx3])]
    linarith only [this, hB4'']
  have hM2_nn : 0 ≤ M2 := hB4_nn.trans hM2
  have ⟨hr0_int, hr1_int, hr2_int⟩ := centered_em_eq n hn1 x (by linarith only [hx3])
  have ⟨hr0_b, hr1_b, hr2_b⟩ := rem_strip3_aux n hn x hx3 hx72 B4 B4' B4'' M2 hB4 hB4' hB4''
    hquad1 hquad2 hM2 (I0_N2 * N ^ 2) hI0
  have htN2 : N ^ 2 * t ^ 2 = t := by dsimp [t]; field_simp [hN0.ne']
  have hL3t : L ^ 3 * t ^ 2 ≤ L3_N2 * t := by
    have : L ^ 3 * t ^ 2 = (L ^ 3 / N ^ 2) * t := by dsimp [t]; field_simp [hN0.ne']
    rw [this]; exact mul_le_mul_of_nonneg_right hL3 ht0.le
  have hr0 : |r0| ≤ (B4 * I0_N2 / 768) * t := by
    have h1 := hr0_int.trans hr0_b
    have h2 : B4 * (I0_N2 * N ^ 2) * t ^ 2 / 768 = (B4 * I0_N2 / 768) * t := by
      calc B4 * (I0_N2 * N ^ 2) * t ^ 2 / 768 = B4 * I0_N2 * (N ^ 2 * t ^ 2) / 768 := by ring
        _ = (B4 * I0_N2 / 768) * t := by rw [htN2]; ring
    linarith only [h1, h2]
  have hr1 : |r1| ≤ ((B4' * I0_N2 + L3_N2 / 6) / 768) * t := by
    have h1 := hr1_int.trans hr1_b
    have h2 : (B4' * (I0_N2 * N ^ 2) + L ^ 3 / 6) * t ^ 2 / 768 =
        (B4' * I0_N2 * (N ^ 2 * t ^ 2) + L ^ 3 * t ^ 2 / 6) / 768 := by ring
    rw [h2, htN2] at h1
    linarith only [h1, hL3t]
  have hr2 : |r2| ≤ ((B4'' * I0_N2 + M2 * L3_N2 / 3) / 768) * t := by
    have h1 := hr2_int.trans hr2_b
    have h2 : (B4'' * (I0_N2 * N ^ 2) + M2 * L ^ 3 / 3) * t ^ 2 / 768 =
        (B4'' * I0_N2 * (N ^ 2 * t ^ 2) + M2 * (L ^ 3 * t ^ 2) / 3) / 768 := by ring
    rw [h2, htN2] at h1
    have h3 := mul_le_mul_of_nonneg_left hL3t hM2_nn
    linarith only [h1, h3]
  have heu_le : |s * r0| ≤ (sb * B4 * I0_N2 / 768) * t := by
    rw [abs_mul, abs_of_pos hs0]
    have := mul_le_mul hsb hr0 (abs_nonneg _) hsb0.le
    linarith only [this]
  have hev_le : |s ^ 2 * r1| ≤ (sb ^ 2 * (B4' * I0_N2 + L3_N2 / 6) / 768) * t := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    have := mul_le_mul hs2_le hr1 (abs_nonneg _) (sq_nonneg sb)
    linarith only [this]
  have hew_le : |s ^ 3 * r2| ≤ (sb ^ 3 * (B4'' * I0_N2 + M2 * L3_N2 / 3) / 768) * t := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 3)]
    have := mul_le_mul hs3_le hr2 (abs_nonneg _) (by positivity)
    linarith only [this]
  have hdu_b : |du| ≤ (t_max * sb * p3_m / 768 + duq_t + sb * B4 * I0_N2 / 768) * t := by
    dsimp only [du]
    have h1 : |t ^ 2 * s * prod3 x / 768| ≤ (t_max * sb * p3_m / 768) * t := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht0), abs_of_pos hs0,
          abs_of_pos (by norm_num : (0 : ℝ) < 768)]
      have ha := mul_le_mul hsb hp3 (abs_nonneg _) hsb0.le
      have hb := mul_le_mul ht_le ha (by positivity) (by linarith only [ht0, ht_le])
      have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ t / 768 by positivity)
      linarith only [hc]
    refine (abs_add_sub_le _ _ _).trans ?_
    linarith only [h1, hduq, heu_le]
  have hdv_b : |dv| ≤ (t_max * sb ^ 2 * p3p_m / 768 + dvq_t +
      sb ^ 2 * (B4' * I0_N2 + L3_N2 / 6) / 768) * t := by
    dsimp only [dv]
    have h1 : |-t ^ 2 * s ^ 2 * prod3' x / 768| ≤ (t_max * sb ^ 2 * p3p_m / 768) * t := by
      rw [show -t ^ 2 * s ^ 2 * prod3' x / 768 = -(t ^ 2 * s ^ 2 * prod3' x / 768) by ring,
          abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht0),
          abs_of_nonneg (sq_nonneg s), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
      have ha := mul_le_mul hs2_le hp3p (abs_nonneg _) (sq_nonneg sb)
      have hb := mul_le_mul ht_le ha (by positivity) (by linarith only [ht0, ht_le])
      have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ t / 768 by positivity)
      linarith only [hc]
    refine (abs_add_sub_le _ _ _).trans ?_
    linarith only [h1, hdvq, hev_le]
  have hdw_b : |dw| ≤ (t_max * sb ^ 3 * p3pp_m / 768 + dwq_t +
      sb ^ 3 * (B4'' * I0_N2 + M2 * L3_N2 / 3) / 768) * t := by
    dsimp only [dw]
    have h1 : |t ^ 2 * s ^ 3 * prod3'' x / 768| ≤ (t_max * sb ^ 3 * p3pp_m / 768) * t := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht0),
          abs_of_pos (by positivity : 0 < s ^ 3), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
      have ha := mul_le_mul hs3_le hp3pp (abs_nonneg _) (by positivity)
      have hb := mul_le_mul ht_le ha (by positivity) (by linarith only [ht0, ht_le])
      have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ t / 768 by positivity)
      linarith only [hc]
    refine (abs_add_sub_le _ _ _).trans ?_
    linarith only [h1, hdwq, hew_le]
  have hqr : -(2 * (sb * B4 * I0_N2 / 768) + 4 * (sb ^ 2 * (B4' * I0_N2 + L3_N2 / 6) / 768) +
        (sb ^ 3 * (B4'' * I0_N2 + M2 * L3_N2 / 3) / 768) + neg_q_t) * t ≤
      (2 * du - 4 * dv + dw) -
      t ^ 2 * (2 * s * prod3 (s - 1) + 4 * s ^ 2 * prod3' (s - 1) + s ^ 3 * prod3'' (s - 1)) / 768 := by
    have hlq_id := lin_q_id s L q
    have hx_eq : s - 1 = x := by dsimp [s]; ring
    rw [hx_eq] at hlq_id ⊢
    have hdiff : (2 * du - 4 * dv + dw) -
        t ^ 2 * (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 =
        q * ((k * s ^ 2 - s ^ 3 * prod3 x / 768) * L ^ 2 +
             (-4 * k * s + 2 * b * s + (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) * L +
             (2 * k - 4 * b + 2 - (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768)) -
        2 * (s * r0) + 4 * (s ^ 2 * r1) - (s ^ 3 * r2) := by
      dsimp only [du, dv, dw]; linarith only [hlq_id]
    rw [hdiff]
    dsimp only [N, L, s, q, t, k, b] at hlq heu_le hev_le hew_le ⊢
    linarith only [hlq, (abs_le.mp heu_le).2, (abs_le.mp hev_le).1, (abs_le.mp hew_le).2]
  exact master_t_pos s t t_max du dv dw P0_t _ _ _ _ Cu_t Cv_t Cw_t
    (by linarith only [hs4]) hs92 ht0 ht_le htm hCu_c hCv_c hCw_c hdu_b hdv_b hdw_b hP0 hqr hnum

-- Helper for strip3 duq/dvq/dwq triangle bounds (used by 3a and 3b_ge5)
lemma strip3_q_tri (x _N L q t sb p3_m p3p_m p3pp_m k_m b_m q_t qL_t qL2_t : ℝ)
    (hx3 : 3 ≤ x) (hsb : x + 1 ≤ sb) (hL0 : 0 ≤ L) (hq0 : 0 < q)
    (hp3 : |prod3 x| ≤ p3_m) (hp3p : |prod3' x| ≤ p3p_m) (hp3pp : |prod3'' x| ≤ p3pp_m)
    (hk : |(3 - (x + 1)) * (4 - (x + 1)) / 12| ≤ k_m) (hb : |1 - (x + 1) ^ 2 / 12| ≤ b_m)
    (hq_le : q ≤ q_t * t) (hqL_le : q * L ≤ qL_t * t) (hqL2_le : q * L ^ 2 ≤ qL2_t * t) :
    let s := x + 1
    |q * ((3 - s) * (4 - s) / 12 - s * prod3 x / 768)| ≤
      (q_t * (k_m + sb * p3_m / 768)) * t ∧
    |q * ((3 - s) * (4 - s) / 12 * s * L + (1 - s ^ 2 / 12) -
          s ^ 2 * (prod3 x * L - prod3' x) / 768)| ≤
      (k_m * sb * qL_t + b_m * q_t + sb ^ 2 * (p3_m * qL_t + p3p_m * q_t) / 768) * t ∧
    |q * ((3 - s) * (4 - s) / 12 * s ^ 2 * L ^ 2 + 2 * (1 - s ^ 2 / 12) * s * L + 2 -
          s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768)| ≤
      (k_m * sb ^ 2 * qL2_t + 2 * b_m * sb * qL_t + 2 * q_t +
       sb ^ 3 * (p3_m * qL2_t + 2 * p3p_m * qL_t + p3pp_m * q_t) / 768) * t := by
  intro s
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hsb0 : 0 < sb := lt_of_lt_of_le hs0 hsb
  have hs2_le : s ^ 2 ≤ sb ^ 2 := by nlinarith only [hs0, hsb]
  have hs3_le : s ^ 3 ≤ sb ^ 3 := by nlinarith only [hs0, hsb, hs2_le]
  have hp3_0 : 0 ≤ p3_m := le_trans (abs_nonneg _) hp3
  have hp3p_0 : 0 ≤ p3p_m := le_trans (abs_nonneg _) hp3p
  have hp3pp_0 : 0 ≤ p3pp_m := le_trans (abs_nonneg _) hp3pp
  have hk_0 : 0 ≤ k_m := le_trans (abs_nonneg _) hk
  have hb_0 : 0 ≤ b_m := le_trans (abs_nonneg _) hb
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hq0]
    have ha : |(3 - s) * (4 - s) / 12 - s * prod3 x / 768| ≤ k_m + sb * p3_m / 768 := by
      refine (abs_sub _ _).trans (add_le_add hk ?_)
      rw [abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 768)]
      have := mul_le_mul hsb hp3 (abs_nonneg _) hsb0.le; linarith only [this]
    have := mul_le_mul hq_le ha (abs_nonneg _) (hq0.le.trans hq_le); linarith only [this]
  · rw [abs_mul, abs_of_pos hq0]
    have ha : |(3 - s) * (4 - s) / 12 * s * L + (1 - s ^ 2 / 12) -
        s ^ 2 * (prod3 x * L - prod3' x) / 768| ≤
        k_m * sb * L + b_m + sb ^ 2 * (p3_m * L + p3p_m) / 768 := by
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hb)) ?_)
      · rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg hL0]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hk hsb hs0.le hk_0) hL0
      · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_pos (by norm_num : (0 : ℝ) < 768)]
        have hc : |prod3 x * L - prod3' x| ≤ p3_m * L + p3p_m := by
          refine (abs_sub _ _).trans (add_le_add ?_ hp3p)
          rw [abs_mul, abs_of_nonneg hL0]; exact mul_le_mul_of_nonneg_right hp3 hL0
        have := mul_le_mul hs2_le hc (abs_nonneg _) (sq_nonneg sb); linarith only [this]
    have hb1 := mul_le_mul_of_nonneg_left ha hq0.le
    have hc1 : q * (k_m * sb * L + b_m + sb ^ 2 * (p3_m * L + p3p_m) / 768) =
        (k_m * sb + sb ^ 2 * p3_m / 768) * (q * L) + (b_m + sb ^ 2 * p3p_m / 768) * q := by ring
    have hd1 := mul_le_mul_of_nonneg_left hqL_le (show 0 ≤ k_m * sb + sb ^ 2 * p3_m / 768 by positivity)
    have hd2 := mul_le_mul_of_nonneg_left hq_le (show 0 ≤ b_m + sb ^ 2 * p3p_m / 768 by positivity)
    linarith only [hb1, hc1, hd1, hd2]
  · rw [abs_mul, abs_of_pos hq0]
    have ha : |(3 - s) * (4 - s) / 12 * s ^ 2 * L ^ 2 + 2 * (1 - s ^ 2 / 12) * s * L + 2 -
        s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768| ≤
        k_m * sb ^ 2 * L ^ 2 + 2 * b_m * sb * L + 2 +
        sb ^ 3 * (p3_m * L ^ 2 + 2 * p3p_m * L + p3pp_m) / 768 := by
      refine (abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
          (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]))) ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_nonneg (sq_nonneg L)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hk hs2_le (sq_nonneg s) hk_0) (sq_nonneg L)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hs0, abs_of_nonneg hL0]
        have := mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)) hsb hs0.le (by positivity)
        exact mul_le_mul_of_nonneg_right this hL0
      · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < s ^ 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 768)]
        have hc : |prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x| ≤
            p3_m * L ^ 2 + 2 * p3p_m * L + p3pp_m := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) hp3pp)
          · rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
            exact mul_le_mul_of_nonneg_right hp3 (sq_nonneg L)
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hL0]
            nlinarith only [hp3p, hL0]
        have := mul_le_mul hs3_le hc (abs_nonneg _) (by positivity); linarith only [this]
    have hb1 := mul_le_mul_of_nonneg_left ha hq0.le
    have hc1 : q * (k_m * sb ^ 2 * L ^ 2 + 2 * b_m * sb * L + 2 +
          sb ^ 3 * (p3_m * L ^ 2 + 2 * p3p_m * L + p3pp_m) / 768) =
        (k_m * sb ^ 2 + sb ^ 3 * p3_m / 768) * (q * L ^ 2) +
        (2 * b_m * sb + 2 * sb ^ 3 * p3p_m / 768) * (q * L) +
        (2 + sb ^ 3 * p3pp_m / 768) * q := by ring
    have hd1 := mul_le_mul_of_nonneg_left hqL2_le (show 0 ≤ k_m * sb ^ 2 + sb ^ 3 * p3_m / 768 by positivity)
    have hd2 := mul_le_mul_of_nonneg_left hqL_le (show 0 ≤ 2 * b_m * sb + 2 * sb ^ 3 * p3p_m / 768 by positivity)
    have hd3 := mul_le_mul_of_nonneg_left hq_le (show 0 ≤ 2 + sb ^ 3 * p3pp_m / 768 by positivity)
    linarith only [hb1, hc1, hd1, hd2, hd3]

-- Helper: (1/N)^s <= c * (1/N)^e when s >= e and c = 1, or N^(-a) <= r
lemma q_le_pow (N s e : ℝ) (hN : 1 ≤ N) (hse : e ≤ s) :
    (1 / N) ^ s ≤ (1 / N) ^ e :=
  Real.rpow_le_rpow_of_exponent_ge (div_pos zero_lt_one (by linarith))
    ((div_le_one (by linarith)).mpr hN) hse

lemma inv_N_rpow_half (N : ℝ) (hN : 5 ≤ N) : (1 / N) ^ (1 / 2 : ℝ) ≤ 5 / 11 := by
  have hN0 : 0 < N := by linarith
  have h1 : (1 / N) ^ (1 / 2 : ℝ) ≤ (1 / 5 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN) (by norm_num)
  have h2 : (1 / 5 : ℝ) ^ (1 / 2 : ℝ) ≤ 5 / 11 := by
    have ha : (5 / 11 : ℝ) = ((5 / 11 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 11)]; norm_num
    rw [ha]
    apply Real.rpow_le_rpow (by norm_num) _ (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  exact h1.trans h2

lemma inv_N_rpow_34 (N : ℝ) (hN : 5 ≤ N) : (1 / N) ^ (3 / 4 : ℝ) ≤ 3 / 10 := by
  have hN0 : 0 < N := by linarith
  have h1 : (1 / N) ^ (3 / 4 : ℝ) ≤ (1 / 5 : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN) (by norm_num)
  have h2 : (1 / 5 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 / 10 := by
    have ha : (3 / 10 : ℝ) = ((3 / 10 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 10)]; norm_num
    have hb : (1 / 5 : ℝ) ^ (3 / 4 : ℝ) = ((1 / 5 : ℝ) ^ (3 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]; norm_num
    rw [ha, hb]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]; norm_num
  exact h1.trans h2

lemma inv_N_rpow_14_six (N : ℝ) (hN : 6 ≤ N) : (1 / N) ^ (1 / 4 : ℝ) ≤ 2 / 3 := by
  have h1 : (1 / N) ^ (1 / 4 : ℝ) ≤ (1 / 6 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN) (by norm_num)
  have h2 : (1 / 6 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 / 3 := by
    have ha : (2 / 3 : ℝ) = ((2 / 3 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
    rw [ha]
    apply Real.rpow_le_rpow (by norm_num) _ (by norm_num)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  exact h1.trans h2

lemma inv_five_rpow_14 : (1 / 5 : ℝ) ^ (1 / 4 : ℝ) ≤ 7 / 10 := by
  have ha : (7 / 10 : ℝ) = ((7 / 10 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 10)]; norm_num
  rw [ha]
  apply Real.rpow_le_rpow (by norm_num) _ (by norm_num)
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

-- Case 2a: 2 <= x <= 5/2, n >= 4
lemma solve_2a (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx2 : 2 ≤ x) (hx52 : x ≤ 5 / 2) :
    H2_goal n x := by
  let N : ℝ := (n : ℝ) + 1
  let s : ℝ := x + 1
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hs3 : 3 ≤ s := by dsimp [s]; linarith
  have hs72 : s ≤ 7 / 2 := by dsimp [s]; linarith
  have hx2' : 0 ≤ x - 2 := by linarith
  have hx52' : 0 ≤ 5 / 2 - x := by linarith
  have hs3' : 0 ≤ s - 3 := by linarith
  have hs72' : 0 ≤ 7 / 2 - s := by linarith
  have ⟨hLN, hL2N, hL3N, _, _, _⟩ := exp5_bounds_5 N hN5
  have hq3 : (1 / N) ^ s ≤ (1 / N) * (1 / N ^ 2) := by
    have h1 := q_le_pow N s 3 (by linarith) hs3
    have h2 : (1 / N) ^ (3 : ℝ) = (1 / N) * (1 / N ^ 2) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    linarith only [h1, h2]
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  refine solve_strip2_sub n hn x hx2 (by linarith)
    (7 / 2) (9 / 4) 7 (15 / 8) (35 / 4) 9 (1 / 48) (1 / 4)
    (-37 / 100) (9 / 10) (19 / 40) 7 (3 / 2) (13 / 8)
    (1 / 5) (1 / 3) (14 / 25) (8 / 5) hs72 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_le]
    have hhi : 9 / 4 - prod4' x = (34:ℝ) * ((5/2:ℝ) - x)^3 + (110:ℝ) * (x - (2:ℝ)) * ((5/2:ℝ) - x)^2 + (106:ℝ) * (x - (2:ℝ))^2 * ((5/2:ℝ) - x) + (26:ℝ) * (x - (2:ℝ))^3 := by dsimp [prod4']; ring
    have hlo : prod4' x - (-9 / 4) = (4:ℝ) * ((5/2:ℝ) - x)^4 + (24:ℝ) * (x - (2:ℝ))^3 * ((5/2:ℝ) - x) + (20:ℝ) * (x - (2:ℝ))^4 := by dsimp [prod4']; ring
    constructor <;> linarith only [show 0 ≤ 9 / 4 - prod4' x by rw [hhi]; positivity,
                                   show 0 ≤ prod4' x - (-9 / 4) by rw [hlo]; positivity]
  · rw [abs_le]; have : prod4'' x = 12 * x ^ 2 - 36 * x + 22 := by dsimp [prod4'']; ring
    rw [this]; constructor <;> nlinarith only [hx2, hx52]
  · exact prod3_abs_le x 2 (5 / 2) (15 / 8) le_rfl hx2 hx52 (by norm_num)
  · rw [abs_of_nonneg (by dsimp [prod3']; nlinarith only [hx2])]; dsimp [prod3']; nlinarith only [hx2, hx52]
  · rw [abs_of_nonneg (by dsimp [prod3'']; linarith)]; dsimp [prod3'']; linarith
  · rw [abs_le]; constructor <;> nlinarith only [hs3, hs72, sq_nonneg (s - 7 / 2)]
  · rw [abs_le]; constructor <;> nlinarith only [hs3, hs72]
  · have h : (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-37 / 100) = (592/25:ℝ) * ((7/2:ℝ) - s)^6 + (11583/100:ℝ) * (s - (3:ℝ)) * ((7/2:ℝ) - s)^5 + (18011/80:ℝ) * (s - (3:ℝ))^2 * ((7/2:ℝ) - s)^4 + (52289/240:ℝ) * (s - (3:ℝ))^3 * ((7/2:ℝ) - s)^3 + (25423/240:ℝ) * (s - (3:ℝ))^4 * ((7/2:ℝ) - s)^2 + (52067/2400:ℝ) * (s - (3:ℝ))^5 * ((7/2:ℝ) - s) + (12431/19200:ℝ) * (s - (3:ℝ))^6 := by
      dsimp [prod3, s]; ring
    linarith only [show 0 ≤ (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-37 / 100) by rw [h]; positivity]
  · have h : -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
        (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - 9 / 10 = (237/10:ℝ) * ((7/2:ℝ) - s)^5 + (105:ℝ) * (s - (3:ℝ)) * ((7/2:ℝ) - s)^4 + (8291/48:ℝ) * (s - (3:ℝ))^2 * ((7/2:ℝ) - s)^3 + (4007/32:ℝ) * (s - (3:ℝ))^3 * ((7/2:ℝ) - s)^2 + (2177/64:ℝ) * (s - (3:ℝ))^4 * ((7/2:ℝ) - s) + (153/640:ℝ) * (s - (3:ℝ))^5 := by
      dsimp [prod3, prod3', s]; ring
    linarith only [show 0 ≤ -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
        (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - 9 / 10 by rw [h]; positivity]
  · have h : 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
        (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 2 / 3 = (11/24:ℝ) * ((7/2:ℝ) - s)^4 + (41/4:ℝ) * (s - (3:ℝ)) * ((7/2:ℝ) - s)^3 + (877/32:ℝ) * (s - (3:ℝ))^2 * ((7/2:ℝ) - s)^2 + (611/24:ℝ) * (s - (3:ℝ))^3 * ((7/2:ℝ) - s) + (1501/192:ℝ) * (s - (3:ℝ))^4 := by
      dsimp [prod3, prod3', prod3'', s]; ring
    linarith only [show 0 ≤ 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
        (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 2 / 3 by rw [h]; positivity]
  · have h : s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) - 19 / 40 = (7/200:ℝ) * ((7/2:ℝ) - s)^4 + (73/60:ℝ) * (s - (3:ℝ)) * ((7/2:ℝ) - s)^3 + (24347/7200:ℝ) * (s - (3:ℝ))^2 * ((7/2:ℝ) - s)^2 + (1949/600:ℝ) * (s - (3:ℝ))^3 * ((7/2:ℝ) - s) + (15097/14400:ℝ) * (s - (3:ℝ))^4 := by ring
    linarith only [show 0 ≤ s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) - 19 / 40 by rw [h]; positivity]
  · nlinarith only [hs3, hs72]
  · have : s ^ 3 ≤ (7 / 2) ^ 3 := pow3_le s (7 / 2) (by linarith only [hs3]) hs72
    nlinarith only [hs3, hs72, this]
  · nlinarith only [hs3, hs72]
  · calc (1 / N) ^ s ≤ (1 / N) * (1 / N ^ 2) := hq3
      _ ≤ (1 / 5) * (1 / N ^ 2) := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN5) (by positivity)
  · calc (1 / N) ^ s * Real.log N ≤ (1 / N) * (1 / N ^ 2) * Real.log N := mul_le_mul_of_nonneg_right hq3 hL0
      _ = (Real.log N / N) * (1 / N ^ 2) := by ring
      _ ≤ 1 / 3 * (1 / N ^ 2) := mul_le_mul_of_nonneg_right hLN (by positivity)
  · calc (1 / N) ^ s * Real.log N ^ 2 ≤ (1 / N) * (1 / N ^ 2) * Real.log N ^ 2 :=
          mul_le_mul_of_nonneg_right hq3 (sq_nonneg _)
      _ = (Real.log N ^ 2 / N) * (1 / N ^ 2) := by ring
      _ ≤ 14 / 25 * (1 / N ^ 2) := mul_le_mul_of_nonneg_right hL2N (by positivity)
  · calc (1 / N) ^ s * Real.log N ^ 3 ≤ (1 / N) * (1 / N ^ 2) * Real.log N ^ 3 :=
          mul_le_mul_of_nonneg_right hq3 (by positivity)
      _ = (Real.log N ^ 3 / N) * (1 / N ^ 2) := by ring
      _ ≤ 8 / 5 * (1 / N ^ 2) := mul_le_mul_of_nonneg_right hL3N (by positivity)

-- Case 2b1: 5/2 <= x <= 11/4, n >= 4
lemma solve_2b1 (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx52 : 5 / 2 ≤ x) (hx114 : x ≤ 11 / 4) :
    H2_goal n x := by
  let N : ℝ := (n : ℝ) + 1
  let s : ℝ := x + 1
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hs72 : 7 / 2 ≤ s := by dsimp [s]; linarith
  have hs154 : s ≤ 15 / 4 := by dsimp [s]; linarith
  have hx52' : 0 ≤ x - 5 / 2 := by linarith
  have hx114' : 0 ≤ 11 / 4 - x := by linarith
  have hs72' : 0 ≤ s - 7 / 2 := by linarith
  have hs154' : 0 ≤ 15 / 4 - s := by linarith
  have ⟨hLN, hL2N, hL3N, _, _, _⟩ := exp5_bounds_5 N hN5
  have hq35 : (1 / N) ^ s ≤ (5 / 11) * (1 / N) * (1 / N ^ 2) := by
    have h1 := q_le_pow N s (7 / 2) (by linarith) hs72
    have h2 : (1 / N) ^ (7 / 2 : ℝ) = (1 / N) ^ (1 / 2 : ℝ) * ((1 / N) * (1 / N ^ 2)) := by
      rw [show (7 / 2 : ℝ) = (1 / 2 : ℝ) + (3 : ℝ) by norm_num, Real.rpow_add (div_pos zero_lt_one hN0),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have h3 := inv_N_rpow_half N hN5
    rw [h2] at h1
    have h4 := h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    linarith only [h4]
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  refine solve_strip2_sub n hn x (by linarith) (by linarith)
    (15 / 4) 2 14 4 11 (21 / 2) (1 / 48) (3 / 16)
    (-47 / 100) (33 / 100) (27 / 50) 9 (3 / 2) 2
    (1 / 11) (5 / 33) (14 / 55) (8 / 11) hs154 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) (4 / 5) (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_le]
    have hhi : 2 - prod4' x = (192:ℝ) * ((11/4:ℝ) - x)^3 + (464:ℝ) * (x - (5/2:ℝ)) * ((11/4:ℝ) - x)^2 + (304:ℝ) * (x - (5/2:ℝ))^2 * ((11/4:ℝ) - x) + (28:ℝ) * (x - (5/2:ℝ))^3 := by dsimp [prod4']; ring
    have hlo : prod4' x - (-2) = (64:ℝ) * ((11/4:ℝ) - x)^3 + (304:ℝ) * (x - (5/2:ℝ)) * ((11/4:ℝ) - x)^2 + (464:ℝ) * (x - (5/2:ℝ))^2 * ((11/4:ℝ) - x) + (228:ℝ) * (x - (5/2:ℝ))^3 := by dsimp [prod4']; ring
    constructor <;> linarith only [show 0 ≤ 2 - prod4' x by rw [hhi]; positivity,
                                   show 0 ≤ prod4' x - (-2) by rw [hlo]; positivity]
  · rw [abs_le]; have : prod4'' x = 12 * x ^ 2 - 36 * x + 22 := by dsimp [prod4'']; ring
    rw [this]; constructor <;> nlinarith only [hx52, hx114]
  · exact prod3_abs_le x (5 / 2) (11 / 4) 4 (by norm_num) hx52 hx114 (by norm_num)
  · rw [abs_of_nonneg (by dsimp [prod3']; nlinarith only [hx52])]; dsimp [prod3']; nlinarith only [hx52, hx114]
  · rw [abs_of_nonneg (by dsimp [prod3'']; linarith)]; dsimp [prod3'']; linarith
  · rw [abs_le]; constructor <;> nlinarith only [hs72, hs154, sq_nonneg (s - 7 / 2)]
  · rw [abs_le]; constructor <;> nlinarith only [hs72, hs154]
  · have h : (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-47 / 100) = (135311/300:ℝ) * ((15/4:ℝ) - s)^6 + (640891/300:ℝ) * (s - (7/2:ℝ)) * ((15/4:ℝ) - s)^5 + (967357/240:ℝ) * (s - (7/2:ℝ))^2 * ((15/4:ℝ) - s)^4 + (455413/120:ℝ) * (s - (7/2:ℝ))^3 * ((15/4:ℝ) - s)^3 + (575471/320:ℝ) * (s - (7/2:ℝ))^4 * ((15/4:ℝ) - s)^2 + (573777/1600:ℝ) * (s - (7/2:ℝ))^5 * ((15/4:ℝ) - s) + (63893/6400:ℝ) * (s - (7/2:ℝ))^6 := by
      dsimp [prod3, s]; ring
    linarith only [show 0 ≤ (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-47 / 100) by rw [h]; positivity]
  · have h : -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
        (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - 33 / 100 = (59133/100:ℝ) * ((15/4:ℝ) - s)^5 + (97261/40:ℝ) * (s - (7/2:ℝ)) * ((15/4:ℝ) - s)^4 + (149807/40:ℝ) * (s - (7/2:ℝ))^2 * ((15/4:ℝ) - s)^3 + (615497/240:ℝ) * (s - (7/2:ℝ))^3 * ((15/4:ℝ) - s)^2 + (212393/320:ℝ) * (s - (7/2:ℝ))^4 * ((15/4:ℝ) - s) + (13281/3200:ℝ) * (s - (7/2:ℝ))^5 := by
      dsimp [prod3, prod3', s]; ring
    linarith only [show 0 ≤ -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
        (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - 33 / 100 by rw [h]; positivity]
  · have h : 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
        (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 11 / 10 = (283/20:ℝ) * ((15/4:ℝ) - s)^4 + (1031/10:ℝ) * (s - (7/2:ℝ)) * ((15/4:ℝ) - s)^3 + (4323/20:ℝ) * (s - (7/2:ℝ))^2 * ((15/4:ℝ) - s)^2 + (10711/60:ℝ) * (s - (7/2:ℝ))^3 * ((15/4:ℝ) - s) + (16413/320:ℝ) * (s - (7/2:ℝ))^4 := by
      dsimp [prod3, prod3', prod3'', s]; ring
    linarith only [show 0 ≤ 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
        (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 11 / 10 by rw [h]; positivity]
  · have h : s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) - 27 / 50 = (121/900:ℝ) * ((15/4:ℝ) - s)^4 + (81/10:ℝ) * (s - (7/2:ℝ)) * ((15/4:ℝ) - s)^3 + (20881/900:ℝ) * (s - (7/2:ℝ))^2 * ((15/4:ℝ) - s)^2 + (2263/100:ℝ) * (s - (7/2:ℝ))^3 * ((15/4:ℝ) - s) + (11831/1600:ℝ) * (s - (7/2:ℝ))^4 := by ring
    linarith only [show 0 ≤ s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) - 27 / 50 by rw [h]; positivity]
  · nlinarith only [hs72, hs154]
  · have : s ^ 3 ≤ (15 / 4) ^ 3 := pow3_le s (15 / 4) (by linarith only [hs72]) hs154
    nlinarith only [hs72, hs154, this]
  · nlinarith only [hs72, hs154]
  · calc (1 / N) ^ s ≤ 5 / 11 * (1 / N) * (1 / N ^ 2) := hq35
      _ ≤ 5 / 11 * (1 / 5) * (1 / N ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN5) (by norm_num))
          (by positivity)
      _ = 1 / 11 * (1 / N ^ 2) := by ring
  · calc (1 / N) ^ s * Real.log N ≤ 5 / 11 * (1 / N) * (1 / N ^ 2) * Real.log N :=
          mul_le_mul_of_nonneg_right hq35 hL0
      _ = 5 / 11 * (Real.log N / N) * (1 / N ^ 2) := by ring
      _ ≤ 5 / 11 * (1 / 3) * (1 / N ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLN (by norm_num)) (by positivity)
      _ = 5 / 33 * (1 / N ^ 2) := by ring
  · calc (1 / N) ^ s * Real.log N ^ 2 ≤ 5 / 11 * (1 / N) * (1 / N ^ 2) * Real.log N ^ 2 :=
          mul_le_mul_of_nonneg_right hq35 (sq_nonneg _)
      _ = 5 / 11 * (Real.log N ^ 2 / N) * (1 / N ^ 2) := by ring
      _ ≤ 5 / 11 * (14 / 25) * (1 / N ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL2N (by norm_num)) (by positivity)
      _ = 14 / 55 * (1 / N ^ 2) := by ring
  · calc (1 / N) ^ s * Real.log N ^ 3 ≤ 5 / 11 * (1 / N) * (1 / N ^ 2) * Real.log N ^ 3 :=
          mul_le_mul_of_nonneg_right hq35 (by positivity)
      _ = 5 / 11 * (Real.log N ^ 3 / N) * (1 / N ^ 2) := by ring
      _ ≤ 5 / 11 * (8 / 5) * (1 / N ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL3N (by norm_num)) (by positivity)
      _ = 8 / 11 * (1 / N ^ 2) := by ring

-- Case 2b2: 11/4 <= x <= 3, n >= 4
lemma solve_2b2 (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx114 : 11 / 4 ≤ x) (hx3 : x ≤ 3) :
    H2_goal n x := by
  let N : ℝ := (n : ℝ) + 1
  let s : ℝ := x + 1
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hs154 : 15 / 4 ≤ s := by dsimp [s]; linarith
  have hs4 : s ≤ 4 := by dsimp [s]; linarith
  have hx114' : 0 ≤ x - 11 / 4 := by linarith
  have hx3' : 0 ≤ 3 - x := by linarith
  have hs154' : 0 ≤ s - 15 / 4 := by linarith
  have hs4' : 0 ≤ 4 - s := by linarith
  have ⟨hLN, hL2N, hL3N, _, _, _⟩ := exp5_bounds_5 N hN5
  have hq375 : (1 / N) ^ s ≤ (3 / 10) * (1 / N) * (1 / N ^ 2) := by
    have h1 := q_le_pow N s (15 / 4) (by linarith) hs154
    have h2 : (1 / N) ^ (15 / 4 : ℝ) = (1 / N) ^ (3 / 4 : ℝ) * ((1 / N) * (1 / N ^ 2)) := by
      rw [show (15 / 4 : ℝ) = (3 / 4 : ℝ) + (3 : ℝ) by norm_num, Real.rpow_add (div_pos zero_lt_one hN0),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have h3 := inv_N_rpow_34 N hN5
    rw [h2] at h1
    have h4 := h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    linarith only [h4]
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  refine solve_strip2_sub n hn x (by linarith) hx3
    4 6 22 6 11 12 (1 / 48) (1 / 3)
    (-51 / 100) (-7 / 20) (568 / 1000) 10 (8 / 5) 2
    (3 / 50) (1 / 10) (21 / 125) (12 / 25) hs4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) (7 / 20 + (2 * 4 + 4 * 4 ^ 2 * 6 + 4 ^ 3 * 22) / 768) (by norm_num) (by norm_num) (by norm_num)
  · rw [abs_le]
    have hhi : 6 - prod4' x = (284:ℝ) * ((3:ℝ) - x)^3 + (632:ℝ) * (x - (11/4:ℝ)) * ((3:ℝ) - x)^2 + (352:ℝ) * (x - (11/4:ℝ))^2 * ((3:ℝ) - x) := by dsimp [prod4']; ring
    have hlo : prod4' x - (-6) = (484:ℝ) * ((3:ℝ) - x)^3 + (1672:ℝ) * (x - (11/4:ℝ)) * ((3:ℝ) - x)^2 + (1952:ℝ) * (x - (11/4:ℝ))^2 * ((3:ℝ) - x) + (768:ℝ) * (x - (11/4:ℝ))^3 := by dsimp [prod4']; ring
    constructor <;> linarith only [show 0 ≤ 6 - prod4' x by rw [hhi]; positivity,
                                   show 0 ≤ prod4' x - (-6) by rw [hlo]; positivity]
  · rw [abs_le]; have : prod4'' x = 12 * x ^ 2 - 36 * x + 22 := by dsimp [prod4'']; ring
    rw [this]; constructor <;> nlinarith only [hx114, hx3]
  · exact prod3_abs_le x (11 / 4) 3 6 (by norm_num) hx114 hx3 (by norm_num)
  · rw [abs_of_nonneg (by dsimp [prod3']; nlinarith only [hx114])]; dsimp [prod3']; nlinarith only [hx114, hx3]
  · rw [abs_of_nonneg (by dsimp [prod3'']; linarith)]; dsimp [prod3'']; linarith
  · rw [abs_le]; constructor <;> nlinarith only [hs154, hs4, sq_nonneg (s - 7 / 2)]
  · rw [abs_le]; constructor <;> nlinarith only [hs154, hs4]
  · have h : (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-51 / 100) = (1112469/6400:ℝ) * ((4:ℝ) - s)^6 + (595383/800:ℝ) * (s - (15/4:ℝ)) * ((4:ℝ) - s)^5 + (101507/80:ℝ) * (s - (15/4:ℝ))^2 * ((4:ℝ) - s)^4 + (33641/30:ℝ) * (s - (15/4:ℝ))^3 * ((4:ℝ) - s)^3 + (8776/15:ℝ) * (s - (15/4:ℝ))^4 * ((4:ℝ) - s)^2 + (15232/75:ℝ) * (s - (15/4:ℝ))^5 * ((4:ℝ) - s) + (1024/25:ℝ) * (s - (15/4:ℝ))^6 := by
      dsimp [prod3, s]; ring
    linarith only [show 0 ≤ (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-51 / 100) by rw [h]; positivity]
  · have h : -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
        (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - (-7 / 20) = (448301/640:ℝ) * ((4:ℝ) - s)^5 + (22875/8:ℝ) * (s - (15/4:ℝ)) * ((4:ℝ) - s)^4 + (105215/24:ℝ) * (s - (15/4:ℝ))^2 * ((4:ℝ) - s)^3 + (3008:ℝ) * (s - (15/4:ℝ))^3 * ((4:ℝ) - s)^2 + (800:ℝ) * (s - (15/4:ℝ))^4 * ((4:ℝ) - s) + (256/15:ℝ) * (s - (15/4:ℝ))^5 := by
      dsimp [prod3, prod3', s]; ring
    linarith only [show 0 ≤ -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
        (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - (-7 / 20) by rw [h]; positivity]
  · have h : 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
        (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 6 / 5 = (8221/320:ℝ) * ((4:ℝ) - s)^4 + (15529/120:ℝ) * (s - (15/4:ℝ)) * ((4:ℝ) - s)^3 + (8897/40:ℝ) * (s - (15/4:ℝ))^2 * ((4:ℝ) - s)^2 + (791/5:ℝ) * (s - (15/4:ℝ))^3 * ((4:ℝ) - s) + (592/15:ℝ) * (s - (15/4:ℝ))^4 := by
      dsimp [prod3, prod3', prod3'', s]; ring
    linarith only [show 0 ≤ 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
        (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 6 / 5 by rw [h]; positivity]
  · have h : s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) - 568 / 1000 = (1811/8000:ℝ) * ((4:ℝ) - s)^4 + (7853/1000:ℝ) * (s - (15/4:ℝ)) * ((4:ℝ) - s)^3 + (196903/9000:ℝ) * (s - (15/4:ℝ))^2 * ((4:ℝ) - s)^2 + (23729/1125:ℝ) * (s - (15/4:ℝ))^3 * ((4:ℝ) - s) + (7696/1125:ℝ) * (s - (15/4:ℝ))^4 := by ring
    linarith only [show 0 ≤ s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) - 568 / 1000 by rw [h]; positivity]
  · nlinarith only [hs154, hs4]
  · have : s ^ 3 ≤ 64 := by
      have := pow3_le s 4 (by linarith only [hs154]) hs4; linarith only [this]
    nlinarith only [hs154, hs4, this]
  · nlinarith only [hs154, hs4]
  · calc (1 / N) ^ s ≤ 3 / 10 * (1 / N) * (1 / N ^ 2) := hq375
      _ ≤ 3 / 10 * (1 / 5) * (1 / N ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN5) (by norm_num))
          (by positivity)
      _ = 3 / 50 * (1 / N ^ 2) := by ring
  · calc (1 / N) ^ s * Real.log N ≤ 3 / 10 * (1 / N) * (1 / N ^ 2) * Real.log N :=
          mul_le_mul_of_nonneg_right hq375 hL0
      _ = 3 / 10 * (Real.log N / N) * (1 / N ^ 2) := by ring
      _ ≤ 3 / 10 * (1 / 3) * (1 / N ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLN (by norm_num)) (by positivity)
      _ = 1 / 10 * (1 / N ^ 2) := by ring
  · calc (1 / N) ^ s * Real.log N ^ 2 ≤ 3 / 10 * (1 / N) * (1 / N ^ 2) * Real.log N ^ 2 :=
          mul_le_mul_of_nonneg_right hq375 (sq_nonneg _)
      _ = 3 / 10 * (Real.log N ^ 2 / N) * (1 / N ^ 2) := by ring
      _ ≤ 3 / 10 * (14 / 25) * (1 / N ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL2N (by norm_num)) (by positivity)
      _ = 21 / 125 * (1 / N ^ 2) := by ring
  · calc (1 / N) ^ s * Real.log N ^ 3 ≤ 3 / 10 * (1 / N) * (1 / N ^ 2) * Real.log N ^ 3 :=
          mul_le_mul_of_nonneg_right hq375 (by positivity)
      _ = 3 / 10 * (Real.log N ^ 3 / N) * (1 / N ^ 2) := by ring
      _ ≤ 3 / 10 * (8 / 5) * (1 / N ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL3N (by norm_num)) (by positivity)
      _ = 12 / 25 * (1 / N ^ 2) := by ring

lemma integral_rpow_le_log (x N : ℝ) (hN : 1 ≤ N) (hx3 : 3 ≤ x) :
    (∫ u in (1 / N)..1, u ^ (x - 4)) ≤ Real.log N := by
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < 1 / N := div_pos zero_lt_one hN0
  have hr1 : 1 / N ≤ 1 := (div_le_one hN0).mpr hN
  have hi_l : IntervalIntegrable (fun u : ℝ => u ^ (x - 4)) volume (1 / N) 1 :=
    (ContinuousOn.rpow_const continuousOn_id
      (fun u hu => Or.inl (lt_of_lt_of_le hr0 hu.1).ne')).intervalIntegrable_of_Icc hr1
  have hi_r : IntervalIntegrable (fun u : ℝ => (-Real.log u) ^ 0 / u) volume (1 / N) 1 :=
    (continuousOn_const.div continuousOn_id
      (fun u hu => (lt_of_lt_of_le hr0 hu.1).ne')).intervalIntegrable_of_Icc hr1
  have h1 : (∫ u in (1 / N)..1, u ^ (x - 4)) ≤ ∫ u in (1 / N)..1, (-Real.log u) ^ 0 / u := by
    apply intervalIntegral.integral_mono_on hr1 hi_l hi_r
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hr0 hu.1
    rw [pow_zero, show x - 4 = (x - 3) + (-1 : ℝ) by ring, Real.rpow_add hu0,
        Real.rpow_neg_one, one_div]
    have : u ^ (x - 3) ≤ 1 := Real.rpow_le_one hu0.le hu.2 (by linarith)
    nlinarith only [this, inv_pos.mpr hu0]
  exact h1.trans (by rw [integral_log_pow_div N hN 0]; norm_num)

-- Case 3a: 3 <= x <= 13/4, n >= 4
lemma solve_3a (n : ℕ) (hn : 4 ≤ n) (x : ℝ) (hx3 : 3 ≤ x) (hx134 : x ≤ 13 / 4) :
    H2_goal n x := by
  let N : ℝ := (n : ℝ) + 1
  let L : ℝ := Real.log N
  let s : ℝ := x + 1
  let q : ℝ := (1 / N) ^ s
  let t : ℝ := 1 / N ^ 2
  have hN5 : (5 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 5 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hs4 : 4 ≤ s := by dsimp [s]; linarith
  have hs174 : s ≤ 17 / 4 := by dsimp [s]; linarith
  have hx3' : 0 ≤ x - 3 := by linarith
  have hx134' : 0 ≤ 13 / 4 - x := by linarith
  have hs4' : 0 ≤ s - 4 := by linarith
  have hs174' : 0 ≤ 17 / 4 - s := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (div_pos zero_lt_one hN0) s
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht25 : t ≤ 1 / 25 := by
    dsimp [t]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have ⟨_, _, _, hLN2, hL2N2, hL3N2⟩ := exp5_bounds_5 N hN5
  have hq4 : q ≤ t ^ 2 := by
    have h1 := q_le_pow N s 4 (by linarith) hs4
    have h2 : (1 / N) ^ (4 : ℝ) = t ^ 2 := by
      dsimp [t]; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    linarith only [h1, h2]
  have hqt : q ≤ 1 / 25 * t := by nlinarith only [hq4, ht0, ht25]
  have hqLt : q * L ≤ 67 / 1000 * t := by
    calc q * L ≤ t ^ 2 * L := mul_le_mul_of_nonneg_right hq4 hL0
      _ = (L / N ^ 2) * t := by dsimp [t]; ring
      _ ≤ 67 / 1000 * t := mul_le_mul_of_nonneg_right hLN2 ht0.le
  have hqL2t : q * L ^ 2 ≤ 11 / 100 * t := by
    calc q * L ^ 2 ≤ t ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hq4 (sq_nonneg _)
      _ = (L ^ 2 / N ^ 2) * t := by dsimp [t]; ring
      _ ≤ 11 / 100 * t := mul_le_mul_of_nonneg_right hL2N2 ht0.le
  have hp3 : |prod3 x| ≤ 10 := prod3_abs_le x 3 (13 / 4) 10 (by norm_num) hx3 hx134 (by norm_num)
  have hp3p : |prod3' x| ≤ 15 := by
    rw [abs_of_nonneg (by dsimp [prod3']; nlinarith only [hx3])]; dsimp [prod3']; nlinarith only [hx3, hx134]
  have hp3pp : |prod3'' x| ≤ 14 := by
    rw [abs_of_nonneg (by dsimp [prod3'']; linarith)]; dsimp [prod3'']; linarith
  have hk_b : |(3 - s) * (4 - s) / 12| ≤ 1 / 32 := by rw [abs_le]; constructor <;> nlinarith only [hs4, hs174]
  have hb_b : |1 - s ^ 2 / 12| ≤ 11 / 20 := by rw [abs_le]; constructor <;> nlinarith only [hs4, hs174]
  have ⟨hduq, hdvq, hdwq⟩ := strip3_q_tri x N L q t (17 / 4) 10 15 14 (1 / 32) (11 / 20)
    (1 / 25) (67 / 1000) (11 / 100) hx3 hs174 hL0 hq0 hp3 hp3p hp3pp hk_b hb_b hqt hqLt hqL2t
  refine solve_strip3_sub n hn x hx3 (by linarith)
    (17 / 4) (1 / 25) (5 / 2) 13 32 (7 / 2) 10 15 14 (59 / 100) 11 (7 / 4) (9 / 4)
    (67 / 1000) (17 / 100) (51 / 100 * (11 / 100) + 21 / 20 * (67 / 1000)) _ _ _
    hs174 ht25 le_rfl ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) ?_ hL3N2
    hp3 hp3p hp3pp ?_ ?_ ?_ ?_ hduq hdvq hdwq ?_ (by norm_num)
  · have h : 5 / 2 - prod4 x = (640:ℝ) * ((13/4:ℝ) - x)^4 + (2176:ℝ) * (x - (3:ℝ)) * ((13/4:ℝ) - x)^3 + (2512:ℝ) * (x - (3:ℝ))^2 * ((13/4:ℝ) - x)^2 + (1032:ℝ) * (x - (3:ℝ))^3 * ((13/4:ℝ) - x) + (55:ℝ) * (x - (3:ℝ))^4 := by dsimp [prod4]; ring
    linarith only [show 0 ≤ 5 / 2 - prod4 x by rw [h]; positivity]
  · have h : 13 - prod4' x = (448:ℝ) * ((13/4:ℝ) - x)^3 + (992:ℝ) * (x - (3:ℝ)) * ((13/4:ℝ) - x)^2 + (568:ℝ) * (x - (3:ℝ))^2 * ((13/4:ℝ) - x) + (20:ℝ) * (x - (3:ℝ))^3 := by dsimp [prod4']; ring
    linarith only [show 0 ≤ 13 - prod4' x by rw [h]; positivity]
  · have : prod4'' x = 12 * x ^ 2 - 36 * x + 22 := by dsimp [prod4'']; ring
    rw [this]; nlinarith only [hx3, hx134]
  · exact (integral_rpow_le_log x N (by linarith) hx3).trans ((div_le_iff₀ (sq_pos_of_pos hN0)).mp hLN2)
  · have hP0b : 59 / 100 ≤ s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) := by
      have h : s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
          (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) - 59 / 100 = (272/225:ℝ) * ((17/4:ℝ) - s)^4 + (833/75:ℝ) * (s - (4:ℝ)) * ((17/4:ℝ) - s)^3 + (46283/1800:ℝ) * (s - (4:ℝ))^2 * ((17/4:ℝ) - s)^2 + (1651/72:ℝ) * (s - (4:ℝ))^3 * ((17/4:ℝ) - s) + (102463/14400:ℝ) * (s - (4:ℝ))^4 := by ring
      linarith only [show 0 ≤ s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
          (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) - 59 / 100 by rw [h]; positivity]
    exact P0_from_const s t (1 / 25) (59 / 100) (by linarith only [hs4]) (by linarith only [hs174]) ht0 ht25 hP0b
  · nlinarith only [hs4, hs174]
  · have : s ^ 3 ≤ (17 / 4) ^ 3 := pow3_le s (17 / 4) (by linarith only [hs4]) hs174
    nlinarith only [hs4, hs174, this]
  · nlinarith only [hs4, hs174]
  · dsimp only
    have hq2 : -51 / 100 ≤ (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 := by
      have h : (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-51 / 100) = (1024/25:ℝ) * ((17/4:ℝ) - s)^6 + (21632/75:ℝ) * (s - (4:ℝ)) * ((17/4:ℝ) - s)^5 + (15176/15:ℝ) * (s - (4:ℝ))^2 * ((17/4:ℝ) - s)^4 + (59671/30:ℝ) * (s - (4:ℝ))^3 * ((17/4:ℝ) - s)^3 + (519641/240:ℝ) * (s - (4:ℝ))^4 * ((17/4:ℝ) - s)^2 + (2912899/2400:ℝ) * (s - (4:ℝ))^5 * ((17/4:ℝ) - s) + (5247407/19200:ℝ) * (s - (4:ℝ))^6 := by
        dsimp [prod3, s]; ring
      linarith only [show 0 ≤ (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-51 / 100) by rw [h]; positivity]
    have hq1 : -21 / 20 ≤ -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
        (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 := by
      have h : -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
          (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - (-21 / 20) = (11008/15:ℝ) * ((17/4:ℝ) - s)^5 + (8864/3:ℝ) * (s - (4:ℝ)) * ((17/4:ℝ) - s)^4 + (13376/3:ℝ) * (s - (4:ℝ))^2 * ((17/4:ℝ) - s)^3 + (23979/8:ℝ) * (s - (4:ℝ))^3 * ((17/4:ℝ) - s)^2 + (6151/8:ℝ) * (s - (4:ℝ))^4 * ((17/4:ℝ) - s) + (6003/640:ℝ) * (s - (4:ℝ))^5 := by
        dsimp [prod3, prod3', s]; ring
      linarith only [show 0 ≤ -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
          (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - (-21 / 20) by rw [h]; positivity]
    have hq0_b : 0 ≤ 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
        (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 := by
      have h : 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
          (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 6 / 5 = (592/15:ℝ) * ((17/4:ℝ) - s)^4 + (2363/15:ℝ) * (s - (4:ℝ)) * ((17/4:ℝ) - s)^3 + (8817/40:ℝ) * (s - (4:ℝ))^2 * ((17/4:ℝ) - s)^2 + (4993/40:ℝ) * (s - (4:ℝ))^3 * ((17/4:ℝ) - s) + (7181/320:ℝ) * (s - (4:ℝ))^4 := by
        dsimp [prod3, prod3', prod3'', s]; ring
      linarith only [show 0 ≤ 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
          (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 6 / 5 by rw [h]; positivity]
    have h1 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg L)
    have h2 := mul_le_mul_of_nonneg_right hq1 hL0
    have h3 := mul_le_mul_of_nonneg_left (show -51 / 100 * L ^ 2 - 21 / 20 * L ≤
      ((3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768) * L ^ 2 +
      (-4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
       (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) * L +
      (2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
       (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768) by linarith only [h1, h2, hq0_b]) hq0.le
    dsimp only [N, L, s, q, t] at h3 hqL2t hqLt ⊢
    linarith only [h3, hqL2t, hqLt]

-- Case 3b_ge5: 13/4 <= x <= 7/2, n >= 5
lemma solve_3b_ge5 (n : ℕ) (hn : 5 ≤ n) (x : ℝ) (hx134 : 13 / 4 ≤ x) (hx72 : x ≤ 7 / 2) :
    H2_goal n x := by
  let N : ℝ := (n : ℝ) + 1
  let L : ℝ := Real.log N
  let s : ℝ := x + 1
  let q : ℝ := (1 / N) ^ s
  let t : ℝ := 1 / N ^ 2
  have hN6 : (6 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (show 6 ≤ n + 1 by omega)
  have hN0 : 0 < N := by linarith
  have hs174 : 17 / 4 ≤ s := by dsimp [s]; linarith
  have hs92 : s ≤ 9 / 2 := by dsimp [s]; linarith
  have hx134' : 0 ≤ x - 13 / 4 := by linarith
  have hx72' : 0 ≤ 7 / 2 - x := by linarith
  have hs174' : 0 ≤ s - 17 / 4 := by linarith
  have hs92' : 0 ≤ 9 / 2 - s := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (div_pos zero_lt_one hN0) s
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht36 : t ≤ 1 / 36 := by
    dsimp [t]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have ⟨hLN2, hL2N2, hL3N2⟩ := exp5_bounds_6 N hN6
  have hq425 : q ≤ 2 / 3 * t ^ 2 := by
    have h1 := q_le_pow N s (17 / 4) (by linarith) hs174
    have h2 : (1 / N) ^ (17 / 4 : ℝ) = (1 / N) ^ (1 / 4 : ℝ) * t ^ 2 := by
      dsimp [t]
      rw [show (17 / 4 : ℝ) = (1 / 4 : ℝ) + (4 : ℝ) by norm_num, Real.rpow_add (div_pos zero_lt_one hN0),
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have h3 := inv_N_rpow_14_six N hN6
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  have hqt : q ≤ 1 / 54 * t := by nlinarith only [hq425, ht0, ht36]
  have hqLt : q * L ≤ 36 / 1000 * t := by
    calc q * L ≤ 2 / 3 * t ^ 2 * L := mul_le_mul_of_nonneg_right hq425 hL0
      _ = 2 / 3 * (L / N ^ 2) * t := by dsimp [t]; ring
      _ ≤ 2 / 3 * (54 / 1000) * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLN2 (by norm_num)) ht0.le
      _ = 36 / 1000 * t := by ring
  have hqL2t : q * L ^ 2 ≤ 64 / 1000 * t := by
    calc q * L ^ 2 ≤ 2 / 3 * t ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hq425 (sq_nonneg _)
      _ = 2 / 3 * (L ^ 2 / N ^ 2) * t := by dsimp [t]; ring
      _ ≤ 2 / 3 * (95 / 1000) * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2N2 (by norm_num)) ht0.le
      _ ≤ 64 / 1000 * t := by nlinarith only [ht0]
  have hp3 : |prod3 x| ≤ 14 := prod3_abs_le x (13 / 4) (7 / 2) 14 (by norm_num) hx134 hx72 (by norm_num)
  have hp3p : |prod3' x| ≤ 18 := by
    rw [abs_of_nonneg (by dsimp [prod3']; nlinarith only [hx134])]; dsimp [prod3']; nlinarith only [hx134, hx72]
  have hp3pp : |prod3'' x| ≤ 15 := by
    rw [abs_of_nonneg (by dsimp [prod3'']; linarith)]; dsimp [prod3'']; linarith
  have hk_b : |(3 - s) * (4 - s) / 12| ≤ 1 / 16 := by rw [abs_le]; constructor <;> nlinarith only [hs174, hs92]
  have hb_b : |1 - s ^ 2 / 12| ≤ 11 / 16 := by rw [abs_le]; constructor <;> nlinarith only [hs174, hs92]
  have ⟨hduq, hdvq, hdwq⟩ := strip3_q_tri x N L q t (9 / 2) 14 18 15 (1 / 16) (11 / 16)
    (1 / 54) (36 / 1000) (64 / 1000) (by linarith) hs92 hL0 hq0 hp3 hp3p hp3pp hk_b hb_b hqt hqLt hqL2t
  refine solve_strip3_sub n (by omega) x (by linarith) hx72
    (9 / 2) (1 / 36) (105 / 16) 22 43 (15 / 2) 14 18 15 (16 / 25) 12 2 (5 / 2)
    (54 / 1000) (165 / 1000) (9 / 20 * (64 / 1000) + 7 / 4 * (36 / 1000)) _ _ _
    hs92 ht36 (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) ?_ hL3N2
    hp3 hp3p hp3pp ?_ ?_ ?_ ?_ hduq hdvq hdwq ?_ (by norm_num)
  · have h : 105 / 16 - prod4 x = (1095:ℝ) * ((7/2:ℝ) - x)^4 + (3568:ℝ) * (x - (13/4:ℝ)) * ((7/2:ℝ) - x)^3 + (3880:ℝ) * (x - (13/4:ℝ))^2 * ((7/2:ℝ) - x)^2 + (1408:ℝ) * (x - (13/4:ℝ))^3 * ((7/2:ℝ) - x) := by dsimp [prod4]; ring
    linarith only [show 0 ≤ 105 / 16 - prod4 x by rw [h]; positivity]
  · have h : 22 - prod4' x = (596:ℝ) * ((7/2:ℝ) - x)^3 + (1280:ℝ) * (x - (13/4:ℝ)) * ((7/2:ℝ) - x)^2 + (688:ℝ) * (x - (13/4:ℝ))^2 * ((7/2:ℝ) - x) := by dsimp [prod4']; ring
    linarith only [show 0 ≤ 22 - prod4' x by rw [h]; positivity]
  · have : prod4'' x = 12 * x ^ 2 - 36 * x + 22 := by dsimp [prod4'']; ring
    rw [this]; nlinarith only [hx134, hx72]
  · exact (integral_rpow_le_log x N (by linarith) (by linarith)).trans ((div_le_iff₀ (sq_pos_of_pos hN0)).mp hLN2)
  · have hP0b : 16 / 25 ≤ s / 6 + 1 / 36 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) := by
      have h : s / 6 + 1 / 36 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
          (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) - 16 / 25 = (724519/518400:ℝ) * ((9/2:ℝ) - s)^4 + (68531/5400:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^3 + (953179/32400:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^2 + (15809/600:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s) + (3289/400:ℝ) * (s - (17/4:ℝ))^4 := by ring
      linarith only [show 0 ≤ s / 6 + 1 / 36 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
          (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) - 16 / 25 by rw [h]; positivity]
    exact P0_from_const s t (1 / 36) (16 / 25) (by linarith only [hs174]) hs92 ht0 ht36 hP0b
  · nlinarith only [hs174, hs92]
  · have : s ^ 3 ≤ (9 / 2) ^ 3 := pow3_le s (9 / 2) (by linarith only [hs174]) hs92
    nlinarith only [hs174, hs92, this]
  · nlinarith only [hs174, hs92]
  · dsimp only
    have hq2 : -9 / 20 ≤ (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 := by
      have h : (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-9 / 20) = (105763/3840:ℝ) * ((9/2:ℝ) - s)^6 + (567707/960:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^5 + (526049/192:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^4 + (134333/24:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^3 + (93619/16:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s)^2 + (61569/20:ℝ) * (s - (17/4:ℝ))^5 * ((9/2:ℝ) - s) + (12969/20:ℝ) * (s - (17/4:ℝ))^6 := by
        dsimp [prod3, s]; ring
      linarith only [show 0 ≤ (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-9 / 20) by rw [h]; positivity]
    have hq1 : -7 / 4 ≤ -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
        (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 := by
      have h : -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
          (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - (-7 / 4) = (92951/128:ℝ) * ((9/2:ℝ) - s)^5 + (186171/64:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^4 + (70233/16:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^3 + (71783/24:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^2 + (6551/8:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s) + (139/4:ℝ) * (s - (17/4:ℝ))^5 := by
        dsimp [prod3, prod3', s]; ring
      linarith only [show 0 ≤ -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
          (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - (-7 / 4) by rw [h]; positivity]
    have hq0_b : 0 ≤ 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
        (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 := by
      have h : 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
          (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 1 = (4713/64:ℝ) * ((9/2:ℝ) - s)^4 + (519/2:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^3 + (1269/4:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^2 + (895/6:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s) + (71/4:ℝ) * (s - (17/4:ℝ))^4 := by
        dsimp [prod3, prod3', prod3'', s]; ring
      linarith only [show 0 ≤ 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
          (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 1 by rw [h]; positivity]
    have h1 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg L)
    have h2 := mul_le_mul_of_nonneg_right hq1 hL0
    have h3 := mul_le_mul_of_nonneg_left (show -9 / 20 * L ^ 2 - 7 / 4 * L ≤
      ((3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768) * L ^ 2 +
      (-4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
       (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) * L +
      (2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
       (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768) by linarith only [h1, h2, hq0_b]) hq0.le
    dsimp only [N, L, s, q, t] at h3 hqL2t hqLt ⊢
    linarith only [h3, hqL2t, hqLt]

-- Case 3b_n4: 13/4 <= x <= 7/2, n = 4
set_option maxHeartbeats 800000 in
lemma solve_3b_n4 (x : ℝ) (hx134 : 13 / 4 ≤ x) (hx72 : x ≤ 7 / 2) :
    H2_goal 4 x := by
  let N : ℝ := ((4 : ℕ) : ℝ) + 1
  have hN5eq : N = 5 := by dsimp [N]; norm_num
  let L : ℝ := Real.log N
  let s : ℝ := x + 1
  let q : ℝ := (1 / N) ^ s
  let t : ℝ := 1 / N ^ 2
  have ht_eq : t = 1 / 25 := by dsimp [t]; rw [hN5eq]; norm_num
  have hs174 : 17 / 4 ≤ s := by dsimp [s]; linarith
  have hs92 : s ≤ 9 / 2 := by dsimp [s]; linarith
  have hx134' : 0 ≤ x - 13 / 4 := by linarith
  have hx72' : 0 ≤ 7 / 2 - x := by linarith
  have hs174' : 0 ≤ s - 17 / 4 := by linarith
  have hs92' : 0 ≤ 9 / 2 - s := by linarith
  have hL_lo : 8 / 5 ≤ L := by dsimp [L]; rw [hN5eq]; exact log_five_ge
  have hL_hi : L ≤ 161 / 100 := by dsimp [L]; rw [hN5eq]; exact log_five_le
  have hq0 : 0 < q := by dsimp [q]; rw [hN5eq]; positivity
  have hqt : q ≤ 7 / 250 * t := by
    have h1 := q_le_pow N s (17 / 4) (by linarith [hN5eq]) hs174
    have h2 : (1 / N) ^ (17 / 4 : ℝ) = (1 / 5 : ℝ) ^ (1 / 4 : ℝ) * (1 / 625) := by
      rw [hN5eq, show (17 / 4 : ℝ) = (1 / 4 : ℝ) + (4 : ℝ) by norm_num,
          Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 5),
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h3 := inv_five_rpow_14
    rw [h2] at h1
    dsimp only [q]; rw [ht_eq]; linarith only [h1, h3]
  have ⟨_, _, _, _, _, hL3N2⟩ := exp5_bounds_5 N (by linarith [hN5eq])
  have hp3 : |prod3 x| ≤ 14 := prod3_abs_le x (13 / 4) (7 / 2) 14 (by norm_num) hx134 hx72 (by norm_num)
  have hp3p : |prod3' x| ≤ 18 := by
    rw [abs_of_nonneg (by dsimp [prod3']; nlinarith only [hx134])]; dsimp [prod3']; nlinarith only [hx134, hx72]
  have hp3pp : |prod3'' x| ≤ 15 := by
    rw [abs_of_nonneg (by dsimp [prod3'']; linarith)]; dsimp [prod3'']; linarith
  refine solve_strip3_sub 4 le_rfl x (by linarith) hx72
    (9 / 2) (1 / 25) (105 / 16) 22 43 (15 / 2) 14 18 15 (62 / 100) 12 2 (5 / 2)
    (4 / 75) (17 / 100) (21 / 250) (1 / 20 * (7 / 250)) (11 / 20 * (7 / 250)) (5 * (7 / 250))
    hs92 (by norm_num) le_rfl ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ hL3N2 hp3 hp3p hp3pp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · have h : 105 / 16 - prod4 x = (1095:ℝ) * ((7/2:ℝ) - x)^4 + (3568:ℝ) * (x - (13/4:ℝ)) * ((7/2:ℝ) - x)^3 + (3880:ℝ) * (x - (13/4:ℝ))^2 * ((7/2:ℝ) - x)^2 + (1408:ℝ) * (x - (13/4:ℝ))^3 * ((7/2:ℝ) - x) := by dsimp [prod4]; ring
    linarith only [show 0 ≤ 105 / 16 - prod4 x by rw [h]; positivity]
  · have h : 22 - prod4' x = (596:ℝ) * ((7/2:ℝ) - x)^3 + (1280:ℝ) * (x - (13/4:ℝ)) * ((7/2:ℝ) - x)^2 + (688:ℝ) * (x - (13/4:ℝ))^2 * ((7/2:ℝ) - x) := by dsimp [prod4']; ring
    linarith only [show 0 ≤ 22 - prod4' x by rw [h]; positivity]
  · have : prod4'' x = 12 * x ^ 2 - 36 * x + 22 := by dsimp [prod4'']; ring
    rw [this]; nlinarith only [hx134, hx72]
  · have hr1 : (1 / 5 : ℝ) ≤ 1 := by norm_num
    have hi_l : IntervalIntegrable (fun u : ℝ => u ^ (x - 4)) volume (1 / 5) 1 :=
      (ContinuousOn.rpow_const continuousOn_id
        (fun u hu => Or.inl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 5) hu.1).ne')).intervalIntegrable_of_Icc hr1
    have hi_r : IntervalIntegrable (fun u : ℝ => u ^ (-(3 / 4 : ℝ))) volume (1 / 5) 1 :=
      (ContinuousOn.rpow_const continuousOn_id
        (fun u hu => Or.inl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 5) hu.1).ne')).intervalIntegrable_of_Icc hr1
    have h1 : (∫ u in (1 / 5 : ℝ)..1, u ^ (x - 4)) ≤ ∫ u in (1 / 5 : ℝ)..1, u ^ (-(3 / 4 : ℝ)) := by
      apply intervalIntegral.integral_mono_on hr1 hi_l hi_r
      intro u hu
      exact Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le (by norm_num) hu.1) hu.2 (by linarith)
    have h2 : (4 / 75 : ℝ) * (((4 : ℕ) : ℝ) + 1) ^ 2 = 4 / 3 := by norm_num
    rw [h2, show (((4 : ℕ) : ℝ) + 1) = 5 by norm_num]
    exact h1.trans integral_rpow_m34_five
  · have ht_val : (1 / (((4 : ℕ) : ℝ) + 1) ^ 2) = 1 / 25 := by norm_num
    rw [ht_val]
    have h : s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) +
        (1 / 25 : ℝ) ^ 2 * s ^ 5 * (s - 1) / 864 - 62 / 100 = (13580741/540000:ℝ) * ((9/2:ℝ) - s)^6 + (8507773/33750:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^5 + (7910537/9000:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^4 + (1685194/1125:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^3 + (122737/90:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s)^2 + (1199848/1875:ℝ) * (s - (17/4:ℝ))^5 * ((9/2:ℝ) - s) + (76318/625:ℝ) * (s - (17/4:ℝ))^6 := by ring
    have hnn : 0 ≤ s / 6 + 1 / 25 * ((-1 / 576 : ℝ) * s ^ 4 + (-11 / 288 : ℝ) * s ^ 3 +
        (83 / 1152 : ℝ) * s ^ 2 + (-1 / 64 : ℝ) * s) +
        (1 / 25 : ℝ) ^ 2 * s ^ 5 * (s - 1) / 864 - 62 / 100 := by rw [h]; positivity
    dsimp only [s] at hnn ⊢; linarith only [hnn]
  · nlinarith only [hs174, hs92]
  · have : s ^ 3 ≤ (9 / 2) ^ 3 := pow3_le s (9 / 2) (by linarith only [hs174]) hs92
    nlinarith only [hs174, hs92, this]
  · nlinarith only [hs174, hs92]
  · dsimp only
    rw [abs_mul, abs_of_pos hq0]
    have hhi : 1 / 20 - ((3 - s) * (4 - s) / 12 - s * prod3 x / 768) = (73277/3840:ℝ) * ((9/2:ℝ) - s)^4 + (4447/60:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^3 + (51559/480:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^2 + (1033/15:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s) + (1319/80:ℝ) * (s - (17/4:ℝ))^4 := by
      dsimp [prod3, s]; ring
    have hlo : ((3 - s) * (4 - s) / 12 - s * prod3 x / 768) - (-1 / 20) = (25027/3840:ℝ) * ((9/2:ℝ) - s)^4 + (1697/60:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^3 + (22169/480:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^2 + (503/15:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s) + (729/80:ℝ) * (s - (17/4:ℝ))^4 := by
      dsimp [prod3, s]; ring
    have hb : |(3 - s) * (4 - s) / 12 - s * prod3 x / 768| ≤ 1 / 20 := by
      rw [abs_le]; constructor <;> linarith only [
        show 0 ≤ 1 / 20 - ((3 - s) * (4 - s) / 12 - s * prod3 x / 768) by rw [hhi]; positivity,
        show 0 ≤ ((3 - s) * (4 - s) / 12 - s * prod3 x / 768) - (-1 / 20) by rw [hlo]; positivity]
    have hmul := mul_le_mul hqt hb (abs_nonneg _) (by positivity)
    dsimp only [N, L, s, q, t] at hmul ⊢; linarith only [hmul]
  · dsimp only
    rw [abs_mul, abs_of_pos hq0]
    have h1lo : ((3 - s) * (4 - s) / 12 * s - s ^ 2 * prod3 x / 768) - (-1 / 8) = (16279/768:ℝ) * ((9/2:ℝ) - s)^5 + (52735/384:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^4 + (33317/96:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^3 + (20573/48:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^2 + (4149/16:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s) + (493/8:ℝ) * (s - (17/4:ℝ))^5 := by
      dsimp [prod3, s]; ring
    have h1hi : 1 / 5 - ((3 - s) * (4 - s) / 12 * s - s ^ 2 * prod3 x / 768) = (1196557/3840:ℝ) * ((9/2:ℝ) - s)^5 + (586241/384:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^4 + (286171/96:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^3 + (139171/48:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^2 + (22475/16:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s) + (10847/40:ℝ) * (s - (17/4:ℝ))^5 := by
      dsimp [prod3, s]; ring
    have h0lo : (1 - s ^ 2 / 12 + s ^ 2 * prod3' x / 768) - (-1 / 3) = (31811/768:ℝ) * ((9/2:ℝ) - s)^4 + (4823/32:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^3 + (19787/96:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^2 + (3023/24:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s) + (1399/48:ℝ) * (s - (17/4:ℝ))^4 := by
      dsimp [prod3', s]; ring
    have h0hi : 0 - (1 - s ^ 2 / 12 + s ^ 2 * prod3' x / 768) = (33725/768:ℝ) * ((9/2:ℝ) - s)^4 + (18299/96:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^3 + (29365/96:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^2 + (1723/8:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s) + (899/16:ℝ) * (s - (17/4:ℝ))^4 := by
      dsimp [prod3', s]; ring
    have c1lo : -1 / 8 ≤ (3 - s) * (4 - s) / 12 * s - s ^ 2 * prod3 x / 768 := by
      linarith only [show 0 ≤ ((3 - s) * (4 - s) / 12 * s - s ^ 2 * prod3 x / 768) - (-1 / 8) by rw [h1lo]; positivity]
    have c1hi : (3 - s) * (4 - s) / 12 * s - s ^ 2 * prod3 x / 768 ≤ 1 / 5 := by
      linarith only [show 0 ≤ 1 / 5 - ((3 - s) * (4 - s) / 12 * s - s ^ 2 * prod3 x / 768) by rw [h1hi]; positivity]
    have c0lo : -1 / 3 ≤ 1 - s ^ 2 / 12 + s ^ 2 * prod3' x / 768 := by
      linarith only [show 0 ≤ (1 - s ^ 2 / 12 + s ^ 2 * prod3' x / 768) - (-1 / 3) by rw [h0lo]; positivity]
    have c0hi : 1 - s ^ 2 / 12 + s ^ 2 * prod3' x / 768 ≤ 0 := by
      linarith only [show 0 ≤ 0 - (1 - s ^ 2 / 12 + s ^ 2 * prod3' x / 768) by rw [h0hi]; positivity]
    have heq : (3 - s) * (4 - s) / 12 * s * L + (1 - s ^ 2 / 12) -
        s ^ 2 * (prod3 x * L - prod3' x) / 768 =
        ((3 - s) * (4 - s) / 12 * s - s ^ 2 * prod3 x / 768) * L +
        (1 - s ^ 2 / 12 + s ^ 2 * prod3' x / 768) := by ring
    have hb : |(3 - s) * (4 - s) / 12 * s * L + (1 - s ^ 2 / 12) -
        s ^ 2 * (prod3 x * L - prod3' x) / 768| ≤ 11 / 20 := by
      rw [heq, abs_le]; constructor <;> nlinarith only [c1lo, c1hi, c0lo, c0hi, hL_lo, hL_hi]
    have hmul := mul_le_mul hqt hb (abs_nonneg _) (by positivity)
    dsimp only [N, L, s, q, t] at hmul ⊢; linarith only [hmul]
  · dsimp only
    rw [abs_mul, abs_of_pos hq0]
    have h2lo : ((3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768) - (-9 / 20) = (105763/3840:ℝ) * ((9/2:ℝ) - s)^6 + (567707/960:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^5 + (526049/192:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^4 + (134333/24:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^3 + (93619/16:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s)^2 + (61569/20:ℝ) * (s - (17/4:ℝ))^5 * ((9/2:ℝ) - s) + (12969/20:ℝ) * (s - (17/4:ℝ))^6 := by
      dsimp [prod3, s]; ring
    have h2hi : 0 - ((3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768) = (1394425/768:ℝ) * ((9/2:ℝ) - s)^6 + (2009825/192:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^5 + (4782367/192:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^4 + (750403/24:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^3 + (348749/16:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s)^2 + (31923/4:ℝ) * (s - (17/4:ℝ))^5 * ((9/2:ℝ) - s) + (4779/4:ℝ) * (s - (17/4:ℝ))^6 := by
      dsimp [prod3, s]; ring
    have h1lo : (2 * (1 - s ^ 2 / 12) * s + 2 * s ^ 3 * prod3' x / 768) - (-5 / 2) = (409715/384:ℝ) * ((9/2:ℝ) - s)^5 + (909743/192:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^4 + (400213/48:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^3 + (58123/8:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^2 + (25089/8:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s) + (2149/4:ℝ) * (s - (17/4:ℝ))^5 := by
      dsimp [prod3', s]; ring
    have h1hi : -1 - (2 * (1 - s ^ 2 / 12) * s + 2 * s ^ 3 * prod3' x / 768) = (180109/384:ℝ) * ((9/2:ℝ) - s)^5 + (564817/192:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^4 + (337067/48:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^3 + (64757/8:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^2 + (36351/8:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s) + (3995/4:ℝ) * (s - (17/4:ℝ))^5 := by
      dsimp [prod3', s]; ring
    have h0lo : (2 - s ^ 3 * prod3'' x / 768) - 1 / 5 = (73827/640:ℝ) * ((9/2:ℝ) - s)^4 + (14483/40:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^3 + (30699/80:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^2 + (711/5:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s) + (207/40:ℝ) * (s - (17/4:ℝ))^4 := by
      dsimp [prod3'', s]; ring
    have h0hi : 7 / 10 - (2 - s ^ 3 * prod3'' x / 768) = (8093/640:ℝ) * ((9/2:ℝ) - s)^4 + (5997/40:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^3 + (30741/80:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^2 + (1849/5:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s) + (4913/40:ℝ) * (s - (17/4:ℝ))^4 := by
      dsimp [prod3'', s]; ring
    have c2lo : -9 / 20 ≤ (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 := by
      linarith only [show 0 ≤ ((3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768) - (-9 / 20) by rw [h2lo]; positivity]
    have c2hi : (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 ≤ 0 := by
      linarith only [show 0 ≤ 0 - ((3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768) by rw [h2hi]; positivity]
    have c1lo : -5 / 2 ≤ 2 * (1 - s ^ 2 / 12) * s + 2 * s ^ 3 * prod3' x / 768 := by
      linarith only [show 0 ≤ (2 * (1 - s ^ 2 / 12) * s + 2 * s ^ 3 * prod3' x / 768) - (-5 / 2) by rw [h1lo]; positivity]
    have c1hi : 2 * (1 - s ^ 2 / 12) * s + 2 * s ^ 3 * prod3' x / 768 ≤ -1 := by
      linarith only [show 0 ≤ -1 - (2 * (1 - s ^ 2 / 12) * s + 2 * s ^ 3 * prod3' x / 768) by rw [h1hi]; positivity]
    have c0lo : 1 / 5 ≤ 2 - s ^ 3 * prod3'' x / 768 := by
      linarith only [show 0 ≤ (2 - s ^ 3 * prod3'' x / 768) - 1 / 5 by rw [h0lo]; positivity]
    have c0hi : 2 - s ^ 3 * prod3'' x / 768 ≤ 7 / 10 := by
      linarith only [show 0 ≤ 7 / 10 - (2 - s ^ 3 * prod3'' x / 768) by rw [h0hi]; positivity]
    have heq : (3 - s) * (4 - s) / 12 * s ^ 2 * L ^ 2 + 2 * (1 - s ^ 2 / 12) * s * L + 2 -
        s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768 =
        ((3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768) * L ^ 2 +
        (2 * (1 - s ^ 2 / 12) * s + 2 * s ^ 3 * prod3' x / 768) * L +
        (2 - s ^ 3 * prod3'' x / 768) := by ring
    have hL2_hi : L ^ 2 ≤ (161 / 100) ^ 2 := by nlinarith only [hL_lo, hL_hi]
    have hb : |(3 - s) * (4 - s) / 12 * s ^ 2 * L ^ 2 + 2 * (1 - s ^ 2 / 12) * s * L + 2 -
        s ^ 3 * (prod3 x * L ^ 2 - 2 * prod3' x * L + prod3'' x) / 768| ≤ 5 := by
      rw [heq, abs_le]; constructor <;> nlinarith only [c2lo, c2hi, c1lo, c1hi, c0lo, c0hi, hL_lo, hL_hi, hL2_hi, sq_nonneg L]
    have hmul := mul_le_mul hqt hb (abs_nonneg _) (by positivity)
    dsimp only [N, L, s, q, t] at hmul ⊢; linarith only [hmul]
  · dsimp only
    have hq2 : -9 / 20 ≤ (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 := by
      have h : (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-9 / 20) = (105763/3840:ℝ) * ((9/2:ℝ) - s)^6 + (567707/960:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^5 + (526049/192:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^4 + (134333/24:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^3 + (93619/16:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s)^2 + (61569/20:ℝ) * (s - (17/4:ℝ))^5 * ((9/2:ℝ) - s) + (12969/20:ℝ) * (s - (17/4:ℝ))^6 := by
        dsimp [prod3, s]; ring
      linarith only [show 0 ≤ (3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768 - (-9 / 20) by rw [h]; positivity]
    have hq1 : -7 / 4 ≤ -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
        (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 := by
      have h : -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
          (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - (-7 / 4) = (92951/128:ℝ) * ((9/2:ℝ) - s)^5 + (186171/64:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^4 + (70233/16:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^3 + (71783/24:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s)^2 + (6551/8:ℝ) * (s - (17/4:ℝ))^4 * ((9/2:ℝ) - s) + (139/4:ℝ) * (s - (17/4:ℝ))^5 := by
        dsimp [prod3, prod3', s]; ring
      linarith only [show 0 ≤ -4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
          (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768 - (-7 / 4) by rw [h]; positivity]
    have hq0_b : 1 ≤ 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
        (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 := by
      have h : 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
          (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 1 = (4713/64:ℝ) * ((9/2:ℝ) - s)^4 + (519/2:ℝ) * (s - (17/4:ℝ)) * ((9/2:ℝ) - s)^3 + (1269/4:ℝ) * (s - (17/4:ℝ))^2 * ((9/2:ℝ) - s)^2 + (895/6:ℝ) * (s - (17/4:ℝ))^3 * ((9/2:ℝ) - s) + (71/4:ℝ) * (s - (17/4:ℝ))^4 := by
        dsimp [prod3, prod3', prod3'', s]; ring
      linarith only [show 0 ≤ 2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
          (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768 - 1 by rw [h]; positivity]
    have hL2_hi : L ^ 2 ≤ (161 / 100) ^ 2 := by nlinarith only [hL_lo, hL_hi]
    have hlow : -3 ≤ ((3 - s) * (4 - s) / 12 * s ^ 2 - s ^ 3 * prod3 x / 768) * L ^ 2 +
        (-4 * ((3 - s) * (4 - s) / 12) * s + 2 * (1 - s ^ 2 / 12) * s +
         (4 * s ^ 2 * prod3 x + 2 * s ^ 3 * prod3' x) / 768) * L +
        (2 * ((3 - s) * (4 - s) / 12) - 4 * (1 - s ^ 2 / 12) + 2 -
         (2 * s * prod3 x + 4 * s ^ 2 * prod3' x + s ^ 3 * prod3'' x) / 768) := by
      have hL0 : 0 ≤ L := by linarith only [hL_lo]
      have h1 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg L)
      have h2 := mul_le_mul_of_nonneg_right hq1 hL0
      nlinarith only [h1, h2, hq0_b, hL_hi, hL2_hi]
    have hmul := mul_le_mul_of_nonneg_left hlow hq0.le
    dsimp only [N, L, s, q, t] at hmul hqt ⊢
    linarith only [hmul, hqt]

end Mo107534H2

theorem OMA.solution : OMA.R_mo_107534_R3.H2 := by
  intro n hn x hx1 hx72
  have hmain : Mo107534H2.H2_goal n x := by
    by_cases h1 : x ≤ 2
    · exact Mo107534H2.solve_strip1 n hn x hx1.le h1
    · by_cases h2 : x ≤ 5 / 2
      · exact Mo107534H2.solve_2a n hn x (by linarith) h2
      · by_cases h3 : x ≤ 11 / 4
        · exact Mo107534H2.solve_2b1 n hn x (by linarith) h3
        · by_cases h4 : x ≤ 3
          · exact Mo107534H2.solve_2b2 n hn x (by linarith) h4
          · by_cases h5 : x ≤ 13 / 4
            · exact Mo107534H2.solve_3a n hn x (by linarith) h5
            · by_cases h6 : 5 ≤ n
              · exact Mo107534H2.solve_3b_ge5 n h6 x (by linarith) hx72.le
              · have hn4 : n = 4 := by omega
                subst hn4
                exact Mo107534H2.solve_3b_n4 x (by linarith) hx72.le
  exact Mo107534H2.H2_of_goal n x (by linarith) hmain
