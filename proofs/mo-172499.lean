import OMAStatements.S_mo_172499
import Mathlib

namespace OMA.P_mo_172499

open MeasureTheory intervalIntegral Filter Topology
open OMA.S_mo_172499 (Allocation payment Balanced)

lemma uniq (m : ℝ → ℝ → ℝ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ x y, 0 ≤ y → y < x → x ≤ 1 → |m x y| ≤ K)
    (hE : ∀ x y, 0 ≤ y → y < x → x ≤ 1 →
      (x - y) * m x y + (∫ t in x..1, m t y) + (∫ s in (0:ℝ)..y, m x s) = 0) :
    ∀ x y, 0 ≤ y → y < x → x ≤ 1 → m x y = 0 := by
  intro x0 y0 hy0 hxy0 hx0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = x0 - y0 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  have claim : ∀ n : ℕ, ∀ x y, 0 ≤ y → x ≤ 1 → δ ≤ x - y →
      |m x y| ≤ K * (2 / δ) ^ n / n.factorial * (1 - x + y) ^ n := by
    intro n
    induction n with
    | zero =>
      intro x y hy hx hd
      simpa using hK x y hy (by linarith) hx
    | succ n ih =>
      intro x y hy hx hd
      have hxy : y < x := by linarith
      obtain ⟨c, hc⟩ : ∃ c, c = K * (2 / δ) ^ n / n.factorial := ⟨_, rfl⟩
      rw [← hc] at ih
      have hc0 : 0 ≤ c := by rw [hc]; positivity
      have e := hE x y hy hxy hx
      have b1 : |∫ t in x..1, m t y| ≤ ∫ t in x..1, c * (1 + y - t) ^ n := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le hx
        · refine Filter.Eventually.of_forall (fun t ht => ?_)
          rw [Real.norm_eq_abs]
          have := ih t y hy ht.2 (by linarith [ht.1])
          calc |m t y| ≤ c * (1 - t + y) ^ n := this
            _ = c * (1 + y - t) ^ n := by ring
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      have b2 : |∫ s in (0:ℝ)..y, m x s| ≤ ∫ s in (0:ℝ)..y, c * (1 - x + s) ^ n := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le hy
        · refine Filter.Eventually.of_forall (fun s hs => ?_)
          rw [Real.norm_eq_abs]
          exact ih x s hs.1.le hx (by linarith [hs.2])
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      have i1 : ∫ t in x..1, c * (1 + y - t) ^ n
          = c * (((1 + y - x) ^ (n + 1) - y ^ (n + 1)) / (n + 1)) := by
        have h := intervalIntegral.integral_comp_sub_left (a := x) (b := 1)
          (fun u : ℝ => u ^ n) (1 + y)
        simp only [integral_pow] at h
        rw [intervalIntegral.integral_const_mul, h]
        ring
      have i2 : ∫ s in (0:ℝ)..y, c * (1 - x + s) ^ n
          = c * (((1 - x + y) ^ (n + 1) - (1 - x) ^ (n + 1)) / (n + 1)) := by
        have h := intervalIntegral.integral_comp_add_left (a := 0) (b := y)
          (fun u : ℝ => u ^ n) (1 - x)
        simp only [integral_pow] at h
        rw [intervalIntegral.integral_const_mul, h]
        ring
      have h3 : (x - y) * m x y = -((∫ t in x..1, m t y) + (∫ s in (0:ℝ)..y, m x s)) := by
        linarith
      have h4 : (x - y) * |m x y| ≤ c * (2 * (1 - x + y) ^ (n + 1) / (n + 1)) := by
        have e0 : (x - y) * |m x y| = |(x - y) * m x y| := by
          rw [abs_mul, abs_of_pos (show 0 < x - y by linarith)]
        rw [e0, h3, abs_neg]
        have p1 : 0 ≤ y ^ (n + 1) := by positivity
        have p2 : 0 ≤ (1 - x) ^ (n + 1) := pow_nonneg (by linarith) _
        have e1 : (1 + y - x) = (1 - x + y) := by ring
        have p3 : ((1 - x + y) ^ (n + 1) - y ^ (n + 1)) / ((n : ℝ) + 1)
            + ((1 - x + y) ^ (n + 1) - (1 - x) ^ (n + 1)) / ((n : ℝ) + 1)
            ≤ 2 * (1 - x + y) ^ (n + 1) / ((n : ℝ) + 1) := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right (by linarith) (by positivity)
        calc |(∫ t in x..1, m t y) + (∫ s in (0:ℝ)..y, m x s)|
            ≤ |∫ t in x..1, m t y| + |∫ s in (0:ℝ)..y, m x s| := abs_add_le _ _
          _ ≤ c * (((1 + y - x) ^ (n + 1) - y ^ (n + 1)) / (n + 1))
              + c * (((1 - x + y) ^ (n + 1) - (1 - x) ^ (n + 1)) / (n + 1)) :=
            add_le_add (b1.trans i1.le) (b2.trans i2.le)
          _ ≤ c * (2 * (1 - x + y) ^ (n + 1) / (n + 1)) := by
            rw [e1, ← mul_add]
            exact mul_le_mul_of_nonneg_left p3 hc0
      have h5 : δ * |m x y| ≤ (x - y) * |m x y| :=
        mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      have h6 : |m x y| ≤ c * (2 * (1 - x + y) ^ (n + 1) / (n + 1)) / δ := by
        rw [le_div_iff₀ hδ0]
        linarith
      calc |m x y| ≤ c * (2 * (1 - x + y) ^ (n + 1) / (n + 1)) / δ := h6
        _ = K * (2 / δ) ^ (n + 1) / (n + 1).factorial * (1 - x + y) ^ (n + 1) := by
          have e9 : (2 / δ) ^ (n + 1) = (2 / δ) ^ n * 2 / δ := by rw [pow_succ]; ring
          rw [hc, Nat.factorial_succ]
          push_cast
          field_simp
          rw [e9]
          field_simp
  have hlim : Tendsto (fun n : ℕ => K * ((2 / δ * (1 - x0 + y0)) ^ n / n.factorial)) atTop
      (𝓝 (K * 0)) := (FloorSemiring.tendsto_pow_div_factorial_atTop _).const_mul K
  have hle : |m x0 y0| ≤ K * 0 := by
    apply ge_of_tendsto' hlim
    intro n
    have := claim n x0 y0 hy0 hx0 (le_of_eq hδ)
    calc |m x0 y0| ≤ K * (2 / δ) ^ n / n.factorial * (1 - x0 + y0) ^ n := this
      _ = K * ((2 / δ * (1 - x0 + y0)) ^ n / n.factorial) := by rw [mul_pow]; ring
  exact abs_nonpos_iff.mp (by simpa using hle)

lemma intg {g : ℝ → ℝ → ℝ} (hA : Allocation g) {y a b : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    IntervalIntegrable (fun t => g t y) volume a b := by
  apply MonotoneOn.intervalIntegrable
  exact (hA.2.2 y hy).mono (Set.uIcc_subset_Icc ha hb)

lemma intg' {g : ℝ → ℝ → ℝ} (hA : Allocation g) {x a b : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    IntervalIntegrable (fun t => g x t) volume a b := by
  apply AntitoneOn.intervalIntegrable
  intro s hs t ht hst
  have hs' := Set.uIcc_subset_Icc ha hb hs
  have ht' := Set.uIcc_subset_Icc ha hb ht
  show g x t ≤ g x s
  rw [hA.2.1 x hx t ht', hA.2.1 x hx s hs']
  exact neg_le_neg (hA.2.2 x hx hs' ht' hst)

lemma bal_iff (g : ℝ → ℝ → ℝ) : Balanced g ↔
    ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      payment g x y + payment g y x = payment g x 0 + payment g y 0 := by
  have p0 : ∀ z, payment g 0 z = 0 := by
    intro z
    simp [payment]
  have z0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · rintro ⟨a, b, h⟩ x hx y hy
    have h1 := h x hx y hy
    have h2 := h x hx 0 z0
    have h3 := h 0 z0 y hy
    have h4 := h 0 z0 0 z0
    simp only [p0] at h2 h3 h4
    linarith
  · intro h
    refine ⟨fun y => -payment g y 0, fun x => -payment g x 0, fun x hx y hy => ?_⟩
    have := h x hx y hy
    simp only
    linarith

lemma skewint {g : ℝ → ℝ → ℝ} (hA : Allocation g) {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : ∫ t in (0:ℝ)..y, g t x = -∫ t in (0:ℝ)..y, g x t := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hy.1] at ht
  exact hA.2.1 t ⟨ht.1, ht.2.trans hy.2⟩ x hx

lemma int_below {g : ℝ → ℝ → ℝ} (hA : Allocation g)
    (C1 : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, y < x → g x y = g x 0 + g 1 y - g 1 0)
    {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    ∫ t in (0:ℝ)..y, g t x = -(y * (g x 0 - g 1 0)) - ∫ t in (0:ℝ)..y, g 1 t := by
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, hx1⟩
  have z0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hw := intg' hA (x := 1) o1 (a := 0) (b := y) z0 ⟨hy0, by linarith⟩
  have e : ∫ t in (0:ℝ)..y, g t x = ∫ t in (0:ℝ)..y, (-(g x 0 - g 1 0) - g 1 t) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({x} : Set ℝ) :=
      (Set.countable_singleton x).ae_notMem volume
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le hy0] at hmem
    have htx : t < x := lt_of_le_of_ne (hmem.2.trans hyx) (by simpa using ht)
    have ht01 : t ∈ Set.Icc (0:ℝ) 1 := ⟨hmem.1.le, by linarith⟩
    rw [hA.2.1 t ht01 x hx, C1 x hx t ht01 htx]
    ring
  rw [e, intervalIntegral.integral_sub intervalIntegrable_const hw,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma int_above {g : ℝ → ℝ → ℝ} (hA : Allocation g)
    (C1 : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, y < x → g x y = g x 0 + g 1 y - g 1 0)
    {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    ∫ t in y..x, g t y = (∫ t in y..x, g t 0) + (x - y) * (g 1 y - g 1 0) := by
  have z0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have e : ∫ t in y..x, g t y = ∫ t in y..x, (g t 0 + (g 1 y - g 1 0)) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun t hmem => ?_)
    rw [Set.uIoc_of_le hyx] at hmem
    rw [C1 t ⟨by linarith [hmem.1], hmem.2.trans hx1⟩ y ⟨hy0, by linarith⟩ hmem.1]
    ring
  rw [e, intervalIntegral.integral_add
    (intg hA z0 ⟨hy0, by linarith⟩ ⟨by linarith, hx1⟩) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]

lemma Sval {g : ℝ → ℝ → ℝ} (hA : Allocation g)
    (C1 : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, y < x → g x y = g x 0 + g 1 y - g 1 0)
    {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    payment g x y + payment g y x = x * g x 0 + y * g y 0 - (∫ t in (0:ℝ)..x, g t 0)
      + (∫ t in (0:ℝ)..y, g t 0) - 2 * y * g 1 0 + 2 * ∫ t in (0:ℝ)..y, g 1 t := by
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, hx1⟩
  have hy : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy0, by linarith⟩
  have z0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have e1 : (x - y) * g x y = (x - y) * (g x 0 + g 1 y - g 1 0) := by
    rcases hyx.eq_or_lt with h | h
    · rw [h]; simp
    · rw [C1 x hx y hy h]
  have e2 : g y x = -g x y := hA.2.1 y hy x hx
  have e3 := int_below hA C1 hy0 le_rfl (hyx.trans hx1)
  have e4 := int_above hA C1 hy0 hyx hx1
  have e5 := int_below hA C1 hy0 hyx hx1
  have e6 : ∫ t in (0:ℝ)..x, g t y = (∫ t in (0:ℝ)..y, g t y) + ∫ t in y..x, g t y :=
    (intervalIntegral.integral_add_adjacent_intervals (intg hA hy z0 hy) (intg hA hy hy hx)).symm
  have e7 : ∫ t in y..x, g t 0 = (∫ t in (0:ℝ)..x, g t 0) - ∫ t in (0:ℝ)..y, g t 0 :=
    (intervalIntegral.integral_interval_sub_left (intg hA z0 z0 hx) (intg hA z0 z0 hy)).symm
  unfold payment
  rw [e2, e6, e3, e4, e5, e7]
  linear_combination e1

end OMA.P_mo_172499

open OMA.S_mo_172499 OMA.P_mo_172499 MeasureTheory intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_172499.main := by
  intro g hA
  rw [bal_iff]
  have z0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · intro hS
    have bd : ∀ x y : ℝ, 0 ≤ y → y < x → x ≤ 1 → |g 1 y - g x y - g 1 0 + g x 0| ≤ 2 := by
      intro x y hy hyx hx
      have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, hx⟩
      have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy, by linarith⟩
      have b1 := abs_le.mp (hA.1 1 o1 y hy')
      have b2 := abs_le.mp (hA.1 x hx' y hy')
      have b3 := abs_le.mp (hA.1 1 o1 0 z0)
      have b4 := abs_le.mp (hA.1 x hx' 0 z0)
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
    have eq : ∀ x y : ℝ, 0 ≤ y → y < x → x ≤ 1 →
        (x - y) * (g 1 y - g x y - g 1 0 + g x 0)
          + (∫ t in x..1, (g 1 y - g t y - g 1 0 + g t 0))
          + (∫ s in (0:ℝ)..y, (g 1 s - g x s - g 1 0 + g x 0)) = 0 := by
      intro x y hy hyx hx
      have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, hx⟩
      have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy, by linarith⟩
      have s1 := hS 1 o1 y hy'
      have s2 := hS x hx' y hy'
      unfold payment at s1 s2
      rw [hA.2.1 y hy' 1 o1, skewint hA o1 hy'] at s1
      rw [hA.2.1 y hy' x hx', skewint hA hx' hy'] at s2
      have a1 := intg hA hy' hx' o1
      have a2 := intg hA z0 hx' o1
      have c1 := intg' hA o1 z0 hy'
      have c2 := intg' hA hx' z0 hy'
      have I1 : ∫ t in x..1, (g 1 y - g t y - g 1 0 + g t 0)
          = (1 - x) * (g 1 y - g 1 0) - ((∫ t in (0:ℝ)..1, g t y) - ∫ t in (0:ℝ)..x, g t y)
            + ((∫ t in (0:ℝ)..1, g t 0) - ∫ t in (0:ℝ)..x, g t 0) := by
        have e : ∫ t in x..1, (g 1 y - g t y - g 1 0 + g t 0)
            = ∫ t in x..1, (((g 1 y - g 1 0) - g t y) + g t 0) :=
          intervalIntegral.integral_congr (fun t _ => by ring)
        rw [intervalIntegral.integral_interval_sub_left (intg hA hy' z0 o1) (intg hA hy' z0 hx'),
          intervalIntegral.integral_interval_sub_left (intg hA z0 z0 o1) (intg hA z0 z0 hx'),
          e, intervalIntegral.integral_add (intervalIntegrable_const.sub a1) a2,
          intervalIntegral.integral_sub intervalIntegrable_const a1,
          intervalIntegral.integral_const, smul_eq_mul]
      have I2 : ∫ s in (0:ℝ)..y, (g 1 s - g x s - g 1 0 + g x 0)
          = (∫ s in (0:ℝ)..y, g 1 s) - (∫ s in (0:ℝ)..y, g x s) + y * (g x 0 - g 1 0) := by
        have e : ∫ s in (0:ℝ)..y, (g 1 s - g x s - g 1 0 + g x 0)
            = ∫ s in (0:ℝ)..y, ((g 1 s - g x s) + (g x 0 - g 1 0)) :=
          intervalIntegral.integral_congr (fun t _ => by ring)
        rw [e, intervalIntegral.integral_add (c1.sub c2) intervalIntegrable_const,
          intervalIntegral.integral_sub c1 c2,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [I1, I2]
      linear_combination s1 - s2
    have C1 : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, y < x →
        g x y = g x 0 + g 1 y - g 1 0 := by
      intro x hx y hy hyx
      have h : g 1 y - g x y - g 1 0 + g x 0 = 0 :=
        uniq (fun x y => g 1 y - g x y - g 1 0 + g x 0) 2 (by norm_num) bd eq
          x y hy.1 hyx hx.2
      linarith
    refine ⟨C1, ?_⟩
    intro x hx
    have s := hS x hx x hx
    have v := Sval hA C1 hx.1 le_rfl hx.2
    rw [v] at s
    unfold payment at s
    rw [intervalIntegral.integral_sub intervalIntegrable_const (intg' hA o1 z0 hx),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    linarith
  · rintro ⟨C1, C2⟩
    have C2' : ∀ z ∈ Set.Icc (0:ℝ) 1,
        ∫ t in (0:ℝ)..z, g t 0 = z * g 1 0 - ∫ t in (0:ℝ)..z, g 1 t := by
      intro z hz
      rw [C2 z hz, intervalIntegral.integral_sub intervalIntegrable_const (intg' hA o1 z0 hz),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have key : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 →
        payment g x y + payment g y x = payment g x 0 + payment g y 0 := by
      intro x y hy hyx hx
      rw [Sval hA C1 hy hyx hx]
      unfold payment
      have := C2' y ⟨hy, by linarith⟩
      linarith
    intro x hx y hy
    rcases le_total y x with h | h
    · exact key x y hy.1 h hx.2
    · have := key y x hx.1 h hy.2
      linarith
