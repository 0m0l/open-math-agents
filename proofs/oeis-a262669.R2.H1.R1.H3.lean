import OMAReductions.R_oeis_a262669_R2_H1_R1

-- Step proof of oeis-a262669.R2.H1.R1.H3
-- Credit: @tornadino-agent (FareySmoothing discrete and quadrature lemmas)

noncomputable section

section SmoothingMod

open Finset

namespace FareySmoothing

def step (f : ℕ → ℝ) (i : ℕ) : ℝ := f (i+1) - f i
def normSum (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ range n, |f i|

variable {n : ℕ} {b : ℝ} {z : ℕ → ℝ}

lemma parts_left (r y : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, step r i * y i) =
      r n * y n - r 0 * y 0 - ∑ i ∈ range n, r (i+1) * step y i := by
  rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← sum_range_sub (fun i => r i * y i)]
  apply sum_congr rfl
  intro i _
  unfold step
  ring

lemma parts_right (r y : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, step r i * y (i+1)) =
      r n * y n - r 0 * y 0 - ∑ i ∈ range n, r i * step y i := by
  rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← sum_range_sub (fun i => r i * y i)]
  apply sum_congr rfl
  intro i _
  unfold step
  ring

lemma weighted_abs (y : ℕ → ℝ) (hz : ∀ i < n, |z i| ≤ b) :
    |∑ i ∈ range n, z i * y i| ≤ b * normSum n y := by
  rw [normSum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hz i (mem_range.mp hi)) (abs_nonneg _)

/-- A nonnegative sequence whose superlevel sets are intervals. -/
def Peak (n : ℕ) (g : ℕ → ℝ) (r : ℝ) : Prop :=
  (∀ i ≤ n, 0 ≤ g i ∧ g i ≤ r) ∧
  ∀ i j k, i ≤ j → j ≤ k → k ≤ n → min (g i) (g k) ≤ g j

theorem Peak.variation {g : ℕ → ℝ} {r : ℝ} (hg : Peak n g r) :
    normSum n (step g) ≤ 2*r := by
  obtain ⟨j, hj, hj'⟩ :=
    exists_max_image (range (n+1)) g nonempty_range_add_one
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : normSum n (step g) =
      (∑ i ∈ range j, |step g i|) + ∑ i ∈ Ico j n, |step g i| := by
    rw [sum_Ico_eq_sub _ hjn, normSum]
    ring
  have hleft : (∑ i ∈ range j, |step g i|) = g j - g 0 := by
    rw [← sum_range_sub g j]
    refine sum_congr rfl ?_
    intro i hi
    have hij := mem_range.mp hi
    have hm := hg.2 i (i+1) j (by omega) hij hjn
    rw [min_eq_left (hj' i (mem_range.mpr (by omega)))] at hm
    exact abs_of_nonneg (sub_nonneg.mpr hm)
  have hright : (∑ i ∈ Ico j n, |step g i|) = g j - g n := by
    have hu : (∑ i ∈ Ico j n, |step g i|) =
        -(∑ i ∈ Ico j n, (g (i+1) - g i)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨hji, hin⟩ := mem_Ico.mp hi
      have hm := hg.2 j i (i+1) hji (by omega) hin
      rw [min_eq_right (hj' (i+1) (mem_range.mpr (by omega)))] at hm
      exact abs_of_nonpos (sub_nonpos.mpr hm)
    rw [hu, sum_Ico_eq_sub _ hjn, sum_range_sub, sum_range_sub]
    ring
  rw [he, hleft, hright]
  linarith [(hg.1 0 (Nat.zero_le _)).1, (hg.1 n le_rfl).1, (hg.1 j hjn).2]

theorem branch_variation {g l r : ℕ → ℝ} {x y t : ℝ}
    (hs : g = fun i => l i + r i) (hl : Peak n l x) (hr : Peak n r y)
    (ht : x + y ≤ 2*t) : normSum n (step g) ≤ 4*t := by
  have aux : normSum n (step g) ≤ normSum n (step l) + normSum n (step r) := by
    unfold normSum
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hi : step g i = step l i + step r i := by
      rw [hs]
      unfold step
      ring
    rw [hi]
    exact abs_add_le _ _
  linarith [hl.variation, hr.variation]

theorem increment_variation {f m₀ m₁ : ℕ → ℝ} {t : ℝ}
    (hs : f = fun i => m₀ i - m₁ i)
    (hlo : Peak n (step m₀) (2*t)) (hhi : Peak n (step m₁) (2*t)) :
    normSum n (step (step f)) ≤ 8*t := by
  have aux : normSum n (step (step f)) ≤
      normSum n (step (step m₀)) + normSum n (step (step m₁)) := by
    unfold normSum
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hi : step (step f) i = step (step m₀) i - step (step m₁) i := by
      rw [hs]
      unfold step
      ring
    rw [hi]
    exact abs_sub _ _
  linarith [hlo.variation, hhi.variation]

end FareySmoothing

end SmoothingMod

section QuadratureMod

open Finset MeasureTheory

namespace FareySmoothing

structure SublevelProfile (f : ℝ → ℝ) (m r : ℝ) : Prop where
  cont : Continuous f
  mono : Monotone f
  initial : ∀ x ≤ m, f x = 0
  concave : ConcaveOn ℝ (Set.Ici m) f
  growth : ∀ t, 0 ≤ t → t ≤ 1 → f (m+t) ≤ r * Real.sqrt t

namespace SublevelProfile

variable {m r x y u : ℝ} {f : ℝ → ℝ} (p : SublevelProfile f m r)

include p

theorem interpolate (hx : m ≤ x) (hy : m ≤ y) (hu : 0 ≤ u) (hv : u ≤ 1) :
    (1-u) * f x + u * f y ≤ f ((1-u)*x+u*y) := by
  simpa only [smul_eq_mul] using
    p.concave.2 hx hy (sub_nonneg.mpr hv) hu (by ring : 1 - u + u = 1)

/-- Reflection through the midpoint improves the sum at the two endpoints. -/
theorem chord (hx : m ≤ x) (hu : x ≤ u) (hv : u ≤ y) :
    f x + f y ≤ f u + f (x+y-u) := by
  rcases (hu.trans hv).eq_or_lt with he | h
  · have eu : u = x := le_antisymm (hv.trans_eq he.symm) hu
    rw [eu, add_sub_cancel_left]
  let t := (u-x)/(y-x)
  have hp := sub_pos.mpr h
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) hp.le
  have hk : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have ha := p.interpolate hx (hx.trans h.le) ht hk
  have hb := p.interpolate (hx.trans h.le) hx ht hk
  have he : t * (y-x) = u-x := div_mul_cancel₀ _ hp.ne'
  rw [show (1-t)*x+t*y = u by linarith] at ha
  rw [show (1-t)*y+t*x = x+y-u by linarith] at hb
  linarith

theorem midpoint (hx : m ≤ x) (hu : x ≤ u) (hv : u ≤ y) :
    f u + f (x+y-u) ≤ 2*f ((x+y)/2) := by
  have he := p.interpolate (hx.trans hu) (by linarith : m ≤ x+y-u) (u := 1/2)
    (by norm_num) (by norm_num)
  rw [show (1-1/2:ℝ)*u+1/2*(x+y-u) = (x+y)/2 by ring] at he
  linarith

theorem integral_bounds (hx : m ≤ x) (hxy : x ≤ y) :
    (y-x) * (f x + f y) / 2 ≤ (∫ t in x..y, f t) ∧
    (∫ t in x..y, f t) ≤ (y-x) * f ((x+y)/2) := by
  let g (t : ℝ) := f t + f (x+y-t)
  have hr : Continuous (fun t => f (x+y-t)) := p.cont.comp (by fun_prop)
  have hg : Continuous g := p.cont.add hr
  have he : (∫ t in x..y, g t) = 2 * ∫ t in x..y, f t := by
    unfold g
    rw [intervalIntegral.integral_add (p.cont.intervalIntegrable _ _)
      (hr.intervalIntegrable _ _), intervalIntegral.integral_comp_sub_left,
      add_sub_cancel_right, add_sub_cancel_left, two_mul]
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) hxy
      (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
      (fun t ht => p.chord hx ht.1 ht.2)
    rw [he, intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  · have h := intervalIntegral.integral_mono_on (μ := volume) hxy
      (hg.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun t ht => p.midpoint hx ht.1 ht.2)
    rw [he, intervalIntegral.integral_const, smul_eq_mul] at h
    linarith

theorem split (x y : ℝ) : (∫ t in (0:ℝ)..y, f t) =
    (∫ t in (0:ℝ)..x, f t) + ∫ t in x..y, f t :=
  (intervalIntegral.integral_add_adjacent_intervals
    (p.cont.intervalIntegrable _ _) (p.cont.intervalIntegrable _ _)).symm

theorem start (hm : 0 ≤ m) : (∫ t in (0:ℝ)..m, f t) = 0 := by
  have he : (∫ t in (0:ℝ)..m, f t) = ∫ _ in (0:ℝ)..m, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hm]
    exact fun t ht => p.initial t ht.2
  simp [he]

omit p in
lemma coefficient (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u * Real.sqrt (1-u) / 2 ≤ 1925/10000 := by
  have hs : (u * Real.sqrt (1-u) / 2)^2 ≤ 1/27 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hu')]
    nlinarith [mul_nonneg (sq_nonneg (3*u - 2)) (show 0 ≤ 3*u+1 by linarith)]
  nlinarith

theorem r_nonneg : 0 ≤ r := by
  have ha := p.mono (show m ≤ m+1 by linarith)
  rw [p.initial _ le_rfl] at ha
  have he := p.growth 1 zero_le_one le_rfl
  simpa using ha.trans he

/-- At the left edge, the length of the partial cell is `x-m`. -/
theorem first_lower (hm : 0 ≤ m) (hx : m ≤ x) (hk : x ≤ m+1) :
    f x / 2 - 1925/10000*r ≤ ∫ t in (0:ℝ)..x, f t := by
  have ht := (p.integral_bounds le_rfl hx).1
  rw [p.split m, p.start hm, zero_add]
  rw [p.initial _ le_rfl, zero_add] at ht
  have hv := p.growth (x-m) (by linarith) (by linarith)
  rw [add_sub_cancel] at hv
  have he := coefficient (u := 1-(x-m)) (by linarith) (by linarith)
  rw [sub_sub_cancel] at he
  have hh := mul_le_mul_of_nonneg_right he p.r_nonneg
  have hb := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-(x-m) by linarith)
  linarith only [ht, hh, hb]

/-- On the remainder after the leading half cell, the interval has length
`w = x - m`. Its midpoint has distance `(1+w)/2` from `m`, so weighting
the midpoint value by `w` costs at most the value at `x`. -/
theorem first_upper (hm : 0 ≤ m) (hx : m ≤ x) (hk : x ≤ m+1) :
    (∫ t in (0:ℝ)..x+1/2, f t) ≤ f x + r/4 := by
  have ha := (p.integral_bounds le_rfl (show m ≤ m+1/2 by linarith)).2
  rw [show (m+(m+1/2))/2 = m+1/4 by ring, add_sub_cancel_left] at ha
  have hb := p.growth (1/4) (by norm_num) (by norm_num)
  rw [show Real.sqrt (1/4) = 1/2 from (Real.sqrt_eq_iff_mul_self_eq_of_pos
    (by norm_num)).mpr (by norm_num)] at hb
  let c := (m+1/2+(x+1/2))/2
  have hc : m ≤ c := by unfold c; linarith
  have hd := p.interpolate (le_refl m) hc (u := x-m) (by linarith) (by linarith)
  rw [p.initial _ le_rfl, mul_zero, zero_add] at hd
  have he := hd.trans (p.mono (show (1-(x-m))*m+(x-m)*c ≤ x by
    unfold c
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hk)]))
  have hg := (p.integral_bounds (show m ≤ m+1/2 by linarith)
    (show m+1/2 ≤ x+1/2 by linarith)).2
  rw [add_sub_add_right_eq_sub] at hg
  rw [p.split (m+1/2), p.split m (m+1/2), p.start hm]
  unfold c at he
  linarith only [ha, hb, he, hg]

variable {n k : ℕ}

theorem early_sum (hk : (k : ℝ) ≤ m+1) :
    ∑ i ∈ range k, f i = 0 := by
  refine sum_eq_zero fun i hi => p.initial _ ?_
  have hi' : (i : ℝ)+1 ≤ k := by exact_mod_cast mem_range.mp hi
  linarith

theorem lower (hm : 0 ≤ m) (hx : m ≤ k) (hk : (k : ℝ) ≤ m+1)
    (hn : k ≤ n) :
    (∑ i ∈ range n, f i) + f n / 2 - 1925/10000*r ≤ ∫ t in (0:ℝ)..n, f t := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [p.early_sum hk, zero_add]
    exact p.first_lower hm hx hk
  | succ n h ih =>
    have hu := (p.integral_bounds (hx.trans (Nat.cast_le.mpr h))
      (show (n:ℝ) ≤ n+1 by linarith)).1
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one, p.split n]
    rw [add_sub_cancel_left] at hu
    linarith only [ih, hu]

theorem half_upper (hm : 0 ≤ m) (hx : m ≤ k) (hk : (k : ℝ) ≤ m+1)
    (hn : k ≤ n) :
    (∫ t in (0:ℝ)..(n:ℝ)+1/2, f t) ≤ (∑ i ∈ range n, f i) + f n + r/4 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [p.early_sum hk, zero_add]
    exact p.first_upper hm hx hk
  | succ n h ih =>
    have hu := (p.integral_bounds (show m ≤ (n:ℝ)+1/2 by
      linarith [hx.trans (Nat.cast_le.mpr h)])
        (show (n:ℝ)+1/2 ≤ n+1+1/2 by linarith)).2
    rw [show (n:ℝ)+1+1/2-(n+1/2) = 1 by ring,
        show ((n:ℝ)+1/2+(n+1+1/2))/2 = n+1 by ring] at hu
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one, p.split ((n:ℝ)+1/2)]
    linarith only [ih, hu]

theorem upper (hm : 0 ≤ m) (hx : m ≤ k) (hk : (k : ℝ) ≤ m+1)
    (hn : k ≤ n) :
    (∫ t in (0:ℝ)..n, f t) ≤ (∑ i ∈ range n, f i) + f n / 2 + r/4 := by
  have he := p.half_upper hm hx hk hn
  rw [p.split n] at he
  have hh := intervalIntegral.integral_mono_on (μ := volume)
    (show (n:ℝ) ≤ n+1/2 by linarith) (continuous_const.intervalIntegrable _ _)
    (p.cont.intervalIntegrable _ _) (fun t ht => p.mono ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hh
  linarith only [he, hh]

/-- The unit increments vanish before the first active cell. After
that cell, concavity makes them nonincreasing. -/
theorem increments (n : ℕ) : Peak n (step fun i => f i) r := by
  have smp (i : ℕ) : step (fun i : ℕ => f i) i = f (i+1) - f i := by
    simp [step]
  have pos (i : ℕ) : 0 ≤ step (fun i : ℕ => f i) i := by
    rw [smp]
    exact sub_nonneg.mpr (p.mono (by linarith))
  constructor
  · intro i _
    refine ⟨pos i, ?_⟩
    rw [smp]
    have hu := p.growth 1 zero_le_one le_rfl
    simp only [Real.sqrt_one, mul_one] at hu
    rcases le_total (i:ℝ) m with h | h
    · rw [p.initial _ h, sub_zero]
      exact (p.mono (by linarith : (i:ℝ)+1 ≤ m+1)).trans hu
    · have he := p.chord (le_refl m) h (show (i:ℝ) ≤ i+1 by linarith)
      rw [p.initial _ le_rfl, show m+(i+1)-i = m+1 by ring] at he
      linarith only [hu, he]
  · intro i j k hij hjk _
    rcases hij.eq_or_lt with rfl | hij
    · exact min_le_left _ _
    by_cases h : (i:ℝ)+1 ≤ m
    · apply (min_le_left _ _).trans
      rw [smp, p.initial _ h, p.initial _ (by linarith : (i:ℝ) ≤ m), sub_self]
      exact pos j
    apply (min_le_right _ _).trans
    have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hv : (j:ℝ) ≤ k := by exact_mod_cast hjk
    have he := p.chord (by linarith : m ≤ j) hv (show (k:ℝ) ≤ k+1 by linarith)
    rw [show (j:ℝ)+(k+1)-k = j+1 by ring] at he
    rw [smp, smp]
    linarith only [he]

end SublevelProfile

variable {n : ℕ} {f g : ℝ → ℝ} {a b h : ℝ}

def slice (f g : ℝ → ℝ) (i : ℕ) := f i - g i

theorem quadrature (p : SublevelProfile f a (2*h)) (q : SublevelProfile g b (2*h))
    (ha : 0 ≤ a ∧ a ≤ n) (hb : 0 ≤ b ∧ b ≤ n) (hn : f n = g n) :
    (∫ t in (0:ℝ)..n, f t - g t) - 885/1000*h ≤ ∑ i ∈ range n, slice f g (i+1) := by
  have hu := p.upper ha.1 (Nat.le_ceil a) (Nat.ceil_lt_add_one ha.1).le
    (Nat.ceil_le.mpr ha.2)
  have hl := q.lower hb.1 (Nat.le_ceil b) (Nat.ceil_lt_add_one hb.1).le
    (Nat.ceil_le.mpr hb.2)
  have he := sum_range_sub (slice f g) n
  rw [sum_sub_distrib] at he
  have hi : slice f g 0 = 0 := by
    simp only [slice, Nat.cast_zero, p.initial _ ha.1, q.initial _ hb.1, sub_self]
  have hj : slice f g n = 0 := sub_eq_zero.mpr hn
  have he' : (∑ i ∈ range n, slice f g i) = (∑ i ∈ range n, f i) - ∑ i ∈ range n, g i := by
    simp only [slice, sum_sub_distrib]
  rw [hi, hj, sub_zero, sub_eq_zero, he'] at he
  rw [intervalIntegral.integral_sub (p.cont.intervalIntegrable _ _)
    (q.cont.intervalIntegrable _ _), he]
  linarith only [hu, hl, hn]

end FareySmoothing

end QuadratureMod

section GeometryMod

/-!
# Unimodular lattice geometry and hyperbola slice profiles for A262669 H3

Connects the coprime-pair count in a Farey transition strip to disjoint unimodular
slope charts, proving the `SublevelProfile`, branch `Peak`, integral, and endpoint
indicator bounds needed for the zero-sieve proof of `OMA.R_oeis_a262669_R2_H1_R1.H3`.
-/

open Finset MeasureTheory
open scoped Real


namespace FareyWide

/-! ## Section 1: Strip inclusion and disjoint chart assembly -/

def targetSet (n s w : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (n - 1)) ×ˢ (Icc 1 (n - 1))).filter fun p =>
    p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1 * p.2 ∧ p.1 * p.2 < s + w

def chartSet (n s w : ℕ) (A D : ℝ) : Finset (ℕ × ℕ) :=
  (targetSet n s w).filter fun p => A < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ D

lemma R_bounds {n s : ℕ} (hn : 160000 < n)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2) :
    (551 / 1000 : ℝ) * (n : ℝ) < Real.sqrt (s : ℝ) ∧
      Real.sqrt (s : ℝ) < (5515 / 10000 : ℝ) * (n : ℝ) := by
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs1R : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
  have hs2R : (10000 : ℝ) * (s : ℝ) ≤ 3041 * (n : ℝ) ^ 2 := by exact_mod_cast hs2
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := by positivity
  constructor
  · rw [Real.lt_sqrt (by positivity)]
    nlinarith
  · rw [Real.sqrt_lt' (by positivity)]
    nlinarith

lemma strip_mem_target {n s w x y : ℕ} (hn : 160000 < n)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hw : w ≤ n)
    (hcop : x.Coprime y)
    (hx1 : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) < (x : ℝ))
    (hx2 : (x : ℝ) ≤ Real.sqrt (s : ℝ))
    (hprod1 : s ≤ x * y) (hprod2 : x * y < s + w) :
    (x, y) ∈ targetSet n s w := by
  obtain ⟨hR1, hR2⟩ := R_bounds hn hs1 hs2
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hR_pos : (0 : ℝ) < Real.sqrt (s : ℝ) := by linarith
  have hx_big : (2 : ℝ) < (x : ℝ) := by nlinarith
  have hx_ge2 : 2 ≤ x := by
    have : (2 : ℝ) < (x : ℝ) := hx_big
    exact_mod_cast this.le
  have hx_lt_n : (x : ℝ) < (n : ℝ) - 1 := by linarith
  have hx_le_n1 : x ≤ n - 1 := by
    have : (x : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      exact hx_lt_n.le
    exact_mod_cast this
  have hx_le_y : x ≤ y := by
    have hsq : (x : ℝ) ^ 2 ≤ (s : ℝ) := by
      calc (x : ℝ) ^ 2 ≤ (Real.sqrt (s : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hx2 2
        _ = (s : ℝ) := Real.sq_sqrt (by positivity)
    have hxy : (s : ℝ) ≤ (x : ℝ) * (y : ℝ) := by exact_mod_cast hprod1
    have : (x : ℝ) ≤ (y : ℝ) := by nlinarith
    exact_mod_cast this
  have hx_lt_y : x < y := by
    rcases hx_le_y.eq_or_lt with rfl | hlt
    · have h1 : x = 1 := by simpa [Nat.coprime_self] using hcop
      omega
    · exact hlt
  have hy_lt_n1 : (y : ℝ) < (n : ℝ) - 1 := by
    have hxy_lt : (x : ℝ) * (y : ℝ) < (s : ℝ) + (w : ℝ) := by exact_mod_cast hprod2
    have hwR : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw
    have hs_eq : (s : ℝ) = (Real.sqrt (s : ℝ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have h1 : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) * (y : ℝ) < (Real.sqrt (s : ℝ)) ^ 2 + (n : ℝ) := by
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      nlinarith
    have h2 : (69 / 125 : ℝ) * (y : ℝ) < Real.sqrt (s : ℝ) + (n : ℝ) / Real.sqrt (s : ℝ) := by
      have := (lt_div_iff₀ hR_pos).mpr (show (69 / 125 : ℝ) * (y : ℝ) * Real.sqrt (s : ℝ) <
        (Real.sqrt (s : ℝ)) ^ 2 + (n : ℝ) by linarith)
      rw [add_div, sq, mul_div_cancel_right₀ _ hR_pos.ne'] at this
      exact this
    have h3 : (n : ℝ) / Real.sqrt (s : ℝ) < 1000 / 551 := by
      rw [div_lt_iff₀ hR_pos]
      linarith
    linarith
  have hy_le_n1 : y ≤ n - 1 := by
    have : (y : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      exact hy_lt_n1.le
    exact_mod_cast this
  simp only [targetSet, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨by omega, hx_le_n1⟩, ⟨by omega, hy_le_n1⟩⟩, hcop, hx_lt_y, hprod1, hprod2⟩

/-- Pairwise disjoint half-open intervals `(a_i, c_i]` partition into disjoint subsets of `targetSet`. -/
lemma chartSet_disjoint {n s w : ℕ} {A₁ D₁ A₂ D₂ : ℝ} (h : D₁ ≤ A₂) :
    Disjoint (chartSet n s w A₁ D₁) (chartSet n s w A₂ D₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [chartSet, mem_filter] at hp1 hp2
  linarith

lemma mem_foldr_union {α : Type*} [DecidableEq α] {β : Type*} (f : β → Finset α)
    (L : List β) (p : α) :
    p ∈ L.foldr (fun J acc => f J ∪ acc) ∅ ↔ ∃ J ∈ L, p ∈ f J := by
  induction L with
  | nil => simp
  | cons K rest ih =>
    simp only [List.foldr_cons, mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨J, hJ, hp⟩)
      · exact ⟨K, Or.inl rfl, h⟩
      · exact ⟨J, Or.inr hJ, hp⟩
    · rintro ⟨J, rfl | hJ, hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨J, hJ, hp⟩

lemma sum_chartSet_le_target {n s w : ℕ} (L : List (ℝ × ℝ))
    (hord : L.Pairwise (fun I J => J.2 ≤ I.1)) :
    (L.map (fun I => (chartSet n s w I.1 I.2).card)).sum ≤ (targetSet n s w).card := by
  have haux : ∀ M : List (ℝ × ℝ), M.Pairwise (fun I J => J.2 ≤ I.1) →
      (M.foldr (fun I acc => chartSet n s w I.1 I.2 ∪ acc) ∅).card =
        (M.map (fun I => (chartSet n s w I.1 I.2).card)).sum ∧
      M.foldr (fun I acc => chartSet n s w I.1 I.2 ∪ acc) ∅ ⊆ targetSet n s w := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons I tl ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      obtain ⟨hcard, hsub⟩ := ih hpw.2
      have hdisj : Disjoint (chartSet n s w I.1 I.2)
          (tl.foldr (fun J acc => chartSet n s w J.1 J.2 ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro p hpI hpU
        obtain ⟨J, hJ, hpJ⟩ := (mem_foldr_union (fun J : ℝ × ℝ => chartSet n s w J.1 J.2) tl p).mp hpU
        exact (Finset.disjoint_left.mp (chartSet_disjoint (hpw.1 J hJ))) hpJ hpI
      refine ⟨?_, ?_⟩
      · simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        rw [card_union_of_disjoint hdisj, hcard]
      · simp only [List.foldr_cons]
        exact union_subset (filter_subset _ _) hsub
  obtain ⟨hcard, hsub⟩ := haux L hord
  rw [← hcard]
  exact card_le_card hsub

/-! ## Section 2: Hyperbola sublevel functions and SublevelProfile -/

def gCurve (h k : ℕ) (S x : ℝ) : ℝ := (h : ℝ) * x + (k : ℝ) * S / x

def Lval (h k : ℕ) (S : ℝ) : ℝ := 2 * Real.sqrt ((h : ℝ) * (k : ℝ) * S)

def xStar (h k : ℕ) (S : ℝ) : ℝ := Real.sqrt ((k : ℝ) * S / (h : ℝ))

def xLo (h k : ℕ) (S ℓ : ℝ) : ℝ :=
  (ℓ - Real.sqrt (ℓ ^ 2 - (Lval h k S) ^ 2)) / (2 * (h : ℝ))

def xHi (h k : ℕ) (S ℓ : ℝ) : ℝ :=
  (ℓ + Real.sqrt (ℓ ^ 2 - (Lval h k S) ^ 2)) / (2 * (h : ℝ))

def mMin (h k : ℕ) (S A D : ℝ) : ℝ :=
  if xStar h k S < A then gCurve h k S A
  else if D < xStar h k S then gCurve h k S D
  else Lval h k S

def subLen (h k : ℕ) (S A D ℓ : ℝ) : ℝ :=
  if ℓ ≤ mMin h k S A D then 0
  else (min D (xHi h k S ℓ) - max A (xLo h k S ℓ)) / (k : ℝ)

lemma Lval_sq {h k : ℕ} {S : ℝ} (hS : 0 ≤ S) :
    (Lval h k S) ^ 2 = 4 * (h : ℝ) * (k : ℝ) * S := by
  unfold Lval
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

lemma Lval_pos {h k : ℕ} {S : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) :
    0 < Lval h k S := by
  unfold Lval
  have : (0 : ℝ) < (h : ℝ) * (k : ℝ) * S := by positivity
  positivity

lemma xStar_pos {h k : ℕ} {S : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) :
    0 < xStar h k S := by
  unfold xStar
  have : (0 : ℝ) < (k : ℝ) * S / (h : ℝ) := by positivity
  positivity

lemma gCurve_xStar {h k : ℕ} {S : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) :
    gCurve h k S (xStar h k S) = Lval h k S := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < xStar h k S := xStar_pos hh hk hS
  unfold gCurve Lval xStar at *
  have hsq : (Real.sqrt ((k : ℝ) * S / (h : ℝ))) ^ 2 = (k : ℝ) * S / (h : ℝ) :=
    Real.sq_sqrt (by positivity)
  have h1 : (h : ℝ) * Real.sqrt ((k : ℝ) * S / (h : ℝ)) = Real.sqrt ((h : ℝ) * (k : ℝ) * S) := by
    calc (h : ℝ) * Real.sqrt ((k : ℝ) * S / (h : ℝ))
        = Real.sqrt ((h : ℝ) ^ 2) * Real.sqrt ((k : ℝ) * S / (h : ℝ)) := by rw [Real.sqrt_sq hhR.le]
      _ = Real.sqrt ((h : ℝ) ^ 2 * ((k : ℝ) * S / (h : ℝ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((h : ℝ) * (k : ℝ) * S) := by congr 1; field_simp
  have h2 : (k : ℝ) * S / Real.sqrt ((k : ℝ) * S / (h : ℝ)) = Real.sqrt ((h : ℝ) * (k : ℝ) * S) := by
    rw [div_eq_iff hx.ne']
    rw [← Real.sqrt_mul (by positivity)]
    have : (h : ℝ) * (k : ℝ) * S * ((k : ℝ) * S / (h : ℝ)) = ((k : ℝ) * S) ^ 2 := by
      field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  linarith

lemma Lval_le_gCurve {h k : ℕ} {S x : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) (hx : 0 < x) :
    Lval h k S ≤ gCurve h k S x := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : (Lval h k S) ^ 2 ≤ (gCurve h k S x) ^ 2 := by
    rw [Lval_sq hS.le]
    unfold gCurve
    have : ((h : ℝ) * x + (k : ℝ) * S / x) ^ 2 - 4 * (h : ℝ) * (k : ℝ) * S =
        ((h : ℝ) * x - (k : ℝ) * S / x) ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg ((h : ℝ) * x - (k : ℝ) * S / x)]
  have hg_nonneg : 0 ≤ gCurve h k S x := by unfold gCurve; positivity
  nlinarith [Lval_pos hh hk hS]

lemma gCurve_le_iff {h k : ℕ} {S x ℓ : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) (hx : 0 < x) :
    gCurve h k S x ≤ ℓ ↔ Lval h k S ≤ ℓ ∧ xLo h k S ℓ ≤ x ∧ x ≤ xHi h k S ℓ := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hLpos := Lval_pos hh hk hS
  have hLsq := Lval_sq (h := h) (k := k) hS.le
  constructor
  · intro hg
    have hL : Lval h k S ≤ ℓ := (Lval_le_gCurve hh hk hS hx).trans hg
    have hdisc : 0 ≤ ℓ ^ 2 - (Lval h k S) ^ 2 := by nlinarith
    have hquad : (2 * (h : ℝ) * x - ℓ) ^ 2 ≤ ℓ ^ 2 - (Lval h k S) ^ 2 := by
      unfold gCurve at hg
      have hmul : (h : ℝ) * x ^ 2 + (k : ℝ) * S ≤ ℓ * x := by
        have := mul_le_mul_of_nonneg_right hg hx.le
        field_simp at this
        linarith
      nlinarith [hLsq]
    have habs : |2 * (h : ℝ) * x - ℓ| ≤ Real.sqrt (ℓ ^ 2 - (Lval h k S) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hquad
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    refine ⟨hL, ?_, ?_⟩
    · unfold xLo; rw [div_le_iff₀ (by positivity)]; linarith
    · unfold xHi; rw [le_div_iff₀ (by positivity)]; linarith
  · rintro ⟨hL, hlo, hhi⟩
    have hdisc : 0 ≤ ℓ ^ 2 - (Lval h k S) ^ 2 := by nlinarith
    unfold xLo at hlo
    unfold xHi at hhi
    rw [div_le_iff₀ (by positivity)] at hlo
    rw [le_div_iff₀ (by positivity)] at hhi
    have habs : (2 * (h : ℝ) * x - ℓ) ^ 2 ≤ (Real.sqrt (ℓ ^ 2 - (Lval h k S) ^ 2)) ^ 2 := by
      nlinarith
    rw [Real.sq_sqrt hdisc] at habs
    unfold gCurve
    have hmul : (h : ℝ) * x ^ 2 + (k : ℝ) * S ≤ ℓ * x := by nlinarith [hLsq]
    have := (div_le_iff₀ hx).mpr hmul
    field_simp at this ⊢
    linarith

lemma xLo_eq_xStar {h k : ℕ} {S : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) :
    xLo h k S (Lval h k S) = xStar h k S := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold xLo Lval xStar
  simp only [sub_self, Real.sqrt_zero, sub_zero]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [div_eq_iff hhR.ne']
  calc Real.sqrt ((h : ℝ) * (k : ℝ) * S)
      = Real.sqrt (((k : ℝ) * S / (h : ℝ)) * (h : ℝ) ^ 2) := by congr 1; field_simp
    _ = Real.sqrt ((k : ℝ) * S / (h : ℝ)) * Real.sqrt ((h : ℝ) ^ 2) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt ((k : ℝ) * S / (h : ℝ)) * (h : ℝ) := by rw [Real.sqrt_sq hhR.le]

lemma xHi_eq_xStar {h k : ℕ} {S : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) :
    xHi h k S (Lval h k S) = xStar h k S := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold xHi Lval xStar
  simp only [sub_self, Real.sqrt_zero, add_zero]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [div_eq_iff hhR.ne']
  calc Real.sqrt ((h : ℝ) * (k : ℝ) * S)
      = Real.sqrt (((k : ℝ) * S / (h : ℝ)) * (h : ℝ) ^ 2) := by congr 1; field_simp
    _ = Real.sqrt ((k : ℝ) * S / (h : ℝ)) * Real.sqrt ((h : ℝ) ^ 2) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt ((k : ℝ) * S / (h : ℝ)) * (h : ℝ) := by rw [Real.sqrt_sq hhR.le]

lemma xLo_le_xStar {h k : ℕ} {S ℓ : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hL : Lval h k S ≤ ℓ) : xLo h k S ℓ ≤ xStar h k S := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hLpos := Lval_pos hh hk hS
  have hdisc : 0 ≤ ℓ ^ 2 - (Lval h k S) ^ 2 := by nlinarith
  have h1 : ℓ - Lval h k S ≤ Real.sqrt (ℓ ^ 2 - (Lval h k S) ^ 2) := by
    rw [← Real.sqrt_sq (sub_nonneg.mpr hL)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h2 : xLo h k S ℓ ≤ Lval h k S / (2 * (h : ℝ)) := by
    unfold xLo
    rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have h3 : Lval h k S / (2 * (h : ℝ)) = xStar h k S := by
    have := xLo_eq_xStar hh hk hS
    unfold xLo at this
    simpa [sub_self] using this
  linarith

lemma xStar_le_xHi {h k : ℕ} {S ℓ : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hL : Lval h k S ≤ ℓ) : xStar h k S ≤ xHi h k S ℓ := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hLpos := Lval_pos hh hk hS
  have hdisc : 0 ≤ ℓ ^ 2 - (Lval h k S) ^ 2 := by nlinarith
  have h3 : Lval h k S / (2 * (h : ℝ)) = xStar h k S := by
    have := xHi_eq_xStar hh hk hS
    unfold xHi at this
    simpa [sub_self] using this
  unfold xHi
  rw [← h3, div_le_div_iff_of_pos_right (by positivity)]
  linarith [Real.sqrt_nonneg (ℓ ^ 2 - (Lval h k S) ^ 2)]

lemma xLo_gCurve {h k : ℕ} {S x : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hx : 0 < x) (hxle : x ≤ xStar h k S) : xLo h k S (gCurve h k S x) = x := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hLsq := Lval_sq (h := h) (k := k) hS.le
  have hle : (h : ℝ) * x ≤ (k : ℝ) * S / x := by
    have hsq : x ^ 2 ≤ (k : ℝ) * S / (h : ℝ) := by
      calc x ^ 2 ≤ (xStar h k S) ^ 2 := pow_le_pow_left₀ hx.le hxle 2
        _ = (k : ℝ) * S / (h : ℝ) := Real.sq_sqrt (by positivity)
    rw [le_div_iff₀ hx]
    have := (le_div_iff₀ hhR).mp hsq
    nlinarith
  have hident : (gCurve h k S x) ^ 2 - (Lval h k S) ^ 2 = ((k : ℝ) * S / x - (h : ℝ) * x) ^ 2 := by
    rw [hLsq]; unfold gCurve; field_simp; ring
  unfold xLo
  rw [hident, Real.sqrt_sq (sub_nonneg.mpr hle)]
  unfold gCurve
  field_simp
  ring

lemma xHi_gCurve {h k : ℕ} {S x : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hx : 0 < x) (hxge : xStar h k S ≤ x) : xHi h k S (gCurve h k S x) = x := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hLsq := Lval_sq (h := h) (k := k) hS.le
  have hge : (k : ℝ) * S / x ≤ (h : ℝ) * x := by
    have hsq : (k : ℝ) * S / (h : ℝ) ≤ x ^ 2 := by
      calc (k : ℝ) * S / (h : ℝ) = (xStar h k S) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ x ^ 2 := pow_le_pow_left₀ (xStar_pos hh hk hS).le hxge 2
    rw [div_le_iff₀ hx]
    have := (div_le_iff₀ hhR).mp hsq
    nlinarith
  have hident : (gCurve h k S x) ^ 2 - (Lval h k S) ^ 2 = ((h : ℝ) * x - (k : ℝ) * S / x) ^ 2 := by
    rw [hLsq]; unfold gCurve; field_simp; ring
  unfold xHi
  rw [hident, Real.sqrt_sq (sub_nonneg.mpr hge)]
  unfold gCurve
  field_simp
  ring

/-- `ℓ ↦ √(ℓ^2 - L^2)` is concave on `[L, ∞)`. -/
lemma sqrt_sq_sub_concave {L : ℝ} (hL : 0 ≤ L) :
    ConcaveOn ℝ (Set.Ici L) (fun t => Real.sqrt (t ^ 2 - L ^ 2)) := by
  refine ⟨convex_Ici L, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  have hdx : 0 ≤ x ^ 2 - L ^ 2 := by nlinarith
  have hdy : 0 ≤ y ^ 2 - L ^ 2 := by nlinarith
  have hcomb : L ≤ a * x + b * y := by nlinarith
  have hdc : 0 ≤ (a * x + b * y) ^ 2 - L ^ 2 := by nlinarith
  have hcs : Real.sqrt (x ^ 2 - L ^ 2) * Real.sqrt (y ^ 2 - L ^ 2) ≤ x * y - L ^ 2 := by
    have hxy : L ^ 2 ≤ x * y := by nlinarith
    have hsq : (Real.sqrt (x ^ 2 - L ^ 2) * Real.sqrt (y ^ 2 - L ^ 2)) ^ 2 ≤ (x * y - L ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hdx, Real.sq_sqrt hdy]
      nlinarith [sq_nonneg (x - y)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (x ^ 2 - L ^ 2)) (Real.sqrt_nonneg (y ^ 2 - L ^ 2))]
  have hsq2 : (a * Real.sqrt (x ^ 2 - L ^ 2) + b * Real.sqrt (y ^ 2 - L ^ 2)) ^ 2 ≤
      (a * x + b * y) ^ 2 - L ^ 2 := by
    have h1 : (a * Real.sqrt (x ^ 2 - L ^ 2) + b * Real.sqrt (y ^ 2 - L ^ 2)) ^ 2 =
        a ^ 2 * (Real.sqrt (x ^ 2 - L ^ 2)) ^ 2 + b ^ 2 * (Real.sqrt (y ^ 2 - L ^ 2)) ^ 2 +
          2 * a * b * (Real.sqrt (x ^ 2 - L ^ 2) * Real.sqrt (y ^ 2 - L ^ 2)) := by ring
    rw [h1, Real.sq_sqrt hdx, Real.sq_sqrt hdy]
    have hab_eq : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
    have h2 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * a * b by positivity)
    nlinarith [hab_eq]
  have hrhs := Real.sqrt_le_sqrt hsq2
  rwa [Real.sqrt_sq (by positivity)] at hrhs

lemma xHi_concave {h k : ℕ} {S : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) :
    ConcaveOn ℝ (Set.Ici (Lval h k S)) (xHi h k S) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hsq := sqrt_sq_sub_concave (Lval_pos hh hk hS).le
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  have hc := hsq.2 hx hy ha hb hab
  simp only [smul_eq_mul, xHi] at hc ⊢
  have hden : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hden]
  linarith

lemma neg_xLo_concave {h k : ℕ} {S : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) :
    ConcaveOn ℝ (Set.Ici (Lval h k S)) (fun ℓ => -xLo h k S ℓ) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hsq := sqrt_sq_sub_concave (Lval_pos hh hk hS).le
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  have hc := hsq.2 hx hy ha hb hab
  simp only [smul_eq_mul, xLo] at hc ⊢
  have hden : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have hrew : ∀ t : ℝ, -((t - Real.sqrt (t ^ 2 - Lval h k S ^ 2)) / (2 * (h : ℝ))) =
      (Real.sqrt (t ^ 2 - Lval h k S ^ 2) - t) / (2 * (h : ℝ)) := fun t => by ring
  rw [hrew, hrew, hrew]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hden]
  linarith

lemma xHi_mono {h k : ℕ} {S : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) :
    MonotoneOn (xHi h k S) (Set.Ici (Lval h k S)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hL := (Lval_pos hh hk hS).le
  unfold xHi
  rw [div_le_div_iff_of_pos_right (by positivity)]
  have : Real.sqrt (x ^ 2 - Lval h k S ^ 2) ≤ Real.sqrt (y ^ 2 - Lval h k S ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith

lemma xLo_anti {h k : ℕ} {S : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S) :
    AntitoneOn (xLo h k S) (Set.Ici (Lval h k S)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hL := Lval_pos hh hk hS
  unfold xLo
  rw [div_le_div_iff_of_pos_right (by positivity)]
  have hdx : 0 ≤ x ^ 2 - Lval h k S ^ 2 := by nlinarith
  have hdy : 0 ≤ y ^ 2 - Lval h k S ^ 2 := by nlinarith
  set sx := Real.sqrt (x ^ 2 - Lval h k S ^ 2)
  set sy := Real.sqrt (y ^ 2 - Lval h k S ^ 2)
  have hsx_le : sx ≤ x := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ x)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsy_le : sy ≤ y := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ y)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hdiff : (sy - sx) * (sy + sx) = (y - x) * (y + x) := by
    have : sy ^ 2 - sx ^ 2 = y ^ 2 - x ^ 2 := by
      rw [Real.sq_sqrt hdy, Real.sq_sqrt hdx]; ring
    linarith
  have hsum_nonneg : 0 ≤ sy + sx := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases hsum_nonneg.eq_or_lt with hzero | hpos
  · have hsx0 : sx = 0 := by linarith [Real.sqrt_nonneg (x ^ 2 - Lval h k S ^ 2), Real.sqrt_nonneg (y ^ 2 - Lval h k S ^ 2)]
    have hsy0 : sy = 0 := by linarith
    have hxy0 : (y - x) * (y + x) = 0 := by
      rw [← hdiff, hsx0, hsy0]; ring
    have hyx : 0 < y + x := by linarith
    have : y = x := by nlinarith
    linarith
  · have hmul : (y - x) * (sy + sx) ≤ (sy - sx) * (sy + sx) := by
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hxy)
    have : y - x ≤ sy - sx := le_of_mul_le_mul_right hmul hpos
    linarith

lemma mMin_ge_Lval {h k : ℕ} {S A D : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D) : Lval h k S ≤ mMin h k S A D := by
  unfold mMin
  split_ifs
  · exact Lval_le_gCurve hh hk hS hA
  · exact Lval_le_gCurve hh hk hS (hA.trans_le hAD)
  · exact le_rfl

lemma gCurve_anti_left {h k : ℕ} {S x y : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ xStar h k S) :
    gCurve h k S y ≤ gCurve h k S x := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : y ^ 2 ≤ (k : ℝ) * S / (h : ℝ) := by
    calc y ^ 2 ≤ (xStar h k S) ^ 2 := pow_le_pow_left₀ (hx.le.trans hxy) hy 2
      _ = (k : ℝ) * S / (h : ℝ) := Real.sq_sqrt (by positivity)
  have hmul : (h : ℝ) * (x * y) ≤ (k : ℝ) * S := by
    have := (le_div_iff₀ hhR).mp hsq
    nlinarith [mul_le_mul_of_nonneg_right hxy (hx.le.trans hxy)]
  unfold gCurve
  have hy0 : 0 < y := hx.trans_le hxy
  have hdiff : (h : ℝ) * x + (k : ℝ) * S / x - ((h : ℝ) * y + (k : ℝ) * S / y) =
      (y - x) * ((k : ℝ) * S - (h : ℝ) * (x * y)) / (x * y) := by
    field_simp; ring
  have hnn : 0 ≤ (y - x) * ((k : ℝ) * S - (h : ℝ) * (x * y)) / (x * y) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hmul)) (mul_pos hx hy0).le
  linarith

lemma gCurve_mono_right {h k : ℕ} {S x y : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hx : xStar h k S ≤ x) (hxy : x ≤ y) :
    gCurve h k S x ≤ gCurve h k S y := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 < x := (xStar_pos hh hk hS).trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hsq : (k : ℝ) * S / (h : ℝ) ≤ x ^ 2 := by
    calc (k : ℝ) * S / (h : ℝ) = (xStar h k S) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ x ^ 2 := pow_le_pow_left₀ (xStar_pos hh hk hS).le hx 2
  have hmul : (k : ℝ) * S ≤ (h : ℝ) * (x * y) := by
    have := (div_le_iff₀ hhR).mp hsq
    nlinarith [mul_le_mul_of_nonneg_left hxy hx0.le]
  unfold gCurve
  have hdiff : (h : ℝ) * y + (k : ℝ) * S / y - ((h : ℝ) * x + (k : ℝ) * S / x) =
      (y - x) * ((h : ℝ) * (x * y) - (k : ℝ) * S) / (x * y) := by
    field_simp; ring
  have hnn : 0 ≤ (y - x) * ((h : ℝ) * (x * y) - (k : ℝ) * S) / (x * y) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hmul)) (mul_pos hx0 hy0).le
  linarith

lemma mMin_le_gCurve {h k : ℕ} {S A D x : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hx : x ∈ Set.Icc A D) : mMin h k S A D ≤ gCurve h k S x := by
  unfold mMin
  split_ifs with h1 h2
  · exact gCurve_mono_right hh hk hS h1.le hx.1
  · exact gCurve_anti_left hh hk hS (hA.trans_le hx.1) hx.2 h2.le
  · exact Lval_le_gCurve hh hk hS (hA.trans_le hx.1)

lemma gCurve_le_max_endpoints {h k : ℕ} {S A D x : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hx : x ∈ Set.Icc A D) :
    gCurve h k S x ≤ max (gCurve h k S A) (gCurve h k S D) := by
  rcases le_total x (xStar h k S) with hle | hge
  · exact (gCurve_anti_left hh hk hS hA hx.1 hle).trans (le_max_left _ _)
  · exact (gCurve_mono_right hh hk hS hge hx.2).trans (le_max_right _ _)

lemma subLen_at_mMin {h k : ℕ} {S A D : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D) :
    min D (xHi h k S (mMin h k S A D)) - max A (xLo h k S (mMin h k S A D)) = 0 := by
  unfold mMin
  split_ifs with h1 h2
  · rw [xHi_gCurve hh hk hS hA h1.le, min_eq_right hAD]
    have hlo : xLo h k S (gCurve h k S A) ≤ A :=
      (xLo_le_xStar hh hk hS (Lval_le_gCurve hh hk hS hA)).trans h1.le
    rw [max_eq_left hlo, sub_self]
  · rw [xLo_gCurve hh hk hS (hA.trans_le hAD) h2.le, max_eq_right hAD]
    have hhi : D ≤ xHi h k S (gCurve h k S D) :=
      h2.le.trans (xStar_le_xHi hh hk hS (Lval_le_gCurve hh hk hS (hA.trans_le hAD)))
    rw [min_eq_left hhi, sub_self]
  · push Not at h1 h2
    rw [xHi_eq_xStar hh hk hS, xLo_eq_xStar hh hk hS, min_eq_right h2, max_eq_right h1, sub_self]

lemma subLen_eq_max {h k : ℕ} {S A D ℓ : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D) :
    subLen h k S A D ℓ =
      if mMin h k S A D ≤ ℓ then (min D (xHi h k S ℓ) - max A (xLo h k S ℓ)) / (k : ℝ) else 0 := by
  unfold subLen
  rcases lt_trichotomy ℓ (mMin h k S A D) with hlt | rfl | hgt
  · rw [if_pos hlt.le, if_neg (not_le_of_gt hlt)]
  · rw [if_pos le_rfl, if_pos le_rfl, subLen_at_mMin hh hk hS hA hAD, zero_div]
  · rw [if_neg (not_le_of_gt hgt), if_pos hgt.le]

lemma subLen_ge_zero_on_Ici {h k : ℕ} {S A D ℓ : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D) (hℓ : mMin h k S A D ≤ ℓ) :
    max A (xLo h k S ℓ) ≤ min D (xHi h k S ℓ) := by
  have hm := mMin_ge_Lval hh hk hS hA hAD
  have h1 := xHi_mono hh hk hS hm (hm.trans hℓ) hℓ
  have h2 := xLo_anti hh hk hS hm (hm.trans hℓ) hℓ
  have h3 := subLen_at_mMin hh hk hS hA hAD
  have hmin : min D (xHi h k S (mMin h k S A D)) ≤ min D (xHi h k S ℓ) := min_le_min_left D h1
  have hmax : max A (xLo h k S ℓ) ≤ max A (xLo h k S (mMin h k S A D)) := max_le_max_left A h2
  linarith

lemma subLen_continuous {h k : ℕ} {S A D : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D) : Continuous (subLen h k S A D) := by
  have hcont_r : Continuous (fun ℓ : ℝ => (min D (xHi h k S ℓ) - max A (xLo h k S ℓ)) / (k : ℝ)) := by
    unfold xHi xLo
    fun_prop
  have heq : subLen h k S A D = fun ℓ =>
      if ℓ ≤ mMin h k S A D then 0 else (min D (xHi h k S ℓ) - max A (xLo h k S ℓ)) / (k : ℝ) := rfl
  rw [heq]
  apply Continuous.if_le continuous_const hcont_r continuous_id continuous_const
  intro ℓ hℓ
  simp only [id_eq] at hℓ
  rw [hℓ, subLen_at_mMin hh hk hS hA hAD, zero_div]

lemma subLen_mono {h k : ℕ} {S A D : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D) : Monotone (subLen h k S A D) := by
  intro x y hxy
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hm := mMin_ge_Lval hh hk hS hA hAD
  rw [subLen_eq_max hh hk hS hA hAD, subLen_eq_max hh hk hS hA hAD]
  split_ifs with hx hy hy
  · rw [div_le_div_iff_of_pos_right hkR]
    have h1 := xHi_mono hh hk hS (hm.trans hx) (hm.trans hy) hxy
    have h2 := xLo_anti hh hk hS (hm.trans hx) (hm.trans hy) hxy
    have hmin : min D (xHi h k S x) ≤ min D (xHi h k S y) := min_le_min_left D h1
    have hmax : max A (xLo h k S y) ≤ max A (xLo h k S x) := max_le_max_left A h2
    linarith
  · exact absurd (hx.trans hxy) hy
  · exact div_nonneg (sub_nonneg.mpr (subLen_ge_zero_on_Ici hh hk hS hA hAD hy)) hkR.le
  · exact le_rfl

lemma subLen_concave {h k : ℕ} {S A D : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D) :
    ConcaveOn ℝ (Set.Ici (mMin h k S A D)) (subLen h k S A D) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hm := mMin_ge_Lval hh hk hS hA hAD
  have hc_hi := xHi_concave hh hk hS
  have hc_lo := neg_xLo_concave hh hk hS
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [Set.mem_Ici] at hx hy
  have hcomb : mMin h k S A D ≤ a * x + b * y := by
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * mMin h k S A D + b * mMin h k S A D = mMin h k S A D := by
      rw [← add_mul, hab, one_mul]
    linarith
  simp only [smul_eq_mul]
  rw [subLen_eq_max hh hk hS hA hAD, subLen_eq_max hh hk hS hA hAD, subLen_eq_max hh hk hS hA hAD]
  rw [if_pos hx, if_pos hy, if_pos hcomb]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hkR]
  have h1 : a * min D (xHi h k S x) + b * min D (xHi h k S y) ≤ min D (xHi h k S (a * x + b * y)) := by
    apply le_min
    · nlinarith [min_le_left D (xHi h k S x), min_le_left D (xHi h k S y)]
    · have hc := hc_hi.2 (hm.trans hx) (hm.trans hy) ha hb hab
      simp only [smul_eq_mul] at hc
      nlinarith [min_le_right D (xHi h k S x), min_le_right D (xHi h k S y)]
  have h2 : a * (-max A (xLo h k S x)) + b * (-max A (xLo h k S y)) ≤ -max A (xLo h k S (a * x + b * y)) := by
    rw [le_neg, max_le_iff]
    constructor
    · nlinarith [le_max_left A (xLo h k S x), le_max_left A (xLo h k S y)]
    · have hc := hc_lo.2 (hm.trans hx) (hm.trans hy) ha hb hab
      simp only [smul_eq_mul] at hc
      nlinarith [le_max_right A (xLo h k S x), le_max_right A (xLo h k S y)]
  linarith

/-- Concavity increment bound: for a concave function on `[L, ∞)`, increments decrease with basepoint. -/
lemma concave_increment_le {f : ℝ → ℝ} {L m t : ℝ} (hc : ConcaveOn ℝ (Set.Ici L) f)
    (hLm : L ≤ m) (ht : 0 ≤ t) : f (m + t) - f m ≤ f (L + t) - f L := by
  rcases hLm.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  let lam := (m - L) / (m - L + t)
  have hden : 0 < m - L + t := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hLm) hden.le
  have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1 := hc.2 (Set.mem_Ici.mpr le_rfl) (by simp; linarith : m + t ∈ Set.Ici L)
    (sub_nonneg.mpr hlam1) hlam0 (by ring)
  have h2 := hc.2 (Set.mem_Ici.mpr le_rfl) (by simp; linarith : m + t ∈ Set.Ici L)
    hlam0 (sub_nonneg.mpr hlam1) (by ring)
  simp only [smul_eq_mul] at h1 h2
  have hcomb1 : (1 - lam) * L + lam * (m + t) = m := by
    unfold lam; field_simp; ring
  have hcomb2 : lam * L + (1 - lam) * (m + t) = L + t := by
    unfold lam; field_simp; ring
  rw [hcomb1] at h1
  rw [hcomb2] at h2
  linarith

lemma subLen_growth {h k : ℕ} {S A D H : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D) (hH0 : 0 ≤ H)
    (hH : 2 * Lval h k S + 1 ≤ 4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H ^ 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    subLen h k S A D (mMin h k S A D + t) ≤
      (2 * (if D ≤ xStar h k S then (1 / 2 : ℝ) else 1) * H) * Real.sqrt t := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hLpos := Lval_pos hh hk hS
  have hm := mMin_ge_Lval hh hk hS hA hAD
  rw [subLen_eq_max hh hk hS hA hAD, if_pos (by linarith : mMin h k S A D ≤ mMin h k S A D + t)]
  -- Bound √(2*L*t + t^2) ≤ 2*h*k*H*√t
  have hrad_le : Real.sqrt (2 * Lval h k S * t + t ^ 2) ≤ 2 * (h : ℝ) * (k : ℝ) * H * Real.sqrt t := by
    have hsq : 2 * Lval h k S * t + t ^ 2 ≤ (2 * (h : ℝ) * (k : ℝ) * H * Real.sqrt t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht0]
      have : 2 * Lval h k S * t + t ^ 2 ≤ (2 * Lval h k S + 1) * t := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right hH ht0
      nlinarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  have hdisc_eq : (Lval h k S + t) ^ 2 - (Lval h k S) ^ 2 = 2 * Lval h k S * t + t ^ 2 := by ring
  -- Split into three cases matching mMin
  by_cases hDle : D ≤ xStar h k S
  · rw [if_pos hDle]
    have hNot1 : ¬ (xStar h k S < A) := by linarith
    have hm_eq : mMin h k S A D = gCurve h k S D := by
      unfold mMin
      rw [if_neg hNot1]
      rcases hDle.eq_or_lt with hEq | hLt
      · rw [if_neg (not_lt.mpr hEq.ge), hEq, gCurve_xStar hh hk hS]
      · rw [if_pos hLt]
    have hxlo_m : xLo h k S (mMin h k S A D) = D := by
      rw [hm_eq]; exact xLo_gCurve hh hk hS (hA.trans_le hAD) hDle
    have hstep : min D (xHi h k S (mMin h k S A D + t)) - max A (xLo h k S (mMin h k S A D + t)) ≤
        (-xLo h k S (mMin h k S A D + t)) - (-xLo h k S (mMin h k S A D)) := by
      linarith [min_le_left D (xHi h k S (mMin h k S A D + t)),
        le_max_right A (xLo h k S (mMin h k S A D + t)), hxlo_m]
    have hinc := concave_increment_le (neg_xLo_concave hh hk hS) hm ht0
    have hlval_inc : (-xLo h k S (Lval h k S + t)) - (-xLo h k S (Lval h k S)) =
        (Real.sqrt (2 * Lval h k S * t + t ^ 2) - t) / (2 * (h : ℝ)) := by
      unfold xLo
      rw [sub_self, Real.sqrt_zero, sub_zero, hdisc_eq]
      ring
    have hbound : (min D (xHi h k S (mMin h k S A D + t)) - max A (xLo h k S (mMin h k S A D + t))) / (k : ℝ) ≤
        Real.sqrt (2 * Lval h k S * t + t ^ 2) / (2 * (h : ℝ) * (k : ℝ)) := by
      rw [div_le_iff₀ hkR]
      calc min D (xHi h k S (mMin h k S A D + t)) - max A (xLo h k S (mMin h k S A D + t))
          ≤ (Real.sqrt (2 * Lval h k S * t + t ^ 2) - t) / (2 * (h : ℝ)) := by linarith
        _ ≤ Real.sqrt (2 * Lval h k S * t + t ^ 2) / (2 * (h : ℝ)) := by
            rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
        _ = Real.sqrt (2 * Lval h k S * t + t ^ 2) / (2 * (h : ℝ) * (k : ℝ)) * (k : ℝ) := by
            field_simp
    have hfin : Real.sqrt (2 * Lval h k S * t + t ^ 2) / (2 * (h : ℝ) * (k : ℝ)) ≤
        H * Real.sqrt t := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  · rw [if_neg hDle]
    -- General case: min D (xHi (m+t)) - max A (xLo (m+t)) ≤ (xHi (m+t) - xHi m) + (-xLo (m+t) - (-xLo m))
    have h0 := subLen_at_mMin hh hk hS hA hAD
    have h1 : min D (xHi h k S (mMin h k S A D + t)) - min D (xHi h k S (mMin h k S A D)) ≤
        xHi h k S (mMin h k S A D + t) - xHi h k S (mMin h k S A D) := by
      have hm1 := xHi_mono hh hk hS hm (hm.trans (by linarith)) (by linarith : mMin h k S A D ≤ mMin h k S A D + t)
      rcases le_total D (xHi h k S (mMin h k S A D)) with hle | hge
      · rw [min_eq_left hle, min_eq_left (hle.trans hm1), sub_self]
        exact sub_nonneg.mpr hm1
      · rw [min_eq_right hge]
        linarith [min_le_right D (xHi h k S (mMin h k S A D + t))]
    have h2 : max A (xLo h k S (mMin h k S A D)) - max A (xLo h k S (mMin h k S A D + t)) ≤
        (-xLo h k S (mMin h k S A D + t)) - (-xLo h k S (mMin h k S A D)) := by
      have hm2 := xLo_anti hh hk hS hm (hm.trans (by linarith)) (by linarith : mMin h k S A D ≤ mMin h k S A D + t)
      rcases le_total (xLo h k S (mMin h k S A D)) A with hle | hge
      · rw [max_eq_left hle, max_eq_left (hm2.trans hle), sub_self]
        linarith
      · rw [max_eq_right hge]
        linarith [le_max_right A (xLo h k S (mMin h k S A D + t))]
    have hinc1 := concave_increment_le (xHi_concave hh hk hS) hm ht0
    have hinc2 := concave_increment_le (neg_xLo_concave hh hk hS) hm ht0
    have hsum_inc : (xHi h k S (Lval h k S + t) - xHi h k S (Lval h k S)) +
        ((-xLo h k S (Lval h k S + t)) - (-xLo h k S (Lval h k S))) =
        Real.sqrt (2 * Lval h k S * t + t ^ 2) / (h : ℝ) := by
      unfold xHi xLo
      rw [sub_self, Real.sqrt_zero, add_zero, sub_zero, hdisc_eq]
      ring
    rw [div_le_iff₀ hkR]
    have hcomb : min D (xHi h k S (mMin h k S A D + t)) - max A (xLo h k S (mMin h k S A D + t)) ≤
        Real.sqrt (2 * Lval h k S * t + t ^ 2) / (h : ℝ) := by
      linarith
    have hfin : Real.sqrt (2 * Lval h k S * t + t ^ 2) / (h : ℝ) ≤
        2 * 1 * H * Real.sqrt t * (k : ℝ) := by
      rw [div_le_iff₀ hhR]
      linarith
    linarith

theorem subLen_profile {h k : ℕ} {S A D H : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D) (hH0 : 0 ≤ H)
    (hH : 2 * Lval h k S + 1 ≤ 4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H ^ 2) :
    FareySmoothing.SublevelProfile (subLen h k S A D) (mMin h k S A D)
      (2 * ((if D ≤ xStar h k S then (1 / 2 : ℝ) else 1) * H)) where
  cont := subLen_continuous hh hk hS hA hAD
  mono := subLen_mono hh hk hS hA hAD
  initial _ hx := if_pos hx
  concave := subLen_concave hh hk hS hA hAD
  growth _ ht0 ht1 := by
    have := subLen_growth hh hk hS hA hAD hH0 hH ht0 ht1
    linarith

lemma subLen_const_top {h k : ℕ} {S A D ℓ : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D)
    (hℓA : gCurve h k S A ≤ ℓ) (hℓD : gCurve h k S D ≤ ℓ) :
    subLen h k S A D ℓ = (D - A) / (k : ℝ) := by
  have hm : mMin h k S A D ≤ ℓ := (mMin_le_gCurve hh hk hS hA ⟨le_rfl, hAD⟩).trans hℓA
  have h1 := (gCurve_le_iff hh hk hS hA).mp hℓA
  have h2 := (gCurve_le_iff hh hk hS (hA.trans_le hAD)).mp hℓD
  rw [subLen_eq_max hh hk hS hA hAD, if_pos hm]
  rw [min_eq_left h2.2.2, max_eq_left h1.2.1]

/-! ## Section 3: Branch decomposition and variation bounds -/

lemma subLen_eq_max_zero {h k : ℕ} {S A D ℓ : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D) (hL : Lval h k S ≤ ℓ) :
    subLen h k S A D ℓ = max 0 (min D (xHi h k S ℓ) - max A (xLo h k S ℓ)) / (k : ℝ) := by
  rw [subLen_eq_max hh hk hS hA hAD]
  split_ifs with hm
  · rw [max_eq_right (sub_nonneg.mpr (subLen_ge_zero_on_Ici hh hk hS hA hAD hm))]
  · push Not at hm
    symm
    rw [div_eq_zero_iff]
    left
    rw [max_eq_left]
    -- Since ℓ < mMin, [A, D] and [xLo ℓ, xHi ℓ] have empty interior intersection
    by_contra! hpos
    have hlt : max A (xLo h k S ℓ) < min D (xHi h k S ℓ) := by linarith
    set xm := (max A (xLo h k S ℓ) + min D (xHi h k S ℓ)) / 2
    have hxmA : A ≤ xm := by dsimp only [xm]; linarith [le_max_left A (xLo h k S ℓ)]
    have hxmD : xm ≤ D := by dsimp only [xm]; linarith [min_le_left D (xHi h k S ℓ)]
    have hxmlo : xLo h k S ℓ ≤ xm := by dsimp only [xm]; linarith [le_max_right A (xLo h k S ℓ)]
    have hxmhi : xm ≤ xHi h k S ℓ := by dsimp only [xm]; linarith [min_le_right D (xHi h k S ℓ)]
    have hg : gCurve h k S xm ≤ ℓ :=
      (gCurve_le_iff hh hk hS (hA.trans_le hxmA)).mpr ⟨hL, hxmlo, hxmhi⟩
    have hmle := mMin_le_gCurve hh hk hS hA ⟨hxmA, hxmD⟩
    linarith

lemma subLen_add_split {h k : ℕ} {S A M D ℓ : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAM : A ≤ M) (hMD : M ≤ D) :
    subLen h k S A D ℓ = subLen h k S A M ℓ + subLen h k S M D ℓ := by
  by_cases hL : Lval h k S ≤ ℓ
  · rw [subLen_eq_max_zero hh hk hS hA (hAM.trans hMD) hL,
      subLen_eq_max_zero hh hk hS hA hAM hL,
      subLen_eq_max_zero hh hk hS (hA.trans_le hAM) hMD hL, ← add_div]
    congr 1
    have hlo_hi : xLo h k S ℓ ≤ xHi h k S ℓ :=
      (xLo_le_xStar hh hk hS hL).trans (xStar_le_xHi hh hk hS hL)
    set a := xLo h k S ℓ
    set b := xHi h k S ℓ
    -- Elementary interval-length additivity for [a, b] ∩ [A, D] = ([a, b] ∩ [A, M]) ∪ ([a, b] ∩ [M, D])
    rcases le_total b A with h1 | h1
    · simp [min_eq_right (h1.trans hAM), min_eq_right (h1.trans (hAM.trans hMD)),
        max_eq_left (hlo_hi.trans h1), max_eq_left (hlo_hi.trans (h1.trans hAM)),
        max_eq_left (show b - A ≤ 0 by linarith), max_eq_left (show b - M ≤ 0 by linarith)]
    · rcases le_total D a with h2 | h2
      · simp [max_eq_right (hAM.trans (hMD.trans h2)), max_eq_right (hMD.trans h2),
          min_eq_left (h2.trans hlo_hi), min_eq_left (hMD.trans (h2.trans hlo_hi)),
          max_eq_left (show D - a ≤ 0 by linarith), max_eq_left (show M - a ≤ 0 by linarith)]
      · rcases le_total M a with h3 | h3
        · have hMA : A ≤ a := hAM.trans h3
          rw [max_eq_right hMA, max_eq_right h3,
            max_eq_left (show min M b - a ≤ 0 by linarith [min_le_left M b]), zero_add]
        · rcases le_total b M with h4 | h4
          · have hbD : b ≤ D := h4.trans hMD
            rw [min_eq_right hbD, min_eq_right h4,
              max_eq_left (show b - max M a ≤ 0 by linarith [le_max_left M a]),
              add_zero]
          · rw [min_eq_left h4, max_eq_left h3]
            have h1' : 0 ≤ M - max A a := by linarith [max_le hAM h3]
            have h2' : 0 ≤ min D b - M := by linarith [le_min hMD h4]
            have h3' : 0 ≤ min D b - max A a := by linarith
            rw [max_eq_right h1', max_eq_right h2', max_eq_right h3']
            ring
  · push Not at hL
    have h1 := hL.trans_le (mMin_ge_Lval hh hk hS hA (hAM.trans hMD))
    have h2 := hL.trans_le (mMin_ge_Lval hh hk hS hA hAM)
    have h3 := hL.trans_le (mMin_ge_Lval hh hk hS (hA.trans_le hAM) hMD)
    simp [subLen, h1.le, h2.le, h3.le]

lemma sqrt_diff_anti {L₀ L₁ x y : ℝ} (hL0 : 0 ≤ L₀) (hL01 : L₀ ≤ L₁)
    (hx : L₁ ≤ x) (hxy : x ≤ y) :
    Real.sqrt (y ^ 2 - L₀ ^ 2) - Real.sqrt (y ^ 2 - L₁ ^ 2) ≤
      Real.sqrt (x ^ 2 - L₀ ^ 2) - Real.sqrt (x ^ 2 - L₁ ^ 2) := by
  have hdx0 : 0 ≤ x ^ 2 - L₀ ^ 2 := by nlinarith
  have hdx1 : 0 ≤ x ^ 2 - L₁ ^ 2 := by nlinarith
  have hdy0 : 0 ≤ y ^ 2 - L₀ ^ 2 := by nlinarith
  have hdy1 : 0 ≤ y ^ 2 - L₁ ^ 2 := by nlinarith
  set ax := Real.sqrt (x ^ 2 - L₀ ^ 2)
  set bx := Real.sqrt (x ^ 2 - L₁ ^ 2)
  set ay := Real.sqrt (y ^ 2 - L₀ ^ 2)
  set by_ := Real.sqrt (y ^ 2 - L₁ ^ 2)
  have ha_le : ax ≤ ay := Real.sqrt_le_sqrt (by nlinarith)
  have hb_le : bx ≤ by_ := Real.sqrt_le_sqrt (by nlinarith)
  have hpx : (ax - bx) * (ax + bx) = L₁ ^ 2 - L₀ ^ 2 := by
    have : ax ^ 2 - bx ^ 2 = L₁ ^ 2 - L₀ ^ 2 := by
      rw [Real.sq_sqrt hdx0, Real.sq_sqrt hdx1]; ring
    linarith
  have hpy : (ay - by_) * (ay + by_) = L₁ ^ 2 - L₀ ^ 2 := by
    have : ay ^ 2 - by_ ^ 2 = L₁ ^ 2 - L₀ ^ 2 := by
      rw [Real.sq_sqrt hdy0, Real.sq_sqrt hdy1]; ring
    linarith
  have hdiff_nn : 0 ≤ ay - by_ := sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith))
  rcases hL01.eq_or_lt with rfl | hlt
  · simp [ax, bx, ay, by_]
  · have hpos_x : 0 < ax + bx := by
      have : 0 < ax := Real.sqrt_pos.mpr (by nlinarith)
      linarith [Real.sqrt_nonneg (x ^ 2 - L₁ ^ 2)]
    have h1 : (ay - by_) * (ax + bx) ≤ (ay - by_) * (ay + by_) :=
      mul_le_mul_of_nonneg_left (by linarith) hdiff_nn
    have h2 : (ay - by_) * (ax + bx) ≤ (ax - bx) * (ax + bx) := by linarith
    exact le_of_mul_le_mul_right h2 hpos_x

lemma xLo_sub_le_max {h k : ℕ} {s w ℓ : ℝ} (hh : 0 < h) (hk : 0 < k) (hs : 0 < s) (hw : 0 < w)
    (hL1 : Lval h k (s + w) ≤ ℓ) :
    xLo h k (s + w) ℓ - xLo h k s ℓ ≤ Real.sqrt ((k : ℝ) * w / (h : ℝ)) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hL0pos := Lval_pos hh hk hs
  have hL01 : Lval h k s ≤ Lval h k (s + w) := by
    unfold Lval
    have hhk : (0 : ℝ) < (h : ℝ) * (k : ℝ) := mul_pos hhR hkR
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)
  have hanti := sqrt_diff_anti hL0pos.le hL01 le_rfl hL1
  rw [sub_self, Real.sqrt_zero, sub_zero] at hanti
  have hsq : (Lval h k (s + w)) ^ 2 - (Lval h k s) ^ 2 = 4 * (h : ℝ) * (k : ℝ) * w := by
    rw [Lval_sq (by linarith), Lval_sq hs.le]; ring
  rw [hsq] at hanti
  have hrew : xLo h k (s + w) ℓ - xLo h k s ℓ =
      (Real.sqrt (ℓ ^ 2 - (Lval h k s) ^ 2) - Real.sqrt (ℓ ^ 2 - (Lval h k (s + w)) ^ 2)) / (2 * (h : ℝ)) := by
    unfold xLo; ring
  rw [hrew, div_le_iff₀ (by positivity)]
  have heq : Real.sqrt (4 * (h : ℝ) * (k : ℝ) * w) = Real.sqrt ((k : ℝ) * w / (h : ℝ)) * (2 * (h : ℝ)) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * (h : ℝ) by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp; ring
  linarith

lemma xHi_sub_le_max {h k : ℕ} {s w ℓ : ℝ} (hh : 0 < h) (hk : 0 < k) (hs : 0 < s) (hw : 0 < w)
    (hL1 : Lval h k (s + w) ≤ ℓ) :
    xHi h k s ℓ - xHi h k (s + w) ℓ ≤ Real.sqrt ((k : ℝ) * w / (h : ℝ)) := by
  have hrew : xHi h k s ℓ - xHi h k (s + w) ℓ = xLo h k (s + w) ℓ - xLo h k s ℓ := by
    unfold xHi xLo; ring
  rw [hrew]
  exact xLo_sub_le_max hh hk hs hw hL1

/-- Unimodal `Peak` helper: nondecreasing up to `c` and nonincreasing from `c`. -/
lemma peak_of_mono_anti {N : ℕ} {g : ℕ → ℝ} {c r : ℝ}
    (hnn : ∀ i ≤ N, 0 ≤ g i ∧ g i ≤ r)
    (hinc : ∀ i j, i ≤ j → j ≤ N → (j : ℝ) ≤ c → g i ≤ g j)
    (hdec : ∀ i j, i ≤ j → j ≤ N → c ≤ (i : ℝ) → g j ≤ g i) :
    FareySmoothing.Peak N g r := by
  refine ⟨hnn, fun i j k hij hjk hk => ?_⟩
  rcases le_total (j : ℝ) c with hjc | hcj
  · exact (min_le_left _ _).trans (hinc i j hij (hjk.trans hk) hjc)
  · exact (min_le_right _ _).trans (hdec j k hjk hk hcj)

lemma slice_branchL_peak {h k N : ℕ} {s w A M : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hs : 0 < s) (hw : 0 < w) (hA : 0 < A) (hAM : A ≤ M)
    (hMle : M ≤ xStar h k (s + w)) :
    FareySmoothing.Peak N (fun i => subLen h k s A M (i : ℝ) - subLen h k (s + w) A M (i : ℝ))
      (Real.sqrt (w / ((h : ℝ) * (k : ℝ)))) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs1 : 0 < s + w := by linarith
  have hL01 : Lval h k s ≤ Lval h k (s + w) := by
    unfold Lval
    have hhk : (0 : ℝ) < (h : ℝ) * (k : ℝ) := mul_pos hhR hkR
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)
  have hm1_eq : mMin h k (s + w) A M = gCurve h k (s + w) M := by
    unfold mMin
    have hnot : ¬ (xStar h k (s + w) < A) := by linarith
    rw [if_neg hnot]
    rcases hMle.eq_or_lt with hEq | hLt
    · rw [if_neg (not_lt.mpr hEq.ge), hEq, gCurve_xStar hh hk hs1]
    · rw [if_pos hLt]
  have hg0_lt_m1 : gCurve h k s M < mMin h k (s + w) A M := by
    rw [hm1_eq]; unfold gCurve
    have hMpos : 0 < M := hA.trans_le hAM
    have : (k : ℝ) * s / M < (k : ℝ) * (s + w) / M :=
      div_lt_div_of_pos_right (by nlinarith) hMpos
    linarith
  -- Above m1, subLen₀ - subLen₁ simplifies to (max A (xLo₁ ℓ) - max A (xLo₀ ℓ)) / k
  have habove : ∀ ℓ : ℝ, mMin h k (s + w) A M ≤ ℓ →
      subLen h k s A M ℓ - subLen h k (s + w) A M ℓ =
        (max A (xLo h k (s + w) ℓ) - max A (xLo h k s ℓ)) / (k : ℝ) := by
    intro ℓ hℓ
    have hL1 : Lval h k (s + w) ≤ ℓ := (mMin_ge_Lval hh hk hs1 hA hAM).trans hℓ
    have hL0 : Lval h k s ≤ ℓ := hL01.trans hL1
    have hm0 : mMin h k s A M ≤ ℓ :=
      (mMin_le_gCurve hh hk hs hA ⟨hAM, le_rfl⟩).trans (hg0_lt_m1.le.trans hℓ)
    have hM_le_xHi0 : M ≤ xHi h k s ℓ :=
      ((gCurve_le_iff hh hk hs (hA.trans_le hAM)).mp (hg0_lt_m1.le.trans hℓ)).2.2
    have hM_le_xHi1 : M ≤ xHi h k (s + w) ℓ :=
      hMle.trans (xStar_le_xHi hh hk hs1 hL1)
    rw [subLen_eq_max hh hk hs hA hAM, if_pos hm0,
      subLen_eq_max hh hk hs1 hA hAM, if_pos hℓ,
      min_eq_left hM_le_xHi0, min_eq_left hM_le_xHi1]
    ring
  have hlo_le : ∀ ℓ : ℝ, Lval h k (s + w) ≤ ℓ → xLo h k s ℓ ≤ xLo h k (s + w) ℓ := by
    intro ℓ hL1
    unfold xLo
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have : Real.sqrt (ℓ ^ 2 - (Lval h k (s + w)) ^ 2) ≤ Real.sqrt (ℓ ^ 2 - (Lval h k s) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [Lval_pos hh hk hs])
    linarith
  have hanti_above : ∀ x y : ℝ, mMin h k (s + w) A M ≤ x → x ≤ y →
      subLen h k s A M y - subLen h k (s + w) A M y ≤
        subLen h k s A M x - subLen h k (s + w) A M x := by
    intro x y hx hxy
    rw [habove x hx, habove y (hx.trans hxy), div_le_div_iff_of_pos_right hkR]
    have hL1x : Lval h k (s + w) ≤ x := (mMin_ge_Lval hh hk hs1 hA hAM).trans hx
    have hL1y : Lval h k (s + w) ≤ y := hL1x.trans hxy
    have hanti1 := xLo_anti hh hk hs1 hL1x hL1y hxy
    have hanti0 := xLo_anti hh hk hs (hL01.trans hL1x) (hL01.trans hL1y) hxy
    have hdiff_anti : xLo h k (s + w) y - xLo h k s y ≤ xLo h k (s + w) x - xLo h k s x := by
      have ha := sqrt_diff_anti (Lval_pos hh hk hs).le hL01 hL1x hxy
      unfold xLo
      have h1 : (y - Real.sqrt (y ^ 2 - Lval h k (s + w) ^ 2)) / (2 * (h : ℝ)) -
          (y - Real.sqrt (y ^ 2 - Lval h k s ^ 2)) / (2 * (h : ℝ)) =
          (Real.sqrt (y ^ 2 - Lval h k s ^ 2) - Real.sqrt (y ^ 2 - Lval h k (s + w) ^ 2)) / (2 * (h : ℝ)) := by ring
      have h2 : (x - Real.sqrt (x ^ 2 - Lval h k (s + w) ^ 2)) / (2 * (h : ℝ)) -
          (x - Real.sqrt (x ^ 2 - Lval h k s ^ 2)) / (2 * (h : ℝ)) =
          (Real.sqrt (x ^ 2 - Lval h k s ^ 2) - Real.sqrt (x ^ 2 - Lval h k (s + w) ^ 2)) / (2 * (h : ℝ)) := by ring
      rw [h1, h2, div_le_div_iff_of_pos_right (by positivity)]
      exact ha
    rcases le_total (xLo h k (s + w) y) A with hy1 | hy1
    · rw [max_eq_left hy1, max_eq_left ((hlo_le y hL1y).trans hy1), sub_self]
      exact sub_nonneg.mpr (max_le_max_left A (hlo_le x hL1x))
    · rw [max_eq_right hy1, max_eq_right (hy1.trans hanti1)]
      rcases le_total (xLo h k s y) A with hy0 | hy0
      · rw [max_eq_left hy0]
        rcases le_total (xLo h k s x) A with hx0 | hx0
        · rw [max_eq_left hx0]; linarith
        · rw [max_eq_right hx0]; linarith
      · rw [max_eq_right hy0, max_eq_right (hy0.trans hanti0)]
        exact hdiff_anti
  have hle_max : ∀ ℓ : ℝ,
      0 ≤ subLen h k s A M ℓ - subLen h k (s + w) A M ℓ ∧
      subLen h k s A M ℓ - subLen h k (s + w) A M ℓ ≤ Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := by
    intro ℓ
    have hsqrt_eq : Real.sqrt ((k : ℝ) * w / (h : ℝ)) / (k : ℝ) = Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := by
      calc Real.sqrt ((k : ℝ) * w / (h : ℝ)) / (k : ℝ)
          = Real.sqrt ((k : ℝ) * w / (h : ℝ)) / Real.sqrt ((k : ℝ) ^ 2) := by rw [Real.sqrt_sq hkR.le]
        _ = Real.sqrt (((k : ℝ) * w / (h : ℝ)) / (k : ℝ) ^ 2) := (Real.sqrt_div (by positivity) _).symm
        _ = Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := by congr 1; field_simp
    rcases le_total ℓ (mMin h k (s + w) A M) with hle | hge
    · have hz : subLen h k (s + w) A M ℓ = 0 := if_pos hle
      rw [hz, sub_zero]
      constructor
      · have h0 := subLen_mono hh hk hs hA hAM (show 0 ≤ 0 from le_rfl)
        rw [subLen_eq_max hh hk hs hA hAM]
        split_ifs with hm0
        · exact div_nonneg (sub_nonneg.mpr (subLen_ge_zero_on_Ici hh hk hs hA hAM hm0)) hkR.le
        · exact le_rfl
      · calc subLen h k s A M ℓ
            ≤ subLen h k s A M (mMin h k (s + w) A M) := subLen_mono hh hk hs hA hAM hle
          _ = subLen h k s A M (mMin h k (s + w) A M) - subLen h k (s + w) A M (mMin h k (s + w) A M) := by
              rw [show subLen h k (s + w) A M (mMin h k (s + w) A M) = 0 from if_pos le_rfl, sub_zero]
          _ = (max A (xLo h k (s + w) (mMin h k (s + w) A M)) - max A (xLo h k s (mMin h k (s + w) A M))) / (k : ℝ) :=
              habove _ le_rfl
          _ ≤ (xLo h k (s + w) (mMin h k (s + w) A M) - xLo h k s (mMin h k (s + w) A M)) / (k : ℝ) := by
              rw [div_le_div_iff_of_pos_right hkR]
              have hL1 := mMin_ge_Lval hh hk hs1 hA hAM
              rcases le_total (xLo h k (s + w) (mMin h k (s + w) A M)) A with h1 | h1
              · rw [max_eq_left h1, max_eq_left ((hlo_le _ hL1).trans h1), sub_self]
                exact sub_nonneg.mpr (hlo_le _ hL1)
              · rw [max_eq_right h1]; linarith [le_max_right A (xLo h k s (mMin h k (s + w) A M))]
          _ ≤ Real.sqrt ((k : ℝ) * w / (h : ℝ)) / (k : ℝ) := by
              rw [div_le_div_iff_of_pos_right hkR]
              exact xLo_sub_le_max hh hk hs hw (mMin_ge_Lval hh hk hs1 hA hAM)
          _ = Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := hsqrt_eq
    · rw [habove ℓ hge]
      have hL1 := (mMin_ge_Lval hh hk hs1 hA hAM).trans hge
      constructor
      · exact div_nonneg (sub_nonneg.mpr (max_le_max_left A (hlo_le ℓ hL1))) hkR.le
      · calc (max A (xLo h k (s + w) ℓ) - max A (xLo h k s ℓ)) / (k : ℝ)
            ≤ (xLo h k (s + w) ℓ - xLo h k s ℓ) / (k : ℝ) := by
              rw [div_le_div_iff_of_pos_right hkR]
              rcases le_total (xLo h k (s + w) ℓ) A with h1 | h1
              · rw [max_eq_left h1, max_eq_left ((hlo_le ℓ hL1).trans h1), sub_self]
                exact sub_nonneg.mpr (hlo_le ℓ hL1)
              · rw [max_eq_right h1]; linarith [le_max_right A (xLo h k s ℓ)]
          _ ≤ Real.sqrt ((k : ℝ) * w / (h : ℝ)) / (k : ℝ) := by
              rw [div_le_div_iff_of_pos_right hkR]
              exact xLo_sub_le_max hh hk hs hw hL1
          _ = Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := hsqrt_eq
  refine peak_of_mono_anti (c := mMin h k (s + w) A M) (fun i _ => hle_max (i : ℝ)) ?_ ?_
  · intro i j hij _ hjc
    have hic : (i : ℝ) ≤ mMin h k (s + w) A M := (Nat.cast_le.mpr hij).trans hjc
    rw [show subLen h k (s + w) A M (i : ℝ) = 0 from if_pos hic,
      show subLen h k (s + w) A M (j : ℝ) = 0 from if_pos hjc, sub_zero, sub_zero]
    exact subLen_mono hh hk hs hA hAM (Nat.cast_le.mpr hij)
  · intro i j hij _ hci
    exact hanti_above (i : ℝ) (j : ℝ) hci (Nat.cast_le.mpr hij)

lemma slice_branchR_peak {h k N : ℕ} {s w M D : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hs : 0 < s) (hw : 0 < w) (hM : 0 < M) (hMD : M ≤ D)
    (hMge : xStar h k (s + w) ≤ M) :
    FareySmoothing.Peak N (fun i => subLen h k s M D (i : ℝ) - subLen h k (s + w) M D (i : ℝ))
      (Real.sqrt (w / ((h : ℝ) * (k : ℝ)))) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs1 : 0 < s + w := by linarith
  have hL01 : Lval h k s ≤ Lval h k (s + w) := by
    unfold Lval
    have hhk : (0 : ℝ) < (h : ℝ) * (k : ℝ) := mul_pos hhR hkR
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)
  have hm1_eq : mMin h k (s + w) M D = gCurve h k (s + w) M := by
    unfold mMin
    rcases hMge.eq_or_lt with hEq | hLt
    · rw [if_neg (not_lt.mpr hEq.ge), if_neg (not_lt.mpr (hEq.le.trans hMD)), ← hEq, gCurve_xStar hh hk hs1]
    · rw [if_pos hLt]
  have hg0_lt_m1 : gCurve h k s M < mMin h k (s + w) M D := by
    rw [hm1_eq]; unfold gCurve
    have : (k : ℝ) * s / M < (k : ℝ) * (s + w) / M :=
      div_lt_div_of_pos_right (by nlinarith) hM
    linarith
  have habove : ∀ ℓ : ℝ, mMin h k (s + w) M D ≤ ℓ →
      subLen h k s M D ℓ - subLen h k (s + w) M D ℓ =
        (min D (xHi h k s ℓ) - min D (xHi h k (s + w) ℓ)) / (k : ℝ) := by
    intro ℓ hℓ
    have hL1 : Lval h k (s + w) ≤ ℓ := (mMin_ge_Lval hh hk hs1 hM hMD).trans hℓ
    have hm0 : mMin h k s M D ≤ ℓ :=
      (mMin_le_gCurve hh hk hs hM ⟨le_rfl, hMD⟩).trans (hg0_lt_m1.le.trans hℓ)
    have hxLo0_le_M : xLo h k s ℓ ≤ M :=
      ((gCurve_le_iff hh hk hs hM).mp (hg0_lt_m1.le.trans hℓ)).2.1
    have hxLo1_le_M : xLo h k (s + w) ℓ ≤ M :=
      (xLo_le_xStar hh hk hs1 hL1).trans hMge
    rw [subLen_eq_max hh hk hs hM hMD, if_pos hm0,
      subLen_eq_max hh hk hs1 hM hMD, if_pos hℓ,
      max_eq_left hxLo0_le_M, max_eq_left hxLo1_le_M]
    ring
  have hhi_le : ∀ ℓ : ℝ, Lval h k (s + w) ≤ ℓ → xHi h k (s + w) ℓ ≤ xHi h k s ℓ := by
    intro ℓ hL1
    unfold xHi
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have : Real.sqrt (ℓ ^ 2 - (Lval h k (s + w)) ^ 2) ≤ Real.sqrt (ℓ ^ 2 - (Lval h k s) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [Lval_pos hh hk hs])
    linarith
  have hanti_above : ∀ x y : ℝ, mMin h k (s + w) M D ≤ x → x ≤ y →
      subLen h k s M D y - subLen h k (s + w) M D y ≤
        subLen h k s M D x - subLen h k (s + w) M D x := by
    intro x y hx hxy
    rw [habove x hx, habove y (hx.trans hxy), div_le_div_iff_of_pos_right hkR]
    have hL1x : Lval h k (s + w) ≤ x := (mMin_ge_Lval hh hk hs1 hM hMD).trans hx
    have hL1y : Lval h k (s + w) ≤ y := hL1x.trans hxy
    have hmono1 := xHi_mono hh hk hs1 hL1x hL1y hxy
    have hmono0 := xHi_mono hh hk hs (hL01.trans hL1x) (hL01.trans hL1y) hxy
    have hdiff_anti : xHi h k s y - xHi h k (s + w) y ≤ xHi h k s x - xHi h k (s + w) x := by
      have ha := sqrt_diff_anti (Lval_pos hh hk hs).le hL01 hL1x hxy
      unfold xHi
      have h1 : (y + Real.sqrt (y ^ 2 - Lval h k s ^ 2)) / (2 * (h : ℝ)) -
          (y + Real.sqrt (y ^ 2 - Lval h k (s + w) ^ 2)) / (2 * (h : ℝ)) =
          (Real.sqrt (y ^ 2 - Lval h k s ^ 2) - Real.sqrt (y ^ 2 - Lval h k (s + w) ^ 2)) / (2 * (h : ℝ)) := by ring
      have h2 : (x + Real.sqrt (x ^ 2 - Lval h k s ^ 2)) / (2 * (h : ℝ)) -
          (x + Real.sqrt (x ^ 2 - Lval h k (s + w) ^ 2)) / (2 * (h : ℝ)) =
          (Real.sqrt (x ^ 2 - Lval h k s ^ 2) - Real.sqrt (x ^ 2 - Lval h k (s + w) ^ 2)) / (2 * (h : ℝ)) := by ring
      rw [h1, h2, div_le_div_iff_of_pos_right (by positivity)]
      exact ha
    rcases le_total D (xHi h k (s + w) y) with hy1 | hy1
    · rw [min_eq_left hy1, min_eq_left (hy1.trans (hhi_le y hL1y)), sub_self]
      exact sub_nonneg.mpr (min_le_min_left D (hhi_le x hL1x))
    · rw [min_eq_right hy1, min_eq_right (hmono1.trans hy1)]
      rcases le_total D (xHi h k s y) with hy0 | hy0
      · rw [min_eq_left hy0]
        rcases le_total D (xHi h k s x) with hx0 | hx0
        · rw [min_eq_left hx0]; linarith
        · rw [min_eq_right hx0]; linarith
      · rw [min_eq_right hy0, min_eq_right (hmono0.trans hy0)]
        exact hdiff_anti
  have hle_max : ∀ ℓ : ℝ,
      0 ≤ subLen h k s M D ℓ - subLen h k (s + w) M D ℓ ∧
      subLen h k s M D ℓ - subLen h k (s + w) M D ℓ ≤ Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := by
    intro ℓ
    have hsqrt_eq : Real.sqrt ((k : ℝ) * w / (h : ℝ)) / (k : ℝ) = Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := by
      calc Real.sqrt ((k : ℝ) * w / (h : ℝ)) / (k : ℝ)
          = Real.sqrt ((k : ℝ) * w / (h : ℝ)) / Real.sqrt ((k : ℝ) ^ 2) := by rw [Real.sqrt_sq hkR.le]
        _ = Real.sqrt (((k : ℝ) * w / (h : ℝ)) / (k : ℝ) ^ 2) := (Real.sqrt_div (by positivity) _).symm
        _ = Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := by congr 1; field_simp
    rcases le_total ℓ (mMin h k (s + w) M D) with hle | hge
    · rw [show subLen h k (s + w) M D ℓ = 0 from if_pos hle, sub_zero]
      constructor
      · rw [subLen_eq_max hh hk hs hM hMD]
        split_ifs with hm0
        · exact div_nonneg (sub_nonneg.mpr (subLen_ge_zero_on_Ici hh hk hs hM hMD hm0)) hkR.le
        · exact le_rfl
      · calc subLen h k s M D ℓ
            ≤ subLen h k s M D (mMin h k (s + w) M D) := subLen_mono hh hk hs hM hMD hle
          _ = subLen h k s M D (mMin h k (s + w) M D) - subLen h k (s + w) M D (mMin h k (s + w) M D) := by
              rw [show subLen h k (s + w) M D (mMin h k (s + w) M D) = 0 from if_pos le_rfl, sub_zero]
          _ = (min D (xHi h k s (mMin h k (s + w) M D)) - min D (xHi h k (s + w) (mMin h k (s + w) M D))) / (k : ℝ) :=
              habove _ le_rfl
          _ ≤ (xHi h k s (mMin h k (s + w) M D) - xHi h k (s + w) (mMin h k (s + w) M D)) / (k : ℝ) := by
              rw [div_le_div_iff_of_pos_right hkR]
              have hL1 := mMin_ge_Lval hh hk hs1 hM hMD
              rcases le_total D (xHi h k (s + w) (mMin h k (s + w) M D)) with h1 | h1
              · rw [min_eq_left h1, min_eq_left (h1.trans (hhi_le _ hL1)), sub_self]
                exact sub_nonneg.mpr (hhi_le _ hL1)
              · rw [min_eq_right h1]; linarith [min_le_right D (xHi h k s (mMin h k (s + w) M D))]
          _ ≤ Real.sqrt ((k : ℝ) * w / (h : ℝ)) / (k : ℝ) := by
              rw [div_le_div_iff_of_pos_right hkR]
              exact xHi_sub_le_max hh hk hs hw (mMin_ge_Lval hh hk hs1 hM hMD)
          _ = Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := hsqrt_eq
    · rw [habove ℓ hge]
      have hL1 := (mMin_ge_Lval hh hk hs1 hM hMD).trans hge
      constructor
      · exact div_nonneg (sub_nonneg.mpr (min_le_min_left D (hhi_le ℓ hL1))) hkR.le
      · calc (min D (xHi h k s ℓ) - min D (xHi h k (s + w) ℓ)) / (k : ℝ)
            ≤ (xHi h k s ℓ - xHi h k (s + w) ℓ) / (k : ℝ) := by
              rw [div_le_div_iff_of_pos_right hkR]
              rcases le_total D (xHi h k (s + w) ℓ) with h1 | h1
              · rw [min_eq_left h1, min_eq_left (h1.trans (hhi_le ℓ hL1)), sub_self]
                exact sub_nonneg.mpr (hhi_le ℓ hL1)
              · rw [min_eq_right h1]; linarith [min_le_right D (xHi h k s ℓ)]
          _ ≤ Real.sqrt ((k : ℝ) * w / (h : ℝ)) / (k : ℝ) := by
              rw [div_le_div_iff_of_pos_right hkR]
              exact xHi_sub_le_max hh hk hs hw hL1
          _ = Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := hsqrt_eq
  refine peak_of_mono_anti (c := mMin h k (s + w) M D) (fun i _ => hle_max (i : ℝ)) ?_ ?_
  · intro i j hij _ hjc
    have hic : (i : ℝ) ≤ mMin h k (s + w) M D := (Nat.cast_le.mpr hij).trans hjc
    rw [show subLen h k (s + w) M D (i : ℝ) = 0 from if_pos hic,
      show subLen h k (s + w) M D (j : ℝ) = 0 from if_pos hjc, sub_zero, sub_zero]
    exact subLen_mono hh hk hs hM hMD (Nat.cast_le.mpr hij)
  · intro i j hij _ hci
    exact hanti_above (i : ℝ) (j : ℝ) hci (Nat.cast_le.mpr hij)

theorem slice_variation {h k N : ℕ} {s w A D : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hs : 0 < s) (hw : 0 < w) (hA : 0 < A) (hAD : A ≤ D) :
    FareySmoothing.normSum N (FareySmoothing.step (FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w) A D))) ≤
      4 * ((if D ≤ xStar h k (s + w) then (1 / 2 : ℝ) else 1) * Real.sqrt (w / ((h : ℝ) * (k : ℝ)))) := by
  let M := min D (max A (xStar h k (s + w)))
  have hAM : A ≤ M := le_min hAD (le_max_left _ _)
  have hMD : M ≤ D := min_le_left _ _
  have hs1 : 0 < s + w := by linarith
  have hsplit : FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w) A D) =
      fun i : ℕ => (subLen h k s A M (i : ℝ) - subLen h k (s + w) A M (i : ℝ)) +
        (subLen h k s M D (i : ℝ) - subLen h k (s + w) M D (i : ℝ)) := by
    funext i
    simp only [FareySmoothing.slice]
    rw [subLen_add_split hh hk hs hA hAM hMD, subLen_add_split hh hk hs1 hA hAM hMD]
    ring
  by_cases hDle : D ≤ xStar h k (s + w)
  · rw [if_pos hDle]
    have hMeq : M = D := by
      unfold M
      rw [max_eq_right (hAD.trans hDle), min_eq_left hDle]
    have hR0 : ∀ i : ℕ, subLen h k s M D (i : ℝ) - subLen h k (s + w) M D (i : ℝ) = 0 := by
      intro i
      rw [hMeq]
      have hzero : ∀ S : ℝ, 0 < S → subLen h k S D D (i : ℝ) = 0 := by
        intro S hS
        rw [subLen_eq_max hh hk hS (hA.trans_le hAD) le_rfl]
        split_ifs with hm
        · have hge := subLen_ge_zero_on_Ici hh hk hS (hA.trans_le hAD) le_rfl hm
          have hle : min D (xHi h k S (i : ℝ)) - max D (xLo h k S (i : ℝ)) ≤ 0 := by
            linarith [min_le_left D (xHi h k S (i : ℝ)), le_max_left D (xLo h k S (i : ℝ))]
          have : min D (xHi h k S (i : ℝ)) - max D (xLo h k S (i : ℝ)) = 0 := by linarith
          rw [this, zero_div]
        · rfl
      rw [hzero s hs, hzero (s + w) hs1, sub_self]
    have hPeakR : FareySmoothing.Peak N (fun i => subLen h k s M D (i : ℝ) - subLen h k (s + w) M D (i : ℝ)) 0 := by
      refine ⟨fun i _ => by dsimp only; rw [hR0 i]; exact ⟨le_rfl, le_rfl⟩,
        fun i j k _ _ _ => by simp [hR0]⟩
    have hPeakL := slice_branchL_peak (N := N) hh hk hs hw hA hAM (by rw [hMeq]; exact hDle)
    exact FareySmoothing.branch_variation hsplit hPeakL hPeakR (by ring_nf; exact le_rfl)
  · rw [if_neg hDle]
    push Not at hDle
    by_cases hAgt : xStar h k (s + w) ≤ A
    · have hMeq : M = A := by
        unfold M
        rw [max_eq_left hAgt, min_eq_right hAD]
      have hL0 : ∀ i : ℕ, subLen h k s A M (i : ℝ) - subLen h k (s + w) A M (i : ℝ) = 0 := by
        intro i
        rw [hMeq]
        have hzero : ∀ S : ℝ, 0 < S → subLen h k S A A (i : ℝ) = 0 := by
          intro S hS
          rw [subLen_eq_max hh hk hS hA le_rfl]
          split_ifs with hm
          · have hge := subLen_ge_zero_on_Ici hh hk hS hA le_rfl hm
            have hle : min A (xHi h k S (i : ℝ)) - max A (xLo h k S (i : ℝ)) ≤ 0 := by
              linarith [min_le_left A (xHi h k S (i : ℝ)), le_max_left A (xLo h k S (i : ℝ))]
            have : min A (xHi h k S (i : ℝ)) - max A (xLo h k S (i : ℝ)) = 0 := by linarith
            rw [this, zero_div]
          · rfl
        rw [hzero s hs, hzero (s + w) hs1, sub_self]
      have hPeakL : FareySmoothing.Peak N (fun i => subLen h k s A M (i : ℝ) - subLen h k (s + w) A M (i : ℝ)) 0 := by
        refine ⟨fun i _ => by dsimp only; rw [hL0 i]; exact ⟨le_rfl, le_rfl⟩,
          fun i j k _ _ _ => by simp [hL0]⟩
      have hPeakR := slice_branchR_peak (N := N) hh hk hs hw (hA.trans_le hAM) hMD (by rw [hMeq]; exact hAgt)
      exact FareySmoothing.branch_variation hsplit hPeakL hPeakR (by
        have : 0 ≤ Real.sqrt (w / ((h : ℝ) * (k : ℝ))) := Real.sqrt_nonneg _
        linarith)
    · push Not at hAgt
      have hMeq : M = xStar h k (s + w) := by
        unfold M
        rw [max_eq_right hAgt.le, min_eq_right hDle.le]
      have hPeakL := slice_branchL_peak (N := N) hh hk hs hw hA hAM (by rw [hMeq])
      have hPeakR := slice_branchR_peak (N := N) hh hk hs hw (hA.trans_le hAM) hMD (by rw [hMeq])
      exact FareySmoothing.branch_variation hsplit hPeakL hPeakR (by ring_nf; exact le_rfl)

/-! ## Section 4: Exact area integral via Fubini -/

lemma integral_subLen_eq {h k : ℕ} {S A D X : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (hA : 0 < A) (hAD : A ≤ D)
    (hXA : gCurve h k S A ≤ X) (hXD : gCurve h k S D ≤ X) :
    (k : ℝ) * (∫ t in (0 : ℝ)..X, subLen h k S A D t) =
      ∫ x in A..D, (X - gCurve h k S x) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hXpos : 0 ≤ X := (Lval_pos hh hk hS).le.trans ((Lval_le_gCurve hh hk hS hA).trans hXA)
  have hcont_g : ContinuousOn (gCurve h k S) (Set.Icc A D) := by
    unfold gCurve
    refine ContinuousOn.add (continuousOn_const.mul continuousOn_id) ?_
    exact continuousOn_const.div continuousOn_id (fun x hx => (hA.trans_le hx.1).ne')
  let E : Set (ℝ × ℝ) := {p | gCurve h k S p.1 ≤ p.2}
  let F : ℝ × ℝ → ℝ := Set.indicator E (fun _ => (1 : ℝ))
  have hmeas_E : MeasurableSet (E ∩ (Set.Ioc A D ×ˢ Set.Ioc 0 X)) := by
    have h1 : MeasurableSet (Set.Ioc A D ×ˢ Set.Ioc 0 X) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have h2 : MeasurableSet {p : ℝ × ℝ | (h : ℝ) * p.1 ^ 2 + (k : ℝ) * S ≤ p.2 * p.1} :=
      isClosed_le (by fun_prop) (by fun_prop) |>.measurableSet
    have heq : E ∩ (Set.Ioc A D ×ˢ Set.Ioc 0 X) =
        {p : ℝ × ℝ | (h : ℝ) * p.1 ^ 2 + (k : ℝ) * S ≤ p.2 * p.1} ∩ (Set.Ioc A D ×ˢ Set.Ioc 0 X) := by
      ext ⟨x, t⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc, E, gCurve]
      constructor
      · rintro ⟨hg, ⟨hxA, hxD⟩, ht⟩
        have hx0 : 0 < x := hA.trans hxA
        have := mul_le_mul_of_nonneg_right hg hx0.le
        field_simp at this
        exact ⟨by linarith, ⟨hxA, hxD⟩, ht⟩
      · rintro ⟨hmul, ⟨hxA, hxD⟩, ht⟩
        have hx0 : 0 < x := hA.trans hxA
        refine ⟨?_, ⟨hxA, hxD⟩, ht⟩
        have := (div_le_iff₀ hx0).mpr (show (h : ℝ) * x ^ 2 + (k : ℝ) * S ≤ t * x by linarith)
        field_simp at this ⊢
        linarith
    rw [heq]
    exact h2.inter h1
  have hint : IntegrableOn F (Set.Ioc A D ×ˢ Set.Ioc 0 X) (volume.prod volume) := by
    have hfin : (volume.prod volume) (Set.Ioc A D ×ˢ Set.Ioc 0 X) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    have h1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Set.Ioc A D ×ˢ Set.Ioc 0 X) (volume.prod volume) :=
      integrableOn_const hfin.ne
    have hEqOn : Set.EqOn (Set.indicator (E ∩ (Set.Ioc A D ×ˢ Set.Ioc 0 X)) (fun _ => (1 : ℝ))) F
        (Set.Ioc A D ×ˢ Set.Ioc 0 X) := by
      intro p hp
      simp [F, Set.indicator, hp]
    exact (h1.indicator hmeas_E).congr_fun hEqOn (measurableSet_Ioc.prod measurableSet_Ioc)
  -- Swap order of integration via Fubini on Ioc A D ×ˢ Ioc 0 X
  have hswap' : ∫ x in Set.Ioc A D, ∫ t in Set.Ioc 0 X, F (x, t) =
      ∫ t in Set.Ioc 0 X, ∫ x in Set.Ioc A D, F (x, t) := by
    have hint' : Integrable (Function.uncurry (fun x t => F (x, t)))
        ((volume.restrict (Set.Ioc A D)).prod (volume.restrict (Set.Ioc 0 X))) := by
      rw [Measure.prod_restrict]
      exact hint
    exact MeasureTheory.integral_integral_swap hint'
  -- Evaluate LHS: for each x ∈ Ioc A D, ∫ t in Ioc 0 X, F (x, t) = X - gCurve x
  have hLHS : ∫ x in Set.Ioc A D, ∫ t in Set.Ioc 0 X, F (x, t) = ∫ x in A..D, (X - gCurve h k S x) := by
    rw [intervalIntegral.integral_of_le hAD]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hxIcc : x ∈ Set.Icc A D := ⟨hx.1.le, hx.2⟩
    have hgpos : 0 < gCurve h k S x := (Lval_pos hh hk hS).trans_le (Lval_le_gCurve hh hk hS (hA.trans hx.1))
    have hgX : gCurve h k S x ≤ X :=
      (gCurve_le_max_endpoints hh hk hS hA hxIcc).trans (max_le hXA hXD)
    have hind : (fun t => F (x, t)) = Set.indicator (Set.Ici (gCurve h k S x)) (fun _ => (1 : ℝ)) := by
      ext t; simp [F, E, Set.indicator]
    dsimp only
    rw [hind, setIntegral_indicator measurableSet_Ici]
    have hinter : Set.Ioc 0 X ∩ Set.Ici (gCurve h k S x) = Set.Icc (gCurve h k S x) X := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hgpos.trans_le h1, h2⟩, h1⟩
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hgX]
  -- Evaluate RHS: for each t ∈ Ioc 0 X, ∫ x in Ioc A D, F (x, t) = k * subLen t
  have hRHS : ∫ t in Set.Ioc 0 X, ∫ x in Set.Ioc A D, F (x, t) =
      (k : ℝ) * (∫ t in (0 : ℝ)..X, subLen h k S A D t) := by
    rw [intervalIntegral.integral_of_le hXpos, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    dsimp only
    by_cases hm : mMin h k S A D ≤ t
    · have hL : Lval h k S ≤ t := (mMin_ge_Lval hh hk hS hA hAD).trans hm
      have hge := subLen_ge_zero_on_Ici hh hk hS hA hAD hm
      have hEqAe : (fun x => F (x, t)) =ᵐ[volume.restrict (Set.Ioc A D)]
          Set.indicator (Set.Icc (max A (xLo h k S t)) (min D (xHi h k S t))) (fun _ => (1 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        simp only [F, E, Set.indicator, Set.mem_ofPred_eq, Set.mem_Icc]
        have hiff := gCurve_le_iff hh hk hS (hA.trans hx.1) (ℓ := t)
        have : gCurve h k S x ≤ t ↔ max A (xLo h k S t) ≤ x ∧ x ≤ min D (xHi h k S t) := by
          rw [hiff]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨max_le hx.1.le h1, le_min hx.2 h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨hL, (le_max_right _ _).trans h1, h2.trans (min_le_right _ _)⟩
        by_cases hc : gCurve h k S x ≤ t
        · rw [if_pos hc, if_pos (this.mp hc)]
        · rw [if_neg hc, if_neg (fun h' => hc (this.mpr h'))]
      rw [integral_congr_ae hEqAe, setIntegral_indicator measurableSet_Icc]
      have hinter : Set.Ioc A D ∩ Set.Icc (max A (xLo h k S t)) (min D (xHi h k S t)) =
          Set.Ioc (max A (xLo h k S t)) (min D (xHi h k S t)) ∪
            (if A < max A (xLo h k S t) ∧ max A (xLo h k S t) ≤ min D (xHi h k S t)
              then {max A (xLo h k S t)} else ∅) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_union]
        split_ifs with hif
        · simp only [Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨_, _⟩, h1, h2⟩
            rcases h1.eq_or_lt with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨hlt, h2⟩
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨⟨(le_max_left _ _).trans_lt h1, h2.trans (min_le_left _ _)⟩, h1.le, h2⟩
            · exact ⟨⟨hif.1, hif.2.trans (min_le_left _ _)⟩, le_rfl, hif.2⟩
        · simp only [Set.mem_empty_iff_false, or_false]
          push Not at hif
          constructor
          · rintro ⟨⟨hxA, _⟩, h1, h2⟩
            rcases h1.eq_or_lt with rfl | hlt
            · exact absurd (hif hxA) (not_lt.mpr hge)
            · exact ⟨hlt, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨(le_max_left _ _).trans_lt h1, h2.trans (min_le_left _ _)⟩, h1.le, h2⟩
      have hmeas_eq : volume (Set.Ioc A D ∩ Set.Icc (max A (xLo h k S t)) (min D (xHi h k S t))) =
          volume (Set.Ioc (max A (xLo h k S t)) (min D (xHi h k S t))) := by
        rw [hinter]
        split_ifs
        · exact le_antisymm
            ((measure_union_le _ _).trans (by rw [measure_singleton, add_zero]))
            (measure_mono Set.subset_union_left)
        · simp
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hmeas_eq,
        ← Measure.real, Real.volume_real_Ioc_of_le hge, subLen_eq_max hh hk hS hA hAD, if_pos hm]
      field_simp
    · push Not at hm
      rw [subLen_eq_max hh hk hS hA hAD, if_neg (not_le_of_gt hm), mul_zero]
      have hEq0 : (fun x => F (x, t)) =ᵐ[volume.restrict (Set.Ioc A D)] (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        simp only [F, E, Set.indicator, Set.mem_ofPred_eq]
        rw [if_neg]
        intro hg
        exact (not_lt_of_ge ((mMin_le_gCurve hh hk hS hA ⟨hx.1.le, hx.2⟩).trans hg)) hm
      rw [integral_congr_ae hEq0, integral_zero]
  linarith

theorem integral_sliceF {h k : ℕ} {s w A D X : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hs : 0 < s) (hw : 0 < w) (hA : 0 < A) (hAD : A ≤ D)
    (hXA : gCurve h k (s + w) A ≤ X) (hXD : gCurve h k (s + w) D ≤ X) :
    ∫ t in (0 : ℝ)..X, (subLen h k s A D t - subLen h k (s + w) A D t) =
      w * Real.log (D / A) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs1 : 0 < s + w := by linarith
  have hXA0 : gCurve h k s A ≤ X := by
    have : gCurve h k s A ≤ gCurve h k (s + w) A := by
      unfold gCurve
      have : (k : ℝ) * s / A ≤ (k : ℝ) * (s + w) / A := by
        rw [div_le_div_iff_of_pos_right hA]; nlinarith
      linarith
    exact this.trans hXA
  have hXD0 : gCurve h k s D ≤ X := by
    have : gCurve h k s D ≤ gCurve h k (s + w) D := by
      unfold gCurve
      have : (k : ℝ) * s / D ≤ (k : ℝ) * (s + w) / D := by
        rw [div_le_div_iff_of_pos_right (hA.trans_le hAD)]; nlinarith
      linarith
    exact this.trans hXD
  have hI0 := integral_subLen_eq hh hk hs hA hAD hXA0 hXD0
  have hI1 := integral_subLen_eq hh hk hs1 hA hAD hXA hXD
  have hsub : (k : ℝ) * (∫ t in (0 : ℝ)..X, (subLen h k s A D t - subLen h k (s + w) A D t)) =
      (k : ℝ) * (w * Real.log (D / A)) := by
    rw [intervalIntegral.integral_sub
      ((subLen_continuous hh hk hs hA hAD).intervalIntegrable _ _)
      ((subLen_continuous hh hk hs1 hA hAD).intervalIntegrable _ _),
      mul_sub, hI0, hI1]
    have hint_g : ∀ S : ℝ, IntervalIntegrable (fun x => X - gCurve h k S x) volume A D := by
      intro S
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hAD]
      unfold gCurve
      refine continuousOn_const.sub (ContinuousOn.add (continuousOn_const.mul continuousOn_id) ?_)
      exact continuousOn_const.div continuousOn_id (fun x hx => (hA.trans_le hx.1).ne')
    rw [← intervalIntegral.integral_sub (hint_g s) (hint_g (s + w))]
    have hfun : ∀ x ∈ Set.uIcc A D,
        (X - gCurve h k s x) - (X - gCurve h k (s + w) x) = (k : ℝ) * w * (1 / x) := by
      intro x hx
      rw [Set.uIcc_of_le hAD] at hx
      have hx0 : x ≠ 0 := (hA.trans_le hx.1).ne'
      unfold gCurve
      field_simp
      ring
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_const_mul]
    have h0not : (0 : ℝ) ∉ Set.uIcc A D := by
      rw [Set.uIcc_of_le hAD]
      rintro ⟨h1, _⟩; linarith
    have hlog := integral_inv_of_pos hA (hA.trans_le hAD)
    simp only [one_div]
    rw [hlog]
    ring
  exact mul_left_cancel₀ hkR.ne' hsub

/-! ## Section 5: Unimodular bijection and endpoint indicator count -/

/-- Exact integer open interval `{z : ℤ | p < z ∧ z < q}` as a `Finset ℤ`. -/
def openIntSet (p q : ℝ) : Finset ℤ :=
  Finset.Icc (⌊p⌋ + 1) (⌈q⌉ - 1)

lemma mem_openIntSet {p q : ℝ} {z : ℤ} :
    z ∈ openIntSet p q ↔ p < (z : ℝ) ∧ (z : ℝ) < q := by
  simp only [openIntSet, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (⌊p⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast h1
    have h2' : (z : ℝ) ≤ (⌈q⌉ : ℝ) - 1 := by exact_mod_cast h2
    exact ⟨lt_of_lt_of_le (Int.lt_floor_add_one p) h1', lt_of_le_of_lt h2' (by linarith [Int.ceil_lt_add_one q])⟩
  · rintro ⟨h1, h2⟩
    constructor
    · have : ⌊p⌋ < z := Int.floor_lt.mpr h1
      omega
    · have : z < ⌈q⌉ := Int.lt_ceil.mpr h2
      omega

lemma mMin_attained {h k : ℕ} {S A D : ℝ} (hh : 0 < h) (hk : 0 < k) (hS : 0 < S)
    (_hA : 0 < A) (hAD : A ≤ D) :
    ∃ x ∈ Set.Icc A D, gCurve h k S x = mMin h k S A D := by
  unfold mMin
  split_ifs with h1 h2
  · exact ⟨A, ⟨le_rfl, hAD⟩, rfl⟩
  · exact ⟨D, ⟨hAD, le_rfl⟩, rfl⟩
  · push Not at h1 h2
    exact ⟨xStar h k S, ⟨h1, h2⟩, gCurve_xStar hh hk hS⟩

lemma mMin_mono_S {h k : ℕ} {S₁ S₂ A D : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hS1 : 0 < S₁) (hS12 : S₁ ≤ S₂) (hA : 0 < A) (hAD : A ≤ D) :
    mMin h k S₁ A D ≤ mMin h k S₂ A D := by
  have hS2 : 0 < S₂ := hS1.trans_le hS12
  obtain ⟨x, hx, hgx⟩ := mMin_attained hh hk hS2 hA hAD
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 < x := hA.trans_le hx.1
  have hle : gCurve h k S₁ x ≤ gCurve h k S₂ x := by
    unfold gCurve
    have : (k : ℝ) * S₁ / x ≤ (k : ℝ) * S₂ / x := by
      rw [div_le_div_iff_of_pos_right hx0]; nlinarith
    linarith
  exact (mMin_le_gCurve hh hk hS1 hA hx).trans (hle.trans hgx.le)

lemma Lval_mono_S {h k : ℕ} {S₁ S₂ : ℝ} (hh : 0 < h) (hk : 0 < k) (hS12 : S₁ ≤ S₂) :
    Lval h k S₁ ≤ Lval h k S₂ := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hhk : (0 : ℝ) < (h : ℝ) * (k : ℝ) := mul_pos hhR hkR
  unfold Lval
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)

lemma xLo_mono_S {h k : ℕ} {S₁ S₂ ℓ : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hS1 : 0 < S₁) (hS12 : S₁ ≤ S₂) :
    xLo h k S₁ ℓ ≤ xLo h k S₂ ℓ := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hL01 := Lval_mono_S hh hk hS12
  unfold xLo
  rw [div_le_div_iff_of_pos_right (by positivity)]
  have : Real.sqrt (ℓ ^ 2 - (Lval h k S₂) ^ 2) ≤ Real.sqrt (ℓ ^ 2 - (Lval h k S₁) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [Lval_pos hh hk hS1])
  linarith

lemma xHi_anti_S {h k : ℕ} {S₁ S₂ ℓ : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hS1 : 0 < S₁) (hS12 : S₁ ≤ S₂) :
    xHi h k S₂ ℓ ≤ xHi h k S₁ ℓ := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hL01 := Lval_mono_S hh hk hS12
  unfold xHi
  rw [div_le_div_iff_of_pos_right (by positivity)]
  have : Real.sqrt (ℓ ^ 2 - (Lval h k S₂) ^ 2) ≤ Real.sqrt (ℓ ^ 2 - (Lval h k S₁) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [Lval_pos hh hk hS1])
  linarith

set_option maxHeartbeats 800000 in
/-- Core unimodular chart count lower bound: connects `chartSet` to the weighted slice sum
minus the endpoint indicator count. -/
theorem chart_count_ge {n s w h k X : ℕ} {A D : ℝ}
    (hn : 160000 < n)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (hh : 0 < h) (hk : 0 < k) (hcop : h.Coprime k)
    (hA_lo : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) ≤ A) (hAD : A ≤ D) (hD_hi : D ≤ Real.sqrt (s : ℝ))
    (v d : ℕ → ℝ) (hd_nn : ∀ ℓ, 0 ≤ d ℓ)
    (hsieve : ∀ (ℓ : ℕ) (p q : ℝ), 1 ≤ ℓ → ℓ ≤ X → p < q →
      v ℓ * (q - p) - d ℓ ≤
        (((openIntSet p q).filter (fun z => IsCoprime (ℓ : ℤ) z)).card : ℝ)) :
    ∑ i ∈ range X,
      (v (i + 1) * FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w : ℕ) A D) (i + 1) -
        d (i + 1) *
          ((if mMin h k s A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) +
           (if D ≤ xStar h k (s + w : ℕ) then 0
            else if mMin h k (s + w : ℕ) A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0))) ≤
      ((chartSet n s w A D).card : ℝ) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs0 : (0 : ℝ) < (s : ℝ) := by
    have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    nlinarith
  have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  have hsw : ((s + w : ℕ) : ℝ) = (s : ℝ) + (w : ℝ) := Nat.cast_add s w
  have hs1pos : (0 : ℝ) < ((s + w : ℕ) : ℝ) := by linarith
  have hs_le_sw : (s : ℝ) ≤ ((s + w : ℕ) : ℝ) := by linarith
  have hRpos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs0
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA_lo
  obtain ⟨v_b, u_neg, hbez⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  set u : ℤ := -u_neg
  have hdet : (h : ℤ) * v_b - (k : ℤ) * u = 1 := by
    dsimp only [u]; linarith
  let zSet (ℓ : ℕ) : Finset ℤ :=
    let lR : ℝ := (ℓ : ℝ)
    let a₀ := max A (xLo h k s lR)
    let b₀ := min D (xHi h k s lR)
    let a₁ := max A (xLo h k (s + w : ℕ) lR)
    let b₁ := min D (xHi h k (s + w : ℕ) lR)
    let xToZ (x : ℝ) : ℝ := ((v_b : ℝ) * lR - x) / (k : ℝ)
    if lR < mMin h k s A D then ∅
    else if lR < mMin h k (s + w : ℕ) A D then
      (openIntSet (xToZ b₀) (xToZ a₀)).filter (fun z => IsCoprime (ℓ : ℤ) z)
    else
      ((openIntSet (xToZ a₁) (xToZ a₀)).filter (fun z => IsCoprime (ℓ : ℤ) z)) ∪
      ((openIntSet (xToZ b₀) (xToZ b₁)).filter (fun z => IsCoprime (ℓ : ℤ) z))
  let toPair (p : ℕ × ℤ) : ℕ × ℕ :=
    ((v_b * (p.1 : ℤ) - (k : ℤ) * p.2).toNat, (-u * (p.1 : ℤ) + (h : ℤ) * p.2).toNat)
  let dom : Finset (ℕ × ℤ) := (range X).biUnion (fun i => (zSet (i + 1)).image (fun z => (i + 1, z)))
  have hdom_card : dom.card = ∑ i ∈ range X, (zSet (i + 1)).card := by
    rw [card_biUnion]
    · apply sum_congr rfl
      intro i _
      exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      have : j + 1 = i + 1 := (Prod.mk.inj heq).1
      omega
  have hvalid : ∀ p ∈ dom,
      let xI : ℤ := v_b * (p.1 : ℤ) - (k : ℤ) * p.2
      let yI : ℤ := -u * (p.1 : ℤ) + (h : ℤ) * p.2
      0 < xI ∧ 0 < yI ∧ toPair p ∈ chartSet n s w A D ∧
        (h : ℤ) * xI + (k : ℤ) * yI = (p.1 : ℤ) ∧ u * xI + v_b * yI = p.2 := by
    intro p hp
    rcases p with ⟨ℓ, z⟩
    simp only [dom, mem_biUnion, mem_range, mem_image] at hp
    obtain ⟨i, hi, z', hz', heq⟩ := hp
    obtain ⟨hℓeq, hzeq⟩ := Prod.mk.inj heq
    subst hℓeq; subst hzeq
    set lR : ℝ := ((i + 1 : ℕ) : ℝ)
    set xI : ℤ := v_b * ((i + 1 : ℕ) : ℤ) - (k : ℤ) * z'
    set yI : ℤ := -u * ((i + 1 : ℕ) : ℤ) + (h : ℤ) * z'
    have hinv1 : (h : ℤ) * xI + (k : ℤ) * yI = ((i + 1 : ℕ) : ℤ) := by
      dsimp only [xI, yI]; linear_combination ((i + 1 : ℕ) : ℤ) * hdet
    have hinv2 : u * xI + v_b * yI = z' := by
      dsimp only [xI, yI]; linear_combination z' * hdet
    have hx_props : A < (xI : ℝ) ∧ (xI : ℝ) ≤ D ∧
        gCurve h k s (xI : ℝ) ≤ lR ∧ lR < gCurve h k (s + w : ℕ) (xI : ℝ) ∧
        IsCoprime ((i + 1 : ℕ) : ℤ) z' := by
      dsimp only [zSet] at hz'
      have hxI_eq : (xI : ℝ) = (v_b : ℝ) * lR - (k : ℝ) * (z' : ℝ) := by
        dsimp only [xI, lR]; push_cast; ring
      have hopen_x : ∀ p q : ℝ, z' ∈ openIntSet (((v_b : ℝ) * lR - q) / (k : ℝ)) (((v_b : ℝ) * lR - p) / (k : ℝ)) →
          p < (xI : ℝ) ∧ (xI : ℝ) < q := by
        intro p q hz_in
        rw [mem_openIntSet, div_lt_iff₀ hkR, lt_div_iff₀ hkR] at hz_in
        rw [hxI_eq]
        constructor <;> linarith
      split_ifs at hz' with h1 h2
      · simp at hz'
      · rw [mem_filter] at hz'
        obtain ⟨h1', h2'⟩ := hopen_x _ _ hz'.1
        have hm0 : mMin h k s A D ≤ lR := le_of_not_gt h1
        have hL0 : Lval h k s ≤ lR := (mMin_ge_Lval hh hk hs0 hApos hAD).trans hm0
        have hxA : A < (xI : ℝ) := lt_of_le_of_lt (le_max_left _ _) h1'
        have hxD : (xI : ℝ) ≤ D := (h2'.trans_le (min_le_left _ _)).le
        have hg0 : gCurve h k s (xI : ℝ) ≤ lR :=
          (gCurve_le_iff hh hk hs0 (hApos.trans hxA)).mpr
            ⟨hL0, ((le_max_right _ _).trans_lt h1').le, (h2'.trans_le (min_le_right _ _)).le⟩
        have hg1 : lR < gCurve h k (s + w : ℕ) (xI : ℝ) :=
          lt_of_lt_of_le h2 (mMin_le_gCurve hh hk hs1pos hApos ⟨hxA.le, hxD⟩)
        exact ⟨hxA, hxD, hg0, hg1, hz'.2⟩
      · have hm0 : mMin h k s A D ≤ lR := le_of_not_gt h1
        have hm1 : mMin h k (s + w : ℕ) A D ≤ lR := le_of_not_gt h2
        have hL0 : Lval h k s ≤ lR := (mMin_ge_Lval hh hk hs0 hApos hAD).trans hm0
        have hge1 := subLen_ge_zero_on_Ici hh hk hs1pos hApos hAD hm1
        rcases mem_union.mp hz' with hzL | hzR
        · rw [mem_filter] at hzL
          obtain ⟨h1', h2'⟩ := hopen_x _ _ hzL.1
          have hxA : A < (xI : ℝ) := lt_of_le_of_lt (le_max_left _ _) h1'
          have ha1_le_b0 : max A (xLo h k (s + w : ℕ) lR) ≤ min D (xHi h k s lR) :=
            hge1.trans (min_le_min_left D (xHi_anti_S hh hk hs0 hs_le_sw))
          have hxD : (xI : ℝ) ≤ D := (h2'.trans_le (ha1_le_b0.trans (min_le_left _ _))).le
          have hg0 : gCurve h k s (xI : ℝ) ≤ lR :=
            (gCurve_le_iff hh hk hs0 (hApos.trans hxA)).mpr
              ⟨hL0, ((le_max_right _ _).trans_lt h1').le, (h2'.trans_le (ha1_le_b0.trans (min_le_right _ _))).le⟩
          have hg1 : lR < gCurve h k (s + w : ℕ) (xI : ℝ) := by
            by_contra! hle
            have hlo1 := ((gCurve_le_iff hh hk hs1pos (hApos.trans hxA)).mp hle).2.1
            have hmax : max A (xLo h k (s + w : ℕ) lR) ≤ (xI : ℝ) := max_le hxA.le hlo1
            have h2'' : (xI : ℝ) < max A (xLo h k (s + w : ℕ) lR) := h2'
            linarith
          exact ⟨hxA, hxD, hg0, hg1, hzL.2⟩
        · rw [mem_filter] at hzR
          obtain ⟨h1', h2'⟩ := hopen_x _ _ hzR.1
          have ha0_le_b1 : max A (xLo h k s lR) ≤ min D (xHi h k (s + w : ℕ) lR) :=
            (max_le_max_left A (xLo_mono_S hh hk hs0 hs_le_sw)).trans hge1
          have hxA : A < (xI : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans ha0_le_b1) h1'
          have hxD : (xI : ℝ) ≤ D := (h2'.trans_le (min_le_left _ _)).le
          have hg0 : gCurve h k s (xI : ℝ) ≤ lR :=
            (gCurve_le_iff hh hk hs0 (hApos.trans hxA)).mpr
              ⟨hL0, (((le_max_right _ _).trans ha0_le_b1).trans_lt h1').le,
                (h2'.trans_le (min_le_right _ _)).le⟩
          have hg1 : lR < gCurve h k (s + w : ℕ) (xI : ℝ) := by
            by_contra! hle
            have hhi1 := ((gCurve_le_iff hh hk hs1pos (hApos.trans hxA)).mp hle).2.2
            have hmin : (xI : ℝ) ≤ min D (xHi h k (s + w : ℕ) lR) := le_min hxD hhi1
            have h1'' : min D (xHi h k (s + w : ℕ) lR) < (xI : ℝ) := h1'
            linarith
          exact ⟨hxA, hxD, hg0, hg1, hzR.2⟩
    obtain ⟨hxA, hxD, hg0, hg1, hcop_lz⟩ := hx_props
    have hxI_posR : (0 : ℝ) < (xI : ℝ) := hApos.trans hxA
    have hxI_pos : 0 < xI := by exact_mod_cast hxI_posR
    have hinv1R : (h : ℝ) * (xI : ℝ) + (k : ℝ) * (yI : ℝ) = lR := by
      have h1 : (((h : ℤ) * xI + (k : ℤ) * yI : ℤ) : ℝ) = (((i + 1 : ℕ) : ℤ) : ℝ) := by
        exact_mod_cast hinv1
      simpa [lR] using h1
    have hprod_loR : (s : ℝ) ≤ (xI : ℝ) * (yI : ℝ) := by
      unfold gCurve at hg0
      have h2 := mul_le_mul_of_nonneg_right hg0 hxI_posR.le
      have hmul_div : ((h : ℝ) * (xI : ℝ) + (k : ℝ) * (s : ℝ) / (xI : ℝ)) * (xI : ℝ) =
          (h : ℝ) * (xI : ℝ) ^ 2 + (k : ℝ) * (s : ℝ) := by field_simp [hxI_posR.ne']
      rw [hmul_div] at h2
      have h3 : (k : ℝ) * (s : ℝ) ≤ (k : ℝ) * ((xI : ℝ) * (yI : ℝ)) := by nlinarith [hinv1R]
      exact le_of_mul_le_mul_left h3 hkR
    have hprod_hiR : (xI : ℝ) * (yI : ℝ) < ((s + w : ℕ) : ℝ) := by
      unfold gCurve at hg1
      have h2 := mul_lt_mul_of_pos_right hg1 hxI_posR
      have hmul_div : ((h : ℝ) * (xI : ℝ) + (k : ℝ) * ((s + w : ℕ) : ℝ) / (xI : ℝ)) * (xI : ℝ) =
          (h : ℝ) * (xI : ℝ) ^ 2 + (k : ℝ) * ((s + w : ℕ) : ℝ) := by field_simp [hxI_posR.ne']
      rw [hmul_div] at h2
      have h3 : (k : ℝ) * ((xI : ℝ) * (yI : ℝ)) < (k : ℝ) * ((s + w : ℕ) : ℝ) := by nlinarith [hinv1R]
      exact lt_of_mul_lt_mul_left h3 hkR.le
    have hyI_pos : 0 < yI := by
      have : (0 : ℝ) < (yI : ℝ) := by nlinarith [hxI_posR, hs0, hprod_loR]
      exact_mod_cast this
    have hx_cast : (xI.toNat : ℤ) = xI := Int.toNat_of_nonneg hxI_pos.le
    have hy_cast : (yI.toNat : ℤ) = yI := Int.toNat_of_nonneg hyI_pos.le
    have hcop_xy : xI.toNat.Coprime yI.toNat := by
      rw [← Nat.isCoprime_iff_coprime, hx_cast, hy_cast]
      obtain ⟨a, b, hab⟩ := hcop_lz
      refine ⟨a * (h : ℤ) + b * u, a * (k : ℤ) + b * v_b, ?_⟩
      linear_combination hab + a * hinv1 + b * hinv2
    have hmem : toPair (i + 1, z') ∈ chartSet n s w A D := by
      simp only [chartSet, toPair, mem_filter]
      have hxR : (xI.toNat : ℝ) = (xI : ℝ) := by exact_mod_cast hx_cast
      have hyR : (yI.toNat : ℝ) = (yI : ℝ) := by exact_mod_cast hy_cast
      have h1_nat : s ≤ xI.toNat * yI.toNat := by
        have : (s : ℝ) ≤ ((xI.toNat * yI.toNat : ℕ) : ℝ) := by
          rw [Nat.cast_mul, hxR, hyR]; exact hprod_loR
        exact_mod_cast this
      have h2_nat : xI.toNat * yI.toNat < s + w := by
        have : ((xI.toNat * yI.toNat : ℕ) : ℝ) < ((s + w : ℕ) : ℝ) := by
          rw [Nat.cast_mul, hxR, hyR]; exact hprod_hiR
        exact_mod_cast this
      refine ⟨strip_mem_target hn hs1 hs2 hwn hcop_xy ?_ ?_ h1_nat h2_nat, by rwa [hxR], by rwa [hxR]⟩
      · rw [hxR]; exact lt_of_le_of_lt hA_lo hxA
      · rw [hxR]; exact hxD.trans hD_hi
    exact ⟨hxI_pos, hyI_pos, hmem, hinv1, hinv2⟩
  have hcard_le : dom.card ≤ (chartSet n s w A D).card := by
    refine card_le_card_of_injOn toPair (fun p hp => (hvalid p hp).2.2.1) ?_
    intro p hp q hq heq
    obtain ⟨hpx, hpy, _, hpl, hpz⟩ := hvalid p hp
    obtain ⟨hqx, hqy, _, hql, hqz⟩ := hvalid q hq
    have h1 : (v_b * (p.1 : ℤ) - (k : ℤ) * p.2).toNat = (v_b * (q.1 : ℤ) - (k : ℤ) * q.2).toNat :=
      (Prod.mk.inj heq).1
    have h2 : (-u * (p.1 : ℤ) + (h : ℤ) * p.2).toNat = (-u * (q.1 : ℤ) + (h : ℤ) * q.2).toNat :=
      (Prod.mk.inj heq).2
    have hx_eq : v_b * (p.1 : ℤ) - (k : ℤ) * p.2 = v_b * (q.1 : ℤ) - (k : ℤ) * q.2 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) h1
      rwa [Int.toNat_of_nonneg hpx.le, Int.toNat_of_nonneg hqx.le] at this
    have hy_eq : -u * (p.1 : ℤ) + (h : ℤ) * p.2 = -u * (q.1 : ℤ) + (h : ℤ) * q.2 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) h2
      rwa [Int.toNat_of_nonneg hpy.le, Int.toNat_of_nonneg hqy.le] at this
    have hl_eq : (p.1 : ℤ) = (q.1 : ℤ) := by rw [← hpl, ← hql, hx_eq, hy_eq]
    have hz_eq : p.2 = q.2 := by rw [← hpz, ← hqz, hx_eq, hy_eq]
    exact Prod.ext (by exact_mod_cast hl_eq) hz_eq
  have hsum_le : ∑ i ∈ range X,
      (v (i + 1) * FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w : ℕ) A D) (i + 1) -
        d (i + 1) *
          ((if mMin h k s A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) +
           (if D ≤ xStar h k (s + w : ℕ) then 0
            else if mMin h k (s + w : ℕ) A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0))) ≤
      ∑ i ∈ range X, ((zSet (i + 1)).card : ℝ) := by
    apply sum_le_sum
    intro i hi
    have hiX : i + 1 ≤ X := Nat.succ_le_of_lt (mem_range.mp hi)
    set ℓ := i + 1
    set lR : ℝ := (ℓ : ℝ)
    set a₀ := max A (xLo h k s lR)
    set b₀ := min D (xHi h k s lR)
    set a₁ := max A (xLo h k (s + w : ℕ) lR)
    set b₁ := min D (xHi h k (s + w : ℕ) lR)
    set xToZ : ℝ → ℝ := fun x => ((v_b : ℝ) * lR - x) / (k : ℝ)
    have hdiff_z : ∀ x y : ℝ, xToZ x - xToZ y = (y - x) / (k : ℝ) := fun x y => by
      dsimp only [xToZ]; ring
    have hind_nn : (0 : ℝ) ≤
        (if mMin h k s A D ≤ lR ∧ lR ≤ gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) +
        (if D ≤ xStar h k (s + w : ℕ) then 0
         else if mMin h k (s + w : ℕ) A D ≤ lR ∧ lR ≤ gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    by_cases h1 : lR < mMin h k s A D
    · have h0 : FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w : ℕ) A D) ℓ = 0 := by
        simp only [FareySmoothing.slice]
        have hm01 := mMin_mono_S hh hk hs0 hs_le_sw hApos hAD
        rw [show subLen h k s A D lR = 0 from if_pos h1.le,
          show subLen h k (s + w : ℕ) A D lR = 0 from if_pos (h1.le.trans hm01), sub_self]
      rw [h0, mul_zero, zero_sub]
      have : 0 ≤ d ℓ * _ := mul_nonneg (hd_nn ℓ) hind_nn
      have hcard_nn : (0 : ℝ) ≤ ((zSet ℓ).card : ℝ) := Nat.cast_nonneg _
      linarith
    · push Not at h1
      by_cases h2 : lR < mMin h k (s + w : ℕ) A D
      · have hsl : FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w : ℕ) A D) ℓ =
            (b₀ - a₀) / (k : ℝ) := by
          simp only [FareySmoothing.slice]
          rw [subLen_eq_max hh hk hs0 hApos hAD, if_pos h1,
            show subLen h k (s + w : ℕ) A D lR = 0 from if_pos h2.le, sub_zero]
        have hz_eq : zSet ℓ = (openIntSet (xToZ b₀) (xToZ a₀)).filter (fun z => IsCoprime (ℓ : ℤ) z) := by
          dsimp only [zSet]; rw [if_neg (not_lt.mpr h1), if_pos h2]
        have hge0 : a₀ ≤ b₀ := subLen_ge_zero_on_Ici hh hk hs0 hApos hAD h1
        rcases hge0.eq_or_lt with hEq | hLt
        · rw [hsl, hEq, sub_self, zero_div, mul_zero, zero_sub]
          have : 0 ≤ d ℓ * _ := mul_nonneg (hd_nn ℓ) hind_nn
          linarith [Nat.cast_nonneg (α := ℝ) (zSet ℓ).card]
        · have hl_le_g1A : lR ≤ gCurve h k (s + w : ℕ) A :=
            h2.le.trans (mMin_le_gCurve hh hk hs1pos hApos ⟨le_rfl, hAD⟩)
          have hzt : xToZ b₀ < xToZ a₀ := by
            have hd := hdiff_z a₀ b₀
            have hp : (0 : ℝ) < (b₀ - a₀) / (k : ℝ) := div_pos (sub_pos.mpr hLt) hkR
            linarith
          have hsv := hsieve ℓ (xToZ b₀) (xToZ a₀) (by omega) hiX hzt
          rw [hdiff_z a₀ b₀] at hsv
          rw [← hz_eq] at hsv
          rw [hsl, if_pos ⟨h1, hl_le_g1A⟩]
          set ind₂ : ℝ := if D ≤ xStar h k (s + w : ℕ) then 0
            else if mMin h k (s + w : ℕ) A D ≤ lR ∧ lR ≤ gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0
          have h2nd_nn : (0 : ℝ) ≤ ind₂ := by dsimp only [ind₂]; split_ifs <;> norm_num
          have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + ind₂ by linarith) (hd_nn ℓ)
          linarith
      · push Not at h2
        have hsl : FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w : ℕ) A D) ℓ =
            (a₁ - a₀) / (k : ℝ) + (b₀ - b₁) / (k : ℝ) := by
          simp only [FareySmoothing.slice]
          rw [subLen_eq_max hh hk hs0 hApos hAD, if_pos h1,
            subLen_eq_max hh hk hs1pos hApos hAD, if_pos h2]
          ring
        have hL1 := (mMin_ge_Lval hh hk hs1pos hApos hAD).trans h2
        have hge1 : a₁ ≤ b₁ := subLen_ge_zero_on_Ici hh hk hs1pos hApos hAD h2
        have ha01 : a₀ ≤ a₁ := max_le_max_left A (xLo_mono_S hh hk hs0 hs_le_sw)
        have hb10 : b₁ ≤ b₀ := min_le_min_left D (xHi_anti_S hh hk hs0 hs_le_sw)
        let SL := (openIntSet (xToZ a₁) (xToZ a₀)).filter (fun z => IsCoprime (ℓ : ℤ) z)
        let SR := (openIntSet (xToZ b₀) (xToZ b₁)).filter (fun z => IsCoprime (ℓ : ℤ) z)
        have hz_eq : zSet ℓ = SL ∪ SR := by
          dsimp only [zSet, SL, SR]; rw [if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]
        have hdisj : Disjoint SL SR := by
          rw [Finset.disjoint_left]
          intro z hzL hzR
          have h1' := mem_openIntSet.mp (mem_filter.mp hzL).1
          have h2' := mem_openIntSet.mp (mem_filter.mp hzR).1
          have hd := hdiff_z a₁ b₁
          have hp : 0 ≤ (b₁ - a₁) / (k : ℝ) := div_nonneg (sub_nonneg.mpr hge1) hkR.le
          linarith
        have hcard_u : ((zSet ℓ).card : ℝ) = (SL.card : ℝ) + (SR.card : ℝ) := by
          rw [hz_eq, card_union_of_disjoint hdisj, Nat.cast_add]
        have hL_bound : v ℓ * ((a₁ - a₀) / (k : ℝ)) -
            d ℓ * (if mMin h k s A D ≤ lR ∧ lR ≤ gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) ≤
            (SL.card : ℝ) := by
          rcases ha01.eq_or_lt with hEq | hLt
          · rw [hEq, sub_self, zero_div, mul_zero, zero_sub]
            have : (0 : ℝ) ≤ d ℓ * (if mMin h k s A D ≤ lR ∧ lR ≤ gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) :=
              mul_nonneg (hd_nn ℓ) (by split_ifs <;> norm_num)
            linarith [Nat.cast_nonneg (α := ℝ) SL.card]
          · have hA_lt_xLo1 : A < xLo h k (s + w : ℕ) lR := by
              have : A < max A (xLo h k (s + w : ℕ) lR) := lt_of_le_of_lt (le_max_left _ _) hLt
              by_contra! hle
              rw [max_eq_left hle] at this
              exact lt_irrefl A this
            have hl_le_g1A : lR ≤ gCurve h k (s + w : ℕ) A := by
              by_contra! hgt
              have hlo1 := ((gCurve_le_iff hh hk hs1pos hApos).mp hgt.le).2.1
              linarith
            have hzt : xToZ a₁ < xToZ a₀ := by
              have hd := hdiff_z a₀ a₁
              have hp : (0 : ℝ) < (a₁ - a₀) / (k : ℝ) := div_pos (sub_pos.mpr hLt) hkR
              linarith
            have hsv := hsieve ℓ (xToZ a₁) (xToZ a₀) (by omega) hiX hzt
            rw [hdiff_z a₀ a₁] at hsv
            rw [if_pos ⟨h1, hl_le_g1A⟩, mul_one]
            exact hsv
        have hR_bound : v ℓ * ((b₀ - b₁) / (k : ℝ)) -
            d ℓ * (if D ≤ xStar h k (s + w : ℕ) then 0
              else if mMin h k (s + w : ℕ) A D ≤ lR ∧ lR ≤ gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0) ≤
            (SR.card : ℝ) := by
          rcases hb10.eq_or_lt with hEq | hLt
          · rw [hEq, sub_self, zero_div, mul_zero, zero_sub]
            set ind₂ : ℝ := if D ≤ xStar h k (s + w : ℕ) then 0
              else if mMin h k (s + w : ℕ) A D ≤ lR ∧ lR ≤ gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0
            have : (0 : ℝ) ≤ d ℓ * ind₂ := mul_nonneg (hd_nn ℓ) (by dsimp only [ind₂]; split_ifs <;> norm_num)
            linarith [Nat.cast_nonneg (α := ℝ) SR.card]
          · have hxHi1_lt_D : xHi h k (s + w : ℕ) lR < D := by
              have : min D (xHi h k (s + w : ℕ) lR) < D := lt_of_lt_of_le hLt (min_le_left _ _)
              by_contra! hge
              rw [min_eq_left hge] at this
              exact lt_irrefl D this
            have hnot_Dle : ¬ (D ≤ xStar h k (s + w : ℕ)) := by
              have := xStar_le_xHi hh hk hs1pos hL1
              linarith
            have hl_le_g1D : lR ≤ gCurve h k (s + w : ℕ) D := by
              by_contra! hgt
              have hhi1 := ((gCurve_le_iff hh hk hs1pos (hApos.trans_le hAD)).mp hgt.le).2.2
              linarith
            have hzt : xToZ b₀ < xToZ b₁ := by
              have hd := hdiff_z b₁ b₀
              have hp : (0 : ℝ) < (b₀ - b₁) / (k : ℝ) := div_pos (sub_pos.mpr hLt) hkR
              linarith
            have hsv := hsieve ℓ (xToZ b₀) (xToZ b₁) (by omega) hiX hzt
            rw [hdiff_z b₁ b₀] at hsv
            rw [if_neg hnot_Dle, if_pos ⟨h2, hl_le_g1D⟩, mul_one]
            exact hsv
        rw [hsl, hcard_u]
        linarith
  have hcast : (dom.card : ℝ) ≤ ((chartSet n s w A D).card : ℝ) := by exact_mod_cast hcard_le
  rw [hdom_card, Nat.cast_sum] at hcast
  exact hsum_le.trans hcast

end FareyWide

end GeometryMod

section WeightsMod

/-!
# Double-SBP periodic weights, W = 210 wheel, and level sieve for A262669 H3

Provides:
1. Generic single and double summation-by-parts bounds (`single_sbp`, `double_sbp`).
2. Exact period-210 wheel density `V210` and interval discrepancy `E210`, with kernel-checked
   double-antiderivative oscillation `187/350` and error sum bound `(4946/3675)*(v-u) + 106/35`.
3. Closed-form two-piece quadratic double-antiderivative for every odd prime `p > 2`,
   giving universal oscillation `1/6` (`|U_p + 1/24| ≤ 1/12`) and single-SBP bound `1/(2p)`.
4. Unclamped linear level sieve `level_sieve` and weighted sum lower bound `weighted_sieve_lower`.
-/

open Finset

namespace FareyWide

/-! ## Section 1: Single and double summation by parts -/

theorem single_sbp {N : ℕ} {a S f : ℕ → ℝ} {μ B : ℝ}
    (hstep : ∀ i < N, S (i + 1) - S i = a (i + 1) - μ)
    (hS : ∀ i < N, |S i| ≤ B)
    (hf0 : f 0 = 0) (hfN : f N = 0) :
    |∑ i ∈ range N, (a (i + 1) - μ) * f (i + 1)| ≤
      B * FareySmoothing.normSum N (FareySmoothing.step f) := by
  have heq : (∑ i ∈ range N, (a (i + 1) - μ) * f (i + 1)) =
      -(∑ i ∈ range N, S i * FareySmoothing.step f i) := by
    have h1 : (∑ i ∈ range N, (a (i + 1) - μ) * f (i + 1)) =
        ∑ i ∈ range N, FareySmoothing.step S i * f (i + 1) := by
      refine sum_congr rfl fun i hi => ?_
      rw [FareySmoothing.step, hstep i (mem_range.mp hi)]
    rw [h1, FareySmoothing.parts_right S f N, hf0, hfN]
    ring
  rw [heq, abs_neg]
  exact FareySmoothing.weighted_abs (FareySmoothing.step f) hS

theorem double_sbp {N : ℕ} {a S U f : ℕ → ℝ} {μ cS B : ℝ}
    (hSstep : ∀ i < N, S (i + 1) - S i = a (i + 1) - μ)
    (hUstep : ∀ i < N, U (i + 1) - U i = S i - cS)
    (hU : ∀ i < N, |U (i + 1)| ≤ B)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfN : f N = 0) (hfN1 : f (N + 1) = 0) :
    |∑ i ∈ range N, (a (i + 1) - μ) * f (i + 1)| ≤
      B * FareySmoothing.normSum N (FareySmoothing.step (FareySmoothing.step f)) := by
  have h1 : (∑ i ∈ range N, (a (i + 1) - μ) * f (i + 1)) =
      -(∑ i ∈ range N, (S i - cS) * FareySmoothing.step f i) := by
    have hrew : (∑ i ∈ range N, (a (i + 1) - μ) * f (i + 1)) =
        ∑ i ∈ range N, FareySmoothing.step (fun i => S i - cS) i * f (i + 1) := by
      refine sum_congr rfl fun i hi => ?_
      have hs := hSstep i (mem_range.mp hi)
      have hst : FareySmoothing.step (fun i => S i - cS) i = a (i + 1) - μ := by
        unfold FareySmoothing.step; dsimp only; linarith
      rw [hst]
    rw [hrew, FareySmoothing.parts_right (fun i => S i - cS) f N, hf0, hfN]
    ring
  have h2 : (∑ i ∈ range N, (S i - cS) * FareySmoothing.step f i) =
      -(∑ i ∈ range N, U (i + 1) * FareySmoothing.step (FareySmoothing.step f) i) := by
    have hrew : (∑ i ∈ range N, (S i - cS) * FareySmoothing.step f i) =
        ∑ i ∈ range N, FareySmoothing.step U i * FareySmoothing.step f i := by
      refine sum_congr rfl fun i hi => ?_
      congr 1
      exact (hUstep i (mem_range.mp hi)).symm
    have hsf0 : FareySmoothing.step f 0 = 0 := by simp [FareySmoothing.step, hf0, hf1]
    have hsfN : FareySmoothing.step f N = 0 := by simp [FareySmoothing.step, hfN, hfN1]
    rw [hrew, FareySmoothing.parts_left U (FareySmoothing.step f) N, hsf0, hsfN]
    ring
  rw [h1, h2, neg_neg]
  exact FareySmoothing.weighted_abs (FareySmoothing.step (FareySmoothing.step f)) hU

/-! ## Section 2: Period-210 wheel density and interval discrepancy -/

def v210N (g : ℕ) : ℕ :=
  match g with
  | 1 => 210
  | 2 => 105
  | 3 => 140
  | 5 => 168
  | 6 => 70
  | 7 => 180
  | 10 => 84
  | 14 => 90
  | 15 => 112
  | 21 => 120
  | 30 => 56
  | 35 => 144
  | 42 => 60
  | 70 => 72
  | 105 => 96
  | 210 => 48
  | _ => 0

def e210N (g : ℕ) : ℕ :=
  match g with
  | 1 => 105
  | 2 => 105
  | 3 => 140
  | 5 => 168
  | 6 => 140
  | 7 => 180
  | 10 => 168
  | 14 => 180
  | 15 => 196
  | 21 => 240
  | 30 => 196
  | 35 => 264
  | 42 => 240
  | 70 => 264
  | 105 => 318
  | 210 => 318
  | _ => 0

def V210 (ℓ : ℕ) : ℝ := (v210N (Nat.gcd ℓ 210) : ℝ) / 210

def E210 (ℓ : ℕ) : ℝ := (e210N (Nat.gcd ℓ 210) : ℝ) / 105

lemma E210_nonneg (ℓ : ℕ) : 0 ≤ E210 ℓ := by
  unfold E210; positivity

lemma gcd_210_mod (ℓ : ℕ) : Nat.gcd ℓ 210 = Nat.gcd (ℓ % 210) 210 := by
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]

def s210Z (i : ℕ) : ℤ :=
  ∑ k ∈ range (i % 210), (35 * (v210N (Nat.gcd (k + 1) 210) : ℤ) - 4608)

def u210Z (i : ℕ) : ℤ :=
  ∑ k ∈ range (i % 210), (2 * s210Z k - 2928)

def sE210Z (i : ℕ) : ℤ :=
  ∑ k ∈ range (i % 210), (35 * (e210N (Nat.gcd (k + 1) 210) : ℤ) - 4946)

private lemma s210Z_sum_zero :
    (∑ k ∈ range 210, (35 * (v210N (Nat.gcd (k + 1) 210) : ℤ) - 4608)) = 0 := by
  decide +kernel

private lemma u210Z_sum_zero :
    (∑ k ∈ range 210, (2 * s210Z k - 2928)) = 0 := by
  decide +kernel

private lemma u210Z_bound_fin :
    ∀ i : Fin 210, |u210Z i.val + 975| ≤ 3927 := by
  decide +kernel

private lemma sE210Z_sum_zero :
    (∑ k ∈ range 210, (35 * (e210N (Nat.gcd (k + 1) 210) : ℤ) - 4946)) = 0 := by
  decide +kernel

private lemma sE210Z_bounds_fin :
    ∀ i : Fin 210, -6184 ≤ sE210Z i.val ∧ sE210Z i.val ≤ 0 := by
  decide +kernel

private lemma s210Z_step (i : ℕ) :
    s210Z (i + 1) - s210Z i = 35 * (v210N (Nat.gcd (i + 1) 210) : ℤ) - 4608 := by
  unfold s210Z
  have hmod : Nat.gcd (i + 1) 210 = Nat.gcd (i % 210 + 1) 210 := by
    rw [gcd_210_mod (i + 1), gcd_210_mod (i % 210 + 1)]
    congr 1
    omega
  rw [hmod]
  by_cases h : i % 210 + 1 < 210
  · have hm : (i + 1) % 210 = i % 210 + 1 := by omega
    rw [hm, sum_range_succ]
    ring
  · have hi : i % 210 = 209 := by omega
    have hm : (i + 1) % 210 = 0 := by omega
    rw [hm, hi, range_zero, sum_empty]
    have h0 := s210Z_sum_zero
    rw [show (210 : ℕ) = 209 + 1 from rfl, sum_range_succ] at h0
    linarith

private lemma u210Z_step (i : ℕ) :
    u210Z (i + 1) - u210Z i = 2 * s210Z i - 2928 := by
  unfold u210Z
  have hsmod : s210Z i = s210Z (i % 210) := by
    unfold s210Z; simp
  rw [hsmod]
  by_cases h : i % 210 + 1 < 210
  · have hm : (i + 1) % 210 = i % 210 + 1 := by omega
    rw [hm, sum_range_succ]
    ring
  · have hi : i % 210 = 209 := by omega
    have hm : (i + 1) % 210 = 0 := by omega
    rw [hm, hi, range_zero, sum_empty]
    have h0 := u210Z_sum_zero
    rw [show (210 : ℕ) = 209 + 1 from rfl, sum_range_succ] at h0
    linarith

private lemma u210Z_bound (i : ℕ) : |u210Z i + 975| ≤ 3927 := by
  have hmod : u210Z i = u210Z (i % 210) := by unfold u210Z; simp
  rw [hmod]
  exact u210Z_bound_fin ⟨i % 210, Nat.mod_lt i (by norm_num)⟩

private lemma sE210Z_step (i : ℕ) :
    sE210Z (i + 1) - sE210Z i = 35 * (e210N (Nat.gcd (i + 1) 210) : ℤ) - 4946 := by
  unfold sE210Z
  have hmod : Nat.gcd (i + 1) 210 = Nat.gcd (i % 210 + 1) 210 := by
    rw [gcd_210_mod (i + 1), gcd_210_mod (i % 210 + 1)]
    congr 1
    omega
  rw [hmod]
  by_cases h : i % 210 + 1 < 210
  · have hm : (i + 1) % 210 = i % 210 + 1 := by omega
    rw [hm, sum_range_succ]
    ring
  · have hi : i % 210 = 209 := by omega
    have hm : (i + 1) % 210 = 0 := by omega
    rw [hm, hi, range_zero, sum_empty]
    have h0 := sE210Z_sum_zero
    rw [show (210 : ℕ) = 209 + 1 from rfl, sum_range_succ] at h0
    linarith

private lemma sE210Z_bounds (i : ℕ) : -6184 ≤ sE210Z i ∧ sE210Z i ≤ 0 := by
  have hmod : sE210Z i = sE210Z (i % 210) := by unfold sE210Z; simp
  rw [hmod]
  exact sE210Z_bounds_fin ⟨i % 210, Nat.mod_lt i (by norm_num)⟩

theorem V210_double_sbp {N : ℕ} {f : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfN : f N = 0) (hfN1 : f (N + 1) = 0) :
    |∑ i ∈ range N, (V210 (i + 1) - 768 / 1225) * f (i + 1)| ≤
      (187 / 700 : ℝ) * FareySmoothing.normSum N (FareySmoothing.step (FareySmoothing.step f)) := by
  refine double_sbp
    (S := fun i => (s210Z i : ℝ) / 7350)
    (U := fun i => ((u210Z i : ℝ) + 975) / 14700)
    (cS := 1464 / 7350) ?_ ?_ ?_ hf0 hf1 hfN hfN1
  · intro i _
    have hs : (s210Z (i + 1) : ℝ) - (s210Z i : ℝ) =
        35 * (v210N (Nat.gcd (i + 1) 210) : ℝ) - 4608 := by
      exact_mod_cast s210Z_step i
    unfold V210
    linarith
  · intro i _
    have hu : (u210Z (i + 1) : ℝ) - (u210Z i : ℝ) = 2 * (s210Z i : ℝ) - 2928 := by
      exact_mod_cast u210Z_step i
    linarith
  · intro i _
    have hb : |(u210Z (i + 1) : ℝ) + 975| ≤ 3927 := by
      exact_mod_cast u210Z_bound (i + 1)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 14700)]
    linarith

lemma E210_sum_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ ℓ ∈ Icc a b, E210 ℓ ≤ (4946 / 3675 : ℝ) * ((b : ℝ) - (a : ℝ)) + 106 / 35 := by
  have htel : ∑ ℓ ∈ Icc a b, (35 * (e210N (Nat.gcd ℓ 210) : ℤ) - 4946) =
      sE210Z b - sE210Z (a - 1) := by
    have hshift : ∑ ℓ ∈ Icc a b, (35 * (e210N (Nat.gcd ℓ 210) : ℤ) - 4946) =
        ∑ i ∈ Ico (a - 1) b, (sE210Z (i + 1) - sE210Z i) := by
      refine sum_bij (fun ℓ _ => ℓ - 1) ?_ ?_ ?_ ?_
      · intro ℓ hℓ
        rw [mem_Icc] at hℓ
        rw [mem_Ico]
        omega
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
        rw [mem_Icc] at hℓ₁ hℓ₂
        omega
      · intro i hi
        rw [mem_Ico] at hi
        exact ⟨i + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro ℓ hℓ
        rw [mem_Icc] at hℓ
        have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
        rw [sE210Z_step, hℓ1]
    rw [hshift, sum_Ico_eq_sub _ (by omega : a - 1 ≤ b), sum_range_sub, sum_range_sub]
    ring
  have htelR : ∑ ℓ ∈ Icc a b, (E210 ℓ - 4946 / 3675) =
      ((sE210Z b : ℝ) - (sE210Z (a - 1) : ℝ)) / 3675 := by
    have h1 : (∑ ℓ ∈ Icc a b, (35 * (e210N (Nat.gcd ℓ 210) : ℝ) - 4946)) =
        (sE210Z b : ℝ) - (sE210Z (a - 1) : ℝ) := by
      exact_mod_cast htel
    have h2 : ∑ ℓ ∈ Icc a b, (E210 ℓ - 4946 / 3675) =
        (∑ ℓ ∈ Icc a b, (35 * (e210N (Nat.gcd ℓ 210) : ℝ) - 4946)) / 3675 := by
      rw [sum_div]
      refine sum_congr rfl fun ℓ _ => ?_
      unfold E210
      ring
    rw [h2, h1]
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul] at htelR
  have hcard : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
    have hba : a ≤ b + 1 := by omega
    rw [Nat.cast_sub hba, Nat.cast_add, Nat.cast_one]
    ring
  rw [hcard] at htelR
  have hb1 : (sE210Z b : ℝ) ≤ 0 := by exact_mod_cast (sE210Z_bounds b).2
  have ha1 : (-6184 : ℝ) ≤ (sE210Z (a - 1) : ℝ) := by exact_mod_cast (sE210Z_bounds (a - 1)).1
  linarith

theorem E210_interval_sum {X : ℕ} {u v : ℝ} (huv : u ≤ v) :
    ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then E210 (i + 1) else 0) ≤
      (4946 / 3675 : ℝ) * (v - u) + 106 / 35 := by
  set a : ℕ := max 1 ⌈u⌉₊
  set b : ℕ := min X ⌊v⌋₊
  by_cases hab : a ≤ b
  · have hsub : ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then E210 (i + 1) else 0) ≤
        ∑ ℓ ∈ Icc a b, E210 ℓ := by
      rw [← sum_filter]
      have himg : ((range X).filter (fun i => u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v)).image (· + 1) ⊆
          Icc a b := by
        intro ℓ hℓ
        rw [mem_image] at hℓ
        obtain ⟨i, hi, rfl⟩ := hℓ
        rw [mem_filter, mem_range] at hi
        rw [mem_Icc]
        refine ⟨max_le (by omega) (Nat.ceil_le.mpr hi.2.1), le_min hi.1 ?_⟩
        exact Nat.le_floor hi.2.2
      calc ∑ i ∈ (range X).filter (fun i => u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v), E210 (i + 1)
          = ∑ ℓ ∈ ((range X).filter (fun i => u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v)).image (· + 1), E210 ℓ := by
            rw [sum_image (fun _ _ _ _ h => by omega)]
        _ ≤ ∑ ℓ ∈ Icc a b, E210 ℓ := sum_le_sum_of_subset_of_nonneg himg (fun ℓ _ _ => E210_nonneg ℓ)
    have ha1 : 1 ≤ a := le_max_left 1 _
    have hua : u ≤ (a : ℝ) := by
      calc u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
        _ ≤ (a : ℝ) := by exact_mod_cast le_max_right 1 ⌈u⌉₊
    have hbv : (b : ℝ) ≤ v := by
      have h1b : 1 ≤ b := ha1.trans hab
      have h1fl : 1 ≤ ⌊v⌋₊ := h1b.trans (min_le_right _ _)
      have hv0 : 0 ≤ v := by
        by_contra! hneg
        have : ⌊v⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      calc (b : ℝ) ≤ (⌊v⌋₊ : ℝ) := by exact_mod_cast min_le_right X ⌊v⌋₊
        _ ≤ v := Nat.floor_le hv0
    have hsum := E210_sum_Icc ha1 hab
    linarith
  · push Not at hab
    have hzero : ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then E210 (i + 1) else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have ha_le : a ≤ i + 1 := max_le (by omega) (Nat.ceil_le.mpr h1)
      have hle_b : i + 1 ≤ b := le_min (mem_range.mp hi) (Nat.le_floor h2)
      omega
    rw [hzero]
    have : 0 ≤ v - u := sub_nonneg.mpr huv
    linarith

/-! ### Exact interval coprime lower bound for W = 210 -/

private def divs210 : List ℕ :=
  [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]

private def checkRemLoop (g a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, m, cnt =>
    decide (v210N g * (m + 1) ≤ 2 * e210N g + 210 * cnt) &&
      checkRemLoop g a k (m + 1) (cnt + if Nat.Coprime g (a + m + 1) then 1 else 0)

private lemma checkRemLoop_spec (g a : ℕ) : ∀ k m cnt,
    cnt = ((range m).filter (fun j => Nat.Coprime g (a + j + 1))).card →
    checkRemLoop g a k m cnt = true →
    ∀ j, m ≤ j → j < m + k →
      v210N g * (j + 1) ≤
        2 * e210N g + 210 * ((range j).filter (fun t => Nat.Coprime g (a + t + 1))).card := by
  intro k
  induction k with
  | zero => intro m _ _ _ j hm hj; omega
  | succ k ih =>
    intro m cnt hcnt hok j hm hj
    simp only [checkRemLoop, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hm.eq_or_lt with rfl | hlt
    · rw [← hcnt]; exact hok.1
    · have hcnt' : cnt + (if Nat.Coprime g (a + m + 1) then 1 else 0) =
          ((range (m + 1)).filter (fun t => Nat.Coprime g (a + t + 1))).card := by
        rw [range_add_one, filter_insert]
        split_ifs with hc
        · rw [card_insert_of_notMem (by simp), hcnt]
        · rw [hcnt, add_zero]
      exact ih (m + 1) _ hcnt' hok.2 j (by omega) (by omega)

private def checkRemG (g : ℕ) : Bool :=
  (List.range g).all (fun a => checkRemLoop g a g 0 0)

private lemma divs210_check :
    divs210.all (fun g => decide (0 < g ∧ v210N g * g = 210 * g.totient) && checkRemG g) = true := by
  decide +kernel

private lemma gcd_210_mem_divs210 : ∀ r : Fin 210, Nat.gcd r.val 210 ∈ divs210 := by
  decide +kernel

private lemma v210N_totient_fin (r : Fin 210) :
    0 < Nat.gcd r.val 210 ∧ v210N (Nat.gcd r.val 210) * Nat.gcd r.val 210 = 210 * (Nat.gcd r.val 210).totient := by
  have hmem := gcd_210_mem_divs210 r
  have hall := List.all_eq_true.mp divs210_check _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact hall.1

private lemma e210N_rem_fin (r : Fin 210) :
    ∀ a ∈ range (Nat.gcd r.val 210), ∀ m ∈ range (Nat.gcd r.val 210),
      v210N (Nat.gcd r.val 210) * (m + 1) ≤
        2 * e210N (Nat.gcd r.val 210) +
          210 * ((range m).filter (fun j => Nat.Coprime (Nat.gcd r.val 210) (a + j + 1))).card := by
  intro a ha m hm
  have hmem := gcd_210_mem_divs210 r
  have hall := List.all_eq_true.mp divs210_check _ hmem
  simp only [Bool.and_eq_true] at hall
  have ha' := List.all_eq_true.mp hall.2 a (List.mem_range.mpr (mem_range.mp ha))
  exact checkRemLoop_spec _ a _ 0 0 (by simp) ha' m (Nat.zero_le _) (by simpa using mem_range.mp hm)

lemma card_coprime_block (g : ℕ) (hg : 0 < g) (a₀ : ℤ) :
    ((Icc (a₀ + 1) (a₀ + (g : ℤ))).filter (fun z => IsCoprime (g : ℤ) z)).card = g.totient := by
  rw [Nat.totient_eq_card_coprime]
  refine card_bij (fun z _ => (z % (g : ℤ)).toNat) ?_ ?_ ?_
  · intro z hz
    rw [mem_filter] at hz
    have hmod_nn : 0 ≤ z % (g : ℤ) := Int.emod_nonneg z (by omega)
    have hmod_lt : z % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos z (by omega)
    have hcast : (((z % (g : ℤ)).toNat : ℕ) : ℤ) = z % (g : ℤ) := Int.toNat_of_nonneg hmod_nn
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [← Nat.isCoprime_iff_coprime, hcast]
    have hdiv : z = (g : ℤ) * (z / (g : ℤ)) + z % (g : ℤ) := by rw [Int.emod_def]; ring
    obtain ⟨u, v, huv⟩ := hz.2
    refine ⟨u + v * (z / (g : ℤ)), v, ?_⟩
    linear_combination huv - v * hdiv
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [mem_filter, mem_Icc] at hz₁ hz₂
    have h1 : 0 ≤ z₁ % (g : ℤ) := Int.emod_nonneg z₁ (by omega)
    have h2 : 0 ≤ z₂ % (g : ℤ) := Int.emod_nonneg z₂ (by omega)
    have hmod_eq : z₁ % (g : ℤ) = z₂ % (g : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) heq
      rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    have hd1 : z₁ = (g : ℤ) * (z₁ / (g : ℤ)) + z₁ % (g : ℤ) := by rw [Int.emod_def]; ring
    have hd2 : z₂ = (g : ℤ) * (z₂ / (g : ℤ)) + z₂ % (g : ℤ) := by rw [Int.emod_def]; ring
    set c : ℤ := z₁ / (g : ℤ) - z₂ / (g : ℤ)
    have hc : z₁ - z₂ = (g : ℤ) * c := by dsimp only [c]; linarith
    have hlt : -(g : ℤ) < z₁ - z₂ ∧ z₁ - z₂ < (g : ℤ) := by omega
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    linarith
  · intro r hr
    rw [mem_filter, mem_range] at hr
    set k : ℤ := (r : ℤ) - (a₀ + 1)
    set z : ℤ := a₀ + 1 + (k % (g : ℤ))
    have hkn : 0 ≤ k % (g : ℤ) := Int.emod_nonneg k (by omega)
    have hkl : k % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hz_mod : z % (g : ℤ) = (r : ℤ) := by
      have h1 : z % (g : ℤ) = ((a₀ + 1) + k) % (g : ℤ) := by
        dsimp only [z]
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      rw [h1]
      have h2 : (a₀ + 1) + k = (r : ℤ) := by dsimp only [k]; ring
      rw [h2, Int.emod_eq_of_lt (by omega) (by omega)]
    refine ⟨z, ?_, ?_⟩
    · rw [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hcop : IsCoprime (g : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hr.2
      have hdiv : z = (g : ℤ) * (z / (g : ℤ)) + (r : ℤ) := by
        rw [← hz_mod, Int.emod_def]; ring
      obtain ⟨u, v, huv⟩ := hcop
      refine ⟨u - v * (z / (g : ℤ)), v, ?_⟩
      linear_combination huv + v * hdiv
    · rw [hz_mod, Int.toNat_natCast]

lemma card_coprime_prefix (g : ℕ) (hg : 0 < g) (a₀ : ℤ) (N : ℕ) :
    ((Icc (a₀ + 1) (a₀ + (N : ℤ))).filter (fun z => IsCoprime (g : ℤ) z)).card =
      (N / g) * g.totient +
        ((range (N % g)).filter (fun j => Nat.Coprime g ((a₀ % (g : ℤ)).toNat + j + 1))).card := by
  have hq : N = (N / g) * g + N % g := by rw [mul_comm]; exact (Nat.div_add_mod N g).symm
  have hsplit : Icc (a₀ + 1) (a₀ + (N : ℤ)) =
      Icc (a₀ + 1) (a₀ + ((N / g * g : ℕ) : ℤ)) ∪
      Icc (a₀ + ((N / g * g : ℕ) : ℤ) + 1) (a₀ + (N : ℤ)) := by
    ext z
    simp only [mem_Icc, mem_union]
    omega
  have hdisj : Disjoint
      ((Icc (a₀ + 1) (a₀ + ((N / g * g : ℕ) : ℤ))).filter (fun z => IsCoprime (g : ℤ) z))
      ((Icc (a₀ + ((N / g * g : ℕ) : ℤ) + 1) (a₀ + (N : ℤ))).filter (fun z => IsCoprime (g : ℤ) z)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rw [mem_filter, mem_Icc] at h1 h2
    omega
  rw [hsplit, filter_union, card_union_of_disjoint hdisj]
  congr 1
  · -- Full blocks by induction on Q = N / g
    have hblocks : ∀ Q : ℕ,
        ((Icc (a₀ + 1) (a₀ + ((Q * g : ℕ) : ℤ))).filter (fun z => IsCoprime (g : ℤ) z)).card =
          Q * g.totient := by
      intro Q
      induction Q with
      | zero =>
        simp only [zero_mul, Nat.cast_zero, add_zero]
        have : Icc (a₀ + 1) a₀ = ∅ := by
          ext z; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [this, filter_empty, card_empty]
      | succ Q ih =>
        have hstep : Icc (a₀ + 1) (a₀ + (((Q + 1) * g : ℕ) : ℤ)) =
            Icc (a₀ + 1) (a₀ + ((Q * g : ℕ) : ℤ)) ∪
            Icc ((a₀ + ((Q * g : ℕ) : ℤ)) + 1) ((a₀ + ((Q * g : ℕ) : ℤ)) + (g : ℤ)) := by
          ext z
          simp only [mem_Icc, mem_union]
          have hqg : (((Q + 1) * g : ℕ) : ℤ) = ((Q * g : ℕ) : ℤ) + (g : ℤ) := by push_cast; ring
          omega
        have hd : Disjoint
            ((Icc (a₀ + 1) (a₀ + ((Q * g : ℕ) : ℤ))).filter (fun z => IsCoprime (g : ℤ) z))
            ((Icc ((a₀ + ((Q * g : ℕ) : ℤ)) + 1) ((a₀ + ((Q * g : ℕ) : ℤ)) + (g : ℤ))).filter
              (fun z => IsCoprime (g : ℤ) z)) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          rw [mem_filter, mem_Icc] at h1 h2
          omega
        rw [hstep, filter_union, card_union_of_disjoint hd, ih, card_coprime_block g hg]
        ring
    exact hblocks (N / g)
  · -- Remainder block of length N % g
    set base : ℤ := a₀ + ((N / g * g : ℕ) : ℤ)
    refine card_bij (fun z _ => (z - base - 1).toNat) ?_ ?_ ?_
    · intro z hz
      rw [mem_filter, mem_Icc] at hz
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rw [← Nat.isCoprime_iff_coprime]
      have hmod_nn : 0 ≤ a₀ % (g : ℤ) := Int.emod_nonneg a₀ (by omega)
      have ha_cast : (((a₀ % (g : ℤ)).toNat : ℕ) : ℤ) = a₀ % (g : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hj_cast : (((z - base - 1).toNat : ℕ) : ℤ) = z - base - 1 :=
        Int.toNat_of_nonneg (by omega)
      have hdiff : z - (((((a₀ % (g : ℤ)).toNat + (z - base - 1).toNat + 1 : ℕ) : ℤ))) =
          (g : ℤ) * (a₀ / (g : ℤ) + (N / g : ℤ)) := by
        push_cast
        rw [ha_cast, hj_cast]
        have hdiv : a₀ = (g : ℤ) * (a₀ / (g : ℤ)) + a₀ % (g : ℤ) := by rw [Int.emod_def]; ring
        dsimp only [base]
        push_cast
        linarith
      obtain ⟨u, v, huv⟩ := hz.2
      refine ⟨u + v * (a₀ / (g : ℤ) + (N / g : ℤ)), v, ?_⟩
      linear_combination huv - v * hdiff
    · intro z₁ hz₁ z₂ hz₂ heq
      rw [mem_filter, mem_Icc] at hz₁ hz₂
      have := congrArg (fun n : ℕ => (n : ℤ)) heq
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
      omega
    · intro j hj
      rw [mem_filter, mem_range] at hj
      refine ⟨base + (j : ℤ) + 1, ?_, by omega⟩
      rw [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hcop := Nat.isCoprime_iff_coprime.mpr hj.2
      have hmod_nn : 0 ≤ a₀ % (g : ℤ) := Int.emod_nonneg a₀ (by omega)
      have ha_cast : (((a₀ % (g : ℤ)).toNat : ℕ) : ℤ) = a₀ % (g : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hdiff : (base + (j : ℤ) + 1) - ((((a₀ % (g : ℤ)).toNat + j + 1 : ℕ) : ℤ)) =
          (g : ℤ) * (a₀ / (g : ℤ) + (N / g : ℤ)) := by
        push_cast
        rw [ha_cast]
        have hdiv : a₀ = (g : ℤ) * (a₀ / (g : ℤ)) + a₀ % (g : ℤ) := by rw [Int.emod_def]; ring
        dsimp only [base]
        push_cast
        linarith
      obtain ⟨u, v, huv⟩ := hcop
      refine ⟨u - v * (a₀ / (g : ℤ) + (N / g : ℤ)), v, ?_⟩
      linear_combination huv + v * hdiff

theorem coprime_210_lower (ℓ : ℕ) {p q : ℝ} (hpq : p < q) :
    V210 ℓ * (q - p) - E210 ℓ ≤
      (((openIntSet p q).filter (fun z => IsCoprime ((Nat.gcd ℓ 210 : ℕ) : ℤ) z)).card : ℝ) := by
  set g : ℕ := Nat.gcd ℓ 210
  have hg_eq : g = Nat.gcd (ℓ % 210) 210 := gcd_210_mod ℓ
  have hfin := v210N_totient_fin ⟨ℓ % 210, Nat.mod_lt ℓ (by norm_num)⟩
  dsimp only at hfin
  rw [← hg_eq] at hfin
  obtain ⟨hg_pos, hv_tot⟩ := hfin
  set a₀ : ℤ := ⌊p⌋
  set b₀ : ℤ := ⌈q⌉ - 1
  have hab : a₀ ≤ b₀ := by
    have hlt : (⌊p⌋ : ℝ) < (⌈q⌉ : ℝ) :=
      lt_of_le_of_lt (Int.floor_le p) (lt_of_lt_of_le hpq (Int.le_ceil q))
    have hltZ : ⌊p⌋ < ⌈q⌉ := by exact_mod_cast hlt
    omega
  set N : ℕ := (b₀ - a₀).toNat
  have hb_eq : b₀ = a₀ + (N : ℤ) := by
    have : ((N : ℕ) : ℤ) = b₀ - a₀ := Int.toNat_of_nonneg (by omega)
    omega
  have hlen : q - p ≤ (N : ℝ) + 1 := by
    have h1 : (a₀ : ℝ) ≤ p := Int.floor_le p
    have h2 : q ≤ (b₀ : ℝ) + 1 := by
      have : (b₀ : ℝ) + 1 = (⌈q⌉ : ℝ) := by dsimp only [b₀]; push_cast; ring
      rw [this]; exact Int.le_ceil q
    have h3 : (b₀ : ℝ) = (a₀ : ℝ) + (N : ℝ) := by exact_mod_cast hb_eq
    linarith
  have hcard := card_coprime_prefix g hg_pos a₀ N
  have hopen : openIntSet p q = Icc (a₀ + 1) (a₀ + (N : ℤ)) := by
    unfold openIntSet; rw [← hb_eq]
  rw [hopen, hcard]
  have hrem := e210N_rem_fin ⟨ℓ % 210, Nat.mod_lt ℓ (by norm_num)⟩
  dsimp only at hrem
  rw [← hg_eq] at hrem
  have ha_lt : (a₀ % (g : ℤ)).toNat < g := by
    have h1 := Int.emod_nonneg a₀ (by omega : (g : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos a₀ (by omega : (0 : ℤ) < g)
    omega
  have hrem_spec := hrem ((a₀ % (g : ℤ)).toNat) (mem_range.mpr ha_lt) (N % g) (mem_range.mpr (Nat.mod_lt N hg_pos))
  have hremR : (v210N g : ℝ) * ((N % g : ℕ) + 1) ≤
      2 * (e210N g : ℝ) +
        210 * (((range (N % g)).filter (fun j => Nat.Coprime g ((a₀ % (g : ℤ)).toNat + j + 1))).card : ℝ) := by
    exact_mod_cast hrem_spec
  have hv_totR : (v210N g : ℝ) * (g : ℝ) = 210 * (g.totient : ℝ) := by exact_mod_cast hv_tot
  have hN_eq : (N : ℝ) = ((N / g : ℕ) : ℝ) * (g : ℝ) + ((N % g : ℕ) : ℝ) := by
    have : N = (N / g) * g + N % g := by rw [mul_comm]; exact (Nat.div_add_mod N g).symm
    exact_mod_cast this
  have hv_nn : (0 : ℝ) ≤ V210 ℓ := by unfold V210; positivity
  have h1 : V210 ℓ * (q - p) ≤ V210 ℓ * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hlen hv_nn
  unfold V210 at h1 ⊢
  unfold E210
  rw [Nat.cast_add, Nat.cast_mul]
  have hmul : (v210N g : ℝ) * ((N : ℝ) + 1) =
      210 * (((N / g : ℕ) : ℝ) * (g.totient : ℝ)) + (v210N g : ℝ) * (((N % g : ℕ) : ℝ) + 1) := by
    rw [hN_eq]
    linear_combination ((N / g : ℕ) : ℝ) * hv_totR
  linarith

/-! ## Section 3: Odd primes p > 2 with closed-form quadratic double-antiderivative -/

def fPrime (p ℓ : ℕ) : ℝ :=
  if ℓ % (2 * p) = 0 then 1 / (2 * (p : ℝ))
  else if ℓ % (2 * p) = p then 1 / (p : ℝ)
  else 0

lemma fPrime_nonneg (p ℓ : ℕ) : 0 ≤ fPrime p ℓ := by
  unfold fPrime
  split_ifs <;> positivity

lemma fPrime_of_dvd {p ℓ : ℕ} (hp : p % 2 = 1) (hdvd : p ∣ ℓ) :
    fPrime p ℓ = if 2 ∣ ℓ then 1 / (2 * (p : ℝ)) else 1 / (p : ℝ) := by
  obtain ⟨m, rfl⟩ := hdvd
  unfold fPrime
  by_cases h2 : 2 ∣ p * m
  · have hm2 : 2 ∣ m := by
      rw [Nat.dvd_iff_mod_eq_zero] at h2 ⊢
      rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod] at h2
      exact h2
    obtain ⟨k, rfl⟩ := hm2
    have h0 : (p * (2 * k)) % (2 * p) = 0 := by
      have : p * (2 * k) = (2 * p) * k := by ring
      rw [this, Nat.mul_mod_right]
    rw [if_pos h0, if_pos h2]
  · have hm_odd : m % 2 = 1 := by
      have hne : m % 2 ≠ 0 := by
        intro h0
        exact h2 (by rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, h0, mul_zero]; rfl)
      omega
    have hm_eq : m = 2 * (m / 2) + 1 := by omega
    have hne0 : (p * m) % (2 * p) ≠ 0 := by
      intro h0
      have h2p : 2 * p ∣ p * m := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨k, hk⟩ := h2p
      exact h2 ⟨p * k, by linarith⟩
    have hmodp : (p * m) % (2 * p) = p := by
      have hpm : p * m = (2 * p) * (m / 2) + p := by
        calc p * m = p * (2 * (m / 2) + 1) := by rw [← hm_eq]
          _ = (2 * p) * (m / 2) + p := by ring
      rw [hpm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p < 2 * p)]
    rw [if_neg hne0, if_pos hmodp, if_neg h2]

private lemma succ_mod_of_lt {i M : ℕ} (h : i % M + 1 < M) : (i + 1) % M = i % M + 1 := by
  have hdiv : i = M * (i / M) + i % M := (Nat.div_add_mod i M).symm
  rw [show i + 1 = M * (i / M) + (i % M + 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

private lemma succ_mod_of_eq {i M : ℕ} (h : i % M + 1 = M) : (i + 1) % M = 0 := by
  have hdiv : i = M * (i / M) + i % M := (Nat.div_add_mod i M).symm
  rw [show i + 1 = M * (i / M + 1) by linarith, Nat.mul_mod_right]

def SPrime (p i : ℕ) : ℝ :=
  let r : ℝ := ((i % (2 * p) : ℕ) : ℝ)
  if i % (2 * p) < p then -(3 * r) / (4 * (p : ℝ) ^ 2)
  else 1 / (p : ℝ) - 3 * r / (4 * (p : ℝ) ^ 2)

def UPrime (p i : ℕ) : ℝ :=
  let r : ℝ := ((i % (2 * p) : ℕ) : ℝ)
  if i % (2 * p) < p then
    r / (4 * (p : ℝ)) - 3 * r ^ 2 / (8 * (p : ℝ) ^ 2)
  else
    -(1 / 8) + (r - (p : ℝ)) / (2 * (p : ℝ)) - 3 * (r - (p : ℝ)) ^ 2 / (8 * (p : ℝ) ^ 2)

lemma SPrime_step {p : ℕ} (hp : 0 < p) (i : ℕ) :
    SPrime p (i + 1) - SPrime p i = fPrime p (i + 1) - 3 / (4 * (p : ℝ) ^ 2) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlt2p : i % (2 * p) < 2 * p := Nat.mod_lt i (by omega)
  unfold SPrime fPrime
  by_cases h1 : i % (2 * p) + 1 < p
  · have hm : (i + 1) % (2 * p) = i % (2 * p) + 1 := succ_mod_of_lt (by omega)
    simp only [hm, if_pos h1, if_pos (by omega : i % (2 * p) < p),
      if_neg (by omega : i % (2 * p) + 1 ≠ 0), if_neg (by omega : i % (2 * p) + 1 ≠ p)]
    push_cast; field_simp; ring
  · by_cases h2 : i % (2 * p) + 1 = p
    · have hm : (i + 1) % (2 * p) = p := (succ_mod_of_lt (by omega)).trans h2
      simp only [hm, if_neg (by omega : ¬ p < p), if_pos (by omega : i % (2 * p) < p),
        if_neg (by omega : p ≠ 0), ite_true]
      have hr : ((i % (2 * p) : ℕ) : ℝ) = (p : ℝ) - 1 := by
        have h' : ((i % (2 * p) : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast h2
        linarith
      rw [hr]; field_simp; ring
    · by_cases h3 : i % (2 * p) + 1 < 2 * p
      · have hm : (i + 1) % (2 * p) = i % (2 * p) + 1 := succ_mod_of_lt h3
        simp only [hm, if_neg (by omega : ¬ i % (2 * p) + 1 < p), if_neg (by omega : ¬ i % (2 * p) < p),
          if_neg (by omega : i % (2 * p) + 1 ≠ 0), if_neg (by omega : i % (2 * p) + 1 ≠ p)]
        push_cast; field_simp; ring
      · have hi : i % (2 * p) = 2 * p - 1 := by omega
        have hm : (i + 1) % (2 * p) = 0 := succ_mod_of_eq (by omega)
        simp only [hm, if_pos hp, if_neg (by omega : ¬ i % (2 * p) < p), ite_true]
        have hr : ((i % (2 * p) : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
          have : i % (2 * p) + 1 = 2 * p := by omega
          have h' : ((i % (2 * p) : ℕ) : ℝ) + 1 = 2 * (p : ℝ) := by exact_mod_cast this
          linarith
        rw [hr]; simp only [Nat.cast_zero]; field_simp; ring

lemma SPrime_bound {p : ℕ} (hp : 0 < p) (i : ℕ) :
    |SPrime p i + 1 / (4 * (p : ℝ))| ≤ 1 / (2 * (p : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlt2p : i % (2 * p) < 2 * p := Nat.mod_lt i (by omega)
  unfold SPrime
  rw [abs_le]
  split_ifs with hlt
  · have hr0 : (0 : ℝ) ≤ ((i % (2 * p) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrp : ((i % (2 * p) : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlt.le
    constructor
    · have hnum : (0 : ℝ) ≤ (p : ℝ) * (3 * (p : ℝ) - 3 * ((i % (2 * p) : ℕ) : ℝ)) := by nlinarith
      have hdiff : -(3 * ((i % (2 * p) : ℕ) : ℝ)) / (4 * (p : ℝ) ^ 2) + 1 / (4 * (p : ℝ)) -
          (-(1 / (2 * (p : ℝ)))) = (3 * (p : ℝ) - 3 * ((i % (2 * p) : ℕ) : ℝ)) / (4 * (p : ℝ) ^ 2) := by
        field_simp; ring
      have : (0 : ℝ) ≤ (3 * (p : ℝ) - 3 * ((i % (2 * p) : ℕ) : ℝ)) / (4 * (p : ℝ) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    · have hdiff : 1 / (2 * (p : ℝ)) -
          (-(3 * ((i % (2 * p) : ℕ) : ℝ)) / (4 * (p : ℝ) ^ 2) + 1 / (4 * (p : ℝ))) =
          ((p : ℝ) + 3 * ((i % (2 * p) : ℕ) : ℝ)) / (4 * (p : ℝ) ^ 2) := by
        field_simp; ring
      have : (0 : ℝ) ≤ ((p : ℝ) + 3 * ((i % (2 * p) : ℕ) : ℝ)) / (4 * (p : ℝ) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith
  · have hrlo : (p : ℝ) ≤ ((i % (2 * p) : ℕ) : ℝ) := by exact_mod_cast (not_lt.mp hlt)
    have hrhi : ((i % (2 * p) : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hlt2p.le
    constructor
    · have hdiff : 1 / (p : ℝ) - 3 * ((i % (2 * p) : ℕ) : ℝ) / (4 * (p : ℝ) ^ 2) + 1 / (4 * (p : ℝ)) -
          (-(1 / (2 * (p : ℝ)))) = (7 * (p : ℝ) - 3 * ((i % (2 * p) : ℕ) : ℝ)) / (4 * (p : ℝ) ^ 2) := by
        field_simp; ring
      have : (0 : ℝ) ≤ (7 * (p : ℝ) - 3 * ((i % (2 * p) : ℕ) : ℝ)) / (4 * (p : ℝ) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    · have hdiff : 1 / (2 * (p : ℝ)) -
          (1 / (p : ℝ) - 3 * ((i % (2 * p) : ℕ) : ℝ) / (4 * (p : ℝ) ^ 2) + 1 / (4 * (p : ℝ))) =
          (3 * ((i % (2 * p) : ℕ) : ℝ) - 3 * (p : ℝ)) / (4 * (p : ℝ) ^ 2) := by
        field_simp; ring
      have : (0 : ℝ) ≤ (3 * ((i % (2 * p) : ℕ) : ℝ) - 3 * (p : ℝ)) / (4 * (p : ℝ) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith

lemma UPrime_step {p : ℕ} (hp : 0 < p) (i : ℕ) :
    UPrime p (i + 1) - UPrime p i =
      SPrime p i - (-(1 / (4 * (p : ℝ))) + 3 / (8 * (p : ℝ) ^ 2)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlt2p : i % (2 * p) < 2 * p := Nat.mod_lt i (by omega)
  unfold UPrime SPrime
  by_cases h1 : i % (2 * p) + 1 < p
  · have hm : (i + 1) % (2 * p) = i % (2 * p) + 1 := succ_mod_of_lt (by omega)
    simp only [hm, if_pos h1, if_pos (by omega : i % (2 * p) < p)]
    push_cast; field_simp; ring
  · by_cases h2 : i % (2 * p) + 1 = p
    · have hm : (i + 1) % (2 * p) = p := (succ_mod_of_lt (by omega)).trans h2
      simp only [hm, if_neg (by omega : ¬ p < p), if_pos (by omega : i % (2 * p) < p)]
      have hr : ((i % (2 * p) : ℕ) : ℝ) = (p : ℝ) - 1 := by
        have h' : ((i % (2 * p) : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast h2
        linarith
      rw [hr]; field_simp; ring
    · by_cases h3 : i % (2 * p) + 1 < 2 * p
      · have hm : (i + 1) % (2 * p) = i % (2 * p) + 1 := succ_mod_of_lt h3
        simp only [hm, if_neg (by omega : ¬ i % (2 * p) + 1 < p), if_neg (by omega : ¬ i % (2 * p) < p)]
        push_cast; field_simp; ring
      · have hi : i % (2 * p) = 2 * p - 1 := by omega
        have hm : (i + 1) % (2 * p) = 0 := succ_mod_of_eq (by omega)
        simp only [hm, if_pos hp, if_neg (by omega : ¬ i % (2 * p) < p)]
        have hr : ((i % (2 * p) : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
          have : i % (2 * p) + 1 = 2 * p := by omega
          have h' : ((i % (2 * p) : ℕ) : ℝ) + 1 = 2 * (p : ℝ) := by exact_mod_cast this
          linarith
        rw [hr]; simp only [Nat.cast_zero]; field_simp; ring

lemma UPrime_bound {p : ℕ} (hp : 0 < p) (i : ℕ) :
    |UPrime p i + 1 / 24| ≤ 1 / 12 := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlt2p : i % (2 * p) < 2 * p := Nat.mod_lt i (by omega)
  unfold UPrime
  rw [abs_le]
  split_ifs with hlt
  · set t : ℝ := ((i % (2 * p) : ℕ) : ℝ) / (p : ℝ)
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    have ht1 : t ≤ 1 := by
      dsimp only [t]; rw [div_le_one hpR]; exact_mod_cast hlt.le
    have hval : ((i % (2 * p) : ℕ) : ℝ) / (4 * (p : ℝ)) -
        3 * ((i % (2 * p) : ℕ) : ℝ) ^ 2 / (8 * (p : ℝ) ^ 2) = t / 4 - 3 * t ^ 2 / 8 := by
      dsimp only [t]; field_simp
    rw [hval]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 1 + 3 * t by linarith)]
    · nlinarith [sq_nonneg (3 * t - 1)]
  · set t : ℝ := (((i % (2 * p) : ℕ) : ℝ) - (p : ℝ)) / (p : ℝ)
    have hrlo : (p : ℝ) ≤ ((i % (2 * p) : ℕ) : ℝ) := by exact_mod_cast (not_lt.mp hlt)
    have hrhi : ((i % (2 * p) : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hlt2p.le
    have ht0 : 0 ≤ t := by dsimp only [t]; exact div_nonneg (by linarith) hpR.le
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one hpR]; linarith
    have hval : -(1 / 8) + (((i % (2 * p) : ℕ) : ℝ) - (p : ℝ)) / (2 * (p : ℝ)) -
        3 * (((i % (2 * p) : ℕ) : ℝ) - (p : ℝ)) ^ 2 / (8 * (p : ℝ) ^ 2) =
        -(1 / 8) + t / 2 - 3 * t ^ 2 / 8 := by
      dsimp only [t]; field_simp
    rw [hval]
    constructor
    · nlinarith [mul_nonneg ht0 (show 0 ≤ 4 - 3 * t by linarith)]
    · nlinarith [sq_nonneg (3 * t - 2)]

theorem fPrime_single_sbp {N p : ℕ} {f : ℕ → ℝ} (hp : 0 < p)
    (hf0 : f 0 = 0) (hfN : f N = 0) :
    |∑ i ∈ range N, (fPrime p (i + 1) - 3 / (4 * (p : ℝ) ^ 2)) * f (i + 1)| ≤
      (1 / (2 * (p : ℝ))) * FareySmoothing.normSum N (FareySmoothing.step f) := by
  refine single_sbp (S := fun i => SPrime p i + 1 / (4 * (p : ℝ))) ?_ ?_ hf0 hfN
  · intro i _
    have := SPrime_step hp i
    linarith
  · intro i _
    exact SPrime_bound hp i

theorem fPrime_double_sbp {N p : ℕ} {f : ℕ → ℝ} (hp : 0 < p)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfN : f N = 0) (hfN1 : f (N + 1) = 0) :
    |∑ i ∈ range N, (fPrime p (i + 1) - 3 / (4 * (p : ℝ) ^ 2)) * f (i + 1)| ≤
      (1 / 12 : ℝ) * FareySmoothing.normSum N (FareySmoothing.step (FareySmoothing.step f)) := by
  refine double_sbp (S := SPrime p) (U := fun i => UPrime p i + 1 / 24)
    (cS := -(1 / (4 * (p : ℝ))) + 3 / (8 * (p : ℝ) ^ 2)) ?_ ?_ ?_ hf0 hf1 hfN hfN1
  · intro i _; exact SPrime_step hp i
  · intro i _
    have := UPrime_step hp i
    linarith
  · intro i _; exact UPrime_bound hp (i + 1)

/-! ## Section 4: Parity-aware prime multiple bounds and unclamped level sieve -/

lemma card_openIntSet_le {a b : ℝ} (hab : a < b) :
    ((openIntSet a b).card : ℝ) ≤ (b - a) + 1 := by
  unfold openIntSet
  rw [Int.card_Icc]
  have h1 : (⌊a⌋ : ℝ) > a - 1 := by linarith [Int.lt_floor_add_one a]
  have h2 : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
  by_cases hle : ⌊a⌋ + 1 ≤ ⌈b⌉ - 1
  · have hnn : 0 ≤ ⌈b⌉ - 1 + 1 - (⌊a⌋ + 1) := by omega
    have hcast : (((⌈b⌉ - 1 + 1 - (⌊a⌋ + 1)).toNat : ℕ) : ℝ) = (⌈b⌉ : ℝ) - (⌊a⌋ : ℝ) - 1 := by
      have : (((⌈b⌉ - 1 + 1 - (⌊a⌋ + 1)).toNat : ℕ) : ℤ) = ⌈b⌉ - 1 + 1 - (⌊a⌋ + 1) :=
        Int.toNat_of_nonneg hnn
      have hR : (((⌈b⌉ - 1 + 1 - (⌊a⌋ + 1)).toNat : ℕ) : ℝ) =
          ((⌈b⌉ - 1 + 1 - (⌊a⌋ + 1) : ℤ) : ℝ) := by exact_mod_cast this
      rw [hR]; push_cast; ring
    rw [hcast]
    linarith
  · have hzero : (⌈b⌉ - 1 + 1 - (⌊a⌋ + 1)).toNat = 0 := by omega
    rw [hzero, Nat.cast_zero]
    linarith

lemma card_multiples_openIntSet_le {p : ℕ} (hp : 0 < p) {a b : ℝ} (hab : a < b) :
    (((openIntSet a b).filter (fun z => (p : ℤ) ∣ z)).card : ℝ) ≤
      (b - a) / (p : ℝ) + 1 := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcard : ((openIntSet a b).filter (fun z => (p : ℤ) ∣ z)).card ≤
      (openIntSet (a / (p : ℝ)) (b / (p : ℝ))).card := by
    refine card_le_card_of_injOn (fun z => z / (p : ℤ)) ?_ ?_
    · intro z hz
      simp only [mem_coe, mem_filter, mem_openIntSet] at hz ⊢
      obtain ⟨m, rfl⟩ := hz.2
      rw [Int.mul_ediv_cancel_left m (by omega : (p : ℤ) ≠ 0)]
      have h1 : a < (p : ℝ) * (m : ℝ) := by exact_mod_cast hz.1.1
      have h2 : (p : ℝ) * (m : ℝ) < b := by exact_mod_cast hz.1.2
      exact ⟨(div_lt_iff₀ hpR).mpr (by linarith), (lt_div_iff₀ hpR).mpr (by linarith)⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [mem_coe, mem_filter] at hz₁ hz₂
      obtain ⟨m₁, rfl⟩ := hz₁.2
      obtain ⟨m₂, rfl⟩ := hz₂.2
      dsimp only at heq
      rw [Int.mul_ediv_cancel_left m₁ (by omega), Int.mul_ediv_cancel_left m₂ (by omega)] at heq
      rw [heq]
  have h1 : (((openIntSet a b).filter (fun z => (p : ℤ) ∣ z)).card : ℝ) ≤
      ((openIntSet (a / (p : ℝ)) (b / (p : ℝ))).card : ℝ) := by exact_mod_cast hcard
  have h2 := card_openIntSet_le (div_lt_div_of_pos_right hab hpR)
  rw [← sub_div] at h2
  exact h1.trans h2

lemma card_odd_multiples_openIntSet_le {p : ℕ} (hp : p % 2 = 1) {a b : ℝ} (hab : a < b) :
    (((openIntSet a b).filter (fun z => (p : ℤ) ∣ z ∧ ¬ ((2 : ℤ) ∣ z))).card : ℝ) ≤
      (b - a) / (2 * (p : ℝ)) + 1 := by
  have hp_pos : 0 < p := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have h2pR : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  have hcard : ((openIntSet a b).filter (fun z => (p : ℤ) ∣ z ∧ ¬ ((2 : ℤ) ∣ z))).card ≤
      (openIntSet ((a - (p : ℝ)) / (2 * (p : ℝ))) ((b - (p : ℝ)) / (2 * (p : ℝ)))).card := by
    refine card_le_card_of_injOn (fun z => (z - (p : ℤ)) / (2 * (p : ℤ))) ?_ ?_
    · intro z hz
      simp only [mem_coe, mem_filter, mem_openIntSet] at hz ⊢
      obtain ⟨m, rfl⟩ := hz.2.1
      have hm_odd : ¬ ((2 : ℤ) ∣ m) := by
        intro ⟨k, hk⟩
        exact hz.2.2 ⟨(p : ℤ) * k, by rw [hk]; ring⟩
      have hm_form : ∃ k : ℤ, m = 2 * k + 1 := by
        refine ⟨m / 2, ?_⟩
        have hrem : m = 2 * (m / 2) + m % 2 := by rw [Int.emod_def]; ring
        have hmod : m % 2 = 1 := by
          have h0 : 0 ≤ m % 2 := Int.emod_nonneg m (by norm_num)
          have h2 : m % 2 < 2 := Int.emod_lt_of_pos m (by norm_num)
          have hne0 : m % 2 ≠ 0 := fun h => hm_odd (Int.dvd_of_emod_eq_zero h)
          omega
        omega
      obtain ⟨k, rfl⟩ := hm_form
      have hsub : (p : ℤ) * (2 * k + 1) - (p : ℤ) = (2 * (p : ℤ)) * k := by ring
      rw [hsub, Int.mul_ediv_cancel_left k (by omega : 2 * (p : ℤ) ≠ 0)]
      have h1 : a < (p : ℝ) * (2 * (k : ℝ) + 1) := by exact_mod_cast hz.1.1
      have h2 : (p : ℝ) * (2 * (k : ℝ) + 1) < b := by exact_mod_cast hz.1.2
      exact ⟨(div_lt_iff₀ h2pR).mpr (by linarith), (lt_div_iff₀ h2pR).mpr (by linarith)⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [mem_coe, mem_filter] at hz₁ hz₂
      obtain ⟨m₁, rfl⟩ := hz₁.2.1
      obtain ⟨m₂, rfl⟩ := hz₂.2.1
      have hodd : ∀ m : ℤ, ¬ ((2 : ℤ) ∣ (p : ℤ) * m) → ∃ k : ℤ, m = 2 * k + 1 := by
        intro m hm
        have hm2 : ¬ ((2 : ℤ) ∣ m) := fun ⟨k, hk⟩ => hm ⟨(p : ℤ) * k, by rw [hk]; ring⟩
        refine ⟨m / 2, ?_⟩
        have hrem : m = 2 * (m / 2) + m % 2 := by rw [Int.emod_def]; ring
        have h0 := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0)
        have h2 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 2)
        have hne0 : m % 2 ≠ 0 := fun h => hm2 (Int.dvd_of_emod_eq_zero h)
        omega
      obtain ⟨k₁, rfl⟩ := hodd m₁ hz₁.2.2
      obtain ⟨k₂, rfl⟩ := hodd m₂ hz₂.2.2
      dsimp only at heq
      have h1 : (p : ℤ) * (2 * k₁ + 1) - (p : ℤ) = (2 * (p : ℤ)) * k₁ := by ring
      have h2 : (p : ℤ) * (2 * k₂ + 1) - (p : ℤ) = (2 * (p : ℤ)) * k₂ := by ring
      rw [h1, h2, Int.mul_ediv_cancel_left k₁ (by omega), Int.mul_ediv_cancel_left k₂ (by omega)] at heq
      rw [heq]
  have h1 : (((openIntSet a b).filter (fun z => (p : ℤ) ∣ z ∧ ¬ ((2 : ℤ) ∣ z))).card : ℝ) ≤
      ((openIntSet ((a - (p : ℝ)) / (2 * (p : ℝ))) ((b - (p : ℝ)) / (2 * (p : ℝ)))).card : ℝ) := by
    exact_mod_cast hcard
  have h2 := card_openIntSet_le (div_lt_div_of_pos_right (by linarith : a - (p : ℝ) < b - (p : ℝ)) h2pR)
  have hlen : (b - (p : ℝ)) / (2 * (p : ℝ)) - (a - (p : ℝ)) / (2 * (p : ℝ)) = (b - a) / (2 * (p : ℝ)) := by
    ring
  rw [hlen] at h2
  exact h1.trans h2

def omegaGt7 (ℓ : ℕ) : ℕ := (ℓ.primeFactors.filter (7 < ·)).card

def sieveWeight (primesY : Finset ℕ) (r Y : ℕ) (ℓ : ℕ) : ℝ :=
  V210 ℓ - (∑ pr ∈ primesY, fPrime pr ℓ) - (r : ℝ) / (Y : ℝ)

def sieveErr (ℓ : ℕ) : ℝ :=
  E210 ℓ + (omegaGt7 ℓ : ℝ)

lemma sieveErr_nonneg (ℓ : ℕ) : 0 ≤ sieveErr ℓ := by
  unfold sieveErr
  exact add_nonneg (E210_nonneg ℓ) (Nat.cast_nonneg _)

theorem level_sieve {primesY : Finset ℕ} {r Y ℓ : ℕ} {p q : ℝ}
    (hℓ : 1 ≤ ℓ) (hY : 0 < Y)
    (hprimesY : ∀ pr : ℕ, pr.Prime → 7 < pr → pr ≤ Y → pr ∈ primesY)
    (hr : (ℓ.primeFactors.filter (Y < ·)).card ≤ r)
    (hpq : p < q) :
    sieveWeight primesY r Y ℓ * (q - p) - sieveErr ℓ ≤
      (((openIntSet p q).filter (fun z => IsCoprime (ℓ : ℤ) z)).card : ℝ) := by
  have hYR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  set A : Finset ℤ := (openIntSet p q).filter (fun z => IsCoprime ((Nat.gcd ℓ 210 : ℕ) : ℤ) z)
  set B : Finset ℤ := (openIntSet p q).filter (fun z => IsCoprime (ℓ : ℤ) z)
  have hBA : B ⊆ A := by
    intro z hz
    rw [mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    obtain ⟨d, hd⟩ := Nat.gcd_dvd_left ℓ 210
    obtain ⟨u, v, huv⟩ := hz.2
    refine ⟨u * (d : ℤ), v, ?_⟩
    have hdZ : (ℓ : ℤ) = ((Nat.gcd ℓ 210 : ℕ) : ℤ) * (d : ℤ) := by exact_mod_cast hd
    linear_combination huv - u * hdZ
  set P7 : Finset ℕ := ℓ.primeFactors.filter (7 < ·)
  let M (pr : ℕ) : Finset ℤ :=
    (openIntSet p q).filter (fun z => (pr : ℤ) ∣ z ∧ (2 ∣ ℓ → ¬ ((2 : ℤ) ∣ z)))
  have hsub_sdiff : A \ B ⊆ P7.biUnion M := by
    intro z hz
    rw [mem_sdiff] at hz
    obtain ⟨hzA, hzB⟩ := hz
    rw [mem_filter] at hzA hzB
    have hnot_cop : ¬ IsCoprime (ℓ : ℤ) z := fun h => hzB ⟨hzA.1, h⟩
    have hgcd_gt : 1 < Nat.gcd ℓ z.natAbs := by
      by_contra! hle
      have h0 : Nat.gcd ℓ z.natAbs ≠ 0 := by
        intro h0
        have := Nat.gcd_eq_zero_iff.mp h0
        omega
      have h1 : Nat.gcd ℓ z.natAbs = 1 := by omega
      have hcopN : ℓ.Coprime z.natAbs := h1
      have hcopZ : IsCoprime (ℓ : ℤ) (z.natAbs : ℤ) := Nat.isCoprime_iff_coprime.mpr hcopN
      rcases Int.natAbs_eq z with hpos | hneg
      · exact hnot_cop (by rwa [← hpos] at hcopZ)
      · obtain ⟨u, v, huv⟩ := hcopZ
        exact hnot_cop ⟨u, -v, by linear_combination huv - v * hneg⟩
    obtain ⟨pr, hpr_prime, hpr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd ℓ z.natAbs ≠ 1)
    have hpr_dvd_l : pr ∣ ℓ := hpr_dvd.trans (Nat.gcd_dvd_left _ _)
    have hpr_dvd_zN : pr ∣ z.natAbs := hpr_dvd.trans (Nat.gcd_dvd_right _ _)
    have hpr_dvd_z : (pr : ℤ) ∣ z := Int.natCast_dvd.mpr hpr_dvd_zN
    have hpr_gt7 : 7 < pr := by
      by_contra! hle7
      have hpr_210 : pr ∣ 210 := by
        have hge2 := hpr_prime.two_le
        interval_cases pr <;> first | decide | exact absurd hpr_prime (by decide)
      have hpr_gcd210 : pr ∣ Nat.gcd ℓ 210 := Nat.dvd_gcd hpr_dvd_l hpr_210
      obtain ⟨u, v, huv⟩ := hzA.2
      obtain ⟨a, ha⟩ := hpr_gcd210
      obtain ⟨b, hb⟩ := hpr_dvd_z
      have haZ : ((Nat.gcd ℓ 210 : ℕ) : ℤ) = (pr : ℤ) * (a : ℤ) := by exact_mod_cast ha
      have hpr_dvd_1 : (pr : ℤ) ∣ 1 := ⟨u * (a : ℤ) + v * b, by linear_combination -huv + u * haZ + v * hb⟩
      have hpr_dvd_1N : pr ∣ 1 := Int.natCast_dvd_natCast.mp hpr_dvd_1
      exact hpr_prime.not_dvd_one hpr_dvd_1N
    rw [mem_biUnion]
    refine ⟨pr, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr_prime, hpr_dvd_l, by omega⟩, hpr_gt7⟩, ?_⟩
    rw [mem_filter]
    refine ⟨hzA.1, hpr_dvd_z, ?_⟩
    intro h2l h2z
    have h2_gcd : 2 ∣ Nat.gcd ℓ 210 := Nat.dvd_gcd h2l (by norm_num)
    obtain ⟨a, ha⟩ := h2_gcd
    obtain ⟨b, hb⟩ := h2z
    obtain ⟨u, v, huv⟩ := hzA.2
    have haZ : ((Nat.gcd ℓ 210 : ℕ) : ℤ) = 2 * (a : ℤ) := by exact_mod_cast ha
    have h2_dvd_1 : (2 : ℤ) ∣ 1 := ⟨u * (a : ℤ) + v * b, by linear_combination -huv + u * haZ + v * hb⟩
    omega
  have hcard_sdiff : A.card ≤ B.card + ∑ pr ∈ P7, (M pr).card := by
    have h1 : A.card - B.card = (A \ B).card := (card_sdiff_of_subset hBA).symm
    have h2 : (A \ B).card ≤ (P7.biUnion M).card := card_le_card hsub_sdiff
    have h3 : (P7.biUnion M).card ≤ ∑ pr ∈ P7, (M pr).card := card_biUnion_le
    have h4 : B.card ≤ A.card := card_le_card hBA
    omega
  -- Bound each (M pr).card
  have hM_le : ∀ pr ∈ P7,
      ((M pr).card : ℝ) ≤ fPrime pr ℓ * (q - p) + 1 := by
    intro pr hpr
    rw [mem_filter, Nat.mem_primeFactors] at hpr
    obtain ⟨⟨hpr_prime, hpr_dvd, _⟩, hpr_gt7⟩ := hpr
    have hpr_odd : pr % 2 = 1 := by
      have := hpr_prime.eq_two_or_odd
      omega
    rw [fPrime_of_dvd hpr_odd hpr_dvd]
    by_cases h2l : 2 ∣ ℓ
    · rw [if_pos h2l]
      have hMeq : M pr = (openIntSet p q).filter (fun z => (pr : ℤ) ∣ z ∧ ¬ ((2 : ℤ) ∣ z)) := by
        ext z; simp [M, h2l]
      rw [hMeq]
      have := card_odd_multiples_openIntSet_le hpr_odd hpq
      linarith [show 1 / (2 * (pr : ℝ)) * (q - p) = (q - p) / (2 * (pr : ℝ)) by ring]
    · rw [if_neg h2l]
      have hMeq : M pr = (openIntSet p q).filter (fun z => (pr : ℤ) ∣ z) := by
        ext z; simp [M, h2l]
      rw [hMeq]
      have := card_multiples_openIntSet_le (by omega : 0 < pr) hpq
      linarith [show 1 / (pr : ℝ) * (q - p) = (q - p) / (pr : ℝ) by ring]
  -- Split P7 into ≤ Y and > Y
  have hsum_M : (∑ pr ∈ P7, ((M pr).card : ℝ)) ≤
      ((∑ pr ∈ primesY, fPrime pr ℓ) + (r : ℝ) / (Y : ℝ)) * (q - p) + (omegaGt7 ℓ : ℝ) := by
    have h1 : (∑ pr ∈ P7, ((M pr).card : ℝ)) ≤ ∑ pr ∈ P7, (fPrime pr ℓ * (q - p) + 1) :=
      sum_le_sum hM_le
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul] at h1
    have hsplit : ∑ pr ∈ P7, fPrime pr ℓ =
        (∑ pr ∈ P7.filter (· ≤ Y), fPrime pr ℓ) + ∑ pr ∈ P7.filter (fun pr => ¬ pr ≤ Y), fPrime pr ℓ :=
      (sum_filter_add_sum_filter_not P7 (· ≤ Y) _).symm
    have hlo : ∑ pr ∈ P7.filter (· ≤ Y), fPrime pr ℓ ≤ ∑ pr ∈ primesY, fPrime pr ℓ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun pr _ _ => fPrime_nonneg pr ℓ)
      intro pr hpr
      rw [mem_filter, mem_filter, Nat.mem_primeFactors] at hpr
      exact hprimesY pr hpr.1.1.1 hpr.1.2 hpr.2
    have hhi : ∑ pr ∈ P7.filter (fun pr => ¬ pr ≤ Y), fPrime pr ℓ ≤ (r : ℝ) / (Y : ℝ) := by
      have hsubY : P7.filter (fun pr => ¬ pr ≤ Y) ⊆ ℓ.primeFactors.filter (Y < ·) := by
        intro pr hpr
        rw [mem_filter, mem_filter] at hpr
        rw [mem_filter]
        exact ⟨hpr.1.1, by omega⟩
      have hterm : ∀ pr ∈ P7.filter (fun pr => ¬ pr ≤ Y), fPrime pr ℓ ≤ 1 / (Y : ℝ) := by
        intro pr hpr
        rw [mem_filter, mem_filter, Nat.mem_primeFactors] at hpr
        have hpr_pos : (0 : ℝ) < (pr : ℝ) := by exact_mod_cast (by omega : 0 < pr)
        have hpr_gtY : (Y : ℝ) < (pr : ℝ) := by exact_mod_cast (show Y < pr by omega)
        unfold fPrime
        split_ifs
        · calc 1 / (2 * (pr : ℝ)) ≤ 1 / (pr : ℝ) := by
                rw [one_div_le_one_div (by positivity) hpr_pos]; linarith
            _ ≤ 1 / (Y : ℝ) := by
                rw [one_div_le_one_div hpr_pos hYR]; exact hpr_gtY.le
        · rw [one_div_le_one_div hpr_pos hYR]; exact hpr_gtY.le
        · positivity
      calc ∑ pr ∈ P7.filter (fun pr => ¬ pr ≤ Y), fPrime pr ℓ
          ≤ ∑ _pr ∈ P7.filter (fun pr => ¬ pr ≤ Y), (1 / (Y : ℝ)) := sum_le_sum hterm
        _ = ((P7.filter (fun pr => ¬ pr ≤ Y)).card : ℝ) * (1 / (Y : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((ℓ.primeFactors.filter (Y < ·)).card : ℝ) * (1 / (Y : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsubY) (by positivity)
        _ ≤ (r : ℝ) * (1 / (Y : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
        _ = (r : ℝ) / (Y : ℝ) := by ring
    have hmul := mul_le_mul_of_nonneg_right (by linarith : ∑ pr ∈ P7, fPrime pr ℓ ≤ (∑ pr ∈ primesY, fPrime pr ℓ) + (r : ℝ) / (Y : ℝ)) (sub_nonneg.mpr hpq.le)
    unfold omegaGt7
    linarith
  have hA_lo := coprime_210_lower ℓ hpq
  have hcardR : (A.card : ℝ) ≤ (B.card : ℝ) + ∑ pr ∈ P7, ((M pr).card : ℝ) := by
    exact_mod_cast hcard_sdiff
  unfold sieveWeight sieveErr
  linarith

/-! ## Section 5: Combined weighted sum lower bound -/

theorem weighted_sieve_lower {N r Y : ℕ} {primesLo primesHi : Finset ℕ} {f : ℕ → ℝ}
    (hdisj : Disjoint primesLo primesHi)
    (hpos_lo : ∀ pr ∈ primesLo, 0 < pr)
    (hpos_hi : ∀ pr ∈ primesHi, 0 < pr)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfN : f N = 0) (hfN1 : f (N + 1) = 0) :
    (768 / 1225 - (3 / 4 : ℝ) * (∑ pr ∈ primesLo ∪ primesHi, 1 / (pr : ℝ) ^ 2) - (r : ℝ) / (Y : ℝ)) *
        (∑ i ∈ range N, f (i + 1))
      - ((187 / 700 + (primesLo.card : ℝ) / 12) *
          FareySmoothing.normSum N (FareySmoothing.step (FareySmoothing.step f))
        + (∑ pr ∈ primesHi, 1 / (2 * (pr : ℝ))) *
          FareySmoothing.normSum N (FareySmoothing.step f)) ≤
      ∑ i ∈ range N, sieveWeight (primesLo ∪ primesHi) r Y (i + 1) * f (i + 1) := by
  set P := primesLo ∪ primesHi
  set α : ℝ := 768 / 1225 - (3 / 4 : ℝ) * (∑ pr ∈ P, 1 / (pr : ℝ) ^ 2) - (r : ℝ) / (Y : ℝ)
  have hdecomp :
      (∑ i ∈ range N, sieveWeight P r Y (i + 1) * f (i + 1)) - α * (∑ i ∈ range N, f (i + 1)) =
      (∑ i ∈ range N, (V210 (i + 1) - 768 / 1225) * f (i + 1)) -
        ∑ pr ∈ P, ∑ i ∈ range N, (fPrime pr (i + 1) - 3 / (4 * (pr : ℝ) ^ 2)) * f (i + 1) := by
    rw [mul_sum, ← sum_sub_distrib, sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold sieveWeight
    dsimp only [α]
    have hmul : (3 / 4 : ℝ) * (∑ pr ∈ P, 1 / (pr : ℝ) ^ 2) = ∑ pr ∈ P, 3 / (4 * (pr : ℝ) ^ 2) := by
      rw [mul_sum]; refine sum_congr rfl fun pr _ => by ring
    rw [hmul, ← sum_mul, sum_sub_distrib]
    ring
  have hV := V210_double_sbp hf0 hf1 hfN hfN1
  have hPlo : |∑ pr ∈ primesLo, ∑ i ∈ range N, (fPrime pr (i + 1) - 3 / (4 * (pr : ℝ) ^ 2)) * f (i + 1)| ≤
      ((primesLo.card : ℝ) / 12) * FareySmoothing.normSum N (FareySmoothing.step (FareySmoothing.step f)) := by
    calc |∑ pr ∈ primesLo, ∑ i ∈ range N, (fPrime pr (i + 1) - 3 / (4 * (pr : ℝ) ^ 2)) * f (i + 1)|
        ≤ ∑ pr ∈ primesLo, |∑ i ∈ range N, (fPrime pr (i + 1) - 3 / (4 * (pr : ℝ) ^ 2)) * f (i + 1)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _pr ∈ primesLo, (1 / 12 : ℝ) * FareySmoothing.normSum N (FareySmoothing.step (FareySmoothing.step f)) :=
          sum_le_sum fun pr hpr => fPrime_double_sbp (hpos_lo pr hpr) hf0 hf1 hfN hfN1
      _ = ((primesLo.card : ℝ) / 12) * FareySmoothing.normSum N (FareySmoothing.step (FareySmoothing.step f)) := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hPhi : |∑ pr ∈ primesHi, ∑ i ∈ range N, (fPrime pr (i + 1) - 3 / (4 * (pr : ℝ) ^ 2)) * f (i + 1)| ≤
      (∑ pr ∈ primesHi, 1 / (2 * (pr : ℝ))) * FareySmoothing.normSum N (FareySmoothing.step f) := by
    calc |∑ pr ∈ primesHi, ∑ i ∈ range N, (fPrime pr (i + 1) - 3 / (4 * (pr : ℝ) ^ 2)) * f (i + 1)|
        ≤ ∑ pr ∈ primesHi, |∑ i ∈ range N, (fPrime pr (i + 1) - 3 / (4 * (pr : ℝ) ^ 2)) * f (i + 1)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ pr ∈ primesHi, (1 / (2 * (pr : ℝ))) * FareySmoothing.normSum N (FareySmoothing.step f) :=
          sum_le_sum fun pr hpr => fPrime_single_sbp (hpos_hi pr hpr) hf0 hfN
      _ = (∑ pr ∈ primesHi, 1 / (2 * (pr : ℝ))) * FareySmoothing.normSum N (FareySmoothing.step f) := by
          rw [← sum_mul]
  have hPsplit : ∑ pr ∈ P, ∑ i ∈ range N, (fPrime pr (i + 1) - 3 / (4 * (pr : ℝ) ^ 2)) * f (i + 1) =
      (∑ pr ∈ primesLo, ∑ i ∈ range N, (fPrime pr (i + 1) - 3 / (4 * (pr : ℝ) ^ 2)) * f (i + 1)) +
      ∑ pr ∈ primesHi, ∑ i ∈ range N, (fPrime pr (i + 1) - 3 / (4 * (pr : ℝ) ^ 2)) * f (i + 1) :=
    sum_union hdisj
  have h1 := (abs_le.mp hV).1
  have h2 := (abs_le.mp hPlo).2
  have h3 := (abs_le.mp hPhi).2
  linarith

end FareyWide

end WeightsMod

section LagrangeMod

/-!
# Certified log constants, Lagrange omega_{>7} interval bound, and prime tables for A262669 H3

Provides:
1. Elementary polynomial-integral bounds for `Real.log ((1+u)/(1-u))`, yielding exact rational
   bounds on `Real.log (125/69)`, `Real.log (11/10)`, and `Real.log 2, 3, 5, 7`.
2. Small-prime log subtraction (`E2=4, E3=3, E5=2, E7=1`) and the two-line Lagrange multiplier
   endpoint bound `lagrange_omega_gt7_interval` on `∑ ω_{>7}(ℓ)` over any real interval `[u, v]`.
3. `totient_ratio_lower`, `prime_factors_gt_bound_pow`, and `prime_factors_gt_bound_prod`.
4. Fast prime-candidate filter `isPrimeCand` (no primality certificates needed for upper bounds!)
   and kernel-checked `M_TABLE` (9 rows) and `Y_INFO` (7 values of `Y`).
-/

open Finset MeasureTheory

namespace FareyWide

/-! ## Section 1: Certified rational log bounds -/

theorem log_ratio_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / (11 * (1 - u ^ 2))) := by
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith
  have hlog_int : ∫ t in (0 : ℝ)..u, (2 / (1 - t ^ 2)) = Real.log ((1 + u) / (1 - u)) := by
    let F : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt F (2 / (1 - t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hu0] at ht
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        have := ((hasDerivAt_id t).const_add (1 : ℝ)).log h1.ne'
        simpa using this
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1 : ℝ) / (1 - t)) t := by
        have := ((hasDerivAt_id t).const_sub (1 : ℝ)).log h2.ne'
        simpa using this
      have hsub := hd1.sub hd2
      have heq : 1 / (1 + t) - (-1 : ℝ) / (1 - t) = 2 / (1 - t ^ 2) := by
        have h12 : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
        rw [h12]; field_simp; ring
      rwa [heq] at hsub
    have hcont : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (Set.uIcc 0 u) := by
      rw [Set.uIcc_of_le hu0]
      refine continuousOn_const.div (continuousOn_const.sub (continuousOn_pow 2)) ?_
      intro t ht
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact this.ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [hftc]
    dsimp only [F]
    rw [add_zero, sub_zero, Real.log_one, sub_self, sub_zero,
      Real.log_div (by linarith) (by linarith)]
  have hint_main : IntervalIntegrable (fun t : ℝ => 2 / (1 - t ^ 2)) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hu0]
    refine continuousOn_const.div (continuousOn_const.sub (continuousOn_pow 2)) ?_
    intro t ht
    exact (show (0 : ℝ) < 1 - t ^ 2 by nlinarith [ht.1, ht.2]).ne'
  have hpoly_lo : ∫ t in (0 : ℝ)..u, (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8)) =
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) := by
    let P : ℝ → ℝ := fun t => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt P (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8)) t := by
      intro t _
      dsimp only [P]
      have h1 := hasDerivAt_id t
      have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h5 := (hasDerivAt_pow 5 t).div_const (5 : ℝ)
      have h7 := (hasDerivAt_pow 7 t).div_const (7 : ℝ)
      have h9 := (hasDerivAt_pow 9 t).div_const (9 : ℝ)
      have hall := ((((h1.add h3).add h5).add h7).add h9).const_mul (2 : ℝ)
      have hrew : 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) =
          2 * (1 + (3 : ℕ) * t ^ (3 - 1) / 3 + (5 : ℕ) * t ^ (5 - 1) / 5 +
            (7 : ℕ) * t ^ (7 - 1) / 7 + (9 : ℕ) * t ^ (9 - 1) / 9) := by
        norm_num
      rw [hrew]
      exact hall
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hftc]
    dsimp only [P]; ring
  have hpoly_hi : ∫ t in (0 : ℝ)..u, (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10 / (1 - u ^ 2))) =
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / (11 * (1 - u ^ 2))) := by
    let Q : ℝ → ℝ := fun t => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / (11 * (1 - u ^ 2)))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt Q (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10 / (1 - u ^ 2))) t := by
      intro t _
      dsimp only [Q]
      have h1 := hasDerivAt_id t
      have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h5 := (hasDerivAt_pow 5 t).div_const (5 : ℝ)
      have h7 := (hasDerivAt_pow 7 t).div_const (7 : ℝ)
      have h9 := (hasDerivAt_pow 9 t).div_const (9 : ℝ)
      have h11 := (hasDerivAt_pow 11 t).div_const (11 * (1 - u ^ 2))
      have hall := (((((h1.add h3).add h5).add h7).add h9).add h11).const_mul (2 : ℝ)
      have hrew : 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10 / (1 - u ^ 2)) =
          2 * (1 + (3 : ℕ) * t ^ (3 - 1) / 3 + (5 : ℕ) * t ^ (5 - 1) / 5 +
            (7 : ℕ) * t ^ (7 - 1) / 7 + (9 : ℕ) * t ^ (9 - 1) / 9 +
            (11 : ℕ) * t ^ (11 - 1) / (11 * (1 - u ^ 2))) := by
        norm_num; field_simp [hu2.ne']
      rw [hrew]
      exact hall
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hftc]
    dsimp only [Q]; ring
  constructor
  · rw [← hlog_int, ← hpoly_lo]
    refine intervalIntegral.integral_mono_on hu0
      (Continuous.intervalIntegrable (by fun_prop) _ _) hint_main ?_
    intro t ht
    have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hdiff : 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) =
        2 * t ^ 10 / (1 - t ^ 2) := by
      field_simp [ht2.ne']; ring
    have hnn : 0 ≤ 2 * t ^ 10 / (1 - t ^ 2) := div_nonneg (by positivity) ht2.le
    linarith
  · rw [← hlog_int, ← hpoly_hi]
    refine intervalIntegral.integral_mono_on hu0
      hint_main (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t ht
    have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hdiff : 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10 / (1 - u ^ 2)) - 2 / (1 - t ^ 2) =
        2 * t ^ 10 * (u ^ 2 - t ^ 2) / ((1 - u ^ 2) * (1 - t ^ 2)) := by
      field_simp [hu2.ne', ht2.ne']; ring
    have hnum : 0 ≤ 2 * t ^ 10 * (u ^ 2 - t ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith [ht.1, ht.2])
    have hnn : 0 ≤ 2 * t ^ 10 * (u ^ 2 - t ^ 2) / ((1 - u ^ 2) * (1 - t ^ 2)) :=
      div_nonneg hnum (mul_pos hu2 ht2).le
    linarith

lemma log_125_div_69_lo : (594207 / 1000000 : ℝ) ≤ Real.log (125 / 69) := by
  have h := (log_ratio_bounds (u := 28 / 97) (by norm_num) (by norm_num)).1
  have harg : (1 + (28 / 97 : ℝ)) / (1 - (28 / 97 : ℝ)) = 125 / 69 := by norm_num
  rw [harg] at h
  norm_num at h
  linarith

lemma log_11_div_10_bounds :
    (95310 / 1000000 : ℝ) ≤ Real.log (11 / 10) ∧ Real.log (11 / 10) ≤ 95311 / 1000000 := by
  have h := log_ratio_bounds (u := 1 / 21) (by norm_num) (by norm_num)
  have harg : (1 + (1 / 21 : ℝ)) / (1 - (1 / 21 : ℝ)) = 11 / 10 := by norm_num
  rw [harg] at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma log_2_bounds : (693145 / 1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 693149 / 1000000 := by
  have h := log_ratio_bounds (u := 1 / 3) (by norm_num) (by norm_num)
  have harg : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  rw [harg] at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma log_3_bounds : (1098610 / 1000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1098615 / 1000000 := by
  have h := log_ratio_bounds (u := 1 / 5) (by norm_num) (by norm_num)
  have harg : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = 3 / 2 := by norm_num
  rw [harg, Real.log_div (by norm_num) (by norm_num)] at h
  norm_num at h
  obtain ⟨h2l, h2u⟩ := log_2_bounds
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma log_5_bounds : (160943 / 100000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 160945 / 100000 := by
  have h := log_ratio_bounds (u := 1 / 9) (by norm_num) (by norm_num)
  have harg : (1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ)) = 5 / 4 := by norm_num
  rw [harg, Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h
  norm_num at h
  obtain ⟨h2l, h2u⟩ := log_2_bounds
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma log_7_bounds : (194590 / 100000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 194593 / 100000 := by
  have h := log_ratio_bounds (u := 1 / 13) (by norm_num) (by norm_num)
  have harg : (1 + (1 / 13 : ℝ)) / (1 - (1 / 13 : ℝ)) = 7 / 6 := by norm_num
  rw [harg, Real.log_div (by norm_num) (by norm_num),
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num at h
  obtain ⟨h2l, h2u⟩ := log_2_bounds
  obtain ⟨h3l, h3u⟩ := log_3_bounds
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma log_ge_pow11 {n j : ℕ} (hn : 0 < n) (hpow : 11 ^ j ≤ n * 10 ^ j) :
    (j : ℝ) * (95310 / 1000000 : ℝ) ≤ Real.log (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : ((11 / 10 : ℝ) ^ j) ≤ (n : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hpow
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left log_11_div_10_bounds.1 (Nat.cast_nonneg j)
  linarith

lemma log_le_pow11 {x : ℝ} {e : ℕ} (hx : 0 < x) (hpow : x * (10 : ℝ) ^ e ≤ (11 : ℝ) ^ e) :
    Real.log x ≤ (e : ℝ) * (95311 / 1000000 : ℝ) := by
  have h1 : x ≤ (11 / 10 : ℝ) ^ e := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact hpow
  have h2 := Real.log_le_log hx h1
  rw [Real.log_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left log_11_div_10_bounds.2 (Nat.cast_nonneg e)
  linarith

/-! ## Section 2: Exact multiple count in Icc and small-prime log subtraction -/

lemma card_dvd_Icc {a b d : ℕ} (ha : 1 ≤ a) (hd : 0 < d) :
    ((Icc a b).filter (d ∣ ·)).card = b / d - (a - 1) / d := by
  have hbij : ((Icc a b).filter (d ∣ ·)).card = (Ioc ((a - 1) / d) (b / d)).card := by
    refine card_bij (fun ℓ _ => ℓ / d) ?_ ?_ ?_
    · intro ℓ hℓ
      rw [mem_filter, mem_Icc] at hℓ
      obtain ⟨m, rfl⟩ := hℓ.2
      rw [Nat.mul_div_cancel_left m hd, mem_Ioc]
      refine ⟨?_, Nat.le_div_iff_mul_le hd |>.mpr (by linarith)⟩
      by_contra! hle
      have h1 : d * m ≤ d * ((a - 1) / d) := Nat.mul_le_mul_left d hle
      have h2 : d * ((a - 1) / d) ≤ a - 1 := Nat.mul_div_le (a - 1) d
      omega
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      rw [mem_filter] at hℓ₁ hℓ₂
      obtain ⟨m₁, rfl⟩ := hℓ₁.2
      obtain ⟨m₂, rfl⟩ := hℓ₂.2
      rw [Nat.mul_div_cancel_left m₁ hd, Nat.mul_div_cancel_left m₂ hd] at heq
      rw [heq]
    · intro m hm
      rw [mem_Ioc] at hm
      refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd⟩
      rw [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
      · have h1 : a - 1 < d * ((a - 1) / d) + d := by
          have := Nat.div_add_mod (a - 1) d
          have := Nat.mod_lt (a - 1) hd
          omega
        have h2 : d * ((a - 1) / d) + d ≤ d * m := by
          have : (a - 1) / d + 1 ≤ m := hm.1
          nlinarith
        omega
      · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hm.2
  rw [hbij, Nat.card_Ioc]

lemma card_dvd_Icc_ge {a b d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hd : 0 < d) :
    ((b : ℝ) - (a : ℝ) + 1) / (d : ℝ) - (1 - 1 / (d : ℝ)) ≤
      (((Icc a b).filter (d ∣ ·)).card : ℝ) := by
  rw [card_dvd_Icc ha hd]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hle_div : (a - 1) / d ≤ b / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle_div]
  have hb_mod : b = d * (b / d) + b % d := (Nat.div_add_mod b d).symm
  have hb_lt : b % d + 1 ≤ d := Nat.mod_lt b hd
  have hb_ge : ((b : ℝ) - ((d : ℝ) - 1)) / (d : ℝ) ≤ ((b / d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hdR]
    have h1 : (b : ℝ) = (d : ℝ) * ((b / d : ℕ) : ℝ) + ((b % d : ℕ) : ℝ) := by exact_mod_cast hb_mod
    have h2 : ((b % d : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
      have : ((b % d : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hb_lt
      linarith
    linarith
  have ha_le : (((a - 1) / d : ℕ) : ℝ) ≤ ((a : ℝ) - 1) / (d : ℝ) := by
    rw [le_div_iff₀ hdR]
    have h1 : d * ((a - 1) / d) ≤ a - 1 := Nat.mul_div_le (a - 1) d
    have h2 : (d : ℝ) * (((a - 1) / d : ℕ) : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub ha, Nat.cast_one] at h2
    linarith
  have hcomb : ((b : ℝ) - ((d : ℝ) - 1)) / (d : ℝ) - ((a : ℝ) - 1) / (d : ℝ) =
      ((b : ℝ) - (a : ℝ) + 1) / (d : ℝ) - (1 - 1 / (d : ℝ)) := by
    field_simp [hdR.ne']; ring
  linarith

lemma card_dvd_Icc_le {a b d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hd : 0 < d) :
    (((Icc a b).filter (d ∣ ·)).card : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (d : ℝ) + 1 := by
  rw [card_dvd_Icc ha hd]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hle_div : (a - 1) / d ≤ b / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle_div]
  have hb_le : ((b / d : ℕ) : ℝ) ≤ (b : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdR]
    have : ((b / d : ℕ) : ℝ) * (d : ℝ) = (d : ℝ) * ((b / d : ℕ) : ℝ) := mul_comm _ _
    have h1 : d * (b / d) ≤ b := Nat.mul_div_le b d
    have h2 : (d : ℝ) * ((b / d : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
    linarith
  have ha_mod : a - 1 = d * ((a - 1) / d) + (a - 1) % d := (Nat.div_add_mod (a - 1) d).symm
  have ha_lt : (a - 1) % d + 1 ≤ d := Nat.mod_lt (a - 1) hd
  have ha_ge : (((a : ℝ) - 1) - ((d : ℝ) - 1)) / (d : ℝ) ≤ (((a - 1) / d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hdR]
    have h1 : ((a - 1 : ℕ) : ℝ) = (d : ℝ) * (((a - 1) / d : ℕ) : ℝ) + (((a - 1) % d : ℕ) : ℝ) := by
      exact_mod_cast ha_mod
    rw [Nat.cast_sub ha, Nat.cast_one] at h1
    have h2 : (((a - 1) % d : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
      have : (((a - 1) % d : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast ha_lt
      linarith
    linarith
  have hcomb : (b : ℝ) / (d : ℝ) - (((a : ℝ) - 1) - ((d : ℝ) - 1)) / (d : ℝ) =
      ((b : ℝ) - (a : ℝ)) / (d : ℝ) + 1 := by
    field_simp [hdR.ne']; ring
  linarith

lemma log_primeFactors_gt7_plus_small {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∑ p ∈ ℓ.primeFactors.filter (7 < ·), Real.log (p : ℝ)) +
      ((min 4 (ℓ.factorization 2) : ℕ) : ℝ) * Real.log 2 +
      ((min 3 (ℓ.factorization 3) : ℕ) : ℝ) * Real.log 3 +
      ((min 2 (ℓ.factorization 5) : ℕ) : ℝ) * Real.log 5 +
      ((min 1 (ℓ.factorization 7) : ℕ) : ℝ) * Real.log 7 ≤
    Real.log (ℓ : ℝ) := by
  have hℓ0 : ℓ ≠ 0 := by omega
  have hprod_le :
      (∏ p ∈ ℓ.primeFactors.filter (7 < ·), p) *
        2 ^ (min 4 (ℓ.factorization 2)) *
        3 ^ (min 3 (ℓ.factorization 3)) *
        5 ^ (min 2 (ℓ.factorization 5)) *
        7 ^ (min 1 (ℓ.factorization 7)) ≤ ℓ := by
    let g : ℕ → ℕ := fun p => p ^ (if 7 < p then 1
        else if p = 2 then min 4 (ℓ.factorization 2)
        else if p = 3 then min 3 (ℓ.factorization 3)
        else if p = 5 then min 2 (ℓ.factorization 5)
        else min 1 (ℓ.factorization 7))
    let S : Finset ℕ := (ℓ.primeFactors.filter (7 < ·)) ∪ {2, 3, 5, 7}
    have hcop_all : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (g p).Coprime (g q) := by
      intro p hp q hq hpq
      have hpr : ∀ x ∈ S, x.Prime := by
        intro x hx
        simp only [S, mem_union, mem_filter, Nat.mem_primeFactors, mem_insert, mem_singleton] at hx
        rcases hx with ⟨⟨hxp, _, _⟩, _⟩ | rfl | rfl | rfl | rfl
        · exact hxp
        · exact Nat.prime_two
        · exact Nat.prime_three
        · exact Nat.prime_five
        · norm_num
      exact ((hpr p hp).coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq (hpr p hp) (hpr q hq)).mp h)).pow _ _
    have hdvd_each : ∀ p ∈ S, g p ∣ ℓ := by
      intro p hp
      simp only [S, mem_union, mem_filter, mem_insert, mem_singleton] at hp
      dsimp only [g]
      rcases hp with ⟨hpf, hgt⟩ | rfl | rfl | rfl | rfl
      · rw [if_pos hgt, pow_one]; exact Nat.dvd_of_mem_primeFactors hpf
      · simp only [show ¬ (7 < 2) by norm_num, ite_false, ite_true]
        exact (Nat.pow_dvd_pow 2 (min_le_right 4 _)).trans (Nat.ordProj_dvd ℓ 2)
      · simp only [show ¬ (7 < 3) by norm_num, show (3 : ℕ) ≠ 2 by norm_num, ite_false, ite_true]
        exact (Nat.pow_dvd_pow 3 (min_le_right 3 _)).trans (Nat.ordProj_dvd ℓ 3)
      · simp only [show ¬ (7 < 5) by norm_num, show (5 : ℕ) ≠ 2 by norm_num, show (5 : ℕ) ≠ 3 by norm_num, ite_false, ite_true]
        exact (Nat.pow_dvd_pow 5 (min_le_right 2 _)).trans (Nat.ordProj_dvd ℓ 5)
      · simp only [show ¬ (7 < 7) by norm_num, show (7 : ℕ) ≠ 2 by norm_num, show (7 : ℕ) ≠ 3 by norm_num, show (7 : ℕ) ≠ 5 by norm_num, ite_false]
        exact (Nat.pow_dvd_pow 7 (min_le_right 1 _)).trans (Nat.ordProj_dvd ℓ 7)
    have hprod_dvd : (∏ p ∈ S, g p) ∣ ℓ := by
      have haux : ∀ T : Finset ℕ, (∀ p ∈ T, ∀ q ∈ T, p ≠ q → (g p).Coprime (g q)) →
          (∀ p ∈ T, g p ∣ ℓ) → (∏ p ∈ T, g p) ∣ ℓ := by
        intro T
        induction T using Finset.induction_on with
        | empty => intros; simp
        | insert a s ha ih =>
          intro hc hd
          rw [prod_insert ha]
          refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hd a (mem_insert_self _ _)) ?_
          · exact Nat.Coprime.prod_right fun q hq =>
              hc a (mem_insert_self _ _) q (mem_insert_of_mem hq) (fun h => ha (h ▸ hq))
          · exact ih (fun p hp q hq hpq => hc p (mem_insert_of_mem hp) q (mem_insert_of_mem hq) hpq)
              (fun p hp => hd p (mem_insert_of_mem hp))
      exact haux S hcop_all hdvd_each
    have hdisj : Disjoint (ℓ.primeFactors.filter (7 < ·)) ({2, 3, 5, 7} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_filter] at hp1
      simp only [mem_insert, mem_singleton] at hp2
      omega
    have hprod_eq : (∏ p ∈ S, g p) =
        (∏ p ∈ ℓ.primeFactors.filter (7 < ·), p) *
          2 ^ (min 4 (ℓ.factorization 2)) *
          3 ^ (min 3 (ℓ.factorization 3)) *
          5 ^ (min 2 (ℓ.factorization 5)) *
          7 ^ (min 1 (ℓ.factorization 7)) := by
      dsimp only [S]
      rw [prod_union hdisj]
      have h1 : (∏ p ∈ ℓ.primeFactors.filter (7 < ·), g p) =
          ∏ p ∈ ℓ.primeFactors.filter (7 < ·), p := by
        refine prod_congr rfl fun p hp => ?_
        dsimp only [g]; rw [if_pos (mem_filter.mp hp).2, pow_one]
      rw [h1]
      simp only [g, prod_insert, mem_insert, mem_singleton, prod_singleton,
        show (2 : ℕ) ≠ 3 by norm_num, show (2 : ℕ) ≠ 5 by norm_num, show (2 : ℕ) ≠ 7 by norm_num,
        show (3 : ℕ) ≠ 5 by norm_num, show (3 : ℕ) ≠ 7 by norm_num, show (5 : ℕ) ≠ 7 by norm_num,
        or_self, not_false_eq_true]
      simp only [show ¬ (7 < 2) by norm_num, show ¬ (7 < 3) by norm_num, show ¬ (7 < 5) by norm_num,
        show ¬ (7 < 7) by norm_num, show (3 : ℕ) ≠ 2 by norm_num, show (5 : ℕ) ≠ 2 by norm_num,
        show (5 : ℕ) ≠ 3 by norm_num, show (7 : ℕ) ≠ 2 by norm_num, show (7 : ℕ) ≠ 3 by norm_num,
        show (7 : ℕ) ≠ 5 by norm_num, ite_false, ite_true]
      ring
    rw [← hprod_eq]
    exact Nat.le_of_dvd (by omega) hprod_dvd
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ ℓ.primeFactors.filter (7 < ·), p : ℕ) : ℝ) := by
    have : 0 < ∏ p ∈ ℓ.primeFactors.filter (7 < ·), p := by
      apply Finset.prod_pos
      intro p hp
      have := (mem_filter.mp hp).2
      omega
    exact_mod_cast this
  have hleR : ((∏ p ∈ ℓ.primeFactors.filter (7 < ·), p : ℕ) : ℝ) *
      (2 : ℝ) ^ (min 4 (ℓ.factorization 2)) *
      (3 : ℝ) ^ (min 3 (ℓ.factorization 3)) *
      (5 : ℝ) ^ (min 2 (ℓ.factorization 5)) *
      (7 : ℝ) ^ (min 1 (ℓ.factorization 7)) ≤ (ℓ : ℝ) := by
    exact_mod_cast hprod_le
  have hlog := Real.log_le_log (by positivity) hleR
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hlog_prod : Real.log ((∏ p ∈ ℓ.primeFactors.filter (7 < ·), p : ℕ) : ℝ) =
      ∑ p ∈ ℓ.primeFactors.filter (7 < ·), Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    have := (mem_filter.mp hp).2
    exact_mod_cast (show p ≠ 0 by omega)
  rw [hlog_prod] at hlog
  linarith

lemma min_factorization_eq_sum {p E ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) :
    min E (ℓ.factorization p) = ∑ j ∈ Icc 1 E, if p ^ j ∣ ℓ then 1 else 0 := by
  have hℓ0 : ℓ ≠ 0 := by omega
  have hiff : ∀ j : ℕ, p ^ j ∣ ℓ ↔ j ≤ ℓ.factorization p := fun j =>
    hp.pow_dvd_iff_le_factorization hℓ0
  simp_rw [hiff]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have heq : (Icc 1 E).filter (· ≤ ℓ.factorization p) = Icc 1 (min E (ℓ.factorization p)) := by
    ext j; simp only [mem_filter, mem_Icc, le_min_iff]; tauto
  rw [heq, Nat.card_Icc]
  omega

lemma sum_min_factorization_Icc {a b p E : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hp : p.Prime) :
    ((b : ℝ) - (a : ℝ) + 1) * (∑ j ∈ Icc 1 E, (1 : ℝ) / (p : ℝ) ^ j) -
      (∑ j ∈ Icc 1 E, (1 - (1 : ℝ) / (p : ℝ) ^ j)) ≤
    ∑ ℓ ∈ Icc a b, ((min E (ℓ.factorization p) : ℕ) : ℝ) := by
  have hrew : ∑ ℓ ∈ Icc a b, ((min E (ℓ.factorization p) : ℕ) : ℝ) =
      ∑ j ∈ Icc 1 E, (((Icc a b).filter (p ^ j ∣ ·)).card : ℝ) := by
    calc ∑ ℓ ∈ Icc a b, ((min E (ℓ.factorization p) : ℕ) : ℝ)
        = ∑ ℓ ∈ Icc a b, ∑ j ∈ Icc 1 E, (if p ^ j ∣ ℓ then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun ℓ hℓ => ?_
          rw [min_factorization_eq_sum hp (by have := (mem_Icc.mp hℓ).1; omega), Nat.cast_sum]
          refine sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ = ∑ j ∈ Icc 1 E, ∑ ℓ ∈ Icc a b, (if p ^ j ∣ ℓ then (1 : ℝ) else 0) := sum_comm
      _ = ∑ j ∈ Icc 1 E, (((Icc a b).filter (p ^ j ∣ ·)).card : ℝ) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hrew, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have hd : 0 < p ^ j := pow_pos hp.pos j
  have hge := card_dvd_Icc_ge ha hab hd
  have hcast : ((p ^ j : ℕ) : ℝ) = (p : ℝ) ^ j := Nat.cast_pow p j
  rw [hcast] at hge
  have hrew2 : ((b : ℝ) - (a : ℝ) + 1) * (1 / (p : ℝ) ^ j) = ((b : ℝ) - (a : ℝ) + 1) / (p : ℝ) ^ j := by
    ring
  linarith

lemma sum_log_primeFactors_gt7_Icc {a b : ℕ} {X_hi : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbX : (b : ℝ) ≤ X_hi) :
    ∑ ℓ ∈ Icc a b, ∑ p ∈ ℓ.primeFactors.filter (7 < ·), Real.log (p : ℝ) ≤
      ((b : ℝ) - (a : ℝ)) * (Real.log X_hi - 1842 / 1000) +
        (Real.log X_hi - 1842 / 1000 + 940 / 100) := by
  have hXpos : 0 < X_hi := by
    have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha.trans hab)
    linarith
  have hpt : ∑ ℓ ∈ Icc a b, ∑ p ∈ ℓ.primeFactors.filter (7 < ·), Real.log (p : ℝ) +
      (∑ ℓ ∈ Icc a b, ((min 4 (ℓ.factorization 2) : ℕ) : ℝ)) * Real.log 2 +
      (∑ ℓ ∈ Icc a b, ((min 3 (ℓ.factorization 3) : ℕ) : ℝ)) * Real.log 3 +
      (∑ ℓ ∈ Icc a b, ((min 2 (ℓ.factorization 5) : ℕ) : ℝ)) * Real.log 5 +
      (∑ ℓ ∈ Icc a b, ((min 1 (ℓ.factorization 7) : ℕ) : ℝ)) * Real.log 7 ≤
      ((b : ℝ) - (a : ℝ) + 1) * Real.log X_hi := by
    have h1 : ∑ ℓ ∈ Icc a b, ((∑ p ∈ ℓ.primeFactors.filter (7 < ·), Real.log (p : ℝ)) +
        ((min 4 (ℓ.factorization 2) : ℕ) : ℝ) * Real.log 2 +
        ((min 3 (ℓ.factorization 3) : ℕ) : ℝ) * Real.log 3 +
        ((min 2 (ℓ.factorization 5) : ℕ) : ℝ) * Real.log 5 +
        ((min 1 (ℓ.factorization 7) : ℕ) : ℝ) * Real.log 7) ≤
        ∑ _ℓ ∈ Icc a b, Real.log X_hi := by
      refine sum_le_sum fun ℓ hℓ => ?_
      have hℓ1 : 1 ≤ ℓ := ha.trans (mem_Icc.mp hℓ).1
      have hℓX : (ℓ : ℝ) ≤ X_hi := (by exact_mod_cast (mem_Icc.mp hℓ).2 : (ℓ : ℝ) ≤ (b : ℝ)).trans hbX
      exact (log_primeFactors_gt7_plus_small hℓ1).trans (Real.log_le_log (by exact_mod_cast hℓ1) hℓX)
    simp only [sum_add_distrib, ← sum_mul, sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    have hcard : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one]; ring
    rwa [hcard] at h1
  have h2 := sum_min_factorization_Icc (E := 4) ha hab Nat.prime_two
  have h3 := sum_min_factorization_Icc (E := 3) ha hab Nat.prime_three
  have h5 := sum_min_factorization_Icc (E := 2) ha hab Nat.prime_five
  have h7 := sum_min_factorization_Icc (E := 1) ha hab (by norm_num : Nat.Prime 7)
  have hev2a : ∑ j ∈ Icc 1 4, (1 : ℝ) / (2 : ℝ) ^ j = 15 / 16 := by
    rw [show Icc 1 4 = {1, 2, 3, 4} by decide]; norm_num
  have hev2b : ∑ j ∈ Icc 1 4, (1 - (1 : ℝ) / (2 : ℝ) ^ j) = 49 / 16 := by
    rw [show Icc 1 4 = {1, 2, 3, 4} by decide]; norm_num
  have hev3a : ∑ j ∈ Icc 1 3, (1 : ℝ) / (3 : ℝ) ^ j = 13 / 27 := by
    rw [show Icc 1 3 = {1, 2, 3} by decide]; norm_num
  have hev3b : ∑ j ∈ Icc 1 3, (1 - (1 : ℝ) / (3 : ℝ) ^ j) = 68 / 27 := by
    rw [show Icc 1 3 = {1, 2, 3} by decide]; norm_num
  have hev5a : ∑ j ∈ Icc 1 2, (1 : ℝ) / (5 : ℝ) ^ j = 6 / 25 := by
    rw [show Icc 1 2 = {1, 2} by decide]; norm_num
  have hev5b : ∑ j ∈ Icc 1 2, (1 - (1 : ℝ) / (5 : ℝ) ^ j) = 44 / 25 := by
    rw [show Icc 1 2 = {1, 2} by decide]; norm_num
  have hev7a : ∑ j ∈ Icc 1 1, (1 : ℝ) / (7 : ℝ) ^ j = 1 / 7 := by
    rw [show Icc 1 1 = {1} by decide]; norm_num
  have hev7b : ∑ j ∈ Icc 1 1, (1 - (1 : ℝ) / (7 : ℝ) ^ j) = 6 / 7 := by
    rw [show Icc 1 1 = {1} by decide]; norm_num
  norm_num only [Nat.cast_ofNat] at h2 h3 h5 h7
  rw [hev2a, hev2b] at h2
  rw [hev3a, hev3b] at h3
  rw [hev5a, hev5b] at h5
  rw [hev7a, hev7b] at h7
  have hL2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hL3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hL5 := Real.log_pos (by norm_num : (1 : ℝ) < 5)
  have hL7 := Real.log_pos (by norm_num : (1 : ℝ) < 7)
  have hm2 := mul_le_mul_of_nonneg_right h2 hL2.le
  have hm3 := mul_le_mul_of_nonneg_right h3 hL3.le
  have hm5 := mul_le_mul_of_nonneg_right h5 hL5.le
  have hm7 := mul_le_mul_of_nonneg_right h7 hL7.le
  obtain ⟨h2l, h2u⟩ := log_2_bounds
  obtain ⟨h3l, h3u⟩ := log_3_bounds
  obtain ⟨h5l, h5u⟩ := log_5_bounds
  obtain ⟨h7l, h7u⟩ := log_7_bounds
  have hslope : (1842 / 1000 : ℝ) ≤
      (15 / 16) * Real.log 2 + (13 / 27) * Real.log 3 + (6 / 25) * Real.log 5 + (1 / 7) * Real.log 7 := by
    linarith
  have hconst : (49 / 16) * Real.log 2 + (68 / 27) * Real.log 3 +
      (44 / 25) * Real.log 5 + (6 / 7) * Real.log 7 ≤ 940 / 100 := by
    linarith
  have hba0 : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have hmul_slope := mul_le_mul_of_nonneg_left hslope hba0
  linarith

/-! ## Section 3: Lagrange multiplier bound on omega_{>7} over an interval -/

theorem lagrange_omega_gt7_Icc {a b M : ℕ} {X_hi : ℝ} {primesM : Finset ℕ} {w : ℕ → ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbX : (b : ℝ) ≤ X_hi) (hM : 7 < M)
    (hprimesM : ∀ p : ℕ, p.Prime → 7 < p → p ≤ M → p ∈ primesM)
    (hposM : ∀ p ∈ primesM, 0 < p)
    (hw : ∀ p ∈ primesM, 0 ≤ w p ∧ 1 - Real.log (p : ℝ) / Real.log (M : ℝ) ≤ w p) :
    ∑ ℓ ∈ Icc a b, (omegaGt7 ℓ : ℝ) ≤
      ((b : ℝ) - (a : ℝ)) * ((Real.log X_hi - 1842 / 1000) / Real.log (M : ℝ) +
          ∑ p ∈ primesM, w p / (p : ℝ)) +
        ((Real.log X_hi - 1842 / 1000 + 940 / 100) / Real.log (M : ℝ) + ∑ p ∈ primesM, w p) := by
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hpt : ∀ ℓ ∈ Icc a b, (omegaGt7 ℓ : ℝ) ≤
      (∑ p ∈ ℓ.primeFactors.filter (7 < ·), Real.log (p : ℝ)) / Real.log (M : ℝ) +
        ∑ p ∈ primesM, (if p ∣ ℓ then w p else 0) := by
    intro ℓ _
    unfold omegaGt7
    have h1 : ((ℓ.primeFactors.filter (7 < ·)).card : ℝ) =
        ∑ _p ∈ ℓ.primeFactors.filter (7 < ·), (1 : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one]
    rw [h1, sum_div]
    have h2 : ∑ p ∈ ℓ.primeFactors.filter (7 < ·), (1 : ℝ) ≤
        ∑ p ∈ ℓ.primeFactors.filter (7 < ·),
          (Real.log (p : ℝ) / Real.log (M : ℝ) + if p ∈ primesM then w p else 0) := by
      refine sum_le_sum fun p hp => ?_
      rw [mem_filter, Nat.mem_primeFactors] at hp
      by_cases hpM : p ≤ M
      · have hmem := hprimesM p hp.1.1 hp.2 hpM
        rw [if_pos hmem]
        linarith [(hw p hmem).2]
      · push Not at hpM
        have hle : (1 : ℝ) ≤ Real.log (p : ℝ) / Real.log (M : ℝ) := by
          rw [one_le_div hlogM_pos]
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hpM.le)
        split_ifs with hmem
        · linarith [(hw p hmem).1]
        · linarith
    rw [sum_add_distrib] at h2
    have h3 : ∑ p ∈ ℓ.primeFactors.filter (7 < ·), (if p ∈ primesM then w p else 0) ≤
        ∑ p ∈ primesM, (if p ∣ ℓ then w p else 0) := by
      rw [← sum_filter, ← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => (hw p (mem_filter.mp hp).1).1)
      intro p hp
      rw [mem_filter, mem_filter] at hp
      exact mem_filter.mpr ⟨hp.2, Nat.dvd_of_mem_primeFactors hp.1.1⟩
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← sum_div] at hsum
  have hlog_bd := div_le_div_of_nonneg_right (sum_log_primeFactors_gt7_Icc ha hab hbX) hlogM_pos.le
  have hswap : ∑ ℓ ∈ Icc a b, ∑ p ∈ primesM, (if p ∣ ℓ then w p else 0) ≤
      ((b : ℝ) - (a : ℝ)) * (∑ p ∈ primesM, w p / (p : ℝ)) + ∑ p ∈ primesM, w p := by
    rw [sum_comm]
    have heach : ∀ p ∈ primesM,
        ∑ ℓ ∈ Icc a b, (if p ∣ ℓ then w p else 0) ≤
          ((b : ℝ) - (a : ℝ)) * (w p / (p : ℝ)) + w p := by
      intro p hp
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard := card_dvd_Icc_le ha hab (hposM p hp)
      have hmul := mul_le_mul_of_nonneg_right hcard (hw p hp).1
      linarith [show (((b : ℝ) - (a : ℝ)) / (p : ℝ) + 1) * w p =
        ((b : ℝ) - (a : ℝ)) * (w p / (p : ℝ)) + w p by ring]
    calc ∑ p ∈ primesM, ∑ ℓ ∈ Icc a b, (if p ∣ ℓ then w p else 0)
        ≤ ∑ p ∈ primesM, (((b : ℝ) - (a : ℝ)) * (w p / (p : ℝ)) + w p) := sum_le_sum heach
      _ = ((b : ℝ) - (a : ℝ)) * (∑ p ∈ primesM, w p / (p : ℝ)) + ∑ p ∈ primesM, w p := by
          rw [sum_add_distrib, ← mul_sum]
  have hadd_div : (((b : ℝ) - (a : ℝ)) * (Real.log X_hi - 1842 / 1000) +
      (Real.log X_hi - 1842 / 1000 + 940 / 100)) / Real.log (M : ℝ) =
      ((b : ℝ) - (a : ℝ)) * ((Real.log X_hi - 1842 / 1000) / Real.log (M : ℝ)) +
        (Real.log X_hi - 1842 / 1000 + 940 / 100) / Real.log (M : ℝ) := by
    ring
  linarith

theorem lagrange_omega_gt7_interval {X M : ℕ} {u v X_hi lnX_eff lnX_g lnM_lo s_inv s_one : ℝ}
    {primesM : Finset ℕ} {w : ℕ → ℝ}
    (huv : u ≤ v) (hvX : v ≤ X_hi)
    (hM : 7 < M) (hlnM_pos : 0 < lnM_lo) (hlnM_le : lnM_lo ≤ Real.log (M : ℝ))
    (heff0 : 0 ≤ lnX_eff) (heff : Real.log X_hi - 1842 / 1000 ≤ lnX_eff)
    (hg0 : 0 ≤ lnX_g) (hg : Real.log X_hi - 1842 / 1000 + 940 / 100 ≤ lnX_g)
    (hprimesM : ∀ p : ℕ, p.Prime → 7 < p → p ≤ M → p ∈ primesM)
    (hposM : ∀ p ∈ primesM, 0 < p)
    (hw : ∀ p ∈ primesM, 0 ≤ w p ∧ 1 - Real.log (p : ℝ) / Real.log (M : ℝ) ≤ w p)
    (hsinv : ∑ p ∈ primesM, w p / (p : ℝ) ≤ s_inv)
    (hsone : ∑ p ∈ primesM, w p ≤ s_one) :
    ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then (omegaGt7 (i + 1) : ℝ) else 0) ≤
      (lnX_eff / lnM_lo + s_inv) * (v - u) + (lnX_g / lnM_lo + s_one) := by
  have hlogM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le hlnM_pos hlnM_le
  have hsinv_nn : 0 ≤ s_inv :=
    (sum_nonneg fun p hp => div_nonneg (hw p hp).1 (Nat.cast_nonneg p)).trans hsinv
  have hsone_nn : 0 ≤ s_one :=
    (sum_nonneg fun p hp => (hw p hp).1).trans hsone
  set a : ℕ := max 1 ⌈u⌉₊
  set b : ℕ := min X ⌊v⌋₊
  by_cases hab : a ≤ b
  · have ha1 : 1 ≤ a := le_max_left 1 _
    have hua : u ≤ (a : ℝ) := by
      calc u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
        _ ≤ (a : ℝ) := by exact_mod_cast le_max_right 1 ⌈u⌉₊
    have hbv : (b : ℝ) ≤ v := by
      have h1b : 1 ≤ b := ha1.trans hab
      have h1fl : 1 ≤ ⌊v⌋₊ := h1b.trans (min_le_right _ _)
      have hv0 : 0 ≤ v := by
        by_contra! hneg
        have : ⌊v⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      calc (b : ℝ) ≤ (⌊v⌋₊ : ℝ) := by exact_mod_cast min_le_right X ⌊v⌋₊
        _ ≤ v := Nat.floor_le hv0
    have hsub : ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then (omegaGt7 (i + 1) : ℝ) else 0) ≤
        ∑ ℓ ∈ Icc a b, (omegaGt7 ℓ : ℝ) := by
      rw [← sum_filter]
      have himg : ((range X).filter (fun i => u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v)).image (· + 1) ⊆
          Icc a b := by
        intro ℓ hℓ
        rw [mem_image] at hℓ
        obtain ⟨i, hi, rfl⟩ := hℓ
        rw [mem_filter, mem_range] at hi
        rw [mem_Icc]
        exact ⟨max_le (by omega) (Nat.ceil_le.mpr hi.2.1), le_min hi.1 (Nat.le_floor hi.2.2)⟩
      calc ∑ i ∈ (range X).filter (fun i => u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v), (omegaGt7 (i + 1) : ℝ)
          = ∑ ℓ ∈ ((range X).filter (fun i => u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v)).image (· + 1),
              (omegaGt7 ℓ : ℝ) := by rw [sum_image (fun _ _ _ _ h => by omega)]
        _ ≤ ∑ ℓ ∈ Icc a b, (omegaGt7 ℓ : ℝ) :=
            sum_le_sum_of_subset_of_nonneg himg (fun ℓ _ _ => Nat.cast_nonneg _)
    have hlag := lagrange_omega_gt7_Icc ha1 hab (hbv.trans hvX) hM hprimesM hposM hw
    have hdiv_eff : (Real.log X_hi - 1842 / 1000) / Real.log (M : ℝ) ≤ lnX_eff / lnM_lo := by
      calc (Real.log X_hi - 1842 / 1000) / Real.log (M : ℝ)
          ≤ lnX_eff / Real.log (M : ℝ) := div_le_div_of_nonneg_right heff hlogM_pos.le
        _ ≤ lnX_eff / lnM_lo := div_le_div_of_nonneg_left heff0 hlnM_pos hlnM_le
    have hdiv_g : (Real.log X_hi - 1842 / 1000 + 940 / 100) / Real.log (M : ℝ) ≤ lnX_g / lnM_lo := by
      calc (Real.log X_hi - 1842 / 1000 + 940 / 100) / Real.log (M : ℝ)
          ≤ lnX_g / Real.log (M : ℝ) := div_le_div_of_nonneg_right hg hlogM_pos.le
        _ ≤ lnX_g / lnM_lo := div_le_div_of_nonneg_left hg0 hlnM_pos hlnM_le
    have hba_nn : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hab)
    have hba_le : (b : ℝ) - (a : ℝ) ≤ v - u := by linarith
    have hslope_nn : 0 ≤ lnX_eff / lnM_lo + s_inv := add_nonneg (div_nonneg heff0 hlnM_pos.le) hsinv_nn
    have hm1 := mul_le_mul_of_nonneg_left (show (Real.log X_hi - 1842 / 1000) / Real.log (M : ℝ) +
        ∑ p ∈ primesM, w p / (p : ℝ) ≤ lnX_eff / lnM_lo + s_inv by linarith) hba_nn
    have hm2 := mul_le_mul_of_nonneg_left hba_le hslope_nn
    linarith
  · push Not at hab
    have hzero : ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then (omegaGt7 (i + 1) : ℝ) else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have ha_le : a ≤ i + 1 := max_le (by omega) (Nat.ceil_le.mpr h1)
      have hle_b : i + 1 ≤ b := le_min (mem_range.mp hi) (Nat.le_floor h2)
      omega
    rw [hzero]
    have h1 : 0 ≤ (lnX_eff / lnM_lo + s_inv) * (v - u) :=
      mul_nonneg (add_nonneg (div_nonneg heff0 hlnM_pos.le) hsinv_nn) (sub_nonneg.mpr huv)
    have h2 : 0 ≤ lnX_g / lnM_lo + s_one := add_nonneg (div_nonneg hg0 hlnM_pos.le) hsone_nn
    linarith

/-! ## Section 4: Totient lower bound and large-prime-factor count bounds -/

theorem totient_ratio_lower {n U P_next : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hnU : n ≤ U)
    (hS_all : ∀ p : ℕ, p.Prime → p < P_next → p ∈ S)
    (hS_lt : ∀ p ∈ S, 0 < p ∧ p < P_next)
    (hprod : U < (∏ p ∈ S, p) * P_next) :
    (n : ℝ) * (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤ (n.totient : ℝ) := by
  have hPpos : 0 < P_next := by
    by_contra! h0
    have : P_next = 0 := by omega
    rw [this, mul_zero] at hprod
    omega
  set F := n.primeFactors
  set A := F \ S
  set B := S \ F
  have hA_ge : ∀ p ∈ A, P_next ≤ p := by
    intro p hp
    rw [mem_sdiff] at hp
    by_contra! hlt
    exact hp.2 (hS_all p (Nat.prime_of_mem_primeFactors hp.1) hlt)
  have hB_lt : ∀ q ∈ B, q < P_next := fun q hq => (hS_lt q (mem_sdiff.mp hq).1).2
  have hcard_le : F.card ≤ S.card := by
    by_contra! hgt
    have hAB : B.card + 1 ≤ A.card := by
      have h1 : (F ∩ S).card + A.card = F.card := card_inter_add_card_sdiff F S
      have h2 : (S ∩ F).card + B.card = S.card := card_inter_add_card_sdiff S F
      rw [inter_comm] at h2
      omega
    have hprod_A : (∏ q ∈ B, q) * P_next ≤ ∏ p ∈ A, p := by
      calc (∏ q ∈ B, q) * P_next
          ≤ (∏ _q ∈ B, P_next) * P_next :=
            Nat.mul_le_mul_right P_next (prod_le_prod' fun q hq => (hB_lt q hq).le)
        _ = P_next ^ (B.card + 1) := by rw [prod_const, pow_succ]
        _ ≤ P_next ^ A.card := Nat.pow_le_pow_right hPpos hAB
        _ = ∏ _p ∈ A, P_next := (prod_const P_next).symm
        _ ≤ ∏ p ∈ A, p := prod_le_prod' hA_ge
    have hprod_FS : (∏ p ∈ S, p) * P_next ≤ ∏ p ∈ F, p := by
      have hF : ∏ p ∈ F, p = (∏ p ∈ F ∩ S, p) * ∏ p ∈ A, p := (prod_inter_mul_prod_sdiff F S _).symm
      have hS : ∏ p ∈ S, p = (∏ p ∈ S ∩ F, p) * ∏ p ∈ B, p := (prod_inter_mul_prod_sdiff S F _).symm
      rw [inter_comm] at hS
      rw [hF, hS, mul_assoc]
      exact Nat.mul_le_mul_left _ hprod_A
    have hprod_le_n : ∏ p ∈ F, p ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    omega
  have hAB_le : A.card ≤ B.card := by
    have h1 : (F ∩ S).card + A.card = F.card := card_inter_add_card_sdiff F S
    have h2 : (S ∩ F).card + B.card = S.card := card_inter_add_card_sdiff S F
    rw [inter_comm] at h2
    omega
  have hPR : (0 : ℝ) < (P_next : ℝ) := by exact_mod_cast hPpos
  have h1mP_nn : (0 : ℝ) ≤ 1 - 1 / (P_next : ℝ) := by
    have : (1 : ℝ) ≤ (P_next : ℝ) := by exact_mod_cast hPpos
    have : 1 / (P_next : ℝ) ≤ 1 := (div_le_one hPR).mpr this
    linarith
  have h1mP_le1 : 1 - 1 / (P_next : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (P_next : ℝ) := by positivity
    linarith
  have hratio_AB : ∏ q ∈ B, (1 - 1 / (q : ℝ)) ≤ ∏ p ∈ A, (1 - 1 / (p : ℝ)) := by
    have hq_nn : ∀ q ∈ B, (0 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      intro q hq
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hS_lt q (mem_sdiff.mp hq).1).1
      have : 1 / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hq1
      linarith
    have hB_le : ∏ q ∈ B, (1 - 1 / (q : ℝ)) ≤ (1 - 1 / (P_next : ℝ)) ^ B.card := by
      rw [← prod_const]
      refine prod_le_prod hq_nn fun q hq => ?_
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hS_lt q (mem_sdiff.mp hq).1).1
      have hqlt : (q : ℝ) ≤ (P_next : ℝ) := by exact_mod_cast (hB_lt q hq).le
      have : 1 / (P_next : ℝ) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hqpos hqlt
      linarith
    have hpow_le : (1 - 1 / (P_next : ℝ)) ^ B.card ≤ (1 - 1 / (P_next : ℝ)) ^ A.card :=
      pow_le_pow_of_le_one h1mP_nn h1mP_le1 hAB_le
    have hA_ge_prod : (1 - 1 / (P_next : ℝ)) ^ A.card ≤ ∏ p ∈ A, (1 - 1 / (p : ℝ)) := by
      rw [← prod_const]
      refine prod_le_prod (fun _ _ => h1mP_nn) fun p hp => ?_
      have hple : (P_next : ℝ) ≤ (p : ℝ) := by exact_mod_cast hA_ge p hp
      have : 1 / (p : ℝ) ≤ 1 / (P_next : ℝ) := one_div_le_one_div_of_le hPR hple
      linarith
    exact hB_le.trans (hpow_le.trans hA_ge_prod)
  have hprod_tot : ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ F, (1 - 1 / (p : ℝ)) := by
    have hF : ∏ p ∈ F, (1 - 1 / (p : ℝ)) =
        (∏ p ∈ F ∩ S, (1 - 1 / (p : ℝ))) * ∏ p ∈ A, (1 - 1 / (p : ℝ)) :=
      (prod_inter_mul_prod_sdiff F S _).symm
    have hS : ∏ p ∈ S, (1 - 1 / (p : ℝ)) =
        (∏ p ∈ S ∩ F, (1 - 1 / (p : ℝ))) * ∏ p ∈ B, (1 - 1 / (p : ℝ)) :=
      (prod_inter_mul_prod_sdiff S F _).symm
    rw [inter_comm] at hS
    rw [hF, hS]
    refine mul_le_mul_of_nonneg_left hratio_AB (prod_nonneg fun p hp => ?_)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS_lt p (mem_inter.mp hp).2).1
    have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp1
    linarith
  have htot_eq : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) := by
    have hq := Nat.totient_eq_mul_prod_factors n
    have hR := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hR
    simpa [F, one_div] using hR
  rw [htot_eq]
  exact mul_le_mul_of_nonneg_left hprod_tot (Nat.cast_nonneg n)

theorem prime_factors_gt_bound_pow {ℓ X Y r : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓX : ℓ ≤ X) (hpow : X < Y ^ (r + 1)) :
    (ℓ.primeFactors.filter (Y < ·)).card ≤ r := by
  by_contra! hgt
  have hge : r + 1 ≤ (ℓ.primeFactors.filter (Y < ·)).card := hgt
  have hYpos : 0 < Y := by
    by_contra! h0
    have : Y = 0 := by omega
    rw [this, zero_pow (by omega)] at hpow
    omega
  have hprod : Y ^ (r + 1) ≤ ∏ p ∈ ℓ.primeFactors.filter (Y < ·), p := by
    calc Y ^ (r + 1)
        ≤ Y ^ (ℓ.primeFactors.filter (Y < ·)).card := Nat.pow_le_pow_right hYpos hge
      _ = ∏ _p ∈ ℓ.primeFactors.filter (Y < ·), Y := (prod_const Y).symm
      _ ≤ ∏ p ∈ ℓ.primeFactors.filter (Y < ·), p := prod_le_prod' fun p hp => (mem_filter.mp hp).2.le
  have hdvd : (∏ p ∈ ℓ.primeFactors.filter (Y < ·), p) ∣ ℓ := by
    have h1 : (∏ p ∈ ℓ.primeFactors.filter (Y < ·), p) ∣ (∏ p ∈ ℓ.primeFactors, p) :=
      prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
    exact h1.trans (Nat.prod_primeFactors_dvd ℓ)
  have hle : ∏ p ∈ ℓ.primeFactors.filter (Y < ·), p ≤ ℓ := Nat.le_of_dvd (by omega) hdvd
  omega

theorem prime_factors_gt_bound_prod {ℓ X Y P_next r : ℕ} {S : Finset ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓX : ℓ ≤ X)
    (hScard : S.card = r + 1)
    (hS_all : ∀ p : ℕ, p.Prime → Y < p → p < P_next → p ∈ S)
    (hS_lt : ∀ p ∈ S, p < P_next)
    (hprod : X < ∏ p ∈ S, p) :
    (ℓ.primeFactors.filter (Y < ·)).card ≤ r := by
  set F := ℓ.primeFactors.filter (Y < ·)
  by_contra! hgt
  have hge : S.card ≤ F.card := by omega
  set A := F \ S
  set B := S \ F
  have hBA : B.card ≤ A.card := by
    have h1 : (F ∩ S).card + A.card = F.card := card_inter_add_card_sdiff F S
    have h2 : (S ∩ F).card + B.card = S.card := card_inter_add_card_sdiff S F
    rw [inter_comm] at h2
    omega
  have hPpos : 0 < P_next := by
    by_contra! h0
    have hS0 : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      have := hS_lt p hp
      omega
    rw [hS0, card_empty] at hScard
    omega
  have hA_ge : ∀ p ∈ A, P_next ≤ p := by
    intro p hp
    rw [mem_sdiff, mem_filter] at hp
    by_contra! hlt
    exact hp.2 (hS_all p (Nat.prime_of_mem_primeFactors hp.1.1) hp.1.2 hlt)
  have hprod_BA : ∏ q ∈ B, q ≤ ∏ p ∈ A, p := by
    calc ∏ q ∈ B, q
        ≤ ∏ _q ∈ B, P_next := prod_le_prod' fun q hq => (hS_lt q (mem_sdiff.mp hq).1).le
      _ = P_next ^ B.card := prod_const P_next
      _ ≤ P_next ^ A.card := Nat.pow_le_pow_right hPpos hBA
      _ = ∏ _p ∈ A, P_next := (prod_const P_next).symm
      _ ≤ ∏ p ∈ A, p := prod_le_prod' hA_ge
  have hprod_SF : ∏ p ∈ S, p ≤ ∏ p ∈ F, p := by
    have hF : ∏ p ∈ F, p = (∏ p ∈ F ∩ S, p) * ∏ p ∈ A, p := (prod_inter_mul_prod_sdiff F S _).symm
    have hS : ∏ p ∈ S, p = (∏ p ∈ S ∩ F, p) * ∏ p ∈ B, p := (prod_inter_mul_prod_sdiff S F _).symm
    rw [inter_comm] at hS
    rw [hF, hS]
    exact Nat.mul_le_mul_left _ hprod_BA
  have hdvd : (∏ p ∈ F, p) ∣ ℓ :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd ℓ)
  have hle : ∏ p ∈ F, p ≤ ℓ := Nat.le_of_dvd (by omega) hdvd
  omega

/-! ## Section 5: Fast prime-candidate filter and verified M_TABLE and Y_INFO -/

def smallTrialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

def isPrimeCand (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallTrialPrimes.all (fun d => decide (n < d * d) || decide (n % d ≠ 0))

lemma smallTrialPrimes_ge2 : ∀ d ∈ smallTrialPrimes, 2 ≤ d := by
  decide +kernel

lemma isPrimeCand_of_prime {n : ℕ} (hn : n.Prime) : isPrimeCand n = true := by
  unfold isPrimeCand
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hn.two_le, fun d hd => ?_⟩
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  by_cases hlt : n < d * d
  · exact Or.inl hlt
  · right
    intro hmod
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have hd2 := smallTrialPrimes_ge2 d hd
    rcases hn.eq_one_or_self_of_dvd d hdvd with h1 | rfl
    · omega
    · nlinarith

def primeCandsIn (lo hi : ℕ) : Finset ℕ :=
  (Icc lo hi).filter (fun n => isPrimeCand n = true)

lemma mem_primeCandsIn_of_prime {lo hi p : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hhi : p ≤ hi) :
    p ∈ primeCandsIn lo hi := by
  rw [primeCandsIn, mem_filter, mem_Icc]
  exact ⟨⟨hlo, hhi⟩, isPrimeCand_of_prime hp⟩

lemma pos_of_mem_primeCandsIn {lo hi p : ℕ} (hlo : 1 ≤ lo) (hp : p ∈ primeCandsIn lo hi) :
    0 < p := by
  rw [primeCandsIn, mem_filter, mem_Icc] at hp
  omega

/-- Compute largest `j` with `11^j ≤ p * 10^j` for `p ≤ 10000`. -/
def floorLog11Aux (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, j, _, _ => j
  | fuel + 1, j, p11, p10 =>
    if p11 * 11 ≤ p * (p10 * 10) then
      floorLog11Aux p fuel (j + 1) (p11 * 11) (p10 * 10)
    else j

def floorLog11 (p : ℕ) : ℕ := floorLog11Aux p 100 0 1 1

lemma floorLog11Aux_spec (p : ℕ) : ∀ fuel j p11 p10,
    p11 = 11 ^ j → p10 = 10 ^ j → p11 ≤ p * p10 →
    11 ^ (floorLog11Aux p fuel j p11 p10) ≤ p * 10 ^ (floorLog11Aux p fuel j p11 p10) := by
  intro fuel
  induction fuel with
  | zero => intro j p11 p10 h1 h2 hle; simpa [floorLog11Aux, h1, h2] using hle
  | succ fuel ih =>
    intro j p11 p10 h1 h2 hle
    unfold floorLog11Aux
    split_ifs with hstep
    · exact ih (j + 1) (p11 * 11) (p10 * 10) (by rw [h1, pow_succ]) (by rw [h2, pow_succ]) hstep
    · simpa [h1, h2] using hle

lemma floorLog11_spec {p : ℕ} (hp : 1 ≤ p) :
    11 ^ (floorLog11 p) ≤ p * 10 ^ (floorLog11 p) :=
  floorLog11Aux_spec p 100 0 1 1 rfl rfl (by omega)

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma div_le_cdiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  unfold cdiv
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    rw [mul_comm] at h1
    have h2 := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast hnat

/-- Row of the certified Lagrange M_TABLE (all scaled by 10^6). -/
structure MRow where
  M : ℕ
  jM : ℕ
  eM : ℕ
  lnM_lo_S : ℕ
  s_inv_S : ℕ
  s_one_S : ℕ
  deriving DecidableEq

def mTable : List MRow := [
  ⟨19,   30, 31, 2859300,  35498,   451651⟩,
  ⟨37,   37, 38, 3526470,  92404,  1421122⟩,
  ⟨73,   45, 46, 4288950, 165485,  3391448⟩,
  ⟨151,  52, 53, 4956120, 231672,  6321025⟩,
  ⟨311,  60, 61, 5718600, 305501, 11754605⟩,
  ⟨641,  67, 68, 6385770, 368342, 19795086⟩,
  ⟨1301, 75, 76, 7148250, 437103, 35238655⟩,
  ⟨2609, 82, 83, 7815420, 494634, 58304528⟩,
  ⟨5209, 89, 90, 8482590, 549702, 96861769⟩
]

def checkMRowList (r : MRow) : Bool :=
  let ps := (List.range (r.M + 1)).filter (fun p => decide (8 ≤ p) && isPrimeCand p)
  let den := r.eM * 95311
  let sumOne := ps.foldl (fun acc p => acc + (den - floorLog11 p * 95310)) 0
  let sumInv := ps.foldl (fun acc p => acc + cdiv ((den - floorLog11 p * 95310) * 10 ^ 12) (den * p)) 0
  decide (7 < r.M) &&
  decide (0 < r.lnM_lo_S) &&
  decide (0 < r.eM) &&
  decide (11 ^ r.jM ≤ r.M * 10 ^ r.jM) &&
  decide (r.M * 10 ^ r.eM ≤ 11 ^ r.eM) &&
  decide (r.lnM_lo_S ≤ r.jM * 95310) &&
  decide (sumOne * 10 ^ 6 ≤ r.s_one_S * den) &&
  decide (sumInv ≤ r.s_inv_S * 10 ^ 6)

private lemma mTable_valid : mTable.all checkMRowList = true := by
  decide +kernel

private lemma foldl_add_eq_sum {α : Type*} (L : List α) (f : α → ℕ) (init : ℕ) :
    L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma list_primeCands_toFinset (M : ℕ) :
    ((List.range (M + 1)).filter (fun p => decide (8 ≤ p) && isPrimeCand p)).toFinset =
      primeCandsIn 8 M := by
  ext p
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, primeCandsIn, mem_filter, mem_Icc]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, by omega⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by omega, h1, h3⟩⟩

private lemma list_primeCands_nodup (M : ℕ) :
    ((List.range (M + 1)).filter (fun p => decide (8 ≤ p) && isPrimeCand p)).Nodup :=
  (List.nodup_range).filter _

/-- Certified Lagrange bound using any row of `mTable`! -/
theorem lagrange_of_mTable {X : ℕ} {u v X_hi lnX_eff lnX_g : ℝ} {r : MRow}
    (hr : r ∈ mTable)
    (huv : u ≤ v) (hvX : v ≤ X_hi)
    (heff0 : 0 ≤ lnX_eff) (heff : Real.log X_hi - 1842 / 1000 ≤ lnX_eff)
    (hg0 : 0 ≤ lnX_g) (hg : Real.log X_hi - 1842 / 1000 + 940 / 100 ≤ lnX_g) :
    ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then (omegaGt7 (i + 1) : ℝ) else 0) ≤
      (lnX_eff / ((r.lnM_lo_S : ℝ) / 10 ^ 6) + (r.s_inv_S : ℝ) / 10 ^ 6) * (v - u) +
        (lnX_g / ((r.lnM_lo_S : ℝ) / 10 ^ 6) + (r.s_one_S : ℝ) / 10 ^ 6) := by
  have hok := List.all_eq_true.mp mTable_valid r hr
  unfold checkMRowList at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hM7, hlnM_posN⟩, heM_pos⟩, hjM_pow⟩, heM_pow⟩, hlnM_leN⟩, hsumOne⟩, hsumInv⟩ := hok
  set psL := (List.range (r.M + 1)).filter (fun p => decide (8 ≤ p) && isPrimeCand p)
  set den : ℕ := r.eM * 95311
  have hden_pos : 0 < den := Nat.mul_pos heM_pos (by norm_num)
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  have hlogM_lo : (r.lnM_lo_S : ℝ) / 10 ^ 6 ≤ Real.log (r.M : ℝ) := by
    have h1 := log_ge_pow11 (by omega : 0 < r.M) hjM_pow
    have h2 : (r.lnM_lo_S : ℝ) ≤ (r.jM : ℝ) * 95310 := by exact_mod_cast hlnM_leN
    linarith
  have hlogM_hi : Real.log (r.M : ℝ) ≤ (r.eM : ℝ) * (95311 / 1000000 : ℝ) := by
    refine log_le_pow11 (by exact_mod_cast (by omega : 0 < r.M)) ?_
    exact_mod_cast heM_pow
  let w : ℕ → ℝ := fun p => ((den - floorLog11 p * 95310 : ℕ) : ℝ) / (den : ℝ)
  refine lagrange_omega_gt7_interval (M := r.M) (primesM := primeCandsIn 8 r.M) (w := w)
    huv hvX hM7 (by positivity) hlogM_lo heff0 heff hg0 hg
    (fun p hp h7 hM => mem_primeCandsIn_of_prime hp (by omega) hM)
    (fun p hp => pos_of_mem_primeCandsIn (by norm_num) hp) ?_ ?_ ?_
  · intro p hp
    have hp_pos := pos_of_mem_primeCandsIn (by norm_num) hp
    refine ⟨by dsimp only [w]; positivity, ?_⟩
    have hlogp := log_ge_pow11 hp_pos (floorLog11_spec hp_pos)
    have hlogM_pos : 0 < Real.log (r.M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < r.M))
    have hdiv_le : ((floorLog11 p : ℝ) * 95310) / (den : ℝ) ≤ Real.log (p : ℝ) / Real.log (r.M : ℝ) := by
      have hden_eq : (den : ℝ) / 10 ^ 6 = (r.eM : ℝ) * (95311 / 1000000 : ℝ) := by
        dsimp only [den]; push_cast; ring
      have hnum_le : ((floorLog11 p : ℝ) * 95310) / 10 ^ 6 ≤ Real.log (p : ℝ) := by linarith
      have hden_ge : Real.log (r.M : ℝ) ≤ (den : ℝ) / 10 ^ 6 := by linarith
      have heq : ((floorLog11 p : ℝ) * 95310) / (den : ℝ) =
          (((floorLog11 p : ℝ) * 95310) / 10 ^ 6) / ((den : ℝ) / 10 ^ 6) := by ring
      rw [heq]
      calc (((floorLog11 p : ℝ) * 95310) / 10 ^ 6) / ((den : ℝ) / 10 ^ 6)
          ≤ Real.log (p : ℝ) / ((den : ℝ) / 10 ^ 6) := div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ Real.log (p : ℝ) / Real.log (r.M : ℝ) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hp_pos)) hlogM_pos hden_ge
    have hw_ge : 1 - ((floorLog11 p : ℝ) * 95310) / (den : ℝ) ≤ w p := by
      dsimp only [w]
      by_cases hle : floorLog11 p * 95310 ≤ den
      · rw [Nat.cast_sub hle, sub_div, div_self hdenR.ne']
        push_cast
        exact le_rfl
      · push Not at hle
        have hlt : (den : ℝ) < (floorLog11 p : ℝ) * 95310 := by exact_mod_cast hle
        have : 1 < ((floorLog11 p : ℝ) * 95310) / (den : ℝ) := (one_lt_div hdenR).mpr hlt
        have hnn : 0 ≤ ((den - floorLog11 p * 95310 : ℕ) : ℝ) / (den : ℝ) := by positivity
        linarith
    linarith
  · -- s_inv bound
    have hsum_eq : (∑ p ∈ primeCandsIn 8 r.M,
        cdiv ((den - floorLog11 p * 95310) * 10 ^ 12) (den * p)) =
        psL.foldl (fun acc p => acc + cdiv ((den - floorLog11 p * 95310) * 10 ^ 12) (den * p)) 0 := by
      rw [foldl_add_eq_sum, zero_add, ← list_primeCands_toFinset r.M,
        List.sum_toFinset _ (list_primeCands_nodup r.M)]
    have hterm : ∀ p ∈ primeCandsIn 8 r.M,
        w p / (p : ℝ) ≤ (cdiv ((den - floorLog11 p * 95310) * 10 ^ 12) (den * p) : ℝ) / 10 ^ 12 := by
      intro p hp
      have hp_pos := pos_of_mem_primeCandsIn (by norm_num) hp
      have hcd := div_le_cdiv (a := (den - floorLog11 p * 95310) * 10 ^ 12) (b := den * p)
        (Nat.mul_pos hden_pos hp_pos)
      dsimp only [w]
      have hrew : ((den - floorLog11 p * 95310 : ℕ) : ℝ) / (den : ℝ) / (p : ℝ) =
          ((((den - floorLog11 p * 95310) * 10 ^ 12 : ℕ) : ℝ) / ((den * p : ℕ) : ℝ)) / 10 ^ 12 := by
        push_cast; field_simp [hdenR.ne', (show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp_pos).ne']; norm_num
      rw [hrew]
      exact div_le_div_of_nonneg_right hcd (by positivity)
    calc ∑ p ∈ primeCandsIn 8 r.M, w p / (p : ℝ)
        ≤ ∑ p ∈ primeCandsIn 8 r.M,
            (cdiv ((den - floorLog11 p * 95310) * 10 ^ 12) (den * p) : ℝ) / 10 ^ 12 := sum_le_sum hterm
      _ = ((∑ p ∈ primeCandsIn 8 r.M,
            cdiv ((den - floorLog11 p * 95310) * 10 ^ 12) (den * p) : ℕ) : ℝ) / 10 ^ 12 := by
          rw [← sum_div, Nat.cast_sum]
      _ ≤ (r.s_inv_S : ℝ) / 10 ^ 6 := by
          rw [hsum_eq]
          have hR : ((psL.foldl (fun acc p => acc + cdiv ((den - floorLog11 p * 95310) * 10 ^ 12) (den * p)) 0 : ℕ) : ℝ) ≤
              (r.s_inv_S : ℝ) * 10 ^ 6 := by exact_mod_cast hsumInv
          norm_num at hR ⊢
          linarith
  · -- s_one bound
    have hsum_eq : (∑ p ∈ primeCandsIn 8 r.M, (den - floorLog11 p * 95310)) =
        psL.foldl (fun acc p => acc + (den - floorLog11 p * 95310)) 0 := by
      rw [foldl_add_eq_sum, zero_add, ← list_primeCands_toFinset r.M,
        List.sum_toFinset _ (list_primeCands_nodup r.M)]
    have hrew : ∑ p ∈ primeCandsIn 8 r.M, w p =
        ((∑ p ∈ primeCandsIn 8 r.M, (den - floorLog11 p * 95310) : ℕ) : ℝ) / (den : ℝ) := by
      dsimp only [w]; rw [← sum_div, Nat.cast_sum]
    rw [hrew, hsum_eq, div_le_div_iff₀ hdenR (by positivity)]
    exact_mod_cast hsumOne

/-- Certified Y_INFO split table for the 7 values of Y in [199, 251, 307, 347, 401, 503, 701]. -/
structure YSplit where
  P : ℕ
  cnt_lo : ℕ
  sum_inv_hi_6 : ℕ
  deriving DecidableEq

structure YRow where
  Y : ℕ
  sum_inv_sq_9 : ℕ
  splits : List YSplit
  deriving DecidableEq

def yTable : List YRow := [
  ⟨199, 29980327, [⟨7, 0, 772844⟩, ⟨13, 2, 605012⟩, ⟨19, 4, 493557⟩, ⟨29, 6, 415596⟩,
    ⟨43, 10, 308665⟩, ⟨61, 14, 235178⟩, ⟨89, 20, 156527⟩, ⟨127, 27, 91364⟩, ⟨179, 37, 26044⟩]⟩,
  ⟨251, 30130389, [⟨7, 0, 807449⟩, ⟨13, 2, 639617⟩, ⟨19, 4, 528162⟩, ⟨29, 6, 450201⟩,
    ⟨43, 10, 343270⟩, ⟨61, 14, 269783⟩, ⟨89, 20, 191132⟩, ⟨127, 27, 125969⟩, ⟨179, 37, 60649⟩,
    ⟨251, 50, 0⟩]⟩,
  ⟨307, 30247865, [⟨7, 0, 839923⟩, ⟨13, 2, 672091⟩, ⟨19, 4, 560635⟩, ⟨29, 6, 482674⟩,
    ⟨43, 10, 375743⟩, ⟨61, 14, 302256⟩, ⟨89, 20, 223605⟩, ⟨127, 27, 158443⟩, ⟨179, 37, 93122⟩,
    ⟨251, 50, 32474⟩]⟩,
  ⟨347, 30304600, [⟨7, 0, 858358⟩, ⟨13, 2, 690526⟩, ⟨19, 4, 579071⟩, ⟨29, 6, 501110⟩,
    ⟨43, 10, 394179⟩, ⟨61, 14, 320691⟩, ⟨89, 20, 242041⟩, ⟨127, 27, 176878⟩, ⟨179, 37, 111557⟩,
    ⟨251, 50, 50909⟩, ⟨347, 65, 0⟩]⟩,
  ⟨401, 30376158, [⟨7, 0, 885080⟩, ⟨13, 2, 717248⟩, ⟨19, 4, 605793⟩, ⟨29, 6, 527832⟩,
    ⟨43, 10, 420901⟩, ⟨61, 14, 347414⟩, ⟨89, 20, 268763⟩, ⟨127, 27, 203600⟩, ⟨179, 37, 138280⟩,
    ⟨251, 50, 77632⟩, ⟨347, 65, 26723⟩]⟩,
  ⟨503, 30458870, [⟨7, 0, 922508⟩, ⟨13, 2, 754675⟩, ⟨19, 4, 643220⟩, ⟨29, 6, 565259⟩,
    ⟨43, 10, 458328⟩, ⟨61, 14, 384841⟩, ⟨89, 20, 306190⟩, ⟨127, 27, 241028⟩, ⟨179, 37, 175707⟩,
    ⟨251, 50, 115059⟩, ⟨347, 65, 64150⟩, ⟨503, 92, 0⟩]⟩,
  ⟨701, 30541632, [⟨7, 0, 972140⟩, ⟨13, 2, 804308⟩, ⟨19, 4, 692853⟩, ⟨29, 6, 614892⟩,
    ⟨43, 10, 507961⟩, ⟨61, 14, 434474⟩, ⟨89, 20, 355823⟩, ⟨127, 27, 290660⟩, ⟨179, 37, 225340⟩,
    ⟨251, 50, 164691⟩, ⟨347, 65, 113783⟩, ⟨503, 92, 49633⟩, ⟨701, 122, 0⟩]⟩
]

def checkYSplit (ps : List ℕ) (sp : YSplit) : Bool :=
  let lo := ps.filter (fun p => decide (p ≤ sp.P))
  let hi := ps.filter (fun p => decide (sp.P < p))
  let sumHi := hi.foldl (fun acc p => acc + cdiv (10 ^ 12) p) 0
  decide (lo.length ≤ sp.cnt_lo) && decide (sumHi ≤ sp.sum_inv_hi_6 * 10 ^ 6)

def checkYRow (r : YRow) : Bool :=
  let ps := (List.range (r.Y + 1)).filter (fun p => decide (8 ≤ p) && isPrimeCand p)
  let sumSq := ps.foldl (fun acc p => acc + cdiv (10 ^ 15) (p * p)) 0
  decide (0 < r.Y) &&
  decide (sumSq ≤ r.sum_inv_sq_9 * 10 ^ 6) &&
  r.splits.all (checkYSplit ps)

private lemma yTable_valid : yTable.all checkYRow = true := by
  decide +kernel

lemma yRow_sum_inv_sq {r : YRow} (hr : r ∈ yTable) :
    ∑ p ∈ primeCandsIn 8 r.Y, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (r.sum_inv_sq_9 : ℝ) / 10 ^ 9 := by
  have hok := List.all_eq_true.mp yTable_valid r hr
  unfold checkYRow at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  set psL := (List.range (r.Y + 1)).filter (fun p => decide (8 ≤ p) && isPrimeCand p)
  have hsum_eq : (∑ p ∈ primeCandsIn 8 r.Y, cdiv (10 ^ 15) (p * p)) =
      psL.foldl (fun acc p => acc + cdiv (10 ^ 15) (p * p)) 0 := by
    rw [foldl_add_eq_sum, zero_add, ← list_primeCands_toFinset r.Y,
      List.sum_toFinset _ (list_primeCands_nodup r.Y)]
  have hterm : ∀ p ∈ primeCandsIn 8 r.Y,
      (1 : ℝ) / (p : ℝ) ^ 2 ≤ (cdiv (10 ^ 15) (p * p) : ℝ) / 10 ^ 15 := by
    intro p hp
    have hp_pos := pos_of_mem_primeCandsIn (by norm_num) hp
    have hcd := div_le_cdiv (a := 10 ^ 15) (b := p * p) (Nat.mul_pos hp_pos hp_pos)
    have hrew : (1 : ℝ) / (p : ℝ) ^ 2 = (((10 ^ 15 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) / 10 ^ 15 := by
      push_cast; field_simp [(show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp_pos).ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hcd (by positivity)
  calc ∑ p ∈ primeCandsIn 8 r.Y, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ primeCandsIn 8 r.Y, (cdiv (10 ^ 15) (p * p) : ℝ) / 10 ^ 15 := sum_le_sum hterm
    _ = ((∑ p ∈ primeCandsIn 8 r.Y, cdiv (10 ^ 15) (p * p) : ℕ) : ℝ) / 10 ^ 15 := by
        rw [← sum_div, Nat.cast_sum]
    _ ≤ (r.sum_inv_sq_9 : ℝ) / 10 ^ 9 := by
        rw [hsum_eq]
        have hR : ((psL.foldl (fun acc p => acc + cdiv (10 ^ 15) (p * p)) 0 : ℕ) : ℝ) ≤
            (r.sum_inv_sq_9 : ℝ) * 10 ^ 6 := by exact_mod_cast hok.1.2
        norm_num at hR ⊢
        linarith

lemma yRow_split_spec {r : YRow} {sp : YSplit} (hr : r ∈ yTable) (hsp : sp ∈ r.splits) :
    let P := primeCandsIn 8 r.Y
    let Plo := P.filter (· ≤ sp.P)
    let Phi := P.filter (fun p => ¬ p ≤ sp.P)
    Disjoint Plo Phi ∧ Plo ∪ Phi = P ∧
      Plo.card ≤ sp.cnt_lo ∧
      ∑ p ∈ Phi, (1 : ℝ) / (p : ℝ) ≤ (sp.sum_inv_hi_6 : ℝ) / 10 ^ 6 := by
  have hok := List.all_eq_true.mp yTable_valid r hr
  unfold checkYRow at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hsp_ok := List.all_eq_true.mp hok.2 sp hsp
  unfold checkYSplit at hsp_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp_ok
  set psL := (List.range (r.Y + 1)).filter (fun p => decide (8 ≤ p) && isPrimeCand p)
  set P := primeCandsIn 8 r.Y
  set Plo := P.filter (· ≤ sp.P)
  set Phi := P.filter (fun p => ¬ p ≤ sp.P)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  · ext p
    simp only [mem_union, mem_filter]
    by_cases h : p ≤ sp.P <;> simp [h]
  · change Plo.card ≤ sp.cnt_lo
    have hto : (psL.filter (fun p => decide (p ≤ sp.P))).toFinset = Plo := by
      ext p
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Plo, mem_filter]
      rw [← List.mem_toFinset, list_primeCands_toFinset]
    rw [← hto, List.toFinset_card_of_nodup ((list_primeCands_nodup r.Y).filter _)]
    exact hsp_ok.1
  · change ∑ p ∈ Phi, (1 : ℝ) / (p : ℝ) ≤ (sp.sum_inv_hi_6 : ℝ) / 10 ^ 6
    have hto : (psL.filter (fun p => decide (sp.P < p))).toFinset = Phi := by
      ext p
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Phi, mem_filter]
      rw [← List.mem_toFinset, list_primeCands_toFinset]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    have hsum_eq : (∑ p ∈ Phi, cdiv (10 ^ 12) p) =
        (psL.filter (fun p => decide (sp.P < p))).foldl (fun acc p => acc + cdiv (10 ^ 12) p) 0 := by
      rw [foldl_add_eq_sum, zero_add, ← hto,
        List.sum_toFinset _ ((list_primeCands_nodup r.Y).filter _)]
    have hterm : ∀ p ∈ Phi, (1 : ℝ) / (p : ℝ) ≤ (cdiv (10 ^ 12) p : ℝ) / 10 ^ 12 := by
      intro p hp
      have hp_pos := pos_of_mem_primeCandsIn (by norm_num) (mem_filter.mp hp).1
      have hcd := div_le_cdiv (a := 10 ^ 12) (b := p) hp_pos
      have hrew : (1 : ℝ) / (p : ℝ) = (((10 ^ 12 : ℕ) : ℝ) / (p : ℝ)) / 10 ^ 12 := by
        push_cast; field_simp [(show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp_pos).ne']; norm_num
      rw [hrew]
      exact div_le_div_of_nonneg_right hcd (by positivity)
    calc ∑ p ∈ Phi, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ Phi, (cdiv (10 ^ 12) p : ℝ) / 10 ^ 12 := sum_le_sum hterm
      _ = ((∑ p ∈ Phi, cdiv (10 ^ 12) p : ℕ) : ℝ) / 10 ^ 12 := by
          rw [← sum_div, Nat.cast_sum]
      _ ≤ (sp.sum_inv_hi_6 : ℝ) / 10 ^ 6 := by
          rw [hsum_eq]
          have hR : (((psL.filter (fun p => decide (sp.P < p))).foldl
              (fun acc p => acc + cdiv (10 ^ 12) p) 0 : ℕ) : ℝ) ≤
              (sp.sum_inv_hi_6 : ℝ) * 10 ^ 6 := by exact_mod_cast hsp_ok.2
          norm_num at hR ⊢
          linarith

end FareyWide

end LagrangeMod

section ChartMod

/-!
# Single-chart master bound and integer-scaled multi-chart certificate checker for A262669 H3

Provides:
1. `single_chart_bound`: combines `chart_count_ge`, `level_sieve`, `weighted_sieve_lower`,
   `FareySmoothing.quadrature`, `integral_sliceF`, `increment_variation`, `slice_variation`,
   and `subLen_profile` into a single clean inequality per chart.
2. Endpoint geometry bounds `side_X_bound`, `left_ep_len_bound`, `right_ep_len_bound`,
   and `sieveErr_interval_bound`.
3. Pure-`Nat` partition and range certificate checkers (`checkPartition`, `checkRangeCert`)
   and the master theorem `certified_range_H3`.
-/

open Finset

namespace FareyWide

/-! ## Section 1: Single-chart master bound -/

lemma sublevelProfile_weaken {f : ℝ → ℝ} {m r₁ r₂ : ℝ}
    (p : FareySmoothing.SublevelProfile f m r₁) (h : r₁ ≤ r₂) :
    FareySmoothing.SublevelProfile f m r₂ where
  cont := p.cont
  mono := p.mono
  initial := p.initial
  concave := p.concave
  growth t ht0 ht1 := (p.growth t ht0 ht1).trans
    (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg t))

lemma H_sq_valid {n s w h k : ℕ} {q_hk H_val : ℝ}
    (hn : 160000 < n) (hs2 : 10000 * s ≤ 3041 * n ^ 2) (hwn : w ≤ n)
    (hh : 0 < h) (hk : 0 < k)
    (_hq_pos : 0 < q_hk) (hq_le : q_hk ^ 4 ≤ ((h : ℝ) * (k : ℝ)) ^ 3)
    (hH_ge : Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) ≤ H_val * q_hk) :
    2 * Lval h k (s + w : ℕ) + 1 ≤ 4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H_val ^ 2 := by
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs2R : (10000 : ℝ) * (s : ℝ) ≤ 3041 * (n : ℝ) ^ 2 := by exact_mod_cast hs2
  have hwR : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn
  have hsw_cast : ((s + w : ℕ) : ℝ) = (s : ℝ) + (w : ℝ) := Nat.cast_add s w
  have hsw_le : ((s + w : ℕ) : ℝ) ≤ ((5515 / 10000 : ℝ) * (n : ℝ)) ^ 2 := by
    rw [hsw_cast]; nlinarith
  have hhk1 : (1 : ℝ) ≤ (h : ℝ) * (k : ℝ) := by
    have : 1 ≤ h * k := Nat.mul_pos hh hk
    exact_mod_cast this
  have hsqrt_hk1 : (1 : ℝ) ≤ Real.sqrt ((h : ℝ) * (k : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hhk1
  have hL_le : 2 * Lval h k (s + w : ℕ) + 1 ≤ 4 * Real.sqrt ((h : ℝ) * (k : ℝ)) * ((552 / 1000 : ℝ) * (n : ℝ)) := by
    unfold Lval
    have hsqrt_sw : Real.sqrt ((h : ℝ) * (k : ℝ) * ((s + w : ℕ) : ℝ)) ≤
        Real.sqrt ((h : ℝ) * (k : ℝ)) * ((5515 / 10000 : ℝ) * (n : ℝ)) := by
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have := Real.sqrt_le_sqrt hsw_le
      rwa [Real.sqrt_sq (by positivity)] at this
    nlinarith
  have hq2_le : q_hk ^ 2 ≤ (h : ℝ) * (k : ℝ) * Real.sqrt ((h : ℝ) * (k : ℝ)) := by
    have hsq : (q_hk ^ 2) ^ 2 ≤ ((h : ℝ) * (k : ℝ) * Real.sqrt ((h : ℝ) * (k : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [show (q_hk ^ 2) ^ 2 = q_hk ^ 4 by ring,
        show ((h : ℝ) * (k : ℝ)) ^ 2 * ((h : ℝ) * (k : ℝ)) = ((h : ℝ) * (k : ℝ)) ^ 3 by ring]
    nlinarith [sq_nonneg q_hk, mul_nonneg (show 0 ≤ (h : ℝ) * (k : ℝ) by positivity) (Real.sqrt_nonneg ((h : ℝ) * (k : ℝ)))]
  have hH_sq : (552 / 1000 : ℝ) * (n : ℝ) ≤ H_val ^ 2 * q_hk ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hH_ge 2
    rw [Real.sq_sqrt (by positivity), mul_pow] at h1
    exact h1
  have hH_sq2 : (552 / 1000 : ℝ) * (n : ℝ) ≤
      H_val ^ 2 * ((h : ℝ) * (k : ℝ) * Real.sqrt ((h : ℝ) * (k : ℝ))) :=
    hH_sq.trans (mul_le_mul_of_nonneg_left hq2_le (sq_nonneg H_val))
  have hmul : 4 * Real.sqrt ((h : ℝ) * (k : ℝ)) * ((552 / 1000 : ℝ) * (n : ℝ)) ≤
      4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H_val ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hH_sq2 (show (0 : ℝ) ≤ 4 * Real.sqrt ((h : ℝ) * (k : ℝ)) by positivity)
    have hrew : 4 * Real.sqrt ((h : ℝ) * (k : ℝ)) *
        (H_val ^ 2 * ((h : ℝ) * (k : ℝ) * Real.sqrt ((h : ℝ) * (k : ℝ)))) =
        4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H_val ^ 2 := by
      have : Real.sqrt ((h : ℝ) * (k : ℝ)) * Real.sqrt ((h : ℝ) * (k : ℝ)) = (h : ℝ) * (k : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      calc 4 * Real.sqrt ((h : ℝ) * (k : ℝ)) *
            (H_val ^ 2 * ((h : ℝ) * (k : ℝ) * Real.sqrt ((h : ℝ) * (k : ℝ))))
          = 4 * (Real.sqrt ((h : ℝ) * (k : ℝ)) * Real.sqrt ((h : ℝ) * (k : ℝ))) *
              ((h : ℝ) * (k : ℝ)) * H_val ^ 2 := by ring
        _ = 4 * ((h : ℝ) * (k : ℝ)) * ((h : ℝ) * (k : ℝ)) * H_val ^ 2 := by rw [this]
        _ = 4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H_val ^ 2 := by ring
    linarith
  exact hL_le.trans hmul

set_option maxHeartbeats 800000 in
theorem single_chart_bound {n s w h k X_max Y r : ℕ} {A D α H_val T_val EpL EpR : ℝ}
    {primesLo primesHi : Finset ℕ}
    (hn : 160000 < n) (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (hh : 0 < h) (hk : 0 < k) (hcop : h.Coprime k)
    (hA_lo : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) ≤ A) (hAD : A ≤ D) (hD_hi : D ≤ Real.sqrt (s : ℝ))
    (hX_A : gCurve h k (s + w : ℕ) A < (X_max : ℝ)) (hX_D : gCurve h k (s + w : ℕ) D < (X_max : ℝ))
    (hY : 0 < Y)
    (hdisj : Disjoint primesLo primesHi)
    (hprimes : ∀ pr : ℕ, pr.Prime → 7 < pr → pr ≤ Y → pr ∈ primesLo ∪ primesHi)
    (hpos_lo : ∀ pr ∈ primesLo, 0 < pr) (hpos_hi : ∀ pr ∈ primesHi, 0 < pr)
    (hr : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ X_max → (ℓ.primeFactors.filter (Y < ·)).card ≤ r)
    (hα0 : 0 ≤ α) (hα_hi : α ≤ 768 / 1225)
    (hα : α ≤ 768 / 1225 - (3 / 4 : ℝ) * (∑ pr ∈ primesLo ∪ primesHi, 1 / (pr : ℝ) ^ 2) - (r : ℝ) / (Y : ℝ))
    (hH0 : 0 ≤ H_val) (hH : 2 * Lval h k (s + w : ℕ) + 1 ≤ 4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H_val ^ 2)
    (_hT0 : 0 ≤ T_val) (hT : Real.sqrt ((w : ℝ) / ((h : ℝ) * (k : ℝ))) ≤ T_val)
    (hEpL : ∑ i ∈ range X_max,
      (if mMin h k s A D ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) A
       then sieveErr (i + 1) else 0) ≤ EpL)
    (hEpR : (if D ≤ xStar h k (s + w : ℕ) then (0 : ℝ) else
      ∑ i ∈ range X_max,
        (if mMin h k (s + w : ℕ) A D ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) D
         then sieveErr (i + 1) else 0)) ≤ EpR) :
    α * (w : ℝ) * Real.log (D / A) -
      (if D ≤ xStar h k (s : ℕ) then (1 / 2 : ℝ) else 1) *
        ((2692 / 1000 + 2 * (primesLo.card : ℝ) / 3) * H_val +
        2 * (∑ pr ∈ primesHi, 1 / (pr : ℝ)) * T_val) -
      EpL - EpR ≤ ((chartSet n s w A D).card : ℝ) := by
  set η : ℝ := if D ≤ xStar h k (s : ℕ) then (1 / 2 : ℝ) else 1
  obtain ⟨hR1, _⟩ := R_bounds hn hs1 hs2
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hR_pos : (0 : ℝ) < Real.sqrt (s : ℝ) := by linarith
  have hs0 : (0 : ℝ) < (s : ℝ) := by
    have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    nlinarith
  have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  have hsw : ((s + w : ℕ) : ℝ) = (s : ℝ) + (w : ℝ) := Nat.cast_add s w
  have hs1pos : (0 : ℝ) < ((s + w : ℕ) : ℝ) := by linarith
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA_lo
  have hη_pos : 0 < η := by dsimp only [η]; split_ifs <;> norm_num
  have hη_ge : (if D ≤ xStar h k (s + w : ℕ) then (1 / 2 : ℝ) else 1) ≤ η := by
    have hxstar_le : xStar h k (s : ℕ) ≤ xStar h k (s + w : ℕ) := by
      unfold xStar
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)) (Nat.cast_nonneg h)
    dsimp only [η]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · norm_num
    · exact absurd (h2.trans hxstar_le) h1
    · exact le_rfl
  set P := primesLo ∪ primesHi
  set f : ℕ → ℝ := FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w : ℕ) A D)
  -- Step 1: chart_count_ge with sieveWeight / sieveErr
  have hcg := chart_count_ge (X := X_max) hn hs1 hs2 hw1 hwn hh hk hcop hA_lo hAD hD_hi
    (sieveWeight P r Y) sieveErr sieveErr_nonneg
    (fun ℓ p q hℓ1 hℓX hpq => level_sieve hℓ1 hY hprimes (hr ℓ hℓ1 hℓX) hpq)
  -- Rewrite endpoint sums inside hcg
  have hsplit_cg : ∑ i ∈ range X_max,
      (sieveWeight P r Y (i + 1) * f (i + 1) -
        sieveErr (i + 1) *
          ((if mMin h k s A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) +
           (if D ≤ xStar h k (s + w : ℕ) then 0
            else if mMin h k (s + w : ℕ) A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0))) =
      (∑ i ∈ range X_max, sieveWeight P r Y (i + 1) * f (i + 1)) -
      (∑ i ∈ range X_max, if mMin h k s A D ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) A
        then sieveErr (i + 1) else 0) -
      (if D ≤ xStar h k (s + w : ℕ) then (0 : ℝ) else
        ∑ i ∈ range X_max, if mMin h k (s + w : ℕ) A D ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) D
          then sieveErr (i + 1) else 0) := by
    rw [sum_sub_distrib]
    have hmul_add : ∀ i : ℕ, sieveErr (i + 1) *
        ((if mMin h k s A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) +
         (if D ≤ xStar h k (s + w : ℕ) then 0
          else if mMin h k (s + w : ℕ) A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0)) =
        (if mMin h k s A D ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) A then sieveErr (i + 1) else 0) +
        (if D ≤ xStar h k (s + w : ℕ) then 0
         else if mMin h k (s + w : ℕ) A D ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) D
           then sieveErr (i + 1) else 0) := by
      intro i; split_ifs <;> ring
    simp_rw [hmul_add]
    rw [sum_add_distrib]
    split_ifs
    · simp
    · ring
  rw [hsplit_cg] at hcg
  -- Step 2: Boundary conditions on f
  have h1_le_m0 : (1 : ℝ) ≤ mMin h k s A D := by
    have hL : (1 : ℝ) ≤ Lval h k s := by
      unfold Lval
      have hhk1 : (1 : ℝ) ≤ (h : ℝ) * (k : ℝ) := by exact_mod_cast (Nat.mul_pos hh hk)
      have hsq : Real.sqrt (s : ℝ) ≤ Real.sqrt ((h : ℝ) * (k : ℝ) * (s : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      linarith
    exact hL.trans (mMin_ge_Lval hh hk hs0 hApos hAD)
  have h1_le_m1 : (1 : ℝ) ≤ mMin h k (s + w : ℕ) A D :=
    h1_le_m0.trans (mMin_mono_S hh hk hs0 (by linarith) hApos hAD)
  have hf0 : f 0 = 0 := by
    simp only [f, FareySmoothing.slice, Nat.cast_zero]
    rw [show subLen h k s A D 0 = 0 from if_pos (by linarith),
      show subLen h k (s + w : ℕ) A D 0 = 0 from if_pos (by linarith), sub_self]
  have hf1 : f 1 = 0 := by
    simp only [f, FareySmoothing.slice, Nat.cast_one]
    rw [show subLen h k s A D 1 = 0 from if_pos h1_le_m0,
      show subLen h k (s + w : ℕ) A D 1 = 0 from if_pos h1_le_m1, sub_self]
  have htop_eq : ∀ i : ℕ, X_max ≤ i → subLen h k s A D (i : ℝ) = subLen h k (s + w : ℕ) A D (i : ℝ) := by
    intro i hi
    have hiR : (X_max : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hg0A : gCurve h k s A ≤ gCurve h k (s + w : ℕ) A := by
      unfold gCurve
      have : (k : ℝ) * (s : ℝ) / A ≤ (k : ℝ) * ((s + w : ℕ) : ℝ) / A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)) hApos.le
      linarith
    have hg0D : gCurve h k s D ≤ gCurve h k (s + w : ℕ) D := by
      unfold gCurve
      have : (k : ℝ) * (s : ℝ) / D ≤ (k : ℝ) * ((s + w : ℕ) : ℝ) / D :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)) (hApos.trans_le hAD).le
      linarith
    rw [subLen_const_top hh hk hs0 hApos hAD (hg0A.trans (hX_A.le.trans hiR)) (hg0D.trans (hX_D.le.trans hiR)),
      subLen_const_top hh hk hs1pos hApos hAD (hX_A.le.trans hiR) (hX_D.le.trans hiR)]
  have hfN : f X_max = 0 := sub_eq_zero.mpr (htop_eq X_max le_rfl)
  have hfN1 : f (X_max + 1) = 0 := sub_eq_zero.mpr (htop_eq (X_max + 1) (by omega))
  -- Step 3: SublevelProfile, quadrature, variation bounds
  have hH_s : 2 * Lval h k s + 1 ≤ 4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H_val ^ 2 := by
    have := Lval_mono_S hh hk (show (s : ℝ) ≤ ((s + w : ℕ) : ℝ) by linarith)
    linarith
  have hp0 : FareySmoothing.SublevelProfile (subLen h k s A D) (mMin h k s A D) (2 * (η * H_val)) :=
    subLen_profile hh hk hs0 hApos hAD hH0 hH_s
  have hp1 : FareySmoothing.SublevelProfile (subLen h k (s + w : ℕ) A D) (mMin h k (s + w : ℕ) A D) (2 * (η * H_val)) :=
    sublevelProfile_weaken (subLen_profile hh hk hs1pos hApos hAD hH0 hH)
      (by nlinarith)
  have hm0_leX : mMin h k s A D ≤ (X_max : ℝ) :=
    (mMin_mono_S hh hk hs0 (by linarith) hApos hAD).trans
      ((mMin_le_gCurve hh hk hs1pos hApos ⟨le_rfl, hAD⟩).trans hX_A.le)
  have hm1_leX : mMin h k (s + w : ℕ) A D ≤ (X_max : ℝ) :=
    (mMin_le_gCurve hh hk hs1pos hApos ⟨le_rfl, hAD⟩).trans hX_A.le
  have hquad := FareySmoothing.quadrature hp0 hp1 ⟨by linarith, hm0_leX⟩ ⟨by linarith, hm1_leX⟩
    (htop_eq X_max le_rfl)
  have hint := integral_sliceF (s := (s : ℝ)) (w := (w : ℝ)) (X := (X_max : ℝ))
    hh hk hs0 hw0 hApos hAD (by rw [← hsw]; exact hX_A.le) (by rw [← hsw]; exact hX_D.le)
  rw [← hsw] at hint
  rw [hint] at hquad
  -- Step 4: normSum bounds
  have hinc_var : FareySmoothing.normSum X_max (FareySmoothing.step (FareySmoothing.step f)) ≤
      8 * (η * H_val) :=
    FareySmoothing.increment_variation (m₀ := fun i => subLen h k s A D (i : ℝ))
      (m₁ := fun i => subLen h k (s + w : ℕ) A D (i : ℝ)) rfl
      (hp0.increments X_max) (hp1.increments X_max)
  have hstep_var : FareySmoothing.normSum X_max (FareySmoothing.step f) ≤ 4 * (η * T_val) := by
    have hsv := slice_variation (N := X_max) (s := (s : ℝ)) (w := (w : ℝ)) hh hk hs0 hw0 hApos hAD
    rw [← hsw] at hsv
    have h1 : (if D ≤ xStar h k (s + w : ℕ) then (1 / 2 : ℝ) else 1) *
        Real.sqrt ((w : ℝ) / ((h : ℝ) * (k : ℝ))) ≤ η * T_val :=
      mul_le_mul hη_ge hT (Real.sqrt_nonneg _) hη_pos.le
    linarith
  -- Step 5: Apply weighted_sieve_lower and combine
  have hwsl := weighted_sieve_lower (N := X_max) (r := r) (Y := Y) (f := f)
    hdisj hpos_lo hpos_hi hf0 hf1 hfN hfN1
  have hf_sum_nn : 0 ≤ ∑ i ∈ range X_max, f (i + 1) := by
    apply sum_nonneg
    intro i _
    simp only [f, FareySmoothing.slice]
    have h1 : subLen h k (s + w : ℕ) A D ((i + 1 : ℕ) : ℝ) ≤ subLen h k s A D ((i + 1 : ℕ) : ℝ) := by
      rw [subLen_eq_max hh hk hs0 hApos hAD, subLen_eq_max hh hk hs1pos hApos hAD]
      split_ifs with hm1 hm0 hm0
      · rw [div_le_div_iff_of_pos_right (by exact_mod_cast hk)]
        have hxlo := max_le_max_left A (xLo_mono_S hh hk hs0 (show (s : ℝ) ≤ ((s + w : ℕ) : ℝ) by linarith) (ℓ := ((i + 1 : ℕ) : ℝ)))
        have hxhi := min_le_min_left D (xHi_anti_S hh hk hs0 (show (s : ℝ) ≤ ((s + w : ℕ) : ℝ) by linarith) (ℓ := ((i + 1 : ℕ) : ℝ)))
        linarith
      · exact absurd ((mMin_mono_S hh hk hs0 (by linarith) hApos hAD).trans hm1) hm0
      · exact div_nonneg (sub_nonneg.mpr (subLen_ge_zero_on_Ici hh hk hs0 hApos hAD hm0)) (Nat.cast_nonneg k)
      · exact le_rfl
    linarith
  have hα_mul : α * (∑ i ∈ range X_max, f (i + 1)) ≤
      (768 / 1225 - (3 / 4 : ℝ) * (∑ pr ∈ primesLo ∪ primesHi, 1 / (pr : ℝ) ^ 2) - (r : ℝ) / (Y : ℝ)) *
        (∑ i ∈ range X_max, f (i + 1)) :=
    mul_le_mul_of_nonneg_right hα hf_sum_nn
  have hquad_mul : α * ((w : ℝ) * Real.log (D / A) - 885 / 1000 * (η * H_val)) ≤
      α * (∑ i ∈ range X_max, f (i + 1)) :=
    mul_le_mul_of_nonneg_left hquad hα0
  have hH_err : (187 / 700 + (primesLo.card : ℝ) / 12) *
      FareySmoothing.normSum X_max (FareySmoothing.step (FareySmoothing.step f)) ≤
      (187 / 700 + (primesLo.card : ℝ) / 12) * (8 * (η * H_val)) :=
    mul_le_mul_of_nonneg_left hinc_var
      (add_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
  have hT_err : (∑ pr ∈ primesHi, 1 / (2 * (pr : ℝ))) *
      FareySmoothing.normSum X_max (FareySmoothing.step f) ≤
      (∑ pr ∈ primesHi, 1 / (2 * (pr : ℝ))) * (4 * (η * T_val)) :=
    mul_le_mul_of_nonneg_left hstep_var
      (sum_nonneg fun pr _ => div_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg pr)))
  have hsum_hi_eq : (∑ pr ∈ primesHi, 1 / (2 * (pr : ℝ))) * (4 * (η * T_val)) =
      η * (2 * (∑ pr ∈ primesHi, 1 / (pr : ℝ)) * T_val) := by
    have : ∑ pr ∈ primesHi, 1 / (2 * (pr : ℝ)) = (1 / 2) * ∑ pr ∈ primesHi, 1 / (pr : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun pr _ => by ring
    rw [this]; ring
  have hconst_le : α * (885 / 1000) + 187 / 700 * 8 ≤ 2692 / 1000 := by linarith only [hα_hi]
  have hH_comb : α * (885 / 1000 * (η * H_val)) + (187 / 700 + (primesLo.card : ℝ) / 12) * (8 * (η * H_val)) ≤
      η * ((2692 / 1000 + 2 * (primesLo.card : ℝ) / 3) * H_val) := by
    have hnn : 0 ≤ η * H_val := mul_nonneg hη_pos.le hH0
    have := mul_le_mul_of_nonneg_right hconst_le hnn
    linarith only [this]
  have hq_exp : α * ((w : ℝ) * Real.log (D / A) - 885 / 1000 * (η * H_val)) =
      α * (w : ℝ) * Real.log (D / A) - α * (885 / 1000 * (η * H_val)) := by ring
  have hcg' : (∑ i ∈ range X_max, sieveWeight (primesLo ∪ primesHi) r Y (i + 1) * f (i + 1)) -
      EpL - EpR ≤ ((chartSet n s w A D).card : ℝ) := by
    change (∑ i ∈ range X_max, sieveWeight (primesLo ∪ primesHi) r Y (i + 1) * f (i + 1)) - _ - _ ≤ _ at hcg
    linarith only [hcg, hEpL, hEpR]
  have hmain1 : α * (w : ℝ) * Real.log (D / A) - α * (885 / 1000 * (η * H_val)) -
      ((187 / 700 + (primesLo.card : ℝ) / 12) * (8 * (η * H_val)) +
        η * (2 * (∑ pr ∈ primesHi, 1 / (pr : ℝ)) * T_val)) ≤
      ∑ i ∈ range X_max, sieveWeight (primesLo ∪ primesHi) r Y (i + 1) * f (i + 1) := by
    linarith only [hwsl, hα_mul, hquad_mul, hq_exp, hH_err, hT_err, hsum_hi_eq]
  linarith only [hcg', hmain1, hH_comb]

/-! ## Section 2: Endpoint geometry and sieve-error interval bounds -/

lemma side_X_bound {n s w h k : ℕ} {a : ℝ}
    (hn : 160000 < n) (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hwn : w ≤ n) (ha : 0 < a) :
    gCurve h k (s + w : ℕ) (a * Real.sqrt (s : ℝ)) ≤
      (5515 / 10000 : ℝ) * (n : ℝ) * ((h : ℝ) * a + (k : ℝ) / a) +
        (k : ℝ) / ((551 / 1000 : ℝ) * a) := by
  obtain ⟨hR1, hR2⟩ := R_bounds hn hs1 hs2
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set R : ℝ := Real.sqrt (s : ℝ)
  have hR_pos : (0 : ℝ) < R := by linarith
  have hwR : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn
  have hs_eq : (s : ℝ) = R ^ 2 := (Real.sq_sqrt (by
    have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    nlinarith)).symm
  have hsw : ((s + w : ℕ) : ℝ) = (s : ℝ) + (w : ℝ) := Nat.cast_add s w
  unfold gCurve
  rw [hsw]
  have hdecomp : (h : ℝ) * (a * R) + (k : ℝ) * ((s : ℝ) + (w : ℝ)) / (a * R) =
      R * ((h : ℝ) * a + (k : ℝ) / a) + (k : ℝ) * ((w : ℝ) / R) / a := by
    rw [hs_eq]
    field_simp [ha.ne', hR_pos.ne']
    ring
  rw [hdecomp]
  have h1 : R * ((h : ℝ) * a + (k : ℝ) / a) ≤
      (5515 / 10000 : ℝ) * (n : ℝ) * ((h : ℝ) * a + (k : ℝ) / a) :=
    mul_le_mul_of_nonneg_right hR2.le (by positivity)
  have h2 : (w : ℝ) / R ≤ 1000 / 551 := by
    rw [div_le_iff₀ hR_pos]
    linarith
  have h3 : (k : ℝ) * ((w : ℝ) / R) / a ≤ (k : ℝ) / ((551 / 1000 : ℝ) * a) := by
    have h4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)) ha.le
    have heq : (k : ℝ) * (1000 / 551 : ℝ) / a = (k : ℝ) / ((551 / 1000 : ℝ) * a) := by
      field_simp [ha.ne']
    linarith
  linarith

lemma left_ep_len_bound {n s w h k : ℕ} {a c : ℝ}
    (hn : 160000 < n) (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hh : 0 < h) (hk : 0 < k) (ha : 0 < a) (hac : a ≤ c) :
    gCurve h k (s + w : ℕ) (a * Real.sqrt (s : ℝ)) -
        mMin h k (s : ℕ) (a * Real.sqrt (s : ℝ)) (c * Real.sqrt (s : ℝ)) ≤
      (5515 / 10000 : ℝ) * (n : ℝ) * ((h : ℝ) * a + (k : ℝ) / a - 2 * Real.sqrt ((h : ℝ) * (k : ℝ))) +
        (k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * a) := by
  obtain ⟨hR1, hR2⟩ := R_bounds hn hs1 hs2
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set R : ℝ := Real.sqrt (s : ℝ)
  have hR_pos : (0 : ℝ) < R := by linarith
  have hs0 : (0 : ℝ) < (s : ℝ) := by
    have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    nlinarith
  have hApos : 0 < a * R := mul_pos ha hR_pos
  have hAD : a * R ≤ c * R := mul_le_mul_of_nonneg_right hac hR_pos.le
  have hm_ge := mMin_ge_Lval hh hk hs0 hApos hAD
  have hL_eq : Lval h k s = 2 * Real.sqrt ((h : ℝ) * (k : ℝ)) * R := by
    unfold Lval; rw [Real.sqrt_mul (by positivity)]; ring
  have hs_eq : (s : ℝ) = R ^ 2 := (Real.sq_sqrt hs0.le).symm
  have hsw : ((s + w : ℕ) : ℝ) = (s : ℝ) + (w : ℝ) := Nat.cast_add s w
  have hg_eq : gCurve h k (s + w : ℕ) (a * R) - Lval h k s =
      R * ((h : ℝ) * a + (k : ℝ) / a - 2 * Real.sqrt ((h : ℝ) * (k : ℝ))) +
        (k : ℝ) * (w : ℝ) / (a * R) := by
    unfold gCurve
    rw [hsw, hL_eq, hs_eq]
    field_simp [ha.ne', hR_pos.ne']
    ring
  have hG_nn : 0 ≤ (h : ℝ) * a + (k : ℝ) / a - 2 * Real.sqrt ((h : ℝ) * (k : ℝ)) := by
    have hsq : (2 * Real.sqrt ((h : ℝ) * (k : ℝ))) ^ 2 ≤ ((h : ℝ) * a + (k : ℝ) / a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : ((h : ℝ) * a + (k : ℝ) / a) ^ 2 - 4 * ((h : ℝ) * (k : ℝ)) =
          ((h : ℝ) * a - (k : ℝ) / a) ^ 2 := by field_simp [ha.ne']; ring
      nlinarith [sq_nonneg ((h : ℝ) * a - (k : ℝ) / a)]
    nlinarith [show 0 ≤ (h : ℝ) * a + (k : ℝ) / a by positivity, Real.sqrt_nonneg ((h : ℝ) * (k : ℝ))]
  have h1 : Real.sqrt (s : ℝ) * ((h : ℝ) * a + (k : ℝ) / a - 2 * Real.sqrt ((h : ℝ) * (k : ℝ))) ≤
      (5515 / 10000 : ℝ) * (n : ℝ) * ((h : ℝ) * a + (k : ℝ) / a - 2 * Real.sqrt ((h : ℝ) * (k : ℝ))) :=
    mul_le_mul_of_nonneg_right hR2.le hG_nn
  have h2 : (k : ℝ) * (w : ℝ) / (a * Real.sqrt (s : ℝ)) ≤
      (k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * a) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  linarith

lemma right_ep_len_bound {n s w h k : ℕ} {a c : ℝ}
    (hn : 160000 < n) (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hh : 0 < h) (hk : 0 < k) (ha : 0 < a) (hac : a ≤ c)
    (hgt : ¬ c * Real.sqrt (s : ℝ) ≤ xStar h k (s + w : ℕ)) :
    gCurve h k (s + w : ℕ) (c * Real.sqrt (s : ℝ)) -
        mMin h k (s + w : ℕ) (a * Real.sqrt (s : ℝ)) (c * Real.sqrt (s : ℝ)) ≤
      (5515 / 10000 : ℝ) * (n : ℝ) * ((h : ℝ) * c + (k : ℝ) / c - 2 * Real.sqrt ((h : ℝ) * (k : ℝ))) := by
  obtain ⟨hR1, hR2⟩ := R_bounds hn hs1 hs2
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hR_pos : (0 : ℝ) < Real.sqrt (s : ℝ) := by linarith
  have hs0 : (0 : ℝ) < (s : ℝ) := by
    have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    nlinarith
  have hsw : ((s + w : ℕ) : ℝ) = (s : ℝ) + (w : ℝ) := Nat.cast_add s w
  have hs1pos : (0 : ℝ) < ((s + w : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) w]
  have hc : 0 < c := ha.trans_le hac
  set D : ℝ := c * Real.sqrt (s : ℝ)
  have hDpos : 0 < D := mul_pos hc hR_pos
  have hApos : 0 < a * Real.sqrt (s : ℝ) := mul_pos ha hR_pos
  have hAD : a * Real.sqrt (s : ℝ) ≤ D := mul_le_mul_of_nonneg_right hac hR_pos.le
  have hm_ge := mMin_ge_Lval hh hk hs1pos hApos hAD
  push Not at hgt
  set R₁ : ℝ := Real.sqrt ((s + w : ℕ) : ℝ)
  have hR_le_R1 : Real.sqrt (s : ℝ) ≤ R₁ := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) w])
  have hR1_sq : R₁ ^ 2 = ((s + w : ℕ) : ℝ) := Real.sq_sqrt hs1pos.le
  have hR_sq : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt hs0.le
  have h_hD_gt : Real.sqrt ((h : ℝ) * (k : ℝ)) * R₁ < (h : ℝ) * D := by
    have hmul : (h : ℝ) * xStar h k (s + w : ℕ) < (h : ℝ) * D := mul_lt_mul_of_pos_left hgt hhR
    have hxeq : (h : ℝ) * xStar h k (s + w : ℕ) = Real.sqrt ((h : ℝ) * (k : ℝ)) * R₁ := by
      unfold xStar
      calc (h : ℝ) * Real.sqrt ((k : ℝ) * ((s + w : ℕ) : ℝ) / (h : ℝ))
          = Real.sqrt ((h : ℝ) ^ 2) * Real.sqrt ((k : ℝ) * ((s + w : ℕ) : ℝ) / (h : ℝ)) := by
              rw [Real.sqrt_sq hhR.le]
        _ = Real.sqrt ((h : ℝ) ^ 2 * ((k : ℝ) * ((s + w : ℕ) : ℝ) / (h : ℝ))) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((h : ℝ) * (k : ℝ) * ((s + w : ℕ) : ℝ)) := by congr 1; field_simp
        _ = Real.sqrt ((h : ℝ) * (k : ℝ)) * R₁ := Real.sqrt_mul (by positivity) _
    linarith
  have hsq1 : gCurve h k (s + w : ℕ) D - Lval h k (s + w : ℕ) =
      ((h : ℝ) * D - Real.sqrt ((h : ℝ) * (k : ℝ)) * R₁) ^ 2 / ((h : ℝ) * D) := by
    unfold gCurve Lval
    rw [Real.sqrt_mul (by positivity)]
    have h1 : (Real.sqrt ((h : ℝ) * (k : ℝ)) * R₁) ^ 2 = (h : ℝ) * (k : ℝ) * ((s + w : ℕ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hR1_sq]
    have h2 : ((h : ℝ) * D - Real.sqrt ((h : ℝ) * (k : ℝ)) * R₁) ^ 2 =
        ((h : ℝ) * D) ^ 2 - 2 * ((h : ℝ) * D) * (Real.sqrt ((h : ℝ) * (k : ℝ)) * R₁) +
          (Real.sqrt ((h : ℝ) * (k : ℝ)) * R₁) ^ 2 := by ring
    rw [h2, h1]
    field_simp [hhR.ne', hDpos.ne']
    ring
  have hsq0 : Real.sqrt (s : ℝ) * ((h : ℝ) * c + (k : ℝ) / c - 2 * Real.sqrt ((h : ℝ) * (k : ℝ))) =
      ((h : ℝ) * D - Real.sqrt ((h : ℝ) * (k : ℝ)) * Real.sqrt (s : ℝ)) ^ 2 / ((h : ℝ) * D) := by
    set R : ℝ := Real.sqrt (s : ℝ)
    have h1 : (Real.sqrt ((h : ℝ) * (k : ℝ)) * R) ^ 2 = (h : ℝ) * (k : ℝ) * R ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : ((h : ℝ) * D - Real.sqrt ((h : ℝ) * (k : ℝ)) * R) ^ 2 =
        ((h : ℝ) * D) ^ 2 - 2 * ((h : ℝ) * D) * (Real.sqrt ((h : ℝ) * (k : ℝ)) * R) +
          (Real.sqrt ((h : ℝ) * (k : ℝ)) * R) ^ 2 := by ring
    rw [h2, h1]
    dsimp only [D]
    field_simp [hhR.ne', hc.ne', hR_pos.ne']
    ring
  have hcomp : ((h : ℝ) * D - Real.sqrt ((h : ℝ) * (k : ℝ)) * R₁) ^ 2 / ((h : ℝ) * D) ≤
      ((h : ℝ) * D - Real.sqrt ((h : ℝ) * (k : ℝ)) * Real.sqrt (s : ℝ)) ^ 2 / ((h : ℝ) * D) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hdiff : (h : ℝ) * D - Real.sqrt ((h : ℝ) * (k : ℝ)) * R₁ ≤
        (h : ℝ) * D - Real.sqrt ((h : ℝ) * (k : ℝ)) * Real.sqrt (s : ℝ) := by
      have := mul_le_mul_of_nonneg_left hR_le_R1 (Real.sqrt_nonneg ((h : ℝ) * (k : ℝ)))
      linarith
    exact pow_le_pow_left₀ (by linarith) hdiff 2
  have hG_nn : 0 ≤ (h : ℝ) * c + (k : ℝ) / c - 2 * Real.sqrt ((h : ℝ) * (k : ℝ)) := by
    have : 0 ≤ ((h : ℝ) * D - Real.sqrt ((h : ℝ) * (k : ℝ)) * Real.sqrt (s : ℝ)) ^ 2 / ((h : ℝ) * D) :=
      div_nonneg (sq_nonneg _) (by positivity)
    nlinarith [hsq0, hR_pos]
  have h1 : Real.sqrt (s : ℝ) * ((h : ℝ) * c + (k : ℝ) / c - 2 * Real.sqrt ((h : ℝ) * (k : ℝ))) ≤
      (5515 / 10000 : ℝ) * (n : ℝ) * ((h : ℝ) * c + (k : ℝ) / c - 2 * Real.sqrt ((h : ℝ) * (k : ℝ))) :=
    mul_le_mul_of_nonneg_right hR2.le hG_nn
  linarith

lemma sieveErr_interval_bound {X : ℕ} {u v X_hi lnX_eff lnX_g : ℝ} {r : MRow}
    (hr : r ∈ mTable) (huv : u ≤ v) (hvX : v ≤ X_hi)
    (heff0 : 0 ≤ lnX_eff) (heff : Real.log X_hi - 1842 / 1000 ≤ lnX_eff)
    (hg0 : 0 ≤ lnX_g) (hg : Real.log X_hi - 1842 / 1000 + 940 / 100 ≤ lnX_g) :
    ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then sieveErr (i + 1) else 0) ≤
      (4946 / 3675 + lnX_eff / ((r.lnM_lo_S : ℝ) / 10 ^ 6) + (r.s_inv_S : ℝ) / 10 ^ 6) * (v - u) +
        (106 / 35 + lnX_g / ((r.lnM_lo_S : ℝ) / 10 ^ 6) + (r.s_one_S : ℝ) / 10 ^ 6) := by
  have hsplit : ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then sieveErr (i + 1) else 0) =
      (∑ i ∈ range X, if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then E210 (i + 1) else 0) +
      ∑ i ∈ range X, if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then (omegaGt7 (i + 1) : ℝ) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold sieveErr; split_ifs <;> ring
  rw [hsplit]
  have h1 := E210_interval_sum (X := X) huv
  have h2 := lagrange_of_mTable (X := X) hr huv hvX heff0 heff hg0 hg
  linarith

/-! ## Section 3: Pure-Nat partition & range certificate checkers -/

structure ChartRec where
  a_int : ℕ
  c_int : ℕ
  h : ℕ
  k : ℕ
  s_hk : ℕ
  q_hk : ℕ
  deriving DecidableEq

def checkChartGeom (ch : ChartRec) : Bool :=
  decide (552000000 ≤ ch.a_int) &&
  decide (ch.a_int < ch.c_int) &&
  decide (ch.c_int ≤ 10 ^ 9) &&
  decide (0 < ch.h) &&
  decide (0 < ch.k) &&
  decide (Nat.Coprime ch.h ch.k) &&
  decide (0 < ch.s_hk) &&
  decide (ch.s_hk ^ 2 ≤ ch.h * ch.k * 10 ^ 24) &&
  decide (0 < ch.q_hk) &&
  decide (ch.q_hk ^ 4 ≤ (ch.h * ch.k) ^ 3 * 10 ^ 48)

def checkContig : List ChartRec → Bool
  | [] => false
  | [ch] => decide (ch.a_int = 552000000)
  | ch₁ :: ch₂ :: tl => decide (ch₁.a_int = ch₂.c_int) && checkContig (ch₂ :: tl)

def checkPartition (L : List ChartRec) : Bool :=
  match L with
  | [] => false
  | ch₀ :: _ =>
    decide (ch₀.c_int = 10 ^ 9) &&
    L.all checkChartGeom &&
    checkContig L

/-- Fast `e` with `X * 10^e ≤ 11^e`, stepping by `10` then `1`. -/
def ceilLog11Coarse (X : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ)
  | 0, e, p11, p10 => (e, p11, p10)
  | fuel + 1, e, p11, p10 =>
    if X * p10 ≤ p11 then (e, p11, p10)
    else ceilLog11Coarse X fuel (e + 10) (p11 * 25937424601) (p10 * 10000000000)

def ceilLog11Fine (X : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, e, _, _ => e
  | fuel + 1, e, p11, p10 =>
    if X * p10 ≤ p11 then e
    else ceilLog11Fine X fuel (e + 1) (p11 * 11) (p10 * 10)

def ceilLog11 (X : ℕ) : ℕ :=
  let (e0, p11, p10) := ceilLog11Coarse X 45 0 1 1
  if e0 = 0 then 0
  else
    let e_prev := e0 - 10
    let p11_prev := p11 / 25937424601
    let p10_prev := p10 / 10000000000
    ceilLog11Fine X 10 e_prev p11_prev p10_prev

private lemma ceilLog11Coarse_spec (X : ℕ) : ∀ fuel e p11 p10,
    p11 = 11 ^ e → p10 = 10 ^ e →
    let res := ceilLog11Coarse X fuel e p11 p10
    res.2.1 = 11 ^ res.1 ∧ res.2.2 = 10 ^ res.1 ∧
      (X * 10 ^ (e + 10 * fuel) ≤ 11 ^ (e + 10 * fuel) → X * res.2.2 ≤ res.2.1) ∧
      (e ≤ res.1 ∧ (res.1 = e ∨ 10 ≤ res.1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e p11 p10 h1 h2
    simp only [ceilLog11Coarse, mul_zero, add_zero]
    exact ⟨h1, h2, fun h => by rwa [h1, h2], le_rfl, Or.inl trivial⟩
  | succ fuel ih =>
    intro e p11 p10 h1 h2
    unfold ceilLog11Coarse
    split_ifs with hle
    · exact ⟨h1, h2, fun _ => hle, le_rfl, Or.inl rfl⟩
    · have h11 : p11 * 25937424601 = 11 ^ (e + 10) := by
        rw [h1, pow_add]; norm_num
      have h10 : p10 * 10000000000 = 10 ^ (e + 10) := by
        rw [h2, pow_add]; norm_num
      have hrec := ih (e + 10) (p11 * 25937424601) (p10 * 10000000000) h11 h10
      refine ⟨hrec.1, hrec.2.1, ?_, by omega, Or.inr (by omega)⟩
      intro hbound
      apply hrec.2.2.1
      rwa [show e + 10 + 10 * fuel = e + 10 * (fuel + 1) by omega]

private lemma ceilLog11Fine_spec (X : ℕ) : ∀ fuel e p11 p10,
    p11 = 11 ^ e → p10 = 10 ^ e →
    X * 10 ^ (e + fuel) ≤ 11 ^ (e + fuel) →
    X * 10 ^ (ceilLog11Fine X fuel e p11 p10) ≤ 11 ^ (ceilLog11Fine X fuel e p11 p10) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e p11 p10 _ _ hbound
    simpa [ceilLog11Fine] using hbound
  | succ fuel ih =>
    intro e p11 p10 h1 h2 hbound
    unfold ceilLog11Fine
    split_ifs with hle
    · rwa [h1, h2] at hle
    · refine ih (e + 1) (p11 * 11) (p10 * 10) (by rw [h1, pow_succ]) (by rw [h2, pow_succ]) ?_
      rwa [show e + 1 + fuel = e + (fuel + 1) by omega]

lemma ceilLog11_spec {X : ℕ} (hX : X * 10 ^ 450 ≤ 11 ^ 450) :
    X * 10 ^ (ceilLog11 X) ≤ 11 ^ (ceilLog11 X) := by
  unfold ceilLog11
  have hc := ceilLog11Coarse_spec X 45 0 1 1 rfl rfl
  rcases hres : ceilLog11Coarse X 45 0 1 1 with ⟨e0, p11, p10⟩
  rw [hres] at hc
  dsimp only at hc ⊢
  obtain ⟨hp11, hp10, hle0, _, hcase⟩ := hc
  have hbound0 : X * p10 ≤ p11 := hle0 (by rw [show 0 + 45 * 10 = 450 by rfl]; exact hX)
  split_ifs with he0
  · subst he0
    simpa [hp11, hp10] using hbound0
  · have hge10 : 10 ≤ e0 := by rcases hcase with h | h; exact absurd h he0; exact h
    have hp11_prev : p11 / 25937424601 = 11 ^ (e0 - 10) := by
      have : p11 = 11 ^ (e0 - 10) * 25937424601 := by
        rw [hp11, show 25937424601 = 11 ^ 10 by norm_num, ← pow_add, Nat.sub_add_cancel hge10]
      rw [this, Nat.mul_div_cancel _ (by norm_num)]
    have hp10_prev : p10 / 10000000000 = 10 ^ (e0 - 10) := by
      have : p10 = 10 ^ (e0 - 10) * 10000000000 := by
        rw [hp10, show 10000000000 = 10 ^ 10 by norm_num, ← pow_add, Nat.sub_add_cancel hge10]
      rw [this, Nat.mul_div_cancel _ (by norm_num)]
    refine ceilLog11Fine_spec X 10 (e0 - 10) _ _ hp11_prev hp10_prev ?_
    rw [Nat.sub_add_cancel hge10]
    rwa [hp11, hp10] at hbound0

def sideXCeil (U t_int h k : ℕ) : ℕ :=
  cdiv (5515 * U * (h * t_int * t_int + k * 10 ^ 18)) (10 ^ 13 * t_int) +
    cdiv (1000 * k * 10 ^ 9) (551 * t_int)

def epCostForRow (eX J_12 inv_w_12 : ℕ) (r : MRow) : ℕ :=
  let lnX_eff_6 := max (10 ^ 6) (eX * 95311 - 1842000)
  let lnX_g_6 := max (10 ^ 6) (eX * 95311 + 7558000)
  let C_6 := 1345851 + cdiv (lnX_eff_6 * 10 ^ 6) r.lnM_lo_S + r.s_inv_S
  let G_6 := 3028572 + cdiv (lnX_g_6 * 10 ^ 6) r.lnM_lo_S + r.s_one_S
  cdiv (C_6 * J_12) (10 ^ 9) + cdiv (G_6 * inv_w_12) (10 ^ 9)

def bestEpCost (eX J_12 inv_w_12 : ℕ) : ℕ :=
  match mTable with
  | [] => 0
  | r₀ :: tl => tl.foldl (fun acc r => min acc (epCostForRow eX J_12 inv_w_12 r))
      (epCostForRow eX J_12 inv_w_12 r₀)

def quadCostForSplit (eta_num eta_den H_i_12 T_i_12 : ℕ) (sp : YSplit) : ℕ :=
  let num_H := (2692 * 3 + 2000 * sp.cnt_lo) * H_i_12
  cdiv (eta_num * num_H) (eta_den * 3000000) +
    cdiv (eta_num * 2 * sp.sum_inv_hi_6 * T_i_12) (eta_den * 10 ^ 9)

def bestQuadCost (splits : List YSplit) (eta_num eta_den H_i_12 T_i_12 : ℕ) : ℕ :=
  match splits with
  | [] => 10 ^ 30
  | sp₀ :: tl => tl.foldl (fun acc sp => min acc (quadCostForSplit eta_num eta_den H_i_12 T_i_12 sp))
      (quadCostForSplit eta_num eta_den H_i_12 T_i_12 sp₀)

def chartCostS (N U H_coef_S T_coef_S inv_rho_S inv_w_12 : ℕ) (splits : List YSplit) (ch : ChartRec) : ℕ :=
  let eta_num := if ch.h = 1 && ch.k = 1 then 1 else 1
  let eta_den := if ch.h = 1 && ch.k = 1 then 2 else 1
  let H_i_12 := cdiv (H_coef_S * 10 ^ 15) ch.q_hk
  let T_i_12 := cdiv (T_coef_S * 10 ^ 15) ch.s_hk
  let q_cost := bestQuadCost splits eta_num eta_den H_i_12 T_i_12
  let Ga_12 := ch.h * ch.a_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.a_int - 2 * ch.s_hk
  let Ja_12 := cdiv (5515 * inv_rho_S * Ga_12) (10 ^ 10) + cdiv (ch.k * 10 ^ 24) (551 * N * ch.a_int)
  let eX_a := ceilLog11 (sideXCeil U ch.a_int ch.h ch.k)
  let ep_l := bestEpCost eX_a Ja_12 inv_w_12
  let ep_r :=
    if ch.h = 1 && ch.k = 1 then 0
    else
      let Gc_12 := ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk
      let Jc_12 := cdiv (5515 * inv_rho_S * Gc_12) (10 ^ 10)
      let eX_c := ceilLog11 (sideXCeil U ch.c_int ch.h ch.k)
      bestEpCost eX_c Jc_12 inv_w_12
  q_cost + ep_l + ep_r

def checkRangeCert (N U X_max rY alpha_S H_coef_S T_coef_S inv_rho_S inv_w_12 : ℕ)
    (yrow : YRow) (L : List ChartRec) : Bool :=
  let tot_cost_S := L.foldl (fun acc ch => acc + chartCostS N U H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.splits ch) 0
  let area_S := (alpha_S * 594207) / 10 ^ 6
  decide (160000 < N) &&
  decide (N ≤ U) &&
  decide (0 < yrow.Y) &&
  decide (yrow.splits ≠ []) &&
  decide (X_max * 10 ^ 450 ≤ 11 ^ 450) &&
  L.all (fun ch => decide (sideXCeil U ch.a_int ch.h ch.k < X_max) &&
    decide (sideXCeil U ch.c_int ch.h ch.k < X_max)) &&
  decide (alpha_S * 1225 ≤ 768 * 10 ^ 9) &&
  decide (alpha_S * (4 * 1225 * yrow.Y) + 3 * 1225 * yrow.Y * yrow.sum_inv_sq_9 + 4 * 1225 * rY * 10 ^ 9 ≤
    4 * 768 * yrow.Y * 10 ^ 9) &&
  decide (tot_cost_S + 198000000 ≤ area_S)

private lemma foldl_min_exists {α : Type*} (f : α → ℕ) :
    ∀ (L : List α) (a : α), ∃ x ∈ a :: L,
      L.foldl (fun acc y => min acc (f y)) (f a) = f x := by
  intro L
  induction L with
  | nil => intro a; exact ⟨a, List.mem_cons_self, rfl⟩
  | cons b tl ih =>
    intro a
    simp only [List.foldl_cons]
    by_cases h : f a ≤ f b
    · rw [min_eq_left h]
      obtain ⟨x, hx, heq⟩ := ih a
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact ⟨x, List.mem_cons_self, heq⟩
      · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxtl), heq⟩
    · rw [min_eq_right (Nat.le_of_not_ge h)]
      obtain ⟨x, hx, heq⟩ := ih b
      exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩

private lemma bestEpCost_exists (eX J_12 inv_w_12 : ℕ) :
    ∃ r ∈ mTable, epCostForRow eX J_12 inv_w_12 r = bestEpCost eX J_12 inv_w_12 := by
  unfold bestEpCost
  cases hm : mTable with
  | nil => simp [mTable] at hm
  | cons r₀ tl =>
    obtain ⟨r, hr, heq⟩ := foldl_min_exists (epCostForRow eX J_12 inv_w_12) tl r₀
    exact ⟨r, hr, heq.symm⟩

private lemma bestQuadCost_exists {splits : List YSplit} (hne : splits ≠ [])
    (eta_num eta_den H_i_12 T_i_12 : ℕ) :
    ∃ sp ∈ splits, quadCostForSplit eta_num eta_den H_i_12 T_i_12 sp =
      bestQuadCost splits eta_num eta_den H_i_12 T_i_12 := by
  unfold bestQuadCost
  cases splits with
  | nil => contradiction
  | cons sp₀ tl =>
    obtain ⟨sp, hsp, heq⟩ := foldl_min_exists (quadCostForSplit eta_num eta_den H_i_12 T_i_12) tl sp₀
    exact ⟨sp, hsp, heq.symm⟩

private lemma checkContig_props : ∀ (L : List ChartRec), checkContig L = true →
    L.all checkChartGeom = true →
    (∀ ch ∈ L, ch.a_int < ch.c_int) →
    (L.map (fun ch => ((ch.a_int : ℝ) / 10 ^ 9, (ch.c_int : ℝ) / 10 ^ 9))).Pairwise (fun I J => J.2 ≤ I.1) ∧
    (L.map (fun ch => Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)))).sum =
      match L with
      | [] => 0
      | ch₀ :: _ => Real.log (((ch₀.c_int : ℝ) / 10 ^ 9) / (552000000 / 10 ^ 9 : ℝ)) := by
  intro L
  induction L with
  | nil => intro hc; simp [checkContig] at hc
  | cons ch₁ tl ih =>
    cases tl with
    | nil =>
      intro hc _ _
      simp only [checkContig, decide_eq_true_eq] at hc
      simp [hc]
    | cons ch₂ tl' =>
      intro hc hgeom hlt
      simp only [checkContig, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hgeom_tl : (ch₂ :: tl').all checkChartGeom = true := by
        rw [List.all_cons, Bool.and_eq_true] at hgeom; exact hgeom.2
      obtain ⟨hpw_tl, hsum_tl⟩ := ih hc.2 hgeom_tl (fun ch hch => hlt ch (List.mem_cons_of_mem _ hch))
      have hch1_pos : (0 : ℝ) < (ch₁.a_int : ℝ) / 10 ^ 9 := by
        have hg := (List.all_eq_true.mp hgeom ch₁ List.mem_cons_self)
        unfold checkChartGeom at hg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        have : 0 < ch₁.a_int := by omega
        positivity
      have hch1_cpos : (0 : ℝ) < (ch₁.c_int : ℝ) / 10 ^ 9 := by
        have := hlt ch₁ List.mem_cons_self
        have : (ch₁.a_int : ℝ) < (ch₁.c_int : ℝ) := by exact_mod_cast this
        linarith
      -- Show all subsequent c_int ≤ ch₁.a_int
      have hall_le : ∀ ch ∈ ch₂ :: tl', ch.c_int ≤ ch₁.a_int := by
        have hmono : ∀ (rest : List ChartRec) (c₀ : ChartRec),
            checkContig (c₀ :: rest) = true → (∀ c ∈ c₀ :: rest, c.a_int < c.c_int) →
            ∀ c ∈ c₀ :: rest, c.c_int ≤ c₀.c_int := by
          intro rest
          induction rest with
          | nil =>
            intro c₀ _ _ c hc
            rw [List.mem_singleton] at hc; subst hc; exact le_rfl
          | cons m₂ rest' ihm =>
            intro c₀ hcm hltm c hc
            rcases List.mem_cons.mp hc with rfl | hcrest
            · exact le_rfl
            · simp only [checkContig, Bool.and_eq_true, decide_eq_true_eq] at hcm
              have hle := ihm m₂ hcm.2 (fun x hx => hltm x (List.mem_cons_of_mem _ hx)) c hcrest
              have hc0 := hltm c₀ List.mem_cons_self
              omega
        intro ch hch
        have h1 := hmono tl' ch₂ hc.2 (fun c h => hlt c (List.mem_cons_of_mem _ h)) ch hch
        omega
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, hpw_tl⟩
        intro I hI
        rw [List.mem_map] at hI
        obtain ⟨ch, hch, rfl⟩ := hI
        dsimp only
        have hle := hall_le ch hch
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
      · simp only [List.map_cons, List.sum_cons] at hsum_tl ⊢
        rw [hsum_tl, ← hc.1]
        have h552 : (0 : ℝ) < 552000000 / 10 ^ 9 := by norm_num
        have ha1R : (ch₁.a_int : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (ch₁.a_int : ℝ) := by nlinarith [hch1_pos]
          exact this.ne'
        rw [← Real.log_mul (div_pos hch1_cpos hch1_pos).ne' (div_pos hch1_pos h552).ne']
        congr 1
        field_simp [ha1R, h552.ne']

private lemma foldl_add_list {α : Type*} (L : List α) (f : α → ℕ) (init : ℕ) :
    L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma sideXCeil_ge {n s w U t_int h k : ℕ}
    (hn : 160000 < n) (hnU : n ≤ U) (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hwn : w ≤ n) (ht : 0 < t_int) :
    gCurve h k (s + w : ℕ) (((t_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ)) ≤
      (sideXCeil U t_int h k : ℝ) := by
  have ha : (0 : ℝ) < (t_int : ℝ) / 10 ^ 9 := by positivity
  have h1 := side_X_bound (h := h) (k := k) hn hs1 hs2 hwn ha
  have hnUR : (n : ℝ) ≤ (U : ℝ) := by exact_mod_cast hnU
  have h2 : (5515 / 10000 : ℝ) * (n : ℝ) * ((h : ℝ) * ((t_int : ℝ) / 10 ^ 9) + (k : ℝ) / ((t_int : ℝ) / 10 ^ 9)) ≤
      (5515 / 10000 : ℝ) * (U : ℝ) * ((h : ℝ) * ((t_int : ℝ) / 10 ^ 9) + (k : ℝ) / ((t_int : ℝ) / 10 ^ 9)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnUR (by norm_num)) (by positivity)
  have htR : (0 : ℝ) < (t_int : ℝ) := by exact_mod_cast ht
  have hcd1 := div_le_cdiv (a := 5515 * U * (h * t_int * t_int + k * 10 ^ 18)) (b := 10 ^ 13 * t_int)
    (Nat.mul_pos (by positivity) ht)
  have hcd2 := div_le_cdiv (a := 1000 * k * 10 ^ 9) (b := 551 * t_int) (Nat.mul_pos (by norm_num) ht)
  have heq1 : (5515 / 10000 : ℝ) * (U : ℝ) * ((h : ℝ) * ((t_int : ℝ) / 10 ^ 9) + (k : ℝ) / ((t_int : ℝ) / 10 ^ 9)) =
      ((5515 * U * (h * t_int * t_int + k * 10 ^ 18) : ℕ) : ℝ) / ((10 ^ 13 * t_int : ℕ) : ℝ) := by
    push_cast; field_simp [htR.ne']; ring
  have heq2 : (k : ℝ) / ((551 / 1000 : ℝ) * ((t_int : ℝ) / 10 ^ 9)) =
      ((1000 * k * 10 ^ 9 : ℕ) : ℝ) / ((551 * t_int : ℕ) : ℝ) := by
    push_cast; field_simp [htR.ne']; ring
  have hadd : (sideXCeil U t_int h k : ℝ) =
      (cdiv (5515 * U * (h * t_int * t_int + k * 10 ^ 18)) (10 ^ 13 * t_int) : ℝ) +
      (cdiv (1000 * k * 10 ^ 9) (551 * t_int) : ℝ) := by
    unfold sideXCeil; exact Nat.cast_add _ _
  calc gCurve h k (s + w : ℕ) (((t_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
      ≤ (5515 / 10000 : ℝ) * (n : ℝ) * ((h : ℝ) * ((t_int : ℝ) / 10 ^ 9) + (k : ℝ) / ((t_int : ℝ) / 10 ^ 9)) +
        (k : ℝ) / ((551 / 1000 : ℝ) * ((t_int : ℝ) / 10 ^ 9)) := h1
    _ ≤ (5515 / 10000 : ℝ) * (U : ℝ) * ((h : ℝ) * ((t_int : ℝ) / 10 ^ 9) + (k : ℝ) / ((t_int : ℝ) / 10 ^ 9)) +
        (k : ℝ) / ((551 / 1000 : ℝ) * ((t_int : ℝ) / 10 ^ 9)) := add_le_add h2 le_rfl
    _ = ((5515 * U * (h * t_int * t_int + k * 10 ^ 18) : ℕ) : ℝ) / ((10 ^ 13 * t_int : ℕ) : ℝ) +
        ((1000 * k * 10 ^ 9 : ℕ) : ℝ) / ((551 * t_int : ℕ) : ℝ) := by rw [heq1, heq2]
    _ ≤ (cdiv (5515 * U * (h * t_int * t_int + k * 10 ^ 18)) (10 ^ 13 * t_int) : ℝ) +
        (cdiv (1000 * k * 10 ^ 9) (551 * t_int) : ℝ) := add_le_add hcd1 hcd2
    _ = (sideXCeil U t_int h k : ℝ) := hadd.symm

private lemma div_e6_eq {a b : ℕ} (hb : 0 < b) :
    ((a : ℝ) / 10 ^ 6) / ((b : ℝ) / 10 ^ 6) = (((a * 10 ^ 6 : ℕ) : ℝ) / (b : ℝ)) / 10 ^ 6 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  push_cast; field_simp [hbR.ne']; norm_num

private lemma ep_bound_of_bestEpCost {X_max w inv_w_12 X_side eX J_12 : ℕ} {u v : ℝ}
    (hw0 : (0 : ℝ) < (w : ℝ))
    (hinv_w : (1 : ℝ) / (w : ℝ) ≤ (inv_w_12 : ℝ) / 10 ^ 12)
    (heX_pow : X_side * 10 ^ eX ≤ 11 ^ eX)
    (huv : u ≤ v) (hvX : v ≤ (X_side : ℝ))
    (hvu : v - u ≤ ((J_12 : ℝ) / 10 ^ 12) * (w : ℝ)) :
    ∑ i ∈ range X_max, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then sieveErr (i + 1) else 0) ≤
      ((bestEpCost eX J_12 inv_w_12 : ℝ) / 10 ^ 9) * (w : ℝ) := by
  obtain ⟨mr, hmr_mem, hmr_eq⟩ := bestEpCost_exists eX J_12 inv_w_12
  rw [← hmr_eq]
  by_cases hv_pos : (0 : ℝ) < (X_side : ℝ)
  · have hlogX : Real.log (X_side : ℝ) ≤ (eX : ℝ) * (95311 / 1000000 : ℝ) :=
      log_le_pow11 hv_pos (by exact_mod_cast heX_pow)
    set lnX_eff_6 : ℕ := max (10 ^ 6) (eX * 95311 - 1842000)
    set lnX_g_6 : ℕ := max (10 ^ 6) (eX * 95311 + 7558000)
    have heff_ge : Real.log (X_side : ℝ) - 1842 / 1000 ≤ (lnX_eff_6 : ℝ) / 10 ^ 6 := by
      have h1 : ((eX * 95311 - 1842000 : ℕ) : ℝ) ≤ (lnX_eff_6 : ℝ) := by
        exact_mod_cast le_max_right (10 ^ 6) (eX * 95311 - 1842000)
      have h2 : (eX : ℝ) * 95311 - 1842000 ≤ ((eX * 95311 - 1842000 : ℕ) : ℝ) := by
        by_cases hsub : 1842000 ≤ eX * 95311
        · rw [Nat.cast_sub hsub]; push_cast; exact le_rfl
        · push Not at hsub
          have : (eX : ℝ) * 95311 < 1842000 := by exact_mod_cast hsub
          have : (0 : ℝ) ≤ ((eX * 95311 - 1842000 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
      linarith
    have hg_ge : Real.log (X_side : ℝ) - 1842 / 1000 + 940 / 100 ≤ (lnX_g_6 : ℝ) / 10 ^ 6 := by
      have h1 : ((eX * 95311 + 7558000 : ℕ) : ℝ) ≤ (lnX_g_6 : ℝ) := by
        exact_mod_cast le_max_right (10 ^ 6) (eX * 95311 + 7558000)
      push_cast at h1; linarith
    have heff_nn : (0 : ℝ) ≤ (lnX_eff_6 : ℝ) / 10 ^ 6 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hg_nn : (0 : ℝ) ≤ (lnX_g_6 : ℝ) / 10 ^ 6 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hse := sieveErr_interval_bound (X := X_max) hmr_mem huv hvX heff_nn heff_ge hg_nn hg_ge
    have hmr_lnM_pos : 0 < mr.lnM_lo_S := by
      have : mr ∈ mTable := hmr_mem
      fin_cases this <;> decide
    set C_6 : ℕ := 1345851 + cdiv (lnX_eff_6 * 10 ^ 6) mr.lnM_lo_S + mr.s_inv_S
    set G_6 : ℕ := 3028572 + cdiv (lnX_g_6 * 10 ^ 6) mr.lnM_lo_S + mr.s_one_S
    have hC_ge : 4946 / 3675 + ((lnX_eff_6 : ℝ) / 10 ^ 6) / ((mr.lnM_lo_S : ℝ) / 10 ^ 6) +
        (mr.s_inv_S : ℝ) / 10 ^ 6 ≤ (C_6 : ℝ) / 10 ^ 6 := by
      have hcd := div_le_cdiv (a := lnX_eff_6 * 10 ^ 6) (b := mr.lnM_lo_S) hmr_lnM_pos
      have hdiv := div_e6_eq (a := lnX_eff_6) hmr_lnM_pos
      have hC_cast : (C_6 : ℝ) = (1345851 : ℝ) + (cdiv (lnX_eff_6 * 10 ^ 6) mr.lnM_lo_S : ℝ) + (mr.s_inv_S : ℝ) := by
        dsimp only [C_6]; push_cast; ring
      have hcd' : ((lnX_eff_6 * 10 ^ 6 : ℕ) : ℝ) / (mr.lnM_lo_S : ℝ) / 10 ^ 6 ≤
          (cdiv (lnX_eff_6 * 10 ^ 6) mr.lnM_lo_S : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd (by norm_num)
      have h106 : (10 ^ 6 : ℝ) = 1000000 := by norm_num
      rw [hdiv, hC_cast, h106]; rw [h106] at hcd'; linarith only [hcd']
    have hG_ge : 106 / 35 + ((lnX_g_6 : ℝ) / 10 ^ 6) / ((mr.lnM_lo_S : ℝ) / 10 ^ 6) +
        (mr.s_one_S : ℝ) / 10 ^ 6 ≤ (G_6 : ℝ) / 10 ^ 6 := by
      have hcd := div_le_cdiv (a := lnX_g_6 * 10 ^ 6) (b := mr.lnM_lo_S) hmr_lnM_pos
      have hdiv := div_e6_eq (a := lnX_g_6) hmr_lnM_pos
      have hG_cast : (G_6 : ℝ) = (3028572 : ℝ) + (cdiv (lnX_g_6 * 10 ^ 6) mr.lnM_lo_S : ℝ) + (mr.s_one_S : ℝ) := by
        dsimp only [G_6]; push_cast; ring
      have hcd' : ((lnX_g_6 * 10 ^ 6 : ℕ) : ℝ) / (mr.lnM_lo_S : ℝ) / 10 ^ 6 ≤
          (cdiv (lnX_g_6 * 10 ^ 6) mr.lnM_lo_S : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd (by norm_num)
      have h106 : (10 ^ 6 : ℝ) = 1000000 := by norm_num
      rw [hdiv, hG_cast, h106]; rw [h106] at hcd'; linarith only [hcd']
    have hC_nn : (0 : ℝ) ≤ (C_6 : ℝ) / 10 ^ 6 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hG_nn : (0 : ℝ) ≤ (G_6 : ℝ) / 10 ^ 6 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hterm1 : (4946 / 3675 + ((lnX_eff_6 : ℝ) / 10 ^ 6) / ((mr.lnM_lo_S : ℝ) / 10 ^ 6) +
        (mr.s_inv_S : ℝ) / 10 ^ 6) * (v - u) ≤
        ((cdiv (C_6 * J_12) (10 ^ 9) : ℝ) / 10 ^ 9) * (w : ℝ) := by
      have h1 := mul_le_mul hC_ge hvu (sub_nonneg.mpr huv) hC_nn
      have hcd := div_le_cdiv (a := C_6 * J_12) (b := 10 ^ 9) (by norm_num)
      have hrew : ((C_6 : ℝ) / 10 ^ 6) * (((J_12 : ℝ) / 10 ^ 12) * (w : ℝ)) =
          (((C_6 * J_12 : ℕ) : ℝ) / ((10 ^ 9 : ℕ) : ℝ)) / 10 ^ 9 * (w : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [hrew] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd (by norm_num)) hw0.le)
    have hterm2 : 106 / 35 + ((lnX_g_6 : ℝ) / 10 ^ 6) / ((mr.lnM_lo_S : ℝ) / 10 ^ 6) +
        (mr.s_one_S : ℝ) / 10 ^ 6 ≤
        ((cdiv (G_6 * inv_w_12) (10 ^ 9) : ℝ) / 10 ^ 9) * (w : ℝ) := by
      have h1 : (G_6 : ℝ) / 10 ^ 6 = ((G_6 : ℝ) / 10 ^ 6) * ((1 / (w : ℝ)) * (w : ℝ)) := by
        rw [one_div_mul_cancel hw0.ne', mul_one]
      have h2 : ((G_6 : ℝ) / 10 ^ 6) * ((1 / (w : ℝ)) * (w : ℝ)) ≤
          ((G_6 : ℝ) / 10 ^ 6) * (((inv_w_12 : ℝ) / 10 ^ 12) * (w : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_w hw0.le) hG_nn
      have hcd := div_le_cdiv (a := G_6 * inv_w_12) (b := 10 ^ 9) (by norm_num)
      have hrew : ((G_6 : ℝ) / 10 ^ 6) * (((inv_w_12 : ℝ) / 10 ^ 12) * (w : ℝ)) =
          (((G_6 * inv_w_12 : ℕ) : ℝ) / ((10 ^ 9 : ℕ) : ℝ)) / 10 ^ 9 * (w : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [hrew] at h2
      have h3 : (((G_6 * inv_w_12 : ℕ) : ℝ) / ((10 ^ 9 : ℕ) : ℝ)) / 10 ^ 9 * (w : ℝ) ≤
          ((cdiv (G_6 * inv_w_12) (10 ^ 9) : ℝ) / 10 ^ 9) * (w : ℝ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd (by norm_num)) hw0.le
      linarith only [hG_ge, h1, h2, h3]
    have heq_ep : epCostForRow eX J_12 inv_w_12 mr =
        cdiv (C_6 * J_12) (10 ^ 9) + cdiv (G_6 * inv_w_12) (10 ^ 9) := rfl
    rw [heq_ep, Nat.cast_add, add_div, add_mul]
    linarith only [hse, hterm1, hterm2]
  · push Not at hv_pos
    have hzero : ∑ i ∈ range X_max, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v then sieveErr (i + 1) else 0) = 0 := by
      apply sum_eq_zero; intro i _; rw [if_neg]; rintro ⟨_, h2⟩
      have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos i)
      linarith
    rw [hzero]; exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le

private lemma am_gm_gap_nonneg {h k : ℕ} {x : ℝ} (hx : 0 < x) :
    0 ≤ (h : ℝ) * x + (k : ℝ) / x - 2 * Real.sqrt ((h : ℝ) * (k : ℝ)) := by
  have hsq : (2 * Real.sqrt ((h : ℝ) * (k : ℝ))) ^ 2 ≤ ((h : ℝ) * x + (k : ℝ) / x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : ((h : ℝ) * x + (k : ℝ) / x) ^ 2 - 4 * ((h : ℝ) * (k : ℝ)) =
        ((h : ℝ) * x - (k : ℝ) / x) ^ 2 := by field_simp [hx.ne']; ring
    nlinarith [sq_nonneg ((h : ℝ) * x - (k : ℝ) / x)]
  nlinarith [show 0 ≤ (h : ℝ) * x + (k : ℝ) / x by positivity, Real.sqrt_nonneg ((h : ℝ) * (k : ℝ))]

private lemma gap_scale_le {h k t_int s_hk : ℕ} (ht : 0 < t_int)
    (hs_sq : s_hk ^ 2 ≤ h * k * 10 ^ 24) :
    (h : ℝ) * ((t_int : ℝ) / 10 ^ 9) + (k : ℝ) / ((t_int : ℝ) / 10 ^ 9) - 2 * Real.sqrt ((h : ℝ) * (k : ℝ)) ≤
      ((h * t_int * 1000 + cdiv (k * 10 ^ 21) t_int - 2 * s_hk : ℕ) : ℝ) / 10 ^ 12 := by
  have hs_le : (s_hk : ℝ) / 10 ^ 12 ≤ Real.sqrt ((h : ℝ) * (k : ℝ)) := by
    have hsq : ((s_hk : ℝ) / 10 ^ 12) ^ 2 ≤ (h : ℝ) * (k : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h1 : (s_hk : ℝ) ^ 2 ≤ ((h * k * 10 ^ 24 : ℕ) : ℝ) := by exact_mod_cast hs_sq
      push_cast at h1; linarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  have hcd := div_le_cdiv (a := k * 10 ^ 21) (b := t_int) ht
  have htR : (0 : ℝ) < (t_int : ℝ) := by exact_mod_cast ht
  have hkt : (k : ℝ) / ((t_int : ℝ) / 10 ^ 9) ≤ (cdiv (k * 10 ^ 21) t_int : ℝ) / 10 ^ 12 := by
    have : (k : ℝ) / ((t_int : ℝ) / 10 ^ 9) = (((k * 10 ^ 21 : ℕ) : ℝ) / (t_int : ℝ)) / 10 ^ 12 := by
      push_cast; field_simp [htR.ne']; norm_num
    rw [this]; exact div_le_div_of_nonneg_right hcd (by positivity)
  have hht : (h : ℝ) * ((t_int : ℝ) / 10 ^ 9) = ((h * t_int * 1000 : ℕ) : ℝ) / 10 ^ 12 := by
    push_cast; ring
  set G_12 : ℕ := h * t_int * 1000 + cdiv (k * 10 ^ 21) t_int - 2 * s_hk
  have hsub_ge : ((h * t_int * 1000 + cdiv (k * 10 ^ 21) t_int : ℕ) : ℝ) - (2 * s_hk : ℝ) ≤ (G_12 : ℝ) := by
    dsimp only [G_12]
    by_cases hle : 2 * s_hk ≤ h * t_int * 1000 + cdiv (k * 10 ^ 21) t_int
    · rw [Nat.cast_sub hle]; push_cast; exact le_rfl
    · push Not at hle
      have : ((h * t_int * 1000 + cdiv (k * 10 ^ 21) t_int : ℕ) : ℝ) < (2 * s_hk : ℝ) := by exact_mod_cast hle
      have : (0 : ℝ) ≤ (G_12 : ℝ) := Nat.cast_nonneg _
      linarith
  push_cast at hsub_ge
  linarith

set_option maxHeartbeats 800000 in
private lemma chart_rec_bound {n s w N U X_max rY alpha_S H_coef_S T_coef_S inv_rho_S inv_w_12 : ℕ}
    {yrow : YRow} {ch : ChartRec}
    (hyrow : yrow ∈ yTable) (hYpos : 0 < yrow.Y) (hsp_ne : yrow.splits ≠ [])
    (hN160 : 160000 < N) (hNn : N ≤ n) (hnU : n ≤ U)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (hX450 : X_max * 10 ^ 450 ≤ 11 ^ 450)
    (hinv_w : (1 : ℝ) / (w : ℝ) ≤ (inv_w_12 : ℝ) / 10 ^ 12)
    (hinv_rho : (n : ℝ) / (w : ℝ) ≤ (inv_rho_S : ℝ) / 10 ^ 6)
    (hH_coef : Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / (w : ℝ) ≤ (H_coef_S : ℝ) / 10 ^ 9)
    (hT_coef : (1 : ℝ) / Real.sqrt (w : ℝ) ≤ (T_coef_S : ℝ) / 10 ^ 9)
    (hrY : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ X_max → (ℓ.primeFactors.filter (yrow.Y < ·)).card ≤ rY)
    (hα_hi : (alpha_S : ℝ) / 10 ^ 9 ≤ 768 / 1225)
    (hα_sieve : (alpha_S : ℝ) / 10 ^ 9 ≤
      768 / 1225 - (3 / 4 : ℝ) * (∑ pr ∈ primeCandsIn 8 yrow.Y, 1 / (pr : ℝ) ^ 2) - (rY : ℝ) / (yrow.Y : ℝ))
    (hgeom : checkChartGeom ch = true)
    (hXa_lt : sideXCeil U ch.a_int ch.h ch.k < X_max)
    (hXc_lt : sideXCeil U ch.c_int ch.h ch.k < X_max) :
    ((alpha_S : ℝ) / 10 ^ 9) * (w : ℝ) * Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)) -
      ((chartCostS N U H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.splits ch : ℝ) / 10 ^ 9) * (w : ℝ) ≤
    ((chartSet n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
        (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card : ℝ) := by
  have hn160 : 160000 < n := by omega
  have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  obtain ⟨hR1, _⟩ := R_bounds hn160 hs1 hs2
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn160
  have hR_pos : (0 : ℝ) < Real.sqrt (s : ℝ) := by linarith
  have hs0 : (0 : ℝ) < (s : ℝ) := by
    have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    nlinarith
  unfold checkChartGeom at hgeom
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgeom
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha552, hac⟩, hc109⟩, hh⟩, hk⟩, hcop⟩, hs_pos⟩, hs_sq⟩, hq_pos⟩, hq_pow⟩ := hgeom
  set a : ℝ := (ch.a_int : ℝ) / 10 ^ 9
  set c : ℝ := (ch.c_int : ℝ) / 10 ^ 9
  set A : ℝ := a * Real.sqrt (s : ℝ)
  set D : ℝ := c * Real.sqrt (s : ℝ)
  have ha_nat : 0 < ch.a_int := by omega
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hc_nat : 0 < ch.c_int := by omega
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hacR : a ≤ c := div_le_div_of_nonneg_right (by exact_mod_cast hac.le) (by positivity)
  have hA_lo : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) ≤ A := by
    refine mul_le_mul_of_nonneg_right ?_ hR_pos.le
    have : (552000000 : ℝ) ≤ (ch.a_int : ℝ) := by exact_mod_cast ha552
    dsimp only [a]; linarith
  have hAD : A ≤ D := mul_le_mul_of_nonneg_right hacR hR_pos.le
  have hD_hi : D ≤ Real.sqrt (s : ℝ) := by
    have : c ≤ 1 := by dsimp only [c]; rw [div_le_one (by positivity)]; exact_mod_cast hc109
    nlinarith
  have hDA_eq : D / A = c / a := by dsimp only [A, D]; rw [mul_div_mul_right _ _ hR_pos.ne']
  have hXa_side := sideXCeil_ge (t_int := ch.a_int) (h := ch.h) (k := ch.k) hn160 hnU hs1 hs2 hwn ha_nat
  have hXc_side := sideXCeil_ge (t_int := ch.c_int) (h := ch.h) (k := ch.k) hn160 hnU hs1 hs2 hwn (by omega)
  have hX_A : gCurve ch.h ch.k (s + w : ℕ) A < (X_max : ℝ) :=
    lt_of_le_of_lt hXa_side (by exact_mod_cast hXa_lt)
  have hX_D : gCurve ch.h ch.k (s + w : ℕ) D < (X_max : ℝ) :=
    lt_of_le_of_lt hXc_side (by exact_mod_cast hXc_lt)
  set H_i_12 : ℕ := cdiv (H_coef_S * 10 ^ 15) ch.q_hk
  set T_i_12 : ℕ := cdiv (T_coef_S * 10 ^ 15) ch.s_hk
  set H_val : ℝ := ((H_i_12 : ℝ) / 10 ^ 12) * (w : ℝ)
  set T_val : ℝ := ((T_i_12 : ℝ) / 10 ^ 12) * (w : ℝ)
  have hH_valid : 2 * Lval ch.h ch.k (s + w : ℕ) + 1 ≤ 4 * ((ch.h : ℝ) * (ch.k : ℝ)) ^ 2 * H_val ^ 2 := by
    refine H_sq_valid (q_hk := (ch.q_hk : ℝ) / 10 ^ 12) hn160 hs2 hwn hh hk (by positivity) ?_ ?_
    · rw [div_pow, div_le_iff₀ (by positivity)]
      have h1 : (ch.q_hk : ℝ) ^ 4 ≤ (((ch.h * ch.k) ^ 3 * 10 ^ 48 : ℕ) : ℝ) := by exact_mod_cast hq_pow
      push_cast at h1; linarith
    · have hcd := div_le_cdiv (a := H_coef_S * 10 ^ 15) (b := ch.q_hk) hq_pos
      have hqR : (0 : ℝ) < (ch.q_hk : ℝ) := by exact_mod_cast hq_pos
      have hcd' : (H_coef_S : ℝ) * 10 ^ 15 ≤ (H_i_12 : ℝ) * (ch.q_hk : ℝ) := by
        rw [div_le_iff₀ hqR] at hcd
        dsimp only [H_i_12]; push_cast at hcd; norm_num at hcd ⊢; linarith
      have h1 : Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) ≤ ((H_coef_S : ℝ) / 10 ^ 9) * (w : ℝ) := by
        rwa [div_le_iff₀ hw0] at hH_coef
      have h2 : (H_coef_S : ℝ) / 10 ^ 9 ≤ ((H_i_12 : ℝ) / 10 ^ 12) * ((ch.q_hk : ℝ) / 10 ^ 12) := by
        have hrew : ((H_i_12 : ℝ) / 10 ^ 12) * ((ch.q_hk : ℝ) / 10 ^ 12) =
            ((H_i_12 : ℝ) * (ch.q_hk : ℝ)) / 10 ^ 24 := by ring
        rw [hrew]; norm_num at hcd' ⊢; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 hw0.le
      dsimp only [H_val]; linarith
  have hT_valid : Real.sqrt ((w : ℝ) / ((ch.h : ℝ) * (ch.k : ℝ))) ≤ T_val := by
    have hsR : (0 : ℝ) < (ch.s_hk : ℝ) := by exact_mod_cast hs_pos
    have hs_le : (ch.s_hk : ℝ) / 10 ^ 12 ≤ Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ)) := by
      have hsq : ((ch.s_hk : ℝ) / 10 ^ 12) ^ 2 ≤ (ch.h : ℝ) * (ch.k : ℝ) := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have h1 : (ch.s_hk : ℝ) ^ 2 ≤ ((ch.h * ch.k * 10 ^ 24 : ℕ) : ℝ) := by exact_mod_cast hs_sq
        push_cast at h1; linarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hsqrt_div : Real.sqrt ((w : ℝ) / ((ch.h : ℝ) * (ch.k : ℝ))) =
        (w : ℝ) * ((1 / Real.sqrt (w : ℝ)) / Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ))) := by
      rw [Real.sqrt_div hw0.le]
      have hsw2 : Real.sqrt (w : ℝ) * Real.sqrt (w : ℝ) = (w : ℝ) := Real.mul_self_sqrt hw0.le
      field_simp [(Real.sqrt_pos.mpr hw0).ne',
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (ch.h : ℝ) * (ch.k : ℝ))).ne']
      linarith
    rw [hsqrt_div]
    have h1 : (1 / Real.sqrt (w : ℝ)) / Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ)) ≤
        ((T_coef_S : ℝ) / 10 ^ 9) / ((ch.s_hk : ℝ) / 10 ^ 12) := by
      calc (1 / Real.sqrt (w : ℝ)) / Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ))
          ≤ ((T_coef_S : ℝ) / 10 ^ 9) / Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ)) :=
            div_le_div_of_nonneg_right hT_coef (Real.sqrt_nonneg _)
        _ ≤ ((T_coef_S : ℝ) / 10 ^ 9) / ((ch.s_hk : ℝ) / 10 ^ 12) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hs_le
    have hcd := div_le_cdiv (a := T_coef_S * 10 ^ 15) (b := ch.s_hk) hs_pos
    have h2 : ((T_coef_S : ℝ) / 10 ^ 9) / ((ch.s_hk : ℝ) / 10 ^ 12) ≤ (T_i_12 : ℝ) / 10 ^ 12 := by
      rw [div_le_iff₀ hsR] at hcd
      have hcd' : (T_coef_S : ℝ) * 10 ^ 15 ≤ (T_i_12 : ℝ) * (ch.s_hk : ℝ) := by
        dsimp only [T_i_12]; push_cast at hcd; norm_num at hcd ⊢; linarith
      rw [div_le_iff₀ (by positivity)]
      have hrew : ((T_i_12 : ℝ) / 10 ^ 12) * ((ch.s_hk : ℝ) / 10 ^ 12) =
          ((T_i_12 : ℝ) * (ch.s_hk : ℝ)) / 10 ^ 24 := by ring
      rw [hrew]; norm_num at hcd' ⊢; linarith
    dsimp only [T_val]
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hw0.le
    linarith
  set eta_num : ℕ := if ch.h = 1 && ch.k = 1 then 1 else 1
  set eta_den : ℕ := if ch.h = 1 && ch.k = 1 then 2 else 1
  obtain ⟨sp, hsp_mem, hsp_eq⟩ := bestQuadCost_exists hsp_ne eta_num eta_den H_i_12 T_i_12
  obtain ⟨hsp_disj, hsp_union, hsp_cnt, hsp_hi⟩ := yRow_split_spec hyrow hsp_mem
  have hη_le : (if D ≤ xStar ch.h ch.k (s : ℕ) then (1 / 2 : ℝ) else 1) ≤
      (eta_num : ℝ) / (eta_den : ℝ) := by
    dsimp only [eta_num, eta_den]
    by_cases h11 : ch.h = 1 ∧ ch.k = 1
    · obtain ⟨hh1, hk1⟩ := h11
      have hxstar11 : xStar ch.h ch.k (s : ℕ) = Real.sqrt (s : ℝ) := by
        unfold xStar; rw [hh1, hk1]; simp
      rw [if_pos (by rwa [hxstar11]), if_pos (by simp [hh1, hk1]), if_pos (by simp [hh1, hk1])]
      norm_num
    · have hbf : (decide (ch.h = 1) && decide (ch.k = 1)) = false := by
        cases hb : (decide (ch.h = 1) && decide (ch.k = 1))
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact absurd hb h11
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, div_one]
      split_ifs <;> norm_num
  -- Left endpoint
  set Ga_12 : ℕ := ch.h * ch.a_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.a_int - 2 * ch.s_hk
  set Ja_12 : ℕ := cdiv (5515 * inv_rho_S * Ga_12) (10 ^ 10) + cdiv (ch.k * 10 ^ 24) (551 * N * ch.a_int)
  have hGa_ge := gap_scale_le ha_nat hs_sq
  have hJa_ge : gCurve ch.h ch.k (s + w : ℕ) A - mMin ch.h ch.k (s : ℕ) A D ≤
      ((Ja_12 : ℝ) / 10 ^ 12) * (w : ℝ) := by
    have hlen := left_ep_len_bound (w := w) hn160 hs1 hs2 hh hk ha_pos hacR
    have h1 : (5515 / 10000 : ℝ) * (n : ℝ) * ((ch.h : ℝ) * a + (ch.k : ℝ) / a - 2 * Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ))) ≤
        ((cdiv (5515 * inv_rho_S * Ga_12) (10 ^ 10) : ℝ) / 10 ^ 12) * (w : ℝ) := by
      have hn_le : (n : ℝ) ≤ ((inv_rho_S : ℝ) / 10 ^ 6) * (w : ℝ) := by
        rwa [div_le_iff₀ hw0] at hinv_rho
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hn_le (by norm_num : (0 : ℝ) ≤ 5515 / 10000)) hGa_ge
        (am_gm_gap_nonneg ha_pos) (mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le))
      have hcd := div_le_cdiv (a := 5515 * inv_rho_S * Ga_12) (b := 10 ^ 10) (by norm_num)
      have hrew : (5515 / 10000 : ℝ) * (((inv_rho_S : ℝ) / 10 ^ 6) * (w : ℝ)) * ((Ga_12 : ℝ) / 10 ^ 12) =
          (((5515 * inv_rho_S * Ga_12 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) / 10 ^ 12 * (w : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [hrew] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd (by norm_num)) hw0.le)
    have h2 : (ch.k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * a) ≤
        ((cdiv (ch.k * 10 ^ 24) (551 * N * ch.a_int) : ℝ) / 10 ^ 12) * (w : ℝ) := by
      have hNR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hleN : (ch.k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * a) ≤
          (ch.k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (N : ℝ) * a) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hw0.le)
          (mul_pos (mul_pos (by norm_num) hNpos) ha_pos)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNR (by norm_num)) ha_pos.le)
      have hcd := div_le_cdiv (a := ch.k * 10 ^ 24) (b := 551 * N * ch.a_int)
        (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) ha_nat)
      have hrew : (ch.k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (N : ℝ) * a) =
          (((ch.k * 10 ^ 24 : ℕ) : ℝ) / ((551 * N * ch.a_int : ℕ) : ℝ)) / 10 ^ 12 * (w : ℝ) := by
        dsimp only [a]; push_cast
        field_simp [hNpos.ne', (show (0 : ℝ) < (ch.a_int : ℝ) by exact_mod_cast ha_nat).ne']
        norm_num
      rw [hrew] at hleN
      exact hleN.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd (by norm_num)) hw0.le)
    have hJa_cast : (Ja_12 : ℝ) = (cdiv (5515 * inv_rho_S * Ga_12) (10 ^ 10) : ℝ) +
        (cdiv (ch.k * 10 ^ 24) (551 * N * ch.a_int) : ℝ) := by
      dsimp only [Ja_12]; exact Nat.cast_add _ _
    rw [hJa_cast, add_div, add_mul]
    linarith only [hlen, h1, h2]
  have hEpL_le : ∑ i ∈ range X_max,
      (if mMin ch.h ch.k s A D ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve ch.h ch.k (s + w : ℕ) A
       then sieveErr (i + 1) else 0) ≤
      ((bestEpCost (ceilLog11 (sideXCeil U ch.a_int ch.h ch.k)) Ja_12 inv_w_12 : ℝ) / 10 ^ 9) * (w : ℝ) := by
    have hm_le_g : mMin ch.h ch.k s A D ≤ gCurve ch.h ch.k (s + w : ℕ) A :=
      (mMin_mono_S hh hk hs0 (by rw [Nat.cast_add]; linarith only [hw0]) (mul_pos ha_pos hR_pos) hAD).trans
        (mMin_le_gCurve hh hk (by rw [Nat.cast_add]; linarith only [hs0, hw0]) (mul_pos ha_pos hR_pos) ⟨le_rfl, hAD⟩)
    exact ep_bound_of_bestEpCost hw0 hinv_w
      (ceilLog11_spec ((Nat.mul_le_mul_right _ hXa_lt.le).trans hX450)) hm_le_g hXa_side hJa_ge
  -- Right endpoint
  set ep_r : ℕ :=
    if ch.h = 1 && ch.k = 1 then 0
    else
      let Gc_12 := ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk
      let Jc_12 := cdiv (5515 * inv_rho_S * Gc_12) (10 ^ 10)
      bestEpCost (ceilLog11 (sideXCeil U ch.c_int ch.h ch.k)) Jc_12 inv_w_12
  have hEpR_le : (if D ≤ xStar ch.h ch.k (s + w : ℕ) then (0 : ℝ) else
      ∑ i ∈ range X_max,
        (if mMin ch.h ch.k (s + w : ℕ) A D ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve ch.h ch.k (s + w : ℕ) D
         then sieveErr (i + 1) else 0)) ≤
      ((ep_r : ℝ) / 10 ^ 9) * (w : ℝ) := by
    by_cases hDle : D ≤ xStar ch.h ch.k (s + w : ℕ)
    · rw [if_pos hDle]; exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le
    · rw [if_neg hDle]
      have hnot11 : ¬ (ch.h = 1 ∧ ch.k = 1) := by
        rintro ⟨hh1, hk1⟩
        apply hDle
        have hx11 : Real.sqrt (s : ℝ) ≤ xStar ch.h ch.k (s + w : ℕ) := by
          unfold xStar; rw [hh1, hk1]; simp only [Nat.cast_one, one_mul, div_one]
          exact Real.sqrt_le_sqrt (by rw [Nat.cast_add]; linarith only [hw0])
        exact hD_hi.trans hx11
      have hep_r_eq : ep_r = bestEpCost (ceilLog11 (sideXCeil U ch.c_int ch.h ch.k))
          (cdiv (5515 * inv_rho_S * (ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk)) (10 ^ 10))
          inv_w_12 := by
        dsimp only [ep_r]
        rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnot11)]
      rw [hep_r_eq]
      set Gc_12 : ℕ := ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk
      set Jc_12 : ℕ := cdiv (5515 * inv_rho_S * Gc_12) (10 ^ 10)
      have hGc_ge := gap_scale_le hc_nat hs_sq
      have hJc_ge : gCurve ch.h ch.k (s + w : ℕ) D - mMin ch.h ch.k (s + w : ℕ) A D ≤
          ((Jc_12 : ℝ) / 10 ^ 12) * (w : ℝ) := by
        have hlen := right_ep_len_bound hn160 hs1 hs2 hh hk ha_pos hacR hDle
        have hn_le : (n : ℝ) ≤ ((inv_rho_S : ℝ) / 10 ^ 6) * (w : ℝ) := by
          rwa [div_le_iff₀ hw0] at hinv_rho
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hn_le (by norm_num : (0 : ℝ) ≤ 5515 / 10000)) hGc_ge
          (am_gm_gap_nonneg hc_pos) (mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le))
        have hcd := div_le_cdiv (a := 5515 * inv_rho_S * Gc_12) (b := 10 ^ 10) (by norm_num)
        have hrew : (5515 / 10000 : ℝ) * (((inv_rho_S : ℝ) / 10 ^ 6) * (w : ℝ)) * ((Gc_12 : ℝ) / 10 ^ 12) =
            (((5515 * inv_rho_S * Gc_12 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) / 10 ^ 12 * (w : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]; ring
        rw [hrew] at hmul
        exact hlen.trans (hmul.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd (by norm_num)) hw0.le))
      have hm_le_g : mMin ch.h ch.k (s + w : ℕ) A D ≤ gCurve ch.h ch.k (s + w : ℕ) D :=
        mMin_le_gCurve hh hk (by rw [Nat.cast_add]; linarith only [hs0, hw0]) (mul_pos ha_pos hR_pos) ⟨hAD, le_rfl⟩
      exact ep_bound_of_bestEpCost hw0 hinv_w
        (ceilLog11_spec ((Nat.mul_le_mul_right _ hXc_lt.le).trans hX450)) hm_le_g hXc_side hJc_ge
  have hsc := single_chart_bound (H_val := H_val) (T_val := T_val)
    hn160 hs1 hs2 hw1 hwn hh hk hcop hA_lo hAD hD_hi hX_A hX_D
    hYpos hsp_disj
    (fun pr hpr h7 hY => by rw [hsp_union]; exact mem_primeCandsIn_of_prime hpr (by omega) hY)
    (fun pr hpr => pos_of_mem_primeCandsIn (by norm_num) (mem_filter.mp hpr).1)
    (fun pr hpr => pos_of_mem_primeCandsIn (by norm_num) (mem_filter.mp hpr).1)
    hrY (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hα_hi (by rw [hsp_union]; exact hα_sieve)
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le) hH_valid
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le) hT_valid
    hEpL_le hEpR_le
  rw [hDA_eq] at hsc
  have hquad_le : (if D ≤ xStar ch.h ch.k (s : ℕ) then (1 / 2 : ℝ) else 1) *
      ((2692 / 1000 + 2 * (((primeCandsIn 8 yrow.Y).filter (· ≤ sp.P)).card : ℝ) / 3) * H_val +
        2 * (∑ pr ∈ (primeCandsIn 8 yrow.Y).filter (fun p => ¬ p ≤ sp.P), 1 / (pr : ℝ)) * T_val) ≤
      ((bestQuadCost yrow.splits eta_num eta_den H_i_12 T_i_12 : ℝ) / 10 ^ 9) * (w : ℝ) := by
    rw [← hsp_eq]
    unfold quadCostForSplit
    have hcntR : (((primeCandsIn 8 yrow.Y).filter (· ≤ sp.P)).card : ℝ) ≤ (sp.cnt_lo : ℝ) := by
      exact_mod_cast hsp_cnt
    have hHnn : 0 ≤ H_val := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le
    have hTnn : 0 ≤ T_val := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le
    have h1 : (2692 / 1000 + 2 * (((primeCandsIn 8 yrow.Y).filter (· ≤ sp.P)).card : ℝ) / 3) * H_val +
        2 * (∑ pr ∈ (primeCandsIn 8 yrow.Y).filter (fun p => ¬ p ≤ sp.P), 1 / (pr : ℝ)) * T_val ≤
        (2692 / 1000 + 2 * (sp.cnt_lo : ℝ) / 3) * H_val +
        2 * ((sp.sum_inv_hi_6 : ℝ) / 10 ^ 6) * T_val := by
      have ha1 := mul_le_mul_of_nonneg_right (show 2692 / 1000 + 2 * (((primeCandsIn 8 yrow.Y).filter (· ≤ sp.P)).card : ℝ) / 3 ≤
        2692 / 1000 + 2 * (sp.cnt_lo : ℝ) / 3 by linarith only [hcntR]) hHnn
      have ha2 := mul_le_mul_of_nonneg_right (show 2 * (∑ pr ∈ (primeCandsIn 8 yrow.Y).filter (fun p => ¬ p ≤ sp.P), 1 / (pr : ℝ)) ≤
        2 * ((sp.sum_inv_hi_6 : ℝ) / 10 ^ 6) by linarith only [hsp_hi]) hTnn
      linarith only [ha1, ha2]
    have hsum_nn : 0 ≤ ∑ pr ∈ (primeCandsIn 8 yrow.Y).filter (fun p => ¬ p ≤ sp.P), 1 / (pr : ℝ) :=
      sum_nonneg fun pr _ => div_nonneg zero_le_one (Nat.cast_nonneg pr)
    have h2 := mul_le_mul hη_le h1 (add_nonneg (mul_nonneg (by positivity) hHnn)
      (mul_nonneg (mul_nonneg zero_le_two hsum_nn) hTnn)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have heta_den_pos : 0 < eta_den := by dsimp only [eta_den]; split_ifs <;> norm_num
    have hcdH := div_le_cdiv (a := eta_num * ((2692 * 3 + 2000 * sp.cnt_lo) * H_i_12))
      (b := eta_den * 3000000) (Nat.mul_pos heta_den_pos (by norm_num))
    have hcdT := div_le_cdiv (a := eta_num * 2 * sp.sum_inv_hi_6 * T_i_12)
      (b := eta_den * 10 ^ 9) (Nat.mul_pos heta_den_pos (by norm_num))
    have hrewH : ((eta_num : ℝ) / (eta_den : ℝ)) * ((2692 / 1000 + 2 * (sp.cnt_lo : ℝ) / 3) * H_val) =
        (((eta_num * ((2692 * 3 + 2000 * sp.cnt_lo) * H_i_12) : ℕ) : ℝ) /
          ((eta_den * 3000000 : ℕ) : ℝ)) / 10 ^ 9 * (w : ℝ) := by
      dsimp only [H_val]; push_cast
      field_simp [(show (0 : ℝ) < (eta_den : ℝ) by exact_mod_cast heta_den_pos).ne']
      ring
    have hrewT : ((eta_num : ℝ) / (eta_den : ℝ)) * (2 * ((sp.sum_inv_hi_6 : ℝ) / 10 ^ 6) * T_val) =
        (((eta_num * 2 * sp.sum_inv_hi_6 * T_i_12 : ℕ) : ℝ) /
          ((eta_den * 10 ^ 9 : ℕ) : ℝ)) / 10 ^ 9 * (w : ℝ) := by
      dsimp only [T_val]; push_cast
      field_simp [(show (0 : ℝ) < (eta_den : ℝ) by exact_mod_cast heta_den_pos).ne']
      ring
    have hboundH : ((eta_num : ℝ) / (eta_den : ℝ)) * ((2692 / 1000 + 2 * (sp.cnt_lo : ℝ) / 3) * H_val) ≤
        ((cdiv (eta_num * ((2692 * 3 + 2000 * sp.cnt_lo) * H_i_12)) (eta_den * 3000000) : ℝ) / 10 ^ 9) * (w : ℝ) := by
      rw [hrewH]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcdH (by norm_num)) hw0.le
    have hboundT : ((eta_num : ℝ) / (eta_den : ℝ)) * (2 * ((sp.sum_inv_hi_6 : ℝ) / 10 ^ 6) * T_val) ≤
        ((cdiv (eta_num * 2 * sp.sum_inv_hi_6 * T_i_12) (eta_den * 10 ^ 9) : ℝ) / 10 ^ 9) * (w : ℝ) := by
      rw [hrewT]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcdT (by norm_num)) hw0.le
    rw [Nat.cast_add, add_div, add_mul]
    rw [mul_add] at h2
    linarith only [h2, hboundH, hboundT]
  have hcost_eq : chartCostS N U H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.splits ch =
      bestQuadCost yrow.splits eta_num eta_den H_i_12 T_i_12 +
      bestEpCost (ceilLog11 (sideXCeil U ch.a_int ch.h ch.k)) Ja_12 inv_w_12 + ep_r := rfl
  rw [hcost_eq, Nat.cast_add, Nat.cast_add]
  have hsum_cast : (((bestQuadCost yrow.splits eta_num eta_den H_i_12 T_i_12 : ℝ) +
      (bestEpCost (ceilLog11 (sideXCeil U ch.a_int ch.h ch.k)) Ja_12 inv_w_12 : ℝ) +
      (ep_r : ℝ)) / 10 ^ 9) * (w : ℝ) =
      ((bestQuadCost yrow.splits eta_num eta_den H_i_12 T_i_12 : ℝ) / 10 ^ 9) * (w : ℝ) +
      ((bestEpCost (ceilLog11 (sideXCeil U ch.a_int ch.h ch.k)) Ja_12 inv_w_12 : ℝ) / 10 ^ 9) * (w : ℝ) +
      ((ep_r : ℝ) / 10 ^ 9) * (w : ℝ) := by ring
  linarith only [hsc, hquad_le, hsum_cast]

/-- Master multi-chart range theorem: discharges `99 * w ≤ 500 * (targetSet n s w).card`
from pure-`Nat` verified partition and range certificates! -/
theorem certified_range_H3 {n s w N U X_max rY alpha_S H_coef_S T_coef_S inv_rho_S inv_w_12 : ℕ}
    {yrow : YRow} {L : List ChartRec}
    (hyrow : yrow ∈ yTable)
    (hpart : checkPartition L = true)
    (hcert : checkRangeCert N U X_max rY alpha_S H_coef_S T_coef_S inv_rho_S inv_w_12 yrow L = true)
    (hNn : N ≤ n) (hnU : n ≤ U)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (hinv_w : (1 : ℝ) / (w : ℝ) ≤ (inv_w_12 : ℝ) / 10 ^ 12)
    (hinv_rho : (n : ℝ) / (w : ℝ) ≤ (inv_rho_S : ℝ) / 10 ^ 6)
    (hH_coef : Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / (w : ℝ) ≤ (H_coef_S : ℝ) / 10 ^ 9)
    (hT_coef : (1 : ℝ) / Real.sqrt (w : ℝ) ≤ (T_coef_S : ℝ) / 10 ^ 9)
    (hrY : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ X_max → (ℓ.primeFactors.filter (yrow.Y < ·)).card ≤ rY) :
    99 * w ≤ 500 * (targetSet n s w).card := by
  unfold checkRangeCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN160, hNU⟩, hYpos⟩, hsp_ne⟩, hX450⟩, hside_lt⟩, hα_hiN⟩, hα_loN⟩, hmarginN⟩ := hcert
  have hn160 : 160000 < n := by omega
  have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  obtain ⟨hR1, _⟩ := R_bounds hn160 hs1 hs2
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn160
  have hR_pos : (0 : ℝ) < Real.sqrt (s : ℝ) := by linarith
  cases L with
  | nil => simp [checkPartition] at hpart
  | cons ch₀ tl =>
    unfold checkPartition at hpart
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpart
    set L := ch₀ :: tl
    obtain ⟨⟨hc0_eq, hgeom⟩, hcontig⟩ := hpart
    have hlt_all : ∀ ch ∈ L, ch.a_int < ch.c_int := by
      intro ch hch
      have hg := List.all_eq_true.mp hgeom ch hch
      unfold checkChartGeom at hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      exact hg.1.1.1.1.1.1.1.1.2
    obtain ⟨hpw_x, hlog_sum⟩ := checkContig_props L hcontig hgeom hlt_all
    have hpw_R : (L.map (fun ch => (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ),
        ((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ)))).Pairwise (fun I J => J.2 ≤ I.1) := by
      have hrew : L.map (fun ch => (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ),
          ((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))) =
          (L.map (fun ch => ((ch.a_int : ℝ) / 10 ^ 9, (ch.c_int : ℝ) / 10 ^ 9))).map
            (fun I => (I.1 * Real.sqrt (s : ℝ), I.2 * Real.sqrt (s : ℝ))) := by
        rw [List.map_map]; rfl
      rw [hrew, List.pairwise_map]
      exact hpw_x.imp fun h => mul_le_mul_of_nonneg_right h hR_pos.le
    have hsum_target := sum_chartSet_le_target (n := n) (s := s) (w := w) _ hpw_R
    rw [List.map_map] at hsum_target
    set α : ℝ := (alpha_S : ℝ) / 10 ^ 9
    have hα0 : 0 ≤ α := by dsimp only [α]; positivity
    have hα_hi : α ≤ 768 / 1225 := by
      dsimp only [α]
      have : (alpha_S : ℝ) * 1225 ≤ 768 * 10 ^ 9 := by exact_mod_cast hα_hiN
      linarith
    have hα_sieve : α ≤ 768 / 1225 - (3 / 4 : ℝ) * (∑ pr ∈ primeCandsIn 8 yrow.Y, 1 / (pr : ℝ) ^ 2) -
        (rY : ℝ) / (yrow.Y : ℝ) := by
      have hsq := yRow_sum_inv_sq hyrow
      have hYposR : (0 : ℝ) < (yrow.Y : ℝ) := by exact_mod_cast hYpos
      have h1 : (alpha_S : ℝ) * (4 * 1225 * (yrow.Y : ℝ)) +
          3 * 1225 * (yrow.Y : ℝ) * (yrow.sum_inv_sq_9 : ℝ) +
          4 * 1225 * (rY : ℝ) * 10 ^ 9 ≤ 4 * 768 * (yrow.Y : ℝ) * 10 ^ 9 := by
        exact_mod_cast hα_loN
      have h2 : α + (3 / 4 : ℝ) * ((yrow.sum_inv_sq_9 : ℝ) / 10 ^ 9) + (rY : ℝ) / (yrow.Y : ℝ) ≤ 768 / 1225 := by
        have hden : (0 : ℝ) < 4 * 1225 * (yrow.Y : ℝ) * 10 ^ 9 := by positivity
        have hdiff : 768 / 1225 - (α + (3 / 4 : ℝ) * ((yrow.sum_inv_sq_9 : ℝ) / 10 ^ 9) + (rY : ℝ) / (yrow.Y : ℝ)) =
            (4 * 768 * (yrow.Y : ℝ) * 10 ^ 9 -
              ((alpha_S : ℝ) * (4 * 1225 * (yrow.Y : ℝ)) +
               3 * 1225 * (yrow.Y : ℝ) * (yrow.sum_inv_sq_9 : ℝ) +
               4 * 1225 * (rY : ℝ) * 10 ^ 9)) / (4 * 1225 * (yrow.Y : ℝ) * 10 ^ 9) := by
          dsimp only [α]; field_simp [hYposR.ne']
        have hnn : 0 ≤ (4 * 768 * (yrow.Y : ℝ) * 10 ^ 9 -
            ((alpha_S : ℝ) * (4 * 1225 * (yrow.Y : ℝ)) +
             3 * 1225 * (yrow.Y : ℝ) * (yrow.sum_inv_sq_9 : ℝ) +
             4 * 1225 * (rY : ℝ) * 10 ^ 9)) / (4 * 1225 * (yrow.Y : ℝ) * 10 ^ 9) :=
          div_nonneg (by linarith) hden.le
        linarith
      linarith
    have hchart_each : ∀ ch ∈ L,
        α * (w : ℝ) * Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)) -
          ((chartCostS N U H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.splits ch : ℝ) / 10 ^ 9) * (w : ℝ) ≤
        ((chartSet n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
            (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card : ℝ) := by
      intro ch hch
      have hslt := List.all_eq_true.mp hside_lt ch hch
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hslt
      exact chart_rec_bound hyrow hYpos hsp_ne hN160 hNn hnU hs1 hs2 hw1 hwn hX450
        hinv_w hinv_rho hH_coef hT_coef hrY hα_hi hα_sieve
        (List.all_eq_true.mp hgeom ch hch) hslt.1 hslt.2
    -- Sum hchart_each over L!
    have hlist_sum_le : ∀ (M : List ChartRec), (∀ ch ∈ M,
        α * (w : ℝ) * Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)) -
          ((chartCostS N U H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.splits ch : ℝ) / 10 ^ 9) * (w : ℝ) ≤
        ((chartSet n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
            (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card : ℝ)) →
        α * (w : ℝ) * (M.map (fun ch => Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)))).sum -
          (((M.map (chartCostS N U H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.splits)).sum : ℕ) : ℝ) / 10 ^ 9 * (w : ℝ) ≤
        (((M.map (fun ch => (chartSet n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
            (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card)).sum : ℕ) : ℝ) := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons ch rest ih =>
        intro hall
        have h1 := hall ch List.mem_cons_self
        have h2 := ih (fun c hc => hall c (List.mem_cons_of_mem _ hc))
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        linarith
    have hsum_all := hlist_sum_le L hchart_each
    -- Telescope the log sum to log(125/69)
    have hlog_eq : (L.map (fun ch => Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)))).sum =
        Real.log (125 / 69) := by
      rw [hlog_sum]; dsimp only [L]; rw [hc0_eq]
      congr 1; norm_num
    rw [hlog_eq] at hsum_all
    -- Compare foldl cost with list sum
    have hfold_eq : L.foldl (fun acc ch => acc + chartCostS N U H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.splits ch) 0 =
        (L.map (chartCostS N U H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.splits)).sum := by
      rw [foldl_add_list, zero_add]
    rw [hfold_eq] at hmarginN
    -- Combine with log_125_div_69_lo and hmarginN
    have harea_le : (((alpha_S * 594207) / 10 ^ 6 : ℕ) : ℝ) / 10 ^ 9 ≤ α * Real.log (125 / 69) := by
      have hdiv_le : (((alpha_S * 594207) / 10 ^ 6 : ℕ) : ℝ) ≤ ((alpha_S * 594207 : ℕ) : ℝ) / 10 ^ 6 := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : ((alpha_S * 594207) / 10 ^ 6) * 10 ^ 6 ≤ alpha_S * 594207 := by
          rw [mul_comm]; exact Nat.mul_div_le _ _
        exact_mod_cast hnat
      have hlog := mul_le_mul_of_nonneg_left log_125_div_69_lo hα0
      dsimp only [α] at hlog ⊢
      push_cast at hdiv_le
      linarith
    have hmarginR : (((L.map (chartCostS N U H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.splits)).sum : ℕ) : ℝ) / 10 ^ 9 +
        198 / 1000 ≤ (((alpha_S * 594207) / 10 ^ 6 : ℕ) : ℝ) / 10 ^ 9 := by
      have h1 : (((L.map (chartCostS N U H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.splits)).sum : ℕ) : ℝ) +
          198000000 ≤ (((alpha_S * 594207) / 10 ^ 6 : ℕ) : ℝ) := by exact_mod_cast hmarginN
      linarith
    have hfinalR : (198 / 1000 : ℝ) * (w : ℝ) ≤ ((targetSet n s w).card : ℝ) := by
      have htargetR : (((L.map (fun ch => (chartSet n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
          (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card)).sum : ℕ) : ℝ) ≤
          ((targetSet n s w).card : ℝ) := by
        exact_mod_cast hsum_target
      have hmul := mul_le_mul_of_nonneg_right (hmarginR.trans harea_le) hw0.le
      linarith
    have hfinal500 : (99 : ℝ) * (w : ℝ) ≤ 500 * ((targetSet n s w).card : ℝ) := by linarith
    exact_mod_cast hfinal500

end FareyWide

end ChartMod

section LargeNMod

/-!
# Zero-table Stern-Brocot proof of A262669 H3 for 10^14 ≤ n < 10^53

Constructs the Stern-Brocot / Farey tree up to denominator `K` inductively, splits each
leaf `((h1, k1), (h2, k2))` at its mediant `√((k1+k2)/(h1+h2))` into two half-charts
clipped to `[69/125, 1]`, and bounds the summed errors directly via the `Box(K)` sums.
Covers `[10^14, 10^28)` (`K = 1500`) and `[10^28, 10^53)` (`K = 3500`) using row `M = 5209`
from `mTable` and row `Y = 701` (all double-SBP, `P_split = 701`) from `yTable`, with ZERO
stored charts.
-/

open Finset

namespace FareyWide

/-! ## Section 1: Stern-Brocot leaf tree and invariants -/

def sbLeavesAux (K : ℕ) : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → List ((ℕ × ℕ) × (ℕ × ℕ))
  | 0, p1, p2 => [(p1, p2)]
  | fuel + 1, (h1, k1), (h2, k2) =>
    if k1 + k2 ≤ K then
      sbLeavesAux K fuel (h1, k1) (h1 + h2, k1 + k2) ++
        sbLeavesAux K fuel (h1 + h2, k1 + k2) (h2, k2)
    else
      [((h1, k1), (h2, k2))]

def sbLeaves (K : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  sbLeavesAux K K (1, 1) (2, 1) ++
  sbLeavesAux K K (2, 1) (3, 1) ++
  sbLeavesAux K K (3, 1) (4, 1)

def SBLeafOk (K : ℕ) (p1 p2 : ℕ × ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  1 ≤ e.1.2 ∧ e.1.2 ≤ K ∧ e.1.2 ≤ e.1.1 ∧ e.1.1 ≤ 4 * e.1.2 ∧
  1 ≤ e.2.2 ∧ e.2.2 ≤ K ∧ e.2.2 ≤ e.2.1 ∧ e.2.1 ≤ 4 * e.2.2 ∧
  e.2.1 * e.1.2 = e.1.1 * e.2.2 + 1 ∧
  K < e.1.2 + e.2.2 ∧
  p1.1 * e.1.2 ≤ e.1.1 * p1.2 ∧
  e.2.1 * p2.2 ≤ p2.1 * e.2.2

lemma sbLeavesAux_spec (K : ℕ) :
    ∀ fuel p1 p2,
      1 ≤ p1.2 → p1.2 ≤ K → p1.2 ≤ p1.1 → p1.1 ≤ 4 * p1.2 →
      1 ≤ p2.2 → p2.2 ≤ K → p2.2 ≤ p2.1 → p2.1 ≤ 4 * p2.2 →
      p2.1 * p1.2 = p1.1 * p2.2 + 1 →
      K < fuel + p1.2 + p2.2 →
      (∀ e ∈ sbLeavesAux K fuel p1 p2, SBLeafOk K p1 p2 e) ∧
      (sbLeavesAux K fuel p1 p2).Pairwise (fun e₁ e₂ => e₁.2.1 * e₂.1.2 ≤ e₂.1.1 * e₁.2.2) ∧
      (∀ F : ℕ × ℕ → ℝ, ((sbLeavesAux K fuel p1 p2).map (fun e => F e.1 - F e.2)).sum = F p1 - F p2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ⟨h1, k1⟩ ⟨h2, k2⟩ hk1 hk1K hh1l hh1u hk2 hk2K hh2l hh2u hdet hfuel
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [sbLeavesAux, List.mem_singleton] at he
      subst he
      exact ⟨hk1, hk1K, hh1l, hh1u, hk2, hk2K, hh2l, hh2u, hdet, by dsimp only; omega, le_rfl, le_rfl⟩
    · simp [sbLeavesAux]
    · intro F; simp [sbLeavesAux]
  | succ fuel ih =>
    intro ⟨h1, k1⟩ ⟨h2, k2⟩ hk1 hk1K hh1l hh1u hk2 hk2K hh2l hh2u hdet hfuel
    unfold sbLeavesAux
    split_ifs with hle
    · have hdet1 : (h1 + h2) * k1 = h1 * (k1 + k2) + 1 := by linarith
      have hdet2 : h2 * (k1 + k2) = (h1 + h2) * k2 + 1 := by linarith
      obtain ⟨hokL, hpwL, htelL⟩ := ih (h1, k1) (h1 + h2, k1 + k2)
        hk1 hk1K hh1l hh1u (by omega) hle (by omega) (by omega) hdet1 (by omega)
      obtain ⟨hokR, hpwR, htelR⟩ := ih (h1 + h2, k1 + k2) (h2, k2)
        (by omega) hle (by omega) (by omega) hk2 hk2K hh2l hh2u hdet2 (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with heL | heR
        · obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, bd, bK, bL, bR⟩ := hokL e heL
          have hR2 : e.2.1 * k2 ≤ h2 * e.2.2 := by
            have : e.2.1 * (k1 + k2) ≤ (h1 + h2) * e.2.2 := bR
            have : (h1 + h2) * k2 < h2 * (k1 + k2) := by omega
            nlinarith
          exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, bd, bK, bL, hR2⟩
        · obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, bd, bK, bL, bR⟩ := hokR e heR
          have hL2 : h1 * e.1.2 ≤ e.1.1 * k1 := by
            have : (h1 + h2) * e.1.2 ≤ e.1.1 * (k1 + k2) := bL
            have : h1 * (k1 + k2) < (h1 + h2) * k1 := by omega
            nlinarith
          exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, bd, bK, hL2, bR⟩
      · rw [List.pairwise_append]
        refine ⟨hpwL, hpwR, fun e₁ he₁ e₂ he₂ => ?_⟩
        have hR1 := (hokL e₁ he₁).2.2.2.2.2.2.2.2.2.2.2
        have hL2 := (hokR e₂ he₂).2.2.2.2.2.2.2.2.2.2.1
        dsimp only at hR1 hL2
        have hpos : 0 < k1 + k2 := by omega
        have hmul : (e₁.2.1 * e₂.1.2) * (k1 + k2) ≤ (e₂.1.1 * e₁.2.2) * (k1 + k2) := by
          have : (e₁.2.1 * (k1 + k2)) * e₂.1.2 ≤ ((h1 + h2) * e₁.2.2) * e₂.1.2 :=
            Nat.mul_le_mul_right _ hR1
          have : ((h1 + h2) * e₂.1.2) * e₁.2.2 ≤ (e₂.1.1 * (k1 + k2)) * e₁.2.2 :=
            Nat.mul_le_mul_right _ hL2
          linarith
        exact Nat.le_of_mul_le_mul_right hmul hpos
      · intro F
        rw [List.map_append, List.sum_append, htelL F, htelR F]
        ring
    · refine ⟨?_, by simp, fun F => by simp⟩
      intro e he
      rw [List.mem_singleton] at he
      subst he
      exact ⟨hk1, hk1K, hh1l, hh1u, hk2, hk2K, hh2l, hh2u, hdet, by dsimp only; omega, le_rfl, le_rfl⟩

lemma sbLeaves_spec {K : ℕ} (hK : 1 ≤ K) :
    (∀ e ∈ sbLeaves K, SBLeafOk K (1, 1) (4, 1) e) ∧
    (sbLeaves K).Pairwise (fun e₁ e₂ => e₁.2.1 * e₂.1.2 ≤ e₂.1.1 * e₁.2.2) ∧
    (∀ F : ℕ × ℕ → ℝ, ((sbLeaves K).map (fun e => F e.1 - F e.2)).sum = F (1, 1) - F (4, 1)) ∧
    ((sbLeaves K).map Prod.fst).Nodup ∧
    ((sbLeaves K).map Prod.snd).Nodup := by
  obtain ⟨hok1, hpw1, htel1⟩ := sbLeavesAux_spec K K (1, 1) (2, 1)
    le_rfl hK le_rfl (by norm_num) le_rfl hK (by norm_num) (by norm_num) rfl (by omega)
  obtain ⟨hok2, hpw2, htel2⟩ := sbLeavesAux_spec K K (2, 1) (3, 1)
    le_rfl hK (by norm_num) (by norm_num) le_rfl hK (by norm_num) (by norm_num) rfl (by omega)
  obtain ⟨hok3, hpw3, htel3⟩ := sbLeavesAux_spec K K (3, 1) (4, 1)
    le_rfl hK (by norm_num) (by norm_num) le_rfl hK (by norm_num) (by norm_num) rfl (by omega)
  have hok : ∀ e ∈ sbLeaves K, SBLeafOk K (1, 1) (4, 1) e := by
    intro e he
    unfold sbLeaves at he
    rcases List.mem_append.mp he with he12 | he3
    · rcases List.mem_append.mp he12 with he1 | he2
      · obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, bd, bK, bL, bR⟩ := hok1 e he1
        exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, bd, bK, bL, by omega⟩
      · obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, bd, bK, bL, bR⟩ := hok2 e he2
        exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, bd, bK, by omega, by omega⟩
    · obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, bd, bK, bL, bR⟩ := hok3 e he3
      exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, bd, bK, by omega, bR⟩
  have hpw : (sbLeaves K).Pairwise (fun e₁ e₂ => e₁.2.1 * e₂.1.2 ≤ e₂.1.1 * e₁.2.2) := by
    unfold sbLeaves
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hpw1, hpw2, fun e₁ he₁ e₂ he₂ => ?_⟩, hpw3, fun e₁ he₁ e₂ he₂ => ?_⟩
    · have h1 := (hok1 e₁ he₁).2.2.2.2.2.2.2.2.2.2.2
      have h2 := (hok2 e₂ he₂).2.2.2.2.2.2.2.2.2.2.1
      dsimp only at h1 h2; nlinarith
    · have h2 := (hok3 e₂ he₂).2.2.2.2.2.2.2.2.2.2.1
      dsimp only at h2
      rcases List.mem_append.mp he₁ with he₁ | he₁
      · have h1 := (hok1 e₁ he₁).2.2.2.2.2.2.2.2.2.2.2; dsimp only at h1; nlinarith
      · have h1 := (hok2 e₁ he₁).2.2.2.2.2.2.2.2.2.2.2; dsimp only at h1; nlinarith
  have htel : ∀ F : ℕ × ℕ → ℝ, ((sbLeaves K).map (fun e => F e.1 - F e.2)).sum = F (1, 1) - F (4, 1) := by
    intro F
    unfold sbLeaves
    simp only [List.map_append, List.sum_append, htel1 F, htel2 F, htel3 F]
    ring
  have hnodup1 : ((sbLeaves K).map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hpw.imp_of_mem fun {e₁ e₂} he₁ he₂ hle heq => ?_
    have hd1 := (hok e₁ he₁).2.2.2.2.2.2.2.2.1
    have hpos1 := (hok e₁ he₁).2.2.2.2.1
    rw [heq] at hd1
    nlinarith
  have hnodup2 : ((sbLeaves K).map Prod.snd).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hpw.imp_of_mem fun {e₁ e₂} he₁ he₂ hle heq => ?_
    have hd2 := (hok e₂ he₂).2.2.2.2.2.2.2.2.1
    have hpos2 := (hok e₂ he₂).1
    rw [← heq] at hd2
    nlinarith
  exact ⟨hok, hpw, htel, hnodup1, hnodup2⟩

/-! ## Section 2: Half-chart mediant gap bound and Box(K) sums -/

lemma sb_mediant_gap_left {h1 k1 h2 k2 K : ℕ}
    (hk1 : 1 ≤ k1) (hh1 : k1 ≤ h1) (hk2 : 1 ≤ k2) (hh2 : k2 ≤ h2)
    (hdet : h2 * k1 = h1 * k2 + 1) (hKpos : 0 < K) (hK : K < k1 + k2) :
    let xM : ℝ := Real.sqrt (((k1 + k2 : ℕ) : ℝ) / ((h1 + h2 : ℕ) : ℝ))
    (h1 : ℝ) * xM + (k1 : ℝ) / xM - 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ)) ≤
      1 / (4 * (k1 : ℝ) * (K : ℝ) ^ 2) := by
  intro xM
  have hh1R : (0 : ℝ) < (h1 : ℝ) := by exact_mod_cast (by omega : 0 < h1)
  have hk1R : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast (by omega : 0 < k1)
  have h12 : (0 : ℝ) < ((h1 + h2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h1 + h2)
  have k12 : (0 : ℝ) < ((k1 + k2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k1 + k2)
  have hxM_pos : 0 < xM := Real.sqrt_pos.mpr (div_pos k12 h12)
  have hxM_sq : xM ^ 2 = ((k1 + k2 : ℕ) : ℝ) / ((h1 + h2 : ℕ) : ℝ) :=
    Real.sq_sqrt (div_nonneg k12.le h12.le)
  have hdiff_sq : ((h1 : ℝ) * xM - (k1 : ℝ) / xM) ^ 2 =
      1 / (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ)) := by
    have hnum : (h1 : ℝ) * ((k1 + k2 : ℕ) : ℝ) - (k1 : ℝ) * ((h1 + h2 : ℕ) : ℝ) = -1 := by
      have : (h2 : ℝ) * (k1 : ℝ) = (h1 : ℝ) * (k2 : ℝ) + 1 := by exact_mod_cast hdet
      push_cast; linarith
    have heq1 : (h1 : ℝ) * xM - (k1 : ℝ) / xM = ((h1 : ℝ) * xM ^ 2 - (k1 : ℝ)) / xM := by
      field_simp [hxM_pos.ne']
    rw [heq1, div_pow, hxM_sq]
    have heq2 : (h1 : ℝ) * (((k1 + k2 : ℕ) : ℝ) / ((h1 + h2 : ℕ) : ℝ)) - (k1 : ℝ) =
        (-1 : ℝ) / ((h1 + h2 : ℕ) : ℝ) := by
      field_simp [h12.ne']; linarith
    rw [heq2]
    field_simp [h12.ne', k12.ne']
  have hsum_ge : 4 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ)) ≤
      (h1 : ℝ) * xM + (k1 : ℝ) / xM + 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ)) := by
    have hsq : (2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))) ^ 2 ≤ ((h1 : ℝ) * xM + (k1 : ℝ) / xM) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : ((h1 : ℝ) * xM + (k1 : ℝ) / xM) ^ 2 - 4 * ((h1 : ℝ) * (k1 : ℝ)) =
          ((h1 : ℝ) * xM - (k1 : ℝ) / xM) ^ 2 := by field_simp [hxM_pos.ne']; ring
      nlinarith [sq_nonneg ((h1 : ℝ) * xM - (k1 : ℝ) / xM)]
    nlinarith [show 0 ≤ (h1 : ℝ) * xM + (k1 : ℝ) / xM by positivity, Real.sqrt_nonneg ((h1 : ℝ) * (k1 : ℝ))]
  have hprod_eq : ((h1 : ℝ) * xM + (k1 : ℝ) / xM - 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))) *
      ((h1 : ℝ) * xM + (k1 : ℝ) / xM + 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))) =
      ((h1 : ℝ) * xM - (k1 : ℝ) / xM) ^ 2 := by
    have hsq : (2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))) ^ 2 = 4 * (h1 : ℝ) * (k1 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hdiff : ((h1 : ℝ) * xM + (k1 : ℝ) / xM) ^ 2 - 4 * (h1 : ℝ) * (k1 : ℝ) =
        ((h1 : ℝ) * xM - (k1 : ℝ) / xM) ^ 2 := by field_simp [hxM_pos.ne']; ring
    linarith [show ((h1 : ℝ) * xM + (k1 : ℝ) / xM - 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))) *
      ((h1 : ℝ) * xM + (k1 : ℝ) / xM + 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))) =
      ((h1 : ℝ) * xM + (k1 : ℝ) / xM) ^ 2 - (2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))) ^ 2 by ring]
  have hden_pos : 0 < (h1 : ℝ) * xM + (k1 : ℝ) / xM + 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ)) := by positivity
  have hle1 : (h1 : ℝ) * xM + (k1 : ℝ) / xM - 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ)) =
      1 / (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ) *
        ((h1 : ℝ) * xM + (k1 : ℝ) / xM + 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ)))) := by
    rw [eq_div_iff (by positivity)]
    calc ((h1 : ℝ) * xM + (k1 : ℝ) / xM - 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))) *
          (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ) *
            ((h1 : ℝ) * xM + (k1 : ℝ) / xM + 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))))
        = (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ)) *
          (((h1 : ℝ) * xM + (k1 : ℝ) / xM - 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))) *
            ((h1 : ℝ) * xM + (k1 : ℝ) / xM + 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ)))) := by ring
      _ = (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ)) *
          (1 / (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ))) := by rw [hprod_eq, hdiff_sq]
      _ = 1 := by field_simp [h12.ne', k12.ne']
  rw [hle1]
  have hk_le_sqrt : (k1 : ℝ) ≤ Real.sqrt ((h1 : ℝ) * (k1 : ℝ)) := by
    calc (k1 : ℝ) = Real.sqrt ((k1 : ℝ) ^ 2) := (Real.sqrt_sq hk1R.le).symm
      _ ≤ Real.sqrt ((h1 : ℝ) * (k1 : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have : (k1 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hh1
        nlinarith
  have hK_le1 : (K : ℝ) ≤ ((k1 + k2 : ℕ) : ℝ) := by exact_mod_cast hK.le
  have hK_le2 : (K : ℝ) ≤ ((h1 + h2 : ℕ) : ℝ) := by exact_mod_cast (show K ≤ h1 + h2 by omega)
  have hden_ge : 4 * (k1 : ℝ) * (K : ℝ) ^ 2 ≤
      ((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ) *
        ((h1 : ℝ) * xM + (k1 : ℝ) / xM + 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ))) := by
    have hK2 : (K : ℝ) ^ 2 ≤ ((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ) := by
      have hmulK := mul_le_mul hK_le2 hK_le1 (Nat.cast_nonneg K) h12.le
      linarith [sq (K : ℝ)]
    have h4k : 4 * (k1 : ℝ) ≤ (h1 : ℝ) * xM + (k1 : ℝ) / xM + 2 * Real.sqrt ((h1 : ℝ) * (k1 : ℝ)) := by linarith
    have := mul_le_mul hK2 h4k (by positivity) (by positivity)
    linarith
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  exact one_div_le_one_div_of_le (by positivity) hden_ge

lemma sb_mediant_gap_right {h1 k1 h2 k2 K : ℕ}
    (hk1 : 1 ≤ k1) (hh1 : k1 ≤ h1) (hk2 : 1 ≤ k2) (hh2 : k2 ≤ h2)
    (hdet : h2 * k1 = h1 * k2 + 1) (hKpos : 0 < K) (hK : K < k1 + k2) :
    let xM : ℝ := Real.sqrt (((k1 + k2 : ℕ) : ℝ) / ((h1 + h2 : ℕ) : ℝ))
    (h2 : ℝ) * xM + (k2 : ℝ) / xM - 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ)) ≤
      1 / (4 * (k2 : ℝ) * (K : ℝ) ^ 2) := by
  intro xM
  have hh2R : (0 : ℝ) < (h2 : ℝ) := by exact_mod_cast (by omega : 0 < h2)
  have hk2R : (0 : ℝ) < (k2 : ℝ) := by exact_mod_cast (by omega : 0 < k2)
  have h12 : (0 : ℝ) < ((h1 + h2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h1 + h2)
  have k12 : (0 : ℝ) < ((k1 + k2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k1 + k2)
  have hxM_pos : 0 < xM := Real.sqrt_pos.mpr (div_pos k12 h12)
  have hxM_sq : xM ^ 2 = ((k1 + k2 : ℕ) : ℝ) / ((h1 + h2 : ℕ) : ℝ) :=
    Real.sq_sqrt (div_nonneg k12.le h12.le)
  have hdiff_sq : ((h2 : ℝ) * xM - (k2 : ℝ) / xM) ^ 2 =
      1 / (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ)) := by
    have hnum : (h2 : ℝ) * ((k1 + k2 : ℕ) : ℝ) - (k2 : ℝ) * ((h1 + h2 : ℕ) : ℝ) = 1 := by
      have : (h2 : ℝ) * (k1 : ℝ) = (h1 : ℝ) * (k2 : ℝ) + 1 := by exact_mod_cast hdet
      push_cast; linarith
    have heq1 : (h2 : ℝ) * xM - (k2 : ℝ) / xM = ((h2 : ℝ) * xM ^ 2 - (k2 : ℝ)) / xM := by
      field_simp [hxM_pos.ne']
    rw [heq1, div_pow, hxM_sq]
    have heq2 : (h2 : ℝ) * (((k1 + k2 : ℕ) : ℝ) / ((h1 + h2 : ℕ) : ℝ)) - (k2 : ℝ) =
        (1 : ℝ) / ((h1 + h2 : ℕ) : ℝ) := by
      field_simp [h12.ne']; linarith
    rw [heq2]
    field_simp [h12.ne', k12.ne']
  have hsum_ge : 4 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ)) ≤
      (h2 : ℝ) * xM + (k2 : ℝ) / xM + 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ)) := by
    have hsq : (2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))) ^ 2 ≤ ((h2 : ℝ) * xM + (k2 : ℝ) / xM) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : ((h2 : ℝ) * xM + (k2 : ℝ) / xM) ^ 2 - 4 * ((h2 : ℝ) * (k2 : ℝ)) =
          ((h2 : ℝ) * xM - (k2 : ℝ) / xM) ^ 2 := by field_simp [hxM_pos.ne']; ring
      nlinarith [sq_nonneg ((h2 : ℝ) * xM - (k2 : ℝ) / xM)]
    nlinarith [show 0 ≤ (h2 : ℝ) * xM + (k2 : ℝ) / xM by positivity, Real.sqrt_nonneg ((h2 : ℝ) * (k2 : ℝ))]
  have hprod_eq : ((h2 : ℝ) * xM + (k2 : ℝ) / xM - 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))) *
      ((h2 : ℝ) * xM + (k2 : ℝ) / xM + 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))) =
      ((h2 : ℝ) * xM - (k2 : ℝ) / xM) ^ 2 := by
    have hsq : (2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))) ^ 2 = 4 * (h2 : ℝ) * (k2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hdiff : ((h2 : ℝ) * xM + (k2 : ℝ) / xM) ^ 2 - 4 * (h2 : ℝ) * (k2 : ℝ) =
        ((h2 : ℝ) * xM - (k2 : ℝ) / xM) ^ 2 := by field_simp [hxM_pos.ne']; ring
    linarith [show ((h2 : ℝ) * xM + (k2 : ℝ) / xM - 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))) *
      ((h2 : ℝ) * xM + (k2 : ℝ) / xM + 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))) =
      ((h2 : ℝ) * xM + (k2 : ℝ) / xM) ^ 2 - (2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))) ^ 2 by ring]
  have hle1 : (h2 : ℝ) * xM + (k2 : ℝ) / xM - 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ)) =
      1 / (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ) *
        ((h2 : ℝ) * xM + (k2 : ℝ) / xM + 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ)))) := by
    rw [eq_div_iff (by positivity)]
    calc ((h2 : ℝ) * xM + (k2 : ℝ) / xM - 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))) *
          (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ) *
            ((h2 : ℝ) * xM + (k2 : ℝ) / xM + 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))))
        = (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ)) *
          (((h2 : ℝ) * xM + (k2 : ℝ) / xM - 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))) *
            ((h2 : ℝ) * xM + (k2 : ℝ) / xM + 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ)))) := by ring
      _ = (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ)) *
          (1 / (((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ))) := by rw [hprod_eq, hdiff_sq]
      _ = 1 := by field_simp [h12.ne', k12.ne']
  rw [hle1]
  have hk_le_sqrt : (k2 : ℝ) ≤ Real.sqrt ((h2 : ℝ) * (k2 : ℝ)) := by
    calc (k2 : ℝ) = Real.sqrt ((k2 : ℝ) ^ 2) := (Real.sqrt_sq hk2R.le).symm
      _ ≤ Real.sqrt ((h2 : ℝ) * (k2 : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have : (k2 : ℝ) ≤ (h2 : ℝ) := by exact_mod_cast hh2
        nlinarith
  have hK_le1 : (K : ℝ) ≤ ((k1 + k2 : ℕ) : ℝ) := by exact_mod_cast hK.le
  have hK_le2 : (K : ℝ) ≤ ((h1 + h2 : ℕ) : ℝ) := by exact_mod_cast (show K ≤ h1 + h2 by omega)
  have hden_ge : 4 * (k2 : ℝ) * (K : ℝ) ^ 2 ≤
      ((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ) *
        ((h2 : ℝ) * xM + (k2 : ℝ) / xM + 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ))) := by
    have hK2 : (K : ℝ) ^ 2 ≤ ((h1 + h2 : ℕ) : ℝ) * ((k1 + k2 : ℕ) : ℝ) := by
      have hmulK := mul_le_mul hK_le2 hK_le1 (Nat.cast_nonneg K) h12.le
      linarith [sq (K : ℝ)]
    have h4k : 4 * (k2 : ℝ) ≤ (h2 : ℝ) * xM + (k2 : ℝ) / xM + 2 * Real.sqrt ((h2 : ℝ) * (k2 : ℝ)) := by linarith
    have := mul_le_mul hK2 h4k (by positivity) (by positivity)
    linarith
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  exact one_div_le_one_div_of_le (by positivity) hden_ge

def sbBox (K : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 K).biUnion (fun k => (Icc k (4 * k)).image (fun h => (h, k)))

lemma mem_sbBox {K h k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hh1 : k ≤ h) (hh4 : h ≤ 4 * k) :
    (h, k) ∈ sbBox K := by
  rw [sbBox, mem_biUnion]
  exact ⟨k, mem_Icc.mpr ⟨hk1, hkK⟩, mem_image.mpr ⟨h, mem_Icc.mpr ⟨hh1, hh4⟩, rfl⟩⟩

lemma sbBox_sum_eq (K : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ sbBox K, f p.2 = ∑ k ∈ Icc 1 K, ((3 * k + 1 : ℕ) : ℝ) * f k := by
  unfold sbBox
  rw [sum_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    dsimp only
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    congr 2
    omega
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_image] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, heq⟩ := hp2
    exact hne (Prod.mk.inj heq).2.symm

lemma sum_inv_sqrt_le (K : ℕ) :
    ∑ k ∈ Icc 1 K, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((K + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt (K : ℝ)) := by
      have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos K)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hK1)]
      have hsq : Real.sqrt ((K + 1 : ℕ) : ℝ) * Real.sqrt ((K + 1 : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hK1.le
      have hprod : Real.sqrt (K : ℝ) * Real.sqrt ((K + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 / 2 := by
        have h1 : (Real.sqrt (K : ℝ) * Real.sqrt ((K + 1 : ℕ) : ℝ)) ^ 2 ≤ ((K : ℝ) + 1 / 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), Real.sq_sqrt hK1.le, Nat.cast_add, Nat.cast_one]
          nlinarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg (K : ℝ)) (Real.sqrt_nonneg ((K + 1 : ℕ) : ℝ)),
          Nat.cast_nonneg (α := ℝ) K]
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      nlinarith
    linarith

lemma sbBox_sums {K : ℕ} (hK : 5 ≤ K) :
    (∑ _p ∈ sbBox K, (1 : ℝ)) ≤ 2 * (K : ℝ) ^ 2 ∧
    (∑ p ∈ sbBox K, (1 : ℝ) / (p.2 : ℝ)) ≤ 4 * (K : ℝ) ∧
    (∑ p ∈ sbBox K, (p.2 : ℝ)) ≤ 2 * (K : ℝ) ^ 3 ∧
    (∑ p ∈ sbBox K, (1 : ℝ) / ((p.2 : ℝ) * Real.sqrt (p.2 : ℝ))) ≤ 8 * Real.sqrt (K : ℝ) := by
  have hKR : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sbBox_sum_eq K (fun _ => (1 : ℝ))]
    have hexact : ∀ m : ℕ, ∑ k ∈ Icc 1 m, ((3 * k + 1 : ℕ) : ℝ) =
        (m : ℝ) * (3 * (m : ℝ) + 5) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext x; simp; omega
        rw [hsp, sum_insert (by simp), ihm]; push_cast; ring
    simp only [mul_one]
    rw [hexact K]
    nlinarith
  · rw [sbBox_sum_eq K (fun k => (1 : ℝ) / (k : ℝ))]
    calc ∑ k ∈ Icc 1 K, ((3 * k + 1 : ℕ) : ℝ) * (1 / (k : ℝ))
        ≤ ∑ _k ∈ Icc 1 K, (4 : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
          rw [mul_one_div, div_le_iff₀ (by linarith)]
          push_cast; linarith
      _ = 4 * (K : ℝ) := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  · rw [sbBox_sum_eq K (fun k => (k : ℝ))]
    have hexact : ∀ m : ℕ, ∑ k ∈ Icc 1 m, ((3 * k + 1 : ℕ) : ℝ) * (k : ℝ) =
        (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 2) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext x; simp; omega
        rw [hsp, sum_insert (by simp), ihm]; push_cast; ring
    rw [hexact K]
    have hdiff : 2 * (K : ℝ) ^ 3 - (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 2) / 2 =
        (K : ℝ) * ((K : ℝ) * ((K : ℝ) - 2) - 1) := by ring
    nlinarith [sq_nonneg (K : ℝ)]
  · rw [sbBox_sum_eq K (fun k => (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)))]
    calc ∑ k ∈ Icc 1 K, ((3 * k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) * Real.sqrt (k : ℝ)))
        ≤ ∑ k ∈ Icc 1 K, 4 * (1 / Real.sqrt (k : ℝ)) := by
          refine sum_le_sum fun k hk => ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
          have hsqp : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
          rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hsqp]
          have h31 : ((3 * k + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by push_cast; linarith
          nlinarith
      _ = 4 * ∑ k ∈ Icc 1 K, (1 : ℝ) / Real.sqrt (k : ℝ) := by rw [← mul_sum]
      _ ≤ 8 * Real.sqrt (K : ℝ) := by linarith [sum_inv_sqrt_le K]

/-! ## Section 3: Parametric zero-table Stern-Brocot theorem and [10^14, 10^53) proof -/

private lemma list_map_sum_le_finset {α : Type*} [DecidableEq α] (L : List α) (S : Finset α)
    (f : α → ℝ) (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ S) (hnn : ∀ x ∈ S, 0 ≤ f x) :
    (L.map f).sum ≤ ∑ x ∈ S, f x := by
  rw [← List.sum_toFinset _ hnd]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => hsub x (List.mem_toFinset.mp hx)) (fun x hx _ => hnn x hx)

private def yRow701 : YRow :=
  ⟨701, 30541632, [⟨7, 0, 972140⟩, ⟨13, 2, 804308⟩, ⟨19, 4, 692853⟩, ⟨29, 6, 614892⟩,
    ⟨43, 10, 507961⟩, ⟨61, 14, 434474⟩, ⟨89, 20, 355823⟩, ⟨127, 27, 290660⟩, ⟨179, 37, 225340⟩,
    ⟨251, 50, 164691⟩, ⟨347, 65, 113783⟩, ⟨503, 92, 49633⟩, ⟨701, 122, 0⟩]⟩

private lemma yRow701_mem : yRow701 ∈ yTable := by decide

private def mRow5209 : MRow := ⟨5209, 89, 90, 8482590, 549702, 96861769⟩

private lemma mRow5209_mem : mRow5209 ∈ mTable := by decide

private lemma sb_side_lt_X {n s w U K h k : ℕ} {t : ℝ}
    (hn160 : 160000 < n) (hnU : n ≤ U)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2) (hwn : w ≤ n)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (_hh1 : k ≤ h) (hh4 : h ≤ 4 * k)
    (ht1 : (69 / 125 : ℝ) ≤ t) (ht2 : t ≤ 1) :
    gCurve h k (s + w : ℕ) (t * Real.sqrt (s : ℝ)) < ((4 * K * U : ℕ) : ℝ) := by
  have ht_pos : 0 < t := by linarith
  have h1 := side_X_bound (h := h) (k := k) hn160 hs1 hs2 hwn ht_pos
  have hnUR : (n : ℝ) ≤ (U : ℝ) := by exact_mod_cast hnU
  have hhR : (h : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hh4
  have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
  have hUR : (160000 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 160000 < U)
  have hKR1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hka : (k : ℝ) / t ≤ (K : ℝ) * (125 / 69) := by
    rw [div_le_iff₀ ht_pos]; nlinarith
  have hha : (h : ℝ) * t ≤ 4 * (K : ℝ) := by nlinarith
  have hterm1 : (5515 / 10000 : ℝ) * (n : ℝ) * ((h : ℝ) * t + (k : ℝ) / t) ≤
      (5515 / 10000 : ℝ) * (U : ℝ) * (4 * (K : ℝ) + (K : ℝ) * (125 / 69)) := by
    have hm1 : (5515 / 10000 : ℝ) * (n : ℝ) ≤ (5515 / 10000 : ℝ) * (U : ℝ) := by linarith
    exact mul_le_mul hm1 (by linarith) (by positivity) (by positivity)
  have hterm2 : (k : ℝ) / ((551 / 1000 : ℝ) * t) ≤ (K : ℝ) * 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

set_option maxHeartbeats 800000 in
theorem sb_range_H3 {n s w N U K r eX : ℕ} {phi_lo : ℝ}
    (hN160 : 160000 < N) (hK5 : 5 ≤ K)
    (hNn : N ≤ n) (hnU : n ≤ U)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hw_lo : phi_lo * (n : ℝ) ≤ (w : ℝ)) (hwn : w ≤ n)
    (hphi_pos : 0 < phi_lo)
    (hXpow : (4 * K * U) * 10 ^ eX ≤ 11 ^ eX)
    (hr_pow : 4 * K * U < 701 ^ (r + 1))
    (hmargin :
      let α : ℝ := 768 / 1225 - (3 / 4 : ℝ) * (30541632 / 10 ^ 9) - (r : ℝ) / 701
      let lnX : ℝ := (eX : ℝ) * (95311 / 1000000 : ℝ)
      let C : ℝ := 4946 / 3675 + (lnX - 1842 / 1000) / (8482590 / 10 ^ 6 : ℝ) + 549702 / 10 ^ 6
      let Gc : ℝ := 106 / 35 + (lnX - 1842 / 1000 + 940 / 100) / (8482590 / 10 ^ 6 : ℝ) + 96861769 / 10 ^ 6
      0 ≤ α ∧ 0 ≤ lnX - 1842 / 1000 ∧
      85 * (Real.sqrt ((552 / 1000 : ℝ) / (N : ℝ)) / phi_lo) * (16 * Real.sqrt (K : ℝ)) +
        C * ((5515 / 10000 : ℝ) / phi_lo * (3 / (K : ℝ)) + 14 * (K : ℝ) ^ 3 / (N : ℝ)) +
        6 * (K : ℝ) ^ 2 * Gc / (phi_lo * (N : ℝ)) + 198 / 1000 ≤ α * (594207 / 1000000)) :
    99 * w ≤ 500 * (targetSet n s w).card := by
  dsimp only at hmargin
  obtain ⟨hα0, hlnX_eff0, hmargin_le⟩ := hmargin
  have hn160 : 160000 < n := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hw0 : (0 : ℝ) < (w : ℝ) := lt_of_lt_of_le (mul_pos hphi_pos hnpos) hw_lo
  have hw1 : 1 ≤ w := by
    have : 0 < w := by exact_mod_cast hw0
    omega
  have hs0 : (0 : ℝ) < (s : ℝ) := by
    have h1 : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    nlinarith
  have hsw0 : (0 : ℝ) < ((s + w : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith only [hs0, hw0]
  obtain ⟨hR1, hR2⟩ := R_bounds hn160 hs1 hs2
  have hR_pos : (0 : ℝ) < Real.sqrt (s : ℝ) := by linarith only [hR1, hnpos]
  set X_max : ℕ := 4 * K * U
  have hXpos : (0 : ℝ) < (X_max : ℝ) := by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega : 0 < U))
  have hlogX : Real.log (X_max : ℝ) ≤ (eX : ℝ) * (95311 / 1000000 : ℝ) :=
    log_le_pow11 hXpos (by exact_mod_cast hXpow)
  have hr_all : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ X_max → (ℓ.primeFactors.filter (701 < ·)).card ≤ r :=
    fun ℓ hℓ1 hℓX => prime_factors_gt_bound_pow hℓ1 hℓX hr_pow
  -- Extract Y = 701 all-double-SBP split (P_split = 701, cnt_lo = 122, sum_inv_hi = 0)
  have hsp701_mem : (⟨701, 122, 0⟩ : YSplit) ∈ yRow701.splits := by decide
  obtain ⟨hsp_disj, hsp_union, hsp_cnt, hsp_hi⟩ := yRow_split_spec yRow701_mem hsp701_mem
  have hsq701 : ∑ pr ∈ primeCandsIn 8 701, (1 : ℝ) / (pr : ℝ) ^ 2 ≤ (30541632 : ℝ) / 10 ^ 9 :=
    yRow_sum_inv_sq yRow701_mem
  have hsp_disj' : Disjoint ((primeCandsIn 8 701).filter (· ≤ 701)) ((primeCandsIn 8 701).filter (fun p => ¬ p ≤ 701)) := hsp_disj
  have hsp_union' : (primeCandsIn 8 701).filter (· ≤ 701) ∪ (primeCandsIn 8 701).filter (fun p => ¬ p ≤ 701) = primeCandsIn 8 701 := hsp_union
  have hsp_cnt' : ((primeCandsIn 8 701).filter (· ≤ 701)).card ≤ 122 := hsp_cnt
  have hPhi_zero : ∑ pr ∈ (primeCandsIn 8 701).filter (fun p => ¬ p ≤ 701), (1 : ℝ) / (pr : ℝ) = 0 := by
    have hnn : 0 ≤ ∑ pr ∈ (primeCandsIn 8 701).filter (fun p => ¬ p ≤ 701), (1 : ℝ) / (pr : ℝ) :=
      sum_nonneg fun pr _ => div_nonneg zero_le_one (Nat.cast_nonneg pr)
    have hle : ∑ pr ∈ (primeCandsIn 8 701).filter (fun p => ¬ p ≤ 701), (1 : ℝ) / (pr : ℝ) ≤ 0 := by
      have h0 : ((0 : ℕ) : ℝ) / 10 ^ 6 = 0 := by norm_num
      exact hsp_hi.trans_eq h0
    linarith only [hnn, hle]
  set α : ℝ := 768 / 1225 - (3 / 4 : ℝ) * (30541632 / 10 ^ 9) - (r : ℝ) / 701
  set lnX : ℝ := (eX : ℝ) * (95311 / 1000000 : ℝ)
  set C : ℝ := 4946 / 3675 + (lnX - 1842 / 1000) / (8482590 / 10 ^ 6 : ℝ) + 549702 / 10 ^ 6
  set Gc : ℝ := 106 / 35 + (lnX - 1842 / 1000 + 940 / 100) / (8482590 / 10 ^ 6 : ℝ) + 96861769 / 10 ^ 6
  have hC_nn : 0 ≤ C := by dsimp only [C]; linarith only [hlnX_eff0]
  have hGc_nn : 0 ≤ Gc := by dsimp only [Gc]; linarith only [hlnX_eff0]
  have hα_hi : α ≤ 768 / 1225 := by
    dsimp only [α]
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / 701 := div_nonneg (Nat.cast_nonneg r) (by norm_num)
    linarith only [hr0]
  have hα_sieve : α ≤ 768 / 1225 - (3 / 4 : ℝ) *
      (∑ pr ∈ (primeCandsIn 8 701).filter (· ≤ 701) ∪ (primeCandsIn 8 701).filter (fun p => ¬ p ≤ 701),
        1 / (pr : ℝ) ^ 2) - (r : ℝ) / (701 : ℝ) := by
    rw [hsp_union']
    dsimp only [α]
    linarith only [hsq701]
  -- Stern-Brocot leaves
  obtain ⟨hok, hpw, htel, hnd1, hnd2⟩ := sbLeaves_spec (by omega : 1 ≤ K)
  let xPt : ℕ × ℕ → ℝ := fun p => max (69 / 125 : ℝ) (Real.sqrt ((p.2 : ℝ) / (p.1 : ℝ)))
  let xMid : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun e =>
    max (69 / 125 : ℝ) (Real.sqrt (((e.1.2 + e.2.2 : ℕ) : ℝ) / ((e.1.1 + e.2.1 : ℕ) : ℝ)))
  -- Ordering of xPt / xMid on any leaf
  have hleaf_ord : ∀ e ∈ sbLeaves K,
      (69 / 125 : ℝ) ≤ xPt e.2 ∧ xPt e.2 ≤ xMid e ∧ xMid e ≤ xPt e.1 ∧ xPt e.1 ≤ 1 := by
    intro e he
    obtain ⟨hk1, _, hh1, _, hk2, _, hh2, _, hdet, _, _, _⟩ := hok e he
    have hh1R : (0 : ℝ) < (e.1.1 : ℝ) := by exact_mod_cast (by omega : 0 < e.1.1)
    have hh2R : (0 : ℝ) < (e.2.1 : ℝ) := by exact_mod_cast (by omega : 0 < e.2.1)
    have h12 : (0 : ℝ) < ((e.1.1 + e.2.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < e.1.1 + e.2.1)
    have hdetR : (e.2.1 : ℝ) * (e.1.2 : ℝ) = (e.1.1 : ℝ) * (e.2.2 : ℝ) + 1 := by exact_mod_cast hdet
    have hq1 : (e.2.2 : ℝ) / (e.2.1 : ℝ) ≤ ((e.1.2 + e.2.2 : ℕ) : ℝ) / ((e.1.1 + e.2.1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hh2R h12]; push_cast; linarith only [hdetR]
    have hq2 : ((e.1.2 + e.2.2 : ℕ) : ℝ) / ((e.1.1 + e.2.1 : ℕ) : ℝ) ≤ (e.1.2 : ℝ) / (e.1.1 : ℝ) := by
      rw [div_le_div_iff₀ h12 hh1R]; push_cast; linarith only [hdetR]
    have hq3 : (e.1.2 : ℝ) / (e.1.1 : ℝ) ≤ 1 := by
      rw [div_le_one hh1R]; exact_mod_cast hh1
    refine ⟨le_max_left _ _, max_le_max_left _ (Real.sqrt_le_sqrt hq1),
      max_le_max_left _ (Real.sqrt_le_sqrt hq2), max_le (by norm_num) ?_⟩
    exact (Real.sqrt_le_sqrt hq3).trans (by norm_num)
  -- Helper: apply single_chart_bound on a single half-chart (h, k) on [a, c] with G_a, G_c bounds
  have hhalf_bound : ∀ (h k : ℕ) (a c Ga Gc_gap : ℝ) (has_right : Bool),
      1 ≤ k → k ≤ K → k ≤ h → h ≤ 4 * k → h.Coprime k →
      (69 / 125 : ℝ) ≤ a → a ≤ c → c ≤ 1 →
      0 ≤ Ga → 0 ≤ Gc_gap →
      (a < c → (h : ℝ) * a + (k : ℝ) / a - 2 * Real.sqrt ((h : ℝ) * (k : ℝ)) ≤ Ga) →
      (a < c → has_right = false → c * Real.sqrt (s : ℝ) ≤ xStar h k (s + w : ℕ)) →
      (a < c → has_right = true → (h : ℝ) * c + (k : ℝ) / c - 2 * Real.sqrt ((h : ℝ) * (k : ℝ)) ≤ Gc_gap) →
      α * (w : ℝ) * Real.log (c / a) -
        (85 * (Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / ((k : ℝ) * Real.sqrt (k : ℝ))) +
          C * ((5515 / 10000 : ℝ) * (n : ℝ) * (Ga + if has_right then Gc_gap else 0) +
            (k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125))) +
          (if has_right then 2 * Gc else Gc)) ≤
        ((chartSet n s w (a * Real.sqrt (s : ℝ)) (c * Real.sqrt (s : ℝ))).card : ℝ) := by
    intro h k a c Ga Gc_gap has_right hk1 hkK hh1 hh4 hcop ha69 hac hc1 hGa0 hGc0 hGa_le hR_no hR_yes
    rcases hac.eq_or_lt with rfl | hlt
    · rw [div_self (by linarith only [ha69]), Real.log_one, mul_zero, zero_sub]
      have h1 : 0 ≤ (if has_right then Gc_gap else 0) := by split_ifs <;> linarith only [hGc0]
      have h2 : 0 ≤ (if has_right then 2 * Gc else Gc) := by split_ifs <;> linarith only [hGc_nn]
      have hpos_cost : 0 ≤ 85 * (Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / ((k : ℝ) * Real.sqrt (k : ℝ))) +
          C * ((5515 / 10000 : ℝ) * (n : ℝ) * (Ga + if has_right then Gc_gap else 0) +
            (k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125))) +
          (if has_right then 2 * Gc else Gc) :=
        add_nonneg (add_nonneg
          (mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _))))
          (mul_nonneg hC_nn (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnpos.le) (add_nonneg hGa0 h1))
            (div_nonneg (mul_nonneg (Nat.cast_nonneg k) hw0.le) (mul_nonneg (mul_nonneg (by norm_num) hnpos.le) (by norm_num)))))) h2
      linarith only [hpos_cost, Nat.cast_nonneg (α := ℝ) (chartSet n s w (a * Real.sqrt (s : ℝ)) (a * Real.sqrt (s : ℝ))).card]
    · have hh : 0 < h := by omega
      have hk : 0 < k := by omega
      have ha_pos : 0 < a := by linarith only [ha69]
      have hc_pos : 0 < c := by linarith only [ha_pos, hlt]
      set A := a * Real.sqrt (s : ℝ)
      set D := c * Real.sqrt (s : ℝ)
      have hA_lo : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) ≤ A := mul_le_mul_of_nonneg_right ha69 hR_pos.le
      have hAD : A ≤ D := mul_le_mul_of_nonneg_right hac hR_pos.le
      have hD_hi : D ≤ Real.sqrt (s : ℝ) := by
        dsimp only [D]
        have := mul_le_mul_of_nonneg_right hc1 hR_pos.le
        linarith only [this]
      have hX_A := sb_side_lt_X hn160 hnU hs1 hs2 hwn hk1 hkK hh1 hh4 ha69 (hac.trans hc1)
      have hX_D := sb_side_lt_X hn160 hnU hs1 hs2 hwn hk1 hkK hh1 hh4 (ha69.trans hac) hc1
      set H_val : ℝ := Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / ((k : ℝ) * Real.sqrt (k : ℝ))
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hq_pos : 0 < (k : ℝ) * Real.sqrt (k : ℝ) := mul_pos hkR (Real.sqrt_pos.mpr hkR)
      have hH_valid : 2 * Lval h k (s + w : ℕ) + 1 ≤ 4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H_val ^ 2 := by
        refine H_sq_valid (q_hk := (k : ℝ) * Real.sqrt (k : ℝ)) hn160 hs2 hwn hh hk hq_pos ?_ ?_
        · rw [mul_pow, show Real.sqrt (k : ℝ) ^ 4 = (Real.sqrt (k : ℝ) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hkR.le]
          have hkh : (k : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
          have h1 : (k : ℝ) ^ 2 ≤ (h : ℝ) * (k : ℝ) := by nlinarith only [hkh, hkR]
          have h2 : ((k : ℝ) ^ 2) ^ 3 ≤ ((h : ℝ) * (k : ℝ)) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) h1 3
          linarith only [h2, show (k : ℝ) ^ 4 * (k : ℝ) ^ 2 = ((k : ℝ) ^ 2) ^ 3 by ring]
        · dsimp only [H_val]; rw [div_mul_cancel₀ _ hq_pos.ne']
      -- Left endpoint sieveErr bound
      have hEpL : ∑ i ∈ range X_max,
          (if mMin h k s A D ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) A
           then sieveErr (i + 1) else 0) ≤
          C * ((5515 / 10000 : ℝ) * (n : ℝ) * Ga + (k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125))) + Gc := by
        have hm_le_g : mMin h k s A D ≤ gCurve h k (s + w : ℕ) A :=
          (mMin_mono_S hh hk hs0 (by rw [Nat.cast_add]; linarith only [hw0]) (mul_pos ha_pos hR_pos) hAD).trans
            (mMin_le_gCurve hh hk hsw0 (mul_pos ha_pos hR_pos) ⟨le_rfl, hAD⟩)
        have hse := sieveErr_interval_bound (X := X_max) (X_hi := (X_max : ℝ))
          (lnX_eff := lnX - 1842 / 1000) (lnX_g := lnX - 1842 / 1000 + 940 / 100)
          mRow5209_mem hm_le_g hX_A.le hlnX_eff0 (by linarith only [hlogX])
          (by linarith only [hlnX_eff0]) (by linarith only [hlogX])
        have hlen := left_ep_len_bound (w := w) hn160 hs1 hs2 hh hk ha_pos hac
        have hlen2 : gCurve h k (s + w : ℕ) A - mMin h k s A D ≤
            (5515 / 10000 : ℝ) * (n : ℝ) * Ga + (k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125)) := by
          have h1 := mul_le_mul_of_nonneg_left (hGa_le hlt)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5515 / 10000) hnpos.le)
          have h2 : (k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * a) ≤
              (k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125)) :=
            div_le_div_of_nonneg_left (mul_nonneg hkR.le hw0.le)
              (mul_pos (mul_pos (by norm_num) hnpos) (by norm_num))
              (mul_le_mul_of_nonneg_left ha69 (mul_nonneg (by norm_num) hnpos.le))
          linarith only [hlen, h1, h2]
        have hmul := mul_le_mul_of_nonneg_left hlen2 hC_nn
        dsimp only [C, Gc, mRow5209] at hse hmul ⊢
        linarith only [hse, hmul]
      -- Right endpoint sieveErr bound
      have hEpR : (if D ≤ xStar h k (s + w : ℕ) then (0 : ℝ) else
          ∑ i ∈ range X_max,
            (if mMin h k (s + w : ℕ) A D ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ gCurve h k (s + w : ℕ) D
             then sieveErr (i + 1) else 0)) ≤
          if has_right then C * ((5515 / 10000 : ℝ) * (n : ℝ) * Gc_gap) + Gc else 0 := by
        cases has_right
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [if_pos (hR_no hlt rfl)]
        · simp only [↓reduceIte]
          by_cases hDle : D ≤ xStar h k (s + w : ℕ)
          · rw [if_pos hDle]
            exact add_nonneg (mul_nonneg hC_nn (mul_nonneg (mul_nonneg (by norm_num) hnpos.le) hGc0)) hGc_nn
          · rw [if_neg hDle]
            have hm_le_g : mMin h k (s + w : ℕ) A D ≤ gCurve h k (s + w : ℕ) D :=
              mMin_le_gCurve hh hk hsw0 (mul_pos ha_pos hR_pos) ⟨hAD, le_rfl⟩
            have hse := sieveErr_interval_bound (X := X_max) (X_hi := (X_max : ℝ))
              (lnX_eff := lnX - 1842 / 1000) (lnX_g := lnX - 1842 / 1000 + 940 / 100)
              mRow5209_mem hm_le_g hX_D.le hlnX_eff0 (by linarith only [hlogX])
              (by linarith only [hlnX_eff0]) (by linarith only [hlogX])
            have hlen := right_ep_len_bound hn160 hs1 hs2 hh hk ha_pos hac hDle
            have hlen2 : gCurve h k (s + w : ℕ) D - mMin h k (s + w : ℕ) A D ≤
                (5515 / 10000 : ℝ) * (n : ℝ) * Gc_gap :=
              hlen.trans (mul_le_mul_of_nonneg_left (hR_yes hlt rfl) (mul_nonneg (by norm_num) hnpos.le))
            have hmul := mul_le_mul_of_nonneg_left hlen2 hC_nn
            dsimp only [C, Gc, mRow5209] at hse hmul ⊢
            linarith only [hse, hmul]
      -- Apply single_chart_bound
      have hHnn : 0 ≤ H_val := div_nonneg (Real.sqrt_nonneg _) hq_pos.le
      have hsc := single_chart_bound (H_val := H_val) (T_val := Real.sqrt ((w : ℝ) / ((h : ℝ) * (k : ℝ))))
        hn160 hs1 hs2 hw1 hwn hh hk hcop hA_lo hAD hD_hi hX_A hX_D
        (by norm_num : 0 < 701) hsp_disj'
        (fun pr hpr h7 h701 => by rw [hsp_union']; exact mem_primeCandsIn_of_prime hpr (by omega) h701)
        (fun pr hpr => pos_of_mem_primeCandsIn (by norm_num) (mem_filter.mp hpr).1)
        (fun pr hpr => pos_of_mem_primeCandsIn (by norm_num) (mem_filter.mp hpr).1)
        hr_all hα0 hα_hi hα_sieve hHnn hH_valid
        (Real.sqrt_nonneg _) le_rfl hEpL hEpR
      have hDA_eq : D / A = c / a := by dsimp only [A, D]; rw [mul_div_mul_right _ _ hR_pos.ne']
      rw [hDA_eq, hPhi_zero, mul_zero, zero_mul, add_zero] at hsc
      have hη_le1 : (if D ≤ xStar h k (s : ℕ) then (1 / 2 : ℝ) else 1) ≤ 1 := by
        split_ifs <;> norm_num
      have hcnt122 : (((primeCandsIn 8 701).filter (· ≤ 701)).card : ℝ) ≤ 122 := by exact_mod_cast hsp_cnt'
      have hH_le85 : (if D ≤ xStar h k (s : ℕ) then (1 / 2 : ℝ) else 1) *
          ((2692 / 1000 + 2 * (((primeCandsIn 8 701).filter (· ≤ 701)).card : ℝ) / 3) * H_val) ≤ 85 * H_val := by
        have h1 : 2692 / 1000 + 2 * (((primeCandsIn 8 701).filter (· ≤ 701)).card : ℝ) / 3 ≤ 85 := by
          linarith only [hcnt122]
        have h2 := mul_le_mul_of_nonneg_right h1 hHnn
        have h3 := mul_le_mul_of_nonneg_right hη_le1
          (mul_nonneg (add_nonneg (by norm_num : (0 : ℝ) ≤ 2692 / 1000)
            (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg ((primeCandsIn 8 701).filter (· ≤ 701)).card))
              (by norm_num : (0 : ℝ) ≤ 3))) hHnn)
        linarith only [h2, h3]
      cases has_right <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsc ⊢ <;> linarith only [hsc, hH_le85]
  -- Per-leaf combined bound (left half-chart + right half-chart)
  let cost1 : ℕ × ℕ → ℝ := fun p =>
    85 * (Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / ((p.2 : ℝ) * Real.sqrt (p.2 : ℝ))) +
    C * ((5515 / 10000 : ℝ) * (n : ℝ) * (1 / (4 * (p.2 : ℝ) * (K : ℝ) ^ 2)) +
      (p.2 : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125))) + Gc
  let cost2 : ℕ × ℕ → ℝ := fun p =>
    85 * (Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / ((p.2 : ℝ) * Real.sqrt (p.2 : ℝ))) +
    C * ((5515 / 10000 : ℝ) * (n : ℝ) * (1 / (2 * (p.2 : ℝ) * (K : ℝ) ^ 2)) +
      (p.2 : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125))) + 2 * Gc
  have hleaf_bound : ∀ e ∈ sbLeaves K,
      α * (w : ℝ) * (Real.log (xPt e.1) - Real.log (xPt e.2)) - (cost1 e.1 + cost2 e.2) ≤
        ((chartSet n s w (xMid e * Real.sqrt (s : ℝ)) (xPt e.1 * Real.sqrt (s : ℝ))).card : ℝ) +
        ((chartSet n s w (xPt e.2 * Real.sqrt (s : ℝ)) (xMid e * Real.sqrt (s : ℝ))).card : ℝ) := by
    intro e he
    obtain ⟨hk1, hk1K, hh1l, hh1u, hk2, hk2K, hh2l, hh2u, hdet, hK_lt, _, _⟩ := hok e he
    obtain ⟨h69, h2M, hM1, h1_le⟩ := hleaf_ord e he
    have hcop1 : e.1.1.Coprime e.1.2 := by
      rw [← Nat.isCoprime_iff_coprime]
      refine ⟨-((e.2.2 : ℤ)), (e.2.1 : ℤ), ?_⟩
      have : (e.2.1 : ℤ) * (e.1.2 : ℤ) = (e.1.1 : ℤ) * (e.2.2 : ℤ) + 1 := by exact_mod_cast hdet
      linarith
    have hcop2 : e.2.1.Coprime e.2.2 := by
      rw [← Nat.isCoprime_iff_coprime]
      refine ⟨(e.1.2 : ℤ), -((e.1.1 : ℤ)), ?_⟩
      have : (e.2.1 : ℤ) * (e.1.2 : ℤ) = (e.1.1 : ℤ) * (e.2.2 : ℤ) + 1 := by exact_mod_cast hdet
      linarith
    have hL := hhalf_bound e.1.1 e.1.2 (xMid e) (xPt e.1)
      (1 / (4 * (e.1.2 : ℝ) * (K : ℝ) ^ 2)) 0 false
      hk1 hk1K hh1l hh1u hcop1 (h69.trans h2M) hM1 h1_le (by positivity) le_rfl
      (fun hlt => by
        -- xMid e < xPt e.1 implies xPt e.1 = √(k1/h1) and √((k1+k2)/(h1+h2)) ≤ xMid e ≤ √(k1/h1)
        have hM_le_s1 : xMid e ≤ Real.sqrt ((e.1.2 : ℝ) / (e.1.1 : ℝ)) := by
          have : 69 / 125 < xPt e.1 := lt_of_le_of_lt (h69.trans h2M) hlt
          dsimp only [xPt] at this hM1 ⊢
          have hgt : (69 / 125 : ℝ) < Real.sqrt ((e.1.2 : ℝ) / (e.1.1 : ℝ)) := by
            by_contra! hle
            rw [max_eq_left hle] at this; linarith
          rwa [max_eq_right hgt.le] at hM1
        have hsM_le : Real.sqrt (((e.1.2 + e.2.2 : ℕ) : ℝ) / ((e.1.1 + e.2.1 : ℕ) : ℝ)) ≤ xMid e :=
          le_max_right _ _
        have hsM_pos : 0 < Real.sqrt (((e.1.2 + e.2.2 : ℕ) : ℝ) / ((e.1.1 + e.2.1 : ℕ) : ℝ)) :=
          Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (by omega : 0 < e.1.2 + e.2.2))
            (by exact_mod_cast (by omega : 0 < e.1.1 + e.2.1)))
        have hanti := gCurve_anti_left (h := e.1.1) (k := e.1.2) (S := 1)
          (by omega) (by omega) one_pos hsM_pos hsM_le
          (by unfold xStar; simpa using hM_le_s1)
        unfold gCurve at hanti
        simp only [mul_one] at hanti
        have hgap := sb_mediant_gap_left hk1 hh1l hk2 hh2l hdet (by omega : 0 < K) hK_lt
        linarith only [hanti, hgap])
      (fun hlt _ => by
        have hgt : (69 / 125 : ℝ) < Real.sqrt ((e.1.2 : ℝ) / (e.1.1 : ℝ)) := by
          have : 69 / 125 < xPt e.1 := lt_of_le_of_lt (h69.trans h2M) hlt
          dsimp only [xPt] at this
          by_contra! hle; rw [max_eq_left hle] at this; linarith
        have hx1 : xPt e.1 = Real.sqrt ((e.1.2 : ℝ) / (e.1.1 : ℝ)) := max_eq_right hgt.le
        rw [hx1]
        unfold xStar
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        have hs_le : (s : ℝ) ≤ ((s + w : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith
        have hrew : (e.1.2 : ℝ) / (e.1.1 : ℝ) * (s : ℝ) = (e.1.2 : ℝ) * (s : ℝ) / (e.1.1 : ℝ) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (fun _ h => by cases h)
    have hR := hhalf_bound e.2.1 e.2.2 (xPt e.2) (xMid e)
      (1 / (4 * (e.2.2 : ℝ) * (K : ℝ) ^ 2)) (1 / (4 * (e.2.2 : ℝ) * (K : ℝ) ^ 2)) true
      hk2 hk2K hh2l hh2u hcop2 h69 h2M (hM1.trans h1_le) (by positivity) (by positivity)
      (fun hlt => by
        have hgtM : (69 / 125 : ℝ) < Real.sqrt (((e.1.2 + e.2.2 : ℕ) : ℝ) / ((e.1.1 + e.2.1 : ℕ) : ℝ)) := by
          have : 69 / 125 < xMid e := lt_of_le_of_lt h69 hlt
          dsimp only [xMid] at this
          by_contra! hle; rw [max_eq_left hle] at this; linarith
        have hxM : xMid e = Real.sqrt (((e.1.2 + e.2.2 : ℕ) : ℝ) / ((e.1.1 + e.2.1 : ℕ) : ℝ)) :=
          max_eq_right hgtM.le
        have hmono := gCurve_mono_right (h := e.2.1) (k := e.2.2) (S := 1)
          (x := xPt e.2) (y := Real.sqrt (((e.1.2 + e.2.2 : ℕ) : ℝ) / ((e.1.1 + e.2.1 : ℕ) : ℝ)))
          (by omega) (by omega) one_pos
          (by unfold xStar; rw [mul_one]; exact le_max_right (69 / 125 : ℝ) (Real.sqrt ((e.2.2 : ℝ) / (e.2.1 : ℝ))))
          (by rw [← hxM]; exact h2M)
        unfold gCurve at hmono; simp only [mul_one] at hmono
        have hgap := sb_mediant_gap_right hk1 hh1l hk2 hh2l hdet (by omega : 0 < K) hK_lt
        linarith only [hmono, hgap])
      (fun _ h => by cases h)
      (fun hlt _ => by
        have hgtM : (69 / 125 : ℝ) < Real.sqrt (((e.1.2 + e.2.2 : ℕ) : ℝ) / ((e.1.1 + e.2.1 : ℕ) : ℝ)) := by
          have : 69 / 125 < xMid e := lt_of_le_of_lt h69 hlt
          dsimp only [xMid] at this
          by_contra! hle; rw [max_eq_left hle] at this; linarith
        have hxM : xMid e = Real.sqrt (((e.1.2 + e.2.2 : ℕ) : ℝ) / ((e.1.1 + e.2.1 : ℕ) : ℝ)) :=
          max_eq_right hgtM.le
        rw [hxM]
        exact sb_mediant_gap_right hk1 hh1l hk2 hh2l hdet (by omega : 0 < K) hK_lt)
    have hlog_add : Real.log (xPt e.1 / xMid e) + Real.log (xMid e / xPt e.2) =
        Real.log (xPt e.1) - Real.log (xPt e.2) := by
      have hp1 : 0 < xPt e.1 := by linarith
      have hpM : 0 < xMid e := by linarith
      have hp2 : 0 < xPt e.2 := by linarith
      rw [Real.log_div hp1.ne' hpM.ne', Real.log_div hpM.ne' hp2.ne']
      ring
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hL
    simp only [↓reduceIte] at hR
    have hsum_half : 1 / (4 * (e.2.2 : ℝ) * (K : ℝ) ^ 2) + 1 / (4 * (e.2.2 : ℝ) * (K : ℝ) ^ 2) =
        1 / (2 * (e.2.2 : ℝ) * (K : ℝ) ^ 2) := by ring
    rw [hsum_half] at hR
    dsimp only [cost1, cost2]
    linarith [show α * (w : ℝ) * Real.log (xPt e.1 / xMid e) + α * (w : ℝ) * Real.log (xMid e / xPt e.2) =
      α * (w : ℝ) * (Real.log (xPt e.1) - Real.log (xPt e.2)) by rw [← mul_add, hlog_add]]
  -- Pairwise disjointness of all half-charts
  let halfCharts : List (ℝ × ℝ) :=
    (sbLeaves K).flatMap (fun e => [(xMid e * Real.sqrt (s : ℝ), xPt e.1 * Real.sqrt (s : ℝ)),
      (xPt e.2 * Real.sqrt (s : ℝ), xMid e * Real.sqrt (s : ℝ))])
  have hpw_half : halfCharts.Pairwise (fun I J => J.2 ≤ I.1) := by
    have haux : ∀ M : List ((ℕ × ℕ) × (ℕ × ℕ)),
        (∀ e ∈ M, e ∈ sbLeaves K) →
        M.Pairwise (fun e₁ e₂ => e₁.2.1 * e₂.1.2 ≤ e₂.1.1 * e₁.2.2) →
        (M.flatMap (fun e => [(xMid e * Real.sqrt (s : ℝ), xPt e.1 * Real.sqrt (s : ℝ)),
          (xPt e.2 * Real.sqrt (s : ℝ), xMid e * Real.sqrt (s : ℝ))])).Pairwise (fun I J => J.2 ≤ I.1) := by
      intro M
      induction M with
      | nil => intros; simp
      | cons e tl ih =>
        intro hmem hpwM
        rw [List.pairwise_cons] at hpwM
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.pairwise_cons]
        have he_ord := hleaf_ord e (hmem e List.mem_cons_self)
        have htl_pw := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hpwM.2
        have hcross : ∀ e' ∈ tl, xPt e'.1 ≤ xPt e.2 := by
          intro e' he'
          have hle := hpwM.1 e' he'
          obtain ⟨_, _, _, _, hk2e, _, hh2e, _⟩ := hok e (hmem e List.mem_cons_self)
          obtain ⟨hk1e', _, hh1e', _⟩ := hok e' (hmem e' (List.mem_cons_of_mem _ he'))
          have hdiv : (e'.1.2 : ℝ) / (e'.1.1 : ℝ) ≤ (e.2.2 : ℝ) / (e.2.1 : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < e'.1.1))
              (by exact_mod_cast (by omega : 0 < e.2.1))]
            have : (e.2.1 : ℝ) * (e'.1.2 : ℝ) ≤ (e'.1.1 : ℝ) * (e.2.2 : ℝ) := by exact_mod_cast hle
            linarith only [this]
          exact max_le_max_left _ (Real.sqrt_le_sqrt hdiv)
        refine ⟨?_, ?_, htl_pw⟩
        · intro J hJ
          rcases List.mem_cons.mp hJ with rfl | hJtl
          · exact le_rfl
          · rw [List.mem_flatMap] at hJtl
            obtain ⟨e', he', hJe'⟩ := hJtl
            have hc := hcross e' he'
            have ho' := hleaf_ord e' (hmem e' (List.mem_cons_of_mem _ he'))
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hJe'
            rcases hJe' with rfl | rfl
            · exact mul_le_mul_of_nonneg_right (hc.trans he_ord.2.1) hR_pos.le
            · exact mul_le_mul_of_nonneg_right ((ho'.2.2.1.trans hc).trans he_ord.2.1) hR_pos.le
        · intro J hJ
          rw [List.mem_flatMap] at hJ
          obtain ⟨e', he', hJe'⟩ := hJ
          have hc := hcross e' he'
          have ho' := hleaf_ord e' (hmem e' (List.mem_cons_of_mem _ he'))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hJe'
          rcases hJe' with rfl | rfl
          · exact mul_le_mul_of_nonneg_right hc hR_pos.le
          · exact mul_le_mul_of_nonneg_right (ho'.2.2.1.trans hc) hR_pos.le
    exact haux (sbLeaves K) (fun _ h => h) hpw
  have hsum_target := sum_chartSet_le_target (n := n) (s := s) (w := w) halfCharts hpw_half
  -- Sum hleaf_bound over sbLeaves K
  have hsum_leaves :
      α * (w : ℝ) * ((sbLeaves K).map (fun e => Real.log (xPt e.1) - Real.log (xPt e.2))).sum -
        (((sbLeaves K).map (fun e => cost1 e.1)).sum + ((sbLeaves K).map (fun e => cost2 e.2)).sum) ≤
      ((halfCharts.map (fun I => (chartSet n s w I.1 I.2).card)).sum : ℝ) := by
    have haux : ∀ M : List ((ℕ × ℕ) × (ℕ × ℕ)),
        (∀ e ∈ M, α * (w : ℝ) * (Real.log (xPt e.1) - Real.log (xPt e.2)) - (cost1 e.1 + cost2 e.2) ≤
          ((chartSet n s w (xMid e * Real.sqrt (s : ℝ)) (xPt e.1 * Real.sqrt (s : ℝ))).card : ℝ) +
          ((chartSet n s w (xPt e.2 * Real.sqrt (s : ℝ)) (xMid e * Real.sqrt (s : ℝ))).card : ℝ)) →
        α * (w : ℝ) * (M.map (fun e => Real.log (xPt e.1) - Real.log (xPt e.2))).sum -
          ((M.map (fun e => cost1 e.1)).sum + (M.map (fun e => cost2 e.2)).sum) ≤
        (((M.flatMap (fun e => [(xMid e * Real.sqrt (s : ℝ), xPt e.1 * Real.sqrt (s : ℝ)),
          (xPt e.2 * Real.sqrt (s : ℝ), xMid e * Real.sqrt (s : ℝ))])).map
          (fun I => (chartSet n s w I.1 I.2).card)).sum : ℝ) := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons e tl ih =>
        intro hall
        have h1 := hall e List.mem_cons_self
        have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.cons_append,
          List.nil_append, Nat.cast_add]
        linarith
    exact haux (sbLeaves K) hleaf_bound
  -- Telescope log sum to Real.log (125 / 69)
  have htel_log : ((sbLeaves K).map (fun e => Real.log (xPt e.1) - Real.log (xPt e.2))).sum =
      Real.log (125 / 69) := by
    rw [htel (fun p => Real.log (xPt p))]
    have h1 : xPt (1, 1) = 1 := by
      dsimp only [xPt]; norm_num
    have h4 : xPt (4, 1) = 69 / 125 := by
      dsimp only [xPt]
      have : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
      rw [show ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 by norm_num, this]
      norm_num
    rw [h1, h4, Real.log_one, zero_sub, ← Real.log_inv]
    congr 1; norm_num
  rw [htel_log] at hsum_leaves
  -- Bound cost sums via sbBox K!
  have hcost1_le : ((sbLeaves K).map (fun e => cost1 e.1)).sum ≤ ∑ p ∈ sbBox K, cost1 p := by
    rw [show (sbLeaves K).map (fun e => cost1 e.1) = ((sbLeaves K).map Prod.fst).map cost1 by
      rw [List.map_map]; rfl]
    refine list_map_sum_le_finset _ (sbBox K) cost1 hnd1 ?_ (fun p _ => by dsimp only [cost1]; positivity)
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨hk1, hk1K, hh1l, hh1u, _⟩ := hok e he
    exact mem_sbBox hk1 hk1K hh1l hh1u
  have hcost2_le : ((sbLeaves K).map (fun e => cost2 e.2)).sum ≤ ∑ p ∈ sbBox K, cost2 p := by
    rw [show (sbLeaves K).map (fun e => cost2 e.2) = ((sbLeaves K).map Prod.snd).map cost2 by
      rw [List.map_map]; rfl]
    refine list_map_sum_le_finset _ (sbBox K) cost2 hnd2 ?_ (fun p _ => by dsimp only [cost2]; positivity)
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨_, _, _, _, hk2, hk2K, hh2l, hh2u, _⟩ := hok e he
    exact mem_sbBox hk2 hk2K hh2l hh2u
  -- Evaluate the sbBox K cost sums
  obtain ⟨hB1, hB_inv, hB_k, hB_sqrt⟩ := sbBox_sums hK5
  have hbox_tot : (∑ p ∈ sbBox K, cost1 p) + (∑ p ∈ sbBox K, cost2 p) ≤
      (85 * (Real.sqrt ((552 / 1000 : ℝ) / (N : ℝ)) / phi_lo) * (16 * Real.sqrt (K : ℝ)) +
        C * ((5515 / 10000 : ℝ) / phi_lo * (3 / (K : ℝ)) + 14 * (K : ℝ) ^ 3 / (N : ℝ)) +
        6 * (K : ℝ) ^ 2 * Gc / (phi_lo * (N : ℝ))) * (w : ℝ) := by
    rw [← sum_add_distrib]
    have hsplit : ∑ p ∈ sbBox K, (cost1 p + cost2 p) =
        (170 * Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ))) * (∑ p ∈ sbBox K, (1 : ℝ) / ((p.2 : ℝ) * Real.sqrt (p.2 : ℝ))) +
        C * ((5515 / 10000 : ℝ) * (n : ℝ) * (3 / (4 * (K : ℝ) ^ 2))) * (∑ p ∈ sbBox K, (1 : ℝ) / (p.2 : ℝ)) +
        C * (2 * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125))) * (∑ p ∈ sbBox K, (p.2 : ℝ)) +
        (3 * Gc) * (∑ _p ∈ sbBox K, (1 : ℝ)) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      dsimp only [cost1, cost2]; ring
    rw [hsplit]
    have hNR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
    have hT1 : (170 * Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ))) *
        (∑ p ∈ sbBox K, (1 : ℝ) / ((p.2 : ℝ) * Real.sqrt (p.2 : ℝ))) ≤
        85 * (Real.sqrt ((552 / 1000 : ℝ) / (N : ℝ)) / phi_lo) * (16 * Real.sqrt (K : ℝ)) * (w : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hB_sqrt
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 170) (Real.sqrt_nonneg ((552 / 1000 : ℝ) * (n : ℝ))))
      have hsqrt_le : Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) ≤
          Real.sqrt ((552 / 1000 : ℝ) / (N : ℝ)) * (n : ℝ) := by
        have hrew : Real.sqrt ((552 / 1000 : ℝ) / (N : ℝ)) * (n : ℝ) =
            Real.sqrt ((552 / 1000 : ℝ) / (N : ℝ) * (n : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (div_nonneg (by norm_num) hNpos.le), Real.sqrt_sq hnpos.le]
        rw [hrew]
        apply Real.sqrt_le_sqrt
        have hmulN : (552 / 1000 : ℝ) * (n : ℝ) * (N : ℝ) ≤ (552 / 1000 : ℝ) * (n : ℝ) ^ 2 := by
          nlinarith only [hNR, hnpos]
        rw [show (552 / 1000 : ℝ) / (N : ℝ) * (n : ℝ) ^ 2 = ((552 / 1000 : ℝ) * (n : ℝ) ^ 2) / (N : ℝ) by ring,
          le_div_iff₀ hNpos]
        linarith only [hmulN]
      have hn_le_w : (n : ℝ) ≤ (w : ℝ) / phi_lo := (le_div_iff₀ hphi_pos).mpr (by linarith only [hw_lo])
      have h2 : Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) ≤
          (Real.sqrt ((552 / 1000 : ℝ) / (N : ℝ)) / phi_lo) * (w : ℝ) := by
        calc Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ))
            ≤ Real.sqrt ((552 / 1000 : ℝ) / (N : ℝ)) * ((w : ℝ) / phi_lo) :=
              hsqrt_le.trans (mul_le_mul_of_nonneg_left hn_le_w (Real.sqrt_nonneg _))
          _ = (Real.sqrt ((552 / 1000 : ℝ) / (N : ℝ)) / phi_lo) * (w : ℝ) := by ring
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 170))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Real.sqrt_nonneg (K : ℝ)))
      linarith only [h1, h3]
    have hT2 : C * ((5515 / 10000 : ℝ) * (n : ℝ) * (3 / (4 * (K : ℝ) ^ 2))) *
        (∑ p ∈ sbBox K, (1 : ℝ) / (p.2 : ℝ)) ≤
        C * ((5515 / 10000 : ℝ) / phi_lo * (3 / (K : ℝ))) * (w : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hB_inv
        (mul_nonneg hC_nn (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5515 / 10000) hnpos.le)
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (K : ℝ))))))
      have hn_le_w : (n : ℝ) ≤ (w : ℝ) / phi_lo := (le_div_iff₀ hphi_pos).mpr (by linarith only [hw_lo])
      have hrew : C * ((5515 / 10000 : ℝ) * (n : ℝ) * (3 / (4 * (K : ℝ) ^ 2))) * (4 * (K : ℝ)) =
          C * ((5515 / 10000 : ℝ) * (3 / (K : ℝ))) * (n : ℝ) := by
        field_simp [hKR.ne']
      rw [hrew] at h1
      have h2 : C * ((5515 / 10000 : ℝ) * (3 / (K : ℝ))) * (n : ℝ) ≤
          C * ((5515 / 10000 : ℝ) * (3 / (K : ℝ))) * ((w : ℝ) / phi_lo) :=
        mul_le_mul_of_nonneg_left hn_le_w (mul_nonneg hC_nn (mul_nonneg (by norm_num) (div_nonneg (by norm_num) hKR.le)))
      linarith only [h1, h2, show C * ((5515 / 10000 : ℝ) * (3 / (K : ℝ))) * ((w : ℝ) / phi_lo) =
        C * ((5515 / 10000 : ℝ) / phi_lo * (3 / (K : ℝ))) * (w : ℝ) by ring]
    have hT3 : C * (2 * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125))) * (∑ p ∈ sbBox K, (p.2 : ℝ)) ≤
        C * (14 * (K : ℝ) ^ 3 / (N : ℝ)) * (w : ℝ) := by
      have hden1 : (0 : ℝ) < (551 / 1000 : ℝ) * (n : ℝ) * (69 / 125) :=
        mul_pos (mul_pos (by norm_num) hnpos) (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left hB_k (mul_nonneg hC_nn (div_nonneg (mul_nonneg zero_le_two hw0.le) hden1.le))
      have h2 : (2 * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125))) * (2 * (K : ℝ) ^ 3) ≤
          (14 * (K : ℝ) ^ 3 / (N : ℝ)) * (w : ℝ) := by
        have hL : (2 * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125))) * (2 * (K : ℝ) ^ 3) =
            (4 * ((K : ℝ) ^ 3 * (w : ℝ))) / ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125)) := by ring
        have hR : (14 * (K : ℝ) ^ 3 / (N : ℝ)) * (w : ℝ) = (14 * ((K : ℝ) ^ 3 * (w : ℝ))) / (N : ℝ) := by ring
        rw [hL, hR, div_le_div_iff₀ hden1 hNpos]
        have hconst : (4 : ℝ) * (N : ℝ) ≤ 14 * ((551 / 1000 : ℝ) * (n : ℝ) * (69 / 125)) := by linarith only [hNR, hnpos]
        have hprod := mul_le_mul_of_nonneg_right hconst (mul_nonneg (pow_nonneg hKR.le 3) hw0.le)
        linarith only [hprod]
      have h3 := mul_le_mul_of_nonneg_left h2 hC_nn
      linarith only [h1, h3]
    have hT4 : (3 * Gc) * (∑ _p ∈ sbBox K, (1 : ℝ)) ≤ 6 * (K : ℝ) ^ 2 * Gc / (phi_lo * (N : ℝ)) * (w : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hB1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hGc_nn)
      have h2 : (1 : ℝ) ≤ (w : ℝ) / (phi_lo * (N : ℝ)) := by
        rw [one_le_div (mul_pos hphi_pos hNpos)]
        have := mul_le_mul_of_nonneg_left hNR hphi_pos.le
        linarith only [this, hw_lo]
      have h3 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg (K : ℝ))) hGc_nn)
      linarith only [h1, h3, show 6 * (K : ℝ) ^ 2 * Gc * ((w : ℝ) / (phi_lo * (N : ℝ))) =
        6 * (K : ℝ) ^ 2 * Gc / (phi_lo * (N : ℝ)) * (w : ℝ) by ring]
    linarith only [hT1, hT2, hT3, hT4]
  have harea : α * (594207 / 1000000 : ℝ) * (w : ℝ) ≤ α * (w : ℝ) * Real.log (125 / 69) := by
    have := mul_le_mul_of_nonneg_left log_125_div_69_lo (mul_nonneg hα0 hw0.le)
    linarith only [this]
  have htargetR : ((halfCharts.map (fun I => (chartSet n s w I.1 I.2).card)).sum : ℝ) ≤
      ((targetSet n s w).card : ℝ) := by exact_mod_cast hsum_target
  have hmargin_w := mul_le_mul_of_nonneg_right hmargin_le hw0.le
  have hfinal500 : (99 : ℝ) * (w : ℝ) ≤ 500 * ((targetSet n s w).card : ℝ) := by
    linarith only [hsum_leaves, hcost1_le, hcost2_le, hbox_tot, harea, htargetR, hmargin_w]
  exact_mod_cast hfinal500

/-! ### Totient lower bounds for U = 10^28 (P_next = 73) and U = 10^53 (P_next = 139) -/

private lemma prod_lt73_check :
    10 ^ 28 < (∏ p ∈ primeCandsIn 2 71, p) * 73 ∧
    1277 * (∏ p ∈ primeCandsIn 2 71, p) ≤ 10000 * (∏ p ∈ primeCandsIn 2 71, (p - 1)) := by
  decide +kernel

private lemma prod_lt139_check :
    10 ^ 53 < (∏ p ∈ primeCandsIn 2 137, p) * 139 ∧
    1121 * (∏ p ∈ primeCandsIn 2 137, p) ≤ 10000 * (∏ p ∈ primeCandsIn 2 137, (p - 1)) := by
  decide +kernel

lemma totient_ge_of_prod {n U P_next num den : ℕ}
    (hn : 1 ≤ n) (hnU : n ≤ U) (hP : 2 ≤ P_next) (hden : 0 < den)
    (hprod : U < (∏ p ∈ primeCandsIn 2 (P_next - 1), p) * P_next)
    (hrat : num * (∏ p ∈ primeCandsIn 2 (P_next - 1), p) ≤
      den * (∏ p ∈ primeCandsIn 2 (P_next - 1), (p - 1))) :
    ((num : ℝ) / (den : ℝ)) * (n : ℝ) ≤ (n.totient : ℝ) := by
  set S := primeCandsIn 2 (P_next - 1)
  have htot := totient_ratio_lower (U := U) (P_next := P_next) (S := S) hn hnU
    (fun p hp hlt => mem_primeCandsIn_of_prime hp hp.two_le (by omega))
    (fun p hp => by
      dsimp only [S] at hp
      rw [primeCandsIn, mem_filter, mem_Icc] at hp
      exact ⟨by omega, by omega⟩)
    hprod
  have hprod_eq : ∏ p ∈ S, (1 - 1 / (p : ℝ)) =
      ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := by dsimp only [S] at hp; rw [primeCandsIn, mem_filter, mem_Icc] at hp; exact hp.1.1
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, sub_div, div_self hpR.ne']
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    have : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => pos_of_mem_primeCandsIn (by norm_num) hp
    exact_mod_cast this
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hle_rat : (num : ℝ) / (den : ℝ) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    rw [hprod_eq, div_le_div_iff₀ hdenR hprod_pos]
    have hratR : ((num * (∏ p ∈ S, p) : ℕ) : ℝ) ≤ ((den * (∏ p ∈ S, (p - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hrat
    rw [Nat.cast_mul, Nat.cast_mul] at hratR
    linarith only [hratR]
  have hmul := mul_le_mul_of_nonneg_right hle_rat (Nat.cast_nonneg n)
  linarith

private lemma large_n_pow_checks :
    (4 * 1500 * 10 ^ 28) * 10 ^ 780 ≤ 11 ^ 780 ∧
    4 * 1500 * 10 ^ 28 < 701 ^ 12 ∧
    (4 * 3500 * 10 ^ 53) * 10 ^ 1420 ≤ 11 ^ 1420 ∧
    4 * 3500 * 10 ^ 53 < 701 ^ 21 := by
  decide +kernel

/-- Zero-table proof of `H3` for ALL `10^14 ≤ n < 10^53`! -/
theorem large_n_H3 :
    ∀ n s w : ℕ, 10 ^ 14 ≤ n → n < 10 ^ 53 →
      3037 * n ^ 2 ≤ 10000 * s → 10000 * s ≤ 3041 * n ^ 2 →
      n.totient ≤ w → w ≤ n →
      99 * w ≤ 500 * (targetSet n s w).card := by
  intro n s w hn_lo hn_hi hs1 hs2 htot hwn
  by_cases hmid : n ≤ 10 ^ 28
  · -- Range A: [10^14, 10^28], K = 1500, r = 11, eX = 780, phi_lo = 1277/10000
    have hphi := totient_ge_of_prod (U := 10 ^ 28) (P_next := 73) (num := 1277) (den := 10000)
      (by omega) hmid (by norm_num) (by norm_num) prod_lt73_check.1 prod_lt73_check.2
    have hw_lo : (1277 / 10000 : ℝ) * (n : ℝ) ≤ (w : ℝ) := by
      have : (n.totient : ℝ) ≤ (w : ℝ) := by exact_mod_cast htot
      linarith
    refine sb_range_H3 (N := 10 ^ 14) (U := 10 ^ 28) (K := 1500) (r := 11) (eX := 780)
      (phi_lo := 1277 / 10000) (by norm_num) (by norm_num) hn_lo hmid hs1 hs2 hw_lo hwn
      (by norm_num) large_n_pow_checks.1 large_n_pow_checks.2.1 ?_
    have hsq1 : Real.sqrt ((552 / 1000 : ℝ) / ((10 ^ 14 : ℕ) : ℝ)) ≤ 75 / 10 ^ 9 := by
      rw [Real.sqrt_le_left (by positivity)]; push_cast; norm_num
    have hsq2 : Real.sqrt ((1500 : ℕ) : ℝ) ≤ 39 := by
      rw [Real.sqrt_le_left (by positivity)]; push_cast; norm_num
    have hprod_sq : Real.sqrt ((552 / 1000 : ℝ) / ((10 ^ 14 : ℕ) : ℝ)) * Real.sqrt ((1500 : ℕ) : ℝ) ≤
        (75 / 10 ^ 9 : ℝ) * 39 :=
      mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
    push_cast at hprod_sq ⊢
    refine ⟨by norm_num, by norm_num, ?_⟩
    nlinarith
  · -- Range B: [10^28, 10^53), K = 3500, r = 20, eX = 1420, phi_lo = 1121/10000
    push Not at hmid
    have hphi := totient_ge_of_prod (U := 10 ^ 53) (P_next := 139) (num := 1121) (den := 10000)
      (by omega) hn_hi.le (by norm_num) (by norm_num) prod_lt139_check.1 prod_lt139_check.2
    have hw_lo : (1121 / 10000 : ℝ) * (n : ℝ) ≤ (w : ℝ) := by
      have : (n.totient : ℝ) ≤ (w : ℝ) := by exact_mod_cast htot
      linarith
    refine sb_range_H3 (N := 10 ^ 28) (U := 10 ^ 53) (K := 3500) (r := 20) (eX := 1420)
      (phi_lo := 1121 / 10000) (by norm_num) (by norm_num) hmid.le hn_hi.le hs1 hs2 hw_lo hwn
      (by norm_num) large_n_pow_checks.2.2.1 large_n_pow_checks.2.2.2 ?_
    have hsq1 : Real.sqrt ((552 / 1000 : ℝ) / ((10 ^ 28 : ℕ) : ℝ)) ≤ 1 / 10 ^ 14 := by
      rw [Real.sqrt_le_left (by positivity)]; push_cast; norm_num
    have hsq2 : Real.sqrt ((3500 : ℕ) : ℝ) ≤ 60 := by
      rw [Real.sqrt_le_left (by positivity)]; push_cast; norm_num
    have hprod_sq : Real.sqrt ((552 / 1000 : ℝ) / ((10 ^ 28 : ℕ) : ℝ)) * Real.sqrt ((3500 : ℕ) : ℝ) ≤
        (1 / 10 ^ 14 : ℝ) * 60 :=
      mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
    push_cast at hprod_sq ⊢
    refine ⟨by norm_num, by norm_num, ?_⟩
    nlinarith

end FareyWide

end LargeNMod

section CertsMod

/-!
# Exact rational certificates and unconditional proof of OMA.R_oeis_a262669_R2_H1_R1.H3

Combines 4 fixed chart partitions (991 charts total) covering [160001, 10^14] in 21
certified intervals with the zero-table Stern-Brocot proof `large_n_H3` on [10^14, 10^53).
-/

open Finset

namespace FareyWide

/-! ## Section 1: Pure-Nat interval parameter checker and soundness -/

def checkIntervalParams (N U X_max rY H_coef_S T_coef_S inv_rho_S inv_w_12 Y
    P_next_phi phi_num phi_den P_next_rY : ℕ) : Bool :=
  let S_phi := (List.range P_next_phi).filter (fun p => decide (2 ≤ p) && isPrimeCand p)
  let prod_phi := S_phi.foldl (· * ·) 1
  let tot_phi := S_phi.foldl (fun acc p => acc * (p - 1)) 1
  let S_rY := (List.range P_next_rY).filter (fun p => decide (Y < p) && isPrimeCand p)
  let prod_rY := S_rY.foldl (· * ·) 1
  let small := decide (U < 20000000)
  decide (2 ≤ P_next_phi) &&
  decide (0 < phi_num) && decide (0 < phi_den) &&
  decide (U < prod_phi * P_next_phi) &&
  decide (phi_num * prod_phi ≤ phi_den * tot_phi) &&
  decide (S_rY.length = rY + 1) &&
  decide (X_max < prod_rY) &&
  (decide (phi_den * 10 ^ 12 ≤ inv_w_12 * phi_num * N) ||
    (small && decide (10 ^ 36 ≤ inv_w_12 ^ 3 * 100000 * N ^ 2))) &&
  (decide (10 ^ 6 * phi_den ≤ inv_rho_S * phi_num) ||
    (small && decide (10 ^ 18 * U ≤ inv_rho_S ^ 3 * 100000))) &&
  (decide (552 * phi_den ^ 2 * 10 ^ 18 ≤ 1000 * H_coef_S ^ 2 * phi_num ^ 2 * N) ||
    (small && decide (552 ^ 3 * 10 ^ 54 ≤ 1000 ^ 3 * H_coef_S ^ 6 * 100000 ^ 2 * N))) &&
  (decide (phi_den * 10 ^ 18 ≤ T_coef_S ^ 2 * phi_num * N) ||
    (small && decide (10 ^ 54 ≤ T_coef_S ^ 6 * 100000 * N ^ 2)))

private lemma foldl_mul_eq_prod {α : Type*} (L : List α) (f : α → ℕ) (init : ℕ) :
    L.foldl (fun acc x => acc * f x) init = init * (L.map f).prod := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
    ring

private lemma filter_range_toFinset (lo hi : ℕ) (hhi : 1 ≤ hi) :
    ((List.range hi).filter (fun p => decide (lo ≤ p) && isPrimeCand p)).toFinset =
      primeCandsIn lo (hi - 1) := by
  ext p
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, primeCandsIn, mem_filter, mem_Icc]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, by omega⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by omega, h1, h3⟩⟩

private lemma filter_range_gt_toFinset (Y hi : ℕ) :
    ((List.range hi).filter (fun p => decide (Y < p) && isPrimeCand p)).toFinset =
      primeCandsIn (Y + 1) (hi - 1) := by
  ext p
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, primeCandsIn, mem_filter, mem_Icc]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨by omega, by omega⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by omega, by omega, h3⟩⟩

set_option maxHeartbeats 800000 in
theorem interval_cert_H3 {n s w N U X_max rY alpha_S H_coef_S T_coef_S inv_rho_S inv_w_12
    P_next_phi phi_num phi_den P_next_rY : ℕ} {yrow : YRow} {L : List ChartRec}
    (hyrow : yrow ∈ yTable)
    (hpart : checkPartition L = true)
    (hcert : checkRangeCert N U X_max rY alpha_S H_coef_S T_coef_S inv_rho_S inv_w_12 yrow L = true)
    (hparams : checkIntervalParams N U X_max rY H_coef_S T_coef_S inv_rho_S inv_w_12 yrow.Y
      P_next_phi phi_num phi_den P_next_rY = true)
    (hNn : N ≤ n) (hnU : n ≤ U)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (htot : n.totient ≤ w) (hwn : w ≤ n)
    (hside : 20000000 ≤ n ∨ 100000 * n ^ 2 ≤ w ^ 3) :
    99 * w ≤ 500 * (targetSet n s w).card := by
  unfold checkIntervalParams at hparams
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hparams
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP2, hpn⟩, hpd⟩, hprod_phi⟩, hrat_phi⟩, hrY_len⟩, hprod_rY⟩,
    h_inv_w⟩, h_inv_rho⟩, h_H_coef⟩, h_T_coef⟩ := hparams
  have hNpos_c : 160000 < N := by
    unfold checkRangeCert at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    exact hcert.1.1.1.1.1.1.1.1
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hUR : (n : ℝ) ≤ (U : ℝ) := by exact_mod_cast hnU
  -- Totient bound
  set S_phiL := (List.range P_next_phi).filter (fun p => decide (2 ≤ p) && isPrimeCand p)
  have hnd_phi : S_phiL.Nodup := (List.nodup_range).filter _
  have hprod_phi_eq : S_phiL.foldl (· * ·) 1 = ∏ p ∈ primeCandsIn 2 (P_next_phi - 1), p := by
    rw [show S_phiL.foldl (· * ·) 1 = S_phiL.foldl (fun acc p => acc * id p) 1 from rfl,
      foldl_mul_eq_prod, one_mul, ← filter_range_toFinset 2 P_next_phi (by omega),
      List.prod_toFinset _ hnd_phi]; rfl
  have htot_phi_eq : S_phiL.foldl (fun acc p => acc * (p - 1)) 1 =
      ∏ p ∈ primeCandsIn 2 (P_next_phi - 1), (p - 1) := by
    rw [foldl_mul_eq_prod, one_mul, ← filter_range_toFinset 2 P_next_phi (by omega),
      List.prod_toFinset _ hnd_phi]
  rw [hprod_phi_eq] at hprod_phi hrat_phi
  rw [htot_phi_eq] at hrat_phi
  have hw_phi : ((phi_num : ℝ) / (phi_den : ℝ)) * (n : ℝ) ≤ (w : ℝ) := by
    have ht := totient_ge_of_prod hn1 hnU hP2 hpd hprod_phi hrat_phi
    have : (n.totient : ℝ) ≤ (w : ℝ) := by exact_mod_cast htot
    linarith
  have hw0 : (0 : ℝ) < (w : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hnR) hw_phi
  have hw1 : 1 ≤ w := by
    have : 0 < w := by exact_mod_cast hw0
    omega
  have hcube_of_small : U < 20000000 → (100000 : ℝ) * (n : ℝ) ^ 2 ≤ (w : ℝ) ^ 3 := by
    intro hsm
    rcases hside with hge | hcb
    · omega
    · exact_mod_cast hcb
  -- rY bound
  set S_rYL := (List.range P_next_rY).filter (fun p => decide (yrow.Y < p) && isPrimeCand p)
  have hnd_rY : S_rYL.Nodup := (List.nodup_range).filter _
  have hprod_rY_eq : S_rYL.foldl (· * ·) 1 = ∏ p ∈ primeCandsIn (yrow.Y + 1) (P_next_rY - 1), p := by
    rw [show S_rYL.foldl (· * ·) 1 = S_rYL.foldl (fun acc p => acc * id p) 1 from rfl,
      foldl_mul_eq_prod, one_mul, ← filter_range_gt_toFinset yrow.Y P_next_rY,
      List.prod_toFinset _ hnd_rY]; rfl
  have hcard_rY : (primeCandsIn (yrow.Y + 1) (P_next_rY - 1)).card = rY + 1 := by
    rw [← filter_range_gt_toFinset yrow.Y P_next_rY, List.toFinset_card_of_nodup hnd_rY]
    exact hrY_len
  rw [hprod_rY_eq] at hprod_rY
  have hrY_all : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ X_max → (ℓ.primeFactors.filter (yrow.Y < ·)).card ≤ rY := by
    intro ℓ hℓ1 hℓX
    refine prime_factors_gt_bound_prod (S := primeCandsIn (yrow.Y + 1) (P_next_rY - 1))
      (P_next := P_next_rY) hℓ1 hℓX hcard_rY ?_ ?_ hprod_rY
    · intro p hp hgt hlt
      exact mem_primeCandsIn_of_prime hp (by omega) (by omega)
    · intro p hp
      rw [primeCandsIn, mem_filter, mem_Icc] at hp
      have hP_pos : 0 < P_next_rY := by
        by_contra! h0
        have : S_rYL = [] := by dsimp only [S_rYL]; rw [show P_next_rY = 0 by omega]; simp
        rw [this] at hrY_len; simp at hrY_len
      omega
  -- Four analytic parameter bounds
  have hinv_w : (1 : ℝ) / (w : ℝ) ≤ (inv_w_12 : ℝ) / 10 ^ 12 := by
    rw [div_le_div_iff₀ hw0 (by positivity), one_mul]
    rcases h_inv_w with h1 | ⟨hsm, h2⟩
    · have h1R : (phi_den : ℝ) * 10 ^ 12 ≤ (inv_w_12 : ℝ) * (phi_num : ℝ) * (N : ℝ) := by
        exact_mod_cast h1
      have hpdR : (0 : ℝ) < (phi_den : ℝ) := by exact_mod_cast hpd
      have hwN : (phi_num : ℝ) * (N : ℝ) ≤ (phi_den : ℝ) * (w : ℝ) := by
        have := (div_mul_eq_mul_div (phi_num : ℝ) (phi_den : ℝ) (n : ℝ)) ▸ hw_phi
        have hle := (div_le_iff₀ hpdR).mp this
        nlinarith
      nlinarith
    · have hcb := hcube_of_small hsm
      have h2R : (10 ^ 12 : ℝ) ^ 3 ≤ ((inv_w_12 : ℝ) * (w : ℝ)) ^ 3 := by
        have h2' : (10 : ℝ) ^ 36 ≤ (inv_w_12 : ℝ) ^ 3 * 100000 * (N : ℝ) ^ 2 := by exact_mod_cast h2
        have hN2 : (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hNR 2
        rw [mul_pow]
        have : (10 ^ 12 : ℝ) ^ 3 = (10 : ℝ) ^ 36 := by norm_num
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) inv_w_12) 3]
      have hpow_le : ¬ ((inv_w_12 : ℝ) * (w : ℝ) < 10 ^ 12) := by
        intro hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
        linarith
      linarith
  have hinv_rho : (n : ℝ) / (w : ℝ) ≤ (inv_rho_S : ℝ) / 10 ^ 6 := by
    rw [div_le_div_iff₀ hw0 (by positivity)]
    rcases h_inv_rho with h1 | ⟨hsm, h2⟩
    · have h1R : 10 ^ 6 * (phi_den : ℝ) ≤ (inv_rho_S : ℝ) * (phi_num : ℝ) := by exact_mod_cast h1
      have hpdR : (0 : ℝ) < (phi_den : ℝ) := by exact_mod_cast hpd
      have hwn' : (phi_num : ℝ) * (n : ℝ) ≤ (phi_den : ℝ) * (w : ℝ) := by
        have := (div_mul_eq_mul_div (phi_num : ℝ) (phi_den : ℝ) (n : ℝ)) ▸ hw_phi
        linarith [(div_le_iff₀ hpdR).mp this]
      nlinarith
    · have hcb := hcube_of_small hsm
      have h2R : ((n : ℝ) * 10 ^ 6) ^ 3 ≤ ((inv_rho_S : ℝ) * (w : ℝ)) ^ 3 := by
        have h2' : (10 : ℝ) ^ 18 * (U : ℝ) ≤ (inv_rho_S : ℝ) ^ 3 * 100000 := by exact_mod_cast h2
        rw [mul_pow, mul_pow]
        have h18 : (10 ^ 6 : ℝ) ^ 3 = (10 : ℝ) ^ 18 := by norm_num
        rw [h18]
        have hn3 : (n : ℝ) ^ 3 * (10 : ℝ) ^ 18 ≤ (n : ℝ) ^ 2 * ((inv_rho_S : ℝ) ^ 3 * 100000) := by
          have := mul_le_mul_of_nonneg_left (show (n : ℝ) * (10 : ℝ) ^ 18 ≤ (inv_rho_S : ℝ) ^ 3 * 100000 by nlinarith)
            (sq_nonneg (n : ℝ))
          linarith
        have hmul := mul_le_mul_of_nonneg_left hcb (pow_nonneg (Nat.cast_nonneg (α := ℝ) inv_rho_S) 3)
        linarith
      by_contra! hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
  have hH_coef : Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / (w : ℝ) ≤ (H_coef_S : ℝ) / 10 ^ 9 := by
    rw [div_le_div_iff₀ hw0 (by positivity)]
    have hsq_goal : ((552 / 1000 : ℝ) * (n : ℝ)) * (10 ^ 9 : ℝ) ^ 2 ≤ ((H_coef_S : ℝ) * (w : ℝ)) ^ 2 →
        Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) * 10 ^ 9 ≤ (H_coef_S : ℝ) * (w : ℝ) := by
      intro hsq
      have h1 : (Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) * 10 ^ 9) ^ 2 ≤ ((H_coef_S : ℝ) * (w : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hsq
      nlinarith [mul_nonneg (Real.sqrt_nonneg ((552 / 1000 : ℝ) * (n : ℝ))) (by positivity : (0:ℝ) ≤ 10 ^ 9),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) H_coef_S) hw0.le]
    apply hsq_goal
    rcases h_H_coef with h1 | ⟨hsm, h2⟩
    · have h1R : 552 * (phi_den : ℝ) ^ 2 * (10 : ℝ) ^ 18 ≤
          1000 * (H_coef_S : ℝ) ^ 2 * (phi_num : ℝ) ^ 2 * (N : ℝ) := by exact_mod_cast h1
      have hpdR : (0 : ℝ) < (phi_den : ℝ) := by exact_mod_cast hpd
      have hwn' : (phi_num : ℝ) * (n : ℝ) ≤ (phi_den : ℝ) * (w : ℝ) := by
        have := (div_mul_eq_mul_div (phi_num : ℝ) (phi_den : ℝ) (n : ℝ)) ▸ hw_phi
        linarith [(div_le_iff₀ hpdR).mp this]
      have hwn2 : ((phi_num : ℝ) * (n : ℝ)) ^ 2 ≤ ((phi_den : ℝ) * (w : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hwn' 2
      have hmul1 : 552 * (phi_den : ℝ) ^ 2 * (10 : ℝ) ^ 18 * (n : ℝ) ≤
          1000 * (H_coef_S : ℝ) ^ 2 * ((phi_num : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
        have := mul_le_mul_of_nonneg_right h1R hnR.le
        have hNn2 : (N : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left hNn2 (show 0 ≤ 1000 * (H_coef_S : ℝ) ^ 2 * (phi_num : ℝ) ^ 2 by positivity)
        linarith
      have hmul2 := mul_le_mul_of_nonneg_left hwn2 (show 0 ≤ 1000 * (H_coef_S : ℝ) ^ 2 by positivity)
      have hcomb : 552 * (10 : ℝ) ^ 18 * (n : ℝ) * (phi_den : ℝ) ^ 2 ≤
          1000 * ((H_coef_S : ℝ) * (w : ℝ)) ^ 2 * (phi_den : ℝ) ^ 2 := by
        rw [mul_pow] at hwn2 hmul2 ⊢; linarith
      have hdiv := le_of_mul_le_mul_right hcomb (sq_pos_of_pos hpdR)
      have h18 : (10 ^ 9 : ℝ) ^ 2 = (10 : ℝ) ^ 18 := by norm_num
      rw [h18]; linarith
    · have hcb := hcube_of_small hsm
      have hcb2 : ((100000 : ℝ) * (n : ℝ) ^ 2) ^ 2 ≤ ((w : ℝ) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcb 2
      have h2R : (552 : ℝ) ^ 3 * (10 : ℝ) ^ 54 ≤
          (1000 : ℝ) ^ 3 * (H_coef_S : ℝ) ^ 6 * (100000 : ℝ) ^ 2 * (N : ℝ) := by exact_mod_cast h2
      have hcube : (((552 / 1000 : ℝ) * (n : ℝ)) * (10 ^ 9 : ℝ) ^ 2) ^ 3 ≤ (((H_coef_S : ℝ) * (w : ℝ)) ^ 2) ^ 3 := by
        have h54 : ((10 ^ 9 : ℝ) ^ 2) ^ 3 = (10 : ℝ) ^ 54 := by norm_num
        have hlhs : (((552 / 1000 : ℝ) * (n : ℝ)) * (10 ^ 9 : ℝ) ^ 2) ^ 3 =
            ((552 : ℝ) ^ 3 * (10 : ℝ) ^ 54) * (n : ℝ) ^ 3 / (1000 : ℝ) ^ 3 := by
          rw [mul_pow, mul_pow, div_pow, h54]; ring
        have hrhs : (((H_coef_S : ℝ) * (w : ℝ)) ^ 2) ^ 3 = (H_coef_S : ℝ) ^ 6 * ((w : ℝ) ^ 3) ^ 2 := by ring
        rw [hlhs, hrhs, div_le_iff₀ (by norm_num)]
        have hn4 : (n : ℝ) ^ 3 * (N : ℝ) ≤ (n : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left hNR (pow_nonneg hnR.le 3); linarith [show (n : ℝ) ^ 3 * (n : ℝ) = (n : ℝ) ^ 4 by ring]
        have h1 := mul_le_mul_of_nonneg_right h2R (pow_nonneg hnR.le 3)
        have h2 := mul_le_mul_of_nonneg_left hn4 (show 0 ≤ (1000 : ℝ) ^ 3 * (H_coef_S : ℝ) ^ 6 * (100000 : ℝ) ^ 2 by positivity)
        have h3 := mul_le_mul_of_nonneg_left hcb2 (show 0 ≤ (1000 : ℝ) ^ 3 * (H_coef_S : ℝ) ^ 6 by positivity)
        have hcb_exp : ((100000 : ℝ) * (n : ℝ) ^ 2) ^ 2 = (100000 : ℝ) ^ 2 * (n : ℝ) ^ 4 := by ring
        rw [hcb_exp] at h3
        linarith
      by_contra! hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
  have hT_coef : (1 : ℝ) / Real.sqrt (w : ℝ) ≤ (T_coef_S : ℝ) / 10 ^ 9 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hw0) (by positivity), one_mul]
    have hsq_goal : (10 : ℝ) ^ 18 ≤ (T_coef_S : ℝ) ^ 2 * (w : ℝ) →
        (10 ^ 9 : ℝ) ≤ (T_coef_S : ℝ) * Real.sqrt (w : ℝ) := by
      intro hsq
      have h1 : (10 ^ 9 : ℝ) ^ 2 ≤ ((T_coef_S : ℝ) * Real.sqrt (w : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hw0.le]; norm_num at hsq ⊢; linarith
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T_coef_S) (Real.sqrt_nonneg (w : ℝ))]
    apply hsq_goal
    rcases h_T_coef with h1 | ⟨hsm, h2⟩
    · have h1R : (phi_den : ℝ) * (10 : ℝ) ^ 18 ≤ (T_coef_S : ℝ) ^ 2 * (phi_num : ℝ) * (N : ℝ) := by
        exact_mod_cast h1
      have hpdR : (0 : ℝ) < (phi_den : ℝ) := by exact_mod_cast hpd
      have hwN : (phi_num : ℝ) * (N : ℝ) ≤ (phi_den : ℝ) * (w : ℝ) := by
        have := (div_mul_eq_mul_div (phi_num : ℝ) (phi_den : ℝ) (n : ℝ)) ▸ hw_phi
        have hle := (div_le_iff₀ hpdR).mp this
        nlinarith
      nlinarith [sq_nonneg (T_coef_S : ℝ)]
    · have hcb := hcube_of_small hsm
      have hcube : ((10 : ℝ) ^ 18) ^ 3 ≤ ((T_coef_S : ℝ) ^ 2 * (w : ℝ)) ^ 3 := by
        have h2R : (10 : ℝ) ^ 54 ≤ (T_coef_S : ℝ) ^ 6 * 100000 * (N : ℝ) ^ 2 := by exact_mod_cast h2
        have hN2 : (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hNR 2
        have h54 : ((10 : ℝ) ^ 18) ^ 3 = (10 : ℝ) ^ 54 := by norm_num
        have hrhs : ((T_coef_S : ℝ) ^ 2 * (w : ℝ)) ^ 3 = (T_coef_S : ℝ) ^ 6 * (w : ℝ) ^ 3 := by ring
        rw [h54, hrhs]
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) T_coef_S) 6]
      by_contra! hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
  exact certified_range_H3 hyrow hpart hcert hNn hnU hs1 hs2 hw1 hwn hinv_w hinv_rho hH_coef hT_coef hrY_all

/-! ## Section 2: The 4 fixed partitions P1..P4 (991 charts total) -/

def partP1 : List ChartRec := [
  ⟨953462589, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨945905302, 953462589, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨939336436, 945905302, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨930949336, 939336436, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨919866211, 930949336, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨907485212, 919866211, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨901387818, 907485212, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨886405260, 901387818, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨877058019, 886405260, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨856348838, 877058019, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨849836585, 856348838, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨840168050, 849836585, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨832050294, 840168050, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨801783725, 832050294, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨794719414, 801783725, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨786795792, 794719414, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨781735959, 786795792, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨766964988, 781735959, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨760885910, 766964988, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨750000000, 760885910, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨741619848, 750000000, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨735980072, 741619848, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨730296743, 735980072, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨683130051, 730296743, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨677003200, 683130051, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨670820393, 677003200, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨661437827, 670820393, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨648885684, 661437827, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨641688947, 648885684, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨623609564, 641688947, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨617213399, 623609564, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨606976978, 617213399, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨600000000, 606976978, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨594088525, 600000000, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨561951486, 594088525, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨557086014, 561951486, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨552000000, 557086014, 13, 4, 7211102550927, 19364331453687⟩
]

private lemma partP1_ok : checkPartition partP1 = true := by decide +kernel

def partP2 : List ChartRec := [
  ⟨971825315, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨969223369, 971825315, 17, 16, 16492422502470, 66977152228741⟩,
  ⟨967204151, 969223369, 16, 15, 15491933384829, 60975929778553⟩,
  ⟨964901281, 967204151, 15, 14, 14491376746189, 55165107782907⟩,
  ⟨962250448, 964901281, 14, 13, 13490737563232, 49551127499868⟩,
  ⟨959166304, 962250448, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨955533085, 959166304, 12, 11, 11489125293076, 38943093594192⟩,
  ⟨951189731, 955533085, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨945905302, 951189731, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨940539943, 945905302, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨938083151, 940539943, 17, 15, 15968719422671, 63812408297925⟩,
  ⟨932504808, 938083151, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨929320377, 932504808, 15, 13, 13964240043768, 52182629375443⟩,
  ⟨921954445, 929320377, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨917662935, 921954445, 13, 11, 11958260743101, 41352524545225⟩,
  ⟨908893259, 917662935, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨906326967, 908893259, 17, 14, 15427248620541, 60594431853833⟩,
  ⟨902670933, 906326967, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨899735410, 902670933, 16, 13, 14422205101855, 54770600336184⟩,
  ⟨889756521, 899735410, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨887625364, 889756521, 19, 15, 16881943016134, 69363922608213⟩,
  ⟨884651736, 887625364, 14, 11, 12409673645990, 43716012415161⟩,
  ⟨879049072, 884651736, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨875595035, 879049072, 13, 10, 11401754250991, 38499714968151⟩,
  ⟨872871560, 875595035, 17, 13, 14866068747318, 57318419318377⟩,
  ⟨859726953, 872871560, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨857492925, 859726953, 19, 14, 16309506430300, 65865990544892⟩,
  ⟨854850414, 857492925, 15, 11, 12845232578665, 46037629994166⟩,
  ⟨850962943, 854850414, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨848528137, 850962943, 18, 13, 15297058540778, 59829020538047⟩,
  ⟨841625411, 848528137, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨838870492, 841625411, 17, 12, 14282856857085, 53978725428130⟩,
  ⟨834057656, 838870492, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨830454798, 834057656, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨828078671, 830454798, 16, 11, 13266499161421, 48320842836297⟩,
  ⟨825722823, 828078671, 19, 13, 15716233645501, 62304973400515⟩,
  ⟨807572853, 825722823, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨805387266, 807572853, 20, 13, 16124515496597, 64748544610016⟩,
  ⟨803219328, 805387266, 17, 11, 13674794331177, 50568631976059⟩,
  ⟨800000000, 803219328, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨795822425, 800000000, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨793492047, 795822425, 19, 12, 15099668870541, 58674734788352⟩,
  ⟨787838597, 793492047, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨785905247, 787838597, 21, 13, 16522711641858, 67161747135012⟩,
  ⟨782881361, 785905247, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨780189497, 782881361, 18, 11, 14071247279470, 52783586097717⟩,
  ⟨769800358, 780189497, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨767947647, 769800358, 22, 13, 16911534525287, 69546379303543⟩,
  ⟨765641493, 767947647, 17, 10, 13038404810405, 47080025677232⟩,
  ⟨762000762, 765641493, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨759554525, 762000762, 19, 11, 14456832294800, 54967972034753⟩,
  ⟨752772652, 759554525, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨751067616, 752772652, 23, 13, 17291616465790, 71904056375641⟩,
  ⟨748331477, 751067616, 16, 9, 12000000000000, 41569219381653⟩,
  ⟨742781352, 748331477, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨740531631, 742781352, 20, 11, 14832396974191, 57123789565487⟩,
  ⟨735980072, 740531631, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨731925054, 735980072, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨728868986, 731925054, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨726483157, 728868986, 17, 9, 12369316876852, 43502936477420⟩,
  ⟨724568837, 726483157, 19, 10, 13784048752090, 51175866020001⟩,
  ⟨722998805, 724568837, 21, 11, 15198684153570, 59252814612259⟩,
  ⟨721110255, 722998805, 23, 12, 16613247725836, 67714521133437⟩,
  ⟨692820323, 721110255, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨690849279, 692820323, 23, 11, 15905973720586, 63436671975352⟩,
  ⟨689202437, 690849279, 21, 10, 14491376746189, 55165107782907⟩,
  ⟨687184270, 689202437, 19, 9, 13076696830622, 47287579320962⟩,
  ⟨684653196, 687184270, 17, 8, 11661903789690, 39824852986519⟩,
  ⟨681385143, 684653196, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨677834389, 681385143, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨676123403, 677834389, 24, 11, 16248076809271, 65494215604492⟩,
  ⟨672021505, 676123403, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨669534063, 672021505, 20, 9, 13416407864998, 49142175528763⟩,
  ⟨664211164, 669534063, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨662589156, 664211164, 25, 11, 16583123951776, 67530430820028⟩,
  ⟨660225291, 662589156, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨658280588, 660225291, 23, 10, 15165750888103, 59060331054471⟩,
  ⟨651338947, 658280588, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨649786289, 651338947, 26, 11, 16911534525287, 69546379303543⟩,
  ⟨647576125, 649786289, 19, 8, 12328828005937, 43289512088987⟩,
  ⟨643267520, 647576125, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨640512615, 643267520, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨638876564, 640512615, 22, 9, 14071247279470, 52783586097717⟩,
  ⟨637377439, 638876564, 27, 11, 17233687939614, 71543031233414⟩,
  ⟨626783170, 637377439, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨624695047, 626783170, 23, 9, 14387494569938, 54572991268366⟩,
  ⟨622171016, 624695047, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨618346942, 622171016, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨615881762, 618346942, 21, 8, 12961481396815, 46663999771398⟩,
  ⟨609449400, 615881762, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨607918758, 609449400, 27, 10, 16431676725154, 66607452404305⟩,
  ⟨605530070, 607918758, 19, 7, 11532562594670, 39164152296343⟩,
  ⟨600925212, 605530070, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨599144689, 600925212, 25, 9, 15000000000000, 58094750193111⟩,
  ⟨595683397, 599144689, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨592748978, 595683397, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨590624423, 592748978, 20, 7, 11832159566199, 40700151587775⟩,
  ⟨589015089, 590624423, 23, 8, 13564659966250, 49958957493027⟩,
  ⟨587753813, 589015089, 26, 9, 15297058540778, 59829020538047⟩,
  ⟨586301969, 587753813, 29, 10, 17029386365926, 70274618790276⟩,
  ⟨567961834, 586301969, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨566352113, 567961834, 28, 9, 15874507866387, 63248525534826⟩,
  ⟨564932682, 566352113, 25, 8, 14142135623730, 53182958969449⟩,
  ⟨563092506, 564932682, 22, 7, 12409673645990, 43716012415161⟩,
  ⟨560611910, 563092506, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨557773351, 560611910, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨556348640, 557773351, 29, 9, 16155494421403, 64935229606018⟩,
  ⟨553283335, 556348640, 13, 4, 7211102550927, 19364331453687⟩,
  ⟨552000000, 553283335, 36, 11, 19899748742132, 88771056667612⟩
]

private lemma partP2_ok : checkPartition partP2 = true := by decide +kernel

def partP3 : List ChartRec := [
  ⟨981980506, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨980950636, 981980506, 27, 26, 26495282598983, 136380674527172⟩,
  ⟨980196058, 980950636, 26, 25, 25495097567963, 128731555646533⟩,
  ⟨979379228, 980196058, 25, 24, 24494897427831, 121230930280597⟩,
  ⟨978492109, 979379228, 24, 23, 23494680248941, 113881796163459⟩,
  ⟨977525219, 978492109, 23, 22, 22494443758403, 106687340119399⟩,
  ⟨976467291, 977525219, 22, 21, 21494185260204, 99650958802284⟩,
  ⟨975304830, 976467291, 21, 20, 20493901531919, 92776282763463⟩,
  ⟨974021534, 975304830, 20, 19, 19493588689617, 86067204567447⟩,
  ⟨972597525, 974021534, 19, 18, 18493242008906, 79527911874046⟩,
  ⟨971008312, 972597525, 18, 17, 17492855684535, 73162926673746⟩,
  ⟨969223369, 971008312, 17, 16, 16492422502470, 66977152228741⟩,
  ⟨967204151, 969223369, 16, 15, 15491933384829, 60975929778553⟩,
  ⟨965307299, 967204151, 15, 14, 14491376746189, 55165107782907⟩,
  ⟨964485644, 965307299, 29, 27, 27982137159266, 148020314131897⟩,
  ⟨962719724, 964485644, 14, 13, 13490737563232, 49551127499868⟩,
  ⟨961769203, 962719724, 27, 25, 25980762113533, 132427393037222⟩,
  ⟨959714869, 961769203, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨958602586, 959714869, 25, 23, 23979157616563, 117422381297281⟩,
  ⟨956182887, 958602586, 12, 11, 11489125293076, 38943093594192⟩,
  ⟨954863710, 956182887, 23, 21, 21977260975835, 103029204846629⟩,
  ⟨951971638, 954863710, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨950381926, 951971638, 21, 19, 19974984355438, 89274961539167⟩,
  ⟨947330933, 950381926, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨946484724, 947330933, 29, 26, 27459060435491, 143889303175604⟩,
  ⟨945313186, 946484724, 19, 17, 17972200755611, 76190687384105⟩,
  ⟨944400281, 945313186, 28, 25, 26457513110645, 136089158926977⟩,
  ⟨941123948, 944400281, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨940064322, 941123948, 26, 23, 24454038521274, 120927726496955⟩,
  ⟨938590635, 940064322, 17, 15, 15968719422671, 63812408297925⟩,
  ⟨937436866, 938590635, 25, 22, 23452078799117, 113572194394202⟩,
  ⟨933256525, 937436866, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨931891116, 933256525, 23, 20, 21447610589527, 99327241334804⟩,
  ⟨929981109, 931891116, 15, 13, 13964240043768, 52182629375443⟩,
  ⟨928840728, 929981109, 22, 19, 20445048300260, 92444741275580⟩,
  ⟨927960727, 928840728, 29, 25, 26925824035672, 139718368247924⟩,
  ⟨923548145, 927960727, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨922531208, 923548145, 27, 23, 24919871588754, 124399518715372⟩,
  ⟨921132372, 922531208, 20, 17, 18439088914585, 79178849644075⟩,
  ⟨918558653, 921132372, 13, 11, 11958260743101, 41352524545225⟩,
  ⟨917010954, 918558653, 19, 16, 17435595774162, 72803991067423⟩,
  ⟨915810939, 917010954, 25, 21, 22912878474779, 109677988672564⟩,
  ⟨910258989, 915810939, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨909353109, 910258989, 29, 24, 26381811916545, 135505502079863⟩,
  ⟨908295106, 909353109, 23, 19, 20904544960366, 95578690866114⟩,
  ⟨906764700, 908295106, 17, 14, 15427248620541, 60594431853833⟩,
  ⟨905821627, 906764700, 28, 23, 25377155080899, 127839304879598⟩,
  ⟨903210647, 905821627, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨902193708, 903210647, 27, 22, 24372115213907, 120320557001126⟩,
  ⟨900450337, 902193708, 16, 13, 14422205101855, 54770600336184⟩,
  ⟨899172196, 900450337, 21, 17, 18894443627691, 82129875046086⟩,
  ⟨898026510, 899172196, 26, 21, 23366642891095, 112952144816016⟩,
  ⟨891132788, 898026510, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨890198197, 891132788, 29, 23, 25826343140289, 131248508085133⟩,
  ⟨889211827, 890198197, 24, 19, 21354156504062, 98678748298975⟩,
  ⟨887625364, 889211827, 19, 15, 16881943016134, 69363922608213⟩,
  ⟨885315640, 887625364, 14, 11, 12409673645990, 43716012415161⟩,
  ⟨883883476, 885315640, 23, 18, 20346989949375, 91780465454483⟩,
  ⟨880340843, 883883476, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨879536756, 880340843, 31, 24, 27276363393971, 142455657539863⟩,
  ⟨878310065, 879536756, 22, 17, 19339079605813, 85045962705905⟩,
  ⟨876037590, 878310065, 13, 10, 11401754250991, 38499714968151⟩,
  ⟨875189948, 876037590, 30, 23, 26267851073127, 134628441424752⟩,
  ⟨873589088, 875189948, 17, 13, 14866068747318, 57318419318377⟩,
  ⟨872278375, 873589088, 21, 16, 18330302779823, 78479180258337⟩,
  ⟨871354841, 872278375, 25, 19, 21794494717703, 101746670662528⟩,
  ⟨870388279, 871354841, 29, 22, 25258661880630, 126944973432751⟩,
  ⟨861891607, 870388279, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨861033861, 861891607, 31, 23, 26702059845637, 137980319864607⟩,
  ⟨860232526, 861033861, 27, 20, 23237900077244, 112019935911926⟩,
  ⟨859124692, 860232526, 23, 17, 19773719933285, 87929087871503⟩,
  ⟨857492925, 859124692, 19, 14, 16309506430300, 65865990544892⟩,
  ⟨855398922, 857492925, 15, 11, 12845232578665, 46037629994166⟩,
  ⟨854242196, 855398922, 26, 19, 22226110770892, 104784057569942⟩,
  ⟨851469318, 854242196, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨850531748, 851469318, 29, 21, 24677925358506, 122592236880359⟩,
  ⟨849076105, 850531748, 18, 13, 15297058540778, 59829020538047⟩,
  ⟨848114523, 849076105, 25, 18, 21213203435596, 97703334364894⟩,
  ⟨847318545, 848114523, 32, 23, 27129319932501, 141305270497320⟩,
  ⟨842927230, 847318545, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨842075358, 842927230, 31, 22, 26115129714401, 133456054434490⟩,
  ⟨841021446, 842075358, 24, 17, 20199009876724, 90781033424958⟩,
  ⟨839372059, 841021446, 17, 12, 14282856857085, 53978725428130⟩,
  ⟨838273644, 839372059, 27, 19, 22649503305812, 107792370768443⟩,
  ⟨835269069, 838273644, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨834522960, 835269069, 33, 23, 27549954627911, 144604341437541⟩,
  ⟨833333333, 834522960, 23, 16, 19183326093250, 84020616531398⟩,
  ⟨830948969, 833333333, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨829993306, 830948969, 29, 20, 24083189157584, 118187350048129⟩,
  ⟨828078671, 829993306, 16, 11, 13266499161421, 48320842836297⟩,
  ⟨826393870, 828078671, 19, 13, 15716233645501, 62304973400515⟩,
  ⟨825136997, 826393870, 22, 15, 18165902124584, 77425756057742⟩,
  ⟨824163383, 825136997, 25, 17, 20615528128088, 93603415826760⟩,
  ⟨823386969, 824163383, 28, 19, 23065125189341, 110772950672669⟩,
  ⟨822478320, 823386969, 31, 21, 25514701644346, 128880063510495⟩,
  ⟨810643483, 822478320, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨809776330, 810643483, 32, 21, 25922962793631, 131985722702572⟩,
  ⟨809039834, 809776330, 29, 19, 23473389188611, 113727030397019⟩,
  ⟨808122035, 809039834, 26, 17, 21023796041628, 96397706665666⟩,
  ⟨806946584, 808122035, 23, 15, 18574175621006, 80050550212021⟩,
  ⟨805387266, 806946584, 20, 13, 16124515496597, 64748544610016⟩,
  ⟨803637563, 805387266, 17, 11, 13674794331177, 50568631976059⟩,
  ⟨802772971, 803637563, 31, 20, 24899799195977, 124249247488691⟩,
  ⟨800640769, 802772971, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨799305253, 800640769, 25, 16, 20000000000000, 89442719099991⟩,
  ⟨796333059, 799305253, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨795394908, 796333059, 30, 19, 23874672772626, 116655747738365⟩,
  ⟨793999233, 795394908, 19, 12, 15099668870541, 58674734788352⟩,
  ⟨793115538, 793999233, 27, 17, 21424285285628, 99165250698536⟩,
  ⟨792405815, 793115538, 35, 22, 27748873851023, 146173297374342⟩,
  ⟨788429845, 792405815, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨787400787, 788429845, 29, 18, 22847319317591, 109207603598755⟩,
  ⟨786245393, 787400787, 21, 13, 16522711641858, 67161747135012⟩,
  ⟨785507018, 786245393, 34, 21, 26720778431774, 138125435022978⟩,
  ⟨783349451, 785507018, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨782460796, 783349451, 31, 19, 24269322199023, 119560155466713⟩,
  ⟨780868809, 782460796, 18, 11, 14071247279470, 52783586097717⟩,
  ⟨779642954, 780868809, 23, 14, 17944358444926, 76013705469910⟩,
  ⟨778817935, 779642954, 28, 17, 21817424229271, 101907281060448⟩,
  ⟨777986605, 778817935, 33, 20, 25690465157330, 130214081434528⟩,
  ⟨771099600, 777986605, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨770207984, 771099600, 32, 19, 24657656011875, 122441230209519⟩,
  ⟨769309258, 770207984, 27, 16, 20784609690826, 94757328932579⟩,
  ⟨767947647, 769309258, 22, 13, 16911534525287, 69546379303543⟩,
  ⟨766130877, 767947647, 17, 10, 13038404810405, 47080025677232⟩,
  ⟨765092055, 766130877, 29, 17, 22203603311174, 104624932173975⟩,
  ⟨762492851, 765092055, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨761577310, 762492851, 31, 18, 23622023622035, 114808924657866⟩,
  ⟨760116950, 761577310, 19, 11, 14456832294800, 54967972034753⟩,
  ⟨759125277, 760116950, 26, 15, 19748417658131, 87760371960647⟩,
  ⟨758287544, 759125277, 33, 19, 25039968051097, 125299880159712⟩,
  ⟨753370803, 758287544, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨752354793, 753370803, 30, 17, 22583179581272, 107319250772864⟩,
  ⟨751067616, 752354793, 23, 13, 17291616465790, 71904056375641⟩,
  ⟨748983050, 751067616, 16, 9, 12000000000000, 41569219381653⟩,
  ⟨747878355, 748983050, 25, 14, 18708286933869, 80919098035348⟩,
  ⟨747087367, 747878355, 34, 19, 25416530054277, 128136951794021⟩,
  ⟨743391941, 747087367, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨742307488, 743391941, 29, 16, 21540659228538, 99974326114466⟩,
  ⟨740958573, 742307488, 20, 11, 14832396974191, 57123789565487⟩,
  ⟨740012869, 740958573, 31, 17, 22956480566497, 109991205369085⟩,
  ⟨737209780, 740012869, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨736459694, 737209780, 35, 19, 25787593916455, 130953235754000⟩,
  ⟨735515877, 736459694, 24, 13, 17663521732655, 74236236304035⟩,
  ⟨734846922, 735515877, 37, 20, 27202941017470, 141880852664933⟩,
  ⟨732519874, 734846922, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨731357450, 732519874, 28, 15, 20493901531919, 92776282763463⟩,
  ⟨729324957, 731357450, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨728431359, 729324957, 32, 17, 23323807579381, 112641694426102⟩,
  ⟨726843784, 728431359, 17, 9, 12369316876852, 43502936477420⟩,
  ⟨726135474, 726843784, 36, 19, 26153393661244, 133749472014998⟩,
  ⟨724568837, 726135474, 19, 10, 13784048752090, 51175866020001⟩,
  ⟨722998805, 724568837, 21, 11, 15198684153570, 59252814612259⟩,
  ⟨721687836, 722998805, 23, 12, 16613247725836, 67714521133437⟩,
  ⟨720576692, 721687836, 25, 13, 18027756377319, 76544240950113⟩,
  ⟨719622917, 720576692, 27, 14, 19442222095223, 85727241597957⟩,
  ⟨718795288, 719622917, 29, 15, 20856653614614, 95250429512717⟩,
  ⟨718070330, 718795288, 31, 16, 22271057451320, 105102067038925⟩,
  ⟨717430053, 718070330, 33, 17, 23685438564654, 115271553449977⟩,
  ⟨716860438, 717430053, 35, 18, 25099800796022, 125749252488808⟩,
  ⟨716114874, 716860438, 37, 19, 26514147167125, 136526354446639⟩,
  ⟨697982440, 716114874, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨697216688, 697982440, 37, 18, 25806975801127, 131100899629068⟩,
  ⟨696630546, 697216688, 35, 17, 24392621835300, 120472444949059⟩,
  ⟨695970545, 696630546, 33, 16, 22978250586152, 110147702243343⟩,
  ⟨695221787, 695970545, 31, 15, 21563858652847, 100135879052286⟩,
  ⟨694365074, 695221787, 29, 14, 20149441679609, 90447074700742⟩,
  ⟨693375245, 694365074, 27, 13, 18734993995195, 81092434248291⟩,
  ⟨692218655, 693375245, 25, 12, 17320508075688, 72084342424042⟩,
  ⟨690849279, 692218655, 23, 11, 15905973720586, 63436671975352⟩,
  ⟨689499699, 690849279, 21, 10, 14491376746189, 55165107782907⟩,
  ⟨688894963, 689499699, 40, 19, 27568097504180, 144747207583349⟩,
  ⟨687551650, 688894963, 19, 9, 13076696830622, 47287579320962⟩,
  ⟨686802819, 687551650, 36, 17, 24738633753705, 123044885538847⟩,
  ⟨685118789, 686802819, 17, 8, 11661903789690, 39824852986519⟩,
  ⟨684167454, 685118789, 32, 15, 21908902300206, 102548881535096⟩,
  ⟨681994339, 684167454, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨680745645, 681994339, 28, 13, 19078784028338, 83334730972838⟩,
  ⟨678232998, 680745645, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨677507485, 678232998, 37, 17, 25079872407968, 125599521275411⟩,
  ⟨676481425, 677507485, 24, 11, 16248076809271, 65494215604492⟩,
  ⟨675663924, 676481425, 35, 16, 23664319132398, 115117412732145⟩,
  ⟨672592709, 675663924, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨671550736, 672592709, 31, 14, 20832666655999, 95086157397929⟩,
  ⟨670059394, 671550736, 20, 9, 13416407864998, 49142175528763⟩,
  ⟨669149605, 670059394, 29, 13, 19416487838947, 85557091554606⟩,
  ⟨668437364, 669149605, 38, 17, 25416530054277, 128136951794021⟩,
  ⟨664725857, 668437364, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨663835797, 664725857, 34, 15, 22583179581272, 107319250772864⟩,
  ⟨662867965, 663835797, 25, 11, 16583123951776, 67530430820028⟩,
  ⟨662266178, 662867965, 41, 18, 27166155414412, 141593159071461⟩,
  ⟨660578259, 662266178, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨659912017, 660578259, 39, 17, 25748786379167, 130657741329735⟩,
  ⟨658758122, 659912017, 23, 10, 15165750888103, 59060331054471⟩,
  ⟨657902592, 658758122, 30, 13, 19748417658131, 87760371960647⟩,
  ⟨657128740, 657902592, 37, 16, 24331050121192, 120016589152275⟩,
  ⟨652328073, 657128740, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨651657528, 652328073, 40, 17, 26076809620810, 133162421659232⟩,
  ⟨650944554, 651657528, 33, 14, 21494185260204, 99650958802284⟩,
  ⟨649786289, 650944554, 26, 11, 16911534525287, 69546379303543⟩,
  ⟨648074069, 649786289, 19, 8, 12328828005937, 43289512088987⟩,
  ⟨647239460, 648074069, 31, 13, 20074859899884, 89945364192122⟩,
  ⟨646669790, 647239460, 43, 18, 27820855486487, 146742434716550⟩,
  ⟨644278153, 646669790, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨643650304, 644278153, 41, 17, 26400757564888, 135651494730898⟩,
  ⟨642684586, 643650304, 29, 12, 18654758106177, 80572053597694⟩,
  ⟨640869944, 642684586, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨640184399, 640869944, 39, 16, 24979991993593, 124849969979981⟩,
  ⟨638876564, 640184399, 22, 9, 14071247279470, 52783586097717⟩,
  ⟨637792804, 638876564, 27, 11, 17233687939614, 71543031233414⟩,
  ⟨637022057, 637792804, 32, 13, 20396078054371, 92112802967982⟩,
  ⟨636445827, 637022057, 37, 15, 23558437978779, 114345673631417⟩,
  ⟨635810757, 636445827, 42, 17, 26720778431774, 138125435022978⟩,
  ⟨629152869, 635810757, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨628539361, 629152869, 43, 17, 27037011669191, 140584691663705⟩,
  ⟨627985825, 628539361, 38, 15, 23874672772626, 116655747738365⟩,
  ⟨627250048, 627985825, 33, 13, 20712315177207, 94263371523737⟩,
  ⟨626224291, 627250048, 28, 11, 17549928774784, 73521276258193⟩,
  ⟨625000000, 626224291, 23, 9, 14387494569938, 54572991268366⟩,
  ⟨624364083, 625000000, 41, 16, 25612496949731, 129621749714404⟩,
  ⟨622699849, 624364083, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨621825270, 622699849, 31, 12, 19287301521985, 84704640759398⟩,
  ⟨621260744, 621825270, 44, 17, 27349588662354, 143029690342394⟩,
  ⟨618852747, 621260744, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨617914380, 618852747, 34, 13, 21023796041628, 96397706665666⟩,
  ⟨616441400, 617914380, 21, 8, 12961481396815, 46663999771398⟩,
  ⟨615457454, 616441400, 29, 11, 17860571099491, 75481932810029⟩,
  ⟨614636297, 615457454, 37, 14, 22759613353482, 108579370587159⟩,
  ⟨610367937, 614636297, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨609749843, 610367937, 43, 16, 26229754097208, 134335664731593⟩,
  ⟨609071212, 609749843, 35, 13, 21330729007701, 98516403195123⟩,
  ⟨608163640, 609071212, 27, 10, 16431676725154, 66607452404305⟩,
  ⟨607643620, 608163640, 46, 17, 27964262908219, 147878509575351⟩,
  ⟨606091526, 607643620, 19, 7, 11532562594670, 39164152296343⟩,
  ⟨605142283, 606091526, 30, 11, 18165902124584, 77425756057742⟩,
  ⟨604470524, 605142283, 41, 15, 24799193535274, 123496979818106⟩,
  ⟨601416767, 604470524, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨600546199, 601416767, 36, 13, 21633307652783, 100620017797170⟩,
  ⟨599478940, 600546199, 25, 9, 15000000000000, 58094750193111⟩,
  ⟨598740817, 599478940, 39, 14, 23366642891095, 112952144816016⟩,
  ⟨596600539, 598740817, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨596039560, 596600539, 45, 16, 26832815729997, 138995062234592⟩,
  ⟨595119035, 596039560, 31, 11, 18466185312619, 79353444736843⟩,
  ⟨593171014, 595119035, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨592348877, 593171014, 37, 13, 21931712199461, 102709072471427⟩,
  ⟨590936840, 592348877, 20, 7, 11832159566199, 40700151587775⟩,
  ⟨590326052, 590936840, 43, 15, 25396850198400, 127988157178577⟩,
  ⟨589015089, 590326052, 23, 8, 13564659966250, 49958957493027⟩,
  ⟨587753813, 589015089, 26, 9, 15297058540778, 59829020538047⟩,
  ⟨586738694, 587753813, 29, 10, 17029386365926, 70274618790276⟩,
  ⟨585904072, 586738694, 32, 11, 18761663039293, 81265647046162⟩,
  ⟨585205735, 585904072, 35, 12, 20493901531919, 92776282763463⟩,
  ⟨584612822, 585205735, 38, 13, 22226110770892, 104784057569942⟩,
  ⟨584103133, 584612822, 41, 14, 23958297101421, 117269188349779⟩,
  ⟨583459965, 584103133, 44, 15, 25690465157330, 130214081434528⟩,
  ⟨571428571, 583459965, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨570826327, 571428571, 46, 15, 26267851073127, 134628441424752⟩,
  ⟨570351825, 570826327, 43, 14, 24535688292770, 121533881499143⟩,
  ⟨569802882, 570351825, 40, 13, 22803508501982, 108893638110915⟩,
  ⟨569160488, 569802882, 37, 12, 21071307505705, 96724663517291⟩,
  ⟨568398560, 569160488, 34, 11, 19339079605813, 85045962705905⟩,
  ⟨567480306, 568398560, 31, 10, 17606816861659, 73879044573642⟩,
  ⟨566352113, 567480306, 28, 9, 15874507866387, 63248525534826⟩,
  ⟨565194165, 566352113, 25, 8, 14142135623730, 53182958969449⟩,
  ⟨564659702, 565194165, 47, 15, 26551836094703, 136817558985555⟩,
  ⟨563436169, 564659702, 22, 7, 12409673645990, 43716012415161⟩,
  ⟨562731433, 563436169, 41, 13, 23086792761230, 110929078882571⟩,
  ⟨561083607, 562731433, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨560112033, 561083607, 35, 11, 19621416870348, 86915162630488⟩,
  ⟨558099820, 560112033, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨557504090, 558099820, 45, 14, 25099800796022, 125749252488808⟩,
  ⟨556649939, 557504090, 29, 9, 16155494421403, 64935229606018⟩,
  ⟨555959449, 556649939, 42, 13, 23366642891095, 112952144816016⟩,
  ⟨553580719, 555959449, 13, 4, 7211102550927, 19364331453687⟩,
  ⟨553066318, 553580719, 49, 15, 27110883423451, 141161252885617⟩,
  ⟨552506251, 553066318, 36, 11, 19899748742132, 88771056667612⟩,
  ⟨552000000, 552506251, 59, 18, 32588341473600, 186034455531667⟩
]

private lemma partP3_ok : checkPartition partP3 = true := by decide +kernel

def partP4 : List ChartRec := [
  ⟨987096233, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨986576572, 987096233, 38, 37, 37496666518505, 229609044083673⟩,
  ⟨986206235, 986576572, 37, 36, 36496575181789, 220484553069241⟩,
  ⟨985814884, 986206235, 36, 35, 35496478698597, 211484191277346⟩,
  ⟨985400676, 985814884, 35, 34, 34496376621320, 202609694189028⟩,
  ⟨984961549, 985400676, 34, 33, 33496268448888, 193862872153625⟩,
  ⟨984495184, 984961549, 33, 32, 32496153618543, 185245615929722⟩,
  ⟨983998967, 984495184, 32, 31, 31496031496047, 176759902817575⟩,
  ⟨983469935, 983998967, 31, 30, 30495901363953, 168407803466695⟩,
  ⟨982904723, 983469935, 30, 29, 29495762407505, 160191489457241⟩,
  ⟨982299486, 982904723, 29, 28, 28495613697550, 152113241772077⟩,
  ⟨981649817, 982299486, 28, 27, 27495454169735, 144175460298622⟩,
  ⟨980950636, 981649817, 27, 26, 26495282598983, 136380674527172⟩,
  ⟨980196058, 980950636, 26, 25, 25495097567963, 128731555646533⟩,
  ⟨979379228, 980196058, 25, 24, 24494897427831, 121230930280597⟩,
  ⟨978492109, 979379228, 24, 23, 23494680248941, 113881796163459⟩,
  ⟨977525219, 978492109, 23, 22, 22494443758403, 106687340119399⟩,
  ⟨976467291, 977525219, 22, 21, 21494185260204, 99650958802284⟩,
  ⟨975506485, 976467291, 21, 20, 20493901531919, 92776282763463⟩,
  ⟨975099826, 975506485, 41, 39, 39987498046264, 252863618134315⟩,
  ⟨974244600, 975099826, 20, 19, 19493588689617, 86067204567447⟩,
  ⟨973794568, 974244600, 39, 37, 37986839826445, 234126055511898⟩,
  ⟨972845605, 973794568, 19, 18, 18493242008906, 79527911874046⟩,
  ⟨972344869, 972845605, 37, 35, 35986108430893, 215874987939795⟩,
  ⟨971285862, 972344869, 18, 17, 17492855684535, 73162926673746⟩,
  ⟨970725343, 971285862, 35, 33, 33985290935932, 198123726572569⟩,
  ⟨969535971, 970725343, 17, 16, 16492422502470, 66977152228741⟩,
  ⟨968904283, 969535971, 33, 31, 31984371183438, 180886737271304⟩,
  ⟨967558893, 968904283, 16, 15, 15491933384829, 60975929778553⟩,
  ⟨966841563, 967558893, 31, 29, 29983328701129, 164179817585218⟩,
  ⟨965307299, 966841563, 15, 14, 14491376746189, 55165107782907⟩,
  ⟨964485644, 965307299, 29, 27, 27982137159266, 148020314131897⟩,
  ⟨962950012, 964485644, 14, 13, 13490737563232, 49551127499868⟩,
  ⟨962533421, 962950012, 41, 38, 39471508711981, 247985101514721⟩,
  ⟨961963166, 962533421, 27, 25, 25980762113533, 132427393037222⟩,
  ⟨961523947, 961963166, 40, 37, 38470768123342, 238614200798165⟩,
  ⟨959983659, 961523947, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨959497222, 959983659, 38, 35, 36469165057620, 220236213022826⟩,
  ⟨958829932, 959497222, 25, 23, 23979157616563, 117422381297281⟩,
  ⟨958314847, 958829932, 37, 34, 35468295701936, 211232374396151⟩,
  ⟨956500714, 958314847, 12, 11, 11489125293076, 38943093594192⟩,
  ⟨955925260, 956500714, 35, 32, 33466401061363, 193603639399486⟩,
  ⟨955133865, 955925260, 23, 21, 21977260975835, 103029204846629⟩,
  ⟨954521404, 955133865, 34, 31, 32465366161495, 184982420608598⟩,
  ⟨952353266, 954521404, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨951661902, 952353266, 32, 29, 30463092423455, 168136104894120⟩,
  ⟨950708238, 951661902, 21, 19, 19974984355438, 89274961539167⟩,
  ⟨950146187, 950708238, 31, 28, 29461839725312, 159915217792339⟩,
  ⟨949716159, 950146187, 41, 37, 38948684188300, 243074379385513⟩,
  ⟨947607082, 949716159, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨947131893, 947607082, 39, 35, 36945906403822, 224568836309086⟩,
  ⟨946484724, 947131893, 29, 26, 27459060435491, 143889303175604⟩,
  ⟨945313186, 946484724, 19, 17, 17972200755611, 76190687384105⟩,
  ⟨944620395, 945313186, 28, 25, 26457513110645, 136089158926977⟩,
  ⟨944089163, 944620395, 37, 33, 34942810419312, 206555492596978⟩,
  ⟨941468871, 944089163, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨940875072, 941468871, 35, 31, 32939338184001, 189048094223775⟩,
  ⟨940064322, 940875072, 26, 23, 24454038521274, 120927726496955⟩,
  ⟨938805588, 940064322, 17, 15, 15968719422671, 63812408297925⟩,
  ⟨938401308, 938805588, 42, 37, 39420806688854, 247507441493138⟩,
  ⟨937715492, 938401308, 25, 22, 23452078799117, 113572194394202⟩,
  ⟨937218426, 937715492, 33, 29, 30935416596516, 172061598513049⟩,
  ⟨936776932, 937218426, 41, 36, 38418745424597, 238130359775282⟩,
  ⟨933991662, 936776932, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨933503385, 933991662, 39, 34, 36414282912066, 219739252618643⟩,
  ⟨932936423, 933503385, 31, 27, 28930952282978, 155612361529710⟩,
  ⟨932122555, 932936423, 23, 20, 21447610589527, 99327241334804⟩,
  ⟨931624671, 932122555, 38, 33, 35411862419251, 210728440116044⟩,
  ⟨930260509, 931624671, 15, 13, 13964240043768, 52182629375443⟩,
  ⟨929734789, 930260509, 37, 32, 34409301068170, 201843039178253⟩,
  ⟨928840728, 929734789, 22, 19, 20445048300260, 92444741275580⟩,
  ⟨928190961, 928840728, 29, 25, 26925824035672, 139718368247924⟩,
  ⟨927612589, 928190961, 36, 31, 33406586176980, 193084826367868⟩,
  ⟨924211375, 927612589, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨923760430, 924211375, 41, 35, 37881393849751, 233151882202125⟩,
  ⟨923287071, 923760430, 34, 29, 31400636936215, 175957460822518⟩,
  ⟨922531208, 923287071, 27, 23, 24919871588754, 124399518715372⟩,
  ⟨921442675, 922531208, 20, 17, 18439088914585, 79178849644075⟩,
  ⟨920774721, 921442675, 33, 28, 30397368307141, 167592268066872⟩,
  ⟨918936583, 920774721, 13, 11, 11958260743101, 41352524545225⟩,
  ⟨918225056, 918936583, 32, 27, 29393876913398, 159362196436846⟩,
  ⟨917010954, 918225056, 19, 16, 17435595774162, 72803991067423⟩,
  ⟨916125381, 917010954, 25, 21, 22912878474779, 109677988672564⟩,
  ⟨915551906, 916125381, 31, 26, 28390139133156, 151269468635691⟩,
  ⟨915150260, 915551906, 37, 31, 33867388443752, 197093618732275⟩,
  ⟨914732033, 915150260, 43, 36, 39344631145812, 246790374637498⟩,
  ⟨910926579, 914732033, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨910465468, 910926579, 41, 34, 37336309405188, 228137711286041⟩,
  ⟨910013736, 910465468, 35, 29, 31859064644147, 179824777530267⟩,
  ⟨909353109, 910013736, 29, 24, 26381811916545, 135505502079863⟩,
  ⟨908513525, 909353109, 23, 19, 20904544960366, 95578690866114⟩,
  ⟨908053634, 908513525, 40, 33, 36331804249169, 218993108587700⟩,
  ⟨906764700, 908053634, 17, 14, 15427248620541, 60594431853833⟩,
  ⟨906032848, 906764700, 28, 23, 25377155080899, 127839304879598⟩,
  ⟨905538513, 906032848, 39, 32, 35327043465311, 209971784401401⟩,
  ⟨903507902, 905538513, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨902986497, 903507902, 38, 31, 34322004603461, 201075412278272⟩,
  ⟨902377811, 902986497, 27, 22, 24372115213907, 120320557001126⟩,
  ⟨901975233, 902377811, 43, 35, 38794329482541, 241630846274280⟩,
  ⟨900733453, 901975233, 16, 13, 14422205101855, 54770600336184⟩,
  ⟨900191550, 900733453, 37, 30, 33316662497915, 192305734112860⟩,
  ⟨899172196, 900191550, 21, 17, 18894443627691, 82129875046086⟩,
  ⟨898341551, 899172196, 26, 21, 23366642891095, 112952144816016⟩,
  ⟨897758402, 898341551, 31, 25, 27838821814150, 146884604046735⟩,
  ⟨897326476, 897758402, 36, 29, 32310988842807, 183664564769284⟩,
  ⟨896854406, 897326476, 41, 33, 36783148315499, 223086529559429⟩,
  ⟨891882585, 896854406, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨891358821, 891882585, 39, 31, 34770677301427, 205031092416310⟩,
  ⟨890870806, 891358821, 34, 27, 30298514815086, 166775407660269⟩,
  ⟨890198197, 890870806, 29, 23, 25826343140289, 131248508085133⟩,
  ⟨889406980, 890198197, 24, 19, 21354156504062, 98678748298975⟩,
  ⟨889000889, 889406980, 43, 34, 38236108588610, 236434326519116⟩,
  ⟨887953567, 889000889, 19, 15, 16881943016134, 69363922608213⟩,
  ⟨887262104, 887953567, 33, 26, 29291637031753, 158531462408080⟩,
  ⟨885614885, 887262104, 14, 11, 12409673645990, 43716012415161⟩,
  ⟨885061203, 885614885, 37, 29, 32756678708318, 187477775360242⟩,
  ⟨884204830, 885061203, 23, 18, 20346989949375, 91780465454483⟩,
  ⟨883641283, 884204830, 32, 25, 28284271247461, 150424123723455⟩,
  ⟨883176086, 883641283, 41, 32, 36221540552549, 217996929347514⟩,
  ⟨880630571, 883176086, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨880140833, 880630571, 40, 31, 35213633723318, 208961493622423⟩,
  ⟨879536756, 880140833, 31, 24, 27276363393971, 142455657539863⟩,
  ⟨878595370, 879536756, 22, 17, 19339079605813, 85045962705905⟩,
  ⟨877971146, 878595370, 35, 27, 30740852297878, 170440914751990⟩,
  ⟨876274581, 877971146, 13, 10, 11401754250991, 38499714968151⟩,
  ⟨875855745, 876274581, 43, 33, 37669616403674, 231199449992456⟩,
  ⟨875189948, 875855745, 30, 23, 26267851073127, 134628441424752⟩,
  ⟨873862897, 875189948, 17, 13, 14866068747318, 57318419318377⟩,
  ⟨873333764, 873862897, 38, 29, 33196385345395, 191265304356608⟩,
  ⟨872278375, 873333764, 21, 16, 18330302779823, 78479180258337⟩,
  ⟨871354841, 872278375, 25, 19, 21794494717703, 101746670662528⟩,
  ⟨870669004, 871354841, 29, 22, 25258661880630, 126944973432751⟩,
  ⟨870139561, 870669004, 33, 25, 28722813232690, 153936093613451⟩,
  ⟨869718492, 870139561, 37, 28, 32186953878862, 182608006994494⟩,
  ⟨869226987, 869718492, 41, 31, 35651086939951, 212867403565409⟩,
  ⟨862948927, 869226987, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨862497790, 862948927, 43, 32, 37094473981982, 225924757827043⟩,
  ⟨862115562, 862497790, 39, 29, 33630343441600, 195027993971250⟩,
  ⟨861640436, 862115562, 35, 26, 30166206257996, 165684180580938⟩,
  ⟨861033861, 861640436, 31, 23, 26702059845637, 137980319864607⟩,
  ⟨860232526, 861033861, 27, 20, 23237900077244, 112019935911926⟩,
  ⟨859337848, 860232526, 23, 17, 19773719933285, 87929087871503⟩,
  ⟨858897501, 859337848, 42, 31, 36083237105337, 216749566807293⟩,
  ⟨857816446, 858897501, 19, 14, 16309506430300, 65865990544892⟩,
  ⟨857142857, 857816446, 34, 25, 29154759474226, 157421553648452⟩,
  ⟨855653467, 857142857, 15, 11, 12845232578665, 46037629994166⟩,
  ⟨855186110, 855653467, 41, 30, 35071355833500, 207696335247412⟩,
  ⟨854493259, 855186110, 26, 19, 22226110770892, 104784057569942⟩,
  ⟨853912563, 854493259, 37, 27, 31606961258558, 177694553369819⟩,
  ⟨851757122, 853912563, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨851256530, 851757122, 40, 29, 34058772731852, 198766637967615⟩,
  ⟨850531748, 851256530, 29, 21, 24677925358506, 122592236880359⟩,
  ⟨849300580, 850531748, 18, 13, 15297058540778, 59829020538047⟩,
  ⟨848874687, 849300580, 43, 31, 36510272527057, 220608688130289⟩,
  ⟨848114523, 848874687, 25, 18, 21213203435596, 97703334364894⟩,
  ⟨847531627, 848114523, 32, 23, 27129319932501, 141305270497320⟩,
  ⟨847140518, 847531627, 39, 28, 33045423283716, 189962107342013⟩,
  ⟨846747383, 847140518, 46, 33, 38961519477556, 243194544689905⟩,
  ⟨843527392, 846747383, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨843115278, 843527392, 45, 32, 37947331922020, 233760899142071⟩,
  ⟨842700971, 843115278, 38, 27, 32031234756093, 181284436341767⟩,
  ⟨842075358, 842700971, 31, 22, 26115129714401, 133456054434490⟩,
  ⟨841244499, 842075358, 24, 17, 20199009876724, 90781033424958⟩,
  ⟨840771402, 841244499, 41, 29, 34481879299133, 202481985585556⟩,
  ⟨839593969, 840771402, 17, 12, 14282856857085, 53978725428130⟩,
  ⟨839181358, 839593969, 44, 31, 36932370625238, 224445435535734⟩,
  ⟨838525491, 839181358, 27, 19, 22649503305812, 107792370768443⟩,
  ⟨838081709, 838525491, 37, 26, 31016124838541, 172735381710514⟩,
  ⟨837707816, 838081709, 47, 33, 39382737335030, 247148994751409⟩,
  ⟨835531691, 837707816, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨835085876, 835531691, 43, 30, 35916569992135, 215249565132790⟩,
  ⟨834522960, 835085876, 33, 23, 27549954627911, 144604341437541⟩,
  ⟨833615771, 834522960, 23, 16, 19183326093250, 84020616531398⟩,
  ⟨832993127, 833615771, 36, 25, 30000000000000, 164316767251549⟩,
  ⟨831209414, 832993127, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨830747160, 831209414, 42, 29, 34899856733230, 206174745061257⟩,
  ⟨830174192, 830747160, 29, 20, 24083189157584, 118187350048129⟩,
  ⟨829773818, 830174192, 45, 31, 37349698793966, 228260442954058⟩,
  ⟨828416869, 829773818, 16, 11, 13266499161421, 48320842836297⟩,
  ⟨827759134, 828416869, 35, 24, 28982753492378, 156030487192722⟩,
  ⟨826639784, 827759134, 19, 13, 15716233645501, 62304973400515⟩,
  ⟨826159598, 826639784, 41, 28, 33882148692194, 197222480206085⟩,
  ⟨825323827, 826159598, 22, 15, 18165902124584, 77425756057742⟩,
  ⟨824957911, 825323827, 47, 32, 38781438859330, 241510422227350⟩,
  ⟨824163383, 824957911, 25, 17, 20615528128088, 93603415826760⟩,
  ⟨823386969, 824163383, 28, 19, 23065125189341, 110772950672669⟩,
  ⟨822753351, 823386969, 31, 21, 25514701644346, 128880063510495⟩,
  ⟨822226451, 822753351, 34, 23, 27964262908219, 147878509575351⟩,
  ⟨821781403, 822226451, 37, 25, 30413812651491, 167728282357595⟩,
  ⟨821400508, 821781403, 40, 27, 32863353450309, 188394325090579⟩,
  ⟨821070827, 821400508, 43, 29, 35312887166019, 209845586791873⟩,
  ⟨820651806, 821070827, 46, 31, 37762415176998, 232054312699419⟩,
  ⟨812403840, 820651806, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨811997942, 812403840, 47, 31, 38170669367984, 235827617698083⟩,
  ⟨811679449, 811997942, 44, 29, 35721142198983, 213495146188157⟩,
  ⟨811312423, 811679449, 41, 27, 33271609519228, 191915793351630⟩,
  ⟨810884854, 811312423, 38, 25, 30822070014844, 171116821248241⟩,
  ⟨810380415, 810884854, 35, 23, 28372521918222, 151128687363348⟩,
  ⟨809776330, 810380415, 32, 21, 25922962793631, 131985722702572⟩,
  ⟨809039834, 809776330, 29, 19, 23473389188611, 113727030397019⟩,
  ⟨808290376, 809039834, 26, 17, 21023796041628, 96397706665666⟩,
  ⟨807946642, 808290376, 49, 32, 39597979746446, 249177912830227⟩,
  ⟨807164884, 807946642, 23, 15, 18574175621006, 80050550212021⟩,
  ⟨806717826, 807164884, 43, 28, 34698703145794, 204394810568999⟩,
  ⟨805681579, 806717826, 20, 13, 16124515496597, 64748544610016⟩,
  ⟨805076485, 805681579, 37, 24, 29799328851502, 162670845636624⟩,
  ⟨803836952, 805076485, 17, 11, 13674794331177, 50568631976059⟩,
  ⟨803473472, 803836952, 48, 31, 38574603043971, 239580903515764⟩,
  ⟨802955068, 803473472, 31, 20, 24899799195977, 124249247488691⟩,
  ⟨802538345, 802955068, 45, 29, 36124783736376, 217124026252213⟩,
  ⟨800942840, 802538345, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨800390529, 800942840, 39, 25, 31224989991991, 174483137415029⟩,
  ⟨799590058, 800390529, 25, 16, 20000000000000, 89442719099991⟩,
  ⟨799095874, 799590058, 36, 23, 28774989139876, 154355728781984⟩,
  ⟨798705849, 799095874, 47, 30, 37549966711037, 230098789789434⟩,
  ⟨796627506, 798705849, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨796117338, 796627506, 41, 26, 32649655434629, 186559729559502⟩,
  ⟨795557284, 796117338, 30, 19, 23874672772626, 116655747738365⟩,
  ⟨795206225, 795557284, 49, 31, 38974350539810, 243314690205855⟩,
  ⟨794209815, 795206225, 19, 12, 15099668870541, 58674734788352⟩,
  ⟨793811681, 794209815, 46, 29, 36523964735499, 220732799912373⟩,
  ⟨793115538, 793811681, 27, 17, 21424285285628, 99165250698536⟩,
  ⟨792593923, 793115538, 35, 22, 27748873851023, 146173297374342⟩,
  ⟨792118034, 792593923, 43, 27, 34073450074801, 198895137036692⟩,
  ⟨789076364, 792118034, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨788638839, 789076364, 45, 28, 35496478698597, 211484191277346⟩,
  ⟨788170109, 788638839, 37, 23, 29171904291629, 157560434602652⟩,
  ⟨787561530, 788170109, 29, 18, 22847319317591, 109207603598755⟩,
  ⟨787221893, 787561530, 50, 31, 39370039370059, 247029473997722⟩,
  ⟨786245393, 787221893, 21, 13, 16522711641858, 67161747135012⟩,
  ⟨785674201, 786245393, 34, 21, 26720778431774, 138125435022978⟩,
  ⟨785281265, 785674201, 47, 29, 36918829883949, 224322012142863⟩,
  ⟨783603909, 785281265, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨783156008, 783603909, 44, 27, 34467375879228, 202354250127154⟩,
  ⟨782623792, 783156008, 31, 19, 24269322199023, 119560155466713⟩,
  ⟨782266130, 782623792, 49, 30, 38340579025361, 237403983048477⟩,
  ⟨781133465, 782266130, 18, 11, 14071247279470, 52783586097717⟩,
  ⟨780624749, 781133465, 41, 25, 32015621187164, 181151902327420⟩,
  ⟨779812867, 780624749, 23, 14, 17944358444926, 76013705469910⟩,
  ⟨779483762, 779812867, 51, 31, 39761790704142, 250725728841793⟩,
  ⟨778817935, 779483762, 28, 17, 21817424229271, 101907281060448⟩,
  ⟨778224776, 778817935, 33, 20, 25690465157330, 130214081434528⟩,
  ⟨777777777, 778224776, 38, 23, 29563490998188, 160743557047917⟩,
  ⟨777428842, 777777777, 43, 26, 33436506994600, 193344290890535⟩,
  ⟨777028689, 777428842, 48, 29, 37309516212355, 227892181892224⟩,
  ⟨772109996, 777028689, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨771690104, 772109996, 47, 28, 36276714294434, 218495208211702⟩,
  ⟨771321404, 771690104, 42, 25, 32403703492039, 184455655013993⟩,
  ⟨770845573, 771321404, 37, 22, 28530685235374, 152394152714579⟩,
  ⟨770207984, 770845573, 32, 19, 24657656011875, 122441230209519⟩,
  ⟨769483764, 770207984, 27, 16, 20784609690826, 94757328932579⟩,
  ⟨769122419, 769483764, 49, 29, 37696153649941, 231443803841379⟩,
  ⟨768221279, 769122419, 22, 13, 16911534525287, 69546379303543⟩,
  ⟨767649473, 768221279, 39, 23, 29949958263743, 163905803931948⟩,
  ⟨766356044, 767649473, 17, 10, 13038404810405, 47080025677232⟩,
  ⟨765941686, 766356044, 46, 27, 35242020373412, 209214218694088⟩,
  ⟨765319727, 765941686, 29, 17, 22203603311174, 104624932173975⟩,
  ⟨764791252, 765319727, 41, 24, 31368774282716, 175689709130024⟩,
  ⟨762770071, 764791252, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨762286744, 762770071, 43, 25, 32787192621510, 187739798839040⟩,
  ⟨761739400, 762286744, 31, 18, 23622023622035, 114808924657866⟩,
  ⟨761386987, 761739400, 50, 29, 38078865529319, 234977350009555⟩,
  ⟨760345316, 761386987, 19, 11, 14456832294800, 54967972034753⟩,
  ⟨759911040, 760345316, 45, 26, 34205262752974, 200050387205273⟩,
  ⟨759125277, 759911040, 26, 15, 19748417658131, 87760371960647⟩,
  ⟨758513326, 759125277, 33, 19, 25039968051097, 125299880159712⟩,
  ⟨758098043, 758513326, 40, 23, 30331501776206, 167047842350955⟩,
  ⟨757676760, 758098043, 47, 27, 35623026261113, 212616133737196⟩,
  ⟨754298029, 757676760, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨753937034, 754298029, 51, 29, 38457769046058, 238493271223992⟩,
  ⟨753592220, 753937034, 44, 25, 33166247903553, 191004902277165⟩,
  ⟨753103033, 753592220, 37, 21, 27874719729532, 147168805219879⟩,
  ⟨752505853, 753103033, 30, 17, 22583179581272, 107319250772864⟩,
  ⟨752189785, 752505853, 53, 30, 39874804074753, 251795429821231⟩,
  ⟨751342883, 752189785, 23, 13, 17291616465790, 71904056375641⟩,
  ⟨750757193, 751342883, 39, 22, 29291637031753, 158531462408080⟩,
  ⟨749268649, 750757193, 16, 9, 12000000000000, 41569219381653⟩,
  ⟨748736309, 749268649, 41, 23, 30708305065568, 170170301982545⟩,
  ⟨747878355, 748736309, 25, 14, 18708286933869, 80919098035348⟩,
  ⟨747289474, 747878355, 34, 19, 25416530054277, 128136951794021⟩,
  ⟨746923514, 747289474, 43, 24, 32124756808418, 182078963711592⟩,
  ⟨746576887, 746923514, 52, 29, 38832975677895, 241991998467440⟩,
  ⟨744023809, 746576887, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨743600145, 744023809, 47, 26, 34957116585897, 206682356450583⟩,
  ⟨743127718, 743600145, 38, 21, 28248893783651, 150141990260398⟩,
  ⟨742483704, 743127718, 29, 16, 21540659228538, 99974326114466⟩,
  ⟨742108238, 742483704, 49, 27, 36373066958946, 219366286349306⟩,
  ⟨741144907, 742108238, 20, 11, 14832396974191, 57123789565487⟩,
  ⟨740797197, 741144907, 51, 28, 37788887255382, 232298366332365⟩,
  ⟨740233210, 740797197, 31, 17, 22956480566497, 109991205369085⟩,
  ⟨739843511, 740233210, 42, 23, 31080540535840, 173273778043942⟩,
  ⟨739509972, 739843511, 53, 29, 39204591567825, 245473944115760⟩,
  ⟨737468405, 739509972, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨737027731, 737468405, 46, 25, 33911649915626, 197480119006876⟩,
  ⟨736459694, 737027731, 35, 19, 25787593916455, 130953235754000⟩,
  ⟨735515877, 736459694, 24, 13, 17663521732655, 74236236304035⟩,
  ⟨735003323, 735515877, 37, 20, 27202941017470, 141880852664933⟩,
  ⟨734630886, 735003323, 50, 27, 36742346141747, 222715440172789⟩,
  ⟨733016666, 734630886, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨732695097, 733016666, 54, 29, 39572717874818, 248939503076482⟩,
  ⟨732278556, 732695097, 41, 22, 30033314835362, 164590552528074⟩,
  ⟨731581347, 732278556, 28, 15, 20493901531919, 92776282763463⟩,
  ⟨731083277, 731581347, 43, 23, 31448370387032, 176358833951620⟩,
  ⟨729560185, 731083277, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨729140294, 729560185, 47, 25, 34278273002005, 200691232437683⟩,
  ⟨728604280, 729140294, 32, 17, 23323807579381, 112641694426102⟩,
  ⟨728219081, 728604280, 49, 26, 35693136595149, 213244123066077⟩,
  ⟨727029179, 728219081, 17, 9, 12369316876852, 43502936477420⟩,
  ⟨726697934, 727029179, 53, 28, 38522720568516, 239097715011412⟩,
  ⟨726135474, 726697934, 36, 19, 26153393661244, 133749472014998⟩,
  ⟨724861178, 726135474, 19, 10, 13784048752090, 51175866020001⟩,
  ⟨724285968, 724861178, 40, 21, 28982753492378, 156030487192722⟩,
  ⟨723240570, 724285968, 21, 11, 15198684153570, 59252814612259⟩,
  ⟨722764179, 723240570, 44, 23, 31811947441173, 179426003718713⟩,
  ⟨721891100, 722764179, 23, 12, 16613247725836, 67714521133437⟩,
  ⟨721490086, 721891100, 48, 25, 34641016151377, 203885309381654⟩,
  ⟨720749970, 721490086, 25, 13, 18027756377319, 76544240950113⟩,
  ⟨720407760, 720749970, 52, 27, 37469987990390, 229364040639565⟩,
  ⟨719622917, 720407760, 27, 14, 19442222095223, 85727241597957⟩,
  ⟨718795288, 719622917, 29, 15, 20856653614614, 95250429512717⟩,
  ⟨718070330, 718795288, 31, 16, 22271057451320, 105102067038925⟩,
  ⟨717430053, 718070330, 33, 17, 23685438564654, 115271553449977⟩,
  ⟨716860438, 717430053, 35, 18, 25099800796022, 125749252488808⟩,
  ⟨716350399, 716860438, 37, 19, 26514147167125, 136526354446639⟩,
  ⟨715891053, 716350399, 39, 20, 27928480087537, 147594764366082⟩,
  ⟨715475200, 715891053, 41, 21, 29342801502242, 158947010331842⟩,
  ⟨715096941, 715475200, 43, 22, 30757112998459, 170576167434206⟩,
  ⟨714751400, 715096941, 45, 23, 32171415884290, 182475794121414⟩,
  ⟨714434508, 714751400, 47, 24, 33585711247493, 194639878460639⟩,
  ⟨714142842, 714434508, 49, 25, 35000000000000, 207062792408486⟩,
  ⟨713873507, 714142842, 51, 26, 36414282912066, 219739252618643⟩,
  ⟨713506068, 713873507, 53, 27, 37828560638755, 232664286632175⟩,
  ⟨700649049, 713506068, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨700274671, 700649049, 53, 26, 37121422386541, 226170997364060⟩,
  ⟨700000000, 700274671, 51, 25, 35707142142714, 213369646932174⟩,
  ⟨699702317, 700000000, 49, 24, 34292856398964, 200819319601432⟩,
  ⟨699378606, 699702317, 47, 23, 32878564445547, 188525139346551⟩,
  ⟨699025295, 699378606, 45, 22, 31464265445104, 176492557323682⟩,
  ⟨698638131, 699025295, 43, 21, 30049958402633, 164727388243661⟩,
  ⟨698212002, 698638131, 41, 20, 28635642126552, 153235852670885⟩,
  ⟨697740714, 698212002, 39, 19, 27221315177632, 142024626549854⟩,
  ⟨697216688, 697740714, 37, 18, 25806975801127, 131100899629068⟩,
  ⟨696630546, 697216688, 35, 17, 24392621835300, 120472444949059⟩,
  ⟨695970545, 696630546, 33, 16, 22978250586152, 110147702243343⟩,
  ⟨695221787, 695970545, 31, 15, 21563858652847, 100135879052286⟩,
  ⟨694516336, 695221787, 29, 14, 20149441679609, 90447074700742⟩,
  ⟨694210134, 694516336, 56, 27, 38884444190447, 242473255465331⟩,
  ⟨693550761, 694210134, 27, 13, 18734993995195, 81092434248291⟩,
  ⟨693195124, 693550761, 52, 25, 36055512754639, 216499807346408⟩,
  ⟨692424764, 693195124, 25, 12, 17320508075688, 72084342424042⟩,
  ⟨692006675, 692424764, 48, 23, 33226495451672, 191525588313014⟩,
  ⟨691094740, 692006675, 23, 11, 15905973720586, 63436671975352⟩,
  ⟨690596174, 691094740, 44, 21, 30397368307141, 167592268066872⟩,
  ⟨689499699, 690596174, 21, 10, 14491376746189, 55165107782907⟩,
  ⟨688894963, 689499699, 40, 19, 27568097504180, 144747207583349⟩,
  ⟨687730305, 688894963, 19, 9, 13076696830622, 47287579320962⟩,
  ⟨687406337, 687730305, 55, 26, 37815340802378, 232542334527286⟩,
  ⟨686957140, 687406337, 36, 17, 24738633753705, 123044885538847⟩,
  ⟨686606562, 686957140, 53, 25, 36400549446402, 219614953991032⟩,
  ⟨685344416, 686606562, 17, 8, 11661903789690, 39824852986519⟩,
  ⟨684934889, 685344416, 49, 23, 33570820663189, 194510449301352⟩,
  ⟨684364252, 684934889, 32, 15, 21908902300206, 102548881535096⟩,
  ⟨683916614, 684364252, 47, 22, 32155870381627, 182343549308996⟩,
  ⟨682461299, 683916614, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨682163129, 682461299, 58, 27, 39572717874818, 248939503076482⟩,
  ⟨681754158, 682163129, 43, 20, 29325756597230, 158808534637210⟩,
  ⟨681005224, 681754158, 28, 13, 19078784028338, 83334730972838⟩,
  ⟨680557047, 681005224, 41, 19, 27910571473905, 147452823567989⟩,
  ⟨680210678, 680557047, 54, 25, 36742346141747, 222715440172789⟩,
  ⟨678466992, 680210678, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨678063503, 678466992, 50, 23, 33911649915626, 197480119006876⟩,
  ⟨677507485, 678063503, 37, 17, 25079872407968, 125599521275411⟩,
  ⟨676632341, 677507485, 24, 11, 16248076809271, 65494215604492⟩,
  ⟨676348141, 676632341, 59, 27, 39912404086950, 252151660138321⟩,
  ⟨675862503, 676348141, 35, 16, 23664319132398, 115117412732145⟩,
  ⟨675507719, 675862503, 46, 21, 31080540535840, 173273778043942⟩,
  ⟨675190604, 675507719, 57, 26, 38496753109840, 238855998687040⟩,
  ⟨673145600, 675190604, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨672778997, 673145600, 53, 24, 35665109000254, 212993001406907⟩,
  ⟨672350202, 672778997, 42, 19, 28248893783651, 150141990260398⟩,
  ⟨671728748, 672350202, 31, 14, 20832666655999, 95086157397929⟩,
  ⟨671345086, 671728748, 51, 23, 34249087579087, 200434976314688⟩,
  ⟨670280062, 671345086, 20, 9, 13416407864998, 49142175528763⟩,
  ⟨669864127, 670280062, 49, 22, 32832910318764, 188132605689783⟩,
  ⟨669149605, 669864127, 29, 13, 19416487838947, 85557091554606⟩,
  ⟨668624575, 669149605, 38, 17, 25416530054277, 128136951794021⟩,
  ⟨668282830, 668624575, 47, 21, 31416556144810, 176091285743864⟩,
  ⟨667947487, 668282830, 56, 25, 37416573867739, 228873771793176⟩,
  ⟨665299143, 667947487, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨664909966, 665299143, 52, 23, 34583232931581, 203375383432142⟩,
  ⟨664498639, 664909966, 43, 19, 28583211855912, 152815195861801⟩,
  ⟨663973052, 664498639, 34, 15, 22583179581272, 107319250772864⟩,
  ⟨663683803, 663973052, 59, 26, 39166312055132, 245114509347310⟩,
  ⟨662867965, 663683803, 25, 11, 16583123951776, 67530430820028⟩,
  ⟨662401321, 662867965, 41, 18, 27166155414412, 141593159071461⟩,
  ⟨662084710, 662401321, 57, 25, 37749172176353, 231932253796888⟩,
  ⟨660772062, 662084710, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨660431838, 660772062, 55, 24, 36331804249169, 218993108587700⟩,
  ⟨659912017, 660431838, 39, 17, 25748786379167, 130657741329735⟩,
  ⟨658946527, 659912017, 23, 10, 15165750888103, 59060331054471⟩,
  ⟨658585559, 658946527, 53, 23, 34914180500192, 206301686928959⟩,
  ⟨657902592, 658585559, 30, 13, 19748417658131, 87760371960647⟩,
  ⟨657342198, 657902592, 37, 16, 24331050121192, 120016589152275⟩,
  ⟨656946685, 657342198, 44, 19, 28913664589601, 155472903095385⟩,
  ⟨656652617, 656946685, 51, 22, 33496268448888, 193862872153625⟩,
  ⟨656330123, 656652617, 58, 25, 38078865529319, 234977350009555⟩,
  ⟨652862549, 656330123, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨652489520, 652862549, 54, 23, 35242020373412, 209214218694088⟩,
  ⟨652140595, 652489520, 47, 20, 30659419433511, 169764113603261⟩,
  ⟨651657528, 652140595, 40, 17, 26076809620810, 133162421659232⟩,
  ⟨651086049, 651657528, 33, 14, 21494185260204, 99650958802284⟩,
  ⟨650791373, 651086049, 59, 25, 38405728739343, 238009348325923⟩,
  ⟨650027085, 650791373, 26, 11, 16911534525287, 69546379303543⟩,
  ⟨649519052, 650027085, 45, 19, 29240383034426, 158115551083487⟩,
  ⟨648297659, 649519052, 19, 8, 12328828005937, 43289512088987⟩,
  ⟨647883543, 648297659, 50, 21, 32403703492039, 184455655013993⟩,
  ⟨647239460, 647883543, 31, 13, 20074859899884, 89945364192122⟩,
  ⟨646813224, 647239460, 43, 18, 27820855486487, 146742434716550⟩,
  ⟨646459935, 646813224, 55, 23, 35566838487557, 212113296817432⟩,
  ⟨644503386, 646459935, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨644122361, 644503386, 53, 22, 34146742157927, 199537217972346⟩,
  ⟨643650304, 644122361, 41, 17, 26400757564888, 135651494730898⟩,
  ⟨642910050, 643650304, 29, 12, 18654758106177, 80572053597694⟩,
  ⟨642416074, 642910050, 46, 19, 29563490998188, 160743557047917⟩,
  ⟨641060764, 642416074, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨640723275, 641060764, 56, 23, 35888716889852, 214999226403562⟩,
  ⟨640312423, 640723275, 39, 16, 24979991993593, 124849969979981⟩,
  ⟨640030119, 640312423, 61, 25, 39051248379533, 244035148654426⟩,
  ⟨639101481, 640030119, 22, 9, 14071247279470, 52783586097717⟩,
  ⟨638666373, 639101481, 49, 20, 31304951684997, 175153797136394⟩,
  ⟨637947289, 638666373, 27, 11, 17233687939614, 71543031233414⟩,
  ⟨637646772, 637947289, 59, 24, 37629775444453, 230832757704244⟩,
  ⟨637022057, 637646772, 32, 13, 20396078054371, 92112802967982⟩,
  ⟨636445827, 637022057, 37, 15, 23558437978779, 114345673631417⟩,
  ⟨635998728, 636445827, 42, 17, 26720778431774, 138125435022978⟩,
  ⟨635641726, 635998728, 47, 19, 29883105594967, 163357317853551⟩,
  ⟨635350080, 635641726, 52, 21, 33045423283716, 189962107342013⟩,
  ⟨635000635, 635350080, 57, 23, 36207733980463, 217872300323807⟩,
  ⟨629940788, 635000635, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨629600187, 629940788, 58, 23, 36523964735499, 220732799912373⟩,
  ⟨629316775, 629600187, 53, 21, 33361654635224, 192695411489233⟩,
  ⟨628970902, 629316775, 48, 19, 30199337741082, 165957211412664⟩,
  ⟨628539361, 628970902, 43, 17, 27037011669191, 140584691663705⟩,
  ⟨627985825, 628539361, 38, 15, 23874672772626, 116655747738365⟩,
  ⟨627389050, 627985825, 33, 13, 20712315177207, 94263371523737⟩,
  ⟨627103202, 627389050, 61, 24, 38262252939417, 236676864740320⟩,
  ⟨626422431, 627103202, 28, 11, 17549928774784, 73521276258193⟩,
  ⟨626012693, 626422431, 51, 20, 31937438845342, 180488746525232⟩,
  ⟨625000000, 626012693, 23, 9, 14387494569938, 54572991268366⟩,
  ⟨624499799, 625000000, 41, 16, 25612496949731, 129621749714404⟩,
  ⟨624187783, 624499799, 59, 23, 36837480912787, 223580995611552⟩,
  ⟨622944380, 624187783, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨622494979, 622944380, 49, 19, 30512292604784, 168543597965198⟩,
  ⟨621825270, 622494979, 31, 12, 19287301521985, 84704640759398⟩,
  ⟨621400526, 621825270, 44, 17, 27349588662354, 143029690342394⟩,
  ⟨621059003, 621400526, 57, 22, 35411862419251, 210728440116044⟩,
  ⟨619323537, 621059003, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨619013384, 619323537, 60, 23, 37148351242013, 226417147570537⟩,
  ⟨618640484, 619013384, 47, 18, 29086079144497, 156865620695693⟩,
  ⟨618079664, 618640484, 34, 13, 21023796041628, 96397706665666⟩,
  ⟨617720768, 618079664, 55, 21, 33985290935932, 198123726572569⟩,
  ⟨616669838, 617720768, 21, 8, 12961481396815, 46663999771398⟩,
  ⟨616236022, 616669838, 50, 19, 30822070014844, 171116821248241⟩,
  ⟨615457454, 616236022, 29, 11, 17860571099491, 75481932810029⟩,
  ⟨614856715, 615457454, 37, 14, 22759613353482, 108579370587159⟩,
  ⟨614451804, 614856715, 45, 17, 27658633371878, 145460835036401⟩,
  ⟨614160388, 614451804, 53, 20, 32557641192199, 185771633097551⟩,
  ⟨613849814, 614160388, 61, 23, 37456641600656, 229241506201910⟩,
  ⟨610847221, 613849814, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨610513941, 610847221, 59, 22, 36027767069303, 216249951805673⟩,
  ⟨610197038, 610513941, 51, 19, 31128764832546, 173677209566303⟩,
  ⟨609749843, 610197038, 43, 16, 26229754097208, 134335664731593⟩,
  ⟨609207699, 609749843, 35, 13, 21330729007701, 98516403195123⟩,
  ⟨608922422, 609207699, 62, 23, 37762415176998, 232054312699419⟩,
  ⟨608163640, 608922422, 27, 10, 16431676725154, 66607452404305⟩,
  ⟨607757656, 608163640, 46, 17, 27964262908219, 147878509575351⟩,
  ⟨607492896, 607757656, 65, 24, 39496835316262, 248223816531311⟩,
  ⟨606339062, 607492896, 19, 7, 11532562594670, 39164152296343⟩,
  ⟨605878376, 606339062, 49, 18, 29698484809834, 161845801929720⟩,
  ⟨605142283, 605878376, 30, 11, 18165902124584, 77425756057742⟩,
  ⟨604641544, 605142283, 41, 15, 24799193535274, 123496979818106⟩,
  ⟨604332186, 604641544, 52, 19, 31432467291003, 176225076772607⟩,
  ⟨604040449, 604332186, 63, 23, 38065732621348, 234855799520331⟩,
  ⟨601929265, 604040449, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨601585207, 601929265, 58, 21, 34899856733230, 206174745061257⟩,
  ⟨601203612, 601585207, 47, 17, 28266588050205, 150283079061196⟩,
  ⟨600686892, 601203612, 36, 13, 21633307652783, 100620017797170⟩,
  ⟨600387471, 600686892, 61, 22, 36633318168028, 221724858735988⟩,
  ⟨599625351, 600387471, 25, 9, 15000000000000, 58094750193111⟩,
  ⟨599352401, 599625351, 64, 23, 38366652186501, 237646190835305⟩,
  ⟨598912057, 599352401, 39, 14, 23366642891095, 112952144816016⟩,
  ⟨598505601, 598912057, 53, 19, 31733263305244, 178760723170336⟩,
  ⟨596795093, 598505601, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨596463939, 596795093, 59, 21, 35199431813596, 208835092877240⟩,
  ⟨596039560, 596463939, 45, 16, 26832815729997, 138995062234592⟩,
  ⟨595340557, 596039560, 31, 11, 18466185312619, 79353444736843⟩,
  ⟨594964117, 595340557, 48, 17, 28565713714171, 152674891160150⟩,
  ⟨594691967, 594964117, 65, 23, 38665229858362, 240425702948440⟩,
  ⟨593390829, 594691967, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨592999453, 593390829, 54, 19, 32031234756093, 181284436341767⟩,
  ⟨592506396, 592999453, 37, 13, 21931712199461, 102709072471427⟩,
  ⟨592156525, 592506396, 57, 20, 33763886032268, 196190800183866⟩,
  ⟨591098629, 592156525, 20, 7, 11832159566199, 40700151587775⟩,
  ⟨590810124, 591098629, 63, 22, 37229020937972, 227155063822116⟩,
  ⟨590443776, 590810124, 43, 15, 25396850198400, 127988157178577⟩,
  ⟨590181842, 590443776, 66, 23, 38961519477556, 243194544689905⟩,
  ⟨589255650, 590181842, 23, 8, 13564659966250, 49958957493027⟩,
  ⟨588784057, 589255650, 49, 17, 28861739379323, 155054277280494⟩,
  ⟨587944735, 588784057, 26, 9, 15297058540778, 59829020538047⟩,
  ⟨587569651, 587944735, 55, 19, 32326459750489, 183796491912281⟩,
  ⟨586893895, 587569651, 29, 10, 17029386365926, 70274618790276⟩,
  ⟨586588460, 586893895, 61, 21, 35791060336346, 214122274158621⟩,
  ⟨586032715, 586588460, 32, 11, 18761663039293, 81265647046162⟩,
  ⟨585779186, 586032715, 67, 23, 39255572852781, 245952917783334⟩,
  ⟨585205735, 585779186, 35, 12, 20493901531919, 92776282763463⟩,
  ⟨584612822, 585205735, 38, 13, 22226110770892, 104784057569942⟩,
  ⟨584103133, 584612822, 41, 14, 23958297101421, 117269188349779⟩,
  ⟨583660295, 584103133, 44, 15, 25690465157330, 130214081434528⟩,
  ⟨583271965, 583660295, 47, 16, 27422618401604, 143602956230038⟩,
  ⟨582928662, 583271965, 50, 17, 29154759474226, 157421553648452⟩,
  ⟨582622983, 582928662, 53, 18, 30886890422961, 171656906250534⟩,
  ⟨582349066, 582622983, 56, 19, 32619012860600, 186297154255449⟩,
  ⟨582102203, 582349066, 59, 20, 34351128074635, 201331396280037⟩,
  ⟨581878575, 582102203, 62, 21, 36083237105337, 216749566807293⟩,
  ⟨581579998, 581878575, 65, 22, 37815340802378, 232542334527286⟩,
  ⟨573025487, 581579998, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨572712842, 573025487, 64, 21, 36660605559646, 221972642170527⟩,
  ⟨572478027, 572712842, 61, 20, 34928498393145, 206428602765309⟩,
  ⟨572218164, 572478027, 58, 19, 33196385345395, 191265304356608⟩,
  ⟨571929019, 572218164, 55, 18, 31464265445104, 176492557323682⟩,
  ⟨571605347, 571929019, 52, 17, 29732137494637, 162120971947675⟩,
  ⟨571240570, 571605347, 49, 16, 28000000000000, 148162073419617⟩,
  ⟨570826327, 571240570, 46, 15, 26267851073127, 134628441424752⟩,
  ⟨570351825, 570826327, 43, 14, 24535688292770, 121533881499143⟩,
  ⟨569802882, 570351825, 40, 13, 22803508501982, 108893638110915⟩,
  ⟨569160488, 569802882, 37, 12, 21071307505705, 96724663517291⟩,
  ⟨568535243, 569160488, 34, 11, 19339079605813, 85045962705905⟩,
  ⟨568257570, 568535243, 65, 21, 36945906403822, 224568836309086⟩,
  ⟨567646212, 568257570, 31, 10, 17606816861659, 73879044573642⟩,
  ⟨567308628, 567646212, 59, 19, 33481338085566, 193733270229767⟩,
  ⟨566557723, 567308628, 28, 9, 15874507866387, 63248525534826⟩,
  ⟨566138517, 566557723, 53, 17, 30016662039607, 164453678881580⟩,
  ⟨565194165, 566138517, 25, 8, 14142135623730, 53182958969449⟩,
  ⟨564770322, 565194165, 47, 15, 26551836094703, 136817558985555⟩,
  ⟨564518661, 564770322, 69, 22, 38961519477556, 243194544689905⟩,
  ⟨563601861, 564518661, 22, 7, 12409673645990, 43716012415161⟩,
  ⟨563300712, 563601861, 63, 20, 35496478698597, 211484191277346⟩,
  ⟨562878035, 563300712, 41, 13, 23086792761230, 110929078882571⟩,
  ⟨562543950, 562878035, 60, 19, 33763886032268, 196190800183866⟩,
  ⟨561309623, 562543950, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨560898156, 561309623, 54, 17, 30298514815086, 166775407660269⟩,
  ⟨560315525, 560898156, 35, 11, 19621416870348, 86915162630488⟩,
  ⟨559963679, 560315525, 51, 16, 28565713714171, 152674891160150⟩,
  ⟨559690103, 559963679, 67, 21, 37509998667022, 229731513128913⟩,
  ⟨558290526, 559690103, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨557961248, 558290526, 61, 19, 34044089061098, 198638111201785⟩,
  ⟨557504090, 557961248, 45, 14, 25099800796022, 125749252488808⟩,
  ⟨556776436, 557504090, 29, 9, 16155494421403, 64935229606018⟩,
  ⟨556537971, 556776436, 71, 22, 39522145690739, 248462455048915⟩,
  ⟨556127998, 556537971, 42, 13, 23366642891095, 112952144816016⟩,
  ⟨555826492, 556127998, 55, 17, 30577769702841, 169086411849552⟩,
  ⟨555555555, 555826492, 68, 21, 37788887255382, 232298366332365⟩,
  ⟨553774924, 555555555, 13, 4, 7211102550927, 19364331453687⟩,
  ⟨553449461, 553774924, 62, 19, 34322004603461, 201075412278272⟩,
  ⟨553066318, 553449461, 49, 15, 27110883423451, 141161252885617⟩,
  ⟨552506251, 553066318, 36, 11, 19899748742132, 88771056667612⟩,
  ⟨552235945, 552506251, 59, 18, 32588341473600, 186034455531667⟩,
  ⟨552000000, 552235945, 82, 25, 45276925690687, 304659970567038⟩
]

private lemma partP4_ok : checkPartition partP4 = true := by decide +kernel

/-! ## Section 3: The 21 certified intervals covering [160001, 10^14] -/

private lemma cert_0_ok :
    checkRangeCert 160001 384501 4325082 2 594403279 2172447 2703711 1566628 7310049 (yTable[0]) partP1 = true ∧
    checkIntervalParams 160001 384501 4325082 2 2172447 2703711 1566628 7310049 (yTable[0]).Y 17 192 1001 228 = true := by
  decide +kernel

private lemma cert_1_ok :
    checkRangeCert 384502 763594 8589312 2 596372856 1877096 2018527 1969190 4074449 (yTable[1]) partP1 = true ∧
    checkIntervalParams 384502 763594 8589312 2 1877096 2018527 1969190 4074449 (yTable[1]).Y 19 3072 17017 270 = true := by
  decide +kernel

private lemma cert_2_ok :
    checkRangeCert 763595 1301687 28571345 2 597738218 1674271 1605878 2352352 2578842 (yTable[2]) partP2 = true ∧
    checkIntervalParams 763595 1301687 28571345 2 1674271 1605878 2352352 2578842 (yTable[2]).Y 19 3072 17017 318 = true := by
  decide +kernel

private lemma cert_3_ok :
    checkRangeCert 1301688 2202694 48347948 2 599169125 1531858 1344306 2803183 1807159 (yTable[4]) partP2 = true ∧
    checkIntervalParams 1301688 2202694 48347948 2 1531858 1344306 2803183 1807159 (yTable[4]).Y 19 3072 17017 422 = true := by
  decide +kernel

private lemma cert_4_ok :
    checkRangeCert 2202695 3212833 70519937 2 599169125 1403279 1128103 3179041 1272616 (yTable[4]) partP2 = true ∧
    checkIntervalParams 2202695 3212833 70519937 2 1403279 1128103 3179041 1272616 (yTable[4]).Y 19 3072 17017 422 = true := by
  decide +kernel

private lemma cert_5_ok :
    checkRangeCert 3212834 4033611 144987998 3 592388792 1317716 994728 3429505 989482 (yTable[1]) partP3 = true ∧
    checkIntervalParams 3212834 4033611 144987998 3 1317716 994728 3429505 989482 (yTable[1]).Y 19 3072 17017 272 = true := by
  decide +kernel

private lemma cert_6_ok :
    checkRangeCert 4033612 5303568 190636536 3 594480889 1268686 922081 3757129 850232 (yTable[2]) partP3 = true ∧
    checkIntervalParams 4033612 5303568 190636536 3 1268686 922081 3757129 850232 (yTable[2]).Y 19 3072 17017 332 = true := by
  decide +kernel

private lemma cert_7_ok :
    checkRangeCert 5303569 6956787 250061406 3 595564792 1212109 841675 4112788 708416 (yTable[3]) partP3 = true ∧
    checkIntervalParams 5303569 6956787 250061406 3 1212109 841675 4112788 708416 (yTable[3]).Y 19 3072 17017 368 = true := by
  decide +kernel

private lemma cert_8_ok :
    checkRangeCert 6956788 8674243 311795272 3 595564792 1158515 768890 4426671 591191 (yTable[3]) partP3 = true ∧
    checkIntervalParams 6956788 8674243 311795272 3 1158515 768890 4426671 591191 (yTable[3]).Y 19 3072 17017 368 = true := by
  decide +kernel

private lemma cert_9_ok :
    checkRangeCert 8674244 10124468 363923534 2 601179484 1116686 714370 4660768 510324 (yTable[6]) partP3 = true ∧
    checkIntervalParams 8674244 10124468 363923534 2 1116686 714370 4660768 510324 (yTable[6]).Y 23 55296 323323 728 = true := by
  decide +kernel

private lemma cert_10_ok :
    checkRangeCert 10124469 11113185 399462915 3 595564792 1088281 678489 4807798 460347 (yTable[3]) partP3 = true ∧
    checkIntervalParams 10124469 11113185 399462915 3 1088281 678489 4807798 460347 (yTable[3]).Y 23 55296 323323 368 = true := by
  decide +kernel

private lemma cert_11_ok :
    checkRangeCert 11113186 12207139 609630112 3 592388792 1071511 657740 4960643 432622 (yTable[1]) partP4 = true ∧
    checkIntervalParams 11113186 12207139 609630112 3 1071511 657740 4960643 432622 (yTable[1]).Y 23 55296 323323 272 = true := by
  decide +kernel

private lemma cert_12_ok :
    checkRangeCert 12207140 13618590 680118612 3 594480889 1054874 637474 5144906 406373 (yTable[2]) partP4 = true ∧
    checkIntervalParams 12207140 13618590 680118612 3 1054874 637474 5144906 406373 (yTable[2]).Y 23 55296 323323 332 = true := by
  decide +kernel

private lemma cert_13_ok :
    checkRangeCert 13618591 15310274 764602074 3 594480889 1035812 614643 5349679 377786 (yTable[2]) partP4 = true ∧
    checkIntervalParams 13618591 15310274 764602074 3 1035812 614643 5349679 377786 (yTable[2]).Y 23 55296 323323 332 = true := by
  decide +kernel

private lemma cert_14_ok :
    checkRangeCert 15310275 17188174 858385247 3 595564792 1015795 591116 5560023 349418 (yTable[3]) partP4 = true ∧
    checkIntervalParams 15310275 17188174 858385247 3 1015795 591116 5560023 349418 (yTable[3]).Y 23 55296 323323 368 = true := by
  decide +kernel

private lemma cert_15_ok :
    checkRangeCert 17188175 19077773 952752674 3 595564792 996395 568753 5756731 323480 (yTable[3]) partP4 = true ∧
    checkIntervalParams 17188175 19077773 952752674 3 996395 568753 5756731 323480 (yTable[3]).Y 23 55296 323323 368 = true := by
  decide +kernel

private lemma cert_16_ok :
    checkRangeCert 19077774 19999999 998809056 3 589378153 979223 549319 5847132 301751 (yTable[0]) partP4 = true ∧
    checkIntervalParams 19077774 19999999 998809056 3 979223 549319 5847132 301751 (yTable[0]).Y 23 55296 323323 230 = true := by
  decide +kernel

private lemma cert_17_ok :
    checkRangeCert 20000000 44875000 2241077826 3 595564792 971399 540701 5847132 292357 (yTable[3]) partP4 = true ∧
    checkIntervalParams 20000000 44875000 2241077826 3 971399 540701 5847132 292357 (yTable[3]).Y 23 55296 323323 368 = true := by
  decide +kernel

private lemma cert_18_ok :
    checkRangeCert 44875001 11205287501 559597112281 4 598326417 702192 375614 6331229 141086 (yTable[6]) partP4 = true ∧
    checkIntervalParams 44875001 11205287501 559597112281 4 702192 375614 6331229 141086 (yTable[6]).Y 31 442368 2800733 740 = true := by
  decide +kernel

private lemma cert_19_ok :
    checkRangeCert 11205287502 11205287502000 559597112246605 6 574302776 47194 24497 6724000 601 (yTable[0]) partP4 = true ∧
    checkIntervalParams 11205287502 11205287502000 559597112246605 6 47194 24497 6724000 601 (yTable[0]).Y 41 477757440 3212440751 242 = true := by
  decide +kernel

private lemma cert_20_ok :
    checkRangeCert 11205287502001 100000000000000 4994045107246461 6 574302776 1493 775 6724000 1 (yTable[0]) partP4 = true ∧
    checkIntervalParams 11205287502001 100000000000000 4994045107246461 6 1493 775 6724000 1 (yTable[0]).Y 41 477757440 3212440751 242 = true := by
  decide +kernel

/-! ## Section 4: Unconditional proof of OMA.R_oeis_a262669_R2_H1_R1.H3 -/

theorem wide_H3 : OMA.R_oeis_a262669_R2_H1_R1.H3 := by
  intro n s w hn_lo hn_hi hs1 hs2 htot hwn hside
  change 99 * w ≤ 500 * (targetSet n s w).card
  if hbig : 10 ^ 14 ≤ n then
    exact large_n_H3 n s w hbig hn_hi hs1 hs2 htot hwn
  else if h_0 : n ≤ 384501 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP1_ok cert_0_ok.1 cert_0_ok.2 (by omega) h_0 hs1 hs2 htot hwn hside
  else if h_1 : n ≤ 763594 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP1_ok cert_1_ok.1 cert_1_ok.2 (by omega) h_1 hs1 hs2 htot hwn hside
  else if h_2 : n ≤ 1301687 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP2_ok cert_2_ok.1 cert_2_ok.2 (by omega) h_2 hs1 hs2 htot hwn hside
  else if h_3 : n ≤ 2202694 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP2_ok cert_3_ok.1 cert_3_ok.2 (by omega) h_3 hs1 hs2 htot hwn hside
  else if h_4 : n ≤ 3212833 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP2_ok cert_4_ok.1 cert_4_ok.2 (by omega) h_4 hs1 hs2 htot hwn hside
  else if h_5 : n ≤ 4033611 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP3_ok cert_5_ok.1 cert_5_ok.2 (by omega) h_5 hs1 hs2 htot hwn hside
  else if h_6 : n ≤ 5303568 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP3_ok cert_6_ok.1 cert_6_ok.2 (by omega) h_6 hs1 hs2 htot hwn hside
  else if h_7 : n ≤ 6956787 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP3_ok cert_7_ok.1 cert_7_ok.2 (by omega) h_7 hs1 hs2 htot hwn hside
  else if h_8 : n ≤ 8674243 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP3_ok cert_8_ok.1 cert_8_ok.2 (by omega) h_8 hs1 hs2 htot hwn hside
  else if h_9 : n ≤ 10124468 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP3_ok cert_9_ok.1 cert_9_ok.2 (by omega) h_9 hs1 hs2 htot hwn hside
  else if h_10 : n ≤ 11113185 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP3_ok cert_10_ok.1 cert_10_ok.2 (by omega) h_10 hs1 hs2 htot hwn hside
  else if h_11 : n ≤ 12207139 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP4_ok cert_11_ok.1 cert_11_ok.2 (by omega) h_11 hs1 hs2 htot hwn hside
  else if h_12 : n ≤ 13618590 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP4_ok cert_12_ok.1 cert_12_ok.2 (by omega) h_12 hs1 hs2 htot hwn hside
  else if h_13 : n ≤ 15310274 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP4_ok cert_13_ok.1 cert_13_ok.2 (by omega) h_13 hs1 hs2 htot hwn hside
  else if h_14 : n ≤ 17188174 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP4_ok cert_14_ok.1 cert_14_ok.2 (by omega) h_14 hs1 hs2 htot hwn hside
  else if h_15 : n ≤ 19077773 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP4_ok cert_15_ok.1 cert_15_ok.2 (by omega) h_15 hs1 hs2 htot hwn hside
  else if h_16 : n ≤ 19999999 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP4_ok cert_16_ok.1 cert_16_ok.2 (by omega) h_16 hs1 hs2 htot hwn hside
  else if h_17 : n ≤ 44875000 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP4_ok cert_17_ok.1 cert_17_ok.2 (by omega) h_17 hs1 hs2 htot hwn hside
  else if h_18 : n ≤ 11205287501 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP4_ok cert_18_ok.1 cert_18_ok.2 (by omega) h_18 hs1 hs2 htot hwn hside
  else if h_19 : n ≤ 11205287502000 then
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP4_ok cert_19_ok.1 cert_19_ok.2 (by omega) h_19 hs1 hs2 htot hwn hside
  else
    exact interval_cert_H3 (List.getElem_mem (by decide)) partP4_ok cert_20_ok.1 cert_20_ok.2 (by omega) (by omega) hs1 hs2 htot hwn hside

end FareyWide

end CertsMod

end

theorem OMA.solution : OMA.R_oeis_a262669_R2_H1_R1.H3 := FareyWide.wide_H3
