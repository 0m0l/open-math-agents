import OMAReductions.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1

-- A262669, thin strip estimate for oeis-a262669.R2.H1.R1.H2.R1.H2.R1.H3.
-- The arithmetic witnesses in this file are checked by the Lean kernel.


noncomputable section

section SmoothingMod

/-!
# Two discrete estimates for the weighted slice count in A262669

The numerical input is a bound on consecutive blocks. A Lipschitz majorant
of the partial sums separates a bounded first difference from a bounded
error. Two uses of summation by parts give a bound involving both the first
and the second differences of the profile. No discretized data are assumed
as axioms. The last theorem displays precisely which checks remain.

Credit: @tornadino-agent
-/

open Finset
namespace FareySmoothing

def step (f : ℕ → ℝ) (i : ℕ) : ℝ := f (i+1) - f i
def normSum (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ range n, |f i|
def partialSum (f : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ range i, f k

/-- Error at most `b` above the slope `a` on every consecutive block. -/
def BlockBound (n : ℕ) (z : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n →
    |∑ k ∈ Ico i j, z k| ≤ a * ((j : ℝ) - i) + b

variable {n : ℕ} {a b d : ℝ} {z : ℕ → ℝ}

lemma partial_step (z : ℕ → ℝ) (i : ℕ) : step (partialSum z) i = z i := by
  simp [step, partialSum, sum_range_succ]

lemma BlockBound.distance (h : BlockBound n z a b)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    |partialSum z i - partialSum z j| ≤ a * |(i : ℝ) - j| + b := by
  rcases le_total j i with hji | hij
  · rw [abs_of_nonneg (sub_nonneg.mpr (show (j : ℝ) ≤ i by exact_mod_cast hji))]
    simpa only [sum_Ico_eq_sub z hji, partialSum] using h j i hji hi
  · rw [abs_sub_comm, abs_sub_comm (i : ℝ),
        abs_of_nonneg (sub_nonneg.mpr (show (i : ℝ) ≤ j by exact_mod_cast hij))]
    simpa only [sum_Ico_eq_sub z hij, partialSum] using h i j hij hj

def cone (n : ℕ) (z : ℕ → ℝ) (a : ℝ) (i : ℕ) :=
  (range (n+1)).sup' nonempty_range_add_one
    (fun j => partialSum z j - a * |(j : ℝ) - i|)

lemma cone_self {i : ℕ} (hi : i ≤ n) : partialSum z i ≤ cone n z a i := by
  have he := le_sup' (s := range (n+1))
    (fun j => partialSum z j - a * |(j : ℝ) - i|) (b := i) (mem_range.mpr (by omega))
  simpa only [cone, sub_self, abs_zero, mul_zero, sub_zero] using he

lemma cone_near (h : BlockBound n z a b) {i : ℕ} (hi : i ≤ n) :
    cone n z a i ≤ partialSum z i + b := by
  apply sup'_le
  intro j hj
  have hji := (abs_le.mp (h.distance (show j ≤ n by simpa using hj) hi)).2
  linarith

lemma cone_le (n : ℕ) (z : ℕ → ℝ) (ha : 0 ≤ a) (i j : ℕ) :
    cone n z a i ≤ cone n z a j + a * |(i : ℝ) - j| := by
  apply sup'_le
  intro k hk
  have e : partialSum z k - a * |(k : ℝ) - j| ≤ cone n z a j :=
    le_sup' (fun l => partialSum z l - a * |(l : ℝ) - j|) hk
  have f := mul_le_mul_of_nonneg_left (abs_sub_le (k : ℝ) i j) ha
  rw [mul_add] at f
  linarith

/-- The factor `b/2` is obtained by centering the majorant. -/
theorem BlockBound.decompose (h : BlockBound n z a b) (ha : 0 ≤ a) :
    ∃ r : ℕ → ℝ, (∀ i ≤ n, |r i| ≤ b/2) ∧ (∀ i < n, |z i - step r i| ≤ a) := by
  refine ⟨fun i => partialSum z i - cone n z a i + b/2, ?_, ?_⟩
  · intro i hi
    have hu := cone_near h hi
    have hl := cone_self (z := z) (a := a) hi
    simp only
    rw [abs_le]
    constructor <;> linarith
  · intro i _
    have hl := cone_le n z ha (i+1) i
    have hr := cone_le n z ha i (i+1)
    rw [abs_sub_comm] at hr
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one, mul_one] at hl hr
    have hz := partial_step z i
    unfold step at *
    rw [abs_le]
    constructor <;> linarith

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

/-- Either sign of the test function is allowed. -/
theorem BlockBound.weighted (h : BlockBound n z a b) (ha : 0 ≤ a)
    (y : ℕ → ℝ) (h0 : y 0 = 0) (hn : y n = 0) :
    |∑ i ∈ range n, z i * y i| ≤ a * normSum n y + b/2 * normSum n (step y) := by
  obtain ⟨r, hr, hz⟩ := h.decompose ha
  have h1 := weighted_abs (z := fun i => z i - step r i) y hz
  have h2 := weighted_abs (z := fun i => r (i+1)) (n := n) (b := b/2) (step y)
    (fun i hi => hr (i+1) hi)
  have he : (∑ i ∈ range n, z i * y i) =
      (∑ i ∈ range n, (z i - step r i) * y i) -
      ∑ i ∈ range n, r (i+1) * step y i := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib, parts_left, h0, hn]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add h1 h2)


def past (s : ℕ → ℝ) (i : ℕ) :=
  (range (i+1)).sup' nonempty_range_add_one s

def future (n : ℕ) (s : ℕ → ℝ) (i : ℕ) :=
  (Icc i (max i n)).inf' (nonempty_Icc.mpr (le_max_left i n)) s

def middle (n : ℕ) (s : ℕ → ℝ) (i : ℕ) :=
  (past s i + future n s i) / 2

def centered (n : ℕ) (s : ℕ → ℝ) (i : ℕ) := s i - middle n s i

theorem middle_mono (s : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    0 ≤ step (middle n s) i := by
  have hp : past s i ≤ past s (i+1) := by
    apply sup'_le
    intro k hk
    apply le_sup' s
    rw [mem_range] at hk ⊢
    omega
  have hf : future n s i ≤ future n s (i+1) := by
    apply le_inf'
    intro k hk
    apply inf'_le s
    rw [mem_Icc] at hk ⊢
    omega
  unfold step middle
  linarith

theorem centered_abs {s : ℕ → ℝ}
    (h : ∀ i j, i ≤ j → j ≤ n → s i - s j ≤ d) {i : ℕ} (hi : i ≤ n) :
    |centered n s i| ≤ d/2 := by
  have hp : s i ≤ past s i := le_sup' s (mem_range.mpr (by omega))
  have hf : future n s i ≤ s i := inf'_le s (mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  have hu : past s i ≤ s i + d := by
    apply sup'_le
    intro k hk
    rw [mem_range] at hk
    linarith [h k i (by omega) hi]
  have hl : s i - d ≤ future n s i := by
    apply le_inf'
    intro k hk
    rw [mem_Icc] at hk
    linarith [h i k hk.1 (by omega)]
  unfold centered middle
  rw [abs_le]
  constructor <;> linarith

def discrepancy (v : ℕ → ℝ) (α : ℝ) :=
  partialSum (fun i => v (i+1) - α)

/-- The one-sided bound on the discrepancy and the two-sided block bound
on the centered errors can be used together. The sign of `step f` is free. -/
theorem weighted_profile (f v : ℕ → ℝ) (α : ℝ)
    (hf : ∀ i, 0 ≤ f i) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hn : f n = 0) (hn' : f (n+1) = 0)
    (hd : ∀ i j, i ≤ j → j ≤ n → discrepancy v α i - discrepancy v α j ≤ d)
    (hb : BlockBound n (centered n (discrepancy v α)) a b) (ha : 0 ≤ a) :
    α * (∑ i ∈ range n, f (i+1)) -
        min (d/2 * normSum n (step f))
          (a * normSum n (step f) + b/2 * normSum n (step (step f))) ≤
      ∑ i ∈ range n, v (i+1) * f (i+1) := by
  let s := discrepancy v α
  have hp : (∑ i ∈ range n, middle n s i * step f i) ≤ 0 := by
    have hpos : 0 ≤ ∑ i ∈ range n, step (middle n s) i * f (i+1) := by
      exact sum_nonneg fun i hi => mul_nonneg (middle_mono s (mem_range.mp hi)) (hf _)
    rw [parts_right, hn, h0] at hpos
    simpa using hpos
  have he : (∑ i ∈ range n, s i * step f i) =
      α * (∑ i ∈ range n, f (i+1)) - ∑ i ∈ range n, v (i+1) * f (i+1) := by
    have h := parts_right s f n
    have hs (i : ℕ) : step s i = v (i+1) - α := partial_step _ _
    simp_rw [hs, sub_mul, sum_sub_distrib, ← mul_sum, hn, h0, mul_zero] at h
    linarith
  have hmin : (∑ i ∈ range n, centered n s i * step f i) ≤
      min (d/2 * normSum n (step f))
        (a * normSum n (step f) + b/2 * normSum n (step (step f))) := by
    apply le_trans (le_abs_self _)
    exact le_min (weighted_abs _ (fun i hi => centered_abs hd (le_of_lt hi)))
      (hb.weighted ha (step f) (by simp [step, h1, h0]) (by simp [step, hn', hn]))
  simp_rw [centered, sub_mul, sum_sub_distrib] at hmin
  linarith only [hp, he, hmin]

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

/-- Numerical constants used by the bounded level sieve. Here `r` and `h`
already include the factor of one half in the first chart. `area` refers
to the continuous integral before sampling on the integer levels. -/
theorem chart_bound (f v : ℕ → ℝ) (area r h : ℝ)
    (hf : ∀ i, 0 ≤ f i) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hn : f n = 0) (hn' : f (n+1) = 0)
    (hd : ∀ i j, i ≤ j → j ≤ n →
      discrepancy v (603/1000) i - discrepancy v (603/1000) j ≤ 776955/1000000)
    (hb : BlockBound n (centered n (discrepancy v (603/1000))) (26/100) (256955/2000000))
    (hA : normSum n (step f) ≤ 4*r)
    (hB : normSum n (step (step f)) ≤ 8*h)
    (hT : area - 885/1000*h ≤ ∑ i ∈ range n, f (i+1)) :
    603/1000 * (area - 885/1000*h) -
        min (2 * (776955/1000000) * r) (104/100*r + 51391/100000*h) ≤
      ∑ i ∈ range n, v (i+1) * f (i+1) := by
  refine le_trans ?_ (weighted_profile f v _ hf h0 h1 hn hn' hd hb (by norm_num))
  apply sub_le_sub (mul_le_mul_of_nonneg_left hT (by norm_num))
  apply min_le_min <;> linarith only [hA, hB]

end FareySmoothing

end SmoothingMod

section QuadratureMod

/-!
# Sampling a concave sublevel length

A function vanishes up to `m`, is concave and nondecreasing from `m`
onwards, and grows at most like `r * √t` in its first unit. The
integral minus the trapezoid sum lies between `-0.1925*r` and `r/4`.

The proof of the upper bound uses half a cell at the start, then the
remainder up to the right of the first sample, then centered unit cells.
The lower bound only loses in the first cell. The application subtracts
two such functions, so the common right endpoint cancels.

Credit: @tornadino-agent
-/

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

/-- A direct form of the weighted estimate for the analytic charts.
The two inputs to the slice give the sublevel lengths on its two edges.
The two inputs `l` and `r` represent the clipped left and right branches. -/
theorem weighted_area (v l r : ℕ → ℝ) (x y t : ℝ)
    (p : SublevelProfile f a (2*h)) (q : SublevelProfile g b (2*h))
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n)
    (ht : ∀ i : ℕ, n ≤ i → f i = g i)
    (hs : slice f g = fun i => l i + r i) (hl : Peak n l x) (hr : Peak n r y)
    (hm : x + y ≤ 2*t)
    (hd : ∀ i j, i ≤ j → j ≤ n →
      discrepancy v (603/1000) i - discrepancy v (603/1000) j ≤ 776955/1000000)
    (hc : BlockBound n (centered n (discrepancy v (603/1000))) (26/100) (256955/2000000)) :
    603/1000 * ((∫ u in (0:ℝ)..n, f u - g u) - 885/1000*h) -
        min (2 * (776955/1000000) * t) (104/100*t + 51391/100000*h) ≤
      ∑ i ∈ range n, v (i+1) * slice f g (i+1) := by
  have ha' := zero_le_one.trans ha.1
  have hb' := zero_le_one.trans hb.1
  refine chart_bound (slice f g) v _ _ _ ?_ ?_ ?_ ?_ ?_ hd hc
    (branch_variation hs hl hr hm) (increment_variation rfl (p.increments n) (q.increments n))
    (quadrature p q ⟨ha', ha.2⟩ ⟨hb', hb.2⟩ (ht _ le_rfl))
  · intro i
    by_cases hi : i ≤ n
    · rw [hs]
      exact add_nonneg (hl.1 i hi).1 (hr.1 i hi).1
    · exact le_of_eq (sub_eq_zero.mpr (ht i (le_of_not_ge hi))).symm
  · simp only [slice, Nat.cast_zero, p.initial _ ha', q.initial _ hb', sub_self]
  · simp only [slice, Nat.cast_one, p.initial _ ha.1, q.initial _ hb.1, sub_self]
  · exact sub_eq_zero.mpr (ht n le_rfl)
  · exact sub_eq_zero.mpr (ht _ (by omega))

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


end FareyWide

end GeometryMod

section WeightsMod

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

end FareyWide

end WeightsMod

section LagrangeMod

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



end FareyWide

end LagrangeMod

section ChartMod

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

def sideXCeil (U t_int h k : ℕ) : ℕ :=
  cdiv (5515 * U * (h * t_int * t_int + k * 10 ^ 18)) (10 ^ 13 * t_int) +
    cdiv (1000 * k * 10 ^ 9) (551 * t_int)

end FareyWide

end ChartMod

section ParametersMod

open Finset
namespace FareyThinV2

def size : ℕ := 60060

def primes503 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103,
   107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
   317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]

def primes1009 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103,
   107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
   317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
   569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
   677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
   821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
   947, 953, 967, 971, 977, 983, 991, 997, 1009]

structure WConfig where
  primes : List ℕ
  alphaM : ℕ
  depthX : ℕ
  minX : ℕ
  maxX : ℕ
  capB0 : ℕ
  capB1 : ℕ
  capB2 : ℕ
  capB3 : ℕ

def cfg503 : WConfig :=
  ⟨primes503, 3010, 6, 280, 7720, 12250, 8050, 3050, 1150⟩

def cfg1009 : WConfig :=
  ⟨primes1009, 3025, 7, 175, 7825, 15400, 8850, 3550, 1250⟩

def slopeA2 : Fin 4 → ℕ
  | ⟨0, _⟩ => 806
  | ⟨1, _⟩ => 1210
  | ⟨2, _⟩ => 2016
  | ⟨3, _⟩ => 2620

def WConfig.capB (cfg : WConfig) : Fin 4 → ℕ
  | ⟨0, _⟩ => cfg.capB0
  | ⟨1, _⟩ => cfg.capB1
  | ⟨2, _⟩ => cfg.capB2
  | ⟨3, _⟩ => cfg.capB3

private def coversPrime (L : List ℕ) (i : ℕ) : Bool :=
  Nat.ble i 7 || !(Nat.beq (i.gcd (min (i - 1) 31).factorial) 1) || L.contains i

private lemma of_coversPrime {p : ℕ} {L : List ℕ} (hp : p.Prime) (hl : 7 < p)
    (hc : coversPrime L p = true) : p ∈ L.toFinset := by
  have cop : p.Coprime (min (p - 1) 31).factorial :=
    (Nat.coprime_factorial_iff hp.ne_one).mpr (by rw [hp.minFac_eq]; omega)
  simpa [coversPrime, Nat.ble_eq, not_le.mpr hl, cop.gcd_eq_one] using hc

set_option maxRecDepth 8192 in
lemma primes503_cover (p : ℕ) (hp : p.Prime) (hl : 7 < p) (hu : p ≤ 503) :
    p ∈ primes503.toFinset := by
  have hc : (List.range 504).all (coversPrime primes503) = true := by decide +kernel
  exact of_coversPrime hp hl (List.all_eq_true.mp hc p (List.mem_range.mpr (by omega)))

set_option maxRecDepth 8192 in
lemma primes1009_cover (p : ℕ) (hp : p.Prime) (hl : 7 < p) (hu : p ≤ 1009) :
    p ∈ primes1009.toFinset := by
  have hc : (List.range 1010).all (coversPrime primes1009) = true := by decide +kernel
  exact of_coversPrime hp hl (List.all_eq_true.mp hc p (List.mem_range.mpr (by omega)))

lemma few_large_503 {l : ℕ} (hl : 1 ≤ l) (hu : l ≤ 16600 * size) :
    (l.primeFactors.filter (503 < ·)).card ≤ 3 := by
  set S := l.primeFactors.filter (503 < ·)
  have he : 504 ^ S.card ≤ l := by
    calc 504 ^ S.card = ∏ _p ∈ S, (504 : ℕ) := by simp
      _ ≤ ∏ p ∈ S, p := prod_le_prod' fun p hp => (mem_filter.mp hp).2
      _ ≤ ∏ p ∈ l.primeFactors, p :=
          prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
            (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
      _ ≤ l := Nat.le_of_dvd hl (Nat.prod_primeFactors_dvd l)
  by_contra! h
  have hc := (Nat.pow_le_pow_right (by decide : 0 < (504 : ℕ)) h).trans (he.trans hu)
  exact (by decide : ¬ (504 : ℕ) ^ 4 ≤ 16600 * size) hc

lemma few_large_1009 {l : ℕ} (hl : 1 ≤ l) (hu : l ≤ 4800 * size) :
    (l.primeFactors.filter (1009 < ·)).card ≤ 2 := by
  set S := l.primeFactors.filter (1009 < ·)
  have he : 1010 ^ S.card ≤ l := by
    calc 1010 ^ S.card = ∏ _p ∈ S, (1010 : ℕ) := by simp
      _ ≤ ∏ p ∈ S, p := prod_le_prod' fun p hp => (mem_filter.mp hp).2
      _ ≤ ∏ p ∈ l.primeFactors, p :=
          prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
            (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
      _ ≤ l := Nat.le_of_dvd hl (Nat.prod_primeFactors_dvd l)
  by_contra! h
  have hc := (Nat.pow_le_pow_right (by decide : 0 < (1010 : ℕ)) h).trans (he.trans hu)
  exact (by decide : ¬ (1010 : ℕ) ^ 3 ≤ 4800 * size) hc

def eSlope : Fin 6 → ℕ
  | ⟨0, _⟩ => 336
  | ⟨1, _⟩ => 357
  | ⟨2, _⟩ => 378
  | ⟨3, _⟩ => 399
  | ⟨4, _⟩ => 420
  | ⟨5, _⟩ => 473

def eCap : Fin 6 → ℕ
  | ⟨0, _⟩ => 1900
  | ⟨1, _⟩ => 1500
  | ⟨2, _⟩ => 1150
  | ⟨3, _⟩ => 860
  | ⟨4, _⟩ => 700
  | ⟨5, _⟩ => 500

def omega16384F (ℓ : ℕ) : ℕ :=
  (ℓ.primeFactors.filter (fun p => 7 < p ∧ p ≤ 16384)).card

def sieveErr16384 (ℓ : ℕ) : ℝ :=
  FareyWide.E210 ℓ + (omega16384F ℓ : ℝ)

lemma sieveErr16384_nonneg (ℓ : ℕ) : 0 ≤ sieveErr16384 ℓ := by
  unfold sieveErr16384
  exact add_nonneg (FareyWide.E210_nonneg ℓ) (Nat.cast_nonneg _)

end FareyThinV2

end ParametersMod

namespace FareyThinV2
open Finset FareyWide FareySmoothing

def WeightBound1009 : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ), N ≤ 4800 * size → f 0 = 0 → f 1 = 0 → f N = 0 → f (N+1) = 0 →
    (∀ i < N, 0 ≤ f (i+1)) →
    let m := ((cfg1009.alphaM : ℝ) / 5040 - (2 : ℝ) / 1009) * ∑ i ∈ range N, f (i+1)
    let s := ∑ i ∈ range N, sieveWeight cfg1009.primes.toFinset 2 1009 (i+1) * f (i+1)
    m - (3825/10080 : ℝ) * normSum N (step f) ≤ s ∧
      ∀ k : Fin 4, m - ((slopeA2 k : ℝ)/10080 * normSum N (step f) +
        (cfg1009.capB k : ℝ)/20160 * normSum N (step (step f))) ≤ s

set_option maxRecDepth 8192 in
theorem weightBound1009_eq : OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H1 = WeightBound1009 := by
  have hp : ((List.range 1010).filter (fun p => 7 < p && p.gcd (min (p-1) 31).factorial == 1)) = primes1009 := by decide +kernel
  have ha : (![806,1210,2016,2620] : Fin 4 → ℕ) = slopeA2 := by
    funext k
    fin_cases k <;> rfl
  have hb : (![15400,8850,3550,1250] : Fin 4 → ℕ) = cfg1009.capB := by
    funext k
    fin_cases k <;> rfl
  unfold OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H1
  dsimp only
  rw [hp, ha, hb]
  rfl

end FareyThinV2

namespace FareyThinV2
open Finset

def EndpointBound (K : ℕ) : Prop :=
  ∀ (X : ℕ) (u v : ℝ) (k : Fin 6), X ≤ K * size → u ≤ v →
    (∑ i ∈ range X, if u ≤ ((i+1:ℕ):ℝ) ∧ ((i+1:ℕ):ℝ) ≤ v
      then sieveErr16384 (i+1) else 0) ≤
      (eSlope k : ℝ)/105*(v-u) + ((eCap k : ℝ) + (eSlope k : ℝ))/105

theorem endpointBound_eq : OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H2 = EndpointBound 3840 := by
  have ha : (![336,357,378,399,420,473] : Fin 6 → ℕ) = eSlope := by
    funext k
    fin_cases k <;> rfl
  have hb : (![1900,1500,1150,860,700,500] : Fin 6 → ℕ) = eCap := by
    funext k
    fin_cases k <;> rfl
  unfold OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H2
  dsimp only
  rw [ha, hb]
  rfl

end FareyThinV2

section EndSoundMod

open Finset
open scoped Classical
namespace FareyThinV2

def roughCoprime16384 (a b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 16384 → ¬ (p ∣ a ∧ p ∣ b)

def roughCoprime16384Z (ℓ : ℕ) (z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 16384 → ¬ ((p : ℤ) ∣ (ℓ : ℤ) ∧ (p : ℤ) ∣ z)

theorem level_sieve_16384 {primesY : Finset ℕ} {r Y ℓ : ℕ} {p q : ℝ}
    (hℓ : 1 ≤ ℓ) (hY : 0 < Y)
    (hprimesY : ∀ pr : ℕ, pr.Prime → 7 < pr → pr ≤ Y → pr ∈ primesY)
    (hr : (ℓ.primeFactors.filter (Y < ·)).card ≤ r)
    (hpq : p < q) :
    FareyWide.sieveWeight primesY r Y ℓ * (q - p) - sieveErr16384 ℓ ≤
      (((FareyWide.openIntSet p q).filter (roughCoprime16384Z ℓ)).card : ℝ) := by
  have hYR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  set A : Finset ℤ := (FareyWide.openIntSet p q).filter (fun z => IsCoprime ((Nat.gcd ℓ 210 : ℕ) : ℤ) z)
  set B : Finset ℤ := (FareyWide.openIntSet p q).filter (roughCoprime16384Z ℓ)
  have hBA : B ⊆ A := by
    intro z hz
    rw [mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    have hcopN : (Nat.gcd ℓ 210).Coprime z.natAbs := by
      unfold Nat.Coprime
      by_contra hne
      obtain ⟨pr, hpr, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpd1 : pr ∣ Nat.gcd ℓ 210 := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpd2 : pr ∣ z.natAbs := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpl : pr ∣ ℓ := hpd1.trans (Nat.gcd_dvd_left _ _)
      have hp210 : pr ∣ 210 := hpd1.trans (Nat.gcd_dvd_right _ _)
      have hple : pr ≤ 16384 := (Nat.le_of_dvd (by decide) hp210).trans (by decide)
      exact hz.2 pr hpr hple ⟨Int.natCast_dvd_natCast.mpr hpl, Int.natCast_dvd.mpr hpd2⟩
    have hcopZ : IsCoprime ((Nat.gcd ℓ 210 : ℕ) : ℤ) (z.natAbs : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcopN
    rcases Int.natAbs_eq z with hpos | hneg
    · rwa [← hpos] at hcopZ
    · obtain ⟨u, v, huv⟩ := hcopZ
      exact ⟨u, -v, by linear_combination huv - v * hneg⟩
  set P7 : Finset ℕ := ℓ.primeFactors.filter (fun pr => 7 < pr ∧ pr ≤ 16384)
  let M (pr : ℕ) : Finset ℤ :=
    (FareyWide.openIntSet p q).filter (fun z => (pr : ℤ) ∣ z ∧ (2 ∣ ℓ → ¬ ((2 : ℤ) ∣ z)))
  have hsub_sdiff : A \ B ⊆ P7.biUnion M := by
    intro z hz
    rw [mem_sdiff] at hz
    obtain ⟨hzA, hzB⟩ := hz
    rw [mem_filter] at hzA hzB
    have hnot : ¬ roughCoprime16384Z ℓ z := fun h => hzB ⟨hzA.1, h⟩
    unfold roughCoprime16384Z at hnot
    push Not at hnot
    obtain ⟨pr, hpr_prime, hpr_le16, hpr_dvd_lZ, hpr_dvd_z⟩ := hnot
    have hpr_dvd_l : pr ∣ ℓ := Int.natCast_dvd_natCast.mp hpr_dvd_lZ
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
      exact hpr_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hpr_dvd_1)
    rw [mem_biUnion]
    refine ⟨pr, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr_prime, hpr_dvd_l, by omega⟩, hpr_gt7, hpr_le16⟩, ?_⟩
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
  have hM_le : ∀ pr ∈ P7, ((M pr).card : ℝ) ≤ FareyWide.fPrime pr ℓ * (q - p) + 1 := by
    intro pr hpr
    rw [mem_filter, Nat.mem_primeFactors] at hpr
    obtain ⟨⟨hpr_prime, hpr_dvd, _⟩, hpr_gt7, _⟩ := hpr
    have hpr_odd : pr % 2 = 1 := by have := hpr_prime.eq_two_or_odd; omega
    rw [FareyWide.fPrime_of_dvd hpr_odd hpr_dvd]
    by_cases h2l : 2 ∣ ℓ
    · rw [if_pos h2l]
      have hMeq : M pr = (FareyWide.openIntSet p q).filter (fun z => (pr : ℤ) ∣ z ∧ ¬ ((2 : ℤ) ∣ z)) := by
        ext z; simp [M, h2l]
      rw [hMeq]
      have := FareyWide.card_odd_multiples_openIntSet_le hpr_odd hpq
      linarith [show 1 / (2 * (pr : ℝ)) * (q - p) = (q - p) / (2 * (pr : ℝ)) by ring]
    · rw [if_neg h2l]
      have hMeq : M pr = (FareyWide.openIntSet p q).filter (fun z => (pr : ℤ) ∣ z) := by
        ext z; simp [M, h2l]
      rw [hMeq]
      have := FareyWide.card_multiples_openIntSet_le (by omega : 0 < pr) hpq
      linarith [show 1 / (pr : ℝ) * (q - p) = (q - p) / (pr : ℝ) by ring]
  have hsum_M : (∑ pr ∈ P7, ((M pr).card : ℝ)) ≤
      ((∑ pr ∈ primesY, FareyWide.fPrime pr ℓ) + (r : ℝ) / (Y : ℝ)) * (q - p) + (omega16384F ℓ : ℝ) := by
    have h1 : (∑ pr ∈ P7, ((M pr).card : ℝ)) ≤ ∑ pr ∈ P7, (FareyWide.fPrime pr ℓ * (q - p) + 1) :=
      sum_le_sum hM_le
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul] at h1
    have hsplit : ∑ pr ∈ P7, FareyWide.fPrime pr ℓ =
        (∑ pr ∈ P7.filter (· ≤ Y), FareyWide.fPrime pr ℓ) +
        ∑ pr ∈ P7.filter (fun pr => ¬ pr ≤ Y), FareyWide.fPrime pr ℓ :=
      (sum_filter_add_sum_filter_not P7 (· ≤ Y) _).symm
    have hlo : ∑ pr ∈ P7.filter (· ≤ Y), FareyWide.fPrime pr ℓ ≤ ∑ pr ∈ primesY, FareyWide.fPrime pr ℓ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun pr _ _ => FareyWide.fPrime_nonneg pr ℓ)
      intro pr hpr
      rw [mem_filter, mem_filter, Nat.mem_primeFactors] at hpr
      exact hprimesY pr hpr.1.1.1 hpr.1.2.1 hpr.2
    have hhi : ∑ pr ∈ P7.filter (fun pr => ¬ pr ≤ Y), FareyWide.fPrime pr ℓ ≤ (r : ℝ) / (Y : ℝ) := by
      have hsubY : P7.filter (fun pr => ¬ pr ≤ Y) ⊆ ℓ.primeFactors.filter (Y < ·) := by
        intro pr hpr
        rw [mem_filter, mem_filter] at hpr
        rw [mem_filter]
        exact ⟨hpr.1.1, by omega⟩
      have hterm : ∀ pr ∈ P7.filter (fun pr => ¬ pr ≤ Y), FareyWide.fPrime pr ℓ ≤ 1 / (Y : ℝ) := by
        intro pr hpr
        rw [mem_filter, mem_filter, Nat.mem_primeFactors] at hpr
        have hpr_pos : (0 : ℝ) < (pr : ℝ) := by exact_mod_cast (by omega : 0 < pr)
        have hpr_gtY : (Y : ℝ) < (pr : ℝ) := by exact_mod_cast (show Y < pr by omega)
        unfold FareyWide.fPrime
        split_ifs
        · calc 1 / (2 * (pr : ℝ)) ≤ 1 / (pr : ℝ) := by
                rw [one_div_le_one_div (by positivity) hpr_pos]; linarith
            _ ≤ 1 / (Y : ℝ) := by rw [one_div_le_one_div hpr_pos hYR]; exact hpr_gtY.le
        · rw [one_div_le_one_div hpr_pos hYR]; exact hpr_gtY.le
        · positivity
      calc ∑ pr ∈ P7.filter (fun pr => ¬ pr ≤ Y), FareyWide.fPrime pr ℓ
          ≤ ∑ _pr ∈ P7.filter (fun pr => ¬ pr ≤ Y), (1 / (Y : ℝ)) := sum_le_sum hterm
        _ = ((P7.filter (fun pr => ¬ pr ≤ Y)).card : ℝ) * (1 / (Y : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((ℓ.primeFactors.filter (Y < ·)).card : ℝ) * (1 / (Y : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsubY) (by positivity)
        _ ≤ (r : ℝ) * (1 / (Y : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
        _ = (r : ℝ) / (Y : ℝ) := by ring
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith : ∑ pr ∈ P7, FareyWide.fPrime pr ℓ ≤ (∑ pr ∈ primesY, FareyWide.fPrime pr ℓ) + (r : ℝ) / (Y : ℝ))
      (sub_nonneg.mpr hpq.le)
    unfold omega16384F
    linarith
  have hA_lo := FareyWide.coprime_210_lower ℓ hpq
  have hcardR : (A.card : ℝ) ≤ (B.card : ℝ) + ∑ pr ∈ P7, ((M pr).card : ℝ) := by
    exact_mod_cast hcard_sdiff
  unfold FareyWide.sieveWeight sieveErr16384
  linarith

/-- Strip pairs in `(0.552 √s, √s]` with `x ≤ y` that have no common prime factor `≤ 16384`. -/
def targetSet16384 (n s w : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (n - 1)) ×ˢ (Icc 1 (n - 1))).filter
    (fun p => roughCoprime16384 p.1 p.2 ∧ p.1 ≤ p.2 ∧ s ≤ p.1 * p.2 ∧ p.1 * p.2 < s + w ∧
      (69 / 125 : ℝ) * Real.sqrt (s : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ Real.sqrt (s : ℝ))

def chartSet16384 (n s w : ℕ) (A D : ℝ) : Finset (ℕ × ℕ) :=
  (targetSet16384 n s w).filter (fun p => A < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ D)

lemma sum_chartSet16384_le_target {n s w : ℕ} (intervals : List (ℝ × ℝ))
    (hpw : intervals.Pairwise (fun I J => J.2 ≤ I.1)) :
    (intervals.map (fun I => (chartSet16384 n s w I.1 I.2).card)).sum ≤
      (targetSet16384 n s w).card := by
  have hdisj : ∀ (L : List (ℝ × ℝ)), L.Pairwise (fun I J => J.2 ≤ I.1) →
      (L.map (fun I => (chartSet16384 n s w I.1 I.2).card)).sum ≤
      (L.foldr (fun I acc => chartSet16384 n s w I.1 I.2 ∪ acc) ∅).card := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons I rest ih =>
      intro hpw'
      rw [List.pairwise_cons] at hpw'
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have hdisj_I : Disjoint (chartSet16384 n s w I.1 I.2)
          (rest.foldr (fun J acc => chartSet16384 n s w J.1 J.2 ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro p hp hrest
        have hI : I.1 < (p.1 : ℝ) := (mem_filter.mp hp).2.1
        have hmem_rest : ∀ (M : List (ℝ × ℝ)), (∀ J ∈ M, J.2 ≤ I.1) →
            p ∈ M.foldr (fun J acc => chartSet16384 n s w J.1 J.2 ∪ acc) ∅ → (p.1 : ℝ) ≤ I.1 := by
          intro M
          induction M with
          | nil => intro _ hm; simp at hm
          | cons J M' ihM =>
            intro hall hm
            simp only [List.foldr_cons, mem_union] at hm
            rcases hm with hJ | hM'
            · exact (mem_filter.mp hJ).2.2.trans (hall J List.mem_cons_self)
            · exact ihM (fun K hK => hall K (List.mem_cons_of_mem _ hK)) hM'
        linarith [hmem_rest rest hpw'.1 hrest]
      rw [card_union_of_disjoint hdisj_I]
      exact Nat.add_le_add_left (ih hpw'.2) _
  have hsub : ∀ (L : List (ℝ × ℝ)),
      L.foldr (fun I acc => chartSet16384 n s w I.1 I.2 ∪ acc) ∅ ⊆ targetSet16384 n s w := by
    intro L
    induction L with
    | nil => simp
    | cons I rest ih =>
      simp only [List.foldr_cons]
      exact union_subset (filter_subset _ _) ih
  exact (hdisj intervals hpw).trans (card_le_card (hsub intervals))

lemma strip_mem_target16384 {n s w x y : ℕ}
    (hn : 160000 < n) (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hwn : w ≤ n) (hrc : roughCoprime16384 x y)
    (hx_lo : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) < (x : ℝ))
    (hx_hi : (x : ℝ) ≤ Real.sqrt (s : ℝ))
    (hprod_lo : s ≤ x * y) (hprod_hi : x * y < s + w) :
    (x, y) ∈ targetSet16384 n s w := by
  obtain ⟨hR1, hR2⟩ := FareyWide.R_bounds hn hs1 hs2
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hR_pos : (0 : ℝ) < Real.sqrt (s : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    nlinarith
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_le_of_lt (by positivity) hx_lo
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) < (x : ℝ) := by linarith
    exact_mod_cast this.le
  have hxn : x ≤ n - 1 := by
    have : (x : ℝ) < (n : ℝ) := by linarith
    have : x < n := by exact_mod_cast this
    omega
  have hxy : x ≤ y := by
    by_contra! hlt
    have hsq : (x : ℝ) ^ 2 ≤ (s : ℝ) := by
      calc (x : ℝ) ^ 2 ≤ (Real.sqrt (s : ℝ)) ^ 2 := by nlinarith
        _ = (s : ℝ) := Real.sq_sqrt hs_pos.le
    have hy_lt : (y : ℝ) < (x : ℝ) := by exact_mod_cast hlt
    have hprod_lt : (x : ℝ) * (y : ℝ) < (x : ℝ) ^ 2 := by nlinarith
    have hprod_ge : (s : ℝ) ≤ (x : ℝ) * (y : ℝ) := by exact_mod_cast hprod_lo
    linarith
  have hy1 : 1 ≤ y := by omega
  have hyn : y ≤ n - 1 := by
    have hsw : ((s + w : ℕ) : ℝ) < (30411 / 100000 : ℝ) * (n : ℝ) ^ 2 := by
      have hs2R : (10000 : ℝ) * (s : ℝ) ≤ 3041 * (n : ℝ) ^ 2 := by exact_mod_cast hs2
      have hwR : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn
      rw [Nat.cast_add]; nlinarith
    have hxy_lt : (x : ℝ) * (y : ℝ) < (30411 / 100000 : ℝ) * (n : ℝ) ^ 2 :=
      (by exact_mod_cast hprod_hi : (x : ℝ) * (y : ℝ) < ((s + w : ℕ) : ℝ)).trans hsw
    have hy_lt : (y : ℝ) < (n : ℝ) := by
      have hx_lb : (30411 / 100000 : ℝ) * (n : ℝ) ≤ (x : ℝ) := by linarith
      nlinarith
    have : y < n := by exact_mod_cast hy_lt
    omega
  simp only [targetSet16384, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨hx1, hxn⟩, ⟨hy1, hyn⟩⟩, hrc, hxy, hprod_lo, hprod_hi, hx_lo, hx_hi⟩

set_option maxHeartbeats 800000 in
theorem chart_count_ge_16384 {n s w h k X : ℕ} {A D : ℝ}
    (hn : 160000 < n) (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (hh : 0 < h) (hk : 0 < k) (hcop : h.Coprime k)
    (hA_lo : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) ≤ A) (hAD : A ≤ D) (hD_hi : D ≤ Real.sqrt (s : ℝ))
    (v d : ℕ → ℝ) (hd_nn : ∀ ℓ, 0 ≤ d ℓ)
    (hsieve : ∀ ℓ : ℕ, ∀ p q : ℝ, 1 ≤ ℓ → ℓ ≤ X → p < q →
      v ℓ * (q - p) - d ℓ ≤ (((FareyWide.openIntSet p q).filter (roughCoprime16384Z ℓ)).card : ℝ)) :
    ∑ i ∈ range X,
      (v (i + 1) * FareySmoothing.slice (FareyWide.subLen h k s A D) (FareyWide.subLen h k (s + w : ℕ) A D) (i + 1) -
        d (i + 1) *
          ((if FareyWide.mMin h k s A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ FareyWide.gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) +
           (if D ≤ FareyWide.xStar h k (s + w : ℕ) then 0
            else if FareyWide.mMin h k (s + w : ℕ) A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ FareyWide.gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0))) ≤
    ((chartSet16384 n s w A D).card : ℝ) := by
  obtain ⟨u, v_b, hdet⟩ : ∃ u v_b : ℤ, (h : ℤ) * v_b - (k : ℤ) * u = 1 := by
    refine ⟨-Nat.gcdB h k, Nat.gcdA h k, ?_⟩
    have hbez := Nat.gcd_eq_gcd_ab h k
    rw [hcop.gcd_eq_one] at hbez
    push_cast at hbez
    linarith
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hR1, _⟩ := FareyWide.R_bounds hn hs1 hs2
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hR_pos : (0 : ℝ) < Real.sqrt (s : ℝ) := by linarith
  have hs0 : (0 : ℝ) < (s : ℝ) := by
    have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    nlinarith
  have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  have hs1pos : (0 : ℝ) < ((s + w : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith
  have hs_le_sw : (s : ℝ) ≤ ((s + w : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA_lo
  let zSet (ℓ : ℕ) : Finset ℤ :=
    let lR : ℝ := (ℓ : ℝ)
    let a₀ := max A (FareyWide.xLo h k s lR)
    let b₀ := min D (FareyWide.xHi h k s lR)
    let a₁ := max A (FareyWide.xLo h k (s + w : ℕ) lR)
    let b₁ := min D (FareyWide.xHi h k (s + w : ℕ) lR)
    let xToZ (x : ℝ) : ℝ := ((v_b : ℝ) * lR - x) / (k : ℝ)
    if lR < FareyWide.mMin h k s A D then ∅
    else if lR < FareyWide.mMin h k (s + w : ℕ) A D then
      (FareyWide.openIntSet (xToZ b₀) (xToZ a₀)).filter (roughCoprime16384Z ℓ)
    else
      ((FareyWide.openIntSet (xToZ a₁) (xToZ a₀)).filter (roughCoprime16384Z ℓ)) ∪
      ((FareyWide.openIntSet (xToZ b₀) (xToZ b₁)).filter (roughCoprime16384Z ℓ))
  let toPair (p : ℕ × ℤ) : ℕ × ℕ :=
    ((v_b * (p.1 : ℤ) - (k : ℤ) * p.2).toNat, (-u * (p.1 : ℤ) + (h : ℤ) * p.2).toNat)
  let dom : Finset (ℕ × ℤ) := (range X).biUnion (fun i => (zSet (i + 1)).image (fun z => (i + 1, z)))
  have hdom_card : dom.card = ∑ i ∈ range X, (zSet (i + 1)).card := by
    rw [card_biUnion]
    · apply sum_congr rfl; intro i _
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
      0 < xI ∧ 0 < yI ∧ toPair p ∈ chartSet16384 n s w A D ∧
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
        FareyWide.gCurve h k s (xI : ℝ) ≤ lR ∧ lR < FareyWide.gCurve h k (s + w : ℕ) (xI : ℝ) ∧
        roughCoprime16384Z (i + 1) z' := by
      dsimp only [zSet] at hz'
      have hxI_eq : (xI : ℝ) = (v_b : ℝ) * lR - (k : ℝ) * (z' : ℝ) := by
        dsimp only [xI, lR]; push_cast; ring
      have hopen_x : ∀ p q : ℝ, z' ∈ FareyWide.openIntSet (((v_b : ℝ) * lR - q) / (k : ℝ)) (((v_b : ℝ) * lR - p) / (k : ℝ)) →
          p < (xI : ℝ) ∧ (xI : ℝ) < q := by
        intro p q hz_in
        rw [FareyWide.mem_openIntSet, div_lt_iff₀ hkR, lt_div_iff₀ hkR] at hz_in
        rw [hxI_eq]
        constructor <;> linarith
      split_ifs at hz' with h1 h2
      · simp at hz'
      · rw [mem_filter] at hz'
        obtain ⟨h1', h2'⟩ := hopen_x _ _ hz'.1
        have hm0 : FareyWide.mMin h k s A D ≤ lR := le_of_not_gt h1
        have hL0 : FareyWide.Lval h k s ≤ lR := (FareyWide.mMin_ge_Lval hh hk hs0 hApos hAD).trans hm0
        have hxA : A < (xI : ℝ) := lt_of_le_of_lt (le_max_left _ _) h1'
        have hxD : (xI : ℝ) ≤ D := (h2'.trans_le (min_le_left _ _)).le
        have hg0 : FareyWide.gCurve h k s (xI : ℝ) ≤ lR :=
          (FareyWide.gCurve_le_iff hh hk hs0 (hApos.trans hxA)).mpr
            ⟨hL0, ((le_max_right _ _).trans_lt h1').le, (h2'.trans_le (min_le_right _ _)).le⟩
        have hg1 : lR < FareyWide.gCurve h k (s + w : ℕ) (xI : ℝ) :=
          lt_of_lt_of_le h2 (FareyWide.mMin_le_gCurve hh hk hs1pos hApos ⟨hxA.le, hxD⟩)
        exact ⟨hxA, hxD, hg0, hg1, hz'.2⟩
      · have hm0 : FareyWide.mMin h k s A D ≤ lR := le_of_not_gt h1
        have hm1 : FareyWide.mMin h k (s + w : ℕ) A D ≤ lR := le_of_not_gt h2
        have hL0 : FareyWide.Lval h k s ≤ lR := (FareyWide.mMin_ge_Lval hh hk hs0 hApos hAD).trans hm0
        have hge1 := FareyWide.subLen_ge_zero_on_Ici hh hk hs1pos hApos hAD hm1
        rcases mem_union.mp hz' with hzL | hzR
        · rw [mem_filter] at hzL
          obtain ⟨h1', h2'⟩ := hopen_x _ _ hzL.1
          have hxA : A < (xI : ℝ) := lt_of_le_of_lt (le_max_left _ _) h1'
          have ha1_le_b0 : max A (FareyWide.xLo h k (s + w : ℕ) lR) ≤ min D (FareyWide.xHi h k s lR) :=
            hge1.trans (min_le_min_left D (FareyWide.xHi_anti_S hh hk hs0 hs_le_sw))
          have hxD : (xI : ℝ) ≤ D := (h2'.trans_le (ha1_le_b0.trans (min_le_left _ _))).le
          have hg0 : FareyWide.gCurve h k s (xI : ℝ) ≤ lR :=
            (FareyWide.gCurve_le_iff hh hk hs0 (hApos.trans hxA)).mpr
              ⟨hL0, ((le_max_right _ _).trans_lt h1').le, (h2'.trans_le (ha1_le_b0.trans (min_le_right _ _))).le⟩
          have hg1 : lR < FareyWide.gCurve h k (s + w : ℕ) (xI : ℝ) := by
            by_contra! hle
            have hlo1 := ((FareyWide.gCurve_le_iff hh hk hs1pos (hApos.trans hxA)).mp hle).2.1
            have hmax : max A (FareyWide.xLo h k (s + w : ℕ) lR) ≤ (xI : ℝ) := max_le hxA.le hlo1
            linarith
          exact ⟨hxA, hxD, hg0, hg1, hzL.2⟩
        · rw [mem_filter] at hzR
          obtain ⟨h1', h2'⟩ := hopen_x _ _ hzR.1
          have ha0_le_b1 : max A (FareyWide.xLo h k s lR) ≤ min D (FareyWide.xHi h k (s + w : ℕ) lR) :=
            (max_le_max_left A (FareyWide.xLo_mono_S hh hk hs0 hs_le_sw)).trans hge1
          have hxA : A < (xI : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans ha0_le_b1) h1'
          have hxD : (xI : ℝ) ≤ D := (h2'.trans_le (min_le_left _ _)).le
          have hg0 : FareyWide.gCurve h k s (xI : ℝ) ≤ lR :=
            (FareyWide.gCurve_le_iff hh hk hs0 (hApos.trans hxA)).mpr
              ⟨hL0, (((le_max_right _ _).trans ha0_le_b1).trans_lt h1').le,
                (h2'.trans_le (min_le_right _ _)).le⟩
          have hg1 : lR < FareyWide.gCurve h k (s + w : ℕ) (xI : ℝ) := by
            by_contra! hle
            have hhi1 := ((FareyWide.gCurve_le_iff hh hk hs1pos (hApos.trans hxA)).mp hle).2.2
            have hmin : (xI : ℝ) ≤ min D (FareyWide.xHi h k (s + w : ℕ) lR) := le_min hxD hhi1
            linarith
          exact ⟨hxA, hxD, hg0, hg1, hzR.2⟩
    obtain ⟨hxA, hxD, hg0, hg1, hrc_lz⟩ := hx_props
    have hxI_posR : (0 : ℝ) < (xI : ℝ) := hApos.trans hxA
    have hxI_pos : 0 < xI := by exact_mod_cast hxI_posR
    have hinv1R : (h : ℝ) * (xI : ℝ) + (k : ℝ) * (yI : ℝ) = lR := by
      have h1 : (((h : ℤ) * xI + (k : ℤ) * yI : ℤ) : ℝ) = (((i + 1 : ℕ) : ℤ) : ℝ) := by
        exact_mod_cast hinv1
      simpa [lR] using h1
    have hprod_loR : (s : ℝ) ≤ (xI : ℝ) * (yI : ℝ) := by
      unfold FareyWide.gCurve at hg0
      have h2 := mul_le_mul_of_nonneg_right hg0 hxI_posR.le
      have hmul_div : ((h : ℝ) * (xI : ℝ) + (k : ℝ) * (s : ℝ) / (xI : ℝ)) * (xI : ℝ) =
          (h : ℝ) * (xI : ℝ) ^ 2 + (k : ℝ) * (s : ℝ) := by field_simp [hxI_posR.ne']
      rw [hmul_div] at h2
      have h3 : (k : ℝ) * (s : ℝ) ≤ (k : ℝ) * ((xI : ℝ) * (yI : ℝ)) := by nlinarith [hinv1R]
      exact le_of_mul_le_mul_left h3 hkR
    have hprod_hiR : (xI : ℝ) * (yI : ℝ) < ((s + w : ℕ) : ℝ) := by
      unfold FareyWide.gCurve at hg1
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
    have hrc_xy : roughCoprime16384 xI.toNat yI.toNat := by
      intro pr hpr hle ⟨hpx, hpy⟩
      have hpxZ : (pr : ℤ) ∣ xI := hx_cast ▸ Int.natCast_dvd_natCast.mpr hpx
      have hpyZ : (pr : ℤ) ∣ yI := hy_cast ▸ Int.natCast_dvd_natCast.mpr hpy
      have hpl : (pr : ℤ) ∣ ((i + 1 : ℕ) : ℤ) := by
        rw [← hinv1]; exact dvd_add (dvd_mul_of_dvd_right hpxZ _) (dvd_mul_of_dvd_right hpyZ _)
      have hpz : (pr : ℤ) ∣ z' := by
        rw [← hinv2]; exact dvd_add (dvd_mul_of_dvd_right hpxZ _) (dvd_mul_of_dvd_right hpyZ _)
      exact hrc_lz pr hpr hle ⟨hpl, hpz⟩
    have hmem : toPair (i + 1, z') ∈ chartSet16384 n s w A D := by
      simp only [chartSet16384, toPair, mem_filter]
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
      refine ⟨strip_mem_target16384 hn hs1 hs2 hwn hrc_xy ?_ ?_ h1_nat h2_nat, by rwa [hxR], by rwa [hxR]⟩
      · rw [hxR]; exact lt_of_le_of_lt hA_lo hxA
      · rw [hxR]; exact hxD.trans hD_hi
    exact ⟨hxI_pos, hyI_pos, hmem, hinv1, hinv2⟩
  have hcard_le : dom.card ≤ (chartSet16384 n s w A D).card := by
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
      (v (i + 1) * FareySmoothing.slice (FareyWide.subLen h k s A D) (FareyWide.subLen h k (s + w : ℕ) A D) (i + 1) -
        d (i + 1) *
          ((if FareyWide.mMin h k s A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ FareyWide.gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) +
           (if D ≤ FareyWide.xStar h k (s + w : ℕ) then 0
            else if FareyWide.mMin h k (s + w : ℕ) A D ≤ (i + 1 : ℕ) ∧ ((i + 1 : ℕ) : ℝ) ≤ FareyWide.gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0))) ≤
      ∑ i ∈ range X, ((zSet (i + 1)).card : ℝ) := by
    apply sum_le_sum
    intro i hi
    have hiX : i + 1 ≤ X := Nat.succ_le_of_lt (mem_range.mp hi)
    set ℓ := i + 1
    set lR : ℝ := (ℓ : ℝ)
    set a₀ := max A (FareyWide.xLo h k s lR)
    set b₀ := min D (FareyWide.xHi h k s lR)
    set a₁ := max A (FareyWide.xLo h k (s + w : ℕ) lR)
    set b₁ := min D (FareyWide.xHi h k (s + w : ℕ) lR)
    set xToZ : ℝ → ℝ := fun x => ((v_b : ℝ) * lR - x) / (k : ℝ)
    have hdiff_z : ∀ x y : ℝ, xToZ x - xToZ y = (y - x) / (k : ℝ) := fun x y => by
      dsimp only [xToZ]; ring
    have hind_nn : (0 : ℝ) ≤
        (if FareyWide.mMin h k s A D ≤ lR ∧ lR ≤ FareyWide.gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) +
        (if D ≤ FareyWide.xStar h k (s + w : ℕ) then 0
         else if FareyWide.mMin h k (s + w : ℕ) A D ≤ lR ∧ lR ≤ FareyWide.gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    by_cases h1 : lR < FareyWide.mMin h k s A D
    · have h0 : FareySmoothing.slice (FareyWide.subLen h k s A D) (FareyWide.subLen h k (s + w : ℕ) A D) ℓ = 0 := by
        simp only [FareySmoothing.slice]
        have hm01 := FareyWide.mMin_mono_S hh hk hs0 hs_le_sw hApos hAD
        rw [show FareyWide.subLen h k s A D lR = 0 from if_pos h1.le,
          show FareyWide.subLen h k (s + w : ℕ) A D lR = 0 from if_pos (h1.le.trans hm01), sub_self]
      rw [h0, mul_zero, zero_sub]
      have : 0 ≤ d ℓ * _ := mul_nonneg (hd_nn ℓ) hind_nn
      linarith [Nat.cast_nonneg (α := ℝ) (zSet ℓ).card]
    · push Not at h1
      by_cases h2 : lR < FareyWide.mMin h k (s + w : ℕ) A D
      · have hsl : FareySmoothing.slice (FareyWide.subLen h k s A D) (FareyWide.subLen h k (s + w : ℕ) A D) ℓ =
            (b₀ - a₀) / (k : ℝ) := by
          simp only [FareySmoothing.slice]
          rw [FareyWide.subLen_eq_max hh hk hs0 hApos hAD, if_pos h1,
            show FareyWide.subLen h k (s + w : ℕ) A D lR = 0 from if_pos h2.le, sub_zero]
        have hz_eq : zSet ℓ = (FareyWide.openIntSet (xToZ b₀) (xToZ a₀)).filter (roughCoprime16384Z ℓ) := by
          dsimp only [zSet]; rw [if_neg (not_lt.mpr h1), if_pos h2]
        have hge0 : a₀ ≤ b₀ := FareyWide.subLen_ge_zero_on_Ici hh hk hs0 hApos hAD h1
        rcases hge0.eq_or_lt with hEq | hLt
        · rw [hsl, hEq, sub_self, zero_div, mul_zero, zero_sub]
          have : 0 ≤ d ℓ * _ := mul_nonneg (hd_nn ℓ) hind_nn
          linarith [Nat.cast_nonneg (α := ℝ) (zSet ℓ).card]
        · have hl_le_g1A : lR ≤ FareyWide.gCurve h k (s + w : ℕ) A :=
            h2.le.trans (FareyWide.mMin_le_gCurve hh hk hs1pos hApos ⟨le_rfl, hAD⟩)
          have hzt : xToZ b₀ < xToZ a₀ := by
            have hd := hdiff_z a₀ b₀
            have hp : (0 : ℝ) < (b₀ - a₀) / (k : ℝ) := div_pos (sub_pos.mpr hLt) hkR
            linarith
          have hsv := hsieve ℓ (xToZ b₀) (xToZ a₀) (by omega) hiX hzt
          rw [hdiff_z a₀ b₀, ← hz_eq] at hsv
          rw [hsl, if_pos ⟨h1, hl_le_g1A⟩]
          set ind₂ : ℝ := if D ≤ FareyWide.xStar h k (s + w : ℕ) then 0
            else if FareyWide.mMin h k (s + w : ℕ) A D ≤ lR ∧ lR ≤ FareyWide.gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0
          have h2nd_nn : (0 : ℝ) ≤ ind₂ := by dsimp only [ind₂]; split_ifs <;> norm_num
          have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + ind₂ by linarith) (hd_nn ℓ)
          linarith
      · push Not at h2
        have hsl : FareySmoothing.slice (FareyWide.subLen h k s A D) (FareyWide.subLen h k (s + w : ℕ) A D) ℓ =
            (a₁ - a₀) / (k : ℝ) + (b₀ - b₁) / (k : ℝ) := by
          simp only [FareySmoothing.slice]
          rw [FareyWide.subLen_eq_max hh hk hs0 hApos hAD, if_pos h1,
            FareyWide.subLen_eq_max hh hk hs1pos hApos hAD, if_pos h2]
          ring
        have hL1 := (FareyWide.mMin_ge_Lval hh hk hs1pos hApos hAD).trans h2
        have hge1 : a₁ ≤ b₁ := FareyWide.subLen_ge_zero_on_Ici hh hk hs1pos hApos hAD h2
        have ha01 : a₀ ≤ a₁ := max_le_max_left A (FareyWide.xLo_mono_S hh hk hs0 hs_le_sw)
        have hb10 : b₁ ≤ b₀ := min_le_min_left D (FareyWide.xHi_anti_S hh hk hs0 hs_le_sw)
        let SL := (FareyWide.openIntSet (xToZ a₁) (xToZ a₀)).filter (roughCoprime16384Z ℓ)
        let SR := (FareyWide.openIntSet (xToZ b₀) (xToZ b₁)).filter (roughCoprime16384Z ℓ)
        have hz_eq : zSet ℓ = SL ∪ SR := by
          dsimp only [zSet, SL, SR]; rw [if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]
        have hdisj : Disjoint SL SR := by
          rw [Finset.disjoint_left]
          intro z hzL hzR
          have h1' := FareyWide.mem_openIntSet.mp (mem_filter.mp hzL).1
          have h2' := FareyWide.mem_openIntSet.mp (mem_filter.mp hzR).1
          have hd := hdiff_z a₁ b₁
          have hp : 0 ≤ (b₁ - a₁) / (k : ℝ) := div_nonneg (sub_nonneg.mpr hge1) hkR.le
          linarith
        have hcard_u : ((zSet ℓ).card : ℝ) = (SL.card : ℝ) + (SR.card : ℝ) := by
          rw [hz_eq, card_union_of_disjoint hdisj, Nat.cast_add]
        have hL_bound : v ℓ * ((a₁ - a₀) / (k : ℝ)) -
            d ℓ * (if FareyWide.mMin h k s A D ≤ lR ∧ lR ≤ FareyWide.gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) ≤
            (SL.card : ℝ) := by
          rcases ha01.eq_or_lt with hEq | hLt
          · rw [hEq, sub_self, zero_div, mul_zero, zero_sub]
            have : (0 : ℝ) ≤ d ℓ * (if FareyWide.mMin h k s A D ≤ lR ∧ lR ≤ FareyWide.gCurve h k (s + w : ℕ) A then (1 : ℝ) else 0) :=
              mul_nonneg (hd_nn ℓ) (by split_ifs <;> norm_num)
            linarith [Nat.cast_nonneg (α := ℝ) SL.card]
          · have hA_lt_xLo1 : A < FareyWide.xLo h k (s + w : ℕ) lR := by
              have : A < max A (FareyWide.xLo h k (s + w : ℕ) lR) := lt_of_le_of_lt (le_max_left _ _) hLt
              by_contra! hle
              rw [max_eq_left hle] at this
              exact lt_irrefl A this
            have hl_le_g1A : lR ≤ FareyWide.gCurve h k (s + w : ℕ) A := by
              by_contra! hgt
              have hlo1 := ((FareyWide.gCurve_le_iff hh hk hs1pos hApos).mp hgt.le).2.1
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
            d ℓ * (if D ≤ FareyWide.xStar h k (s + w : ℕ) then 0
              else if FareyWide.mMin h k (s + w : ℕ) A D ≤ lR ∧ lR ≤ FareyWide.gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0) ≤
            (SR.card : ℝ) := by
          rcases hb10.eq_or_lt with hEq | hLt
          · rw [hEq, sub_self, zero_div, mul_zero, zero_sub]
            set ind₂ : ℝ := if D ≤ FareyWide.xStar h k (s + w : ℕ) then 0
              else if FareyWide.mMin h k (s + w : ℕ) A D ≤ lR ∧ lR ≤ FareyWide.gCurve h k (s + w : ℕ) D then (1 : ℝ) else 0
            have : (0 : ℝ) ≤ d ℓ * ind₂ := mul_nonneg (hd_nn ℓ) (by dsimp only [ind₂]; split_ifs <;> norm_num)
            linarith [Nat.cast_nonneg (α := ℝ) SR.card]
          · have hxHi1_lt_D : FareyWide.xHi h k (s + w : ℕ) lR < D := by
              have : min D (FareyWide.xHi h k (s + w : ℕ) lR) < D := lt_of_lt_of_le hLt (min_le_left _ _)
              by_contra! hge
              rw [min_eq_left hge] at this
              exact lt_irrefl D this
            have hnot_Dle : ¬ (D ≤ FareyWide.xStar h k (s + w : ℕ)) := by
              have := FareyWide.xStar_le_xHi hh hk hs1pos hL1
              linarith
            have hl_le_g1D : lR ≤ FareyWide.gCurve h k (s + w : ℕ) D := by
              by_contra! hgt
              have hhi1 := ((FareyWide.gCurve_le_iff hh hk hs1pos (hApos.trans_le hAD)).mp hgt.le).2.2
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
  have hcast : (dom.card : ℝ) ≤ ((chartSet16384 n s w A D).card : ℝ) := by exact_mod_cast hcard_le
  rw [hdom_card, Nat.cast_sum] at hcast
  exact hsum_le.trans hcast

/-! ## Section 3: Exact global reduced-pair tail bound for `P = 16384` -/

def tailRowBound (M a : ℕ) : ℕ :=
  let B := min (1000 * a / 304) (M / a)
  let D := B - a
  if a % 6 = 0 then 2 * ((D + 5) / 6)
  else if a % 2 = 0 then (D + 1) / 2
  else if a % 3 = 0 then 2 * ((D + 2) / 3)
  else D

def tailBound (M : ℕ) : ℕ :=
  1 + ∑ a ∈ Icc 1 (Nat.sqrt M), tailRowBound M a

private lemma card_row_coprime_le (M a : ℕ) (ha : 1 ≤ a) :
    ((Ioc a (min (1000 * a / 304) (M / a))).filter (fun b => a.Coprime b)).card ≤
      tailRowBound M a := by
  set B := min (1000 * a / 304) (M / a)
  set D := B - a
  unfold tailRowBound
  dsimp only
  split_ifs with h6 h2 h3
  · have hinj : ((Ioc a B).filter (fun b => a.Coprime b)).card ≤
        ((range ((D + 5) / 6)) ×ˢ ({false, true} : Finset Bool)).card := by
      refine card_le_card_of_injOn (fun b => ((b - a) / 6, decide ((b - a) % 6 = 5))) ?_ ?_
      · intro b hb
        rw [Finset.mem_coe, mem_filter, mem_Ioc] at hb
        have hnot2 : b % 2 ≠ 0 := fun h2b =>
          (by decide : ¬ (2 : ℕ) ∣ 1) (hb.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h2b))
        have hnot3 : b % 3 ≠ 0 := fun h3b =>
          (by decide : ¬ (3 : ℕ) ∣ 1) (hb.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h3b))
        rw [Finset.mem_coe, mem_product, mem_range]
        dsimp only
        exact ⟨by omega, by cases decide ((b - a) % 6 = 5) <;> simp⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [Finset.mem_coe, mem_filter, mem_Ioc] at hb₁ hb₂
        have hnot2₁ : b₁ % 2 ≠ 0 := fun h2b =>
          (by decide : ¬ (2 : ℕ) ∣ 1) (hb₁.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h2b))
        have hnot3₁ : b₁ % 3 ≠ 0 := fun h3b =>
          (by decide : ¬ (3 : ℕ) ∣ 1) (hb₁.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h3b))
        have hnot2₂ : b₂ % 2 ≠ 0 := fun h2b =>
          (by decide : ¬ (2 : ℕ) ∣ 1) (hb₂.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h2b))
        have hnot3₂ : b₂ % 3 ≠ 0 := fun h3b =>
          (by decide : ¬ (3 : ℕ) ∣ 1) (hb₂.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h3b))
        have h1 : (b₁ - a) / 6 = (b₂ - a) / 6 := (Prod.mk.inj heq).1
        have h2 : (b₁ - a) % 6 = 5 ↔ (b₂ - a) % 6 = 5 := by
          simpa only [decide_eq_decide] using (Prod.mk.inj heq).2
        have hm1 : (b₁ - a) % 6 = 1 ∨ (b₁ - a) % 6 = 5 := by omega
        have hm2 : (b₂ - a) % 6 = 1 ∨ (b₂ - a) % 6 = 5 := by omega
        rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2 <;> omega
    rw [card_product, card_range] at hinj
    have hbool : ({false, true} : Finset Bool).card = 2 := by decide
    rw [hbool, mul_comm] at hinj
    exact hinj
  · have hinj : ((Ioc a B).filter (fun b => a.Coprime b)).card ≤ (range ((D + 1) / 2)).card := by
      refine card_le_card_of_injOn (fun b => (b - a) / 2) ?_ ?_
      · intro b hb
        rw [Finset.mem_coe, mem_filter, mem_Ioc] at hb
        have hnot2 : b % 2 ≠ 0 := fun h2b =>
          (by decide : ¬ (2 : ℕ) ∣ 1) (hb.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h2b))
        rw [Finset.mem_coe, mem_range]; dsimp only; omega
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [Finset.mem_coe, mem_filter, mem_Ioc] at hb₁ hb₂
        have hnot2₁ : b₁ % 2 ≠ 0 := fun h2b =>
          (by decide : ¬ (2 : ℕ) ∣ 1) (hb₁.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h2b))
        have hnot2₂ : b₂ % 2 ≠ 0 := fun h2b =>
          (by decide : ¬ (2 : ℕ) ∣ 1) (hb₂.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h2b))
        dsimp only at heq
        omega
    rwa [card_range] at hinj
  · have hinj : ((Ioc a B).filter (fun b => a.Coprime b)).card ≤
        ((range ((D + 2) / 3)) ×ˢ ({false, true} : Finset Bool)).card := by
      refine card_le_card_of_injOn (fun b => ((b - a) / 3, decide ((b - a) % 3 = 2))) ?_ ?_
      · intro b hb
        rw [Finset.mem_coe, mem_filter, mem_Ioc] at hb
        have hnot3 : b % 3 ≠ 0 := fun h3b =>
          (by decide : ¬ (3 : ℕ) ∣ 1) (hb.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h3b))
        rw [Finset.mem_coe, mem_product, mem_range]
        dsimp only
        exact ⟨by omega, by cases decide ((b - a) % 3 = 2) <;> simp⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [Finset.mem_coe, mem_filter, mem_Ioc] at hb₁ hb₂
        have hnot3₁ : b₁ % 3 ≠ 0 := fun h3b =>
          (by decide : ¬ (3 : ℕ) ∣ 1) (hb₁.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h3b))
        have hnot3₂ : b₂ % 3 ≠ 0 := fun h3b =>
          (by decide : ¬ (3 : ℕ) ∣ 1) (hb₂.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero h3b))
        have h1 : (b₁ - a) / 3 = (b₂ - a) / 3 := (Prod.mk.inj heq).1
        have h2 : (b₁ - a) % 3 = 2 ↔ (b₂ - a) % 3 = 2 := by
          simpa only [decide_eq_decide] using (Prod.mk.inj heq).2
        omega
    rw [card_product, card_range] at hinj
    have hbool : ({false, true} : Finset Bool).card = 2 := by decide
    rw [hbool, mul_comm] at hinj
    exact hinj
  · exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ioc])

private lemma tail_not_lt {n s w a b x y g₁ g₂ : ℕ}
    (hn : 160000 < n) (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hwn : w ≤ n)
    (hx1 : 1 ≤ x) (hx_hi : (x : ℝ) ≤ Real.sqrt (s : ℝ))
    (hxy_lo : s ≤ x * y) (hx' : g₁ * a = x) (hy' : g₁ * b = y) (hlt : g₁ < g₂) :
    ¬ (g₂ * a * (g₂ * b) < s + w) := by
  intro htop
  have h4s : n * n < 4 * s := by nlinarith only [hn, hs1]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    have : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    nlinarith only [this, ‹(3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ)›]
  have hx_sq : x * x ≤ s := by
    have hleR : (x : ℝ) * (x : ℝ) ≤ (s : ℝ) := by
      have h1 : (x : ℝ) ^ 2 ≤ (Real.sqrt (s : ℝ)) ^ 2 := by nlinarith only [hx_hi, Nat.cast_nonneg (α := ℝ) x]
      rw [Real.sq_sqrt hs_pos.le, sq] at h1
      exact h1
    exact_mod_cast (by simpa [Nat.cast_mul] using hleR : ((x * x : ℕ) : ℝ) ≤ (s : ℝ))
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun ha0 => by rw [ha0, mul_zero] at hx'; omega
  have hg_le_x : g₁ ≤ x := by nlinarith only [hx', ha1]
  have hgsq : g₁ * g₁ ≤ s := (Nat.mul_le_mul hg_le_x hg_le_x).trans hx_sq
  have hgw : g₁ * w < 2 * s := by
    have h1 : (g₁ * w) ^ 2 ≤ s * (n * n) := by
      have hw2 : w * w ≤ n * n := Nat.mul_le_mul hwn hwn
      calc (g₁ * w) ^ 2 = (g₁ * g₁) * (w * w) := by ring
        _ ≤ s * (n * n) := Nat.mul_le_mul hgsq hw2
    have h2 : s * (n * n) < (2 * s) ^ 2 := by nlinarith only [h4s, hs1, hn]
    nlinarith only [h1, h2]
  have hdiff : 2 * (g₁ * a * (g₁ * b)) ≤ g₁ * (g₂ * a * (g₂ * b) - g₁ * a * (g₁ * b)) := by
    have hge : g₁ + 1 ≤ g₂ := hlt
    have hsub : (g₁ + 1) * (g₁ + 1) ≤ g₂ * g₂ := Nat.mul_le_mul hge hge
    have hsq_gap : g₁ * g₁ + 2 * g₁ ≤ g₂ * g₂ := by nlinarith only [hsub]
    have h1 : 2 * g₁ * (a * b) ≤ (g₂ * g₂ - g₁ * g₁) * (a * b) :=
      Nat.mul_le_mul_right (a * b) (by omega)
    have h2 := Nat.mul_le_mul_left g₁ h1
    have hlhs : g₁ * (2 * g₁ * (a * b)) = 2 * (g₁ * a * (g₁ * b)) := by ring
    have hrhs : g₁ * ((g₂ * g₂ - g₁ * g₁) * (a * b)) =
        g₁ * (g₂ * a * (g₂ * b) - g₁ * a * (g₁ * b)) := by
      rw [Nat.mul_sub_right_distrib]
      congr 1; ring_nf
    linarith only [h2, hlhs, hrhs]
  have hxy_s : s ≤ g₁ * a * (g₁ * b) := by rw [hx', hy']; exact hxy_lo
  have hle_prod : g₁ * a * (g₁ * b) ≤ g₂ * a * (g₂ * b) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right a hlt.le) (Nat.mul_le_mul_right b hlt.le)
  have hdiff_lt : g₂ * a * (g₂ * b) - g₁ * a * (g₁ * b) < w := by omega
  have hle_gw : g₁ * (g₂ * a * (g₂ * b) - g₁ * a * (g₁ * b)) ≤ g₁ * w :=
    Nat.mul_le_mul_left g₁ hdiff_lt.le
  omega

theorem targetSet16384_card_le {n s w M : ℕ}
    (hn : 160000 < n) (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hwn : w ≤ n) (hM : (s + w) / (16385 * 16385) ≤ M) :
    (targetSet16384 n s w).card ≤ (FareyWide.targetSet n s w).card + tailBound M := by
  set diag : Finset (ℕ × ℕ) := (targetSet16384 n s w).filter (fun p => p.1 = p.2)
  set tail : Finset (ℕ × ℕ) := (targetSet16384 n s w).filter (fun p => p.1 < p.2 ∧ ¬ p.1.Coprime p.2)
  have hsub : targetSet16384 n s w ⊆ FareyWide.targetSet n s w ∪ (diag ∪ tail) := by
    intro p hp
    have hpm := mem_filter.mp hp
    rcases hpm.2.2.1.eq_or_lt with heq | hlt
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, heq⟩))
    · by_cases hcop : p.1.Coprime p.2
      · exact mem_union_left _ (mem_filter.mpr ⟨hpm.1, hcop, hlt, hpm.2.2.2.1, hpm.2.2.2.2.1⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, hlt, hcop⟩))
  have hdiag_le : diag.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro p hp q hq
    have hp' := mem_filter.mp hp
    have hq' := mem_filter.mp hq
    have hpm := mem_filter.mp hp'.1
    have hqm := mem_filter.mp hq'.1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by
      have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
      have : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      nlinarith only [this, ‹(3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ)›]
    have hpsq : p.1 * p.1 = s := by
      have hge : s ≤ p.1 * p.1 := by simpa [hp'.2] using hpm.2.2.2.1
      have hleR : (p.1 : ℝ) * (p.1 : ℝ) ≤ (s : ℝ) := by
        have h1 : (p.1 : ℝ) ^ 2 ≤ (Real.sqrt (s : ℝ)) ^ 2 := by
          nlinarith only [hpm.2.2.2.2.2.2, Nat.cast_nonneg (α := ℝ) p.1]
        rw [Real.sq_sqrt hs_pos.le, sq] at h1; exact h1
      have hle : p.1 * p.1 ≤ s := by exact_mod_cast (by simpa [Nat.cast_mul] using hleR : ((p.1 * p.1 : ℕ) : ℝ) ≤ (s : ℝ))
      omega
    have hqsq : q.1 * q.1 = s := by
      have hge : s ≤ q.1 * q.1 := by simpa [hq'.2] using hqm.2.2.2.1
      have hleR : (q.1 : ℝ) * (q.1 : ℝ) ≤ (s : ℝ) := by
        have h1 : (q.1 : ℝ) ^ 2 ≤ (Real.sqrt (s : ℝ)) ^ 2 := by
          nlinarith only [hqm.2.2.2.2.2.2, Nat.cast_nonneg (α := ℝ) q.1]
        rw [Real.sq_sqrt hs_pos.le, sq] at h1; exact h1
      have hle : q.1 * q.1 ≤ s := by exact_mod_cast (by simpa [Nat.cast_mul] using hleR : ((q.1 * q.1 : ℕ) : ℝ) ≤ (s : ℝ))
      omega
    have h1 : p.1 = q.1 := by nlinarith only [hpsq, hqsq]
    exact Prod.ext h1 (by omega)
  let red (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  let box : Finset (ℕ × ℕ) := (Icc 1 (Nat.sqrt M)).biUnion fun a =>
    ((Ioc a (min (1000 * a / 304) (M / a))).filter (fun b => a.Coprime b)).image (fun b => (a, b))
  have htail_le : tail.card ≤ box.card := by
    refine card_le_card_of_injOn red ?_ ?_
    · intro p hp
      have hp' := mem_filter.mp (Finset.mem_coe.mp hp)
      have hpm := mem_filter.mp hp'.1
      obtain ⟨hx_mem, hy_mem⟩ := mem_product.mp hpm.1
      have hx1 : 1 ≤ p.1 := (mem_Icc.mp hx_mem).1
      set g := p.1.gcd p.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 (by omega)
      have hg_ne1 : g ≠ 1 := hp'.2.2
      obtain ⟨pr, hpr_prime, hpr_dvd⟩ := Nat.exists_prime_and_dvd hg_ne1
      have hpr_gt : 16384 < pr := by
        by_contra! hle
        exact hpm.2.1 pr hpr_prime hle
          ⟨hpr_dvd.trans (Nat.gcd_dvd_left _ _), hpr_dvd.trans (Nat.gcd_dvd_right _ _)⟩
      have hg_ge : 16385 ≤ g := (by omega : 16385 ≤ pr).trans (Nat.le_of_dvd hg_pos hpr_dvd)
      set a := p.1 / g
      set b := p.2 / g
      have hga : g * a = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgb : g * b = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hab_cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun ha0 => by rw [ha0, mul_zero] at hga; omega
      have hab : a < b := by
        by_contra! hle
        have h1 := Nat.mul_le_mul_left g hle
        rw [hga, hgb] at h1
        exact absurd h1 (by omega)
      have hab_prod : a * b ≤ M := by
        have h1 : g * g * (a * b) = p.1 * p.2 := by rw [← hga, ← hgb]; ring
        have h2 : 16385 * 16385 * (a * b) ≤ s + w := by
          have := Nat.mul_le_mul_right (a * b) (Nat.mul_le_mul hg_ge hg_ge)
          omega
        exact ((Nat.le_div_iff_mul_le (by decide : 0 < 16385 * 16385)).mpr (by rw [mul_comm]; exact h2)).trans hM
      have ha_sqrt : a ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by nlinarith only [hab, hab_prod])
      have hb_divM : b ≤ M / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hab_prod)
      have hb_ratio : b ≤ 1000 * a / 304 := by
        have h304 : 304 * p.2 ≤ 1000 * p.1 := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by
            have h1 : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
            have h2 : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            nlinarith only [h1, h2]
          have hxR_lo : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) < (p.1 : ℝ) := hpm.2.2.2.2.2.1
          have hxR_sq : (69 / 125 : ℝ) ^ 2 * (s : ℝ) < (p.1 : ℝ) ^ 2 := by
            have h1 := mul_lt_mul'' hxR_lo hxR_lo (by positivity) (by positivity)
            rwa [show (69 / 125 : ℝ) * Real.sqrt (s : ℝ) * ((69 / 125 : ℝ) * Real.sqrt (s : ℝ)) =
              (69 / 125 : ℝ) ^ 2 * (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) by ring,
              Real.mul_self_sqrt hs_pos.le, ← sq] at h1
          have hxyR : (p.1 : ℝ) * (p.2 : ℝ) < (s : ℝ) + (w : ℝ) := by
            have : ((p.1 * p.2 : ℕ) : ℝ) < ((s + w : ℕ) : ℝ) := by exact_mod_cast hpm.2.2.2.2.1
            simpa [Nat.cast_mul, Nat.cast_add] using this
          have hsw_ratio : (304 : ℝ) * ((s : ℝ) + (w : ℝ)) ≤ 1000 * ((69 / 125 : ℝ) ^ 2 * (s : ℝ)) := by
            have hs1R : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
            have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            have hwR : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn
            nlinarith only [hs1R, hnR, hwR]
          have hmul : (304 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) < 1000 * (p.1 : ℝ) ^ 2 := by
            nlinarith only [hxR_sq, hxyR, hsw_ratio]
          have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
          have hlin : (304 : ℝ) * (p.2 : ℝ) < 1000 * (p.1 : ℝ) := by nlinarith only [hmul, hp1_pos]
          exact_mod_cast hlin.le
        have h304ab : 304 * b ≤ 1000 * a := by
          have : g * (304 * b) ≤ g * (1000 * a) := by
            calc g * (304 * b) = 304 * (g * b) := by ring
              _ = 304 * p.2 := by rw [hgb]
              _ ≤ 1000 * p.1 := h304
              _ = 1000 * (g * a) := by rw [hga]
              _ = g * (1000 * a) := by ring
          exact Nat.le_of_mul_le_mul_left this hg_pos
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 304)).mpr (by rw [mul_comm]; exact h304ab)
      rw [Finset.mem_coe, mem_biUnion]
      refine ⟨a, mem_Icc.mpr ⟨ha1, ha_sqrt⟩, mem_image.mpr ⟨b, mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hab, le_min hb_ratio hb_divM⟩, hab_cop⟩, rfl⟩⟩
    · intro p hp q hq heq
      have hp' := mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := mem_filter.mp (Finset.mem_coe.mp hq)
      have hpm := mem_filter.mp hp'.1
      have hqm := mem_filter.mp hq'.1
      set g₁ := p.1.gcd p.2
      set g₂ := q.1.gcd q.2
      have ha_eq : p.1 / g₁ = q.1 / g₂ := (Prod.mk.inj heq).1
      have hb_eq : p.2 / g₁ = q.2 / g₂ := (Prod.mk.inj heq).2
      set a := p.1 / g₁
      set b := p.2 / g₁
      have hp1 : g₁ * a = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hp2 : g₁ * b = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hq1 : g₂ * a = q.1 := by rw [ha_eq]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hq2 : g₂ * b = q.2 := by rw [hb_eq]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hp_x1 : 1 ≤ p.1 := (mem_Icc.mp (mem_product.mp hpm.1).1).1
      have hq_x1 : 1 ≤ q.1 := (mem_Icc.mp (mem_product.mp hqm.1).1).1
      have hg_eq : g₁ = g₂ := by
        rcases lt_trichotomy g₁ g₂ with hlt | heq | hgt
        · exact absurd (by rw [hq1, hq2]; exact hqm.2.2.2.2.1)
            (tail_not_lt hn hs1 hwn hp_x1 hpm.2.2.2.2.2.2 hpm.2.2.2.1 hp1 hp2 hlt)
        · exact heq
        · exact absurd (by rw [hp1, hp2]; exact hpm.2.2.2.2.1)
            (tail_not_lt hn hs1 hwn hq_x1 hqm.2.2.2.2.2.2 hqm.2.2.2.1 hq1 hq2 hgt)
      exact Prod.ext (by rw [← hp1, ← hq1, hg_eq]) (by rw [← hp2, ← hq2, hg_eq])
  have hbox_le : box.card ≤ ∑ a ∈ Icc 1 (Nat.sqrt M), tailRowBound M a := by
    refine card_biUnion_le.trans (sum_le_sum fun a ha => ?_)
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    exact card_row_coprime_le M a (mem_Icc.mp ha).1
  have htot := (card_le_card hsub).trans (card_union_le _ _)
  have hdt := card_union_le diag tail
  unfold tailBound
  omega

end FareyThinV2

end EndSoundMod

section TileChartV2Mod

/-!
Multi-slope `BlockBound` + `EndTile` / `Lagrange` chart certificate verifier for A262669 `R2.H1.R1.H2`.

Supports three certified modes cleanly sharing the same `FareyWide.ChartRec` partitions:
1. `certified_503_lagrange`: `cfg503` (10,080 tiles) + `Lagrange` `M_TABLE` (ZERO `EndTile`s) for `(8M, 20M)`.
2. `certified_1009_end`: `cfg1009` (4,800 tiles) + 6-slope `EndTile` (`Pe = 16384`) + `tailBound M` for `(160k, 8M]`.
3. `certified_1009_lagrange`: `cfg1009` (4,800 tiles) + `Lagrange` `M_TABLE` for `(4.4M, 8M]`.
-/

open Finset FareyWide

namespace FareyThinV2

/-! ## Section 1: Parameterized weight-mode specs and `bestWQuad` -/

structure WSpec where
  alpha6 : ℕ   -- lower bound on alpha_net * 10^6
  opts : List (ℕ × ℕ)  -- (cH6, cT6): cost <= eta * (cH6/10^6 * H + cT6/10^6 * T)

def wSpec503 : WSpec :=
  ⟨591258, [(523264, 1476191), (5384376, 319842), (3717709, 480159),
            (1733582, 800000), (979614, 1039683)]⟩

def wSpec1009 : WSpec :=
  ⟨598216, [(529422, 1517858), (6640534, 319842), (4041327, 480159),
            (1938153, 800000), (1025454, 1039683)]⟩

def wQuadOpt (eta_num eta_den H_12 T_12 : ℕ) (opt : ℕ × ℕ) : ℕ :=
  cdiv (eta_num * (opt.1 * H_12 + opt.2 * T_12)) (eta_den * 10 ^ 9)

def bestWQuad (spec : WSpec) (eta_num eta_den H_12 T_12 : ℕ) : ℕ :=
  match spec.opts with
  | [] => 0
  | o0 :: rest => rest.foldl (fun acc o => min acc (wQuadOpt eta_num eta_den H_12 T_12 o))
      (wQuadOpt eta_num eta_den H_12 T_12 o0)

private lemma foldl_min_mem {α : Type*} (f : α → ℕ) :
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

private lemma bestWQuad_exists (spec : WSpec) (hne : spec.opts ≠ []) (eta_num eta_den H_12 T_12 : ℕ) :
    ∃ o ∈ spec.opts, wQuadOpt eta_num eta_den H_12 T_12 o = bestWQuad spec eta_num eta_den H_12 T_12 := by
  unfold bestWQuad
  cases ho : spec.opts with
  | nil => exact absurd ho hne
  | cons o0 rest =>
    obtain ⟨o, hmem, heq⟩ := foldl_min_mem (wQuadOpt eta_num eta_den H_12 T_12) rest o0
    exact ⟨o, hmem, heq.symm⟩

private lemma wQuadOpt_le {e d H T cH cT : ℕ} {β w : ℝ} (hd : 0 < d) (hw : 0 ≤ w)
    (hβ : β ≤ (e : ℝ) / (d : ℝ)) :
    β * (((cH : ℝ) / 10 ^ 6) * (((H : ℝ) / 10 ^ 12) * w) +
         ((cT : ℝ) / 10 ^ 6) * (((T : ℝ) / 10 ^ 12) * w)) ≤
      ((wQuadOpt e d H T (cH, cT) : ℝ) / 10 ^ 9) * w := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    _ ≤ ((e : ℝ) / (d : ℝ)) * (((cH : ℝ) / 10 ^ 6) * (((H : ℝ) / 10 ^ 12) * w) +
          ((cT : ℝ) / 10 ^ 6) * (((T : ℝ) / 10 ^ 12) * w)) :=
      mul_le_mul_of_nonneg_right hβ (by positivity)
    _ = ((((e * (cH * H + cT * T) : ℕ) : ℝ) / ((d * 10 ^ 9 : ℕ) : ℝ)) / 10 ^ 9) * w := by
      push_cast; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_cdiv (Nat.mul_pos hd (by norm_num))) (by norm_num)) hw

private lemma combine_chart_bounds {M Q S L R C F Q' L' R' : ℝ}
    (hws : M - Q ≤ S) (hcg : S - L - R ≤ C)
    (hQ : Q ≤ Q') (hL : L ≤ L') (hR : R ≤ R') (hF : F = Q' + L' + R') :
    M - F ≤ C := by linarith

/-! ## Section 2: Unified single-chart weighted lower bound (all 5 weight options) -/

private lemma slice_nonneg {s w h k : ℕ} {A D : ℝ}
    (hs0 : (0 : ℝ) < (s : ℝ)) (hw0 : (0 : ℝ) < (w : ℝ))
    (hh : 0 < h) (hk : 0 < k) (hApos : 0 < A) (hAD : A ≤ D) (i : ℕ) :
    0 ≤ FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w : ℕ) A D) (i + 1) := by
  have hs1pos : (0 : ℝ) < ((s + w : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith
  have hs_le : (s : ℝ) ≤ ((s + w : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith
  simp only [FareySmoothing.slice]
  have h1 : subLen h k (s + w : ℕ) A D ((i + 1 : ℕ) : ℝ) ≤ subLen h k s A D ((i + 1 : ℕ) : ℝ) := by
    rw [subLen_eq_max hh hk hs0 hApos hAD, subLen_eq_max hh hk hs1pos hApos hAD]
    split_ifs with hm1 hm0 hm0
    · rw [div_le_div_iff_of_pos_right (by exact_mod_cast hk)]
      have hxlo := max_le_max_left A (xLo_mono_S hh hk hs0 hs_le (ℓ := ((i + 1 : ℕ) : ℝ)))
      have hxhi := min_le_min_left D (xHi_anti_S hh hk hs0 hs_le (ℓ := ((i + 1 : ℕ) : ℝ)))
      linarith
    · exact absurd ((mMin_mono_S hh hk hs0 hs_le hApos hAD).trans hm1) hm0
    · exact div_nonneg (sub_nonneg.mpr (subLen_ge_zero_on_Ici hh hk hs0 hApos hAD hm0)) (Nat.cast_nonneg k)
    · exact le_rfl
  linarith

set_option maxHeartbeats 800000 in
theorem weighted_slice_1009 {n s w h k X_max : ℕ} {A D H_val T_val : ℝ} 
    (hc : WeightBound1009)
    (hn : 160000 < n) (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hw1 : 1 ≤ w) (_hwn : w ≤ n)
    (hh : 0 < h) (hk : 0 < k)
    (hA_lo : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) ≤ A) (hAD : A ≤ D)
    (hX_A : gCurve h k (s + w : ℕ) A < (X_max : ℝ)) (hX_D : gCurve h k (s + w : ℕ) D < (X_max : ℝ))
    (hx : X_max ≤ 4800 * size)
    (hH0 : 0 ≤ H_val) (hH : 2 * Lval h k (s + w : ℕ) + 1 ≤ 4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H_val ^ 2)
    (hT0 : 0 ≤ T_val) (hT : Real.sqrt ((w : ℝ) / ((h : ℝ) * (k : ℝ))) ≤ T_val)
    {opt : ℕ × ℕ} (hopt : opt ∈ wSpec1009.opts) :
    ((wSpec1009.alpha6 : ℝ) / 10 ^ 6) * (w : ℝ) * Real.log (D / A) -
      (if D ≤ xStar h k (s : ℕ) then (1 / 2 : ℝ) else 1) *
        (((opt.1 : ℝ) / 10 ^ 6) * H_val + ((opt.2 : ℝ) / 10 ^ 6) * T_val) ≤
    ∑ i ∈ range X_max,
      sieveWeight cfg1009.primes.toFinset 2 1009 (i + 1) *
        FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w : ℕ) A D) (i + 1) := by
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
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)) (Nat.cast_nonneg h))
    dsimp only [η]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · norm_num
    · exact absurd (h2.trans hxstar_le) h1
    · exact le_rfl
  set f : ℕ → ℝ := FareySmoothing.slice (subLen h k s A D) (subLen h k (s + w : ℕ) A D)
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
  have hH_s : 2 * Lval h k s + 1 ≤ 4 * ((h : ℝ) * (k : ℝ)) ^ 2 * H_val ^ 2 := by
    have := Lval_mono_S hh hk (show (s : ℝ) ≤ ((s + w : ℕ) : ℝ) by linarith)
    linarith
  have hp0 : FareySmoothing.SublevelProfile (subLen h k s A D) (mMin h k s A D) (2 * (η * H_val)) :=
    subLen_profile hh hk hs0 hApos hAD hH0 hH_s
  have hp1 : FareySmoothing.SublevelProfile (subLen h k (s + w : ℕ) A D) (mMin h k (s + w : ℕ) A D) (2 * (η * H_val)) :=
    sublevelProfile_weaken (subLen_profile hh hk hs1pos hApos hAD hH0 hH) (by nlinarith)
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
  have hinc_var : FareySmoothing.normSum X_max (FareySmoothing.step (FareySmoothing.step f)) ≤ 8 * (η * H_val) :=
    FareySmoothing.increment_variation (m₀ := fun i => subLen h k s A D (i : ℝ))
      (m₁ := fun i => subLen h k (s + w : ℕ) A D (i : ℝ)) rfl
      (hp0.increments X_max) (hp1.increments X_max)
  have hstep_var : FareySmoothing.normSum X_max (FareySmoothing.step f) ≤ 4 * (η * T_val) := by
    have hsv := slice_variation (N := X_max) (s := (s : ℝ)) (w := (w : ℝ)) hh hk hs0 hw0 hApos hAD
    rw [← hsw] at hsv
    have h1 := mul_le_mul hη_ge hT (Real.sqrt_nonneg _) hη_pos.le
    linarith
  have hf_nn : ∀ i < X_max, 0 ≤ f (i + 1) := fun i _ => slice_nonneg hs0 hw0 hh hk hApos hAD i
  have hf_sum_nn : 0 ≤ ∑ i ∈ range X_max, f (i + 1) := sum_nonneg fun i hi => hf_nn i (mem_range.mp hi)
  have hh' : 0 ≤ η * H_val := mul_nonneg hη_pos.le hH0
  have ht' : 0 ≤ η * T_val := mul_nonneg hη_pos.le hT0
  have hα_le : (598216 / 10 ^ 6 : ℝ) ≤ (cfg1009.alphaM : ℝ) / 5040 - (2 : ℝ) / (1009 : ℝ) := by
    simp only [cfg1009]; norm_num
  have hα_mul : (598216 / 10 ^ 6 : ℝ) * (∑ i ∈ range X_max, f (i + 1)) ≤
      ((cfg1009.alphaM : ℝ) / 5040 - (2 : ℝ) / (1009 : ℝ)) * (∑ i ∈ range X_max, f (i + 1)) :=
    mul_le_mul_of_nonneg_right hα_le hf_sum_nn
  have hq_mul : (598216 / 10 ^ 6 : ℝ) * ((w : ℝ) * Real.log (D / A) - 885 / 1000 * (η * H_val)) ≤
      (598216 / 10 ^ 6 : ℝ) * (∑ i ∈ range X_max, f (i + 1)) :=
    mul_le_mul_of_nonneg_left hquad (by norm_num)
  dsimp only [wSpec1009] at hopt ⊢
  rcases List.mem_cons.mp hopt with rfl | h1
  · have hws := (hc X_max f hx hf0 hf1 hfN hfN1 hf_nn).1
    dsimp only at hws hα_mul ⊢
    have hTv : (3825 / 10080 : ℝ) * FareySmoothing.normSum X_max (FareySmoothing.step f) ≤
        (1517858 / 10 ^ 6 : ℝ) * (η * T_val) := by nlinarith only [hstep_var, ht']
    nlinarith only [hws, hα_mul, hq_mul, hTv, hh', ht']
  rcases List.mem_cons.mp h1 with rfl | h2
  · have hwb := (hc X_max f hx hf0 hf1 hfN hfN1 hf_nn).2 ⟨0, by decide⟩
    simp only [slopeA2, WConfig.capB, cfg1009] at hwb hα_mul ⊢
    nlinarith only [hwb, hα_mul, hq_mul, hstep_var, hinc_var, hh', ht']
  rcases List.mem_cons.mp h2 with rfl | h3
  · have hwb := (hc X_max f hx hf0 hf1 hfN hfN1 hf_nn).2 ⟨1, by decide⟩
    simp only [slopeA2, WConfig.capB, cfg1009] at hwb hα_mul ⊢
    nlinarith only [hwb, hα_mul, hq_mul, hstep_var, hinc_var, hh', ht']
  rcases List.mem_cons.mp h3 with rfl | h4
  · have hwb := (hc X_max f hx hf0 hf1 hfN hfN1 hf_nn).2 ⟨2, by decide⟩
    simp only [slopeA2, WConfig.capB, cfg1009] at hwb hα_mul ⊢
    nlinarith only [hwb, hα_mul, hq_mul, hstep_var, hinc_var, hh', ht']
  rw [List.mem_singleton] at h4; subst h4
  have hwb := (hc X_max f hx hf0 hf1 hfN hfN1 hf_nn).2 ⟨3, by decide⟩
  simp only [slopeA2, WConfig.capB, cfg1009] at hwb hα_mul ⊢
  nlinarith only [hwb, hα_mul, hq_mul, hstep_var, hinc_var, hh', ht']

/-! ## Section 3: 6-slope `EndTile` endpoint cost checker -/

def endTable : List (ℕ × ℕ) :=
  [(3200000, 21295239), (3400000, 17685715), (3600000, 14552381),
   (3800000, 11990477), (4000000, 10666667), (4504762, 9266667)]

def endEpCostForRow (J_12 inv_w_12 : ℕ) (cg : ℕ × ℕ) : ℕ :=
  cdiv (cg.1 * J_12) (10 ^ 9) + cdiv (cg.2 * inv_w_12) (10 ^ 9)

def bestEndEpCost (J_12 inv_w_12 : ℕ) : ℕ :=
  match endTable with
  | [] => 0
  | r0 :: rest => rest.foldl (fun acc r => min acc (endEpCostForRow J_12 inv_w_12 r))
      (endEpCostForRow J_12 inv_w_12 r0)

private lemma endEp_bound {K X_max w inv_w_12 J_12 : ℕ}  {u v : ℝ}
    (hK : K ≤ 4800) (hc : EndpointBound K)
    (hX : X_max ≤ K * size) (hw0 : (0 : ℝ) < (w : ℝ))
    (hinv_w : (1 : ℝ) / (w : ℝ) ≤ (inv_w_12 : ℝ) / 10 ^ 12)
    (huv : u ≤ v) (hvu : v - u ≤ ((J_12 : ℝ) / 10 ^ 12) * (w : ℝ)) :
    ∑ i ∈ range X_max, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v
      then sieveErr16384 (i + 1) else 0) ≤
      ((bestEndEpCost J_12 inv_w_12 : ℝ) / 10 ^ 9) * (w : ℝ) := by
  have hex : ∃ cg ∈ endTable, endEpCostForRow J_12 inv_w_12 cg = bestEndEpCost J_12 inv_w_12 := by
    unfold bestEndEpCost
    cases he : endTable with
    | nil => simp [endTable] at he
    | cons r0 rest =>
      obtain ⟨r, hr, heq⟩ := foldl_min_mem (endEpCostForRow J_12 inv_w_12) rest r0
      exact ⟨r, hr, heq.symm⟩
  obtain ⟨cg, hcg_mem, hcg_eq⟩ := hex
  rw [← hcg_eq]
  have hslope_le : ∃ k : Fin 6,
      (eSlope k : ℝ) / 105 ≤ (cg.1 : ℝ) / 10 ^ 6 ∧
      ((eCap k : ℝ) + (eSlope k : ℝ)) / 105 ≤ (cg.2 : ℝ) / 10 ^ 6 := by
    dsimp only [endTable] at hcg_mem
    rcases List.mem_cons.mp hcg_mem with rfl | h1
    · exact ⟨⟨0, by decide⟩, by simp [eSlope]; norm_num, by simp [eCap, eSlope]; norm_num⟩
    rcases List.mem_cons.mp h1 with rfl | h2
    · exact ⟨⟨1, by decide⟩, by simp [eSlope]; norm_num, by simp [eCap, eSlope]; norm_num⟩
    rcases List.mem_cons.mp h2 with rfl | h3
    · exact ⟨⟨2, by decide⟩, by simp [eSlope]; norm_num, by simp [eCap, eSlope]; norm_num⟩
    rcases List.mem_cons.mp h3 with rfl | h4
    · exact ⟨⟨3, by decide⟩, by simp [eSlope]; norm_num, by simp [eCap, eSlope]; norm_num⟩
    rcases List.mem_cons.mp h4 with rfl | h5
    · exact ⟨⟨4, by decide⟩, by simp [eSlope]; norm_num, by simp [eCap, eSlope]; norm_num⟩
    rw [List.mem_singleton] at h5; subst h5
    exact ⟨⟨5, by decide⟩, by simp [eSlope]; norm_num, by simp [eCap, eSlope]; norm_num⟩
  obtain ⟨k, hC, hG⟩ := hslope_le
  have hsum := hc X_max u v k hX huv
  have hC_nn : (0 : ℝ) ≤ (cg.1 : ℝ) / 10 ^ 6 := by positivity
  have hG_nn : (0 : ℝ) ≤ (cg.2 : ℝ) / 10 ^ 6 := by positivity
  have ht1 : ((eSlope k : ℝ) / 105) * (v - u) ≤
      ((cdiv (cg.1 * J_12) (10 ^ 9) : ℝ) / 10 ^ 9) * (w : ℝ) := by
    have h1 := mul_le_mul hC hvu (sub_nonneg.mpr huv) hC_nn
    have hcd := div_le_cdiv (a := cg.1 * J_12) (b := 10 ^ 9) (by norm_num)
    have hrew : ((cg.1 : ℝ) / 10 ^ 6) * (((J_12 : ℝ) / 10 ^ 12) * (w : ℝ)) =
        (((cg.1 * J_12 : ℕ) : ℝ) / ((10 ^ 9 : ℕ) : ℝ)) / 10 ^ 9 * (w : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [hrew] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd (by norm_num)) hw0.le)
  have ht2 : ((eCap k : ℝ) + (eSlope k : ℝ)) / 105 ≤
      ((cdiv (cg.2 * inv_w_12) (10 ^ 9) : ℝ) / 10 ^ 9) * (w : ℝ) := by
    have h1 : (cg.2 : ℝ) / 10 ^ 6 = ((cg.2 : ℝ) / 10 ^ 6) * ((1 / (w : ℝ)) * (w : ℝ)) := by
      rw [one_div_mul_cancel hw0.ne', mul_one]
    have h2 : ((cg.2 : ℝ) / 10 ^ 6) * ((1 / (w : ℝ)) * (w : ℝ)) ≤
        ((cg.2 : ℝ) / 10 ^ 6) * (((inv_w_12 : ℝ) / 10 ^ 12) * (w : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_w hw0.le) hG_nn
    have hcd := div_le_cdiv (a := cg.2 * inv_w_12) (b := 10 ^ 9) (by norm_num)
    have hrew : ((cg.2 : ℝ) / 10 ^ 6) * (((inv_w_12 : ℝ) / 10 ^ 12) * (w : ℝ)) =
        (((cg.2 * inv_w_12 : ℕ) : ℝ) / ((10 ^ 9 : ℕ) : ℝ)) / 10 ^ 9 * (w : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [hrew] at h2
    have h3 : (((cg.2 * inv_w_12 : ℕ) : ℝ) / ((10 ^ 9 : ℕ) : ℝ)) / 10 ^ 9 * (w : ℝ) ≤
        ((cdiv (cg.2 * inv_w_12) (10 ^ 9) : ℝ) / 10 ^ 9) * (w : ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd (by norm_num)) hw0.le
    linarith only [hG, h1, h2, h3]
  unfold endEpCostForRow
  rw [Nat.cast_add, add_div, add_mul]
  linarith only [hsum, ht1, ht2]

/-! ## Section 4: Pure-Nat chart fees, range certifiers, and shared geometry helpers -/

def chartFeeEnd (spec : WSpec) (N H_coef_S T_coef_S inv_rho_S inv_w_12 : ℕ)
    (ch : ChartRec) : ℕ :=
  let eta_den := if ch.h = 1 && ch.k = 1 then 2 else 1
  let H_i_12 := cdiv (H_coef_S * 10 ^ 15) ch.q_hk
  let T_i_12 := cdiv (T_coef_S * 10 ^ 15) ch.s_hk
  let q_cost := bestWQuad spec 1 eta_den H_i_12 T_i_12
  let Ga_12 := ch.h * ch.a_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.a_int - 2 * ch.s_hk
  let Ja_12 := cdiv (5515 * inv_rho_S * Ga_12) (10 ^ 10) + cdiv (ch.k * 10 ^ 24) (551 * N * ch.a_int)
  let ep_l := bestEndEpCost Ja_12 inv_w_12
  let ep_r :=
    if ch.h = 1 && ch.k = 1 then 0
    else
      let Gc_12 := ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk
      let Jc_12 := cdiv (5515 * inv_rho_S * Gc_12) (10 ^ 10)
      bestEndEpCost Jc_12 inv_w_12
  q_cost + ep_l + ep_r

def validEnd (maxTiles N U X_max M_tail H_coef_S T_coef_S inv_rho_S inv_w_12 : ℕ)
    (L : List ChartRec) : Bool :=
  let tot_cost_S := L.foldl (fun acc ch => acc + chartFeeEnd wSpec1009 N H_coef_S T_coef_S inv_rho_S inv_w_12 ch) 0
  let tail_S := cdiv (tailBound M_tail * inv_w_12) (10 ^ 3)
  let area_S := (wSpec1009.alpha6 * 594207) / 10 ^ 3
  decide (160000 < N) &&
  decide (N ≤ U) &&
  decide (X_max ≤ maxTiles * size) &&
  decide ((3041 * U ^ 2 / 10000 + U) / (16385 * 16385) ≤ M_tail) &&
  L.all (fun ch => decide (sideXCeil U ch.a_int ch.h ch.k < X_max) &&
    decide (sideXCeil U ch.c_int ch.h ch.k < X_max)) &&
  decide (tot_cost_S + tail_S + 198000000 ≤ area_S)

private lemma foldl_add_eq {α : Type*} (L : List α) (f : α → ℕ) (init : ℕ) :
    L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma checkContig_propsV2 : ∀ (L : List ChartRec), checkContig L = true →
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
      simp only [checkContig, decide_eq_true_eq] at hc; simp [hc]
    | cons ch₂ tl' =>
      intro hc hgeom hlt
      simp only [checkContig, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hgeom_tl : (ch₂ :: tl').all checkChartGeom = true := by
        rw [List.all_cons, Bool.and_eq_true] at hgeom; exact hgeom.2
      obtain ⟨hpw_tl, hsum_tl⟩ := ih hc.2 hgeom_tl (fun ch hch => hlt ch (List.mem_cons_of_mem _ hch))
      have hch1_pos : (0 : ℝ) < (ch₁.a_int : ℝ) / 10 ^ 9 := by
        have hg := List.all_eq_true.mp hgeom ch₁ List.mem_cons_self
        unfold checkChartGeom at hg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        have : 0 < ch₁.a_int := by omega
        positivity
      have hch1_cpos : (0 : ℝ) < (ch₁.c_int : ℝ) / 10 ^ 9 := by
        have : (ch₁.a_int : ℝ) < (ch₁.c_int : ℝ) := by exact_mod_cast hlt ch₁ List.mem_cons_self
        linarith
      have hall_le : ∀ ch ∈ ch₂ :: tl', ch.c_int ≤ ch₁.a_int := by
        have hmono : ∀ (rest : List ChartRec) (c₀ : ChartRec),
            checkContig (c₀ :: rest) = true → (∀ c ∈ c₀ :: rest, c.a_int < c.c_int) →
            ∀ c ∈ c₀ :: rest, c.c_int ≤ c₀.c_int := by
          intro rest
          induction rest with
          | nil => intro c₀ _ _ c hc; rw [List.mem_singleton] at hc; subst hc; exact le_rfl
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
        exact div_le_div_of_nonneg_right (by exact_mod_cast hall_le ch hch) (by positivity)
      · simp only [List.map_cons, List.sum_cons] at hsum_tl ⊢
        rw [hsum_tl, ← hc.1]
        have h552 : (0 : ℝ) < 552000000 / 10 ^ 9 := by norm_num
        have ha1R : (ch₁.a_int : ℝ) ≠ 0 := (show (0 : ℝ) < (ch₁.a_int : ℝ) by nlinarith [hch1_pos]).ne'
        rw [← Real.log_mul (div_pos hch1_cpos hch1_pos).ne' (div_pos hch1_pos h552).ne']
        congr 1; field_simp [ha1R, h552.ne']

private lemma sideXCeil_geV2 {n s w U t_int h k : ℕ}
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

private lemma am_gm_gap_nn {h k : ℕ} {x : ℝ} (hx : 0 < x) :
    0 ≤ (h : ℝ) * x + (k : ℝ) / x - 2 * Real.sqrt ((h : ℝ) * (k : ℝ)) := by
  have hsq : (2 * Real.sqrt ((h : ℝ) * (k : ℝ))) ^ 2 ≤ ((h : ℝ) * x + (k : ℝ) / x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : ((h : ℝ) * x + (k : ℝ) / x) ^ 2 - 4 * ((h : ℝ) * (k : ℝ)) =
        ((h : ℝ) * x - (k : ℝ) / x) ^ 2 := by field_simp [hx.ne']; ring
    nlinarith [sq_nonneg ((h : ℝ) * x - (k : ℝ) / x)]
  nlinarith [show 0 ≤ (h : ℝ) * x + (k : ℝ) / x by positivity, Real.sqrt_nonneg ((h : ℝ) * (k : ℝ))]

private lemma gap_scale_leV2 {h k t_int s_hk : ℕ} (ht : 0 < t_int)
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

private lemma div_e6_eqV2 {a b : ℕ} (hb : 0 < b) :
    ((a : ℝ) / 10 ^ 6) / ((b : ℝ) / 10 ^ 6) = (((a * 10 ^ 6 : ℕ) : ℝ) / (b : ℝ)) / 10 ^ 6 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  push_cast; field_simp [hbR.ne']; norm_num

private lemma chart_geom_common {n s w N U X_max H_coef_S T_coef_S inv_rho_S : ℕ} {ch : ChartRec}
    (hN160 : 160000 < N) (hNn : N ≤ n) (hnU : n ≤ U)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (hinv_rho : (n : ℝ) / (w : ℝ) ≤ (inv_rho_S : ℝ) / 10 ^ 6)
    (hH_coef : Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / (w : ℝ) ≤ (H_coef_S : ℝ) / 10 ^ 9)
    (hT_coef : (1 : ℝ) / Real.sqrt (w : ℝ) ≤ (T_coef_S : ℝ) / 10 ^ 9)
    (hgeom : checkChartGeom ch = true)
    (hXa_lt : sideXCeil U ch.a_int ch.h ch.k < X_max)
    (hXc_lt : sideXCeil U ch.c_int ch.h ch.k < X_max) :
    let a : ℝ := (ch.a_int : ℝ) / 10 ^ 9
    let c : ℝ := (ch.c_int : ℝ) / 10 ^ 9
    let A : ℝ := a * Real.sqrt (s : ℝ)
    let D : ℝ := c * Real.sqrt (s : ℝ)
    let H_val : ℝ := ((cdiv (H_coef_S * 10 ^ 15) ch.q_hk : ℝ) / 10 ^ 12) * (w : ℝ)
    let T_val : ℝ := ((cdiv (T_coef_S * 10 ^ 15) ch.s_hk : ℝ) / 10 ^ 12) * (w : ℝ)
    let Ga_12 : ℕ := ch.h * ch.a_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.a_int - 2 * ch.s_hk
    let Ja_12 : ℕ := cdiv (5515 * inv_rho_S * Ga_12) (10 ^ 10) + cdiv (ch.k * 10 ^ 24) (551 * N * ch.a_int)
    let Gc_12 : ℕ := ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk
    let Jc_12 : ℕ := cdiv (5515 * inv_rho_S * Gc_12) (10 ^ 10)
    0 < ch.h ∧ 0 < ch.k ∧ ch.h.Coprime ch.k ∧
    (69 / 125 : ℝ) * Real.sqrt (s : ℝ) ≤ A ∧ A ≤ D ∧ D ≤ Real.sqrt (s : ℝ) ∧
    gCurve ch.h ch.k (s + w : ℕ) A ≤ (sideXCeil U ch.a_int ch.h ch.k : ℝ) ∧
    gCurve ch.h ch.k (s + w : ℕ) D ≤ (sideXCeil U ch.c_int ch.h ch.k : ℝ) ∧
    gCurve ch.h ch.k (s + w : ℕ) A < (X_max : ℝ) ∧
    gCurve ch.h ch.k (s + w : ℕ) D < (X_max : ℝ) ∧
    2 * Lval ch.h ch.k (s + w : ℕ) + 1 ≤ 4 * ((ch.h : ℝ) * (ch.k : ℝ)) ^ 2 * H_val ^ 2 ∧
    Real.sqrt ((w : ℝ) / ((ch.h : ℝ) * (ch.k : ℝ))) ≤ T_val ∧
    (if D ≤ xStar ch.h ch.k (s : ℕ) then (1 / 2 : ℝ) else 1) ≤
      (1 : ℝ) / ((if ch.h = 1 && ch.k = 1 then 2 else 1 : ℕ) : ℝ) ∧
    mMin ch.h ch.k s A D ≤ gCurve ch.h ch.k (s + w : ℕ) A ∧
    gCurve ch.h ch.k (s + w : ℕ) A - mMin ch.h ch.k s A D ≤ ((Ja_12 : ℝ) / 10 ^ 12) * (w : ℝ) ∧
    (ch.h = 1 ∧ ch.k = 1 → D ≤ xStar ch.h ch.k (s + w : ℕ)) ∧
    (¬ D ≤ xStar ch.h ch.k (s + w : ℕ) →
      mMin ch.h ch.k (s + w : ℕ) A D ≤ gCurve ch.h ch.k (s + w : ℕ) D ∧
      gCurve ch.h ch.k (s + w : ℕ) D - mMin ch.h ch.k (s + w : ℕ) A D ≤ ((Jc_12 : ℝ) / 10 ^ 12) * (w : ℝ)) := by
  have hn160 : 160000 < n := by omega
  have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  obtain ⟨hR1, _⟩ := R_bounds hn160 hs1 hs2
  have hnR : (160000 : ℝ) < (n : ℝ) := by exact_mod_cast hn160
  have hR_pos : (0 : ℝ) < Real.sqrt (s : ℝ) := by linarith
  have hs0 : (0 : ℝ) < (s : ℝ) := by
    have : (3037 : ℝ) * (n : ℝ) ^ 2 ≤ 10000 * (s : ℝ) := by exact_mod_cast hs1
    nlinarith
  have hs1pos : (0 : ℝ) < ((s + w : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith
  unfold checkChartGeom at hgeom
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgeom
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha552, hac⟩, hc109⟩, hh⟩, hk⟩, hcop⟩, hs_pos⟩, hs_sq⟩, hq_pos⟩, hq_pow⟩ := hgeom
  set a : ℝ := (ch.a_int : ℝ) / 10 ^ 9
  set c : ℝ := (ch.c_int : ℝ) / 10 ^ 9
  set A : ℝ := a * Real.sqrt (s : ℝ)
  set D : ℝ := c * Real.sqrt (s : ℝ)
  have ha_nat : 0 < ch.a_int := by omega
  have hc_nat : 0 < ch.c_int := by omega
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hacR : a ≤ c := div_le_div_of_nonneg_right (by exact_mod_cast hac.le) (by norm_num)
  have hc1R : c ≤ 1 := by
    dsimp only [c]; rw [div_le_one (by norm_num)]; exact_mod_cast hc109
  have hA_lo : (69 / 125 : ℝ) * Real.sqrt (s : ℝ) ≤ A := by
    refine mul_le_mul_of_nonneg_right ?_ hR_pos.le
    have : (552000000 : ℝ) ≤ (ch.a_int : ℝ) := by exact_mod_cast ha552
    dsimp only [a]; linarith
  have hAD : A ≤ D := mul_le_mul_of_nonneg_right hacR hR_pos.le
  have hD_hi : D ≤ Real.sqrt (s : ℝ) := by
    calc D = c * Real.sqrt (s : ℝ) := rfl
      _ ≤ 1 * Real.sqrt (s : ℝ) := mul_le_mul_of_nonneg_right hc1R hR_pos.le
      _ = Real.sqrt (s : ℝ) := one_mul _
  have hXa_side := sideXCeil_geV2 (U := U) (h := ch.h) (k := ch.k) hn160 hnU hs1 hs2 hwn ha_nat
  have hXc_side := sideXCeil_geV2 (U := U) (h := ch.h) (k := ch.k) hn160 hnU hs1 hs2 hwn hc_nat
  have hX_A : gCurve ch.h ch.k (s + w : ℕ) A < (X_max : ℝ) :=
    hXa_side.trans_lt (by exact_mod_cast hXa_lt)
  have hX_D : gCurve ch.h ch.k (s + w : ℕ) D < (X_max : ℝ) :=
    hXc_side.trans_lt (by exact_mod_cast hXc_lt)
  have hqR_pos : (0 : ℝ) < (ch.q_hk : ℝ) / 10 ^ 12 := by positivity
  have hqR_le : ((ch.q_hk : ℝ) / 10 ^ 12) ^ 4 ≤ ((ch.h : ℝ) * (ch.k : ℝ)) ^ 3 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h1 : (ch.q_hk : ℝ) ^ 4 ≤ (((ch.h * ch.k) ^ 3 * 10 ^ 48 : ℕ) : ℝ) := by exact_mod_cast hq_pow
    push_cast at h1; linarith
  set H_i_12 : ℕ := cdiv (H_coef_S * 10 ^ 15) ch.q_hk
  set H_val : ℝ := ((H_i_12 : ℝ) / 10 ^ 12) * (w : ℝ)
  have hH_valid : 2 * Lval ch.h ch.k (s + w : ℕ) + 1 ≤ 4 * ((ch.h : ℝ) * (ch.k : ℝ)) ^ 2 * H_val ^ 2 := by
    refine H_sq_valid hn160 hs2 hwn hh hk hqR_pos hqR_le ?_
    have hcd := div_le_cdiv (a := H_coef_S * 10 ^ 15) (b := ch.q_hk) hq_pos
    have h1 : Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) ≤ ((H_coef_S : ℝ) / 10 ^ 9) * (w : ℝ) := by
      rwa [div_le_iff₀ hw0] at hH_coef
    have h2 : ((H_coef_S : ℝ) / 10 ^ 9) ≤ ((H_i_12 : ℝ) / 10 ^ 12) * ((ch.q_hk : ℝ) / 10 ^ 12) := by
      have hqR : (0 : ℝ) < (ch.q_hk : ℝ) := by exact_mod_cast hq_pos
      have hmul := mul_le_mul_of_nonneg_right hcd hqR.le
      rw [div_mul_cancel₀ _ hqR.ne'] at hmul
      have hmul' : (H_coef_S : ℝ) * 10 ^ 15 ≤ (H_i_12 : ℝ) * (ch.q_hk : ℝ) := by
        dsimp only [H_i_12]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hmul; exact hmul
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hw0.le
    dsimp only [H_val]; linarith
  set T_i_12 : ℕ := cdiv (T_coef_S * 10 ^ 15) ch.s_hk
  set T_val : ℝ := ((T_i_12 : ℝ) / 10 ^ 12) * (w : ℝ)
  have hT_valid : Real.sqrt ((w : ℝ) / ((ch.h : ℝ) * (ch.k : ℝ))) ≤ T_val := by
    have hs_le : (ch.s_hk : ℝ) / 10 ^ 12 ≤ Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ)) := by
      have hsq : ((ch.s_hk : ℝ) / 10 ^ 12) ^ 2 ≤ (ch.h : ℝ) * (ch.k : ℝ) := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have h1 : (ch.s_hk : ℝ) ^ 2 ≤ ((ch.h * ch.k * 10 ^ 24 : ℕ) : ℝ) := by exact_mod_cast hs_sq
        push_cast at h1; linarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hsR_pos : (0 : ℝ) < (ch.s_hk : ℝ) / 10 ^ 12 := by positivity
    have h1 : Real.sqrt ((w : ℝ) / ((ch.h : ℝ) * (ch.k : ℝ))) =
        (w : ℝ) * (1 / Real.sqrt (w : ℝ)) / Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ)) := by
      rw [Real.sqrt_div hw0.le]
      have hsqw := Real.mul_self_sqrt hw0.le
      have hsqpos : (0 : ℝ) < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hw0
      field_simp [hsqpos.ne']; linarith
    have h2 : (w : ℝ) * (1 / Real.sqrt (w : ℝ)) ≤ (w : ℝ) * ((T_coef_S : ℝ) / 10 ^ 9) :=
      mul_le_mul_of_nonneg_left hT_coef hw0.le
    have h3 : (w : ℝ) * ((T_coef_S : ℝ) / 10 ^ 9) / Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ)) ≤
        (w : ℝ) * ((T_coef_S : ℝ) / 10 ^ 9) / ((ch.s_hk : ℝ) / 10 ^ 12) :=
      div_le_div_of_nonneg_left (by positivity) hsR_pos hs_le
    have h4 : ((T_coef_S : ℝ) / 10 ^ 9) / ((ch.s_hk : ℝ) / 10 ^ 12) ≤ (T_i_12 : ℝ) / 10 ^ 12 := by
      have hcd := div_le_cdiv (a := T_coef_S * 10 ^ 15) (b := ch.s_hk) hs_pos
      have hsR : (0 : ℝ) < (ch.s_hk : ℝ) := by exact_mod_cast hs_pos
      have heq : ((T_coef_S : ℝ) / 10 ^ 9) / ((ch.s_hk : ℝ) / 10 ^ 12) =
          (((T_coef_S * 10 ^ 15 : ℕ) : ℝ) / (ch.s_hk : ℝ)) / 10 ^ 12 := by
        push_cast; field_simp [hsR.ne']; norm_num
      rw [heq]; exact div_le_div_of_nonneg_right hcd (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left h4 hw0.le
    dsimp only [T_val]
    calc Real.sqrt ((w : ℝ) / ((ch.h : ℝ) * (ch.k : ℝ)))
        = (w : ℝ) * (1 / Real.sqrt (w : ℝ)) / Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ)) := h1
      _ ≤ (w : ℝ) * ((T_coef_S : ℝ) / 10 ^ 9) / Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ)) :=
          div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ ≤ (w : ℝ) * ((T_coef_S : ℝ) / 10 ^ 9) / ((ch.s_hk : ℝ) / 10 ^ 12) := h3
      _ = (w : ℝ) * (((T_coef_S : ℝ) / 10 ^ 9) / ((ch.s_hk : ℝ) / 10 ^ 12)) := by ring
      _ ≤ (w : ℝ) * ((T_i_12 : ℝ) / 10 ^ 12) := h5
      _ = ((T_i_12 : ℝ) / 10 ^ 12) * (w : ℝ) := by ring
  have h11_xstar : ch.h = 1 ∧ ch.k = 1 → D ≤ xStar ch.h ch.k (s : ℕ) := by
    rintro ⟨hh1, hk1⟩
    rw [hh1, hk1, xStar]; simp [hD_hi]
  have h11_xstar_sw : ch.h = 1 ∧ ch.k = 1 → D ≤ xStar ch.h ch.k (s + w : ℕ) := by
    rintro ⟨hh1, hk1⟩
    have hx := h11_xstar ⟨hh1, hk1⟩
    have hle : xStar ch.h ch.k (s : ℕ) ≤ xStar ch.h ch.k (s + w : ℕ) := by
      unfold xStar
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by rw [Nat.cast_add]; linarith) (Nat.cast_nonneg ch.k)) (Nat.cast_nonneg ch.h))
    exact hx.trans hle
  have hη_le : (if D ≤ xStar ch.h ch.k (s : ℕ) then (1 / 2 : ℝ) else 1) ≤
      (1 : ℝ) / ((if ch.h = 1 && ch.k = 1 then 2 else 1 : ℕ) : ℝ) := by
    by_cases h11 : ch.h = 1 ∧ ch.k = 1
    · rw [if_pos (h11_xstar h11), if_pos (by simp [h11.1, h11.2])]; norm_num
    · have h11f : (decide (ch.h = 1) && decide (ch.k = 1)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        tauto
      rw [h11f]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, div_one]
      split_ifs <;> norm_num
  have hm0_le_gA : mMin ch.h ch.k s A D ≤ gCurve ch.h ch.k (s + w : ℕ) A :=
    (mMin_mono_S hh hk hs0 (by rw [Nat.cast_add]; linarith) (mul_pos ha_pos hR_pos) hAD).trans
      (mMin_le_gCurve hh hk hs1pos (mul_pos ha_pos hR_pos) ⟨le_rfl, hAD⟩)
  set Ga_12 : ℕ := ch.h * ch.a_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.a_int - 2 * ch.s_hk
  set Ja_12 : ℕ := cdiv (5515 * inv_rho_S * Ga_12) (10 ^ 10) + cdiv (ch.k * 10 ^ 24) (551 * N * ch.a_int)
  have hJa_ge : gCurve ch.h ch.k (s + w : ℕ) A - mMin ch.h ch.k s A D ≤ ((Ja_12 : ℝ) / 10 ^ 12) * (w : ℝ) := by
    have hlen := left_ep_len_bound (w := w) hn160 hs1 hs2 hh hk ha_pos hacR
    have hn_le : (n : ℝ) ≤ ((inv_rho_S : ℝ) / 10 ^ 6) * (w : ℝ) := by rwa [div_le_iff₀ hw0] at hinv_rho
    have hGa := gap_scale_leV2 ha_nat hs_sq
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hn_le (by norm_num : (0 : ℝ) ≤ 5515 / 10000)) hGa
      (am_gm_gap_nn ha_pos) (by positivity)
    have hcd1 := div_le_cdiv (a := 5515 * inv_rho_S * Ga_12) (b := 10 ^ 10) (by norm_num)
    have hrew1 : (5515 / 10000 : ℝ) * (((inv_rho_S : ℝ) / 10 ^ 6) * (w : ℝ)) * ((Ga_12 : ℝ) / 10 ^ 12) =
        (((5515 * inv_rho_S * Ga_12 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) / 10 ^ 12 * (w : ℝ) := by
      push_cast; ring
    rw [hrew1] at h1
    have h1' : (5515 / 10000 : ℝ) * (n : ℝ) * ((ch.h : ℝ) * a + (ch.k : ℝ) / a - 2 * Real.sqrt ((ch.h : ℝ) * (ch.k : ℝ))) ≤
        ((cdiv (5515 * inv_rho_S * Ga_12) (10 ^ 10) : ℝ) / 10 ^ 12) * (w : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd1 (by norm_num)) hw0.le)
    have hN_pos : 0 < N := by omega
    have h2 : (ch.k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (n : ℝ) * a) ≤
        ((cdiv (ch.k * 10 ^ 24) (551 * N * ch.a_int) : ℝ) / 10 ^ 12) * (w : ℝ) := by
      have hNa : (551 / 1000 : ℝ) * (N : ℝ) * a ≤ (551 / 1000 : ℝ) * (n : ℝ) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hNn) (by norm_num)) ha_pos.le
      have hd1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (ch.k : ℝ) * (w : ℝ))
        (by positivity : 0 < (551 / 1000 : ℝ) * (N : ℝ) * a) hNa
      have hcd2 := div_le_cdiv (a := ch.k * 10 ^ 24) (b := 551 * N * ch.a_int)
        (Nat.mul_pos (Nat.mul_pos (by norm_num) hN_pos) ha_nat)
      have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have haR : (0 : ℝ) < (ch.a_int : ℝ) := by exact_mod_cast ha_nat
      have hrew2 : (ch.k : ℝ) * (w : ℝ) / ((551 / 1000 : ℝ) * (N : ℝ) * a) =
          (((ch.k * 10 ^ 24 : ℕ) : ℝ) / ((551 * N * ch.a_int : ℕ) : ℝ)) / 10 ^ 12 * (w : ℝ) := by
        dsimp only [a]; push_cast; field_simp [hNR.ne', haR.ne']; norm_num
      rw [hrew2] at hd1
      exact hd1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd2 (by norm_num)) hw0.le)
    have hJa_cast : ((Ja_12 : ℝ) / 10 ^ 12) * (w : ℝ) =
        ((cdiv (5515 * inv_rho_S * Ga_12) (10 ^ 10) : ℝ) / 10 ^ 12) * (w : ℝ) +
        ((cdiv (ch.k * 10 ^ 24) (551 * N * ch.a_int) : ℝ) / 10 ^ 12) * (w : ℝ) := by
      dsimp only [Ja_12]; push_cast; ring
    linarith only [hlen, h1', h2, hJa_cast]
  refine ⟨hh, hk, hcop, hA_lo, hAD, hD_hi, hXa_side, hXc_side, hX_A, hX_D,
    hH_valid, hT_valid, hη_le, hm0_le_gA, hJa_ge, h11_xstar_sw, ?_⟩
  intro hDle
  refine ⟨mMin_le_gCurve hh hk hs1pos (mul_pos ha_pos hR_pos) ⟨hAD, le_rfl⟩, ?_⟩
  have hlen := right_ep_len_bound hn160 hs1 hs2 hh hk ha_pos hacR hDle
  have hn_le : (n : ℝ) ≤ ((inv_rho_S : ℝ) / 10 ^ 6) * (w : ℝ) := by rwa [div_le_iff₀ hw0] at hinv_rho
  have hGc := gap_scale_leV2 hc_nat hs_sq
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hn_le (by norm_num : (0 : ℝ) ≤ 5515 / 10000)) hGc
    (am_gm_gap_nn hc_pos) (by positivity)
  have hcd := div_le_cdiv (a := 5515 * inv_rho_S * (ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk))
    (b := 10 ^ 10) (by norm_num)
  have hrew : (5515 / 10000 : ℝ) * (((inv_rho_S : ℝ) / 10 ^ 6) * (w : ℝ)) *
      (((ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk : ℕ) : ℝ) / 10 ^ 12) =
      (((5515 * inv_rho_S * (ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk) : ℕ) : ℝ) /
        ((10 ^ 10 : ℕ) : ℝ)) / 10 ^ 12 * (w : ℝ) := by push_cast; ring
  rw [hrew] at hmul
  exact hlen.trans (hmul.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd (by norm_num)) hw0.le))

private lemma split_cg_sum {X_max : ℕ} (v d f : ℕ → ℝ) (i1 i2 : ℕ → Prop)
    [DecidablePred i1] [DecidablePred i2] (condR : Prop) [Decidable condR] :
    ∑ i ∈ range X_max, (v (i + 1) * f (i + 1) - d (i + 1) *
      ((if i1 i then (1 : ℝ) else 0) + (if condR then 0 else if i2 i then (1 : ℝ) else 0))) =
    (∑ i ∈ range X_max, v (i + 1) * f (i + 1)) -
    (∑ i ∈ range X_max, if i1 i then d (i + 1) else 0) -
    (if condR then 0 else ∑ i ∈ range X_max, if i2 i then d (i + 1) else 0) := by
  rw [sum_sub_distrib]
  have hm : ∀ i : ℕ, d (i + 1) *
      ((if i1 i then (1 : ℝ) else 0) + (if condR then 0 else if i2 i then (1 : ℝ) else 0)) =
      (if i1 i then d (i + 1) else 0) + (if condR then 0 else if i2 i then d (i + 1) else 0) := by
    intro i; split_ifs <;> ring
  simp_rw [hm]
  rw [sum_add_distrib]
  split_ifs <;> simp [sub_sub]

set_option maxHeartbeats 800000 in
/-- Mode 2: `cfg1009` (4,800 tiles) + 6-slope `EndTile` (`Pe = 16384`) + `tailBound M`. -/
theorem certified_1009_end {K_end n s w N U X_max M_tail H_coef_S T_coef_S inv_rho_S inv_w_12 : ℕ}
      {L : List ChartRec}
    (hK : K_end ≤ 4800)
    (hc1009 : WeightBound1009)
    (hcE : EndpointBound K_end)
    (hpart : checkPartition L = true)
    (hcert : validEnd K_end N U X_max M_tail H_coef_S T_coef_S inv_rho_S inv_w_12 L = true)
    (hNn : N ≤ n) (hnU : n ≤ U)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (hinv_w : (1 : ℝ) / (w : ℝ) ≤ (inv_w_12 : ℝ) / 10 ^ 12)
    (hinv_rho : (n : ℝ) / (w : ℝ) ≤ (inv_rho_S : ℝ) / 10 ^ 6)
    (hH_coef : Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / (w : ℝ) ≤ (H_coef_S : ℝ) / 10 ^ 9)
    (hT_coef : (1 : ℝ) / Real.sqrt (w : ℝ) ≤ (T_coef_S : ℝ) / 10 ^ 9) :
    99 * w ≤ 500 * (targetSet n s w).card := by
  unfold validEnd at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨hN160, hNU⟩, hx⟩, hM_ok⟩, hside_lt⟩, hmarginN⟩ := hcert
  have hn160 : 160000 < n := by omega
  have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  have hx4800 : X_max ≤ 4800 * size := hx.trans (Nat.mul_le_mul_right size hK)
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
    have hlt_all : ∀ ch ∈ L, ch.a_int < ch.c_int := fun ch hch => by
      have hg := List.all_eq_true.mp hgeom ch hch
      unfold checkChartGeom at hg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      exact hg.1.1.1.1.1.1.1.1.2
    obtain ⟨hpw_x, hlog_sum⟩ := checkContig_propsV2 L hcontig hgeom hlt_all
    have hpw_R : (L.map (fun ch => (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ),
        ((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ)))).Pairwise (fun I J => J.2 ≤ I.1) := by
      have hrew : L.map (fun ch => (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ),
          ((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))) =
          (L.map (fun ch => ((ch.a_int : ℝ) / 10 ^ 9, (ch.c_int : ℝ) / 10 ^ 9))).map
            (fun I => (I.1 * Real.sqrt (s : ℝ), I.2 * Real.sqrt (s : ℝ))) := by rw [List.map_map]; rfl
      rw [hrew, List.pairwise_map]
      exact hpw_x.imp fun h => mul_le_mul_of_nonneg_right h hR_pos.le
    have hsum_target16 := sum_chartSet16384_le_target (n := n) (s := s) (w := w) _ hpw_R
    rw [List.map_map] at hsum_target16
    have hsw_M : (s + w) / (16385 * 16385) ≤ M_tail := by
      have hs_le : s ≤ 3041 * U ^ 2 / 10000 := by
        have h1 : 10000 * s ≤ 3041 * U ^ 2 := hs2.trans (Nat.mul_le_mul_left 3041 (Nat.pow_le_pow_left hnU 2))
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr (by omega)
      exact (Nat.div_le_div_right (by omega : s + w ≤ 3041 * U ^ 2 / 10000 + U)).trans hM_ok
    have htail_card := targetSet16384_card_le hn160 hs1 hs2 hwn hsw_M
    set α : ℝ := (wSpec1009.alpha6 : ℝ) / 10 ^ 6
    have hchart_each : ∀ ch ∈ L,
        α * (w : ℝ) * Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)) -
          ((chartFeeEnd wSpec1009 N H_coef_S T_coef_S inv_rho_S inv_w_12 ch : ℝ) / 10 ^ 9) * (w : ℝ) ≤
        ((chartSet16384 n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
            (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card : ℝ) := by
      intro ch hch
      have hslt := List.all_eq_true.mp hside_lt ch hch
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hslt
      have hcg_com := chart_geom_common hN160 hNn hnU hs1 hs2 hw1 hwn hinv_rho hH_coef hT_coef
        (List.all_eq_true.mp hgeom ch hch) hslt.1 hslt.2
      obtain ⟨hh, hk, hcop, hA_lo, hAD, hD_hi, _, _, hX_A, hX_D,
        hH_valid, hT_valid, hη_le, hm0_le_gA, hJa_ge, h11_sw, hright⟩ := hcg_com
      set A := ((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ)
      set D := ((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ)
      set eta_den := if ch.h = 1 && ch.k = 1 then 2 else 1
      set H_i_12 := cdiv (H_coef_S * 10 ^ 15) ch.q_hk
      set T_i_12 := cdiv (T_coef_S * 10 ^ 15) ch.s_hk
      obtain ⟨opt, hopt_mem, hopt_eq⟩ := bestWQuad_exists wSpec1009 (by simp [wSpec1009]) 1 eta_den H_i_12 T_i_12
      have hws := weighted_slice_1009 hc1009 hn160 hs1 hs2 hw1 hwn hh hk hA_lo hAD hX_A hX_D hx4800
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le) hH_valid
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le) hT_valid hopt_mem
      have hcg := chart_count_ge_16384 (X := X_max) hn160 hs1 hs2 hw1 hwn hh hk hcop hA_lo hAD hD_hi
        (sieveWeight cfg1009.primes.toFinset 2 1009) sieveErr16384 sieveErr16384_nonneg
        (fun ℓ p q hℓ1 hℓX hpq => level_sieve_16384 hℓ1 (by decide : 0 < 1009) primes1009_cover
          (few_large_1009 hℓ1 (hℓX.trans hx4800)) hpq)
      rw [split_cg_sum] at hcg
      have hDA_eq : D / A = ((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9) := by
        dsimp only [A, D]; field_simp [hR_pos.ne']
      rw [hDA_eq] at hws
      have heta_pos : 0 < eta_den := by dsimp only [eta_den]; split_ifs <;> omega
      have hquad_le := wQuadOpt_le (e := 1) (d := eta_den) (H := H_i_12) (T := T_i_12)
        (cH := opt.1) (cT := opt.2) heta_pos hw0.le
        (by rw [Nat.cast_one]; exact hη_le :
          (if D ≤ xStar ch.h ch.k (s : ℕ) then (1 / 2 : ℝ) else 1) ≤ ((1 : ℕ) : ℝ) / (eta_den : ℝ))
      rw [hopt_eq] at hquad_le
      have hEpL := endEp_bound hK hcE hx hw0 hinv_w hm0_le_gA hJa_ge
      have hEpR : (if D ≤ xStar ch.h ch.k (s + w : ℕ) then (0 : ℝ) else
          ∑ i ∈ range X_max, (if mMin ch.h ch.k (s + w : ℕ) A D ≤ ((i + 1 : ℕ) : ℝ) ∧
            ((i + 1 : ℕ) : ℝ) ≤ gCurve ch.h ch.k (s + w : ℕ) D then sieveErr16384 (i + 1) else 0)) ≤
          ((if ch.h = 1 && ch.k = 1 then 0 else bestEndEpCost
            (cdiv (5515 * inv_rho_S * (ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk)) (10 ^ 10))
            inv_w_12 : ℕ) : ℝ) / 10 ^ 9 * (w : ℝ) := by
        by_cases hDle : D ≤ xStar ch.h ch.k (s + w : ℕ)
        · rw [if_pos hDle]; exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hw0.le
        · rw [if_neg hDle]
          have hnot11 : ¬ (ch.h = 1 ∧ ch.k = 1) := fun h => hDle (h11_sw h)
          rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnot11)]
          obtain ⟨hm1, hJc⟩ := hright hDle
          exact endEp_bound hK hcE hx hw0 hinv_w hm1 hJc
      have hfee : (chartFeeEnd wSpec1009 N H_coef_S T_coef_S inv_rho_S inv_w_12 ch : ℝ) / 10 ^ 9 * (w : ℝ) =
          (bestWQuad wSpec1009 1 eta_den H_i_12 T_i_12 : ℝ) / 10 ^ 9 * (w : ℝ) +
          (bestEndEpCost
            (cdiv (5515 * inv_rho_S * (ch.h * ch.a_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.a_int - 2 * ch.s_hk)) (10 ^ 10) +
              cdiv (ch.k * 10 ^ 24) (551 * N * ch.a_int)) inv_w_12 : ℝ) / 10 ^ 9 * (w : ℝ) +
          ((if ch.h = 1 && ch.k = 1 then 0 else bestEndEpCost
            (cdiv (5515 * inv_rho_S * (ch.h * ch.c_int * 1000 + cdiv (ch.k * 10 ^ 21) ch.c_int - 2 * ch.s_hk)) (10 ^ 10))
            inv_w_12 : ℕ) : ℝ) / 10 ^ 9 * (w : ℝ) := by
        unfold chartFeeEnd
        dsimp only [eta_den, H_i_12, T_i_12]
        simp only [Nat.cast_add, add_div, add_mul]
      exact combine_chart_bounds hws hcg hquad_le hEpL hEpR hfee
    have hsum_all : α * (w : ℝ) * (L.map (fun ch => Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)))).sum -
        (((L.map (chartFeeEnd wSpec1009 N H_coef_S T_coef_S inv_rho_S inv_w_12)).sum : ℕ) : ℝ) / 10 ^ 9 * (w : ℝ) ≤
        (((L.map (fun ch => (chartSet16384 n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
            (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card)).sum : ℕ) : ℝ) := by
      have hgen : ∀ (M : List ChartRec), (∀ ch ∈ M,
          α * (w : ℝ) * Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)) -
            ((chartFeeEnd wSpec1009 N H_coef_S T_coef_S inv_rho_S inv_w_12 ch : ℝ) / 10 ^ 9) * (w : ℝ) ≤
          ((chartSet16384 n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
              (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card : ℝ)) →
          α * (w : ℝ) * (M.map (fun ch => Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)))).sum -
            (((M.map (chartFeeEnd wSpec1009 N H_coef_S T_coef_S inv_rho_S inv_w_12)).sum : ℕ) : ℝ) / 10 ^ 9 * (w : ℝ) ≤
          (((M.map (fun ch => (chartSet16384 n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
              (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card)).sum : ℕ) : ℝ) := by
        intro M; induction M with
        | nil => intro _; simp
        | cons ch rest ih =>
          intro hall
          have h1 := hall ch List.mem_cons_self
          have h2 := ih (fun c hc => hall c (List.mem_cons_of_mem _ hc))
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]; linarith
      exact hgen L hchart_each
    have hlog_eq : (L.map (fun ch => Real.log (((ch.c_int : ℝ) / 10 ^ 9) / ((ch.a_int : ℝ) / 10 ^ 9)))).sum =
        Real.log (125 / 69) := by rw [hlog_sum]; dsimp only [L]; rw [hc0_eq]; congr 1; norm_num
    rw [hlog_eq] at hsum_all
    rw [foldl_add_eq, zero_add] at hmarginN
    have harea_le : (((wSpec1009.alpha6 * 594207) / 10 ^ 3 : ℕ) : ℝ) / 10 ^ 9 ≤ α * Real.log (125 / 69) := by
      have hdiv : (((wSpec1009.alpha6 * 594207) / 10 ^ 3 : ℕ) : ℝ) ≤ ((wSpec1009.alpha6 * 594207 : ℕ) : ℝ) / 10 ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (wSpec1009.alpha6 * 594207) (10 ^ 3))
      have hlog := mul_le_mul_of_nonneg_left log_125_div_69_lo (show 0 ≤ α by dsimp [α]; positivity)
      dsimp only [α, wSpec1009] at hlog hdiv ⊢; push_cast at hdiv; linarith
    have htail_leR : (tailBound M_tail : ℝ) ≤
        ((cdiv (tailBound M_tail * inv_w_12) (10 ^ 3) : ℝ) / 10 ^ 9) * (w : ℝ) := by
      have h1 : (tailBound M_tail : ℝ) = (tailBound M_tail : ℝ) * ((1 / (w : ℝ)) * (w : ℝ)) := by
        rw [one_div_mul_cancel hw0.ne', mul_one]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_w hw0.le) (Nat.cast_nonneg (tailBound M_tail))
      have hcd := div_le_cdiv (a := tailBound M_tail * inv_w_12) (b := 10 ^ 3) (by norm_num)
      have hrew : (tailBound M_tail : ℝ) * (((inv_w_12 : ℝ) / 10 ^ 12) * (w : ℝ)) =
          (((tailBound M_tail * inv_w_12 : ℕ) : ℝ) / ((10 ^ 3 : ℕ) : ℝ)) / 10 ^ 9 * (w : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [hrew] at h2
      have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd (by norm_num : (0 : ℝ) ≤ 10 ^ 9)) hw0.le
      linarith
    have hmarginR : (((L.map (chartFeeEnd wSpec1009 N H_coef_S T_coef_S inv_rho_S inv_w_12)).sum : ℕ) : ℝ) / 10 ^ 9 +
        ((cdiv (tailBound M_tail * inv_w_12) (10 ^ 3) : ℝ) / 10 ^ 9) + 198 / 1000 ≤
        (((wSpec1009.alpha6 * 594207) / 10 ^ 3 : ℕ) : ℝ) / 10 ^ 9 := by
      have h1 : (((L.map (chartFeeEnd wSpec1009 N H_coef_S T_coef_S inv_rho_S inv_w_12)).sum : ℕ) : ℝ) +
          (cdiv (tailBound M_tail * inv_w_12) (10 ^ 3) : ℝ) + 198000000 ≤
          (((wSpec1009.alpha6 * 594207) / 10 ^ 3 : ℕ) : ℝ) := by exact_mod_cast hmarginN
      linarith
    have htargetR : (((L.map (fun ch => (chartSet16384 n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
        (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card)).sum : ℕ) : ℝ) ≤
        ((targetSet n s w).card : ℝ) + (tailBound M_tail : ℝ) := by
      have h1 : (L.map (fun ch => (chartSet16384 n s w (((ch.a_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))
          (((ch.c_int : ℝ) / 10 ^ 9) * Real.sqrt (s : ℝ))).card)).sum ≤
          (targetSet n s w).card + tailBound M_tail := hsum_target16.trans htail_card
      exact_mod_cast h1
    have hmul := mul_le_mul_of_nonneg_right (hmarginR.trans harea_le) hw0.le
    have hfinal500 : (99 : ℝ) * (w : ℝ) ≤ 500 * ((targetSet n s w).card : ℝ) := by linarith
    exact_mod_cast hfinal500

def paramsCube (N U C H T R W : ℕ) : Bool :=
  decide (10 ^ 36 ≤ W ^ 3 * C * N ^ 2) &&
  decide (10 ^ 18 * U ≤ R ^ 3 * C) &&
  decide (552 ^ 3 * 10 ^ 54 ≤ 1000 ^ 3 * H ^ 6 * C ^ 2 * N) &&
  decide (10 ^ 54 ≤ T ^ 6 * C * N ^ 2)

def paramsPhi (N pNum pDen H T R W : ℕ) : Bool :=
  decide (0 < pNum) && decide (0 < pDen) &&
  decide (10 ^ 12 * pDen ≤ W * pNum * N) &&
  decide (10 ^ 6 * pDen ≤ R * pNum) &&
  decide (552 * 10 ^ 18 * pDen ^ 2 ≤ 1000 * H ^ 2 * pNum ^ 2 * N) &&
  decide (10 ^ 18 * pDen ≤ T ^ 2 * pNum * N)

lemma coefs_of_paramsCube {n w N U C H T R W : ℕ}
    (htest : paramsCube N U C H T R W = true)
    (hN : N ≤ n) (hU : n ≤ U) (hw : 1 ≤ w) (hc : C * n ^ 2 ≤ w ^ 3) :
    (1 : ℝ) / (w : ℝ) ≤ (W : ℝ) / 10 ^ 12 ∧
    (n : ℝ) / (w : ℝ) ≤ (R : ℝ) / 10 ^ 6 ∧
    Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / (w : ℝ) ≤ (H : ℝ) / 10 ^ 9 ∧
    (1 : ℝ) / Real.sqrt (w : ℝ) ≤ (T : ℝ) / 10 ^ 9 := by
  simp only [paramsCube, Bool.and_eq_true, decide_eq_true_eq] at htest
  obtain ⟨⟨⟨hw', hr⟩, hh⟩, ht⟩ := htest
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast hN
  have hc' : (C : ℝ) * n ^ 2 ≤ (w : ℝ) ^ 3 := by exact_mod_cast hc
  have hcn : (C : ℝ) * (N : ℝ) ^ 2 ≤ (w : ℝ) ^ 3 := le_trans (by gcongr) hc'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hw0 (by positivity), one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    have h : (10 : ℝ) ^ 36 ≤ (W : ℝ) ^ 3 * C * (N : ℝ) ^ 2 := by exact_mod_cast hw'
    calc (10 ^ 12 : ℝ) ^ 3 = (10 : ℝ) ^ 36 := by ring
      _ ≤ (W : ℝ) ^ 3 * C * (N : ℝ) ^ 2 := h
      _ = (W : ℝ) ^ 3 * ((C : ℝ) * N ^ 2) := by ring
      _ ≤ (W : ℝ) ^ 3 * (w : ℝ) ^ 3 := by gcongr
      _ = ((W : ℝ) * w) ^ 3 := by ring
  · rw [div_le_div_iff₀ hw0 (by positivity)]
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    have h : (10 : ℝ) ^ 18 * n ≤ (R : ℝ) ^ 3 * C := by
      exact_mod_cast (Nat.mul_le_mul_left _ hU).trans hr
    calc ((n : ℝ) * 10 ^ 6) ^ 3 = (10 ^ 18 * (n : ℝ)) * (n : ℝ) ^ 2 := by ring
      _ ≤ ((R : ℝ) ^ 3 * C) * (n : ℝ) ^ 2 := by gcongr
      _ = (R : ℝ) ^ 3 * ((C : ℝ) * n ^ 2) := by ring
      _ ≤ (R : ℝ) ^ 3 * (w : ℝ) ^ 3 := by gcongr
      _ = ((R : ℝ) * w) ^ 3 := by ring
  · rw [div_le_div_iff₀ hw0 (by positivity)]
    apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
    have h : (552 : ℝ) ^ 3 * 10 ^ 54 ≤ 1000 ^ 3 * (H : ℝ) ^ 6 * (C : ℝ) ^ 2 * n := by
      exact_mod_cast hh.trans (Nat.mul_le_mul_left _ hN)
    calc (Real.sqrt ((552 / 1000 : ℝ) * n) * 10 ^ 9) ^ 6
        = (552 ^ 3 * 10 ^ 54 : ℝ) * ((n : ℝ) ^ 3 / 1000 ^ 3) := by
            rw [show 6 = 2 * 3 by decide, pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (1000 ^ 3 * (H : ℝ) ^ 6 * (C : ℝ) ^ 2 * n) * ((n : ℝ) ^ 3 / 1000 ^ 3) := by gcongr
      _ = (H : ℝ) ^ 6 * ((C : ℝ) * n ^ 2) ^ 2 := by ring
      _ ≤ (H : ℝ) ^ 6 * ((w : ℝ) ^ 3) ^ 2 := by gcongr
      _ = ((H : ℝ) * w) ^ 6 := by ring
  · rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hw0) (by positivity), one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
    have h : (10 : ℝ) ^ 54 ≤ (T : ℝ) ^ 6 * C * (N : ℝ) ^ 2 := by exact_mod_cast ht
    calc (10 ^ 9 : ℝ) ^ 6 = (10 : ℝ) ^ 54 := by ring
      _ ≤ (T : ℝ) ^ 6 * C * (N : ℝ) ^ 2 := h
      _ = (T : ℝ) ^ 6 * ((C : ℝ) * N ^ 2) := by ring
      _ ≤ (T : ℝ) ^ 6 * (w : ℝ) ^ 3 := by gcongr
      _ = ((T : ℝ) * Real.sqrt w) ^ 6 := by
          rw [mul_pow, show 6 = 2 * 3 by decide, pow_mul (Real.sqrt (w : ℝ)), Real.sq_sqrt hw0.le]

lemma coefs_of_paramsPhi {n w N pNum pDen H T R W : ℕ}
    (htest : paramsPhi N pNum pDen H T R W = true)
    (hN : N ≤ n) (hw : 1 ≤ w) (hphi : pNum * n ≤ pDen * w) :
    (1 : ℝ) / (w : ℝ) ≤ (W : ℝ) / 10 ^ 12 ∧
    (n : ℝ) / (w : ℝ) ≤ (R : ℝ) / 10 ^ 6 ∧
    Real.sqrt ((552 / 1000 : ℝ) * (n : ℝ)) / (w : ℝ) ≤ (H : ℝ) / 10 ^ 9 ∧
    (1 : ℝ) / Real.sqrt (w : ℝ) ≤ (T : ℝ) / 10 ^ 9 := by
  simp only [paramsPhi, Bool.and_eq_true, decide_eq_true_eq] at htest
  obtain ⟨⟨⟨⟨⟨hpN, hpD⟩, hw'⟩, hr⟩, hh⟩, ht⟩ := htest
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hpNR : (0 : ℝ) < pNum := by exact_mod_cast hpN
  have hpDR : (0 : ℝ) < pDen := by exact_mod_cast hpD
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast hN
  have hphiR : (pNum : ℝ) * n ≤ (pDen : ℝ) * w := by exact_mod_cast hphi
  have hphiN : (pNum : ℝ) * N ≤ (pDen : ℝ) * w := le_trans (by gcongr) hphiR
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hw0 (by positivity), one_mul]
    have h : (10 : ℝ) ^ 12 * pDen ≤ (W : ℝ) * pNum * N := by exact_mod_cast hw'
    nlinarith
  · rw [div_le_div_iff₀ hw0 (by positivity)]
    have h : (10 : ℝ) ^ 6 * pDen ≤ (R : ℝ) * pNum := by exact_mod_cast hr
    have h1 : (n : ℝ) * (10 ^ 6 * pDen) ≤ (n : ℝ) * ((R : ℝ) * pNum) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
    have h2 : (R : ℝ) * ((pNum : ℝ) * n) ≤ (R : ℝ) * ((pDen : ℝ) * w) :=
      mul_le_mul_of_nonneg_left hphiR (Nat.cast_nonneg R)
    nlinarith
  · rw [div_le_div_iff₀ hw0 (by positivity)]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    have h : (552 : ℝ) * 10 ^ 18 * (pDen : ℝ) ^ 2 ≤ 1000 * (H : ℝ) ^ 2 * (pNum : ℝ) ^ 2 * n := by
      exact_mod_cast hh.trans (Nat.mul_le_mul_left _ hN)
    have hsq : ((pNum : ℝ) * n) ^ 2 ≤ ((pDen : ℝ) * w) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hphiR 2
    have h1 : (552 : ℝ) * 10 ^ 18 * (n : ℝ) * (pDen : ℝ) ^ 2 ≤
        1000 * (H : ℝ) ^ 2 * ((pNum : ℝ) * n) ^ 2 := by nlinarith
    have h2 : 1000 * (H : ℝ) ^ 2 * ((pNum : ℝ) * n) ^ 2 ≤
        1000 * (H : ℝ) ^ 2 * ((pDen : ℝ) * w) ^ 2 := by gcongr
    have h3 : (552 / 1000 : ℝ) * n * (10 ^ 18) * (pDen : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 * (w : ℝ) ^ 2 * (pDen : ℝ) ^ 2 := by
      linarith
    have hpD2 : (0 : ℝ) < (pDen : ℝ) ^ 2 := by positivity
    have h4 : (552 / 1000 : ℝ) * n * 10 ^ 18 ≤ (H : ℝ) ^ 2 * (w : ℝ) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    linarith
  · rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hw0) (by positivity), one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    have h : (10 : ℝ) ^ 18 * pDen ≤ (T : ℝ) ^ 2 * pNum * N := by exact_mod_cast ht
    have h1 : (T : ℝ) ^ 2 * ((pNum : ℝ) * N) ≤ (T : ℝ) ^ 2 * ((pDen : ℝ) * w) :=
      mul_le_mul_of_nonneg_left hphiN (by positivity)
    have h2 : (10 : ℝ) ^ 18 * pDen ≤ (T : ℝ) ^ 2 * w * pDen := by linarith
    have h3 : (10 : ℝ) ^ 18 ≤ (T : ℝ) ^ 2 * w := by nlinarith
    rw [mul_pow, Real.sq_sqrt hw0.le]
    linarith

lemma phi7_lower {n : ℕ} (hn1 : 1 ≤ n) (hn : n < 9699690) :
    46080 * n ≤ 255255 * n.totient := by
  set S : Finset ℕ := {2, 3, 5, 7, 11, 13, 17}
  have h := FareyWide.totient_ratio_lower (U := 9699689) (P_next := 19) (S := S)
    hn1 (by omega)
    (fun p hp hlt => by
      have hc : ∀ i : Fin 19, i.val.Prime → i.val ∈ S := by decide +kernel
      exact hc ⟨p, hlt⟩ hp)
    (by decide +kernel) (by decide +kernel)
  have hprod : (∏ p ∈ S, (1 - 1 / (p : ℝ))) = (46080 : ℝ) / 255255 := by
    dsimp only [S]; norm_num
  rw [hprod] at h
  have hR : (46080 : ℝ) * (n : ℝ) ≤ 255255 * (n.totient : ℝ) := by linarith
  exact_mod_cast hR

lemma phi8_lower {n : ℕ} (hn1 : 1 ≤ n) (hn : n < 20000000) :
    276480 * n ≤ 1616615 * n.totient := by
  set S : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}
  have h := FareyWide.totient_ratio_lower (U := 19999999) (P_next := 23) (S := S)
    hn1 (by omega)
    (fun p hp hlt => by
      have hc : ∀ i : Fin 23, i.val.Prime → i.val ∈ S := by decide +kernel
      exact hc ⟨p, hlt⟩ hp)
    (by decide +kernel) (by decide +kernel)
  have hprod : (∏ p ∈ S, (1 - 1 / (p : ℝ))) = (276480 : ℝ) / 1616615 := by
    dsimp only [S]; norm_num
  rw [hprod] at h
  have hR : (276480 : ℝ) * (n : ℝ) ≤ 1616615 * (n.totient : ℝ) := by linarith
  exact_mod_cast hR

end FareyThinV2

end TileChartV2Mod

section ChartMidLowMod

open Finset

namespace FareyThinV2


def partMidL0 : List FareyWide.ChartRec := [
  ⟨957427108, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨948683298, 957427108, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨939336437, 948683298, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨930949336, 939336437, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨919866211, 930949336, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨904534034, 919866211, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨886405260, 904534034, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨877058019, 886405260, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨856348839, 877058019, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨849836586, 856348839, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨840168050, 849836586, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨832050294, 840168050, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨801783726, 832050294, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨794719414, 801783726, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨784464541, 794719414, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨766964989, 784464541, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨760885910, 766964989, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨750000000, 760885910, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨741619849, 750000000, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨735980072, 741619849, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨730296743, 735980072, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨683130051, 730296743, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨677003200, 683130051, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨670820393, 677003200, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨661437828, 670820393, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨648885685, 661437828, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨641688948, 648885685, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨623609564, 641688948, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨617213400, 623609564, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨606976979, 617213400, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨600000000, 606976979, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨594088526, 600000000, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨561951487, 594088526, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨557086015, 561951487, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨552000000, 557086015, 13, 4, 7211102550927, 19364331453687⟩
]

set_option maxRecDepth 8192 in
private lemma partMidL0_ok : FareyWide.checkPartition partMidL0 = true := by decide +kernel

def partMidL1 : List FareyWide.ChartRec := [
  ⟨963624112, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨957427108, 963624112, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨951189731, 957427108, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨945905303, 951189731, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨939336437, 945905303, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨930949336, 939336437, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨919866211, 930949336, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨907485213, 919866211, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨901387819, 907485213, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨886405260, 901387819, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨877058019, 886405260, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨856348839, 877058019, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨849836586, 856348839, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨840168050, 849836586, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨834057656, 840168050, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨829156198, 834057656, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨804399667, 829156198, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨800000000, 804399667, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨794719414, 800000000, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨786795792, 794719414, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨781735960, 786795792, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨766964989, 781735960, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨760885910, 766964989, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨750000000, 760885910, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨741619849, 750000000, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨735980072, 741619849, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨731925055, 735980072, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨727606875, 731925055, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨685994341, 727606875, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨681385144, 685994341, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨677003200, 681385144, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨670820393, 677003200, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨663324958, 670820393, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨659380473, 663324958, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨648885685, 659380473, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨643267521, 648885685, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨639602149, 643267521, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨625543242, 639602149, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨622171017, 625543242, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨617213400, 622171017, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨606976979, 617213400, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨600000000, 606976979, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨595683397, 600000000, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨591607978, 595683397, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨564076075, 591607978, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨560611911, 564076075, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨557086015, 560611911, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨552000000, 557086015, 13, 4, 7211102550927, 19364331453687⟩
]

set_option maxRecDepth 8192 in
private lemma partMidL1_ok : FareyWide.checkPartition partMidL1 = true := by decide +kernel

def partMidL2 : List FareyWide.ChartRec := [
  ⟨968245837, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨963624112, 968245837, 15, 14, 14491376746189, 55165107782907⟩,
  ⟨959166305, 963624112, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨955533086, 959166305, 12, 11, 11489125293076, 38943093594192⟩,
  ⟨951189731, 955533086, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨945905303, 951189731, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨939336437, 945905303, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨930949336, 939336437, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨921954446, 930949336, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨917662935, 921954446, 13, 11, 11958260743101, 41352524545225⟩,
  ⟨907485213, 917662935, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨901387819, 907485213, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨888523317, 901387819, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨884651737, 888523317, 14, 11, 12409673645990, 43716012415161⟩,
  ⟨879049073, 884651737, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨874474632, 879049073, 13, 10, 11401754250991, 38499714968151⟩,
  ⟨858395075, 874474632, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨854850414, 858395075, 15, 11, 12845232578665, 46037629994166⟩,
  ⟨849836586, 854850414, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨840168050, 849836586, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨834057656, 840168050, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨830454799, 834057656, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨827170192, 830454799, 16, 11, 13266499161421, 48320842836297⟩,
  ⟨804399667, 827170192, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨800000000, 804399667, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨794719414, 800000000, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨786795792, 794719414, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨781735960, 786795792, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨768706115, 781735960, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨765641493, 768706115, 17, 10, 13038404810405, 47080025677232⟩,
  ⟨760885910, 765641493, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨751809412, 760885910, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨748331477, 751809412, 16, 9, 12000000000000, 41569219381653⟩,
  ⟨741619849, 748331477, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨735980072, 741619849, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨731925055, 735980072, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨727606875, 731925055, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨723746864, 727606875, 19, 10, 13784048752090, 51175866020001⟩,
  ⟨691564075, 723746864, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨688247202, 691564075, 21, 10, 14491376746189, 55165107782907⟩,
  ⟨684653197, 688247202, 17, 8, 11661903789690, 39824852986519⟩,
  ⟨681385144, 684653197, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨677003200, 681385144, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨670820393, 677003200, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨663324958, 670820393, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨659380473, 663324958, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨650443636, 659380473, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨647576126, 650443636, 19, 8, 12328828005937, 43289512088987⟩,
  ⟨643267521, 647576126, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨639602149, 643267521, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨625543242, 639602149, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨622171017, 625543242, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨618346942, 622171017, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨615881762, 618346942, 21, 8, 12961481396815, 46663999771398⟩,
  ⟨608580619, 615881762, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨605530071, 608580619, 19, 7, 11532562594670, 39164152296343⟩,
  ⟨600000000, 605530071, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨595683397, 600000000, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨592748978, 595683397, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨590624423, 592748978, 20, 7, 11832159566199, 40700151587775⟩,
  ⟨588348405, 590624423, 23, 8, 13564659966250, 49958957493027⟩,
  ⟨565685425, 588348405, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨563092506, 565685425, 22, 7, 12409673645990, 43716012415161⟩,
  ⟨560611911, 563092506, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨557086015, 560611911, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨552000000, 557086015, 13, 4, 7211102550927, 19364331453687⟩
]

set_option maxRecDepth 8192 in
private lemma partMidL2_ok : FareyWide.checkPartition partMidL2 = true := by decide +kernel

def partMidL3 : List FareyWide.ChartRec := [
  ⟨974679434, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨971825316, 974679434, 19, 18, 18493242008906, 79527911874046⟩,
  ⟨969223369, 971825316, 17, 16, 16492422502470, 66977152228741⟩,
  ⟨967204152, 969223369, 16, 15, 15491933384829, 60975929778553⟩,
  ⟨964901281, 967204152, 15, 14, 14491376746189, 55165107782907⟩,
  ⟨962250449, 964901281, 14, 13, 13490737563232, 49551127499868⟩,
  ⟨959166305, 962250449, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨955533086, 959166305, 12, 11, 11489125293076, 38943093594192⟩,
  ⟨951189731, 955533086, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨945905303, 951189731, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨940539943, 945905303, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨938083152, 940539943, 17, 15, 15968719422671, 63812408297925⟩,
  ⟨932504808, 938083152, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨929320377, 932504808, 15, 13, 13964240043768, 52182629375443⟩,
  ⟨921954446, 929320377, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨918558654, 921954446, 13, 11, 11958260743101, 41352524545225⟩,
  ⟨916515139, 918558654, 19, 16, 17435595774162, 72803991067423⟩,
  ⟨908893259, 916515139, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨906326967, 908893259, 17, 14, 15427248620541, 60594431853833⟩,
  ⟨902670934, 906326967, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨899735411, 902670934, 16, 13, 14422205101855, 54770600336184⟩,
  ⟨889756521, 899735411, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨887625365, 889756521, 19, 15, 16881943016134, 69363922608213⟩,
  ⟨884651737, 887625365, 14, 11, 12409673645990, 43716012415161⟩,
  ⟨879049073, 884651737, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨875595036, 879049073, 13, 10, 11401754250991, 38499714968151⟩,
  ⟨872871561, 875595036, 17, 13, 14866068747318, 57318419318377⟩,
  ⟨859726954, 872871561, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨857492926, 859726954, 19, 14, 16309506430300, 65865990544892⟩,
  ⟨854850414, 857492926, 15, 11, 12845232578665, 46037629994166⟩,
  ⟨850962943, 854850414, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨848528137, 850962943, 18, 13, 15297058540778, 59829020538047⟩,
  ⟨841625412, 848528137, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨838870493, 841625412, 17, 12, 14282856857085, 53978725428130⟩,
  ⟨834057656, 838870493, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨830454799, 834057656, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨828078671, 830454799, 16, 11, 13266499161421, 48320842836297⟩,
  ⟨825722824, 828078671, 19, 13, 15716233645501, 62304973400515⟩,
  ⟨807572853, 825722824, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨805387266, 807572853, 20, 13, 16124515496597, 64748544610016⟩,
  ⟨803219329, 805387266, 17, 11, 13674794331177, 50568631976059⟩,
  ⟨800000000, 803219329, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨795822426, 800000000, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨793492048, 795822426, 19, 12, 15099668870541, 58674734788352⟩,
  ⟨787838597, 793492048, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨785905248, 787838597, 21, 13, 16522711641858, 67161747135012⟩,
  ⟨782881361, 785905248, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨780189498, 782881361, 18, 11, 14071247279470, 52783586097717⟩,
  ⟨769800359, 780189498, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨767947648, 769800359, 22, 13, 16911534525287, 69546379303543⟩,
  ⟨765641493, 767947648, 17, 10, 13038404810405, 47080025677232⟩,
  ⟨762000762, 765641493, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨759554525, 762000762, 19, 11, 14456832294800, 54967972034753⟩,
  ⟨752772653, 759554525, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨751067616, 752772653, 23, 13, 17291616465790, 71904056375641⟩,
  ⟨748331477, 751067616, 16, 9, 12000000000000, 41569219381653⟩,
  ⟨742781353, 748331477, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨740531631, 742781353, 20, 11, 14832396974191, 57123789565487⟩,
  ⟨735980072, 740531631, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨731925055, 735980072, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨728868987, 731925055, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨726483157, 728868987, 17, 9, 12369316876852, 43502936477420⟩,
  ⟨724568837, 726483157, 19, 10, 13784048752090, 51175866020001⟩,
  ⟨722998805, 724568837, 21, 11, 15198684153570, 59252814612259⟩,
  ⟨721110255, 722998805, 23, 12, 16613247725836, 67714521133437⟩,
  ⟨719194952, 721110255, 27, 14, 19442222095223, 85727241597957⟩,
  ⟨694808334, 719194952, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨692820323, 694808334, 27, 13, 18734993995195, 81092434248291⟩,
  ⟨690849280, 692820323, 23, 11, 15905973720586, 63436671975352⟩,
  ⟨689202438, 690849280, 21, 10, 14491376746189, 55165107782907⟩,
  ⟨687184271, 689202438, 19, 9, 13076696830622, 47287579320962⟩,
  ⟨684653197, 687184271, 17, 8, 11661903789690, 39824852986519⟩,
  ⟨681385144, 684653197, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨677834389, 681385144, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨676123404, 677834389, 24, 11, 16248076809271, 65494215604492⟩,
  ⟨672021505, 676123404, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨669534063, 672021505, 20, 9, 13416407864998, 49142175528763⟩,
  ⟨664211164, 669534063, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨662589156, 664211164, 25, 11, 16583123951776, 67530430820028⟩,
  ⟨660225292, 662589156, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨658280589, 660225292, 23, 10, 15165750888103, 59060331054471⟩,
  ⟨651338947, 658280589, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨649786290, 651338947, 26, 11, 16911534525287, 69546379303543⟩,
  ⟨647576126, 649786290, 19, 8, 12328828005937, 43289512088987⟩,
  ⟨643267521, 647576126, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨640512615, 643267521, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨638876565, 640512615, 22, 9, 14071247279470, 52783586097717⟩,
  ⟨637377439, 638876565, 27, 11, 17233687939614, 71543031233414⟩,
  ⟨627645914, 637377439, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨626224291, 627645914, 28, 11, 17549928774784, 73521276258193⟩,
  ⟨624695048, 626224291, 23, 9, 14387494569938, 54572991268366⟩,
  ⟨622171017, 624695048, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨618346942, 622171017, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨615881762, 618346942, 21, 8, 12961481396815, 46663999771398⟩,
  ⟨609449400, 615881762, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨607918759, 609449400, 27, 10, 16431676725154, 66607452404305⟩,
  ⟨605530071, 607918759, 19, 7, 11532562594670, 39164152296343⟩,
  ⟨600925213, 605530071, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨599144690, 600925213, 25, 9, 15000000000000, 58094750193111⟩,
  ⟨595683397, 599144690, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨592748978, 595683397, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨590624423, 592748978, 20, 7, 11832159566199, 40700151587775⟩,
  ⟨589015089, 590624423, 23, 8, 13564659966250, 49958957493027⟩,
  ⟨587220220, 589015089, 26, 9, 15297058540778, 59829020538047⟩,
  ⟨585540044, 587220220, 32, 11, 18761663039293, 81265647046162⟩,
  ⟨569494797, 585540044, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨567961834, 569494797, 34, 11, 19339079605813, 85045962705905⟩,
  ⟨566352114, 567961834, 28, 9, 15874507866387, 63248525534826⟩,
  ⟨564932683, 566352114, 25, 8, 14142135623730, 53182958969449⟩,
  ⟨563092506, 564932683, 22, 7, 12409673645990, 43716012415161⟩,
  ⟨560611911, 563092506, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨557773351, 560611911, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨556348640, 557773351, 29, 9, 16155494421403, 64935229606018⟩,
  ⟨553283335, 556348640, 13, 4, 7211102550927, 19364331453687⟩,
  ⟨552000000, 553283335, 36, 11, 19899748742132, 88771056667612⟩
]

set_option maxRecDepth 8192 in
private lemma partMidL3_ok : FareyWide.checkPartition partMidL3 = true := by decide +kernel

set_option maxRecDepth 8192 in
private lemma cert_mid_low_strip_0 : validEnd 3840 160001 200000 2313723 45 3471846 3417943 2013514 11682332 partMidL0 = true := by decide +kernel
private lemma params_mid_low_strip_0 : paramsCube 160001 200000 24500 3471846 3417943 2013514 11682332 = true := by decide +kernel
private lemma band_mid_low_strip_0 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 160001 ≤ n) (hU : n ≤ 200000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 24500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_low_strip_0 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidL0_ok cert_mid_low_strip_0 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_low_strip_1 : validEnd 3840 200001 250000 2892148 70 3345098 3172939 2168993 10067537 partMidL0 = true := by decide +kernel
private lemma params_mid_low_strip_1 : paramsCube 200001 250000 24500 3345098 3172939 2168993 10067537 = true := by decide +kernel
private lemma band_mid_low_strip_1 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 200001 ≤ n) (hU : n ≤ 250000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 24500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_low_strip_1 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidL0_ok cert_mid_low_strip_1 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_low_strip_2 : validEnd 3840 250001 320000 4408520 115 3222978 2945496 2355021 8675946 partMidL1 = true := by decide +kernel
private lemma params_mid_low_strip_2 : paramsCube 250001 320000 24500 3222978 2945496 2355021 8675946 = true := by decide +kernel
private lemma band_mid_low_strip_2 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 250001 ≤ n) (hU : n ≤ 320000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 24500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_low_strip_2 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidL1_ok cert_mid_low_strip_2 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_low_strip_3 : validEnd 3840 320001 400000 5510644 181 3093065 2712826 2536869 7359423 partMidL1 = true := by decide +kernel
private lemma params_mid_low_strip_3 : paramsCube 320001 400000 24500 3093065 2712826 2536869 7359423 = true := by decide +kernel
private lemma band_mid_low_strip_3 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 320001 ≤ n) (hU : n ≤ 400000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 24500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_low_strip_3 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidL1_ok cert_mid_low_strip_3 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_low_strip_4 : validEnd 3840 400001 500000 7992051 283 2980145 2518365 2732759 6342161 partMidL2 = true := by decide +kernel
private lemma params_mid_low_strip_4 : paramsCube 400001 500000 24500 2980145 2518365 2732759 6342161 = true := by decide +kernel
private lemma band_mid_low_strip_4 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 400001 ≤ n) (hU : n ≤ 500000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 24500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_low_strip_4 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidL2_ok cert_mid_low_strip_4 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_low_strip_5 : validEnd 3840 500001 620000 9910136 435 2871348 2337844 2935905 5465511 partMidL2 = true := by decide +kernel
private lemma params_mid_low_strip_5 : paramsCube 500001 620000 24500 2871348 2337844 2935905 5465511 = true := by decide +kernel
private lemma band_mid_low_strip_5 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 500001 ≤ n) (hU : n ≤ 620000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 24500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_low_strip_5 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidL2_ok cert_mid_low_strip_5 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_low_strip_6 : validEnd 3840 620001 750000 11988062 637 2770228 2176080 3128228 4735325 partMidL2 = true := by decide +kernel
private lemma params_mid_low_strip_6 : paramsCube 620001 750000 24500 2770228 2176080 3128228 4735325 = true := by decide +kernel
private lemma band_mid_low_strip_6 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 620001 ≤ n) (hU : n ≤ 750000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 24500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_low_strip_6 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidL2_ok cert_mid_low_strip_6 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_low_strip_7 : validEnd 3840 750001 950000 20852011 1022 2648170 2028723 3339857 4115716 partMidL3 = true := by decide +kernel
private lemma params_mid_low_strip_7 : paramsCube 750001 950000 25500 2648170 2028723 3339857 4115716 = true := by decide +kernel
private lemma band_mid_low_strip_7 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 750001 ≤ n) (hU : n ≤ 950000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 25500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_low_strip_7 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidL3_ok cert_mid_low_strip_7 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_low_strip_8 : validEnd 3840 950001 1200000 26339372 1631 2545866 1875003 3610332 3515636 partMidL3 = true := by decide +kernel
private lemma params_mid_low_strip_8 : paramsCube 950001 1200000 25500 2545866 1875003 3610332 3515636 = true := by decide +kernel
private lemma band_mid_low_strip_8 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 950001 ≤ n) (hU : n ≤ 1200000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 25500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_low_strip_8 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidL3_ok cert_mid_low_strip_8 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_low_strip_9 : validEnd 3840 1200001 1500000 32924205 2548 2448646 1734534 3889112 3008608 partMidL3 = true := by decide +kernel
private lemma params_mid_low_strip_9 : paramsCube 1200001 1500000 25500 2448646 1734534 3889112 3008608 = true := by decide +kernel
private lemma band_mid_low_strip_9 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 1200001 ≤ n) (hU : n ≤ 1500000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 25500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_low_strip_9 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidL3_ok cert_mid_low_strip_9 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

theorem mid_low_strip (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hn1 : 160000 < n) (hn2 : n ≤ 1500000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hcut : (if n ≤ 750000 then 24500 else 25500) * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  by_cases hb0 : n ≤ 200000
  · have hcc : 24500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_low_strip_0 w1009_all etile_all (by omega) hb0 hs1 hs2 hcc
  by_cases hb1 : n ≤ 250000
  · have hcc : 24500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_low_strip_1 w1009_all etile_all (by omega) hb1 hs1 hs2 hcc
  by_cases hb2 : n ≤ 320000
  · have hcc : 24500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_low_strip_2 w1009_all etile_all (by omega) hb2 hs1 hs2 hcc
  by_cases hb3 : n ≤ 400000
  · have hcc : 24500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_low_strip_3 w1009_all etile_all (by omega) hb3 hs1 hs2 hcc
  by_cases hb4 : n ≤ 500000
  · have hcc : 24500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_low_strip_4 w1009_all etile_all (by omega) hb4 hs1 hs2 hcc
  by_cases hb5 : n ≤ 620000
  · have hcc : 24500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_low_strip_5 w1009_all etile_all (by omega) hb5 hs1 hs2 hcc
  by_cases hb6 : n ≤ 750000
  · have hcc : 24500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_low_strip_6 w1009_all etile_all (by omega) hb6 hs1 hs2 hcc
  by_cases hb7 : n ≤ 950000
  · have hcc : 25500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_low_strip_7 w1009_all etile_all (by omega) hb7 hs1 hs2 hcc
  by_cases hb8 : n ≤ 1200000
  · have hcc : 25500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_low_strip_8 w1009_all etile_all (by omega) hb8 hs1 hs2 hcc
  have hcc : 25500 * n ^ 2 ≤ n.totient ^ 3 := by
    split_ifs at hcut <;> first | exact hcut | omega
  exact band_mid_low_strip_9 w1009_all etile_all (by omega) hn2 hs1 hs2 hcc

end FareyThinV2

end ChartMidLowMod

section ChartMidHighMod

open Finset

namespace FareyThinV2


def partMidH0 : List FareyWide.ChartRec := [
  ⟨980580676, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨978945010, 980580676, 25, 24, 24494897427831, 121230930280597⟩,
  ⟨977008421, 978945010, 23, 22, 22494443758403, 106687340119399⟩,
  ⟨975304830, 977008421, 21, 20, 20493901531919, 92776282763463⟩,
  ⟨974021534, 975304830, 20, 19, 19493588689617, 86067204567447⟩,
  ⟨972597525, 974021534, 19, 18, 18493242008906, 79527911874046⟩,
  ⟨971008312, 972597525, 18, 17, 17492855684535, 73162926673746⟩,
  ⟨969223369, 971008312, 17, 16, 16492422502470, 66977152228741⟩,
  ⟨967204152, 969223369, 16, 15, 15491933384829, 60975929778553⟩,
  ⟨964901281, 967204152, 15, 14, 14491376746189, 55165107782907⟩,
  ⟨962250449, 964901281, 14, 13, 13490737563232, 49551127499868⟩,
  ⟨959166305, 962250449, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨955533086, 959166305, 12, 11, 11489125293076, 38943093594192⟩,
  ⟨951971638, 955533086, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨950381927, 951971638, 21, 19, 19974984355438, 89274961539167⟩,
  ⟨946864153, 950381927, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨944911183, 946864153, 19, 17, 17972200755611, 76190687384105⟩,
  ⟨940539943, 944911183, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨938083152, 940539943, 17, 15, 15968719422671, 63812408297925⟩,
  ⟨933256525, 938083152, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨931891116, 933256525, 23, 20, 21447610589527, 99327241334804⟩,
  ⟨929981110, 931891116, 15, 13, 13964240043768, 52182629375443⟩,
  ⟨928476691, 929981110, 22, 19, 20445048300260, 92444741275580⟩,
  ⟨922958207, 928476691, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨921132373, 922958207, 20, 17, 18439088914585, 79178849644075⟩,
  ⟨918558654, 921132373, 13, 11, 11958260743101, 41352524545225⟩,
  ⟨916515139, 918558654, 19, 16, 17435595774162, 72803991067423⟩,
  ⟨909717652, 916515139, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨908295106, 909717652, 23, 19, 20904544960366, 95578690866114⟩,
  ⟨906326967, 908295106, 17, 14, 15427248620541, 60594431853833⟩,
  ⟨902670934, 906326967, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨900450338, 902670934, 16, 13, 14422205101855, 54770600336184⟩,
  ⟨898717034, 900450338, 21, 17, 18894443627691, 82129875046086⟩,
  ⟨890563557, 898717034, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨889211828, 890563557, 24, 19, 21354156504062, 98678748298975⟩,
  ⟨887625365, 889211828, 19, 15, 16881943016134, 69363922608213⟩,
  ⟨885315641, 887625365, 14, 11, 12409673645990, 43716012415161⟩,
  ⟨883883476, 885315641, 23, 18, 20346989949375, 91780465454483⟩,
  ⟨879882690, 883883476, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨878310066, 879882690, 22, 17, 19339079605813, 85045962705905⟩,
  ⟨875595036, 878310066, 13, 10, 11401754250991, 38499714968151⟩,
  ⟨873589088, 875595036, 17, 13, 14866068747318, 57318419318377⟩,
  ⟨872278376, 873589088, 21, 16, 18330302779823, 78479180258337⟩,
  ⟨870988341, 872278376, 25, 19, 21794494717703, 101746670662528⟩,
  ⟨860662966, 870988341, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨859124693, 860662966, 23, 17, 19773719933285, 87929087871503⟩,
  ⟨857492926, 859124693, 19, 14, 16309506430300, 65865990544892⟩,
  ⟨854850414, 857492926, 15, 11, 12845232578665, 46037629994166⟩,
  ⟨850962943, 854850414, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨849076105, 850962943, 18, 13, 15297058540778, 59829020538047⟩,
  ⟨847791248, 849076105, 25, 18, 21213203435596, 97703334364894⟩,
  ⟨842423539, 847791248, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨841021446, 842423539, 24, 17, 20199009876724, 90781033424958⟩,
  ⟨838870493, 841021446, 17, 12, 14282856857085, 53978725428130⟩,
  ⟨834847110, 838870493, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨833333333, 834847110, 23, 16, 19183326093250, 84020616531398⟩,
  ⟨830454799, 833333333, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨828078671, 830454799, 16, 11, 13266499161421, 48320842836297⟩,
  ⟨826393871, 828078671, 19, 13, 15716233645501, 62304973400515⟩,
  ⟨825136997, 826393871, 22, 15, 18165902124584, 77425756057742⟩,
  ⟨823754471, 825136997, 25, 17, 20615528128088, 93603415826760⟩,
  ⟨810092587, 823754471, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨808607540, 810092587, 29, 19, 23473389188611, 113727030397019⟩,
  ⟨806946585, 808607540, 23, 15, 18574175621006, 80050550212021⟩,
  ⟨805387266, 806946585, 20, 13, 16124515496597, 64748544610016⟩,
  ⟨803219329, 805387266, 17, 11, 13674794331177, 50568631976059⟩,
  ⟨800640769, 803219329, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨799305254, 800640769, 25, 16, 20000000000000, 89442719099991⟩,
  ⟨795822426, 799305254, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨793999233, 795822426, 19, 12, 15099668870541, 58674734788352⟩,
  ⟨792824967, 793999233, 27, 17, 21424285285628, 99165250698536⟩,
  ⟨787838597, 792824967, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨785905248, 787838597, 21, 13, 16522711641858, 67161747135012⟩,
  ⟨782881361, 785905248, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨780868809, 782881361, 18, 11, 14071247279470, 52783586097717⟩,
  ⟨779642955, 780868809, 23, 14, 17944358444926, 76013705469910⟩,
  ⟨778498944, 779642955, 28, 17, 21817424229271, 101907281060448⟩,
  ⟨770551750, 778498944, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨769309258, 770551750, 27, 16, 20784609690826, 94757328932579⟩,
  ⟨767947648, 769309258, 22, 13, 16911534525287, 69546379303543⟩,
  ⟨765641493, 767947648, 17, 10, 13038404810405, 47080025677232⟩,
  ⟨762000762, 765641493, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨760116950, 762000762, 19, 11, 14456832294800, 54967972034753⟩,
  ⟨758786911, 760116950, 26, 15, 19748417658131, 87760371960647⟩,
  ⟨752772653, 758786911, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨751067616, 752772653, 23, 13, 17291616465790, 71904056375641⟩,
  ⟨748983050, 751067616, 16, 9, 12000000000000, 41569219381653⟩,
  ⟨747545002, 748983050, 25, 14, 18708286933869, 80919098035348⟩,
  ⟨743391942, 747545002, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨742307489, 743391942, 29, 16, 21540659228538, 99974326114466⟩,
  ⟨740531631, 742307489, 20, 11, 14832396974191, 57123789565487⟩,
  ⟨736788398, 740531631, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨735214622, 736788398, 24, 13, 17663521732655, 74236236304035⟩,
  ⟨732519874, 735214622, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨731357451, 732519874, 28, 15, 20493901531919, 92776282763463⟩,
  ⟨728868987, 731357451, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨726483157, 728868987, 17, 9, 12369316876852, 43502936477420⟩,
  ⟨724568837, 726483157, 19, 10, 13784048752090, 51175866020001⟩,
  ⟨722998805, 724568837, 21, 11, 15198684153570, 59252814612259⟩,
  ⟨721687836, 722998805, 23, 12, 16613247725836, 67714521133437⟩,
  ⟨720576692, 721687836, 25, 13, 18027756377319, 76544240950113⟩,
  ⟨719622917, 720576692, 27, 14, 19442222095223, 85727241597957⟩,
  ⟨718421208, 719622917, 29, 15, 20856653614614, 95250429512717⟩,
  ⟨717137166, 718421208, 33, 17, 23685438564654, 115271553449977⟩,
  ⟨696932052, 717137166, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨695608344, 696932052, 33, 16, 22978250586152, 110147702243343⟩,
  ⟨694365075, 695608344, 29, 14, 20149441679609, 90447074700742⟩,
  ⟨693375245, 694365075, 27, 13, 18734993995195, 81092434248291⟩,
  ⟨692218655, 693375245, 25, 12, 17320508075688, 72084342424042⟩,
  ⟨690849280, 692218655, 23, 11, 15905973720586, 63436671975352⟩,
  ⟨689202438, 690849280, 21, 10, 14491376746189, 55165107782907⟩,
  ⟨687184271, 689202438, 19, 9, 13076696830622, 47287579320962⟩,
  ⟨685118789, 687184271, 17, 8, 11661903789690, 39824852986519⟩,
  ⟨684167455, 685118789, 32, 15, 21908902300206, 102548881535096⟩,
  ⟨681994339, 684167455, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨680745646, 681994339, 28, 13, 19078784028338, 83334730972838⟩,
  ⟨677834389, 680745646, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨676123404, 677834389, 24, 11, 16248076809271, 65494215604492⟩,
  ⟨672592709, 676123404, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨671550737, 672592709, 31, 14, 20832666655999, 95086157397929⟩,
  ⟨670059394, 671550737, 20, 9, 13416407864998, 49142175528763⟩,
  ⟨668856054, 670059394, 29, 13, 19416487838947, 85557091554606⟩,
  ⟨664211164, 668856054, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨662589156, 664211164, 25, 11, 16583123951776, 67530430820028⟩,
  ⟨660225292, 662589156, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨658758123, 660225292, 23, 10, 15165750888103, 59060331054471⟩,
  ⟨657595949, 658758123, 30, 13, 19748417658131, 87760371960647⟩,
  ⟨651920241, 657595949, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨650944555, 651920241, 33, 14, 21494185260204, 99650958802284⟩,
  ⟨649786290, 650944555, 26, 11, 16911534525287, 69546379303543⟩,
  ⟨648074070, 649786290, 19, 8, 12328828005937, 43289512088987⟩,
  ⟨646996639, 648074070, 31, 13, 20074859899884, 89945364192122⟩,
  ⟨643920916, 646996639, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨642684587, 643920916, 29, 12, 18654758106177, 80572053597694⟩,
  ⟨640512615, 642684587, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨638876565, 640512615, 22, 9, 14071247279470, 52783586097717⟩,
  ⟨637792804, 638876565, 27, 11, 17233687939614, 71543031233414⟩,
  ⟨636714540, 637792804, 32, 13, 20396078054371, 92112802967982⟩,
  ⟨628280862, 636714540, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨627250048, 628280862, 33, 13, 20712315177207, 94263371523737⟩,
  ⟨626224291, 627250048, 28, 11, 17549928774784, 73521276258193⟩,
  ⟨624695048, 626224291, 23, 9, 14387494569938, 54572991268366⟩,
  ⟨622699849, 624695048, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨621581561, 622699849, 31, 12, 19287301521985, 84704640759398⟩,
  ⟨618852748, 621581561, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨617914381, 618852748, 34, 13, 21023796041628, 96397706665666⟩,
  ⟨616441400, 617914381, 21, 8, 12961481396815, 46663999771398⟩,
  ⟨615124685, 616441400, 29, 11, 17860571099491, 75481932810029⟩,
  ⟨609994281, 615124685, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨609071213, 609994281, 35, 13, 21330729007701, 98516403195123⟩,
  ⟨607918759, 609071213, 27, 10, 16431676725154, 66607452404305⟩,
  ⟨606091527, 607918759, 19, 7, 11532562594670, 39164152296343⟩,
  ⟨604858379, 606091527, 30, 11, 18165902124584, 77425756057742⟩,
  ⟨601416767, 604858379, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨600546199, 601416767, 36, 13, 21633307652783, 100620017797170⟩,
  ⟨599144690, 600546199, 25, 9, 15000000000000, 58094750193111⟩,
  ⟨596284794, 599144690, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨595119036, 596284794, 31, 11, 18466185312619, 79353444736843⟩,
  ⟨592748978, 595119036, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨590624423, 592748978, 20, 7, 11832159566199, 40700151587775⟩,
  ⟨589015089, 590624423, 23, 8, 13564659966250, 49958957493027⟩,
  ⟨587753814, 589015089, 26, 9, 15297058540778, 59829020538047⟩,
  ⟨586738694, 587753814, 29, 10, 17029386365926, 70274618790276⟩,
  ⟨585904072, 586738694, 32, 11, 18761663039293, 81265647046162⟩,
  ⟨584897652, 585904072, 35, 12, 20493901531919, 92776282763463⟩,
  ⟨583874208, 584897652, 41, 14, 23958297101421, 117269188349779⟩,
  ⟨570597402, 583874208, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨569494797, 570597402, 40, 13, 22803508501982, 108893638110915⟩,
  ⟨568398560, 569494797, 34, 11, 19339079605813, 85045962705905⟩,
  ⟨567480307, 568398560, 31, 10, 17606816861659, 73879044573642⟩,
  ⟨566352114, 567480307, 28, 9, 15874507866387, 63248525534826⟩,
  ⟨564932683, 566352114, 25, 8, 14142135623730, 53182958969449⟩,
  ⟨563092506, 564932683, 22, 7, 12409673645990, 43716012415161⟩,
  ⟨561083608, 563092506, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨560112034, 561083608, 35, 11, 19621416870348, 86915162630488⟩,
  ⟨557773351, 560112034, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨556348640, 557773351, 29, 9, 16155494421403, 64935229606018⟩,
  ⟨553283335, 556348640, 13, 4, 7211102550927, 19364331453687⟩,
  ⟨552000000, 553283335, 36, 11, 19899748742132, 88771056667612⟩
]

set_option maxRecDepth 8192 in
private lemma partMidH0_ok : FareyWide.checkPartition partMidH0 = true := by decide +kernel

def partMidH1 : List FareyWide.ChartRec := [
  ⟨983192080, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨981980506, 983192080, 29, 28, 28495613697550, 152113241772077⟩,
  ⟨980580676, 981980506, 27, 26, 26495282598983, 136380674527172⟩,
  ⟨979379229, 980580676, 25, 24, 24494897427831, 121230930280597⟩,
  ⟨978492110, 979379229, 24, 23, 23494680248941, 113881796163459⟩,
  ⟨977525220, 978492110, 23, 22, 22494443758403, 106687340119399⟩,
  ⟨976467292, 977525220, 22, 21, 21494185260204, 99650958802284⟩,
  ⟨975304830, 976467292, 21, 20, 20493901531919, 92776282763463⟩,
  ⟨974021534, 975304830, 20, 19, 19493588689617, 86067204567447⟩,
  ⟨972597525, 974021534, 19, 18, 18493242008906, 79527911874046⟩,
  ⟨971008312, 972597525, 18, 17, 17492855684535, 73162926673746⟩,
  ⟨969223369, 971008312, 17, 16, 16492422502470, 66977152228741⟩,
  ⟨967204152, 969223369, 16, 15, 15491933384829, 60975929778553⟩,
  ⟨964901281, 967204152, 15, 14, 14491376746189, 55165107782907⟩,
  ⟨962719725, 964901281, 14, 13, 13490737563232, 49551127499868⟩,
  ⟨961769203, 962719725, 27, 25, 25980762113533, 132427393037222⟩,
  ⟨959714870, 961769203, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨958602587, 959714870, 25, 23, 23979157616563, 117422381297281⟩,
  ⟨956182887, 958602587, 12, 11, 11489125293076, 38943093594192⟩,
  ⟨954863711, 956182887, 23, 21, 21977260975835, 103029204846629⟩,
  ⟨951971638, 954863711, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨950381927, 951971638, 21, 19, 19974984355438, 89274961539167⟩,
  ⟨946864153, 950381927, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨945313187, 946864153, 19, 17, 17972200755611, 76190687384105⟩,
  ⟨944400282, 945313187, 28, 25, 26457513110645, 136089158926977⟩,
  ⟨941123948, 944400282, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨940064322, 941123948, 26, 23, 24454038521274, 120927726496955⟩,
  ⟨938590635, 940064322, 17, 15, 15968719422671, 63812408297925⟩,
  ⟨937436867, 938590635, 25, 22, 23452078799117, 113572194394202⟩,
  ⟨933256525, 937436867, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨931891116, 933256525, 23, 20, 21447610589527, 99327241334804⟩,
  ⟨929981110, 931891116, 15, 13, 13964240043768, 52182629375443⟩,
  ⟨928476691, 929981110, 22, 19, 20445048300260, 92444741275580⟩,
  ⟨923548145, 928476691, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨922531208, 923548145, 27, 23, 24919871588754, 124399518715372⟩,
  ⟨921132373, 922531208, 20, 17, 18439088914585, 79178849644075⟩,
  ⟨918558654, 921132373, 13, 11, 11958260743101, 41352524545225⟩,
  ⟨917010955, 918558654, 19, 16, 17435595774162, 72803991067423⟩,
  ⟨915810940, 917010955, 25, 21, 22912878474779, 109677988672564⟩,
  ⟨910258990, 915810940, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨909353109, 910258990, 29, 24, 26381811916545, 135505502079863⟩,
  ⟨908295106, 909353109, 23, 19, 20904544960366, 95578690866114⟩,
  ⟨906764701, 908295106, 17, 14, 15427248620541, 60594431853833⟩,
  ⟨905821627, 906764701, 28, 23, 25377155080899, 127839304879598⟩,
  ⟨903210647, 905821627, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨902193709, 903210647, 27, 22, 24372115213907, 120320557001126⟩,
  ⟨900450338, 902193709, 16, 13, 14422205101855, 54770600336184⟩,
  ⟨899172196, 900450338, 21, 17, 18894443627691, 82129875046086⟩,
  ⟨898026510, 899172196, 26, 21, 23366642891095, 112952144816016⟩,
  ⟨891132789, 898026510, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨890198197, 891132789, 29, 23, 25826343140289, 131248508085133⟩,
  ⟨889211828, 890198197, 24, 19, 21354156504062, 98678748298975⟩,
  ⟨887625365, 889211828, 19, 15, 16881943016134, 69363922608213⟩,
  ⟨885315641, 887625365, 14, 11, 12409673645990, 43716012415161⟩,
  ⟨883883476, 885315641, 23, 18, 20346989949375, 91780465454483⟩,
  ⟨879882690, 883883476, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨878310066, 879882690, 22, 17, 19339079605813, 85045962705905⟩,
  ⟨876037591, 878310066, 13, 10, 11401754250991, 38499714968151⟩,
  ⟨875189949, 876037591, 30, 23, 26267851073127, 134628441424752⟩,
  ⟨873589088, 875189949, 17, 13, 14866068747318, 57318419318377⟩,
  ⟨872278376, 873589088, 21, 16, 18330302779823, 78479180258337⟩,
  ⟨871354841, 872278376, 25, 19, 21794494717703, 101746670662528⟩,
  ⟨870388280, 871354841, 29, 22, 25258661880630, 126944973432751⟩,
  ⟨861891607, 870388280, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨861033861, 861891607, 31, 23, 26702059845637, 137980319864607⟩,
  ⟨860232527, 861033861, 27, 20, 23237900077244, 112019935911926⟩,
  ⟨859124693, 860232527, 23, 17, 19773719933285, 87929087871503⟩,
  ⟨857492926, 859124693, 19, 14, 16309506430300, 65865990544892⟩,
  ⟨855398923, 857492926, 15, 11, 12845232578665, 46037629994166⟩,
  ⟨854242196, 855398923, 26, 19, 22226110770892, 104784057569942⟩,
  ⟨851469318, 854242196, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨850531749, 851469318, 29, 21, 24677925358506, 122592236880359⟩,
  ⟨849076105, 850531749, 18, 13, 15297058540778, 59829020538047⟩,
  ⟨847791248, 849076105, 25, 18, 21213203435596, 97703334364894⟩,
  ⟨842927230, 847791248, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨842075358, 842927230, 31, 22, 26115129714401, 133456054434490⟩,
  ⟨841021446, 842075358, 24, 17, 20199009876724, 90781033424958⟩,
  ⟨839372060, 841021446, 17, 12, 14282856857085, 53978725428130⟩,
  ⟨838273644, 839372060, 27, 19, 22649503305812, 107792370768443⟩,
  ⟨834847110, 838273644, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨833333333, 834847110, 23, 16, 19183326093250, 84020616531398⟩,
  ⟨830948970, 833333333, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨829993307, 830948970, 29, 20, 24083189157584, 118187350048129⟩,
  ⟨828078671, 829993307, 16, 11, 13266499161421, 48320842836297⟩,
  ⟨826393871, 828078671, 19, 13, 15716233645501, 62304973400515⟩,
  ⟨825136997, 826393871, 22, 15, 18165902124584, 77425756057742⟩,
  ⟨824163384, 825136997, 25, 17, 20615528128088, 93603415826760⟩,
  ⟨823054892, 824163384, 28, 19, 23065125189341, 110772950672669⟩,
  ⟨821994937, 823054892, 34, 23, 27964262908219, 147878509575351⟩,
  ⟨811107106, 821994937, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨810092587, 811107106, 35, 23, 28372521918222, 151128687363348⟩,
  ⟨809039835, 810092587, 29, 19, 23473389188611, 113727030397019⟩,
  ⟨808122036, 809039835, 26, 17, 21023796041628, 96397706665666⟩,
  ⟨806946585, 808122036, 23, 15, 18574175621006, 80050550212021⟩,
  ⟨805387266, 806946585, 20, 13, 16124515496597, 64748544610016⟩,
  ⟨803637563, 805387266, 17, 11, 13674794331177, 50568631976059⟩,
  ⟨802772972, 803637563, 31, 20, 24899799195977, 124249247488691⟩,
  ⟨800640769, 802772972, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨799305254, 800640769, 25, 16, 20000000000000, 89442719099991⟩,
  ⟨796333059, 799305254, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨795394909, 796333059, 30, 19, 23874672772626, 116655747738365⟩,
  ⟨793999233, 795394909, 19, 12, 15099668870541, 58674734788352⟩,
  ⟨792824967, 793999233, 27, 17, 21424285285628, 99165250698536⟩,
  ⟨788429846, 792824967, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨787400787, 788429846, 29, 18, 22847319317591, 109207603598755⟩,
  ⟨785905248, 787400787, 21, 13, 16522711641858, 67161747135012⟩,
  ⟨783349452, 785905248, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨782460796, 783349452, 31, 19, 24269322199023, 119560155466713⟩,
  ⟨780868809, 782460796, 18, 11, 14071247279470, 52783586097717⟩,
  ⟨779642955, 780868809, 23, 14, 17944358444926, 76013705469910⟩,
  ⟨778817936, 779642955, 28, 17, 21817424229271, 101907281060448⟩,
  ⟨777986605, 778817936, 33, 20, 25690465157330, 130214081434528⟩,
  ⟨771099601, 777986605, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨770207984, 771099601, 32, 19, 24657656011875, 122441230209519⟩,
  ⟨769309258, 770207984, 27, 16, 20784609690826, 94757328932579⟩,
  ⟨767947648, 769309258, 22, 13, 16911534525287, 69546379303543⟩,
  ⟨766130878, 767947648, 17, 10, 13038404810405, 47080025677232⟩,
  ⟨765092056, 766130878, 29, 17, 22203603311174, 104624932173975⟩,
  ⟨762492852, 765092056, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨761577311, 762492852, 31, 18, 23622023622035, 114808924657866⟩,
  ⟨760116950, 761577311, 19, 11, 14456832294800, 54967972034753⟩,
  ⟨759125277, 760116950, 26, 15, 19748417658131, 87760371960647⟩,
  ⟨758287544, 759125277, 33, 19, 25039968051097, 125299880159712⟩,
  ⟨753370804, 758287544, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨752354794, 753370804, 30, 17, 22583179581272, 107319250772864⟩,
  ⟨751067616, 752354794, 23, 13, 17291616465790, 71904056375641⟩,
  ⟨748983050, 751067616, 16, 9, 12000000000000, 41569219381653⟩,
  ⟨747878355, 748983050, 25, 14, 18708286933869, 80919098035348⟩,
  ⟨747087368, 747878355, 34, 19, 25416530054277, 128136951794021⟩,
  ⟨743391942, 747087368, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨742307489, 743391942, 29, 16, 21540659228538, 99974326114466⟩,
  ⟨740958574, 742307489, 20, 11, 14832396974191, 57123789565487⟩,
  ⟨740012870, 740958574, 31, 17, 22956480566497, 109991205369085⟩,
  ⟨737209781, 740012870, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨736459694, 737209781, 35, 19, 25787593916455, 130953235754000⟩,
  ⟨735214622, 736459694, 24, 13, 17663521732655, 74236236304035⟩,
  ⟨732519874, 735214622, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨731357451, 732519874, 28, 15, 20493901531919, 92776282763463⟩,
  ⟨729324957, 731357451, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨728431359, 729324957, 32, 17, 23323807579381, 112641694426102⟩,
  ⟨726843784, 728431359, 17, 9, 12369316876852, 43502936477420⟩,
  ⟨726135474, 726843784, 36, 19, 26153393661244, 133749472014998⟩,
  ⟨724568837, 726135474, 19, 10, 13784048752090, 51175866020001⟩,
  ⟨722998805, 724568837, 21, 11, 15198684153570, 59252814612259⟩,
  ⟨721687836, 722998805, 23, 12, 16613247725836, 67714521133437⟩,
  ⟨720576692, 721687836, 25, 13, 18027756377319, 76544240950113⟩,
  ⟨719622917, 720576692, 27, 14, 19442222095223, 85727241597957⟩,
  ⟨718795288, 719622917, 29, 15, 20856653614614, 95250429512717⟩,
  ⟨718070331, 718795288, 31, 16, 22271057451320, 105102067038925⟩,
  ⟨717137166, 718070331, 33, 17, 23685438564654, 115271553449977⟩,
  ⟨716114874, 717137166, 37, 19, 26514147167125, 136526354446639⟩,
  ⟨715281698, 716114874, 41, 21, 29342801502242, 158947010331842⟩,
  ⟨699205899, 715281698, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨698430296, 699205899, 43, 21, 30049958402633, 164727388243661⟩,
  ⟨697485832, 698430296, 39, 19, 27221315177632, 142024626549854⟩,
  ⟨696630546, 697485832, 35, 17, 24392621835300, 120472444949059⟩,
  ⟨695970545, 696630546, 33, 16, 22978250586152, 110147702243343⟩,
  ⟨695221787, 695970545, 31, 15, 21563858652847, 100135879052286⟩,
  ⟨694365075, 695221787, 29, 14, 20149441679609, 90447074700742⟩,
  ⟨693375245, 694365075, 27, 13, 18734993995195, 81092434248291⟩,
  ⟨692218655, 693375245, 25, 12, 17320508075688, 72084342424042⟩,
  ⟨690849280, 692218655, 23, 11, 15905973720586, 63436671975352⟩,
  ⟨689202438, 690849280, 21, 10, 14491376746189, 55165107782907⟩,
  ⟨687551651, 689202438, 19, 9, 13076696830622, 47287579320962⟩,
  ⟨686802820, 687551651, 36, 17, 24738633753705, 123044885538847⟩,
  ⟨685118789, 686802820, 17, 8, 11661903789690, 39824852986519⟩,
  ⟨684167455, 685118789, 32, 15, 21908902300206, 102548881535096⟩,
  ⟨681994339, 684167455, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨680745646, 681994339, 28, 13, 19078784028338, 83334730972838⟩,
  ⟨678232998, 680745646, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨677507486, 678232998, 37, 17, 25079872407968, 125599521275411⟩,
  ⟨676481425, 677507486, 24, 11, 16248076809271, 65494215604492⟩,
  ⟨675663925, 676481425, 35, 16, 23664319132398, 115117412732145⟩,
  ⟨672592709, 675663925, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨671550737, 672592709, 31, 14, 20832666655999, 95086157397929⟩,
  ⟨670059394, 671550737, 20, 9, 13416407864998, 49142175528763⟩,
  ⟨669149605, 670059394, 29, 13, 19416487838947, 85557091554606⟩,
  ⟨668437365, 669149605, 38, 17, 25416530054277, 128136951794021⟩,
  ⟨664725857, 668437365, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨663835798, 664725857, 34, 15, 22583179581272, 107319250772864⟩,
  ⟨662589156, 663835798, 25, 11, 16583123951776, 67530430820028⟩,
  ⟨660578259, 662589156, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨659912018, 660578259, 39, 17, 25748786379167, 130657741329735⟩,
  ⟨658758123, 659912018, 23, 10, 15165750888103, 59060331054471⟩,
  ⟨657902592, 658758123, 30, 13, 19748417658131, 87760371960647⟩,
  ⟨657128741, 657902592, 37, 16, 24331050121192, 120016589152275⟩,
  ⟨652328073, 657128741, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨651657528, 652328073, 40, 17, 26076809620810, 133162421659232⟩,
  ⟨650944555, 651657528, 33, 14, 21494185260204, 99650958802284⟩,
  ⟨649786290, 650944555, 26, 11, 16911534525287, 69546379303543⟩,
  ⟨648074070, 649786290, 19, 8, 12328828005937, 43289512088987⟩,
  ⟨646996639, 648074070, 31, 13, 20074859899884, 89945364192122⟩,
  ⟨644278154, 646996639, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨643650304, 644278154, 41, 17, 26400757564888, 135651494730898⟩,
  ⟨642684587, 643650304, 29, 12, 18654758106177, 80572053597694⟩,
  ⟨640869944, 642684587, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨640184400, 640869944, 39, 16, 24979991993593, 124849969979981⟩,
  ⟨638876565, 640184400, 22, 9, 14071247279470, 52783586097717⟩,
  ⟨637792804, 638876565, 27, 11, 17233687939614, 71543031233414⟩,
  ⟨637022057, 637792804, 32, 13, 20396078054371, 92112802967982⟩,
  ⟨636445827, 637022057, 37, 15, 23558437978779, 114345673631417⟩,
  ⟨635810757, 636445827, 42, 17, 26720778431774, 138125435022978⟩,
  ⟨629152870, 635810757, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨628539361, 629152870, 43, 17, 27037011669191, 140584691663705⟩,
  ⟨627985826, 628539361, 38, 15, 23874672772626, 116655747738365⟩,
  ⟨627250048, 627985826, 33, 13, 20712315177207, 94263371523737⟩,
  ⟨626224291, 627250048, 28, 11, 17549928774784, 73521276258193⟩,
  ⟨625000000, 626224291, 23, 9, 14387494569938, 54572991268366⟩,
  ⟨624364083, 625000000, 41, 16, 25612496949731, 129621749714404⟩,
  ⟨622699849, 624364083, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨621581561, 622699849, 31, 12, 19287301521985, 84704640759398⟩,
  ⟨618852748, 621581561, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨617914381, 618852748, 34, 13, 21023796041628, 96397706665666⟩,
  ⟨616441400, 617914381, 21, 8, 12961481396815, 46663999771398⟩,
  ⟨615457455, 616441400, 29, 11, 17860571099491, 75481932810029⟩,
  ⟨614636297, 615457455, 37, 14, 22759613353482, 108579370587159⟩,
  ⟨610367938, 614636297, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨609749844, 610367938, 43, 16, 26229754097208, 134335664731593⟩,
  ⟨609071213, 609749844, 35, 13, 21330729007701, 98516403195123⟩,
  ⟨607918759, 609071213, 27, 10, 16431676725154, 66607452404305⟩,
  ⟨606091527, 607918759, 19, 7, 11532562594670, 39164152296343⟩,
  ⟨605142283, 606091527, 30, 11, 18165902124584, 77425756057742⟩,
  ⟨604470525, 605142283, 41, 15, 24799193535274, 123496979818106⟩,
  ⟨601416767, 604470525, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨600546199, 601416767, 36, 13, 21633307652783, 100620017797170⟩,
  ⟨599478940, 600546199, 25, 9, 15000000000000, 58094750193111⟩,
  ⟨598740817, 599478940, 39, 14, 23366642891095, 112952144816016⟩,
  ⟨596284794, 598740817, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨595119036, 596284794, 31, 11, 18466185312619, 79353444736843⟩,
  ⟨593171014, 595119036, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨592348878, 593171014, 37, 13, 21931712199461, 102709072471427⟩,
  ⟨590936840, 592348878, 20, 7, 11832159566199, 40700151587775⟩,
  ⟨590326053, 590936840, 43, 15, 25396850198400, 127988157178577⟩,
  ⟨589015089, 590326053, 23, 8, 13564659966250, 49958957493027⟩,
  ⟨587753814, 589015089, 26, 9, 15297058540778, 59829020538047⟩,
  ⟨586738694, 587753814, 29, 10, 17029386365926, 70274618790276⟩,
  ⟨585904072, 586738694, 32, 11, 18761663039293, 81265647046162⟩,
  ⟨585205736, 585904072, 35, 12, 20493901531919, 92776282763463⟩,
  ⟨584612822, 585205736, 38, 13, 22226110770892, 104784057569942⟩,
  ⟨583874208, 584612822, 41, 14, 23958297101421, 117269188349779⟩,
  ⟨583095189, 583874208, 47, 16, 27422618401604, 143602956230038⟩,
  ⟨571771875, 583095189, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨571040241, 571771875, 49, 16, 28000000000000, 148162073419617⟩,
  ⟨570351825, 571040241, 43, 14, 24535688292770, 121533881499143⟩,
  ⟨569802882, 570351825, 40, 13, 22803508501982, 108893638110915⟩,
  ⟨569160489, 569802882, 37, 12, 21071307505705, 96724663517291⟩,
  ⟨568398560, 569160489, 34, 11, 19339079605813, 85045962705905⟩,
  ⟨567480307, 568398560, 31, 10, 17606816861659, 73879044573642⟩,
  ⟨566352114, 567480307, 28, 9, 15874507866387, 63248525534826⟩,
  ⟨564932683, 566352114, 25, 8, 14142135623730, 53182958969449⟩,
  ⟨563436170, 564932683, 22, 7, 12409673645990, 43716012415161⟩,
  ⟨562731434, 563436170, 41, 13, 23086792761230, 110929078882571⟩,
  ⟨561083608, 562731434, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨560112034, 561083608, 35, 11, 19621416870348, 86915162630488⟩,
  ⟨558099821, 560112034, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨557504090, 558099821, 45, 14, 25099800796022, 125749252488808⟩,
  ⟨556649939, 557504090, 29, 9, 16155494421403, 64935229606018⟩,
  ⟨555959449, 556649939, 42, 13, 23366642891095, 112952144816016⟩,
  ⟨553283335, 555959449, 13, 4, 7211102550927, 19364331453687⟩,
  ⟨552506251, 553283335, 36, 11, 19899748742132, 88771056667612⟩,
  ⟨552000000, 552506251, 59, 18, 32588341473600, 186034455531667⟩
]

set_option maxRecDepth 8192 in
private lemma partMidH1_ok : FareyWide.checkPartition partMidH1 = true := by decide +kernel

def partMidH2 : List FareyWide.ChartRec := [
  ⟨985184366, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨984250984, 985184366, 33, 32, 32496153618543, 185245615929722⟩,
  ⟨983192080, 984250984, 31, 30, 30495901363953, 168407803466695⟩,
  ⟨981980506, 983192080, 29, 28, 28495613697550, 152113241772077⟩,
  ⟨980950636, 981980506, 27, 26, 26495282598983, 136380674527172⟩,
  ⟨980196059, 980950636, 26, 25, 25495097567963, 128731555646533⟩,
  ⟨979379229, 980196059, 25, 24, 24494897427831, 121230930280597⟩,
  ⟨978492110, 979379229, 24, 23, 23494680248941, 113881796163459⟩,
  ⟨977525220, 978492110, 23, 22, 22494443758403, 106687340119399⟩,
  ⟨976467292, 977525220, 22, 21, 21494185260204, 99650958802284⟩,
  ⟨975304830, 976467292, 21, 20, 20493901531919, 92776282763463⟩,
  ⟨974021534, 975304830, 20, 19, 19493588689617, 86067204567447⟩,
  ⟨972597525, 974021534, 19, 18, 18493242008906, 79527911874046⟩,
  ⟨971008312, 972597525, 18, 17, 17492855684535, 73162926673746⟩,
  ⟨969223369, 971008312, 17, 16, 16492422502470, 66977152228741⟩,
  ⟨967204152, 969223369, 16, 15, 15491933384829, 60975929778553⟩,
  ⟨965307299, 967204152, 15, 14, 14491376746189, 55165107782907⟩,
  ⟨964485644, 965307299, 29, 27, 27982137159266, 148020314131897⟩,
  ⟨962719725, 964485644, 14, 13, 13490737563232, 49551127499868⟩,
  ⟨961769203, 962719725, 27, 25, 25980762113533, 132427393037222⟩,
  ⟨959714870, 961769203, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨958602587, 959714870, 25, 23, 23979157616563, 117422381297281⟩,
  ⟨956182887, 958602587, 12, 11, 11489125293076, 38943093594192⟩,
  ⟨954863711, 956182887, 23, 21, 21977260975835, 103029204846629⟩,
  ⟨951971638, 954863711, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨950381927, 951971638, 21, 19, 19974984355438, 89274961539167⟩,
  ⟨947330933, 950381927, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨946484724, 947330933, 29, 26, 27459060435491, 143889303175604⟩,
  ⟨945313187, 946484724, 19, 17, 17972200755611, 76190687384105⟩,
  ⟨944400282, 945313187, 28, 25, 26457513110645, 136089158926977⟩,
  ⟨941123948, 944400282, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨940064322, 941123948, 26, 23, 24454038521274, 120927726496955⟩,
  ⟨938590635, 940064322, 17, 15, 15968719422671, 63812408297925⟩,
  ⟨937436867, 938590635, 25, 22, 23452078799117, 113572194394202⟩,
  ⟨933699562, 937436867, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨932936424, 933699562, 31, 27, 28930952282978, 155612361529710⟩,
  ⟨931891116, 932936424, 23, 20, 21447610589527, 99327241334804⟩,
  ⟨929981110, 931891116, 15, 13, 13964240043768, 52182629375443⟩,
  ⟨928840728, 929981110, 22, 19, 20445048300260, 92444741275580⟩,
  ⟨927960727, 928840728, 29, 25, 26925824035672, 139718368247924⟩,
  ⟨923548145, 927960727, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨922531208, 923548145, 27, 23, 24919871588754, 124399518715372⟩,
  ⟨921132373, 922531208, 20, 17, 18439088914585, 79178849644075⟩,
  ⟨918558654, 921132373, 13, 11, 11958260743101, 41352524545225⟩,
  ⟨917010955, 918558654, 19, 16, 17435595774162, 72803991067423⟩,
  ⟨916125381, 917010955, 25, 21, 22912878474779, 109677988672564⟩,
  ⟨915334823, 916125381, 31, 26, 28390139133156, 151269468635691⟩,
  ⟨910258990, 915334823, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨909353109, 910258990, 29, 24, 26381811916545, 135505502079863⟩,
  ⟨908295106, 909353109, 23, 19, 20904544960366, 95578690866114⟩,
  ⟨906764701, 908295106, 17, 14, 15427248620541, 60594431853833⟩,
  ⟨905821627, 906764701, 28, 23, 25377155080899, 127839304879598⟩,
  ⟨903210647, 905821627, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨902193709, 903210647, 27, 22, 24372115213907, 120320557001126⟩,
  ⟨900450338, 902193709, 16, 13, 14422205101855, 54770600336184⟩,
  ⟨899172196, 900450338, 21, 17, 18894443627691, 82129875046086⟩,
  ⟨898341552, 899172196, 26, 21, 23366642891095, 112952144816016⟩,
  ⟨897527468, 898341552, 31, 25, 27838821814150, 146884604046735⟩,
  ⟨891132789, 897527468, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨890198197, 891132789, 29, 23, 25826343140289, 131248508085133⟩,
  ⟨889211828, 890198197, 24, 19, 21354156504062, 98678748298975⟩,
  ⟨887625365, 889211828, 19, 15, 16881943016134, 69363922608213⟩,
  ⟨885315641, 887625365, 14, 11, 12409673645990, 43716012415161⟩,
  ⟨884204830, 885315641, 23, 18, 20346989949375, 91780465454483⟩,
  ⟨883452209, 884204830, 32, 25, 28284271247461, 150424123723455⟩,
  ⟨880340843, 883452209, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨879536756, 880340843, 31, 24, 27276363393971, 142455657539863⟩,
  ⟨878310066, 879536756, 22, 17, 19339079605813, 85045962705905⟩,
  ⟨876037591, 878310066, 13, 10, 11401754250991, 38499714968151⟩,
  ⟨875189949, 876037591, 30, 23, 26267851073127, 134628441424752⟩,
  ⟨873589088, 875189949, 17, 13, 14866068747318, 57318419318377⟩,
  ⟨872278376, 873589088, 21, 16, 18330302779823, 78479180258337⟩,
  ⟨871354841, 872278376, 25, 19, 21794494717703, 101746670662528⟩,
  ⟨870669005, 871354841, 29, 22, 25258661880630, 126944973432751⟩,
  ⟨869917672, 870669005, 33, 25, 28722813232690, 153936093613451⟩,
  ⟨861891607, 869917672, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨861033861, 861891607, 31, 23, 26702059845637, 137980319864607⟩,
  ⟨860232527, 861033861, 27, 20, 23237900077244, 112019935911926⟩,
  ⟨859124693, 860232527, 23, 17, 19773719933285, 87929087871503⟩,
  ⟨857492926, 859124693, 19, 14, 16309506430300, 65865990544892⟩,
  ⟨855398923, 857492926, 15, 11, 12845232578665, 46037629994166⟩,
  ⟨854242196, 855398923, 26, 19, 22226110770892, 104784057569942⟩,
  ⟨851469318, 854242196, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨850531749, 851469318, 29, 21, 24677925358506, 122592236880359⟩,
  ⟨849076105, 850531749, 18, 13, 15297058540778, 59829020538047⟩,
  ⟨848114524, 849076105, 25, 18, 21213203435596, 97703334364894⟩,
  ⟨847318546, 848114524, 32, 23, 27129319932501, 141305270497320⟩,
  ⟨842927230, 847318546, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨842075358, 842927230, 31, 22, 26115129714401, 133456054434490⟩,
  ⟨841021446, 842075358, 24, 17, 20199009876724, 90781033424958⟩,
  ⟨839372060, 841021446, 17, 12, 14282856857085, 53978725428130⟩,
  ⟨838273644, 839372060, 27, 19, 22649503305812, 107792370768443⟩,
  ⟨835269070, 838273644, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨834522960, 835269070, 33, 23, 27549954627911, 144604341437541⟩,
  ⟨833333333, 834522960, 23, 16, 19183326093250, 84020616531398⟩,
  ⟨830948970, 833333333, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨829993307, 830948970, 29, 20, 24083189157584, 118187350048129⟩,
  ⟨828078671, 829993307, 16, 11, 13266499161421, 48320842836297⟩,
  ⟨826393871, 828078671, 19, 13, 15716233645501, 62304973400515⟩,
  ⟨825136997, 826393871, 22, 15, 18165902124584, 77425756057742⟩,
  ⟨824163384, 825136997, 25, 17, 20615528128088, 93603415826760⟩,
  ⟨823386970, 824163384, 28, 19, 23065125189341, 110772950672669⟩,
  ⟨822478321, 823386970, 31, 21, 25514701644346, 128880063510495⟩,
  ⟨821583836, 822478321, 37, 25, 30413812651491, 167728282357595⟩,
  ⟨811502671, 821583836, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨810643483, 811502671, 38, 25, 30822070014844, 171116821248241⟩,
  ⟨809776330, 810643483, 32, 21, 25922962793631, 131985722702572⟩,
  ⟨809039835, 809776330, 29, 19, 23473389188611, 113727030397019⟩,
  ⟨808122036, 809039835, 26, 17, 21023796041628, 96397706665666⟩,
  ⟨806946585, 808122036, 23, 15, 18574175621006, 80050550212021⟩,
  ⟨805387266, 806946585, 20, 13, 16124515496597, 64748544610016⟩,
  ⟨803637563, 805387266, 17, 11, 13674794331177, 50568631976059⟩,
  ⟨802772972, 803637563, 31, 20, 24899799195977, 124249247488691⟩,
  ⟨800640769, 802772972, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨799590059, 800640769, 25, 16, 20000000000000, 89442719099991⟩,
  ⟨798935462, 799590059, 36, 23, 28774989139876, 154355728781984⟩,
  ⟨796333059, 798935462, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨795394909, 796333059, 30, 19, 23874672772626, 116655747738365⟩,
  ⟨793999233, 795394909, 19, 12, 15099668870541, 58674734788352⟩,
  ⟨793115539, 793999233, 27, 17, 21424285285628, 99165250698536⟩,
  ⟨792405816, 793115539, 35, 22, 27748873851023, 146173297374342⟩,
  ⟨788810638, 792405816, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨788170109, 788810638, 37, 23, 29171904291629, 157560434602652⟩,
  ⟨787400787, 788170109, 29, 18, 22847319317591, 109207603598755⟩,
  ⟨786245393, 787400787, 21, 13, 16522711641858, 67161747135012⟩,
  ⟨785507019, 786245393, 34, 21, 26720778431774, 138125435022978⟩,
  ⟨783349452, 785507019, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨782460796, 783349452, 31, 19, 24269322199023, 119560155466713⟩,
  ⟨780868809, 782460796, 18, 11, 14071247279470, 52783586097717⟩,
  ⟨779642955, 780868809, 23, 14, 17944358444926, 76013705469910⟩,
  ⟨778817936, 779642955, 28, 17, 21817424229271, 101907281060448⟩,
  ⟨778224777, 778817936, 33, 20, 25690465157330, 130214081434528⟩,
  ⟨777593186, 778224777, 38, 23, 29563490998188, 160743557047917⟩,
  ⟨771516750, 777593186, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨770845574, 771516750, 37, 22, 28530685235374, 152394152714579⟩,
  ⟨770207984, 770845574, 32, 19, 24657656011875, 122441230209519⟩,
  ⟨769309258, 770207984, 27, 16, 20784609690826, 94757328932579⟩,
  ⟨767947648, 769309258, 22, 13, 16911534525287, 69546379303543⟩,
  ⟨766130878, 767947648, 17, 10, 13038404810405, 47080025677232⟩,
  ⟨765092056, 766130878, 29, 17, 22203603311174, 104624932173975⟩,
  ⟨762492852, 765092056, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨761577311, 762492852, 31, 18, 23622023622035, 114808924657866⟩,
  ⟨760116950, 761577311, 19, 11, 14456832294800, 54967972034753⟩,
  ⟨759125277, 760116950, 26, 15, 19748417658131, 87760371960647⟩,
  ⟨758287544, 759125277, 33, 19, 25039968051097, 125299880159712⟩,
  ⟨753778361, 758287544, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨753103034, 753778361, 37, 21, 27874719729532, 147168805219879⟩,
  ⟨752354794, 753103034, 30, 17, 22583179581272, 107319250772864⟩,
  ⟨751067616, 752354794, 23, 13, 17291616465790, 71904056375641⟩,
  ⟨748983050, 751067616, 16, 9, 12000000000000, 41569219381653⟩,
  ⟨747878355, 748983050, 25, 14, 18708286933869, 80919098035348⟩,
  ⟨747087368, 747878355, 34, 19, 25416530054277, 128136951794021⟩,
  ⟨743768438, 747087368, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨743127718, 743768438, 38, 21, 28248893783651, 150141990260398⟩,
  ⟨742307489, 743127718, 29, 16, 21540659228538, 99974326114466⟩,
  ⟨740958574, 742307489, 20, 11, 14832396974191, 57123789565487⟩,
  ⟨740012870, 740958574, 31, 17, 22956480566497, 109991205369085⟩,
  ⟨737209781, 740012870, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨736459694, 737209781, 35, 19, 25787593916455, 130953235754000⟩,
  ⟨735515878, 736459694, 24, 13, 17663521732655, 74236236304035⟩,
  ⟨734846923, 735515878, 37, 20, 27202941017470, 141880852664933⟩,
  ⟨732519874, 734846923, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨731357451, 732519874, 28, 15, 20493901531919, 92776282763463⟩,
  ⟨729324957, 731357451, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨728431359, 729324957, 32, 17, 23323807579381, 112641694426102⟩,
  ⟨726843784, 728431359, 17, 9, 12369316876852, 43502936477420⟩,
  ⟨726135474, 726843784, 36, 19, 26153393661244, 133749472014998⟩,
  ⟨724568837, 726135474, 19, 10, 13784048752090, 51175866020001⟩,
  ⟨722998805, 724568837, 21, 11, 15198684153570, 59252814612259⟩,
  ⟨721687836, 722998805, 23, 12, 16613247725836, 67714521133437⟩,
  ⟨720576692, 721687836, 25, 13, 18027756377319, 76544240950113⟩,
  ⟨719622917, 720576692, 27, 14, 19442222095223, 85727241597957⟩,
  ⟨718795288, 719622917, 29, 15, 20856653614614, 95250429512717⟩,
  ⟨718070331, 718795288, 31, 16, 22271057451320, 105102067038925⟩,
  ⟨717430054, 718070331, 33, 17, 23685438564654, 115271553449977⟩,
  ⟨716860439, 717430054, 35, 18, 25099800796022, 125749252488808⟩,
  ⟨716114874, 716860439, 37, 19, 26514147167125, 136526354446639⟩,
  ⟨715281698, 716114874, 41, 21, 29342801502242, 158947010331842⟩,
  ⟨714589601, 715281698, 45, 23, 32171415884290, 182475794121414⟩,
  ⟨699543924, 714589601, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨698836242, 699543924, 45, 22, 31464265445104, 176492557323682⟩,
  ⟨697982440, 698836242, 41, 20, 28635642126552, 153235852670885⟩,
  ⟨697216689, 697982440, 37, 18, 25806975801127, 131100899629068⟩,
  ⟨696630546, 697216689, 35, 17, 24392621835300, 120472444949059⟩,
  ⟨695970545, 696630546, 33, 16, 22978250586152, 110147702243343⟩,
  ⟨695221787, 695970545, 31, 15, 21563858652847, 100135879052286⟩,
  ⟨694365075, 695221787, 29, 14, 20149441679609, 90447074700742⟩,
  ⟨693375245, 694365075, 27, 13, 18734993995195, 81092434248291⟩,
  ⟨692218655, 693375245, 25, 12, 17320508075688, 72084342424042⟩,
  ⟨690849280, 692218655, 23, 11, 15905973720586, 63436671975352⟩,
  ⟨689499700, 690849280, 21, 10, 14491376746189, 55165107782907⟩,
  ⟨688894964, 689499700, 40, 19, 27568097504180, 144747207583349⟩,
  ⟨687551651, 688894964, 19, 9, 13076696830622, 47287579320962⟩,
  ⟨686802820, 687551651, 36, 17, 24738633753705, 123044885538847⟩,
  ⟨685118789, 686802820, 17, 8, 11661903789690, 39824852986519⟩,
  ⟨684167455, 685118789, 32, 15, 21908902300206, 102548881535096⟩,
  ⟨681994339, 684167455, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨681005225, 681994339, 28, 13, 19078784028338, 83334730972838⟩,
  ⟨680413817, 681005225, 41, 19, 27910571473905, 147452823567989⟩,
  ⟨678232998, 680413817, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨677507486, 678232998, 37, 17, 25079872407968, 125599521275411⟩,
  ⟨676481425, 677507486, 24, 11, 16248076809271, 65494215604492⟩,
  ⟨675663925, 676481425, 35, 16, 23664319132398, 115117412732145⟩,
  ⟨672926585, 675663925, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨672350202, 672926585, 42, 19, 28248893783651, 150141990260398⟩,
  ⟨671550737, 672350202, 31, 14, 20832666655999, 95086157397929⟩,
  ⟨670059394, 671550737, 20, 9, 13416407864998, 49142175528763⟩,
  ⟨669149605, 670059394, 29, 13, 19416487838947, 85557091554606⟩,
  ⟨668437365, 669149605, 38, 17, 25416530054277, 128136951794021⟩,
  ⟨665062172, 668437365, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨664498639, 665062172, 43, 19, 28583211855912, 152815195861801⟩,
  ⟨663835798, 664498639, 34, 15, 22583179581272, 107319250772864⟩,
  ⟨662867965, 663835798, 25, 11, 16583123951776, 67530430820028⟩,
  ⟨662266179, 662867965, 41, 18, 27166155414412, 141593159071461⟩,
  ⟨660578259, 662266179, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨659912018, 660578259, 39, 17, 25748786379167, 130657741329735⟩,
  ⟨658758123, 659912018, 23, 10, 15165750888103, 59060331054471⟩,
  ⟨657902592, 658758123, 30, 13, 19748417658131, 87760371960647⟩,
  ⟨657342198, 657902592, 37, 16, 24331050121192, 120016589152275⟩,
  ⟨656789577, 657342198, 44, 19, 28913664589601, 155472903095385⟩,
  ⟨652328073, 656789577, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨651657528, 652328073, 40, 17, 26076809620810, 133162421659232⟩,
  ⟨650944555, 651657528, 33, 14, 21494185260204, 99650958802284⟩,
  ⟨649786290, 650944555, 26, 11, 16911534525287, 69546379303543⟩,
  ⟨648074070, 649786290, 19, 8, 12328828005937, 43289512088987⟩,
  ⟨647239460, 648074070, 31, 13, 20074859899884, 89945364192122⟩,
  ⟨646669791, 647239460, 43, 18, 27820855486487, 146742434716550⟩,
  ⟨644278154, 646669791, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨643650304, 644278154, 41, 17, 26400757564888, 135651494730898⟩,
  ⟨642684587, 643650304, 29, 12, 18654758106177, 80572053597694⟩,
  ⟨640869944, 642684587, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨640184400, 640869944, 39, 16, 24979991993593, 124849969979981⟩,
  ⟨638876565, 640184400, 22, 9, 14071247279470, 52783586097717⟩,
  ⟨637792804, 638876565, 27, 11, 17233687939614, 71543031233414⟩,
  ⟨637022057, 637792804, 32, 13, 20396078054371, 92112802967982⟩,
  ⟨636445827, 637022057, 37, 15, 23558437978779, 114345673631417⟩,
  ⟨635810757, 636445827, 42, 17, 26720778431774, 138125435022978⟩,
  ⟨635223403, 635810757, 52, 21, 33045423283716, 189962107342013⟩,
  ⟨629465182, 635223403, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨628767713, 629465182, 48, 19, 30199337741082, 165957211412664⟩,
  ⟨627985826, 628767713, 38, 15, 23874672772626, 116655747738365⟩,
  ⟨627250048, 627985826, 33, 13, 20712315177207, 94263371523737⟩,
  ⟨626224291, 627250048, 28, 11, 17549928774784, 73521276258193⟩,
  ⟨625000000, 626224291, 23, 9, 14387494569938, 54572991268366⟩,
  ⟨624364083, 625000000, 41, 16, 25612496949731, 129621749714404⟩,
  ⟨622699849, 624364083, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨621825270, 622699849, 31, 12, 19287301521985, 84704640759398⟩,
  ⟨621260744, 621825270, 44, 17, 27349588662354, 143029690342394⟩,
  ⟨619139187, 621260744, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨618640485, 619139187, 47, 18, 29086079144497, 156865620695693⟩,
  ⟨617914381, 618640485, 34, 13, 21023796041628, 96397706665666⟩,
  ⟨616441400, 617914381, 21, 8, 12961481396815, 46663999771398⟩,
  ⟨615457455, 616441400, 29, 11, 17860571099491, 75481932810029⟩,
  ⟨614856715, 615457455, 37, 14, 22759613353482, 108579370587159⟩,
  ⟨614295117, 614856715, 45, 17, 27658633371878, 145460835036401⟩,
  ⟨610367938, 614295117, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨609749844, 610367938, 43, 16, 26229754097208, 134335664731593⟩,
  ⟨609071213, 609749844, 35, 13, 21330729007701, 98516403195123⟩,
  ⟨608163641, 609071213, 27, 10, 16431676725154, 66607452404305⟩,
  ⟨607643620, 608163641, 46, 17, 27964262908219, 147878509575351⟩,
  ⟨606091527, 607643620, 19, 7, 11532562594670, 39164152296343⟩,
  ⟨605142283, 606091527, 30, 11, 18165902124584, 77425756057742⟩,
  ⟨604470525, 605142283, 41, 15, 24799193535274, 123496979818106⟩,
  ⟨601721668, 604470525, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨601203612, 601721668, 47, 17, 28266588050205, 150283079061196⟩,
  ⟨600546199, 601203612, 36, 13, 21633307652783, 100620017797170⟩,
  ⟨599478940, 600546199, 25, 9, 15000000000000, 58094750193111⟩,
  ⟨598740817, 599478940, 39, 14, 23366642891095, 112952144816016⟩,
  ⟨596600539, 598740817, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨596039561, 596600539, 45, 16, 26832815729997, 138995062234592⟩,
  ⟨595340558, 596039561, 31, 11, 18466185312619, 79353444736843⟩,
  ⟨594849690, 595340558, 48, 17, 28565713714171, 152674891160150⟩,
  ⟨593171014, 594849690, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨592348878, 593171014, 37, 13, 21931712199461, 102709072471427⟩,
  ⟨590936840, 592348878, 20, 7, 11832159566199, 40700151587775⟩,
  ⟨590326053, 590936840, 43, 15, 25396850198400, 127988157178577⟩,
  ⟨589255651, 590326053, 23, 8, 13564659966250, 49958957493027⟩,
  ⟨588784058, 589255651, 49, 17, 28861739379323, 155054277280494⟩,
  ⟨587753814, 588784058, 26, 9, 15297058540778, 59829020538047⟩,
  ⟨586738694, 587753814, 29, 10, 17029386365926, 70274618790276⟩,
  ⟨585904072, 586738694, 32, 11, 18761663039293, 81265647046162⟩,
  ⟨585205736, 585904072, 35, 12, 20493901531919, 92776282763463⟩,
  ⟨584612822, 585205736, 38, 13, 22226110770892, 104784057569942⟩,
  ⟨584103134, 584612822, 41, 14, 23958297101421, 117269188349779⟩,
  ⟨583660296, 584103134, 44, 15, 25690465157330, 130214081434528⟩,
  ⟨583095189, 583660296, 47, 16, 27422618401604, 143602956230038⟩,
  ⟨582482373, 583095189, 53, 18, 30886890422961, 171656906250534⟩,
  ⟨572351471, 582482373, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨571771875, 572351471, 55, 18, 31464265445104, 176492557323682⟩,
  ⟨571240571, 571771875, 49, 16, 28000000000000, 148162073419617⟩,
  ⟨570826328, 571240571, 46, 15, 26267851073127, 134628441424752⟩,
  ⟨570351825, 570826328, 43, 14, 24535688292770, 121533881499143⟩,
  ⟨569802882, 570351825, 40, 13, 22803508501982, 108893638110915⟩,
  ⟨569160489, 569802882, 37, 12, 21071307505705, 96724663517291⟩,
  ⟨568398560, 569160489, 34, 11, 19339079605813, 85045962705905⟩,
  ⟨567480307, 568398560, 31, 10, 17606816861659, 73879044573642⟩,
  ⟨566352114, 567480307, 28, 9, 15874507866387, 63248525534826⟩,
  ⟨565194165, 566352114, 25, 8, 14142135623730, 53182958969449⟩,
  ⟨564659703, 565194165, 47, 15, 26551836094703, 136817558985555⟩,
  ⟨563436170, 564659703, 22, 7, 12409673645990, 43716012415161⟩,
  ⟨562731434, 563436170, 41, 13, 23086792761230, 110929078882571⟩,
  ⟨561083608, 562731434, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨560315526, 561083608, 35, 11, 19621416870348, 86915162630488⟩,
  ⟨559850726, 560315526, 51, 16, 28565713714171, 152674891160150⟩,
  ⟨558099821, 559850726, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨557504090, 558099821, 45, 14, 25099800796022, 125749252488808⟩,
  ⟨556649939, 557504090, 29, 9, 16155494421403, 64935229606018⟩,
  ⟨555959449, 556649939, 42, 13, 23366642891095, 112952144816016⟩,
  ⟨553580719, 555959449, 13, 4, 7211102550927, 19364331453687⟩,
  ⟨553066319, 553580719, 49, 15, 27110883423451, 141161252885617⟩,
  ⟨552506251, 553066319, 36, 11, 19899748742132, 88771056667612⟩,
  ⟨552000000, 552506251, 59, 18, 32588341473600, 186034455531667⟩
]

set_option maxRecDepth 8192 in
private lemma partMidH2_ok : FareyWide.checkPartition partMidH2 = true := by decide +kernel

def partMidH3 : List FareyWide.ChartRec := [
  ⟨984731928, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨983738754, 984731928, 32, 31, 31496031496047, 176759902817575⟩,
  ⟨982607369, 983738754, 30, 29, 29495762407505, 160191489457241⟩,
  ⟨981649817, 982607369, 28, 27, 27495454169735, 144175460298622⟩,
  ⟨980950636, 981649817, 27, 26, 26495282598983, 136380674527172⟩,
  ⟨980196059, 980950636, 26, 25, 25495097567963, 128731555646533⟩,
  ⟨979379229, 980196059, 25, 24, 24494897427831, 121230930280597⟩,
  ⟨978492110, 979379229, 24, 23, 23494680248941, 113881796163459⟩,
  ⟨977525220, 978492110, 23, 22, 22494443758403, 106687340119399⟩,
  ⟨976467292, 977525220, 22, 21, 21494185260204, 99650958802284⟩,
  ⟨975304830, 976467292, 21, 20, 20493901531919, 92776282763463⟩,
  ⟨974021534, 975304830, 20, 19, 19493588689617, 86067204567447⟩,
  ⟨972597525, 974021534, 19, 18, 18493242008906, 79527911874046⟩,
  ⟨971008312, 972597525, 18, 17, 17492855684535, 73162926673746⟩,
  ⟨969223369, 971008312, 17, 16, 16492422502470, 66977152228741⟩,
  ⟨967558894, 969223369, 16, 15, 15491933384829, 60975929778553⟩,
  ⟨966841563, 967558894, 31, 29, 29983328701129, 164179817585218⟩,
  ⟨965307299, 966841563, 15, 14, 14491376746189, 55165107782907⟩,
  ⟨964485644, 965307299, 29, 27, 27982137159266, 148020314131897⟩,
  ⟨962719725, 964485644, 14, 13, 13490737563232, 49551127499868⟩,
  ⟨961769203, 962719725, 27, 25, 25980762113533, 132427393037222⟩,
  ⟨959714870, 961769203, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨958602587, 959714870, 25, 23, 23979157616563, 117422381297281⟩,
  ⟨956182887, 958602587, 12, 11, 11489125293076, 38943093594192⟩,
  ⟨954863711, 956182887, 23, 21, 21977260975835, 103029204846629⟩,
  ⟨952353266, 954863711, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨951661903, 952353266, 32, 29, 30463092423455, 168136104894120⟩,
  ⟨950708238, 951661903, 21, 19, 19974984355438, 89274961539167⟩,
  ⟨949967907, 950708238, 31, 28, 29461839725312, 159915217792339⟩,
  ⟨947330933, 949967907, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨946484724, 947330933, 29, 26, 27459060435491, 143889303175604⟩,
  ⟨945313187, 946484724, 19, 17, 17972200755611, 76190687384105⟩,
  ⟨944400282, 945313187, 28, 25, 26457513110645, 136089158926977⟩,
  ⟨941123948, 944400282, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨940064322, 941123948, 26, 23, 24454038521274, 120927726496955⟩,
  ⟨938590635, 940064322, 17, 15, 15968719422671, 63812408297925⟩,
  ⟨937715492, 938590635, 25, 22, 23452078799117, 113572194394202⟩,
  ⟨937042571, 937715492, 33, 29, 30935416596516, 172061598513049⟩,
  ⟨933699562, 937042571, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨932936424, 933699562, 31, 27, 28930952282978, 155612361529710⟩,
  ⟨931891116, 932936424, 23, 20, 21447610589527, 99327241334804⟩,
  ⟨929981110, 931891116, 15, 13, 13964240043768, 52182629375443⟩,
  ⟨928840728, 929981110, 22, 19, 20445048300260, 92444741275580⟩,
  ⟨927960727, 928840728, 29, 25, 26925824035672, 139718368247924⟩,
  ⟨923548145, 927960727, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨922531208, 923548145, 27, 23, 24919871588754, 124399518715372⟩,
  ⟨921442675, 922531208, 20, 17, 18439088914585, 79178849644075⟩,
  ⟨920774721, 921442675, 33, 28, 30397368307141, 167592268066872⟩,
  ⟨918936583, 920774721, 13, 11, 11958260743101, 41352524545225⟩,
  ⟨918225057, 918936583, 32, 27, 29393876913398, 159362196436846⟩,
  ⟨917010955, 918225057, 19, 16, 17435595774162, 72803991067423⟩,
  ⟨916125381, 917010955, 25, 21, 22912878474779, 109677988672564⟩,
  ⟨915334823, 916125381, 31, 26, 28390139133156, 151269468635691⟩,
  ⟨910258990, 915334823, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨909353109, 910258990, 29, 24, 26381811916545, 135505502079863⟩,
  ⟨908295106, 909353109, 23, 19, 20904544960366, 95578690866114⟩,
  ⟨906764701, 908295106, 17, 14, 15427248620541, 60594431853833⟩,
  ⟨905821627, 906764701, 28, 23, 25377155080899, 127839304879598⟩,
  ⟨903210647, 905821627, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨902193709, 903210647, 27, 22, 24372115213907, 120320557001126⟩,
  ⟨900450338, 902193709, 16, 13, 14422205101855, 54770600336184⟩,
  ⟨899172196, 900450338, 21, 17, 18894443627691, 82129875046086⟩,
  ⟨898341552, 899172196, 26, 21, 23366642891095, 112952144816016⟩,
  ⟨897527468, 898341552, 31, 25, 27838821814150, 146884604046735⟩,
  ⟨891555828, 897527468, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨890870806, 891555828, 34, 27, 30298514815086, 166775407660269⟩,
  ⟨890198197, 890870806, 29, 23, 25826343140289, 131248508085133⟩,
  ⟨889211828, 890198197, 24, 19, 21354156504062, 98678748298975⟩,
  ⟨887953568, 889211828, 19, 15, 16881943016134, 69363922608213⟩,
  ⟨887262105, 887953568, 33, 26, 29291637031753, 158531462408080⟩,
  ⟨885315641, 887262105, 14, 11, 12409673645990, 43716012415161⟩,
  ⟨884204830, 885315641, 23, 18, 20346989949375, 91780465454483⟩,
  ⟨883452209, 884204830, 32, 25, 28284271247461, 150424123723455⟩,
  ⟨880340843, 883452209, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨879536756, 880340843, 31, 24, 27276363393971, 142455657539863⟩,
  ⟨878595370, 879536756, 22, 17, 19339079605813, 85045962705905⟩,
  ⟨877971146, 878595370, 35, 27, 30740852297878, 170440914751990⟩,
  ⟨876037591, 877971146, 13, 10, 11401754250991, 38499714968151⟩,
  ⟨875189949, 876037591, 30, 23, 26267851073127, 134628441424752⟩,
  ⟨873589088, 875189949, 17, 13, 14866068747318, 57318419318377⟩,
  ⟨872278376, 873589088, 21, 16, 18330302779823, 78479180258337⟩,
  ⟨871354841, 872278376, 25, 19, 21794494717703, 101746670662528⟩,
  ⟨870669005, 871354841, 29, 22, 25258661880630, 126944973432751⟩,
  ⟨869917672, 870669005, 33, 25, 28722813232690, 153936093613451⟩,
  ⟨862316499, 869917672, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨861640437, 862316499, 35, 26, 30166206257996, 165684180580938⟩,
  ⟨861033861, 861640437, 31, 23, 26702059845637, 137980319864607⟩,
  ⟨860232527, 861033861, 27, 20, 23237900077244, 112019935911926⟩,
  ⟨859124693, 860232527, 23, 17, 19773719933285, 87929087871503⟩,
  ⟨857816447, 859124693, 19, 14, 16309506430300, 65865990544892⟩,
  ⟨857142857, 857816447, 34, 25, 29154759474226, 157421553648452⟩,
  ⟨855398923, 857142857, 15, 11, 12845232578665, 46037629994166⟩,
  ⟨854242196, 855398923, 26, 19, 22226110770892, 104784057569942⟩,
  ⟨851469318, 854242196, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨850531749, 851469318, 29, 21, 24677925358506, 122592236880359⟩,
  ⟨849076105, 850531749, 18, 13, 15297058540778, 59829020538047⟩,
  ⟨848114524, 849076105, 25, 18, 21213203435596, 97703334364894⟩,
  ⟨847318546, 848114524, 32, 23, 27129319932501, 141305270497320⟩,
  ⟨842927230, 847318546, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨842075358, 842927230, 31, 22, 26115129714401, 133456054434490⟩,
  ⟨841021446, 842075358, 24, 17, 20199009876724, 90781033424958⟩,
  ⟨839372060, 841021446, 17, 12, 14282856857085, 53978725428130⟩,
  ⟨838525492, 839372060, 27, 19, 22649503305812, 107792370768443⟩,
  ⟨837930582, 838525492, 37, 26, 31016124838541, 172735381710514⟩,
  ⟨835269070, 837930582, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨834522960, 835269070, 33, 23, 27549954627911, 144604341437541⟩,
  ⟨833615771, 834522960, 23, 16, 19183326093250, 84020616531398⟩,
  ⟨832993128, 833615771, 36, 25, 30000000000000, 164316767251549⟩,
  ⟨830948970, 832993128, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨829993307, 830948970, 29, 20, 24083189157584, 118187350048129⟩,
  ⟨828416870, 829993307, 16, 11, 13266499161421, 48320842836297⟩,
  ⟨827759135, 828416870, 35, 24, 28982753492378, 156030487192722⟩,
  ⟨826393871, 827759135, 19, 13, 15716233645501, 62304973400515⟩,
  ⟨825136997, 826393871, 22, 15, 18165902124584, 77425756057742⟩,
  ⟨824163384, 825136997, 25, 17, 20615528128088, 93603415826760⟩,
  ⟨823386970, 824163384, 28, 19, 23065125189341, 110772950672669⟩,
  ⟨822753351, 823386970, 31, 21, 25514701644346, 128880063510495⟩,
  ⟨822226452, 822753351, 34, 23, 27964262908219, 147878509575351⟩,
  ⟨821583836, 822226452, 37, 25, 30413812651491, 167728282357595⟩,
  ⟨811502671, 821583836, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨810643483, 811502671, 38, 25, 30822070014844, 171116821248241⟩,
  ⟨809776330, 810643483, 32, 21, 25922962793631, 131985722702572⟩,
  ⟨809039835, 809776330, 29, 19, 23473389188611, 113727030397019⟩,
  ⟨808122036, 809039835, 26, 17, 21023796041628, 96397706665666⟩,
  ⟨806946585, 808122036, 23, 15, 18574175621006, 80050550212021⟩,
  ⟨805681579, 806946585, 20, 13, 16124515496597, 64748544610016⟩,
  ⟨805076486, 805681579, 37, 24, 29799328851502, 162670845636624⟩,
  ⟨803637563, 805076486, 17, 11, 13674794331177, 50568631976059⟩,
  ⟨802772972, 803637563, 31, 20, 24899799195977, 124249247488691⟩,
  ⟨800640769, 802772972, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨799590059, 800640769, 25, 16, 20000000000000, 89442719099991⟩,
  ⟨798935462, 799590059, 36, 23, 28774989139876, 154355728781984⟩,
  ⟨796333059, 798935462, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨795394909, 796333059, 30, 19, 23874672772626, 116655747738365⟩,
  ⟨793999233, 795394909, 19, 12, 15099668870541, 58674734788352⟩,
  ⟨793115539, 793999233, 27, 17, 21424285285628, 99165250698536⟩,
  ⟨792405816, 793115539, 35, 22, 27748873851023, 146173297374342⟩,
  ⟨788810638, 792405816, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨788170109, 788810638, 37, 23, 29171904291629, 157560434602652⟩,
  ⟨787400787, 788170109, 29, 18, 22847319317591, 109207603598755⟩,
  ⟨786245393, 787400787, 21, 13, 16522711641858, 67161747135012⟩,
  ⟨785507019, 786245393, 34, 21, 26720778431774, 138125435022978⟩,
  ⟨783349452, 785507019, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨782460796, 783349452, 31, 19, 24269322199023, 119560155466713⟩,
  ⟨780868809, 782460796, 18, 11, 14071247279470, 52783586097717⟩,
  ⟨779642955, 780868809, 23, 14, 17944358444926, 76013705469910⟩,
  ⟨778817936, 779642955, 28, 17, 21817424229271, 101907281060448⟩,
  ⟨778224777, 778817936, 33, 20, 25690465157330, 130214081434528⟩,
  ⟨777593186, 778224777, 38, 23, 29563490998188, 160743557047917⟩,
  ⟨771516750, 777593186, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨770845574, 771516750, 37, 22, 28530685235374, 152394152714579⟩,
  ⟨770207984, 770845574, 32, 19, 24657656011875, 122441230209519⟩,
  ⟨769309258, 770207984, 27, 16, 20784609690826, 94757328932579⟩,
  ⟨768221280, 769309258, 22, 13, 16911534525287, 69546379303543⟩,
  ⟨767649474, 768221280, 39, 23, 29949958263743, 163905803931948⟩,
  ⟨766130878, 767649474, 17, 10, 13038404810405, 47080025677232⟩,
  ⟨765092056, 766130878, 29, 17, 22203603311174, 104624932173975⟩,
  ⟨762492852, 765092056, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨761577311, 762492852, 31, 18, 23622023622035, 114808924657866⟩,
  ⟨760116950, 761577311, 19, 11, 14456832294800, 54967972034753⟩,
  ⟨759125277, 760116950, 26, 15, 19748417658131, 87760371960647⟩,
  ⟨758513326, 759125277, 33, 19, 25039968051097, 125299880159712⟩,
  ⟨757936729, 758513326, 40, 23, 30331501776206, 167047842350955⟩,
  ⟨753778361, 757936729, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨753103034, 753778361, 37, 21, 27874719729532, 147168805219879⟩,
  ⟨752354794, 753103034, 30, 17, 22583179581272, 107319250772864⟩,
  ⟨751342884, 752354794, 23, 13, 17291616465790, 71904056375641⟩,
  ⟨750757194, 751342884, 39, 22, 29291637031753, 158531462408080⟩,
  ⟨748983050, 750757194, 16, 9, 12000000000000, 41569219381653⟩,
  ⟨747878355, 748983050, 25, 14, 18708286933869, 80919098035348⟩,
  ⟨747087368, 747878355, 34, 19, 25416530054277, 128136951794021⟩,
  ⟨743768438, 747087368, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨743127718, 743768438, 38, 21, 28248893783651, 150141990260398⟩,
  ⟨742307489, 743127718, 29, 16, 21540659228538, 99974326114466⟩,
  ⟨740958574, 742307489, 20, 11, 14832396974191, 57123789565487⟩,
  ⟨740233210, 740958574, 31, 17, 22956480566497, 109991205369085⟩,
  ⟨739709275, 740233210, 42, 23, 31080540535840, 173273778043942⟩,
  ⟨737209781, 739709275, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨736459694, 737209781, 35, 19, 25787593916455, 130953235754000⟩,
  ⟨735515878, 736459694, 24, 13, 17663521732655, 74236236304035⟩,
  ⟨734846923, 735515878, 37, 20, 27202941017470, 141880852664933⟩,
  ⟨732828109, 734846923, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨732278556, 732828109, 41, 22, 30033314835362, 164590552528074⟩,
  ⟨731357451, 732278556, 28, 15, 20493901531919, 92776282763463⟩,
  ⟨729324957, 731357451, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨728431359, 729324957, 32, 17, 23323807579381, 112641694426102⟩,
  ⟨726843784, 728431359, 17, 9, 12369316876852, 43502936477420⟩,
  ⟨726135474, 726843784, 36, 19, 26153393661244, 133749472014998⟩,
  ⟨724861179, 726135474, 19, 10, 13784048752090, 51175866020001⟩,
  ⟨724285968, 724861179, 40, 21, 28982753492378, 156030487192722⟩,
  ⟨722998805, 724285968, 21, 11, 15198684153570, 59252814612259⟩,
  ⟨721687836, 722998805, 23, 12, 16613247725836, 67714521133437⟩,
  ⟨720576692, 721687836, 25, 13, 18027756377319, 76544240950113⟩,
  ⟨719622917, 720576692, 27, 14, 19442222095223, 85727241597957⟩,
  ⟨718795288, 719622917, 29, 15, 20856653614614, 95250429512717⟩,
  ⟨718070331, 718795288, 31, 16, 22271057451320, 105102067038925⟩,
  ⟨717430054, 718070331, 33, 17, 23685438564654, 115271553449977⟩,
  ⟨716860439, 717430054, 35, 18, 25099800796022, 125749252488808⟩,
  ⟨716350399, 716860439, 37, 19, 26514147167125, 136526354446639⟩,
  ⟨715678085, 716350399, 39, 20, 27928480087537, 147594764366082⟩,
  ⟨714920353, 715678085, 43, 22, 30757112998459, 170576167434206⟩,
  ⟨699543924, 714920353, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨698836242, 699543924, 45, 22, 31464265445104, 176492557323682⟩,
  ⟨698212002, 698836242, 41, 20, 28635642126552, 153235852670885⟩,
  ⟨697740715, 698212002, 39, 19, 27221315177632, 142024626549854⟩,
  ⟨697216689, 697740715, 37, 18, 25806975801127, 131100899629068⟩,
  ⟨696630546, 697216689, 35, 17, 24392621835300, 120472444949059⟩,
  ⟨695970545, 696630546, 33, 16, 22978250586152, 110147702243343⟩,
  ⟨695221787, 695970545, 31, 15, 21563858652847, 100135879052286⟩,
  ⟨694365075, 695221787, 29, 14, 20149441679609, 90447074700742⟩,
  ⟨693375245, 694365075, 27, 13, 18734993995195, 81092434248291⟩,
  ⟨692218655, 693375245, 25, 12, 17320508075688, 72084342424042⟩,
  ⟨691094740, 692218655, 23, 11, 15905973720586, 63436671975352⟩,
  ⟨690596175, 691094740, 44, 21, 30397368307141, 167592268066872⟩,
  ⟨689499700, 690596175, 21, 10, 14491376746189, 55165107782907⟩,
  ⟨688894964, 689499700, 40, 19, 27568097504180, 144747207583349⟩,
  ⟨687551651, 688894964, 19, 9, 13076696830622, 47287579320962⟩,
  ⟨686802820, 687551651, 36, 17, 24738633753705, 123044885538847⟩,
  ⟨685118789, 686802820, 17, 8, 11661903789690, 39824852986519⟩,
  ⟨684167455, 685118789, 32, 15, 21908902300206, 102548881535096⟩,
  ⟨682288239, 684167455, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨681754158, 682288239, 43, 20, 29325756597230, 158808534637210⟩,
  ⟨681005225, 681754158, 28, 13, 19078784028338, 83334730972838⟩,
  ⟨680413817, 681005225, 41, 19, 27910571473905, 147452823567989⟩,
  ⟨678232998, 680413817, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨677507486, 678232998, 37, 17, 25079872407968, 125599521275411⟩,
  ⟨676481425, 677507486, 24, 11, 16248076809271, 65494215604492⟩,
  ⟨675862503, 676481425, 35, 16, 23664319132398, 115117412732145⟩,
  ⟨675381634, 675862503, 46, 21, 31080540535840, 173273778043942⟩,
  ⟨672926585, 675381634, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨672350202, 672926585, 42, 19, 28248893783651, 150141990260398⟩,
  ⟨671550737, 672350202, 31, 14, 20832666655999, 95086157397929⟩,
  ⟨670059394, 671550737, 20, 9, 13416407864998, 49142175528763⟩,
  ⟨669149605, 670059394, 29, 13, 19416487838947, 85557091554606⟩,
  ⟨668437365, 669149605, 38, 17, 25416530054277, 128136951794021⟩,
  ⟨665062172, 668437365, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨664498639, 665062172, 43, 19, 28583211855912, 152815195861801⟩,
  ⟨663835798, 664498639, 34, 15, 22583179581272, 107319250772864⟩,
  ⟨662867965, 663835798, 25, 11, 16583123951776, 67530430820028⟩,
  ⟨662266179, 662867965, 41, 18, 27166155414412, 141593159071461⟩,
  ⟨660578259, 662266179, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨659912018, 660578259, 39, 17, 25748786379167, 130657741329735⟩,
  ⟨658758123, 659912018, 23, 10, 15165750888103, 59060331054471⟩,
  ⟨657902592, 658758123, 30, 13, 19748417658131, 87760371960647⟩,
  ⟨657342198, 657902592, 37, 16, 24331050121192, 120016589152275⟩,
  ⟨656789577, 657342198, 44, 19, 28913664589601, 155472903095385⟩,
  ⟨652630007, 656789577, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨652140596, 652630007, 47, 20, 30659419433511, 169764113603261⟩,
  ⟨651657528, 652140596, 40, 17, 26076809620810, 133162421659232⟩,
  ⟨650944555, 651657528, 33, 14, 21494185260204, 99650958802284⟩,
  ⟨650027085, 650944555, 26, 11, 16911534525287, 69546379303543⟩,
  ⟨649519053, 650027085, 45, 19, 29240383034426, 158115551083487⟩,
  ⟨648074070, 649519053, 19, 8, 12328828005937, 43289512088987⟩,
  ⟨647239460, 648074070, 31, 13, 20074859899884, 89945364192122⟩,
  ⟨646669791, 647239460, 43, 18, 27820855486487, 146742434716550⟩,
  ⟨644278154, 646669791, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨643650304, 644278154, 41, 17, 26400757564888, 135651494730898⟩,
  ⟨642910051, 643650304, 29, 12, 18654758106177, 80572053597694⟩,
  ⟨642416074, 642910051, 46, 19, 29563490998188, 160743557047917⟩,
  ⟨640869944, 642416074, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨640184400, 640869944, 39, 16, 24979991993593, 124849969979981⟩,
  ⟨638876565, 640184400, 22, 9, 14071247279470, 52783586097717⟩,
  ⟨637792804, 638876565, 27, 11, 17233687939614, 71543031233414⟩,
  ⟨637022057, 637792804, 32, 13, 20396078054371, 92112802967982⟩,
  ⟨636445827, 637022057, 37, 15, 23558437978779, 114345673631417⟩,
  ⟨635998728, 636445827, 42, 17, 26720778431774, 138125435022978⟩,
  ⟨635488909, 635998728, 47, 19, 29883105594967, 163357317853551⟩,
  ⟨629465182, 635488909, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨628970902, 629465182, 48, 19, 30199337741082, 165957211412664⟩,
  ⟨628539361, 628970902, 43, 17, 27037011669191, 140584691663705⟩,
  ⟨627985826, 628539361, 38, 15, 23874672772626, 116655747738365⟩,
  ⟨627250048, 627985826, 33, 13, 20712315177207, 94263371523737⟩,
  ⟨626224291, 627250048, 28, 11, 17549928774784, 73521276258193⟩,
  ⟨625000000, 626224291, 23, 9, 14387494569938, 54572991268366⟩,
  ⟨624364083, 625000000, 41, 16, 25612496949731, 129621749714404⟩,
  ⟨622944381, 624364083, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨622494980, 622944381, 49, 19, 30512292604784, 168543597965198⟩,
  ⟨621825270, 622494980, 31, 12, 19287301521985, 84704640759398⟩,
  ⟨621260744, 621825270, 44, 17, 27349588662354, 143029690342394⟩,
  ⟨619139187, 621260744, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨618640485, 619139187, 47, 18, 29086079144497, 156865620695693⟩,
  ⟨617914381, 618640485, 34, 13, 21023796041628, 96397706665666⟩,
  ⟨616441400, 617914381, 21, 8, 12961481396815, 46663999771398⟩,
  ⟨615457455, 616441400, 29, 11, 17860571099491, 75481932810029⟩,
  ⟨614856715, 615457455, 37, 14, 22759613353482, 108579370587159⟩,
  ⟨614295117, 614856715, 45, 17, 27658633371878, 145460835036401⟩,
  ⟨610640120, 614295117, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨610197038, 610640120, 51, 19, 31128764832546, 173677209566303⟩,
  ⟨609749844, 610197038, 43, 16, 26229754097208, 134335664731593⟩,
  ⟨609071213, 609749844, 35, 13, 21330729007701, 98516403195123⟩,
  ⟨608163641, 609071213, 27, 10, 16431676725154, 66607452404305⟩,
  ⟨607643620, 608163641, 46, 17, 27964262908219, 147878509575351⟩,
  ⟨606339063, 607643620, 19, 7, 11532562594670, 39164152296343⟩,
  ⟨605878377, 606339063, 49, 18, 29698484809834, 161845801929720⟩,
  ⟨605142283, 605878377, 30, 11, 18165902124584, 77425756057742⟩,
  ⟨604470525, 605142283, 41, 15, 24799193535274, 123496979818106⟩,
  ⟨601721668, 604470525, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨601203612, 601721668, 47, 17, 28266588050205, 150283079061196⟩,
  ⟨600546199, 601203612, 36, 13, 21633307652783, 100620017797170⟩,
  ⟨599478940, 600546199, 25, 9, 15000000000000, 58094750193111⟩,
  ⟨598740817, 599478940, 39, 14, 23366642891095, 112952144816016⟩,
  ⟨596600539, 598740817, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨596039561, 596600539, 45, 16, 26832815729997, 138995062234592⟩,
  ⟨595340558, 596039561, 31, 11, 18466185312619, 79353444736843⟩,
  ⟨594849690, 595340558, 48, 17, 28565713714171, 152674891160150⟩,
  ⟨593171014, 594849690, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨592348878, 593171014, 37, 13, 21931712199461, 102709072471427⟩,
  ⟨590936840, 592348878, 20, 7, 11832159566199, 40700151587775⟩,
  ⟨590326053, 590936840, 43, 15, 25396850198400, 127988157178577⟩,
  ⟨589255651, 590326053, 23, 8, 13564659966250, 49958957493027⟩,
  ⟨588784058, 589255651, 49, 17, 28861739379323, 155054277280494⟩,
  ⟨587753814, 588784058, 26, 9, 15297058540778, 59829020538047⟩,
  ⟨586738694, 587753814, 29, 10, 17029386365926, 70274618790276⟩,
  ⟨585904072, 586738694, 32, 11, 18761663039293, 81265647046162⟩,
  ⟨585205736, 585904072, 35, 12, 20493901531919, 92776282763463⟩,
  ⟨584612822, 585205736, 38, 13, 22226110770892, 104784057569942⟩,
  ⟨584103134, 584612822, 41, 14, 23958297101421, 117269188349779⟩,
  ⟨583660296, 584103134, 44, 15, 25690465157330, 130214081434528⟩,
  ⟨583095189, 583660296, 47, 16, 27422618401604, 143602956230038⟩,
  ⟨582482373, 583095189, 53, 18, 30886890422961, 171656906250534⟩,
  ⟨572351471, 582482373, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨571771875, 572351471, 55, 18, 31464265445104, 176492557323682⟩,
  ⟨571240571, 571771875, 49, 16, 28000000000000, 148162073419617⟩,
  ⟨570826328, 571240571, 46, 15, 26267851073127, 134628441424752⟩,
  ⟨570351825, 570826328, 43, 14, 24535688292770, 121533881499143⟩,
  ⟨569802882, 570351825, 40, 13, 22803508501982, 108893638110915⟩,
  ⟨569160489, 569802882, 37, 12, 21071307505705, 96724663517291⟩,
  ⟨568398560, 569160489, 34, 11, 19339079605813, 85045962705905⟩,
  ⟨567480307, 568398560, 31, 10, 17606816861659, 73879044573642⟩,
  ⟨566557724, 567480307, 28, 9, 15874507866387, 63248525534826⟩,
  ⟨566138517, 566557724, 53, 17, 30016662039607, 164453678881580⟩,
  ⟨565194165, 566138517, 25, 8, 14142135623730, 53182958969449⟩,
  ⟨564659703, 565194165, 47, 15, 26551836094703, 136817558985555⟩,
  ⟨563436170, 564659703, 22, 7, 12409673645990, 43716012415161⟩,
  ⟨562731434, 563436170, 41, 13, 23086792761230, 110929078882571⟩,
  ⟨561309623, 562731434, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨560898156, 561309623, 54, 17, 30298514815086, 166775407660269⟩,
  ⟨560315526, 560898156, 35, 11, 19621416870348, 86915162630488⟩,
  ⟨559850726, 560315526, 51, 16, 28565713714171, 152674891160150⟩,
  ⟨558099821, 559850726, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨557504090, 558099821, 45, 14, 25099800796022, 125749252488808⟩,
  ⟨556649939, 557504090, 29, 9, 16155494421403, 64935229606018⟩,
  ⟨556127998, 556649939, 42, 13, 23366642891095, 112952144816016⟩,
  ⟨555718930, 556127998, 55, 17, 30577769702841, 169086411849552⟩,
  ⟨553580719, 555718930, 13, 4, 7211102550927, 19364331453687⟩,
  ⟨553066319, 553580719, 49, 15, 27110883423451, 141161252885617⟩,
  ⟨552000000, 553066319, 36, 11, 19899748742132, 88771056667612⟩
]

set_option maxRecDepth 8192 in
private lemma partMidH3_ok : FareyWide.checkPartition partMidH3 = true := by decide +kernel

def partMidH4 : List FareyWide.ChartRec := [
  ⟨981306763, 1000000000, 1, 1, 1000000000000, 1000000000000⟩,
  ⟨980196059, 981306763, 26, 25, 25495097567963, 128731555646533⟩,
  ⟨979379229, 980196059, 25, 24, 24494897427831, 121230930280597⟩,
  ⟨978492110, 979379229, 24, 23, 23494680248941, 113881796163459⟩,
  ⟨977525220, 978492110, 23, 22, 22494443758403, 106687340119399⟩,
  ⟨976467292, 977525220, 22, 21, 21494185260204, 99650958802284⟩,
  ⟨975304830, 976467292, 21, 20, 20493901531919, 92776282763463⟩,
  ⟨974021534, 975304830, 20, 19, 19493588689617, 86067204567447⟩,
  ⟨972597525, 974021534, 19, 18, 18493242008906, 79527911874046⟩,
  ⟨971008312, 972597525, 18, 17, 17492855684535, 73162926673746⟩,
  ⟨969223369, 971008312, 17, 16, 16492422502470, 66977152228741⟩,
  ⟨967204152, 969223369, 16, 15, 15491933384829, 60975929778553⟩,
  ⟨964901281, 967204152, 15, 14, 14491376746189, 55165107782907⟩,
  ⟨962719725, 964901281, 14, 13, 13490737563232, 49551127499868⟩,
  ⟨961769203, 962719725, 27, 25, 25980762113533, 132427393037222⟩,
  ⟨959714870, 961769203, 13, 12, 12489995996796, 44141130201891⟩,
  ⟨958602587, 959714870, 25, 23, 23979157616563, 117422381297281⟩,
  ⟨956182887, 958602587, 12, 11, 11489125293076, 38943093594192⟩,
  ⟨954863711, 956182887, 23, 21, 21977260975835, 103029204846629⟩,
  ⟨951971638, 954863711, 11, 10, 10488088481701, 33966008493597⟩,
  ⟨950381927, 951971638, 21, 19, 19974984355438, 89274961539167⟩,
  ⟨946864153, 950381927, 10, 9, 9486832980505, 29220112392758⟩,
  ⟨944911183, 946864153, 19, 17, 17972200755611, 76190687384105⟩,
  ⟨941123948, 944911183, 9, 8, 8485281374238, 24717205726885⟩,
  ⟨940064322, 941123948, 26, 23, 24454038521274, 120927726496955⟩,
  ⟨938590635, 940064322, 17, 15, 15968719422671, 63812408297925⟩,
  ⟨937436867, 938590635, 25, 22, 23452078799117, 113572194394202⟩,
  ⟨933256525, 937436867, 8, 7, 7483314773547, 20471092479852⟩,
  ⟨931891116, 933256525, 23, 20, 21447610589527, 99327241334804⟩,
  ⟨929981110, 931891116, 15, 13, 13964240043768, 52182629375443⟩,
  ⟨928476691, 929981110, 22, 19, 20445048300260, 92444741275580⟩,
  ⟨923548145, 928476691, 7, 6, 6480740698407, 16498215337821⟩,
  ⟨922531208, 923548145, 27, 23, 24919871588754, 124399518715372⟩,
  ⟨921132373, 922531208, 20, 17, 18439088914585, 79178849644075⟩,
  ⟨918558654, 921132373, 13, 11, 11958260743101, 41352524545225⟩,
  ⟨917010955, 918558654, 19, 16, 17435595774162, 72803991067423⟩,
  ⟨915810940, 917010955, 25, 21, 22912878474779, 109677988672564⟩,
  ⟨909717652, 915810940, 6, 5, 5477225575051, 12818610191887⟩,
  ⟨908295106, 909717652, 23, 19, 20904544960366, 95578690866114⟩,
  ⟨906764701, 908295106, 17, 14, 15427248620541, 60594431853833⟩,
  ⟨905821627, 906764701, 28, 23, 25377155080899, 127839304879598⟩,
  ⟨903210647, 905821627, 11, 9, 9949874371066, 31385308071381⟩,
  ⟨902193709, 903210647, 27, 22, 24372115213907, 120320557001126⟩,
  ⟨900450338, 902193709, 16, 13, 14422205101855, 54770600336184⟩,
  ⟨899172196, 900450338, 21, 17, 18894443627691, 82129875046086⟩,
  ⟨898026510, 899172196, 26, 21, 23366642891095, 112952144816016⟩,
  ⟨891132789, 898026510, 5, 4, 4472135954999, 9457416090031⟩,
  ⟨890198197, 891132789, 29, 23, 25826343140289, 131248508085133⟩,
  ⟨889211828, 890198197, 24, 19, 21354156504062, 98678748298975⟩,
  ⟨887625365, 889211828, 19, 15, 16881943016134, 69363922608213⟩,
  ⟨885315641, 887625365, 14, 11, 12409673645990, 43716012415161⟩,
  ⟨883883476, 885315641, 23, 18, 20346989949375, 91780465454483⟩,
  ⟨879882690, 883883476, 9, 7, 7937253933193, 22361730652863⟩,
  ⟨878310066, 879882690, 22, 17, 19339079605813, 85045962705905⟩,
  ⟨875595036, 878310066, 13, 10, 11401754250991, 38499714968151⟩,
  ⟨873589088, 875595036, 17, 13, 14866068747318, 57318419318377⟩,
  ⟨872278376, 873589088, 21, 16, 18330302779823, 78479180258337⟩,
  ⟨871354841, 872278376, 25, 19, 21794494717703, 101746670662528⟩,
  ⟨870388280, 871354841, 29, 22, 25258661880630, 126944973432751⟩,
  ⟨861356769, 870388280, 4, 3, 3464101615137, 6447419590941⟩,
  ⟨860232527, 861356769, 27, 20, 23237900077244, 112019935911926⟩,
  ⟨859124693, 860232527, 23, 17, 19773719933285, 87929087871503⟩,
  ⟨857492926, 859124693, 19, 14, 16309506430300, 65865990544892⟩,
  ⟨855398923, 857492926, 15, 11, 12845232578665, 46037629994166⟩,
  ⟨854242196, 855398923, 26, 19, 22226110770892, 104784057569942⟩,
  ⟨851469318, 854242196, 11, 8, 9380831519646, 28731745051926⟩,
  ⟨850531749, 851469318, 29, 21, 24677925358506, 122592236880359⟩,
  ⟨849076105, 850531749, 18, 13, 15297058540778, 59829020538047⟩,
  ⟨847791248, 849076105, 25, 18, 21213203435596, 97703334364894⟩,
  ⟨842927230, 847791248, 7, 5, 5916079783099, 14389676591518⟩,
  ⟨842075358, 842927230, 31, 22, 26115129714401, 133456054434490⟩,
  ⟨841021446, 842075358, 24, 17, 20199009876724, 90781033424958⟩,
  ⟨839372060, 841021446, 17, 12, 14282856857085, 53978725428130⟩,
  ⟨838273644, 839372060, 27, 19, 22649503305812, 107792370768443⟩,
  ⟨834847110, 838273644, 10, 7, 8366600265340, 24200454924935⟩,
  ⟨833333333, 834847110, 23, 16, 19183326093250, 84020616531398⟩,
  ⟨830948970, 833333333, 13, 9, 10816653826391, 35574548453745⟩,
  ⟨829993307, 830948970, 29, 20, 24083189157584, 118187350048129⟩,
  ⟨828078671, 829993307, 16, 11, 13266499161421, 48320842836297⟩,
  ⟨826393871, 828078671, 19, 13, 15716233645501, 62304973400515⟩,
  ⟨825136997, 826393871, 22, 15, 18165902124584, 77425756057742⟩,
  ⟨824163384, 825136997, 25, 17, 20615528128088, 93603415826760⟩,
  ⟨823386970, 824163384, 28, 19, 23065125189341, 110772950672669⟩,
  ⟨822478321, 823386970, 31, 21, 25514701644346, 128880063510495⟩,
  ⟨810643483, 822478321, 3, 2, 2449489742783, 3833658625477⟩,
  ⟨809776330, 810643483, 32, 21, 25922962793631, 131985722702572⟩,
  ⟨809039835, 809776330, 29, 19, 23473389188611, 113727030397019⟩,
  ⟨808122036, 809039835, 26, 17, 21023796041628, 96397706665666⟩,
  ⟨806946585, 808122036, 23, 15, 18574175621006, 80050550212021⟩,
  ⟨805387266, 806946585, 20, 13, 16124515496597, 64748544610016⟩,
  ⟨803637563, 805387266, 17, 11, 13674794331177, 50568631976059⟩,
  ⟨802772972, 803637563, 31, 20, 24899799195977, 124249247488691⟩,
  ⟨800640769, 802772972, 14, 9, 11224972160321, 37607798289723⟩,
  ⟨799305254, 800640769, 25, 16, 20000000000000, 89442719099991⟩,
  ⟨796333059, 799305254, 11, 7, 8774964387392, 25993696501828⟩,
  ⟨795394909, 796333059, 30, 19, 23874672772626, 116655747738365⟩,
  ⟨793999233, 795394909, 19, 12, 15099668870541, 58674734788352⟩,
  ⟨792824967, 793999233, 27, 17, 21424285285628, 99165250698536⟩,
  ⟨788429846, 792824967, 8, 5, 6324555320336, 15905414575341⟩,
  ⟨787400787, 788429846, 29, 18, 22847319317591, 109207603598755⟩,
  ⟨785905248, 787400787, 21, 13, 16522711641858, 67161747135012⟩,
  ⟨783349452, 785905248, 13, 8, 10198039027185, 32566793806380⟩,
  ⟨782460796, 783349452, 31, 19, 24269322199023, 119560155466713⟩,
  ⟨780868809, 782460796, 18, 11, 14071247279470, 52783586097717⟩,
  ⟨779642955, 780868809, 23, 14, 17944358444926, 76013705469910⟩,
  ⟨778817936, 779642955, 28, 17, 21817424229271, 101907281060448⟩,
  ⟨777986605, 778817936, 33, 20, 25690465157330, 130214081434528⟩,
  ⟨771099601, 777986605, 5, 3, 3872983346207, 7621991222319⟩,
  ⟨770207984, 771099601, 32, 19, 24657656011875, 122441230209519⟩,
  ⟨769309258, 770207984, 27, 16, 20784609690826, 94757328932579⟩,
  ⟨767947648, 769309258, 22, 13, 16911534525287, 69546379303543⟩,
  ⟨766130878, 767947648, 17, 10, 13038404810405, 47080025677232⟩,
  ⟨765092056, 766130878, 29, 17, 22203603311174, 104624932173975⟩,
  ⟨762492852, 765092056, 12, 7, 9165151389911, 27746580271315⟩,
  ⟨761577311, 762492852, 31, 18, 23622023622035, 114808924657866⟩,
  ⟨760116950, 761577311, 19, 11, 14456832294800, 54967972034753⟩,
  ⟨759125277, 760116950, 26, 15, 19748417658131, 87760371960647⟩,
  ⟨758287544, 759125277, 33, 19, 25039968051097, 125299880159712⟩,
  ⟨753370804, 758287544, 7, 4, 5291502622129, 12172184414459⟩,
  ⟨752354794, 753370804, 30, 17, 22583179581272, 107319250772864⟩,
  ⟨751067616, 752354794, 23, 13, 17291616465790, 71904056375641⟩,
  ⟨748983050, 751067616, 16, 9, 12000000000000, 41569219381653⟩,
  ⟨747878355, 748983050, 25, 14, 18708286933869, 80919098035348⟩,
  ⟨747087368, 747878355, 34, 19, 25416530054277, 128136951794021⟩,
  ⟨743391942, 747087368, 9, 5, 6708203932499, 17374382779324⟩,
  ⟨742307489, 743391942, 29, 16, 21540659228538, 99974326114466⟩,
  ⟨740958574, 742307489, 20, 11, 14832396974191, 57123789565487⟩,
  ⟨740012870, 740958574, 31, 17, 22956480566497, 109991205369085⟩,
  ⟨737209781, 740012870, 11, 6, 8124038404635, 23155701991215⟩,
  ⟨736459694, 737209781, 35, 19, 25787593916455, 130953235754000⟩,
  ⟨735214622, 736459694, 24, 13, 17663521732655, 74236236304035⟩,
  ⟨732519874, 735214622, 13, 7, 9539392014169, 29463276689625⟩,
  ⟨731357451, 732519874, 28, 15, 20493901531919, 92776282763463⟩,
  ⟨729324957, 731357451, 15, 8, 10954451150103, 36256504768281⟩,
  ⟨728431359, 729324957, 32, 17, 23323807579381, 112641694426102⟩,
  ⟨726483157, 728431359, 17, 9, 12369316876852, 43502936477420⟩,
  ⟨724568837, 726483157, 19, 10, 13784048752090, 51175866020001⟩,
  ⟨722998805, 724568837, 21, 11, 15198684153570, 59252814612259⟩,
  ⟨721687836, 722998805, 23, 12, 16613247725836, 67714521133437⟩,
  ⟨720576692, 721687836, 25, 13, 18027756377319, 76544240950113⟩,
  ⟨719622917, 720576692, 27, 14, 19442222095223, 85727241597957⟩,
  ⟨718795288, 719622917, 29, 15, 20856653614614, 95250429512717⟩,
  ⟨718070331, 718795288, 31, 16, 22271057451320, 105102067038925⟩,
  ⟨717430054, 718070331, 33, 17, 23685438564654, 115271553449977⟩,
  ⟨716598572, 717430054, 35, 18, 25099800796022, 125749252488808⟩,
  ⟨697982440, 716598572, 2, 1, 1414213562373, 1681792830507⟩,
  ⟨697216689, 697982440, 37, 18, 25806975801127, 131100899629068⟩,
  ⟨696630546, 697216689, 35, 17, 24392621835300, 120472444949059⟩,
  ⟨695970545, 696630546, 33, 16, 22978250586152, 110147702243343⟩,
  ⟨695221787, 695970545, 31, 15, 21563858652847, 100135879052286⟩,
  ⟨694365075, 695221787, 29, 14, 20149441679609, 90447074700742⟩,
  ⟨693375245, 694365075, 27, 13, 18734993995195, 81092434248291⟩,
  ⟨692218655, 693375245, 25, 12, 17320508075688, 72084342424042⟩,
  ⟨690849280, 692218655, 23, 11, 15905973720586, 63436671975352⟩,
  ⟨689202438, 690849280, 21, 10, 14491376746189, 55165107782907⟩,
  ⟨687551651, 689202438, 19, 9, 13076696830622, 47287579320962⟩,
  ⟨686802820, 687551651, 36, 17, 24738633753705, 123044885538847⟩,
  ⟨685118789, 686802820, 17, 8, 11661903789690, 39824852986519⟩,
  ⟨684167455, 685118789, 32, 15, 21908902300206, 102548881535096⟩,
  ⟨681994339, 684167455, 15, 7, 10246950765959, 32801369337662⟩,
  ⟨680745646, 681994339, 28, 13, 19078784028338, 83334730972838⟩,
  ⟨678232998, 680745646, 13, 6, 8831760866327, 26246473050175⟩,
  ⟨677507486, 678232998, 37, 17, 25079872407968, 125599521275411⟩,
  ⟨676481425, 677507486, 24, 11, 16248076809271, 65494215604492⟩,
  ⟨675663925, 676481425, 35, 16, 23664319132398, 115117412732145⟩,
  ⟨672592709, 675663925, 11, 5, 7416198487095, 20196309484414⟩,
  ⟨671550737, 672592709, 31, 14, 20832666655999, 95086157397929⟩,
  ⟨670059394, 671550737, 20, 9, 13416407864998, 49142175528763⟩,
  ⟨669149605, 670059394, 29, 13, 19416487838947, 85557091554606⟩,
  ⟨668437365, 669149605, 38, 17, 25416530054277, 128136951794021⟩,
  ⟨664725857, 668437365, 9, 4, 6000000000000, 14696938456699⟩,
  ⟨663835798, 664725857, 34, 15, 22583179581272, 107319250772864⟩,
  ⟨662589156, 663835798, 25, 11, 16583123951776, 67530430820028⟩,
  ⟨660578259, 662589156, 16, 7, 10583005244258, 34428136565270⟩,
  ⟨659912018, 660578259, 39, 17, 25748786379167, 130657741329735⟩,
  ⟨658758123, 659912018, 23, 10, 15165750888103, 59060331054471⟩,
  ⟨657902592, 658758123, 30, 13, 19748417658131, 87760371960647⟩,
  ⟨657128741, 657902592, 37, 16, 24331050121192, 120016589152275⟩,
  ⟨652328073, 657128741, 7, 3, 4582575694955, 9809897532292⟩,
  ⟨651657528, 652328073, 40, 17, 26076809620810, 133162421659232⟩,
  ⟨650944555, 651657528, 33, 14, 21494185260204, 99650958802284⟩,
  ⟨649786290, 650944555, 26, 11, 16911534525287, 69546379303543⟩,
  ⟨648074070, 649786290, 19, 8, 12328828005937, 43289512088987⟩,
  ⟨646996639, 648074070, 31, 13, 20074859899884, 89945364192122⟩,
  ⟨643920916, 646996639, 12, 5, 7745966692414, 21558246717785⟩,
  ⟨642684587, 643920916, 29, 12, 18654758106177, 80572053597694⟩,
  ⟨640869944, 642684587, 17, 7, 10908712114635, 36029664745063⟩,
  ⟨640184400, 640869944, 39, 16, 24979991993593, 124849969979981⟩,
  ⟨638876565, 640184400, 22, 9, 14071247279470, 52783586097717⟩,
  ⟨637792804, 638876565, 27, 11, 17233687939614, 71543031233414⟩,
  ⟨637022057, 637792804, 32, 13, 20396078054371, 92112802967982⟩,
  ⟨636209010, 637022057, 37, 15, 23558437978779, 114345673631417⟩,
  ⟨628767713, 636209010, 5, 2, 3162277660168, 5623413251903⟩,
  ⟨627985826, 628767713, 38, 15, 23874672772626, 116655747738365⟩,
  ⟨627250048, 627985826, 33, 13, 20712315177207, 94263371523737⟩,
  ⟨626224291, 627250048, 28, 11, 17549928774784, 73521276258193⟩,
  ⟨625000000, 626224291, 23, 9, 14387494569938, 54572991268366⟩,
  ⟨624364083, 625000000, 41, 16, 25612496949731, 129621749714404⟩,
  ⟨622699849, 624364083, 18, 7, 11224972160321, 37607798289723⟩,
  ⟨621581561, 622699849, 31, 12, 19287301521985, 84704640759398⟩,
  ⟨618852748, 621581561, 13, 5, 8062257748298, 22892067482851⟩,
  ⟨617914381, 618852748, 34, 13, 21023796041628, 96397706665666⟩,
  ⟨616441400, 617914381, 21, 8, 12961481396815, 46663999771398⟩,
  ⟨615457455, 616441400, 29, 11, 17860571099491, 75481932810029⟩,
  ⟨614636297, 615457455, 37, 14, 22759613353482, 108579370587159⟩,
  ⟨609994281, 614636297, 8, 3, 4898979485566, 10843224043318⟩,
  ⟨609071213, 609994281, 35, 13, 21330729007701, 98516403195123⟩,
  ⟨607918759, 609071213, 27, 10, 16431676725154, 66607452404305⟩,
  ⟨606091527, 607918759, 19, 7, 11532562594670, 39164152296343⟩,
  ⟨605142283, 606091527, 30, 11, 18165902124584, 77425756057742⟩,
  ⟨604470525, 605142283, 41, 15, 24799193535274, 123496979818106⟩,
  ⟨601416767, 604470525, 11, 4, 6633249580710, 17083997821097⟩,
  ⟨600546199, 601416767, 36, 13, 21633307652783, 100620017797170⟩,
  ⟨599478940, 600546199, 25, 9, 15000000000000, 58094750193111⟩,
  ⟨598740817, 599478940, 39, 14, 23366642891095, 112952144816016⟩,
  ⟨596284794, 598740817, 14, 5, 8366600265340, 24200454924935⟩,
  ⟨595119036, 596284794, 31, 11, 18466185312619, 79353444736843⟩,
  ⟨593171014, 595119036, 17, 6, 10099504938362, 32095942168955⟩,
  ⟨592348878, 593171014, 37, 13, 21931712199461, 102709072471427⟩,
  ⟨590936840, 592348878, 20, 7, 11832159566199, 40700151587775⟩,
  ⟨590326053, 590936840, 43, 15, 25396850198400, 127988157178577⟩,
  ⟨589015089, 590326053, 23, 8, 13564659966250, 49958957493027⟩,
  ⟨587753814, 589015089, 26, 9, 15297058540778, 59829020538047⟩,
  ⟨586738694, 587753814, 29, 10, 17029386365926, 70274618790276⟩,
  ⟨585904072, 586738694, 32, 11, 18761663039293, 81265647046162⟩,
  ⟨585205736, 585904072, 35, 12, 20493901531919, 92776282763463⟩,
  ⟨584612822, 585205736, 38, 13, 22226110770892, 104784057569942⟩,
  ⟨584103134, 584612822, 41, 14, 23958297101421, 117269188349779⟩,
  ⟨583459966, 584103134, 44, 15, 25690465157330, 130214081434528⟩,
  ⟨571040241, 583459966, 3, 1, 1732050807568, 2279507056954⟩,
  ⟨570351825, 571040241, 43, 14, 24535688292770, 121533881499143⟩,
  ⟨569802882, 570351825, 40, 13, 22803508501982, 108893638110915⟩,
  ⟨569160489, 569802882, 37, 12, 21071307505705, 96724663517291⟩,
  ⟨568398560, 569160489, 34, 11, 19339079605813, 85045962705905⟩,
  ⟨567480307, 568398560, 31, 10, 17606816861659, 73879044573642⟩,
  ⟨566352114, 567480307, 28, 9, 15874507866387, 63248525534826⟩,
  ⟨564932683, 566352114, 25, 8, 14142135623730, 53182958969449⟩,
  ⟨563436170, 564932683, 22, 7, 12409673645990, 43716012415161⟩,
  ⟨562731434, 563436170, 41, 13, 23086792761230, 110929078882571⟩,
  ⟨561083608, 562731434, 19, 6, 10677078252031, 34888206040603⟩,
  ⟨560112034, 561083608, 35, 11, 19621416870348, 86915162630488⟩,
  ⟨558099821, 560112034, 16, 5, 8944271909999, 26749612199056⟩,
  ⟨557504090, 558099821, 45, 14, 25099800796022, 125749252488808⟩,
  ⟨556649939, 557504090, 29, 9, 16155494421403, 64935229606018⟩,
  ⟨555959449, 556649939, 42, 13, 23366642891095, 112952144816016⟩,
  ⟨553283335, 555959449, 13, 4, 7211102550927, 19364331453687⟩,
  ⟨552000000, 553283335, 36, 11, 19899748742132, 88771056667612⟩
]

set_option maxRecDepth 8192 in
private lemma partMidH4_ok : FareyWide.checkPartition partMidH4 = true := by decide +kernel

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_0 : validEnd 3840 1500001 1900000 51334022 4089 2300613 1590062 4103367 2528297 partMidH0 = true := by decide +kernel
private lemma params_mid_high_strip_0 : paramsCube 1500001 1900000 27500 2300613 1590062 4103367 2528297 = true := by decide +kernel
private lemma band_mid_high_strip_0 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 1500001 ≤ n) (hU : n ≤ 1900000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 27500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_high_strip_0 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidH0_ok cert_mid_high_strip_0 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_1 : validEnd 3840 1900001 2350000 63492069 6255 2211735 1469581 4404654 2159666 partMidH0 = true := by decide +kernel
private lemma params_mid_high_strip_1 : paramsCube 1900001 2350000 27500 2211735 1469581 4404654 2159666 = true := by decide +kernel
private lemma band_mid_high_strip_1 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 1900001 ≤ n) (hU : n ≤ 2350000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 27500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_high_strip_1 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidH0_ok cert_mid_high_strip_1 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_2 : validEnd 3840 2350001 2800000 75650116 8880 2134752 1369059 4669551 1874320 partMidH0 = true := by decide +kernel
private lemma params_mid_high_strip_2 : paramsCube 2350001 2800000 27500 2134752 1369059 4669551 1874320 = true := by decide +kernel
private lemma band_mid_high_strip_2 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 2350001 ≤ n) (hU : n ≤ 2800000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 27500 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_high_strip_2 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidH0_ok cert_mid_high_strip_2 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_3 : validEnd 3840 2800001 3400000 122212884 13094 2014047 1272801 4839338 1620022 partMidH1 = true := by decide +kernel
private lemma params_mid_high_strip_3 : paramsCube 2800001 3400000 30000 2014047 1272801 4839338 1620022 = true := by decide +kernel
private lemma band_mid_high_strip_3 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 2800001 ≤ n) (hU : n ≤ 3400000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 30000 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_high_strip_3 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidH1_ok cert_mid_high_strip_3 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_4 : validEnd 3840 3400001 4100000 147374347 19041 1949917 1193036 5150953 1423335 partMidH1 = true := by decide +kernel
private lemma params_mid_high_strip_4 : paramsCube 3400001 4100000 30000 1949917 1193036 5150953 1423335 = true := by decide +kernel
private lemma band_mid_high_strip_4 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 3400001 ≤ n) (hU : n ≤ 4100000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 30000 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_high_strip_4 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidH1_ok cert_mid_high_strip_4 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_5 : validEnd 3840 4100001 4650000 169488407 24492 1849790 1108870 5257360 1229592 partMidH2 = true := by decide +kernel
private lemma params_mid_high_strip_5 : paramsCube 4100001 4650000 32000 1849790 1108870 5257360 1229592 = true := by decide +kernel
private lemma band_mid_high_strip_5 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 4100001 ≤ n) (hU : n ≤ 4650000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 32000 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_high_strip_5 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidH2_ok cert_mid_high_strip_5 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_6 : validEnd 3840 4650001 5200000 189535416 30628 1811385 1063304 5456965 1130615 partMidH2 = true := by decide +kernel
private lemma params_mid_high_strip_6 : paramsCube 4650001 5200000 32000 1811385 1063304 5456965 1130615 = true := by decide +kernel
private lemma band_mid_high_strip_6 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 4650001 ≤ n) (hU : n ≤ 5200000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hc : 32000 * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsCube params_mid_high_strip_6 hN hU (Nat.totient_pos.mpr (by omega)) hc
  exact certified_1009_end (by decide) w1009_all etile_all partMidH2_ok cert_mid_high_strip_6 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_7 : validEnd 3840 5200001 5800000 201492799 38104 1804803 1032118 5539389 1065267 partMidH3 = true := by decide +kernel
private lemma params_mid_high_strip_7 : paramsPhi 5200001 46080 255255 1804803 1032118 5539389 1065267 = true := by decide +kernel
private lemma band_mid_high_strip_7 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 5200001 ≤ n) (hU : n ≤ 5800000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsPhi params_mid_high_strip_7 hN (Nat.totient_pos.mpr (by omega)) (phi7_lower (by omega) (by omega))
  exact certified_1009_end (by decide) w1009_all etile_all partMidH3_ok cert_mid_high_strip_7 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_8 : validEnd 3840 5800001 6500000 225810888 47857 1708903 977276 5539389 955067 partMidH3 = true := by decide +kernel
private lemma params_mid_high_strip_8 : paramsPhi 5800001 46080 255255 1708903 977276 5539389 955067 = true := by decide +kernel
private lemma band_mid_high_strip_8 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 5800001 ≤ n) (hU : n ≤ 6500000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsPhi params_mid_high_strip_8 hN (Nat.totient_pos.mpr (by omega)) (phi7_lower (by omega) (by omega))
  exact certified_1009_end (by decide) w1009_all etile_all partMidH3_ok cert_mid_high_strip_8 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_9 : validEnd 3840 6500001 7250000 208836250 59538 1614265 923155 5539389 852214 partMidH4 = true := by decide +kernel
private lemma params_mid_high_strip_9 : paramsPhi 6500001 46080 255255 1614265 923155 5539389 852214 = true := by decide +kernel
private lemma band_mid_high_strip_9 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 6500001 ≤ n) (hU : n ≤ 7250000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsPhi params_mid_high_strip_9 hN (Nat.totient_pos.mpr (by omega)) (phi7_lower (by omega) (by omega))
  exact certified_1009_end (by decide) w1009_all etile_all partMidH4_ok cert_mid_high_strip_9 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

set_option maxRecDepth 8192 in
private lemma cert_mid_high_strip_10 : validEnd 3840 7250001 8000000 230439995 72494 1528489 874102 5539389 764054 partMidH4 = true := by decide +kernel
private lemma params_mid_high_strip_10 : paramsPhi 7250001 46080 255255 1528489 874102 5539389 764054 = true := by decide +kernel
private lemma band_mid_high_strip_10 (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hN : 7250001 ≤ n) (hU : n ≤ 8000000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  have hco := coefs_of_paramsPhi params_mid_high_strip_10 hN (Nat.totient_pos.mpr (by omega)) (phi7_lower (by omega) (by omega))
  exact certified_1009_end (by decide) w1009_all etile_all partMidH4_ok cert_mid_high_strip_10 hN hU hs1 hs2
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_le n) hco.1 hco.2.1 hco.2.2.1 hco.2.2.2

theorem mid_high_strip (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hn1 : 1500000 < n) (hn2 : n ≤ 8000000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hcut : (if n ≤ 2800000 then 27500 else if n ≤ 4100000 then 30000 else if n ≤ 5200000 then 32000 else 0) * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card := by
  by_cases hb0 : n ≤ 1900000
  · have hcc : 27500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_high_strip_0 w1009_all etile_all (by omega) hb0 hs1 hs2 hcc
  by_cases hb1 : n ≤ 2350000
  · have hcc : 27500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_high_strip_1 w1009_all etile_all (by omega) hb1 hs1 hs2 hcc
  by_cases hb2 : n ≤ 2800000
  · have hcc : 27500 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_high_strip_2 w1009_all etile_all (by omega) hb2 hs1 hs2 hcc
  by_cases hb3 : n ≤ 3400000
  · have hcc : 30000 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_high_strip_3 w1009_all etile_all (by omega) hb3 hs1 hs2 hcc
  by_cases hb4 : n ≤ 4100000
  · have hcc : 30000 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_high_strip_4 w1009_all etile_all (by omega) hb4 hs1 hs2 hcc
  by_cases hb5 : n ≤ 4650000
  · have hcc : 32000 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_high_strip_5 w1009_all etile_all (by omega) hb5 hs1 hs2 hcc
  by_cases hb6 : n ≤ 5200000
  · have hcc : 32000 * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut <;> first | exact hcut | omega
    exact band_mid_high_strip_6 w1009_all etile_all (by omega) hb6 hs1 hs2 hcc
  by_cases hb7 : n ≤ 5800000
  · exact band_mid_high_strip_7 w1009_all etile_all (by omega) hb7 hs1 hs2
  by_cases hb8 : n ≤ 6500000
  · exact band_mid_high_strip_8 w1009_all etile_all (by omega) hb8 hs1 hs2
  by_cases hb9 : n ≤ 7250000
  · exact band_mid_high_strip_9 w1009_all etile_all (by omega) hb9 hs1 hs2
  exact band_mid_high_strip_10 w1009_all etile_all (by omega) hn2 hs1 hs2

end FareyThinV2

end ChartMidHighMod

section ChartMidMod

open Finset

namespace FareyThinV2

def cutoffMid (n : ℕ) : ℕ :=
  if n ≤ 750000 then 24500
  else if n ≤ 1500000 then 25500
  else if n ≤ 2800000 then 27500
  else if n ≤ 4100000 then 30000
  else if n ≤ 5200000 then 32000
  else 0

theorem mid_thin_strip (w1009_all : WeightBound1009) (etile_all : EndpointBound 3840) {n s : ℕ} (hn1 : 160000 < n) (hn2 : n ≤ 8000000)
    (hs1 : 3037 * n ^ 2 ≤ 10000 * s) (hs2 : 10000 * s ≤ 3041 * n ^ 2)
    (hcut : cutoffMid n * n ^ 2 ≤ n.totient ^ 3) :
    99 * n.totient ≤ 500 * #{p ∈ Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1 * p.2 ∧ p.1 * p.2 < s + n.totient} := by
  change 99 * n.totient ≤ 500 * (FareyWide.targetSet n s n.totient).card
  unfold cutoffMid at hcut
  by_cases h15 : n ≤ 1500000
  · have hcl : (if n ≤ 750000 then 24500 else 25500) * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut ⊢ <;> first | exact hcut | omega
    exact mid_low_strip w1009_all etile_all hn1 h15 hs1 hs2 hcl
  · have hch : (if n ≤ 2800000 then 27500 else if n ≤ 4100000 then 30000 else if n ≤ 5200000 then 32000 else 0) * n ^ 2 ≤ n.totient ^ 3 := by
      split_ifs at hcut ⊢ <;> first | exact hcut | omega
    exact mid_high_strip w1009_all etile_all (by omega) hn2 hs1 hs2 hch

end FareyThinV2

end ChartMidMod

end

theorem OMA.solution : OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H3 := by
  intro h g n s hl hu hs ht hc
  have hw : OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H1 := h
  have he : OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H2 := g
  rw [FareyThinV2.weightBound1009_eq] at hw
  rw [FareyThinV2.endpointBound_eq] at he
  exact FareyThinV2.mid_thin_strip hw he hl hu hs ht hc
