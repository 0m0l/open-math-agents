import OMAReductions.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1

-- A262669, thin strip estimate for oeis-a262669.R2.H1.R1.H2.R1.H2.R1.H1.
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

section DigitsMod

/-!
Little-endian base 65,536 (16-bit lane) and base 16 (4-bit lane) arithmetic,
plus a verified `O(log N)` bit-spreading routine `expand4to16` that converts
`60,060` 4-bit lanes into `60,060` 16-bit lanes in 32 GMP bitwise operations.

Base-65,536 core adapted from Codex Astra's `Thin/Digits.lean`.
-/

namespace FareyThinV2

def size : ℕ := 60060

def lowmask16 (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 n)) 1
def lowmask4 (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 n)) 1
def ones16 : ℕ := Nat.div (lowmask16 size) 65535
def high16 : ℕ := Nat.mul ones16 32768
def trim16 (x : ℕ) : ℕ := Nat.land x (lowmask16 size)
def pushL (x n : ℕ) : ℕ := trim16 (Nat.shiftLeft x (Nat.mul 16 n))
def pushR (x n : ℕ) : ℕ := Nat.shiftRight x (Nat.mul 16 n)

def higher16 (x y : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add high16 x) y) high16) high16

def pos16 (a b : ℕ) : ℕ :=
  let z := Nat.sub (Nat.add high16 a) b
  let f := Nat.land z high16
  Nat.land z (Nat.sub f (Nat.shiftRight f 15))

def scanFwd (p v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (pos16 p v, pos16 v p)
  | k + 1 =>
    let z := scanFwd p v k
    let x := pushL z.1 (Nat.shiftLeft 1 k)
    let y := pushL z.2 (Nat.shiftLeft 1 k)
    (Nat.add z.1 (pos16 x z.2), Nat.add y (pos16 z.2 x))

def scanBwd (p v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (pos16 p v, pos16 v p)
  | k + 1 =>
    let z := scanBwd p v k
    let x := pushR z.1 (Nat.shiftLeft 1 k)
    let y := pushR z.2 (Nat.shiftLeft 1 k)
    (Nat.add z.1 (pos16 x z.2), Nat.add y (pos16 z.2 x))

/-! ## Section 1: 16-bit lane lemmas -/

def cell (x i : ℕ) : ℕ := x / 65536 ^ i % 65536

lemma cell_bound (x i : ℕ) : cell x i < 65536 := Nat.mod_lt _ (by decide)

lemma cell_atZero (x : ℕ) : cell x 0 = x % 65536 := by simp [cell]

lemma cell_next (x i : ℕ) : cell x (i + 1) = cell (x / 65536) i := by
  rw [cell, cell, Nat.div_div_eq_div_mul, pow_succ']

lemma cell_add {x y i : ℕ} (h : ∀ j ≤ i, cell x j + cell y j < 65536) :
    cell (x + y) i = cell x i + cell y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (le_refl _)
    simp only [cell_atZero] at h0 ⊢
    omega
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [cell_atZero] at h0
    rw [cell_next, cell_next, cell_next, show (x + y) / 65536 = x / 65536 + y / 65536 by omega]
    exact ih fun j hj => by
      simpa only [← cell_next] using
        (show cell (x / 65536) j + cell (y / 65536) j < 65536 by
          rw [← cell_next, ← cell_next]; exact h _ (Nat.succ_le_succ hj))

lemma cell_sub {x y i : ℕ} (hle : y ≤ x) (h : ∀ j ≤ i, cell y j ≤ cell x j) :
    cell (x - y) i = cell x i - cell y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (le_refl _)
    simp only [cell_atZero] at h0 ⊢
    omega
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [cell_atZero] at h0
    rw [cell_next, cell_next, cell_next, show (x - y) / 65536 = x / 65536 - y / 65536 by omega]
    apply ih (by omega)
    intro j hj
    rw [← cell_next, ← cell_next]
    exact h _ (Nat.succ_le_succ hj)

lemma cell_shift (x k i : ℕ) :
    cell (Nat.shiftRight x (Nat.mul 16 k)) i = cell x (k + i) := by
  change cell (x >>> (16 * k)) i = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul, cell, cell, Nat.div_div_eq_div_mul, pow_add]
  rfl

lemma cell_bits (x i : ℕ) : cell x i = (x >>> (16 * i)) % (2 ^ 16) := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

lemma cell_land (x y i : ℕ) :
    cell (Nat.land x y) i = cell x i &&& cell y i := by
  change cell (x &&& y) i = _
  rw [cell_bits, cell_bits, cell_bits, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

lemma cell_half (x i : ℕ) :
    cell (Nat.shiftRight x 1) i &&& 32767 = cell x i / 2 := by
  change cell (x >>> 1) i &&& (2 ^ 15 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, cell, cell,
    Nat.div_div_eq_div_mul, mul_comm (2 ^ 1), ← Nat.div_div_eq_div_mul]
  norm_num
  omega

lemma cell_lo {i k : ℕ} (hi : i < k) (x y : ℕ) :
    cell (x + 65536 ^ k * y) i = cell x i := by
  induction i generalizing x k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [cell_atZero, cell_atZero, pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [cell_next, cell_next, pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
      exact ih (by omega) _

lemma cell_hi {x k : ℕ} (hx : x < 65536 ^ k) (y i : ℕ) :
    cell (x + 65536 ^ k * y) (k + i) = cell y i := by
  rw [cell, cell, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx), Nat.div_eq_of_lt hx, zero_add]

lemma lowmask16_eq (n : ℕ) : lowmask16 n = 65536 ^ n - 1 := by
  change (1 : ℕ) <<< (16 * n) - 1 = _
  rw [Nat.shiftLeft_eq, pow_mul, one_mul]
  rfl

lemma mask16_cell {n i : ℕ} (hi : i < n) :
    cell (lowmask16 n) i = 65535 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hh : lowmask16 (n + 1) = 65535 + 65536 * lowmask16 n := by
      rw [lowmask16_eq, lowmask16_eq, pow_succ']
      have := Nat.one_le_pow n 65536 (by decide)
      omega
    rw [hh]
    cases i with
    | zero => rw [cell_atZero, Nat.add_mul_mod_self_left]
    | succ i =>
      rw [cell_next, Nat.add_mul_div_left _ _ (by decide),
        show 65535 / 65536 = (0 : ℕ) by decide, zero_add]
      exact ih (by omega)

lemma trim16_eq {i : ℕ} (hi : i < size) (x : ℕ) : cell (trim16 x) i = cell x i := by
  rw [trim16, cell_land, mask16_cell hi]
  change cell x i &&& (2 ^ 16 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (cell_bound x i)]

def copies16 (x k n : ℕ) : ℕ := x * (lowmask16 (n * k) / lowmask16 k)

lemma rep16_step {k : ℕ} (hk : 0 < k) (x n : ℕ) :
    copies16 x k (n + 1) = x + 65536 ^ k * copies16 x k n := by
  have hp : 1 < (65536 : ℕ) ^ k := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ']
    have := Nat.one_le_pow l 65536 (by decide)
    omega
  have hy : 0 < lowmask16 k := by rw [lowmask16_eq]; omega
  have hm : ∀ j, lowmask16 (j * k) = lowmask16 k * (lowmask16 (j * k) / lowmask16 k) := by
    intro j
    have hd : lowmask16 k ∣ lowmask16 (j * k) := by
      rw [lowmask16_eq, lowmask16_eq, mul_comm, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    exact (Nat.mul_div_cancel' hd).symm
  have hx : lowmask16 ((n + 1) * k) = lowmask16 k + 65536 ^ k * lowmask16 (n * k) := by
    rw [lowmask16_eq, lowmask16_eq, lowmask16_eq, add_mul, one_mul, add_comm, pow_add]
    have := Nat.one_le_pow (n * k) 65536 (by decide)
    rw [Nat.mul_sub_one]
    have he := Nat.mul_le_mul_left ((65536 : ℕ) ^ k) this
    rw [mul_one] at he
    omega
  rw [copies16, copies16, hx]
  conv_lhs => rw [hm n]
  rw [show ∀ z, lowmask16 k + 65536 ^ k * (lowmask16 k * z) =
      lowmask16 k * (1 + 65536 ^ k * z) from fun z => by ring,
      Nat.mul_div_cancel_left _ hy]
  ring

lemma rep16_cell {k x n i : ℕ} (hk : 0 < k) (hx : x < 65536 ^ k) (hi : i < n * k) :
    cell (copies16 x k n) i = cell x (i % k) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep16_step hk]
    by_cases h : i < k
    · rw [cell_lo h, Nat.mod_eq_of_lt h]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    subst i
    rw [cell_hi hx, Nat.add_mod_left]
    rw [Nat.succ_mul] at hi
    exact ih (by omega)

lemma flat16_cell {i x : ℕ} (hi : i < size) (hx : x < 65536) :
    cell (Nat.mul x ones16) i = x := by
  change cell (x * (lowmask16 size / 65535)) i = x
  have h := rep16_cell (x := x) (k := 1) (n := size) (i := i) (by decide)
    (by simpa) (by simpa using hi)
  rw [copies16, mul_one, Nat.mod_one, cell_atZero, Nat.mod_eq_of_lt hx] at h
  exact h

lemma high16_ok {x y : ℕ} (hx : ∀ i < size, cell x i < 32768)
    (hy : ∀ i < size, cell y i < 32768) (hc : higher16 x y = true)
    {i : ℕ} (hi : i < size) : cell y i ≤ cell x i := by
  have hh (j : ℕ) (hj : j < size) : cell high16 j = 32768 :=
    flat16_cell (x := 32768) hj (by decide)
  have he (j : ℕ) (hj : j < size) : cell (high16 + x) j = 32768 + cell x j := by
    rw [cell_add, hh j hj]
    intro k hk
    have hu := hk.trans_lt hj
    rw [hh k hu]
    have := hx k hu
    omega
  have hm : Nat.land (high16 + x - y) high16 = high16 := Nat.beq_eq.mp hc
  have hu : 32768 ≤ cell (high16 + x - y) i := by
    have := congrArg (fun z => cell z i) hm
    change cell (Nat.land (high16 + x - y) high16) i = cell high16 i at this
    rw [cell_land, hh i hi] at this
    exact this.ge.trans Nat.and_le_left
  have hl : y ≤ high16 + x := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le] at hu
    simp [cell] at hu
  rw [cell_sub hl, he i hi] at hu
  · omega
  intro j hj
  have hu := hj.trans_lt hi
  rw [he j hu]
  have := hy j hu
  omega

/-- Shift lanes left by 1 and insert `c0` in lane 0 (with `c0 < 65536`). -/
def prevWith (c0 x : ℕ) : ℕ := Nat.add c0 (pushL x 1)

lemma prevWith_cell {c0 i : ℕ} (hc0 : c0 < 65536) (hi : i < size) (x : ℕ) :
    cell (prevWith c0 x) i = if i = 0 then c0 else cell x (i - 1) := by
  have hm : ∀ j ≤ i, cell c0 j + cell (pushL x 1) j < 65536 := by
    intro j hj
    rw [pushL, trim16_eq (hj.trans_lt hi)]
    change cell c0 j + cell (x <<< 16) j < 65536
    rw [Nat.shiftLeft_eq, mul_comm x]
    cases j with
    | zero => rw [cell_atZero, cell_atZero, Nat.mul_mod_right, Nat.mod_eq_of_lt hc0]; omega
    | succ j =>
      rw [cell_next, cell_next, Nat.div_eq_of_lt hc0]
      have : cell 0 j = 0 := by simp [cell]
      rw [this, zero_add]
      exact cell_bound _ _
  change cell (c0 + pushL x 1) i = _
  rw [cell_add hm, pushL, trim16_eq hi]
  change cell c0 i + cell (x <<< 16) i = _
  rw [Nat.shiftLeft_eq, mul_comm x]
  cases i with
  | zero => rw [cell_atZero, cell_atZero, Nat.mul_mod_right, Nat.mod_eq_of_lt hc0, if_pos rfl]; omega
  | succ i =>
    rw [cell_next, cell_next, Nat.div_eq_of_lt hc0,
      show cell 0 i = 0 by simp [cell],
      show (2 ^ 16 * x) / 65536 = x from Nat.mul_div_cancel_left _ (by decide : 0 < (65536 : ℕ)),
      zero_add, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]

/-- Last lane of a 60,060-lane 16-bit integer (avoids exponentiation warning). -/
def lastCell (x : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 16 (Nat.sub size 1))) 65535

lemma lastCell_eq (x : ℕ) : lastCell x = cell x (size - 1) := by
  unfold lastCell
  change (x >>> (16 * (size - 1))) &&& (2 ^ 16 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, cell_bits]

/-- Exact lane-wise scaling by `c` when every lane is small. -/
lemma cell_mul_const {c x i : ℕ} (h : ∀ j ≤ i, c * cell x j < 65536) :
    cell (c * x) i = c * cell x i := by
  induction i generalizing x with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [cell_atZero] at h0 ⊢
    have hx := Nat.div_add_mod x 65536
    have hcx : c * x = 65536 * (c * (x / 65536)) + c * (x % 65536) := by
      calc c * x = c * (65536 * (x / 65536) + x % 65536) := by rw [hx]
        _ = 65536 * (c * (x / 65536)) + c * (x % 65536) := by ring
    rw [hcx, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [cell_atZero] at h0
    have hdiv : (c * x) / 65536 = c * (x / 65536) := by
      have hx := Nat.div_add_mod x 65536
      have hcx : c * x = 65536 * (c * (x / 65536)) + c * (x % 65536) := by
        calc c * x = c * (65536 * (x / 65536) + x % 65536) := by rw [hx]
          _ = 65536 * (c * (x / 65536)) + c * (x % 65536) := by ring
      rw [hcx, Nat.mul_add_div (by decide : 0 < 65536), Nat.div_eq_of_lt h0, add_zero]
    rw [cell_next, cell_next, hdiv]
    exact ih fun j hj => by
      have := h (j + 1) (Nat.succ_le_succ hj)
      rwa [cell_next] at this

/-! ## Section 2: 4-bit lane arithmetic and verified `expand4to16` -/

def cell4 (x i : ℕ) : ℕ := x / 16 ^ i % 16

lemma cell4_bound (x i : ℕ) : cell4 x i < 16 := Nat.mod_lt _ (by decide)
lemma cell4_atZero (x : ℕ) : cell4 x 0 = x % 16 := by simp [cell4]
lemma cell4_next (x i : ℕ) : cell4 x (i + 1) = cell4 (x / 16) i := by
  rw [cell4, cell4, Nat.div_div_eq_div_mul, pow_succ']

lemma cell4_add {x y i : ℕ} (h : ∀ j ≤ i, cell4 x j + cell4 y j < 16) :
    cell4 (x + y) i = cell4 x i + cell4 y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [cell4_atZero] at h0 ⊢
    omega
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [cell4_atZero] at h0
    rw [cell4_next, cell4_next, cell4_next, show (x + y) / 16 = x / 16 + y / 16 by omega]
    exact ih fun j hj => by
      have := h (j + 1) (Nat.succ_le_succ hj)
      rwa [cell4_next, cell4_next] at this

lemma cell4_shift (x k i : ℕ) :
    cell4 (Nat.shiftRight x (Nat.mul 4 k)) i = cell4 x (k + i) := by
  change cell4 (x >>> (4 * k)) i = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul, cell4, cell4, Nat.div_div_eq_div_mul, pow_add]
  rfl

lemma cell4_bits (x i : ℕ) : cell4 x i = (x >>> (4 * i)) % (2 ^ 4) := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

lemma cell4_land (x y i : ℕ) : cell4 (Nat.land x y) i = cell4 x i &&& cell4 y i := by
  change cell4 (x &&& y) i = _
  rw [cell4_bits, cell4_bits, cell4_bits, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

lemma lowmask4_eq (n : ℕ) : lowmask4 n = 16 ^ n - 1 := by
  change (1 : ℕ) <<< (4 * n) - 1 = _
  rw [Nat.shiftLeft_eq, pow_mul, one_mul]
  rfl

lemma mask4_cell {n i : ℕ} (hi : i < n) : cell4 (lowmask4 n) i = 15 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hh : lowmask4 (n + 1) = 15 + 16 * lowmask4 n := by
      rw [lowmask4_eq, lowmask4_eq, pow_succ']
      have := Nat.one_le_pow n 16 (by decide)
      omega
    rw [hh]
    cases i with
    | zero => rw [cell4_atZero, Nat.add_mul_mod_self_left]
    | succ i =>
      rw [cell4_next, Nat.add_mul_div_left _ _ (by decide),
        show 15 / 16 = (0 : ℕ) by decide, zero_add]
      exact ih (by omega)

lemma cell4_lo {i k : ℕ} (hi : i < k) (x y : ℕ) :
    cell4 (x + 16 ^ k * y) i = cell4 x i := by
  induction i generalizing x k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rw [cell4_atZero, cell4_atZero, pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [cell4_next, cell4_next, pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
      exact ih (by omega) _

lemma cell4_hi {x k : ℕ} (hx : x < 16 ^ k) (y i : ℕ) :
    cell4 (x + 16 ^ k * y) (k + i) = cell4 y i := by
  rw [cell4, cell4, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx), Nat.div_eq_of_lt hx, zero_add]

/-- Sparse geometric sum of `1`s spaced `p` 4-bit lanes apart: exact equality with `lowmask4 (cnt * p) / lowmask4 p`. -/
def sparse4Aux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => sparse4Aux p k (Nat.add (Nat.shiftLeft acc (Nat.mul 4 p)) 1)

def copies4 (p n : ℕ) : ℕ := lowmask4 (n * p) / lowmask4 p

lemma rep4_step {p : ℕ} (hp : 0 < p) (n : ℕ) :
    copies4 p (n + 1) = 1 + 16 ^ p * copies4 p n := by
  have hp1 : 1 < (16 : ℕ) ^ p := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ']
    have := Nat.one_le_pow l 16 (by decide)
    omega
  have hy : 0 < lowmask4 p := by rw [lowmask4_eq]; omega
  have hm : ∀ j, lowmask4 (j * p) = lowmask4 p * (lowmask4 (j * p) / lowmask4 p) := by
    intro j
    have hd : lowmask4 p ∣ lowmask4 (j * p) := by
      rw [lowmask4_eq, lowmask4_eq, mul_comm, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    exact (Nat.mul_div_cancel' hd).symm
  have hx : lowmask4 ((n + 1) * p) = lowmask4 p + 16 ^ p * lowmask4 (n * p) := by
    rw [lowmask4_eq, lowmask4_eq, lowmask4_eq, add_mul, one_mul, add_comm, pow_add]
    have := Nat.one_le_pow (n * p) 16 (by decide)
    rw [Nat.mul_sub_one]
    have he := Nat.mul_le_mul_left ((16 : ℕ) ^ p) this
    rw [mul_one] at he
    omega
  rw [copies4, copies4, hx]
  conv_lhs => rw [hm n]
  rw [show ∀ z, lowmask4 p + 16 ^ p * (lowmask4 p * z) =
      lowmask4 p * (1 + 16 ^ p * z) from fun z => by ring,
      Nat.mul_div_cancel_left _ hy]

lemma sparse4Aux_eq {p : ℕ} (hp : 0 < p) (k acc : ℕ) :
    sparse4Aux p k acc = acc * 16 ^ (k * p) + copies4 p k := by
  induction k generalizing acc with
  | zero => simp [sparse4Aux, copies4, lowmask4_eq]
  | succ k ih =>
    rw [sparse4Aux, ih]
    change (acc <<< (4 * p) + 1) * 16 ^ (k * p) + copies4 p k = _
    rw [Nat.shiftLeft_eq, pow_mul, show (2 : ℕ) ^ 4 = 16 by decide]
    have hstep : copies4 p (k + 1) = 16 ^ (k * p) + copies4 p k := by
      clear ih acc
      induction k with
      | zero =>
        simp only [zero_mul, pow_zero, copies4, lowmask4_eq, zero_add, one_mul, Nat.sub_self,
          Nat.zero_div, add_zero]
        have h16 : 1 < 16 ^ p := by
          have : 16 ^ 1 ≤ 16 ^ p := Nat.pow_le_pow_right (by decide) hp
          omega
        exact Nat.div_self (by omega)
      | succ m ihm =>
        conv_lhs => rw [rep4_step hp (m + 1), ihm]
        rw [mul_add, ← pow_add, show p + m * p = (m + 1) * p by ring, add_left_comm,
          ← rep4_step hp m]
    rw [hstep, show (k + 1) * p = p + k * p by ring, pow_add]
    ring

lemma rep4_cell {p n i : ℕ} (hp : 0 < p) (hi : i < n * p) :
    cell4 (copies4 p n) i = if i % p = 0 then 1 else 0 := by
  have h1 : (1 : ℕ) < 16 ^ p := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ']
    have := Nat.one_le_pow l 16 (by decide)
    omega
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep4_step hp]
    by_cases h : i < p
    · rw [cell4_lo h, Nat.mod_eq_of_lt h]
      cases i with
      | zero => simp [cell4]
      | succ j =>
        rw [if_neg (Nat.succ_ne_zero _), cell4_next, show (1 : ℕ) / 16 = 0 by decide]
        simp [cell4]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    subst i
    rw [cell4_hi h1, Nat.add_mod_left]
    rw [Nat.succ_mul] at hi
    exact ih (by omega)

/-! ## Section 3: Verified `O(log N)` bit-spreading `spread2x` (`4-bit → 8-bit → 16-bit`) -/

/-- Periodic mask with `B` ones followed by `3*B` zeros, covering `2^(k+2) * B` bits = `Nbits`. -/
def stripeMask (B stride count : ℕ) : ℕ :=
  let block := Nat.sub (Nat.shiftLeft 1 B) 1
  let step := Nat.sub (Nat.shiftLeft 1 stride) 1
  let total := Nat.sub (Nat.shiftLeft 1 (Nat.mul count stride)) 1
  Nat.mul block (Nat.div total step)

/-- One top-down spreading stage: moves odd `B`-bit chunks left by `B` bits (stride `4*B → 2*B`). -/
def spreadStep (W k x : ℕ) : ℕ :=
  let B := Nat.shiftLeft W k
  let stride := Nat.shiftLeft B 2
  let count := Nat.shiftRight 65536 (Nat.add k 1)
  let mLo := stripeMask B stride count
  let mHi := Nat.shiftLeft mLo B
  Nat.lor (Nat.land x mLo) (Nat.shiftLeft (Nat.land x mHi) B)

def spread2xAux (W : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => spread2xAux W k (spreadStep W k x)

/-- Double lane width from `W` bits to `2*W` bits across all `65,536` lanes (16 stages). -/
def spread2x (W x : ℕ) : ℕ := spread2xAux W 16 x

/-- Convert `60,060` 4-bit lanes (with zeros above lane 60,059) into `60,060` 16-bit lanes. -/
def expand4to16 (x : ℕ) : ℕ := spread2x 8 (spread2x 4 x)

private lemma testBit_pow2_sub_one (n j : ℕ) :
    (2 ^ n - 1).testBit j = decide (j < n) := by
  rw [Nat.testBit_two_pow_sub_one]

private lemma stripeMask_eq (B stride count : ℕ) :
    stripeMask B stride count = (2 ^ B - 1) * ((2 ^ (count * stride) - 1) / (2 ^ stride - 1)) := by
  dsimp only [stripeMask]
  change ((1 : ℕ) <<< B - 1) * (((1 : ℕ) <<< (count * stride) - 1) / ((1 : ℕ) <<< stride - 1)) = _
  simp only [Nat.shiftLeft_eq, one_mul]

private lemma testBit_add_two_pow_mul {a b k j : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ k * b).testBit j = if j < k then a.testBit j else b.testBit (j - k) := by
  by_cases hlt : j < k
  · rw [if_pos hlt]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hk : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hk, mul_assoc, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ j)]
    have : 2 * 2 ^ (k - j - 1) * b = 2 * (2 ^ (k - j - 1) * b) := by ring
    rw [this, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
      Nat.add_mul_mod_self_left]
  · rw [if_neg hlt]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hj : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add]; congr 1; omega
    rw [hj, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k),
      Nat.div_eq_of_lt ha, zero_add]

private lemma testBit_stripeMask {B stride count j : ℕ}
    (hB : 0 < B) (hBs : B ≤ stride) (hj : j < count * stride) :
    (stripeMask B stride count).testBit j = decide (j % stride < B) := by
  rw [stripeMask_eq]
  have hblt : 2 ^ B - 1 < 2 ^ stride := by
    have : 2 ^ B ≤ 2 ^ stride := Nat.pow_le_pow_right (by decide) hBs
    have : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
    omega
  have hspos : 0 < 2 ^ stride - 1 := by
    have : 1 < 2 ^ stride := by
      have : 2 ^ 1 ≤ 2 ^ stride := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  induction count generalizing j with
  | zero => simp at hj
  | succ c ih =>
    have hstep : (2 ^ ((c + 1) * stride) - 1) / (2 ^ stride - 1) =
        1 + 2 ^ stride * ((2 ^ (c * stride) - 1) / (2 ^ stride - 1)) := by
      have hdvd : ∀ m, 2 ^ stride - 1 ∣ 2 ^ (m * stride) - 1 := fun m => by
        rw [mul_comm, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one _ _
      have hm := (Nat.mul_div_cancel' (hdvd c)).symm
      have hx : 2 ^ ((c + 1) * stride) - 1 =
          (2 ^ stride - 1) + 2 ^ stride * (2 ^ (c * stride) - 1) := by
        rw [add_mul, one_mul, add_comm, pow_add, Nat.mul_sub_one]
        have := Nat.one_le_pow (c * stride) 2 (by decide)
        have hmul := Nat.mul_le_mul_left (2 ^ stride) this
        rw [mul_one] at hmul
        omega
      rw [hx]
      conv_lhs => rw [hm]
      rw [show ∀ z, (2 ^ stride - 1) + 2 ^ stride * ((2 ^ stride - 1) * z) =
          (2 ^ stride - 1) * (1 + 2 ^ stride * z) from fun z => by ring,
        Nat.mul_div_cancel_left _ hspos]
    rw [hstep, mul_add, mul_one, ← mul_assoc, mul_comm (2 ^ B - 1) (2 ^ stride), mul_assoc]
    by_cases hlt : j < stride
    · rw [testBit_add_two_pow_mul hblt, if_pos hlt, testBit_pow2_sub_one, Nat.mod_eq_of_lt hlt]
    · rw [testBit_add_two_pow_mul hblt, if_neg hlt]
      have hsub : j - stride < c * stride := by rw [add_mul, one_mul] at hj; omega
      rw [ih hsub]
      have hmod : (j - stride) % stride = j % stride := by
        have := Nat.sub_add_cancel (Nat.le_of_not_gt hlt)
        conv_rhs => rw [← this]
        rw [Nat.add_mod_right]
      rw [hmod]

private lemma testBit_stripeMask_ge {B stride count j : ℕ}
    (hBs : B ≤ stride) (hj : count * stride ≤ j) :
    (stripeMask B stride count).testBit j = false := by
  apply Nat.testBit_lt_two_pow
  rw [stripeMask_eq]
  have hlt : (2 ^ B - 1) * ((2 ^ (count * stride) - 1) / (2 ^ stride - 1)) < 2 ^ (count * stride) := by
    cases count with
    | zero => simp
    | succ c =>
      have hB' : 2 ^ B - 1 ≤ 2 ^ stride - 1 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hBs
        omega
      have hdvd : 2 ^ stride - 1 ∣ 2 ^ ((c + 1) * stride) - 1 := by
        rw [mul_comm, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one _ _
      calc (2 ^ B - 1) * ((2 ^ ((c + 1) * stride) - 1) / (2 ^ stride - 1))
          ≤ (2 ^ stride - 1) * ((2 ^ ((c + 1) * stride) - 1) / (2 ^ stride - 1)) :=
            Nat.mul_le_mul_right _ hB'
        _ = 2 ^ ((c + 1) * stride) - 1 := Nat.mul_div_cancel' hdvd
        _ < 2 ^ ((c + 1) * stride) := by
            have := Nat.one_le_pow ((c + 1) * stride) 2 (by decide); omega
  exact hlt.trans_le (Nat.pow_le_pow_right (by decide) hj)

/-- Stage invariant for `spread2xAux`: after reaching stage `k ≤ 16`, every original bit `i*W + r`
(`i < 65536`, `r < W`) sits at `((i / 2^k) * 2^(k+1) + i % 2^k) * W + r`, and all other bits are `false`. -/
def SpreadInv (W k x orig : ℕ) : Prop :=
  ∀ j : ℕ, x.testBit j =
    let lane := j / W
    let r := j % W
    let blk := lane / (2 ^ (k + 1))
    let off := lane % (2 ^ (k + 1))
    if blk < 2 ^ (16 - k) ∧ off < 2 ^ k then orig.testBit ((blk * 2 ^ k + off) * W + r)
    else false

lemma spreadInv_start {W x : ℕ} (hW : 0 < W) (hx : x < 2 ^ (65536 * W)) :
    SpreadInv W 16 x x := by
  intro j
  simp only [Nat.sub_self, pow_zero, Nat.lt_one_iff]
  have h216 : (2 : ℕ) ^ 16 = 65536 := by decide
  have h217 : (2 : ℕ) ^ 17 = 131072 := by decide
  by_cases hj : j < 65536 * W
  · have hlane : j / W < 65536 := (Nat.div_lt_iff_lt_mul hW).mpr hj
    have hblk : j / W / 2 ^ 17 = 0 := Nat.div_eq_of_lt (by omega)
    have hoff : j / W % 2 ^ 17 = j / W := Nat.mod_eq_of_lt (by omega)
    rw [if_pos ⟨hblk, by omega⟩, hblk, zero_mul, zero_add, hoff,
      mul_comm (j / W) W, Nat.div_add_mod]
  · have hfalse : x.testBit j = false :=
      Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hfalse]
    split_ifs with h
    · exfalso
      obtain ⟨hblk, hoff⟩ := h
      have hlane : j / W < 65536 := by
        have := Nat.div_add_mod (j / W) (2 ^ 17)
        rw [hblk, mul_zero, zero_add] at this
        omega
      have : j < 65536 * W := by
        have := Nat.div_add_mod j W
        have := Nat.mod_lt j hW
        nlinarith
      omega
    · rfl

lemma spreadInv_step {W k x orig : ℕ} (hW : 0 < W) (hk : k < 16)
    (hinv : SpreadInv W (k + 1) x orig) :
    SpreadInv W k (spreadStep W k x) orig := by
  intro j
  dsimp only [spreadStep]
  set B := W * 2 ^ k
  have hB_eq : Nat.shiftLeft W k = B := Nat.shiftLeft_eq W k
  have hBpos : 0 < B := Nat.mul_pos hW (by positivity)
  have hstride_eq : Nat.shiftLeft B 2 = 4 * B := by
    change B <<< 2 = 4 * B; rw [Nat.shiftLeft_eq]; ring
  have hcnt_eq : Nat.shiftRight 65536 (Nat.add k 1) = 2 ^ (15 - k) := by
    change 65536 >>> (k + 1) = 2 ^ (15 - k)
    rw [Nat.shiftRight_eq_div_pow, show (65536 : ℕ) = 2 ^ 16 by decide,
      Nat.pow_div (by omega) (by decide)]
    congr 1; omega
  rw [hB_eq, hstride_eq, hcnt_eq]
  change ((x &&& stripeMask B (4 * B) (2 ^ (15 - k))) |||
    ((x &&& (stripeMask B (4 * B) (2 ^ (15 - k)) <<< B)) <<< B)).testBit j = _
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftLeft]
  have htot : 2 ^ (15 - k) * (4 * B) = 2 ^ (17 - k) * B := by
    have : 4 * 2 ^ (15 - k) = 2 ^ (17 - k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
    calc 2 ^ (15 - k) * (4 * B) = (4 * 2 ^ (15 - k)) * B := by ring
      _ = 2 ^ (17 - k) * B := by rw [this]
  -- Decompose j in terms of B = W * 2^k: j = qB * B + rB
  set qB := j / B
  set rB := j % B
  have hj_eq : j = qB * B + rB := by rw [mul_comm]; exact (Nat.div_add_mod j B).symm
  have hrB : rB < B := Nat.mod_lt j hBpos
  have hlane : j / W = qB * 2 ^ k + rB / W := by
    rw [hj_eq, show qB * B = W * (qB * 2 ^ k) by dsimp [B]; ring,
      Nat.mul_add_div hW]
  have hremW : j % W = rB % W := by
    rw [hj_eq, show qB * B = W * (qB * 2 ^ k) by dsimp [B]; ring,
      Nat.mul_add_mod]
  have hrBW : rB / W < 2 ^ k := (Nat.div_lt_iff_lt_mul hW).mpr (by rw [mul_comm]; exact hrB)
  have hblk_k : j / W / 2 ^ (k + 1) = qB / 2 := by
    rw [hlane, pow_succ', show qB * 2 ^ k + rB / W = (2 * 2 ^ k) * (qB / 2) + (qB % 2 * 2 ^ k + rB / W) by
      have hdm := Nat.div_add_mod qB 2; (conv_lhs => rw [← hdm]); ring]
    rw [Nat.mul_add_div (by positivity : 0 < 2 * 2 ^ k)]
    have hsm : qB % 2 * 2 ^ k + rB / W < 2 * 2 ^ k := by
      rcases Nat.mod_two_eq_zero_or_one qB with h | h <;> rw [h] <;> omega
    rw [Nat.div_eq_of_lt hsm, add_zero]
  have hoff_k : j / W % 2 ^ (k + 1) = (qB % 2) * 2 ^ k + rB / W := by
    rw [hlane, pow_succ', show qB * 2 ^ k + rB / W = (2 * 2 ^ k) * (qB / 2) + (qB % 2 * 2 ^ k + rB / W) by
      have hdm := Nat.div_add_mod qB 2; (conv_lhs => rw [← hdm]); ring]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt]
    rcases Nat.mod_two_eq_zero_or_one qB with h | h <;> rw [h] <;> omega
  have hpow16 : 2 ^ (16 - k) = 2 * 2 ^ (15 - k) := by
    rw [← pow_succ']; congr 1; omega
  have hpow17 : 2 ^ (17 - k) = 4 * 2 ^ (15 - k) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
  have hsub2 : ∀ _ : 2 ≤ qB, j - B - B = (qB - 2) * B + rB := by
    intro hq2
    have : qB * B + rB = (qB - 2) * B + rB + B + B := by
      have hq : qB = (qB - 2) + 2 := by omega
      (conv_lhs => rw [hq]); ring
    rw [hj_eq, this]; omega
  -- Case 1: j >= 2^(15-k) * (4*B) (out of range!)
  by_cases hj_big : 2 ^ (15 - k) * (4 * B) ≤ j
  · have hqB_ge : 4 * 2 ^ (15 - k) ≤ qB := by
      have : 4 * 2 ^ (15 - k) * B ≤ j := by rw [← hpow17, ← htot]; exact hj_big
      exact (Nat.le_div_iff_mul_le hBpos).mpr this
    have hm1 : (stripeMask B (4 * B) (2 ^ (15 - k))).testBit j = false :=
      testBit_stripeMask_ge (by omega) hj_big
    have hrhs_false : (if j / W / 2 ^ (k + 1) < 2 ^ (16 - k) ∧ j / W % 2 ^ (k + 1) < 2 ^ k
        then orig.testBit ((j / W / 2 ^ (k + 1) * 2 ^ k + j / W % 2 ^ (k + 1)) * W + j % W) else false) = false := by
      rw [if_neg]; intro ⟨h1, _⟩; rw [hblk_k, hpow16] at h1; omega
    rw [hm1, Bool.and_false, Bool.false_or, hrhs_false]
    by_cases hge2 : 2 * B ≤ j
    · have h2 : (stripeMask B (4 * B) (2 ^ (15 - k))).testBit (j - B - B) = false := by
        by_cases h3 : 2 ^ (15 - k) * (4 * B) ≤ j - B - B
        · exact testBit_stripeMask_ge (by omega) h3
        · rw [testBit_stripeMask hBpos (by omega) (by omega)]
          have hpow_pos : 1 ≤ 2 ^ (15 - k) := Nat.one_le_pow _ 2 (by decide)
          have hqB2 : 2 ≤ qB := by omega
          have hsub_eq := hsub2 hqB2
          have hq_lt : qB < 4 * 2 ^ (15 - k) + 2 := by
            by_contra hge
            push Not at hge
            have : 4 * 2 ^ (15 - k) * B ≤ (qB - 2) * B :=
              Nat.mul_le_mul_right B (by omega)
            have : 2 ^ (15 - k) * (4 * B) ≤ j - B - B := by
              rw [htot, hpow17, hsub_eq]; omega
            exact h3 this
          have hmod : (j - B - B) % (4 * B) ≥ 2 * B := by
            have hq : qB - 2 = 4 * (2 ^ (15 - k) - 1) + (qB - 4 * 2 ^ (15 - k) + 2) := by omega
            have hrew : j - B - B = (4 * B) * (2 ^ (15 - k) - 1) +
                ((qB - 4 * 2 ^ (15 - k) + 2) * B + rB) := by
              rw [hsub_eq, hq]; ring
            have hlt4 : (qB - 4 * 2 ^ (15 - k) + 2) * B + rB < 4 * B := by
              have : qB - 4 * 2 ^ (15 - k) + 2 ≤ 3 := by omega
              have hmul := Nat.mul_le_mul_right B this
              omega
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt4]
            have : 2 ≤ qB - 4 * 2 ^ (15 - k) + 2 := by omega
            have hmul := Nat.mul_le_mul_right B this
            omega
          simp [show ¬ ((j - B - B) % (4 * B) < B) by omega]
      rw [h2, Bool.and_false, Bool.and_false, Bool.and_false]
    · by_cases h1B : B ≤ j
      · simp [h1B, show ¬ (B ≤ j - B) by omega]
      · simp [h1B]
  -- Case 2: j < 2^(15-k) * (4*B), so qB < 4 * 2^(15-k)!
  · push Not at hj_big
    have hqB_lt : qB < 4 * 2 ^ (15 - k) := by
      have : j < 4 * 2 ^ (15 - k) * B := by rw [← hpow17, ← htot]; exact hj_big
      exact (Nat.div_lt_iff_lt_mul hBpos).mpr this
    have hmod_j : j % (4 * B) = (qB % 4) * B + rB := by
      have hrew : j = (4 * B) * (qB / 4) + ((qB % 4) * B + rB) := by
        have hdm := Nat.div_add_mod qB 4
        rw [hj_eq]; (conv_lhs => rw [← hdm]); ring
      have hlt4 : (qB % 4) * B + rB < 4 * B := by
        have : qB % 4 ≤ 3 := by omega
        have := Nat.mul_le_mul_right B this
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt4]
    have hm1 : (stripeMask B (4 * B) (2 ^ (15 - k))).testBit j = decide (qB % 4 = 0) := by
      rw [testBit_stripeMask hBpos (by omega) hj_big, hmod_j]
      by_cases h0 : qB % 4 = 0
      · simp [h0, hrB]
      · have : 1 ≤ qB % 4 := by omega
        have := Nat.mul_le_mul_right B this
        simp [h0, show ¬ (qB % 4 * B + rB < B) by omega]
    -- Evaluate LHS for the 4 residues qB % 4 ∈ {0, 1, 2, 3}!
    have hqB_dm4 := Nat.div_add_mod qB 4
    have hqB_dm2 := Nat.div_add_mod qB 2
    have hqB_m2 : qB % 2 < 2 := Nat.mod_lt qB (by decide)
    have hq4 : qB % 4 = 0 ∨ qB % 4 = 1 ∨ qB % 4 = 2 ∨ qB % 4 = 3 := by omega
    rcases hq4 with h0 | h1 | h2 | h3
    · -- qB % 4 = 0: lo mask is true, hi shifted mask is false!
      have hm2 : (decide (j ≥ B) && (x.testBit (j - B) &&
          (decide (j - B ≥ B) && (stripeMask B (4 * B) (2 ^ (15 - k))).testBit (j - B - B)))) = false := by
        by_cases h2B : 2 * B ≤ j
        · have hsub_lt : j - B - B < 2 ^ (15 - k) * (4 * B) := by omega
          rw [testBit_stripeMask hBpos (by omega) hsub_lt]
          have hq2 : 2 ≤ qB := (Nat.le_div_iff_mul_le hBpos).mpr h2B
          have hsub_mod : (j - B - B) % (4 * B) = 2 * B + rB := by
            have hrem2 : (qB - 2) % 4 = 2 := by omega
            have hdm := Nat.div_add_mod (qB - 2) 4
            rw [hrem2] at hdm
            have hrew : j - B - B = (4 * B) * ((qB - 2) / 4) + (2 * B + rB) := by
              (conv_lhs => rw [hsub2 hq2, ← hdm]); ring
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hsub_mod, show decide (2 * B + rB < B) = false by simp; omega]
          simp
        · by_cases h1B : B ≤ j
          · simp [h1B, show ¬ (B ≤ j - B) by omega]
          · simp [h1B]
      rw [hm1, h0, show decide (0 = 0) = true by decide, Bool.and_true, hm2, Bool.or_false]
      rw [hinv j]
      have hdm4 := Nat.div_add_mod qB 4
      rw [h0, add_zero] at hdm4
      have hq4_eq : qB * 2 ^ k + rB / W = (4 * 2 ^ k) * (qB / 4) + rB / W := by
        (conv_lhs => rw [← hdm4]); ring
      have hrBW4 : rB / W < 4 * 2 ^ k := lt_of_lt_of_le hrBW (by omega)
      have hblk_k1 : j / W / 2 ^ (k + 2) = qB / 4 := by
        rw [hlane, show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, hq4_eq,
          Nat.mul_add_div (by positivity : 0 < 4 * 2 ^ k),
          Nat.div_eq_of_lt hrBW4, add_zero]
      have hoff_k1 : j / W % 2 ^ (k + 2) = rB / W := by
        rw [hlane, show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, hq4_eq,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hrBW4]
      have h1_ok : j / W / 2 ^ (k + 2) < 2 ^ (16 - (k + 1)) ∧ j / W % 2 ^ (k + 2) < 2 ^ (k + 1) := by
        rw [hblk_k1, hoff_k1, show 16 - (k + 1) = 15 - k by omega]
        exact ⟨by omega, by rw [pow_succ']; omega⟩
      have h2_ok : j / W / 2 ^ (k + 1) < 2 ^ (16 - k) ∧ j / W % 2 ^ (k + 1) < 2 ^ k := by
        rw [hblk_k, hoff_k, hpow16, show qB % 2 = 0 by omega, zero_mul, zero_add]
        exact ⟨by omega, hrBW⟩
      rw [if_pos h1_ok, if_pos h2_ok]
      congr 2
      rw [hblk_k1, hoff_k1, hblk_k, hoff_k, show qB % 2 = 0 by omega, zero_mul, zero_add,
        pow_succ']
      have : qB / 2 = 2 * (qB / 4) := by omega
      rw [this]; ring
    · -- qB % 4 = 1: both masks false, RHS has off >= 2^k so false!
      have hm2 : (decide (j ≥ B) && (x.testBit (j - B) &&
          (decide (j - B ≥ B) && (stripeMask B (4 * B) (2 ^ (15 - k))).testBit (j - B - B)))) = false := by
        by_cases h2B : 2 * B ≤ j
        · have hsub_lt : j - B - B < 2 ^ (15 - k) * (4 * B) := by omega
          rw [testBit_stripeMask hBpos (by omega) hsub_lt]
          have hq2 : 2 ≤ qB := (Nat.le_div_iff_mul_le hBpos).mpr h2B
          have hsub_mod : (j - B - B) % (4 * B) = 3 * B + rB := by
            have hrem3 : (qB - 2) % 4 = 3 := by omega
            have hdm := Nat.div_add_mod (qB - 2) 4
            rw [hrem3] at hdm
            have hrew : j - B - B = (4 * B) * ((qB - 2) / 4) + (3 * B + rB) := by
              (conv_lhs => rw [hsub2 hq2, ← hdm]); ring
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hsub_mod, show decide (3 * B + rB < B) = false by simp; omega]; simp
        · by_cases h1B : B ≤ j
          · simp [h1B, show ¬ (B ≤ j - B) by omega]
          · simp [h1B]
      rw [hm1, h1, show decide (1 = 0) = false by decide, Bool.and_false, hm2, Bool.or_false]
      rw [if_neg]; intro ⟨_, hoff⟩
      rw [hoff_k, show qB % 2 = 1 by omega, one_mul] at hoff
      exact Nat.not_lt.mpr (Nat.le_add_right _ _) hoff
    · -- qB % 4 = 2: lo mask is false, hi shifted mask is TRUE (reads x.testBit (j - B))!
      have hq2 : 2 ≤ qB := by omega
      have h2B : 2 * B ≤ j := by
        have := Nat.mul_le_mul_right B hq2
        omega
      have hsub_lt : j - B - B < 2 ^ (15 - k) * (4 * B) := by omega
      have hsub_mod : (j - B - B) % (4 * B) = rB := by
        have hrem0 : (qB - 2) % 4 = 0 := by omega
        have hdm := Nat.div_add_mod (qB - 2) 4
        rw [hrem0, add_zero] at hdm
        have hrew : j - B - B = (4 * B) * ((qB - 2) / 4) + rB := by
          (conv_lhs => rw [hsub2 hq2, ← hdm]); ring
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, h2, show decide (2 = 0) = false by decide, Bool.and_false, Bool.false_or,
        show decide (j ≥ B) = true by simp; omega, Bool.true_and,
        show decide (j - B ≥ B) = true by simp; omega, Bool.true_and,
        testBit_stripeMask hBpos (by omega) hsub_lt, hsub_mod,
        show decide (rB < B) = true by simp [hrB], Bool.and_true]
      rw [hinv (j - B)]
      have hjB_eq : j - B = (qB - 1) * B + rB := by
        have : qB * B + rB = (qB - 1) * B + rB + B := by
          have hq : qB = (qB - 1) + 1 := by omega
          (conv_lhs => rw [hq]); ring
        rw [hj_eq, this]; omega
      have hlaneB : (j - B) / W = (qB - 1) * 2 ^ k + rB / W := by
        rw [hjB_eq, show (qB - 1) * B = W * ((qB - 1) * 2 ^ k) by dsimp [B]; ring,
          Nat.mul_add_div hW]
      have hremWB : (j - B) % W = rB % W := by
        rw [hjB_eq, show (qB - 1) * B = W * ((qB - 1) * 2 ^ k) by dsimp [B]; ring,
          Nat.mul_add_mod]
      have hqB1_mod : (qB - 1) % 4 = 1 := by omega
      have hqB1_div : (qB - 1) / 4 = qB / 4 := by omega
      have hdm1 := Nat.div_add_mod (qB - 1) 4
      rw [hqB1_mod, hqB1_div] at hdm1
      have hqB1_eq : (qB - 1) * 2 ^ k + rB / W = (4 * 2 ^ k) * (qB / 4) + (2 ^ k + rB / W) := by
        (conv_lhs => rw [← hdm1]); ring
      have h2k_lt4 : 2 ^ k + rB / W < 4 * 2 ^ k := by omega
      have hblk_k1 : (j - B) / W / 2 ^ (k + 2) = qB / 4 := by
        rw [hlaneB, show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, hqB1_eq,
          Nat.mul_add_div (by positivity : 0 < 4 * 2 ^ k),
          Nat.div_eq_of_lt h2k_lt4, add_zero]
      have hoff_k1 : (j - B) / W % 2 ^ (k + 2) = 2 ^ k + rB / W := by
        rw [hlaneB, show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, hqB1_eq,
          Nat.mul_add_mod, Nat.mod_eq_of_lt h2k_lt4]
      have h1_ok : (j - B) / W / 2 ^ (k + 2) < 2 ^ (16 - (k + 1)) ∧
          (j - B) / W % 2 ^ (k + 2) < 2 ^ (k + 1) := by
        rw [hblk_k1, hoff_k1, show 16 - (k + 1) = 15 - k by omega]
        exact ⟨by omega, by rw [pow_succ']; omega⟩
      have h2_ok : j / W / 2 ^ (k + 1) < 2 ^ (16 - k) ∧ j / W % 2 ^ (k + 1) < 2 ^ k := by
        rw [hblk_k, hoff_k, hpow16, show qB % 2 = 0 by omega, zero_mul, zero_add]
        exact ⟨by omega, hrBW⟩
      rw [if_pos h1_ok, if_pos h2_ok]
      congr 2
      · rw [hblk_k1, hoff_k1, hblk_k, hoff_k, show qB % 2 = 0 by omega, zero_mul, zero_add, pow_succ']
        have : qB / 2 = 2 * (qB / 4) + 1 := by omega
        rw [this]; ring
      · rw [hremWB, hremW]
    · -- qB % 4 = 3: both masks false, RHS has off >= 2^k so false!
      have hq2 : 2 ≤ qB := by omega
      have h2B : 2 * B ≤ j := by
        have := Nat.mul_le_mul_right B hq2
        omega
      have hsub_lt : j - B - B < 2 ^ (15 - k) * (4 * B) := by omega
      have hsub_mod : (j - B - B) % (4 * B) = B + rB := by
        have hrem1 : (qB - 2) % 4 = 1 := by omega
        have hdm := Nat.div_add_mod (qB - 2) 4
        rw [hrem1] at hdm
        have hrew : j - B - B = (4 * B) * ((qB - 2) / 4) + (B + rB) := by
          (conv_lhs => rw [hsub2 hq2, ← hdm]); ring
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, h3, show decide (3 = 0) = false by decide, Bool.and_false, Bool.false_or,
        testBit_stripeMask hBpos (by omega) hsub_lt, hsub_mod,
        show decide (B + rB < B) = false by simp]
      simp only [Bool.and_false]
      rw [if_neg]; intro ⟨_, hoff⟩
      rw [hoff_k, show qB % 2 = 1 by omega, one_mul] at hoff
      exact Nat.not_lt.mpr (Nat.le_add_right _ _) hoff

lemma spread2xAux_inv {W k x orig : ℕ} (hW : 0 < W) (hk : k ≤ 16)
    (h : SpreadInv W k x orig) : SpreadInv W 0 (spread2xAux W k x) orig := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih => exact ih (by omega) (spreadInv_step hW (by omega) h)

lemma spread2x_testBit {W x : ℕ} (hW : 0 < W) (hx : x < 2 ^ (65536 * W)) (j : ℕ) :
    (spread2x W x).testBit j =
      if j / (2 * W) < 65536 ∧ j % (2 * W) < W then x.testBit (j / (2 * W) * W + j % (2 * W))
      else false := by
  have h0 := spread2xAux_inv hW le_rfl (spreadInv_start hW hx) j
  change (spread2x W x).testBit j = _ at h0
  rw [h0]
  have hdiv : j / W / 2 = j / (2 * W) := by
    rw [Nat.div_div_eq_div_mul, mul_comm W 2]
  have hlt_iff : j / W % 2 < 1 ↔ j % (2 * W) < W := by
    have hdm := Nat.div_add_mod j (2 * W)
    have hmod_lt : j % (2 * W) < 2 * W := Nat.mod_lt j (by omega)
    have hj_div : j / W = 2 * (j / (2 * W)) + j % (2 * W) / W := by
      have : j = W * (2 * (j / (2 * W))) + j % (2 * W) := by nlinarith
      conv_lhs => rw [this]
      rw [Nat.mul_add_div hW]
    rw [hj_div, Nat.mul_add_mod]
    have hq_lt : j % (2 * W) / W < 2 := (Nat.div_lt_iff_lt_mul hW).mpr (by omega)
    constructor
    · intro h
      have hz : j % (2 * W) / W = 0 := by omega
      exact (Nat.div_eq_zero_iff.mp hz).resolve_left (by omega)
    · intro h
      rw [Nat.div_eq_of_lt h]; omega
  have hrem_eq : j % (2 * W) < W → j % W = j % (2 * W) := by
    intro hlt
    have hdm := Nat.div_add_mod j (2 * W)
    have : j = W * (2 * (j / (2 * W))) + j % (2 * W) := by nlinarith
    conv_lhs => rw [this]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have h216 : (2 : ℕ) ^ 16 = 65536 := by decide
  simp only [Nat.sub_zero, zero_add, pow_zero, pow_one, mul_one, hdiv, h216]
  by_cases hc : j / (2 * W) < 65536 ∧ j % (2 * W) < W
  · have hc' : j / (2 * W) < 65536 ∧ j / W % 2 < 1 := ⟨hc.1, hlt_iff.mpr hc.2⟩
    have hoff0 : j / W % 2 = 0 := by omega
    rw [if_pos hc', if_pos hc, hoff0, add_zero, hrem_eq hc.2]
  · have hc' : ¬ (j / (2 * W) < 65536 ∧ j / W % 2 < 1) := by
      intro ⟨h1, h2⟩; exact hc ⟨h1, hlt_iff.mp h2⟩
    rw [if_neg hc', if_neg hc]

private lemma lt_two_pow_of_testBit_false {n k : ℕ} (h : ∀ j ≥ k, n.testBit j = false) :
    n < 2 ^ k := by
  induction k generalizing n with
  | zero =>
    have h0 : n = 0 := Nat.eq_of_testBit_eq fun j => by
      rw [h j (Nat.zero_le _), Nat.zero_testBit]
    omega
  | succ k ih =>
    have hdiv : n / 2 < 2 ^ k := ih fun j hj => by
      rw [← Nat.testBit_succ]; exact h (j + 1) (by omega)
    rw [pow_succ]; omega

lemma spread2x_lt {W x : ℕ} (hW : 0 < W) (hx : x < 2 ^ (65536 * W)) :
    spread2x W x < 2 ^ (65536 * (2 * W)) := by
  apply lt_two_pow_of_testBit_false
  intro j hj
  rw [spread2x_testBit hW hx]
  rw [if_neg]
  intro ⟨h1, _⟩
  have : 65536 ≤ j / (2 * W) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  omega

lemma expand4to16_cell {x i : ℕ} (hx : x < 16 ^ 65536) (hi : i < 65536) :
    cell (expand4to16 x) i = cell4 x i := by
  have h16pow : (16 : ℕ) ^ 65536 = 2 ^ (65536 * 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, mul_comm]
  have hx4 : x < 2 ^ (65536 * 4) := h16pow ▸ hx
  have hs4 : spread2x 4 x < 2 ^ (65536 * 8) := by
    have h := spread2x_lt (by decide : 0 < 4) hx4
    rw [show (2 : ℕ) * 4 = 8 by decide] at h
    exact h
  apply Nat.eq_of_testBit_eq
  intro r
  rw [cell_bits, cell4_bits, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hr16 : r < 16
  · rw [decide_eq_true hr16, Bool.true_and]
    unfold expand4to16
    rw [spread2x_testBit (by decide : 0 < 8) hs4]
    have hdiv16 : (16 * i + r) / 16 = i := by
      rw [Nat.mul_add_div (by decide : 0 < 16), Nat.div_eq_of_lt hr16, add_zero]
    have hmod16 : (16 * i + r) % 16 = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr16]
    rw [show 2 * 8 = 16 by decide, hdiv16, hmod16]
    by_cases hr4 : r < 4
    · rw [decide_eq_true hr4, Bool.true_and, if_pos ⟨hi, by omega⟩]
      rw [spread2x_testBit (by decide : 0 < 4) hx4]
      have hdiv8 : (i * 8 + r) / 8 = i := by
        rw [mul_comm i 8, Nat.mul_add_div (by decide : 0 < 8), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod8 : (i * 8 + r) % 8 = r := by
        rw [mul_comm i 8, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [show 2 * 4 = 8 by decide, hdiv8, hmod8, if_pos ⟨hi, hr4⟩, mul_comm i 4]
    · rw [decide_eq_false hr4, Bool.false_and]
      by_cases hr8 : r < 8
      · rw [if_pos ⟨hi, hr8⟩, spread2x_testBit (by decide : 0 < 4) hx4]
        have hmod8 : (i * 8 + r) % 8 = r := by
          rw [mul_comm i 8, Nat.mul_add_mod, Nat.mod_eq_of_lt hr8]
        rw [show 2 * 4 = 8 by decide, hmod8, if_neg (by omega)]
      · rw [if_neg (by omega)]
  · rw [decide_eq_false hr16, decide_eq_false (by omega), Bool.false_and, Bool.false_and]

end FareyThinV2

end DigitsMod

section WeightsMod

open Finset
namespace FareyWide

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

def sieveWeight (primesY : Finset ℕ) (r Y : ℕ) (ℓ : ℕ) : ℝ :=
  V210 ℓ - (∑ pr ∈ primesY, fPrime pr ℓ) - (r : ℝ) / (Y : ℝ)

end FareyWide

end WeightsMod

section WeightTileMod

/-!
Two-sided chained `BlockBound` weight-tile verifier at scale `M = 5040` (`2*M = 10080`,
midpoint `B = 4000`) for A262669 thin-strip charts.

Parameterized by `WConfig` so ONE verified engine covers both:
- `cfg503` (`Pv = 503`, `alpha_M = 3010`, `16,600` tiles = `996,996,000` levels) for `(8M, 20M)`
- `cfg1009` (`Pv = 1009`, `alpha_M = 3025`, `4,800` tiles = `288,288,000` levels) for `(160k, 8M]`

Untrusted parallel prefix scans (`scanFwd`/`scanBwd` + `patchLow48`) propose the centered carry
`x` and the four `BlockBound` positive/negative carries `(yp_k, yn_k)`. The soundness proof reads
ONLY the cell-by-cell inequalities verified by `higher16` and the scalar states threaded by `WChain`.
-/

namespace FareyThinV2

def wheel210 : List ℕ :=
  [210, 105, 140, 105, 168, 70, 180, 105, 140, 84, 210, 70, 210, 90, 112, 105, 210, 70, 210, 84,
   120, 105, 210, 70, 168, 105, 140, 90, 210, 56, 210, 105, 140, 105, 144, 70, 210, 105, 140, 84,
   210, 60, 210, 105, 112, 105, 210, 70, 180, 84, 140, 105, 210, 70, 168, 90, 140, 105, 210, 56,
   210, 105, 120, 105, 168, 70, 210, 105, 140, 72, 210, 70, 210, 105, 112, 105, 180, 70, 210, 84,
   140, 105, 210, 60, 168, 105, 140, 105, 210, 56, 180, 105, 140, 105, 168, 70, 210, 90, 140, 84,
   210, 70, 210, 105, 96, 105, 210, 70, 210, 84, 140, 90, 210, 70, 168, 105, 140, 105, 180, 56,
   210, 105, 140, 105, 168, 60, 210, 105, 140, 84, 210, 70, 180, 105, 112, 105, 210, 70, 210, 72,
   140, 105, 210, 70, 168, 105, 120, 105, 210, 56, 210, 105, 140, 90, 168, 70, 210, 105, 140, 84,
   180, 70, 210, 105, 112, 105, 210, 60, 210, 84, 140, 105, 210, 70, 144, 105, 140, 105, 210, 56,
   210, 90, 140, 105, 168, 70, 210, 105, 120, 84, 210, 70, 210, 105, 112, 90, 210, 70, 210, 84,
   140, 105, 180, 70, 168, 105, 140, 105, 210, 48]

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

structure WState where
  x : ℕ
  yp0 : ℕ
  yn0 : ℕ
  yp1 : ℕ
  yn1 : ℕ
  yp2 : ℕ
  yn2 : ℕ
  yp3 : ℕ
  yn3 : ℕ

def wStateInit : WState := ⟨4000, 0, 0, 0, 0, 0, 0, 0, 0⟩

def WState.eqb (a b : WState) : Bool :=
  Nat.beq a.x b.x &&
  Nat.beq a.yp0 b.yp0 && Nat.beq a.yn0 b.yn0 &&
  Nat.beq a.yp1 b.yp1 && Nat.beq a.yn1 b.yn1 &&
  Nat.beq a.yp2 b.yp2 && Nat.beq a.yn2 b.yn2 &&
  Nat.beq a.yp3 b.yp3 && Nat.beq a.yn3 b.yn3

lemma WState.eqb_iff {a b : WState} : a.eqb b = true ↔ a = b := by
  cases a; cases b
  simp only [WState.eqb, Bool.and_eq_true, Nat.beq_eq, WState.mk.injEq]
  tauto

def WState.valid (cfg : WConfig) (st : WState) : Prop :=
  cfg.minX ≤ st.x ∧ st.x ≤ cfg.maxX ∧
  st.yp0 ≤ cfg.capB0 ∧ st.yn0 ≤ cfg.capB0 ∧
  st.yp1 ≤ cfg.capB1 ∧ st.yn1 ≤ cfg.capB1 ∧
  st.yp2 ≤ cfg.capB2 ∧ st.yn2 ≤ cfg.capB2 ∧
  st.yp3 ≤ cfg.capB3 ∧ st.yn3 ≤ cfg.capB3

/-! ## Packed constants and prime layers (`M = 5040`, `B = 4000`) -/

def packWheel24 : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add (Nat.mul 24 x) (Nat.shiftLeft (packWheel24 xs) 16)

def valVec : ℕ := Nat.mul (packWheel24 wheel210) (Nat.div (lowmask16 size) (lowmask16 210))
def valVec2 : ℕ := Nat.mul 2 valVec
def halfmask16 : ℕ := Nat.mul 2147418112 (Nat.div (lowmask16 size) 4294967295)
def mask13 : ℕ := Nat.mul 8191 ones16
def mask14 : ℕ := Nat.mul 16383 ones16
def flatB : ℕ := Nat.mul 4000 ones16
def flatA0 : ℕ := Nat.mul 806 ones16
def flatA1 : ℕ := Nat.mul 1210 ones16
def flatA2 : ℕ := Nat.mul 2016 ones16
def flatA3 : ℕ := Nat.mul 2620 ones16
def flatBA0 : ℕ := Nat.mul 4806 ones16
def flatBA1 : ℕ := Nat.mul 5210 ones16
def flatBA2 : ℕ := Nat.mul 6016 ones16
def flatBA3 : ℕ := Nat.mul 6620 ones16

def fineW (p : ℕ) : ℕ := Nat.add (Nat.div 5039 p) 1

def layerW (p : ℕ) : ℕ :=
  Nat.mul (fineW p) (Nat.div (lowmask16 (Nat.mul (Nat.add (Nat.div size p) 2) p)) (lowmask16 p))

def mkWLays (L : List ℕ) : List (ℕ × ℕ) := L.map (fun p => (p, layerW p))

def sumWLays (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, lay) :: rest =>
    Nat.add (Nat.shiftRight lay (Nat.mul 16 (Nat.add (Nat.mod m p) 1))) (sumWLays m rest)

def priceW (fAlpha : ℕ) (lays : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  let v := Nat.land (sumWLays m lays) (lowmask16 size)
  Nat.add fAlpha (Nat.sub v (Nat.land (Nat.shiftRight v 1) halfmask16))

/-! ## Untrusted witness proposer + verified local transition checks -/

def clampLow (cand cost2 val2 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, prev, sh =>
    let c := Nat.land (Nat.shiftRight cand sh) 65535
    let p2 := Nat.land (Nat.shiftRight cost2 sh) 65535
    let v2 := Nat.land (Nat.shiftRight val2 sh) 65535
    let req := Nat.sub (Nat.add prev p2) v2
    let xj := bif Nat.ble c req then req else c
    Nat.add xj (Nat.shiftLeft (clampLow cand cost2 val2 k xj (Nat.add sh 16)) 16)

def patchLow48 (cand cost2 val2 prev0 : ℕ) : ℕ :=
  let lo := clampLow cand cost2 val2 48 prev0 0
  Nat.add lo (Nat.shiftLeft (Nat.shiftRight cand (Nat.mul 16 48)) (Nat.mul 16 48))

def scanFwdCap (p v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (pos16 p v, pos16 v p)
  | k + 1 =>
    let z := scanFwdCap p v k
    let x := pushL z.1 (Nat.shiftLeft 1 k)
    let y := pushL z.2 (Nat.shiftLeft 1 k)
    let b := Nat.add y (pos16 z.2 x)
    (Nat.add z.1 (pos16 x z.2), Nat.sub mask14 (pos16 mask14 b))

def scanBwdCap (p v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (pos16 p v, pos16 v p)
  | k + 1 =>
    let z := scanBwdCap p v k
    let x := pushR z.1 (Nat.shiftLeft 1 k)
    let y := pushR z.2 (Nat.shiftLeft 1 k)
    let b := Nat.add y (pos16 z.2 x)
    (Nat.add z.1 (pos16 x z.2), Nat.sub mask14 (pos16 mask14 b))

def guessX (depthX prev0 p p2 : ℕ) : ℕ :=
  let dfwd := (scanFwdCap p valVec depthX).1
  let dbwd := pushR (scanBwdCap p valVec depthX).1 1
  let cand := Nat.land (Nat.sub (Nat.add flatB dfwd) dbwd) mask13
  Nat.land (patchLow48 cand p2 valVec2 prev0) mask13

def guessYp (fA depth py0 prevX : ℕ) : ℕ :=
  Nat.land (scanFwdCap (Nat.add flatB py0) (Nat.add prevX fA) depth).1 mask14

def guessYn (fBA depth ny0 prevX : ℕ) : ℕ :=
  Nat.land (scanFwdCap (Nat.add prevX ny0) fBA depth).1 mask14

structure WPre where
  lays : List (ℕ × ℕ)
  fAlpha : ℕ
  depthX : ℕ
  fMinX : ℕ
  fMaxX : ℕ
  fCap0 : ℕ
  fCap1 : ℕ
  fCap2 : ℕ
  fCap3 : ℕ

def mkWPre (cfg : WConfig) : WPre :=
  ⟨mkWLays cfg.primes,
   Nat.mul cfg.alphaM ones16,
   cfg.depthX,
   Nat.mul cfg.minX ones16,
   Nat.mul cfg.maxX ones16,
   Nat.mul cfg.capB0 ones16,
   Nat.mul cfg.capB1 ones16,
   Nat.mul cfg.capB2 ones16,
   Nat.mul cfg.capB3 ones16⟩

def bbCheck (fA fBA fCap depth py0 ny0 prevX : ℕ) : Bool × ℕ × ℕ :=
  let yp := guessYp fA depth py0 prevX
  let yn := guessYn fBA depth ny0 prevX
  let okp := higher16 fCap yp &&
    higher16 (Nat.add (Nat.add yp prevX) fA) (Nat.add (prevWith py0 yp) flatB)
  let okn := higher16 fCap yn &&
    higher16 (Nat.add yn fBA) (Nat.add (prevWith ny0 yn) prevX)
  (okp && okn, lastCell yp, lastCell yn)

def wStepPre (pre : WPre) (m : ℕ) (st : WState) : Bool × WState :=
  let p := priceW pre.fAlpha pre.lays m
  let p2 := Nat.mul 2 p
  let x := guessX pre.depthX st.x p p2
  let prevX := prevWith st.x x
  let okX := higher16 pre.fMaxX x && higher16 x pre.fMinX &&
    higher16 (Nat.add x valVec2) (Nat.add prevX p2)
  let r0 := bbCheck flatA0 flatBA0 pre.fCap0 6 st.yp0 st.yn0 prevX
  let r1 := bbCheck flatA1 flatBA1 pre.fCap1 5 st.yp1 st.yn1 prevX
  let r2 := bbCheck flatA2 flatBA2 pre.fCap2 3 st.yp2 st.yn2 prevX
  let r3 := bbCheck flatA3 flatBA3 pre.fCap3 2 st.yp3 st.yn3 prevX
  let ok := okX && r0.1 && r1.1 && r2.1 && r3.1
  (ok, ⟨lastCell x, r0.2.1, r0.2.2, r1.2.1, r1.2.2, r2.2.1, r2.2.2, r3.2.1, r3.2.2⟩)

def wRunAux (pre : WPre) (a : ℕ) : ℕ → WState → Bool × WState
  | 0, st => (true, st)
  | k + 1, st =>
    let r := wRunAux pre a k st
    bif r.1 then wStepPre pre (Nat.mul (Nat.add a k) size) r.2 else (false, r.2)

def wRunChunk (cfg : WConfig) (a k : ℕ) (s0 s1 : WState) : Bool :=
  let r := wRunAux (mkWPre cfg) a k s0
  r.1 && s1.eqb r.2

/-! ## Inductive chain predicate and chunk composition -/

def WChain (cfg : WConfig) : ℕ → ℕ → WState → WState → Prop
  | _, 0, s0, s1 => s0 = s1
  | a, k + 1, s0, s2 =>
    ∃ s1, WChain cfg a k s0 s1 ∧ wStepPre (mkWPre cfg) ((a + k) * size) s1 = (true, s2)

lemma wChain_of_runAux {cfg : WConfig} {a k : ℕ} {s0 s1 : WState}
    (h : wRunAux (mkWPre cfg) a k s0 = (true, s1)) : WChain cfg a k s0 s1 := by
  induction k generalizing s1 with
  | zero =>
    simp only [wRunAux, Prod.mk.injEq, true_and] at h
    exact h
  | succ k ih =>
    simp only [wRunAux] at h
    cases hr : wRunAux (mkWPre cfg) a k s0 with
    | mk ok sm =>
      rw [hr] at h
      cases ok with
      | false => simp at h
      | true =>
        simp only [cond_true] at h
        exact ⟨sm, ih hr, h⟩

lemma wChain_of_chunk {cfg : WConfig} {a k : ℕ} {s0 s1 : WState}
    (h : wRunChunk cfg a k s0 s1 = true) : WChain cfg a k s0 s1 := by
  unfold wRunChunk at h
  cases hr : wRunAux (mkWPre cfg) a k s0 with
  | mk ok sf =>
    rw [hr, Bool.and_eq_true, WState.eqb_iff] at h
    rcases h with ⟨rfl, rfl⟩
    exact wChain_of_runAux hr

lemma wChain_trans {cfg : WConfig} {a k1 k2 : ℕ} {s0 s1 s2 : WState}
    (h1 : WChain cfg a k1 s0 s1) (h2 : WChain cfg (a + k1) k2 s1 s2) :
    WChain cfg a (k1 + k2) s0 s2 := by
  induction k2 generalizing s2 with
  | zero =>
    simp only [WChain] at h2
    subst h2; exact h1
  | succ k2 ih =>
    obtain ⟨sm, hm, hstep⟩ := h2
    rw [show k1 + (k2 + 1) = (k1 + k2) + 1 by omega]
    exact ⟨sm, ih hm, by rwa [add_assoc] at hstep⟩

/-! ## Soundness of cell decoding and verified inequalities -/

def chargeW (l p : ℕ) : ℕ := if p ∣ l then fineW p else 0
def lossW (cfg : WConfig) (l : ℕ) : ℕ := (cfg.primes.map (chargeW l)).sum
def penaltyW (cfg : WConfig) (l : ℕ) : ℕ :=
  lossW cfg l - if 2 ∣ l then lossW cfg l / 2 else 0
def baseValueW (l : ℕ) : ℕ := cell (packWheel24 wheel210) ((l - 1) % 210)
def costW (cfg : WConfig) (l : ℕ) : ℕ := cfg.alphaM + penaltyW cfg l

structure WConfigOk (cfg : WConfig) : Prop where
  pos_primes : ∀ p ∈ cfg.primes, 0 < p
  sum_fine_le : (cfg.primes.map fineW).sum ≤ 5300
  alpha_le : cfg.alphaM ≤ 3050
  minX_le_maxX : cfg.minX ≤ cfg.maxX
  maxX_le : cfg.maxX ≤ 8000
  cap0_le : cfg.capB0 ≤ 15500
  cap1_le : cfg.capB1 ≤ 15500
  cap2_le : cfg.capB2 ≤ 15500
  cap3_le : cfg.capB3 ≤ 15500

lemma cfg503_ok : WConfigOk cfg503 := by
  refine ⟨?_, by decide +kernel, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  have h : primes503.all (fun p => decide (0 < p)) = true := by decide +kernel
  simpa [cfg503] using h

lemma cfg1009_ok : WConfigOk cfg1009 := by
  refine ⟨?_, by decide +kernel, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  have h : primes1009.all (fun p => decide (0 < p)) = true := by decide +kernel
  simpa [cfg1009] using h

private lemma partW_cell {p i : ℕ} (m : ℕ) (hp : 0 < p) (hi : i < size) :
    cell (Nat.shiftRight (layerW p) (Nat.mul 16 (Nat.add (Nat.mod m p) 1))) i =
      chargeW (m + i + 1) p := by
  have h : m % p + 1 + i < (size / p + 2) * p := by
    have := Nat.mod_add_div size p
    have h1 := Nat.mod_lt m hp
    have h2 := Nat.mod_lt size hp
    rw [add_mul, mul_comm (size / p)]
    omega
  have hsmall : fineW p < 65536 := by
    change 5039 / p + 1 < 65536
    have := Nat.div_le_self 5039 p
    omega
  have hpw : fineW p < 65536 ^ p := hsmall.trans_le
    (by simpa using Nat.pow_le_pow_right (show 0 < (65536 : ℕ) by decide) hp)
  rw [cell_shift]
  change cell (copies16 (fineW p) p (size / p + 2)) (m % p + 1 + i) = _
  rw [rep16_cell hp hpw h, add_assoc, Nat.mod_add_mod, add_comm 1 i, ← add_assoc, chargeW]
  simp only [Nat.dvd_iff_mod_eq_zero]
  split
  next hz => rw [hz, cell_atZero, Nat.mod_eq_of_lt hsmall]
  next hz =>
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [hj, cell_next, Nat.div_eq_of_lt hsmall]
    simp [cell]

private lemma sumWLays_cell {L : List ℕ} (m : ℕ) (hL : ∀ p ∈ L, 0 < p)
    (hs : (L.map fineW).sum ≤ 5300) {i : ℕ} (hi : i < size) :
    cell (sumWLays m (mkWLays L)) i = (L.map (chargeW (m + i + 1))).sum ∧
    cell (sumWLays m (mkWLays L)) i ≤ (L.map fineW).sum := by
  induction L generalizing i with
  | nil => simp [cell, sumWLays, mkWLays]
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, mkWLays, sumWLays] at hs ⊢
    have hp : 0 < p := hL p (List.mem_cons_self ..)
    have hq : ∀ q ∈ L, 0 < q := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hl (j : ℕ) (hj : j < size) := ih hq (by omega) hj
    have hb : ∀ l, chargeW l p ≤ fineW p := by intro l; unfold chargeW; split <;> omega
    change cell (Nat.shiftRight (layerW p) (Nat.mul 16 (Nat.add (Nat.mod m p) 1)) +
      sumWLays m (mkWLays L)) i = _ ∧
      cell (Nat.shiftRight (layerW p) (Nat.mul 16 (Nat.add (Nat.mod m p) 1)) +
      sumWLays m (mkWLays L)) i ≤ _
    rw [cell_add, partW_cell m hp hi]
    · exact ⟨by rw [(hl i hi).1], Nat.add_le_add (hb _) (hl i hi).2⟩
    · intro j hj
      have hh := hj.trans_lt hi
      rw [partW_cell m hp hh]
      exact (Nat.add_le_add (hb _) (hl j hh).2).trans_lt (by omega)

private lemma halfmask16_cell {i : ℕ} (hi : i < size) :
    cell halfmask16 i = if i % 2 = 1 then 32767 else 0 := by
  have h := rep16_cell (k := 2) (n := size / 2) (x := 2147418112) (i := i)
    (by decide) (by decide) (by rw [show size / 2 * 2 = size by decide]; exact hi)
  rw [copies16, show size / 2 * 2 = size by decide] at h
  change cell (2147418112 * (lowmask16 size / lowmask16 2)) i = _
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one i with he | he <;> rw [he] <;> decide

set_option maxRecDepth 16384 in
lemma valVec_cell {m i : ℕ} (hm : 210 ∣ m) (hi : i < size) :
    cell valVec i = baseValueW (m + i + 1) ∧ cell valVec i ≤ 5040 := by
  have hb : packWheel24 wheel210 < 65536 ^ 210 := by decide +kernel
  have h := rep16_cell (k := 210) (n := 286) (x := packWheel24 wheel210) (i := i)
    (by decide) hb (by rw [show 286 * 210 = size by decide]; exact hi)
  rw [copies16, show 286 * 210 = size by decide] at h
  have hh : ∀ j : Fin 210, cell (packWheel24 wheel210) j.val ≤ 5040 := by decide +kernel
  have he : (m + i + 1 - 1) % 210 = i % 210 := by
    rw [Nat.add_sub_cancel, Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, zero_add, Nat.mod_mod]
  unfold baseValueW
  rw [he]
  unfold valVec
  change cell (packWheel24 wheel210 * (lowmask16 size / lowmask16 210)) i = _ ∧
    cell (packWheel24 wheel210 * (lowmask16 size / lowmask16 210)) i ≤ 5040
  rw [h]
  exact ⟨rfl, hh ⟨i % 210, Nat.mod_lt _ (by decide)⟩⟩

private lemma cell_mul2 {x i b : ℕ} (hb : b ≤ 5040) (hx : cell x i = b)
    (h : ∀ j ≤ i, cell x j ≤ 5040) :
    cell (Nat.mul 2 x) i = 2 * b ∧ cell (Nat.mul 2 x) i ≤ 10080 := by
  change cell (2 * x) i = 2 * b ∧ cell (2 * x) i ≤ 10080
  rw [cell_mul_const (fun j hj => by have := h j hj; omega), hx]
  exact ⟨rfl, by omega⟩

lemma valVec2_cell {m i : ℕ} (hm : 210 ∣ m) (hi : i < size) :
    cell valVec2 i = 2 * baseValueW (m + i + 1) ∧ cell valVec2 i ≤ 10080 := by
  have hv := valVec_cell hm hi
  dsimp only [valVec2]
  exact cell_mul2 (x := valVec) (hv.1 ▸ hv.2) hv.1 (fun j hj => (valVec_cell hm (hj.trans_lt hi)).2)

lemma priceW_cell {cfg : WConfig} (hok : WConfigOk cfg) {m i : ℕ} (hm : 2 ∣ m) (hi : i < size) :
    cell (priceW (Nat.mul cfg.alphaM ones16) (mkWLays cfg.primes) m) i = costW cfg (m + i + 1) ∧
    cell (priceW (Nat.mul cfg.alphaM ones16) (mkWLays cfg.primes) m) i ≤ 8350 := by
  let v := trim16 (sumWLays m (mkWLays cfg.primes))
  let u := Nat.land (Nat.shiftRight v 1) halfmask16
  have hv : ∀ j < size, cell v j = lossW cfg (m + j + 1) ∧ cell v j ≤ 5300 := by
    intro j hj
    dsimp [v]
    rw [trim16_eq hj]
    have h := sumWLays_cell m hok.pos_primes hok.sum_fine_le hj
    exact ⟨h.1, h.2.trans hok.sum_fine_le⟩
  have hu : ∀ j < size, cell u j = if 2 ∣ m + j + 1 then cell v j / 2 else 0 := by
    intro j hj
    unfold u
    rw [cell_land, halfmask16_cell hj]
    by_cases h : j % 2 = 1
    · rw [if_pos h, if_pos (show 2 ∣ m + j + 1 by omega), cell_half]
    · rw [if_neg h, if_neg (show ¬ 2 ∣ m + j + 1 by omega), Nat.and_zero]
  have hle : u ≤ v := by
    refine Nat.and_le_left.trans ?_
    change v >>> 1 ≤ v
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _
  have hs : ∀ j < size, cell (v - u) j = cell v j - cell u j := by
    intro j hj
    apply cell_sub hle
    intro r hr
    rw [hu r (hr.trans_lt hj)]
    split <;> omega
  have halpha := hok.alpha_le
  change cell (Nat.mul cfg.alphaM ones16 + (v - u)) i = _ ∧
    cell (Nat.mul cfg.alphaM ones16 + (v - u)) i ≤ _
  rw [cell_add, flat16_cell hi (by omega), hs i hi]
  · have := (hv i hi).2
    exact ⟨by rw [hu i hi, (hv i hi).1]; rfl, by omega⟩
  · intro j hj
    have hh := hj.trans_lt hi
    rw [flat16_cell hh (by omega), hs j hh]
    have := (hv j hh).2
    omega

private lemma bbCheck_sound {a2 capB depth py0 ny0 prevX : ℕ} {py1 ny1 : ℕ}
    (ha2 : a2 ≤ 2700) (hcap : capB ≤ 15500)
    (hpy0 : py0 ≤ capB) (hny0 : ny0 ≤ capB)
    (hpx : ∀ i < size, cell prevX i ≤ 8000)
    (hok : bbCheck (Nat.mul a2 ones16) (Nat.mul (4000 + a2) ones16) (Nat.mul capB ones16)
      depth py0 ny0 prevX = (true, py1, ny1)) :
    let yp := guessYp (Nat.mul a2 ones16) depth py0 prevX
    let yn := guessYn (Nat.mul (4000 + a2) ones16) depth ny0 prevX
    py1 = cell yp (size - 1) ∧ ny1 = cell yn (size - 1) ∧
    (∀ i < size, cell yp i ≤ capB ∧ cell yn i ≤ capB ∧
      cell (prevWith py0 yp) i + 4000 ≤ cell yp i + cell prevX i + a2 ∧
      cell (prevWith ny0 yn) i + cell prevX i ≤ cell yn i + (4000 + a2)) := by
  unfold bbCheck at hok
  simp only [Prod.mk.injEq, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hcp, htp⟩, ⟨hcn, htn⟩⟩, hpy1, hny1⟩ := hok
  set yp := guessYp (Nat.mul a2 ones16) depth py0 prevX
  set yn := guessYn (Nat.mul (4000 + a2) ones16) depth ny0 prevX
  have hyp_raw : ∀ i < size, cell yp i ≤ 16383 := fun i hi => by
    dsimp only [yp, guessYp]
    rw [cell_land, show cell mask14 i = 16383 from flat16_cell hi (by decide)]
    exact Nat.and_le_right
  have hyn_raw : ∀ i < size, cell yn i ≤ 16383 := fun i hi => by
    dsimp only [yn, guessYn]
    rw [cell_land, show cell mask14 i = 16383 from flat16_cell hi (by decide)]
    exact Nat.and_le_right
  have hyp_cap : ∀ i < size, cell yp i ≤ capB := fun i hi => by
    have h1 := high16_ok (fun j hj => by rw [flat16_cell hj (by omega)]; omega)
      (fun j hj => (hyp_raw j hj).trans_lt (by decide)) hcp hi
    rwa [flat16_cell hi (by omega)] at h1
  have hyn_cap : ∀ i < size, cell yn i ≤ capB := fun i hi => by
    have h1 := high16_ok (fun j hj => by rw [flat16_cell hj (by omega)]; omega)
      (fun j hj => (hyn_raw j hj).trans_lt (by decide)) hcn hi
    rwa [flat16_cell hi (by omega)] at h1
  have hpyp_cap : ∀ i < size, cell (prevWith py0 yp) i ≤ capB := fun i hi => by
    rw [prevWith_cell (by omega) hi]
    split; · exact hpy0
    · exact hyp_cap _ (by omega)
  have hpyn_cap : ∀ i < size, cell (prevWith ny0 yn) i ≤ capB := fun i hi => by
    rw [prevWith_cell (by omega) hi]
    split; · exact hny0
    · exact hyn_cap _ (by omega)
  refine ⟨by rw [← hpy1, lastCell_eq], by rw [← hny1, lastCell_eq], fun i hi => ?_⟩
  refine ⟨hyp_cap i hi, hyn_cap i hi, ?_, ?_⟩
  · -- yp + prevX + a2 >= prevWith py0 yp + 4000
    have hlhs : ∀ j < size, cell (Nat.add (Nat.add yp prevX) (Nat.mul a2 ones16)) j =
        cell yp j + cell prevX j + a2 := fun j hj => by
      have h1 : ∀ r ≤ j, cell yp r + cell prevX r < 65536 := fun r hr => by
        have := hyp_cap r (hr.trans_lt hj); have := hpx r (hr.trans_lt hj); omega
      change cell ((yp + prevX) + Nat.mul a2 ones16) j = _
      rw [cell_add, cell_add h1, flat16_cell hj (by omega)]
      intro r hr
      have hrj := hr.trans_lt hj
      rw [cell_add (fun s hs => h1 s (hs.trans hr)), flat16_cell hrj (by omega)]
      have := hyp_cap r hrj; have := hpx r hrj; omega
    have hrhs : ∀ j < size, cell (Nat.add (prevWith py0 yp) flatB) j =
        cell (prevWith py0 yp) j + 4000 := fun j hj => by
      change cell (prevWith py0 yp + Nat.mul 4000 ones16) j = _
      rw [cell_add, flat16_cell hj (by decide)]
      intro r hr
      have hrj := hr.trans_lt hj
      rw [flat16_cell hrj (by decide)]
      have := hpyp_cap r hrj; omega
    have hle := high16_ok
      (fun j hj => by rw [hlhs j hj]; have := hyp_cap j hj; have := hpx j hj; omega)
      (fun j hj => by rw [hrhs j hj]; have := hpyp_cap j hj; omega) htp hi
    rw [hlhs i hi, hrhs i hi] at hle
    exact hle
  · -- yn + (4000 + a2) >= prevWith ny0 yn + prevX
    have hlhs : ∀ j < size, cell (Nat.add yn (Nat.mul (4000 + a2) ones16)) j =
        cell yn j + (4000 + a2) := fun j hj => by
      change cell (yn + Nat.mul (4000 + a2) ones16) j = _
      rw [cell_add, flat16_cell hj (by omega)]
      intro r hr
      have hrj := hr.trans_lt hj
      rw [flat16_cell hrj (by omega)]
      have := hyn_cap r hrj; omega
    have hrhs : ∀ j < size, cell (Nat.add (prevWith ny0 yn) prevX) j =
        cell (prevWith ny0 yn) j + cell prevX j := fun j hj => by
      change cell (prevWith ny0 yn + prevX) j = _
      rw [cell_add]
      intro r hr
      have hrj := hr.trans_lt hj
      have := hpyn_cap r hrj; have := hpx r hrj; omega
    have hle := high16_ok
      (fun j hj => by rw [hlhs j hj]; have := hyn_cap j hj; omega)
      (fun j hj => by rw [hrhs j hj]; have := hpyn_cap j hj; have := hpx j hj; omega) htn hi
    rw [hlhs i hi, hrhs i hi] at hle
    exact hle

/-! ## Global carry sequences extracted from a verified `WChain` -/

/-- Exact scalar state entering tile `t` along a chain starting from `wStateInit` at tile 0. -/
def tileInState (cfg : WConfig) (t : ℕ) : WState :=
  (wRunAux (mkWPre cfg) 0 t wStateInit).2

lemma wRunAux_of_wChain {cfg : WConfig} {k : ℕ} {st : WState}
    (h : WChain cfg 0 k wStateInit st) :
    wRunAux (mkWPre cfg) 0 k wStateInit = (true, st) := by
  induction k generalizing st with
  | zero =>
    simp only [WChain] at h
    rw [wRunAux, h]
  | succ k ih =>
    obtain ⟨sm, hm, hstep⟩ := h
    rw [wRunAux, ih hm]
    have hmul : Nat.mul (Nat.add 0 k) size = (0 + k) * size := rfl
    simp only [cond_true, hmul]
    exact hstep

lemma wStep_at_tile {cfg : WConfig} {K t : ℕ} {stK : WState}
    (hc : WChain cfg 0 K wStateInit stK) (ht : t < K) :
    wStepPre (mkWPre cfg) (t * size) (tileInState cfg t) = (true, tileInState cfg (t + 1)) := by
  have hall : ∀ m stM, WChain cfg 0 m wStateInit stM → ∀ n ≤ m, ∃ st, WChain cfg 0 n wStateInit st := by
    intro m
    induction m with
    | zero =>
      intro stM hm n hn
      have : n = 0 := by omega
      subst this; exact ⟨wStateInit, rfl⟩
    | succ m ih =>
      intro stM hm n hn
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · exact ⟨stM, hm⟩
      · obtain ⟨sm, hsm, _⟩ := hm
        exact ih sm hsm n (by omega)
  obtain ⟨st1, hst1⟩ := hall K stK hc (t + 1) (by omega)
  have hr1 := wRunAux_of_wChain hst1
  obtain ⟨st0, hst0, hstep⟩ := hst1
  have hr0 := wRunAux_of_wChain hst0
  have h0 : tileInState cfg t = st0 := by simp [tileInState, hr0]
  have h1 : tileInState cfg (t + 1) = st1 := by simp [tileInState, hr1]
  rw [h0, h1]
  simpa only [zero_add] using hstep

/-- Tile-level vectors for tile `t`. -/
def tilePrice (cfg : WConfig) (t : ℕ) : ℕ :=
  priceW (Nat.mul cfg.alphaM ones16) (mkWLays cfg.primes) (t * size)

def tileX (cfg : WConfig) (t : ℕ) : ℕ :=
  let p := tilePrice cfg t
  guessX cfg.depthX (tileInState cfg t).x p (Nat.mul 2 p)

def tilePrevX (cfg : WConfig) (t : ℕ) : ℕ :=
  prevWith (tileInState cfg t).x (tileX cfg t)

def tileYp (cfg : WConfig) (t : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => guessYp flatA0 6 (tileInState cfg t).yp0 (tilePrevX cfg t)
  | ⟨1, _⟩ => guessYp flatA1 5 (tileInState cfg t).yp1 (tilePrevX cfg t)
  | ⟨2, _⟩ => guessYp flatA2 3 (tileInState cfg t).yp2 (tilePrevX cfg t)
  | ⟨3, _⟩ => guessYp flatA3 2 (tileInState cfg t).yp3 (tilePrevX cfg t)

def tileYn (cfg : WConfig) (t : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => guessYn flatBA0 6 (tileInState cfg t).yn0 (tilePrevX cfg t)
  | ⟨1, _⟩ => guessYn flatBA1 5 (tileInState cfg t).yn1 (tilePrevX cfg t)
  | ⟨2, _⟩ => guessYn flatBA2 3 (tileInState cfg t).yn2 (tilePrevX cfg t)
  | ⟨3, _⟩ => guessYn flatBA3 2 (tileInState cfg t).yn3 (tilePrevX cfg t)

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

def WState.yp (st : WState) : Fin 4 → ℕ
  | ⟨0, _⟩ => st.yp0
  | ⟨1, _⟩ => st.yp1
  | ⟨2, _⟩ => st.yp2
  | ⟨3, _⟩ => st.yp3

def WState.yn (st : WState) : Fin 4 → ℕ
  | ⟨0, _⟩ => st.yn0
  | ⟨1, _⟩ => st.yn1
  | ⟨2, _⟩ => st.yn2
  | ⟨3, _⟩ => st.yn3

/-- Global carry sequences at index `j`:
at `j = t * size + r` (`r < size`), `carryX j` is lane `r` of `tilePrevX t`
(so at `r = 0` it is `(tileInState t).x`, and at `r > 0` it is lane `r - 1` of `tileX t`). -/
def carryX (cfg : WConfig) (j : ℕ) : ℕ :=
  cell (tilePrevX cfg (j / size)) (j % size)

def carryYp (cfg : WConfig) (k : Fin 4) (j : ℕ) : ℕ :=
  cell (prevWith ((tileInState cfg (j / size)).yp k) (tileYp cfg (j / size) k)) (j % size)

def carryYn (cfg : WConfig) (k : Fin 4) (j : ℕ) : ℕ :=
  cell (prevWith ((tileInState cfg (j / size)).yn k) (tileYn cfg (j / size) k)) (j % size)

private lemma wStep_sound {cfg : WConfig} (hok : WConfigOk cfg) {t : ℕ}
    (hvalid : (tileInState cfg t).valid cfg)
    (hstep : wStepPre (mkWPre cfg) (t * size) (tileInState cfg t) = (true, tileInState cfg (t + 1))) :
    (tileInState cfg (t + 1)).valid cfg ∧
    (tileInState cfg (t + 1)).x = cell (tileX cfg t) (size - 1) ∧
    (∀ k : Fin 4, (tileInState cfg (t + 1)).yp k = cell (tileYp cfg t k) (size - 1) ∧
      (tileInState cfg (t + 1)).yn k = cell (tileYn cfg t k) (size - 1)) ∧
    (∀ r < size,
      cfg.minX ≤ cell (tileX cfg t) r ∧ cell (tileX cfg t) r ≤ cfg.maxX ∧
      cell (tilePrevX cfg t) r + 2 * costW cfg (t * size + r + 1) ≤
        cell (tileX cfg t) r + 2 * baseValueW (t * size + r + 1) ∧
      (∀ k : Fin 4,
        cell (tileYp cfg t k) r ≤ cfg.capB k ∧ cell (tileYn cfg t k) r ≤ cfg.capB k ∧
        cell (prevWith ((tileInState cfg t).yp k) (tileYp cfg t k)) r + 4000 ≤
          cell (tileYp cfg t k) r + cell (tilePrevX cfg t) r + slopeA2 k ∧
        cell (prevWith ((tileInState cfg t).yn k) (tileYn cfg t k)) r + cell (tilePrevX cfg t) r ≤
          cell (tileYn cfg t k) r + (4000 + slopeA2 k))) := by
  have hm210 : 210 ∣ t * size := dvd_mul_of_dvd_right (by decide : 210 ∣ size) t
  have hm2 : 2 ∣ t * size := dvd_trans (by decide : 2 ∣ 210) hm210
  have hmaxX := hok.maxX_le
  have hminX := hok.minX_le_maxX
  unfold wStepPre mkWPre at hstep
  simp only [Prod.mk.injEq, Bool.and_eq_true] at hstep
  obtain ⟨⟨⟨⟨⟨⟨⟨hhiX, hloX⟩, htrX⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hst_eq⟩ := hstep
  set st := tileInState cfg t
  set st' := tileInState cfg (t + 1)
  set x := tileX cfg t
  set prevX := tilePrevX cfg t
  have hhiX' : higher16 (Nat.mul cfg.maxX ones16) x = true := hhiX
  have hloX' : higher16 x (Nat.mul cfg.minX ones16) = true := hloX
  have htrX' : higher16 (Nat.add x valVec2) (Nat.add prevX (Nat.mul 2 (tilePrice cfg t))) = true := htrX
  have hx_raw : ∀ r < size, cell x r ≤ 8191 := fun r hr => by
    dsimp only [x, tileX, guessX]
    rw [cell_land, show cell mask13 r = 8191 from flat16_cell hr (by decide)]
    exact Nat.and_le_right
  have hx_hi : ∀ r < size, cell x r ≤ cfg.maxX := fun r hr => by
    have h1 := high16_ok (fun j hj => by rw [flat16_cell hj (by omega)]; omega)
      (fun j hj => (hx_raw j hj).trans_lt (by decide)) hhiX' hr
    rwa [flat16_cell hr (by omega)] at h1
  have hx_lo : ∀ r < size, cfg.minX ≤ cell x r := fun r hr => by
    have h1 := high16_ok (fun j hj => (hx_raw j hj).trans_lt (by decide))
      (fun j hj => by rw [flat16_cell hj (by omega)]; omega) hloX' hr
    rwa [flat16_cell hr (by omega)] at h1
  have hpx_le : ∀ r < size, cell prevX r ≤ 8000 := fun r hr => by
    change cell (prevWith st.x x) r ≤ 8000
    rw [prevWith_cell (by have := hvalid.2.1; omega) hr]
    split
    · have := hvalid.2.1; omega
    · have := hx_hi (r - 1) (by omega); omega
  have hp2_cell : ∀ r < size, cell (Nat.mul 2 (tilePrice cfg t)) r = 2 * costW cfg (t * size + r + 1) ∧
      cell (Nat.mul 2 (tilePrice cfg t)) r ≤ 16700 := fun r hr => by
    have hmul : Nat.mul 2 (tilePrice cfg t) = 2 * tilePrice cfg t := rfl
    rw [hmul, cell_mul_const]
    · have hp := priceW_cell hok hm2 hr
      have h1 : cell (tilePrice cfg t) r = costW cfg (t * size + r + 1) := hp.1
      have h2 : cell (tilePrice cfg t) r ≤ 8350 := hp.2
      exact ⟨by rw [h1], by omega⟩
    · intro j hj
      have h2 : cell (tilePrice cfg t) j ≤ 8350 := (priceW_cell hok hm2 (hj.trans_lt hr)).2
      omega
  have htr : ∀ r < size, cell prevX r + 2 * costW cfg (t * size + r + 1) ≤
      cell x r + 2 * baseValueW (t * size + r + 1) := fun r hr => by
    have hlhs : ∀ j < size, cell (Nat.add x valVec2) j = cell x j + 2 * baseValueW (t * size + j + 1) :=
      fun j hj => by
        have hadd : Nat.add x valVec2 = x + valVec2 := rfl
        rw [hadd, cell_add, (valVec2_cell hm210 hj).1]
        intro s hs
        have := hx_hi s (hs.trans_lt hj); have := (valVec2_cell hm210 (hs.trans_lt hj)).2; omega
    have hrhs : ∀ j < size, cell (Nat.add prevX (Nat.mul 2 (tilePrice cfg t))) j =
        cell prevX j + 2 * costW cfg (t * size + j + 1) := fun j hj => by
      have hadd : Nat.add prevX (Nat.mul 2 (tilePrice cfg t)) = prevX + Nat.mul 2 (tilePrice cfg t) := rfl
      rw [hadd, cell_add, (hp2_cell j hj).1]
      intro s hs
      have := hpx_le s (hs.trans_lt hj); have := (hp2_cell s (hs.trans_lt hj)).2; omega
    have hle := high16_ok
      (fun j hj => by rw [hlhs j hj]; have := hx_hi j hj; have hv := valVec2_cell hm210 hj; omega)
      (fun j hj => by rw [hrhs j hj]; have := hpx_le j hj; have hp := hp2_cell j hj; omega)
      htrX' hr
    rw [hlhs r hr, hrhs r hr] at hle
    exact hle
  -- Decode the 4 bbCheck results
  have hr0' : (bbCheck flatA0 flatBA0 (Nat.mul cfg.capB0 ones16) 6 st.yp0 st.yn0 prevX).1 = true := hr0
  have hr1' : (bbCheck flatA1 flatBA1 (Nat.mul cfg.capB1 ones16) 5 st.yp1 st.yn1 prevX).1 = true := hr1
  have hr2' : (bbCheck flatA2 flatBA2 (Nat.mul cfg.capB2 ones16) 3 st.yp2 st.yn2 prevX).1 = true := hr2
  have hr3' : (bbCheck flatA3 flatBA3 (Nat.mul cfg.capB3 ones16) 2 st.yp3 st.yn3 prevX).1 = true := hr3
  have hst_eq' : WState.mk (lastCell x)
      (bbCheck flatA0 flatBA0 (Nat.mul cfg.capB0 ones16) 6 st.yp0 st.yn0 prevX).2.1
      (bbCheck flatA0 flatBA0 (Nat.mul cfg.capB0 ones16) 6 st.yp0 st.yn0 prevX).2.2
      (bbCheck flatA1 flatBA1 (Nat.mul cfg.capB1 ones16) 5 st.yp1 st.yn1 prevX).2.1
      (bbCheck flatA1 flatBA1 (Nat.mul cfg.capB1 ones16) 5 st.yp1 st.yn1 prevX).2.2
      (bbCheck flatA2 flatBA2 (Nat.mul cfg.capB2 ones16) 3 st.yp2 st.yn2 prevX).2.1
      (bbCheck flatA2 flatBA2 (Nat.mul cfg.capB2 ones16) 3 st.yp2 st.yn2 prevX).2.2
      (bbCheck flatA3 flatBA3 (Nat.mul cfg.capB3 ones16) 2 st.yp3 st.yn3 prevX).2.1
      (bbCheck flatA3 flatBA3 (Nat.mul cfg.capB3 ones16) 2 st.yp3 st.yn3 prevX).2.2 = st' := hst_eq
  cases h0 : bbCheck flatA0 flatBA0 (Nat.mul cfg.capB0 ones16) 6 st.yp0 st.yn0 prevX with
  | mk ok0 pn0 =>
  cases pn0 with | mk yp0' yn0' =>
  cases h1 : bbCheck flatA1 flatBA1 (Nat.mul cfg.capB1 ones16) 5 st.yp1 st.yn1 prevX with
  | mk ok1 pn1 =>
  cases pn1 with | mk yp1' yn1' =>
  cases h2 : bbCheck flatA2 flatBA2 (Nat.mul cfg.capB2 ones16) 3 st.yp2 st.yn2 prevX with
  | mk ok2 pn2 =>
  cases pn2 with | mk yp2' yn2' =>
  cases h3 : bbCheck flatA3 flatBA3 (Nat.mul cfg.capB3 ones16) 2 st.yp3 st.yn3 prevX with
  | mk ok3 pn3 =>
  cases pn3 with | mk yp3' yn3' =>
  rw [h0] at hr0' hst_eq'; rw [h1] at hr1' hst_eq'; rw [h2] at hr2' hst_eq'; rw [h3] at hr3' hst_eq'
  dsimp only at hr0' hr1' hr2' hr3' hst_eq'
  subst hr0'; subst hr1'; subst hr2'; subst hr3'
  have hb0 := bbCheck_sound (by decide) hok.cap0_le hvalid.2.2.1 hvalid.2.2.2.1 hpx_le h0
  have hb1 := bbCheck_sound (by decide) hok.cap1_le hvalid.2.2.2.2.1 hvalid.2.2.2.2.2.1 hpx_le h1
  have hb2 := bbCheck_sound (by decide) hok.cap2_le hvalid.2.2.2.2.2.2.1 hvalid.2.2.2.2.2.2.2.1 hpx_le h2
  have hb3 := bbCheck_sound (by decide) hok.cap3_le hvalid.2.2.2.2.2.2.2.2.1 hvalid.2.2.2.2.2.2.2.2.2 hpx_le h3
  have hlast : size - 1 < size := by decide
  have hx' : st'.x = cell x (size - 1) := by
    have := congrArg WState.x hst_eq'
    simpa [lastCell_eq] using this.symm
  have hst_bb : ∀ k : Fin 4, st'.yp k = cell (tileYp cfg t k) (size - 1) ∧
      st'.yn k = cell (tileYn cfg t k) (size - 1) := by
    intro ⟨k, hk⟩
    have hx0 := congrArg WState.yp0 hst_eq'; have hy0 := congrArg WState.yn0 hst_eq'
    have hx1 := congrArg WState.yp1 hst_eq'; have hy1 := congrArg WState.yn1 hst_eq'
    have hx2 := congrArg WState.yp2 hst_eq'; have hy2 := congrArg WState.yn2 hst_eq'
    have hx3 := congrArg WState.yp3 hst_eq'; have hy3 := congrArg WState.yn3 hst_eq'
    match k, hk with
    | 0, _ => exact ⟨by simpa [WState.yp, tileYp, flatA0] using hx0.symm.trans hb0.1,
                     by simpa [WState.yn, tileYn, flatBA0] using hy0.symm.trans hb0.2.1⟩
    | 1, _ => exact ⟨by simpa [WState.yp, tileYp, flatA1] using hx1.symm.trans hb1.1,
                     by simpa [WState.yn, tileYn, flatBA1] using hy1.symm.trans hb1.2.1⟩
    | 2, _ => exact ⟨by simpa [WState.yp, tileYp, flatA2] using hx2.symm.trans hb2.1,
                     by simpa [WState.yn, tileYn, flatBA2] using hy2.symm.trans hb2.2.1⟩
    | 3, _ => exact ⟨by simpa [WState.yp, tileYp, flatA3] using hx3.symm.trans hb3.1,
                     by simpa [WState.yn, tileYn, flatBA3] using hy3.symm.trans hb3.2.1⟩
  refine ⟨?_, hx', hst_bb, fun r hr => ⟨hx_lo r hr, hx_hi r hr, htr r hr, fun ⟨k, hk⟩ => ?_⟩⟩
  · refine ⟨hx' ▸ hx_lo _ hlast, hx' ▸ hx_hi _ hlast,
      by rw [show st'.yp0 = st'.yp ⟨0, by decide⟩ from rfl, (hst_bb ⟨0, by decide⟩).1]; exact (hb0.2.2 _ hlast).1,
      by rw [show st'.yn0 = st'.yn ⟨0, by decide⟩ from rfl, (hst_bb ⟨0, by decide⟩).2]; exact (hb0.2.2 _ hlast).2.1,
      by rw [show st'.yp1 = st'.yp ⟨1, by decide⟩ from rfl, (hst_bb ⟨1, by decide⟩).1]; exact (hb1.2.2 _ hlast).1,
      by rw [show st'.yn1 = st'.yn ⟨1, by decide⟩ from rfl, (hst_bb ⟨1, by decide⟩).2]; exact (hb1.2.2 _ hlast).2.1,
      by rw [show st'.yp2 = st'.yp ⟨2, by decide⟩ from rfl, (hst_bb ⟨2, by decide⟩).1]; exact (hb2.2.2 _ hlast).1,
      by rw [show st'.yn2 = st'.yn ⟨2, by decide⟩ from rfl, (hst_bb ⟨2, by decide⟩).2]; exact (hb2.2.2 _ hlast).2.1,
      by rw [show st'.yp3 = st'.yp ⟨3, by decide⟩ from rfl, (hst_bb ⟨3, by decide⟩).1]; exact (hb3.2.2 _ hlast).1,
      by rw [show st'.yn3 = st'.yn ⟨3, by decide⟩ from rfl, (hst_bb ⟨3, by decide⟩).2]; exact (hb3.2.2 _ hlast).2.1⟩
  · match k, hk with
    | 0, _ => exact hb0.2.2 r hr
    | 1, _ => exact hb1.2.2 r hr
    | 2, _ => exact hb2.2.2 r hr
    | 3, _ => exact hb3.2.2 r hr

lemma tileInState_valid {cfg : WConfig} (hok : WConfigOk cfg) {K t : ℕ} {stK : WState}
    (hinit : wStateInit.valid cfg)
    (hc : WChain cfg 0 K wStateInit stK) (ht : t ≤ K) :
    (tileInState cfg t).valid cfg := by
  induction t with
  | zero => simpa [tileInState, wRunAux] using hinit
  | succ t ih =>
    exact (wStep_sound hok (ih (by omega)) (wStep_at_tile hc (by omega))).1

/-- Main discrete theorem from a verified `WChain cfg 0 K wStateInit stK`:
every level `j < K * size` satisfies exact carry bounds and local transition inequalities
for `carryX` and all four `BlockBound` carry pairs `(carryYp k, carryYn k)`. -/
theorem wTile_control {cfg : WConfig} (hok : WConfigOk cfg) {K j : ℕ} {stK : WState}
    (hinit : wStateInit.valid cfg)
    (hc : WChain cfg 0 K wStateInit stK) (hj : j < K * size) :
    cfg.minX ≤ carryX cfg j ∧ carryX cfg j ≤ cfg.maxX ∧
    carryX cfg j + 2 * costW cfg (j + 1) ≤ carryX cfg (j + 1) + 2 * baseValueW (j + 1) ∧
    (∀ k : Fin 4,
      carryYp cfg k j ≤ cfg.capB k ∧ carryYn cfg k j ≤ cfg.capB k ∧
      carryYp cfg k j + 4000 ≤ carryYp cfg k (j + 1) + carryX cfg j + slopeA2 k ∧
      carryYn cfg k j + carryX cfg j ≤ carryYn cfg k (j + 1) + (4000 + slopeA2 k)) := by
  have hsz : 0 < size := by decide
  set t := j / size
  set r := j % size
  have hr : r < size := Nat.mod_lt j hsz
  have ht : t < K := (Nat.div_lt_iff_lt_mul hsz).mpr hj
  have hj_eq : j = t * size + r := by dsimp [t, r]; rw [mul_comm, Nat.div_add_mod]
  have hval := tileInState_valid hok hinit hc ht.le
  have hstep := wStep_at_tile hc ht
  obtain ⟨hval', hx', hbb', hcell⟩ := wStep_sound hok hval hstep
  obtain ⟨hx_lo, hx_hi, htr, hbb⟩ := hcell r hr
  have hmaxX := hok.maxX_le
  have hcap_lt : ∀ k : Fin 4, cfg.capB k < 65536 := fun ⟨k, hk⟩ => by
    have := hok.cap0_le; have := hok.cap1_le; have := hok.cap2_le; have := hok.cap3_le
    match k, hk with
    | 0, _ => dsimp [WConfig.capB]; omega
    | 1, _ => dsimp [WConfig.capB]; omega
    | 2, _ => dsimp [WConfig.capB]; omega
    | 3, _ => dsimp [WConfig.capB]; omega
  have hval_bb : ∀ k : Fin 4, (tileInState cfg t).yp k ≤ cfg.capB k ∧
      (tileInState cfg t).yn k ≤ cfg.capB k := fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ => exact ⟨hval.2.2.1, hval.2.2.2.1⟩
    | 1, _ => exact ⟨hval.2.2.2.2.1, hval.2.2.2.2.2.1⟩
    | 2, _ => exact ⟨hval.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.1⟩
    | 3, _ => exact ⟨hval.2.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.2⟩
  have hval'_bb : ∀ k : Fin 4, (tileInState cfg (t + 1)).yp k ≤ cfg.capB k ∧
      (tileInState cfg (t + 1)).yn k ≤ cfg.capB k := fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ => exact ⟨hval'.2.2.1, hval'.2.2.2.1⟩
    | 1, _ => exact ⟨hval'.2.2.2.2.1, hval'.2.2.2.2.2.1⟩
    | 2, _ => exact ⟨hval'.2.2.2.2.2.2.1, hval'.2.2.2.2.2.2.2.1⟩
    | 3, _ => exact ⟨hval'.2.2.2.2.2.2.2.2.1, hval'.2.2.2.2.2.2.2.2.2⟩
  -- Next-index identities: carry(j + 1) equals lane r of tile(t)!
  have hnextX : carryX cfg (j + 1) = cell (tileX cfg t) r := by
    unfold carryX tilePrevX
    rcases Nat.eq_or_lt_of_le (show r + 1 ≤ size by omega) with he | hlt
    · have hdiv : (j + 1) / size = t + 1 := by
        rw [hj_eq, add_assoc, he, show t * size + size = (t + 1) * size by ring,
          Nat.mul_div_cancel _ hsz]
      have hmod : (j + 1) % size = 0 := by
        rw [hj_eq, add_assoc, he, show t * size + size = (t + 1) * size by ring,
          Nat.mul_mod_left]
      rw [hdiv, hmod, prevWith_cell (by have := hval'.2.1; omega) hsz, if_pos rfl, hx',
        show size - 1 = r by omega]
    · have hdiv : (j + 1) / size = t := by
        rw [hj_eq, add_assoc, mul_comm t size, Nat.mul_add_div hsz, Nat.div_eq_of_lt hlt, add_zero]
      have hmod : (j + 1) % size = r + 1 := by
        rw [hj_eq, add_assoc, mul_comm t size, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod, prevWith_cell (by have := hval.2.1; omega) hlt,
        if_neg (Nat.succ_ne_zero r), Nat.succ_sub_one]
  have hnextYp : ∀ k : Fin 4, carryYp cfg k (j + 1) = cell (tileYp cfg t k) r := fun k => by
    unfold carryYp
    rcases Nat.eq_or_lt_of_le (show r + 1 ≤ size by omega) with he | hlt
    · have hdiv : (j + 1) / size = t + 1 := by
        rw [hj_eq, add_assoc, he, show t * size + size = (t + 1) * size by ring,
          Nat.mul_div_cancel _ hsz]
      have hmod : (j + 1) % size = 0 := by
        rw [hj_eq, add_assoc, he, show t * size + size = (t + 1) * size by ring,
          Nat.mul_mod_left]
      rw [hdiv, hmod, prevWith_cell ((hval'_bb k).1.trans_lt (hcap_lt k)) hsz, if_pos rfl,
        (hbb' k).1, show size - 1 = r by omega]
    · have hdiv : (j + 1) / size = t := by
        rw [hj_eq, add_assoc, mul_comm t size, Nat.mul_add_div hsz, Nat.div_eq_of_lt hlt, add_zero]
      have hmod : (j + 1) % size = r + 1 := by
        rw [hj_eq, add_assoc, mul_comm t size, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod, prevWith_cell ((hval_bb k).1.trans_lt (hcap_lt k)) hlt,
        if_neg (Nat.succ_ne_zero r), Nat.succ_sub_one]
  have hnextYn : ∀ k : Fin 4, carryYn cfg k (j + 1) = cell (tileYn cfg t k) r := fun k => by
    unfold carryYn
    rcases Nat.eq_or_lt_of_le (show r + 1 ≤ size by omega) with he | hlt
    · have hdiv : (j + 1) / size = t + 1 := by
        rw [hj_eq, add_assoc, he, show t * size + size = (t + 1) * size by ring,
          Nat.mul_div_cancel _ hsz]
      have hmod : (j + 1) % size = 0 := by
        rw [hj_eq, add_assoc, he, show t * size + size = (t + 1) * size by ring,
          Nat.mul_mod_left]
      rw [hdiv, hmod, prevWith_cell ((hval'_bb k).2.trans_lt (hcap_lt k)) hsz, if_pos rfl,
        (hbb' k).2, show size - 1 = r by omega]
    · have hdiv : (j + 1) / size = t := by
        rw [hj_eq, add_assoc, mul_comm t size, Nat.mul_add_div hsz, Nat.div_eq_of_lt hlt, add_zero]
      have hmod : (j + 1) % size = r + 1 := by
        rw [hj_eq, add_assoc, mul_comm t size, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod, prevWith_cell ((hval_bb k).2.trans_lt (hcap_lt k)) hlt,
        if_neg (Nat.succ_ne_zero r), Nat.succ_sub_one]
  -- Current-index bounds on carryX j, carryYp k j, carryYn k j
  have hcurX_lo : cfg.minX ≤ carryX cfg j := by
    change cfg.minX ≤ cell (prevWith (tileInState cfg t).x (tileX cfg t)) r
    rw [prevWith_cell (by have := hval.2.1; omega) hr]
    split
    · exact hval.1
    · exact (hcell (r - 1) (by omega)).1
  have hcurX_hi : carryX cfg j ≤ cfg.maxX := by
    change cell (prevWith (tileInState cfg t).x (tileX cfg t)) r ≤ cfg.maxX
    rw [prevWith_cell (by have := hval.2.1; omega) hr]
    split
    · exact hval.2.1
    · exact (hcell (r - 1) (by omega)).2.1
  refine ⟨hcurX_lo, hcurX_hi, ?_, fun k => ?_⟩
  · rw [hnextX]
    change cell (tilePrevX cfg t) r + 2 * costW cfg (j + 1) ≤ _
    rw [hj_eq]
    exact htr
  · obtain ⟨_, _, hbp, hbn⟩ := hbb k
    have hcurYp : carryYp cfg k j ≤ cfg.capB k := by
      change cell (prevWith ((tileInState cfg t).yp k) (tileYp cfg t k)) r ≤ cfg.capB k
      rw [prevWith_cell ((hval_bb k).1.trans_lt (hcap_lt k)) hr]
      split
      · exact (hval_bb k).1
      · exact ((hcell (r - 1) (by omega)).2.2.2 k).1
    have hcurYn : carryYn cfg k j ≤ cfg.capB k := by
      change cell (prevWith ((tileInState cfg t).yn k) (tileYn cfg t k)) r ≤ cfg.capB k
      rw [prevWith_cell ((hval_bb k).2.trans_lt (hcap_lt k)) hr]
      split
      · exact (hval_bb k).2
      · exact ((hcell (r - 1) (by omega)).2.2.2 k).2.1
    refine ⟨hcurYp, hcurYn, ?_, ?_⟩
    · rw [hnextYp k]; exact hbp
    · rw [hnextYn k]; exact hbn

/-- Carry upper bound also holds at the final endpoint `j = K * size`. -/
lemma wTile_end_bounds {cfg : WConfig} (hok : WConfigOk cfg) {K : ℕ} {stK : WState}
    (hinit : wStateInit.valid cfg) (hc : WChain cfg 0 K wStateInit stK) :
    cfg.minX ≤ carryX cfg (K * size) ∧ carryX cfg (K * size) ≤ cfg.maxX ∧
    (∀ k : Fin 4, carryYp cfg k (K * size) ≤ cfg.capB k ∧
      carryYn cfg k (K * size) ≤ cfg.capB k) := by
  have hsz : 0 < size := by decide
  have hdiv : (K * size) / size = K := Nat.mul_div_cancel K hsz
  have hmod : (K * size) % size = 0 := Nat.mul_mod_left K size
  have hval := tileInState_valid hok hinit hc le_rfl
  have hmaxX := hok.maxX_le
  have hcap_lt : ∀ k : Fin 4, cfg.capB k < 65536 := fun ⟨k, hk⟩ => by
    have := hok.cap0_le; have := hok.cap1_le; have := hok.cap2_le; have := hok.cap3_le
    match k, hk with
    | 0, _ => dsimp [WConfig.capB]; omega
    | 1, _ => dsimp [WConfig.capB]; omega
    | 2, _ => dsimp [WConfig.capB]; omega
    | 3, _ => dsimp [WConfig.capB]; omega
  refine ⟨?_, ?_, fun ⟨k, hk⟩ => ?_⟩
  · unfold carryX tilePrevX; rw [hdiv, hmod, prevWith_cell (by have := hval.2.1; omega) hsz, if_pos rfl]
    exact hval.1
  · unfold carryX tilePrevX; rw [hdiv, hmod, prevWith_cell (by have := hval.2.1; omega) hsz, if_pos rfl]
    exact hval.2.1
  · unfold carryYp carryYn
    match k, hk with
    | 0, _ =>
      dsimp only [WState.yp, WState.yn, WConfig.capB]
      rw [hdiv, hmod, prevWith_cell (hval.2.2.1.trans_lt (hcap_lt ⟨0, by decide⟩)) hsz, if_pos rfl,
        prevWith_cell (hval.2.2.2.1.trans_lt (hcap_lt ⟨0, by decide⟩)) hsz, if_pos rfl]
      exact ⟨hval.2.2.1, hval.2.2.2.1⟩
    | 1, _ =>
      dsimp only [WState.yp, WState.yn, WConfig.capB]
      rw [hdiv, hmod, prevWith_cell (hval.2.2.2.2.1.trans_lt (hcap_lt ⟨1, by decide⟩)) hsz, if_pos rfl,
        prevWith_cell (hval.2.2.2.2.2.1.trans_lt (hcap_lt ⟨1, by decide⟩)) hsz, if_pos rfl]
      exact ⟨hval.2.2.2.2.1, hval.2.2.2.2.2.1⟩
    | 2, _ =>
      dsimp only [WState.yp, WState.yn, WConfig.capB]
      rw [hdiv, hmod, prevWith_cell (hval.2.2.2.2.2.2.1.trans_lt (hcap_lt ⟨2, by decide⟩)) hsz, if_pos rfl,
        prevWith_cell (hval.2.2.2.2.2.2.2.1.trans_lt (hcap_lt ⟨2, by decide⟩)) hsz, if_pos rfl]
      exact ⟨hval.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.1⟩
    | 3, _ =>
      dsimp only [WState.yp, WState.yn, WConfig.capB]
      rw [hdiv, hmod, prevWith_cell (hval.2.2.2.2.2.2.2.2.1.trans_lt (hcap_lt ⟨3, by decide⟩)) hsz, if_pos rfl,
        prevWith_cell (hval.2.2.2.2.2.2.2.2.2.trans_lt (hcap_lt ⟨3, by decide⟩)) hsz, if_pos rfl]
      exact ⟨hval.2.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.2⟩

end FareyThinV2

end WeightTileMod

section WeightSoundMod

/-!
Real-valued soundness of the two-sided chained `WeightTile` verifier:
connects `WChain cfg 0 K wStateInit stK` to BOTH:
1. `weighted_single_sbp`: sharp single-SBP lower bound on `∑ sieveWeight * f`, and
2. `weighted_block_bound`: multi-slope `FareySmoothing.BlockBound` lower bound
   with slopes `4 * a2_k / 10080` (`0.32, 0.48, 0.80, 1.04`) and `4 * capB_k / 10080`.
-/

open Finset

namespace FareyThinV2

/-- Eliminate composites cheaply. Only necessity for primes is needed. -/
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

lemma primes503_odd : ∀ p ∈ primes503.toFinset, p % 2 = 1 := by
  have hc : primes503.all (fun i => i % 2 == 1) = true := by decide +kernel
  intro p hp
  exact eq_of_beq (List.all_eq_true.mp hc _ (List.mem_toFinset.mp hp))

lemma primes1009_odd : ∀ p ∈ primes1009.toFinset, p % 2 = 1 := by
  have hc : primes1009.all (fun i => i % 2 == 1) = true := by decide +kernel
  intro p hp
  exact eq_of_beq (List.all_eq_true.mp hc _ (List.mem_toFinset.mp hp))

lemma primes503_nodup : primes503.Nodup := by decide +kernel
lemma primes1009_nodup : primes1009.Nodup := by decide +kernel

lemma wStateInit_valid_503 : wStateInit.valid cfg503 := by
  simp [WState.valid, wStateInit, cfg503]

lemma wStateInit_valid_1009 : wStateInit.valid cfg1009 := by
  simp [WState.valid, wStateInit, cfg1009]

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

set_option maxRecDepth 16384 in
lemma baseValueW_exact (i : ℕ) :
    (baseValueW (i + 1) : ℝ) = 5040 * FareyWide.V210 (i + 1) := by
  have hc : ∀ r : Fin 210, cell (packWheel24 wheel210) r.val =
      24 * FareyWide.v210N (Nat.gcd (r.val + 1) 210) := by decide +kernel
  have he : Nat.gcd (i % 210 + 1) 210 = Nat.gcd (i + 1) 210 := by
    rw [FareyWide.gcd_210_mod (i % 210 + 1), Nat.mod_add_mod, ← FareyWide.gcd_210_mod]
  have hw : cell (packWheel24 wheel210) (i % 210) =
      24 * FareyWide.v210N (Nat.gcd (i % 210 + 1) 210) :=
    hc ⟨i % 210, Nat.mod_lt _ (by decide)⟩
  rw [baseValueW, Nat.add_sub_cancel, hw, he, FareyWide.V210]
  push_cast
  ring

private lemma fineW_upper {p : ℕ} (hp : 0 < p) : 5040 ≤ (p : ℝ) * fineW p := by
  have := Nat.mod_add_div 5039 p
  have := Nat.mod_lt 5039 hp
  have hh : 5040 ≤ p * fineW p := by
    change 5040 ≤ p * (5039 / p + 1)
    rw [mul_add, mul_one]
    omega
  exact_mod_cast hh

private lemma penaltyW_part {p : ℕ} (ho : p % 2 = 1) (l : ℕ) :
    (if 2 ∣ l then 10080 else 5040 : ℝ) * FareyWide.fPrime p l ≤ (chargeW l p : ℝ) := by
  have hp0 : 0 < p := by omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  by_cases hd : p ∣ l
  · rw [FareyWide.fPrime_of_dvd ho hd, chargeW, if_pos hd]
    have hm := fineW_upper hp0
    split <;> field_simp <;> linarith
  have h1 : l % (2 * p) ≠ 0 := fun h =>
    hd (dvd_trans (dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero h))
  have h2 : l % (2 * p) ≠ p := by
    intro he
    have := Nat.mod_add_div l (2 * p)
    rw [he] at this
    apply hd
    exact ⟨1 + 2 * (l / (2 * p)), by rw [mul_add, mul_one, ← mul_assoc, mul_comm p 2]; exact this.symm⟩
  rw [chargeW, if_neg hd, FareyWide.fPrime, if_neg h1, if_neg h2]
  simp

lemma penaltyW_bound {cfg : WConfig} (hodd : ∀ p ∈ cfg.primes.toFinset, p % 2 = 1)
    (hnd : cfg.primes.Nodup) (l : ℕ) :
    5040 * (∑ p ∈ cfg.primes.toFinset, FareyWide.fPrime p l) ≤ (penaltyW cfg l : ℝ) := by
  have hs : (if 2 ∣ l then 10080 else 5040 : ℝ) *
      (∑ p ∈ cfg.primes.toFinset, FareyWide.fPrime p l) ≤ (lossW cfg l : ℝ) := by
    have he : lossW cfg l = ∑ p ∈ cfg.primes.toFinset, chargeW l p :=
      (List.sum_toFinset (chargeW l) hnd).symm
    rw [he, Nat.cast_sum, mul_sum]
    exact sum_le_sum fun p hp => penaltyW_part (hodd p hp) l
  by_cases h : 2 ∣ l
  · rw [if_pos h] at hs
    have hh : lossW cfg l ≤ 2 * penaltyW cfg l := by rw [penaltyW, if_pos h]; omega
    have hh' : (lossW cfg l : ℝ) ≤ 2 * penaltyW cfg l := by exact_mod_cast hh
    linarith
  rw [if_neg h] at hs
  rwa [penaltyW, if_neg h, Nat.sub_zero]

lemma wPoint_bound {cfg : WConfig} (hok : WConfigOk cfg)
    (hodd : ∀ p ∈ cfg.primes.toFinset, p % 2 = 1) (hnd : cfg.primes.Nodup)
    {K r Pv j : ℕ} {stK : WState}
    (hinit : wStateInit.valid cfg) (hc : WChain cfg 0 K wStateInit stK)
    (hj : j < K * size) :
    ((cfg.alphaM : ℝ) / 5040 - (r : ℝ) / (Pv : ℝ)) +
      ((carryX cfg j : ℝ) - carryX cfg (j + 1)) / 10080 ≤
      FareyWide.sieveWeight cfg.primes.toFinset r Pv (j + 1) := by
  have hh := (wTile_control hok hinit hc hj).2.2.1
  rw [costW] at hh
  have he : (carryX cfg j : ℝ) + 2 * ((cfg.alphaM : ℝ) + (penaltyW cfg (j + 1) : ℝ)) ≤
      (carryX cfg (j + 1) : ℝ) + 2 * (baseValueW (j + 1) : ℝ) := by
    exact_mod_cast hh
  rw [baseValueW_exact] at he
  rw [FareyWide.sieveWeight]
  have hp := penaltyW_bound hodd hnd (j + 1)
  linarith only [he, hp]

/-- Sharp single-SBP weighted lower bound from `WChain`. -/
theorem weighted_single_sbp {cfg : WConfig} (hok : WConfigOk cfg)
    (hodd : ∀ p ∈ cfg.primes.toFinset, p % 2 = 1) (hnd : cfg.primes.Nodup)
    {K r Pv N : ℕ} {stK : WState} {f : ℕ → ℝ} {B : ℝ}
    (hinit : wStateInit.valid cfg) (hc : WChain cfg 0 K wStateInit stK)
    (hN : N ≤ K * size)
    (hB_lo : (4000 - (cfg.minX : ℝ)) / 10080 ≤ B)
    (hB_hi : ((cfg.maxX : ℝ) - 4000) / 10080 ≤ B)
    (hf0 : f 0 = 0) (hfN : f N = 0) (hf : ∀ i < N, 0 ≤ f (i + 1)) :
    ((cfg.alphaM : ℝ) / 5040 - (r : ℝ) / (Pv : ℝ)) * (∑ i ∈ range N, f (i + 1)) -
      B * FareySmoothing.normSum N (FareySmoothing.step f) ≤
    ∑ i ∈ range N, FareyWide.sieveWeight cfg.primes.toFinset r Pv (i + 1) * f (i + 1) := by
  set μ : ℝ := (cfg.alphaM : ℝ) / 5040 - (r : ℝ) / (Pv : ℝ)
  let Z (i : ℕ) : ℝ := (4000 - (carryX cfg i : ℝ)) / 10080
  let a (i : ℕ) : ℝ := μ + ((carryX cfg (i - 1) : ℝ) - carryX cfg i) / 10080
  have hZ : ∀ i < N, |Z i| ≤ B := fun i hi => by
    have hctl := wTile_control hok hinit hc (hi.trans_le hN)
    have hlo : (cfg.minX : ℝ) ≤ (carryX cfg i : ℝ) := by exact_mod_cast hctl.1
    have hhi : (carryX cfg i : ℝ) ≤ (cfg.maxX : ℝ) := by exact_mod_cast hctl.2.1
    dsimp only [Z]
    rw [abs_le]
    constructor <;> linarith
  have hz := FareyWide.single_sbp (a := a) (S := Z) (μ := μ) (B := B)
    (fun i _ => by simp only [Z, a, Nat.add_sub_cancel]; ring) hZ hf0 hfN
  have hl := (abs_le.mp hz).1
  simp_rw [sub_mul] at hl
  rw [sum_sub_distrib, ← mul_sum] at hl
  have he : ∑ i ∈ range N, a (i + 1) * f (i + 1) ≤
      ∑ i ∈ range N, FareyWide.sieveWeight cfg.primes.toFinset r Pv (i + 1) * f (i + 1) := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hf i (mem_range.mp hi))
    simp only [a, Nat.add_sub_cancel]
    exact wPoint_bound hok hodd hnd hinit hc ((mem_range.mp hi).trans_le hN)
  linarith only [hl, he]

/-- `BlockBound` on the centered carry `Z i = (4000 - carryX i) / 10080` for each slope `k : Fin 4`. -/
lemma wCarry_blockBound {cfg : WConfig} (hok : WConfigOk cfg) {K N : ℕ} {stK : WState}
    (hinit : wStateInit.valid cfg) (hc : WChain cfg 0 K wStateInit stK)
    (hN : N ≤ K * size) (k : Fin 4) :
    FareySmoothing.BlockBound N (fun i => (4000 - (carryX cfg i : ℝ)) / 10080)
      ((slopeA2 k : ℝ) / 10080) ((cfg.capB k : ℝ) / 10080) := by
  intro u v huv hvN
  have hbound : ∀ m ≤ N, (carryYp cfg k m : ℝ) ≤ (cfg.capB k : ℝ) ∧
      (carryYn cfg k m : ℝ) ≤ (cfg.capB k : ℝ) := fun m hm => by
    rcases Nat.lt_or_eq_of_le (hm.trans hN) with hlt | heq
    · have h := (wTile_control hok hinit hc hlt).2.2.2 k
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1⟩
    · rw [heq]
      have h := (wTile_end_bounds hok hinit hc).2.2 k
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hup : ∑ j ∈ Ico u v, ((4000 - (carryX cfg j : ℝ)) / 10080 - (slopeA2 k : ℝ) / 10080) ≤
      (cfg.capB k : ℝ) / 10080 := by
    have hstep : ∑ j ∈ Ico u v, ((4000 - (carryX cfg j : ℝ)) / 10080 - (slopeA2 k : ℝ) / 10080) ≤
        ∑ j ∈ Ico u v, ((carryYp cfg k (j + 1) : ℝ) - carryYp cfg k j) / 10080 := by
      refine sum_le_sum fun j hj => ?_
      have hjN : j < K * size := (mem_Ico.mp hj).2.trans_le hvN |>.trans_le hN
      have hp := (wTile_control hok hinit hc hjN).2.2.2 k |>.2.2.1
      have hpR : (carryYp cfg k j : ℝ) + 4000 ≤
          (carryYp cfg k (j + 1) : ℝ) + (carryX cfg j : ℝ) + (slopeA2 k : ℝ) := by exact_mod_cast hp
      linarith
    have htel : ∑ j ∈ Ico u v, ((carryYp cfg k (j + 1) : ℝ) - carryYp cfg k j) / 10080 =
        ((carryYp cfg k v : ℝ) - carryYp cfg k u) / 10080 := by
      rw [← sum_div, sum_Ico_eq_sub _ huv,
        sum_range_sub (fun j => (carryYp cfg k j : ℝ)) v,
        sum_range_sub (fun j => (carryYp cfg k j : ℝ)) u]
      ring
    have hv_le := (hbound v hvN).1
    have hu_nn : (0 : ℝ) ≤ (carryYp cfg k u : ℝ) := Nat.cast_nonneg _
    linarith
  have hlo : ∑ j ∈ Ico u v, (-((4000 - (carryX cfg j : ℝ)) / 10080) - (slopeA2 k : ℝ) / 10080) ≤
      (cfg.capB k : ℝ) / 10080 := by
    have hstep : ∑ j ∈ Ico u v, (-((4000 - (carryX cfg j : ℝ)) / 10080) - (slopeA2 k : ℝ) / 10080) ≤
        ∑ j ∈ Ico u v, ((carryYn cfg k (j + 1) : ℝ) - carryYn cfg k j) / 10080 := by
      refine sum_le_sum fun j hj => ?_
      have hjN : j < K * size := (mem_Ico.mp hj).2.trans_le hvN |>.trans_le hN
      have hn := (wTile_control hok hinit hc hjN).2.2.2 k |>.2.2.2
      have hnR : (carryYn cfg k j : ℝ) + (carryX cfg j : ℝ) ≤
          (carryYn cfg k (j + 1) : ℝ) + (4000 + (slopeA2 k : ℝ)) := by exact_mod_cast hn
      linarith
    have htel : ∑ j ∈ Ico u v, ((carryYn cfg k (j + 1) : ℝ) - carryYn cfg k j) / 10080 =
        ((carryYn cfg k v : ℝ) - carryYn cfg k u) / 10080 := by
      rw [← sum_div, sum_Ico_eq_sub _ huv,
        sum_range_sub (fun j => (carryYn cfg k j : ℝ)) v,
        sum_range_sub (fun j => (carryYn cfg k j : ℝ)) u]
      ring
    have hv_le := (hbound v hvN).2
    have hu_nn : (0 : ℝ) ≤ (carryYn cfg k u : ℝ) := Nat.cast_nonneg _
    linarith
  have hlen : ∑ _j ∈ Ico u v, ((slopeA2 k : ℝ) / 10080) =
      ((slopeA2 k : ℝ) / 10080) * ((v : ℝ) - u) := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub huv]
    ring
  rw [sum_sub_distrib, hlen] at hup hlo
  rw [sum_neg_distrib] at hlo
  rw [abs_le]
  constructor <;> linarith

/-- Multi-slope `BlockBound` weighted lower bound from `WChain` (for any slope `k : Fin 4`). -/
theorem weighted_block_bound {cfg : WConfig} (hok : WConfigOk cfg)
    (hodd : ∀ p ∈ cfg.primes.toFinset, p % 2 = 1) (hnd : cfg.primes.Nodup)
    {K r Pv N : ℕ} {stK : WState} {f : ℕ → ℝ}
    (hinit : wStateInit.valid cfg) (hc : WChain cfg 0 K wStateInit stK)
    (hN : N ≤ K * size) (k : Fin 4)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hfN : f N = 0) (hfN1 : f (N + 1) = 0)
    (hf : ∀ i < N, 0 ≤ f (i + 1)) :
    ((cfg.alphaM : ℝ) / 5040 - (r : ℝ) / (Pv : ℝ)) * (∑ i ∈ range N, f (i + 1)) -
      (((slopeA2 k : ℝ) / 10080) * FareySmoothing.normSum N (FareySmoothing.step f) +
       ((cfg.capB k : ℝ) / 20160) * FareySmoothing.normSum N (FareySmoothing.step (FareySmoothing.step f))) ≤
    ∑ i ∈ range N, FareyWide.sieveWeight cfg.primes.toFinset r Pv (i + 1) * f (i + 1) := by
  set μ : ℝ := (cfg.alphaM : ℝ) / 5040 - (r : ℝ) / (Pv : ℝ)
  let Z (i : ℕ) : ℝ := (4000 - (carryX cfg i : ℝ)) / 10080
  let a (i : ℕ) : ℝ := μ + ((carryX cfg (i - 1) : ℝ) - carryX cfg i) / 10080
  have hparts : ∑ i ∈ range N, (a (i + 1) - μ) * f (i + 1) =
      -(∑ i ∈ range N, Z i * FareySmoothing.step f i) := by
    have h1 : ∑ i ∈ range N, (a (i + 1) - μ) * f (i + 1) =
        ∑ i ∈ range N, FareySmoothing.step Z i * f (i + 1) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [a, Z, FareySmoothing.step, Nat.add_sub_cancel]; ring
    rw [h1, FareySmoothing.parts_right Z f N, hf0, hfN]
    ring
  have hbb := (wCarry_blockBound hok hinit hc hN k).weighted
    (by positivity : 0 ≤ (slopeA2 k : ℝ) / 10080)
    (FareySmoothing.step f)
    (by simp [FareySmoothing.step, hf0, hf1])
    (by simp [FareySmoothing.step, hfN, hfN1])
  have hdiv2 : ((cfg.capB k : ℝ) / 10080) / 2 = (cfg.capB k : ℝ) / 20160 := by ring
  rw [hdiv2] at hbb
  have hlo := (abs_le.mp hbb).2
  have hsum_a : ∑ i ∈ range N, (a (i + 1) - μ) * f (i + 1) =
      (∑ i ∈ range N, a (i + 1) * f (i + 1)) - μ * (∑ i ∈ range N, f (i + 1)) := by
    simp_rw [sub_mul]; rw [sum_sub_distrib, ← mul_sum]
  have he : ∑ i ∈ range N, a (i + 1) * f (i + 1) ≤
      ∑ i ∈ range N, FareyWide.sieveWeight cfg.primes.toFinset r Pv (i + 1) * f (i + 1) := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hf i (mem_range.mp hi))
    simp only [a, Nat.add_sub_cancel]
    exact wPoint_bound hok hodd hnd hinit hc ((mem_range.mp hi).trans_le hN)
  linarith only [hparts, hlo, hsum_a, he]

end FareyThinV2

end WeightSoundMod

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

theorem of_weight_tiles1009 {st : WState}
    (hc : WChain cfg1009 0 4800 wStateInit st) : OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H1 := by
  rw [weightBound1009_eq]
  intro N f hx hf0 hf1 hfN hfN1 hf
  constructor
  · exact weighted_single_sbp (r := 2) (Pv := 1009) (B := 3825/10080)
      cfg1009_ok primes1009_odd primes1009_nodup wStateInit_valid_1009 hc hx
      (by simp [cfg1009]; norm_num) (by simp [cfg1009]; norm_num) hf0 hfN hf
  · intro k
    exact weighted_block_bound (r := 2) (Pv := 1009)
      cfg1009_ok primes1009_odd primes1009_nodup wStateInit_valid_1009 hc hx k hf0 hf1 hfN hfN1 hf

end FareyThinV2

namespace FareyThinV2

set_option maxRecDepth 8192 in
private theorem upto6 : WChain cfg1009 0 6 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_of_chunk (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto12 : WChain cfg1009 0 12 wStateInit ⟨6357, 1431, 0, 1027, 0, 221, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto6 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto18 : WChain cfg1009 0 18 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto12 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto24 : WChain cfg1009 0 24 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto18 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto30 : WChain cfg1009 0 30 wStateInit ⟨6359, 1429, 0, 1025, 0, 219, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto24 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto36 : WChain cfg1009 0 36 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto30 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto42 : WChain cfg1009 0 42 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto36 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto48 : WChain cfg1009 0 48 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto42 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto54 : WChain cfg1009 0 54 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto48 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto60 : WChain cfg1009 0 60 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto54 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto66 : WChain cfg1009 0 66 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto60 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto72 : WChain cfg1009 0 72 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto66 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto78 : WChain cfg1009 0 78 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto72 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto84 : WChain cfg1009 0 84 wStateInit ⟨6345, 1443, 0, 1039, 0, 233, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto78 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto90 : WChain cfg1009 0 90 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto84 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto96 : WChain cfg1009 0 96 wStateInit ⟨6352, 1436, 0, 1032, 0, 226, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto90 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto102 : WChain cfg1009 0 102 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto96 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto108 : WChain cfg1009 0 108 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto102 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto114 : WChain cfg1009 0 114 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto108 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto120 : WChain cfg1009 0 120 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto114 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto126 : WChain cfg1009 0 126 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto120 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto132 : WChain cfg1009 0 132 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto126 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto138 : WChain cfg1009 0 138 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto132 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto144 : WChain cfg1009 0 144 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto138 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto150 : WChain cfg1009 0 150 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto144 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto156 : WChain cfg1009 0 156 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto150 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto162 : WChain cfg1009 0 162 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto156 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto168 : WChain cfg1009 0 168 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto162 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto174 : WChain cfg1009 0 174 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto168 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto180 : WChain cfg1009 0 180 wStateInit ⟨6300, 1488, 0, 1084, 0, 278, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto174 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto186 : WChain cfg1009 0 186 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto180 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto192 : WChain cfg1009 0 192 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto186 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto198 : WChain cfg1009 0 198 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto192 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto204 : WChain cfg1009 0 204 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto198 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto210 : WChain cfg1009 0 210 wStateInit ⟨6396, 1392, 0, 988, 0, 182, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto204 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto216 : WChain cfg1009 0 216 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto210 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto222 : WChain cfg1009 0 222 wStateInit ⟨6401, 1523, 0, 1119, 0, 313, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto216 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto228 : WChain cfg1009 0 228 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto222 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto234 : WChain cfg1009 0 234 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto228 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto240 : WChain cfg1009 0 240 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto234 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto246 : WChain cfg1009 0 246 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto240 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto252 : WChain cfg1009 0 252 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto246 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto258 : WChain cfg1009 0 258 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto252 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto264 : WChain cfg1009 0 264 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto258 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto270 : WChain cfg1009 0 270 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto264 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto276 : WChain cfg1009 0 276 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto270 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto282 : WChain cfg1009 0 282 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto276 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto288 : WChain cfg1009 0 288 wStateInit ⟨6312, 1476, 0, 1072, 0, 266, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto282 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto294 : WChain cfg1009 0 294 wStateInit ⟨6396, 1392, 0, 988, 0, 182, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto288 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto300 : WChain cfg1009 0 300 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto294 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto306 : WChain cfg1009 0 306 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto300 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto312 : WChain cfg1009 0 312 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto306 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto318 : WChain cfg1009 0 318 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto312 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto324 : WChain cfg1009 0 324 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto318 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto330 : WChain cfg1009 0 330 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto324 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto336 : WChain cfg1009 0 336 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto330 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto342 : WChain cfg1009 0 342 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto336 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto348 : WChain cfg1009 0 348 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto342 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto354 : WChain cfg1009 0 354 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto348 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto360 : WChain cfg1009 0 360 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto354 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto366 : WChain cfg1009 0 366 wStateInit ⟨6470, 1400, 0, 996, 0, 190, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto360 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto372 : WChain cfg1009 0 372 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto366 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto378 : WChain cfg1009 0 378 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto372 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto384 : WChain cfg1009 0 384 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto378 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto390 : WChain cfg1009 0 390 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto384 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto396 : WChain cfg1009 0 396 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto390 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto402 : WChain cfg1009 0 402 wStateInit ⟨6335, 1529, 0, 1125, 0, 319, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto396 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto408 : WChain cfg1009 0 408 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto402 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto414 : WChain cfg1009 0 414 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto408 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto420 : WChain cfg1009 0 420 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto414 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto426 : WChain cfg1009 0 426 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto420 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto432 : WChain cfg1009 0 432 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto426 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto438 : WChain cfg1009 0 438 wStateInit ⟨6359, 1499, 0, 1095, 0, 289, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto432 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto444 : WChain cfg1009 0 444 wStateInit ⟨6545, 1379, 0, 975, 0, 169, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto438 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto450 : WChain cfg1009 0 450 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto444 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto456 : WChain cfg1009 0 456 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto450 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto462 : WChain cfg1009 0 462 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto456 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto468 : WChain cfg1009 0 468 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto462 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto474 : WChain cfg1009 0 474 wStateInit ⟨6329, 1523, 0, 1119, 0, 313, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto468 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto480 : WChain cfg1009 0 480 wStateInit ⟨6345, 1443, 0, 1039, 0, 233, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto474 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto486 : WChain cfg1009 0 486 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto480 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto492 : WChain cfg1009 0 492 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto486 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto498 : WChain cfg1009 0 498 wStateInit ⟨6327, 1521, 0, 1117, 0, 311, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto492 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto504 : WChain cfg1009 0 504 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto498 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto510 : WChain cfg1009 0 510 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto504 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto516 : WChain cfg1009 0 516 wStateInit ⟨6534, 1372, 0, 968, 0, 162, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto510 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto522 : WChain cfg1009 0 522 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto516 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto528 : WChain cfg1009 0 528 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto522 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto534 : WChain cfg1009 0 534 wStateInit ⟨6325, 1519, 0, 1115, 0, 309, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto528 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto540 : WChain cfg1009 0 540 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto534 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto546 : WChain cfg1009 0 546 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto540 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto552 : WChain cfg1009 0 552 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto546 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto558 : WChain cfg1009 0 558 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto552 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto564 : WChain cfg1009 0 564 wStateInit ⟨6459, 1437, 0, 1033, 0, 227, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto558 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto570 : WChain cfg1009 0 570 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto564 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto576 : WChain cfg1009 0 576 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto570 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto582 : WChain cfg1009 0 582 wStateInit ⟨6363, 1477, 0, 1073, 0, 267, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto576 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto588 : WChain cfg1009 0 588 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto582 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto594 : WChain cfg1009 0 594 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto588 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto600 : WChain cfg1009 0 600 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto594 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto606 : WChain cfg1009 0 606 wStateInit ⟨6322, 1516, 0, 1112, 0, 306, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto600 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto612 : WChain cfg1009 0 612 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto606 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto618 : WChain cfg1009 0 618 wStateInit ⟨6341, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto612 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto624 : WChain cfg1009 0 624 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto618 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto630 : WChain cfg1009 0 630 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto624 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto636 : WChain cfg1009 0 636 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto630 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto642 : WChain cfg1009 0 642 wStateInit ⟨6361, 1475, 0, 1071, 0, 265, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto636 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto648 : WChain cfg1009 0 648 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto642 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto654 : WChain cfg1009 0 654 wStateInit ⟨6320, 1514, 0, 1110, 0, 304, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto648 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto660 : WChain cfg1009 0 660 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto654 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto666 : WChain cfg1009 0 666 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto660 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto672 : WChain cfg1009 0 672 wStateInit ⟨6336, 1452, 0, 1048, 0, 242, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto666 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto678 : WChain cfg1009 0 678 wStateInit ⟨6319, 1513, 0, 1109, 0, 303, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto672 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto684 : WChain cfg1009 0 684 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto678 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto690 : WChain cfg1009 0 690 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto684 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto696 : WChain cfg1009 0 696 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto690 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto702 : WChain cfg1009 0 702 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto696 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto708 : WChain cfg1009 0 708 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto702 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto714 : WChain cfg1009 0 714 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto708 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto720 : WChain cfg1009 0 720 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto714 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto726 : WChain cfg1009 0 726 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto720 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto732 : WChain cfg1009 0 732 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto726 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto738 : WChain cfg1009 0 738 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto732 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto744 : WChain cfg1009 0 744 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto738 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto750 : WChain cfg1009 0 750 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto744 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto756 : WChain cfg1009 0 756 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto750 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto762 : WChain cfg1009 0 762 wStateInit ⟨6317, 1511, 0, 1107, 0, 301, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto756 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto768 : WChain cfg1009 0 768 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto762 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto774 : WChain cfg1009 0 774 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto768 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto780 : WChain cfg1009 0 780 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto774 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto786 : WChain cfg1009 0 786 wStateInit ⟨6409, 1417, 0, 1013, 0, 207, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto780 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto792 : WChain cfg1009 0 792 wStateInit ⟨6316, 1472, 0, 1068, 0, 262, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto786 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto798 : WChain cfg1009 0 798 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto792 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto804 : WChain cfg1009 0 804 wStateInit ⟨6335, 1529, 0, 1125, 0, 319, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto798 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto810 : WChain cfg1009 0 810 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto804 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto816 : WChain cfg1009 0 816 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto810 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto822 : WChain cfg1009 0 822 wStateInit ⟨6353, 1471, 0, 1067, 0, 261, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto816 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto828 : WChain cfg1009 0 828 wStateInit ⟨6572, 1436, 0, 1032, 0, 226, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto822 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto834 : WChain cfg1009 0 834 wStateInit ⟨6315, 1509, 0, 1105, 0, 299, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto828 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto840 : WChain cfg1009 0 840 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto834 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto846 : WChain cfg1009 0 846 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto840 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto852 : WChain cfg1009 0 852 wStateInit ⟨6590, 1268, 0, 864, 0, 58, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto846 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto858 : WChain cfg1009 0 858 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto852 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto864 : WChain cfg1009 0 864 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto858 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto870 : WChain cfg1009 0 870 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto864 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto876 : WChain cfg1009 0 876 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto870 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto882 : WChain cfg1009 0 882 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto876 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto888 : WChain cfg1009 0 888 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto882 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto894 : WChain cfg1009 0 894 wStateInit ⟨6314, 1508, 0, 1104, 0, 298, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto888 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto900 : WChain cfg1009 0 900 wStateInit ⟨6408, 1380, 0, 976, 0, 170, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto894 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto906 : WChain cfg1009 0 906 wStateInit ⟨6314, 1508, 0, 1104, 0, 298, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto900 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto912 : WChain cfg1009 0 912 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto906 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto918 : WChain cfg1009 0 918 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto912 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto924 : WChain cfg1009 0 924 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto918 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto930 : WChain cfg1009 0 930 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto924 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto936 : WChain cfg1009 0 936 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto930 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto942 : WChain cfg1009 0 942 wStateInit ⟨6373, 1447, 0, 1043, 0, 237, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto936 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto948 : WChain cfg1009 0 948 wStateInit ⟨6329, 1523, 0, 1119, 0, 313, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto942 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto954 : WChain cfg1009 0 954 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto948 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto960 : WChain cfg1009 0 960 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto954 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto966 : WChain cfg1009 0 966 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto960 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto972 : WChain cfg1009 0 972 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto966 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto978 : WChain cfg1009 0 978 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto972 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto984 : WChain cfg1009 0 984 wStateInit ⟨6425, 1485, 0, 1081, 0, 275, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto978 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto990 : WChain cfg1009 0 990 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto984 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto996 : WChain cfg1009 0 996 wStateInit ⟨6327, 1521, 0, 1117, 0, 311, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto990 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1002 : WChain cfg1009 0 1002 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto996 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1008 : WChain cfg1009 0 1008 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1002 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1014 : WChain cfg1009 0 1014 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1008 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1020 : WChain cfg1009 0 1020 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1014 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1026 : WChain cfg1009 0 1026 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1020 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1032 : WChain cfg1009 0 1032 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1026 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1038 : WChain cfg1009 0 1038 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1032 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1044 : WChain cfg1009 0 1044 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1038 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1050 : WChain cfg1009 0 1050 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1044 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1056 : WChain cfg1009 0 1056 wStateInit ⟨6598, 1190, 1878, 786, 0, 0, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1050 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1062 : WChain cfg1009 0 1062 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1056 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1068 : WChain cfg1009 0 1068 wStateInit ⟨6325, 1519, 0, 1115, 0, 309, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1062 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1074 : WChain cfg1009 0 1074 wStateInit ⟨6311, 1505, 0, 1101, 0, 295, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1068 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1080 : WChain cfg1009 0 1080 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1074 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1086 : WChain cfg1009 0 1086 wStateInit ⟨6311, 1505, 0, 1101, 0, 295, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1080 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1092 : WChain cfg1009 0 1092 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1086 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1098 : WChain cfg1009 0 1098 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1092 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1104 : WChain cfg1009 0 1104 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1098 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1110 : WChain cfg1009 0 1110 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1104 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1116 : WChain cfg1009 0 1116 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1110 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1122 : WChain cfg1009 0 1122 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1116 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1128 : WChain cfg1009 0 1128 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1122 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1134 : WChain cfg1009 0 1134 wStateInit ⟨6484, 1304, 0, 900, 0, 94, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1128 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1140 : WChain cfg1009 0 1140 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1134 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1146 : WChain cfg1009 0 1146 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1140 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1152 : WChain cfg1009 0 1152 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1146 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1158 : WChain cfg1009 0 1158 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1152 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1164 : WChain cfg1009 0 1164 wStateInit ⟨6426, 1414, 0, 1010, 0, 204, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1158 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1170 : WChain cfg1009 0 1170 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1164 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1176 : WChain cfg1009 0 1176 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1170 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1182 : WChain cfg1009 0 1182 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1176 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1188 : WChain cfg1009 0 1188 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1182 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1194 : WChain cfg1009 0 1194 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1188 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1200 : WChain cfg1009 0 1200 wStateInit ⟨6630, 1158, 0, 754, 0, 0, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1194 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1206 : WChain cfg1009 0 1206 wStateInit ⟨6497, 1367, 0, 963, 0, 157, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1200 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1212 : WChain cfg1009 0 1212 wStateInit ⟨6322, 1516, 0, 1112, 0, 306, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1206 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1218 : WChain cfg1009 0 1218 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1212 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1224 : WChain cfg1009 0 1224 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1218 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1230 : WChain cfg1009 0 1230 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1224 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1236 : WChain cfg1009 0 1236 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1230 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1242 : WChain cfg1009 0 1242 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1236 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1248 : WChain cfg1009 0 1248 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1242 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1254 : WChain cfg1009 0 1254 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1248 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1260 : WChain cfg1009 0 1260 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1254 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1266 : WChain cfg1009 0 1266 wStateInit ⟨6309, 1503, 0, 1099, 0, 293, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1260 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1272 : WChain cfg1009 0 1272 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1266 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1278 : WChain cfg1009 0 1278 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1272 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1284 : WChain cfg1009 0 1284 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1278 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1290 : WChain cfg1009 0 1290 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1284 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1296 : WChain cfg1009 0 1296 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1290 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1302 : WChain cfg1009 0 1302 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1296 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1308 : WChain cfg1009 0 1308 wStateInit ⟨6320, 1514, 0, 1110, 0, 304, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1302 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1314 : WChain cfg1009 0 1314 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1308 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1320 : WChain cfg1009 0 1320 wStateInit ⟨6386, 1402, 0, 998, 0, 192, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1314 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1326 : WChain cfg1009 0 1326 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1320 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1332 : WChain cfg1009 0 1332 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1326 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1338 : WChain cfg1009 0 1338 wStateInit ⟨6308, 1502, 0, 1098, 0, 292, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1332 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1344 : WChain cfg1009 0 1344 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1338 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1350 : WChain cfg1009 0 1350 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1344 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1356 : WChain cfg1009 0 1356 wStateInit ⟨6319, 1513, 0, 1109, 0, 303, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1350 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1362 : WChain cfg1009 0 1362 wStateInit ⟨6362, 1448, 0, 1044, 0, 238, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1356 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1368 : WChain cfg1009 0 1368 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1362 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1374 : WChain cfg1009 0 1374 wStateInit ⟨6308, 1502, 0, 1098, 0, 292, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1368 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1380 : WChain cfg1009 0 1380 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1374 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1386 : WChain cfg1009 0 1386 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1380 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1392 : WChain cfg1009 0 1392 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1386 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1398 : WChain cfg1009 0 1398 wStateInit ⟨6540, 1270, 0, 866, 0, 60, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1392 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1404 : WChain cfg1009 0 1404 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1398 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1410 : WChain cfg1009 0 1410 wStateInit ⟨6386, 1510, 0, 1106, 0, 300, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1404 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1416 : WChain cfg1009 0 1416 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1410 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1422 : WChain cfg1009 0 1422 wStateInit ⟨6329, 1523, 0, 1119, 0, 313, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1416 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1428 : WChain cfg1009 0 1428 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1422 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1434 : WChain cfg1009 0 1434 wStateInit ⟨6584, 1226, 404, 822, 0, 16, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1428 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1440 : WChain cfg1009 0 1440 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1434 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1446 : WChain cfg1009 0 1446 wStateInit ⟨6307, 1501, 0, 1097, 0, 291, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1440 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1452 : WChain cfg1009 0 1452 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1446 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1458 : WChain cfg1009 0 1458 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1452 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1464 : WChain cfg1009 0 1464 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1458 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1470 : WChain cfg1009 0 1470 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1464 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1476 : WChain cfg1009 0 1476 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1470 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1482 : WChain cfg1009 0 1482 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1476 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1488 : WChain cfg1009 0 1488 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1482 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1494 : WChain cfg1009 0 1494 wStateInit ⟨6327, 1521, 0, 1117, 0, 311, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1488 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1500 : WChain cfg1009 0 1500 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1494 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1506 : WChain cfg1009 0 1506 wStateInit ⟨6307, 1501, 0, 1097, 0, 291, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1500 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1512 : WChain cfg1009 0 1512 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1506 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1518 : WChain cfg1009 0 1518 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1512 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1524 : WChain cfg1009 0 1524 wStateInit ⟨6317, 1511, 0, 1107, 0, 301, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1518 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1530 : WChain cfg1009 0 1530 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1524 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1536 : WChain cfg1009 0 1536 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1530 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1542 : WChain cfg1009 0 1542 wStateInit ⟨6510, 1298, 0, 894, 0, 88, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1536 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1548 : WChain cfg1009 0 1548 wStateInit ⟨6673, 1233, 0, 829, 0, 23, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1542 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1554 : WChain cfg1009 0 1554 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1548 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1560 : WChain cfg1009 0 1560 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1554 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1566 : WChain cfg1009 0 1566 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1560 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1572 : WChain cfg1009 0 1572 wStateInit ⟨6354, 1472, 0, 1068, 0, 262, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1566 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1578 : WChain cfg1009 0 1578 wStateInit ⟨6307, 1501, 0, 1097, 0, 291, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1572 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1584 : WChain cfg1009 0 1584 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1578 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1590 : WChain cfg1009 0 1590 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1584 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1596 : WChain cfg1009 0 1596 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1590 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1602 : WChain cfg1009 0 1602 wStateInit ⟨6325, 1519, 0, 1115, 0, 309, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1596 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1608 : WChain cfg1009 0 1608 wStateInit ⟨6387, 1477, 0, 1073, 0, 267, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1602 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1614 : WChain cfg1009 0 1614 wStateInit ⟨6306, 1500, 0, 1096, 0, 290, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1608 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1620 : WChain cfg1009 0 1620 wStateInit ⟨6452, 1336, 0, 932, 0, 126, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1614 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1626 : WChain cfg1009 0 1626 wStateInit ⟨6306, 1500, 0, 1096, 0, 290, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1620 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1632 : WChain cfg1009 0 1632 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1626 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1638 : WChain cfg1009 0 1638 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1632 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1644 : WChain cfg1009 0 1644 wStateInit ⟨6494, 1330, 0, 926, 0, 120, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1638 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1650 : WChain cfg1009 0 1650 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1644 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1656 : WChain cfg1009 0 1656 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1650 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1662 : WChain cfg1009 0 1662 wStateInit ⟨6306, 1500, 0, 1096, 0, 290, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1656 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1668 : WChain cfg1009 0 1668 wStateInit ⟨6671, 1153, 3549, 749, 0, 0, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1662 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1674 : WChain cfg1009 0 1674 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1668 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1680 : WChain cfg1009 0 1680 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1674 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1686 : WChain cfg1009 0 1686 wStateInit ⟨6306, 1500, 0, 1096, 0, 290, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1680 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1692 : WChain cfg1009 0 1692 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1686 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1698 : WChain cfg1009 0 1698 wStateInit ⟨6306, 1500, 0, 1096, 0, 290, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1692 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1704 : WChain cfg1009 0 1704 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1698 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1710 : WChain cfg1009 0 1710 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1704 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1716 : WChain cfg1009 0 1716 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1710 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1722 : WChain cfg1009 0 1722 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1716 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1728 : WChain cfg1009 0 1728 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1722 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1734 : WChain cfg1009 0 1734 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1728 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1740 : WChain cfg1009 0 1740 wStateInit ⟨6534, 1428, 0, 1024, 0, 218, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1734 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1746 : WChain cfg1009 0 1746 wStateInit ⟨6323, 1517, 0, 1113, 0, 307, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1740 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1752 : WChain cfg1009 0 1752 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1746 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1758 : WChain cfg1009 0 1758 wStateInit ⟨6306, 1500, 0, 1096, 0, 290, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1752 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1764 : WChain cfg1009 0 1764 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1758 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1770 : WChain cfg1009 0 1770 wStateInit ⟨6409, 1465, 0, 1061, 0, 255, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1764 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1776 : WChain cfg1009 0 1776 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1770 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1782 : WChain cfg1009 0 1782 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1776 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1788 : WChain cfg1009 0 1788 wStateInit ⟨6314, 1508, 0, 1104, 0, 298, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1782 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1794 : WChain cfg1009 0 1794 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1788 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1800 : WChain cfg1009 0 1800 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1794 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1806 : WChain cfg1009 0 1806 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1800 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1812 : WChain cfg1009 0 1812 wStateInit ⟨6314, 1508, 0, 1104, 0, 298, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1806 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1818 : WChain cfg1009 0 1818 wStateInit ⟨6322, 1516, 0, 1112, 0, 306, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1812 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1824 : WChain cfg1009 0 1824 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1818 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1830 : WChain cfg1009 0 1830 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1824 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1836 : WChain cfg1009 0 1836 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1830 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1842 : WChain cfg1009 0 1842 wStateInit ⟨6305, 1499, 0, 1095, 0, 289, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1836 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1848 : WChain cfg1009 0 1848 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1842 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1854 : WChain cfg1009 0 1854 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1848 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1860 : WChain cfg1009 0 1860 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1854 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1866 : WChain cfg1009 0 1866 wStateInit ⟨6305, 1499, 0, 1095, 0, 289, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1860 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1872 : WChain cfg1009 0 1872 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1866 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1878 : WChain cfg1009 0 1878 wStateInit ⟨6305, 1499, 0, 1095, 0, 289, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1872 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1884 : WChain cfg1009 0 1884 wStateInit ⟨6447, 1373, 0, 969, 0, 163, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1878 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1890 : WChain cfg1009 0 1890 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1884 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1896 : WChain cfg1009 0 1896 wStateInit ⟨6329, 1523, 0, 1119, 0, 313, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1890 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1902 : WChain cfg1009 0 1902 wStateInit ⟨6305, 1499, 0, 1095, 0, 289, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1896 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1908 : WChain cfg1009 0 1908 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1902 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1914 : WChain cfg1009 0 1914 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1908 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1920 : WChain cfg1009 0 1920 wStateInit ⟨6432, 1356, 0, 952, 0, 146, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1914 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1926 : WChain cfg1009 0 1926 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1920 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1932 : WChain cfg1009 0 1932 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1926 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1938 : WChain cfg1009 0 1938 wStateInit ⟨6578, 1772, 0, 1368, 0, 562, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1932 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1944 : WChain cfg1009 0 1944 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1938 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1950 : WChain cfg1009 0 1950 wStateInit ⟨6441, 1347, 0, 943, 0, 137, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1944 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1956 : WChain cfg1009 0 1956 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1950 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1962 : WChain cfg1009 0 1962 wStateInit ⟨6320, 1514, 0, 1110, 0, 304, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1956 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1968 : WChain cfg1009 0 1968 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1962 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1974 : WChain cfg1009 0 1974 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1968 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1980 : WChain cfg1009 0 1980 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1974 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1986 : WChain cfg1009 0 1986 wStateInit ⟨6305, 1499, 0, 1095, 0, 289, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1980 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1992 : WChain cfg1009 0 1992 wStateInit ⟨6327, 1521, 0, 1117, 0, 311, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1986 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto1998 : WChain cfg1009 0 1998 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1992 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2004 : WChain cfg1009 0 2004 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto1998 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2010 : WChain cfg1009 0 2010 wStateInit ⟨6335, 1529, 0, 1125, 0, 319, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2004 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2016 : WChain cfg1009 0 2016 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2010 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2022 : WChain cfg1009 0 2022 wStateInit ⟨6307, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2016 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2028 : WChain cfg1009 0 2028 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2022 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2034 : WChain cfg1009 0 2034 wStateInit ⟨6319, 1513, 0, 1109, 0, 303, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2028 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2040 : WChain cfg1009 0 2040 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2034 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2046 : WChain cfg1009 0 2046 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2040 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2052 : WChain cfg1009 0 2052 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2046 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2058 : WChain cfg1009 0 2058 wStateInit ⟨6307, 1481, 0, 1077, 0, 271, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2052 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2064 : WChain cfg1009 0 2064 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2058 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2070 : WChain cfg1009 0 2070 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2064 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2076 : WChain cfg1009 0 2076 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2070 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2082 : WChain cfg1009 0 2082 wStateInit ⟨6622, 1180, 0, 776, 0, 0, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2076 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2088 : WChain cfg1009 0 2088 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2082 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2094 : WChain cfg1009 0 2094 wStateInit ⟨6435, 1367, 0, 963, 0, 157, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2088 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2100 : WChain cfg1009 0 2100 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2094 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2106 : WChain cfg1009 0 2106 wStateInit ⟨6382, 1406, 0, 1002, 0, 196, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2100 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2112 : WChain cfg1009 0 2112 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2106 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2118 : WChain cfg1009 0 2118 wStateInit ⟨6616, 1186, 0, 782, 0, 0, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2112 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2124 : WChain cfg1009 0 2124 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2118 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2130 : WChain cfg1009 0 2130 wStateInit ⟨6451, 1407, 0, 1003, 0, 197, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2124 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2136 : WChain cfg1009 0 2136 wStateInit ⟨6325, 1519, 0, 1115, 0, 309, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2130 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2142 : WChain cfg1009 0 2142 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2136 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2148 : WChain cfg1009 0 2148 wStateInit ⟨6311, 1505, 0, 1101, 0, 295, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2142 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2154 : WChain cfg1009 0 2154 wStateInit ⟨6643, 1159, 0, 755, 0, 0, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2148 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2160 : WChain cfg1009 0 2160 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2154 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2166 : WChain cfg1009 0 2166 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2160 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2172 : WChain cfg1009 0 2172 wStateInit ⟨6311, 1505, 0, 1101, 0, 295, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2166 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2178 : WChain cfg1009 0 2178 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2172 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2184 : WChain cfg1009 0 2184 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2178 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2190 : WChain cfg1009 0 2190 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2184 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2196 : WChain cfg1009 0 2196 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2190 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2202 : WChain cfg1009 0 2202 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2196 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2208 : WChain cfg1009 0 2208 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2202 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2214 : WChain cfg1009 0 2214 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2208 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2220 : WChain cfg1009 0 2220 wStateInit ⟨6411, 1513, 0, 1109, 0, 303, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2214 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2226 : WChain cfg1009 0 2226 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2220 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2232 : WChain cfg1009 0 2232 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2226 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2238 : WChain cfg1009 0 2238 wStateInit ⟨6454, 1348, 0, 944, 0, 138, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2232 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2244 : WChain cfg1009 0 2244 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2238 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2250 : WChain cfg1009 0 2250 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2244 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2256 : WChain cfg1009 0 2256 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2250 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2262 : WChain cfg1009 0 2262 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2256 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2268 : WChain cfg1009 0 2268 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2262 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2274 : WChain cfg1009 0 2274 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2268 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2280 : WChain cfg1009 0 2280 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2274 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2286 : WChain cfg1009 0 2286 wStateInit ⟨6317, 1511, 0, 1107, 0, 301, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2280 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2292 : WChain cfg1009 0 2292 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2286 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2298 : WChain cfg1009 0 2298 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2292 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2304 : WChain cfg1009 0 2304 wStateInit ⟨6416, 1372, 0, 968, 0, 162, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2298 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2310 : WChain cfg1009 0 2310 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2304 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2316 : WChain cfg1009 0 2316 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2310 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2322 : WChain cfg1009 0 2322 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2316 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2328 : WChain cfg1009 0 2328 wStateInit ⟨6323, 1517, 0, 1113, 0, 307, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2322 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2334 : WChain cfg1009 0 2334 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2328 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2340 : WChain cfg1009 0 2340 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2334 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2346 : WChain cfg1009 0 2346 wStateInit ⟨6555, 1749, 0, 1345, 0, 539, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2340 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2352 : WChain cfg1009 0 2352 wStateInit ⟨6410, 1378, 0, 974, 0, 168, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2346 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2358 : WChain cfg1009 0 2358 wStateInit ⟨6316, 1510, 0, 1106, 0, 300, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2352 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2364 : WChain cfg1009 0 2364 wStateInit ⟨6485, 1329, 0, 925, 0, 119, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2358 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2370 : WChain cfg1009 0 2370 wStateInit ⟨6329, 1523, 0, 1119, 0, 313, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2364 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2376 : WChain cfg1009 0 2376 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2370 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2382 : WChain cfg1009 0 2382 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2376 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2388 : WChain cfg1009 0 2388 wStateInit ⟨6379, 1435, 0, 1031, 0, 225, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2382 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2394 : WChain cfg1009 0 2394 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2388 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2400 : WChain cfg1009 0 2400 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2394 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2406 : WChain cfg1009 0 2406 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2400 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2412 : WChain cfg1009 0 2412 wStateInit ⟨6335, 1529, 0, 1125, 0, 319, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2406 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2418 : WChain cfg1009 0 2418 wStateInit ⟨6408, 1542, 0, 1138, 0, 332, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2412 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2424 : WChain cfg1009 0 2424 wStateInit ⟨6322, 1516, 0, 1112, 0, 306, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2418 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2430 : WChain cfg1009 0 2430 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2424 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2436 : WChain cfg1009 0 2436 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2430 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2442 : WChain cfg1009 0 2442 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2436 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2448 : WChain cfg1009 0 2448 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2442 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2454 : WChain cfg1009 0 2454 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2448 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2460 : WChain cfg1009 0 2460 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2454 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2466 : WChain cfg1009 0 2466 wStateInit ⟨6342, 1482, 0, 1078, 0, 272, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2460 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2472 : WChain cfg1009 0 2472 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2466 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2478 : WChain cfg1009 0 2478 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2472 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2484 : WChain cfg1009 0 2484 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2478 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2490 : WChain cfg1009 0 2490 wStateInit ⟨6327, 1521, 0, 1117, 0, 311, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2484 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2496 : WChain cfg1009 0 2496 wStateInit ⟨6451, 1337, 0, 933, 0, 127, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2490 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2502 : WChain cfg1009 0 2502 wStateInit ⟨6315, 1509, 0, 1105, 0, 299, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2496 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2508 : WChain cfg1009 0 2508 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2502 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2514 : WChain cfg1009 0 2514 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2508 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2520 : WChain cfg1009 0 2520 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2514 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2526 : WChain cfg1009 0 2526 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2520 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2532 : WChain cfg1009 0 2532 wStateInit ⟨6309, 1503, 0, 1099, 0, 293, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2526 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2538 : WChain cfg1009 0 2538 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2532 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2544 : WChain cfg1009 0 2544 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2538 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2550 : WChain cfg1009 0 2550 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2544 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2556 : WChain cfg1009 0 2556 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2550 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2562 : WChain cfg1009 0 2562 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2556 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2568 : WChain cfg1009 0 2568 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2562 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2574 : WChain cfg1009 0 2574 wStateInit ⟨6347, 1441, 0, 1037, 0, 231, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2568 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2580 : WChain cfg1009 0 2580 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2574 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2586 : WChain cfg1009 0 2586 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2580 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2592 : WChain cfg1009 0 2592 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2586 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2598 : WChain cfg1009 0 2598 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2592 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2604 : WChain cfg1009 0 2604 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2598 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2610 : WChain cfg1009 0 2610 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2604 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2616 : WChain cfg1009 0 2616 wStateInit ⟨6320, 1514, 0, 1110, 0, 304, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2610 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2622 : WChain cfg1009 0 2622 wStateInit ⟨6540, 1734, 0, 1330, 0, 524, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2616 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2628 : WChain cfg1009 0 2628 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2622 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2634 : WChain cfg1009 0 2634 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2628 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2640 : WChain cfg1009 0 2640 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2634 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2646 : WChain cfg1009 0 2646 wStateInit ⟨6427, 1361, 0, 957, 0, 151, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2640 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2652 : WChain cfg1009 0 2652 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2646 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2658 : WChain cfg1009 0 2658 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2652 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2664 : WChain cfg1009 0 2664 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2658 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2670 : WChain cfg1009 0 2670 wStateInit ⟨6325, 1519, 0, 1115, 0, 309, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2664 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2676 : WChain cfg1009 0 2676 wStateInit ⟨6308, 1502, 0, 1098, 0, 292, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2670 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2682 : WChain cfg1009 0 2682 wStateInit ⟨6314, 1508, 0, 1104, 0, 298, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2676 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2688 : WChain cfg1009 0 2688 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2682 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2694 : WChain cfg1009 0 2694 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2688 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2700 : WChain cfg1009 0 2700 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2694 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2706 : WChain cfg1009 0 2706 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2700 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2712 : WChain cfg1009 0 2712 wStateInit ⟨6319, 1513, 0, 1109, 0, 303, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2706 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2718 : WChain cfg1009 0 2718 wStateInit ⟨6349, 1473, 0, 1069, 0, 263, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2712 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2724 : WChain cfg1009 0 2724 wStateInit ⟨6308, 1502, 0, 1098, 0, 292, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2718 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2730 : WChain cfg1009 0 2730 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2724 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2736 : WChain cfg1009 0 2736 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2730 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2742 : WChain cfg1009 0 2742 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2736 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2748 : WChain cfg1009 0 2748 wStateInit ⟨6308, 1502, 0, 1098, 0, 292, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2742 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2754 : WChain cfg1009 0 2754 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2748 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2760 : WChain cfg1009 0 2760 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2754 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2766 : WChain cfg1009 0 2766 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2760 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2772 : WChain cfg1009 0 2772 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2766 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2778 : WChain cfg1009 0 2778 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2772 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2784 : WChain cfg1009 0 2784 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2778 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2790 : WChain cfg1009 0 2790 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2784 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2796 : WChain cfg1009 0 2796 wStateInit ⟨6424, 1386, 0, 982, 0, 176, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2790 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2802 : WChain cfg1009 0 2802 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2796 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2808 : WChain cfg1009 0 2808 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2802 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2814 : WChain cfg1009 0 2814 wStateInit ⟨6335, 1529, 0, 1125, 0, 319, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2808 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2820 : WChain cfg1009 0 2820 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2814 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2826 : WChain cfg1009 0 2826 wStateInit ⟨6691, 1129, 0, 725, 0, 0, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2820 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2832 : WChain cfg1009 0 2832 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2826 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2838 : WChain cfg1009 0 2838 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2832 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2844 : WChain cfg1009 0 2844 wStateInit ⟨6329, 1523, 0, 1119, 0, 313, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2838 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2850 : WChain cfg1009 0 2850 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2844 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2856 : WChain cfg1009 0 2856 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2850 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2862 : WChain cfg1009 0 2862 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2856 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2868 : WChain cfg1009 0 2868 wStateInit ⟨6308, 1502, 0, 1098, 0, 292, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2862 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2874 : WChain cfg1009 0 2874 wStateInit ⟨6493, 1305, 0, 901, 0, 95, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2868 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2880 : WChain cfg1009 0 2880 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2874 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2886 : WChain cfg1009 0 2886 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2880 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2892 : WChain cfg1009 0 2892 wStateInit ⟨6307, 1501, 0, 1097, 0, 291, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2886 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2898 : WChain cfg1009 0 2898 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2892 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2904 : WChain cfg1009 0 2904 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2898 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2910 : WChain cfg1009 0 2910 wStateInit ⟨6323, 1517, 0, 1113, 0, 307, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2904 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2916 : WChain cfg1009 0 2916 wStateInit ⟨6401, 1387, 0, 983, 0, 177, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2910 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2922 : WChain cfg1009 0 2922 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2916 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2928 : WChain cfg1009 0 2928 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2922 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2934 : WChain cfg1009 0 2934 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2928 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2940 : WChain cfg1009 0 2940 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2934 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2946 : WChain cfg1009 0 2946 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2940 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2952 : WChain cfg1009 0 2952 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2946 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2958 : WChain cfg1009 0 2958 wStateInit ⟨6532, 1726, 0, 1322, 0, 516, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2952 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2964 : WChain cfg1009 0 2964 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2958 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2970 : WChain cfg1009 0 2970 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2964 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2976 : WChain cfg1009 0 2976 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2970 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2982 : WChain cfg1009 0 2982 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2976 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2988 : WChain cfg1009 0 2988 wStateInit ⟨6327, 1521, 0, 1117, 0, 311, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2982 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto2994 : WChain cfg1009 0 2994 wStateInit ⟨6360, 1438, 0, 1034, 0, 228, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2988 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3000 : WChain cfg1009 0 3000 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto2994 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3006 : WChain cfg1009 0 3006 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3000 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3012 : WChain cfg1009 0 3012 wStateInit ⟨6307, 1501, 0, 1097, 0, 291, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3006 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3018 : WChain cfg1009 0 3018 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3012 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3024 : WChain cfg1009 0 3024 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3018 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3030 : WChain cfg1009 0 3030 wStateInit ⟨6322, 1516, 0, 1112, 0, 306, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3024 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3036 : WChain cfg1009 0 3036 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3030 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3042 : WChain cfg1009 0 3042 wStateInit ⟨6359, 1429, 0, 1025, 0, 219, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3036 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3048 : WChain cfg1009 0 3048 wStateInit ⟨6317, 1511, 0, 1107, 0, 301, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3042 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3054 : WChain cfg1009 0 3054 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3048 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3060 : WChain cfg1009 0 3060 wStateInit ⟨6495, 1589, 0, 1185, 0, 379, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3054 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3066 : WChain cfg1009 0 3066 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3060 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3072 : WChain cfg1009 0 3072 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3066 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3078 : WChain cfg1009 0 3078 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3072 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3084 : WChain cfg1009 0 3084 wStateInit ⟨6307, 1501, 0, 1097, 0, 291, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3078 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3090 : WChain cfg1009 0 3090 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3084 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3096 : WChain cfg1009 0 3096 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3090 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3102 : WChain cfg1009 0 3102 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3096 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3108 : WChain cfg1009 0 3108 wStateInit ⟨6426, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3102 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3114 : WChain cfg1009 0 3114 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3108 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3120 : WChain cfg1009 0 3120 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3114 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3126 : WChain cfg1009 0 3126 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3120 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3132 : WChain cfg1009 0 3132 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3126 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3138 : WChain cfg1009 0 3138 wStateInit ⟨6563, 1235, 0, 831, 0, 25, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3132 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3144 : WChain cfg1009 0 3144 wStateInit ⟨6316, 1510, 0, 1106, 0, 300, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3138 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3150 : WChain cfg1009 0 3150 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3144 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3156 : WChain cfg1009 0 3156 wStateInit ⟨6328, 1480, 0, 1076, 0, 270, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3150 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3162 : WChain cfg1009 0 3162 wStateInit ⟨6527, 1721, 0, 1317, 0, 511, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3156 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3168 : WChain cfg1009 0 3168 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3162 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3174 : WChain cfg1009 0 3174 wStateInit ⟨6617, 1391, 0, 987, 0, 181, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3168 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3180 : WChain cfg1009 0 3180 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3174 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3186 : WChain cfg1009 0 3186 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3180 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3192 : WChain cfg1009 0 3192 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3186 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3198 : WChain cfg1009 0 3198 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3192 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3204 : WChain cfg1009 0 3204 wStateInit ⟨6344, 1500, 0, 1096, 0, 290, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3198 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3210 : WChain cfg1009 0 3210 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3204 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3216 : WChain cfg1009 0 3216 wStateInit ⟨6335, 1529, 0, 1125, 0, 319, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3210 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3222 : WChain cfg1009 0 3222 wStateInit ⟨6311, 1505, 0, 1101, 0, 295, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3216 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3228 : WChain cfg1009 0 3228 wStateInit ⟨6306, 1500, 0, 1096, 0, 290, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3222 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3234 : WChain cfg1009 0 3234 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3228 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3240 : WChain cfg1009 0 3240 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3234 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3246 : WChain cfg1009 0 3246 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3240 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3252 : WChain cfg1009 0 3252 wStateInit ⟨6306, 1500, 0, 1096, 0, 290, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3246 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3258 : WChain cfg1009 0 3258 wStateInit ⟨6311, 1505, 0, 1101, 0, 295, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3252 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3264 : WChain cfg1009 0 3264 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3258 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3270 : WChain cfg1009 0 3270 wStateInit ⟨6397, 1437, 0, 1033, 0, 227, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3264 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3276 : WChain cfg1009 0 3276 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3270 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3282 : WChain cfg1009 0 3282 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3276 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3288 : WChain cfg1009 0 3288 wStateInit ⟨6315, 1509, 0, 1105, 0, 299, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3282 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3294 : WChain cfg1009 0 3294 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3288 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3300 : WChain cfg1009 0 3300 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3294 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3306 : WChain cfg1009 0 3306 wStateInit ⟨6517, 1711, 0, 1307, 0, 501, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3300 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3312 : WChain cfg1009 0 3312 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3306 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3318 : WChain cfg1009 0 3318 wStateInit ⟨6329, 1523, 0, 1119, 0, 313, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3312 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3324 : WChain cfg1009 0 3324 wStateInit ⟨6306, 1500, 0, 1096, 0, 290, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3318 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3330 : WChain cfg1009 0 3330 wStateInit ⟨6388, 1536, 0, 1132, 0, 326, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3324 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3336 : WChain cfg1009 0 3336 wStateInit ⟨6401, 1423, 0, 1019, 0, 213, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3330 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3342 : WChain cfg1009 0 3342 wStateInit ⟨6302, 1496, 0, 1092, 0, 286, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3336 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3348 : WChain cfg1009 0 3348 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3342 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3354 : WChain cfg1009 0 3354 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3348 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3360 : WChain cfg1009 0 3360 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3354 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3366 : WChain cfg1009 0 3366 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3360 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3372 : WChain cfg1009 0 3372 wStateInit ⟨6324, 1482, 0, 1078, 0, 272, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3366 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3378 : WChain cfg1009 0 3378 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3372 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3384 : WChain cfg1009 0 3384 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3378 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3390 : WChain cfg1009 0 3390 wStateInit ⟨6319, 1513, 0, 1109, 0, 303, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3384 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3396 : WChain cfg1009 0 3396 wStateInit ⟨6380, 1426, 0, 1022, 0, 216, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3390 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3402 : WChain cfg1009 0 3402 wStateInit ⟨6311, 1477, 0, 1073, 0, 267, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3396 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3408 : WChain cfg1009 0 3408 wStateInit ⟨6601, 1257, 0, 853, 0, 47, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3402 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3414 : WChain cfg1009 0 3414 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3408 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3420 : WChain cfg1009 0 3420 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3414 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3426 : WChain cfg1009 0 3426 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3420 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3432 : WChain cfg1009 0 3432 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3426 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3438 : WChain cfg1009 0 3438 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3432 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3444 : WChain cfg1009 0 3444 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3438 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3450 : WChain cfg1009 0 3450 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3444 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3456 : WChain cfg1009 0 3456 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3450 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3462 : WChain cfg1009 0 3462 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3456 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3468 : WChain cfg1009 0 3468 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3462 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3474 : WChain cfg1009 0 3474 wStateInit ⟨6373, 1441, 0, 1037, 0, 231, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3468 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3480 : WChain cfg1009 0 3480 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3474 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3486 : WChain cfg1009 0 3486 wStateInit ⟨6327, 1521, 0, 1117, 0, 311, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3480 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3492 : WChain cfg1009 0 3492 wStateInit ⟨6323, 1517, 0, 1113, 0, 307, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3486 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3498 : WChain cfg1009 0 3498 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3492 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3504 : WChain cfg1009 0 3504 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3498 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3510 : WChain cfg1009 0 3510 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3504 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3516 : WChain cfg1009 0 3516 wStateInit ⟨6588, 1218, 0, 814, 0, 8, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3510 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3522 : WChain cfg1009 0 3522 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3516 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3528 : WChain cfg1009 0 3528 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3522 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3534 : WChain cfg1009 0 3534 wStateInit ⟨6511, 1705, 0, 1301, 0, 495, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3528 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3540 : WChain cfg1009 0 3540 wStateInit ⟨6392, 1482, 0, 1078, 0, 272, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3534 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3546 : WChain cfg1009 0 3546 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3540 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3552 : WChain cfg1009 0 3552 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3546 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3558 : WChain cfg1009 0 3558 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3552 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3564 : WChain cfg1009 0 3564 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3558 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3570 : WChain cfg1009 0 3570 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3564 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3576 : WChain cfg1009 0 3576 wStateInit ⟨6314, 1508, 0, 1104, 0, 298, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3570 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3582 : WChain cfg1009 0 3582 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3576 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3588 : WChain cfg1009 0 3588 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3582 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3594 : WChain cfg1009 0 3594 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3588 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3600 : WChain cfg1009 0 3600 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3594 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3606 : WChain cfg1009 0 3606 wStateInit ⟨6392, 1404, 0, 1000, 0, 194, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3600 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3612 : WChain cfg1009 0 3612 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3606 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3618 : WChain cfg1009 0 3618 wStateInit ⟨6339, 1525, 0, 1121, 0, 315, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3612 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3624 : WChain cfg1009 0 3624 wStateInit ⟨6314, 1508, 0, 1104, 0, 298, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3618 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3630 : WChain cfg1009 0 3630 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3624 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3636 : WChain cfg1009 0 3636 wStateInit ⟨6322, 1516, 0, 1112, 0, 306, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3630 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3642 : WChain cfg1009 0 3642 wStateInit ⟨6321, 1475, 0, 1071, 0, 265, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3636 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3648 : WChain cfg1009 0 3648 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3642 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3654 : WChain cfg1009 0 3654 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3648 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3660 : WChain cfg1009 0 3660 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3654 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3666 : WChain cfg1009 0 3666 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3660 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3672 : WChain cfg1009 0 3672 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3666 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3678 : WChain cfg1009 0 3678 wStateInit ⟨6350, 1446, 0, 1042, 0, 236, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3672 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3684 : WChain cfg1009 0 3684 wStateInit ⟨6305, 1499, 0, 1095, 0, 289, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3678 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3690 : WChain cfg1009 0 3690 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3684 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3696 : WChain cfg1009 0 3696 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3690 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3702 : WChain cfg1009 0 3702 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3696 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3708 : WChain cfg1009 0 3708 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3702 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3714 : WChain cfg1009 0 3714 wStateInit ⟨6485, 1311, 0, 907, 0, 101, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3708 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3720 : WChain cfg1009 0 3720 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3714 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3726 : WChain cfg1009 0 3726 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3720 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3732 : WChain cfg1009 0 3732 wStateInit ⟨6305, 1499, 0, 1095, 0, 289, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3726 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3738 : WChain cfg1009 0 3738 wStateInit ⟨6325, 1519, 0, 1115, 0, 309, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3732 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3744 : WChain cfg1009 0 3744 wStateInit ⟨6531, 1257, 0, 853, 0, 47, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3738 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3750 : WChain cfg1009 0 3750 wStateInit ⟨6584, 1204, 814, 800, 0, 0, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3744 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3756 : WChain cfg1009 0 3756 wStateInit ⟨6443, 1361, 0, 957, 0, 151, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3750 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3762 : WChain cfg1009 0 3762 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3756 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3768 : WChain cfg1009 0 3768 wStateInit ⟨6313, 1507, 0, 1103, 0, 297, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3762 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3774 : WChain cfg1009 0 3774 wStateInit ⟨6514, 1708, 0, 1304, 0, 498, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3768 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3780 : WChain cfg1009 0 3780 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3774 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3786 : WChain cfg1009 0 3786 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3780 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3792 : WChain cfg1009 0 3792 wStateInit ⟨6329, 1523, 0, 1119, 0, 313, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3786 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3798 : WChain cfg1009 0 3798 wStateInit ⟨6309, 1503, 0, 1099, 0, 293, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3792 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3804 : WChain cfg1009 0 3804 wStateInit ⟨6305, 1499, 0, 1095, 0, 289, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3798 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3810 : WChain cfg1009 0 3810 wStateInit ⟨6413, 1415, 2, 1011, 0, 205, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3804 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3816 : WChain cfg1009 0 3816 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3810 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3822 : WChain cfg1009 0 3822 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3816 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3828 : WChain cfg1009 0 3828 wStateInit ⟨6595, 1367, 0, 963, 0, 157, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3822 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3834 : WChain cfg1009 0 3834 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3828 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3840 : WChain cfg1009 0 3840 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3834 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3846 : WChain cfg1009 0 3846 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3840 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3852 : WChain cfg1009 0 3852 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3846 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3858 : WChain cfg1009 0 3858 wStateInit ⟨6381, 1415, 0, 1011, 0, 205, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3852 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3864 : WChain cfg1009 0 3864 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3858 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3870 : WChain cfg1009 0 3870 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3864 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3876 : WChain cfg1009 0 3876 wStateInit ⟨6578, 1772, 0, 1368, 0, 562, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3870 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3882 : WChain cfg1009 0 3882 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3876 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3888 : WChain cfg1009 0 3888 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3882 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3894 : WChain cfg1009 0 3894 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3888 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3900 : WChain cfg1009 0 3900 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3894 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3906 : WChain cfg1009 0 3906 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3900 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3912 : WChain cfg1009 0 3912 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3906 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3918 : WChain cfg1009 0 3918 wStateInit ⟨6393, 1403, 0, 999, 0, 193, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3912 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3924 : WChain cfg1009 0 3924 wStateInit ⟨6320, 1514, 0, 1110, 0, 304, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3918 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3930 : WChain cfg1009 0 3930 wStateInit ⟨6316, 1510, 0, 1106, 0, 300, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3924 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3936 : WChain cfg1009 0 3936 wStateInit ⟨6358, 1552, 0, 1148, 0, 342, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3930 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3942 : WChain cfg1009 0 3942 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3936 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3948 : WChain cfg1009 0 3948 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3942 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3954 : WChain cfg1009 0 3954 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3948 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3960 : WChain cfg1009 0 3960 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3954 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3966 : WChain cfg1009 0 3966 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3960 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3972 : WChain cfg1009 0 3972 wStateInit ⟨6305, 1499, 0, 1095, 0, 289, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3966 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3978 : WChain cfg1009 0 3978 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3972 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3984 : WChain cfg1009 0 3984 wStateInit ⟨6327, 1521, 0, 1117, 0, 311, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3978 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3990 : WChain cfg1009 0 3990 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3984 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto3996 : WChain cfg1009 0 3996 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3990 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4002 : WChain cfg1009 0 4002 wStateInit ⟨6494, 1688, 0, 1284, 0, 478, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto3996 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4008 : WChain cfg1009 0 4008 wStateInit ⟨6312, 1506, 0, 1102, 0, 296, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4002 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4014 : WChain cfg1009 0 4014 wStateInit ⟨6481, 1329, 0, 925, 0, 119, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4008 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4020 : WChain cfg1009 0 4020 wStateInit ⟨6335, 1529, 0, 1125, 0, 319, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4014 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4026 : WChain cfg1009 0 4026 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4020 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4032 : WChain cfg1009 0 4032 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4026 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4038 : WChain cfg1009 0 4038 wStateInit ⟨6327, 1469, 0, 1065, 0, 259, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4032 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4044 : WChain cfg1009 0 4044 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4038 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4050 : WChain cfg1009 0 4050 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4044 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4056 : WChain cfg1009 0 4056 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4050 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4062 : WChain cfg1009 0 4062 wStateInit ⟨6349, 1447, 0, 1043, 0, 237, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4056 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4068 : WChain cfg1009 0 4068 wStateInit ⟨6319, 1513, 0, 1109, 0, 303, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4062 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4074 : WChain cfg1009 0 4074 wStateInit ⟨6323, 1517, 0, 1113, 0, 307, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4068 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4080 : WChain cfg1009 0 4080 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4074 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4086 : WChain cfg1009 0 4086 wStateInit ⟨6308, 1502, 0, 1098, 0, 292, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4080 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4092 : WChain cfg1009 0 4092 wStateInit ⟨6716, 1234, 0, 830, 0, 24, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4086 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4098 : WChain cfg1009 0 4098 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4092 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4104 : WChain cfg1009 0 4104 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4098 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4110 : WChain cfg1009 0 4110 wStateInit ⟨6315, 1509, 0, 1105, 0, 299, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4104 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4116 : WChain cfg1009 0 4116 wStateInit ⟨6398, 1390, 0, 986, 0, 180, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4110 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4122 : WChain cfg1009 0 4122 wStateInit ⟨6308, 1502, 0, 1098, 0, 292, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4116 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4128 : WChain cfg1009 0 4128 wStateInit ⟨6606, 1300, 0, 896, 0, 90, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4122 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4134 : WChain cfg1009 0 4134 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4128 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4140 : WChain cfg1009 0 4140 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4134 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4146 : WChain cfg1009 0 4146 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4140 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4152 : WChain cfg1009 0 4152 wStateInit ⟨6446, 1372, 0, 968, 0, 162, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4146 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4158 : WChain cfg1009 0 4158 wStateInit ⟨6507, 1281, 0, 877, 0, 71, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4152 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4164 : WChain cfg1009 0 4164 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4158 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4170 : WChain cfg1009 0 4170 wStateInit ⟨6315, 1509, 0, 1105, 0, 299, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4164 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4176 : WChain cfg1009 0 4176 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4170 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4182 : WChain cfg1009 0 4182 wStateInit ⟨6507, 1701, 0, 1297, 0, 491, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4176 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4188 : WChain cfg1009 0 4188 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4182 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4194 : WChain cfg1009 0 4194 wStateInit ⟨6308, 1502, 0, 1098, 0, 292, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4188 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4200 : WChain cfg1009 0 4200 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4194 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4206 : WChain cfg1009 0 4206 wStateInit ⟨6445, 1351, 0, 947, 0, 141, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4200 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4212 : WChain cfg1009 0 4212 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4206 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4218 : WChain cfg1009 0 4218 wStateInit ⟨6498, 1692, 0, 1288, 0, 482, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4212 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4224 : WChain cfg1009 0 4224 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4218 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4230 : WChain cfg1009 0 4230 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4224 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4236 : WChain cfg1009 0 4236 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4230 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4242 : WChain cfg1009 0 4242 wStateInit ⟨6322, 1516, 0, 1112, 0, 306, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4236 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4248 : WChain cfg1009 0 4248 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4242 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4254 : WChain cfg1009 0 4254 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4248 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4260 : WChain cfg1009 0 4260 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4254 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4266 : WChain cfg1009 0 4266 wStateInit ⟨6340, 1512, 0, 1108, 0, 302, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4260 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4272 : WChain cfg1009 0 4272 wStateInit ⟨6491, 1353, 0, 949, 0, 143, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4266 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4278 : WChain cfg1009 0 4278 wStateInit ⟨6488, 1682, 0, 1278, 0, 472, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4272 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4284 : WChain cfg1009 0 4284 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4278 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4290 : WChain cfg1009 0 4290 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4284 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4296 : WChain cfg1009 0 4296 wStateInit ⟨6311, 1505, 0, 1101, 0, 295, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4290 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4302 : WChain cfg1009 0 4302 wStateInit ⟨6308, 1502, 0, 1098, 0, 292, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4296 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4308 : WChain cfg1009 0 4308 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4302 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4314 : WChain cfg1009 0 4314 wStateInit ⟨6301, 1495, 0, 1091, 0, 285, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4308 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4320 : WChain cfg1009 0 4320 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4314 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4326 : WChain cfg1009 0 4326 wStateInit ⟨6541, 1295, 0, 891, 0, 85, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4320 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4332 : WChain cfg1009 0 4332 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4326 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4338 : WChain cfg1009 0 4338 wStateInit ⟨6307, 1501, 0, 1097, 0, 291, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4332 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4344 : WChain cfg1009 0 4344 wStateInit ⟨6311, 1505, 0, 1101, 0, 295, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4338 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4350 : WChain cfg1009 0 4350 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4344 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4356 : WChain cfg1009 0 4356 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4350 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4362 : WChain cfg1009 0 4362 wStateInit ⟨6614, 1180, 0, 776, 0, 0, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4356 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4368 : WChain cfg1009 0 4368 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4362 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4374 : WChain cfg1009 0 4374 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4368 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4380 : WChain cfg1009 0 4380 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4374 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4386 : WChain cfg1009 0 4386 wStateInit ⟨6504, 1698, 0, 1294, 0, 488, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4380 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4392 : WChain cfg1009 0 4392 wStateInit ⟨6413, 1457, 0, 1053, 0, 247, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4386 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4398 : WChain cfg1009 0 4398 wStateInit ⟨6300, 1494, 0, 1090, 0, 284, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4392 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4404 : WChain cfg1009 0 4404 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4398 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4410 : WChain cfg1009 0 4410 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4404 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4416 : WChain cfg1009 0 4416 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4410 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4422 : WChain cfg1009 0 4422 wStateInit ⟨6335, 1529, 0, 1125, 0, 319, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4416 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4428 : WChain cfg1009 0 4428 wStateInit ⟨6508, 1402, 0, 998, 0, 192, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4422 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4434 : WChain cfg1009 0 4434 wStateInit ⟨6383, 1411, 0, 1007, 0, 201, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4428 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4440 : WChain cfg1009 0 4440 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4434 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4446 : WChain cfg1009 0 4446 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4440 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4452 : WChain cfg1009 0 4452 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4446 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4458 : WChain cfg1009 0 4458 wStateInit ⟨6300, 1494, 0, 1090, 0, 284, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4452 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4464 : WChain cfg1009 0 4464 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4458 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4470 : WChain cfg1009 0 4470 wStateInit ⟨6314, 1508, 0, 1104, 0, 298, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4464 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4476 : WChain cfg1009 0 4476 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4470 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4482 : WChain cfg1009 0 4482 wStateInit ⟨6327, 1521, 0, 1117, 0, 311, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4476 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4488 : WChain cfg1009 0 4488 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4482 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4494 : WChain cfg1009 0 4494 wStateInit ⟨6321, 1515, 0, 1111, 0, 305, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4488 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4500 : WChain cfg1009 0 4500 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4494 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4506 : WChain cfg1009 0 4506 wStateInit ⟨6623, 1171, 0, 767, 0, 0, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4500 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4512 : WChain cfg1009 0 4512 wStateInit ⟨6351, 1545, 0, 1141, 0, 335, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4506 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4518 : WChain cfg1009 0 4518 wStateInit ⟨6307, 1501, 0, 1097, 0, 291, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4512 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4524 : WChain cfg1009 0 4524 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4518 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4530 : WChain cfg1009 0 4530 wStateInit ⟨6314, 1508, 0, 1104, 0, 298, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4524 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4536 : WChain cfg1009 0 4536 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4530 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4542 : WChain cfg1009 0 4542 wStateInit ⟨6300, 1494, 0, 1090, 0, 284, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4536 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4548 : WChain cfg1009 0 4548 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4542 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4554 : WChain cfg1009 0 4554 wStateInit ⟨6407, 1601, 0, 1197, 0, 391, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4548 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4560 : WChain cfg1009 0 4560 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4554 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4566 : WChain cfg1009 0 4566 wStateInit ⟨6329, 1465, 0, 1061, 0, 255, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4560 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4572 : WChain cfg1009 0 4572 wStateInit ⟨6317, 1511, 0, 1107, 0, 301, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4566 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4578 : WChain cfg1009 0 4578 wStateInit ⟨6320, 1514, 0, 1110, 0, 304, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4572 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4584 : WChain cfg1009 0 4584 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4578 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4590 : WChain cfg1009 0 4590 wStateInit ⟨6445, 1639, 0, 1235, 0, 429, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4584 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4596 : WChain cfg1009 0 4596 wStateInit ⟨6304, 1498, 0, 1094, 0, 288, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4590 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4602 : WChain cfg1009 0 4602 wStateInit ⟨6340, 1534, 0, 1130, 0, 324, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4596 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4608 : WChain cfg1009 0 4608 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4602 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4614 : WChain cfg1009 0 4614 wStateInit ⟨6300, 1494, 0, 1090, 0, 284, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4608 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4620 : WChain cfg1009 0 4620 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4614 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4626 : WChain cfg1009 0 4626 wStateInit ⟨6307, 1501, 0, 1097, 0, 291, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4620 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4632 : WChain cfg1009 0 4632 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4626 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4638 : WChain cfg1009 0 4638 wStateInit ⟨6300, 1494, 0, 1090, 0, 284, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4632 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4644 : WChain cfg1009 0 4644 wStateInit ⟨6356, 1550, 0, 1146, 0, 340, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4638 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4650 : WChain cfg1009 0 4650 wStateInit ⟨6378, 1572, 0, 1168, 0, 362, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4644 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4656 : WChain cfg1009 0 4656 wStateInit ⟨6323, 1517, 0, 1113, 0, 307, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4650 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4662 : WChain cfg1009 0 4662 wStateInit ⟨6365, 1559, 0, 1155, 0, 349, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4656 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4668 : WChain cfg1009 0 4668 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4662 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4674 : WChain cfg1009 0 4674 wStateInit ⟨6654, 1522, 0, 1118, 0, 312, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4668 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4680 : WChain cfg1009 0 4680 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4674 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4686 : WChain cfg1009 0 4686 wStateInit ⟨6332, 1526, 0, 1122, 0, 316, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4680 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4692 : WChain cfg1009 0 4692 wStateInit ⟨6555, 1749, 0, 1345, 0, 539, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4686 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4698 : WChain cfg1009 0 4698 wStateInit ⟨6384, 1578, 0, 1174, 0, 368, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4692 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4704 : WChain cfg1009 0 4704 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4698 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4710 : WChain cfg1009 0 4710 wStateInit ⟨6313, 1507, 0, 1103, 0, 297, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4704 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4716 : WChain cfg1009 0 4716 wStateInit ⟨6316, 1510, 0, 1106, 0, 300, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4710 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4722 : WChain cfg1009 0 4722 wStateInit ⟨6300, 1494, 0, 1090, 0, 284, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4716 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4728 : WChain cfg1009 0 4728 wStateInit ⟨6310, 1504, 0, 1100, 0, 294, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4722 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4734 : WChain cfg1009 0 4734 wStateInit ⟨6307, 1501, 0, 1097, 0, 291, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4728 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4740 : WChain cfg1009 0 4740 wStateInit ⟨6329, 1523, 0, 1119, 0, 313, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4734 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4746 : WChain cfg1009 0 4746 wStateInit ⟨6319, 1513, 0, 1109, 0, 303, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4740 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4752 : WChain cfg1009 0 4752 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4746 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4758 : WChain cfg1009 0 4758 wStateInit ⟨6338, 1532, 0, 1128, 0, 322, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4752 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4764 : WChain cfg1009 0 4764 wStateInit ⟨6303, 1497, 0, 1093, 0, 287, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4758 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4770 : WChain cfg1009 0 4770 wStateInit ⟨6345, 1539, 0, 1135, 0, 329, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4764 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4776 : WChain cfg1009 0 4776 wStateInit ⟨6462, 1352, 0, 948, 0, 142, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4770 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4782 : WChain cfg1009 0 4782 wStateInit ⟨6300, 1494, 0, 1090, 0, 284, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4776 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4788 : WChain cfg1009 0 4788 wStateInit ⟨6430, 1624, 0, 1220, 0, 414, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4782 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem upto4794 : WChain cfg1009 0 4794 wStateInit ⟨6499, 1693, 0, 1289, 0, 483, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4788 (wChain_of_chunk (by decide +kernel))

set_option maxRecDepth 8192 in
private theorem w1009_all : WChain cfg1009 0 4800 wStateInit ⟨6297, 1491, 0, 1087, 0, 281, 0, 0, 0⟩ :=
  wChain_trans (k2 := 6) upto4794 (wChain_of_chunk (by decide +kernel))

end FareyThinV2

end

theorem OMA.solution : OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H1 :=
  FareyThinV2.of_weight_tiles1009 FareyThinV2.w1009_all
