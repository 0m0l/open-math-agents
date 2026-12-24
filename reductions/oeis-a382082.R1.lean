import OMAStatements.S_oeis_a382082
import Mathlib

-- Reduction oeis-a382082.R1
-- Credit: @para1lel
/-!
The carry equations give a dichotomy for addition to the decimal reversal.
If the width stays the same all raw column sums are at most nine. If it grows
they all belong to {0,11}. In particular, each pair of opposite places has
at most 63 possible ordered pairs of digits.

We prove uniform zero density of the Fibonacci indices satisfying the
palindrome test, without any Diophantine approximation hypothesis. For
fixed k we skip the outer six positions. The next k low places are exactly
uniform on complete periods. On an arithmetic progression preserving those
places, a small irrational rotation separates the high words. Averaging
these progression counts costs only a bounded boundary term depending on k.

For finiteness we ask for two further estimates on indices between consecutive
cubes. Each weight is m halved for every failed pair test in a window of m
places. Each estimate is uniform in the number k of initial tests, but its
threshold may depend on k. A palindrome contributes m² to the product.

The logarithmic rotation arguments adapt A214923.R2, with source links below.
The lower digit calculation reuses our proof for A177374 in PR #292906.
-/
namespace OMA.R_oeis_a382082_R1
open Finset OMA.S_oeis_a382082
open Filter
open scoped Classical

/-- Uniform marginal bound for the two consecutive windows. The starting
threshold in m is allowed to depend on k. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ m : ℕ in atTop,
    let good := fun j i : ℕ =>
      let x := Nat.fib (m^3+j)
      let s := x / 10^i % 10 + x / 10^((Nat.digits 10 x).length-1-i) % 10
      s ≤ 9 ∨ s = 11
    let S := (range (3*m^2 + 3*m + 1)).filter fun j => ∀ i < k, good j (6+i)
    let W := fun d j => (m:ℝ) * (1/2:ℝ)^((range m).filter fun t => ¬ good j (6+k+d+t)).card
    ∑ j ∈ S, (W 0 j + W m j) ≤ C * S.card

/-- Uniform one-sided bound on the product centered at one. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ m : ℕ in atTop,
    let good := fun j i : ℕ =>
      let x := Nat.fib (m^3+j)
      let s := x / 10^i % 10 + x / 10^((Nat.digits 10 x).length-1-i) % 10
      s ≤ 9 ∨ s = 11
    let S := (range (3*m^2 + 3*m + 1)).filter fun j => ∀ i < k, good j (6+i)
    let W := fun d j => (m:ℝ) * (1/2:ℝ)^((range m).filter fun t => ¬ good j (6+k+d+t)).card
    ∑ j ∈ S, (W 0 j - 1) * (W m j - 1) ≤ C * S.card
open Filter
open scoped Topology
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6708e71104bc97231e2830a0a56f513a9058fe0d/reductions/oeis-a214923.R2.lean#L9-L23 (via LTS Wiki)
theorem goldenDecimalIrrational : Irrational (Real.log Real.goldenRatio / Real.log 10) := by
  rintro ⟨rational, equal⟩
  have nonzero : (rational.den : ℝ) ≠ 0 := by exact_mod_cast rational.den_ne_zero
  have logNonzero : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne'
  rw [Rat.cast_def] at equal
  have multiplied := (div_eq_div_iff nonzero logNonzero).mp equal
  have sameLogs : Real.log ((10 : ℝ) ^ rational.num) = Real.log (Real.goldenRatio ^ rational.den) := by
    rw [Real.log_zpow, Real.log_pow]; linarith
  have same := Real.log_injOn_pos (zpow_pos (by norm_num : (0 : ℝ) < 10) _) (pow_pos Real.goldenRatio_pos _) sameLogs
  have irrationalPower : Irrational (Real.goldenRatio ^ rational.den) := by
    obtain ⟨previous, shape⟩ := Nat.exists_eq_succ_of_ne_zero rational.den_ne_zero
    rw [shape, ← Real.goldenRatio_mul_fib_succ_add_fib]
    exact (Real.goldenRatio_irrational.mul_natCast (Nat.fib_pos.mpr (Nat.succ_pos _)).ne').add_natCast _
  apply irrationalPower
  exact ⟨(10 : ℚ) ^ rational.num, by simpa using same⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6708e71104bc97231e2830a0a56f513a9058fe0d/reductions/oeis-a214923.R2.lean#L25-L42
theorem rotationWidthsDense {angle lower upper : ℝ} (irrational : Irrational angle)
    (low : 0 ≤ lower) (high : upper ≤ 1) (gap : lower < upper) :
    ∃ step : ℤ, lower < Int.fract ((step : ℝ) * angle) ∧ Int.fract ((step : ℝ) * angle) < upper := by
  let project (value : ℝ) : AddCircle (1 : ℝ) := value
  have dense : DenseRange (fun step : ℤ => step • project angle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational)
  have openImage : IsOpen (project '' Set.Ioo lower upper) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨step, representative, inside, same⟩ := dense.exists_mem_open openImage
    (Set.Nonempty.image project (Set.nonempty_Ioo.mpr gap))
  have eqCircle : (↑(Int.fract ((step : ℝ) * angle)) : AddCircle (1 : ℝ)) = project representative := by
    rw [AddCircle.coe_fract, ← zsmul_eq_mul, AddCircle.coe_zsmul]
    exact same.symm
  have canonical : Int.fract ((step : ℝ) * angle) = representative :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one ((step : ℝ) * angle)⟩
      ⟨low.trans inside.1.le, by simpa using inside.2.trans_le high⟩).mp eqCircle
  exact ⟨step, canonical.symm ▸ inside⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dd7c0d0453f0a398ca3f7129edd4f71425b7d967/reductions/oeis-a214923.R2.lean#L173-L196 (via LTS Wiki)
theorem fibonacciPhase :
    Tendsto (fun index : ℕ => Real.log (Nat.fib index) / Real.log 10 -
      ((index : ℝ) * (Real.log Real.goldenRatio / Real.log 10) - Real.log (Real.sqrt 5) / Real.log 10)) atTop (𝓝 0) := by
  let ratio := Real.goldenConj / Real.goldenRatio
  have small : |ratio| < 1 := by
    dsimp [ratio]; rw [abs_div, abs_of_neg Real.goldenConj_neg, abs_of_pos Real.goldenRatio_pos,
      div_lt_one Real.goldenRatio_pos]; linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
  have powerLimit := tendsto_pow_atTop_nhds_zero_of_abs_lt_one small
  have toOne : Tendsto (fun index : ℕ => 1 - ratio ^ index) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub powerLimit
  have zeroLog : Tendsto (fun index : ℕ => Real.log (1 - ratio ^ index) / Real.log 10) atTop (𝓝 0) := by
    have composed := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp toOne
    simpa using composed.div_const (Real.log 10)
  apply zeroLog.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with index positive
  have phiPos := pow_pos Real.goldenRatio_pos index
  have fibPos : 0 < (Nat.fib index : ℝ) := by exact_mod_cast Nat.fib_pos.mpr positive
  have rootPos : 0 < Real.sqrt 5 := by positivity
  have identity : (Nat.fib index : ℝ) = Real.goldenRatio ^ index * (1 - ratio ^ index) / Real.sqrt 5 := by
    rw [Real.coe_fib_eq, show ratio ^ index = Real.goldenConj ^ index / Real.goldenRatio ^ index by simp [ratio, div_pow]]
    field_simp
  have correction : 1 - ratio ^ index ≠ 0 := fun zero => by rw [identity, zero] at fibPos; simp at fibPos
  rw [identity, Real.log_div (mul_ne_zero phiPos.ne' correction) rootPos.ne', Real.log_mul phiPos.ne' correction, Real.log_pow]
  ring
private def dig (x i : ℕ) := x / 10^i % 10
private def width (x : ℕ) := (Nat.digits 10 x).length
private def carry (x i : ℕ) := if 10^i ≤ x % 10^i + rev x % 10^i then 1 else 0
private def raw (x i : ℕ) := dig x i + dig (rev x) i

private theorem readWord {l : List ℕ} (hl : ∀ d ∈ l, d < 10) (i : ℕ) (hi : i < l.length) :
    dig (Nat.ofDigits 10 l) i = l[i] := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons d l =>
      simpa [dig, Nat.ofDigits_cons] using Nat.mod_eq_of_lt (hl d (by simp))
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons d l =>
      have hd := hl d (by simp)
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      rw [show dig (Nat.ofDigits 10 (d :: l)) (i+1) = dig (Nat.ofDigits 10 l) i by
        unfold dig
        rw [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hd, zero_add]]
      exact ih (fun e he => hl e (by simp [he])) hi

private theorem digit_at {x i : ℕ} (hi : i < width x) :
    dig x i = (Nat.digits 10 x)[i] := by
  rw [dig, ← Nat.getD_digits _ _ (by decide), List.getD_eq_getElem _ _ hi]

private theorem reversal {x i : ℕ} (hi : i < width x) :
    dig (rev x) i = dig x (width x - 1 - i) := by
  have h : i < (Nat.digits 10 x).reverse.length := by simpa [width] using hi
  rw [rev, readWord (fun _ he => Nat.digits_lt_base (by decide) (List.mem_reverse.mp he)) i h,
    List.getElem_reverse, digit_at (i := width x - 1 - i) (by omega)]
  rfl

private theorem reflect_digit {x i : ℕ} (hp : IsPalindrome x) (hi : i < width x) :
    dig x i = dig x (width x - 1 - i) := by
  rw [← reversal hi, rev, show (Nat.digits 10 x).reverse = _ from hp, Nat.ofDigits_digits]

private theorem symm_raw {x i : ℕ} (hi : i < width x) :
    raw x (width x - 1 - i) = raw x i := by
  unfold raw
  rw [reversal (i := width x - 1 - i) (by omega), reversal hi,
    show width x - 1 - (width x - 1 - i) = i by omega, add_comm]

private theorem carry_le (x i : ℕ) : carry x i ≤ 1 := by unfold carry; split <;> decide

private theorem quotient (x i : ℕ) :
    (x + rev x) / 10^i = x / 10^i + rev x / 10^i + carry x i := Nat.add_div (by positivity)

private theorem column (x i : ℕ) :
    dig (x + rev x) i + 10 * carry x (i+1) = raw x i + carry x i := by
  have h (y : ℕ) : dig y i + 10 * (y / 10^(i+1)) = y / 10^i := by
    rw [dig, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  have a := h (x + rev x)
  rw [quotient, quotient] at a
  unfold raw
  have := h x
  have := h (rev x)
  omega

private theorem limits (x : ℕ) (hx : x ≠ 0) :
    width x ≤ width (x + rev x) ∧ width (x + rev x) ≤ width x + 1 ∧
    (x + rev x) / 10^(width x) = carry x (width x) := by
  have h (l : List ℕ) (hl : ∀ d ∈ l, d < 10) := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hl
  have u : x < 10^(width x) := by
    simpa only [Nat.ofDigits_digits, width] using h (Nat.digits 10 x) (fun _ hd => Nat.digits_lt_base (by decide) hd)
  have v : rev x < 10^(width x) := by
    simpa only [List.length_reverse, width, rev] using h (Nat.digits 10 x).reverse
      (fun _ hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd))
  have hy : x + rev x ≠ 0 := by omega
  have len : width (x + rev x) = Nat.log 10 (x + rev x) + 1 := Nat.length_digits _ _ (by decide) hy
  refine ⟨?_, ?_, ?_⟩
  · rw [len, width, Nat.length_digits _ _ (by decide) hx]
    exact Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right _ _))
  · have aux := (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) hy (x := width x + 1)).mpr
      (by rw [pow_succ]; omega)
    omega
  · rw [quotient, Nat.div_eq_of_lt u, Nat.div_eq_of_lt v, zero_add, zero_add]
private lemma dig_lt (x i : ℕ) : dig x i < 10 := Nat.mod_lt _ (by decide)
private lemma first_carry (x : ℕ) : carry x 0 = 0 := by simp [carry, Nat.mod_one]

private lemma reflected_column {x i : ℕ} (hi : i < width x) :
    dig (x+rev x) (width x - 1 - i) + 10 * carry x (width x - i) =
      raw x i + carry x (width x - 1 - i) := by
  have h := column x (width x - 1 - i)
  rwa [symm_raw hi, show width x - 1 - i + 1 = width x - i by omega] at h

private theorem no_extra {x : ℕ} (hx : x ≠ 0) (hp : IsPalindrome (x + rev x))
    (hw : width (x + rev x) = width x) : ∀ i < width x, raw x i ≤ 9 := by
  have last : carry x (width x) = 0 := by
    rw [← (limits x hx).2.2, ← hw]
    apply Nat.div_eq_of_lt
    rw [width, Nat.length_digits _ _ (by decide) (by omega)]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have step (i : ℕ) (hi : i < width x) (h : carry x i = 0 ∧ carry x (width x - i) = 0) :
      raw x i ≤ 9 ∧ carry x (i+1) = 0 ∧ carry x (width x - (i+1)) = 0 := by
    have hc := column x i
    have hr := reflected_column hi
    have he := reflect_digit hp (i := i) (by omega)
    rw [hw] at he
    have := carry_le x (width x - 1 - i)
    have := dig_lt (x+rev x) i
    rw [show width x - (i+1) = width x - 1 - i by omega]
    omega
  have zero (i : ℕ) (hi : i ≤ width x) : carry x i = 0 ∧ carry x (width x - i) = 0 := by
    induction i with
    | zero => exact ⟨first_carry _, last⟩
    | succ i ih => exact (step i hi (ih (by omega))).2
  exact fun i hi => (step i hi (zero i hi.le)).1

private theorem extra {x : ℕ} (hx : x ≠ 0) (hp : IsPalindrome (x + rev x))
    (hw : width (x + rev x) = width x + 1) : ∀ i < width x, raw x i = 0 ∨ raw x i = 11 := by
  have step (i : ℕ) (hi : i < width x)
      (h : dig (x+rev x) i = carry x i + carry x (width x - i)) :
      (raw x i = 0 ∨ raw x i = 11) ∧
      dig (x+rev x) (i+1) = carry x (i+1) + carry x (width x - (i+1)) := by
    have hc := column x i
    have hr := reflected_column hi
    have he := reflect_digit hp (i := i+1) (by omega)
    rw [hw,show width x + 1 - 1 - (i+1) = width x - 1 - i by omega] at he
    have := carry_le x (width x - 1 - i)
    have := carry_le x (width x - i)
    have := carry_le x (i+1)
    have := dig_lt (x+rev x) (i+1)
    rw [show width x - (i+1) = width x - 1 - i by omega]
    rcases Nat.eq_zero_or_pos (carry x (i+1)) with hc' | hc' <;> omega
  have inv (i : ℕ) (hi : i ≤ width x) : dig (x+rev x) i = carry x i + carry x (width x - i) := by
    induction i with
    | zero =>
      rw [reflect_digit hp (i := 0) (by omega), hw, Nat.add_sub_cancel, Nat.sub_zero,
        first_carry, zero_add, dig, (limits x hx).2.2, Nat.mod_eq_of_lt (by have := carry_le x (width x); omega)]
    | succ i ih => exact (step i hi (ih (by omega))).2
  exact fun i hi => (step i hi (inv i hi.le)).1

/-- If addition does not increase the length, no column carries. Otherwise
all raw sums are 0 or 11, including columns adjacent to a carry. -/
theorem mirrored_columns {x : ℕ} (hx : x ≠ 0) (hp : IsPalindrome (x + rev x)) :
    (∀ i < width x, dig x i + dig x (width x - 1 - i) ≤ 9) ∨
    (∀ i < width x, dig x i + dig x (width x - 1 - i) ∈ ({0,11} : Set ℕ)) := by
  obtain ⟨hl,hh,_⟩ := limits x hx
  rcases eq_or_lt_of_le hl with hw | hw
  · left; intro i hi; rw [← reversal hi]; exact no_extra hx hp hw.symm i hi
  · right; intro i hi; rw [← reversal hi]; exact extra hx hp (by omega) i hi
private noncomputable def alpha : ℝ := Real.log Real.goldenRatio / Real.log 10
private noncomputable def shift : ℝ := Real.log (Real.sqrt 5) / Real.log 10
private noncomputable def lg (x : ℕ) := Real.log x / Real.log 10

private lemma rotation_step (T H : ℕ) (ht : 0 < T) (hh : 0 < H) :
    ∃ s : ℕ, ∃ m : ℤ, 1 < 8 * (H : ℝ) * |↑(T*s) * alpha - m| ∧
      4 * (H : ℝ) * |↑(T*s) * alpha - m| < 1 := by
  have hh' : (1 : ℝ) ≤ H := by exact_mod_cast hh
  obtain ⟨z,h₁,h₂⟩ := rotationWidthsDense (angle := (T : ℝ)*alpha)
    (goldenDecimalIrrational.natCast_mul ht.ne') (lower := 1 / (8 * H)) (upper := 1 / (4 * H))
    (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  let θ := (z : ℝ) * (T * alpha)
  have hpos : 0 < Int.fract θ := lt_trans (by positivity) h₁
  have l : 1 < 8 * (H : ℝ) * Int.fract θ := by
    have := (div_lt_iff₀ (by positivity)).mp h₁
    dsimp [θ]; linarith
  have u : 4 * (H : ℝ) * Int.fract θ < 1 := by
    have := (lt_div_iff₀ (by positivity)).mp h₂
    dsimp [θ]; linarith
  suffices ∃ m : ℤ, |(↑(T*z.natAbs) : ℝ)*alpha - m| = Int.fract θ by
    obtain ⟨m,hm⟩ := this
    exact ⟨z.natAbs,m,by rwa [hm],by rwa [hm]⟩
  have hz : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rcases le_total 0 (z : ℝ) with h | h
  · refine ⟨⌊θ⌋, ?_⟩
    rw [Nat.cast_mul, hz, abs_of_nonneg h, mul_comm (T : ℝ), mul_assoc]
    exact abs_of_pos hpos
  · refine ⟨-⌊θ⌋, ?_⟩
    rw [Nat.cast_mul, hz, abs_of_nonpos h, Int.cast_neg, mul_neg, neg_mul,
      neg_sub_neg, ← neg_sub, abs_neg, mul_comm (T : ℝ), mul_assoc]
    exact abs_of_pos hpos

private lemma separated {H d : ℕ} (hh : 0 < H) (hd : 0 < d) (hle : d ≤ H)
    {t : ℝ} (hl : 1 < 8 * (H : ℝ) * |t|) (hu : 4 * (H : ℝ) * |t| < 1) (r : ℤ) :
    1 < 8 * (H : ℝ) * |d * t - r| := by
  have dh : (d : ℝ) ≤ H := by exact_mod_cast hle
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have da : |(d : ℝ) * t| = d * |t| := by rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ d)]
  by_cases hr : r = 0
  · rw [hr, Int.cast_zero, sub_zero, da]
    exact hl.trans_le (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) h1) (by positivity))
  have hr' : (1 : ℝ) ≤ |(r : ℝ)| := by
    have h : (1:ℤ) ≤ |r| := Int.add_one_le_of_lt (abs_pos.mpr hr)
    rw [← Int.cast_abs, ← Int.cast_one (R := ℝ), Int.cast_le]
    exact h
  have ht : 4 * |(d : ℝ) * t| < 1 := by
    rw [da, ← mul_assoc]
    exact lt_of_le_of_lt (by gcongr) hu
  have aux := abs_sub_abs_le_abs_sub (r : ℝ) (d*t)
  rw [abs_sub_comm] at aux
  nlinarith [show (1:ℝ) ≤ H by exact_mod_cast hh]
private def cut (k x : ℕ) := width x - (k+6)
private def lead (k x : ℕ) := x / 10^(cut k x)
private def height (k : ℕ) := 1000 * 10^k
private noncomputable def delta (k : ℕ) : ℝ := 1 / (100 * height k)

private lemma lead_bounds {k x : ℕ} (hx : x ≠ 0) (hw : k+6 ≤ width x) :
    100 * height k ≤ lead k x ∧ lead k x < 10^(k+6) := by
  have hs : width x = Nat.log 10 x + 1 := Nat.length_digits _ _ (by decide) hx
  unfold lead
  rw [Nat.le_div_iff_mul_le (by positivity), Nat.div_lt_iff_lt_mul (by positivity)]
  rw [show 100 * height k = 10^(k+5) by unfold height; rw [pow_add]; ring,
    ← pow_add, ← pow_add,show k+5+cut k x = Nat.log 10 x by unfold cut; omega,
    show k+6+cut k x = Nat.log 10 x + 1 by unfold cut; omega]
  exact ⟨Nat.pow_log_le_self _ hx, Nat.lt_pow_succ_log_self (by decide) _⟩

private lemma lg_product {x : ℕ} (hx : 0 < x) (n : ℕ) :
    lg (x * 10^n) = lg x + n := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 10)
  unfold lg
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  field_simp

private lemma lead_log {k x : ℕ} (hx : x ≠ 0) (hw : k+6 ≤ width x) :
    lg (lead k x) + cut k x ≤ lg x ∧ lg x ≤ lg (lead k x) + cut k x + delta k := by
  let q := lead k x
  let e := cut k x
  have hq : 100 * height k ≤ q := (lead_bounds hx hw).1
  have hh : 0 < height k := by unfold height; positivity
  have hq' : 0 < q := by omega
  have l : q * 10^e ≤ x := Nat.div_mul_le_self _ _
  have u : x < (q+1) * 10^e := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self q)
  have ht : 1 < Real.log 10 := by rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : lg a ≤ lg b :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hab)) (by linarith)
  refine ⟨(lg_product hq' e) ▸ mono (by positivity) l, ?_⟩
  have h := mono (Nat.pos_of_ne_zero hx) u.le
  rw [lg_product (by omega)] at h
  have hd : lg (q+1) - lg q ≤ delta k := by
    have qpos : (0:ℝ) < q := by positivity
    have z := Real.log_le_sub_one_of_pos (show (0:ℝ) < (q+1:ℝ) / q by positivity)
    rw [Real.log_div (by positivity) qpos.ne'] at z
    unfold lg delta
    rw [← sub_div, Nat.cast_add, Nat.cast_one, div_le_iff₀ (by linarith)]
    refine z.trans (le_trans (b := 1 / (q : ℝ)) (by field_simp; linarith) ?_)
    exact le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq))
      (le_mul_of_one_le_right (by positivity) ht.le)
  change lg x ≤ lg q + e + delta k
  linarith

private lemma tall (k : ℕ) : ∀ᶠ n : ℕ in atTop, Nat.fib n ≠ 0 ∧ k+6 ≤ width (Nat.fib n) := by
  have g (n : ℕ) : n ≤ Nat.fib (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.fib_add_two]
      by_cases hn : n = 0
      · simp [hn]
      · have := Nat.fib_pos.mpr (Nat.pos_of_ne_zero hn); omega
  filter_upwards [eventually_ge_atTop (10^(k+6)+1)] with n hn
  have h : 10^(k+6) ≤ Nat.fib n := (g _).trans (Nat.fib_mono hn)
  have hp := (show 0 < 10^(k+6) by positivity).trans_le h
  rw [width, Nat.length_digits _ _ (by decide) hp.ne']
  exact ⟨hp.ne', (Nat.le_log_of_pow_le (by decide) h).trans (Nat.le_succ _)⟩
private lemma regular (k : ℕ) : ∃ N, ∀ n ≥ N, Nat.fib n ≠ 0 ∧ k+6 ≤ width (Nat.fib n) ∧
    |lg (Nat.fib n) - ((n:ℝ)*alpha-shift)| < delta k := by
  have hd : 0 < delta k := by unfold delta height; positivity
  obtain ⟨N,h⟩ := eventually_atTop.1 ((tall k).and (Metric.tendsto_nhds.1 fibonacciPhase _ hd))
  refine ⟨N,fun n hn => ⟨(h n hn).1.1,(h n hn).1.2,?_⟩⟩
  simpa only [Real.dist_eq,sub_zero,lg,alpha,shift] using (h n hn).2

private lemma disjoint_leads {k S : ℕ} {m : ℤ}
    (hl : 1 < 8 * (height k : ℝ) * |(S:ℝ) * alpha - m|)
    (hu : 4 * (height k : ℝ) * |(S:ℝ) * alpha - m| < 1) :
    ∃ N, ∀ n ≥ N, ∀ i j : ℕ, i < j → j < height k →
      lead k (Nat.fib (n + S*i)) ≠ lead k (Nat.fib (n + S*j)) := by
  obtain ⟨N,hN⟩ := regular k
  refine ⟨N, ?_⟩
  intro n hn i j hij hj eq
  let x := Nat.fib (n+S*i)
  let y := Nat.fib (n+S*j)
  have comp (a : ℕ) :
      let z := Nat.fib (n+S*a)
      let b := (n:ℝ)*alpha + S*a*alpha - shift - cut k z - lg (lead k z);
      -delta k ≤ b ∧ b ≤ 2*delta k := by
    obtain ⟨hne,hw,h⟩ := hN (n+S*a) (by omega)
    obtain ⟨l,u⟩ := lead_log hne hw
    rw [abs_lt] at h
    push_cast at h
    dsimp only
    constructor <;> linarith
  have hi := comp i
  have hj' := comp j
  dsimp only at hi hj'
  rw [eq] at hi
  have hpos : 0 < height k := by unfold height; positivity
  let r : ℤ := cut k y - (cut k x : ℤ) - ↑(j-i)*m
  have hsep := separated hpos (Nat.sub_pos_of_lt hij) (show j-i ≤ height k by omega) hl hu r
  apply hsep.not_ge
  have hsmall : |(↑(j-i) : ℝ) * ((S:ℝ)*alpha-m) - r| ≤ 3 * delta k := by
    dsimp only [r,x,y]
    rw [abs_le]
    push_cast [Nat.cast_sub hij.le]
    constructor <;> linarith
  refine (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 8 * (height k : ℝ))).trans ?_
  unfold delta
  field_simp
  norm_num
-- Reuse of our own decimal Fibonacci jump and uniformity proof in PR #292906.

open Nat (fib)

private def fast : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,1)
  | k+1, n =>
    let (a,b) := fast k (n/2)
    let c := a*(2*b-a)
    let d := b^2+a^2
    if n%2 = 0 then (c,d) else (d,c+d)

private lemma fast_eq (k n : ℕ) (h : n < 2^k) : fast k n = (fib n,fib (n+1)) := by
  induction k generalizing n with
  | zero => simp only [pow_zero] at h; simp [show n=0 by omega,fast]
  | succ k ih =>
    rw [pow_succ] at h
    rw [fast,ih _ (show n/2 < 2^k by omega)]
    dsimp only
    rw [←Nat.fib_two_mul,←Nat.fib_two_mul_add_one]
    split
    · rw [show 2*(n/2)=n by omega]
    · rw [←Nat.fib_add_two,show 2*(n/2)+2=n+1 by omega,show 2*(n/2)+1=n by omega]

private def Jump (p e a b : ℕ) := ∀ n : ℕ,
    fib (n+p) = fib n + e*(a*fib n+b*fib (n+1))

private lemma start : ∃ a b, Jump 15000 10000 a b ∧ a ≡ 31 [MOD 40] ∧ b ≡ 18 [MOD 40] := by
  have ha : fib 14999 = 1+10000*((fib 14999-1)/10000) ∧
      (fib 14999-1)/10000 ≡ 31 [MOD 40] := by
    rw [←show (fast 14 14999).1 = fib 14999 by rw [fast_eq _ _ (by decide)]]
    decide +kernel
  have hb : fib 15000 = 10000*(fib 15000/10000) ∧ fib 15000/10000 ≡ 18 [MOD 40] := by
    rw [←show (fast 14 15000).1 = fib 15000 by rw [fast_eq _ _ (by decide)]]
    decide +kernel
  refine ⟨_,_,?_,ha.2,hb.2⟩
  intro n
  rw [show n+15000=n+14999+1 by rfl,Nat.fib_add,ha.1,show 14999+1=15000 by rfl,hb.1]
  ring

private lemma iterate_jump {p e a b : ℕ} (h : Jump p e a b) (j : ℕ) :
    ∃ x y, Jump (p*j) e x y ∧ x ≡ j*a [MOD e] ∧ y ≡ j*b [MOD e] := by
  induction j with
  | zero => exact ⟨0,0,by intro n; simp,by simp [Nat.ModEq],by simp [Nat.ModEq]⟩
  | succ j ih =>
    obtain ⟨x,y,hx,hxa,hyb⟩ := ih
    refine ⟨x+a+e*(a*x+b*y),y+b+e*(a*y+b*(x+y)),?_,?_,?_⟩
    · intro n
      rw [mul_add,mul_one,←add_assoc,h (n+p*j),show n+p*j+1=n+1+p*j by omega,
          hx n,hx (n+1),Nat.fib_add_two]
      ring
    · unfold Nat.ModEq at *
      rw [Nat.add_mul_mod_self_left,add_mul,one_mul]
      exact Nat.ModEq.add_right _ hxa
    · unfold Nat.ModEq at *
      rw [Nat.add_mul_mod_self_left,add_mul,one_mul]
      exact Nat.ModEq.add_right _ hyb

private def P (k : ℕ) := 15000 * 10^k
private def E (k : ℕ) := 10000 * 10^k

private lemma ten_step {x a e : ℕ} (hd : 400 ∣ e) (h : x ≡ 10*a [MOD e]) :
    ∃ y, x = 10*y ∧ y ≡ a [MOD 40] := by
  have hx : x ≡ 10*a [MOD 10*40] := h.of_dvd hd
  have hx' : 10 ∣ x := Nat.modEq_zero_iff_dvd.mp ((hx.of_mul_right 40).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨y,rfl⟩ := hx'
  exact ⟨y,rfl,Nat.ModEq.mul_left_cancel' (by decide) hx⟩

private lemma jump (k : ℕ) : ∃ a b, Jump (P k) (E k) a b ∧ a ≡ 31 [MOD 40] ∧ b ≡ 18 [MOD 40] := by
  induction k with
  | zero => simpa [P,E] using start
  | succ k ih =>
    obtain ⟨a,b,h,ha,hb⟩ := ih
    obtain ⟨x,y,hh,hx,hy⟩ := iterate_jump h 10
    have hd : 400 ∣ E k := dvd_mul_of_dvd_left (by decide) _
    obtain ⟨s,rfl,hs⟩ := ten_step hd hx
    obtain ⟨t,rfl,ht⟩ := ten_step hd hy
    refine ⟨s,t,?_,hs.trans ha,ht.trans hb⟩
    intro n
    rw [show P (k+1) = P k*10 by simp [P,pow_succ,mul_assoc],hh,
      show E (k+1) = E k*10 by simp [E,pow_succ,mul_assoc]]
    ring

private def slope (n : ℕ) := 31*fib n + 18*fib (n+1)

private lemma cycle (n : ℕ) : slope (n+12) ≡ slope n [MOD 40] := by
  have h (i : ℕ) : slope (i+2) = slope i + slope (i+1) := by
    unfold slope
    rw [show i+2+1=i+1+2 by omega,Nat.fib_add_two (n:=i+1),Nat.fib_add_two (n:=i)]
    ring
  induction n using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more n a b =>
    rw [show n+2+12=n+12+2 by omega,h (n+12),h n]
    rw [show n+12+1=n+1+12 by omega]
    exact a.add b

private lemma repeat_cycle (n j : ℕ) : slope (n+12*j) ≡ slope n [MOD 40] := by
  induction j with
  | zero => simpa only [mul_zero,add_zero] using (Nat.ModEq.refl (n:=40) (slope n))
  | succ j h => rw [mul_add,mul_one,← add_assoc]; exact (cycle _).trans h

private def Route (n t u : ℕ) :=
    t ∣ 100 ∧ 1000 ∣ 40*t ∧ Nat.Coprime 10 u ∧ slope n * t ≡ 100*u [MOD 1000]

private lemma keep {n t u : ℕ} (h : Route n t u) {m : ℕ} (hm : slope m ≡ slope n [MOD 40]) :
    Route m t u := ⟨h.1,h.2.1,h.2.2.1,((hm.mul_right' t).of_dvd h.2.1).trans h.2.2.2⟩

private lemma choose_route (n : ℕ) : ∃ t u : ℕ, Route n t u := by
  let t := fun i => if slope i % 2 = 1 then 100 else if slope i % 4 = 2 then 50 else 25
  let u := fun i => (slope i * t i / 100)%10
  have h : ∀ i : Fin 12, Route i.val (t i.val) (u i.val) := by
    unfold Route
    decide +kernel
  have hh := repeat_cycle (n%12) (n/12)
  rw [Nat.mod_add_div] at hh
  exact ⟨_,_,keep (h ⟨n%12,Nat.mod_lt _ (by decide)⟩) hh⟩

private lemma after_shift {n t u : ℕ} (h : Route n t u) (k j : ℕ) : Route (n+P k*j) t u := by
  apply keep h
  rw [show P k*j = 12*(1250*10^k*j) by unfold P; ring]
  exact repeat_cycle _ _

private lemma translated {n t u : ℕ} (h : Route n t u) (k j : ℕ) :
    fib (n+P k*(j*t)) ≡ fib n + 10^(k+6)*(u*j) [MOD 10^(k+6)*10] := by
  obtain ⟨a,b,hj,ha,hb⟩ := jump k
  obtain ⟨x,y,hh,hx,hy⟩ := iterate_jump hj (j*t)
  have hd : 1000 ∣ E k := dvd_mul_of_dvd_left (by decide) _
  have hs : a*fib n+b*fib (n+1) ≡ slope n [MOD 40] := (ha.mul_right _).add (hb.mul_right _)
  have hu := (((hs.mul_right' t).of_dvd h.2.1).trans h.2.2.2).mul_left j
  have hv : x*fib n+y*fib (n+1) ≡ 100*(u*j) [MOD 1000] := by
    refine (((hx.of_dvd hd).mul_right _).add ((hy.of_dvd hd).mul_right _)).trans ?_
    convert hu using 1 <;> ring
  rw [hh,show 10^(k+6) = E k * 100 by unfold E;rw [pow_add];ring,mul_assoc (E k) 100 10,
      mul_assoc (E k) 100 (u*j)]
  exact (hv.mul_left' (E k)).add_left _

private def offset (t j : ℕ) := P 0 * (j*t)
private def word (k x : ℕ) := x / 10^6 % 10^k

private lemma periods {n t u : ℕ} (h : Route n t u) (j k : ℕ)
    (he : fib (n+offset t j) ≡ fib n [MOD 10^(k+6)]) : 10^k ∣ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+6=k+6+1 by omega,pow_succ] at he
    obtain ⟨s,rfl⟩ := ih (he.of_mul_right 10)
    rw [show offset t (10^k*s) = P k * (s*t) by simp [offset,P,mul_assoc]] at he
    have hh := (translated h k s).symm.trans he
    conv_rhs at hh => rw [←add_zero (fib n),←mul_zero (10^(k+6)),←mul_zero u]
    have hu : u*s ≡ u*0 [MOD 10] := Nat.ModEq.mul_left_cancel' (by positivity : 10^(k+6)≠0)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hh)
    have hs : 10 ∣ s := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime h.2.2.1 hu)
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ hs

private lemma word_eq {k x y : ℕ} (hs : x ≡ y [MOD 10^6]) (he : word k x = word k y) :
    x ≡ y [MOD 10^(k+6)] := by
  have hu : x/10^6 ≡ y/10^6 [MOD 10^k] := he
  rw [add_comm k,pow_add]
  have hh := (hu.mul_left' (10^6)).add
    (show x%10^6 ≡ y%10^6 [MOD 10^6 * 10^k] by rw [show x%10^6=y%10^6 from hs])
  rw [Nat.div_add_mod,Nat.div_add_mod] at hh
  exact hh

private lemma unique_word {n t u : ℕ} (h : Route n t u) {k a b : ℕ} (hb : b < 10^k)
    (hab : a ≤ b) (he : word k (fib (n+offset t a)) = word k (fib (n+offset t b))) : a = b := by
  let m := n+offset t a
  have hr : Route m t u := after_shift h 0 (a*t)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [show n+offset t (a+j) = m+offset t j by unfold m offset;ring] at he
  have hl : fib (m+offset t j) ≡ fib m [MOD 10^6] := by
    refine ((translated hr 0 j).of_mul_right 10).trans ?_
    rw [add_comm (fib m)]
    exact Nat.ModEq.modulus_mul_add
  have hj := periods hr j k (word_eq hl he.symm)
  have hj' : j = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hj
    omega
  omega

private lemma row_sum {n t u : ℕ} (h : Route n t u) (k : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (10^k), f (word k (fib (n + offset t j))) = ∑ i ∈ range (10^k), f i := by
  let g := fun j => word k (fib (n + offset t j))
  have hin : Set.InjOn g ↑(range (10^k)) := by
    intro a ha b hb he
    rcases le_total a b with h'|h'
    · exact unique_word h (mem_range.mp hb) h' he
    · exact (unique_word h (mem_range.mp ha) h' he.symm).symm
  have he : (range (10^k)).image g = range (10^k) := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ _ => mem_range.mpr (Nat.mod_lt _
      (show 0 < 10^k by positivity)))) ?_
    rw [card_image_of_injOn hin]
  exact (sum_image (f:=f) hin).symm.trans (congrArg (fun S => ∑ i ∈ S, f i) he)

private lemma groups (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [add_mul,one_mul,sum_range_add,ih,sum_range_succ]

private lemma rows (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i+a*j) := by
  rw [mul_comm a b,groups,sum_comm]
  simp only [mul_comm a,add_comm]

private lemma class_sum (n k : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (100 * 10^k), f (word k (fib (n+P 0*j))) = 100 * ∑ i ∈ range (10^k), f i := by
  obtain ⟨t,u,h⟩ := choose_route n
  obtain ⟨q,hq⟩ := h.1
  rw [hq,mul_assoc,rows]
  refine (sum_const_nat (m:=q * ∑ i ∈ range (10^k), f i) ?_).trans (by rw [card_range,mul_assoc])
  intro r _
  rw [groups]
  refine (sum_const_nat (m:=∑ i ∈ range (10^k), f i) ?_).trans (by rw [card_range])
  intro s _
  have hh := row_sum (after_shift h 0 (r+t*(s*10^k))) k f
  refine Eq.trans (sum_congr rfl ?_) hh
  intro i _
  exact congrArg (fun z => f (word k (fib z))) (by unfold offset;ring)

/-- On every interval of 1500000 · 10^k indices the k decimal places immediately
above the six units places are uniform, with zero padding on the left. -/
theorem uniform (x k : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (1500000 * 10^k), f (fib (x+j) / 10^6 % 10^k) =
      1500000 * ∑ i ∈ range (10^k), f i := by
  change ∑ j ∈ range (1500000 * 10^k), f (word k (fib (x+j))) = _
  rw [show 1500000 * 10^k = 15000 * (100 * 10^k) by ring,rows]
  refine (sum_const_nat (m:=100 * ∑ i ∈ range (10^k), f i) ?_).trans (by rw [card_range,←mul_assoc];rfl)
  intro i _
  simp only [←add_assoc]
  exact class_sum (x+i) k f
private def Allowed (a b : ℕ) : Prop := a + b ≤ 9 ∨ a + b = 11
private def Matches (k u v : ℕ) := ∀ i < k, Allowed (dig u i) (dig v (k-1-i))
private def Screen (k x : ℕ) := ∀ i < k,
    Allowed (dig x (6+i)) (dig x (width x-1-(6+i)))

private lemma dig_mod {i k : ℕ} (hi : i < k) (x : ℕ) : dig (x % 10^k) i = dig x i := by
  unfold dig
  rw [← Nat.mod_mul_left_div_self, ← Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _
    (by rw [← pow_succ']; exact Nat.pow_dvd_pow _ hi)]

private lemma from_screen {k x : ℕ} (hw : k+6 ≤ width x) (h : Screen k x) :
    Matches k (word k x) (lead k x) := by
  intro i hi
  rw [word, dig_mod hi, lead, dig, dig, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    ← pow_add, ← pow_add, show cut k x + (k - 1 - i) = width x-1-(6+i) by unfold cut; omega]
  exact h i hi

private lemma add_pair {k u a b : ℕ} (hu : u < 10^k) (ha : a < 10) (hb : b < 10) (v : ℕ) :
    Matches (k+1) (u + 10^k*a) (v*10+b) ↔ Matches k u v ∧ Allowed a b := by
  have f (i : ℕ) (hi : i < k) : dig (u + 10^k*a) i = dig u i := by
    rw [← dig_mod hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have g (i : ℕ) (hi : i < k) : dig (v*10+b) (k+1-1-i) = dig v (k-1-i) := by
    rw [show k+1-1-i = k-1-i+1 by omega,dig, dig,pow_succ', ← Nat.div_div_eq_div_mul,
        add_comm (v*10), Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hb,zero_add]
  have h₁ : dig (u + 10^k*a) k = a := by
    rw [dig, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, zero_add,Nat.mod_eq_of_lt ha]
  have h₂ : dig (v*10+b) (k+1-1-k) = b := by
    rw [show k+1-1-k = 0 by omega,dig,pow_zero,Nat.div_one,add_comm (v*10),
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← f i hi, ← g i hi]; exact h i (by omega)
    · rw [← h₁, ← h₂]; exact h k (by omega)
  · rintro ⟨h,hab⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · rw [f i hlt, g i hlt]; exact h i hlt
    · rw [h₁,h₂]; exact hab

private lemma number_pairs : (∑ a ∈ range 10, ∑ b ∈ range 10,
    if a+b ≤ 9 ∨ a+b = 11 then 1 else 0 : ℕ) = 63 := by decide +kernel

open scoped Classical
private noncomputable def quota (k u : ℕ) := ((range (10^(k+6))).filter (Matches k u)).card

private lemma pair_step {k u : ℕ} (hu : u < 10^k) :
    ∑ a ∈ range 10, quota (k+1) (u + 10^k*a) = quota k u * 63 := by
  unfold quota
  simp only [card_filter]
  rw [show k+1+6 = k+6+1 by omega,pow_succ]
  simp_rw [groups (10^(k+6)) 10]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl ?_
  intro v _
  rw [← number_pairs, mul_sum]
  refine sum_congr rfl ?_
  intro a ha
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro b hb
  simp only [add_pair hu (mem_range.mp ha) (mem_range.mp hb) v, Allowed]
  split_ifs <;> simp_all only [and_self, not_true_eq_false, Nat.mul_one, Nat.mul_zero]

private lemma quota_sum (k : ℕ) : ∑ u ∈ range (10^k), quota k u = 10^6 * 63^k := by
  induction k with
  | zero => simp [quota, card_filter, Matches]
  | succ k ih =>
    rw [pow_succ 10 k,rows,pow_succ 63 k,← mul_assoc,← ih,sum_mul]
    exact sum_congr rfl (fun u hu => pair_step (mem_range.mp hu))
private lemma periodic_word (k s n : ℕ) : word k (fib (n + P (k+6) * s)) = word k (fib n) := by
  obtain ⟨a,b,h,_,_⟩ := jump (k+6)
  obtain ⟨x,y,hxy,_,_⟩ := iterate_jump h s
  unfold word
  rw [← Nat.mod_mul_left_div_self, ← Nat.mod_mul_left_div_self, ←pow_add, hxy, E,
    mul_assoc, mul_left_comm 10000, Nat.add_mul_mod_self_left]

private noncomputable def hit (k n : ℕ) : ℕ := if Screen k (fib n) then 1 else 0
private def cycleSize (k : ℕ) := 1500000 * 10^k
private def budget (k : ℕ) := 1500000 * (10^6 * 63^k)

private lemma joint (k : ℕ) : ∃ S N : ℕ, ∀ n ≥ N,
    ∑ j ∈ range (cycleSize k), ∑ i ∈ range (height k), hit k (n+j+S*i) ≤ budget k := by
  have ht : 0 < P (k+6) := by unfold P; positivity
  have hh : 0 < height k := by unfold height; positivity
  obtain ⟨s,m,hl,hu⟩ := rotation_step _ _ ht hh
  let S := P (k+6)*s
  obtain ⟨N,hn⟩ := disjoint_leads hl hu
  obtain ⟨M,hm⟩ := eventually_atTop.1 (tall k)
  refine ⟨S,max N M,?_⟩
  intro n h
  have key (r : ℕ) (hr : n ≤ r) :
      ∑ i ∈ range (height k), hit k (r+S*i) ≤ quota k (word k (fib r)) := by
    unfold hit quota
    rw [← card_filter]
    apply card_le_card_of_injOn (fun i => lead k (fib (r+S*i)))
    · intro i hi
      obtain ⟨_,hi⟩ := mem_filter.mp hi
      obtain ⟨hne,hw⟩ := hm (r+S*i) (by omega)
      have hv := from_screen hw hi
      rw [show S*i = P (k+6)*(s*i) by unfold S; ring, periodic_word] at hv
      rw [←mul_assoc] at hv
      exact mem_filter.mpr ⟨mem_range.mpr (lead_bounds hne hw).2,hv⟩
    · intro i hi j hj he
      have sep := hn r (by omega)
      rcases lt_trichotomy i j with hlt|e|hgt
      · exact (sep i j hlt (mem_range.mp (mem_filter.mp hj).1) he).elim
      · exact e
      · exact (sep j i hgt (mem_range.mp (mem_filter.mp hi).1) he.symm).elim
  refine (sum_le_sum (s:=range (cycleSize k)) (fun j _ => key (n+j) (by omega))).trans ?_
  have hsum := uniform n k (quota k)
  rw [quota_sum] at hsum
  exact hsum.le
private lemma shifted_sum (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (x b n L d : ℕ)
    (hd : d ≤ b) (hn : n ≤ L) :
    ∑ j ∈ range n, f (x+j) ≤ b + ∑ j ∈ range L, f (x+j+d) := by
  have sub : range n ⊆ range (d + L) := range_mono (by omega)
  refine (sum_le_sum_of_subset (f:=fun j => f (x+j)) sub).trans ?_
  rw [sum_range_add]
  apply add_le_add
  · refine (sum_le_card_nsmul _ _ 1 (fun j _ => hf _)).trans ?_
    simpa using hd
  · exact le_of_eq (sum_congr rfl (fun j _ => congrArg f (by omega)))

private lemma averaged (k : ℕ) : ∃ b, ∀ x n : ℕ, cycleSize k ≤ n →
    (height k * cycleSize k) * (∑ j ∈ range n, hit k (x+j)) ≤
      height k * cycleSize k * b + 2*n * budget k := by
  obtain ⟨S,N,h⟩ := joint k
  let b := N + S*height k
  refine ⟨b, ?_⟩
  intro x n hn
  let T := cycleSize k
  let c := n/T+1
  have ht : 0 < T := by unfold T cycleSize; positivity
  have hn' : n ≤ c*T := by unfold c;rw [add_mul,one_mul];exact (Nat.lt_div_mul_add ht).le
  have hc : c*T ≤ 2*n := by
    unfold c; rw [add_mul,one_mul]; have := Nat.div_mul_le_self n T
    change T ≤ n at hn
    omega
  have a (i : ℕ) (hi : i ∈ range (height k)) :
      ∑ j ∈ range n, hit k (x+j) ≤ b + ∑ j ∈ range (c*T), hit k (x+N+j+S*i) := by
    have hle : N + S*i ≤ b := Nat.add_le_add_left (Nat.mul_le_mul_left _ (mem_range.mp hi).le) _
    have hs := shifted_sum (hit k) (by intro u;unfold hit;split <;> decide) x b n _ _ hle hn'
    simpa only [show ∀ j, x+j+(N+S*i) = x+N+j+S*i by intro;omega] using hs
  have u := sum_le_sum a
  rw [sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul,sum_comm] at u
  have aux : (∑ j ∈ range (c*T), ∑ i ∈ range (height k), hit k (x+N+j+S*i)) ≤ c * budget k := by
    rw [groups]
    refine (sum_le_card_nsmul _ _ (budget k) ?_).trans (by simp)
    intro v _
    simpa only [add_assoc] using h (x+N+v*T) (by omega)
  have hu := u.trans (Nat.add_le_add_left aux _)
  calc
    _ = T * (height k * ∑ j ∈ range n, hit k (x+j)) := by unfold T; ring
    _ ≤ T * (height k * b + c * budget k) := Nat.mul_le_mul_left _ hu
    _ = height k * cycleSize k * b + c*T * budget k := by unfold T; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _

private lemma exponentially_sparse (k : ℕ) : ∃ b, ∀ x n : ℕ, cycleSize k ≤ n →
    (↑(∑ j ∈ range n, hit k (x+j)) : ℝ) ≤ b + 2000*(63/100:ℝ)^k * n := by
  obtain ⟨b,h⟩ := averaged k
  refine ⟨(b:ℝ),?_⟩
  intro x n hn
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (h x n hn)
  push_cast at hh
  have hp : 0 < (height k:ℝ) * cycleSize k := by unfold height cycleSize; positivity
  apply le_of_mul_le_mul_left _ hp
  rw [Nat.cast_sum]
  refine hh.trans (le_of_eq ?_)
  unfold height cycleSize budget
  push_cast
  rw [div_pow,show (100:ℝ) = 10^2 by norm_num,← pow_mul,mul_comm 2 k,pow_mul]
  field_simp
  ring
private lemma pal_good {x : ℕ} (hp : IsPalindrome (x + rev x)) (i : ℕ) :
    Allowed (dig x i) (dig x (width x-1-i)) := by
  by_cases hi : i < width x
  · have hx : x ≠ 0 := by rintro rfl; simp [width] at hi
    rcases mirrored_columns hx hp with h|h
    · exact Or.inl (h i hi)
    · rcases (show _ = 0 ∨ _ = 11 from h i hi) with hz|hz
      · exact Or.inl (by omega)
      · exact Or.inr hz
  · have hz : dig x i = 0 := by
      rw [dig, ←Nat.getD_digits _ _ (by decide), List.getD_eq_default _ _ (le_of_not_gt hi)]
    exact Or.inl (by have := dig_lt x (width x-1-i); omega)

private noncomputable def survivors (k x n : ℕ) :=
  (range n).filter fun j => Screen k (fib (x+j))

private lemma rare (ε : ℝ) (he : 0 < ε) : ∃ k L : ℕ, ∀ n ≥ L, ∀ x,
    ((survivors k x n).card : ℝ) ≤ ε*n := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε/4000) (by norm_num : (63/100:ℝ) < 1)
  obtain ⟨b,hb⟩ := exponentially_sparse k
  obtain ⟨M,hM⟩ := exists_nat_gt (b/(ε/2))
  refine ⟨k,max M (cycleSize k),?_⟩
  intro n hn x
  unfold survivors
  rw [card_filter]
  have hm : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  have h := (div_lt_iff₀ (by positivity)).mp (hM.trans_le hm)
  refine (hb x n (by omega)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α:=ℝ) n)]

/-- Uniform zero density for the indices in arbitrarily translated intervals. -/
theorem sparse_reversals (ε : ℝ) (he : 0 < ε) : ∃ L : ℕ, ∀ n ≥ L, ∀ x : ℕ,
    (((range n).filter fun j => IsPalindrome (fib (x+j) + rev (fib (x+j)))).card : ℝ) ≤ ε*n := by
  obtain ⟨k,L,h⟩ := rare ε he
  refine ⟨L,fun n hn x => le_trans ?_ (h n hn x)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1, fun i _ => pal_good (mem_filter.mp hj).2 (6+i)⟩
private lemma small_shell {C : ℝ} (hC : 0 < C) {m t : ℕ} (hm : 1 ≤ m)
    (hs : (t:ℝ) ≤ 1 / (8*C) * ↑(3*m^2+3*m+1 : ℕ)) : C*t < (m:ℝ)*m := by
  push_cast at hs
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh := mul_le_mul_of_nonneg_left hs hC.le
  rw [show C * (1/(8*C) * (3*(m:ℝ)^2+3*m+1)) = (3*(m:ℝ)^2+3*m+1)/8 by field_simp] at hh
  nlinarith

private lemma cubes (ha : H1) (hb : H2) : ∀ᶠ m : ℕ in atTop,
    ∀ j < 3*m^2 + 3*m + 1, ¬ IsPalindrome (fib (m^3+j) + rev (fib (m^3+j))) := by
  obtain ⟨A,ha,hA⟩ := ha
  obtain ⟨B,hb,hB⟩ := hb
  obtain ⟨k,L,hl⟩ := rare (1/(8*(A+B))) (by positivity)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 1,hA k,hB k] with m hm hp h₁ h₂
  let good := fun j i : ℕ =>
    let x := Nat.fib (m^3+j)
    let s := x / 10^i % 10 + x / 10^((Nat.digits 10 x).length-1-i) % 10
    s ≤ 9 ∨ s = 11
  let S := (range (3*m^2 + 3*m + 1)).filter fun j => ∀ i < k, good j (6+i)
  have heq : S = survivors k (m^3) (3*m^2+3*m+1) := by
    ext j
    constructor <;> intro hj <;> exact mem_filter.mpr (mem_filter.mp hj)
  let W := fun d j => (m:ℝ) * (1/2:ℝ)^((range m).filter fun t => ¬ good j (6+k+d+t)).card
  have hA' : ∑ j ∈ S, (W 0 j + W m j) ≤ A*S.card := h₁
  have hB' : ∑ j ∈ S, (W 0 j - 1)*(W m j - 1) ≤ B*S.card := h₂
  have hsum : ∑ j ∈ S, W 0 j * W m j ≤ (A+B)*S.card := by
    have h := add_le_add hA' hB'
    rw [←sum_add_distrib,←add_mul] at h
    refine (sum_le_sum ?_).trans h
    intro j _; linarith
  intro j hj hpal
  have hs : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hj,fun i _ => pal_good hpal (6+i)⟩
  have hw (d : ℕ) : W d j = m := by
    have he : ((range m).filter fun t => ¬ good j (6+k+d+t)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      exact (mem_filter.mp ht).2 (pal_good hpal _)
    unfold W
    rw [he,card_empty,pow_zero,mul_one]
  have key := (single_le_sum (f:=fun j => W 0 j * W m j) (fun _ _ => by unfold W;positivity) hs).trans hsum
  rw [hw,hw] at key
  rw [heq] at key
  exact (small_shell (by positivity : 0 < A+B) hp (hl (3*m^2+3*m+1) (by omega) (m^3))).not_ge key

private lemma conclusion (ha : H1) (hb : H2) :
    {x : ℕ | (∃ k : ℕ, x = fib k) ∧ IsPalindrome (x + rev x)}.Finite := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (cubes ha hb)
  apply ((Set.finite_Iio (M^3)).image fib).subset
  rintro x ⟨⟨n,rfl⟩,h⟩
  refine ⟨n,?_,rfl⟩
  change n < M^3
  rw [← Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)]
  by_contra! hn
  let m := Nat.nthRoot 3 n
  have hl : m^3 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hu : n < (m+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  rw [show (m+1)^3 = m^3+(3*m^2+3*m+1) by ring] at hu
  have bad := hM m hn (n-m^3) (by omega)
  rw [Nat.add_sub_of_le hl] at bad
  exact bad h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a382082.main := conclusion

end OMA.R_oeis_a382082_R1
