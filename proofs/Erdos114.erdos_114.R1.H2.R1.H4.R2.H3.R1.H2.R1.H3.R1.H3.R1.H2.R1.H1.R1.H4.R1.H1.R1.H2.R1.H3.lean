/- Erdős 114 H3: certified interval bounds and Bernstein positivity; AI-assisted. -/
import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DotErdos114

structure FixedInterval where
  lo : ℤ
  hi : ℤ
  deriving Repr

def FixedInterval.In (a : FixedInterval) (x : ℝ) : Prop :=
  (a.lo : ℝ) / 1048576 ≤ x ∧ x ≤ (a.hi : ℝ) / 1048576

def FixedInterval.add (a b : FixedInterval) : FixedInterval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def FixedInterval.neg (a : FixedInterval) : FixedInterval := ⟨-a.hi, -a.lo⟩

theorem FixedInterval.in_add {a b : FixedInterval} {x y : ℝ}
    (ha : a.In x) (hb : b.In y) : (a.add b).In (x+y) := by
  rcases ha with ⟨hl, hr⟩
  rcases hb with ⟨kl, kr⟩
  constructor <;> simp only [FixedInterval.add, Int.cast_add] <;> linarith

theorem FixedInterval.in_neg {a : FixedInterval} {x : ℝ}
    (ha : a.In x) : a.neg.In (-x) := by
  rcases ha with ⟨hl, hr⟩
  constructor <;> simp only [FixedInterval.neg, Int.cast_neg] <;> linarith

private theorem scalar_segment {a b x : ℝ} (t : ℝ) (h₁ : a ≤ x) (h₂ : x ≤ b) :
    min (t*a) (t*b) ≤ t*x ∧ t*x ≤ max (t*a) (t*b) := by
  by_cases ht : 0 ≤ t
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h₁ ht),
      (mul_le_mul_of_nonneg_left h₂ ht).trans (le_max_right _ _)⟩
  · have ht' : t ≤ 0 := le_of_lt (lt_of_not_ge ht)
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h₂ ht'),
      (mul_le_mul_of_nonpos_left h₁ ht').trans (le_max_left _ _)⟩

private theorem mul_segment {a b c d x y : ℝ}
    (hx₁ : a ≤ x) (hx₂ : x ≤ b) (hy₁ : c ≤ y) (hy₂ : y ≤ d) :
    min (min (a*c) (b*c)) (min (a*d) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (b*c)) (max (a*d) (b*d)) := by
  obtain ⟨cl, cr⟩ := scalar_segment c hx₁ hx₂
  obtain ⟨dl, dr⟩ := scalar_segment d hx₁ hx₂
  obtain ⟨yl, yr⟩ := scalar_segment x hy₁ hy₂
  simp only [mul_comm c, mul_comm d] at cl cr dl dr
  constructor
  · exact (le_min ((min_le_left _ _).trans cl) ((min_le_right _ _).trans dl)).trans yl
  · exact yr.trans (max_le (cr.trans (le_max_left _ _)) (dr.trans (le_max_right _ _)))

def FixedInterval.mul (a b : FixedInterval) : FixedInterval :=
  ⟨min (min (a.lo*b.lo) (a.hi*b.lo)) (min (a.lo*b.hi) (a.hi*b.hi)) / 1048576,
   (max (max (a.lo*b.lo) (a.hi*b.lo)) (max (a.lo*b.hi) (a.hi*b.hi)) + 1048575) / 1048576⟩

private theorem round_floor (v : ℤ) :
    ((v / 1048576 : ℤ) : ℝ) / 1048576 ≤ (v : ℝ) / 1048576^2 := by
  have hv : (v / 1048576) * 1048576 ≤ v := by
    have b := Int.emod_nonneg v (by decide : (1048576 : ℤ) ≠ 0)
    omega
  have h : ((v / 1048576 : ℤ) : ℝ) * 1048576 ≤ (v : ℝ) := by exact_mod_cast hv
  linarith

private theorem round_ceil (v : ℤ) :
    (v : ℝ) / 1048576^2 ≤ (((v + 1048575) / 1048576 : ℤ) : ℝ) / 1048576 := by
  have hv : v ≤ ((v + 1048575) / 1048576) * 1048576 := by
    have b := Int.emod_lt_of_pos (v + 1048575) (by decide : (0 : ℤ) < 1048576)
    omega
  have h : (v : ℝ) ≤ (((v + 1048575) / 1048576 : ℤ) : ℝ) * 1048576 := by exact_mod_cast hv
  linarith

private theorem scale_min (a b : ℝ) : min a b / 1048576^2 =
    min (a / 1048576^2) (b / 1048576^2) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (by norm_num))]

private theorem scale_max (a b : ℝ) : max a b / 1048576^2 =
    max (a / 1048576^2) (b / 1048576^2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (by norm_num))]

private theorem scale_prod (x y : ℝ) : x*y / 1048576^2 =
    (x / 1048576) * (y / 1048576) := by ring

theorem FixedInterval.in_mul {a b : FixedInterval} {x y : ℝ}
    (ha : a.In x) (hb : b.In y) : (a.mul b).In (x*y) := by
  have h := mul_segment ha.1 ha.2 hb.1 hb.2
  constructor
  · refine (round_floor _).trans ?_
    simpa only [Int.cast_min, Int.cast_mul, scale_min, scale_prod] using h.1
  · refine le_trans ?_ (round_ceil _)
    simpa only [Int.cast_max, Int.cast_mul, scale_max, scale_prod] using h.2

end DotErdos114

namespace DotErdos114
def FixedInterval.div (a : FixedInterval) (j : ℤ) : FixedInterval :=
  ⟨a.lo / j, (a.hi + j - 1) / j⟩

theorem FixedInterval.in_div {a : FixedInterval} {x : ℝ} {j : ℤ}
    (ha : a.In x) (hj : 0 < j) : (a.div j).In (x/(j : ℝ)) := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hlo : (a.lo / j) * j ≤ a.lo := Int.ediv_mul_le _ (ne_of_gt hj)
  have hhi : a.hi ≤ ((a.hi + j - 1) / j) * j := by
    have h := Int.ediv_mul_add_emod (a.hi + j - 1) j
    have hm := Int.emod_lt_of_pos (a.hi + j - 1) hj
    omega
  have hl : ((a.lo / j : ℤ) : ℝ) * (j : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hlo
  have hr : (a.hi : ℝ) ≤ (((a.hi + j - 1) / j : ℤ) : ℝ) * (j : ℝ) := by
    exact_mod_cast hhi
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right ha.1 hjr.le)
    change ((a.lo / j : ℤ) : ℝ) / 1048576 ≤ ((a.lo : ℝ) / 1048576) / (j : ℝ)
    apply (le_div_iff₀ hjr).2
    nlinarith only [hl]
  · refine (div_le_div_of_nonneg_right ha.2 hjr.le).trans ?_
    change ((a.hi : ℝ) / 1048576) / (j : ℝ) ≤
      (((a.hi + j - 1) / j : ℤ) : ℝ) / 1048576
    apply (div_le_iff₀ hjr).2
    nlinarith only [hr]

end DotErdos114
open scoped Nat
open Finset

namespace DotErdos114
noncomputable def trigCoeff (t : ℝ) (k n : ℕ) : ℝ := t ^ (2*n+k) / ↑(2*n+k)!

theorem trigCoeff_anti (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℕ) :
    Antitone (trigCoeff t k) := by
  intro i j hij
  have h : 2*i+k ≤ 2*j+k := by omega
  unfold trigCoeff
  have hd : (0 : ℝ) < ↑(2*i+k)! := by exact_mod_cast Nat.factorial_pos _
  have hd' : (↑(2*i+k)! : ℝ) ≤ ↑(2*j+k)! := by exact_mod_cast Nat.factorial_le h
  exact div_le_div₀ (pow_nonneg h0 _) (pow_le_pow_of_le_one h0 h1 h) hd hd'

theorem trigCoeff_sum (t : ℝ) (k : ℕ) : Summable (trigCoeff t k) := by
  have hi : Function.Injective (fun n : ℕ => 2*n+k) := by
    intro i j h
    change 2*i+k = 2*j+k at h
    omega
  exact (Real.summable_pow_div_factorial t).comp_injective hi

theorem trigCoeff_bound (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℕ) :
    trigCoeff t k 7 ≤ (1 : ℝ) / 1048576 := by
  have hp : t ^ (2*7+k) ≤ 1 := pow_le_one₀ h0 h1
  have hf : 14 ≤ 2*7+k := by omega
  have hd : (↑(14 : ℕ)! : ℝ) ≤ ↑(2*7+k)! := by exact_mod_cast Nat.factorial_le hf
  calc
    trigCoeff t k 7 ≤ 1 / (↑(14 : ℕ)! : ℝ) :=
      div_le_div₀ (by norm_num) hp (by positivity) hd
    _ ≤ _ := by norm_num [Nat.factorial]

noncomputable def trigApprox (t : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ range 7, (-1)^n * trigCoeff t k n

theorem trigApprox_err (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℕ) :
    |(∑' n : ℕ, (-1)^n * trigCoeff t k n) - trigApprox t k| ≤ (1 : ℝ) / 1048576 :=
  (alternating_series_error_bound _ (trigCoeff_anti t h0 h1 k) (trigCoeff_sum t k) 7).trans
    (trigCoeff_bound t h0 h1 k)

theorem cosApprox_err (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |Real.cos t - trigApprox t 0| ≤ (1 : ℝ) / 1048576 := by
  rw [Real.cos_eq_tsum]
  simpa only [trigCoeff, Nat.add_zero, mul_div_assoc] using trigApprox_err t h0 h1 0

theorem sinApprox_err (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |Real.sin t - trigApprox t 1| ≤ (1 : ℝ) / 1048576 := by
  rw [Real.sin_eq_tsum]
  simpa only [trigCoeff, mul_div_assoc] using trigApprox_err t h0 h1 1

end DotErdos114
namespace DotErdos114
def FixedInterval.one : FixedInterval := ⟨1048576, 1048576⟩
def FixedInterval.zero : FixedInterval := ⟨0, 0⟩
def FixedInterval.widen (a : FixedInterval) : FixedInterval := ⟨a.lo - 1, a.hi + 1⟩

theorem FixedInterval.in_one : FixedInterval.one.In 1 := by
  norm_num [FixedInterval.one, FixedInterval.In]

theorem FixedInterval.in_zero : FixedInterval.zero.In 0 := by
  norm_num [FixedInterval.zero, FixedInterval.In]

theorem FixedInterval.in_widen {a : FixedInterval} {x z : ℝ}
    (hx : a.In x) (hz : |z-x| ≤ (1 : ℝ) / 1048576) : a.widen.In z := by
  rcases hx with ⟨hl, hr⟩
  rcases abs_le.mp hz with ⟨zl, zr⟩
  constructor <;> simp only [FixedInterval.widen, Int.cast_add, Int.cast_sub, Int.cast_one] <;> linarith

def FixedInterval.pow (a : FixedInterval) : ℕ → FixedInterval
  | 0 => one
  | n+1 => (a.pow n).mul a

theorem FixedInterval.in_pow {a : FixedInterval} {x : ℝ} (h : a.In x) (n : ℕ) :
    (a.pow n).In (x^n) := by
  induction n with
  | zero => simpa only [FixedInterval.pow, pow_zero] using FixedInterval.in_one
  | succ n ih => simpa only [FixedInterval.pow, pow_succ] using FixedInterval.in_mul ih h

def termI (a : FixedInterval) (k n : ℕ) : FixedInterval :=
  let v := (a.pow (2*n+k)).div ((2*n+k)! : ℤ)
  if n % 2 = 0 then v else v.neg

theorem termI_sound {a : FixedInterval} {t : ℝ} (h : a.In t) (k n : ℕ) :
    (termI a k n).In ((-1)^n * trigCoeff t k n) := by
  have hc := FixedInterval.in_div (FixedInterval.in_pow h (2*n+k)) (j := ((2*n+k)! : ℤ))
    (by exact_mod_cast Nat.factorial_pos (2*n+k))
  simp only [Int.cast_natCast] at hc
  rcases Nat.even_or_odd n with he | ho
  · simpa [termI, Nat.even_iff.mp he, Even.neg_pow he, trigCoeff] using hc
  · have hn : n % 2 ≠ 0 := by have := Nat.odd_iff.mp ho; omega
    simpa [termI, hn, Odd.neg_pow ho, trigCoeff] using FixedInterval.in_neg hc

def approxI (a : FixedInterval) (k : ℕ) : ℕ → FixedInterval
  | 0 => .zero
  | n+1 => (approxI a k n).add (termI a k n)

theorem approxI_sound {a : FixedInterval} {t : ℝ} (h : a.In t) (k N : ℕ) :
    (approxI a k N).In (∑ n ∈ range N, (-1)^n * trigCoeff t k n) := by
  induction N with
  | zero => simpa [approxI] using FixedInterval.in_zero
  | succ n ih => simpa only [approxI, Finset.sum_range_succ] using FixedInterval.in_add ih (termI_sound h k n)

theorem interval_cos_sound {a : FixedInterval} {t : ℝ}
    (h : a.In t) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (approxI a 0 7).widen.In (Real.cos t) :=
  FixedInterval.in_widen (approxI_sound h 0 7) (cosApprox_err t h0 h1)

theorem interval_sin_sound {a : FixedInterval} {t : ℝ}
    (h : a.In t) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (approxI a 1 7).widen.In (Real.sin t) :=
  FixedInterval.in_widen (approxI_sound h 1 7) (sinApprox_err t h0 h1)

end DotErdos114

open scoped BigOperators

open Set
namespace DotErdos114

theorem pi_fixed_lower : (3294197 : ℝ) / 1048576 < Real.pi := by
  exact lt_trans (by norm_num) Real.pi_gt_d6

theorem pi_fixed_upper : Real.pi < (3294199 : ℝ) / 1048576 := by
  exact lt_trans Real.pi_lt_d20 (by norm_num)

theorem certified_cell {g g₀ margin : ℝ}
    (h : |g - g₀| ≤ margin) (hm : margin < g₀) : 0 < g := by
  have hh := (abs_le.mp h).1
  linarith

theorem witnesses_of_test (good : ℕ → ℕ → Bool) (g : ℕ → ℕ → ℝ)
    (hgood : ∀ j < 448, ∀ i < 256, good j i = true → 0 < g j i)
    (hcount : 25992 ≤ ∑ j ∈ Finset.range 448,
      ((Finset.range 256).filter (fun i => good j i = true)).card) :
    ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j, 0 < g j i) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  refine ⟨fun j => (Finset.range 256).filter (fun i => good j i = true), ?_, ?_, hcount⟩
  · intro j _ i hi
    exact (Finset.mem_filter.mp hi).1
  · intro j hj i hi
    exact hgood j hj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2

theorem exists_uniform_bin {d : ℕ} (hd : 0 < d) {a w x : ℝ} (_hw : 0 ≤ w)
    (hx₁ : a ≤ x) (hx₂ : x ≤ a + (d : ℝ) * w) :
    ∃ k < d, a + (k : ℝ) * w ≤ x ∧ x ≤ a + ((k : ℝ) + 1) * w := by
  let p : ℕ → Prop := fun k => x ≤ a + ((k : ℝ) + 1) * w
  let : DecidablePred p := Classical.decPred p
  have htop : (d - 1 : ℕ) + 1 = d := by omega
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    exact_mod_cast htop
  have hex : ∃ k, p k := ⟨d - 1, by simpa only [p, hcast] using hx₂⟩
  let k := Nat.find hex
  have hk : k ≤ d - 1 := Nat.find_min' hex (by simpa only [p, hcast] using hx₂)
  have hright : p k := Nat.find_spec hex
  refine ⟨k, by omega, ?_, hright⟩
  by_cases hz : k = 0
  · simpa only [hz, Nat.cast_zero, zero_mul, add_zero] using hx₁
  · have hpred : k - 1 < Nat.find hex := by
      change k - 1 < k
      omega
    have hnon := Nat.find_min hex hpred
    have hkp : (k - 1 : ℕ) + 1 = k := by omega
    have hkc : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hkp
    exact le_of_lt (lt_of_not_ge (by simpa only [p, hkc] using hnon))

end DotErdos114


namespace DotErdos114
theorem bin_midpoint {a w x : ℝ} {k : ℕ}
    (hl : a + (k : ℝ) * w ≤ x)
    (hr : x ≤ a + ((k : ℝ) + 1) * w) :
    |x - (a + ((k : ℝ) + 1/2) * w)| ≤ w / 2 := by
  rw [abs_le]
  constructor <;> linarith only [hl, hr]

theorem bin_refine {a w x : ℝ} {k : ℕ}
    (hl : a + (k : ℝ) * w ≤ x)
    (hr : x ≤ a + ((k : ℝ) + 1) * w) :
    ∃ o : ℕ, o < 2 ∧
      a + ((2 * k + o : ℕ) : ℝ) * (w / 2) ≤ x ∧
      x ≤ a + (((2 * k + o : ℕ) : ℝ) + 1) * (w / 2) := by
  by_cases h : x ≤ a + ((k : ℝ) + 1/2) * w
  · refine ⟨0, by decide, ?_, ?_⟩
    · push_cast
      linarith only [hl]
    · push_cast
      linarith only [h]
  · refine ⟨1, by decide, ?_, ?_⟩
    · push_cast
      linarith only [le_of_lt (lt_of_not_ge h)]
    · push_cast
      linarith only [hr]

end DotErdos114
namespace DotErdos114
def angleI (m : ℤ) : FixedInterval :=
  ((⟨3294197,3294199⟩ : FixedInterval).mul ⟨m*1048576,m*1048576⟩).div 16384

theorem angleI_sound (m : ℤ) :
    (angleI m).In ((m : ℝ) * Real.pi / 16384) := by
  have hp : (⟨3294197,3294199⟩ : FixedInterval).In Real.pi :=
    ⟨pi_fixed_lower.le, pi_fixed_upper.le⟩
  have hm : (⟨m*1048576,m*1048576⟩ : FixedInterval).In (m : ℝ) := by
    unfold FixedInterval.In
    push_cast
    constructor <;> linarith
  simpa [angleI, mul_comm Real.pi] using
    FixedInterval.in_div (FixedInterval.in_mul hp hm) (j := 16384) (by decide)

def baseTrig (m : ℤ) : FixedInterval × FixedInterval :=
  let a := angleI (if m < 0 then -m else m)
  let si := (approxI a 1 7).widen
  ((if m < 0 then si.neg else si), (approxI a 0 7).widen)

theorem baseTrig_sound (m : ℤ) (hl : -4096 ≤ m) (hr : m ≤ 4096) :
    (baseTrig m).1.In (Real.sin ((m : ℝ) * Real.pi / 16384)) ∧
    (baseTrig m).2.In (Real.cos ((m : ℝ) * Real.pi / 16384)) := by
  have hp : Real.pi ≤ 4 := Real.pi_lt_four.le
  have E (v : ℤ) (h0 : 0 ≤ v) (h1 : v ≤ 4096) :
      0 ≤ ((v : ℝ) * Real.pi / 16384) ∧ ((v : ℝ) * Real.pi / 16384) ≤ 1 := by
    have h0' : (0 : ℝ) ≤ v := by exact_mod_cast h0
    have h1' : (v : ℝ) ≤ 4096 := by exact_mod_cast h1
    exact ⟨by positivity, by
      have h := mul_le_mul h1' hp Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 4096)
      linarith⟩
  by_cases hn : m < 0
  · have h := E (-m) (by omega) (by omega)
    have hs := FixedInterval.in_neg (interval_sin_sound (angleI_sound (-m)) h.1 h.2)
    have hc := interval_cos_sound (angleI_sound (-m)) h.1 h.2
    simpa [baseTrig, hn, neg_mul, neg_div] using And.intro hs hc
  · have h := E m (by omega) hr
    simpa [baseTrig, hn] using And.intro
      (interval_sin_sound (angleI_sound m) h.1 h.2)
      (interval_cos_sound (angleI_sound m) h.1 h.2)

def rotateTrig (q : ℤ) (a : FixedInterval × FixedInterval) : FixedInterval × FixedInterval :=
  if q=0 then a else if q=1 then (a.2, a.1.neg) else
  if q=2 then (a.1.neg, a.2.neg) else (a.2.neg, a.1)

theorem rotateTrig_sound (q : ℤ) (hq : 0 ≤ q ∧ q < 4)
    {a : FixedInterval × FixedInterval} {x : ℝ}
    (hs : a.1.In (Real.sin x)) (hc : a.2.In (Real.cos x)) :
    (rotateTrig q a).1.In (Real.sin (x + (q : ℝ) * (Real.pi/2))) ∧
    (rotateTrig q a).2.In (Real.cos (x + (q : ℝ) * (Real.pi/2))) := by
  have h : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · simpa [rotateTrig] using And.intro hs hc
  · simpa [rotateTrig, Real.sin_add, Real.cos_add] using And.intro hc (FixedInterval.in_neg hs)
  · have h : (2 : ℝ) * (Real.pi/2) = Real.pi := by ring
    simpa [rotateTrig, h, Real.sin_add, Real.cos_add] using
      And.intro (FixedInterval.in_neg hs) (FixedInterval.in_neg hc)
  · have h : (3 : ℝ) * (Real.pi/2) = Real.pi + Real.pi/2 := by ring
    simpa [rotateTrig, h, Real.sin_add, Real.cos_add] using And.intro (FixedInterval.in_neg hc) hs

def trigI (n : ℤ) : FixedInterval × FixedInterval :=
  let k := (n+4096)/8192
  rotateTrig (k%4) (baseTrig (n-8192*k))

theorem trigI_sound (n : ℤ) :
    (trigI n).1.In (Real.sin ((n : ℝ) * Real.pi / 16384)) ∧
    (trigI n).2.In (Real.cos ((n : ℝ) * Real.pi / 16384)) := by
  let k := (n+4096)/8192
  let m := n-8192*k
  have hm : -4096 ≤ m ∧ m ≤ 4096 := by dsimp [m, k]; omega
  have hq : 0 ≤ k%4 ∧ k%4 < 4 := by omega
  have hh := baseTrig_sound m hm.1 hm.2
  have ht := rotateTrig_sound (k%4) hq hh.1 hh.2
  have he : n = m + 8192*(k%4) + 32768*(k/4) := by dsimp [m]; omega
  have H : (n : ℝ) * Real.pi / 16384 =
      ((m : ℝ) * Real.pi / 16384 + ((k%4 : ℤ) : ℝ) * (Real.pi/2)) +
        ((k/4 : ℤ) : ℝ) * (2*Real.pi) := by
    have hR := congrArg (fun z : ℤ => (z : ℝ)) he
    push_cast at hR
    linear_combination (Real.pi / 16384) * hR
  change (rotateTrig (k%4) (baseTrig m)).1.In (Real.sin ((n : ℝ) * Real.pi / 16384)) ∧
     (rotateTrig (k%4) (baseTrig m)).2.In (Real.cos ((n : ℝ) * Real.pi / 16384))
  rw [H, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  exact ht

end DotErdos114

namespace DotErdos114
def exactI (n : ℤ) : FixedInterval := ⟨n*1048576, n*1048576⟩

theorem exactI_sound (n : ℤ) : (exactI n).In (n : ℝ) := by
  unfold exactI FixedInterval.In
  push_cast
  constructor <;> linarith

def centerCoeffI (u uc w r v vc f : FixedInterval) :
    FixedInterval × FixedInterval × FixedInterval × FixedInterval × FixedInterval :=
  (((u.pow 2).mul (w.pow 2)).add ((((exactI 4).mul (f.pow 3)).mul (u.mul (r.pow 3))).div 27),
   (exactI 2).mul (f.mul (v.mul (u.mul w))),
   (f.pow 2).mul ((v.pow 2).add ((((exactI 4).mul (r.pow 2)).div 3).neg)),
   (exactI 4).mul (uc.mul w),
   (exactI 4).mul (f.mul vc))

noncomputable def realValue (h f u uc w r v vc : ℝ) : ℝ :=
  u^2*w^2 + 4/27*f^3*u*r^3 + 2*h*f*v*u*w +
  h^2*f^2*(v^2-4/3*r^2) + 4*h^3*uc*w + 4*h^4*f*vc - 4*h^6

end DotErdos114
namespace DotErdos114
noncomputable def evalAt (h t α β f : ℝ) : ℝ :=
  realValue h f (Real.sin (5*t+α)) (Real.cos (5*t+α))
    (Real.sin (2*t+α+β)) (Real.sin (3*t+α)) (Real.sin (2*t)) (Real.cos (2*t))

end DotErdos114

namespace DotErdos114
def rationalI (n j : ℤ) : FixedInterval := (exactI n).div j

theorem rationalI_sound (n j : ℤ) (hj : 0 < j) :
    (rationalI n j).In ((n : ℝ)/(j : ℝ)) :=
  FixedInterval.in_div (exactI_sound n) hj

noncomputable def angleR (n : ℤ) : ℝ := (n : ℝ)*Real.pi/16384

noncomputable def rowR (j : ℕ) : ℝ := ((2*(j : ℤ)+1-448 : ℤ) : ℝ)/256

def colIndex (i : ℕ) : ℤ := (2*(i : ℤ)+1)*32

structure H4Box where
  a : ℤ
  b : ℤ
  f : ℤ
  da : ℤ
  db : ℤ
  df : ℤ
  deriving Repr

end DotErdos114

namespace DotErdos114

theorem angle_displacement {x : ℝ} {c d : ℤ} (h : |x * 16384 / Real.pi - (c : ℝ)| ≤ (d : ℝ)) :
    |x - angleR c| ≤ angleR d := by
  have hp := Real.pi_pos
  have he : x - angleR c = (x * 16384 / Real.pi - (c : ℝ)) * (Real.pi / 16384) := by
    unfold angleR
    field_simp [hp.ne'] <;> ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 16384)]
  have he' : angleR d = (d : ℝ) * (Real.pi / 16384) := by unfold angleR; ring
  rw [he']
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem factor_displacement {x : ℝ} {c d : ℤ} (h : |x * 65536 - (c : ℝ)| ≤ (d : ℝ)) :
    |x - (c : ℝ)/65536| ≤ (d : ℝ)/65536 := by
  have he : x - (c : ℝ)/65536 = (x * 65536 - (c : ℝ))/65536 := by ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 65536)]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem rowR_formula (j : ℕ) : rowR j = (2*(j:ℝ)+1-448)*(1/256) := by
  unfold rowR
  push_cast
  ring

theorem angleR_col_formula (i : ℕ) : angleR (colIndex i) = (2*(i:ℝ)+1)*(Real.pi/512) := by
  unfold angleR colIndex
  push_cast
  ring

end DotErdos114

namespace DotErdos114
def H4 : Prop :=
  ∀ α ∈ Icc ((192:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((224:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((81920:ℝ)/65536) ((98304:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

end DotErdos114

namespace DotErdos114

theorem bernstein6_pos {x a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (h₀ : 0 < 60*a₀)
    (h₁ : 0 < 60*a₀+10*a₁)
    (h₂ : 0 < 60*a₀+20*a₁+4*a₂)
    (h₃ : 0 < 60*a₀+30*a₁+12*a₂+3*a₃)
    (h₄ : 0 < 60*a₀+40*a₁+24*a₂+12*a₃+4*a₄)
    (h₅ : 0 < 60*a₀+50*a₁+40*a₂+30*a₃+20*a₄+10*a₅)
    (h₆ : 0 < 60*a₀+60*a₁+60*a₂+60*a₃+60*a₄+60*a₅+60*a₆) :
    0 < a₀+a₁*x+a₂*x^2+a₃*x^3+a₄*x^4+a₅*x^5+a₆*x^6 := by
  have hx : 0 ≤ 1-x := sub_nonneg.mpr hx₁
  have e : 60*(a₀+a₁*x+a₂*x^2+a₃*x^3+a₄*x^4+a₅*x^5+a₆*x^6) =
      (1-x)^6*(60*a₀) +
      6*x*(1-x)^5*(60*a₀+10*a₁) +
      15*x^2*(1-x)^4*(60*a₀+20*a₁+4*a₂) +
      20*x^3*(1-x)^3*(60*a₀+30*a₁+12*a₂+3*a₃) +
      15*x^4*(1-x)^2*(60*a₀+40*a₁+24*a₂+12*a₃+4*a₄) +
      6*x^5*(1-x)*(60*a₀+50*a₁+40*a₂+30*a₃+20*a₄+10*a₅) +
      x^6*(60*a₀+60*a₁+60*a₂+60*a₃+60*a₄+60*a₅+60*a₆) := by ring
  have hn₁ : 0 ≤ 6*x*(1-x)^5*(60*a₀+10*a₁) := by positivity
  have hn₂ : 0 ≤ 15*x^2*(1-x)^4*(60*a₀+20*a₁+4*a₂) := by positivity
  have hn₃ : 0 ≤ 20*x^3*(1-x)^3*(60*a₀+30*a₁+12*a₂+3*a₃) := by positivity
  have hn₄ : 0 ≤ 15*x^4*(1-x)^2*(60*a₀+40*a₁+24*a₂+12*a₃+4*a₄) := by positivity
  have hn₅ : 0 ≤ 6*x^5*(1-x)*(60*a₀+50*a₁+40*a₂+30*a₃+20*a₄+10*a₅) := by positivity
  by_cases he : x = 1
  · rw [he]; norm_num; linarith only [h₆]
  · have hxp : 0 < 1-x := sub_pos.mpr (lt_of_le_of_ne hx₁ he)
    have hf : 0 < (1-x)^6*(60*a₀) := by positivity
    have hl : 0 ≤ x^6*(60*a₀+60*a₁+60*a₂+60*a₃+60*a₄+60*a₅+60*a₆) := by positivity
    linarith only [e, hn₁, hn₂, hn₃, hn₄, hn₅, hf, hl]

end DotErdos114
namespace DotErdos114

theorem shift_poly60 (l d t q₀ q₁ q₂ q₃ q₄ q₆ : ℝ) :
    let L := l+d*t
    let a₀ := q₀+q₁*l+q₂*l^2+q₃*l^3+q₄*l^4+q₆*l^6
    let a₁ := d*(q₁+2*q₂*l+3*q₃*l^2+4*q₄*l^3+6*q₆*l^5)
    let a₂ := d^2*(q₂+3*q₃*l+6*q₄*l^2+15*q₆*l^4)
    let a₃ := d^3*(q₃+4*q₄*l+20*q₆*l^3)
    let a₄ := d^4*(q₄+15*q₆*l^2)
    let a₅ := d^5*(6*q₆*l)
    let a₆ := d^6*q₆
    q₀+q₁*L+q₂*L^2+q₃*L^3+q₄*L^4+q₆*L^6 =
      a₀+a₁*t+a₂*t^2+a₃*t^3+a₄*t^4+a₅*t^5+a₆*t^6 := by
  dsimp
  ring

end DotErdos114
namespace DotErdos114

abbrev Five (α : Type) := α × α × α × α × α

def evalFive (z : Five ℝ) (x : ℝ) : ℝ :=
  z.1 + z.2.1*x + z.2.2.1*x^2 + z.2.2.2.1*x^3 + z.2.2.2.2*x^4

def enclosesFive (Z : Five FixedInterval) (z : Five ℝ) : Prop :=
  Z.1.In z.1 ∧ Z.2.1.In z.2.1 ∧ Z.2.2.1.In z.2.2.1 ∧
    Z.2.2.2.1.In z.2.2.2.1 ∧ Z.2.2.2.2.In z.2.2.2.2

noncomputable def centerCoeffsR (f u uc w r v vc : ℝ) : Five ℝ :=
  (u^2*w^2 + ((4*f^3)*(u*r^3))/27, 2*(f*(v*(u*w))),
   f^2*(v^2 + -(4*r^2/3)), 4*(uc*w), 4*(f*vc))

theorem centerCoeffs_sound {FI UI UCI WI RI VI VCI : FixedInterval}
    {f u uc w r v vc : ℝ} (hf : FI.In f)
    (hu : UI.In u) (huc : UCI.In uc) (hw : WI.In w)
    (hr : RI.In r) (hv : VI.In v) (hvc : VCI.In vc) :
    enclosesFive (centerCoeffI UI UCI WI RI VI VCI FI) (centerCoeffsR f u uc w r v vc) := by
  have H0 := FixedInterval.in_add
    (FixedInterval.in_mul (FixedInterval.in_pow hu 2) (FixedInterval.in_pow hw 2))
    (FixedInterval.in_div (FixedInterval.in_mul
      (FixedInterval.in_mul (exactI_sound 4) (FixedInterval.in_pow hf 3))
      (FixedInterval.in_mul hu (FixedInterval.in_pow hr 3))) (j := 27) (by decide))
  have H1 := FixedInterval.in_mul (exactI_sound 2)
    (FixedInterval.in_mul hf (FixedInterval.in_mul hv (FixedInterval.in_mul hu hw)))
  have H2 := FixedInterval.in_mul (FixedInterval.in_pow hf 2) (FixedInterval.in_add (FixedInterval.in_pow hv 2)
    (FixedInterval.in_neg (FixedInterval.in_div (FixedInterval.in_mul (exactI_sound 4)
      (FixedInterval.in_pow hr 2)) (j := 3) (by decide))))
  have H3 := FixedInterval.in_mul (exactI_sound 4) (FixedInterval.in_mul huc hw)
  have H4 := FixedInterval.in_mul (exactI_sound 4) (FixedInterval.in_mul hf hvc)
  simpa [enclosesFive, centerCoeffI, centerCoeffsR] using And.intro H0 ⟨H1,H2,H3,H4⟩

noncomputable def boxCoeffsR (box : H4Box) (i : ℕ) : Five ℝ :=
  let t := angleR (colIndex i)
  let a := angleR box.a
  let b := angleR box.b
  centerCoeffsR ((box.f : ℝ)/65536) (Real.sin (5*t+a)) (Real.cos (5*t+a))
    (Real.sin (2*t+a+b)) (Real.sin (3*t+a)) (Real.sin (2*t)) (Real.cos (2*t))

end DotErdos114
namespace DotErdos114

def orientI (neg : Bool) (C : Five FixedInterval) : Five FixedInterval :=
  if neg then (C.1,C.2.1.neg,C.2.2.1,C.2.2.2.1.neg,C.2.2.2.2) else C

def orientR (neg : Bool) (c : Five ℝ) : Five ℝ :=
  if neg then (c.1,-c.2.1,c.2.2.1,-c.2.2.2.1,c.2.2.2.2) else c

theorem orient_encloses (neg : Bool) {C : Five FixedInterval} {c : Five ℝ}
    (h : enclosesFive C c) : enclosesFive (orientI neg C) (orientR neg c) := by
  cases neg
  · exact h
  · exact ⟨h.1, FixedInterval.in_neg h.2.1, h.2.2.1, FixedInterval.in_neg h.2.2.2.1, h.2.2.2.2⟩

def subLowerFive (C M : Five FixedInterval) : Five ℤ :=
  (C.1.lo-M.1.hi, C.2.1.lo-M.2.1.hi, C.2.2.1.lo-M.2.2.1.hi,
    C.2.2.2.1.lo-M.2.2.2.1.hi, C.2.2.2.2.lo-M.2.2.2.2.hi)

noncomputable def scaleFive (q : Five ℤ) : Five ℝ :=
  ((q.1 : ℝ)/1048576,(q.2.1 : ℝ)/1048576,(q.2.2.1 : ℝ)/1048576,
    (q.2.2.2.1 : ℝ)/1048576,(q.2.2.2.2 : ℝ)/1048576)

theorem subLowerFive_eval {C M : Five FixedInterval} {c m : Five ℝ}
    (hc : enclosesFive C c) (hm : enclosesFive M m) {x : ℝ} (hx : 0 ≤ x) :
    evalFive (scaleFive (subLowerFive C M)) x ≤ evalFive c x - evalFive m x := by
  have aux {X Y : FixedInterval} {z w : ℝ} (hz : X.In z) (hw : Y.In w) :
      ((X.lo-Y.hi : ℤ) : ℝ)/1048576 ≤ z-w := by
    push_cast
    linarith only [hz.1, hw.2]
  have h0 := aux hc.1 hm.1
  have h1 := mul_le_mul_of_nonneg_right (aux hc.2.1 hm.2.1) hx
  have h2 := mul_le_mul_of_nonneg_right (aux hc.2.2.1 hm.2.2.1) (pow_nonneg hx 2)
  have h3 := mul_le_mul_of_nonneg_right (aux hc.2.2.2.1 hm.2.2.2.1) (pow_nonneg hx 3)
  have h4 := mul_le_mul_of_nonneg_right (aux hc.2.2.2.2 hm.2.2.2.2) (pow_nonneg hx 4)
  unfold evalFive scaleFive subLowerFive
  dsimp
  linarith only [h0,h1,h2,h3,h4]

theorem orient_eval (neg : Bool) (c : Five ℝ) {h : ℝ}
    (hs : h = (if neg then -|h| else |h|)) :
    evalFive (orientR neg c) |h| = evalFive c h := by
  have hc : evalFive c (if neg then -|h| else |h|) = evalFive c h :=
    congrArg (evalFive c) hs.symm
  rw [← hc]
  cases neg <;> simp [orientR, evalFive] <;> ring

end DotErdos114
namespace DotErdos114

abbrev Seven (α : Type) := α × α × α × α × α × α × α

def shiftNum (q : Five ℤ) (l d : ℤ) : Seven ℤ :=
  let z₀ := q.1*256^6
  let z₁ := q.2.1*256^5
  let z₂ := q.2.2.1*256^4
  let z₃ := q.2.2.2.1*256^3
  let z₄ := q.2.2.2.2*256^2
  let z₆ := -4194304
  (z₀+z₁*l+z₂*l^2+z₃*l^3+z₄*l^4+z₆*l^6,
   d*(z₁+2*z₂*l+3*z₃*l^2+4*z₄*l^3+6*z₆*l^5),
   d^2*(z₂+3*z₃*l+6*z₄*l^2+15*z₆*l^4),
   d^3*(z₃+4*z₄*l+20*z₆*l^3),
   d^4*(z₄+15*z₆*l^2),
   d^5*(6*z₆*l),
   d^6*z₆)

def bernsteinAccept (q : Five ℤ) (l d : ℤ) : Bool :=
  let (a₀,a₁,a₂,a₃,a₄,a₅,a₆) := shiftNum q l d
  decide (0 < 60*a₀ ∧ 0 < 60*a₀+10*a₁ ∧ 0 < 60*a₀+20*a₁+4*a₂ ∧
    0 < 60*a₀+30*a₁+12*a₂+3*a₃ ∧ 0 < 60*a₀+40*a₁+24*a₂+12*a₃+4*a₄ ∧
    0 < 60*a₀+50*a₁+40*a₂+30*a₃+20*a₄+10*a₅ ∧
    0 < 60*a₀+60*a₁+60*a₂+60*a₃+60*a₄+60*a₅+60*a₆)

noncomputable def evalSevenInt (z : Seven ℤ) (t : ℝ) : ℝ :=
  (z.1 : ℝ)+(z.2.1 : ℝ)*t+(z.2.2.1 : ℝ)*t^2+(z.2.2.2.1 : ℝ)*t^3+
  (z.2.2.2.2.1 : ℝ)*t^4+(z.2.2.2.2.2.1 : ℝ)*t^5+(z.2.2.2.2.2.2 : ℝ)*t^6

theorem shiftNum_eq (q : Five ℤ) (l d : ℤ) (t : ℝ) :
    let x := ((l : ℝ)+(d : ℝ)*t)/256
    evalSevenInt (shiftNum q l d) t =
      (1048576*(256:ℝ)^6) * (evalFive (scaleFive q) x - 4*x^6) := by
  unfold evalSevenInt shiftNum evalFive scaleFive
  dsimp
  push_cast
  ring

theorem bernsteinAccept_sound {q : Five ℤ} {l d : ℤ} {x : ℝ}
    (hl : (l : ℝ)/256 ≤ x) (hr : x ≤ ((l+d : ℤ) : ℝ)/256)
    (hb : bernsteinAccept q l d = true) :
    0 < evalFive (scaleFive q) x - 4*x^6 := by
  have hd : 0 ≤ (d : ℝ) := by push_cast at hr; linarith only [hl,hr]
  have hex : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = ((l : ℝ)+(d : ℝ)*t)/256 := by
    by_cases hz : (d : ℝ) = 0
    · push_cast at hr
      exact ⟨0, by norm_num, by norm_num, by linarith only [hl,hr,hz]⟩
    · have hd' : 0 < (d : ℝ) := lt_of_le_of_ne hd (Ne.symm hz)
      refine ⟨(256*x-(l:ℝ))/(d:ℝ), div_nonneg (by linarith only [hl]) hd, ?_, ?_⟩
      · apply (div_le_iff₀ hd').mpr
        push_cast at hr
        linarith only [hr]
      · field_simp [hz] <;> ring
  obtain ⟨t, ht₀, ht₁, rfl⟩ := hex
  rw [← mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < 1048576*256^6), ← shiftNum_eq]
  let z := shiftNum q l d
  change 0 < evalSevenInt z t
  have hb' : 0 < 60*z.1 ∧ 0 < 60*z.1+10*z.2.1 ∧
      0 < 60*z.1+20*z.2.1+4*z.2.2.1 ∧
      0 < 60*z.1+30*z.2.1+12*z.2.2.1+3*z.2.2.2.1 ∧
      0 < 60*z.1+40*z.2.1+24*z.2.2.1+12*z.2.2.2.1+4*z.2.2.2.2.1 ∧
      0 < 60*z.1+50*z.2.1+40*z.2.2.1+30*z.2.2.2.1+20*z.2.2.2.2.1+10*z.2.2.2.2.2.1 ∧
      0 < 60*z.1+60*z.2.1+60*z.2.2.1+60*z.2.2.2.1+60*z.2.2.2.2.1+60*z.2.2.2.2.2.1+60*z.2.2.2.2.2.2 :=
    of_decide_eq_true hb
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hb'
  unfold evalSevenInt
  apply bernstein6_pos ht₀ ht₁ <;> exact_mod_cast ‹_›

end DotErdos114
namespace DotErdos114
structure PosRun where
  key : ℕ
  low : ℕ
  high : ℕ
  deriving Repr

def PosRun.start (r : PosRun) : ℕ := r.key * 224 + r.low
def PosRun.stop (r : PosRun) : ℕ := r.key * 224 + r.high + 1
def PosRun.col (r : PosRun) : ℕ := r.key / 2
def PosRun.neg (r : PosRun) : Bool := r.key % 2 == 1

def runSet : List PosRun → Finset ℕ
  | [] => ∅
  | r::rs => Finset.Ico r.start r.stop ∪ runSet rs

def structurallyValid : ℕ → List PosRun → Bool
  | _, [] => true
  | offset, r::rs =>
      decide (offset ≤ r.start ∧ r.start ≤ r.stop) && structurallyValid r.stop rs

def PosRun.length (r : PosRun) : Nat := r.stop-r.start

def runCount : List PosRun → ℕ
  | [] => 0
  | r::rs => r.length + runCount rs

theorem mem_runSet {n : ℕ} {rs : List PosRun} :
    n ∈ runSet rs ↔ ∃ r ∈ rs, r.start ≤ n ∧ n < r.stop := by
  induction rs with
  | nil => simp [runSet]
  | cons r rs ih =>
    simp only [runSet, Finset.mem_union, Finset.mem_Ico, ih, List.mem_cons]
    constructor
    · rintro (h|⟨s,hs,hh⟩)
      · exact ⟨r, Or.inl rfl, h⟩
      · exact ⟨s, Or.inr hs, hh⟩
    · rintro ⟨s,(rfl|hs),hh⟩
      · exact Or.inl hh
      · exact Or.inr ⟨s,hs,hh⟩

theorem structurallyValid_bound {rs : List PosRun} {a n : ℕ}
    (h : structurallyValid a rs = true) (hn : n ∈ runSet rs) : a ≤ n := by
  induction rs generalizing a with
  | nil => simp [runSet] at hn
  | cons r rs ih =>
    simp only [structurallyValid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [runSet, Finset.mem_union] at hn
    rcases hn with hr|ht
    · exact h.1.1.trans (Finset.mem_Ico.mp hr).1
    · exact h.1.1.trans (h.1.2.trans (ih h.2 ht))

theorem runSet_card {rs : List PosRun} {a : ℕ} (h : structurallyValid a rs = true) :
    (runSet rs).card = runCount rs := by
  induction rs generalizing a with
  | nil => simp [runSet,runCount]
  | cons r rs ih =>
    simp only [structurallyValid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd : Disjoint (Finset.Ico r.start r.stop) (runSet rs) := by
      rw [Finset.disjoint_left]
      intro n hn ht
      exact (not_le_of_gt (Finset.mem_Ico.mp hn).2) (structurallyValid_bound h.2 ht)
    rw [runSet, Finset.card_union_of_disjoint hd, Nat.card_Ico, ih h.2]
    rfl

def idxCol (n : ℕ) := (n / 224) / 2
def idxNeg (n : ℕ) := (n / 224) % 2
def idxAbs (n : ℕ) := n % 224
def idxRow (n : ℕ) := if idxNeg n = 0 then 224 + idxAbs n else 223 - idxAbs n

theorem idxWithin_run {n : ℕ} {r : PosRun}
    (hl : r.start ≤ n) (hh : n < r.stop) (hb : r.high < 224) :
    n / 224 = r.key ∧ r.low ≤ idxAbs n ∧ idxAbs n ≤ r.high := by
  unfold PosRun.start at hl
  unfold PosRun.stop at hh
  unfold idxAbs
  omega

theorem idxRow_lt (n : ℕ) : idxRow n < 448 := by
  unfold idxRow idxAbs
  split <;> omega

theorem idxCol_lt {n : ℕ} {r : PosRun} (hr : r.key < 512)
    (hl : r.start ≤ n) (hh : n < r.stop) (hb : r.high < 224) : idxCol n < 256 := by
  unfold idxCol
  rw [(idxWithin_run hl hh hb).1]
  omega

theorem idxPair_injective : Function.Injective (fun n => (idxRow n,idxCol n)) := by
  intro n m eq
  have er := congrArg Prod.fst eq
  have ec := congrArg Prod.snd eq
  change idxRow n = idxRow m at er
  change idxCol n = idxCol m at ec
  unfold idxRow idxCol idxNeg idxAbs at *
  split at er <;> split at er <;> omega

end DotErdos114
namespace DotErdos114
theorem idxRowFibers {S : Finset ℕ} :
    S.card = ∑ j ∈ Finset.range 448, ((S.filter (fun n => idxRow n = j)).image idxCol).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f:=idxRow) (t:=Finset.range 448)
    (fun n _ => Finset.mem_range.mpr (idxRow_lt n))]
  apply Finset.sum_congr rfl
  intro j hj
  symm
  apply Finset.card_image_of_injOn
  intro n hn m hm hc
  exact idxPair_injective (Prod.ext ((Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm).2.symm) hc)

end DotErdos114
namespace DotErdos114
deriving instance DecidableEq for FixedInterval

def posBase (m : ℤ) : FixedInterval × FixedInterval :=
  ((approxI (angleI m) 1 7).widen, (approxI (angleI m) 0 7).widen)

def posTable : Array (FixedInterval × FixedInterval) := #[
  (⟨-1, 1⟩, ⟨1048575, 1048577⟩),
  (⟨3212, 3221⟩, ⟨1048568, 1048576⟩),
  (⟨6429, 6438⟩, ⟨1048553, 1048561⟩),
  (⟨9646, 9655⟩, ⟨1048528, 1048536⟩),
  (⟨12863, 12872⟩, ⟨1048494, 1048502⟩),
  (⟨16080, 16089⟩, ⟨1048449, 1048457⟩),
  (⟨19296, 19305⟩, ⟨1048395, 1048403⟩),
  (⟨22513, 22522⟩, ⟨1048331, 1048339⟩),
  (⟨25729, 25738⟩, ⟨1048257, 1048265⟩),
  (⟨28945, 28954⟩, ⟨1048173, 1048181⟩),
  (⟨32160, 32169⟩, ⟨1048079, 1048087⟩),
  (⟨35376, 35385⟩, ⟨1047975, 1047983⟩),
  (⟨38591, 38600⟩, ⟨1047862, 1047870⟩),
  (⟨41805, 41814⟩, ⟨1047739, 1047747⟩),
  (⟨45020, 45029⟩, ⟨1047605, 1047613⟩),
  (⟨48233, 48242⟩, ⟨1047462, 1047470⟩),
  (⟨51447, 51456⟩, ⟨1047309, 1047317⟩),
  (⟨54660, 54669⟩, ⟨1047146, 1047154⟩),
  (⟨57872, 57881⟩, ⟨1046974, 1046982⟩),
  (⟨61084, 61093⟩, ⟨1046791, 1046799⟩),
  (⟨64295, 64304⟩, ⟨1046599, 1046607⟩),
  (⟨67506, 67515⟩, ⟨1046396, 1046404⟩),
  (⟨70716, 70725⟩, ⟨1046184, 1046192⟩),
  (⟨73925, 73934⟩, ⟨1045963, 1045971⟩),
  (⟨77134, 77143⟩, ⟨1045731, 1045739⟩),
  (⟨80342, 80351⟩, ⟨1045489, 1045497⟩),
  (⟨83549, 83558⟩, ⟨1045238, 1045246⟩),
  (⟨86755, 86764⟩, ⟨1044977, 1044985⟩),
  (⟨89961, 89970⟩, ⟨1044706, 1044714⟩),
  (⟨93165, 93174⟩, ⟨1044424, 1044432⟩),
  (⟨96369, 96378⟩, ⟨1044134, 1044142⟩),
  (⟨99572, 99581⟩, ⟨1043833, 1043841⟩),
  (⟨102774, 102783⟩, ⟨1043523, 1043531⟩),
  (⟨105975, 105984⟩, ⟨1043202, 1043211⟩),
  (⟨109175, 109184⟩, ⟨1042873, 1042881⟩),
  (⟨112374, 112383⟩, ⟨1042532, 1042540⟩),
  (⟨115572, 115581⟩, ⟨1042183, 1042191⟩),
  (⟨118769, 118778⟩, ⟨1041824, 1041832⟩),
  (⟨121965, 121974⟩, ⟨1041455, 1041463⟩),
  (⟨125159, 125168⟩, ⟨1041075, 1041083⟩),
  (⟨128353, 128362⟩, ⟨1040686, 1040694⟩),
  (⟨131545, 131554⟩, ⟨1040287, 1040295⟩),
  (⟨134736, 134745⟩, ⟨1039879, 1039888⟩),
  (⟨137925, 137934⟩, ⟨1039461, 1039469⟩),
  (⟨141114, 141123⟩, ⟨1039033, 1039041⟩),
  (⟨144301, 144310⟩, ⟨1038594, 1038603⟩),
  (⟨147486, 147495⟩, ⟨1038147, 1038156⟩),
  (⟨150671, 150680⟩, ⟨1037689, 1037698⟩),
  (⟨153853, 153862⟩, ⟨1037223, 1037231⟩),
  (⟨157035, 157044⟩, ⟨1036746, 1036754⟩),
  (⟨160215, 160224⟩, ⟨1036259, 1036268⟩),
  (⟨163393, 163402⟩, ⟨1035763, 1035771⟩),
  (⟨166570, 166579⟩, ⟨1035257, 1035265⟩),
  (⟨169745, 169754⟩, ⟨1034741, 1034749⟩),
  (⟨172920, 172929⟩, ⟨1034215, 1034223⟩),
  (⟨176092, 176101⟩, ⟨1033680, 1033688⟩),
  (⟨179262, 179271⟩, ⟨1033135, 1033143⟩),
  (⟨182431, 182440⟩, ⟨1032579, 1032587⟩),
  (⟨185598, 185607⟩, ⟨1032015, 1032023⟩),
  (⟨188763, 188772⟩, ⟨1031440, 1031449⟩),
  (⟨191926, 191935⟩, ⟨1030857, 1030865⟩),
  (⟨195089, 195098⟩, ⟨1030263, 1030271⟩),
  (⟨198249, 198258⟩, ⟨1029660, 1029668⟩),
  (⟨201407, 201416⟩, ⟨1029046, 1029054⟩),
  (⟨204563, 204572⟩, ⟨1028423, 1028432⟩),
  (⟨207717, 207726⟩, ⟨1027792, 1027800⟩),
  (⟨210869, 210878⟩, ⟨1027149, 1027158⟩),
  (⟨214020, 214029⟩, ⟨1026497, 1026506⟩),
  (⟨217168, 217177⟩, ⟨1025836, 1025844⟩),
  (⟨220314, 220323⟩, ⟨1025165, 1025173⟩),
  (⟨223457, 223467⟩, ⟨1024484, 1024492⟩),
  (⟨226600, 226609⟩, ⟨1023794, 1023802⟩),
  (⟨229740, 229749⟩, ⟨1023094, 1023103⟩),
  (⟨232877, 232886⟩, ⟨1022384, 1022392⟩),
  (⟨236013, 236023⟩, ⟨1021665, 1021674⟩),
  (⟨239146, 239155⟩, ⟨1020936, 1020944⟩),
  (⟨242278, 242287⟩, ⟨1020198, 1020206⟩),
  (⟨245407, 245416⟩, ⟨1019450, 1019458⟩),
  (⟨248533, 248542⟩, ⟨1018692, 1018700⟩),
  (⟨251657, 251666⟩, ⟨1017924, 1017932⟩),
  (⟨254779, 254788⟩, ⟨1017148, 1017156⟩),
  (⟨257899, 257908⟩, ⟨1016361, 1016369⟩),
  (⟨261015, 261024⟩, ⟨1015566, 1015574⟩),
  (⟨264130, 264139⟩, ⟨1014759, 1014768⟩),
  (⟨267241, 267250⟩, ⟨1013944, 1013953⟩),
  (⟨270351, 270360⟩, ⟨1013120, 1013129⟩),
  (⟨273459, 273468⟩, ⟨1012285, 1012294⟩),
  (⟨276562, 276571⟩, ⟨1011442, 1011450⟩),
  (⟨279664, 279673⟩, ⟨1010589, 1010597⟩),
  (⟨282764, 282773⟩, ⟨1009726, 1009734⟩),
  (⟨285860, 285870⟩, ⟨1008853, 1008862⟩),
  (⟨288953, 288963⟩, ⟨1007972, 1007980⟩),
  (⟨292045, 292054⟩, ⟨1007081, 1007089⟩),
  (⟨295133, 295142⟩, ⟨1006180, 1006188⟩),
  (⟨298218, 298228⟩, ⟨1005270, 1005279⟩),
  (⟨301301, 301311⟩, ⟨1004351, 1004359⟩),
  (⟨304381, 304391⟩, ⟨1003421, 1003430⟩),
  (⟨307458, 307468⟩, ⟨1002482, 1002490⟩),
  (⟨310532, 310542⟩, ⟨1001534, 1001543⟩),
  (⟨313603, 313613⟩, ⟨1000576, 1000585⟩),
  (⟨316671, 316681⟩, ⟨999610, 999619⟩),
  (⟨319736, 319746⟩, ⟨998633, 998642⟩),
  (⟨322799, 322809⟩, ⟨997648, 997656⟩),
  (⟨325858, 325868⟩, ⟨996653, 996662⟩),
  (⟨328914, 328924⟩, ⟨995648, 995657⟩),
  (⟨331967, 331978⟩, ⟨994635, 994644⟩),
  (⟨335017, 335027⟩, ⟨993612, 993620⟩),
  (⟨338064, 338074⟩, ⟨992580, 992588⟩),
  (⟨341107, 341117⟩, ⟨991538, 991546⟩),
  (⟨344148, 344158⟩, ⟨990486, 990494⟩),
  (⟨347185, 347196⟩, ⟨989425, 989434⟩),
  (⟨350220, 350230⟩, ⟨988355, 988364⟩),
  (⟨353249, 353259⟩, ⟨987277, 987286⟩),
  (⟨356277, 356287⟩, ⟨986189, 986197⟩),
  (⟨359301, 359310⟩, ⟨985091, 985099⟩),
  (⟨362321, 362330⟩, ⟨983984, 983992⟩),
  (⟨365338, 365347⟩, ⟨982868, 982876⟩),
  (⟨368353, 368362⟩, ⟨981742, 981750⟩),
  (⟨371363, 371372⟩, ⟨980607, 980616⟩),
  (⟨374369, 374378⟩, ⟨979464, 979472⟩),
  (⟨377373, 377382⟩, ⟨978310, 978319⟩),
  (⟨380372, 380381⟩, ⟨977148, 977156⟩),
  (⟨383369, 383378⟩, ⟨975976, 975984⟩),
  (⟨386360, 386370⟩, ⟨974795, 974803⟩),
  (⟨389349, 389359⟩, ⟨973606, 973614⟩),
  (⟨392335, 392344⟩, ⟨972406, 972415⟩),
  (⟨395316, 395325⟩, ⟨971199, 971207⟩),
  (⟨398294, 398303⟩, ⟨969980, 969988⟩),
  (⟨401268, 401277⟩, ⟨968755, 968763⟩),
  (⟨404238, 404247⟩, ⟨967518, 967527⟩),
  (⟨407205, 407214⟩, ⟨966274, 966283⟩),
  (⟨410167, 410176⟩, ⟨965019, 965028⟩),
  (⟨413126, 413136⟩, ⟨963757, 963766⟩),
  (⟨416081, 416090⟩, ⟨962486, 962494⟩),
  (⟨419032, 419041⟩, ⟨961203, 961212⟩),
  (⟨421979, 421988⟩, ⟨959914, 959922⟩),
  (⟨424922, 424931⟩, ⟨958615, 958624⟩),
  (⟨427861, 427870⟩, ⟨957306, 957315⟩),
  (⟨430796, 430805⟩, ⟨955989, 955997⟩),
  (⟨433727, 433736⟩, ⟨954663, 954671⟩),
  (⟨436654, 436663⟩, ⟨953327, 953336⟩),
  (⟨439577, 439586⟩, ⟨951984, 951992⟩),
  (⟨442496, 442505⟩, ⟨950631, 950639⟩),
  (⟨445410, 445419⟩, ⟨949269, 949277⟩),
  (⟨448320, 448330⟩, ⟨947898, 947907⟩),
  (⟨451226, 451235⟩, ⟨946518, 946527⟩),
  (⟨454128, 454137⟩, ⟨945129, 945138⟩),
  (⟨457026, 457035⟩, ⟨943731, 943740⟩),
  (⟨459918, 459928⟩, ⟨942325, 942334⟩),
  (⟨462808, 462817⟩, ⟨940909, 940917⟩),
  (⟨465692, 465701⟩, ⟨939485, 939494⟩),
  (⟨468572, 468581⟩, ⟨938052, 938060⟩),
  (⟨471448, 471457⟩, ⟨936611, 936619⟩),
  (⟨474319, 474328⟩, ⟨935160, 935168⟩),
  (⟨477185, 477194⟩, ⟨933700, 933708⟩),
  (⟨480048, 480057⟩, ⟨932232, 932240⟩),
  (⟨482905, 482915⟩, ⟨930754, 930762⟩),
  (⟨485759, 485768⟩, ⟨929267, 929276⟩),
  (⟨488607, 488616⟩, ⟨927774, 927782⟩),
  (⟨491452, 491461⟩, ⟨926270, 926278⟩),
  (⟨494292, 494301⟩, ⟨924757, 924766⟩),
  (⟨497126, 497135⟩, ⟨923236, 923245⟩),
  (⟨499956, 499966⟩, ⟨921707, 921716⟩),
  (⟨502782, 502791⟩, ⟨920169, 920178⟩),
  (⟨505602, 505611⟩, ⟨918623, 918631⟩),
  (⟨508418, 508428⟩, ⟨917066, 917075⟩),
  (⟨511230, 511239⟩, ⟨915503, 915511⟩),
  (⟨514036, 514045⟩, ⟨913930, 913938⟩),
  (⟨516836, 516845⟩, ⟨912348, 912357⟩),
  (⟨519633, 519643⟩, ⟨910758, 910767⟩),
  (⟨522425, 522435⟩, ⟨909159, 909168⟩),
  (⟨525212, 525222⟩, ⟨907553, 907561⟩),
  (⟨527994, 528003⟩, ⟨905937, 905946⟩),
  (⟨530771, 530781⟩, ⟨904313, 904322⟩),
  (⟨533543, 533552⟩, ⟨902680, 902690⟩),
  (⟨536310, 536319⟩, ⟨901040, 901048⟩),
  (⟨539072, 539082⟩, ⟨899389, 899398⟩),
  (⟨541829, 541838⟩, ⟨897732, 897740⟩),
  (⟨544580, 544589⟩, ⟨896065, 896073⟩),
  (⟨547326, 547336⟩, ⟨894390, 894399⟩),
  (⟨550068, 550077⟩, ⟨892707, 892715⟩),
  (⟨552804, 552814⟩, ⟨891015, 891024⟩),
  (⟨555536, 555545⟩, ⟨889314, 889322⟩),
  (⟨558261, 558271⟩, ⟨887607, 887615⟩),
  (⟨560982, 560991⟩, ⟨885888, 885897⟩),
  (⟨563697, 563706⟩, ⟨884164, 884172⟩),
  (⟨566406, 566415⟩, ⟨882430, 882438⟩),
  (⟨569111, 569121⟩, ⟨880689, 880698⟩),
  (⟨571809, 571820⟩, ⟨878938, 878948⟩),
  (⟨574503, 574514⟩, ⟨877179, 877189⟩),
  (⟨577193, 577203⟩, ⟨875413, 875422⟩),
  (⟨579875, 579886⟩, ⟨873639, 873648⟩),
  (⟨582552, 582563⟩, ⟨871856, 871865⟩),
  (⟨585224, 585236⟩, ⟨870064, 870073⟩),
  (⟨587891, 587902⟩, ⟨868264, 868273⟩),
  (⟨590552, 590563⟩, ⟨866456, 866465⟩),
  (⟨593208, 593218⟩, ⟨864641, 864650⟩),
  (⟨595857, 595868⟩, ⟨862816, 862825⟩),
  (⟨598502, 598512⟩, ⟨860984, 860993⟩),
  (⟨601141, 601152⟩, ⟨859144, 859153⟩),
  (⟨603774, 603785⟩, ⟨857296, 857305⟩),
  (⟨606401, 606411⟩, ⟨855438, 855447⟩),
  (⟨609022, 609033⟩, ⟨853574, 853584⟩),
  (⟨611638, 611649⟩, ⟨851703, 851712⟩),
  (⟨614249, 614260⟩, ⟨849821, 849830⟩),
  (⟨616852, 616863⟩, ⟨847932, 847942⟩),
  (⟨619452, 619462⟩, ⟨846037, 846046⟩),
  (⟨622044, 622055⟩, ⟨844132, 844141⟩),
  (⟨624631, 624642⟩, ⟨842219, 842229⟩),
  (⟨627212, 627223⟩, ⟨840299, 840308⟩),
  (⟨629787, 629797⟩, ⟨838370, 838379⟩),
  (⟨632357, 632367⟩, ⟨836435, 836444⟩),
  (⟨634920, 634930⟩, ⟨834490, 834499⟩),
  (⟨637477, 637488⟩, ⟨832539, 832548⟩),
  (⟨640028, 640038⟩, ⟨830579, 830588⟩),
  (⟨642573, 642584⟩, ⟨828612, 828621⟩),
  (⟨645112, 645123⟩, ⟨826636, 826645⟩),
  (⟨647645, 647655⟩, ⟨824654, 824663⟩),
  (⟨650172, 650183⟩, ⟨822662, 822673⟩),
  (⟨652694, 652704⟩, ⟨820665, 820674⟩),
  (⟨655207, 655219⟩, ⟨818658, 818668⟩),
  (⟨657717, 657727⟩, ⟨816644, 816653⟩),
  (⟨660218, 660229⟩, ⟨814622, 814631⟩),
  (⟨662715, 662725⟩, ⟨812593, 812602⟩),
  (⟨665204, 665215⟩, ⟨810555, 810566⟩),
  (⟨667688, 667699⟩, ⟨808511, 808521⟩),
  (⟨670165, 670176⟩, ⟨806459, 806468⟩),
  (⟨672637, 672647⟩, ⟨804398, 804408⟩),
  (⟨675101, 675111⟩, ⟨802332, 802340⟩),
  (⟨677560, 677569⟩, ⟨800256, 800265⟩),
  (⟨680011, 680021⟩, ⟨798174, 798183⟩),
  (⟨682458, 682468⟩, ⟨796084, 796093⟩),
  (⟨684897, 684906⟩, ⟨793987, 793995⟩),
  (⟨687329, 687339⟩, ⟨791881, 791891⟩),
  (⟨689756, 689765⟩, ⟨789769, 789778⟩),
  (⟨692175, 692185⟩, ⟨787649, 787658⟩),
  (⟨694589, 694598⟩, ⟨785522, 785531⟩),
  (⟨696995, 697004⟩, ⟨783387, 783396⟩),
  (⟨699395, 699404⟩, ⟨781246, 781255⟩),
  (⟨701790, 701799⟩, ⟨779097, 779105⟩),
  (⟨704176, 704186⟩, ⟨776939, 776948⟩),
  (⟨706556, 706565⟩, ⟨774776, 774785⟩),
  (⟨708931, 708940⟩, ⟨772605, 772613⟩),
  (⟨711297, 711307⟩, ⟨770425, 770434⟩),
  (⟨713658, 713667⟩, ⟨768239, 768248⟩),
  (⟨716011, 716020⟩, ⟨766047, 766056⟩),
  (⟨718357, 718366⟩, ⟨763846, 763855⟩),
  (⟨720698, 720708⟩, ⟨761638, 761648⟩),
  (⟨723032, 723041⟩, ⟨759423, 759432⟩),
  (⟨725358, 725367⟩, ⟨757203, 757211⟩),
  (⟨727677, 727687⟩, ⟨754973, 754982⟩),
  (⟨729990, 730000⟩, ⟨752738, 752747⟩),
  (⟨732296, 732305⟩, ⟨750494, 750502⟩),
  (⟨734594, 734604⟩, ⟨748244, 748252⟩),
  (⟨736887, 736896⟩, ⟨745986, 745995⟩),
  (⟨739172, 739181⟩, ⟨743723, 743732⟩),
  (⟨741451, 741460⟩, ⟨741451, 741460⟩)
]

def getPos (i : Nat) : FixedInterval × FixedInterval :=
  posTable[i]?.getD (FixedInterval.zero, FixedInterval.zero)

def tableOkAt (i : Nat) : Bool := decide (getPos i = posBase (16*(i:ℤ)))

def posCached (m : ℤ) : FixedInterval × FixedInterval :=
  if 0 ≤ m ∧ m ≤ 4096 ∧ m % 16 = 0 then getPos (m / 16).toNat else posBase m

theorem posCached_eq (correct : ∀ i < 257, tableOkAt i = true) (m : ℤ) :
    posCached m = posBase m := by
  unfold posCached
  split
  · rename_i hm
    have hn : ((m/16).toNat : ℤ) = m/16 := Int.toNat_of_nonneg (by omega)
    have ht : (m/16).toNat < 257 := by omega
    have hh : getPos (m/16).toNat = posBase (16*((m/16).toNat:ℤ)) := of_decide_eq_true (correct _ ht)
    rw [hh, hn, show 16*(m/16)=m by omega]
  · rfl

def baseCached (m : ℤ) : FixedInterval × FixedInterval :=
  if m < 0 then
    let v := posCached (-m)
    (v.1.neg,v.2)
  else posCached m

theorem baseCached_eq (correct : ∀ i < 257, tableOkAt i = true) (m : ℤ) :
    baseCached m = baseTrig m := by
  unfold baseCached baseTrig
  split <;> simp_all [posCached_eq correct, posBase]

def trigCached (n : ℤ) : FixedInterval × FixedInterval :=
  let k := (n+4096)/8192
  rotateTrig (k%4) (baseCached (n-8192*k))

theorem trigCached_eq (correct : ∀ i < 257, tableOkAt i = true) (n : ℤ) :
    trigCached n = trigI n := by simp [trigCached,baseCached_eq correct,trigI]

end DotErdos114
namespace DotErdos114

theorem angle_mono : Monotone angleR := by
  intro l r h
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) Real.pi_pos.le) (by norm_num)

theorem angle_add (l r : ℤ) : angleR (l+r) = angleR l + angleR r := by
  unfold angleR
  push_cast
  ring

theorem angle_sub (l r : ℤ) : angleR (l-r) = angleR l - angleR r := by
  unfold angleR
  push_cast
  ring

theorem angle_neg (l : ℤ) : angleR (-l) = -angleR l := by
  unfold angleR
  push_cast
  ring

theorem angle_zero : angleR 0 = 0 := by simp [angleR]

theorem angle_pi : angleR 16384 = Real.pi := by unfold angleR; norm_num <;> ring

def farDist (l r : ℤ) := max |l| |r|

def nearDist (l r : ℤ) := if 0 < l then l else if r < 0 then -r else 0

def cosBaseRange (l r : ℤ) : FixedInterval :=
  let lo := (trigI (farDist l r)).2.lo
  let d := nearDist l r
  let hi := if d = 0 then 1048576 else (trigI d).2.hi
  ⟨lo,hi⟩

theorem cosBaseRange_sound {l r : ℤ} {x : ℝ}
    (hl : -16384 ≤ l) (hr : r ≤ 16384)
    (hxl : angleR l ≤ x) (hxr : x ≤ angleR r) :
    (cosBaseRange l r).In (Real.cos x) := by
  have hlr : l ≤ r := by
    by_contra hn
    have h' : (r:ℝ) < (l:ℝ) := by exact_mod_cast lt_of_not_ge hn
    have hA : angleR r < angleR l :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h' Real.pi_pos) (by norm_num)
    exact (not_lt_of_ge (hxl.trans hxr)) hA
  have hfar₀ : 0 ≤ farDist l r := (abs_nonneg l).trans (le_max_left _ _)
  have hfar₁ : farDist l r ≤ 16384 := by
    unfold farDist
    apply max_le
    · rw [abs_le]; omega
    · rw [abs_le]; omega
  have xfar : |x| ≤ angleR (farDist l r) := by
    rw [abs_le]
    constructor
    · have hn : -farDist l r ≤ l := by unfold farDist; have := le_max_left |l| |r|; have := neg_le_abs l; omega
      have h := angle_mono hn
      rw [angle_neg] at h
      exact h.trans hxl
    · have hn : r ≤ farDist l r := (le_abs_self r).trans (le_max_right _ _)
      exact hxr.trans (angle_mono hn)
  have hnear₀ : 0 ≤ nearDist l r := by
    unfold nearDist
    split
    · omega
    · split <;> omega
  have xnear : angleR (nearDist l r) ≤ |x| := by
    unfold nearDist
    split
    · exact hxl.trans (le_abs_self x)
    · split
      · rw [angle_neg]
        exact (neg_le_neg hxr).trans (neg_le_abs x)
      · rw [angle_zero]
        exact abs_nonneg x
  have hfa₀ : 0 ≤ angleR (farDist l r) := by simpa only [angle_zero] using angle_mono hfar₀
  have hfa₁ : angleR (farDist l r) ≤ Real.pi := by simpa only [angle_pi] using angle_mono hfar₁
  have hna₀ : 0 ≤ angleR (nearDist l r) := by simpa only [angle_zero] using angle_mono hnear₀
  have hcosL := Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg x,xfar.trans hfa₁⟩ ⟨hfa₀,hfa₁⟩ xfar
  have hcosU := Real.strictAntiOn_cos.antitoneOn
    ⟨hna₀, xnear.trans (xfar.trans hfa₁)⟩ ⟨abs_nonneg x,xfar.trans hfa₁⟩ xnear
  rw [Real.cos_abs] at hcosL hcosU
  constructor
  · exact (trigI_sound (farDist l r)).2.1.trans hcosL
  · change Real.cos x ≤ ((if nearDist l r = 0 then 1048576 else (trigI (nearDist l r)).2.hi : ℤ) : ℝ)/1048576
    split
    · norm_num
      exact Real.cos_le_one x
    · exact hcosU.trans (trigI_sound (nearDist l r)).2.2

def cosRange (n d : ℤ) : FixedInterval :=
  let k := (n+8192)/16384
  let m := n-16384*k
  let v := cosBaseRange (m-d) (m+d)
  if k%2 = 0 then v else v.neg

theorem cosRange_sound {n d : ℤ} {x : ℝ} (hd : d ≤ 8192)
    (hl : angleR (n-d) ≤ x) (hr : x ≤ angleR (n+d)) :
    (cosRange n d).In (Real.cos x) := by
  let k := (n+8192)/16384
  let m := n-16384*k
  have hm : -8192 ≤ m ∧ m ≤ 8192 := by dsimp [m,k]; omega
  have ha : angleR (m-d) = angleR (n-d) - (k:ℝ)*Real.pi := by
    dsimp [m,angleR]
    push_cast
    ring
  have hb : angleR (m+d) = angleR (n+d) - (k:ℝ)*Real.pi := by
    dsimp [m,angleR]
    push_cast
    ring
  have h := cosBaseRange_sound (l:=m-d) (r:=m+d) (x:=x-(k:ℝ)*Real.pi)
    (by omega) (by omega) (by rwa [ha, sub_le_sub_iff_right]) (by rwa [hb, sub_le_sub_iff_right])
  have he : Real.cos x = (-1:ℝ)^k * Real.cos (x-(k:ℝ)*Real.pi) := by
    conv_lhs => rw [show x=(x-(k:ℝ)*Real.pi)+(k:ℝ)*Real.pi by ring]
    rw [Real.cos_add_int_mul_pi]
  change (if k%2=0 then cosBaseRange (m-d) (m+d) else (cosBaseRange (m-d) (m+d)).neg).In (Real.cos x)
  rw [he]
  split
  · rename_i hp
    rw [Even.neg_one_zpow (Int.even_iff.mpr hp),one_mul]
    exact h
  · rename_i hp
    have ho : Odd k := by rw [Int.odd_iff]; omega
    rw [Odd.neg_one_zpow ho,neg_one_mul]
    exact FixedInterval.in_neg h

def sinRange (n d : ℤ) : FixedInterval := cosRange (n-8192) d

theorem sinRange_sound {n d : ℤ} {x : ℝ} (hd : d ≤ 8192)
    (hl : angleR (n-d) ≤ x) (hr : x ≤ angleR (n+d)) :
    (sinRange n d).In (Real.sin x) := by
  have hp : angleR 8192 = Real.pi/2 := by unfold angleR; norm_num; ring
  rw [← Real.cos_sub_pi_div_two, ← hp]
  apply cosRange_sound hd
  · rw [show n-8192-d=n-d-8192 by omega, angle_sub]
    exact sub_le_sub_right hl _
  · rw [show n-8192+d=n+d-8192 by omega, angle_sub]
    exact sub_le_sub_right hr _

end DotErdos114
namespace DotErdos114

def spanFactor (b : H4Box) : FixedInterval :=
  ⟨(rationalI (b.f-b.df) 65536).lo,(rationalI (b.f+b.df) 65536).hi⟩

def boxDirectI (b : H4Box) (i : ℕ) : Five FixedInterval :=
  let t := colIndex i
  let u := sinRange (5*t+b.a) b.da
  let uc := cosRange (5*t+b.a) b.da
  let w := sinRange (2*t+b.a+b.b) (b.da+b.db)
  let r := sinRange (3*t+b.a) b.da
  let v := trigI (2*t)
  centerCoeffI u uc w r v.1 v.2 (spanFactor b)

theorem spanFactor_sound (b : H4Box) {f : ℝ}
    (h : |f-(b.f : ℝ)/65536| ≤ (b.df : ℝ)/65536) :
    (spanFactor b).In f := by
  have hf := abs_le.mp h
  have hl : (((b.f-b.df : ℤ) : ℝ)/65536) ≤ f := by push_cast; linarith only [hf.1]
  have hr : f ≤ (((b.f+b.df : ℤ) : ℝ)/65536) := by push_cast; linarith only [hf.2]
  exact ⟨(rationalI_sound _ 65536 (by decide)).1.trans hl, hr.trans (rationalI_sound _ 65536 (by decide)).2⟩

theorem boxDirect_sound (b : H4Box) (i : ℕ) {α β f : ℝ}
    (ha : |α-angleR b.a| ≤ angleR b.da)
    (hb : |β-angleR b.b| ≤ angleR b.db)
    (hf : |f-(b.f : ℝ)/65536| ≤ (b.df : ℝ)/65536)
    (hA : b.da ≤ 8192) (hAB : b.da+b.db ≤ 8192) :
    let t := angleR (colIndex i)
    enclosesFive (boxDirectI b i) (centerCoeffsR f (Real.sin (5*t+α)) (Real.cos (5*t+α))
      (Real.sin (2*t+α+β)) (Real.sin (3*t+α)) (Real.sin (2*t)) (Real.cos (2*t))) := by
  dsimp
  let t := colIndex i
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have key (j : ℤ) :
      angleR (j*t+b.a-b.da) ≤ (j:ℝ)*angleR t+α ∧ (j:ℝ)*angleR t+α ≤ angleR (j*t+b.a+b.da) := by
    rw [angle_sub, angle_add, angle_add, angle_add]
    have hm : angleR (j*t) = (j:ℝ)*angleR t := by unfold angleR; push_cast; ring
    rw [hm]
    exact ⟨by linarith only [ha'.1],by linarith only [ha'.2]⟩
  have k5 := key 5
  have k3 := key 3
  have kr : angleR (2*t+b.a+b.b-(b.da+b.db)) ≤ 2*angleR t+α+β ∧
      2*angleR t+α+β ≤ angleR (2*t+b.a+b.b+(b.da+b.db)) := by
    simp only [angle_sub,angle_add]
    have hh : angleR (2*t) = 2*angleR t := by unfold angleR; push_cast; ring
    rw [hh]
    exact ⟨by linarith only [ha'.1,hb'.1],by linarith only [ha'.2,hb'.2]⟩
  have hh : angleR (2*t) = 2*angleR t := by unfold angleR; push_cast; ring
  have hv := trigI_sound (2*t)
  change (trigI (2*t)).1.In (Real.sin (angleR (2*t))) ∧ (trigI (2*t)).2.In (Real.cos (angleR (2*t))) at hv
  rw [hh] at hv
  have H := centerCoeffs_sound (spanFactor_sound b hf)
    (sinRange_sound hA (by exact k5.1) (by exact k5.2))
    (cosRange_sound hA (by exact k5.1) (by exact k5.2))
    (sinRange_sound hAB kr.1 kr.2)
    (sinRange_sound hA (by exact k3.1) (by exact k3.2)) hv.1 hv.2
  simpa [t,boxDirectI] using H

end DotErdos114
namespace DotErdos114

def zeroCoeffs : Five FixedInterval := (.zero,.zero,.zero,.zero,.zero)
def zeroReals : Five ℝ := (0,0,0,0,0)

theorem zeroCoeffs_sound : enclosesFive zeroCoeffs zeroReals :=
  ⟨FixedInterval.in_zero,FixedInterval.in_zero,FixedInterval.in_zero,FixedInterval.in_zero,FixedInterval.in_zero⟩

def directLower (b : H4Box) (i : ℕ) (neg : Bool) :=
  subLowerFive (orientI neg (boxDirectI b i)) zeroCoeffs

theorem directLower_sound (b : H4Box) (i : ℕ) (neg : Bool) {h α β f : ℝ}
    (hs : h = (if neg then -|h| else |h|))
    (ha : |α-angleR b.a| ≤ angleR b.da)
    (hb : |β-angleR b.b| ≤ angleR b.db)
    (hf : |f-(b.f : ℝ)/65536| ≤ (b.df : ℝ)/65536)
    (hA : b.da ≤ 8192) (hAB : b.da+b.db ≤ 8192)
    (hp : 0 < evalFive (scaleFive (directLower b i neg)) |h| - 4*|h|^6) :
    0 < evalAt h (angleR (colIndex i)) α β f := by
  have hl := subLowerFive_eval (orient_encloses neg (boxDirect_sound b i ha hb hf hA hAB))
    zeroCoeffs_sound (abs_nonneg h)
  rw [orient_eval neg _ hs] at hl
  have he : evalFive zeroReals |h| = 0 := by simp [evalFive,zeroReals]
  rw [he, sub_zero] at hl
  have hpow : |h|^6 = h^6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [hpow] at hp
  change evalFive (scaleFive (directLower b i neg)) |h| ≤ _ at hl
  have hm : 0 < evalFive (centerCoeffsR f (Real.sin (5*angleR (colIndex i)+α))
    (Real.cos (5*angleR (colIndex i)+α)) (Real.sin (2*angleR (colIndex i)+α+β))
    (Real.sin (3*angleR (colIndex i)+α)) (Real.sin (2*angleR (colIndex i)))
    (Real.cos (2*angleR (colIndex i)))) h - 4*h^6 := by linarith only [hl,hp]
  convert hm using 1
  unfold evalAt evalFive centerCoeffsR realValue
  dsimp
  ring

def directCheck (b : H4Box) (r : PosRun) : Bool :=
  decide (r.key < 512 ∧ r.low ≤ r.high ∧ r.high < 224) &&
    bernsteinAccept (directLower b r.col r.neg) (2*(r.low:ℤ)+1)
      (2*((r.high:ℤ)-(r.low:ℤ)))

def directVerify (b : H4Box) (rs : List PosRun) : Bool :=
  structurallyValid 0 rs && decide (25992 ≤ runCount rs) && rs.all (directCheck b)

end DotErdos114
namespace DotErdos114
theorem checkDirectRun_sound (box : H4Box) {r : PosRun} {n : ℕ} {α β f : ℝ}
    (hl : r.start ≤ n) (hh : n < r.stop) (hc : directCheck box r = true)
    (hA : box.da ≤ 8192) (hAB : box.da+box.db ≤ 8192)
    (ha : |α-angleR box.a| ≤ angleR box.da)
    (hb : |β-angleR box.b| ≤ angleR box.db)
    (hd : |f-(box.f : ℝ)/65536| ≤ (box.df : ℝ)/65536) :
    idxCol n < 256 ∧
    0 < evalAt (rowR (idxRow n)) (angleR (colIndex (idxCol n))) α β f := by
  simp only [directCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hk, hlow, hhigh⟩, hc⟩ := hc
  obtain ⟨hkey, hnl, hnh⟩ := idxWithin_run hl hh hhigh
  have hnabs : idxAbs n < 224 := Nat.mod_lt _ (by decide)
  have hj : idxCol n = r.col := by simp [idxCol, PosRun.col, hkey]
  have hpos : r.neg = false ↔ idxNeg n = 0 := by
    unfold PosRun.neg idxNeg
    rw [hkey]
    have hh : r.key%2 < 2 := Nat.mod_lt _ (by decide)
    cases hv : r.key%2 with
    | zero => simp
    | succ k => have : k = 0 := by omega
                simp [this]
  have hnabsR : (idxAbs n : ℝ) < 224 := by exact_mod_cast hnabs
  have hz : (2*(idxAbs n : ℝ)+1)/256 = |rowR (idxRow n)| := by
    rw [rowR_formula]
    unfold idxRow
    split
    · push_cast
      rw [abs_of_nonneg (by linarith)]
      ring
    · have hs : (223 - idxAbs n : ℕ) + idxAbs n = 223 := by omega
      have hs' : ((223 - idxAbs n : ℕ) : ℝ) + (idxAbs n : ℝ) = 223 := by exact_mod_cast hs
      rw [abs_of_nonpos (by linarith only [hs', show (0:ℝ) ≤ idxAbs n by positivity])]
      linarith only [hs']
  have hs : rowR (idxRow n) = if r.neg then -|rowR (idxRow n)| else |rowR (idxRow n)| := by
    rw [← hz]
    cases hbneg : r.neg
    · have hj := hpos.mp hbneg
      rw [idxRow, if_pos hj, rowR_formula]
      push_cast
      ring
    · have hj : idxNeg n ≠ 0 := by
        intro hh
        have := hpos.mpr hh
        simp_all
      rw [idxRow, if_neg hj, rowR_formula]
      have hs : (223 - idxAbs n : ℕ) + idxAbs n = 223 := by omega
      have hs' : ((223 - idxAbs n : ℕ) : ℝ) + (idxAbs n : ℝ) = 223 := by exact_mod_cast hs
      simp only [if_true]
      linarith only [hs']
  refine ⟨idxCol_lt hk hl hh hhigh, ?_⟩
  rw [hj]
  apply directLower_sound box r.col r.neg hs ha hb hd hA hAB
  have hl' : (r.low : ℝ) ≤ idxAbs n := by exact_mod_cast hnl
  have hh' : (idxAbs n : ℝ) ≤ r.high := by exact_mod_cast hnh
  exact bernsteinAccept_sound (by rw [← hz]; push_cast; linarith only [hl'])
    (by rw [← hz]; push_cast; linarith only [hh']) hc


theorem directVerify_sound (box : H4Box) (rs : List PosRun) {α β f : ℝ}
    (hv : directVerify box rs = true)
    (hA : box.da ≤ 8192) (hAB : box.da+box.db ≤ 8192)
    (ha : |α-angleR box.a| ≤ angleR box.da)
    (hb : |β-angleR box.b| ≤ angleR box.db)
    (hd : |f-(box.f : ℝ)/65536| ≤ (box.df : ℝ)/65536) :
    ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j, 0 < evalAt (rowR j) (angleR (colIndex i)) α β f) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  simp only [directVerify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  obtain ⟨⟨hs, hn⟩, hv⟩ := hv
  have hpoint (n : ℕ) (hn : n ∈ runSet rs) :
      idxCol n < 256 ∧ 0 < evalAt (rowR (idxRow n)) (angleR (colIndex (idxCol n))) α β f := by
    obtain ⟨r,hr,hl,hh⟩ := mem_runSet.mp hn
    exact checkDirectRun_sound box hl hh (hv r hr) hA hAB ha hb hd
  refine ⟨fun j => ((runSet rs).filter (fun n => idxRow n = j)).image idxCol, ?_, ?_, ?_⟩
  · intro j hj i hi
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hpoint n (Finset.mem_filter.mp hn).1).1
  · intro j hj i hi
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
    have h := hpoint n (Finset.mem_filter.mp hn).1
    simpa only [(Finset.mem_filter.mp hn).2] using h.2
  · rw [← idxRowFibers, runSet_card hs]
    exact hn


end DotErdos114
namespace DotErdos114
def anisoBox (Da Db Df i j k : Nat) : H4Box :=
  let da := (256 : ℤ)/(Da : ℤ)
  let db := (512 : ℤ)/(Db : ℤ)
  let df := (8192 : ℤ)/(Df : ℤ)
  ⟨6144+(2*(i:ℤ)+1)*da,7168+(2*(j:ℤ)+1)*db,81920+(2*(k:ℤ)+1)*df,da,db,df⟩
end DotErdos114

namespace DotErdos114
def smallBoxes : List H4Box := [
  anisoBox 2 2 2 0 0 0, anisoBox 2 2 2 0 0 1,
  anisoBox 2 2 2 0 1 0, anisoBox 2 2 2 0 1 1,
  anisoBox 2 2 2 1 0 0, anisoBox 2 2 2 1 1 0,
  anisoBox 4 2 2 2 0 1, anisoBox 4 2 2 3 0 1,
  anisoBox 4 2 2 2 1 1, anisoBox 4 2 2 3 1 1]

theorem smallBoxes_cover {x y z : ℝ} (hx₁ : 6144 ≤ x) (hx₂ : x ≤ 6656)
    (hy₁ : 7168 ≤ y) (hy₂ : y ≤ 8192) (hz₁ : 81920 ≤ z) (hz₂ : z ≤ 98304) :
    ∃ p ∈ smallBoxes, |x-(p.a:ℝ)| ≤ p.da ∧ |y-(p.b:ℝ)| ≤ p.db ∧
      |z-(p.f:ℝ)| ≤ p.df ∧ p.da ≤ 8192 ∧ p.da+p.db ≤ 8192 := by
  obtain ⟨i,hi,hix,hxi⟩ := exists_uniform_bin (d:=2) (by decide)
    (show (0:ℝ) ≤ 256 by norm_num) hx₁ (by norm_num; exact hx₂)
  obtain ⟨j,hj,hjy,hyj⟩ := exists_uniform_bin (d:=2) (by decide)
    (show (0:ℝ) ≤ 512 by norm_num) hy₁ (by norm_num; exact hy₂)
  obtain ⟨k,hk,hkz,hzk⟩ := exists_uniform_bin (d:=2) (by decide)
    (show (0:ℝ) ≤ 8192 by norm_num) hz₁ (by norm_num; exact hz₂)
  have hx := bin_midpoint hix hxi
  have hy := bin_midpoint hjy hyj
  have hz := bin_midpoint hkz hzk
  by_cases hij : i = 1 ∧ k = 1
  · obtain ⟨o,ho,ho₁,ho₂⟩ := bin_refine hix hxi
    have hx' := bin_midpoint ho₁ ho₂
    obtain ⟨rfl,rfl⟩ := hij
    refine ⟨anisoBox 4 2 2 (2*1+o) j 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · interval_cases o <;> interval_cases j <;> simp [smallBoxes]
    · interval_cases o <;> norm_num [anisoBox] at hx' ⊢ <;> exact hx'
    · interval_cases j <;> norm_num [anisoBox] at hy ⊢ <;> exact hy
    · norm_num [anisoBox] at hz ⊢; exact hz
    · norm_num [anisoBox]
    · norm_num [anisoBox]
  · refine ⟨anisoBox 2 2 2 i j k, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · interval_cases i <;> interval_cases j <;> interval_cases k <;> simp_all [smallBoxes]
    · interval_cases i <;> norm_num [anisoBox] at hx ⊢ <;> exact hx
    · interval_cases j <;> norm_num [anisoBox] at hy ⊢ <;> exact hy
    · interval_cases k <;> norm_num [anisoBox] at hz ⊢ <;> exact hz
    · norm_num [anisoBox]
    · norm_num [anisoBox]
end DotErdos114
namespace DotErdos114
theorem exact_H4_from_direct
    (hverify : ∀ b ∈ smallBoxes, ∃ rs, directVerify b rs = true) : H4 := by
  intro α ha β hb f hf
  have hp := Real.pi_pos
  obtain ⟨b, hmem, hx, hy, hz, hA, hAB⟩ := smallBoxes_cover
    (x:=α*16384/Real.pi) (y:=β*16384/Real.pi) (z:=f*65536)
    ((le_div_iff₀ hp).mpr (by linarith [ha.1]))
    ((div_le_iff₀ hp).mpr (by linarith [ha.2]))
    ((le_div_iff₀ hp).mpr (by linarith [hb.1]))
    ((div_le_iff₀ hp).mpr (by linarith [hb.2]))
    (by linarith [hf.1]) (by linarith [hf.2])
  obtain ⟨rs,hr⟩ := hverify b hmem
  have h := directVerify_sound b rs hr hA hAB
    (angle_displacement hx) (angle_displacement hy) (factor_displacement hz)
  simpa only [evalAt, realValue, rowR_formula, angleR_col_formula] using h

end DotErdos114

namespace DotErdos114
def checkTableChunk (j : Nat) : Bool :=
  (List.range' (j*8) (min 8 (257-j*8))).all tableOkAt

set_option maxHeartbeats 0 in
theorem tableChunk_verified (j : Nat) (hj : j < 33) :
    checkTableChunk j = true := by
  interval_cases j <;> decide +kernel

theorem table_verified (i : Nat) (hi : i < 257) : tableOkAt i = true := by
  have hh := tableChunk_verified (i/8) (by omega)
  unfold checkTableChunk at hh
  apply List.all_eq_true.mp hh i
  simp only [List.mem_range'_1]
  omega

end DotErdos114

namespace DotErdos114
def cosBaseRangeCached (l r : ℤ) : FixedInterval :=
  let lo := (trigCached (farDist l r)).2.lo
  let d := nearDist l r
  let hi := if d = 0 then 1048576 else (trigCached d).2.hi
  ⟨lo,hi⟩

def cosRangeCached (n d : ℤ) : FixedInterval :=
  let k := (n+8192)/16384
  let m := n-16384*k
  let v := cosBaseRangeCached (m-d) (m+d)
  if k%2 = 0 then v else v.neg

def sinRangeCached (n d : ℤ) : FixedInterval := cosRangeCached (n-8192) d

def boxDirectICached (b : H4Box) (i : ℕ) : Five FixedInterval :=
  let t := colIndex i
  let u := sinRangeCached (5*t+b.a) b.da
  let uc := cosRangeCached (5*t+b.a) b.da
  let w := sinRangeCached (2*t+b.a+b.b) (b.da+b.db)
  let r := sinRangeCached (3*t+b.a) b.da
  let v := trigCached (2*t)
  centerCoeffI u uc w r v.1 v.2 (spanFactor b)

def directLowerCached (b : H4Box) (i : ℕ) (neg : Bool) :=
  subLowerFive (orientI neg (boxDirectICached b i)) zeroCoeffs

def directCheckCached (b : H4Box) (r : PosRun) : Bool :=
  decide (r.key < 512 ∧ r.low ≤ r.high ∧ r.high < 224) &&
    bernsteinAccept (directLowerCached b r.col r.neg) (2*(r.low:ℤ)+1)
      (2*((r.high:ℤ)-(r.low:ℤ)))



theorem directCheckCached_eq (b : H4Box) (r : PosRun) :
    directCheckCached b r = directCheck b r := by
  simp only [directCheckCached, directCheck, directLowerCached, directLower, boxDirectICached,
    boxDirectI, sinRangeCached, sinRange, cosRangeCached, cosRange, cosBaseRangeCached,
    cosBaseRange, trigCached_eq table_verified]

end DotErdos114
namespace DotErdos114

def h3Box (Da Db Df i j k : Nat) : H4Box :=
  let da := (256 : ℤ) / (Da : ℤ)
  let db := (512 : ℤ) / (Db : ℤ)
  let df := (24576 : ℤ) / (Df : ℤ)
  ⟨6144+(2*(i:ℤ)+1)*da,7168+(2*(j:ℤ)+1)*db,32768+(2*(k:ℤ)+1)*df,da,db,df⟩
def h3Boxes : List H4Box := [h3Box 1 1 4 0 0 0, h3Box 1 1 4 0 0 1, h3Box 2 1 4 0 0 2, h3Box 2 2 4 0 0 3, h3Box 2 2 4 0 1 3, h3Box 2 1 4 1 0 2, h3Box 2 2 4 1 0 3, h3Box 2 2 4 1 1 3]
theorem h3Boxes_cover {x y z : ℝ} (hx₁ : 6144 ≤ x) (hx₂ : x ≤ 6656)
    (hy₁ : 7168 ≤ y) (hy₂ : y ≤ 8192) (hz₁ : 32768 ≤ z) (hz₂ : z ≤ 81920) :
    ∃ p ∈ h3Boxes, |x-(p.a:ℝ)| ≤ p.da ∧ |y-(p.b:ℝ)| ≤ p.db ∧
      |z-(p.f:ℝ)| ≤ p.df ∧ p.da ≤ 8192 ∧ p.da+p.db ≤ 8192 := by
  by_cases hz57344 : z ≤ 57344
  · by_cases hz45056 : z ≤ 45056
    · refine ⟨h3Box 1 1 4 0 0 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [h3Boxes]
      · (norm_num [h3Box, abs_le]; constructor <;> linarith)
      · (norm_num [h3Box, abs_le]; constructor <;> linarith)
      · (norm_num [h3Box, abs_le]; constructor <;> linarith)
      · norm_num [h3Box]
      · norm_num [h3Box]
    · refine ⟨h3Box 1 1 4 0 0 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [h3Boxes]
      · (norm_num [h3Box, abs_le]; constructor <;> linarith)
      · (norm_num [h3Box, abs_le]; constructor <;> linarith)
      · (norm_num [h3Box, abs_le]; constructor <;> linarith)
      · norm_num [h3Box]
      · norm_num [h3Box]
  · by_cases hx6400 : x ≤ 6400
    · by_cases hz69632 : z ≤ 69632
      · refine ⟨h3Box 2 1 4 0 0 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h3Boxes]
        · (norm_num [h3Box, abs_le]; constructor <;> linarith)
        · (norm_num [h3Box, abs_le]; constructor <;> linarith)
        · (norm_num [h3Box, abs_le]; constructor <;> linarith)
        · norm_num [h3Box]
        · norm_num [h3Box]
      · by_cases hy7680 : y ≤ 7680
        · refine ⟨h3Box 2 2 4 0 0 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [h3Boxes]
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · norm_num [h3Box]
          · norm_num [h3Box]
        · refine ⟨h3Box 2 2 4 0 1 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [h3Boxes]
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · norm_num [h3Box]
          · norm_num [h3Box]
    · by_cases hz69632 : z ≤ 69632
      · refine ⟨h3Box 2 1 4 1 0 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h3Boxes]
        · (norm_num [h3Box, abs_le]; constructor <;> linarith)
        · (norm_num [h3Box, abs_le]; constructor <;> linarith)
        · (norm_num [h3Box, abs_le]; constructor <;> linarith)
        · norm_num [h3Box]
        · norm_num [h3Box]
      · by_cases hy7680 : y ≤ 7680
        · refine ⟨h3Box 2 2 4 1 0 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [h3Boxes]
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · norm_num [h3Box]
          · norm_num [h3Box]
        · refine ⟨h3Box 2 2 4 1 1 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [h3Boxes]
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · (norm_num [h3Box, abs_le]; constructor <;> linarith)
          · norm_num [h3Box]
          · norm_num [h3Box]
open Set
def H3Local : Prop :=
  ∀ α ∈ Icc ((192:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((224:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((32768:ℝ)/65536) ((81920:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

end DotErdos114

namespace DotErdos114


theorem exact_H3_from_direct
    (hverify : ∀ b ∈ h3Boxes, ∃ rs, directVerify b rs = true) : H3Local := by
  intro α ha β hb f hf
  have hp := Real.pi_pos
  obtain ⟨b, hmem, hx, hy, hz, hA, hAB⟩ := h3Boxes_cover
    (x:=α*16384/Real.pi) (y:=β*16384/Real.pi) (z:=f*65536)
    ((le_div_iff₀ hp).mpr (by linarith [ha.1]))
    ((div_le_iff₀ hp).mpr (by linarith [ha.2]))
    ((le_div_iff₀ hp).mpr (by linarith [hb.1]))
    ((div_le_iff₀ hp).mpr (by linarith [hb.2]))
    (by linarith [hf.1]) (by linarith [hf.2])
  obtain ⟨rs,hr⟩ := hverify b hmem
  have h := directVerify_sound b rs hr hA hAB
    (angle_displacement hx) (angle_displacement hy) (factor_displacement hz)
  simpa only [evalAt, realValue, rowR_formula, angleR_col_formula] using h



def h3CertifiedBox0 : H4Box := h3Box 1 1 4 0 0 0
def h3Chunk0_0 : List PosRun := [⟨0,0,78⟩,⟨1,0,43⟩,⟨2,0,71⟩,⟨3,0,40⟩,⟨4,0,63⟩,⟨5,0,37⟩,⟨6,0,55⟩,⟨7,0,34⟩,⟨8,0,47⟩,⟨9,0,30⟩,⟨10,0,40⟩,⟨11,0,26⟩,⟨12,0,35⟩,⟨14,0,30⟩,⟨16,0,27⟩,⟨58,47,83⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_0_ok : h3Chunk0_0.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_1 : List PosRun := [⟨60,36,89⟩,⟨62,26,94⟩,⟨64,17,97⟩,⟨66,13,100⟩,⟨68,6,102⟩,⟨70,0,104⟩,⟨72,0,106⟩,⟨74,0,107⟩,⟨76,0,108⟩,⟨78,0,109⟩,⟨80,0,110⟩,⟨82,0,111⟩,⟨84,0,112⟩,⟨86,0,112⟩,⟨88,0,112⟩,⟨90,0,113⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_1_ok : h3Chunk0_1.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_2 : List PosRun := [⟨92,0,113⟩,⟨94,0,113⟩,⟨95,0,28⟩,⟨96,0,113⟩,⟨97,0,30⟩,⟨98,0,112⟩,⟨99,0,33⟩,⟨100,0,112⟩,⟨101,0,36⟩,⟨102,0,111⟩,⟨103,0,39⟩,⟨104,0,110⟩,⟨105,0,42⟩,⟨106,0,110⟩,⟨107,0,45⟩,⟨108,0,109⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_2_ok : h3Chunk0_2.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_3 : List PosRun := [⟨109,0,48⟩,⟨110,0,108⟩,⟨111,0,51⟩,⟨112,0,106⟩,⟨113,0,54⟩,⟨114,0,104⟩,⟨115,0,57⟩,⟨116,0,102⟩,⟨117,0,59⟩,⟨118,0,100⟩,⟨119,0,62⟩,⟨120,0,98⟩,⟨121,0,64⟩,⟨122,0,96⟩,⟨123,0,66⟩,⟨124,0,93⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_3_ok : h3Chunk0_3.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_4 : List PosRun := [⟨125,0,68⟩,⟨126,0,91⟩,⟨127,0,71⟩,⟨128,0,88⟩,⟨129,0,73⟩,⟨130,0,86⟩,⟨131,0,76⟩,⟨132,0,83⟩,⟨133,0,79⟩,⟨134,0,80⟩,⟨135,0,82⟩,⟨136,0,76⟩,⟨137,0,85⟩,⟨138,0,73⟩,⟨139,0,88⟩,⟨140,0,70⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_4_ok : h3Chunk0_4.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_5 : List PosRun := [⟨141,0,91⟩,⟨142,0,66⟩,⟨143,0,93⟩,⟨144,0,62⟩,⟨145,0,96⟩,⟨146,0,58⟩,⟨147,0,49⟩,⟨147,50,98⟩,⟨148,0,54⟩,⟨149,0,50⟩,⟨149,51,101⟩,⟨150,0,49⟩,⟨151,0,51⟩,⟨151,52,103⟩,⟨152,0,44⟩,⟨153,53,104⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_5_ok : h3Chunk0_5.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_6 : List PosRun := [⟨154,0,39⟩,⟨155,32,106⟩,⟨156,0,33⟩,⟨157,34,107⟩,⟨159,34,108⟩,⟨161,31,109⟩,⟨163,26,110⟩,⟨165,22,110⟩,⟨167,14,110⟩,⟨169,2,109⟩,⟨171,0,109⟩,⟨173,0,108⟩,⟨175,0,107⟩,⟨177,0,106⟩,⟨179,0,105⟩,⟨181,0,104⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_6_ok : h3Chunk0_6.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_7 : List PosRun := [⟨183,0,103⟩,⟨184,0,29⟩,⟨185,0,101⟩,⟨186,0,31⟩,⟨187,0,100⟩,⟨188,0,34⟩,⟨189,0,99⟩,⟨190,0,36⟩,⟨191,0,97⟩,⟨192,0,39⟩,⟨193,0,96⟩,⟨194,0,41⟩,⟨195,0,95⟩,⟨196,0,43⟩,⟨197,0,93⟩,⟨198,0,44⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_7_ok : h3Chunk0_7.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_8 : List PosRun := [⟨199,0,91⟩,⟨200,0,46⟩,⟨201,0,90⟩,⟨202,0,48⟩,⟨203,0,88⟩,⟨204,0,49⟩,⟨205,0,86⟩,⟨206,0,50⟩,⟨207,0,84⟩,⟨208,0,52⟩,⟨209,0,82⟩,⟨210,0,53⟩,⟨211,0,81⟩,⟨212,0,54⟩,⟨213,0,78⟩,⟨214,0,55⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_8_ok : h3Chunk0_8.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_9 : List PosRun := [⟨215,0,76⟩,⟨216,0,55⟩,⟨217,0,74⟩,⟨218,0,56⟩,⟨219,0,71⟩,⟨220,0,56⟩,⟨221,0,68⟩,⟨222,0,55⟩,⟨223,0,65⟩,⟨224,0,55⟩,⟨225,0,63⟩,⟨226,0,55⟩,⟨227,0,60⟩,⟨228,0,54⟩,⟨229,0,57⟩,⟨230,0,54⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_9_ok : h3Chunk0_9.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_10 : List PosRun := [⟨231,0,54⟩,⟨232,0,53⟩,⟨233,0,51⟩,⟨234,0,52⟩,⟨235,0,48⟩,⟨236,0,51⟩,⟨237,0,45⟩,⟨238,0,50⟩,⟨239,0,42⟩,⟨240,0,49⟩,⟨241,0,38⟩,⟨242,0,48⟩,⟨243,0,35⟩,⟨244,0,46⟩,⟨245,0,32⟩,⟨246,0,45⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_10_ok : h3Chunk0_10.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_11 : List PosRun := [⟨247,0,29⟩,⟨248,0,44⟩,⟨250,0,42⟩,⟨252,0,41⟩,⟨254,0,40⟩,⟨256,0,37⟩,⟨258,0,35⟩,⟨260,0,32⟩,⟨262,0,29⟩,⟨314,0,33⟩,⟨316,0,39⟩,⟨318,0,44⟩,⟨320,0,48⟩,⟨322,0,52⟩,⟨324,0,55⟩,⟨326,0,58⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_11_ok : h3Chunk0_11.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_12 : List PosRun := [⟨328,0,61⟩,⟨330,0,64⟩,⟨332,0,67⟩,⟨334,0,70⟩,⟨336,0,72⟩,⟨338,0,75⟩,⟨340,0,77⟩,⟨342,0,79⟩,⟨344,0,82⟩,⟨346,0,84⟩,⟨348,0,86⟩,⟨350,0,88⟩,⟨352,0,90⟩,⟨354,0,92⟩,⟨356,0,94⟩,⟨358,0,96⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_12_ok : h3Chunk0_12.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_13 : List PosRun := [⟨360,0,98⟩,⟨362,2,99⟩,⟨364,10,101⟩,⟨366,17,103⟩,⟨368,24,104⟩,⟨370,30,104⟩,⟨372,36,104⟩,⟨374,41,104⟩,⟨376,44,104⟩,⟨377,0,29⟩,⟨378,46,103⟩,⟨379,0,35⟩,⟨380,47,103⟩,⟨381,0,41⟩,⟨382,46,103⟩,⟨383,0,46⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_13_ok : h3Chunk0_13.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_14 : List PosRun := [⟨384,0,31⟩,⟨384,42,102⟩,⟨385,0,51⟩,⟨386,0,50⟩,⟨386,51,101⟩,⟨387,0,56⟩,⟨388,0,50⟩,⟨388,51,100⟩,⟨389,0,61⟩,⟨390,0,49⟩,⟨390,50,99⟩,⟨391,0,65⟩,⟨392,0,98⟩,⟨393,0,70⟩,⟨394,0,97⟩,⟨395,0,74⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_14_ok : h3Chunk0_14.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_15 : List PosRun := [⟨396,0,96⟩,⟨397,0,78⟩,⟨398,0,94⟩,⟨399,0,82⟩,⟨400,0,93⟩,⟨401,0,86⟩,⟨402,0,92⟩,⟨403,0,89⟩,⟨404,0,92⟩,⟨405,0,93⟩,⟨406,0,91⟩,⟨407,0,96⟩,⟨408,0,90⟩,⟨409,0,100⟩,⟨410,0,89⟩,⟨411,0,103⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_15_ok : h3Chunk0_15.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_16 : List PosRun := [⟨412,0,88⟩,⟨413,0,106⟩,⟨414,0,87⟩,⟨415,0,109⟩,⟨416,0,86⟩,⟨417,0,111⟩,⟨418,0,85⟩,⟨419,0,114⟩,⟨420,0,83⟩,⟨421,0,116⟩,⟨422,0,80⟩,⟨423,0,118⟩,⟨424,0,78⟩,⟨425,0,120⟩,⟨426,0,75⟩,⟨427,0,122⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_16_ok : h3Chunk0_16.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_17 : List PosRun := [⟨428,0,72⟩,⟨429,0,124⟩,⟨430,0,69⟩,⟨431,0,125⟩,⟨432,0,66⟩,⟨433,0,127⟩,⟨434,0,63⟩,⟨435,0,128⟩,⟨436,0,60⟩,⟨437,0,129⟩,⟨438,0,57⟩,⟨439,0,130⟩,⟨440,0,53⟩,⟨441,0,132⟩,⟨442,0,50⟩,⟨443,0,132⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_17_ok : h3Chunk0_17.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_18 : List PosRun := [⟨444,0,47⟩,⟨445,0,133⟩,⟨446,0,43⟩,⟨447,0,134⟩,⟨448,0,40⟩,⟨449,0,135⟩,⟨450,0,37⟩,⟨451,0,135⟩,⟨452,0,33⟩,⟨453,0,135⟩,⟨454,0,29⟩,⟨455,0,136⟩,⟨457,0,136⟩,⟨459,0,136⟩,⟨461,0,136⟩,⟨463,0,136⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_18_ok : h3Chunk0_18.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_19 : List PosRun := [⟨465,0,135⟩,⟨467,0,135⟩,⟨469,0,134⟩,⟨471,13,133⟩,⟨473,19,132⟩,⟨475,22,131⟩,⟨477,23,129⟩,⟨479,21,128⟩,⟨481,0,31⟩,⟨481,32,63⟩,⟨481,64,126⟩,⟨482,0,28⟩,⟨483,0,31⟩,⟨483,32,62⟩,⟨483,63,124⟩,⟨484,0,31⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_19_ok : h3Chunk0_19.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_20 : List PosRun := [⟨485,0,61⟩,⟨485,62,122⟩,⟨486,0,34⟩,⟨487,0,60⟩,⟨487,61,120⟩,⟨488,0,37⟩,⟨489,0,58⟩,⟨489,59,117⟩,⟨490,0,39⟩,⟨491,0,115⟩,⟨492,0,40⟩,⟨493,0,112⟩,⟨494,0,42⟩,⟨495,0,110⟩,⟨496,0,43⟩,⟨497,0,107⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_20_ok : h3Chunk0_20.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Chunk0_21 : List PosRun := [⟨498,0,44⟩,⟨499,0,104⟩,⟨500,0,45⟩,⟨501,0,101⟩,⟨502,0,45⟩,⟨503,0,97⟩,⟨504,0,46⟩,⟨505,0,94⟩,⟨506,0,46⟩,⟨507,0,90⟩,⟨508,0,45⟩,⟨509,0,87⟩,⟨510,0,45⟩,⟨511,0,83⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk0_21_ok : h3Chunk0_21.all (directCheckCached h3CertifiedBox0) = true := by decide +kernel
def h3Certificate0 : List PosRun := ((((h3Chunk0_0 ++ h3Chunk0_1) ++ (h3Chunk0_2 ++ (h3Chunk0_3 ++ h3Chunk0_4))) ++ ((h3Chunk0_5 ++ (h3Chunk0_6 ++ h3Chunk0_7)) ++ (h3Chunk0_8 ++ (h3Chunk0_9 ++ h3Chunk0_10)))) ++ (((h3Chunk0_11 ++ h3Chunk0_12) ++ (h3Chunk0_13 ++ (h3Chunk0_14 ++ h3Chunk0_15))) ++ ((h3Chunk0_16 ++ (h3Chunk0_17 ++ h3Chunk0_18)) ++ (h3Chunk0_19 ++ (h3Chunk0_20 ++ h3Chunk0_21)))))

set_option maxHeartbeats 0 in
theorem h3Structure0 : (structurallyValid 0 h3Certificate0 && decide (25992 ≤ runCount h3Certificate0)) = true := by
  decide +kernel
theorem h3Verified0 : directVerify h3CertifiedBox0 h3Certificate0 = true := by
  have hc : h3Certificate0.all (directCheckCached h3CertifiedBox0) = true := by
    simp only [h3Certificate0,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h3Chunk0_0_ok,h3Chunk0_1_ok⟩,⟨h3Chunk0_2_ok,⟨h3Chunk0_3_ok,h3Chunk0_4_ok⟩⟩⟩,⟨⟨h3Chunk0_5_ok,⟨h3Chunk0_6_ok,h3Chunk0_7_ok⟩⟩,⟨h3Chunk0_8_ok,⟨h3Chunk0_9_ok,h3Chunk0_10_ok⟩⟩⟩⟩,⟨⟨⟨h3Chunk0_11_ok,h3Chunk0_12_ok⟩,⟨h3Chunk0_13_ok,⟨h3Chunk0_14_ok,h3Chunk0_15_ok⟩⟩⟩,⟨⟨h3Chunk0_16_ok,⟨h3Chunk0_17_ok,h3Chunk0_18_ok⟩⟩,⟨h3Chunk0_19_ok,⟨h3Chunk0_20_ok,h3Chunk0_21_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h3Structure0,Bool.true_and]
  have he : directCheckCached h3CertifiedBox0 = directCheck h3CertifiedBox0 := funext (directCheckCached_eq h3CertifiedBox0)
  exact (congrArg (fun f => h3Certificate0.all f = true) he).mp hc
def h3CertifiedBox1 : H4Box := h3Box 1 1 4 0 0 1
def h3Chunk1_0 : List PosRun := [⟨0,0,75⟩,⟨1,0,41⟩,⟨2,0,62⟩,⟨3,0,38⟩,⟨4,0,53⟩,⟨5,0,36⟩,⟨6,0,47⟩,⟨7,0,33⟩,⟨8,0,44⟩,⟨9,0,31⟩,⟨10,0,40⟩,⟨11,0,28⟩,⟨12,0,37⟩,⟨13,0,26⟩,⟨14,0,34⟩,⟨15,0,24⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_0_ok : h3Chunk1_0.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_1 : List PosRun := [⟨16,0,32⟩,⟨17,0,22⟩,⟨18,0,30⟩,⟨19,0,21⟩,⟨20,0,28⟩,⟨21,0,20⟩,⟨22,0,27⟩,⟨23,0,19⟩,⟨24,0,24⟩,⟨25,0,17⟩,⟨26,0,21⟩,⟨27,0,15⟩,⟨28,0,18⟩,⟨29,0,14⟩,⟨30,0,16⟩,⟨31,0,12⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_1_ok : h3Chunk1_1.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_2 : List PosRun := [⟨32,0,13⟩,⟨33,0,11⟩,⟨34,0,11⟩,⟨35,0,11⟩,⟨36,0,10⟩,⟨37,0,11⟩,⟨38,0,9⟩,⟨39,0,11⟩,⟨40,0,8⟩,⟨41,0,12⟩,⟨42,0,8⟩,⟨43,0,13⟩,⟨44,0,8⟩,⟨45,0,14⟩,⟨46,0,7⟩,⟨47,0,15⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_2_ok : h3Chunk1_2.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_3 : List PosRun := [⟨49,0,15⟩,⟨51,0,14⟩,⟨53,0,13⟩,⟨55,0,12⟩,⟨56,66,81⟩,⟨57,0,10⟩,⟨58,52,92⟩,⟨59,0,7⟩,⟨60,41,98⟩,⟨62,31,102⟩,⟨64,23,105⟩,⟨66,18,108⟩,⟨68,12,110⟩,⟨70,6,112⟩,⟨72,0,113⟩,⟨74,0,115⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_3_ok : h3Chunk1_3.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_4 : List PosRun := [⟨76,0,116⟩,⟨78,0,117⟩,⟨80,0,118⟩,⟨81,0,7⟩,⟨82,0,118⟩,⟨83,0,9⟩,⟨84,0,119⟩,⟨85,0,11⟩,⟨86,0,119⟩,⟨87,0,13⟩,⟨88,0,120⟩,⟨89,0,16⟩,⟨90,0,120⟩,⟨91,0,18⟩,⟨92,0,120⟩,⟨93,0,20⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_4_ok : h3Chunk1_4.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_5 : List PosRun := [⟨94,0,120⟩,⟨95,0,23⟩,⟨96,0,120⟩,⟨97,0,25⟩,⟨98,0,119⟩,⟨99,0,28⟩,⟨100,0,119⟩,⟨101,0,30⟩,⟨102,0,118⟩,⟨103,0,33⟩,⟨104,0,117⟩,⟨105,0,35⟩,⟨106,0,116⟩,⟨107,0,38⟩,⟨108,0,115⟩,⟨109,0,40⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_5_ok : h3Chunk1_5.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_6 : List PosRun := [⟨110,0,114⟩,⟨111,0,43⟩,⟨112,0,112⟩,⟨113,0,45⟩,⟨114,0,111⟩,⟨115,0,48⟩,⟨116,0,108⟩,⟨117,0,49⟩,⟨118,0,106⟩,⟨119,0,50⟩,⟨120,0,104⟩,⟨121,0,52⟩,⟨122,0,102⟩,⟨123,0,53⟩,⟨124,0,99⟩,⟨125,0,54⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_6_ok : h3Chunk1_6.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_7 : List PosRun := [⟨126,0,97⟩,⟨127,0,55⟩,⟨128,0,94⟩,⟨129,0,56⟩,⟨130,0,91⟩,⟨131,0,57⟩,⟨132,0,88⟩,⟨133,0,58⟩,⟨134,0,85⟩,⟨135,0,59⟩,⟨136,0,81⟩,⟨137,0,59⟩,⟨138,0,78⟩,⟨139,0,61⟩,⟨140,0,74⟩,⟨141,0,66⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_7_ok : h3Chunk1_7.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_8 : List PosRun := [⟨142,0,70⟩,⟨143,0,38⟩,⟨143,39,76⟩,⟨144,0,66⟩,⟨145,0,41⟩,⟨145,42,83⟩,⟨146,0,62⟩,⟨147,0,41⟩,⟨147,48,87⟩,⟨148,0,58⟩,⟨149,0,32⟩,⟨149,50,91⟩,⟨150,0,53⟩,⟨151,0,25⟩,⟨151,50,94⟩,⟨152,0,48⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_8_ok : h3Chunk1_8.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_9 : List PosRun := [⟨153,0,20⟩,⟨153,48,97⟩,⟨154,0,42⟩,⟨155,0,15⟩,⟨155,47,99⟩,⟨156,0,35⟩,⟨157,0,10⟩,⟨157,45,101⟩,⟨158,0,28⟩,⟨159,42,102⟩,⟨160,0,19⟩,⟨161,38,103⟩,⟨163,32,104⟩,⟨165,26,105⟩,⟨167,19,105⟩,⟨169,12,104⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_9_ok : h3Chunk1_9.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_10 : List PosRun := [⟨171,2,103⟩,⟨173,0,102⟩,⟨175,0,101⟩,⟨176,0,9⟩,⟨177,0,100⟩,⟨178,0,13⟩,⟨179,0,99⟩,⟨180,0,16⟩,⟨181,0,98⟩,⟨182,0,19⟩,⟨183,0,97⟩,⟨184,0,22⟩,⟨185,0,96⟩,⟨186,0,24⟩,⟨187,0,95⟩,⟨188,0,27⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_10_ok : h3Chunk1_10.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_11 : List PosRun := [⟨189,0,94⟩,⟨190,0,29⟩,⟨191,0,93⟩,⟨192,0,31⟩,⟨193,0,91⟩,⟨194,0,33⟩,⟨195,0,90⟩,⟨196,0,35⟩,⟨197,0,88⟩,⟨198,0,36⟩,⟨199,0,87⟩,⟨200,0,38⟩,⟨201,0,85⟩,⟨202,0,39⟩,⟨203,0,84⟩,⟨204,0,40⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_11_ok : h3Chunk1_11.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_12 : List PosRun := [⟨205,0,82⟩,⟨206,0,42⟩,⟨207,0,80⟩,⟨208,0,43⟩,⟨209,0,78⟩,⟨210,0,44⟩,⟨211,0,76⟩,⟨212,0,45⟩,⟨213,0,74⟩,⟨214,0,45⟩,⟨215,0,72⟩,⟨216,0,46⟩,⟨217,0,70⟩,⟨218,0,46⟩,⟨219,0,67⟩,⟨220,0,46⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_12_ok : h3Chunk1_12.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_13 : List PosRun := [⟨221,0,65⟩,⟨222,0,45⟩,⟨223,0,62⟩,⟨224,0,45⟩,⟨225,0,59⟩,⟨226,0,44⟩,⟨227,0,56⟩,⟨228,0,44⟩,⟨229,0,53⟩,⟨230,0,43⟩,⟨231,0,51⟩,⟨232,0,42⟩,⟨233,0,48⟩,⟨234,0,41⟩,⟨235,0,45⟩,⟨236,0,40⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_13_ok : h3Chunk1_13.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_14 : List PosRun := [⟨237,0,42⟩,⟨238,0,39⟩,⟨239,0,39⟩,⟨240,0,37⟩,⟨241,0,36⟩,⟨242,0,36⟩,⟨243,0,33⟩,⟨244,0,35⟩,⟨245,0,30⟩,⟨246,0,33⟩,⟨247,0,27⟩,⟨248,0,32⟩,⟨249,0,24⟩,⟨250,0,31⟩,⟨251,0,21⟩,⟨252,0,29⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_14_ok : h3Chunk1_14.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_15 : List PosRun := [⟨253,0,18⟩,⟨254,0,28⟩,⟨255,0,14⟩,⟨256,0,27⟩,⟨257,0,11⟩,⟨258,0,23⟩,⟨259,0,7⟩,⟨260,0,19⟩,⟨273,0,7⟩,⟨275,0,8⟩,⟨316,16,27⟩,⟨318,8,36⟩,⟨320,4,42⟩,⟨322,0,46⟩,⟨324,0,50⟩,⟨326,0,53⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_15_ok : h3Chunk1_15.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_16 : List PosRun := [⟨328,0,56⟩,⟨330,0,59⟩,⟨332,0,62⟩,⟨334,0,65⟩,⟨336,0,68⟩,⟨338,0,70⟩,⟨340,0,73⟩,⟨342,0,75⟩,⟨344,0,77⟩,⟨346,0,79⟩,⟨348,0,82⟩,⟨350,0,84⟩,⟨352,0,86⟩,⟨354,0,88⟩,⟨356,1,90⟩,⟨358,4,92⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_16_ok : h3Chunk1_16.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_17 : List PosRun := [⟨360,9,93⟩,⟨362,14,95⟩,⟨364,19,97⟩,⟨366,24,98⟩,⟨368,30,99⟩,⟨370,37,99⟩,⟨372,44,99⟩,⟨373,0,15⟩,⟨374,49,99⟩,⟨375,0,24⟩,⟨376,54,98⟩,⟨377,0,31⟩,⟨378,0,10⟩,⟨378,58,97⟩,⟨379,0,38⟩,⟨380,0,13⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_17_ok : h3Chunk1_17.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_18 : List PosRun := [⟨380,61,96⟩,⟨381,0,44⟩,⟨382,0,17⟩,⟨382,64,95⟩,⟨383,0,50⟩,⟨384,0,21⟩,⟨384,66,93⟩,⟨385,0,55⟩,⟨386,0,26⟩,⟨386,67,91⟩,⟨387,0,60⟩,⟨388,0,31⟩,⟨388,68,89⟩,⟨389,0,65⟩,⟨390,0,38⟩,⟨390,66,87⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_18_ok : h3Chunk1_18.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_19 : List PosRun := [⟨391,0,70⟩,⟨392,0,50⟩,⟨392,60,84⟩,⟨393,0,75⟩,⟨394,0,41⟩,⟨394,42,82⟩,⟨395,0,79⟩,⟨396,0,40⟩,⟨396,41,81⟩,⟨397,0,83⟩,⟨398,0,81⟩,⟨399,0,87⟩,⟨400,0,81⟩,⟨401,0,91⟩,⟨402,0,81⟩,⟨403,0,95⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_19_ok : h3Chunk1_19.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_20 : List PosRun := [⟨404,0,81⟩,⟨405,0,99⟩,⟨406,0,81⟩,⟨407,0,102⟩,⟨408,0,81⟩,⟨409,0,106⟩,⟨410,0,81⟩,⟨411,0,109⟩,⟨412,0,81⟩,⟨413,0,112⟩,⟨414,0,81⟩,⟨415,0,115⟩,⟨416,0,80⟩,⟨417,0,118⟩,⟨418,0,79⟩,⟨419,0,120⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_20_ok : h3Chunk1_20.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_21 : List PosRun := [⟨420,0,78⟩,⟨421,0,123⟩,⟨422,0,75⟩,⟨423,0,125⟩,⟨424,0,73⟩,⟨425,0,127⟩,⟨426,0,70⟩,⟨427,0,129⟩,⟨428,0,67⟩,⟨429,0,130⟩,⟨430,0,64⟩,⟨431,0,132⟩,⟨432,0,61⟩,⟨433,0,134⟩,⟨434,0,58⟩,⟨435,0,135⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_21_ok : h3Chunk1_21.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_22 : List PosRun := [⟨436,0,55⟩,⟨437,0,136⟩,⟨438,0,52⟩,⟨439,0,138⟩,⟨440,0,49⟩,⟨441,0,139⟩,⟨442,0,46⟩,⟨443,0,140⟩,⟨444,0,43⟩,⟨445,0,141⟩,⟨446,0,40⟩,⟨447,0,141⟩,⟨448,0,36⟩,⟨449,0,142⟩,⟨450,0,33⟩,⟨451,0,142⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_22_ok : h3Chunk1_22.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_23 : List PosRun := [⟨452,0,30⟩,⟨453,0,143⟩,⟨454,0,26⟩,⟨455,0,143⟩,⟨456,0,22⟩,⟨457,0,143⟩,⟨458,0,19⟩,⟨459,0,143⟩,⟨460,0,15⟩,⟨461,0,143⟩,⟨462,0,11⟩,⟨463,0,143⟩,⟨465,0,143⟩,⟨467,0,142⟩,⟨469,2,142⟩,⟨471,15,141⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_23_ok : h3Chunk1_23.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_24 : List PosRun := [⟨473,21,140⟩,⟨474,0,9⟩,⟨475,25,138⟩,⟨476,0,16⟩,⟨477,28,137⟩,⟨478,0,21⟩,⟨479,0,9⟩,⟨479,29,135⟩,⟨480,0,25⟩,⟨481,0,16⟩,⟨481,29,133⟩,⟨482,0,29⟩,⟨483,0,16⟩,⟨483,17,32⟩,⟨483,33,65⟩,⟨483,66,131⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_24_ok : h3Chunk1_24.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_25 : List PosRun := [⟨484,0,32⟩,⟨485,0,32⟩,⟨485,33,64⟩,⟨485,65,129⟩,⟨486,0,34⟩,⟨487,0,31⟩,⟨487,32,63⟩,⟨487,64,127⟩,⟨488,0,37⟩,⟨489,0,62⟩,⟨489,63,124⟩,⟨490,0,38⟩,⟨491,0,61⟩,⟨491,62,122⟩,⟨492,0,40⟩,⟨493,0,59⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_25_ok : h3Chunk1_25.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_26 : List PosRun := [⟨493,60,119⟩,⟨494,0,41⟩,⟨495,0,58⟩,⟨495,59,116⟩,⟨496,0,42⟩,⟨497,0,56⟩,⟨497,57,113⟩,⟨498,0,43⟩,⟨499,0,55⟩,⟨499,56,110⟩,⟨500,0,44⟩,⟨501,0,53⟩,⟨501,54,106⟩,⟨502,0,44⟩,⟨503,0,51⟩,⟨503,52,103⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_26_ok : h3Chunk1_26.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Chunk1_27 : List PosRun := [⟨504,0,44⟩,⟨505,0,99⟩,⟨506,0,44⟩,⟨507,0,94⟩,⟨508,0,43⟩,⟨509,0,89⟩,⟨510,0,42⟩,⟨511,0,84⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk1_27_ok : h3Chunk1_27.all (directCheckCached h3CertifiedBox1) = true := by decide +kernel
def h3Certificate1 : List PosRun := ((((h3Chunk1_0 ++ (h3Chunk1_1 ++ h3Chunk1_2)) ++ ((h3Chunk1_3 ++ h3Chunk1_4) ++ (h3Chunk1_5 ++ h3Chunk1_6))) ++ ((h3Chunk1_7 ++ (h3Chunk1_8 ++ h3Chunk1_9)) ++ ((h3Chunk1_10 ++ h3Chunk1_11) ++ (h3Chunk1_12 ++ h3Chunk1_13)))) ++ (((h3Chunk1_14 ++ (h3Chunk1_15 ++ h3Chunk1_16)) ++ ((h3Chunk1_17 ++ h3Chunk1_18) ++ (h3Chunk1_19 ++ h3Chunk1_20))) ++ ((h3Chunk1_21 ++ (h3Chunk1_22 ++ h3Chunk1_23)) ++ ((h3Chunk1_24 ++ h3Chunk1_25) ++ (h3Chunk1_26 ++ h3Chunk1_27)))))

set_option maxHeartbeats 0 in
theorem h3Structure1 : (structurallyValid 0 h3Certificate1 && decide (25992 ≤ runCount h3Certificate1)) = true := by
  decide +kernel
theorem h3Verified1 : directVerify h3CertifiedBox1 h3Certificate1 = true := by
  have hc : h3Certificate1.all (directCheckCached h3CertifiedBox1) = true := by
    simp only [h3Certificate1,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h3Chunk1_0_ok,⟨h3Chunk1_1_ok,h3Chunk1_2_ok⟩⟩,⟨⟨h3Chunk1_3_ok,h3Chunk1_4_ok⟩,⟨h3Chunk1_5_ok,h3Chunk1_6_ok⟩⟩⟩,⟨⟨h3Chunk1_7_ok,⟨h3Chunk1_8_ok,h3Chunk1_9_ok⟩⟩,⟨⟨h3Chunk1_10_ok,h3Chunk1_11_ok⟩,⟨h3Chunk1_12_ok,h3Chunk1_13_ok⟩⟩⟩⟩,⟨⟨⟨h3Chunk1_14_ok,⟨h3Chunk1_15_ok,h3Chunk1_16_ok⟩⟩,⟨⟨h3Chunk1_17_ok,h3Chunk1_18_ok⟩,⟨h3Chunk1_19_ok,h3Chunk1_20_ok⟩⟩⟩,⟨⟨h3Chunk1_21_ok,⟨h3Chunk1_22_ok,h3Chunk1_23_ok⟩⟩,⟨⟨h3Chunk1_24_ok,h3Chunk1_25_ok⟩,⟨h3Chunk1_26_ok,h3Chunk1_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h3Structure1,Bool.true_and]
  have he : directCheckCached h3CertifiedBox1 = directCheck h3CertifiedBox1 := funext (directCheckCached_eq h3CertifiedBox1)
  exact (congrArg (fun f => h3Certificate1.all f = true) he).mp hc
def h3CertifiedBox2 : H4Box := h3Box 2 1 4 0 0 2
def h3Chunk2_0 : List PosRun := [⟨0,0,46⟩,⟨0,47,92⟩,⟨1,0,45⟩,⟨2,0,81⟩,⟨3,0,43⟩,⟨4,0,64⟩,⟨5,0,42⟩,⟨6,0,57⟩,⟨7,0,40⟩,⟨8,0,52⟩,⟨9,0,38⟩,⟨10,0,49⟩,⟨11,0,36⟩,⟨12,0,46⟩,⟨13,0,34⟩,⟨14,0,43⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_0_ok : h3Chunk2_0.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_1 : List PosRun := [⟨15,0,32⟩,⟨16,0,41⟩,⟨17,0,30⟩,⟨18,0,39⟩,⟨19,0,29⟩,⟨20,0,37⟩,⟨21,0,28⟩,⟨22,0,35⟩,⟨23,0,27⟩,⟨24,0,34⟩,⟨25,0,26⟩,⟨26,0,32⟩,⟨27,0,25⟩,⟨28,0,30⟩,⟨29,0,24⟩,⟨30,0,28⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_1_ok : h3Chunk2_1.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_2 : List PosRun := [⟨31,0,23⟩,⟨32,0,26⟩,⟨33,0,22⟩,⟨34,0,24⟩,⟨35,0,22⟩,⟨36,0,22⟩,⟨37,0,21⟩,⟨38,0,20⟩,⟨39,0,21⟩,⟨40,0,19⟩,⟨41,0,21⟩,⟨43,0,21⟩,⟨45,0,21⟩,⟨47,0,21⟩,⟨49,0,21⟩,⟨51,0,20⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_2_ok : h3Chunk2_2.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_3 : List PosRun := [⟨53,0,19⟩,⟨56,65,93⟩,⟨58,54,101⟩,⟨60,43,106⟩,⟨62,32,110⟩,⟨64,24,113⟩,⟨66,19,116⟩,⟨68,15,118⟩,⟨70,10,120⟩,⟨72,5,121⟩,⟨74,0,123⟩,⟨76,0,124⟩,⟨78,0,125⟩,⟨80,0,126⟩,⟨82,0,126⟩,⟨84,0,127⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_3_ok : h3Chunk2_3.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_4 : List PosRun := [⟨86,0,127⟩,⟨88,0,128⟩,⟨90,0,128⟩,⟨92,0,128⟩,⟨93,0,19⟩,⟨94,0,128⟩,⟨95,0,21⟩,⟨96,0,127⟩,⟨97,0,23⟩,⟨98,0,127⟩,⟨99,0,25⟩,⟨100,0,126⟩,⟨101,0,27⟩,⟨102,0,126⟩,⟨103,0,30⟩,⟨104,0,125⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_4_ok : h3Chunk2_4.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_5 : List PosRun := [⟨105,0,32⟩,⟨106,0,124⟩,⟨107,0,34⟩,⟨108,0,123⟩,⟨109,0,36⟩,⟨110,0,122⟩,⟨111,0,38⟩,⟨112,0,120⟩,⟨113,0,40⟩,⟨114,0,118⟩,⟨115,0,42⟩,⟨116,0,116⟩,⟨117,0,43⟩,⟨118,0,114⟩,⟨119,0,45⟩,⟨120,0,112⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_5_ok : h3Chunk2_5.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_6 : List PosRun := [⟨121,0,46⟩,⟨122,0,110⟩,⟨123,0,47⟩,⟨124,0,107⟩,⟨125,0,48⟩,⟨126,0,104⟩,⟨127,0,48⟩,⟨128,0,102⟩,⟨129,0,49⟩,⟨130,0,99⟩,⟨131,0,49⟩,⟨132,0,96⟩,⟨133,0,49⟩,⟨134,0,92⟩,⟨135,0,49⟩,⟨136,0,89⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_6_ok : h3Chunk2_6.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_7 : List PosRun := [⟨137,0,49⟩,⟨138,0,85⟩,⟨139,0,48⟩,⟨140,0,82⟩,⟨141,0,46⟩,⟨142,0,78⟩,⟨143,0,44⟩,⟨144,0,74⟩,⟨145,0,41⟩,⟨146,0,70⟩,⟨147,0,37⟩,⟨148,0,65⟩,⟨149,0,33⟩,⟨149,61,82⟩,⟨150,0,60⟩,⟨151,0,28⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_7_ok : h3Chunk2_7.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_8 : List PosRun := [⟨151,57,87⟩,⟨152,0,55⟩,⟨153,0,24⟩,⟨153,53,91⟩,⟨154,0,50⟩,⟨155,0,19⟩,⟨155,50,94⟩,⟨156,0,43⟩,⟨157,47,96⟩,⟨158,0,36⟩,⟨159,44,97⟩,⟨160,0,28⟩,⟨161,40,98⟩,⟨162,0,18⟩,⟨163,34,99⟩,⟨165,26,100⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_8_ok : h3Chunk2_8.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_9 : List PosRun := [⟨167,20,100⟩,⟨169,14,99⟩,⟨171,6,99⟩,⟨173,0,98⟩,⟨175,0,97⟩,⟨177,0,96⟩,⟨179,0,95⟩,⟨181,0,95⟩,⟨183,0,94⟩,⟨185,0,93⟩,⟨186,0,19⟩,⟨187,0,92⟩,⟨188,0,21⟩,⟨189,0,91⟩,⟨190,0,23⟩,⟨191,0,89⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_9_ok : h3Chunk2_9.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_10 : List PosRun := [⟨192,0,25⟩,⟨193,0,88⟩,⟨194,0,27⟩,⟨195,0,87⟩,⟨196,0,29⟩,⟨197,0,86⟩,⟨198,0,30⟩,⟨199,0,84⟩,⟨200,0,32⟩,⟨201,0,83⟩,⟨202,0,33⟩,⟨203,0,81⟩,⟨204,0,34⟩,⟨205,0,79⟩,⟨206,0,35⟩,⟨207,0,78⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_10_ok : h3Chunk2_10.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_11 : List PosRun := [⟨208,0,36⟩,⟨209,0,76⟩,⟨210,0,37⟩,⟨211,0,74⟩,⟨212,0,38⟩,⟨213,0,72⟩,⟨214,0,39⟩,⟨215,0,70⟩,⟨216,0,39⟩,⟨217,0,68⟩,⟨218,0,39⟩,⟨219,0,66⟩,⟨220,0,40⟩,⟨221,0,64⟩,⟨222,0,40⟩,⟨223,0,61⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_11_ok : h3Chunk2_11.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_12 : List PosRun := [⟨224,0,39⟩,⟨225,0,59⟩,⟨226,0,39⟩,⟨227,0,56⟩,⟨228,0,39⟩,⟨229,0,53⟩,⟨230,0,38⟩,⟨231,0,51⟩,⟨232,0,38⟩,⟨233,0,48⟩,⟨234,0,37⟩,⟨235,0,45⟩,⟨236,0,37⟩,⟨237,0,43⟩,⟨238,0,36⟩,⟨239,0,40⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_12_ok : h3Chunk2_12.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_13 : List PosRun := [⟨240,0,35⟩,⟨241,0,37⟩,⟨242,0,34⟩,⟨243,0,34⟩,⟨244,0,33⟩,⟨245,0,31⟩,⟨246,0,32⟩,⟨247,0,28⟩,⟨248,0,31⟩,⟨249,0,26⟩,⟨250,0,30⟩,⟨251,0,23⟩,⟨252,0,30⟩,⟨253,0,20⟩,⟨254,0,29⟩,⟨256,0,27⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_13_ok : h3Chunk2_13.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_14 : List PosRun := [⟨258,0,25⟩,⟨260,0,23⟩,⟨262,0,20⟩,⟨264,0,18⟩,⟨322,16,40⟩,⟨324,12,45⟩,⟨326,9,49⟩,⟨328,7,52⟩,⟨330,5,56⟩,⟨332,4,59⟩,⟨334,3,61⟩,⟨336,2,64⟩,⟨338,1,67⟩,⟨340,1,69⟩,⟨342,1,72⟩,⟨344,1,74⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_14_ok : h3Chunk2_14.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_15 : List PosRun := [⟨346,2,76⟩,⟨348,2,78⟩,⟨350,3,80⟩,⟨352,5,82⟩,⟨354,6,84⟩,⟨356,8,86⟩,⟨358,10,88⟩,⟨360,13,90⟩,⟨362,16,92⟩,⟨364,20,93⟩,⟨366,24,95⟩,⟨368,27,96⟩,⟨370,33,97⟩,⟨372,42,97⟩,⟨374,49,96⟩,⟨375,0,27⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_15_ok : h3Chunk2_15.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_16 : List PosRun := [⟨376,55,95⟩,⟨377,0,34⟩,⟨378,60,94⟩,⟨379,0,41⟩,⟨380,64,93⟩,⟨381,0,48⟩,⟨382,0,18⟩,⟨382,68,92⟩,⟨383,0,54⟩,⟨384,0,21⟩,⟨385,0,59⟩,⟨386,0,25⟩,⟨387,0,65⟩,⟨388,0,29⟩,⟨389,0,70⟩,⟨390,0,34⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_16_ok : h3Chunk2_16.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_17 : List PosRun := [⟨391,0,75⟩,⟨392,0,39⟩,⟨393,0,80⟩,⟨394,0,44⟩,⟨395,0,84⟩,⟨396,0,51⟩,⟨397,0,88⟩,⟨398,0,59⟩,⟨399,0,93⟩,⟨400,0,66⟩,⟨401,0,97⟩,⟨402,0,70⟩,⟨403,0,100⟩,⟨404,0,73⟩,⟨405,0,104⟩,⟨406,0,74⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_17_ok : h3Chunk2_17.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_18 : List PosRun := [⟨407,0,108⟩,⟨408,0,75⟩,⟨409,0,111⟩,⟨410,0,76⟩,⟨411,0,115⟩,⟨412,0,76⟩,⟨413,0,118⟩,⟨414,0,76⟩,⟨415,0,121⟩,⟨416,0,76⟩,⟨417,0,124⟩,⟨418,0,76⟩,⟨419,0,127⟩,⟨420,0,75⟩,⟨421,0,129⟩,⟨422,0,73⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_18_ok : h3Chunk2_18.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_19 : List PosRun := [⟨423,0,132⟩,⟨424,0,71⟩,⟨425,0,134⟩,⟨426,0,69⟩,⟨427,0,136⟩,⟨428,0,66⟩,⟨429,0,138⟩,⟨430,0,64⟩,⟨431,0,139⟩,⟨432,0,61⟩,⟨433,0,141⟩,⟨434,0,58⟩,⟨435,0,143⟩,⟨436,0,56⟩,⟨437,0,144⟩,⟨438,0,53⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_19_ok : h3Chunk2_19.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_20 : List PosRun := [⟨439,0,145⟩,⟨440,0,50⟩,⟨441,0,147⟩,⟨442,0,47⟩,⟨443,0,148⟩,⟨444,0,44⟩,⟨445,0,149⟩,⟨446,0,42⟩,⟨447,0,150⟩,⟨448,0,38⟩,⟨449,0,150⟩,⟨450,0,35⟩,⟨451,0,151⟩,⟨452,0,32⟩,⟨453,0,151⟩,⟨454,0,29⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_20_ok : h3Chunk2_20.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_21 : List PosRun := [⟨455,0,152⟩,⟨456,0,25⟩,⟨457,0,152⟩,⟨458,0,22⟩,⟨459,0,152⟩,⟨460,0,18⟩,⟨461,0,152⟩,⟨463,0,152⟩,⟨465,0,152⟩,⟨467,0,151⟩,⟨469,0,151⟩,⟨471,5,150⟩,⟨473,15,149⟩,⟨475,22,148⟩,⟨477,26,146⟩,⟨478,0,23⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_21_ok : h3Chunk2_21.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_22 : List PosRun := [⟨479,27,145⟩,⟨480,0,27⟩,⟨481,0,20⟩,⟨481,26,143⟩,⟨482,0,31⟩,⟨483,36,71⟩,⟨483,72,142⟩,⟨484,0,34⟩,⟨485,0,35⟩,⟨485,36,70⟩,⟨485,71,140⟩,⟨486,0,37⟩,⟨487,0,34⟩,⟨487,35,69⟩,⟨487,70,138⟩,⟨488,0,40⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_22_ok : h3Chunk2_22.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_23 : List PosRun := [⟨489,0,67⟩,⟨489,68,135⟩,⟨490,0,42⟩,⟨491,0,66⟩,⟨491,67,133⟩,⟨492,0,43⟩,⟨493,0,65⟩,⟨493,66,130⟩,⟨494,0,45⟩,⟨495,0,64⟩,⟨495,65,128⟩,⟨496,0,46⟩,⟨497,0,62⟩,⟨497,63,125⟩,⟨498,0,47⟩,⟨499,0,61⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_23_ok : h3Chunk2_23.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_24 : List PosRun := [⟨499,62,122⟩,⟨500,0,47⟩,⟨501,0,59⟩,⟨501,60,119⟩,⟨502,0,48⟩,⟨503,0,57⟩,⟨503,58,115⟩,⟨504,0,48⟩,⟨505,0,56⟩,⟨505,57,112⟩,⟨506,0,48⟩,⟨507,0,54⟩,⟨507,55,108⟩,⟨508,0,47⟩,⟨509,0,51⟩,⟨509,52,103⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_24_ok : h3Chunk2_24.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Chunk2_25 : List PosRun := [⟨510,0,47⟩,⟨511,0,49⟩,⟨511,50,98⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk2_25_ok : h3Chunk2_25.all (directCheckCached h3CertifiedBox2) = true := by decide +kernel
def h3Certificate2 : List PosRun := ((((h3Chunk2_0 ++ (h3Chunk2_1 ++ h3Chunk2_2)) ++ (h3Chunk2_3 ++ (h3Chunk2_4 ++ h3Chunk2_5))) ++ ((h3Chunk2_6 ++ (h3Chunk2_7 ++ h3Chunk2_8)) ++ ((h3Chunk2_9 ++ h3Chunk2_10) ++ (h3Chunk2_11 ++ h3Chunk2_12)))) ++ (((h3Chunk2_13 ++ (h3Chunk2_14 ++ h3Chunk2_15)) ++ (h3Chunk2_16 ++ (h3Chunk2_17 ++ h3Chunk2_18))) ++ ((h3Chunk2_19 ++ (h3Chunk2_20 ++ h3Chunk2_21)) ++ ((h3Chunk2_22 ++ h3Chunk2_23) ++ (h3Chunk2_24 ++ h3Chunk2_25)))))

set_option maxHeartbeats 0 in
theorem h3Structure2 : (structurallyValid 0 h3Certificate2 && decide (25992 ≤ runCount h3Certificate2)) = true := by
  decide +kernel
theorem h3Verified2 : directVerify h3CertifiedBox2 h3Certificate2 = true := by
  have hc : h3Certificate2.all (directCheckCached h3CertifiedBox2) = true := by
    simp only [h3Certificate2,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h3Chunk2_0_ok,⟨h3Chunk2_1_ok,h3Chunk2_2_ok⟩⟩,⟨h3Chunk2_3_ok,⟨h3Chunk2_4_ok,h3Chunk2_5_ok⟩⟩⟩,⟨⟨h3Chunk2_6_ok,⟨h3Chunk2_7_ok,h3Chunk2_8_ok⟩⟩,⟨⟨h3Chunk2_9_ok,h3Chunk2_10_ok⟩,⟨h3Chunk2_11_ok,h3Chunk2_12_ok⟩⟩⟩⟩,⟨⟨⟨h3Chunk2_13_ok,⟨h3Chunk2_14_ok,h3Chunk2_15_ok⟩⟩,⟨h3Chunk2_16_ok,⟨h3Chunk2_17_ok,h3Chunk2_18_ok⟩⟩⟩,⟨⟨h3Chunk2_19_ok,⟨h3Chunk2_20_ok,h3Chunk2_21_ok⟩⟩,⟨⟨h3Chunk2_22_ok,h3Chunk2_23_ok⟩,⟨h3Chunk2_24_ok,h3Chunk2_25_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h3Structure2,Bool.true_and]
  have he : directCheckCached h3CertifiedBox2 = directCheck h3CertifiedBox2 := funext (directCheckCached_eq h3CertifiedBox2)
  exact (congrArg (fun f => h3Certificate2.all f = true) he).mp hc
def h3CertifiedBox3 : H4Box := h3Box 2 2 4 0 0 3
def h3Chunk3_0 : List PosRun := [⟨0,0,53⟩,⟨0,54,106⟩,⟨1,0,53⟩,⟨2,0,49⟩,⟨2,50,99⟩,⟨3,0,52⟩,⟨4,0,89⟩,⟨5,0,50⟩,⟨6,0,76⟩,⟨7,0,49⟩,⟨8,0,68⟩,⟨9,0,47⟩,⟨10,0,63⟩,⟨11,0,45⟩,⟨12,0,59⟩,⟨13,0,44⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_0_ok : h3Chunk3_0.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_1 : List PosRun := [⟨14,0,55⟩,⟨15,0,42⟩,⟨16,0,53⟩,⟨17,0,40⟩,⟨18,0,50⟩,⟨19,0,38⟩,⟨20,0,48⟩,⟨21,0,37⟩,⟨22,0,46⟩,⟨23,0,35⟩,⟨24,0,44⟩,⟨25,0,34⟩,⟨26,0,42⟩,⟨27,0,33⟩,⟨28,0,40⟩,⟨29,0,32⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_1_ok : h3Chunk3_1.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_2 : List PosRun := [⟨30,0,38⟩,⟨31,0,31⟩,⟨32,0,36⟩,⟨33,0,30⟩,⟨34,0,35⟩,⟨35,0,30⟩,⟨36,0,33⟩,⟨37,0,29⟩,⟨38,0,30⟩,⟨39,0,28⟩,⟨40,0,28⟩,⟨41,0,28⟩,⟨42,0,26⟩,⟨43,0,27⟩,⟨44,0,24⟩,⟨45,0,27⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_2_ok : h3Chunk3_2.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_3 : List PosRun := [⟨46,0,22⟩,⟨47,0,26⟩,⟨48,0,20⟩,⟨49,0,25⟩,⟨51,0,24⟩,⟨53,0,23⟩,⟨55,0,21⟩,⟨56,64,103⟩,⟨58,54,109⟩,⟨60,45,114⟩,⟨62,35,118⟩,⟨64,28,121⟩,⟨66,23,123⟩,⟨68,19,125⟩,⟨70,14,127⟩,⟨72,9,128⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_3_ok : h3Chunk3_3.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_4 : List PosRun := [⟨74,4,130⟩,⟨76,0,131⟩,⟨78,0,132⟩,⟨80,0,133⟩,⟨82,0,133⟩,⟨84,0,134⟩,⟨86,0,134⟩,⟨88,0,134⟩,⟨90,0,135⟩,⟨92,0,135⟩,⟨94,0,134⟩,⟨95,0,20⟩,⟨96,0,134⟩,⟨97,0,22⟩,⟨98,0,134⟩,⟨99,0,25⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_4_ok : h3Chunk3_4.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_5 : List PosRun := [⟨100,0,133⟩,⟨101,0,27⟩,⟨102,0,132⟩,⟨103,0,29⟩,⟨104,0,131⟩,⟨105,0,31⟩,⟨106,0,130⟩,⟨107,0,32⟩,⟨108,0,129⟩,⟨109,0,34⟩,⟨110,0,128⟩,⟨111,0,36⟩,⟨112,0,126⟩,⟨113,0,38⟩,⟨114,0,124⟩,⟨115,0,39⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_5_ok : h3Chunk3_5.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_6 : List PosRun := [⟨116,0,122⟩,⟨117,0,40⟩,⟨118,0,120⟩,⟨119,0,41⟩,⟨120,0,118⟩,⟨121,0,42⟩,⟨122,0,115⟩,⟨123,0,43⟩,⟨124,0,113⟩,⟨125,0,43⟩,⟨126,0,110⟩,⟨127,0,43⟩,⟨128,0,107⟩,⟨129,0,43⟩,⟨130,0,104⟩,⟨131,0,43⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_6_ok : h3Chunk3_6.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_7 : List PosRun := [⟨132,0,101⟩,⟨133,0,42⟩,⟨134,0,98⟩,⟨135,0,42⟩,⟨136,0,94⟩,⟨137,0,40⟩,⟨138,0,90⟩,⟨139,0,39⟩,⟨140,0,87⟩,⟨141,0,37⟩,⟨142,0,82⟩,⟨143,0,35⟩,⟨144,0,78⟩,⟨145,0,33⟩,⟨146,0,74⟩,⟨147,0,30⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_7_ok : h3Chunk3_7.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_8 : List PosRun := [⟨148,0,69⟩,⟨149,0,27⟩,⟨150,0,64⟩,⟨151,0,24⟩,⟨152,0,59⟩,⟨153,0,21⟩,⟨154,0,53⟩,⟨155,63,82⟩,⟨156,0,46⟩,⟨157,58,86⟩,⟨158,0,39⟩,⟨159,53,89⟩,⟨160,0,30⟩,⟨161,47,90⟩,⟨162,0,19⟩,⟨163,41,92⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_8_ok : h3Chunk3_8.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_9 : List PosRun := [⟨165,32,93⟩,⟨167,26,93⟩,⟨169,21,93⟩,⟨171,15,92⟩,⟨173,9,92⟩,⟨175,4,91⟩,⟨177,0,90⟩,⟨179,0,90⟩,⟨181,0,89⟩,⟨183,0,89⟩,⟨185,0,88⟩,⟨187,0,87⟩,⟨189,0,86⟩,⟨191,0,85⟩,⟨192,0,19⟩,⟨193,0,84⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_9_ok : h3Chunk3_9.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_10 : List PosRun := [⟨194,0,21⟩,⟨195,0,83⟩,⟨196,0,23⟩,⟨197,0,82⟩,⟨198,0,24⟩,⟨199,0,81⟩,⟨200,0,26⟩,⟨201,0,80⟩,⟨202,0,27⟩,⟨203,0,78⟩,⟨204,0,29⟩,⟨205,0,77⟩,⟨206,0,30⟩,⟨207,0,75⟩,⟨208,0,31⟩,⟨209,0,74⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_10_ok : h3Chunk3_10.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_11 : List PosRun := [⟨210,0,32⟩,⟨211,0,72⟩,⟨212,0,33⟩,⟨213,0,71⟩,⟨214,0,34⟩,⟨215,0,69⟩,⟨216,0,35⟩,⟨217,0,67⟩,⟨218,0,36⟩,⟨219,0,65⟩,⟨220,0,36⟩,⟨221,0,63⟩,⟨222,0,36⟩,⟨223,0,61⟩,⟨224,0,37⟩,⟨225,0,58⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_11_ok : h3Chunk3_11.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_12 : List PosRun := [⟨226,0,37⟩,⟨227,0,56⟩,⟨228,0,37⟩,⟨229,0,54⟩,⟨230,0,37⟩,⟨231,0,51⟩,⟨232,0,36⟩,⟨233,0,49⟩,⟨234,0,36⟩,⟨235,0,46⟩,⟨236,0,36⟩,⟨237,0,44⟩,⟨238,0,36⟩,⟨239,0,41⟩,⟨240,0,35⟩,⟨241,0,39⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_12_ok : h3Chunk3_12.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_13 : List PosRun := [⟨242,0,35⟩,⟨243,0,36⟩,⟨244,0,34⟩,⟨245,0,33⟩,⟨246,0,33⟩,⟨247,0,30⟩,⟨248,0,33⟩,⟨249,0,28⟩,⟨250,0,32⟩,⟨251,0,25⟩,⟨252,0,32⟩,⟨253,0,22⟩,⟨254,0,31⟩,⟨255,0,19⟩,⟨256,0,30⟩,⟨258,0,28⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_13_ok : h3Chunk3_13.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_14 : List PosRun := [⟨260,0,27⟩,⟨262,0,25⟩,⟨264,0,24⟩,⟨277,0,19⟩,⟨279,0,21⟩,⟨281,0,22⟩,⟨283,0,22⟩,⟨285,0,21⟩,⟨332,25,46⟩,⟨334,22,51⟩,⟨336,21,54⟩,⟨338,19,57⟩,⟨340,19,60⟩,⟨342,18,63⟩,⟨344,18,66⟩,⟨346,18,68⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_14_ok : h3Chunk3_14.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_15 : List PosRun := [⟨348,18,70⟩,⟨350,19,73⟩,⟨352,20,75⟩,⟨354,21,77⟩,⟨356,22,79⟩,⟨358,24,81⟩,⟨360,26,83⟩,⟨362,28,85⟩,⟨364,31,87⟩,⟨366,33,88⟩,⟨368,35,90⟩,⟨370,41,91⟩,⟨372,49,90⟩,⟨373,0,19⟩,⟨374,57,89⟩,⟨375,0,29⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_15_ok : h3Chunk3_15.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_16 : List PosRun := [⟨376,65,87⟩,⟨377,0,37⟩,⟨379,0,45⟩,⟨381,0,52⟩,⟨382,0,19⟩,⟨383,0,58⟩,⟨384,0,21⟩,⟨385,0,64⟩,⟨386,0,24⟩,⟨387,0,69⟩,⟨388,0,27⟩,⟨389,0,75⟩,⟨390,0,31⟩,⟨391,0,80⟩,⟨392,0,34⟩,⟨393,0,85⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_16_ok : h3Chunk3_16.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_17 : List PosRun := [⟨394,0,37⟩,⟨395,0,89⟩,⟨396,0,41⟩,⟨397,0,94⟩,⟨398,0,45⟩,⟨399,0,98⟩,⟨400,0,48⟩,⟨401,0,102⟩,⟨402,0,52⟩,⟨403,0,106⟩,⟨404,0,56⟩,⟨405,0,110⟩,⟨406,0,59⟩,⟨407,0,114⟩,⟨408,0,62⟩,⟨409,0,117⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_17_ok : h3Chunk3_17.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_18 : List PosRun := [⟨410,0,64⟩,⟨411,0,120⟩,⟨412,0,66⟩,⟨413,0,124⟩,⟨414,0,67⟩,⟨415,0,127⟩,⟨416,0,68⟩,⟨417,0,130⟩,⟨418,0,68⟩,⟨419,0,133⟩,⟨420,0,68⟩,⟨421,0,135⟩,⟨422,0,68⟩,⟨423,0,138⟩,⟨424,0,67⟩,⟨425,0,140⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_18_ok : h3Chunk3_18.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_19 : List PosRun := [⟨426,0,65⟩,⟨427,0,142⟩,⟨428,0,63⟩,⟨429,0,145⟩,⟨430,0,61⟩,⟨431,0,146⟩,⟨432,0,59⟩,⟨433,0,148⟩,⟨434,0,57⟩,⟨435,0,150⟩,⟨436,0,54⟩,⟨437,0,152⟩,⟨438,0,52⟩,⟨439,0,153⟩,⟨440,0,49⟩,⟨441,0,154⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_19_ok : h3Chunk3_19.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_20 : List PosRun := [⟨442,0,47⟩,⟨443,0,156⟩,⟨444,0,44⟩,⟨445,0,157⟩,⟨446,0,41⟩,⟨447,0,158⟩,⟨448,0,38⟩,⟨449,0,158⟩,⟨450,0,35⟩,⟨451,0,159⟩,⟨452,0,32⟩,⟨453,0,160⟩,⟨454,0,29⟩,⟨455,0,160⟩,⟨456,0,25⟩,⟨457,0,160⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_20_ok : h3Chunk3_20.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_21 : List PosRun := [⟨458,0,22⟩,⟨459,0,161⟩,⟨461,0,161⟩,⟨463,0,161⟩,⟨465,0,161⟩,⟨467,0,160⟩,⟨469,0,160⟩,⟨471,6,159⟩,⟨473,16,158⟩,⟨475,23,157⟩,⟨477,27,156⟩,⟨478,0,25⟩,⟨479,29,155⟩,⟨480,0,30⟩,⟨481,0,21⟩,⟨481,28,153⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_21_ok : h3Chunk3_21.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_22 : List PosRun := [⟨482,0,34⟩,⟨483,38,75⟩,⟨483,76,151⟩,⟨484,0,38⟩,⟨485,0,37⟩,⟨485,38,75⟩,⟨485,76,150⟩,⟨486,0,41⟩,⟨487,0,37⟩,⟨487,38,74⟩,⟨487,75,148⟩,⟨488,0,44⟩,⟨489,0,36⟩,⟨489,37,73⟩,⟨489,74,146⟩,⟨490,0,46⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_22_ok : h3Chunk3_22.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_23 : List PosRun := [⟨491,0,71⟩,⟨491,72,143⟩,⟨492,0,48⟩,⟨493,0,70⟩,⟨493,71,141⟩,⟨494,0,50⟩,⟨495,0,69⟩,⟨495,70,138⟩,⟨496,0,51⟩,⟨497,0,68⟩,⟨497,69,136⟩,⟨498,0,52⟩,⟨499,0,66⟩,⟨499,67,133⟩,⟨500,0,53⟩,⟨501,0,65⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_23_ok : h3Chunk3_23.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Chunk3_24 : List PosRun := [⟨501,66,130⟩,⟨502,0,54⟩,⟨503,0,63⟩,⟨503,64,127⟩,⟨504,0,54⟩,⟨505,0,61⟩,⟨505,62,123⟩,⟨506,0,54⟩,⟨507,0,60⟩,⟨507,61,120⟩,⟨508,0,54⟩,⟨509,0,57⟩,⟨509,58,115⟩,⟨510,0,54⟩,⟨511,0,55⟩,⟨511,56,111⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk3_24_ok : h3Chunk3_24.all (directCheckCached h3CertifiedBox3) = true := by decide +kernel
def h3Certificate3 : List PosRun := ((((h3Chunk3_0 ++ (h3Chunk3_1 ++ h3Chunk3_2)) ++ (h3Chunk3_3 ++ (h3Chunk3_4 ++ h3Chunk3_5))) ++ ((h3Chunk3_6 ++ (h3Chunk3_7 ++ h3Chunk3_8)) ++ (h3Chunk3_9 ++ (h3Chunk3_10 ++ h3Chunk3_11)))) ++ (((h3Chunk3_12 ++ (h3Chunk3_13 ++ h3Chunk3_14)) ++ (h3Chunk3_15 ++ (h3Chunk3_16 ++ h3Chunk3_17))) ++ ((h3Chunk3_18 ++ (h3Chunk3_19 ++ h3Chunk3_20)) ++ ((h3Chunk3_21 ++ h3Chunk3_22) ++ (h3Chunk3_23 ++ h3Chunk3_24)))))

set_option maxHeartbeats 0 in
theorem h3Structure3 : (structurallyValid 0 h3Certificate3 && decide (25992 ≤ runCount h3Certificate3)) = true := by
  decide +kernel
theorem h3Verified3 : directVerify h3CertifiedBox3 h3Certificate3 = true := by
  have hc : h3Certificate3.all (directCheckCached h3CertifiedBox3) = true := by
    simp only [h3Certificate3,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h3Chunk3_0_ok,⟨h3Chunk3_1_ok,h3Chunk3_2_ok⟩⟩,⟨h3Chunk3_3_ok,⟨h3Chunk3_4_ok,h3Chunk3_5_ok⟩⟩⟩,⟨⟨h3Chunk3_6_ok,⟨h3Chunk3_7_ok,h3Chunk3_8_ok⟩⟩,⟨h3Chunk3_9_ok,⟨h3Chunk3_10_ok,h3Chunk3_11_ok⟩⟩⟩⟩,⟨⟨⟨h3Chunk3_12_ok,⟨h3Chunk3_13_ok,h3Chunk3_14_ok⟩⟩,⟨h3Chunk3_15_ok,⟨h3Chunk3_16_ok,h3Chunk3_17_ok⟩⟩⟩,⟨⟨h3Chunk3_18_ok,⟨h3Chunk3_19_ok,h3Chunk3_20_ok⟩⟩,⟨⟨h3Chunk3_21_ok,h3Chunk3_22_ok⟩,⟨h3Chunk3_23_ok,h3Chunk3_24_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h3Structure3,Bool.true_and]
  have he : directCheckCached h3CertifiedBox3 = directCheck h3CertifiedBox3 := funext (directCheckCached_eq h3CertifiedBox3)
  exact (congrArg (fun f => h3Certificate3.all f = true) he).mp hc
def h3CertifiedBox4 : H4Box := h3Box 2 2 4 0 1 3
def h3Chunk4_0 : List PosRun := [⟨0,0,45⟩,⟨0,46,90⟩,⟨1,0,47⟩,⟨2,0,63⟩,⟨3,0,45⟩,⟨4,0,58⟩,⟨5,0,44⟩,⟨6,0,55⟩,⟨7,0,43⟩,⟨8,0,53⟩,⟨9,0,42⟩,⟨10,0,51⟩,⟨11,0,41⟩,⟨12,0,49⟩,⟨13,0,39⟩,⟨14,0,47⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_0_ok : h3Chunk4_0.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_1 : List PosRun := [⟨15,0,38⟩,⟨16,0,45⟩,⟨17,0,37⟩,⟨18,0,44⟩,⟨19,0,36⟩,⟨20,0,43⟩,⟨21,0,36⟩,⟨22,0,41⟩,⟨23,0,35⟩,⟨24,0,40⟩,⟨25,0,34⟩,⟨26,0,38⟩,⟨27,0,34⟩,⟨28,0,37⟩,⟨29,0,33⟩,⟨30,0,35⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_1_ok : h3Chunk4_1.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_2 : List PosRun := [⟨31,0,33⟩,⟨32,0,33⟩,⟨33,0,32⟩,⟨34,0,31⟩,⟨35,0,32⟩,⟨36,0,29⟩,⟨37,0,32⟩,⟨38,0,28⟩,⟨39,0,31⟩,⟨40,0,26⟩,⟨41,0,31⟩,⟨42,0,24⟩,⟨43,0,30⟩,⟨44,0,22⟩,⟨45,0,30⟩,⟨47,0,29⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_2_ok : h3Chunk4_2.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_3 : List PosRun := [⟨49,0,28⟩,⟨51,0,27⟩,⟨52,76,100⟩,⟨53,0,25⟩,⟨54,66,108⟩,⟨55,0,23⟩,⟨56,57,113⟩,⟨58,49,117⟩,⟨60,41,121⟩,⟨62,31,124⟩,⟨64,25,127⟩,⟨66,20,129⟩,⟨68,15,131⟩,⟨70,10,132⟩,⟨72,5,133⟩,⟨74,0,134⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_3_ok : h3Chunk4_3.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_4 : List PosRun := [⟨76,0,135⟩,⟨78,0,136⟩,⟨80,0,137⟩,⟨82,0,137⟩,⟨84,0,137⟩,⟨86,0,138⟩,⟨88,0,138⟩,⟨90,0,138⟩,⟨92,0,138⟩,⟨93,0,22⟩,⟨94,0,137⟩,⟨95,0,24⟩,⟨96,0,137⟩,⟨97,0,27⟩,⟨98,0,136⟩,⟨99,0,29⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_4_ok : h3Chunk4_4.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_5 : List PosRun := [⟨100,0,135⟩,⟨101,0,31⟩,⟨102,0,134⟩,⟨103,0,33⟩,⟨104,0,133⟩,⟨105,0,35⟩,⟨106,0,132⟩,⟨107,0,37⟩,⟨108,0,131⟩,⟨109,0,39⟩,⟨110,0,129⟩,⟨111,0,41⟩,⟨112,0,128⟩,⟨113,0,43⟩,⟨114,0,126⟩,⟨115,0,44⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_5_ok : h3Chunk4_5.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_6 : List PosRun := [⟨116,0,124⟩,⟨117,0,45⟩,⟨118,0,122⟩,⟨119,0,46⟩,⟨120,0,119⟩,⟨121,0,47⟩,⟨122,0,117⟩,⟨123,0,47⟩,⟨124,0,114⟩,⟨125,0,48⟩,⟨126,0,111⟩,⟨127,0,48⟩,⟨128,0,109⟩,⟨129,0,48⟩,⟨130,0,105⟩,⟨131,0,48⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_6_ok : h3Chunk4_6.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_7 : List PosRun := [⟨132,0,102⟩,⟨133,0,47⟩,⟨134,0,99⟩,⟨135,0,46⟩,⟨136,0,95⟩,⟨137,0,45⟩,⟨138,0,91⟩,⟨139,0,43⟩,⟨140,0,87⟩,⟨141,0,41⟩,⟨142,0,83⟩,⟨143,0,38⟩,⟨144,0,79⟩,⟨145,0,35⟩,⟨146,0,74⟩,⟨147,0,32⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_7_ok : h3Chunk4_7.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_8 : List PosRun := [⟨148,0,70⟩,⟨149,0,29⟩,⟨150,0,64⟩,⟨151,0,25⟩,⟨152,0,59⟩,⟨153,0,22⟩,⟨154,0,53⟩,⟨155,61,86⟩,⟨156,0,47⟩,⟨157,56,88⟩,⟨158,0,39⟩,⟨159,51,90⟩,⟨160,0,30⟩,⟨161,46,91⟩,⟨163,40,92⟩,⟨165,32,93⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_8_ok : h3Chunk4_8.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_9 : List PosRun := [⟨167,26,93⟩,⟨169,21,92⟩,⟨171,15,91⟩,⟨173,10,91⟩,⟨175,5,90⟩,⟨177,1,89⟩,⟨179,0,88⟩,⟨181,0,87⟩,⟨183,0,87⟩,⟨185,0,86⟩,⟨187,0,85⟩,⟨189,0,84⟩,⟨191,0,83⟩,⟨193,0,82⟩,⟨195,0,80⟩,⟨197,0,79⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_9_ok : h3Chunk4_9.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_10 : List PosRun := [⟨198,0,21⟩,⟨199,0,78⟩,⟨200,0,23⟩,⟨201,0,76⟩,⟨202,0,24⟩,⟨203,0,75⟩,⟨204,0,25⟩,⟨205,0,73⟩,⟨206,0,26⟩,⟨207,0,72⟩,⟨208,0,27⟩,⟨209,0,70⟩,⟨210,0,28⟩,⟨211,0,68⟩,⟨212,0,29⟩,⟨213,0,67⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_10_ok : h3Chunk4_10.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_11 : List PosRun := [⟨214,0,30⟩,⟨215,0,65⟩,⟨216,0,30⟩,⟨217,0,63⟩,⟨218,0,30⟩,⟨219,0,61⟩,⟨220,0,30⟩,⟨221,0,59⟩,⟨222,0,30⟩,⟨223,0,56⟩,⟨224,0,30⟩,⟨225,0,54⟩,⟨226,0,30⟩,⟨227,0,51⟩,⟨228,0,30⟩,⟨229,0,49⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_11_ok : h3Chunk4_11.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_12 : List PosRun := [⟨230,0,30⟩,⟨231,0,47⟩,⟨232,0,29⟩,⟨233,0,44⟩,⟨234,0,29⟩,⟨235,0,42⟩,⟨236,0,28⟩,⟨237,0,39⟩,⟨238,0,27⟩,⟨239,0,36⟩,⟨240,0,27⟩,⟨241,0,34⟩,⟨242,0,26⟩,⟨243,0,31⟩,⟨244,0,25⟩,⟨245,0,28⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_12_ok : h3Chunk4_12.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_13 : List PosRun := [⟨246,0,24⟩,⟨247,0,26⟩,⟨248,0,23⟩,⟨249,0,23⟩,⟨250,0,22⟩,⟨252,0,22⟩,⟨254,0,21⟩,⟨316,14,41⟩,⟨318,12,45⟩,⟨320,10,48⟩,⟨322,8,51⟩,⟨324,7,54⟩,⟨326,6,56⟩,⟨328,6,59⟩,⟨330,5,61⟩,⟨332,5,64⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_13_ok : h3Chunk4_13.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_14 : List PosRun := [⟨334,5,66⟩,⟨336,5,68⟩,⟨338,5,70⟩,⟨340,5,72⟩,⟨342,6,74⟩,⟨344,6,76⟩,⟨346,7,78⟩,⟨348,9,80⟩,⟨350,10,82⟩,⟨352,11,83⟩,⟨354,13,85⟩,⟨356,15,87⟩,⟨358,18,88⟩,⟨360,20,90⟩,⟨362,23,91⟩,⟨364,27,93⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_14_ok : h3Chunk4_14.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_15 : List PosRun := [⟨366,30,94⟩,⟨368,33,95⟩,⟨370,38,96⟩,⟨372,47,95⟩,⟨374,54,95⟩,⟨375,0,30⟩,⟨376,61,93⟩,⟨377,0,38⟩,⟨378,66,92⟩,⟨379,0,45⟩,⟨381,0,52⟩,⟨383,0,59⟩,⟨384,0,23⟩,⟨385,0,65⟩,⟨386,0,26⟩,⟨387,0,70⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_15_ok : h3Chunk4_15.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_16 : List PosRun := [⟨388,0,29⟩,⟨389,0,76⟩,⟨390,0,33⟩,⟨391,0,81⟩,⟨392,0,37⟩,⟨393,0,86⟩,⟨394,0,40⟩,⟨395,0,90⟩,⟨396,0,45⟩,⟨397,0,95⟩,⟨398,0,49⟩,⟨399,0,99⟩,⟨400,0,53⟩,⟨401,0,103⟩,⟨402,0,57⟩,⟨403,0,107⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_16_ok : h3Chunk4_16.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_17 : List PosRun := [⟨404,0,61⟩,⟨405,0,111⟩,⟨406,0,64⟩,⟨407,0,114⟩,⟨408,0,66⟩,⟨409,0,118⟩,⟨410,0,68⟩,⟨411,0,121⟩,⟨412,0,69⟩,⟨413,0,124⟩,⟨414,0,70⟩,⟨415,0,127⟩,⟨416,0,70⟩,⟨417,0,130⟩,⟨418,0,70⟩,⟨419,0,133⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_17_ok : h3Chunk4_17.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_18 : List PosRun := [⟨420,0,69⟩,⟨421,0,135⟩,⟨422,0,67⟩,⟨423,0,138⟩,⟨424,0,65⟩,⟨425,0,140⟩,⟨426,0,63⟩,⟨427,0,142⟩,⟨428,0,61⟩,⟨429,0,144⟩,⟨430,0,59⟩,⟨431,0,146⟩,⟨432,0,57⟩,⟨433,0,148⟩,⟨434,0,55⟩,⟨435,0,149⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_18_ok : h3Chunk4_18.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_19 : List PosRun := [⟨436,0,52⟩,⟨437,0,151⟩,⟨438,0,50⟩,⟨439,0,152⟩,⟨440,0,47⟩,⟨441,0,154⟩,⟨442,0,45⟩,⟨443,0,155⟩,⟨444,0,42⟩,⟨445,0,156⟩,⟨446,0,39⟩,⟨447,0,157⟩,⟨448,0,36⟩,⟨449,0,157⟩,⟨450,0,33⟩,⟨451,0,158⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_19_ok : h3Chunk4_19.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_20 : List PosRun := [⟨452,0,30⟩,⟨453,0,158⟩,⟨454,0,27⟩,⟨455,0,159⟩,⟨456,0,24⟩,⟨457,0,159⟩,⟨459,0,159⟩,⟨461,0,159⟩,⟨463,0,159⟩,⟨465,0,159⟩,⟨467,0,158⟩,⟨469,0,158⟩,⟨471,7,157⟩,⟨473,17,156⟩,⟨475,24,155⟩,⟨477,28,154⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_20_ok : h3Chunk4_20.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_21 : List PosRun := [⟨478,0,24⟩,⟨479,31,152⟩,⟨480,0,29⟩,⟨481,32,150⟩,⟨482,0,33⟩,⟨483,0,25⟩,⟨483,30,149⟩,⟨484,0,36⟩,⟨485,0,36⟩,⟨485,37,73⟩,⟨485,74,147⟩,⟨486,0,39⟩,⟨487,0,36⟩,⟨487,37,72⟩,⟨487,73,145⟩,⟨488,0,41⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_21_ok : h3Chunk4_21.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_22 : List PosRun := [⟨489,0,35⟩,⟨489,36,71⟩,⟨489,72,142⟩,⟨490,0,43⟩,⟨491,0,35⟩,⟨491,36,70⟩,⟨491,71,140⟩,⟨492,0,45⟩,⟨493,0,34⟩,⟨493,35,68⟩,⟨493,69,137⟩,⟨494,0,46⟩,⟨495,0,67⟩,⟨495,68,135⟩,⟨496,0,47⟩,⟨497,0,66⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_22_ok : h3Chunk4_22.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_23 : List PosRun := [⟨497,67,132⟩,⟨498,0,48⟩,⟨499,0,64⟩,⟨499,65,129⟩,⟨500,0,48⟩,⟨501,0,62⟩,⟨501,63,125⟩,⟨502,0,48⟩,⟨503,0,61⟩,⟨503,62,122⟩,⟨504,0,49⟩,⟨505,0,59⟩,⟨505,60,118⟩,⟨506,0,48⟩,⟨507,0,56⟩,⟨507,57,113⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_23_ok : h3Chunk4_23.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Chunk4_24 : List PosRun := [⟨508,0,48⟩,⟨509,0,54⟩,⟨509,55,108⟩,⟨510,0,47⟩,⟨511,0,51⟩,⟨511,52,102⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk4_24_ok : h3Chunk4_24.all (directCheckCached h3CertifiedBox4) = true := by decide +kernel
def h3Certificate4 : List PosRun := ((((h3Chunk4_0 ++ (h3Chunk4_1 ++ h3Chunk4_2)) ++ (h3Chunk4_3 ++ (h3Chunk4_4 ++ h3Chunk4_5))) ++ ((h3Chunk4_6 ++ (h3Chunk4_7 ++ h3Chunk4_8)) ++ (h3Chunk4_9 ++ (h3Chunk4_10 ++ h3Chunk4_11)))) ++ (((h3Chunk4_12 ++ (h3Chunk4_13 ++ h3Chunk4_14)) ++ (h3Chunk4_15 ++ (h3Chunk4_16 ++ h3Chunk4_17))) ++ ((h3Chunk4_18 ++ (h3Chunk4_19 ++ h3Chunk4_20)) ++ ((h3Chunk4_21 ++ h3Chunk4_22) ++ (h3Chunk4_23 ++ h3Chunk4_24)))))

set_option maxHeartbeats 0 in
theorem h3Structure4 : (structurallyValid 0 h3Certificate4 && decide (25992 ≤ runCount h3Certificate4)) = true := by
  decide +kernel
theorem h3Verified4 : directVerify h3CertifiedBox4 h3Certificate4 = true := by
  have hc : h3Certificate4.all (directCheckCached h3CertifiedBox4) = true := by
    simp only [h3Certificate4,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h3Chunk4_0_ok,⟨h3Chunk4_1_ok,h3Chunk4_2_ok⟩⟩,⟨h3Chunk4_3_ok,⟨h3Chunk4_4_ok,h3Chunk4_5_ok⟩⟩⟩,⟨⟨h3Chunk4_6_ok,⟨h3Chunk4_7_ok,h3Chunk4_8_ok⟩⟩,⟨h3Chunk4_9_ok,⟨h3Chunk4_10_ok,h3Chunk4_11_ok⟩⟩⟩⟩,⟨⟨⟨h3Chunk4_12_ok,⟨h3Chunk4_13_ok,h3Chunk4_14_ok⟩⟩,⟨h3Chunk4_15_ok,⟨h3Chunk4_16_ok,h3Chunk4_17_ok⟩⟩⟩,⟨⟨h3Chunk4_18_ok,⟨h3Chunk4_19_ok,h3Chunk4_20_ok⟩⟩,⟨⟨h3Chunk4_21_ok,h3Chunk4_22_ok⟩,⟨h3Chunk4_23_ok,h3Chunk4_24_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h3Structure4,Bool.true_and]
  have he : directCheckCached h3CertifiedBox4 = directCheck h3CertifiedBox4 := funext (directCheckCached_eq h3CertifiedBox4)
  exact (congrArg (fun f => h3Certificate4.all f = true) he).mp hc
def h3CertifiedBox5 : H4Box := h3Box 2 1 4 1 0 2
def h3Chunk5_0 : List PosRun := [⟨0,0,61⟩,⟨1,0,43⟩,⟨2,0,54⟩,⟨3,0,41⟩,⟨4,0,50⟩,⟨5,0,39⟩,⟨6,0,48⟩,⟨7,0,37⟩,⟨8,0,45⟩,⟨9,0,35⟩,⟨10,0,43⟩,⟨11,0,34⟩,⟨12,0,41⟩,⟨13,0,32⟩,⟨14,0,39⟩,⟨15,0,30⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_0_ok : h3Chunk5_0.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_1 : List PosRun := [⟨16,0,37⟩,⟨17,0,29⟩,⟨18,0,35⟩,⟨19,0,28⟩,⟨20,0,34⟩,⟨21,0,27⟩,⟨22,0,33⟩,⟨23,0,27⟩,⟨24,0,31⟩,⟨25,0,26⟩,⟨26,0,29⟩,⟨27,0,24⟩,⟨28,0,27⟩,⟨29,0,24⟩,⟨30,0,25⟩,⟨31,0,23⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_1_ok : h3Chunk5_1.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_2 : List PosRun := [⟨32,0,23⟩,⟨33,0,22⟩,⟨34,0,21⟩,⟨35,0,22⟩,⟨36,0,20⟩,⟨37,0,22⟩,⟨38,0,19⟩,⟨39,0,22⟩,⟨41,0,22⟩,⟨43,0,22⟩,⟨45,0,22⟩,⟨47,0,21⟩,⟨49,0,21⟩,⟨51,0,19⟩,⟨53,0,18⟩,⟨54,62,98⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_2_ok : h3Chunk5_2.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_3 : List PosRun := [⟨56,52,104⟩,⟨58,43,109⟩,⟨60,32,113⟩,⟨62,23,116⟩,⟨64,18,118⟩,⟨66,13,120⟩,⟨68,8,122⟩,⟨70,3,123⟩,⟨72,0,125⟩,⟨74,0,126⟩,⟨76,0,127⟩,⟨78,0,127⟩,⟨80,0,128⟩,⟨82,0,129⟩,⟨84,0,129⟩,⟨86,0,129⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_3_ok : h3Chunk5_3.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_4 : List PosRun := [⟨88,0,129⟩,⟨90,0,129⟩,⟨91,0,20⟩,⟨92,0,129⟩,⟨93,0,22⟩,⟨94,0,129⟩,⟨95,0,24⟩,⟨96,0,128⟩,⟨97,0,26⟩,⟨98,0,128⟩,⟨99,0,29⟩,⟨100,0,127⟩,⟨101,0,31⟩,⟨102,0,126⟩,⟨103,0,33⟩,⟨104,0,125⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_4_ok : h3Chunk5_4.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_5 : List PosRun := [⟨105,0,35⟩,⟨106,0,124⟩,⟨107,0,37⟩,⟨108,0,123⟩,⟨109,0,39⟩,⟨110,0,121⟩,⟨111,0,41⟩,⟨112,0,120⟩,⟨113,0,43⟩,⟨114,0,118⟩,⟨115,0,45⟩,⟨116,0,115⟩,⟨117,0,46⟩,⟨118,0,113⟩,⟨119,0,47⟩,⟨120,0,111⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_5_ok : h3Chunk5_5.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_6 : List PosRun := [⟨121,0,49⟩,⟨122,0,108⟩,⟨123,0,49⟩,⟨124,0,106⟩,⟨125,0,50⟩,⟨126,0,103⟩,⟨127,0,51⟩,⟨128,0,100⟩,⟨129,0,51⟩,⟨130,0,97⟩,⟨131,0,52⟩,⟨132,0,94⟩,⟨133,0,52⟩,⟨134,0,90⟩,⟨135,0,51⟩,⟨136,0,87⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_6_ok : h3Chunk5_6.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_7 : List PosRun := [⟨137,0,50⟩,⟨138,0,83⟩,⟨139,0,49⟩,⟨140,0,79⟩,⟨141,0,47⟩,⟨142,0,75⟩,⟨143,0,44⟩,⟨144,0,71⟩,⟨145,0,39⟩,⟨146,0,66⟩,⟨147,0,35⟩,⟨147,59,84⟩,⟨148,0,62⟩,⟨149,0,30⟩,⟨149,56,89⟩,⟨150,0,57⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_7_ok : h3Chunk5_7.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_8 : List PosRun := [⟨151,0,25⟩,⟨151,53,92⟩,⟨152,0,51⟩,⟨153,0,21⟩,⟨153,50,95⟩,⟨154,0,45⟩,⟨155,47,97⟩,⟨156,0,38⟩,⟨157,45,98⟩,⟨158,0,30⟩,⟨159,41,99⟩,⟨160,0,20⟩,⟨161,36,100⟩,⟨163,28,101⟩,⟨165,21,101⟩,⟨167,15,100⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_8_ok : h3Chunk5_8.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_9 : List PosRun := [⟨169,8,99⟩,⟨171,2,98⟩,⟨173,0,98⟩,⟨175,0,97⟩,⟨177,0,96⟩,⟨179,0,95⟩,⟨181,0,94⟩,⟨183,0,93⟩,⟨185,0,92⟩,⟨186,0,20⟩,⟨187,0,91⟩,⟨188,0,22⟩,⟨189,0,90⟩,⟨190,0,24⟩,⟨191,0,89⟩,⟨192,0,26⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_9_ok : h3Chunk5_9.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_10 : List PosRun := [⟨193,0,87⟩,⟨194,0,27⟩,⟨195,0,86⟩,⟨196,0,29⟩,⟨197,0,84⟩,⟨198,0,30⟩,⟨199,0,83⟩,⟨200,0,31⟩,⟨201,0,81⟩,⟨202,0,33⟩,⟨203,0,80⟩,⟨204,0,34⟩,⟨205,0,78⟩,⟨206,0,35⟩,⟨207,0,76⟩,⟨208,0,35⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_10_ok : h3Chunk5_10.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_11 : List PosRun := [⟨209,0,74⟩,⟨210,0,36⟩,⟨211,0,73⟩,⟨212,0,37⟩,⟨213,0,71⟩,⟨214,0,37⟩,⟨215,0,69⟩,⟨216,0,38⟩,⟨217,0,66⟩,⟨218,0,38⟩,⟨219,0,64⟩,⟨220,0,38⟩,⟨221,0,61⟩,⟨222,0,37⟩,⟨223,0,59⟩,⟨224,0,37⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_11_ok : h3Chunk5_11.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_12 : List PosRun := [⟨225,0,56⟩,⟨226,0,37⟩,⟨227,0,54⟩,⟨228,0,36⟩,⟨229,0,51⟩,⟨230,0,36⟩,⟨231,0,48⟩,⟨232,0,35⟩,⟨233,0,46⟩,⟨234,0,34⟩,⟨235,0,43⟩,⟨236,0,33⟩,⟨237,0,40⟩,⟨238,0,32⟩,⟨239,0,37⟩,⟨240,0,31⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_12_ok : h3Chunk5_12.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_13 : List PosRun := [⟨241,0,34⟩,⟨242,0,30⟩,⟨243,0,31⟩,⟨244,0,29⟩,⟨245,0,29⟩,⟨246,0,28⟩,⟨247,0,26⟩,⟨248,0,27⟩,⟨249,0,23⟩,⟨250,0,26⟩,⟨251,0,20⟩,⟨252,0,25⟩,⟨254,0,24⟩,⟨256,0,23⟩,⟨258,0,20⟩,⟨318,13,39⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_13_ok : h3Chunk5_13.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_14 : List PosRun := [⟨320,10,43⟩,⟨322,7,47⟩,⟨324,5,51⟩,⟨326,3,54⟩,⟨328,1,57⟩,⟨330,0,60⟩,⟨332,0,63⟩,⟨334,0,65⟩,⟨336,0,68⟩,⟨338,0,70⟩,⟨340,0,72⟩,⟨342,0,75⟩,⟨344,0,77⟩,⟨346,0,79⟩,⟨348,1,81⟩,⟨350,2,83⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_14_ok : h3Chunk5_14.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_15 : List PosRun := [⟨352,4,85⟩,⟨354,6,87⟩,⟨356,8,89⟩,⟨358,11,90⟩,⟨360,15,92⟩,⟨362,18,93⟩,⟨364,22,95⟩,⟨366,26,96⟩,⟨368,31,97⟩,⟨370,40,97⟩,⟨372,47,97⟩,⟨373,0,25⟩,⟨374,53,96⟩,⟨375,0,33⟩,⟨376,58,95⟩,⟨377,0,40⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_15_ok : h3Chunk5_15.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_16 : List PosRun := [⟨378,62,94⟩,⟨379,0,47⟩,⟨380,66,93⟩,⟨381,0,53⟩,⟨382,0,21⟩,⟨382,69,91⟩,⟨383,0,59⟩,⟨384,0,25⟩,⟨385,0,64⟩,⟨386,0,29⟩,⟨387,0,69⟩,⟨388,0,34⟩,⟨389,0,74⟩,⟨390,0,39⟩,⟨391,0,79⟩,⟨392,0,45⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_16_ok : h3Chunk5_16.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_17 : List PosRun := [⟨393,0,83⟩,⟨394,0,53⟩,⟨395,0,88⟩,⟨396,0,62⟩,⟨397,0,92⟩,⟨398,0,69⟩,⟨399,0,96⟩,⟨400,0,72⟩,⟨401,0,100⟩,⟨402,0,74⟩,⟨403,0,104⟩,⟨404,0,75⟩,⟨405,0,107⟩,⟨406,0,76⟩,⟨407,0,111⟩,⟨408,0,77⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_17_ok : h3Chunk5_17.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_18 : List PosRun := [⟨409,0,114⟩,⟨410,0,77⟩,⟨411,0,117⟩,⟨412,0,77⟩,⟨413,0,120⟩,⟨414,0,76⟩,⟨415,0,123⟩,⟨416,0,76⟩,⟨417,0,126⟩,⟨418,0,75⟩,⟨419,0,129⟩,⟨420,0,73⟩,⟨421,0,131⟩,⟨422,0,70⟩,⟨423,0,133⟩,⟨424,0,68⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_18_ok : h3Chunk5_18.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_19 : List PosRun := [⟨425,0,135⟩,⟨426,0,65⟩,⟨427,0,137⟩,⟨428,0,63⟩,⟨429,0,139⟩,⟨430,0,60⟩,⟨431,0,140⟩,⟨432,0,58⟩,⟨433,0,142⟩,⟨434,0,55⟩,⟨435,0,143⟩,⟨436,0,52⟩,⟨437,0,145⟩,⟨438,0,50⟩,⟨439,0,146⟩,⟨440,0,47⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_19_ok : h3Chunk5_19.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_20 : List PosRun := [⟨441,0,147⟩,⟨442,0,44⟩,⟨443,0,148⟩,⟨444,0,41⟩,⟨445,0,149⟩,⟨446,0,38⟩,⟨447,0,149⟩,⟨448,0,35⟩,⟨449,0,150⟩,⟨450,0,32⟩,⟨451,0,150⟩,⟨452,0,28⟩,⟨453,0,151⟩,⟨454,0,25⟩,⟨455,0,151⟩,⟨456,0,22⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_20_ok : h3Chunk5_20.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_21 : List PosRun := [⟨457,0,151⟩,⟨459,0,151⟩,⟨461,0,151⟩,⟨463,0,151⟩,⟨465,0,150⟩,⟨467,0,150⟩,⟨469,3,149⟩,⟨471,14,148⟩,⟨473,21,147⟩,⟨475,26,145⟩,⟨476,0,22⟩,⟨477,29,144⟩,⟨478,0,26⟩,⟨479,30,142⟩,⟨480,0,30⟩,⟨481,0,24⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_21_ok : h3Chunk5_21.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_22 : List PosRun := [⟨481,27,140⟩,⟨482,0,33⟩,⟨483,0,34⟩,⟨483,35,69⟩,⟨483,70,138⟩,⟨484,0,36⟩,⟨485,0,34⟩,⟨485,35,68⟩,⟨485,69,136⟩,⟨486,0,39⟩,⟨487,0,33⟩,⟨487,34,67⟩,⟨487,68,134⟩,⟨488,0,41⟩,⟨489,0,33⟩,⟨489,34,66⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_22_ok : h3Chunk5_22.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_23 : List PosRun := [⟨489,67,132⟩,⟨490,0,42⟩,⟨491,0,64⟩,⟨491,65,129⟩,⟨492,0,44⟩,⟨493,0,63⟩,⟨493,64,126⟩,⟨494,0,45⟩,⟨495,0,61⟩,⟨495,62,123⟩,⟨496,0,46⟩,⟨497,0,60⟩,⟨497,61,120⟩,⟨498,0,46⟩,⟨499,0,58⟩,⟨499,59,117⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_23_ok : h3Chunk5_23.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_24 : List PosRun := [⟨500,0,46⟩,⟨501,0,56⟩,⟨501,57,113⟩,⟨502,0,46⟩,⟨503,0,54⟩,⟨503,55,109⟩,⟨504,0,46⟩,⟨505,0,52⟩,⟨505,53,104⟩,⟨506,0,46⟩,⟨507,0,49⟩,⟨507,50,99⟩,⟨508,0,45⟩,⟨509,0,46⟩,⟨509,47,92⟩,⟨510,0,44⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_24_ok : h3Chunk5_24.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Chunk5_25 : List PosRun := [⟨511,0,41⟩,⟨511,42,82⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk5_25_ok : h3Chunk5_25.all (directCheckCached h3CertifiedBox5) = true := by decide +kernel
def h3Certificate5 : List PosRun := ((((h3Chunk5_0 ++ (h3Chunk5_1 ++ h3Chunk5_2)) ++ (h3Chunk5_3 ++ (h3Chunk5_4 ++ h3Chunk5_5))) ++ ((h3Chunk5_6 ++ (h3Chunk5_7 ++ h3Chunk5_8)) ++ ((h3Chunk5_9 ++ h3Chunk5_10) ++ (h3Chunk5_11 ++ h3Chunk5_12)))) ++ (((h3Chunk5_13 ++ (h3Chunk5_14 ++ h3Chunk5_15)) ++ (h3Chunk5_16 ++ (h3Chunk5_17 ++ h3Chunk5_18))) ++ ((h3Chunk5_19 ++ (h3Chunk5_20 ++ h3Chunk5_21)) ++ ((h3Chunk5_22 ++ h3Chunk5_23) ++ (h3Chunk5_24 ++ h3Chunk5_25)))))

set_option maxHeartbeats 0 in
theorem h3Structure5 : (structurallyValid 0 h3Certificate5 && decide (25992 ≤ runCount h3Certificate5)) = true := by
  decide +kernel
theorem h3Verified5 : directVerify h3CertifiedBox5 h3Certificate5 = true := by
  have hc : h3Certificate5.all (directCheckCached h3CertifiedBox5) = true := by
    simp only [h3Certificate5,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h3Chunk5_0_ok,⟨h3Chunk5_1_ok,h3Chunk5_2_ok⟩⟩,⟨h3Chunk5_3_ok,⟨h3Chunk5_4_ok,h3Chunk5_5_ok⟩⟩⟩,⟨⟨h3Chunk5_6_ok,⟨h3Chunk5_7_ok,h3Chunk5_8_ok⟩⟩,⟨⟨h3Chunk5_9_ok,h3Chunk5_10_ok⟩,⟨h3Chunk5_11_ok,h3Chunk5_12_ok⟩⟩⟩⟩,⟨⟨⟨h3Chunk5_13_ok,⟨h3Chunk5_14_ok,h3Chunk5_15_ok⟩⟩,⟨h3Chunk5_16_ok,⟨h3Chunk5_17_ok,h3Chunk5_18_ok⟩⟩⟩,⟨⟨h3Chunk5_19_ok,⟨h3Chunk5_20_ok,h3Chunk5_21_ok⟩⟩,⟨⟨h3Chunk5_22_ok,h3Chunk5_23_ok⟩,⟨h3Chunk5_24_ok,h3Chunk5_25_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h3Structure5,Bool.true_and]
  have he : directCheckCached h3CertifiedBox5 = directCheck h3CertifiedBox5 := funext (directCheckCached_eq h3CertifiedBox5)
  exact (congrArg (fun f => h3Certificate5.all f = true) he).mp hc
def h3CertifiedBox6 : H4Box := h3Box 2 2 4 1 0 3
def h3Chunk6_0 : List PosRun := [⟨0,0,46⟩,⟨0,47,92⟩,⟨1,0,51⟩,⟨2,0,75⟩,⟨3,0,50⟩,⟨4,0,66⟩,⟨5,0,48⟩,⟨6,0,61⟩,⟨7,0,47⟩,⟨8,0,58⟩,⟨9,0,45⟩,⟨10,0,55⟩,⟨11,0,43⟩,⟨12,0,52⟩,⟨13,0,42⟩,⟨14,0,50⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_0_ok : h3Chunk6_0.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_1 : List PosRun := [⟨15,0,40⟩,⟨16,0,48⟩,⟨17,0,38⟩,⟨18,0,46⟩,⟨19,0,37⟩,⟨20,0,44⟩,⟨21,0,36⟩,⟨22,0,42⟩,⟨23,0,34⟩,⟨24,0,40⟩,⟨25,0,33⟩,⟨26,0,39⟩,⟨27,0,32⟩,⟨28,0,37⟩,⟨29,0,32⟩,⟨30,0,35⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_1_ok : h3Chunk6_1.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_2 : List PosRun := [⟨31,0,31⟩,⟨32,0,34⟩,⟨33,0,30⟩,⟨34,0,32⟩,⟨35,0,29⟩,⟨36,0,30⟩,⟨37,0,29⟩,⟨38,0,28⟩,⟨39,0,28⟩,⟨40,0,26⟩,⟨41,0,28⟩,⟨42,0,24⟩,⟨43,0,27⟩,⟨44,0,22⟩,⟨45,0,27⟩,⟨46,0,20⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_2_ok : h3Chunk6_2.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_3 : List PosRun := [⟨47,0,26⟩,⟨49,0,25⟩,⟨51,0,23⟩,⟨52,73,100⟩,⟨53,0,21⟩,⟨54,62,107⟩,⟨55,0,19⟩,⟨56,53,113⟩,⟨58,44,117⟩,⟨60,35,120⟩,⟨62,27,123⟩,⟨64,22,126⟩,⟨66,17,128⟩,⟨68,13,129⟩,⟨70,8,130⟩,⟨72,3,132⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_3_ok : h3Chunk6_3.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_4 : List PosRun := [⟨74,0,133⟩,⟨76,0,134⟩,⟨78,0,134⟩,⟨80,0,135⟩,⟨82,0,136⟩,⟨84,0,136⟩,⟨86,0,136⟩,⟨88,0,136⟩,⟨90,0,136⟩,⟨91,0,19⟩,⟨92,0,136⟩,⟨93,0,21⟩,⟨94,0,136⟩,⟨95,0,24⟩,⟨96,0,135⟩,⟨97,0,26⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_4_ok : h3Chunk6_4.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_5 : List PosRun := [⟨98,0,134⟩,⟨99,0,28⟩,⟨100,0,134⟩,⟨101,0,30⟩,⟨102,0,133⟩,⟨103,0,32⟩,⟨104,0,132⟩,⟨105,0,34⟩,⟨106,0,130⟩,⟨107,0,36⟩,⟨108,0,129⟩,⟨109,0,37⟩,⟨110,0,127⟩,⟨111,0,39⟩,⟨112,0,126⟩,⟨113,0,41⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_5_ok : h3Chunk6_5.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_6 : List PosRun := [⟨114,0,124⟩,⟨115,0,42⟩,⟨116,0,121⟩,⟨117,0,43⟩,⟨118,0,119⟩,⟨119,0,43⟩,⟨120,0,117⟩,⟨121,0,44⟩,⟨122,0,114⟩,⟨123,0,44⟩,⟨124,0,112⟩,⟨125,0,45⟩,⟨126,0,109⟩,⟨127,0,45⟩,⟨128,0,106⟩,⟨129,0,44⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_6_ok : h3Chunk6_6.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_7 : List PosRun := [⟨130,0,102⟩,⟨131,0,44⟩,⟨132,0,99⟩,⟨133,0,43⟩,⟨134,0,95⟩,⟨135,0,42⟩,⟨136,0,92⟩,⟨137,0,40⟩,⟨138,0,88⟩,⟨139,0,38⟩,⟨140,0,84⟩,⟨141,0,36⟩,⟨142,0,80⟩,⟨143,0,34⟩,⟨144,0,75⟩,⟨145,0,31⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_7_ok : h3Chunk6_7.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_8 : List PosRun := [⟨146,0,70⟩,⟨147,0,28⟩,⟨148,0,65⟩,⟨149,0,25⟩,⟨150,0,60⟩,⟨151,0,22⟩,⟨152,0,54⟩,⟨153,0,19⟩,⟨153,64,84⟩,⟨154,0,48⟩,⟨155,58,87⟩,⟨156,0,41⟩,⟨157,53,90⟩,⟨158,0,32⟩,⟨159,48,91⟩,⟨160,0,22⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_8_ok : h3Chunk6_8.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_9 : List PosRun := [⟨161,42,93⟩,⟨163,34,94⟩,⟨165,27,94⟩,⟨167,22,94⟩,⟨169,17,93⟩,⟨171,11,93⟩,⟨173,5,92⟩,⟨175,1,91⟩,⟨177,0,91⟩,⟨179,0,90⟩,⟨181,0,89⟩,⟨183,0,89⟩,⟨185,0,88⟩,⟨187,0,87⟩,⟨189,0,86⟩,⟨190,0,18⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_9_ok : h3Chunk6_9.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_10 : List PosRun := [⟨191,0,85⟩,⟨192,0,20⟩,⟨193,0,84⟩,⟨194,0,21⟩,⟨195,0,83⟩,⟨196,0,23⟩,⟨197,0,81⟩,⟨198,0,25⟩,⟨199,0,80⟩,⟨200,0,26⟩,⟨201,0,79⟩,⟨202,0,27⟩,⟨203,0,77⟩,⟨204,0,29⟩,⟨205,0,76⟩,⟨206,0,30⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_10_ok : h3Chunk6_10.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_11 : List PosRun := [⟨207,0,74⟩,⟨208,0,31⟩,⟨209,0,73⟩,⟨210,0,32⟩,⟨211,0,71⟩,⟨212,0,33⟩,⟨213,0,69⟩,⟨214,0,34⟩,⟨215,0,68⟩,⟨216,0,34⟩,⟨217,0,65⟩,⟨218,0,34⟩,⟨219,0,63⟩,⟨220,0,35⟩,⟨221,0,61⟩,⟨222,0,35⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_11_ok : h3Chunk6_11.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_12 : List PosRun := [⟨223,0,59⟩,⟨224,0,35⟩,⟨225,0,56⟩,⟨226,0,35⟩,⟨227,0,54⟩,⟨228,0,35⟩,⟨229,0,52⟩,⟨230,0,35⟩,⟨231,0,49⟩,⟨232,0,34⟩,⟨233,0,47⟩,⟨234,0,34⟩,⟨235,0,44⟩,⟨236,0,34⟩,⟨237,0,42⟩,⟨238,0,33⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_12_ok : h3Chunk6_12.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_13 : List PosRun := [⟨239,0,39⟩,⟨240,0,32⟩,⟨241,0,36⟩,⟨242,0,32⟩,⟨243,0,34⟩,⟨244,0,31⟩,⟨245,0,31⟩,⟨246,0,30⟩,⟨247,0,28⟩,⟨248,0,30⟩,⟨249,0,25⟩,⟨250,0,29⟩,⟨251,0,22⟩,⟨252,0,28⟩,⟨253,0,19⟩,⟨254,0,28⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_13_ok : h3Chunk6_13.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_14 : List PosRun := [⟨256,0,27⟩,⟨258,0,25⟩,⟨260,0,23⟩,⟨262,0,22⟩,⟨277,0,18⟩,⟨279,0,19⟩,⟨281,0,18⟩,⟨328,22,45⟩,⟨330,20,49⟩,⟨332,18,53⟩,⟨334,17,56⟩,⟨336,16,59⟩,⟨338,15,61⟩,⟨340,15,64⟩,⟨342,15,66⟩,⟨344,15,69⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_14_ok : h3Chunk6_14.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_15 : List PosRun := [⟨346,16,71⟩,⟨348,16,73⟩,⟨350,17,75⟩,⟨352,19,77⟩,⟨354,20,79⟩,⟨356,22,81⟩,⟨358,24,83⟩,⟨360,27,85⟩,⟨362,29,87⟩,⟨364,32,88⟩,⟨366,34,90⟩,⟨368,39,91⟩,⟨370,47,90⟩,⟨372,55,89⟩,⟨373,0,27⟩,⟨374,62,88⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_15_ok : h3Chunk6_15.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_16 : List PosRun := [⟨375,0,36⟩,⟨377,0,44⟩,⟨379,0,50⟩,⟨381,0,57⟩,⟨382,0,21⟩,⟨383,0,63⟩,⟨384,0,24⟩,⟨385,0,69⟩,⟨386,0,27⟩,⟨387,0,74⟩,⟨388,0,30⟩,⟨389,0,79⟩,⟨390,0,34⟩,⟨391,0,84⟩,⟨392,0,37⟩,⟨393,0,89⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_16_ok : h3Chunk6_16.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_17 : List PosRun := [⟨394,0,41⟩,⟨395,0,93⟩,⟨396,0,45⟩,⟨397,0,97⟩,⟨398,0,49⟩,⟨399,0,101⟩,⟨400,0,53⟩,⟨401,0,105⟩,⟨402,0,56⟩,⟨403,0,109⟩,⟨404,0,59⟩,⟨405,0,113⟩,⟨406,0,62⟩,⟨407,0,116⟩,⟨408,0,64⟩,⟨409,0,120⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_17_ok : h3Chunk6_17.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_18 : List PosRun := [⟨410,0,66⟩,⟨411,0,123⟩,⟨412,0,67⟩,⟨413,0,126⟩,⟨414,0,68⟩,⟨415,0,129⟩,⟨416,0,68⟩,⟨417,0,132⟩,⟨418,0,68⟩,⟨419,0,135⟩,⟨420,0,68⟩,⟨421,0,137⟩,⟨422,0,66⟩,⟨423,0,140⟩,⟨424,0,64⟩,⟨425,0,142⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_18_ok : h3Chunk6_18.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_19 : List PosRun := [⟨426,0,62⟩,⟨427,0,144⟩,⟨428,0,60⟩,⟨429,0,146⟩,⟨430,0,58⟩,⟨431,0,148⟩,⟨432,0,56⟩,⟨433,0,149⟩,⟨434,0,54⟩,⟨435,0,151⟩,⟨436,0,51⟩,⟨437,0,152⟩,⟨438,0,49⟩,⟨439,0,154⟩,⟨440,0,46⟩,⟨441,0,155⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_19_ok : h3Chunk6_19.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_20 : List PosRun := [⟨442,0,43⟩,⟨443,0,156⟩,⟨444,0,41⟩,⟨445,0,157⟩,⟨446,0,38⟩,⟨447,0,158⟩,⟨448,0,35⟩,⟨449,0,158⟩,⟨450,0,32⟩,⟨451,0,159⟩,⟨452,0,28⟩,⟨453,0,159⟩,⟨454,0,25⟩,⟨455,0,160⟩,⟨456,0,22⟩,⟨457,0,160⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_20_ok : h3Chunk6_20.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_21 : List PosRun := [⟨459,0,160⟩,⟨461,0,160⟩,⟨463,0,160⟩,⟨465,0,159⟩,⟨467,0,159⟩,⟨469,5,158⟩,⟨471,15,157⟩,⟨473,23,156⟩,⟨475,27,155⟩,⟨476,0,24⟩,⟨477,30,154⟩,⟨478,0,29⟩,⟨479,31,152⟩,⟨480,0,33⟩,⟨481,38,75⟩,⟨481,76,150⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_21_ok : h3Chunk6_21.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_22 : List PosRun := [⟨482,0,37⟩,⟨483,0,37⟩,⟨483,38,74⟩,⟨483,75,149⟩,⟨484,0,40⟩,⟨485,0,36⟩,⟨485,37,73⟩,⟨485,74,147⟩,⟨486,0,43⟩,⟨487,0,36⟩,⟨487,37,72⟩,⟨487,73,144⟩,⟨488,0,45⟩,⟨489,0,35⟩,⟨489,36,71⟩,⟨489,72,142⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_22_ok : h3Chunk6_22.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_23 : List PosRun := [⟨490,0,47⟩,⟨491,0,70⟩,⟨491,71,140⟩,⟨492,0,49⟩,⟨493,0,68⟩,⟨493,69,137⟩,⟨494,0,50⟩,⟨495,0,67⟩,⟨495,68,134⟩,⟨496,0,51⟩,⟨497,0,65⟩,⟨497,66,131⟩,⟨498,0,52⟩,⟨499,0,64⟩,⟨499,65,128⟩,⟨500,0,53⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_23_ok : h3Chunk6_23.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_24 : List PosRun := [⟨501,0,62⟩,⟨501,63,125⟩,⟨502,0,53⟩,⟨503,0,60⟩,⟨503,61,121⟩,⟨504,0,53⟩,⟨505,0,58⟩,⟨505,59,117⟩,⟨506,0,53⟩,⟨507,0,56⟩,⟨507,57,113⟩,⟨508,0,53⟩,⟨509,0,54⟩,⟨509,55,108⟩,⟨510,0,52⟩,⟨511,0,50⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_24_ok : h3Chunk6_24.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Chunk6_25 : List PosRun := [⟨511,51,101⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk6_25_ok : h3Chunk6_25.all (directCheckCached h3CertifiedBox6) = true := by decide +kernel
def h3Certificate6 : List PosRun := ((((h3Chunk6_0 ++ (h3Chunk6_1 ++ h3Chunk6_2)) ++ (h3Chunk6_3 ++ (h3Chunk6_4 ++ h3Chunk6_5))) ++ ((h3Chunk6_6 ++ (h3Chunk6_7 ++ h3Chunk6_8)) ++ ((h3Chunk6_9 ++ h3Chunk6_10) ++ (h3Chunk6_11 ++ h3Chunk6_12)))) ++ (((h3Chunk6_13 ++ (h3Chunk6_14 ++ h3Chunk6_15)) ++ (h3Chunk6_16 ++ (h3Chunk6_17 ++ h3Chunk6_18))) ++ ((h3Chunk6_19 ++ (h3Chunk6_20 ++ h3Chunk6_21)) ++ ((h3Chunk6_22 ++ h3Chunk6_23) ++ (h3Chunk6_24 ++ h3Chunk6_25)))))

set_option maxHeartbeats 0 in
theorem h3Structure6 : (structurallyValid 0 h3Certificate6 && decide (25992 ≤ runCount h3Certificate6)) = true := by
  decide +kernel
theorem h3Verified6 : directVerify h3CertifiedBox6 h3Certificate6 = true := by
  have hc : h3Certificate6.all (directCheckCached h3CertifiedBox6) = true := by
    simp only [h3Certificate6,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h3Chunk6_0_ok,⟨h3Chunk6_1_ok,h3Chunk6_2_ok⟩⟩,⟨h3Chunk6_3_ok,⟨h3Chunk6_4_ok,h3Chunk6_5_ok⟩⟩⟩,⟨⟨h3Chunk6_6_ok,⟨h3Chunk6_7_ok,h3Chunk6_8_ok⟩⟩,⟨⟨h3Chunk6_9_ok,h3Chunk6_10_ok⟩,⟨h3Chunk6_11_ok,h3Chunk6_12_ok⟩⟩⟩⟩,⟨⟨⟨h3Chunk6_13_ok,⟨h3Chunk6_14_ok,h3Chunk6_15_ok⟩⟩,⟨h3Chunk6_16_ok,⟨h3Chunk6_17_ok,h3Chunk6_18_ok⟩⟩⟩,⟨⟨h3Chunk6_19_ok,⟨h3Chunk6_20_ok,h3Chunk6_21_ok⟩⟩,⟨⟨h3Chunk6_22_ok,h3Chunk6_23_ok⟩,⟨h3Chunk6_24_ok,h3Chunk6_25_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h3Structure6,Bool.true_and]
  have he : directCheckCached h3CertifiedBox6 = directCheck h3CertifiedBox6 := funext (directCheckCached_eq h3CertifiedBox6)
  exact (congrArg (fun f => h3Certificate6.all f = true) he).mp hc
def h3CertifiedBox7 : H4Box := h3Box 2 2 4 1 1 3
def h3Chunk7_0 : List PosRun := [⟨0,0,55⟩,⟨1,0,45⟩,⟨2,0,53⟩,⟨3,0,44⟩,⟨4,0,51⟩,⟨5,0,43⟩,⟨6,0,49⟩,⟨7,0,41⟩,⟨8,0,48⟩,⟨9,0,40⟩,⟨10,0,47⟩,⟨11,0,39⟩,⟨12,0,45⟩,⟨13,0,38⟩,⟨14,0,44⟩,⟨15,0,37⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_0_ok : h3Chunk7_0.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_1 : List PosRun := [⟨16,0,43⟩,⟨17,0,37⟩,⟨18,0,41⟩,⟨19,0,36⟩,⟨20,0,40⟩,⟨21,0,35⟩,⟨22,0,39⟩,⟨23,0,35⟩,⟨24,0,37⟩,⟨25,0,34⟩,⟨26,0,36⟩,⟨27,0,34⟩,⟨28,0,34⟩,⟨29,0,33⟩,⟨30,0,32⟩,⟨31,0,33⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_1_ok : h3Chunk7_1.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_2 : List PosRun := [⟨32,0,31⟩,⟨33,0,33⟩,⟨34,0,29⟩,⟨35,0,32⟩,⟨36,0,27⟩,⟨37,0,32⟩,⟨38,0,25⟩,⟨39,0,31⟩,⟨40,0,24⟩,⟨41,0,31⟩,⟨42,0,22⟩,⟨43,0,30⟩,⟨44,0,20⟩,⟨45,0,29⟩,⟨47,0,28⟩,⟨49,0,27⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_2_ok : h3Chunk7_2.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_3 : List PosRun := [⟨50,73,105⟩,⟨51,0,26⟩,⟨52,64,111⟩,⟨53,0,24⟩,⟨54,56,116⟩,⟨55,0,21⟩,⟨56,49,120⟩,⟨58,41,123⟩,⟨60,32,126⟩,⟨62,24,129⟩,⟨64,19,131⟩,⟨66,14,133⟩,⟨68,9,134⟩,⟨70,3,135⟩,⟨72,0,136⟩,⟨74,0,137⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_3_ok : h3Chunk7_3.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_4 : List PosRun := [⟨76,0,138⟩,⟨78,0,138⟩,⟨80,0,139⟩,⟨82,0,139⟩,⟨84,0,139⟩,⟨86,0,139⟩,⟨88,0,139⟩,⟨89,0,21⟩,⟨90,0,139⟩,⟨91,0,23⟩,⟨92,0,139⟩,⟨93,0,25⟩,⟨94,0,138⟩,⟨95,0,28⟩,⟨96,0,138⟩,⟨97,0,30⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_4_ok : h3Chunk7_4.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_5 : List PosRun := [⟨98,0,137⟩,⟨99,0,32⟩,⟨100,0,136⟩,⟨101,0,34⟩,⟨102,0,135⟩,⟨103,0,36⟩,⟨104,0,134⟩,⟨105,0,38⟩,⟨106,0,132⟩,⟨107,0,40⟩,⟨108,0,131⟩,⟨109,0,42⟩,⟨110,0,129⟩,⟨111,0,44⟩,⟨112,0,127⟩,⟨113,0,46⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_5_ok : h3Chunk7_5.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_6 : List PosRun := [⟨114,0,125⟩,⟨115,0,47⟩,⟨116,0,123⟩,⟨117,0,48⟩,⟨118,0,121⟩,⟨119,0,48⟩,⟨120,0,118⟩,⟨121,0,49⟩,⟨122,0,115⟩,⟨123,0,49⟩,⟨124,0,113⟩,⟨125,0,49⟩,⟨126,0,110⟩,⟨127,0,49⟩,⟨128,0,107⟩,⟨129,0,49⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_6_ok : h3Chunk7_6.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_7 : List PosRun := [⟨130,0,103⟩,⟨131,0,48⟩,⟨132,0,100⟩,⟨133,0,47⟩,⟨134,0,96⟩,⟨135,0,46⟩,⟨136,0,93⟩,⟨137,0,44⟩,⟨138,0,89⟩,⟨139,0,42⟩,⟨140,0,85⟩,⟨141,0,39⟩,⟨142,0,80⟩,⟨143,0,36⟩,⟨144,0,76⟩,⟨145,0,33⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_7_ok : h3Chunk7_7.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_8 : List PosRun := [⟨146,0,71⟩,⟨147,0,30⟩,⟨148,0,66⟩,⟨149,0,26⟩,⟨150,0,60⟩,⟨151,0,23⟩,⟨152,0,55⟩,⟨153,61,87⟩,⟨154,0,48⟩,⟨155,57,89⟩,⟨156,0,41⟩,⟨157,52,91⟩,⟨158,0,32⟩,⟨159,48,92⟩,⟨160,0,22⟩,⟨161,42,93⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_8_ok : h3Chunk7_8.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_9 : List PosRun := [⟨163,34,94⟩,⟨165,27,94⟩,⟨167,23,93⟩,⟨169,17,92⟩,⟨171,11,91⟩,⟨173,6,91⟩,⟨175,2,90⟩,⟨177,0,89⟩,⟨179,0,88⟩,⟨181,0,87⟩,⟨183,0,86⟩,⟨185,0,85⟩,⟨187,0,84⟩,⟨189,0,83⟩,⟨191,0,82⟩,⟨193,0,81⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_9_ok : h3Chunk7_9.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_10 : List PosRun := [⟨195,0,80⟩,⟨196,0,20⟩,⟨197,0,78⟩,⟨198,0,21⟩,⟨199,0,77⟩,⟨200,0,23⟩,⟨201,0,75⟩,⟨202,0,24⟩,⟨203,0,74⟩,⟨204,0,25⟩,⟨205,0,72⟩,⟨206,0,26⟩,⟨207,0,71⟩,⟨208,0,27⟩,⟨209,0,69⟩,⟨210,0,27⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_10_ok : h3Chunk7_10.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_11 : List PosRun := [⟨211,0,67⟩,⟨212,0,28⟩,⟨213,0,65⟩,⟨214,0,28⟩,⟨215,0,63⟩,⟨216,0,29⟩,⟨217,0,61⟩,⟨218,0,29⟩,⟨219,0,59⟩,⟨220,0,29⟩,⟨221,0,57⟩,⟨222,0,29⟩,⟨223,0,54⟩,⟨224,0,28⟩,⟨225,0,52⟩,⟨226,0,28⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_11_ok : h3Chunk7_11.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_12 : List PosRun := [⟨227,0,49⟩,⟨228,0,28⟩,⟨229,0,47⟩,⟨230,0,27⟩,⟨231,0,44⟩,⟨232,0,27⟩,⟨233,0,42⟩,⟨234,0,26⟩,⟨235,0,39⟩,⟨236,0,25⟩,⟨237,0,37⟩,⟨238,0,24⟩,⟨239,0,34⟩,⟨240,0,24⟩,⟨241,0,31⟩,⟨242,0,23⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_12_ok : h3Chunk7_12.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_13 : List PosRun := [⟨243,0,29⟩,⟨244,0,22⟩,⟨245,0,26⟩,⟨246,0,21⟩,⟨247,0,23⟩,⟨248,0,20⟩,⟨312,12,38⟩,⟨314,10,42⟩,⟨316,8,46⟩,⟨318,6,49⟩,⟨320,5,52⟩,⟨322,4,55⟩,⟨324,3,57⟩,⟨326,3,60⟩,⟨328,2,62⟩,⟨330,2,64⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_13_ok : h3Chunk7_13.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_14 : List PosRun := [⟨332,2,66⟩,⟨334,2,69⟩,⟨336,2,71⟩,⟨338,3,73⟩,⟨340,3,74⟩,⟨342,4,76⟩,⟨344,5,78⟩,⟨346,6,80⟩,⟨348,8,82⟩,⟨350,9,83⟩,⟨352,11,85⟩,⟨354,13,87⟩,⟨356,16,88⟩,⟨358,19,90⟩,⟨360,22,91⟩,⟨362,25,93⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_14_ok : h3Chunk7_14.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_15 : List PosRun := [⟨364,29,94⟩,⟨366,32,95⟩,⟨368,36,96⟩,⟨370,45,96⟩,⟨372,52,95⟩,⟨373,0,28⟩,⟨374,59,94⟩,⟨375,0,37⟩,⟨376,64,92⟩,⟨377,0,44⟩,⟨379,0,51⟩,⟨381,0,58⟩,⟨382,0,22⟩,⟨383,0,64⟩,⟨384,0,26⟩,⟨385,0,69⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_15_ok : h3Chunk7_15.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_16 : List PosRun := [⟨386,0,29⟩,⟨387,0,75⟩,⟨388,0,33⟩,⟨389,0,80⟩,⟨390,0,36⟩,⟨391,0,85⟩,⟨392,0,40⟩,⟨393,0,89⟩,⟨394,0,45⟩,⟨395,0,94⟩,⟨396,0,49⟩,⟨397,0,98⟩,⟨398,0,53⟩,⟨399,0,102⟩,⟨400,0,58⟩,⟨401,0,106⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_16_ok : h3Chunk7_16.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_17 : List PosRun := [⟨402,0,61⟩,⟨403,0,110⟩,⟨404,0,64⟩,⟨405,0,114⟩,⟨406,0,66⟩,⟨407,0,117⟩,⟨408,0,68⟩,⟨409,0,120⟩,⟨410,0,69⟩,⟨411,0,124⟩,⟨412,0,70⟩,⟨413,0,127⟩,⟨414,0,70⟩,⟨415,0,129⟩,⟨416,0,69⟩,⟨417,0,132⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_17_ok : h3Chunk7_17.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_18 : List PosRun := [⟨418,0,68⟩,⟨419,0,135⟩,⟨420,0,66⟩,⟨421,0,137⟩,⟨422,0,64⟩,⟨423,0,139⟩,⟨424,0,62⟩,⟨425,0,141⟩,⟨426,0,60⟩,⟨427,0,143⟩,⟨428,0,58⟩,⟨429,0,145⟩,⟨430,0,56⟩,⟨431,0,147⟩,⟨432,0,54⟩,⟨433,0,149⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_18_ok : h3Chunk7_18.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_19 : List PosRun := [⟨434,0,52⟩,⟨435,0,150⟩,⟨436,0,49⟩,⟨437,0,151⟩,⟨438,0,47⟩,⟨439,0,153⟩,⟨440,0,44⟩,⟨441,0,154⟩,⟨442,0,41⟩,⟨443,0,155⟩,⟨444,0,39⟩,⟨445,0,156⟩,⟨446,0,36⟩,⟨447,0,156⟩,⟨448,0,33⟩,⟨449,0,157⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_19_ok : h3Chunk7_19.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_20 : List PosRun := [⟨450,0,30⟩,⟨451,0,157⟩,⟨452,0,27⟩,⟨453,0,158⟩,⟨454,0,24⟩,⟨455,0,158⟩,⟨457,0,158⟩,⟨459,0,158⟩,⟨461,0,158⟩,⟨463,0,158⟩,⟨465,0,157⟩,⟨467,0,157⟩,⟨469,6,156⟩,⟨471,16,155⟩,⟨473,23,154⟩,⟨475,28,153⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_20_ok : h3Chunk7_20.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_21 : List PosRun := [⟨476,0,23⟩,⟨477,32,151⟩,⟨478,0,28⟩,⟨479,34,149⟩,⟨480,0,32⟩,⟨481,35,147⟩,⟨482,0,35⟩,⟨483,0,27⟩,⟨483,34,145⟩,⟨484,0,38⟩,⟨485,0,35⟩,⟨485,36,71⟩,⟨485,72,143⟩,⟨486,0,40⟩,⟨487,0,35⟩,⟨487,36,70⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_21_ok : h3Chunk7_21.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_22 : List PosRun := [⟨487,71,141⟩,⟨488,0,42⟩,⟨489,0,34⟩,⟨489,35,69⟩,⟨489,70,139⟩,⟨490,0,44⟩,⟨491,0,34⟩,⟨491,35,68⟩,⟨491,69,136⟩,⟨492,0,45⟩,⟨493,0,33⟩,⟨493,34,66⟩,⟨493,67,133⟩,⟨494,0,46⟩,⟨495,0,32⟩,⟨495,33,65⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_22_ok : h3Chunk7_22.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_23 : List PosRun := [⟨495,66,130⟩,⟨496,0,47⟩,⟨497,0,63⟩,⟨497,64,127⟩,⟨498,0,47⟩,⟨499,0,61⟩,⟨499,62,123⟩,⟨500,0,47⟩,⟨501,0,59⟩,⟨501,60,119⟩,⟨502,0,47⟩,⟨503,0,57⟩,⟨503,58,115⟩,⟨504,0,47⟩,⟨505,0,55⟩,⟨505,56,110⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_23_ok : h3Chunk7_23.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Chunk7_24 : List PosRun := [⟨506,0,47⟩,⟨507,0,51⟩,⟨507,52,77⟩,⟨507,78,103⟩,⟨508,0,46⟩,⟨509,0,62⟩,⟨510,0,46⟩,⟨511,0,58⟩]
set_option maxHeartbeats 0 in
theorem h3Chunk7_24_ok : h3Chunk7_24.all (directCheckCached h3CertifiedBox7) = true := by decide +kernel
def h3Certificate7 : List PosRun := ((((h3Chunk7_0 ++ (h3Chunk7_1 ++ h3Chunk7_2)) ++ (h3Chunk7_3 ++ (h3Chunk7_4 ++ h3Chunk7_5))) ++ ((h3Chunk7_6 ++ (h3Chunk7_7 ++ h3Chunk7_8)) ++ (h3Chunk7_9 ++ (h3Chunk7_10 ++ h3Chunk7_11)))) ++ (((h3Chunk7_12 ++ (h3Chunk7_13 ++ h3Chunk7_14)) ++ (h3Chunk7_15 ++ (h3Chunk7_16 ++ h3Chunk7_17))) ++ ((h3Chunk7_18 ++ (h3Chunk7_19 ++ h3Chunk7_20)) ++ ((h3Chunk7_21 ++ h3Chunk7_22) ++ (h3Chunk7_23 ++ h3Chunk7_24)))))

set_option maxHeartbeats 0 in
theorem h3Structure7 : (structurallyValid 0 h3Certificate7 && decide (25992 ≤ runCount h3Certificate7)) = true := by
  decide +kernel
theorem h3Verified7 : directVerify h3CertifiedBox7 h3Certificate7 = true := by
  have hc : h3Certificate7.all (directCheckCached h3CertifiedBox7) = true := by
    simp only [h3Certificate7,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h3Chunk7_0_ok,⟨h3Chunk7_1_ok,h3Chunk7_2_ok⟩⟩,⟨h3Chunk7_3_ok,⟨h3Chunk7_4_ok,h3Chunk7_5_ok⟩⟩⟩,⟨⟨h3Chunk7_6_ok,⟨h3Chunk7_7_ok,h3Chunk7_8_ok⟩⟩,⟨h3Chunk7_9_ok,⟨h3Chunk7_10_ok,h3Chunk7_11_ok⟩⟩⟩⟩,⟨⟨⟨h3Chunk7_12_ok,⟨h3Chunk7_13_ok,h3Chunk7_14_ok⟩⟩,⟨h3Chunk7_15_ok,⟨h3Chunk7_16_ok,h3Chunk7_17_ok⟩⟩⟩,⟨⟨h3Chunk7_18_ok,⟨h3Chunk7_19_ok,h3Chunk7_20_ok⟩⟩,⟨⟨h3Chunk7_21_ok,h3Chunk7_22_ok⟩,⟨h3Chunk7_23_ok,h3Chunk7_24_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h3Structure7,Bool.true_and]
  have he : directCheckCached h3CertifiedBox7 = directCheck h3CertifiedBox7 := funext (directCheckCached_eq h3CertifiedBox7)
  exact (congrArg (fun f => h3Certificate7.all f = true) he).mp hc

theorem h3_proof : H3Local := by
  apply exact_H3_from_direct
  intro b hb
  have h : b = h3CertifiedBox0 ∨ b = h3CertifiedBox1 ∨ b = h3CertifiedBox2 ∨ b = h3CertifiedBox3 ∨ b = h3CertifiedBox4 ∨ b = h3CertifiedBox5 ∨ b = h3CertifiedBox6 ∨ b = h3CertifiedBox7 := by
    simpa only [h3Boxes,List.mem_cons,List.not_mem_nil,or_false,h3CertifiedBox0,h3CertifiedBox1,h3CertifiedBox2,h3CertifiedBox3,h3CertifiedBox4,h3CertifiedBox5,h3CertifiedBox6,h3CertifiedBox7] using hb
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨h3Certificate0,h3Verified0⟩
  · exact ⟨h3Certificate1,h3Verified1⟩
  · exact ⟨h3Certificate2,h3Verified2⟩
  · exact ⟨h3Certificate3,h3Verified3⟩
  · exact ⟨h3Certificate4,h3Verified4⟩
  · exact ⟨h3Certificate5,h3Verified5⟩
  · exact ⟨h3Certificate6,h3Verified6⟩
  · exact ⟨h3Certificate7,h3Verified7⟩
end DotErdos114
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 :=
  DotErdos114.h3_proof
