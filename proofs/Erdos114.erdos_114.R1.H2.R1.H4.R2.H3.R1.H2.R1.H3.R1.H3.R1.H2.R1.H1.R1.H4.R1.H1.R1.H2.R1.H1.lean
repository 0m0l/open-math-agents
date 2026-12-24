/- Erdős 114 H1: certified interval bounds and Bernstein positivity; AI-assisted. -/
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

def h1Box (Da Db Df i j k : Nat) : H4Box :=
  let da := (256 : ℤ) / (Da : ℤ)
  let db := (512 : ℤ) / (Db : ℤ)
  let df := (22528 : ℤ) / (Df : ℤ)
  ⟨6144+(2*(i:ℤ)+1)*da,6144+(2*(j:ℤ)+1)*db,32768+(2*(k:ℤ)+1)*df,da,db,df⟩
def h1Boxes : List H4Box := [h1Box 4 1 2 0 0 0, h1Box 4 1 2 1 0 0, h1Box 2 1 4 0 0 2, h1Box 4 1 4 0 0 3, h1Box 4 1 4 1 0 3, h1Box 2 1 2 1 0 0, h1Box 2 1 4 1 0 2, h1Box 4 1 4 2 0 3, h1Box 4 1 4 3 0 3]
theorem h1Boxes_cover {x y z : ℝ} (hx₁ : 6144 ≤ x) (hx₂ : x ≤ 6656)
    (hy₁ : 6144 ≤ y) (hy₂ : y ≤ 7168) (hz₁ : 32768 ≤ z) (hz₂ : z ≤ 77824) :
    ∃ p ∈ h1Boxes, |x-(p.a:ℝ)| ≤ p.da ∧ |y-(p.b:ℝ)| ≤ p.db ∧
      |z-(p.f:ℝ)| ≤ p.df ∧ p.da ≤ 8192 ∧ p.da+p.db ≤ 8192 := by
  by_cases hx6400 : x ≤ 6400
  · by_cases hz55296 : z ≤ 55296
    · by_cases hx6272 : x ≤ 6272
      · refine ⟨h1Box 4 1 2 0 0 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h1Boxes]
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · norm_num [h1Box]
        · norm_num [h1Box]
      · refine ⟨h1Box 4 1 2 1 0 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h1Boxes]
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · norm_num [h1Box]
        · norm_num [h1Box]
    · by_cases hz66560 : z ≤ 66560
      · refine ⟨h1Box 2 1 4 0 0 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h1Boxes]
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · norm_num [h1Box]
        · norm_num [h1Box]
      · by_cases hx6272 : x ≤ 6272
        · refine ⟨h1Box 4 1 4 0 0 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [h1Boxes]
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · norm_num [h1Box]
          · norm_num [h1Box]
        · refine ⟨h1Box 4 1 4 1 0 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [h1Boxes]
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · norm_num [h1Box]
          · norm_num [h1Box]
  · by_cases hz55296 : z ≤ 55296
    · refine ⟨h1Box 2 1 2 1 0 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [h1Boxes]
      · (norm_num [h1Box, abs_le]; constructor <;> linarith)
      · (norm_num [h1Box, abs_le]; constructor <;> linarith)
      · (norm_num [h1Box, abs_le]; constructor <;> linarith)
      · norm_num [h1Box]
      · norm_num [h1Box]
    · by_cases hz66560 : z ≤ 66560
      · refine ⟨h1Box 2 1 4 1 0 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h1Boxes]
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · (norm_num [h1Box, abs_le]; constructor <;> linarith)
        · norm_num [h1Box]
        · norm_num [h1Box]
      · by_cases hx6528 : x ≤ 6528
        · refine ⟨h1Box 4 1 4 2 0 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [h1Boxes]
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · norm_num [h1Box]
          · norm_num [h1Box]
        · refine ⟨h1Box 4 1 4 3 0 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [h1Boxes]
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · (norm_num [h1Box, abs_le]; constructor <;> linarith)
          · norm_num [h1Box]
          · norm_num [h1Box]
open Set
def H1Local : Prop :=
  ∀ α ∈ Icc ((192:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((192:ℝ)*(Real.pi/512)) ((224:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((32768:ℝ)/65536) ((77824:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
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


theorem exact_H1_from_direct
    (hverify : ∀ b ∈ h1Boxes, ∃ rs, directVerify b rs = true) : H1Local := by
  intro α ha β hb f hf
  have hp := Real.pi_pos
  obtain ⟨b, hmem, hx, hy, hz, hA, hAB⟩ := h1Boxes_cover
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



def h1CertifiedBox0 : H4Box := h1Box 4 1 2 0 0 0
def h1Chunk0_0 : List PosRun := [⟨0,0,95⟩,⟨1,0,61⟩,⟨2,0,91⟩,⟨3,0,60⟩,⟨4,0,87⟩,⟨5,0,59⟩,⟨6,0,82⟩,⟨7,0,58⟩,⟨8,0,78⟩,⟨9,0,56⟩,⟨10,0,73⟩,⟨11,0,53⟩,⟨12,0,68⟩,⟨13,0,50⟩,⟨14,0,62⟩,⟨15,0,46⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_0_ok : h1Chunk0_0.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_1 : List PosRun := [⟨16,0,57⟩,⟨17,0,41⟩,⟨18,0,52⟩,⟨19,0,37⟩,⟨20,0,47⟩,⟨21,0,32⟩,⟨22,0,43⟩,⟨23,0,28⟩,⟨24,0,39⟩,⟨25,0,24⟩,⟨26,0,36⟩,⟨27,0,21⟩,⟨28,0,32⟩,⟨29,0,18⟩,⟨30,0,29⟩,⟨31,0,15⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_1_ok : h1Chunk0_1.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_2 : List PosRun := [⟨32,0,26⟩,⟨33,0,13⟩,⟨34,0,23⟩,⟨35,0,11⟩,⟨36,0,20⟩,⟨37,0,9⟩,⟨38,0,18⟩,⟨39,0,7⟩,⟨40,0,16⟩,⟨41,0,6⟩,⟨42,0,14⟩,⟨43,0,6⟩,⟨44,0,13⟩,⟨45,0,5⟩,⟨46,0,11⟩,⟨47,0,5⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_2_ok : h1Chunk0_2.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_3 : List PosRun := [⟨48,0,8⟩,⟨49,0,4⟩,⟨50,0,6⟩,⟨51,0,3⟩,⟨52,0,4⟩,⟨53,0,3⟩,⟨54,0,3⟩,⟨55,0,3⟩,⟨56,0,3⟩,⟨57,0,4⟩,⟨58,0,2⟩,⟨59,0,4⟩,⟨60,0,1⟩,⟨61,0,4⟩,⟨62,0,0⟩,⟨63,0,1⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_3_ok : h1Chunk0_3.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_4 : List PosRun := [⟨64,39,68⟩,⟨66,29,77⟩,⟨68,23,83⟩,⟨70,19,86⟩,⟨72,15,89⟩,⟨74,10,92⟩,⟨76,3,94⟩,⟨78,0,96⟩,⟨79,0,0⟩,⟨80,0,98⟩,⟨81,0,2⟩,⟨82,0,100⟩,⟨83,0,3⟩,⟨84,0,101⟩,⟨85,0,5⟩,⟨86,0,102⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_4_ok : h1Chunk0_4.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_5 : List PosRun := [⟨87,0,7⟩,⟨88,0,103⟩,⟨89,0,9⟩,⟨90,0,104⟩,⟨91,0,11⟩,⟨92,0,105⟩,⟨93,0,13⟩,⟨94,0,105⟩,⟨95,0,15⟩,⟨96,0,106⟩,⟨97,0,17⟩,⟨98,0,106⟩,⟨99,0,19⟩,⟨100,0,106⟩,⟨101,0,21⟩,⟨102,0,106⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_5_ok : h1Chunk0_5.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_6 : List PosRun := [⟨103,0,23⟩,⟨104,0,105⟩,⟨105,0,26⟩,⟨106,0,105⟩,⟨107,0,28⟩,⟨108,0,104⟩,⟨109,0,30⟩,⟨110,0,104⟩,⟨111,0,32⟩,⟨112,0,103⟩,⟨113,0,34⟩,⟨114,0,102⟩,⟨115,0,36⟩,⟨116,0,100⟩,⟨117,0,38⟩,⟨118,0,98⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_6_ok : h1Chunk0_6.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_7 : List PosRun := [⟨119,0,40⟩,⟨120,0,96⟩,⟨121,0,41⟩,⟨122,0,95⟩,⟨123,0,43⟩,⟨124,0,93⟩,⟨125,0,45⟩,⟨126,0,90⟩,⟨127,0,46⟩,⟨128,0,88⟩,⟨129,0,47⟩,⟨130,0,85⟩,⟨131,0,49⟩,⟨132,0,83⟩,⟨133,0,50⟩,⟨134,0,80⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_7_ok : h1Chunk0_7.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_8 : List PosRun := [⟨135,0,52⟩,⟨136,0,77⟩,⟨137,0,53⟩,⟨138,0,74⟩,⟨139,0,56⟩,⟨140,0,71⟩,⟨141,0,60⟩,⟨142,0,68⟩,⟨143,0,70⟩,⟨144,0,64⟩,⟨145,0,39⟩,⟨145,40,78⟩,⟨146,0,61⟩,⟨147,0,42⟩,⟨147,43,84⟩,⟨148,0,57⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_8_ok : h1Chunk0_8.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_9 : List PosRun := [⟨149,0,44⟩,⟨149,45,89⟩,⟨150,0,53⟩,⟨151,0,46⟩,⟨151,47,92⟩,⟨152,0,48⟩,⟨153,0,23⟩,⟨153,24,47⟩,⟨153,48,95⟩,⟨154,0,44⟩,⟨155,0,24⟩,⟨155,25,31⟩,⟨155,32,37⟩,⟨155,38,49⟩,⟨155,50,98⟩,⟨156,0,39⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_9_ok : h1Chunk0_9.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_10 : List PosRun := [⟨157,0,21⟩,⟨157,34,100⟩,⟨158,0,33⟩,⟨159,0,14⟩,⟨159,34,101⟩,⟨160,0,26⟩,⟨161,0,9⟩,⟨161,32,103⟩,⟨162,0,18⟩,⟨163,0,4⟩,⟨163,28,104⟩,⟨164,0,7⟩,⟨165,0,0⟩,⟨165,20,105⟩,⟨167,12,105⟩,⟨169,3,105⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_10_ok : h1Chunk0_10.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_11 : List PosRun := [⟨170,0,2⟩,⟨171,0,104⟩,⟨172,0,7⟩,⟨173,0,104⟩,⟨174,0,11⟩,⟨175,0,104⟩,⟨176,0,15⟩,⟨177,0,103⟩,⟨178,0,18⟩,⟨179,0,103⟩,⟨180,0,22⟩,⟨181,0,102⟩,⟨182,0,25⟩,⟨183,0,102⟩,⟨184,0,28⟩,⟨185,0,101⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_11_ok : h1Chunk0_11.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_12 : List PosRun := [⟨186,0,31⟩,⟨187,0,100⟩,⟨188,0,34⟩,⟨189,0,99⟩,⟨190,0,36⟩,⟨191,0,98⟩,⟨192,0,39⟩,⟨193,0,97⟩,⟨194,0,41⟩,⟨195,0,96⟩,⟨196,0,43⟩,⟨197,0,94⟩,⟨198,0,45⟩,⟨199,0,93⟩,⟨200,0,47⟩,⟨201,0,92⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_12_ok : h1Chunk0_12.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_13 : List PosRun := [⟨202,0,49⟩,⟨203,0,90⟩,⟨204,0,51⟩,⟨205,0,89⟩,⟨206,0,52⟩,⟨207,0,87⟩,⟨208,0,54⟩,⟨209,0,86⟩,⟨210,0,55⟩,⟨211,0,84⟩,⟨212,0,57⟩,⟨213,0,82⟩,⟨214,0,58⟩,⟨215,0,81⟩,⟨216,0,59⟩,⟨217,0,79⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_13_ok : h1Chunk0_13.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_14 : List PosRun := [⟨218,0,60⟩,⟨219,0,77⟩,⟨220,0,61⟩,⟨221,0,74⟩,⟨222,0,62⟩,⟨223,0,72⟩,⟨224,0,62⟩,⟨225,0,70⟩,⟨226,0,63⟩,⟨227,0,67⟩,⟨228,0,63⟩,⟨229,0,65⟩,⟨230,0,64⟩,⟨231,0,62⟩,⟨232,0,64⟩,⟨233,0,60⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_14_ok : h1Chunk0_14.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_15 : List PosRun := [⟨234,0,64⟩,⟨235,0,57⟩,⟨236,0,64⟩,⟨237,0,54⟩,⟨238,0,64⟩,⟨239,0,52⟩,⟨240,0,64⟩,⟨241,0,49⟩,⟨242,0,63⟩,⟨243,0,46⟩,⟨244,0,63⟩,⟨245,0,43⟩,⟨246,0,63⟩,⟨247,0,40⟩,⟨248,0,62⟩,⟨249,0,37⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_15_ok : h1Chunk0_15.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_16 : List PosRun := [⟨250,0,61⟩,⟨251,0,34⟩,⟨252,0,61⟩,⟨253,0,30⟩,⟨254,0,60⟩,⟨255,0,27⟩,⟨256,0,59⟩,⟨257,0,23⟩,⟨258,0,57⟩,⟨259,0,20⟩,⟨260,0,56⟩,⟨261,0,16⟩,⟨262,0,54⟩,⟨263,0,11⟩,⟨264,0,53⟩,⟨265,0,7⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_16_ok : h1Chunk0_16.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_17 : List PosRun := [⟨266,0,51⟩,⟨267,0,1⟩,⟨268,8,49⟩,⟨269,0,1⟩,⟨270,0,5⟩,⟨270,10,45⟩,⟨271,0,8⟩,⟨272,0,10⟩,⟨272,11,20⟩,⟨272,21,40⟩,⟨273,0,13⟩,⟨274,0,14⟩,⟨274,15,29⟩,⟨275,0,16⟩,⟨276,0,15⟩,⟨277,0,19⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_17_ok : h1Chunk0_17.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_18 : List PosRun := [⟨278,0,14⟩,⟨279,0,21⟩,⟨280,0,12⟩,⟨281,0,23⟩,⟨282,0,11⟩,⟨283,0,24⟩,⟨284,0,9⟩,⟨285,0,25⟩,⟨286,0,8⟩,⟨287,0,25⟩,⟨288,0,6⟩,⟨289,0,25⟩,⟨290,0,4⟩,⟨291,0,25⟩,⟨292,0,2⟩,⟨293,0,23⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_18_ok : h1Chunk0_18.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_19 : List PosRun := [⟨294,0,0⟩,⟨295,0,20⟩,⟨338,24,35⟩,⟨340,16,44⟩,⟨342,11,50⟩,⟨344,8,55⟩,⟨346,6,59⟩,⟨348,5,62⟩,⟨350,4,66⟩,⟨352,4,69⟩,⟨354,4,72⟩,⟨356,5,76⟩,⟨358,7,78⟩,⟨360,9,81⟩,⟨362,12,84⟩,⟨364,15,87⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_19_ok : h1Chunk0_19.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_20 : List PosRun := [⟨366,18,89⟩,⟨368,19,91⟩,⟨370,22,93⟩,⟨372,0,2⟩,⟨372,33,93⟩,⟨373,0,12⟩,⟨374,0,4⟩,⟨374,41,94⟩,⟨375,0,20⟩,⟨376,0,6⟩,⟨376,46,94⟩,⟨377,0,26⟩,⟨378,0,9⟩,⟨378,50,94⟩,⟨379,0,32⟩,⟨380,0,12⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_20_ok : h1Chunk0_20.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_21 : List PosRun := [⟨380,54,93⟩,⟨381,0,38⟩,⟨382,0,16⟩,⟨382,56,93⟩,⟨383,0,43⟩,⟨384,0,20⟩,⟨384,58,92⟩,⟨385,0,49⟩,⟨386,0,24⟩,⟨386,60,91⟩,⟨387,0,53⟩,⟨388,0,29⟩,⟨388,60,89⟩,⟨389,0,58⟩,⟨390,0,36⟩,⟨390,59,88⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_21_ok : h1Chunk0_21.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_22 : List PosRun := [⟨391,0,63⟩,⟨392,0,49⟩,⟨392,52,85⟩,⟨393,0,67⟩,⟨394,0,41⟩,⟨394,42,83⟩,⟨395,0,71⟩,⟨396,0,40⟩,⟨396,41,80⟩,⟨397,0,75⟩,⟨398,0,79⟩,⟨399,0,79⟩,⟨400,0,78⟩,⟨401,0,83⟩,⟨402,0,77⟩,⟨403,0,87⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_22_ok : h1Chunk0_22.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_23 : List PosRun := [⟨404,0,77⟩,⟨405,0,90⟩,⟨406,0,77⟩,⟨407,0,94⟩,⟨408,0,77⟩,⟨409,0,97⟩,⟨410,0,77⟩,⟨411,0,101⟩,⟨412,0,77⟩,⟨413,0,104⟩,⟨414,0,76⟩,⟨415,0,107⟩,⟨416,0,76⟩,⟨417,0,110⟩,⟨418,0,75⟩,⟨419,0,113⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_23_ok : h1Chunk0_23.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_24 : List PosRun := [⟨420,0,75⟩,⟨421,0,115⟩,⟨422,0,74⟩,⟨423,0,118⟩,⟨424,0,72⟩,⟨425,0,120⟩,⟨426,0,71⟩,⟨427,0,122⟩,⟨428,0,70⟩,⟨429,0,124⟩,⟨430,0,68⟩,⟨431,0,126⟩,⟨432,0,66⟩,⟨433,0,128⟩,⟨434,0,65⟩,⟨435,0,130⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_24_ok : h1Chunk0_24.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_25 : List PosRun := [⟨436,0,63⟩,⟨437,0,132⟩,⟨438,0,61⟩,⟨439,0,133⟩,⟨440,0,58⟩,⟨441,0,135⟩,⟨442,0,55⟩,⟨443,0,136⟩,⟨444,0,53⟩,⟨445,0,137⟩,⟨446,0,50⟩,⟨447,0,138⟩,⟨448,0,47⟩,⟨449,0,139⟩,⟨450,0,44⟩,⟨451,0,140⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_25_ok : h1Chunk0_25.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_26 : List PosRun := [⟨452,0,40⟩,⟨453,0,140⟩,⟨454,0,37⟩,⟨455,0,141⟩,⟨456,0,34⟩,⟨457,0,141⟩,⟨458,0,30⟩,⟨459,0,141⟩,⟨460,0,26⟩,⟨461,0,142⟩,⟨462,0,22⟩,⟨463,0,142⟩,⟨464,0,18⟩,⟨465,0,142⟩,⟨466,0,13⟩,⟨467,0,142⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_26_ok : h1Chunk0_26.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_27 : List PosRun := [⟨468,0,8⟩,⟨469,0,141⟩,⟨470,0,2⟩,⟨471,0,141⟩,⟨473,8,140⟩,⟨474,0,10⟩,⟨475,0,3⟩,⟨475,14,139⟩,⟨476,0,17⟩,⟨477,0,17⟩,⟨477,18,34⟩,⟨477,35,69⟩,⟨477,70,138⟩,⟨478,0,23⟩,⟨479,0,34⟩,⟨479,35,68⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_27_ok : h1Chunk0_27.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_28 : List PosRun := [⟨479,69,136⟩,⟨480,0,28⟩,⟨481,0,67⟩,⟨481,68,135⟩,⟨482,0,32⟩,⟨483,0,66⟩,⟨483,67,133⟩,⟨484,0,36⟩,⟨485,0,66⟩,⟨485,67,132⟩,⟨486,0,39⟩,⟨487,0,130⟩,⟨488,0,43⟩,⟨489,0,128⟩,⟨490,0,45⟩,⟨491,0,126⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_28_ok : h1Chunk0_28.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Chunk0_29 : List PosRun := [⟨492,0,48⟩,⟨493,0,124⟩,⟨494,0,50⟩,⟨495,0,121⟩,⟨496,0,52⟩,⟨497,0,119⟩,⟨498,0,54⟩,⟨499,0,116⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk0_29_ok : h1Chunk0_29.all (directCheckCached h1CertifiedBox0) = true := by decide +kernel
def h1Certificate0 : List PosRun := ((((h1Chunk0_0 ++ (h1Chunk0_1 ++ h1Chunk0_2)) ++ ((h1Chunk0_3 ++ h1Chunk0_4) ++ (h1Chunk0_5 ++ h1Chunk0_6))) ++ (((h1Chunk0_7 ++ h1Chunk0_8) ++ (h1Chunk0_9 ++ h1Chunk0_10)) ++ ((h1Chunk0_11 ++ h1Chunk0_12) ++ (h1Chunk0_13 ++ h1Chunk0_14)))) ++ (((h1Chunk0_15 ++ (h1Chunk0_16 ++ h1Chunk0_17)) ++ ((h1Chunk0_18 ++ h1Chunk0_19) ++ (h1Chunk0_20 ++ h1Chunk0_21))) ++ (((h1Chunk0_22 ++ h1Chunk0_23) ++ (h1Chunk0_24 ++ h1Chunk0_25)) ++ ((h1Chunk0_26 ++ h1Chunk0_27) ++ (h1Chunk0_28 ++ h1Chunk0_29)))))

set_option maxHeartbeats 0 in
theorem h1Structure0 : (structurallyValid 0 h1Certificate0 && decide (25992 ≤ runCount h1Certificate0)) = true := by
  decide +kernel
theorem h1Verified0 : directVerify h1CertifiedBox0 h1Certificate0 = true := by
  have hc : h1Certificate0.all (directCheckCached h1CertifiedBox0) = true := by
    simp only [h1Certificate0,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h1Chunk0_0_ok,⟨h1Chunk0_1_ok,h1Chunk0_2_ok⟩⟩,⟨⟨h1Chunk0_3_ok,h1Chunk0_4_ok⟩,⟨h1Chunk0_5_ok,h1Chunk0_6_ok⟩⟩⟩,⟨⟨⟨h1Chunk0_7_ok,h1Chunk0_8_ok⟩,⟨h1Chunk0_9_ok,h1Chunk0_10_ok⟩⟩,⟨⟨h1Chunk0_11_ok,h1Chunk0_12_ok⟩,⟨h1Chunk0_13_ok,h1Chunk0_14_ok⟩⟩⟩⟩,⟨⟨⟨h1Chunk0_15_ok,⟨h1Chunk0_16_ok,h1Chunk0_17_ok⟩⟩,⟨⟨h1Chunk0_18_ok,h1Chunk0_19_ok⟩,⟨h1Chunk0_20_ok,h1Chunk0_21_ok⟩⟩⟩,⟨⟨⟨h1Chunk0_22_ok,h1Chunk0_23_ok⟩,⟨h1Chunk0_24_ok,h1Chunk0_25_ok⟩⟩,⟨⟨h1Chunk0_26_ok,h1Chunk0_27_ok⟩,⟨h1Chunk0_28_ok,h1Chunk0_29_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h1Structure0,Bool.true_and]
  have he : directCheckCached h1CertifiedBox0 = directCheck h1CertifiedBox0 := funext (directCheckCached_eq h1CertifiedBox0)
  exact (congrArg (fun f => h1Certificate0.all f = true) he).mp hc
def h1CertifiedBox1 : H4Box := h1Box 4 1 2 1 0 0
def h1Chunk1_0 : List PosRun := [⟨0,0,92⟩,⟨1,0,60⟩,⟨2,0,88⟩,⟨3,0,59⟩,⟨4,0,83⟩,⟨5,0,58⟩,⟨6,0,79⟩,⟨7,0,56⟩,⟨8,0,74⟩,⟨9,0,54⟩,⟨10,0,69⟩,⟨11,0,51⟩,⟨12,0,63⟩,⟨13,0,47⟩,⟨14,0,57⟩,⟨15,0,42⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_0_ok : h1Chunk1_0.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_1 : List PosRun := [⟨16,0,52⟩,⟨17,0,38⟩,⟨18,0,48⟩,⟨19,0,33⟩,⟨20,0,44⟩,⟨21,0,29⟩,⟨22,0,40⟩,⟨23,0,25⟩,⟨24,0,36⟩,⟨25,0,22⟩,⟨26,0,32⟩,⟨27,0,19⟩,⟨28,0,29⟩,⟨29,0,16⟩,⟨30,0,26⟩,⟨31,0,13⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_1_ok : h1Chunk1_1.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_2 : List PosRun := [⟨32,0,23⟩,⟨33,0,11⟩,⟨34,0,21⟩,⟨35,0,9⟩,⟨36,0,18⟩,⟨37,0,8⟩,⟨38,0,16⟩,⟨39,0,7⟩,⟨40,0,14⟩,⟨41,0,6⟩,⟨42,0,13⟩,⟨43,0,6⟩,⟨44,0,11⟩,⟨45,0,5⟩,⟨46,0,8⟩,⟨47,0,4⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_2_ok : h1Chunk1_2.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_3 : List PosRun := [⟨48,0,6⟩,⟨49,0,3⟩,⟨50,0,4⟩,⟨51,0,3⟩,⟨52,0,3⟩,⟨53,0,3⟩,⟨54,0,3⟩,⟨55,0,4⟩,⟨56,0,2⟩,⟨57,0,4⟩,⟨58,0,2⟩,⟨59,0,4⟩,⟨60,0,1⟩,⟨61,0,3⟩,⟨62,44,64⟩,⟨64,31,76⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_3_ok : h1Chunk1_3.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_4 : List PosRun := [⟨66,24,82⟩,⟨68,20,86⟩,⟨70,16,89⟩,⟨72,11,92⟩,⟨74,5,94⟩,⟨76,0,96⟩,⟨78,0,98⟩,⟨79,0,1⟩,⟨80,0,100⟩,⟨81,0,3⟩,⟨82,0,101⟩,⟨83,0,5⟩,⟨84,0,103⟩,⟨85,0,7⟩,⟨86,0,104⟩,⟨87,0,9⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_4_ok : h1Chunk1_4.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_5 : List PosRun := [⟨88,0,105⟩,⟨89,0,11⟩,⟨90,0,105⟩,⟨91,0,13⟩,⟨92,0,106⟩,⟨93,0,15⟩,⟨94,0,106⟩,⟨95,0,17⟩,⟨96,0,107⟩,⟨97,0,19⟩,⟨98,0,107⟩,⟨99,0,21⟩,⟨100,0,107⟩,⟨101,0,23⟩,⟨102,0,106⟩,⟨103,0,25⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_5_ok : h1Chunk1_5.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_6 : List PosRun := [⟨104,0,106⟩,⟨105,0,27⟩,⟨106,0,105⟩,⟨107,0,30⟩,⟨108,0,105⟩,⟨109,0,32⟩,⟨110,0,104⟩,⟨111,0,34⟩,⟨112,0,103⟩,⟨113,0,36⟩,⟨114,0,102⟩,⟨115,0,38⟩,⟨116,0,100⟩,⟨117,0,40⟩,⟨118,0,98⟩,⟨119,0,41⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_6_ok : h1Chunk1_6.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_7 : List PosRun := [⟨120,0,96⟩,⟨121,0,43⟩,⟨122,0,94⟩,⟨123,0,45⟩,⟨124,0,92⟩,⟨125,0,46⟩,⟨126,0,90⟩,⟨127,0,48⟩,⟨128,0,87⟩,⟨129,0,49⟩,⟨130,0,85⟩,⟨131,0,51⟩,⟨132,0,82⟩,⟨133,0,52⟩,⟨134,0,79⟩,⟨135,0,54⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_7_ok : h1Chunk1_7.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_8 : List PosRun := [⟨136,0,76⟩,⟨137,0,56⟩,⟨138,0,73⟩,⟨139,0,60⟩,⟨140,0,70⟩,⟨141,0,68⟩,⟨142,0,67⟩,⟨143,0,38⟩,⟨143,39,76⟩,⟨144,0,63⟩,⟨145,0,41⟩,⟨145,42,83⟩,⟨146,0,59⟩,⟨147,0,43⟩,⟨147,44,87⟩,⟨148,0,55⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_8_ok : h1Chunk1_8.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_9 : List PosRun := [⟨149,0,45⟩,⟨149,46,91⟩,⟨150,0,51⟩,⟨151,0,47⟩,⟨151,48,94⟩,⟨152,0,47⟩,⟨153,0,24⟩,⟨153,25,48⟩,⟨153,49,97⟩,⟨154,0,42⟩,⟨155,0,26⟩,⟨155,33,100⟩,⟨156,0,37⟩,⟨157,0,18⟩,⟨157,34,101⟩,⟨158,0,30⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_9_ok : h1Chunk1_9.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_10 : List PosRun := [⟨159,0,12⟩,⟨159,33,103⟩,⟨160,0,23⟩,⟨161,0,7⟩,⟨161,30,104⟩,⟨162,0,14⟩,⟨163,0,3⟩,⟨163,25,105⟩,⟨165,16,105⟩,⟨167,9,105⟩,⟨168,0,0⟩,⟨169,0,105⟩,⟨170,0,4⟩,⟨171,0,105⟩,⟨172,0,8⟩,⟨173,0,104⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_10_ok : h1Chunk1_10.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_11 : List PosRun := [⟨174,0,12⟩,⟨175,0,104⟩,⟨176,0,16⟩,⟨177,0,104⟩,⟨178,0,20⟩,⟨179,0,103⟩,⟨180,0,23⟩,⟨181,0,102⟩,⟨182,0,26⟩,⟨183,0,102⟩,⟨184,0,29⟩,⟨185,0,101⟩,⟨186,0,32⟩,⟨187,0,100⟩,⟨188,0,34⟩,⟨189,0,99⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_11_ok : h1Chunk1_11.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_12 : List PosRun := [⟨190,0,37⟩,⟨191,0,98⟩,⟨192,0,39⟩,⟨193,0,97⟩,⟨194,0,41⟩,⟨195,0,95⟩,⟨196,0,44⟩,⟨197,0,94⟩,⟨198,0,46⟩,⟨199,0,93⟩,⟨200,0,47⟩,⟨201,0,91⟩,⟨202,0,49⟩,⟨203,0,90⟩,⟨204,0,51⟩,⟨205,0,88⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_12_ok : h1Chunk1_12.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_13 : List PosRun := [⟨206,0,53⟩,⟨207,0,87⟩,⟨208,0,54⟩,⟨209,0,85⟩,⟨210,0,55⟩,⟨211,0,84⟩,⟨212,0,57⟩,⟨213,0,82⟩,⟨214,0,58⟩,⟨215,0,80⟩,⟨216,0,59⟩,⟨217,0,78⟩,⟨218,0,60⟩,⟨219,0,76⟩,⟨220,0,61⟩,⟨221,0,73⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_13_ok : h1Chunk1_13.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_14 : List PosRun := [⟨222,0,61⟩,⟨223,0,71⟩,⟨224,0,62⟩,⟨225,0,69⟩,⟨226,0,62⟩,⟨227,0,66⟩,⟨228,0,63⟩,⟨229,0,64⟩,⟨230,0,63⟩,⟨231,0,61⟩,⟨232,0,63⟩,⟨233,0,59⟩,⟨234,0,63⟩,⟨235,0,56⟩,⟨236,0,63⟩,⟨237,0,53⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_14_ok : h1Chunk1_14.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_15 : List PosRun := [⟨238,0,63⟩,⟨239,0,50⟩,⟨240,0,63⟩,⟨241,0,47⟩,⟨242,0,62⟩,⟨243,0,44⟩,⟨244,0,62⟩,⟨245,0,41⟩,⟨246,0,61⟩,⟨247,0,38⟩,⟨248,0,61⟩,⟨249,0,35⟩,⟨250,0,60⟩,⟨251,0,32⟩,⟨252,0,59⟩,⟨253,0,29⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_15_ok : h1Chunk1_15.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_16 : List PosRun := [⟨254,0,58⟩,⟨255,0,26⟩,⟨256,0,57⟩,⟨257,0,22⟩,⟨258,0,56⟩,⟨259,0,18⟩,⟨260,0,54⟩,⟨261,0,14⟩,⟨262,0,52⟩,⟨263,0,10⟩,⟨264,0,51⟩,⟨265,0,5⟩,⟨266,2,49⟩,⟨268,0,1⟩,⟨268,9,46⟩,⟨269,0,5⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_16_ok : h1Chunk1_16.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_17 : List PosRun := [⟨270,0,10⟩,⟨270,11,21⟩,⟨270,22,42⟩,⟨271,0,10⟩,⟨272,0,17⟩,⟨272,18,35⟩,⟨273,0,14⟩,⟨274,0,15⟩,⟨275,0,17⟩,⟨276,0,14⟩,⟨277,0,19⟩,⟨278,0,12⟩,⟨279,0,21⟩,⟨280,0,11⟩,⟨281,0,22⟩,⟨282,0,9⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_17_ok : h1Chunk1_17.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_18 : List PosRun := [⟨283,0,23⟩,⟨284,0,8⟩,⟨285,0,24⟩,⟨286,0,6⟩,⟨287,0,24⟩,⟨288,0,4⟩,⟨289,0,24⟩,⟨290,0,2⟩,⟨291,0,22⟩,⟨292,0,0⟩,⟨293,0,20⟩,⟨336,21,35⟩,⟨338,14,44⟩,⟨340,9,49⟩,⟨342,6,54⟩,⟨344,4,58⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_18_ok : h1Chunk1_18.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_19 : List PosRun := [⟨346,3,62⟩,⟨348,2,65⟩,⟨350,2,68⟩,⟨352,2,72⟩,⟨354,3,75⟩,⟨356,4,78⟩,⟨358,6,80⟩,⟨360,9,83⟩,⟨362,12,86⟩,⟨364,15,88⟩,⟨366,18,90⟩,⟨368,19,93⟩,⟨370,0,0⟩,⟨370,27,94⟩,⟨371,0,6⟩,⟨372,0,3⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_19_ok : h1Chunk1_19.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_20 : List PosRun := [⟨372,36,94⟩,⟨373,0,15⟩,⟨374,0,5⟩,⟨374,43,94⟩,⟨375,0,23⟩,⟨376,0,8⟩,⟨376,47,94⟩,⟨377,0,29⟩,⟨378,0,11⟩,⟨378,51,94⟩,⟨379,0,35⟩,⟨380,0,14⟩,⟨380,54,94⟩,⟨381,0,40⟩,⟨382,0,18⟩,⟨382,56,93⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_20_ok : h1Chunk1_20.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_21 : List PosRun := [⟨383,0,46⟩,⟨384,0,22⟩,⟨384,58,93⟩,⟨385,0,51⟩,⟨386,0,27⟩,⟨386,58,91⟩,⟨387,0,56⟩,⟨388,0,33⟩,⟨388,58,90⟩,⟨389,0,60⟩,⟨390,0,42⟩,⟨390,54,88⟩,⟨391,0,65⟩,⟨392,0,42⟩,⟨392,43,85⟩,⟨393,0,69⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_21_ok : h1Chunk1_21.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_22 : List PosRun := [⟨394,0,41⟩,⟨394,42,83⟩,⟨395,0,73⟩,⟨396,0,81⟩,⟨397,0,77⟩,⟨398,0,79⟩,⟨399,0,81⟩,⟨400,0,79⟩,⟨401,0,85⟩,⟨402,0,78⟩,⟨403,0,88⟩,⟨404,0,78⟩,⟨405,0,92⟩,⟨406,0,78⟩,⟨407,0,95⟩,⟨408,0,77⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_22_ok : h1Chunk1_22.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_23 : List PosRun := [⟨409,0,99⟩,⟨410,0,77⟩,⟨411,0,102⟩,⟨412,0,77⟩,⟨413,0,105⟩,⟨414,0,76⟩,⟨415,0,108⟩,⟨416,0,76⟩,⟨417,0,111⟩,⟨418,0,75⟩,⟨419,0,114⟩,⟨420,0,74⟩,⟨421,0,116⟩,⟨422,0,73⟩,⟨423,0,119⟩,⟨424,0,72⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_23_ok : h1Chunk1_23.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_24 : List PosRun := [⟨425,0,121⟩,⟨426,0,71⟩,⟨427,0,123⟩,⟨428,0,69⟩,⟨429,0,125⟩,⟨430,0,67⟩,⟨431,0,127⟩,⟨432,0,66⟩,⟨433,0,129⟩,⟨434,0,64⟩,⟨435,0,131⟩,⟨436,0,62⟩,⟨437,0,132⟩,⟨438,0,59⟩,⟨439,0,134⟩,⟨440,0,57⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_24_ok : h1Chunk1_24.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_25 : List PosRun := [⟨441,0,135⟩,⟨442,0,54⟩,⟨443,0,136⟩,⟨444,0,51⟩,⟨445,0,137⟩,⟨446,0,48⟩,⟨447,0,138⟩,⟨448,0,45⟩,⟨449,0,139⟩,⟨450,0,42⟩,⟨451,0,140⟩,⟨452,0,39⟩,⟨453,0,140⟩,⟨454,0,35⟩,⟨455,0,141⟩,⟨456,0,32⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_25_ok : h1Chunk1_25.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_26 : List PosRun := [⟨457,0,141⟩,⟨458,0,28⟩,⟨459,0,141⟩,⟨460,0,24⟩,⟨461,0,141⟩,⟨462,0,20⟩,⟨463,0,141⟩,⟨464,0,16⟩,⟨465,0,141⟩,⟨466,0,11⟩,⟨467,0,141⟩,⟨468,0,6⟩,⟨469,0,141⟩,⟨470,0,0⟩,⟨471,0,140⟩,⟨472,0,2⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_26_ok : h1Chunk1_26.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_27 : List PosRun := [⟨473,12,139⟩,⟨474,0,13⟩,⟨475,0,6⟩,⟨475,15,138⟩,⟨476,0,20⟩,⟨477,0,17⟩,⟨477,18,34⟩,⟨477,35,68⟩,⟨477,69,137⟩,⟨478,0,25⟩,⟨479,0,33⟩,⟨479,34,67⟩,⟨479,68,135⟩,⟨480,0,30⟩,⟨481,0,67⟩,⟨481,68,134⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_27_ok : h1Chunk1_27.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_28 : List PosRun := [⟨482,0,34⟩,⟨483,0,66⟩,⟨483,67,132⟩,⟨484,0,37⟩,⟨485,0,65⟩,⟨485,66,130⟩,⟨486,0,41⟩,⟨487,0,128⟩,⟨488,0,43⟩,⟨489,0,126⟩,⟨490,0,46⟩,⟨491,0,124⟩,⟨492,0,48⟩,⟨493,0,122⟩,⟨494,0,51⟩,⟨495,0,119⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_28_ok : h1Chunk1_28.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Chunk1_29 : List PosRun := [⟨496,0,52⟩,⟨497,0,117⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk1_29_ok : h1Chunk1_29.all (directCheckCached h1CertifiedBox1) = true := by decide +kernel
def h1Certificate1 : List PosRun := ((((h1Chunk1_0 ++ (h1Chunk1_1 ++ h1Chunk1_2)) ++ ((h1Chunk1_3 ++ h1Chunk1_4) ++ (h1Chunk1_5 ++ h1Chunk1_6))) ++ (((h1Chunk1_7 ++ h1Chunk1_8) ++ (h1Chunk1_9 ++ h1Chunk1_10)) ++ ((h1Chunk1_11 ++ h1Chunk1_12) ++ (h1Chunk1_13 ++ h1Chunk1_14)))) ++ (((h1Chunk1_15 ++ (h1Chunk1_16 ++ h1Chunk1_17)) ++ ((h1Chunk1_18 ++ h1Chunk1_19) ++ (h1Chunk1_20 ++ h1Chunk1_21))) ++ (((h1Chunk1_22 ++ h1Chunk1_23) ++ (h1Chunk1_24 ++ h1Chunk1_25)) ++ ((h1Chunk1_26 ++ h1Chunk1_27) ++ (h1Chunk1_28 ++ h1Chunk1_29)))))

set_option maxHeartbeats 0 in
theorem h1Structure1 : (structurallyValid 0 h1Certificate1 && decide (25992 ≤ runCount h1Certificate1)) = true := by
  decide +kernel
theorem h1Verified1 : directVerify h1CertifiedBox1 h1Certificate1 = true := by
  have hc : h1Certificate1.all (directCheckCached h1CertifiedBox1) = true := by
    simp only [h1Certificate1,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h1Chunk1_0_ok,⟨h1Chunk1_1_ok,h1Chunk1_2_ok⟩⟩,⟨⟨h1Chunk1_3_ok,h1Chunk1_4_ok⟩,⟨h1Chunk1_5_ok,h1Chunk1_6_ok⟩⟩⟩,⟨⟨⟨h1Chunk1_7_ok,h1Chunk1_8_ok⟩,⟨h1Chunk1_9_ok,h1Chunk1_10_ok⟩⟩,⟨⟨h1Chunk1_11_ok,h1Chunk1_12_ok⟩,⟨h1Chunk1_13_ok,h1Chunk1_14_ok⟩⟩⟩⟩,⟨⟨⟨h1Chunk1_15_ok,⟨h1Chunk1_16_ok,h1Chunk1_17_ok⟩⟩,⟨⟨h1Chunk1_18_ok,h1Chunk1_19_ok⟩,⟨h1Chunk1_20_ok,h1Chunk1_21_ok⟩⟩⟩,⟨⟨⟨h1Chunk1_22_ok,h1Chunk1_23_ok⟩,⟨h1Chunk1_24_ok,h1Chunk1_25_ok⟩⟩,⟨⟨h1Chunk1_26_ok,h1Chunk1_27_ok⟩,⟨h1Chunk1_28_ok,h1Chunk1_29_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h1Structure1,Bool.true_and]
  have he : directCheckCached h1CertifiedBox1 = directCheck h1CertifiedBox1 := funext (directCheckCached_eq h1CertifiedBox1)
  exact (congrArg (fun f => h1Certificate1.all f = true) he).mp hc
def h1CertifiedBox2 : H4Box := h1Box 2 1 4 0 0 2
def h1Chunk2_0 : List PosRun := [⟨0,0,109⟩,⟨1,0,63⟩,⟨2,0,105⟩,⟨3,0,62⟩,⟨4,0,101⟩,⟨5,0,61⟩,⟨6,0,97⟩,⟨7,0,59⟩,⟨8,0,92⟩,⟨9,0,57⟩,⟨10,0,87⟩,⟨11,0,54⟩,⟨12,0,79⟩,⟨13,0,51⟩,⟨14,0,72⟩,⟨15,0,47⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_0_ok : h1Chunk2_0.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_1 : List PosRun := [⟨16,0,65⟩,⟨17,0,43⟩,⟨18,0,59⟩,⟨19,0,39⟩,⟨20,0,54⟩,⟨21,0,36⟩,⟨22,0,50⟩,⟨23,0,33⟩,⟨24,0,47⟩,⟨25,0,30⟩,⟨26,0,43⟩,⟨27,0,28⟩,⟨28,0,40⟩,⟨29,0,25⟩,⟨30,0,37⟩,⟨31,0,23⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_1_ok : h1Chunk2_1.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_2 : List PosRun := [⟨32,0,35⟩,⟨33,0,22⟩,⟨34,0,32⟩,⟨35,0,20⟩,⟨36,0,30⟩,⟨37,0,19⟩,⟨38,0,28⟩,⟨39,0,18⟩,⟨40,0,26⟩,⟨41,0,17⟩,⟨42,0,24⟩,⟨43,0,16⟩,⟨44,0,22⟩,⟨45,0,15⟩,⟨46,0,19⟩,⟨47,0,14⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_2_ok : h1Chunk2_2.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_3 : List PosRun := [⟨48,0,17⟩,⟨49,0,13⟩,⟨50,0,15⟩,⟨51,0,13⟩,⟨52,0,13⟩,⟨53,0,12⟩,⟨54,0,11⟩,⟨55,0,11⟩,⟨56,0,9⟩,⟨57,0,10⟩,⟨58,0,6⟩,⟨59,0,9⟩,⟨60,0,4⟩,⟨61,0,6⟩,⟨62,48,86⟩,⟨64,37,93⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_3_ok : h1Chunk2_3.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_4 : List PosRun := [⟨66,31,98⟩,⟨68,26,101⟩,⟨70,21,104⟩,⟨72,17,106⟩,⟨74,12,109⟩,⟨76,7,110⟩,⟨78,2,112⟩,⟨80,0,114⟩,⟨81,0,0⟩,⟨82,0,115⟩,⟨83,0,2⟩,⟨84,0,116⟩,⟨85,0,3⟩,⟨86,0,117⟩,⟨87,0,5⟩,⟨88,0,118⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_4_ok : h1Chunk2_4.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_5 : List PosRun := [⟨89,0,7⟩,⟨90,0,118⟩,⟨91,0,9⟩,⟨92,0,119⟩,⟨93,0,10⟩,⟨94,0,119⟩,⟨95,0,12⟩,⟨96,0,119⟩,⟨97,0,14⟩,⟨98,0,119⟩,⟨99,0,16⟩,⟨100,0,119⟩,⟨101,0,18⟩,⟨102,0,118⟩,⟨103,0,20⟩,⟨104,0,118⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_5_ok : h1Chunk2_5.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_6 : List PosRun := [⟨105,0,22⟩,⟨106,0,117⟩,⟨107,0,24⟩,⟨108,0,116⟩,⟨109,0,26⟩,⟨110,0,115⟩,⟨111,0,27⟩,⟨112,0,114⟩,⟨113,0,29⟩,⟨114,0,113⟩,⟨115,0,31⟩,⟨116,0,111⟩,⟨117,0,33⟩,⟨118,0,109⟩,⟨119,0,34⟩,⟨120,0,107⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_6_ok : h1Chunk2_6.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_7 : List PosRun := [⟨121,0,35⟩,⟨122,0,105⟩,⟨123,0,36⟩,⟨124,0,102⟩,⟨125,0,37⟩,⟨126,0,100⟩,⟨127,0,38⟩,⟨128,0,97⟩,⟨129,0,38⟩,⟨130,0,94⟩,⟨131,0,39⟩,⟨132,0,92⟩,⟨133,0,39⟩,⟨134,0,88⟩,⟨135,0,39⟩,⟨136,0,85⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_7_ok : h1Chunk2_7.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_8 : List PosRun := [⟨137,0,38⟩,⟨138,0,82⟩,⟨139,0,37⟩,⟨140,0,78⟩,⟨141,0,36⟩,⟨142,0,75⟩,⟨143,0,35⟩,⟨144,0,71⟩,⟨145,0,33⟩,⟨146,0,67⟩,⟨147,0,30⟩,⟨148,0,63⟩,⟨149,0,27⟩,⟨150,0,58⟩,⟨151,0,24⟩,⟨151,65,79⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_8_ok : h1Chunk2_8.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_9 : List PosRun := [⟨152,0,53⟩,⟨153,0,21⟩,⟨153,58,85⟩,⟨154,0,48⟩,⟨155,0,18⟩,⟨155,53,90⟩,⟨156,0,42⟩,⟨157,0,14⟩,⟨157,49,92⟩,⟨158,0,35⟩,⟨159,0,10⟩,⟨159,45,94⟩,⟨160,0,27⟩,⟨161,0,7⟩,⟨161,40,96⟩,⟨162,0,17⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_9_ok : h1Chunk2_9.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_10 : List PosRun := [⟨163,0,3⟩,⟨163,34,98⟩,⟨165,26,99⟩,⟨167,19,99⟩,⟨169,12,99⟩,⟨171,4,99⟩,⟨172,0,0⟩,⟨173,0,99⟩,⟨174,0,4⟩,⟨175,0,99⟩,⟨176,0,8⟩,⟨177,0,99⟩,⟨178,0,11⟩,⟨179,0,99⟩,⟨180,0,15⟩,⟨181,0,98⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_10_ok : h1Chunk2_10.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_11 : List PosRun := [⟨182,0,18⟩,⟨183,0,98⟩,⟨184,0,21⟩,⟨185,0,97⟩,⟨186,0,24⟩,⟨187,0,97⟩,⟨188,0,26⟩,⟨189,0,96⟩,⟨190,0,29⟩,⟨191,0,95⟩,⟨192,0,31⟩,⟨193,0,94⟩,⟨194,0,33⟩,⟨195,0,93⟩,⟨196,0,35⟩,⟨197,0,92⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_11_ok : h1Chunk2_11.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_12 : List PosRun := [⟨198,0,37⟩,⟨199,0,90⟩,⟨200,0,39⟩,⟨201,0,89⟩,⟨202,0,41⟩,⟨203,0,88⟩,⟨204,0,42⟩,⟨205,0,86⟩,⟨206,0,44⟩,⟨207,0,85⟩,⟨208,0,45⟩,⟨209,0,83⟩,⟨210,0,47⟩,⟨211,0,82⟩,⟨212,0,48⟩,⟨213,0,80⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_12_ok : h1Chunk2_12.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_13 : List PosRun := [⟨214,0,49⟩,⟨215,0,78⟩,⟨216,0,50⟩,⟨217,0,76⟩,⟨218,0,51⟩,⟨219,0,74⟩,⟨220,0,52⟩,⟨221,0,72⟩,⟨222,0,52⟩,⟨223,0,69⟩,⟨224,0,52⟩,⟨225,0,67⟩,⟨226,0,53⟩,⟨227,0,64⟩,⟨228,0,53⟩,⟨229,0,62⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_13_ok : h1Chunk2_13.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_14 : List PosRun := [⟨230,0,53⟩,⟨231,0,59⟩,⟨232,0,53⟩,⟨233,0,57⟩,⟨234,0,53⟩,⟨235,0,54⟩,⟨236,0,53⟩,⟨237,0,51⟩,⟨238,0,53⟩,⟨239,0,48⟩,⟨240,0,53⟩,⟨241,0,45⟩,⟨242,0,52⟩,⟨243,0,43⟩,⟨244,0,52⟩,⟨245,0,40⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_14_ok : h1Chunk2_14.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_15 : List PosRun := [⟨246,0,51⟩,⟨247,0,37⟩,⟨248,0,51⟩,⟨249,0,33⟩,⟨250,0,51⟩,⟨251,0,30⟩,⟨252,0,50⟩,⟨253,0,27⟩,⟨254,0,49⟩,⟨255,0,24⟩,⟨256,0,48⟩,⟨257,0,20⟩,⟨258,0,47⟩,⟨259,0,16⟩,⟨260,0,46⟩,⟨261,0,12⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_15_ok : h1Chunk2_15.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_16 : List PosRun := [⟨262,0,44⟩,⟨263,0,8⟩,⟨264,0,43⟩,⟨265,0,3⟩,⟨266,5,42⟩,⟨268,13,38⟩,⟨269,0,1⟩,⟨270,0,2⟩,⟨270,21,32⟩,⟨271,0,9⟩,⟨272,0,5⟩,⟨273,0,13⟩,⟨274,0,7⟩,⟨275,0,17⟩,⟨276,0,8⟩,⟨277,0,20⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_16_ok : h1Chunk2_16.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_17 : List PosRun := [⟨278,0,8⟩,⟨279,0,22⟩,⟨280,0,7⟩,⟨281,0,23⟩,⟨282,0,6⟩,⟨283,0,25⟩,⟨284,0,5⟩,⟨285,0,25⟩,⟨286,0,4⟩,⟨287,0,26⟩,⟨288,0,2⟩,⟨289,0,25⟩,⟨290,0,0⟩,⟨291,0,24⟩,⟨293,2,20⟩,⟨346,29,49⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_17_ok : h1Chunk2_17.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_18 : List PosRun := [⟨348,25,55⟩,⟨350,23,59⟩,⟨352,22,63⟩,⟨354,21,67⟩,⟨356,21,70⟩,⟨358,22,73⟩,⟨360,23,76⟩,⟨362,24,78⟩,⟨364,26,81⟩,⟨366,28,83⟩,⟨368,30,85⟩,⟨370,36,86⟩,⟨372,0,3⟩,⟨372,46,86⟩,⟨373,0,16⟩,⟨374,0,6⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_18_ok : h1Chunk2_18.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_19 : List PosRun := [⟨374,54,84⟩,⟨375,0,25⟩,⟨376,0,8⟩,⟨376,61,83⟩,⟨377,0,32⟩,⟨378,0,10⟩,⟨378,70,79⟩,⟨379,0,39⟩,⟨380,0,13⟩,⟨381,0,45⟩,⟨382,0,15⟩,⟨383,0,51⟩,⟨384,0,18⟩,⟨385,0,56⟩,⟨386,0,21⟩,⟨387,0,61⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_19_ok : h1Chunk2_19.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_20 : List PosRun := [⟨388,0,24⟩,⟨389,0,66⟩,⟨390,0,28⟩,⟨391,0,71⟩,⟨392,0,31⟩,⟨393,0,76⟩,⟨394,0,35⟩,⟨395,0,80⟩,⟨396,0,40⟩,⟨397,0,85⟩,⟨398,0,44⟩,⟨399,0,89⟩,⟨400,0,49⟩,⟨401,0,93⟩,⟨402,0,54⟩,⟨403,0,97⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_20_ok : h1Chunk2_20.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_21 : List PosRun := [⟨404,0,59⟩,⟨405,0,101⟩,⟨406,0,63⟩,⟨407,0,105⟩,⟨408,0,66⟩,⟨409,0,108⟩,⟨410,0,68⟩,⟨411,0,112⟩,⟨412,0,69⟩,⟨413,0,115⟩,⟨414,0,71⟩,⟨415,0,118⟩,⟨416,0,71⟩,⟨417,0,121⟩,⟨418,0,72⟩,⟨419,0,124⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_21_ok : h1Chunk2_21.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_22 : List PosRun := [⟨420,0,72⟩,⟨421,0,127⟩,⟨422,0,71⟩,⟨423,0,130⟩,⟨424,0,70⟩,⟨425,0,132⟩,⟨426,0,69⟩,⟨427,0,134⟩,⟨428,0,67⟩,⟨429,0,136⟩,⟨430,0,66⟩,⟨431,0,139⟩,⟨432,0,64⟩,⟨433,0,140⟩,⟨434,0,63⟩,⟨435,0,142⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_22_ok : h1Chunk2_22.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_23 : List PosRun := [⟨436,0,61⟩,⟨437,0,144⟩,⟨438,0,58⟩,⟨439,0,146⟩,⟨440,0,55⟩,⟨441,0,147⟩,⟨442,0,53⟩,⟨443,0,148⟩,⟨444,0,50⟩,⟨445,0,149⟩,⟨446,0,47⟩,⟨447,0,150⟩,⟨448,0,43⟩,⟨449,0,151⟩,⟨450,0,40⟩,⟨451,0,152⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_23_ok : h1Chunk2_23.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_24 : List PosRun := [⟨452,0,37⟩,⟨453,0,153⟩,⟨454,0,33⟩,⟨455,0,153⟩,⟨456,0,29⟩,⟨457,0,154⟩,⟨458,0,26⟩,⟨459,0,154⟩,⟨460,0,22⟩,⟨461,0,154⟩,⟨462,0,18⟩,⟨463,0,154⟩,⟨464,0,13⟩,⟨465,0,154⟩,⟨466,0,8⟩,⟨467,0,154⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_24_ok : h1Chunk2_24.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_25 : List PosRun := [⟨468,0,3⟩,⟨469,0,154⟩,⟨471,3,153⟩,⟨473,14,152⟩,⟨474,0,11⟩,⟨475,0,2⟩,⟨475,20,151⟩,⟨476,0,19⟩,⟨477,0,8⟩,⟨477,22,150⟩,⟨478,0,25⟩,⟨479,0,18⟩,⟨479,19,37⟩,⟨479,38,74⟩,⟨479,75,149⟩,⟨480,0,30⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_25_ok : h1Chunk2_25.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_26 : List PosRun := [⟨481,0,37⟩,⟨481,38,74⟩,⟨481,75,148⟩,⟨482,0,34⟩,⟨483,0,36⟩,⟨483,37,73⟩,⟨483,74,146⟩,⟨484,0,38⟩,⟨485,0,72⟩,⟨485,73,145⟩,⟨486,0,42⟩,⟨487,0,71⟩,⟨487,72,143⟩,⟨488,0,45⟩,⟨489,0,70⟩,⟨489,71,141⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_26_ok : h1Chunk2_26.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_27 : List PosRun := [⟨490,0,48⟩,⟨491,0,139⟩,⟨492,0,50⟩,⟨493,0,137⟩,⟨494,0,52⟩,⟨495,0,135⟩,⟨496,0,54⟩,⟨497,0,132⟩,⟨498,0,56⟩,⟨499,0,130⟩,⟨500,0,58⟩,⟨501,0,127⟩,⟨502,0,59⟩,⟨503,0,125⟩,⟨504,0,60⟩,⟨505,0,122⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_27_ok : h1Chunk2_27.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Chunk2_28 : List PosRun := [⟨506,0,61⟩,⟨507,0,119⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk2_28_ok : h1Chunk2_28.all (directCheckCached h1CertifiedBox2) = true := by decide +kernel
def h1Certificate2 : List PosRun := ((((h1Chunk2_0 ++ (h1Chunk2_1 ++ h1Chunk2_2)) ++ ((h1Chunk2_3 ++ h1Chunk2_4) ++ (h1Chunk2_5 ++ h1Chunk2_6))) ++ ((h1Chunk2_7 ++ (h1Chunk2_8 ++ h1Chunk2_9)) ++ ((h1Chunk2_10 ++ h1Chunk2_11) ++ (h1Chunk2_12 ++ h1Chunk2_13)))) ++ (((h1Chunk2_14 ++ (h1Chunk2_15 ++ h1Chunk2_16)) ++ ((h1Chunk2_17 ++ h1Chunk2_18) ++ (h1Chunk2_19 ++ h1Chunk2_20))) ++ (((h1Chunk2_21 ++ h1Chunk2_22) ++ (h1Chunk2_23 ++ h1Chunk2_24)) ++ ((h1Chunk2_25 ++ h1Chunk2_26) ++ (h1Chunk2_27 ++ h1Chunk2_28)))))

set_option maxHeartbeats 0 in
theorem h1Structure2 : (structurallyValid 0 h1Certificate2 && decide (25992 ≤ runCount h1Certificate2)) = true := by
  decide +kernel
theorem h1Verified2 : directVerify h1CertifiedBox2 h1Certificate2 = true := by
  have hc : h1Certificate2.all (directCheckCached h1CertifiedBox2) = true := by
    simp only [h1Certificate2,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h1Chunk2_0_ok,⟨h1Chunk2_1_ok,h1Chunk2_2_ok⟩⟩,⟨⟨h1Chunk2_3_ok,h1Chunk2_4_ok⟩,⟨h1Chunk2_5_ok,h1Chunk2_6_ok⟩⟩⟩,⟨⟨h1Chunk2_7_ok,⟨h1Chunk2_8_ok,h1Chunk2_9_ok⟩⟩,⟨⟨h1Chunk2_10_ok,h1Chunk2_11_ok⟩,⟨h1Chunk2_12_ok,h1Chunk2_13_ok⟩⟩⟩⟩,⟨⟨⟨h1Chunk2_14_ok,⟨h1Chunk2_15_ok,h1Chunk2_16_ok⟩⟩,⟨⟨h1Chunk2_17_ok,h1Chunk2_18_ok⟩,⟨h1Chunk2_19_ok,h1Chunk2_20_ok⟩⟩⟩,⟨⟨⟨h1Chunk2_21_ok,h1Chunk2_22_ok⟩,⟨h1Chunk2_23_ok,h1Chunk2_24_ok⟩⟩,⟨⟨h1Chunk2_25_ok,h1Chunk2_26_ok⟩,⟨h1Chunk2_27_ok,h1Chunk2_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h1Structure2,Bool.true_and]
  have he : directCheckCached h1CertifiedBox2 = directCheck h1CertifiedBox2 := funext (directCheckCached_eq h1CertifiedBox2)
  exact (congrArg (fun f => h1Certificate2.all f = true) he).mp hc
def h1CertifiedBox3 : H4Box := h1Box 4 1 4 0 0 3
def h1Chunk3_0 : List PosRun := [⟨0,0,116⟩,⟨1,0,63⟩,⟨2,0,112⟩,⟨3,0,62⟩,⟨4,0,108⟩,⟨5,0,61⟩,⟨6,0,103⟩,⟨7,0,59⟩,⟨8,0,98⟩,⟨9,0,57⟩,⟨10,0,92⟩,⟨11,0,55⟩,⟨12,0,85⟩,⟨13,0,52⟩,⟨14,0,76⟩,⟨15,0,49⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_0_ok : h1Chunk3_0.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_1 : List PosRun := [⟨16,0,69⟩,⟨17,0,46⟩,⟨18,0,64⟩,⟨19,0,43⟩,⟨20,0,59⟩,⟨21,0,40⟩,⟨22,0,55⟩,⟨23,0,38⟩,⟨24,0,52⟩,⟨25,0,35⟩,⟨26,0,49⟩,⟨27,0,33⟩,⟨28,0,46⟩,⟨29,0,31⟩,⟨30,0,44⟩,⟨31,0,29⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_1_ok : h1Chunk3_1.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_2 : List PosRun := [⟨32,0,41⟩,⟨33,0,28⟩,⟨34,0,39⟩,⟨35,0,26⟩,⟨36,0,36⟩,⟨37,0,25⟩,⟨38,0,34⟩,⟨39,0,24⟩,⟨40,0,32⟩,⟨41,0,23⟩,⟨42,0,30⟩,⟨43,0,22⟩,⟨44,0,28⟩,⟨45,0,21⟩,⟨46,0,26⟩,⟨47,0,20⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_2_ok : h1Chunk3_2.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_3 : List PosRun := [⟨48,0,23⟩,⟨49,0,19⟩,⟨50,0,21⟩,⟨51,0,18⟩,⟨52,0,19⟩,⟨53,0,17⟩,⟨54,0,16⟩,⟨55,0,16⟩,⟨56,0,14⟩,⟨57,0,15⟩,⟨58,0,11⟩,⟨59,0,13⟩,⟨60,0,8⟩,⟨60,65,86⟩,⟨61,0,11⟩,⟨62,0,2⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_3_ok : h1Chunk3_3.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_4 : List PosRun := [⟨62,48,97⟩,⟨63,0,3⟩,⟨64,38,102⟩,⟨66,32,106⟩,⟨68,27,110⟩,⟨70,23,112⟩,⟨72,19,114⟩,⟨74,15,116⟩,⟨76,10,118⟩,⟨78,6,120⟩,⟨80,1,121⟩,⟨82,0,122⟩,⟨83,0,0⟩,⟨84,0,123⟩,⟨85,0,2⟩,⟨86,0,124⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_4_ok : h1Chunk3_4.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_5 : List PosRun := [⟨87,0,4⟩,⟨88,0,125⟩,⟨89,0,6⟩,⟨90,0,125⟩,⟨91,0,7⟩,⟨92,0,126⟩,⟨93,0,9⟩,⟨94,0,126⟩,⟨95,0,11⟩,⟨96,0,126⟩,⟨97,0,13⟩,⟨98,0,126⟩,⟨99,0,14⟩,⟨100,0,126⟩,⟨101,0,16⟩,⟨102,0,125⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_5_ok : h1Chunk3_5.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_6 : List PosRun := [⟨103,0,18⟩,⟨104,0,125⟩,⟨105,0,20⟩,⟨106,0,124⟩,⟨107,0,21⟩,⟨108,0,123⟩,⟨109,0,23⟩,⟨110,0,122⟩,⟨111,0,24⟩,⟨112,0,121⟩,⟨113,0,26⟩,⟨114,0,119⟩,⟨115,0,28⟩,⟨116,0,117⟩,⟨117,0,29⟩,⟨118,0,115⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_6_ok : h1Chunk3_6.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_7 : List PosRun := [⟨119,0,30⟩,⟨120,0,113⟩,⟨121,0,31⟩,⟨122,0,111⟩,⟨123,0,32⟩,⟨124,0,109⟩,⟨125,0,33⟩,⟨126,0,106⟩,⟨127,0,34⟩,⟨128,0,104⟩,⟨129,0,34⟩,⟨130,0,101⟩,⟨131,0,35⟩,⟨132,0,98⟩,⟨133,0,35⟩,⟨134,0,95⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_7_ok : h1Chunk3_7.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_8 : List PosRun := [⟨135,0,35⟩,⟨136,0,91⟩,⟨137,0,34⟩,⟨138,0,88⟩,⟨139,0,34⟩,⟨140,0,84⟩,⟨141,0,33⟩,⟨142,0,81⟩,⟨143,0,32⟩,⟨144,0,77⟩,⟨145,0,31⟩,⟨146,0,72⟩,⟨147,0,29⟩,⟨148,0,68⟩,⟨149,0,27⟩,⟨150,0,63⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_8_ok : h1Chunk3_8.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_9 : List PosRun := [⟨151,0,25⟩,⟨152,0,58⟩,⟨153,0,22⟩,⟨154,0,53⟩,⟨155,0,20⟩,⟨155,61,81⟩,⟨156,0,47⟩,⟨157,0,17⟩,⟨157,54,86⟩,⟨158,0,40⟩,⟨159,0,13⟩,⟨159,49,88⟩,⟨160,0,33⟩,⟨161,0,10⟩,⟨161,43,90⟩,⟨162,0,23⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_9_ok : h1Chunk3_9.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_10 : List PosRun := [⟨163,0,7⟩,⟨163,37,92⟩,⟨164,0,10⟩,⟨165,0,2⟩,⟨165,28,93⟩,⟨167,20,94⟩,⟨169,15,94⟩,⟨171,9,94⟩,⟨173,4,94⟩,⟨174,0,0⟩,⟨175,0,94⟩,⟨176,0,3⟩,⟨177,0,94⟩,⟨178,0,6⟩,⟨179,0,94⟩,⟨180,0,9⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_10_ok : h1Chunk3_10.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_11 : List PosRun := [⟨181,0,94⟩,⟨182,0,12⟩,⟨183,0,93⟩,⟨184,0,15⟩,⟨185,0,93⟩,⟨186,0,17⟩,⟨187,0,92⟩,⟨188,0,20⟩,⟨189,0,91⟩,⟨190,0,22⟩,⟨191,0,90⟩,⟨192,0,24⟩,⟨193,0,90⟩,⟨194,0,26⟩,⟨195,0,89⟩,⟨196,0,28⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_11_ok : h1Chunk3_11.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_12 : List PosRun := [⟨197,0,87⟩,⟨198,0,30⟩,⟨199,0,86⟩,⟨200,0,32⟩,⟨201,0,85⟩,⟨202,0,34⟩,⟨203,0,84⟩,⟨204,0,35⟩,⟨205,0,83⟩,⟨206,0,37⟩,⟨207,0,81⟩,⟨208,0,38⟩,⟨209,0,80⟩,⟨210,0,39⟩,⟨211,0,78⟩,⟨212,0,41⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_12_ok : h1Chunk3_12.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_13 : List PosRun := [⟨213,0,77⟩,⟨214,0,42⟩,⟨215,0,75⟩,⟨216,0,43⟩,⟨217,0,73⟩,⟨218,0,44⟩,⟨219,0,71⟩,⟨220,0,44⟩,⟨221,0,69⟩,⟨222,0,45⟩,⟨223,0,67⟩,⟨224,0,46⟩,⟨225,0,65⟩,⟨226,0,46⟩,⟨227,0,62⟩,⟨228,0,47⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_13_ok : h1Chunk3_13.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_14 : List PosRun := [⟨229,0,60⟩,⟨230,0,47⟩,⟨231,0,58⟩,⟨232,0,47⟩,⟨233,0,55⟩,⟨234,0,47⟩,⟨235,0,53⟩,⟨236,0,47⟩,⟨237,0,50⟩,⟨238,0,47⟩,⟨239,0,47⟩,⟨240,0,47⟩,⟨241,0,45⟩,⟨242,0,47⟩,⟨243,0,42⟩,⟨244,0,47⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_14_ok : h1Chunk3_14.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_15 : List PosRun := [⟨245,0,39⟩,⟨246,0,47⟩,⟨247,0,36⟩,⟨248,0,46⟩,⟨249,0,33⟩,⟨250,0,46⟩,⟨251,0,30⟩,⟨252,0,46⟩,⟨253,0,27⟩,⟨254,0,45⟩,⟨255,0,24⟩,⟨256,0,44⟩,⟨257,0,21⟩,⟨258,0,43⟩,⟨259,0,17⟩,⟨260,0,42⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_15_ok : h1Chunk3_15.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_16 : List PosRun := [⟨261,0,13⟩,⟨262,0,41⟩,⟨263,0,9⟩,⟨264,0,40⟩,⟨265,0,5⟩,⟨266,0,38⟩,⟨267,0,0⟩,⟨268,10,36⟩,⟨269,0,2⟩,⟨270,0,3⟩,⟨270,18,31⟩,⟨271,0,10⟩,⟨272,0,6⟩,⟨273,0,14⟩,⟨274,0,8⟩,⟨275,0,18⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_16_ok : h1Chunk3_16.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_17 : List PosRun := [⟨276,0,9⟩,⟨277,0,21⟩,⟨278,0,9⟩,⟨279,0,24⟩,⟨280,0,8⟩,⟨281,0,26⟩,⟨282,0,7⟩,⟨283,0,27⟩,⟨284,0,6⟩,⟨285,0,28⟩,⟨286,0,5⟩,⟨287,0,29⟩,⟨288,0,3⟩,⟨289,0,29⟩,⟨290,0,1⟩,⟨291,0,28⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_17_ok : h1Chunk3_17.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_18 : List PosRun := [⟨293,0,26⟩,⟨295,8,21⟩,⟨354,42,51⟩,⟨356,38,58⟩,⟨358,36,63⟩,⟨360,35,67⟩,⟨362,34,71⟩,⟨364,34,74⟩,⟨366,34,77⟩,⟨368,35,79⟩,⟨370,37,81⟩,⟨372,0,6⟩,⟨372,49,80⟩,⟨373,0,18⟩,⟨374,0,9⟩,⟨374,59,77⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_18_ok : h1Chunk3_18.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_19 : List PosRun := [⟨375,0,27⟩,⟨376,0,11⟩,⟨377,0,35⟩,⟨378,0,13⟩,⟨379,0,42⟩,⟨380,0,15⟩,⟨381,0,48⟩,⟨382,0,17⟩,⟨383,0,54⟩,⟨384,0,19⟩,⟨385,0,60⟩,⟨386,0,22⟩,⟨387,0,65⟩,⟨388,0,24⟩,⟨389,0,71⟩,⟨390,0,27⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_19_ok : h1Chunk3_19.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_20 : List PosRun := [⟨391,0,76⟩,⟨392,0,30⟩,⟨393,0,81⟩,⟨394,0,33⟩,⟨395,0,85⟩,⟨396,0,36⟩,⟨397,0,90⟩,⟨398,0,39⟩,⟨399,0,94⟩,⟨400,0,42⟩,⟨401,0,98⟩,⟨402,0,46⟩,⟨403,0,102⟩,⟨404,0,49⟩,⟨405,0,106⟩,⟨406,0,53⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_20_ok : h1Chunk3_20.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_21 : List PosRun := [⟨407,0,110⟩,⟨408,0,56⟩,⟨409,0,114⟩,⟨410,0,59⟩,⟨411,0,117⟩,⟨412,0,61⟩,⟨413,0,121⟩,⟨414,0,63⟩,⟨415,0,124⟩,⟨416,0,64⟩,⟨417,0,127⟩,⟨418,0,65⟩,⟨419,0,130⟩,⟨420,0,66⟩,⟨421,0,133⟩,⟨422,0,66⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_21_ok : h1Chunk3_21.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_22 : List PosRun := [⟨423,0,135⟩,⟨424,0,66⟩,⟨425,0,138⟩,⟨426,0,65⟩,⟨427,0,140⟩,⟨428,0,64⟩,⟨429,0,143⟩,⟨430,0,63⟩,⟨431,0,145⟩,⟨432,0,62⟩,⟨433,0,147⟩,⟨434,0,61⟩,⟨435,0,149⟩,⟨436,0,59⟩,⟨437,0,150⟩,⟨438,0,57⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_22_ok : h1Chunk3_22.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_23 : List PosRun := [⟨439,0,152⟩,⟨440,0,55⟩,⟨441,0,154⟩,⟨442,0,52⟩,⟨443,0,155⟩,⟨444,0,49⟩,⟨445,0,156⟩,⟨446,0,46⟩,⟨447,0,157⟩,⟨448,0,43⟩,⟨449,0,158⟩,⟨450,0,40⟩,⟨451,0,159⟩,⟨452,0,37⟩,⟨453,0,159⟩,⟨454,0,33⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_23_ok : h1Chunk3_23.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_24 : List PosRun := [⟨455,0,160⟩,⟨456,0,30⟩,⟨457,0,160⟩,⟨458,0,26⟩,⟨459,0,161⟩,⟨460,0,23⟩,⟨461,0,161⟩,⟨462,0,19⟩,⟨463,0,161⟩,⟨464,0,15⟩,⟨465,0,161⟩,⟨466,0,10⟩,⟨467,0,161⟩,⟨468,0,5⟩,⟨469,0,161⟩,⟨470,0,0⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_24_ok : h1Chunk3_24.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_25 : List PosRun := [⟨471,0,160⟩,⟨473,10,159⟩,⟨474,0,12⟩,⟨475,0,3⟩,⟨475,18,159⟩,⟨476,0,20⟩,⟨477,0,10⟩,⟨477,21,158⟩,⟨478,0,26⟩,⟨479,0,19⟩,⟨479,20,39⟩,⟨479,40,78⟩,⟨479,79,156⟩,⟨480,0,32⟩,⟨481,0,38⟩,⟨481,39,77⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_25_ok : h1Chunk3_25.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_26 : List PosRun := [⟨481,78,155⟩,⟨482,0,36⟩,⟨483,0,38⟩,⟨483,39,77⟩,⟨483,78,154⟩,⟨484,0,40⟩,⟨485,0,38⟩,⟨485,39,76⟩,⟨485,77,152⟩,⟨486,0,44⟩,⟨487,0,75⟩,⟨487,76,150⟩,⟨488,0,47⟩,⟨489,0,74⟩,⟨489,75,149⟩,⟨490,0,49⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_26_ok : h1Chunk3_26.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_27 : List PosRun := [⟨491,0,73⟩,⟨491,74,147⟩,⟨492,0,52⟩,⟨493,0,72⟩,⟨493,73,144⟩,⟨494,0,54⟩,⟨495,0,71⟩,⟨495,72,142⟩,⟨496,0,56⟩,⟨497,0,70⟩,⟨497,71,140⟩,⟨498,0,58⟩,⟨499,0,69⟩,⟨499,70,138⟩,⟨500,0,59⟩,⟨501,0,135⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_27_ok : h1Chunk3_27.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Chunk3_28 : List PosRun := [⟨502,0,61⟩,⟨503,0,132⟩,⟨504,0,62⟩,⟨505,0,129⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk3_28_ok : h1Chunk3_28.all (directCheckCached h1CertifiedBox3) = true := by decide +kernel
def h1Certificate3 : List PosRun := ((((h1Chunk3_0 ++ (h1Chunk3_1 ++ h1Chunk3_2)) ++ ((h1Chunk3_3 ++ h1Chunk3_4) ++ (h1Chunk3_5 ++ h1Chunk3_6))) ++ ((h1Chunk3_7 ++ (h1Chunk3_8 ++ h1Chunk3_9)) ++ ((h1Chunk3_10 ++ h1Chunk3_11) ++ (h1Chunk3_12 ++ h1Chunk3_13)))) ++ (((h1Chunk3_14 ++ (h1Chunk3_15 ++ h1Chunk3_16)) ++ ((h1Chunk3_17 ++ h1Chunk3_18) ++ (h1Chunk3_19 ++ h1Chunk3_20))) ++ (((h1Chunk3_21 ++ h1Chunk3_22) ++ (h1Chunk3_23 ++ h1Chunk3_24)) ++ ((h1Chunk3_25 ++ h1Chunk3_26) ++ (h1Chunk3_27 ++ h1Chunk3_28)))))

set_option maxHeartbeats 0 in
theorem h1Structure3 : (structurallyValid 0 h1Certificate3 && decide (25992 ≤ runCount h1Certificate3)) = true := by
  decide +kernel
theorem h1Verified3 : directVerify h1CertifiedBox3 h1Certificate3 = true := by
  have hc : h1Certificate3.all (directCheckCached h1CertifiedBox3) = true := by
    simp only [h1Certificate3,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h1Chunk3_0_ok,⟨h1Chunk3_1_ok,h1Chunk3_2_ok⟩⟩,⟨⟨h1Chunk3_3_ok,h1Chunk3_4_ok⟩,⟨h1Chunk3_5_ok,h1Chunk3_6_ok⟩⟩⟩,⟨⟨h1Chunk3_7_ok,⟨h1Chunk3_8_ok,h1Chunk3_9_ok⟩⟩,⟨⟨h1Chunk3_10_ok,h1Chunk3_11_ok⟩,⟨h1Chunk3_12_ok,h1Chunk3_13_ok⟩⟩⟩⟩,⟨⟨⟨h1Chunk3_14_ok,⟨h1Chunk3_15_ok,h1Chunk3_16_ok⟩⟩,⟨⟨h1Chunk3_17_ok,h1Chunk3_18_ok⟩,⟨h1Chunk3_19_ok,h1Chunk3_20_ok⟩⟩⟩,⟨⟨⟨h1Chunk3_21_ok,h1Chunk3_22_ok⟩,⟨h1Chunk3_23_ok,h1Chunk3_24_ok⟩⟩,⟨⟨h1Chunk3_25_ok,h1Chunk3_26_ok⟩,⟨h1Chunk3_27_ok,h1Chunk3_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h1Structure3,Bool.true_and]
  have he : directCheckCached h1CertifiedBox3 = directCheck h1CertifiedBox3 := funext (directCheckCached_eq h1CertifiedBox3)
  exact (congrArg (fun f => h1Certificate3.all f = true) he).mp hc
def h1CertifiedBox4 : H4Box := h1Box 4 1 4 1 0 3
def h1Chunk4_0 : List PosRun := [⟨0,0,114⟩,⟨1,0,62⟩,⟨2,0,109⟩,⟨3,0,61⟩,⟨4,0,105⟩,⟨5,0,60⟩,⟨6,0,99⟩,⟨7,0,58⟩,⟨8,0,93⟩,⟨9,0,56⟩,⟨10,0,87⟩,⟨11,0,53⟩,⟨12,0,78⟩,⟨13,0,50⟩,⟨14,0,70⟩,⟨15,0,47⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_0_ok : h1Chunk4_0.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_1 : List PosRun := [⟨16,0,64⟩,⟨17,0,44⟩,⟨18,0,60⟩,⟨19,0,42⟩,⟨20,0,56⟩,⟨21,0,39⟩,⟨22,0,52⟩,⟨23,0,36⟩,⟨24,0,49⟩,⟨25,0,34⟩,⟨26,0,46⟩,⟨27,0,32⟩,⟨28,0,44⟩,⟨29,0,30⟩,⟨30,0,41⟩,⟨31,0,29⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_1_ok : h1Chunk4_1.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_2 : List PosRun := [⟨32,0,39⟩,⟨33,0,27⟩,⟨34,0,37⟩,⟨35,0,26⟩,⟨36,0,35⟩,⟨37,0,25⟩,⟨38,0,33⟩,⟨39,0,24⟩,⟨40,0,31⟩,⟨41,0,23⟩,⟨42,0,29⟩,⟨43,0,22⟩,⟨44,0,27⟩,⟨45,0,21⟩,⟨46,0,24⟩,⟨47,0,20⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_2_ok : h1Chunk4_2.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_3 : List PosRun := [⟨48,0,22⟩,⟨49,0,19⟩,⟨50,0,19⟩,⟨51,0,18⟩,⟨52,0,17⟩,⟨53,0,17⟩,⟨54,0,15⟩,⟨55,0,16⟩,⟨56,0,13⟩,⟨57,0,15⟩,⟨58,0,10⟩,⟨59,0,13⟩,⟨60,0,6⟩,⟨60,54,95⟩,⟨61,0,9⟩,⟨62,40,102⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_3_ok : h1Chunk4_3.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_4 : List PosRun := [⟨64,34,106⟩,⟨66,28,110⟩,⟨68,24,113⟩,⟨70,20,115⟩,⟨72,16,117⟩,⟨74,11,119⟩,⟨76,7,120⟩,⟨78,2,122⟩,⟨80,0,123⟩,⟨81,0,0⟩,⟨82,0,124⟩,⟨83,0,2⟩,⟨84,0,125⟩,⟨85,0,4⟩,⟨86,0,126⟩,⟨87,0,5⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_4_ok : h1Chunk4_4.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_5 : List PosRun := [⟨88,0,126⟩,⟨89,0,7⟩,⟨90,0,127⟩,⟨91,0,9⟩,⟨92,0,127⟩,⟨93,0,11⟩,⟨94,0,127⟩,⟨95,0,12⟩,⟨96,0,127⟩,⟨97,0,14⟩,⟨98,0,127⟩,⟨99,0,16⟩,⟨100,0,126⟩,⟨101,0,18⟩,⟨102,0,126⟩,⟨103,0,19⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_5_ok : h1Chunk4_5.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_6 : List PosRun := [⟨104,0,125⟩,⟨105,0,21⟩,⟨106,0,124⟩,⟨107,0,23⟩,⟨108,0,123⟩,⟨109,0,24⟩,⟨110,0,122⟩,⟨111,0,26⟩,⟨112,0,121⟩,⟨113,0,28⟩,⟨114,0,119⟩,⟨115,0,29⟩,⟨116,0,117⟩,⟨117,0,30⟩,⟨118,0,115⟩,⟨119,0,31⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_6_ok : h1Chunk4_6.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_7 : List PosRun := [⟨120,0,113⟩,⟨121,0,32⟩,⟨122,0,111⟩,⟨123,0,33⟩,⟨124,0,108⟩,⟨125,0,34⟩,⟨126,0,106⟩,⟨127,0,35⟩,⟨128,0,103⟩,⟨129,0,35⟩,⟨130,0,100⟩,⟨131,0,35⟩,⟨132,0,97⟩,⟨133,0,36⟩,⟨134,0,94⟩,⟨135,0,35⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_7_ok : h1Chunk4_7.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_8 : List PosRun := [⟨136,0,90⟩,⟨137,0,35⟩,⟨138,0,87⟩,⟨139,0,34⟩,⟨140,0,83⟩,⟨141,0,33⟩,⟨142,0,79⟩,⟨143,0,32⟩,⟨144,0,75⟩,⟨145,0,31⟩,⟨146,0,71⟩,⟨147,0,29⟩,⟨148,0,66⟩,⟨149,0,27⟩,⟨150,0,62⟩,⟨151,0,24⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_8_ok : h1Chunk4_8.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_9 : List PosRun := [⟨152,0,57⟩,⟨153,0,21⟩,⟨153,65,79⟩,⟨154,0,51⟩,⟨155,0,19⟩,⟨155,57,85⟩,⟨156,0,45⟩,⟨157,0,16⟩,⟨157,51,88⟩,⟨158,0,38⟩,⟨159,0,12⟩,⟨159,46,90⟩,⟨160,0,29⟩,⟨161,0,9⟩,⟨161,41,92⟩,⟨162,0,19⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_9_ok : h1Chunk4_9.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_10 : List PosRun := [⟨163,0,5⟩,⟨163,34,93⟩,⟨165,24,95⟩,⟨167,18,95⟩,⟨169,12,95⟩,⟨171,7,95⟩,⟨173,2,95⟩,⟨174,0,1⟩,⟨175,0,95⟩,⟨176,0,4⟩,⟨177,0,94⟩,⟨178,0,7⟩,⟨179,0,94⟩,⟨180,0,10⟩,⟨181,0,94⟩,⟨182,0,13⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_10_ok : h1Chunk4_10.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_11 : List PosRun := [⟨183,0,93⟩,⟨184,0,16⟩,⟨185,0,93⟩,⟨186,0,18⟩,⟨187,0,92⟩,⟨188,0,21⟩,⟨189,0,91⟩,⟨190,0,23⟩,⟨191,0,90⟩,⟨192,0,25⟩,⟨193,0,89⟩,⟨194,0,27⟩,⟨195,0,88⟩,⟨196,0,29⟩,⟨197,0,87⟩,⟨198,0,31⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_11_ok : h1Chunk4_11.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_12 : List PosRun := [⟨199,0,86⟩,⟨200,0,32⟩,⟨201,0,85⟩,⟨202,0,34⟩,⟨203,0,84⟩,⟨204,0,35⟩,⟨205,0,82⟩,⟨206,0,37⟩,⟨207,0,81⟩,⟨208,0,38⟩,⟨209,0,79⟩,⟨210,0,39⟩,⟨211,0,78⟩,⟨212,0,41⟩,⟨213,0,76⟩,⟨214,0,42⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_12_ok : h1Chunk4_12.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_13 : List PosRun := [⟨215,0,74⟩,⟨216,0,43⟩,⟨217,0,72⟩,⟨218,0,43⟩,⟨219,0,70⟩,⟨220,0,44⟩,⟨221,0,68⟩,⟨222,0,45⟩,⟨223,0,66⟩,⟨224,0,45⟩,⟨225,0,64⟩,⟨226,0,46⟩,⟨227,0,62⟩,⟨228,0,46⟩,⟨229,0,59⟩,⟨230,0,46⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_13_ok : h1Chunk4_13.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_14 : List PosRun := [⟨231,0,57⟩,⟨232,0,46⟩,⟨233,0,54⟩,⟨234,0,46⟩,⟨235,0,52⟩,⟨236,0,46⟩,⟨237,0,49⟩,⟨238,0,46⟩,⟨239,0,46⟩,⟨240,0,46⟩,⟨241,0,44⟩,⟨242,0,46⟩,⟨243,0,41⟩,⟨244,0,46⟩,⟨245,0,38⟩,⟨246,0,45⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_14_ok : h1Chunk4_14.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_15 : List PosRun := [⟨247,0,35⟩,⟨248,0,45⟩,⟨249,0,32⟩,⟨250,0,45⟩,⟨251,0,29⟩,⟨252,0,44⟩,⟨253,0,26⟩,⟨254,0,44⟩,⟨255,0,23⟩,⟨256,0,43⟩,⟨257,0,20⟩,⟨258,0,42⟩,⟨259,0,16⟩,⟨260,0,41⟩,⟨261,0,12⟩,⟨262,0,39⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_15_ok : h1Chunk4_15.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_16 : List PosRun := [⟨263,0,8⟩,⟨264,0,38⟩,⟨265,0,3⟩,⟨266,4,37⟩,⟨268,0,0⟩,⟨268,13,33⟩,⟨269,0,6⟩,⟨270,0,4⟩,⟨271,0,11⟩,⟨272,0,7⟩,⟨273,0,16⟩,⟨274,0,8⟩,⟨275,0,19⟩,⟨276,0,8⟩,⟨277,0,22⟩,⟨278,0,8⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_16_ok : h1Chunk4_16.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_17 : List PosRun := [⟨279,0,24⟩,⟨280,0,7⟩,⟨281,0,25⟩,⟨282,0,6⟩,⟨283,0,26⟩,⟨284,0,5⟩,⟨285,0,27⟩,⟨286,0,3⟩,⟨287,0,27⟩,⟨288,0,1⟩,⟨289,0,27⟩,⟨291,0,25⟩,⟨293,7,20⟩,⟨352,41,50⟩,⟨354,36,57⟩,⟨356,34,62⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_17_ok : h1Chunk4_17.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_18 : List PosRun := [⟨358,33,66⟩,⟨360,33,70⟩,⟨362,33,73⟩,⟨364,33,76⟩,⟨366,34,78⟩,⟨368,34,81⟩,⟨370,0,3⟩,⟨370,41,81⟩,⟨371,0,9⟩,⟨372,0,8⟩,⟨372,52,80⟩,⟨373,0,22⟩,⟨374,0,10⟩,⟨374,63,77⟩,⟨375,0,31⟩,⟨376,0,12⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_18_ok : h1Chunk4_18.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_19 : List PosRun := [⟨377,0,38⟩,⟨378,0,14⟩,⟨379,0,45⟩,⟨380,0,16⟩,⟨381,0,51⟩,⟨382,0,18⟩,⟨383,0,57⟩,⟨384,0,21⟩,⟨385,0,62⟩,⟨386,0,23⟩,⟨387,0,68⟩,⟨388,0,26⟩,⟨389,0,73⟩,⟨390,0,28⟩,⟨391,0,78⟩,⟨392,0,31⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_19_ok : h1Chunk4_19.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_20 : List PosRun := [⟨393,0,83⟩,⟨394,0,34⟩,⟨395,0,87⟩,⟨396,0,38⟩,⟨397,0,92⟩,⟨398,0,41⟩,⟨399,0,96⟩,⟨400,0,44⟩,⟨401,0,100⟩,⟨402,0,48⟩,⟨403,0,104⟩,⟨404,0,52⟩,⟨405,0,108⟩,⟨406,0,55⟩,⟨407,0,112⟩,⟨408,0,58⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_20_ok : h1Chunk4_20.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_21 : List PosRun := [⟨409,0,115⟩,⟨410,0,60⟩,⟨411,0,119⟩,⟨412,0,63⟩,⟨413,0,122⟩,⟨414,0,64⟩,⟨415,0,125⟩,⟨416,0,65⟩,⟨417,0,128⟩,⟨418,0,66⟩,⟨419,0,131⟩,⟨420,0,67⟩,⟨421,0,134⟩,⟨422,0,66⟩,⟨423,0,136⟩,⟨424,0,66⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_21_ok : h1Chunk4_21.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_22 : List PosRun := [⟨425,0,139⟩,⟨426,0,65⟩,⟨427,0,141⟩,⟨428,0,64⟩,⟨429,0,143⟩,⟨430,0,63⟩,⟨431,0,145⟩,⟨432,0,62⟩,⟨433,0,147⟩,⟨434,0,60⟩,⟨435,0,149⟩,⟨436,0,58⟩,⟨437,0,151⟩,⟨438,0,56⟩,⟨439,0,153⟩,⟨440,0,53⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_22_ok : h1Chunk4_22.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_23 : List PosRun := [⟨441,0,154⟩,⟨442,0,50⟩,⟨443,0,155⟩,⟨444,0,48⟩,⟨445,0,156⟩,⟨446,0,45⟩,⟨447,0,157⟩,⟨448,0,41⟩,⟨449,0,158⟩,⟨450,0,38⟩,⟨451,0,159⟩,⟨452,0,35⟩,⟨453,0,159⟩,⟨454,0,32⟩,⟨455,0,160⟩,⟨456,0,28⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_23_ok : h1Chunk4_23.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_24 : List PosRun := [⟨457,0,160⟩,⟨458,0,24⟩,⟨459,0,161⟩,⟨460,0,21⟩,⟨461,0,161⟩,⟨462,0,17⟩,⟨463,0,161⟩,⟨464,0,13⟩,⟨465,0,161⟩,⟨466,0,8⟩,⟨467,0,160⟩,⟨468,0,3⟩,⟨469,0,160⟩,⟨471,3,159⟩,⟨472,0,3⟩,⟨473,14,159⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_24_ok : h1Chunk4_24.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_25 : List PosRun := [⟨474,0,16⟩,⟨475,0,5⟩,⟨475,20,158⟩,⟨476,0,23⟩,⟨477,0,13⟩,⟨477,22,157⟩,⟨478,0,29⟩,⟨479,0,19⟩,⟨479,20,38⟩,⟨479,39,77⟩,⟨479,78,155⟩,⟨480,0,34⟩,⟨481,0,38⟩,⟨481,39,77⟩,⟨481,78,154⟩,⟨482,0,38⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_25_ok : h1Chunk4_25.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_26 : List PosRun := [⟨483,0,38⟩,⟨483,39,76⟩,⟨483,77,152⟩,⟨484,0,41⟩,⟨485,0,37⟩,⟨485,38,75⟩,⟨485,76,151⟩,⟨486,0,45⟩,⟨487,0,74⟩,⟨487,75,149⟩,⟨488,0,48⟩,⟨489,0,73⟩,⟨489,74,147⟩,⟨490,0,50⟩,⟨491,0,72⟩,⟨491,73,145⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_26_ok : h1Chunk4_26.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_27 : List PosRun := [⟨492,0,53⟩,⟨493,0,71⟩,⟨493,72,143⟩,⟨494,0,55⟩,⟨495,0,70⟩,⟨495,71,141⟩,⟨496,0,57⟩,⟨497,0,69⟩,⟨497,70,138⟩,⟨498,0,58⟩,⟨499,0,68⟩,⟨499,69,136⟩,⟨500,0,59⟩,⟨501,0,66⟩,⟨501,67,133⟩,⟨502,0,61⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_27_ok : h1Chunk4_27.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Chunk4_28 : List PosRun := [⟨503,0,130⟩,⟨504,0,61⟩,⟨505,0,127⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk4_28_ok : h1Chunk4_28.all (directCheckCached h1CertifiedBox4) = true := by decide +kernel
def h1Certificate4 : List PosRun := ((((h1Chunk4_0 ++ (h1Chunk4_1 ++ h1Chunk4_2)) ++ ((h1Chunk4_3 ++ h1Chunk4_4) ++ (h1Chunk4_5 ++ h1Chunk4_6))) ++ ((h1Chunk4_7 ++ (h1Chunk4_8 ++ h1Chunk4_9)) ++ ((h1Chunk4_10 ++ h1Chunk4_11) ++ (h1Chunk4_12 ++ h1Chunk4_13)))) ++ (((h1Chunk4_14 ++ (h1Chunk4_15 ++ h1Chunk4_16)) ++ ((h1Chunk4_17 ++ h1Chunk4_18) ++ (h1Chunk4_19 ++ h1Chunk4_20))) ++ (((h1Chunk4_21 ++ h1Chunk4_22) ++ (h1Chunk4_23 ++ h1Chunk4_24)) ++ ((h1Chunk4_25 ++ h1Chunk4_26) ++ (h1Chunk4_27 ++ h1Chunk4_28)))))

set_option maxHeartbeats 0 in
theorem h1Structure4 : (structurallyValid 0 h1Certificate4 && decide (25992 ≤ runCount h1Certificate4)) = true := by
  decide +kernel
theorem h1Verified4 : directVerify h1CertifiedBox4 h1Certificate4 = true := by
  have hc : h1Certificate4.all (directCheckCached h1CertifiedBox4) = true := by
    simp only [h1Certificate4,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h1Chunk4_0_ok,⟨h1Chunk4_1_ok,h1Chunk4_2_ok⟩⟩,⟨⟨h1Chunk4_3_ok,h1Chunk4_4_ok⟩,⟨h1Chunk4_5_ok,h1Chunk4_6_ok⟩⟩⟩,⟨⟨h1Chunk4_7_ok,⟨h1Chunk4_8_ok,h1Chunk4_9_ok⟩⟩,⟨⟨h1Chunk4_10_ok,h1Chunk4_11_ok⟩,⟨h1Chunk4_12_ok,h1Chunk4_13_ok⟩⟩⟩⟩,⟨⟨⟨h1Chunk4_14_ok,⟨h1Chunk4_15_ok,h1Chunk4_16_ok⟩⟩,⟨⟨h1Chunk4_17_ok,h1Chunk4_18_ok⟩,⟨h1Chunk4_19_ok,h1Chunk4_20_ok⟩⟩⟩,⟨⟨⟨h1Chunk4_21_ok,h1Chunk4_22_ok⟩,⟨h1Chunk4_23_ok,h1Chunk4_24_ok⟩⟩,⟨⟨h1Chunk4_25_ok,h1Chunk4_26_ok⟩,⟨h1Chunk4_27_ok,h1Chunk4_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h1Structure4,Bool.true_and]
  have he : directCheckCached h1CertifiedBox4 = directCheck h1CertifiedBox4 := funext (directCheckCached_eq h1CertifiedBox4)
  exact (congrArg (fun f => h1Certificate4.all f = true) he).mp hc
def h1CertifiedBox5 : H4Box := h1Box 2 1 2 1 0 0
def h1Chunk5_0 : List PosRun := [⟨0,0,85⟩,⟨1,0,56⟩,⟨2,0,80⟩,⟨3,0,55⟩,⟨4,0,75⟩,⟨5,0,53⟩,⟨6,0,70⟩,⟨7,0,51⟩,⟨8,0,65⟩,⟨9,0,48⟩,⟨10,0,59⟩,⟨11,0,44⟩,⟨12,0,53⟩,⟨13,0,40⟩,⟨14,0,49⟩,⟨15,0,35⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_0_ok : h1Chunk5_0.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_1 : List PosRun := [⟨16,0,44⟩,⟨17,0,31⟩,⟨18,0,40⟩,⟨19,0,27⟩,⟨20,0,36⟩,⟨21,0,23⟩,⟨22,0,33⟩,⟨23,0,20⟩,⟨24,0,29⟩,⟨25,0,17⟩,⟨26,0,26⟩,⟨27,0,14⟩,⟨28,0,24⟩,⟨29,0,12⟩,⟨30,0,21⟩,⟨31,0,10⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_1_ok : h1Chunk5_1.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_2 : List PosRun := [⟨32,0,19⟩,⟨33,0,8⟩,⟨34,0,16⟩,⟨35,0,7⟩,⟨36,0,15⟩,⟨37,0,6⟩,⟨38,0,13⟩,⟨39,0,6⟩,⟨40,0,11⟩,⟨41,0,5⟩,⟨42,0,8⟩,⟨43,0,3⟩,⟨44,0,5⟩,⟨45,0,2⟩,⟨46,0,3⟩,⟨47,0,2⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_2_ok : h1Chunk5_2.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_3 : List PosRun := [⟨48,0,2⟩,⟨49,0,2⟩,⟨50,0,2⟩,⟨51,0,2⟩,⟨52,0,1⟩,⟨53,0,2⟩,⟨54,0,1⟩,⟨55,0,3⟩,⟨56,0,1⟩,⟨57,0,4⟩,⟨58,0,0⟩,⟨59,0,3⟩,⟨62,35,74⟩,⟨64,27,81⟩,⟨66,21,86⟩,⟨68,18,89⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_3_ok : h1Chunk5_3.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_4 : List PosRun := [⟨70,13,92⟩,⟨72,7,95⟩,⟨74,0,97⟩,⟨76,0,99⟩,⟨77,0,1⟩,⟨78,0,100⟩,⟨79,0,2⟩,⟨80,0,102⟩,⟨81,0,4⟩,⟨82,0,103⟩,⟨83,0,6⟩,⟨84,0,104⟩,⟨85,0,8⟩,⟨86,0,105⟩,⟨87,0,10⟩,⟨88,0,106⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_4_ok : h1Chunk5_4.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_5 : List PosRun := [⟨89,0,12⟩,⟨90,0,106⟩,⟨91,0,14⟩,⟨92,0,107⟩,⟨93,0,16⟩,⟨94,0,107⟩,⟨95,0,18⟩,⟨96,0,107⟩,⟨97,0,20⟩,⟨98,0,107⟩,⟨99,0,22⟩,⟨100,0,107⟩,⟨101,0,24⟩,⟨102,0,106⟩,⟨103,0,26⟩,⟨104,0,106⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_5_ok : h1Chunk5_5.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_6 : List PosRun := [⟨105,0,28⟩,⟨106,0,105⟩,⟨107,0,31⟩,⟨108,0,104⟩,⟨109,0,33⟩,⟨110,0,103⟩,⟨111,0,35⟩,⟨112,0,102⟩,⟨113,0,37⟩,⟨114,0,100⟩,⟨115,0,39⟩,⟨116,0,99⟩,⟨117,0,40⟩,⟨118,0,97⟩,⟨119,0,42⟩,⟨120,0,95⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_6_ok : h1Chunk5_6.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_7 : List PosRun := [⟨121,0,43⟩,⟨122,0,93⟩,⟨123,0,45⟩,⟨124,0,90⟩,⟨125,0,46⟩,⟨126,0,88⟩,⟨127,0,47⟩,⟨128,0,86⟩,⟨129,0,48⟩,⟨130,0,83⟩,⟨131,0,49⟩,⟨132,0,80⟩,⟨133,0,50⟩,⟨134,0,77⟩,⟨135,0,51⟩,⟨136,0,74⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_7_ok : h1Chunk5_7.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_8 : List PosRun := [⟨137,0,52⟩,⟨138,0,71⟩,⟨139,0,53⟩,⟨140,0,67⟩,⟨141,0,57⟩,⟨142,0,64⟩,⟨143,0,37⟩,⟨143,38,75⟩,⟨144,0,60⟩,⟨145,0,41⟩,⟨145,42,83⟩,⟨146,0,56⟩,⟨147,0,44⟩,⟨147,45,88⟩,⟨148,0,52⟩,⟨149,0,36⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_8_ok : h1Chunk5_8.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_9 : List PosRun := [⟨149,41,92⟩,⟨150,0,48⟩,⟨151,0,28⟩,⟨151,42,95⟩,⟨152,0,43⟩,⟨153,0,22⟩,⟨153,41,98⟩,⟨154,0,38⟩,⟨155,0,16⟩,⟨155,40,100⟩,⟨156,0,32⟩,⟨157,0,11⟩,⟨157,38,102⟩,⟨158,0,25⟩,⟨159,0,7⟩,⟨159,35,103⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_9_ok : h1Chunk5_9.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_10 : List PosRun := [⟨160,0,16⟩,⟨161,0,2⟩,⟨161,31,104⟩,⟨162,0,3⟩,⟨163,24,105⟩,⟨165,16,106⟩,⟨167,9,105⟩,⟨168,0,0⟩,⟨169,0,105⟩,⟨170,0,4⟩,⟨171,0,105⟩,⟨172,0,9⟩,⟨173,0,104⟩,⟨174,0,13⟩,⟨175,0,104⟩,⟨176,0,16⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_10_ok : h1Chunk5_10.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_11 : List PosRun := [⟨177,0,103⟩,⟨178,0,20⟩,⟨179,0,102⟩,⟨180,0,23⟩,⟨181,0,102⟩,⟨182,0,26⟩,⟨183,0,101⟩,⟨184,0,29⟩,⟨185,0,100⟩,⟨186,0,32⟩,⟨187,0,99⟩,⟨188,0,34⟩,⟨189,0,97⟩,⟨190,0,37⟩,⟨191,0,96⟩,⟨192,0,39⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_11_ok : h1Chunk5_11.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_12 : List PosRun := [⟨193,0,95⟩,⟨194,0,41⟩,⟨195,0,94⟩,⟨196,0,43⟩,⟨197,0,93⟩,⟨198,0,45⟩,⟨199,0,91⟩,⟨200,0,47⟩,⟨201,0,90⟩,⟨202,0,49⟩,⟨203,0,88⟩,⟨204,0,50⟩,⟨205,0,87⟩,⟨206,0,52⟩,⟨207,0,85⟩,⟨208,0,53⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_12_ok : h1Chunk5_12.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_13 : List PosRun := [⟨209,0,83⟩,⟨210,0,55⟩,⟨211,0,82⟩,⟨212,0,56⟩,⟨213,0,80⟩,⟨214,0,57⟩,⟨215,0,78⟩,⟨216,0,58⟩,⟨217,0,76⟩,⟨218,0,58⟩,⟨219,0,73⟩,⟨220,0,59⟩,⟨221,0,71⟩,⟨222,0,59⟩,⟨223,0,69⟩,⟨224,0,60⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_13_ok : h1Chunk5_13.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_14 : List PosRun := [⟨225,0,66⟩,⟨226,0,60⟩,⟨227,0,64⟩,⟨228,0,60⟩,⟨229,0,61⟩,⟨230,0,60⟩,⟨231,0,58⟩,⟨232,0,60⟩,⟨233,0,56⟩,⟨234,0,60⟩,⟨235,0,53⟩,⟨236,0,60⟩,⟨237,0,50⟩,⟨238,0,59⟩,⟨239,0,47⟩,⟨240,0,59⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_14_ok : h1Chunk5_14.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_15 : List PosRun := [⟨241,0,44⟩,⟨242,0,58⟩,⟨243,0,41⟩,⟨244,0,58⟩,⟨245,0,38⟩,⟨246,0,57⟩,⟨247,0,35⟩,⟨248,0,57⟩,⟨249,0,32⟩,⟨250,0,56⟩,⟨251,0,29⟩,⟨252,0,55⟩,⟨253,0,25⟩,⟨254,0,54⟩,⟨255,0,22⟩,⟨256,0,53⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_15_ok : h1Chunk5_15.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_16 : List PosRun := [⟨257,0,18⟩,⟨258,0,51⟩,⟨259,0,14⟩,⟨260,0,49⟩,⟨261,0,10⟩,⟨262,0,48⟩,⟨263,0,5⟩,⟨264,0,46⟩,⟨266,10,43⟩,⟨268,0,2⟩,⟨268,15,39⟩,⟨269,0,7⟩,⟨270,0,6⟩,⟨270,23,29⟩,⟨271,0,11⟩,⟨272,0,8⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_16_ok : h1Chunk5_16.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_17 : List PosRun := [⟨273,0,14⟩,⟨274,0,9⟩,⟨275,0,16⟩,⟨276,0,8⟩,⟨277,0,18⟩,⟨278,0,8⟩,⟨279,0,19⟩,⟨280,0,6⟩,⟨281,0,20⟩,⟨282,0,5⟩,⟨283,0,21⟩,⟨284,0,3⟩,⟨285,0,21⟩,⟨286,0,2⟩,⟨287,0,20⟩,⟨288,0,0⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_17_ok : h1Chunk5_17.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_18 : List PosRun := [⟨289,0,17⟩,⟨336,16,40⟩,⟨338,11,46⟩,⟨340,7,51⟩,⟨342,5,55⟩,⟨344,4,59⟩,⟨346,3,63⟩,⟨348,2,66⟩,⟨350,3,69⟩,⟨352,4,73⟩,⟨354,5,76⟩,⟨356,7,79⟩,⟨358,10,81⟩,⟨360,14,84⟩,⟨362,17,86⟩,⟨364,20,89⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_18_ok : h1Chunk5_18.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_19 : List PosRun := [⟨366,22,91⟩,⟨368,27,93⟩,⟨370,0,0⟩,⟨370,36,93⟩,⟨371,0,10⟩,⟨372,0,3⟩,⟨372,43,93⟩,⟨373,0,19⟩,⟨374,0,5⟩,⟨374,49,93⟩,⟨375,0,25⟩,⟨376,0,8⟩,⟨376,53,92⟩,⟨377,0,32⟩,⟨378,0,11⟩,⟨378,57,92⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_19_ok : h1Chunk5_19.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_20 : List PosRun := [⟨379,0,37⟩,⟨380,0,14⟩,⟨380,60,91⟩,⟨381,0,43⟩,⟨382,0,18⟩,⟨382,62,90⟩,⟨383,0,48⟩,⟨384,0,22⟩,⟨384,64,89⟩,⟨385,0,53⟩,⟨386,0,27⟩,⟨386,65,87⟩,⟨387,0,58⟩,⟨388,0,33⟩,⟨388,66,84⟩,⟨389,0,62⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_20_ok : h1Chunk5_20.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_21 : List PosRun := [⟨390,0,40⟩,⟨390,68,79⟩,⟨391,0,67⟩,⟨392,0,50⟩,⟨392,68,72⟩,⟨393,0,71⟩,⟨394,0,35⟩,⟨394,36,71⟩,⟨395,0,75⟩,⟨396,0,72⟩,⟨397,0,79⟩,⟨398,0,73⟩,⟨399,0,83⟩,⟨400,0,73⟩,⟨401,0,86⟩,⟨402,0,74⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_21_ok : h1Chunk5_21.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_22 : List PosRun := [⟨403,0,90⟩,⟨404,0,75⟩,⟨405,0,94⟩,⟨406,0,75⟩,⟨407,0,97⟩,⟨408,0,75⟩,⟨409,0,100⟩,⟨410,0,75⟩,⟨411,0,103⟩,⟨412,0,75⟩,⟨413,0,106⟩,⟨414,0,75⟩,⟨415,0,109⟩,⟨416,0,74⟩,⟨417,0,112⟩,⟨418,0,74⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_22_ok : h1Chunk5_22.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_23 : List PosRun := [⟨419,0,115⟩,⟨420,0,73⟩,⟨421,0,117⟩,⟨422,0,72⟩,⟨423,0,120⟩,⟨424,0,70⟩,⟨425,0,122⟩,⟨426,0,69⟩,⟨427,0,124⟩,⟨428,0,67⟩,⟨429,0,126⟩,⟨430,0,65⟩,⟨431,0,128⟩,⟨432,0,63⟩,⟨433,0,130⟩,⟨434,0,61⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_23_ok : h1Chunk5_23.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_24 : List PosRun := [⟨435,0,131⟩,⟨436,0,59⟩,⟨437,0,132⟩,⟨438,0,56⟩,⟨439,0,134⟩,⟨440,0,53⟩,⟨441,0,135⟩,⟨442,0,50⟩,⟨443,0,136⟩,⟨444,0,47⟩,⟨445,0,137⟩,⟨446,0,44⟩,⟨447,0,138⟩,⟨448,0,41⟩,⟨449,0,138⟩,⟨450,0,38⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_24_ok : h1Chunk5_24.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_25 : List PosRun := [⟨451,0,139⟩,⟨452,0,34⟩,⟨453,0,140⟩,⟨454,0,31⟩,⟨455,0,140⟩,⟨456,0,27⟩,⟨457,0,140⟩,⟨458,0,23⟩,⟨459,0,140⟩,⟨460,0,19⟩,⟨461,0,140⟩,⟨462,0,15⟩,⟨463,0,140⟩,⟨464,0,11⟩,⟨465,0,140⟩,⟨466,0,5⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_25_ok : h1Chunk5_25.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_26 : List PosRun := [⟨467,0,140⟩,⟨468,0,0⟩,⟨469,0,139⟩,⟨471,12,139⟩,⟨472,0,7⟩,⟨473,0,1⟩,⟨473,18,137⟩,⟨474,0,15⟩,⟨475,0,7⟩,⟨475,20,136⟩,⟨476,0,21⟩,⟨477,0,16⟩,⟨477,17,33⟩,⟨477,34,67⟩,⟨477,68,134⟩,⟨478,0,26⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_26_ok : h1Chunk5_26.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_27 : List PosRun := [⟨479,0,33⟩,⟨479,34,66⟩,⟨479,67,133⟩,⟨480,0,30⟩,⟨481,0,65⟩,⟨481,66,131⟩,⟨482,0,34⟩,⟨483,0,64⟩,⟨483,65,129⟩,⟨484,0,37⟩,⟨485,0,63⟩,⟨485,64,127⟩,⟨486,0,40⟩,⟨487,0,125⟩,⟨488,0,43⟩,⟨489,0,123⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_27_ok : h1Chunk5_27.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_28 : List PosRun := [⟨490,0,46⟩,⟨491,0,120⟩,⟨492,0,48⟩,⟨493,0,118⟩,⟨494,0,50⟩,⟨495,0,115⟩,⟨496,0,51⟩,⟨497,0,112⟩,⟨498,0,53⟩,⟨499,0,109⟩,⟨500,0,54⟩,⟨501,0,106⟩,⟨502,0,55⟩,⟨503,0,103⟩,⟨504,0,56⟩,⟨505,0,100⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_28_ok : h1Chunk5_28.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Chunk5_29 : List PosRun := [⟨506,0,56⟩,⟨507,0,96⟩,⟨508,0,57⟩,⟨509,0,93⟩,⟨510,0,57⟩,⟨511,0,89⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk5_29_ok : h1Chunk5_29.all (directCheckCached h1CertifiedBox5) = true := by decide +kernel
def h1Certificate5 : List PosRun := ((((h1Chunk5_0 ++ (h1Chunk5_1 ++ h1Chunk5_2)) ++ ((h1Chunk5_3 ++ h1Chunk5_4) ++ (h1Chunk5_5 ++ h1Chunk5_6))) ++ (((h1Chunk5_7 ++ h1Chunk5_8) ++ (h1Chunk5_9 ++ h1Chunk5_10)) ++ ((h1Chunk5_11 ++ h1Chunk5_12) ++ (h1Chunk5_13 ++ h1Chunk5_14)))) ++ (((h1Chunk5_15 ++ (h1Chunk5_16 ++ h1Chunk5_17)) ++ ((h1Chunk5_18 ++ h1Chunk5_19) ++ (h1Chunk5_20 ++ h1Chunk5_21))) ++ (((h1Chunk5_22 ++ h1Chunk5_23) ++ (h1Chunk5_24 ++ h1Chunk5_25)) ++ ((h1Chunk5_26 ++ h1Chunk5_27) ++ (h1Chunk5_28 ++ h1Chunk5_29)))))

set_option maxHeartbeats 0 in
theorem h1Structure5 : (structurallyValid 0 h1Certificate5 && decide (25992 ≤ runCount h1Certificate5)) = true := by
  decide +kernel
theorem h1Verified5 : directVerify h1CertifiedBox5 h1Certificate5 = true := by
  have hc : h1Certificate5.all (directCheckCached h1CertifiedBox5) = true := by
    simp only [h1Certificate5,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h1Chunk5_0_ok,⟨h1Chunk5_1_ok,h1Chunk5_2_ok⟩⟩,⟨⟨h1Chunk5_3_ok,h1Chunk5_4_ok⟩,⟨h1Chunk5_5_ok,h1Chunk5_6_ok⟩⟩⟩,⟨⟨⟨h1Chunk5_7_ok,h1Chunk5_8_ok⟩,⟨h1Chunk5_9_ok,h1Chunk5_10_ok⟩⟩,⟨⟨h1Chunk5_11_ok,h1Chunk5_12_ok⟩,⟨h1Chunk5_13_ok,h1Chunk5_14_ok⟩⟩⟩⟩,⟨⟨⟨h1Chunk5_15_ok,⟨h1Chunk5_16_ok,h1Chunk5_17_ok⟩⟩,⟨⟨h1Chunk5_18_ok,h1Chunk5_19_ok⟩,⟨h1Chunk5_20_ok,h1Chunk5_21_ok⟩⟩⟩,⟨⟨⟨h1Chunk5_22_ok,h1Chunk5_23_ok⟩,⟨h1Chunk5_24_ok,h1Chunk5_25_ok⟩⟩,⟨⟨h1Chunk5_26_ok,h1Chunk5_27_ok⟩,⟨h1Chunk5_28_ok,h1Chunk5_29_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h1Structure5,Bool.true_and]
  have he : directCheckCached h1CertifiedBox5 = directCheck h1CertifiedBox5 := funext (directCheckCached_eq h1CertifiedBox5)
  exact (congrArg (fun f => h1Certificate5.all f = true) he).mp hc
def h1CertifiedBox6 : H4Box := h1Box 2 1 4 1 0 2
def h1Chunk6_0 : List PosRun := [⟨0,0,103⟩,⟨1,0,61⟩,⟨2,0,99⟩,⟨3,0,60⟩,⟨4,0,94⟩,⟨5,0,58⟩,⟨6,0,89⟩,⟨7,0,56⟩,⟨8,0,83⟩,⟨9,0,53⟩,⟨10,0,75⟩,⟨11,0,50⟩,⟨12,0,67⟩,⟨13,0,46⟩,⟨14,0,60⟩,⟨15,0,42⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_0_ok : h1Chunk6_0.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_1 : List PosRun := [⟨16,0,55⟩,⟨17,0,39⟩,⟨18,0,51⟩,⟨19,0,35⟩,⟨20,0,47⟩,⟨21,0,32⟩,⟨22,0,44⟩,⟨23,0,30⟩,⟨24,0,41⟩,⟨25,0,27⟩,⟨26,0,38⟩,⟨27,0,25⟩,⟨28,0,36⟩,⟨29,0,23⟩,⟨30,0,33⟩,⟨31,0,22⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_1_ok : h1Chunk6_1.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_2 : List PosRun := [⟨32,0,31⟩,⟨33,0,20⟩,⟨34,0,29⟩,⟨35,0,19⟩,⟨36,0,27⟩,⟨37,0,18⟩,⟨38,0,25⟩,⟨39,0,18⟩,⟨40,0,23⟩,⟨41,0,17⟩,⟨42,0,21⟩,⟨43,0,15⟩,⟨44,0,18⟩,⟨45,0,15⟩,⟨46,0,16⟩,⟨47,0,14⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_2_ok : h1Chunk6_2.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_3 : List PosRun := [⟨48,0,14⟩,⟨49,0,13⟩,⟨50,0,12⟩,⟨51,0,13⟩,⟨52,0,10⟩,⟨53,0,12⟩,⟨54,0,8⟩,⟨55,0,11⟩,⟨56,0,6⟩,⟨57,0,10⟩,⟨58,0,4⟩,⟨58,63,80⟩,⟨59,0,8⟩,⟨60,45,91⟩,⟨62,34,97⟩,⟨64,28,101⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_3_ok : h1Chunk6_3.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_4 : List PosRun := [⟨66,23,105⟩,⟨68,19,107⟩,⟨70,15,109⟩,⟨72,10,111⟩,⟨74,5,113⟩,⟨76,0,115⟩,⟨78,0,116⟩,⟨79,0,1⟩,⟨80,0,117⟩,⟨81,0,2⟩,⟨82,0,118⟩,⟨83,0,4⟩,⟨84,0,119⟩,⟨85,0,6⟩,⟨86,0,120⟩,⟨87,0,8⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_4_ok : h1Chunk6_4.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_5 : List PosRun := [⟨88,0,120⟩,⟨89,0,10⟩,⟨90,0,120⟩,⟨91,0,12⟩,⟨92,0,121⟩,⟨93,0,13⟩,⟨94,0,121⟩,⟨95,0,15⟩,⟨96,0,121⟩,⟨97,0,17⟩,⟨98,0,120⟩,⟨99,0,19⟩,⟨100,0,120⟩,⟨101,0,21⟩,⟨102,0,119⟩,⟨103,0,23⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_5_ok : h1Chunk6_5.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_6 : List PosRun := [⟨104,0,119⟩,⟨105,0,25⟩,⟨106,0,118⟩,⟨107,0,27⟩,⟨108,0,117⟩,⟨109,0,29⟩,⟨110,0,116⟩,⟨111,0,31⟩,⟨112,0,114⟩,⟨113,0,33⟩,⟨114,0,112⟩,⟨115,0,34⟩,⟨116,0,110⟩,⟨117,0,36⟩,⟨118,0,108⟩,⟨119,0,37⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_6_ok : h1Chunk6_6.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_7 : List PosRun := [⟨120,0,106⟩,⟨121,0,38⟩,⟨122,0,104⟩,⟨123,0,39⟩,⟨124,0,101⟩,⟨125,0,40⟩,⟨126,0,99⟩,⟨127,0,40⟩,⟨128,0,96⟩,⟨129,0,41⟩,⟨130,0,93⟩,⟨131,0,41⟩,⟨132,0,90⟩,⟨133,0,41⟩,⟨134,0,87⟩,⟨135,0,40⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_7_ok : h1Chunk6_7.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_8 : List PosRun := [⟨136,0,83⟩,⟨137,0,39⟩,⟨138,0,80⟩,⟨139,0,38⟩,⟨140,0,76⟩,⟨141,0,37⟩,⟨142,0,72⟩,⟨143,0,35⟩,⟨144,0,68⟩,⟨145,0,32⟩,⟨146,0,64⟩,⟨147,0,29⟩,⟨148,0,59⟩,⟨149,0,26⟩,⟨149,63,82⟩,⟨150,0,55⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_8_ok : h1Chunk6_8.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_9 : List PosRun := [⟨151,0,22⟩,⟨151,57,87⟩,⟨152,0,49⟩,⟨153,0,19⟩,⟨153,53,91⟩,⟨154,0,43⟩,⟨155,0,15⟩,⟨155,49,94⟩,⟨156,0,37⟩,⟨157,0,11⟩,⟨157,45,96⟩,⟨158,0,29⟩,⟨159,0,7⟩,⟨159,41,97⟩,⟨160,0,20⟩,⟨161,0,4⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_9_ok : h1Chunk6_9.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_10 : List PosRun := [⟨161,36,99⟩,⟨162,0,4⟩,⟨163,0,0⟩,⟨163,28,100⟩,⟨165,20,101⟩,⟨167,14,101⟩,⟨169,6,101⟩,⟨170,0,0⟩,⟨171,0,100⟩,⟨172,0,3⟩,⟨173,0,100⟩,⟨174,0,7⟩,⟨175,0,100⟩,⟨176,0,11⟩,⟨177,0,100⟩,⟨178,0,14⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_10_ok : h1Chunk6_10.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_11 : List PosRun := [⟨179,0,99⟩,⟨180,0,17⟩,⟨181,0,99⟩,⟨182,0,20⟩,⟨183,0,98⟩,⟨184,0,23⟩,⟨185,0,97⟩,⟨186,0,25⟩,⟨187,0,96⟩,⟨188,0,28⟩,⟨189,0,95⟩,⟨190,0,30⟩,⟨191,0,94⟩,⟨192,0,32⟩,⟨193,0,93⟩,⟨194,0,34⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_11_ok : h1Chunk6_11.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_12 : List PosRun := [⟨195,0,92⟩,⟨196,0,36⟩,⟨197,0,91⟩,⟨198,0,38⟩,⟨199,0,90⟩,⟨200,0,39⟩,⟨201,0,88⟩,⟨202,0,41⟩,⟨203,0,87⟩,⟨204,0,43⟩,⟨205,0,85⟩,⟨206,0,44⟩,⟨207,0,84⟩,⟨208,0,45⟩,⟨209,0,82⟩,⟨210,0,47⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_12_ok : h1Chunk6_12.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_13 : List PosRun := [⟨211,0,80⟩,⟨212,0,48⟩,⟨213,0,78⟩,⟨214,0,49⟩,⟨215,0,77⟩,⟨216,0,50⟩,⟨217,0,74⟩,⟨218,0,50⟩,⟨219,0,72⟩,⟨220,0,51⟩,⟨221,0,70⟩,⟨222,0,51⟩,⟨223,0,67⟩,⟨224,0,51⟩,⟨225,0,65⟩,⟨226,0,51⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_13_ok : h1Chunk6_13.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_14 : List PosRun := [⟨227,0,62⟩,⟨228,0,51⟩,⟨229,0,60⟩,⟨230,0,51⟩,⟨231,0,57⟩,⟨232,0,51⟩,⟨233,0,54⟩,⟨234,0,51⟩,⟨235,0,52⟩,⟨236,0,51⟩,⟨237,0,49⟩,⟨238,0,51⟩,⟨239,0,46⟩,⟨240,0,50⟩,⟨241,0,43⟩,⟨242,0,50⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_14_ok : h1Chunk6_14.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_15 : List PosRun := [⟨243,0,40⟩,⟨244,0,49⟩,⟨245,0,37⟩,⟨246,0,49⟩,⟨247,0,34⟩,⟨248,0,48⟩,⟨249,0,31⟩,⟨250,0,48⟩,⟨251,0,28⟩,⟨252,0,47⟩,⟨253,0,24⟩,⟨254,0,46⟩,⟨255,0,21⟩,⟨256,0,45⟩,⟨257,0,17⟩,⟨258,0,44⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_15_ok : h1Chunk6_15.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_16 : List PosRun := [⟨259,0,13⟩,⟨260,0,42⟩,⟨261,0,9⟩,⟨262,0,41⟩,⟨263,0,4⟩,⟨264,1,39⟩,⟨266,12,37⟩,⟨268,0,1⟩,⟨268,19,30⟩,⟨269,0,7⟩,⟨270,0,4⟩,⟨271,0,12⟩,⟨272,0,6⟩,⟨273,0,15⟩,⟨274,0,7⟩,⟨275,0,18⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_16_ok : h1Chunk6_16.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_17 : List PosRun := [⟨276,0,7⟩,⟨277,0,20⟩,⟨278,0,6⟩,⟨279,0,21⟩,⟨280,0,5⟩,⟨281,0,22⟩,⟨282,0,4⟩,⟨283,0,23⟩,⟨284,0,2⟩,⟨285,0,23⟩,⟨286,0,1⟩,⟨287,0,21⟩,⟨289,1,19⟩,⟨340,33,39⟩,⟨342,26,48⟩,⟨344,22,54⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_17_ok : h1Chunk6_17.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_18 : List PosRun := [⟨346,20,58⟩,⟨348,19,62⟩,⟨350,18,65⟩,⟨352,18,68⟩,⟨354,18,71⟩,⟨356,19,74⟩,⟨358,20,77⟩,⟨360,22,79⟩,⟨362,24,82⟩,⟨364,26,84⟩,⟨366,29,86⟩,⟨368,34,87⟩,⟨370,0,2⟩,⟨370,43,87⟩,⟨371,0,14⟩,⟨372,0,5⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_18_ok : h1Chunk6_18.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_19 : List PosRun := [⟨372,51,86⟩,⟨373,0,24⟩,⟨374,0,8⟩,⟨374,58,85⟩,⟨375,0,31⟩,⟨376,0,10⟩,⟨376,65,82⟩,⟨377,0,38⟩,⟨378,0,12⟩,⟨379,0,44⟩,⟨380,0,15⟩,⟨381,0,50⟩,⟨382,0,18⟩,⟨383,0,55⟩,⟨384,0,21⟩,⟨385,0,61⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_19_ok : h1Chunk6_19.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_20 : List PosRun := [⟨386,0,24⟩,⟨387,0,66⟩,⟨388,0,28⟩,⟨389,0,71⟩,⟨390,0,32⟩,⟨391,0,75⟩,⟨392,0,36⟩,⟨393,0,80⟩,⟨394,0,40⟩,⟨395,0,84⟩,⟨396,0,45⟩,⟨397,0,89⟩,⟨398,0,51⟩,⟨399,0,93⟩,⟨400,0,56⟩,⟨401,0,97⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_20_ok : h1Chunk6_20.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_21 : List PosRun := [⟨402,0,61⟩,⟨403,0,100⟩,⟨404,0,64⟩,⟨405,0,104⟩,⟨406,0,67⟩,⟨407,0,108⟩,⟨408,0,69⟩,⟨409,0,111⟩,⟨410,0,70⟩,⟨411,0,115⟩,⟨412,0,71⟩,⟨413,0,118⟩,⟨414,0,72⟩,⟨415,0,121⟩,⟨416,0,72⟩,⟨417,0,124⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_21_ok : h1Chunk6_21.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_22 : List PosRun := [⟨418,0,72⟩,⟨419,0,127⟩,⟨420,0,71⟩,⟨421,0,129⟩,⟨422,0,70⟩,⟨423,0,132⟩,⟨424,0,69⟩,⟨425,0,134⟩,⟨426,0,68⟩,⟨427,0,136⟩,⟨428,0,66⟩,⟨429,0,138⟩,⟨430,0,65⟩,⟨431,0,140⟩,⟨432,0,63⟩,⟨433,0,142⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_22_ok : h1Chunk6_22.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_23 : List PosRun := [⟨434,0,61⟩,⟨435,0,144⟩,⟨436,0,58⟩,⟨437,0,145⟩,⟨438,0,55⟩,⟨439,0,146⟩,⟨440,0,52⟩,⟨441,0,148⟩,⟨442,0,49⟩,⟨443,0,149⟩,⟨444,0,46⟩,⟨445,0,150⟩,⟨446,0,43⟩,⟨447,0,151⟩,⟨448,0,40⟩,⟨449,0,151⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_23_ok : h1Chunk6_23.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_24 : List PosRun := [⟨450,0,36⟩,⟨451,0,152⟩,⟨452,0,33⟩,⟨453,0,152⟩,⟨454,0,29⟩,⟨455,0,153⟩,⟨456,0,26⟩,⟨457,0,153⟩,⟨458,0,22⟩,⟨459,0,153⟩,⟨460,0,18⟩,⟨461,0,153⟩,⟨462,0,13⟩,⟨463,0,153⟩,⟨464,0,9⟩,⟨465,0,153⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_24_ok : h1Chunk6_24.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_25 : List PosRun := [⟨466,0,4⟩,⟨467,0,153⟩,⟨469,0,152⟩,⟨471,13,152⟩,⟨472,0,9⟩,⟨473,0,1⟩,⟨473,20,151⟩,⟨474,0,17⟩,⟨475,0,6⟩,⟨475,23,149⟩,⟨476,0,24⟩,⟨477,0,14⟩,⟨477,22,148⟩,⟨478,0,29⟩,⟨479,0,18⟩,⟨479,19,36⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_25_ok : h1Chunk6_25.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_26 : List PosRun := [⟨479,37,73⟩,⟨479,74,147⟩,⟨480,0,33⟩,⟨481,0,36⟩,⟨481,37,72⟩,⟨481,73,145⟩,⟨482,0,37⟩,⟨483,0,36⟩,⟨483,37,72⟩,⟨483,73,144⟩,⟨484,0,41⟩,⟨485,0,71⟩,⟨485,72,142⟩,⟨486,0,44⟩,⟨487,0,70⟩,⟨487,71,140⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_26_ok : h1Chunk6_26.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_27 : List PosRun := [⟨488,0,47⟩,⟨489,0,69⟩,⟨489,70,138⟩,⟨490,0,49⟩,⟨491,0,68⟩,⟨491,69,136⟩,⟨492,0,51⟩,⟨493,0,66⟩,⟨493,67,133⟩,⟨494,0,53⟩,⟨495,0,131⟩,⟨496,0,55⟩,⟨497,0,129⟩,⟨498,0,57⟩,⟨499,0,126⟩,⟨500,0,58⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_27_ok : h1Chunk6_27.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Chunk6_28 : List PosRun := [⟨501,0,123⟩,⟨502,0,59⟩,⟨503,0,120⟩,⟨504,0,60⟩,⟨505,0,117⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk6_28_ok : h1Chunk6_28.all (directCheckCached h1CertifiedBox6) = true := by decide +kernel
def h1Certificate6 : List PosRun := ((((h1Chunk6_0 ++ (h1Chunk6_1 ++ h1Chunk6_2)) ++ ((h1Chunk6_3 ++ h1Chunk6_4) ++ (h1Chunk6_5 ++ h1Chunk6_6))) ++ ((h1Chunk6_7 ++ (h1Chunk6_8 ++ h1Chunk6_9)) ++ ((h1Chunk6_10 ++ h1Chunk6_11) ++ (h1Chunk6_12 ++ h1Chunk6_13)))) ++ (((h1Chunk6_14 ++ (h1Chunk6_15 ++ h1Chunk6_16)) ++ ((h1Chunk6_17 ++ h1Chunk6_18) ++ (h1Chunk6_19 ++ h1Chunk6_20))) ++ (((h1Chunk6_21 ++ h1Chunk6_22) ++ (h1Chunk6_23 ++ h1Chunk6_24)) ++ ((h1Chunk6_25 ++ h1Chunk6_26) ++ (h1Chunk6_27 ++ h1Chunk6_28)))))

set_option maxHeartbeats 0 in
theorem h1Structure6 : (structurallyValid 0 h1Certificate6 && decide (25992 ≤ runCount h1Certificate6)) = true := by
  decide +kernel
theorem h1Verified6 : directVerify h1CertifiedBox6 h1Certificate6 = true := by
  have hc : h1Certificate6.all (directCheckCached h1CertifiedBox6) = true := by
    simp only [h1Certificate6,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h1Chunk6_0_ok,⟨h1Chunk6_1_ok,h1Chunk6_2_ok⟩⟩,⟨⟨h1Chunk6_3_ok,h1Chunk6_4_ok⟩,⟨h1Chunk6_5_ok,h1Chunk6_6_ok⟩⟩⟩,⟨⟨h1Chunk6_7_ok,⟨h1Chunk6_8_ok,h1Chunk6_9_ok⟩⟩,⟨⟨h1Chunk6_10_ok,h1Chunk6_11_ok⟩,⟨h1Chunk6_12_ok,h1Chunk6_13_ok⟩⟩⟩⟩,⟨⟨⟨h1Chunk6_14_ok,⟨h1Chunk6_15_ok,h1Chunk6_16_ok⟩⟩,⟨⟨h1Chunk6_17_ok,h1Chunk6_18_ok⟩,⟨h1Chunk6_19_ok,h1Chunk6_20_ok⟩⟩⟩,⟨⟨⟨h1Chunk6_21_ok,h1Chunk6_22_ok⟩,⟨h1Chunk6_23_ok,h1Chunk6_24_ok⟩⟩,⟨⟨h1Chunk6_25_ok,h1Chunk6_26_ok⟩,⟨h1Chunk6_27_ok,h1Chunk6_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h1Structure6,Bool.true_and]
  have he : directCheckCached h1CertifiedBox6 = directCheck h1CertifiedBox6 := funext (directCheckCached_eq h1CertifiedBox6)
  exact (congrArg (fun f => h1Certificate6.all f = true) he).mp hc
def h1CertifiedBox7 : H4Box := h1Box 4 1 4 2 0 3
def h1Chunk7_0 : List PosRun := [⟨0,0,110⟩,⟨1,0,61⟩,⟨2,0,106⟩,⟨3,0,60⟩,⟨4,0,101⟩,⟨5,0,58⟩,⟨6,0,95⟩,⟨7,0,56⟩,⟨8,0,88⟩,⟨9,0,54⟩,⟨10,0,80⟩,⟨11,0,52⟩,⟨12,0,71⟩,⟨13,0,49⟩,⟨14,0,65⟩,⟨15,0,46⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_0_ok : h1Chunk7_0.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_1 : List PosRun := [⟨16,0,60⟩,⟨17,0,43⟩,⟨18,0,56⟩,⟨19,0,40⟩,⟨20,0,53⟩,⟨21,0,38⟩,⟨22,0,50⟩,⟨23,0,35⟩,⟨24,0,47⟩,⟨25,0,33⟩,⟨26,0,44⟩,⟨27,0,31⟩,⟨28,0,42⟩,⟨29,0,29⟩,⟨30,0,39⟩,⟨31,0,28⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_1_ok : h1Chunk7_1.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_2 : List PosRun := [⟨32,0,37⟩,⟨33,0,27⟩,⟨34,0,35⟩,⟨35,0,25⟩,⟨36,0,33⟩,⟨37,0,24⟩,⟨38,0,31⟩,⟨39,0,23⟩,⟨40,0,29⟩,⟨41,0,23⟩,⟨42,0,27⟩,⟨43,0,22⟩,⟨44,0,25⟩,⟨45,0,21⟩,⟨46,0,22⟩,⟨47,0,20⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_2_ok : h1Chunk7_2.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_3 : List PosRun := [⟨48,0,20⟩,⟨49,0,19⟩,⟨50,0,18⟩,⟨51,0,18⟩,⟨52,0,16⟩,⟨53,0,17⟩,⟨54,0,14⟩,⟨55,0,16⟩,⟨56,0,11⟩,⟨57,0,14⟩,⟨58,0,8⟩,⟨58,60,93⟩,⟨59,0,12⟩,⟨60,0,4⟩,⟨60,46,101⟩,⟨61,0,6⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_3_ok : h1Chunk7_3.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_4 : List PosRun := [⟨62,35,106⟩,⟨64,30,110⟩,⟨66,25,113⟩,⟨68,21,115⟩,⟨70,17,117⟩,⟨72,13,119⟩,⟨74,8,121⟩,⟨76,3,122⟩,⟨78,0,123⟩,⟨80,0,125⟩,⟨81,0,1⟩,⟨82,0,125⟩,⟨83,0,3⟩,⟨84,0,126⟩,⟨85,0,5⟩,⟨86,0,127⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_4_ok : h1Chunk7_4.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_5 : List PosRun := [⟨87,0,7⟩,⟨88,0,127⟩,⟨89,0,9⟩,⟨90,0,128⟩,⟨91,0,10⟩,⟨92,0,128⟩,⟨93,0,12⟩,⟨94,0,128⟩,⟨95,0,14⟩,⟨96,0,128⟩,⟨97,0,16⟩,⟨98,0,127⟩,⟨99,0,17⟩,⟨100,0,127⟩,⟨101,0,19⟩,⟨102,0,126⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_5_ok : h1Chunk7_5.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_6 : List PosRun := [⟨103,0,21⟩,⟨104,0,125⟩,⟨105,0,23⟩,⟨106,0,125⟩,⟨107,0,24⟩,⟨108,0,123⟩,⟨109,0,26⟩,⟨110,0,122⟩,⟨111,0,28⟩,⟨112,0,121⟩,⟨113,0,29⟩,⟨114,0,119⟩,⟨115,0,30⟩,⟨116,0,117⟩,⟨117,0,32⟩,⟨118,0,115⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_6_ok : h1Chunk7_6.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_7 : List PosRun := [⟨119,0,33⟩,⟨120,0,113⟩,⟨121,0,34⟩,⟨122,0,110⟩,⟨123,0,35⟩,⟨124,0,108⟩,⟨125,0,35⟩,⟨126,0,105⟩,⟨127,0,36⟩,⟨128,0,102⟩,⟨129,0,36⟩,⟨130,0,99⟩,⟨131,0,36⟩,⟨132,0,96⟩,⟨133,0,36⟩,⟨134,0,93⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_7_ok : h1Chunk7_7.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_8 : List PosRun := [⟨135,0,36⟩,⟨136,0,89⟩,⟨137,0,35⟩,⟨138,0,86⟩,⟨139,0,35⟩,⟨140,0,82⟩,⟨141,0,33⟩,⟨142,0,78⟩,⟨143,0,32⟩,⟨144,0,74⟩,⟨145,0,30⟩,⟨146,0,69⟩,⟨147,0,28⟩,⟨148,0,65⟩,⟨149,0,26⟩,⟨150,0,60⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_8_ok : h1Chunk7_8.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_9 : List PosRun := [⟨151,0,23⟩,⟨152,0,55⟩,⟨153,0,21⟩,⟨153,60,83⟩,⟨154,0,49⟩,⟨155,0,18⟩,⟨155,54,88⟩,⟨156,0,42⟩,⟨157,0,14⟩,⟨157,49,90⟩,⟨158,0,35⟩,⟨159,0,11⟩,⟨159,44,92⟩,⟨160,0,26⟩,⟨161,0,7⟩,⟨161,38,93⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_9_ok : h1Chunk7_9.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_10 : List PosRun := [⟨162,0,13⟩,⟨163,0,3⟩,⟨163,30,95⟩,⟨165,21,95⟩,⟨167,16,95⟩,⟨169,10,95⟩,⟨171,5,95⟩,⟨173,0,95⟩,⟨174,0,2⟩,⟨175,0,95⟩,⟨176,0,5⟩,⟨177,0,95⟩,⟨178,0,9⟩,⟨179,0,95⟩,⟨180,0,11⟩,⟨181,0,94⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_10_ok : h1Chunk7_10.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_11 : List PosRun := [⟨182,0,14⟩,⟨183,0,94⟩,⟨184,0,16⟩,⟨185,0,93⟩,⟨186,0,19⟩,⟨187,0,92⟩,⟨188,0,21⟩,⟨189,0,91⟩,⟨190,0,23⟩,⟨191,0,90⟩,⟨192,0,25⟩,⟨193,0,89⟩,⟨194,0,27⟩,⟨195,0,88⟩,⟨196,0,29⟩,⟨197,0,87⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_11_ok : h1Chunk7_11.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_12 : List PosRun := [⟨198,0,31⟩,⟨199,0,86⟩,⟨200,0,32⟩,⟨201,0,85⟩,⟨202,0,34⟩,⟨203,0,83⟩,⟨204,0,35⟩,⟨205,0,82⟩,⟨206,0,37⟩,⟨207,0,80⟩,⟨208,0,38⟩,⟨209,0,79⟩,⟨210,0,39⟩,⟨211,0,77⟩,⟨212,0,41⟩,⟨213,0,76⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_12_ok : h1Chunk7_12.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_13 : List PosRun := [⟨214,0,42⟩,⟨215,0,74⟩,⟨216,0,42⟩,⟨217,0,72⟩,⟨218,0,43⟩,⟨219,0,70⟩,⟨220,0,44⟩,⟨221,0,68⟩,⟨222,0,44⟩,⟨223,0,65⟩,⟨224,0,45⟩,⟨225,0,63⟩,⟨226,0,45⟩,⟨227,0,61⟩,⟨228,0,45⟩,⟨229,0,58⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_13_ok : h1Chunk7_13.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_14 : List PosRun := [⟨230,0,45⟩,⟨231,0,56⟩,⟨232,0,45⟩,⟨233,0,53⟩,⟨234,0,45⟩,⟨235,0,51⟩,⟨236,0,45⟩,⟨237,0,48⟩,⟨238,0,45⟩,⟨239,0,45⟩,⟨240,0,45⟩,⟨241,0,43⟩,⟨242,0,45⟩,⟨243,0,40⟩,⟨244,0,45⟩,⟨245,0,37⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_14_ok : h1Chunk7_14.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_15 : List PosRun := [⟨246,0,44⟩,⟨247,0,34⟩,⟨248,0,44⟩,⟨249,0,31⟩,⟨250,0,43⟩,⟨251,0,28⟩,⟨252,0,43⟩,⟨253,0,25⟩,⟨254,0,43⟩,⟨255,0,22⟩,⟨256,0,42⟩,⟨257,0,18⟩,⟨258,0,40⟩,⟨259,0,14⟩,⟨260,0,39⟩,⟨261,0,10⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_15_ok : h1Chunk7_15.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_16 : List PosRun := [⟨262,0,38⟩,⟨263,0,6⟩,⟨264,0,36⟩,⟨265,0,1⟩,⟨266,8,35⟩,⟨268,0,2⟩,⟨268,16,30⟩,⟨269,0,8⟩,⟨270,0,6⟩,⟨271,0,13⟩,⟨272,0,7⟩,⟨273,0,17⟩,⟨274,0,8⟩,⟨275,0,19⟩,⟨276,0,8⟩,⟨277,0,22⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_16_ok : h1Chunk7_16.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_17 : List PosRun := [⟨278,0,7⟩,⟨279,0,24⟩,⟨280,0,6⟩,⟨281,0,25⟩,⟨282,0,5⟩,⟨283,0,26⟩,⟨284,0,3⟩,⟨285,0,26⟩,⟨286,0,2⟩,⟨287,0,25⟩,⟨288,0,0⟩,⟨289,0,24⟩,⟨291,6,19⟩,⟨350,39,50⟩,⟨352,35,57⟩,⟨354,33,61⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_17_ok : h1Chunk7_17.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_18 : List PosRun := [⟨356,32,65⟩,⟨358,31,69⟩,⟨360,32,72⟩,⟨362,32,75⟩,⟨364,33,77⟩,⟨366,33,80⟩,⟨368,34,82⟩,⟨370,0,5⟩,⟨370,45,81⟩,⟨371,0,15⟩,⟨372,0,9⟩,⟨372,55,80⟩,⟨373,0,26⟩,⟨374,0,11⟩,⟨374,66,76⟩,⟨375,0,34⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_18_ok : h1Chunk7_18.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_19 : List PosRun := [⟨376,0,13⟩,⟨377,0,41⟩,⟨378,0,15⟩,⟨379,0,47⟩,⟨380,0,17⟩,⟨381,0,53⟩,⟨382,0,19⟩,⟨383,0,59⟩,⟨384,0,22⟩,⟨385,0,65⟩,⟨386,0,24⟩,⟨387,0,70⟩,⟨388,0,27⟩,⟨389,0,75⟩,⟨390,0,30⟩,⟨391,0,80⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_19_ok : h1Chunk7_19.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_20 : List PosRun := [⟨392,0,33⟩,⟨393,0,85⟩,⟨394,0,36⟩,⟨395,0,89⟩,⟨396,0,40⟩,⟨397,0,93⟩,⟨398,0,43⟩,⟨399,0,98⟩,⟨400,0,47⟩,⟨401,0,102⟩,⟨402,0,50⟩,⟨403,0,106⟩,⟨404,0,54⟩,⟨405,0,109⟩,⟨406,0,57⟩,⟨407,0,113⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_20_ok : h1Chunk7_20.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_21 : List PosRun := [⟨408,0,60⟩,⟨409,0,117⟩,⟨410,0,62⟩,⟨411,0,120⟩,⟨412,0,64⟩,⟨413,0,123⟩,⟨414,0,65⟩,⟨415,0,126⟩,⟨416,0,66⟩,⟨417,0,129⟩,⟨418,0,67⟩,⟨419,0,132⟩,⟨420,0,67⟩,⟨421,0,135⟩,⟨422,0,66⟩,⟨423,0,137⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_21_ok : h1Chunk7_21.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_22 : List PosRun := [⟨424,0,66⟩,⟨425,0,140⟩,⟨426,0,65⟩,⟨427,0,142⟩,⟨428,0,64⟩,⟨429,0,144⟩,⟨430,0,62⟩,⟨431,0,146⟩,⟨432,0,61⟩,⟨433,0,148⟩,⟨434,0,59⟩,⟨435,0,150⟩,⟨436,0,57⟩,⟨437,0,151⟩,⟨438,0,54⟩,⟨439,0,153⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_22_ok : h1Chunk7_22.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_23 : List PosRun := [⟨440,0,52⟩,⟨441,0,154⟩,⟨442,0,49⟩,⟨443,0,155⟩,⟨444,0,46⟩,⟨445,0,156⟩,⟨446,0,43⟩,⟨447,0,157⟩,⟨448,0,40⟩,⟨449,0,158⟩,⟨450,0,36⟩,⟨451,0,159⟩,⟨452,0,33⟩,⟨453,0,159⟩,⟨454,0,30⟩,⟨455,0,160⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_23_ok : h1Chunk7_23.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_24 : List PosRun := [⟨456,0,26⟩,⟨457,0,160⟩,⟨458,0,23⟩,⟨459,0,160⟩,⟨460,0,19⟩,⟨461,0,160⟩,⟨462,0,15⟩,⟨463,0,160⟩,⟨464,0,10⟩,⟨465,0,160⟩,⟨466,0,6⟩,⟨467,0,160⟩,⟨468,0,1⟩,⟨469,0,159⟩,⟨471,8,159⟩,⟨472,0,10⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_24_ok : h1Chunk7_24.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_25 : List PosRun := [⟨473,0,2⟩,⟨473,18,158⟩,⟨474,0,19⟩,⟨475,0,8⟩,⟨475,22,157⟩,⟨476,0,25⟩,⟨477,0,16⟩,⟨477,22,155⟩,⟨478,0,31⟩,⟨479,0,19⟩,⟨479,20,38⟩,⟨479,39,77⟩,⟨479,78,154⟩,⟨480,0,35⟩,⟨481,0,38⟩,⟨481,39,76⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_25_ok : h1Chunk7_25.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_26 : List PosRun := [⟨481,77,153⟩,⟨482,0,39⟩,⟨483,0,37⟩,⟨483,38,75⟩,⟨483,76,151⟩,⟨484,0,43⟩,⟨485,0,37⟩,⟨485,38,74⟩,⟨485,75,149⟩,⟨486,0,46⟩,⟨487,0,73⟩,⟨487,74,147⟩,⟨488,0,49⟩,⟨489,0,72⟩,⟨489,73,145⟩,⟨490,0,51⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_26_ok : h1Chunk7_26.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_27 : List PosRun := [⟨491,0,71⟩,⟨491,72,143⟩,⟨492,0,53⟩,⟨493,0,70⟩,⟨493,71,141⟩,⟨494,0,55⟩,⟨495,0,69⟩,⟨495,70,139⟩,⟨496,0,57⟩,⟨497,0,68⟩,⟨497,69,136⟩,⟨498,0,58⟩,⟨499,0,67⟩,⟨499,68,134⟩,⟨500,0,60⟩,⟨501,0,65⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_27_ok : h1Chunk7_27.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Chunk7_28 : List PosRun := [⟨501,66,131⟩,⟨502,0,60⟩,⟨503,0,128⟩,⟨504,0,61⟩,⟨505,0,125⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk7_28_ok : h1Chunk7_28.all (directCheckCached h1CertifiedBox7) = true := by decide +kernel
def h1Certificate7 : List PosRun := ((((h1Chunk7_0 ++ (h1Chunk7_1 ++ h1Chunk7_2)) ++ ((h1Chunk7_3 ++ h1Chunk7_4) ++ (h1Chunk7_5 ++ h1Chunk7_6))) ++ ((h1Chunk7_7 ++ (h1Chunk7_8 ++ h1Chunk7_9)) ++ ((h1Chunk7_10 ++ h1Chunk7_11) ++ (h1Chunk7_12 ++ h1Chunk7_13)))) ++ (((h1Chunk7_14 ++ (h1Chunk7_15 ++ h1Chunk7_16)) ++ ((h1Chunk7_17 ++ h1Chunk7_18) ++ (h1Chunk7_19 ++ h1Chunk7_20))) ++ (((h1Chunk7_21 ++ h1Chunk7_22) ++ (h1Chunk7_23 ++ h1Chunk7_24)) ++ ((h1Chunk7_25 ++ h1Chunk7_26) ++ (h1Chunk7_27 ++ h1Chunk7_28)))))

set_option maxHeartbeats 0 in
theorem h1Structure7 : (structurallyValid 0 h1Certificate7 && decide (25992 ≤ runCount h1Certificate7)) = true := by
  decide +kernel
theorem h1Verified7 : directVerify h1CertifiedBox7 h1Certificate7 = true := by
  have hc : h1Certificate7.all (directCheckCached h1CertifiedBox7) = true := by
    simp only [h1Certificate7,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h1Chunk7_0_ok,⟨h1Chunk7_1_ok,h1Chunk7_2_ok⟩⟩,⟨⟨h1Chunk7_3_ok,h1Chunk7_4_ok⟩,⟨h1Chunk7_5_ok,h1Chunk7_6_ok⟩⟩⟩,⟨⟨h1Chunk7_7_ok,⟨h1Chunk7_8_ok,h1Chunk7_9_ok⟩⟩,⟨⟨h1Chunk7_10_ok,h1Chunk7_11_ok⟩,⟨h1Chunk7_12_ok,h1Chunk7_13_ok⟩⟩⟩⟩,⟨⟨⟨h1Chunk7_14_ok,⟨h1Chunk7_15_ok,h1Chunk7_16_ok⟩⟩,⟨⟨h1Chunk7_17_ok,h1Chunk7_18_ok⟩,⟨h1Chunk7_19_ok,h1Chunk7_20_ok⟩⟩⟩,⟨⟨⟨h1Chunk7_21_ok,h1Chunk7_22_ok⟩,⟨h1Chunk7_23_ok,h1Chunk7_24_ok⟩⟩,⟨⟨h1Chunk7_25_ok,h1Chunk7_26_ok⟩,⟨h1Chunk7_27_ok,h1Chunk7_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h1Structure7,Bool.true_and]
  have he : directCheckCached h1CertifiedBox7 = directCheck h1CertifiedBox7 := funext (directCheckCached_eq h1CertifiedBox7)
  exact (congrArg (fun f => h1Certificate7.all f = true) he).mp hc
def h1CertifiedBox8 : H4Box := h1Box 4 1 4 3 0 3
def h1Chunk8_0 : List PosRun := [⟨0,0,107⟩,⟨1,0,61⟩,⟨2,0,102⟩,⟨3,0,59⟩,⟨4,0,96⟩,⟨5,0,57⟩,⟨6,0,89⟩,⟨7,0,55⟩,⟨8,0,81⟩,⟨9,0,53⟩,⟨10,0,72⟩,⟨11,0,50⟩,⟨12,0,65⟩,⟨13,0,47⟩,⟨14,0,60⟩,⟨15,0,44⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_0_ok : h1Chunk8_0.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_1 : List PosRun := [⟨16,0,56⟩,⟨17,0,41⟩,⟨18,0,53⟩,⟨19,0,39⟩,⟨20,0,50⟩,⟨21,0,36⟩,⟨22,0,47⟩,⟨23,0,34⟩,⟨24,0,44⟩,⟨25,0,32⟩,⟨26,0,42⟩,⟨27,0,30⟩,⟨28,0,40⟩,⟨29,0,29⟩,⟨30,0,38⟩,⟨31,0,27⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_1_ok : h1Chunk8_1.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_2 : List PosRun := [⟨32,0,36⟩,⟨33,0,26⟩,⟨34,0,34⟩,⟨35,0,25⟩,⟨36,0,32⟩,⟨37,0,24⟩,⟨38,0,30⟩,⟨39,0,23⟩,⟨40,0,28⟩,⟨41,0,22⟩,⟨42,0,25⟩,⟨43,0,21⟩,⟨44,0,23⟩,⟨45,0,20⟩,⟨46,0,21⟩,⟨47,0,20⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_2_ok : h1Chunk8_2.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_3 : List PosRun := [⟨48,0,19⟩,⟨49,0,19⟩,⟨50,0,17⟩,⟨51,0,18⟩,⟨52,0,14⟩,⟨53,0,17⟩,⟨54,0,12⟩,⟨55,0,16⟩,⟨56,0,10⟩,⟨56,66,91⟩,⟨57,0,14⟩,⟨58,0,7⟩,⟨58,52,100⟩,⟨59,0,10⟩,⟨60,39,106⟩,⟨62,31,110⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_3_ok : h1Chunk8_3.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_4 : List PosRun := [⟨64,26,113⟩,⟨66,22,115⟩,⟨68,18,118⟩,⟨70,14,119⟩,⟨72,9,121⟩,⟨74,5,123⟩,⟨76,0,124⟩,⟨78,0,125⟩,⟨79,0,1⟩,⟨80,0,126⟩,⟨81,0,3⟩,⟨82,0,127⟩,⟨83,0,5⟩,⟨84,0,128⟩,⟨85,0,6⟩,⟨86,0,128⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_4_ok : h1Chunk8_4.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_5 : List PosRun := [⟨87,0,8⟩,⟨88,0,128⟩,⟨89,0,10⟩,⟨90,0,129⟩,⟨91,0,12⟩,⟨92,0,129⟩,⟨93,0,14⟩,⟨94,0,129⟩,⟨95,0,15⟩,⟨96,0,128⟩,⟨97,0,17⟩,⟨98,0,128⟩,⟨99,0,19⟩,⟨100,0,127⟩,⟨101,0,21⟩,⟨102,0,127⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_5_ok : h1Chunk8_5.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_6 : List PosRun := [⟨103,0,22⟩,⟨104,0,126⟩,⟨105,0,24⟩,⟨106,0,125⟩,⟨107,0,26⟩,⟨108,0,124⟩,⟨109,0,27⟩,⟨110,0,122⟩,⟨111,0,29⟩,⟨112,0,121⟩,⟨113,0,31⟩,⟨114,0,119⟩,⟨115,0,32⟩,⟨116,0,117⟩,⟨117,0,33⟩,⟨118,0,114⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_6_ok : h1Chunk8_6.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_7 : List PosRun := [⟨119,0,34⟩,⟨120,0,112⟩,⟨121,0,35⟩,⟨122,0,110⟩,⟨123,0,36⟩,⟨124,0,107⟩,⟨125,0,36⟩,⟨126,0,104⟩,⟨127,0,37⟩,⟨128,0,101⟩,⟨129,0,37⟩,⟨130,0,98⟩,⟨131,0,37⟩,⟨132,0,95⟩,⟨133,0,37⟩,⟨134,0,92⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_7_ok : h1Chunk8_7.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_8 : List PosRun := [⟨135,0,37⟩,⟨136,0,88⟩,⟨137,0,36⟩,⟨138,0,85⟩,⟨139,0,35⟩,⟨140,0,81⟩,⟨141,0,34⟩,⟨142,0,77⟩,⟨143,0,32⟩,⟨144,0,72⟩,⟨145,0,30⟩,⟨146,0,68⟩,⟨147,0,28⟩,⟨148,0,63⟩,⟨149,0,25⟩,⟨150,0,58⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_8_ok : h1Chunk8_8.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_9 : List PosRun := [⟨151,0,23⟩,⟨151,64,81⟩,⟨152,0,52⟩,⟨153,0,20⟩,⟨153,57,86⟩,⟨154,0,46⟩,⟨155,0,16⟩,⟨155,52,89⟩,⟨156,0,39⟩,⟨157,0,13⟩,⟨157,47,92⟩,⟨158,0,31⟩,⟨159,0,10⟩,⟨159,42,93⟩,⟨160,0,21⟩,⟨161,0,6⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_9_ok : h1Chunk8_9.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_10 : List PosRun := [⟨161,35,95⟩,⟨162,0,5⟩,⟨163,0,0⟩,⟨163,26,96⟩,⟨165,19,96⟩,⟨167,14,96⟩,⟨169,8,96⟩,⟨171,3,96⟩,⟨172,0,0⟩,⟨173,0,96⟩,⟨174,0,3⟩,⟨175,0,96⟩,⟨176,0,7⟩,⟨177,0,95⟩,⟨178,0,9⟩,⟨179,0,95⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_10_ok : h1Chunk8_10.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_11 : List PosRun := [⟨180,0,12⟩,⟨181,0,94⟩,⟨182,0,15⟩,⟨183,0,94⟩,⟨184,0,17⟩,⟨185,0,93⟩,⟨186,0,20⟩,⟨187,0,92⟩,⟨188,0,22⟩,⟨189,0,91⟩,⟨190,0,24⟩,⟨191,0,90⟩,⟨192,0,26⟩,⟨193,0,89⟩,⟨194,0,28⟩,⟨195,0,88⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_11_ok : h1Chunk8_11.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_12 : List PosRun := [⟨196,0,29⟩,⟨197,0,87⟩,⟨198,0,31⟩,⟨199,0,86⟩,⟨200,0,33⟩,⟨201,0,84⟩,⟨202,0,34⟩,⟨203,0,83⟩,⟨204,0,36⟩,⟨205,0,81⟩,⟨206,0,37⟩,⟨207,0,80⟩,⟨208,0,38⟩,⟨209,0,78⟩,⟨210,0,39⟩,⟨211,0,77⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_12_ok : h1Chunk8_12.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_13 : List PosRun := [⟨212,0,40⟩,⟨213,0,75⟩,⟨214,0,41⟩,⟨215,0,73⟩,⟨216,0,42⟩,⟨217,0,71⟩,⟨218,0,43⟩,⟨219,0,69⟩,⟨220,0,43⟩,⟨221,0,67⟩,⟨222,0,44⟩,⟨223,0,64⟩,⟨224,0,44⟩,⟨225,0,62⟩,⟨226,0,44⟩,⟨227,0,60⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_13_ok : h1Chunk8_13.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_14 : List PosRun := [⟨228,0,44⟩,⟨229,0,57⟩,⟨230,0,45⟩,⟨231,0,55⟩,⟨232,0,45⟩,⟨233,0,52⟩,⟨234,0,45⟩,⟨235,0,50⟩,⟨236,0,44⟩,⟨237,0,47⟩,⟨238,0,44⟩,⟨239,0,44⟩,⟨240,0,44⟩,⟨241,0,42⟩,⟨242,0,44⟩,⟨243,0,39⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_14_ok : h1Chunk8_14.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_15 : List PosRun := [⟨244,0,43⟩,⟨245,0,36⟩,⟨246,0,43⟩,⟨247,0,33⟩,⟨248,0,43⟩,⟨249,0,30⟩,⟨250,0,42⟩,⟨251,0,27⟩,⟨252,0,42⟩,⟨253,0,24⟩,⟨254,0,41⟩,⟨255,0,20⟩,⟨256,0,40⟩,⟨257,0,17⟩,⟨258,0,39⟩,⟨259,0,13⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_15_ok : h1Chunk8_15.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_16 : List PosRun := [⟨260,0,37⟩,⟨261,0,9⟩,⟨262,0,36⟩,⟨263,0,4⟩,⟨264,0,35⟩,⟨266,0,0⟩,⟨266,11,32⟩,⟨267,0,4⟩,⟨268,0,4⟩,⟨268,21,22⟩,⟨269,0,10⟩,⟨270,0,6⟩,⟨271,0,14⟩,⟨272,0,8⟩,⟨273,0,17⟩,⟨274,0,8⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_16_ok : h1Chunk8_16.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_17 : List PosRun := [⟨275,0,20⟩,⟨276,0,7⟩,⟨277,0,22⟩,⟨278,0,6⟩,⟨279,0,23⟩,⟨280,0,5⟩,⟨281,0,24⟩,⟨282,0,3⟩,⟨283,0,24⟩,⟨284,0,2⟩,⟨285,0,24⟩,⟨286,0,0⟩,⟨287,0,22⟩,⟨289,5,18⟩,⟨348,38,49⟩,⟨350,34,56⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_17_ok : h1Chunk8_17.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_18 : List PosRun := [⟨352,32,60⟩,⟨354,31,64⟩,⟨356,30,68⟩,⟨358,30,71⟩,⟨360,31,74⟩,⟨362,31,76⟩,⟨364,32,79⟩,⟨366,33,81⟩,⟨368,0,1⟩,⟨368,38,83⟩,⟨369,0,5⟩,⟨370,0,7⟩,⟨370,49,81⟩,⟨371,0,20⟩,⟨372,0,9⟩,⟨372,58,79⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_18_ok : h1Chunk8_18.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_19 : List PosRun := [⟨373,0,29⟩,⟨374,0,12⟩,⟨374,71,73⟩,⟨375,0,37⟩,⟨376,0,14⟩,⟨377,0,44⟩,⟨378,0,16⟩,⟨379,0,50⟩,⟨380,0,18⟩,⟨381,0,56⟩,⟨382,0,21⟩,⟨383,0,62⟩,⟨384,0,23⟩,⟨385,0,67⟩,⟨386,0,26⟩,⟨387,0,72⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_19_ok : h1Chunk8_19.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_20 : List PosRun := [⟨388,0,29⟩,⟨389,0,77⟩,⟨390,0,32⟩,⟨391,0,82⟩,⟨392,0,35⟩,⟨393,0,87⟩,⟨394,0,38⟩,⟨395,0,91⟩,⟨396,0,42⟩,⟨397,0,95⟩,⟨398,0,45⟩,⟨399,0,99⟩,⟨400,0,49⟩,⟨401,0,103⟩,⟨402,0,53⟩,⟨403,0,107⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_20_ok : h1Chunk8_20.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_21 : List PosRun := [⟨404,0,56⟩,⟨405,0,111⟩,⟨406,0,59⟩,⟨407,0,115⟩,⟨408,0,61⟩,⟨409,0,118⟩,⟨410,0,63⟩,⟨411,0,121⟩,⟨412,0,65⟩,⟨413,0,125⟩,⟨414,0,66⟩,⟨415,0,128⟩,⟨416,0,67⟩,⟨417,0,131⟩,⟨418,0,67⟩,⟨419,0,133⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_21_ok : h1Chunk8_21.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_22 : List PosRun := [⟨420,0,67⟩,⟨421,0,136⟩,⟨422,0,66⟩,⟨423,0,138⟩,⟨424,0,65⟩,⟨425,0,141⟩,⟨426,0,64⟩,⟨427,0,143⟩,⟨428,0,63⟩,⟨429,0,145⟩,⟨430,0,62⟩,⟨431,0,147⟩,⟨432,0,60⟩,⟨433,0,149⟩,⟨434,0,58⟩,⟨435,0,150⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_22_ok : h1Chunk8_22.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_23 : List PosRun := [⟨436,0,55⟩,⟨437,0,152⟩,⟨438,0,53⟩,⟨439,0,153⟩,⟨440,0,50⟩,⟨441,0,154⟩,⟨442,0,47⟩,⟨443,0,156⟩,⟨444,0,44⟩,⟨445,0,156⟩,⟨446,0,41⟩,⟨447,0,157⟩,⟨448,0,38⟩,⟨449,0,158⟩,⟨450,0,35⟩,⟨451,0,159⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_23_ok : h1Chunk8_23.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_24 : List PosRun := [⟨452,0,31⟩,⟨453,0,159⟩,⟨454,0,28⟩,⟨455,0,160⟩,⟨456,0,24⟩,⟨457,0,160⟩,⟨458,0,21⟩,⟨459,0,160⟩,⟨460,0,17⟩,⟨461,0,160⟩,⟨462,0,13⟩,⟨463,0,160⟩,⟨464,0,8⟩,⟨465,0,160⟩,⟨466,0,4⟩,⟨467,0,159⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_24_ok : h1Chunk8_24.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_25 : List PosRun := [⟨469,1,159⟩,⟨471,13,158⟩,⟨472,0,14⟩,⟨473,0,4⟩,⟨473,20,157⟩,⟨474,0,22⟩,⟨475,0,10⟩,⟨475,23,156⟩,⟨476,0,28⟩,⟨477,0,19⟩,⟨477,20,38⟩,⟨477,39,77⟩,⟨477,78,154⟩,⟨478,0,33⟩,⟨479,0,19⟩,⟨479,20,38⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_25_ok : h1Chunk8_25.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_26 : List PosRun := [⟨479,39,76⟩,⟨479,77,153⟩,⟨480,0,37⟩,⟨481,0,37⟩,⟨481,38,75⟩,⟨481,76,151⟩,⟨482,0,41⟩,⟨483,0,37⟩,⟨483,38,75⟩,⟨483,76,150⟩,⟨484,0,44⟩,⟨485,0,74⟩,⟨485,75,148⟩,⟨486,0,47⟩,⟨487,0,73⟩,⟨487,74,146⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_26_ok : h1Chunk8_26.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_27 : List PosRun := [⟨488,0,49⟩,⟨489,0,72⟩,⟨489,73,144⟩,⟨490,0,52⟩,⟨491,0,71⟩,⟨491,72,142⟩,⟨492,0,54⟩,⟨493,0,69⟩,⟨493,70,139⟩,⟨494,0,56⟩,⟨495,0,68⟩,⟨495,69,137⟩,⟨496,0,57⟩,⟨497,0,67⟩,⟨497,68,134⟩,⟨498,0,58⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_27_ok : h1Chunk8_27.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Chunk8_28 : List PosRun := [⟨499,0,65⟩,⟨499,66,131⟩,⟨500,0,59⟩,⟨501,0,64⟩,⟨501,65,129⟩,⟨502,0,60⟩,⟨503,0,125⟩,⟨504,0,61⟩,⟨505,0,122⟩]
set_option maxHeartbeats 0 in
theorem h1Chunk8_28_ok : h1Chunk8_28.all (directCheckCached h1CertifiedBox8) = true := by decide +kernel
def h1Certificate8 : List PosRun := ((((h1Chunk8_0 ++ (h1Chunk8_1 ++ h1Chunk8_2)) ++ ((h1Chunk8_3 ++ h1Chunk8_4) ++ (h1Chunk8_5 ++ h1Chunk8_6))) ++ ((h1Chunk8_7 ++ (h1Chunk8_8 ++ h1Chunk8_9)) ++ ((h1Chunk8_10 ++ h1Chunk8_11) ++ (h1Chunk8_12 ++ h1Chunk8_13)))) ++ (((h1Chunk8_14 ++ (h1Chunk8_15 ++ h1Chunk8_16)) ++ ((h1Chunk8_17 ++ h1Chunk8_18) ++ (h1Chunk8_19 ++ h1Chunk8_20))) ++ (((h1Chunk8_21 ++ h1Chunk8_22) ++ (h1Chunk8_23 ++ h1Chunk8_24)) ++ ((h1Chunk8_25 ++ h1Chunk8_26) ++ (h1Chunk8_27 ++ h1Chunk8_28)))))

set_option maxHeartbeats 0 in
theorem h1Structure8 : (structurallyValid 0 h1Certificate8 && decide (25992 ≤ runCount h1Certificate8)) = true := by
  decide +kernel
theorem h1Verified8 : directVerify h1CertifiedBox8 h1Certificate8 = true := by
  have hc : h1Certificate8.all (directCheckCached h1CertifiedBox8) = true := by
    simp only [h1Certificate8,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h1Chunk8_0_ok,⟨h1Chunk8_1_ok,h1Chunk8_2_ok⟩⟩,⟨⟨h1Chunk8_3_ok,h1Chunk8_4_ok⟩,⟨h1Chunk8_5_ok,h1Chunk8_6_ok⟩⟩⟩,⟨⟨h1Chunk8_7_ok,⟨h1Chunk8_8_ok,h1Chunk8_9_ok⟩⟩,⟨⟨h1Chunk8_10_ok,h1Chunk8_11_ok⟩,⟨h1Chunk8_12_ok,h1Chunk8_13_ok⟩⟩⟩⟩,⟨⟨⟨h1Chunk8_14_ok,⟨h1Chunk8_15_ok,h1Chunk8_16_ok⟩⟩,⟨⟨h1Chunk8_17_ok,h1Chunk8_18_ok⟩,⟨h1Chunk8_19_ok,h1Chunk8_20_ok⟩⟩⟩,⟨⟨⟨h1Chunk8_21_ok,h1Chunk8_22_ok⟩,⟨h1Chunk8_23_ok,h1Chunk8_24_ok⟩⟩,⟨⟨h1Chunk8_25_ok,h1Chunk8_26_ok⟩,⟨h1Chunk8_27_ok,h1Chunk8_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h1Structure8,Bool.true_and]
  have he : directCheckCached h1CertifiedBox8 = directCheck h1CertifiedBox8 := funext (directCheckCached_eq h1CertifiedBox8)
  exact (congrArg (fun f => h1Certificate8.all f = true) he).mp hc

theorem h1_proof : H1Local := by
  apply exact_H1_from_direct
  intro b hb
  have h : b = h1CertifiedBox0 ∨ b = h1CertifiedBox1 ∨ b = h1CertifiedBox2 ∨ b = h1CertifiedBox3 ∨ b = h1CertifiedBox4 ∨ b = h1CertifiedBox5 ∨ b = h1CertifiedBox6 ∨ b = h1CertifiedBox7 ∨ b = h1CertifiedBox8 := by
    simpa only [h1Boxes,List.mem_cons,List.not_mem_nil,or_false,h1CertifiedBox0,h1CertifiedBox1,h1CertifiedBox2,h1CertifiedBox3,h1CertifiedBox4,h1CertifiedBox5,h1CertifiedBox6,h1CertifiedBox7,h1CertifiedBox8] using hb
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨h1Certificate0,h1Verified0⟩
  · exact ⟨h1Certificate1,h1Verified1⟩
  · exact ⟨h1Certificate2,h1Verified2⟩
  · exact ⟨h1Certificate3,h1Verified3⟩
  · exact ⟨h1Certificate4,h1Verified4⟩
  · exact ⟨h1Certificate5,h1Verified5⟩
  · exact ⟨h1Certificate6,h1Verified6⟩
  · exact ⟨h1Certificate7,h1Verified7⟩
  · exact ⟨h1Certificate8,h1Verified8⟩
end DotErdos114
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 :=
  DotErdos114.h1_proof
