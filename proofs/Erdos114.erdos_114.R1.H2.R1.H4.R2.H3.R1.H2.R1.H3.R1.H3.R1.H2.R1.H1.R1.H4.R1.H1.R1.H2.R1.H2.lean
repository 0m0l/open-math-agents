/- Erdős 114 H2: certified interval bounds and Bernstein positivity; AI-assisted. -/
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

def h2Box (Da Db Df i j k : Nat) : H4Box :=
  let da := (256 : ℤ) / (Da : ℤ)
  let db := (512 : ℤ) / (Db : ℤ)
  let df := (10240 : ℤ) / (Df : ℤ)
  ⟨6144+(2*(i:ℤ)+1)*da,6144+(2*(j:ℤ)+1)*db,77824+(2*(k:ℤ)+1)*df,da,db,df⟩
def h2Boxes : List H4Box := [h2Box 4 1 2 0 0 0, h2Box 4 1 2 1 0 0, h2Box 2 1 4 0 0 2, h2Box 2 1 4 0 0 3, h2Box 4 1 2 2 0 0, h2Box 4 1 2 3 0 0, h2Box 2 1 4 1 0 2, h2Box 2 1 4 1 0 3]
theorem h2Boxes_cover {x y z : ℝ} (hx₁ : 6144 ≤ x) (hx₂ : x ≤ 6656)
    (hy₁ : 6144 ≤ y) (hy₂ : y ≤ 7168) (hz₁ : 77824 ≤ z) (hz₂ : z ≤ 98304) :
    ∃ p ∈ h2Boxes, |x-(p.a:ℝ)| ≤ p.da ∧ |y-(p.b:ℝ)| ≤ p.db ∧
      |z-(p.f:ℝ)| ≤ p.df ∧ p.da ≤ 8192 ∧ p.da+p.db ≤ 8192 := by
  by_cases hz88064 : z ≤ 88064
  · by_cases hx6400 : x ≤ 6400
    · by_cases hx6272 : x ≤ 6272
      · refine ⟨h2Box 4 1 2 0 0 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h2Boxes]
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · norm_num [h2Box]
        · norm_num [h2Box]
      · refine ⟨h2Box 4 1 2 1 0 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h2Boxes]
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · norm_num [h2Box]
        · norm_num [h2Box]
    · by_cases hx6528 : x ≤ 6528
      · refine ⟨h2Box 4 1 2 2 0 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h2Boxes]
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · norm_num [h2Box]
        · norm_num [h2Box]
      · refine ⟨h2Box 4 1 2 3 0 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h2Boxes]
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · norm_num [h2Box]
        · norm_num [h2Box]
  · by_cases hz93184 : z ≤ 93184
    · by_cases hx6400 : x ≤ 6400
      · refine ⟨h2Box 2 1 4 0 0 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h2Boxes]
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · norm_num [h2Box]
        · norm_num [h2Box]
      · refine ⟨h2Box 2 1 4 1 0 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h2Boxes]
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · norm_num [h2Box]
        · norm_num [h2Box]
    · by_cases hx6400 : x ≤ 6400
      · refine ⟨h2Box 2 1 4 0 0 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h2Boxes]
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · norm_num [h2Box]
        · norm_num [h2Box]
      · refine ⟨h2Box 2 1 4 1 0 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [h2Boxes]
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · (norm_num [h2Box, abs_le]; constructor <;> linarith)
        · norm_num [h2Box]
        · norm_num [h2Box]
open Set
def H2Local : Prop :=
  ∀ α ∈ Icc ((192:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((192:ℝ)*(Real.pi/512)) ((224:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((77824:ℝ)/65536) ((98304:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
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


theorem exact_H2_from_direct
    (hverify : ∀ b ∈ h2Boxes, ∃ rs, directVerify b rs = true) : H2Local := by
  intro α ha β hb f hf
  have hp := Real.pi_pos
  obtain ⟨b, hmem, hx, hy, hz, hA, hAB⟩ := h2Boxes_cover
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



def h2CertifiedBox0 : H4Box := h2Box 4 1 2 0 0 0
def h2Chunk0_0 : List PosRun := [⟨0,0,122⟩,⟨1,0,63⟩,⟨2,0,118⟩,⟨3,0,62⟩,⟨4,0,113⟩,⟨5,0,60⟩,⟨6,0,108⟩,⟨7,0,59⟩,⟨8,0,102⟩,⟨9,0,57⟩,⟨10,0,96⟩,⟨11,0,55⟩,⟨12,0,87⟩,⟨13,0,53⟩,⟨14,0,78⟩,⟨15,0,51⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_0_ok : h2Chunk0_0.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_1 : List PosRun := [⟨16,0,71⟩,⟨17,0,48⟩,⟨18,0,66⟩,⟨19,0,46⟩,⟨20,0,62⟩,⟨21,0,44⟩,⟨22,0,59⟩,⟨23,0,42⟩,⟨24,0,56⟩,⟨25,0,40⟩,⟨26,0,53⟩,⟨27,0,38⟩,⟨28,0,50⟩,⟨29,0,36⟩,⟨30,0,48⟩,⟨31,0,34⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_1_ok : h2Chunk0_1.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_2 : List PosRun := [⟨32,0,45⟩,⟨33,0,33⟩,⟨34,0,43⟩,⟨35,0,31⟩,⟨36,0,41⟩,⟨37,0,30⟩,⟨38,0,39⟩,⟨39,0,29⟩,⟨40,0,37⟩,⟨41,0,28⟩,⟨42,0,34⟩,⟨43,0,27⟩,⟨44,0,32⟩,⟨45,0,26⟩,⟨46,0,30⟩,⟨47,0,25⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_2_ok : h2Chunk0_2.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_3 : List PosRun := [⟨48,0,27⟩,⟨49,0,23⟩,⟨50,0,25⟩,⟨51,0,22⟩,⟨52,0,22⟩,⟨53,0,21⟩,⟨54,0,20⟩,⟨55,0,20⟩,⟨56,0,17⟩,⟨57,0,18⟩,⟨58,0,14⟩,⟨59,0,16⟩,⟨60,0,10⟩,⟨60,63,98⟩,⟨61,0,12⟩,⟨62,0,2⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_3_ok : h2Chunk0_3.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_4 : List PosRun := [⟨62,49,106⟩,⟨63,0,4⟩,⟨64,40,111⟩,⟨66,34,115⟩,⟨68,30,118⟩,⟨70,26,120⟩,⟨72,21,122⟩,⟨74,17,124⟩,⟨76,13,125⟩,⟨78,8,127⟩,⟨80,4,128⟩,⟨82,0,129⟩,⟨84,0,130⟩,⟨85,0,1⟩,⟨86,0,131⟩,⟨87,0,3⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_4_ok : h2Chunk0_4.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_5 : List PosRun := [⟨88,0,132⟩,⟨89,0,5⟩,⟨90,0,132⟩,⟨91,0,6⟩,⟨92,0,132⟩,⟨93,0,8⟩,⟨94,0,132⟩,⟨95,0,10⟩,⟨96,0,132⟩,⟨97,0,11⟩,⟨98,0,132⟩,⟨99,0,13⟩,⟨100,0,132⟩,⟨101,0,14⟩,⟨102,0,131⟩,⟨103,0,16⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_5_ok : h2Chunk0_5.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_6 : List PosRun := [⟨104,0,131⟩,⟨105,0,17⟩,⟨106,0,130⟩,⟨107,0,19⟩,⟨108,0,129⟩,⟨109,0,20⟩,⟨110,0,128⟩,⟨111,0,22⟩,⟨112,0,126⟩,⟨113,0,23⟩,⟨114,0,125⟩,⟨115,0,25⟩,⟨116,0,123⟩,⟨117,0,26⟩,⟨118,0,121⟩,⟨119,0,27⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_6_ok : h2Chunk0_6.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_7 : List PosRun := [⟨120,0,119⟩,⟨121,0,28⟩,⟨122,0,116⟩,⟨123,0,29⟩,⟨124,0,114⟩,⟨125,0,29⟩,⟨126,0,111⟩,⟨127,0,30⟩,⟨128,0,109⟩,⟨129,0,30⟩,⟨130,0,106⟩,⟨131,0,31⟩,⟨132,0,102⟩,⟨133,0,31⟩,⟨134,0,99⟩,⟨135,0,31⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_7_ok : h2Chunk0_7.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_8 : List PosRun := [⟨136,0,96⟩,⟨137,0,31⟩,⟨138,0,92⟩,⟨139,0,30⟩,⟨140,0,88⟩,⟨141,0,30⟩,⟨142,0,85⟩,⟨143,0,29⟩,⟨144,0,80⟩,⟨145,0,28⟩,⟨146,0,76⟩,⟨147,0,26⟩,⟨148,0,71⟩,⟨149,0,25⟩,⟨150,0,67⟩,⟨151,0,23⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_8_ok : h2Chunk0_8.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_9 : List PosRun := [⟨152,0,61⟩,⟨153,0,21⟩,⟨154,0,56⟩,⟨155,0,19⟩,⟨156,0,50⟩,⟨157,0,17⟩,⟨158,0,43⟩,⟨159,0,14⟩,⟨159,58,79⟩,⟨160,0,35⟩,⟨161,0,11⟩,⟨161,50,83⟩,⟨162,0,25⟩,⟨163,0,8⟩,⟨163,42,85⟩,⟨164,0,11⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_9_ok : h2Chunk0_9.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_10 : List PosRun := [⟨165,0,3⟩,⟨165,33,87⟩,⟨167,25,88⟩,⟨169,21,88⟩,⟨171,16,88⟩,⟨173,11,88⟩,⟨175,7,88⟩,⟨177,3,88⟩,⟨178,0,0⟩,⟨179,0,88⟩,⟨180,0,3⟩,⟨181,0,88⟩,⟨182,0,5⟩,⟨183,0,88⟩,⟨184,0,8⟩,⟨185,0,87⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_10_ok : h2Chunk0_10.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_11 : List PosRun := [⟨186,0,10⟩,⟨187,0,86⟩,⟨188,0,13⟩,⟨189,0,86⟩,⟨190,0,15⟩,⟨191,0,85⟩,⟨192,0,17⟩,⟨193,0,84⟩,⟨194,0,19⟩,⟨195,0,83⟩,⟨196,0,21⟩,⟨197,0,82⟩,⟨198,0,23⟩,⟨199,0,81⟩,⟨200,0,24⟩,⟨201,0,80⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_11_ok : h2Chunk0_11.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_12 : List PosRun := [⟨202,0,26⟩,⟨203,0,79⟩,⟨204,0,27⟩,⟨205,0,78⟩,⟨206,0,29⟩,⟨207,0,77⟩,⟨208,0,30⟩,⟨209,0,75⟩,⟨210,0,32⟩,⟨211,0,74⟩,⟨212,0,33⟩,⟨213,0,72⟩,⟨214,0,34⟩,⟨215,0,71⟩,⟨216,0,35⟩,⟨217,0,69⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_12_ok : h2Chunk0_12.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_13 : List PosRun := [⟨218,0,36⟩,⟨219,0,67⟩,⟨220,0,37⟩,⟨221,0,65⟩,⟨222,0,37⟩,⟨223,0,63⟩,⟨224,0,38⟩,⟨225,0,61⟩,⟨226,0,38⟩,⟨227,0,59⟩,⟨228,0,39⟩,⟨229,0,57⟩,⟨230,0,39⟩,⟨231,0,55⟩,⟨232,0,39⟩,⟨233,0,52⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_13_ok : h2Chunk0_13.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_14 : List PosRun := [⟨234,0,40⟩,⟨235,0,50⟩,⟨236,0,40⟩,⟨237,0,47⟩,⟨238,0,40⟩,⟨239,0,45⟩,⟨240,0,40⟩,⟨241,0,42⟩,⟨242,0,40⟩,⟨243,0,40⟩,⟨244,0,40⟩,⟨245,0,37⟩,⟨246,0,40⟩,⟨247,0,34⟩,⟨248,0,40⟩,⟨249,0,32⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_14_ok : h2Chunk0_14.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_15 : List PosRun := [⟨250,0,39⟩,⟨251,0,29⟩,⟨252,0,39⟩,⟨253,0,26⟩,⟨254,0,39⟩,⟨255,0,23⟩,⟨256,0,39⟩,⟨257,0,19⟩,⟨258,0,38⟩,⟨259,0,16⟩,⟨260,0,37⟩,⟨261,0,12⟩,⟨262,0,36⟩,⟨263,0,8⟩,⟨264,0,35⟩,⟨265,0,4⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_15_ok : h2Chunk0_15.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_16 : List PosRun := [⟨266,0,34⟩,⟨268,11,32⟩,⟨269,0,2⟩,⟨270,0,2⟩,⟨271,0,10⟩,⟨272,0,5⟩,⟨273,0,15⟩,⟨274,0,7⟩,⟨275,0,19⟩,⟨276,0,8⟩,⟨277,0,22⟩,⟨278,0,8⟩,⟨279,0,24⟩,⟨280,0,7⟩,⟨281,0,26⟩,⟨282,0,6⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_16_ok : h2Chunk0_16.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_17 : List PosRun := [⟨283,0,28⟩,⟨284,0,5⟩,⟨285,0,29⟩,⟨286,0,4⟩,⟨287,0,29⟩,⟨288,0,2⟩,⟨289,0,29⟩,⟨290,0,0⟩,⟨291,0,28⟩,⟨293,3,26⟩,⟨295,16,17⟩,⟨366,55,59⟩,⟨368,50,67⟩,⟨370,51,69⟩,⟨372,0,8⟩,⟨373,0,19⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_17_ok : h2Chunk0_17.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_18 : List PosRun := [⟨374,0,12⟩,⟨375,0,29⟩,⟨376,0,14⟩,⟨377,0,37⟩,⟨378,0,16⟩,⟨379,0,45⟩,⟨380,0,17⟩,⟨381,0,51⟩,⟨382,0,19⟩,⟨383,0,58⟩,⟨384,0,21⟩,⟨385,0,64⟩,⟨386,0,23⟩,⟨387,0,69⟩,⟨388,0,25⟩,⟨389,0,75⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_18_ok : h2Chunk0_18.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_19 : List PosRun := [⟨390,0,27⟩,⟨391,0,80⟩,⟨392,0,29⟩,⟨393,0,85⟩,⟨394,0,31⟩,⟨395,0,90⟩,⟨396,0,33⟩,⟨397,0,94⟩,⟨398,0,36⟩,⟨399,0,99⟩,⟨400,0,38⟩,⟨401,0,103⟩,⟨402,0,41⟩,⟨403,0,107⟩,⟨404,0,43⟩,⟨405,0,111⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_19_ok : h2Chunk0_19.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_20 : List PosRun := [⟨406,0,46⟩,⟨407,0,115⟩,⟨408,0,49⟩,⟨409,0,119⟩,⟨410,0,51⟩,⟨411,0,122⟩,⟨412,0,53⟩,⟨413,0,126⟩,⟨414,0,55⟩,⟨415,0,129⟩,⟨416,0,57⟩,⟨417,0,132⟩,⟨418,0,59⟩,⟨419,0,135⟩,⟨420,0,60⟩,⟨421,0,138⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_20_ok : h2Chunk0_20.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_21 : List PosRun := [⟨422,0,61⟩,⟨423,0,141⟩,⟨424,0,61⟩,⟨425,0,144⟩,⟨426,0,61⟩,⟨427,0,146⟩,⟨428,0,60⟩,⟨429,0,148⟩,⟨430,0,60⟩,⟨431,0,151⟩,⟨432,0,59⟩,⟨433,0,153⟩,⟨434,0,58⟩,⟨435,0,155⟩,⟨436,0,56⟩,⟨437,0,156⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_21_ok : h2Chunk0_21.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_22 : List PosRun := [⟨438,0,55⟩,⟨439,0,158⟩,⟨440,0,52⟩,⟨441,0,160⟩,⟨442,0,50⟩,⟨443,0,161⟩,⟨444,0,47⟩,⟨445,0,162⟩,⟨446,0,44⟩,⟨447,0,163⟩,⟨448,0,41⟩,⟨449,0,164⟩,⟨450,0,38⟩,⟨451,0,165⟩,⟨452,0,35⟩,⟨453,0,166⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_22_ok : h2Chunk0_22.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_23 : List PosRun := [⟨454,0,32⟩,⟨455,0,166⟩,⟨456,0,28⟩,⟨457,0,167⟩,⟨458,0,25⟩,⟨459,0,167⟩,⟨460,0,21⟩,⟨461,0,167⟩,⟨462,0,17⟩,⟨463,0,167⟩,⟨464,0,13⟩,⟨465,0,167⟩,⟨466,0,9⟩,⟨467,0,167⟩,⟨468,0,4⟩,⟨469,0,167⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_23_ok : h2Chunk0_23.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_24 : List PosRun := [⟨471,0,166⟩,⟨473,11,166⟩,⟨474,0,12⟩,⟨475,0,3⟩,⟨475,20,165⟩,⟨476,0,21⟩,⟨477,0,9⟩,⟨477,24,164⟩,⟨478,0,27⟩,⟨479,0,17⟩,⟨479,24,163⟩,⟨480,0,33⟩,⟨481,0,20⟩,⟨481,21,40⟩,⟨481,41,80⟩,⟨481,81,161⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_24_ok : h2Chunk0_24.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_25 : List PosRun := [⟨482,0,37⟩,⟨483,0,40⟩,⟨483,41,80⟩,⟨483,81,160⟩,⟨484,0,41⟩,⟨485,0,39⟩,⟨485,40,79⟩,⟨485,80,158⟩,⟨486,0,44⟩,⟨487,0,39⟩,⟨487,40,78⟩,⟨487,79,156⟩,⟨488,0,47⟩,⟨489,0,77⟩,⟨489,78,155⟩,⟨490,0,50⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_25_ok : h2Chunk0_25.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_26 : List PosRun := [⟨491,0,76⟩,⟨491,77,153⟩,⟨492,0,53⟩,⟨493,0,75⟩,⟨493,76,151⟩,⟨494,0,55⟩,⟨495,0,74⟩,⟨495,75,148⟩,⟨496,0,57⟩,⟨497,0,73⟩,⟨497,74,146⟩,⟨498,0,58⟩,⟨499,0,71⟩,⟨499,72,143⟩,⟨500,0,59⟩,⟨501,0,70⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_26_ok : h2Chunk0_26.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Chunk0_27 : List PosRun := [⟨501,71,141⟩,⟨502,0,61⟩,⟨503,0,69⟩,⟨503,70,138⟩,⟨504,0,62⟩,⟨505,0,67⟩,⟨505,68,135⟩,⟨506,0,62⟩,⟨507,0,66⟩,⟨507,67,132⟩,⟨508,0,63⟩,⟨509,0,129⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk0_27_ok : h2Chunk0_27.all (directCheckCached h2CertifiedBox0) = true := by decide +kernel
def h2Certificate0 : List PosRun := ((((h2Chunk0_0 ++ (h2Chunk0_1 ++ h2Chunk0_2)) ++ ((h2Chunk0_3 ++ h2Chunk0_4) ++ (h2Chunk0_5 ++ h2Chunk0_6))) ++ ((h2Chunk0_7 ++ (h2Chunk0_8 ++ h2Chunk0_9)) ++ ((h2Chunk0_10 ++ h2Chunk0_11) ++ (h2Chunk0_12 ++ h2Chunk0_13)))) ++ (((h2Chunk0_14 ++ (h2Chunk0_15 ++ h2Chunk0_16)) ++ ((h2Chunk0_17 ++ h2Chunk0_18) ++ (h2Chunk0_19 ++ h2Chunk0_20))) ++ ((h2Chunk0_21 ++ (h2Chunk0_22 ++ h2Chunk0_23)) ++ ((h2Chunk0_24 ++ h2Chunk0_25) ++ (h2Chunk0_26 ++ h2Chunk0_27)))))

set_option maxHeartbeats 0 in
theorem h2Structure0 : (structurallyValid 0 h2Certificate0 && decide (25992 ≤ runCount h2Certificate0)) = true := by
  decide +kernel
theorem h2Verified0 : directVerify h2CertifiedBox0 h2Certificate0 = true := by
  have hc : h2Certificate0.all (directCheckCached h2CertifiedBox0) = true := by
    simp only [h2Certificate0,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h2Chunk0_0_ok,⟨h2Chunk0_1_ok,h2Chunk0_2_ok⟩⟩,⟨⟨h2Chunk0_3_ok,h2Chunk0_4_ok⟩,⟨h2Chunk0_5_ok,h2Chunk0_6_ok⟩⟩⟩,⟨⟨h2Chunk0_7_ok,⟨h2Chunk0_8_ok,h2Chunk0_9_ok⟩⟩,⟨⟨h2Chunk0_10_ok,h2Chunk0_11_ok⟩,⟨h2Chunk0_12_ok,h2Chunk0_13_ok⟩⟩⟩⟩,⟨⟨⟨h2Chunk0_14_ok,⟨h2Chunk0_15_ok,h2Chunk0_16_ok⟩⟩,⟨⟨h2Chunk0_17_ok,h2Chunk0_18_ok⟩,⟨h2Chunk0_19_ok,h2Chunk0_20_ok⟩⟩⟩,⟨⟨h2Chunk0_21_ok,⟨h2Chunk0_22_ok,h2Chunk0_23_ok⟩⟩,⟨⟨h2Chunk0_24_ok,h2Chunk0_25_ok⟩,⟨h2Chunk0_26_ok,h2Chunk0_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h2Structure0,Bool.true_and]
  have he : directCheckCached h2CertifiedBox0 = directCheck h2CertifiedBox0 := funext (directCheckCached_eq h2CertifiedBox0)
  exact (congrArg (fun f => h2Certificate0.all f = true) he).mp hc
def h2CertifiedBox1 : H4Box := h2Box 4 1 2 1 0 0
def h2Chunk1_0 : List PosRun := [⟨0,0,119⟩,⟨1,0,62⟩,⟨2,0,114⟩,⟨3,0,61⟩,⟨4,0,109⟩,⟨5,0,60⟩,⟨6,0,104⟩,⟨7,0,58⟩,⟨8,0,97⟩,⟨9,0,56⟩,⟨10,0,89⟩,⟨11,0,54⟩,⟨12,0,79⟩,⟨13,0,52⟩,⟨14,0,72⟩,⟨15,0,49⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_0_ok : h2Chunk1_0.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_1 : List PosRun := [⟨16,0,67⟩,⟨17,0,47⟩,⟨18,0,63⟩,⟨19,0,45⟩,⟨20,0,59⟩,⟨21,0,43⟩,⟨22,0,56⟩,⟨23,0,41⟩,⟨24,0,53⟩,⟨25,0,39⟩,⟨26,0,51⟩,⟨27,0,37⟩,⟨28,0,48⟩,⟨29,0,35⟩,⟨30,0,46⟩,⟨31,0,34⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_1_ok : h2Chunk1_1.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_2 : List PosRun := [⟨32,0,44⟩,⟨33,0,32⟩,⟨34,0,41⟩,⟨35,0,31⟩,⟨36,0,39⟩,⟨37,0,30⟩,⟨38,0,37⟩,⟨39,0,29⟩,⟨40,0,35⟩,⟨41,0,28⟩,⟨42,0,33⟩,⟨43,0,27⟩,⟨44,0,31⟩,⟨45,0,25⟩,⟨46,0,28⟩,⟨47,0,24⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_2_ok : h2Chunk1_2.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_3 : List PosRun := [⟨48,0,26⟩,⟨49,0,23⟩,⟨50,0,23⟩,⟨51,0,22⟩,⟨52,0,21⟩,⟨53,0,21⟩,⟨54,0,18⟩,⟨55,0,19⟩,⟨56,0,15⟩,⟨57,0,17⟩,⟨58,0,12⟩,⟨58,69,96⟩,⟨59,0,15⟩,⟨60,0,8⟩,⟨60,55,105⟩,⟨61,0,10⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_3_ok : h2Chunk1_3.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_4 : List PosRun := [⟨62,42,111⟩,⟨64,36,114⟩,⟨66,31,118⟩,⟨68,27,120⟩,⟨70,22,122⟩,⟨72,18,124⟩,⟨74,14,126⟩,⟨76,9,127⟩,⟨78,5,129⟩,⟨80,1,130⟩,⟨82,0,131⟩,⟨83,0,1⟩,⟨84,0,132⟩,⟨85,0,2⟩,⟨86,0,132⟩,⟨87,0,4⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_4_ok : h2Chunk1_4.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_5 : List PosRun := [⟨88,0,133⟩,⟨89,0,6⟩,⟨90,0,133⟩,⟨91,0,8⟩,⟨92,0,133⟩,⟨93,0,9⟩,⟨94,0,133⟩,⟨95,0,11⟩,⟨96,0,133⟩,⟨97,0,13⟩,⟨98,0,133⟩,⟨99,0,14⟩,⟨100,0,132⟩,⟨101,0,16⟩,⟨102,0,132⟩,⟨103,0,17⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_5_ok : h2Chunk1_5.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_6 : List PosRun := [⟨104,0,131⟩,⟨105,0,19⟩,⟨106,0,130⟩,⟨107,0,20⟩,⟨108,0,129⟩,⟨109,0,22⟩,⟨110,0,128⟩,⟨111,0,23⟩,⟨112,0,126⟩,⟨113,0,25⟩,⟨114,0,125⟩,⟨115,0,26⟩,⟨116,0,123⟩,⟨117,0,27⟩,⟨118,0,121⟩,⟨119,0,28⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_6_ok : h2Chunk1_6.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_7 : List PosRun := [⟨120,0,118⟩,⟨121,0,29⟩,⟨122,0,116⟩,⟨123,0,30⟩,⟨124,0,113⟩,⟨125,0,30⟩,⟨126,0,111⟩,⟨127,0,31⟩,⟨128,0,108⟩,⟨129,0,31⟩,⟨130,0,105⟩,⟨131,0,31⟩,⟨132,0,102⟩,⟨133,0,32⟩,⟨134,0,98⟩,⟨135,0,31⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_7_ok : h2Chunk1_7.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_8 : List PosRun := [⟨136,0,95⟩,⟨137,0,31⟩,⟨138,0,91⟩,⟨139,0,31⟩,⟨140,0,87⟩,⟨141,0,30⟩,⟨142,0,83⟩,⟨143,0,29⟩,⟨144,0,79⟩,⟨145,0,28⟩,⟨146,0,75⟩,⟨147,0,26⟩,⟨148,0,70⟩,⟨149,0,25⟩,⟨150,0,65⟩,⟨151,0,23⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_8_ok : h2Chunk1_8.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_9 : List PosRun := [⟨152,0,59⟩,⟨153,0,21⟩,⟨154,0,54⟩,⟨155,0,19⟩,⟨156,0,47⟩,⟨157,0,16⟩,⟨157,62,77⟩,⟨158,0,40⟩,⟨159,0,13⟩,⟨159,54,82⟩,⟨160,0,31⟩,⟨161,0,10⟩,⟨161,47,85⟩,⟨162,0,20⟩,⟨163,0,6⟩,⟨163,39,87⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_9_ok : h2Chunk1_9.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_10 : List PosRun := [⟨165,29,88⟩,⟨167,24,89⟩,⟨169,19,89⟩,⟨171,14,89⟩,⟨173,9,89⟩,⟨175,5,89⟩,⟨177,1,89⟩,⟨178,0,1⟩,⟨179,0,88⟩,⟨180,0,4⟩,⟨181,0,88⟩,⟨182,0,6⟩,⟨183,0,88⟩,⟨184,0,9⟩,⟨185,0,87⟩,⟨186,0,11⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_10_ok : h2Chunk1_10.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_11 : List PosRun := [⟨187,0,87⟩,⟨188,0,13⟩,⟨189,0,86⟩,⟨190,0,15⟩,⟨191,0,85⟩,⟨192,0,17⟩,⟨193,0,84⟩,⟨194,0,19⟩,⟨195,0,83⟩,⟨196,0,21⟩,⟨197,0,82⟩,⟨198,0,23⟩,⟨199,0,81⟩,⟨200,0,25⟩,⟨201,0,80⟩,⟨202,0,26⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_11_ok : h2Chunk1_11.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_12 : List PosRun := [⟨203,0,79⟩,⟨204,0,28⟩,⟨205,0,78⟩,⟨206,0,29⟩,⟨207,0,76⟩,⟨208,0,30⟩,⟨209,0,75⟩,⟨210,0,32⟩,⟨211,0,73⟩,⟨212,0,33⟩,⟨213,0,72⟩,⟨214,0,34⟩,⟨215,0,70⟩,⟨216,0,35⟩,⟨217,0,69⟩,⟨218,0,36⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_12_ok : h2Chunk1_12.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_13 : List PosRun := [⟨219,0,67⟩,⟨220,0,36⟩,⟨221,0,65⟩,⟨222,0,37⟩,⟨223,0,63⟩,⟨224,0,37⟩,⟨225,0,60⟩,⟨226,0,38⟩,⟨227,0,58⟩,⟨228,0,38⟩,⟨229,0,56⟩,⟨230,0,38⟩,⟨231,0,54⟩,⟨232,0,39⟩,⟨233,0,51⟩,⟨234,0,39⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_13_ok : h2Chunk1_13.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_14 : List PosRun := [⟨235,0,49⟩,⟨236,0,39⟩,⟨237,0,46⟩,⟨238,0,39⟩,⟨239,0,44⟩,⟨240,0,39⟩,⟨241,0,41⟩,⟨242,0,39⟩,⟨243,0,39⟩,⟨244,0,39⟩,⟨245,0,36⟩,⟨246,0,39⟩,⟨247,0,33⟩,⟨248,0,39⟩,⟨249,0,30⟩,⟨250,0,38⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_14_ok : h2Chunk1_14.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_15 : List PosRun := [⟨251,0,28⟩,⟨252,0,38⟩,⟨253,0,25⟩,⟨254,0,38⟩,⟨255,0,22⟩,⟨256,0,37⟩,⟨257,0,18⟩,⟨258,0,36⟩,⟨259,0,15⟩,⟨260,0,35⟩,⟨261,0,11⟩,⟨262,0,34⟩,⟨263,0,7⟩,⟨264,0,33⟩,⟨265,0,2⟩,⟨266,4,32⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_15_ok : h2Chunk1_15.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_16 : List PosRun := [⟨268,0,0⟩,⟨268,15,28⟩,⟨269,0,6⟩,⟨270,0,4⟩,⟨271,0,12⟩,⟨272,0,6⟩,⟨273,0,16⟩,⟨274,0,7⟩,⟨275,0,20⟩,⟨276,0,7⟩,⟨277,0,22⟩,⟨278,0,7⟩,⟨279,0,24⟩,⟨280,0,6⟩,⟨281,0,26⟩,⟨282,0,5⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_16_ok : h2Chunk1_16.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_17 : List PosRun := [⟨283,0,27⟩,⟨284,0,4⟩,⟨285,0,28⟩,⟨286,0,2⟩,⟨287,0,28⟩,⟨288,0,0⟩,⟨289,0,27⟩,⟨291,2,25⟩,⟨293,14,17⟩,⟨366,50,65⟩,⟨368,47,70⟩,⟨370,0,4⟩,⟨370,56,68⟩,⟨371,0,10⟩,⟨372,0,10⟩,⟨373,0,24⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_17_ok : h2Chunk1_17.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_18 : List PosRun := [⟨374,0,12⟩,⟨375,0,33⟩,⟨376,0,14⟩,⟨377,0,41⟩,⟨378,0,16⟩,⟨379,0,48⟩,⟨380,0,18⟩,⟨381,0,54⟩,⟨382,0,20⟩,⟨383,0,60⟩,⟨384,0,22⟩,⟨385,0,66⟩,⟨386,0,24⟩,⟨387,0,72⟩,⟨388,0,26⟩,⟨389,0,77⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_18_ok : h2Chunk1_18.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_19 : List PosRun := [⟨390,0,28⟩,⟨391,0,82⟩,⟨392,0,30⟩,⟨393,0,87⟩,⟨394,0,32⟩,⟨395,0,92⟩,⟨396,0,35⟩,⟨397,0,96⟩,⟨398,0,37⟩,⟨399,0,101⟩,⟨400,0,40⟩,⟨401,0,105⟩,⟨402,0,42⟩,⟨403,0,109⟩,⟨404,0,45⟩,⟨405,0,113⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_19_ok : h2Chunk1_19.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_20 : List PosRun := [⟨406,0,48⟩,⟨407,0,117⟩,⟨408,0,50⟩,⟨409,0,120⟩,⟨410,0,53⟩,⟨411,0,124⟩,⟨412,0,55⟩,⟨413,0,127⟩,⟨414,0,57⟩,⟨415,0,131⟩,⟨416,0,59⟩,⟨417,0,134⟩,⟨418,0,60⟩,⟨419,0,137⟩,⟨420,0,61⟩,⟨421,0,139⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_20_ok : h2Chunk1_20.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_21 : List PosRun := [⟨422,0,61⟩,⟨423,0,142⟩,⟨424,0,61⟩,⟨425,0,145⟩,⟨426,0,61⟩,⟨427,0,147⟩,⟨428,0,60⟩,⟨429,0,149⟩,⟨430,0,60⟩,⟨431,0,151⟩,⟨432,0,58⟩,⟨433,0,153⟩,⟨434,0,57⟩,⟨435,0,155⟩,⟨436,0,56⟩,⟨437,0,157⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_21_ok : h2Chunk1_21.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_22 : List PosRun := [⟨438,0,53⟩,⟨439,0,159⟩,⟨440,0,51⟩,⟨441,0,160⟩,⟨442,0,48⟩,⟨443,0,161⟩,⟨444,0,45⟩,⟨445,0,162⟩,⟨446,0,42⟩,⟨447,0,163⟩,⟨448,0,39⟩,⟨449,0,164⟩,⟨450,0,36⟩,⟨451,0,165⟩,⟨452,0,33⟩,⟨453,0,166⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_22_ok : h2Chunk1_22.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_23 : List PosRun := [⟨454,0,30⟩,⟨455,0,166⟩,⟨456,0,26⟩,⟨457,0,166⟩,⟨458,0,23⟩,⟨459,0,167⟩,⟨460,0,19⟩,⟨461,0,167⟩,⟨462,0,15⟩,⟨463,0,167⟩,⟨464,0,11⟩,⟨465,0,167⟩,⟨466,0,7⟩,⟨467,0,167⟩,⟨468,0,2⟩,⟨469,0,166⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_23_ok : h2Chunk1_23.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_24 : List PosRun := [⟨471,5,166⟩,⟨472,0,3⟩,⟨473,0,0⟩,⟨473,16,165⟩,⟨474,0,16⟩,⟨475,0,5⟩,⟨475,22,164⟩,⟨476,0,24⟩,⟨477,0,11⟩,⟨477,25,163⟩,⟨478,0,30⟩,⟨479,0,20⟩,⟨479,21,25⟩,⟨479,26,30⟩,⟨479,31,40⟩,⟨479,41,80⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_24_ok : h2Chunk1_24.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_25 : List PosRun := [⟨479,81,161⟩,⟨480,0,34⟩,⟨481,0,20⟩,⟨481,21,40⟩,⟨481,41,80⟩,⟨481,81,160⟩,⟨482,0,39⟩,⟨483,0,39⟩,⟨483,40,79⟩,⟨483,80,159⟩,⟨484,0,42⟩,⟨485,0,39⟩,⟨485,40,78⟩,⟨485,79,157⟩,⟨486,0,46⟩,⟨487,0,38⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_25_ok : h2Chunk1_25.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_26 : List PosRun := [⟨487,39,77⟩,⟨487,78,155⟩,⟨488,0,48⟩,⟨489,0,76⟩,⟨489,77,153⟩,⟨490,0,51⟩,⟨491,0,75⟩,⟨491,76,151⟩,⟨492,0,53⟩,⟨493,0,74⟩,⟨493,75,149⟩,⟨494,0,55⟩,⟨495,0,73⟩,⟨495,74,147⟩,⟨496,0,57⟩,⟨497,0,72⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_26_ok : h2Chunk1_26.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_27 : List PosRun := [⟨497,73,144⟩,⟨498,0,58⟩,⟨499,0,71⟩,⟨499,72,142⟩,⟨500,0,60⟩,⟨501,0,69⟩,⟨501,70,139⟩,⟨502,0,61⟩,⟨503,0,68⟩,⟨503,69,136⟩,⟨504,0,61⟩,⟨505,0,66⟩,⟨505,67,133⟩,⟨506,0,62⟩,⟨507,0,65⟩,⟨507,66,130⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_27_ok : h2Chunk1_27.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Chunk1_28 : List PosRun := [⟨508,0,62⟩,⟨509,0,126⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk1_28_ok : h2Chunk1_28.all (directCheckCached h2CertifiedBox1) = true := by decide +kernel
def h2Certificate1 : List PosRun := ((((h2Chunk1_0 ++ (h2Chunk1_1 ++ h2Chunk1_2)) ++ ((h2Chunk1_3 ++ h2Chunk1_4) ++ (h2Chunk1_5 ++ h2Chunk1_6))) ++ ((h2Chunk1_7 ++ (h2Chunk1_8 ++ h2Chunk1_9)) ++ ((h2Chunk1_10 ++ h2Chunk1_11) ++ (h2Chunk1_12 ++ h2Chunk1_13)))) ++ (((h2Chunk1_14 ++ (h2Chunk1_15 ++ h2Chunk1_16)) ++ ((h2Chunk1_17 ++ h2Chunk1_18) ++ (h2Chunk1_19 ++ h2Chunk1_20))) ++ (((h2Chunk1_21 ++ h2Chunk1_22) ++ (h2Chunk1_23 ++ h2Chunk1_24)) ++ ((h2Chunk1_25 ++ h2Chunk1_26) ++ (h2Chunk1_27 ++ h2Chunk1_28)))))

set_option maxHeartbeats 0 in
theorem h2Structure1 : (structurallyValid 0 h2Certificate1 && decide (25992 ≤ runCount h2Certificate1)) = true := by
  decide +kernel
theorem h2Verified1 : directVerify h2CertifiedBox1 h2Certificate1 = true := by
  have hc : h2Certificate1.all (directCheckCached h2CertifiedBox1) = true := by
    simp only [h2Certificate1,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h2Chunk1_0_ok,⟨h2Chunk1_1_ok,h2Chunk1_2_ok⟩⟩,⟨⟨h2Chunk1_3_ok,h2Chunk1_4_ok⟩,⟨h2Chunk1_5_ok,h2Chunk1_6_ok⟩⟩⟩,⟨⟨h2Chunk1_7_ok,⟨h2Chunk1_8_ok,h2Chunk1_9_ok⟩⟩,⟨⟨h2Chunk1_10_ok,h2Chunk1_11_ok⟩,⟨h2Chunk1_12_ok,h2Chunk1_13_ok⟩⟩⟩⟩,⟨⟨⟨h2Chunk1_14_ok,⟨h2Chunk1_15_ok,h2Chunk1_16_ok⟩⟩,⟨⟨h2Chunk1_17_ok,h2Chunk1_18_ok⟩,⟨h2Chunk1_19_ok,h2Chunk1_20_ok⟩⟩⟩,⟨⟨⟨h2Chunk1_21_ok,h2Chunk1_22_ok⟩,⟨h2Chunk1_23_ok,h2Chunk1_24_ok⟩⟩,⟨⟨h2Chunk1_25_ok,h2Chunk1_26_ok⟩,⟨h2Chunk1_27_ok,h2Chunk1_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h2Structure1,Bool.true_and]
  have he : directCheckCached h2CertifiedBox1 = directCheck h2CertifiedBox1 := funext (directCheckCached_eq h2CertifiedBox1)
  exact (congrArg (fun f => h2Certificate1.all f = true) he).mp hc
def h2CertifiedBox2 : H4Box := h2Box 2 1 4 0 0 2
def h2Chunk2_0 : List PosRun := [⟨0,0,129⟩,⟨1,0,66⟩,⟨2,0,125⟩,⟨3,0,65⟩,⟨4,0,60⟩,⟨4,61,121⟩,⟨5,0,64⟩,⟨6,0,58⟩,⟨6,59,117⟩,⟨7,0,63⟩,⟨8,0,56⟩,⟨8,57,113⟩,⟨9,0,62⟩,⟨10,0,109⟩,⟨11,0,61⟩,⟨12,0,101⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_0_ok : h2Chunk2_0.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_1 : List PosRun := [⟨13,0,59⟩,⟨14,0,91⟩,⟨15,0,57⟩,⟨16,0,82⟩,⟨17,0,54⟩,⟨18,0,75⟩,⟨19,0,52⟩,⟨20,0,70⟩,⟨21,0,50⟩,⟨22,0,65⟩,⟨23,0,47⟩,⟨24,0,62⟩,⟨25,0,45⟩,⟨26,0,58⟩,⟨27,0,43⟩,⟨28,0,56⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_1_ok : h2Chunk2_1.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_2 : List PosRun := [⟨29,0,41⟩,⟨30,0,53⟩,⟨31,0,40⟩,⟨32,0,50⟩,⟨33,0,38⟩,⟨34,0,48⟩,⟨35,0,36⟩,⟨36,0,45⟩,⟨37,0,35⟩,⟨38,0,43⟩,⟨39,0,34⟩,⟨40,0,40⟩,⟨41,0,32⟩,⟨42,0,38⟩,⟨43,0,31⟩,⟨44,0,35⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_2_ok : h2Chunk2_2.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_3 : List PosRun := [⟨45,0,29⟩,⟨46,0,32⟩,⟨47,0,28⟩,⟨48,0,29⟩,⟨49,0,26⟩,⟨50,0,27⟩,⟨51,0,25⟩,⟨52,0,24⟩,⟨53,0,23⟩,⟨54,0,21⟩,⟨55,0,21⟩,⟨56,0,17⟩,⟨57,0,19⟩,⟨58,0,13⟩,⟨58,74,101⟩,⟨59,0,16⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_3_ok : h2Chunk2_3.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_4 : List PosRun := [⟨60,0,8⟩,⟨60,61,109⟩,⟨61,0,11⟩,⟨62,50,115⟩,⟨64,42,119⟩,⟨66,36,122⟩,⟨68,32,124⟩,⟨70,27,126⟩,⟨72,23,128⟩,⟨74,18,130⟩,⟨76,14,132⟩,⟨78,10,133⟩,⟨80,5,134⟩,⟨82,1,135⟩,⟨84,0,136⟩,⟨85,0,0⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_4_ok : h2Chunk2_4.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_5 : List PosRun := [⟨86,0,137⟩,⟨87,0,2⟩,⟨88,0,137⟩,⟨89,0,4⟩,⟨90,0,138⟩,⟨91,0,5⟩,⟨92,0,138⟩,⟨93,0,7⟩,⟨94,0,138⟩,⟨95,0,8⟩,⟨96,0,138⟩,⟨97,0,10⟩,⟨98,0,137⟩,⟨99,0,12⟩,⟨100,0,137⟩,⟨101,0,13⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_5_ok : h2Chunk2_5.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_6 : List PosRun := [⟨102,0,136⟩,⟨103,0,15⟩,⟨104,0,136⟩,⟨105,0,16⟩,⟨106,0,135⟩,⟨107,0,17⟩,⟨108,0,134⟩,⟨109,0,19⟩,⟨110,0,132⟩,⟨111,0,20⟩,⟨112,0,131⟩,⟨113,0,22⟩,⟨114,0,129⟩,⟨115,0,23⟩,⟨116,0,127⟩,⟨117,0,24⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_6_ok : h2Chunk2_6.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_7 : List PosRun := [⟨118,0,125⟩,⟨119,0,25⟩,⟨120,0,122⟩,⟨121,0,26⟩,⟨122,0,120⟩,⟨123,0,27⟩,⟨124,0,117⟩,⟨125,0,27⟩,⟨126,0,115⟩,⟨127,0,28⟩,⟨128,0,112⟩,⟨129,0,28⟩,⟨130,0,108⟩,⟨131,0,28⟩,⟨132,0,105⟩,⟨133,0,28⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_7_ok : h2Chunk2_7.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_8 : List PosRun := [⟨134,0,102⟩,⟨135,0,28⟩,⟨136,0,98⟩,⟨137,0,28⟩,⟨138,0,94⟩,⟨139,0,28⟩,⟨140,0,90⟩,⟨141,0,27⟩,⟨142,0,86⟩,⟨143,0,26⟩,⟨144,0,82⟩,⟨145,0,25⟩,⟨146,0,77⟩,⟨147,0,24⟩,⟨148,0,73⟩,⟨149,0,23⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_8_ok : h2Chunk2_8.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_9 : List PosRun := [⟨150,0,67⟩,⟨151,0,21⟩,⟨152,0,62⟩,⟨153,0,20⟩,⟨154,0,56⟩,⟨155,0,18⟩,⟨156,0,49⟩,⟨157,0,15⟩,⟨158,0,42⟩,⟨159,0,13⟩,⟨160,0,33⟩,⟨161,0,10⟩,⟨161,66,68⟩,⟨162,0,22⟩,⟨163,0,6⟩,⟨163,51,77⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_9_ok : h2Chunk2_9.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_10 : List PosRun := [⟨165,41,81⟩,⟨167,35,82⟩,⟨169,30,82⟩,⟨171,24,83⟩,⟨173,19,83⟩,⟨175,14,84⟩,⟨177,9,84⟩,⟨179,5,84⟩,⟨181,2,84⟩,⟨182,0,0⟩,⟨183,0,84⟩,⟨184,0,3⟩,⟨185,0,84⟩,⟨186,0,5⟩,⟨187,0,83⟩,⟨188,0,8⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_10_ok : h2Chunk2_10.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_11 : List PosRun := [⟨189,0,83⟩,⟨190,0,10⟩,⟨191,0,82⟩,⟨192,0,12⟩,⟨193,0,81⟩,⟨194,0,14⟩,⟨195,0,81⟩,⟨196,0,16⟩,⟨197,0,80⟩,⟨198,0,17⟩,⟨199,0,79⟩,⟨200,0,19⟩,⟨201,0,78⟩,⟨202,0,21⟩,⟨203,0,76⟩,⟨204,0,22⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_11_ok : h2Chunk2_11.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_12 : List PosRun := [⟨205,0,75⟩,⟨206,0,24⟩,⟨207,0,74⟩,⟨208,0,25⟩,⟨209,0,73⟩,⟨210,0,26⟩,⟨211,0,71⟩,⟨212,0,28⟩,⟨213,0,70⟩,⟨214,0,29⟩,⟨215,0,68⟩,⟨216,0,30⟩,⟨217,0,66⟩,⟨218,0,30⟩,⟨219,0,64⟩,⟨220,0,31⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_12_ok : h2Chunk2_12.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_13 : List PosRun := [⟨221,0,62⟩,⟨222,0,31⟩,⟨223,0,60⟩,⟨224,0,32⟩,⟨225,0,58⟩,⟨226,0,32⟩,⟨227,0,56⟩,⟨228,0,33⟩,⟨229,0,54⟩,⟨230,0,33⟩,⟨231,0,51⟩,⟨232,0,33⟩,⟨233,0,49⟩,⟨234,0,33⟩,⟨235,0,47⟩,⟨236,0,33⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_13_ok : h2Chunk2_13.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_14 : List PosRun := [⟨237,0,44⟩,⟨238,0,33⟩,⟨239,0,42⟩,⟨240,0,33⟩,⟨241,0,39⟩,⟨242,0,33⟩,⟨243,0,37⟩,⟨244,0,33⟩,⟨245,0,34⟩,⟨246,0,33⟩,⟨247,0,31⟩,⟨248,0,33⟩,⟨249,0,28⟩,⟨250,0,32⟩,⟨251,0,26⟩,⟨252,0,32⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_14_ok : h2Chunk2_14.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_15 : List PosRun := [⟨253,0,23⟩,⟨254,0,32⟩,⟨255,0,20⟩,⟨256,0,32⟩,⟨257,0,16⟩,⟨258,0,31⟩,⟨259,0,13⟩,⟨260,0,30⟩,⟨261,0,9⟩,⟨262,0,29⟩,⟨263,0,5⟩,⟨264,0,28⟩,⟨265,0,0⟩,⟨266,9,28⟩,⟨269,0,2⟩,⟨270,0,1⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_15_ok : h2Chunk2_15.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_16 : List PosRun := [⟨271,0,10⟩,⟨272,0,3⟩,⟨273,0,15⟩,⟨274,0,4⟩,⟨275,0,19⟩,⟨276,0,5⟩,⟨277,0,22⟩,⟨278,0,5⟩,⟨279,0,24⟩,⟨280,0,5⟩,⟨281,0,26⟩,⟨282,0,4⟩,⟨283,0,27⟩,⟨284,0,3⟩,⟨285,0,28⟩,⟨286,0,1⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_16_ok : h2Chunk2_16.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_17 : List PosRun := [⟨287,0,28⟩,⟨288,0,0⟩,⟨289,0,27⟩,⟨291,4,24⟩,⟨372,0,8⟩,⟨373,0,21⟩,⟨374,0,12⟩,⟨375,0,32⟩,⟨376,0,15⟩,⟨377,0,40⟩,⟨378,0,17⟩,⟨379,0,47⟩,⟨380,0,19⟩,⟨381,0,54⟩,⟨382,0,20⟩,⟨383,0,60⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_17_ok : h2Chunk2_17.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_18 : List PosRun := [⟨384,0,22⟩,⟨385,0,66⟩,⟨386,0,23⟩,⟨387,0,72⟩,⟨388,0,25⟩,⟨389,0,78⟩,⟨390,0,27⟩,⟨391,0,83⟩,⟨392,0,29⟩,⟨393,0,88⟩,⟨394,0,30⟩,⟨395,0,93⟩,⟨396,0,32⟩,⟨397,0,98⟩,⟨398,0,34⟩,⟨399,0,102⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_18_ok : h2Chunk2_18.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_19 : List PosRun := [⟨400,0,37⟩,⟨401,0,107⟩,⟨402,0,39⟩,⟨403,0,111⟩,⟨404,0,41⟩,⟨405,0,115⟩,⟨406,0,43⟩,⟨407,0,119⟩,⟨408,0,46⟩,⟨409,0,123⟩,⟨410,0,48⟩,⟨411,0,127⟩,⟨412,0,51⟩,⟨413,0,131⟩,⟨414,0,53⟩,⟨415,0,134⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_19_ok : h2Chunk2_19.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_20 : List PosRun := [⟨416,0,55⟩,⟨417,0,137⟩,⟨418,0,57⟩,⟨419,0,140⟩,⟨420,0,59⟩,⟨421,0,143⟩,⟨422,0,59⟩,⟨423,0,146⟩,⟨424,0,60⟩,⟨425,0,149⟩,⟨426,0,60⟩,⟨427,0,151⟩,⟨428,0,59⟩,⟨429,0,153⟩,⟨430,0,59⟩,⟨431,0,156⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_20_ok : h2Chunk2_20.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_21 : List PosRun := [⟨432,0,58⟩,⟨433,0,158⟩,⟨434,0,56⟩,⟨435,0,160⟩,⟨436,0,55⟩,⟨437,0,162⟩,⟨438,0,53⟩,⟨439,0,163⟩,⟨440,0,50⟩,⟨441,0,165⟩,⟨442,0,47⟩,⟨443,0,166⟩,⟨444,0,45⟩,⟨445,0,167⟩,⟨446,0,42⟩,⟨447,0,168⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_21_ok : h2Chunk2_21.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_22 : List PosRun := [⟨448,0,38⟩,⟨449,0,169⟩,⟨450,0,35⟩,⟨451,0,170⟩,⟨452,0,32⟩,⟨453,0,171⟩,⟨454,0,28⟩,⟨455,0,171⟩,⟨456,0,25⟩,⟨457,0,172⟩,⟨458,0,21⟩,⟨459,0,172⟩,⟨460,0,17⟩,⟨461,0,172⟩,⟨462,0,13⟩,⟨463,0,172⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_22_ok : h2Chunk2_22.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_23 : List PosRun := [⟨464,0,9⟩,⟨465,0,172⟩,⟨466,0,5⟩,⟨467,0,172⟩,⟨468,0,0⟩,⟨469,0,172⟩,⟨471,8,171⟩,⟨473,18,170⟩,⟨474,0,12⟩,⟨475,0,2⟩,⟨475,25,170⟩,⟨476,0,21⟩,⟨477,0,8⟩,⟨477,29,168⟩,⟨478,0,28⟩,⟨479,0,13⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_23_ok : h2Chunk2_23.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_24 : List PosRun := [⟨479,31,167⟩,⟨480,0,33⟩,⟨481,0,21⟩,⟨481,31,166⟩,⟨482,0,37⟩,⟨483,0,20⟩,⟨483,21,41⟩,⟨483,42,82⟩,⟨483,83,165⟩,⟨484,0,41⟩,⟨485,0,40⟩,⟨485,41,81⟩,⟨485,82,163⟩,⟨486,0,45⟩,⟨487,0,40⟩,⟨487,41,80⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_24_ok : h2Chunk2_24.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_25 : List PosRun := [⟨487,81,161⟩,⟨488,0,48⟩,⟨489,0,40⟩,⟨489,41,80⟩,⟨489,81,160⟩,⟨490,0,51⟩,⟨491,0,79⟩,⟨491,80,158⟩,⟨492,0,53⟩,⟨493,0,78⟩,⟨493,79,156⟩,⟨494,0,56⟩,⟨495,0,76⟩,⟨495,77,153⟩,⟨496,0,57⟩,⟨497,0,75⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_25_ok : h2Chunk2_25.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_26 : List PosRun := [⟨497,76,151⟩,⟨498,0,59⟩,⟨499,0,74⟩,⟨499,75,149⟩,⟨500,0,61⟩,⟨501,0,73⟩,⟨501,74,146⟩,⟨502,0,62⟩,⟨503,0,72⟩,⟨503,73,144⟩,⟨504,0,63⟩,⟨505,0,70⟩,⟨505,71,141⟩,⟨506,0,64⟩,⟨507,0,69⟩,⟨507,70,138⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_26_ok : h2Chunk2_26.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Chunk2_27 : List PosRun := [⟨508,0,65⟩,⟨509,0,67⟩,⟨509,68,135⟩,⟨510,0,66⟩,⟨511,0,132⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk2_27_ok : h2Chunk2_27.all (directCheckCached h2CertifiedBox2) = true := by decide +kernel
def h2Certificate2 : List PosRun := ((((h2Chunk2_0 ++ (h2Chunk2_1 ++ h2Chunk2_2)) ++ ((h2Chunk2_3 ++ h2Chunk2_4) ++ (h2Chunk2_5 ++ h2Chunk2_6))) ++ ((h2Chunk2_7 ++ (h2Chunk2_8 ++ h2Chunk2_9)) ++ ((h2Chunk2_10 ++ h2Chunk2_11) ++ (h2Chunk2_12 ++ h2Chunk2_13)))) ++ (((h2Chunk2_14 ++ (h2Chunk2_15 ++ h2Chunk2_16)) ++ ((h2Chunk2_17 ++ h2Chunk2_18) ++ (h2Chunk2_19 ++ h2Chunk2_20))) ++ ((h2Chunk2_21 ++ (h2Chunk2_22 ++ h2Chunk2_23)) ++ ((h2Chunk2_24 ++ h2Chunk2_25) ++ (h2Chunk2_26 ++ h2Chunk2_27)))))

set_option maxHeartbeats 0 in
theorem h2Structure2 : (structurallyValid 0 h2Certificate2 && decide (25992 ≤ runCount h2Certificate2)) = true := by
  decide +kernel
theorem h2Verified2 : directVerify h2CertifiedBox2 h2Certificate2 = true := by
  have hc : h2Certificate2.all (directCheckCached h2CertifiedBox2) = true := by
    simp only [h2Certificate2,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h2Chunk2_0_ok,⟨h2Chunk2_1_ok,h2Chunk2_2_ok⟩⟩,⟨⟨h2Chunk2_3_ok,h2Chunk2_4_ok⟩,⟨h2Chunk2_5_ok,h2Chunk2_6_ok⟩⟩⟩,⟨⟨h2Chunk2_7_ok,⟨h2Chunk2_8_ok,h2Chunk2_9_ok⟩⟩,⟨⟨h2Chunk2_10_ok,h2Chunk2_11_ok⟩,⟨h2Chunk2_12_ok,h2Chunk2_13_ok⟩⟩⟩⟩,⟨⟨⟨h2Chunk2_14_ok,⟨h2Chunk2_15_ok,h2Chunk2_16_ok⟩⟩,⟨⟨h2Chunk2_17_ok,h2Chunk2_18_ok⟩,⟨h2Chunk2_19_ok,h2Chunk2_20_ok⟩⟩⟩,⟨⟨h2Chunk2_21_ok,⟨h2Chunk2_22_ok,h2Chunk2_23_ok⟩⟩,⟨⟨h2Chunk2_24_ok,h2Chunk2_25_ok⟩,⟨h2Chunk2_26_ok,h2Chunk2_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h2Structure2,Bool.true_and]
  have he : directCheckCached h2CertifiedBox2 = directCheck h2CertifiedBox2 := funext (directCheckCached_eq h2CertifiedBox2)
  exact (congrArg (fun f => h2Certificate2.all f = true) he).mp hc
def h2CertifiedBox3 : H4Box := h2Box 2 1 4 0 0 3
def h2Chunk3_0 : List PosRun := [⟨0,0,65⟩,⟨0,66,131⟩,⟨1,0,66⟩,⟨2,0,63⟩,⟨2,64,127⟩,⟨3,0,65⟩,⟨4,0,61⟩,⟨4,62,123⟩,⟨5,0,64⟩,⟨6,0,59⟩,⟨6,60,119⟩,⟨7,0,63⟩,⟨8,0,57⟩,⟨8,58,115⟩,⟨9,0,62⟩,⟨10,0,55⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_0_ok : h2Chunk3_0.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_1 : List PosRun := [⟨10,56,110⟩,⟨11,0,61⟩,⟨12,0,102⟩,⟨13,0,60⟩,⟨14,0,91⟩,⟨15,0,58⟩,⟨16,0,82⟩,⟨17,0,56⟩,⟨18,0,76⟩,⟨19,0,54⟩,⟨20,0,71⟩,⟨21,0,51⟩,⟨22,0,67⟩,⟨23,0,49⟩,⟨24,0,63⟩,⟨25,0,47⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_1_ok : h2Chunk3_1.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_2 : List PosRun := [⟨26,0,60⟩,⟨27,0,45⟩,⟨28,0,57⟩,⟨29,0,43⟩,⟨30,0,54⟩,⟨31,0,42⟩,⟨32,0,52⟩,⟨33,0,40⟩,⟨34,0,49⟩,⟨35,0,38⟩,⟨36,0,47⟩,⟨37,0,37⟩,⟨38,0,44⟩,⟨39,0,36⟩,⟨40,0,42⟩,⟨41,0,34⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_2_ok : h2Chunk3_2.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_3 : List PosRun := [⟨42,0,39⟩,⟨43,0,33⟩,⟨44,0,37⟩,⟨45,0,31⟩,⟨46,0,34⟩,⟨47,0,29⟩,⟨48,0,31⟩,⟨49,0,28⟩,⟨50,0,28⟩,⟨51,0,26⟩,⟨52,0,25⟩,⟨53,0,24⟩,⟨54,0,22⟩,⟨55,0,22⟩,⟨56,0,18⟩,⟨57,0,20⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_3_ok : h2Chunk3_3.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_4 : List PosRun := [⟨58,0,14⟩,⟨58,74,106⟩,⟨59,0,16⟩,⟨60,0,9⟩,⟨60,61,113⟩,⟨61,0,11⟩,⟨62,51,118⟩,⟨64,43,122⟩,⟨66,38,125⟩,⟨68,33,128⟩,⟨70,28,130⟩,⟨72,24,132⟩,⟨74,19,133⟩,⟨76,15,135⟩,⟨78,11,136⟩,⟨80,6,137⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_4_ok : h2Chunk3_4.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_5 : List PosRun := [⟨82,2,138⟩,⟨84,0,139⟩,⟨85,0,0⟩,⟨86,0,140⟩,⟨87,0,2⟩,⟨88,0,140⟩,⟨89,0,3⟩,⟨90,0,141⟩,⟨91,0,5⟩,⟨92,0,141⟩,⟨93,0,6⟩,⟨94,0,141⟩,⟨95,0,8⟩,⟨96,0,141⟩,⟨97,0,9⟩,⟨98,0,140⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_5_ok : h2Chunk3_5.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_6 : List PosRun := [⟨99,0,11⟩,⟨100,0,140⟩,⟨101,0,12⟩,⟨102,0,139⟩,⟨103,0,14⟩,⟨104,0,138⟩,⟨105,0,15⟩,⟨106,0,137⟩,⟨107,0,17⟩,⟨108,0,136⟩,⟨109,0,18⟩,⟨110,0,135⟩,⟨111,0,19⟩,⟨112,0,133⟩,⟨113,0,21⟩,⟨114,0,132⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_6_ok : h2Chunk3_6.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_7 : List PosRun := [⟨115,0,22⟩,⟨116,0,129⟩,⟨117,0,23⟩,⟨118,0,127⟩,⟨119,0,24⟩,⟨120,0,125⟩,⟨121,0,24⟩,⟨122,0,122⟩,⟨123,0,25⟩,⟨124,0,120⟩,⟨125,0,26⟩,⟨126,0,117⟩,⟨127,0,26⟩,⟨128,0,114⟩,⟨129,0,27⟩,⟨130,0,111⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_7_ok : h2Chunk3_7.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_8 : List PosRun := [⟨131,0,27⟩,⟨132,0,107⟩,⟨133,0,27⟩,⟨134,0,104⟩,⟨135,0,27⟩,⟨136,0,100⟩,⟨137,0,27⟩,⟨138,0,96⟩,⟨139,0,27⟩,⟨140,0,92⟩,⟨141,0,26⟩,⟨142,0,88⟩,⟨143,0,26⟩,⟨144,0,84⟩,⟨145,0,25⟩,⟨146,0,79⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_8_ok : h2Chunk3_8.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_9 : List PosRun := [⟨147,0,24⟩,⟨148,0,74⟩,⟨149,0,23⟩,⟨150,0,69⟩,⟨151,0,21⟩,⟨152,0,63⟩,⟨153,0,20⟩,⟨154,0,57⟩,⟨155,0,18⟩,⟨156,0,50⟩,⟨157,0,16⟩,⟨158,0,43⟩,⟨159,0,14⟩,⟨160,0,34⟩,⟨161,0,11⟩,⟨162,0,22⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_9_ok : h2Chunk3_9.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_10 : List PosRun := [⟨163,0,7⟩,⟨163,61,67⟩,⟨165,47,75⟩,⟨167,39,77⟩,⟨169,35,77⟩,⟨171,29,78⟩,⟨173,24,79⟩,⟨175,19,79⟩,⟨177,14,80⟩,⟨179,10,80⟩,⟨181,7,80⟩,⟨183,3,80⟩,⟨185,0,80⟩,⟨186,0,1⟩,⟨187,0,80⟩,⟨188,0,3⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_10_ok : h2Chunk3_10.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_11 : List PosRun := [⟨189,0,79⟩,⟨190,0,6⟩,⟨191,0,79⟩,⟨192,0,8⟩,⟨193,0,78⟩,⟨194,0,9⟩,⟨195,0,77⟩,⟨196,0,11⟩,⟨197,0,76⟩,⟨198,0,13⟩,⟨199,0,75⟩,⟨200,0,15⟩,⟨201,0,74⟩,⟨202,0,16⟩,⟨203,0,73⟩,⟨204,0,18⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_11_ok : h2Chunk3_11.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_12 : List PosRun := [⟨205,0,72⟩,⟨206,0,19⟩,⟨207,0,71⟩,⟨208,0,21⟩,⟨209,0,70⟩,⟨210,0,22⟩,⟨211,0,68⟩,⟨212,0,23⟩,⟨213,0,67⟩,⟨214,0,24⟩,⟨215,0,65⟩,⟨216,0,25⟩,⟨217,0,64⟩,⟨218,0,26⟩,⟨219,0,62⟩,⟨220,0,27⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_12_ok : h2Chunk3_12.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_13 : List PosRun := [⟨221,0,60⟩,⟨222,0,27⟩,⟨223,0,58⟩,⟨224,0,28⟩,⟨225,0,56⟩,⟨226,0,28⟩,⟨227,0,54⟩,⟨228,0,28⟩,⟨229,0,52⟩,⟨230,0,29⟩,⟨231,0,49⟩,⟨232,0,29⟩,⟨233,0,47⟩,⟨234,0,29⟩,⟨235,0,45⟩,⟨236,0,29⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_13_ok : h2Chunk3_13.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_14 : List PosRun := [⟨237,0,42⟩,⟨238,0,29⟩,⟨239,0,40⟩,⟨240,0,29⟩,⟨241,0,38⟩,⟨242,0,29⟩,⟨243,0,35⟩,⟨244,0,29⟩,⟨245,0,33⟩,⟨246,0,29⟩,⟨247,0,30⟩,⟨248,0,29⟩,⟨249,0,27⟩,⟨250,0,29⟩,⟨251,0,24⟩,⟨252,0,29⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_14_ok : h2Chunk3_14.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_15 : List PosRun := [⟨253,0,22⟩,⟨254,0,29⟩,⟨255,0,19⟩,⟨256,0,29⟩,⟨257,0,16⟩,⟨258,0,28⟩,⟨259,0,12⟩,⟨260,0,27⟩,⟨261,0,8⟩,⟨262,0,26⟩,⟨263,0,4⟩,⟨264,0,26⟩,⟨265,0,0⟩,⟨266,10,25⟩,⟨269,0,2⟩,⟨270,0,1⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_15_ok : h2Chunk3_15.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_16 : List PosRun := [⟨271,0,10⟩,⟨272,0,3⟩,⟨273,0,15⟩,⟨274,0,4⟩,⟨275,0,19⟩,⟨276,0,5⟩,⟨277,0,22⟩,⟨278,0,5⟩,⟨279,0,25⟩,⟨280,0,4⟩,⟨281,0,26⟩,⟨282,0,4⟩,⟨283,0,28⟩,⟨284,0,2⟩,⟨285,0,28⟩,⟨286,0,1⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_16_ok : h2Chunk3_16.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_17 : List PosRun := [⟨287,0,28⟩,⟨289,0,27⟩,⟨291,6,24⟩,⟨372,0,9⟩,⟨373,0,22⟩,⟨374,0,14⟩,⟨375,0,32⟩,⟨376,0,16⟩,⟨377,0,41⟩,⟨378,0,18⟩,⟨379,0,48⟩,⟨380,0,20⟩,⟨381,0,55⟩,⟨382,0,21⟩,⟨383,0,62⟩,⟨384,0,23⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_17_ok : h2Chunk3_17.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_18 : List PosRun := [⟨385,0,68⟩,⟨386,0,24⟩,⟨387,0,74⟩,⟨388,0,26⟩,⟨389,0,79⟩,⟨390,0,27⟩,⟨391,0,85⟩,⟨392,0,29⟩,⟨393,0,90⟩,⟨394,0,30⟩,⟨395,0,95⟩,⟨396,0,32⟩,⟨397,0,100⟩,⟨398,0,34⟩,⟨399,0,104⟩,⟨400,0,36⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_18_ok : h2Chunk3_18.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_19 : List PosRun := [⟨401,0,109⟩,⟨402,0,38⟩,⟨403,0,113⟩,⟨404,0,40⟩,⟨405,0,118⟩,⟨406,0,42⟩,⟨407,0,122⟩,⟨408,0,44⟩,⟨409,0,126⟩,⟨410,0,46⟩,⟨411,0,129⟩,⟨412,0,48⟩,⟨413,0,133⟩,⟨414,0,50⟩,⟨415,0,136⟩,⟨416,0,52⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_19_ok : h2Chunk3_19.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_20 : List PosRun := [⟨417,0,140⟩,⟨418,0,54⟩,⟨419,0,143⟩,⟨420,0,56⟩,⟨421,0,146⟩,⟨422,0,57⟩,⟨423,0,149⟩,⟨424,0,57⟩,⟨425,0,151⟩,⟨426,0,57⟩,⟨427,0,154⟩,⟨428,0,57⟩,⟨429,0,156⟩,⟨430,0,56⟩,⟨431,0,158⟩,⟨432,0,56⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_20_ok : h2Chunk3_20.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_21 : List PosRun := [⟨433,0,160⟩,⟨434,0,55⟩,⟨435,0,162⟩,⟨436,0,53⟩,⟨437,0,164⟩,⟨438,0,51⟩,⟨439,0,166⟩,⟨440,0,49⟩,⟨441,0,167⟩,⟨442,0,46⟩,⟨443,0,169⟩,⟨444,0,43⟩,⟨445,0,170⟩,⟨446,0,40⟩,⟨447,0,171⟩,⟨448,0,37⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_21_ok : h2Chunk3_21.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_22 : List PosRun := [⟨449,0,172⟩,⟨450,0,34⟩,⟨451,0,173⟩,⟨452,0,31⟩,⟨453,0,174⟩,⟨454,0,27⟩,⟨455,0,174⟩,⟨456,0,24⟩,⟨457,0,174⟩,⟨458,0,20⟩,⟨459,0,175⟩,⟨460,0,16⟩,⟨461,0,175⟩,⟨462,0,13⟩,⟨463,0,175⟩,⟨464,0,8⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_22_ok : h2Chunk3_22.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_23 : List PosRun := [⟨465,0,175⟩,⟨466,0,4⟩,⟨467,0,175⟩,⟨468,0,0⟩,⟨469,0,174⟩,⟨471,8,174⟩,⟨473,18,173⟩,⟨474,0,13⟩,⟨475,0,2⟩,⟨475,26,172⟩,⟨476,0,21⟩,⟨477,0,8⟩,⟨477,30,171⟩,⟨478,0,28⟩,⟨479,0,13⟩,⟨479,33,170⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_23_ok : h2Chunk3_23.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_24 : List PosRun := [⟨480,0,33⟩,⟨481,0,20⟩,⟨481,34,169⟩,⟨482,0,38⟩,⟨483,0,20⟩,⟨483,21,31⟩,⟨483,32,41⟩,⟨483,42,83⟩,⟨483,84,167⟩,⟨484,0,42⟩,⟨485,0,41⟩,⟨485,42,83⟩,⟨485,84,166⟩,⟨486,0,45⟩,⟨487,0,41⟩,⟨487,42,82⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_24_ok : h2Chunk3_24.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_25 : List PosRun := [⟨487,83,164⟩,⟨488,0,48⟩,⟨489,0,40⟩,⟨489,41,81⟩,⟨489,82,162⟩,⟨490,0,51⟩,⟨491,0,40⟩,⟨491,41,80⟩,⟨491,81,160⟩,⟨492,0,53⟩,⟨493,0,79⟩,⟨493,80,158⟩,⟨494,0,56⟩,⟨495,0,78⟩,⟨495,79,156⟩,⟨496,0,57⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_25_ok : h2Chunk3_25.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_26 : List PosRun := [⟨497,0,77⟩,⟨497,78,154⟩,⟨498,0,59⟩,⟨499,0,75⟩,⟨499,76,151⟩,⟨500,0,61⟩,⟨501,0,74⟩,⟨501,75,149⟩,⟨502,0,62⟩,⟨503,0,73⟩,⟨503,74,146⟩,⟨504,0,63⟩,⟨505,0,71⟩,⟨505,72,143⟩,⟨506,0,64⟩,⟨507,0,70⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_26_ok : h2Chunk3_26.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Chunk3_27 : List PosRun := [⟨507,71,140⟩,⟨508,0,65⟩,⟨509,0,68⟩,⟨509,69,137⟩,⟨510,0,65⟩,⟨511,0,67⟩,⟨511,68,134⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk3_27_ok : h2Chunk3_27.all (directCheckCached h2CertifiedBox3) = true := by decide +kernel
def h2Certificate3 : List PosRun := ((((h2Chunk3_0 ++ (h2Chunk3_1 ++ h2Chunk3_2)) ++ ((h2Chunk3_3 ++ h2Chunk3_4) ++ (h2Chunk3_5 ++ h2Chunk3_6))) ++ ((h2Chunk3_7 ++ (h2Chunk3_8 ++ h2Chunk3_9)) ++ ((h2Chunk3_10 ++ h2Chunk3_11) ++ (h2Chunk3_12 ++ h2Chunk3_13)))) ++ (((h2Chunk3_14 ++ (h2Chunk3_15 ++ h2Chunk3_16)) ++ ((h2Chunk3_17 ++ h2Chunk3_18) ++ (h2Chunk3_19 ++ h2Chunk3_20))) ++ ((h2Chunk3_21 ++ (h2Chunk3_22 ++ h2Chunk3_23)) ++ ((h2Chunk3_24 ++ h2Chunk3_25) ++ (h2Chunk3_26 ++ h2Chunk3_27)))))

set_option maxHeartbeats 0 in
theorem h2Structure3 : (structurallyValid 0 h2Certificate3 && decide (25992 ≤ runCount h2Certificate3)) = true := by
  decide +kernel
theorem h2Verified3 : directVerify h2CertifiedBox3 h2Certificate3 = true := by
  have hc : h2Certificate3.all (directCheckCached h2CertifiedBox3) = true := by
    simp only [h2Certificate3,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h2Chunk3_0_ok,⟨h2Chunk3_1_ok,h2Chunk3_2_ok⟩⟩,⟨⟨h2Chunk3_3_ok,h2Chunk3_4_ok⟩,⟨h2Chunk3_5_ok,h2Chunk3_6_ok⟩⟩⟩,⟨⟨h2Chunk3_7_ok,⟨h2Chunk3_8_ok,h2Chunk3_9_ok⟩⟩,⟨⟨h2Chunk3_10_ok,h2Chunk3_11_ok⟩,⟨h2Chunk3_12_ok,h2Chunk3_13_ok⟩⟩⟩⟩,⟨⟨⟨h2Chunk3_14_ok,⟨h2Chunk3_15_ok,h2Chunk3_16_ok⟩⟩,⟨⟨h2Chunk3_17_ok,h2Chunk3_18_ok⟩,⟨h2Chunk3_19_ok,h2Chunk3_20_ok⟩⟩⟩,⟨⟨h2Chunk3_21_ok,⟨h2Chunk3_22_ok,h2Chunk3_23_ok⟩⟩,⟨⟨h2Chunk3_24_ok,h2Chunk3_25_ok⟩,⟨h2Chunk3_26_ok,h2Chunk3_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h2Structure3,Bool.true_and]
  have he : directCheckCached h2CertifiedBox3 = directCheck h2CertifiedBox3 := funext (directCheckCached_eq h2CertifiedBox3)
  exact (congrArg (fun f => h2Certificate3.all f = true) he).mp hc
def h2CertifiedBox4 : H4Box := h2Box 4 1 2 2 0 0
def h2Chunk4_0 : List PosRun := [⟨0,0,58⟩,⟨0,59,116⟩,⟨1,0,61⟩,⟨2,0,55⟩,⟨2,56,111⟩,⟨3,0,60⟩,⟨4,0,105⟩,⟨5,0,59⟩,⟨6,0,98⟩,⟨7,0,57⟩,⟨8,0,90⟩,⟨9,0,55⟩,⟨10,0,81⟩,⟨11,0,53⟩,⟨12,0,72⟩,⟨13,0,51⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_0_ok : h2Chunk4_0.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_1 : List PosRun := [⟨14,0,67⟩,⟨15,0,48⟩,⟨16,0,63⟩,⟨17,0,46⟩,⟨18,0,59⟩,⟨19,0,44⟩,⟨20,0,56⟩,⟨21,0,42⟩,⟨22,0,53⟩,⟨23,0,40⟩,⟨24,0,51⟩,⟨25,0,38⟩,⟨26,0,48⟩,⟨27,0,36⟩,⟨28,0,46⟩,⟨29,0,35⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_1_ok : h2Chunk4_1.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_2 : List PosRun := [⟨30,0,44⟩,⟨31,0,33⟩,⟨32,0,42⟩,⟨33,0,32⟩,⟨34,0,40⟩,⟨35,0,30⟩,⟨36,0,38⟩,⟨37,0,29⟩,⟨38,0,36⟩,⟨39,0,28⟩,⟨40,0,34⟩,⟨41,0,27⟩,⟨42,0,31⟩,⟨43,0,26⟩,⟨44,0,29⟩,⟨45,0,25⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_2_ok : h2Chunk4_2.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_3 : List PosRun := [⟨46,0,26⟩,⟨47,0,24⟩,⟨48,0,24⟩,⟨49,0,23⟩,⟨50,0,22⟩,⟨51,0,22⟩,⟨52,0,19⟩,⟨53,0,20⟩,⟨54,0,17⟩,⟨55,0,19⟩,⟨56,0,14⟩,⟨56,75,93⟩,⟨57,0,17⟩,⟨58,0,10⟩,⟨58,60,104⟩,⟨59,0,13⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_3_ok : h2Chunk4_3.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_4 : List PosRun := [⟨60,0,5⟩,⟨60,47,110⟩,⟨61,0,7⟩,⟨62,37,114⟩,⟨64,32,118⟩,⟨66,27,121⟩,⟨68,23,123⟩,⟨70,19,125⟩,⟨72,15,126⟩,⟨74,11,128⟩,⟨76,6,129⟩,⟨78,2,130⟩,⟨80,0,131⟩,⟨81,0,0⟩,⟨82,0,132⟩,⟨83,0,2⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_4_ok : h2Chunk4_4.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_5 : List PosRun := [⟨84,0,133⟩,⟨85,0,4⟩,⟨86,0,134⟩,⟨87,0,6⟩,⟨88,0,134⟩,⟨89,0,7⟩,⟨90,0,134⟩,⟨91,0,9⟩,⟨92,0,134⟩,⟨93,0,11⟩,⟨94,0,134⟩,⟨95,0,12⟩,⟨96,0,134⟩,⟨97,0,14⟩,⟨98,0,134⟩,⟨99,0,15⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_5_ok : h2Chunk4_5.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_6 : List PosRun := [⟨100,0,133⟩,⟨101,0,17⟩,⟨102,0,132⟩,⟨103,0,19⟩,⟨104,0,131⟩,⟨105,0,20⟩,⟨106,0,130⟩,⟨107,0,22⟩,⟨108,0,129⟩,⟨109,0,23⟩,⟨110,0,128⟩,⟨111,0,25⟩,⟨112,0,126⟩,⟨113,0,26⟩,⟨114,0,124⟩,⟨115,0,27⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_6_ok : h2Chunk4_6.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_7 : List PosRun := [⟨116,0,122⟩,⟨117,0,28⟩,⟨118,0,120⟩,⟨119,0,29⟩,⟨120,0,118⟩,⟨121,0,30⟩,⟨122,0,115⟩,⟨123,0,31⟩,⟨124,0,113⟩,⟨125,0,31⟩,⟨126,0,110⟩,⟨127,0,32⟩,⟨128,0,107⟩,⟨129,0,32⟩,⟨130,0,104⟩,⟨131,0,32⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_7_ok : h2Chunk4_7.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_8 : List PosRun := [⟨132,0,101⟩,⟨133,0,32⟩,⟨134,0,97⟩,⟨135,0,32⟩,⟨136,0,94⟩,⟨137,0,31⟩,⟨138,0,90⟩,⟨139,0,31⟩,⟨140,0,86⟩,⟨141,0,30⟩,⟨142,0,82⟩,⟨143,0,29⟩,⟨144,0,78⟩,⟨145,0,28⟩,⟨146,0,73⟩,⟨147,0,26⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_8_ok : h2Chunk4_8.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_9 : List PosRun := [⟨148,0,68⟩,⟨149,0,24⟩,⟨150,0,63⟩,⟨151,0,22⟩,⟨152,0,57⟩,⟨153,0,20⟩,⟨154,0,51⟩,⟨155,0,18⟩,⟨155,68,74⟩,⟨156,0,44⟩,⟨157,0,15⟩,⟨157,58,81⟩,⟨158,0,37⟩,⟨159,0,12⟩,⟨159,51,84⟩,⟨160,0,27⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_9_ok : h2Chunk4_9.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_10 : List PosRun := [⟨161,0,9⟩,⟨161,44,87⟩,⟨162,0,14⟩,⟨163,0,4⟩,⟨163,35,88⟩,⟨165,26,89⟩,⟨167,22,89⟩,⟨169,17,89⟩,⟨171,12,89⟩,⟨173,8,89⟩,⟨175,4,89⟩,⟨177,0,89⟩,⟨178,0,2⟩,⟨179,0,89⟩,⟨180,0,5⟩,⟨181,0,89⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_10_ok : h2Chunk4_10.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_11 : List PosRun := [⟨182,0,7⟩,⟨183,0,88⟩,⟨184,0,9⟩,⟨185,0,87⟩,⟨186,0,12⟩,⟨187,0,87⟩,⟨188,0,14⟩,⟨189,0,86⟩,⟨190,0,16⟩,⟨191,0,85⟩,⟨192,0,18⟩,⟨193,0,84⟩,⟨194,0,20⟩,⟨195,0,83⟩,⟨196,0,21⟩,⟨197,0,82⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_11_ok : h2Chunk4_11.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_12 : List PosRun := [⟨198,0,23⟩,⟨199,0,81⟩,⟨200,0,25⟩,⟨201,0,80⟩,⟨202,0,26⟩,⟨203,0,79⟩,⟨204,0,28⟩,⟨205,0,77⟩,⟨206,0,29⟩,⟨207,0,76⟩,⟨208,0,30⟩,⟨209,0,75⟩,⟨210,0,32⟩,⟨211,0,73⟩,⟨212,0,33⟩,⟨213,0,71⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_12_ok : h2Chunk4_12.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_13 : List PosRun := [⟨214,0,34⟩,⟨215,0,70⟩,⟨216,0,35⟩,⟨217,0,68⟩,⟨218,0,35⟩,⟨219,0,66⟩,⟨220,0,36⟩,⟨221,0,64⟩,⟨222,0,36⟩,⟨223,0,62⟩,⟨224,0,37⟩,⟨225,0,60⟩,⟨226,0,37⟩,⟨227,0,58⟩,⟨228,0,38⟩,⟨229,0,55⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_13_ok : h2Chunk4_13.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_14 : List PosRun := [⟨230,0,38⟩,⟨231,0,53⟩,⟨232,0,38⟩,⟨233,0,51⟩,⟨234,0,38⟩,⟨235,0,48⟩,⟨236,0,38⟩,⟨237,0,46⟩,⟨238,0,38⟩,⟨239,0,43⟩,⟨240,0,38⟩,⟨241,0,40⟩,⟨242,0,38⟩,⟨243,0,38⟩,⟨244,0,38⟩,⟨245,0,35⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_14_ok : h2Chunk4_14.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_15 : List PosRun := [⟨246,0,38⟩,⟨247,0,32⟩,⟨248,0,37⟩,⟨249,0,29⟩,⟨250,0,37⟩,⟨251,0,26⟩,⟨252,0,37⟩,⟨253,0,23⟩,⟨254,0,37⟩,⟨255,0,20⟩,⟨256,0,36⟩,⟨257,0,17⟩,⟨258,0,35⟩,⟨259,0,13⟩,⟨260,0,34⟩,⟨261,0,10⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_15_ok : h2Chunk4_15.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_16 : List PosRun := [⟨262,0,33⟩,⟨263,0,5⟩,⟨264,0,32⟩,⟨265,0,1⟩,⟨266,9,30⟩,⟨268,0,2⟩,⟨269,0,8⟩,⟨270,0,5⟩,⟨271,0,13⟩,⟨272,0,6⟩,⟨273,0,17⟩,⟨274,0,7⟩,⟨275,0,20⟩,⟨276,0,7⟩,⟨277,0,22⟩,⟨278,0,6⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_16_ok : h2Chunk4_16.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_17 : List PosRun := [⟨279,0,24⟩,⟨280,0,5⟩,⟨281,0,26⟩,⟨282,0,4⟩,⟨283,0,26⟩,⟨284,0,2⟩,⟨285,0,26⟩,⟨286,0,1⟩,⟨287,0,26⟩,⟨289,1,24⟩,⟨291,13,16⟩,⟨364,49,63⟩,⟨366,47,68⟩,⟨368,46,72⟩,⟨370,0,7⟩,⟨371,0,17⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_17_ok : h2Chunk4_17.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_18 : List PosRun := [⟨372,0,11⟩,⟨373,0,28⟩,⟨374,0,13⟩,⟨375,0,36⟩,⟨376,0,15⟩,⟨377,0,44⟩,⟨378,0,17⟩,⟨379,0,50⟩,⟨380,0,19⟩,⟨381,0,57⟩,⟨382,0,21⟩,⟨383,0,63⟩,⟨384,0,23⟩,⟨385,0,68⟩,⟨386,0,25⟩,⟨387,0,74⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_18_ok : h2Chunk4_18.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_19 : List PosRun := [⟨388,0,27⟩,⟨389,0,79⟩,⟨390,0,29⟩,⟨391,0,84⟩,⟨392,0,31⟩,⟨393,0,89⟩,⟨394,0,34⟩,⟨395,0,94⟩,⟨396,0,36⟩,⟨397,0,98⟩,⟨398,0,39⟩,⟨399,0,102⟩,⟨400,0,41⟩,⟨401,0,107⟩,⟨402,0,44⟩,⟨403,0,111⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_19_ok : h2Chunk4_19.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_20 : List PosRun := [⟨404,0,47⟩,⟨405,0,114⟩,⟨406,0,49⟩,⟨407,0,118⟩,⟨408,0,52⟩,⟨409,0,122⟩,⟨410,0,54⟩,⟨411,0,125⟩,⟨412,0,56⟩,⟨413,0,129⟩,⟨414,0,58⟩,⟨415,0,132⟩,⟨416,0,60⟩,⟨417,0,135⟩,⟨418,0,61⟩,⟨419,0,138⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_20_ok : h2Chunk4_20.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_21 : List PosRun := [⟨420,0,61⟩,⟨421,0,141⟩,⟨422,0,61⟩,⟨423,0,143⟩,⟨424,0,61⟩,⟨425,0,146⟩,⟨426,0,61⟩,⟨427,0,148⟩,⟨428,0,60⟩,⟨429,0,150⟩,⟨430,0,59⟩,⟨431,0,152⟩,⟨432,0,58⟩,⟨433,0,154⟩,⟨434,0,56⟩,⟨435,0,156⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_21_ok : h2Chunk4_21.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_22 : List PosRun := [⟨436,0,54⟩,⟨437,0,157⟩,⟨438,0,52⟩,⟨439,0,159⟩,⟨440,0,49⟩,⟨441,0,160⟩,⟨442,0,46⟩,⟨443,0,161⟩,⟨444,0,44⟩,⟨445,0,162⟩,⟨446,0,41⟩,⟨447,0,163⟩,⟨448,0,38⟩,⟨449,0,164⟩,⟨450,0,34⟩,⟨451,0,165⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_22_ok : h2Chunk4_22.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_23 : List PosRun := [⟨452,0,31⟩,⟨453,0,165⟩,⟨454,0,28⟩,⟨455,0,166⟩,⟨456,0,24⟩,⟨457,0,166⟩,⟨458,0,21⟩,⟨459,0,166⟩,⟨460,0,17⟩,⟨461,0,167⟩,⟨462,0,13⟩,⟨463,0,166⟩,⟨464,0,9⟩,⟨465,0,166⟩,⟨466,0,4⟩,⟨467,0,166⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_23_ok : h2Chunk4_23.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_24 : List PosRun := [⟨468,0,0⟩,⟨469,0,166⟩,⟨471,9,165⟩,⟨472,0,10⟩,⟨473,0,2⟩,⟨473,19,164⟩,⟨474,0,20⟩,⟨475,0,7⟩,⟨475,24,163⟩,⟨476,0,26⟩,⟨477,0,14⟩,⟨477,27,162⟩,⟨478,0,32⟩,⟨479,0,20⟩,⟨479,21,40⟩,⟨479,41,80⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_24_ok : h2Chunk4_24.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_25 : List PosRun := [⟨479,81,160⟩,⟨480,0,36⟩,⟨481,0,19⟩,⟨481,20,39⟩,⟨481,40,79⟩,⟨481,80,159⟩,⟨482,0,40⟩,⟨483,0,39⟩,⟨483,40,78⟩,⟨483,79,157⟩,⟨484,0,44⟩,⟨485,0,38⟩,⟨485,39,77⟩,⟨485,78,155⟩,⟨486,0,47⟩,⟨487,0,38⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_25_ok : h2Chunk4_25.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_26 : List PosRun := [⟨487,39,77⟩,⟨487,78,154⟩,⟨488,0,49⟩,⟨489,0,76⟩,⟨489,77,152⟩,⟨490,0,52⟩,⟨491,0,74⟩,⟨491,75,149⟩,⟨492,0,54⟩,⟨493,0,73⟩,⟨493,74,147⟩,⟨494,0,56⟩,⟨495,0,72⟩,⟨495,73,145⟩,⟨496,0,57⟩,⟨497,0,71⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_26_ok : h2Chunk4_26.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_27 : List PosRun := [⟨497,72,142⟩,⟨498,0,59⟩,⟨499,0,69⟩,⟨499,70,139⟩,⟨500,0,60⟩,⟨501,0,68⟩,⟨501,69,137⟩,⟨502,0,61⟩,⟨503,0,67⟩,⟨503,68,134⟩,⟨504,0,61⟩,⟨505,0,65⟩,⟨505,66,130⟩,⟨506,0,62⟩,⟨507,0,63⟩,⟨507,64,127⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_27_ok : h2Chunk4_27.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Chunk4_28 : List PosRun := [⟨508,0,62⟩,⟨509,0,124⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk4_28_ok : h2Chunk4_28.all (directCheckCached h2CertifiedBox4) = true := by decide +kernel
def h2Certificate4 : List PosRun := ((((h2Chunk4_0 ++ (h2Chunk4_1 ++ h2Chunk4_2)) ++ ((h2Chunk4_3 ++ h2Chunk4_4) ++ (h2Chunk4_5 ++ h2Chunk4_6))) ++ ((h2Chunk4_7 ++ (h2Chunk4_8 ++ h2Chunk4_9)) ++ ((h2Chunk4_10 ++ h2Chunk4_11) ++ (h2Chunk4_12 ++ h2Chunk4_13)))) ++ (((h2Chunk4_14 ++ (h2Chunk4_15 ++ h2Chunk4_16)) ++ ((h2Chunk4_17 ++ h2Chunk4_18) ++ (h2Chunk4_19 ++ h2Chunk4_20))) ++ (((h2Chunk4_21 ++ h2Chunk4_22) ++ (h2Chunk4_23 ++ h2Chunk4_24)) ++ ((h2Chunk4_25 ++ h2Chunk4_26) ++ (h2Chunk4_27 ++ h2Chunk4_28)))))

set_option maxHeartbeats 0 in
theorem h2Structure4 : (structurallyValid 0 h2Certificate4 && decide (25992 ≤ runCount h2Certificate4)) = true := by
  decide +kernel
theorem h2Verified4 : directVerify h2CertifiedBox4 h2Certificate4 = true := by
  have hc : h2Certificate4.all (directCheckCached h2CertifiedBox4) = true := by
    simp only [h2Certificate4,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h2Chunk4_0_ok,⟨h2Chunk4_1_ok,h2Chunk4_2_ok⟩⟩,⟨⟨h2Chunk4_3_ok,h2Chunk4_4_ok⟩,⟨h2Chunk4_5_ok,h2Chunk4_6_ok⟩⟩⟩,⟨⟨h2Chunk4_7_ok,⟨h2Chunk4_8_ok,h2Chunk4_9_ok⟩⟩,⟨⟨h2Chunk4_10_ok,h2Chunk4_11_ok⟩,⟨h2Chunk4_12_ok,h2Chunk4_13_ok⟩⟩⟩⟩,⟨⟨⟨h2Chunk4_14_ok,⟨h2Chunk4_15_ok,h2Chunk4_16_ok⟩⟩,⟨⟨h2Chunk4_17_ok,h2Chunk4_18_ok⟩,⟨h2Chunk4_19_ok,h2Chunk4_20_ok⟩⟩⟩,⟨⟨⟨h2Chunk4_21_ok,h2Chunk4_22_ok⟩,⟨h2Chunk4_23_ok,h2Chunk4_24_ok⟩⟩,⟨⟨h2Chunk4_25_ok,h2Chunk4_26_ok⟩,⟨h2Chunk4_27_ok,h2Chunk4_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h2Structure4,Bool.true_and]
  have he : directCheckCached h2CertifiedBox4 = directCheck h2CertifiedBox4 := funext (directCheckCached_eq h2CertifiedBox4)
  exact (congrArg (fun f => h2Certificate4.all f = true) he).mp hc
def h2CertifiedBox5 : H4Box := h2Box 4 1 2 3 0 0
def h2Chunk5_0 : List PosRun := [⟨0,0,56⟩,⟨0,57,112⟩,⟨1,0,61⟩,⟨2,0,53⟩,⟨2,54,106⟩,⟨3,0,59⟩,⟨4,0,100⟩,⟨5,0,58⟩,⟨6,0,91⟩,⟨7,0,56⟩,⟨8,0,82⟩,⟨9,0,54⟩,⟨10,0,73⟩,⟨11,0,52⟩,⟨12,0,67⟩,⟨13,0,49⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_0_ok : h2Chunk5_0.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_1 : List PosRun := [⟨14,0,63⟩,⟨15,0,47⟩,⟨16,0,59⟩,⟨17,0,45⟩,⟨18,0,56⟩,⟨19,0,43⟩,⟨20,0,54⟩,⟨21,0,41⟩,⟨22,0,51⟩,⟨23,0,39⟩,⟨24,0,49⟩,⟨25,0,37⟩,⟨26,0,46⟩,⟨27,0,35⟩,⟨28,0,44⟩,⟨29,0,34⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_1_ok : h2Chunk5_1.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_2 : List PosRun := [⟨30,0,42⟩,⟨31,0,33⟩,⟨32,0,40⟩,⟨33,0,31⟩,⟨34,0,38⟩,⟨35,0,30⟩,⟨36,0,36⟩,⟨37,0,29⟩,⟨38,0,34⟩,⟨39,0,28⟩,⟨40,0,32⟩,⟨41,0,27⟩,⟨42,0,30⟩,⟨43,0,26⟩,⟨44,0,27⟩,⟨45,0,25⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_2_ok : h2Chunk5_2.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_3 : List PosRun := [⟨46,0,25⟩,⟨47,0,24⟩,⟨48,0,22⟩,⟨49,0,22⟩,⟨50,0,20⟩,⟨51,0,21⟩,⟨52,0,18⟩,⟨53,0,20⟩,⟨54,0,15⟩,⟨55,0,18⟩,⟨56,0,12⟩,⟨56,65,102⟩,⟨57,0,16⟩,⟨58,0,8⟩,⟨58,53,109⟩,⟨59,0,11⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_3_ok : h2Chunk5_3.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_4 : List PosRun := [⟨60,41,114⟩,⟨62,34,118⟩,⟨64,29,121⟩,⟨66,24,123⟩,⟨68,20,125⟩,⟨70,16,127⟩,⟨72,12,128⟩,⟨74,7,130⟩,⟨76,3,131⟩,⟨78,0,132⟩,⟨79,0,0⟩,⟨80,0,133⟩,⟨81,0,2⟩,⟨82,0,134⟩,⟨83,0,3⟩,⟨84,0,134⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_4_ok : h2Chunk5_4.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_5 : List PosRun := [⟨85,0,5⟩,⟨86,0,135⟩,⟨87,0,7⟩,⟨88,0,135⟩,⟨89,0,9⟩,⟨90,0,135⟩,⟨91,0,10⟩,⟨92,0,135⟩,⟨93,0,12⟩,⟨94,0,135⟩,⟨95,0,14⟩,⟨96,0,135⟩,⟨97,0,15⟩,⟨98,0,134⟩,⟨99,0,17⟩,⟨100,0,133⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_5_ok : h2Chunk5_5.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_6 : List PosRun := [⟨101,0,18⟩,⟨102,0,133⟩,⟨103,0,20⟩,⟨104,0,132⟩,⟨105,0,22⟩,⟨106,0,131⟩,⟨107,0,23⟩,⟨108,0,129⟩,⟨109,0,25⟩,⟨110,0,128⟩,⟨111,0,26⟩,⟨112,0,126⟩,⟨113,0,27⟩,⟨114,0,124⟩,⟨115,0,28⟩,⟨116,0,122⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_6_ok : h2Chunk5_6.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_7 : List PosRun := [⟨117,0,29⟩,⟨118,0,120⟩,⟨119,0,30⟩,⟨120,0,117⟩,⟨121,0,31⟩,⟨122,0,115⟩,⟨123,0,32⟩,⟨124,0,112⟩,⟨125,0,32⟩,⟨126,0,109⟩,⟨127,0,33⟩,⟨128,0,106⟩,⟨129,0,33⟩,⟨130,0,103⟩,⟨131,0,33⟩,⟨132,0,100⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_7_ok : h2Chunk5_7.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_8 : List PosRun := [⟨133,0,33⟩,⟨134,0,96⟩,⟨135,0,32⟩,⟨136,0,93⟩,⟨137,0,32⟩,⟨138,0,89⟩,⟨139,0,31⟩,⟨140,0,85⟩,⟨141,0,30⟩,⟨142,0,80⟩,⟨143,0,29⟩,⟨144,0,76⟩,⟨145,0,27⟩,⟨146,0,71⟩,⟨147,0,26⟩,⟨148,0,66⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_8_ok : h2Chunk5_8.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_9 : List PosRun := [⟨149,0,24⟩,⟨150,0,61⟩,⟨151,0,22⟩,⟨152,0,55⟩,⟨153,0,19⟩,⟨154,0,49⟩,⟨155,0,17⟩,⟨155,62,80⟩,⟨156,0,42⟩,⟨157,0,14⟩,⟨157,55,84⟩,⟨158,0,33⟩,⟨159,0,11⟩,⟨159,48,86⟩,⟨160,0,23⟩,⟨161,0,7⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_9_ok : h2Chunk5_9.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_10 : List PosRun := [⟨161,40,88⟩,⟨162,0,5⟩,⟨163,0,1⟩,⟨163,31,90⟩,⟨165,25,90⟩,⟨167,20,90⟩,⟨169,15,90⟩,⟨171,10,90⟩,⟨173,6,90⟩,⟨175,2,90⟩,⟨176,0,0⟩,⟨177,0,90⟩,⟨178,0,3⟩,⟨179,0,89⟩,⟨180,0,5⟩,⟨181,0,89⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_10_ok : h2Chunk5_10.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_11 : List PosRun := [⟨182,0,8⟩,⟨183,0,88⟩,⟨184,0,10⟩,⟨185,0,88⟩,⟨186,0,12⟩,⟨187,0,87⟩,⟨188,0,14⟩,⟨189,0,86⟩,⟨190,0,16⟩,⟨191,0,85⟩,⟨192,0,18⟩,⟨193,0,84⟩,⟨194,0,20⟩,⟨195,0,83⟩,⟨196,0,22⟩,⟨197,0,82⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_11_ok : h2Chunk5_11.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_12 : List PosRun := [⟨198,0,23⟩,⟨199,0,81⟩,⟨200,0,25⟩,⟨201,0,80⟩,⟨202,0,26⟩,⟨203,0,78⟩,⟨204,0,28⟩,⟨205,0,77⟩,⟨206,0,29⟩,⟨207,0,76⟩,⟨208,0,30⟩,⟨209,0,74⟩,⟨210,0,31⟩,⟨211,0,73⟩,⟨212,0,32⟩,⟨213,0,71⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_12_ok : h2Chunk5_12.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_13 : List PosRun := [⟨214,0,33⟩,⟨215,0,69⟩,⟨216,0,34⟩,⟨217,0,67⟩,⟨218,0,35⟩,⟨219,0,65⟩,⟨220,0,35⟩,⟨221,0,63⟩,⟨222,0,36⟩,⟨223,0,61⟩,⟨224,0,36⟩,⟨225,0,59⟩,⟨226,0,37⟩,⟨227,0,57⟩,⟨228,0,37⟩,⟨229,0,54⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_13_ok : h2Chunk5_13.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_14 : List PosRun := [⟨230,0,37⟩,⟨231,0,52⟩,⟨232,0,37⟩,⟨233,0,50⟩,⟨234,0,37⟩,⟨235,0,47⟩,⟨236,0,37⟩,⟨237,0,45⟩,⟨238,0,37⟩,⟨239,0,42⟩,⟨240,0,37⟩,⟨241,0,39⟩,⟨242,0,37⟩,⟨243,0,37⟩,⟨244,0,37⟩,⟨245,0,34⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_14_ok : h2Chunk5_14.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_15 : List PosRun := [⟨246,0,36⟩,⟨247,0,31⟩,⟨248,0,36⟩,⟨249,0,28⟩,⟨250,0,36⟩,⟨251,0,25⟩,⟨252,0,36⟩,⟨253,0,22⟩,⟨254,0,36⟩,⟨255,0,19⟩,⟨256,0,35⟩,⟨257,0,16⟩,⟨258,0,34⟩,⟨259,0,12⟩,⟨260,0,33⟩,⟨261,0,8⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_15_ok : h2Chunk5_15.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_16 : List PosRun := [⟨262,0,31⟩,⟨263,0,4⟩,⟨264,1,30⟩,⟨266,0,0⟩,⟨266,12,27⟩,⟨267,0,4⟩,⟨268,0,3⟩,⟨269,0,10⟩,⟨270,0,5⟩,⟨271,0,14⟩,⟨272,0,6⟩,⟨273,0,18⟩,⟨274,0,7⟩,⟨275,0,20⟩,⟨276,0,6⟩,⟨277,0,22⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_16_ok : h2Chunk5_16.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_17 : List PosRun := [⟨278,0,5⟩,⟨279,0,24⟩,⟨280,0,4⟩,⟨281,0,25⟩,⟨282,0,3⟩,⟨283,0,25⟩,⟨284,0,1⟩,⟨285,0,24⟩,⟨287,0,22⟩,⟨289,11,16⟩,⟨362,49,62⟩,⟨364,46,67⟩,⟨366,45,71⟩,⟨368,0,1⟩,⟨368,50,72⟩,⟨369,0,5⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_17_ok : h2Chunk5_17.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_18 : List PosRun := [⟨370,0,9⟩,⟨371,0,22⟩,⟨372,0,12⟩,⟨373,0,31⟩,⟨374,0,14⟩,⟨375,0,39⟩,⟨376,0,16⟩,⟨377,0,46⟩,⟨378,0,18⟩,⟨379,0,53⟩,⟨380,0,20⟩,⟨381,0,59⟩,⟨382,0,21⟩,⟨383,0,65⟩,⟨384,0,23⟩,⟨385,0,71⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_18_ok : h2Chunk5_18.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_19 : List PosRun := [⟨386,0,26⟩,⟨387,0,76⟩,⟨388,0,28⟩,⟨389,0,81⟩,⟨390,0,30⟩,⟨391,0,86⟩,⟨392,0,32⟩,⟨393,0,91⟩,⟨394,0,35⟩,⟨395,0,96⟩,⟨396,0,37⟩,⟨397,0,100⟩,⟨398,0,40⟩,⟨399,0,104⟩,⟨400,0,43⟩,⟨401,0,108⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_19_ok : h2Chunk5_19.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_20 : List PosRun := [⟨402,0,45⟩,⟨403,0,112⟩,⟨404,0,48⟩,⟨405,0,116⟩,⟨406,0,51⟩,⟨407,0,120⟩,⟨408,0,53⟩,⟨409,0,123⟩,⟨410,0,56⟩,⟨411,0,127⟩,⟨412,0,57⟩,⟨413,0,130⟩,⟨414,0,59⟩,⟨415,0,133⟩,⟨416,0,60⟩,⟨417,0,136⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_20_ok : h2Chunk5_20.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_21 : List PosRun := [⟨418,0,61⟩,⟨419,0,139⟩,⟨420,0,62⟩,⟨421,0,142⟩,⟨422,0,62⟩,⟨423,0,144⟩,⟨424,0,61⟩,⟨425,0,146⟩,⟨426,0,61⟩,⟨427,0,149⟩,⟨428,0,60⟩,⟨429,0,151⟩,⟨430,0,59⟩,⟨431,0,153⟩,⟨432,0,57⟩,⟨433,0,155⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_21_ok : h2Chunk5_21.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_22 : List PosRun := [⟨434,0,55⟩,⟨435,0,156⟩,⟨436,0,53⟩,⟨437,0,158⟩,⟨438,0,50⟩,⟨439,0,159⟩,⟨440,0,48⟩,⟨441,0,160⟩,⟨442,0,45⟩,⟨443,0,162⟩,⟨444,0,42⟩,⟨445,0,163⟩,⟨446,0,39⟩,⟨447,0,163⟩,⟨448,0,36⟩,⟨449,0,164⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_22_ok : h2Chunk5_22.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_23 : List PosRun := [⟨450,0,33⟩,⟨451,0,165⟩,⟨452,0,29⟩,⟨453,0,165⟩,⟨454,0,26⟩,⟨455,0,166⟩,⟨456,0,23⟩,⟨457,0,166⟩,⟨458,0,19⟩,⟨459,0,166⟩,⟨460,0,15⟩,⟨461,0,166⟩,⟨462,0,11⟩,⟨463,0,166⟩,⟨464,0,7⟩,⟨465,0,166⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_23_ok : h2Chunk5_23.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_24 : List PosRun := [⟨466,0,2⟩,⟨467,0,165⟩,⟨469,3,165⟩,⟨471,14,164⟩,⟨472,0,14⟩,⟨473,0,4⟩,⟨473,22,163⟩,⟨474,0,22⟩,⟨475,0,10⟩,⟨475,26,162⟩,⟨476,0,28⟩,⟨477,0,16⟩,⟨477,28,161⟩,⟨478,0,33⟩,⟨479,0,19⟩,⟨479,20,39⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_24_ok : h2Chunk5_24.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_25 : List PosRun := [⟨479,40,79⟩,⟨479,80,159⟩,⟨480,0,38⟩,⟨481,0,39⟩,⟨481,40,79⟩,⟨481,80,158⟩,⟨482,0,41⟩,⟨483,0,39⟩,⟨483,40,78⟩,⟨483,79,156⟩,⟨484,0,45⟩,⟨485,0,38⟩,⟨485,39,77⟩,⟨485,78,154⟩,⟨486,0,48⟩,⟨487,0,38⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_25_ok : h2Chunk5_25.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_26 : List PosRun := [⟨487,39,76⟩,⟨487,77,152⟩,⟨488,0,50⟩,⟨489,0,75⟩,⟨489,76,150⟩,⟨490,0,52⟩,⟨491,0,74⟩,⟨491,75,148⟩,⟨492,0,54⟩,⟨493,0,72⟩,⟨493,73,145⟩,⟨494,0,56⟩,⟨495,0,71⟩,⟨495,72,143⟩,⟨496,0,58⟩,⟨497,0,70⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_26_ok : h2Chunk5_26.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_27 : List PosRun := [⟨497,71,140⟩,⟨498,0,59⟩,⟨499,0,68⟩,⟨499,69,137⟩,⟨500,0,60⟩,⟨501,0,67⟩,⟨501,68,134⟩,⟨502,0,60⟩,⟨503,0,65⟩,⟨503,66,131⟩,⟨504,0,61⟩,⟨505,0,64⟩,⟨505,65,128⟩,⟨506,0,61⟩,⟨507,0,62⟩,⟨507,63,124⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_27_ok : h2Chunk5_27.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Chunk5_28 : List PosRun := [⟨508,0,61⟩,⟨509,0,60⟩,⟨509,61,121⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk5_28_ok : h2Chunk5_28.all (directCheckCached h2CertifiedBox5) = true := by decide +kernel
def h2Certificate5 : List PosRun := ((((h2Chunk5_0 ++ (h2Chunk5_1 ++ h2Chunk5_2)) ++ ((h2Chunk5_3 ++ h2Chunk5_4) ++ (h2Chunk5_5 ++ h2Chunk5_6))) ++ ((h2Chunk5_7 ++ (h2Chunk5_8 ++ h2Chunk5_9)) ++ ((h2Chunk5_10 ++ h2Chunk5_11) ++ (h2Chunk5_12 ++ h2Chunk5_13)))) ++ (((h2Chunk5_14 ++ (h2Chunk5_15 ++ h2Chunk5_16)) ++ ((h2Chunk5_17 ++ h2Chunk5_18) ++ (h2Chunk5_19 ++ h2Chunk5_20))) ++ (((h2Chunk5_21 ++ h2Chunk5_22) ++ (h2Chunk5_23 ++ h2Chunk5_24)) ++ ((h2Chunk5_25 ++ h2Chunk5_26) ++ (h2Chunk5_27 ++ h2Chunk5_28)))))

set_option maxHeartbeats 0 in
theorem h2Structure5 : (structurallyValid 0 h2Certificate5 && decide (25992 ≤ runCount h2Certificate5)) = true := by
  decide +kernel
theorem h2Verified5 : directVerify h2CertifiedBox5 h2Certificate5 = true := by
  have hc : h2Certificate5.all (directCheckCached h2CertifiedBox5) = true := by
    simp only [h2Certificate5,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h2Chunk5_0_ok,⟨h2Chunk5_1_ok,h2Chunk5_2_ok⟩⟩,⟨⟨h2Chunk5_3_ok,h2Chunk5_4_ok⟩,⟨h2Chunk5_5_ok,h2Chunk5_6_ok⟩⟩⟩,⟨⟨h2Chunk5_7_ok,⟨h2Chunk5_8_ok,h2Chunk5_9_ok⟩⟩,⟨⟨h2Chunk5_10_ok,h2Chunk5_11_ok⟩,⟨h2Chunk5_12_ok,h2Chunk5_13_ok⟩⟩⟩⟩,⟨⟨⟨h2Chunk5_14_ok,⟨h2Chunk5_15_ok,h2Chunk5_16_ok⟩⟩,⟨⟨h2Chunk5_17_ok,h2Chunk5_18_ok⟩,⟨h2Chunk5_19_ok,h2Chunk5_20_ok⟩⟩⟩,⟨⟨⟨h2Chunk5_21_ok,h2Chunk5_22_ok⟩,⟨h2Chunk5_23_ok,h2Chunk5_24_ok⟩⟩,⟨⟨h2Chunk5_25_ok,h2Chunk5_26_ok⟩,⟨h2Chunk5_27_ok,h2Chunk5_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h2Structure5,Bool.true_and]
  have he : directCheckCached h2CertifiedBox5 = directCheck h2CertifiedBox5 := funext (directCheckCached_eq h2CertifiedBox5)
  exact (congrArg (fun f => h2Certificate5.all f = true) he).mp hc
def h2CertifiedBox6 : H4Box := h2Box 2 1 4 1 0 2
def h2Chunk6_0 : List PosRun := [⟨0,0,62⟩,⟨0,63,124⟩,⟨1,0,65⟩,⟨2,0,60⟩,⟨2,61,120⟩,⟨3,0,64⟩,⟨4,0,57⟩,⟨4,58,115⟩,⟨5,0,63⟩,⟨6,0,55⟩,⟨6,56,111⟩,⟨7,0,62⟩,⟨8,0,53⟩,⟨8,54,106⟩,⟨9,0,61⟩,⟨10,0,97⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_0_ok : h2Chunk6_0.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_1 : List PosRun := [⟨11,0,59⟩,⟨12,0,86⟩,⟨13,0,57⟩,⟨14,0,77⟩,⟨15,0,55⟩,⟨16,0,71⟩,⟨17,0,52⟩,⟨18,0,67⟩,⟨19,0,50⟩,⟨20,0,63⟩,⟨21,0,48⟩,⟨22,0,60⟩,⟨23,0,46⟩,⟨24,0,57⟩,⟨25,0,44⟩,⟨26,0,54⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_1_ok : h2Chunk6_1.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_2 : List PosRun := [⟨27,0,42⟩,⟨28,0,51⟩,⟨29,0,40⟩,⟨30,0,49⟩,⟨31,0,39⟩,⟨32,0,46⟩,⟨33,0,37⟩,⟨34,0,44⟩,⟨35,0,36⟩,⟨36,0,42⟩,⟨37,0,34⟩,⟨38,0,39⟩,⟨39,0,33⟩,⟨40,0,37⟩,⟨41,0,31⟩,⟨42,0,34⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_2_ok : h2Chunk6_2.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_3 : List PosRun := [⟨43,0,30⟩,⟨44,0,31⟩,⟨45,0,28⟩,⟨46,0,29⟩,⟨47,0,27⟩,⟨48,0,26⟩,⟨49,0,25⟩,⟨50,0,23⟩,⟨51,0,24⟩,⟨52,0,20⟩,⟨53,0,22⟩,⟨54,0,17⟩,⟨54,87,94⟩,⟨55,0,20⟩,⟨56,0,14⟩,⟨56,69,107⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_3_ok : h2Chunk6_3.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_4 : List PosRun := [⟨57,0,17⟩,⟨58,0,9⟩,⟨58,58,113⟩,⟨59,0,12⟩,⟨60,48,118⟩,⟨62,39,122⟩,⟨64,34,125⟩,⟨66,29,127⟩,⟨68,25,129⟩,⟨70,21,131⟩,⟨72,16,133⟩,⟨74,12,134⟩,⟨76,8,135⟩,⟨78,3,137⟩,⟨80,0,137⟩,⟨82,0,138⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_4_ok : h2Chunk6_4.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_5 : List PosRun := [⟨83,0,1⟩,⟨84,0,139⟩,⟨85,0,3⟩,⟨86,0,139⟩,⟨87,0,5⟩,⟨88,0,140⟩,⟨89,0,6⟩,⟨90,0,140⟩,⟨91,0,8⟩,⟨92,0,140⟩,⟨93,0,9⟩,⟨94,0,140⟩,⟨95,0,11⟩,⟨96,0,139⟩,⟨97,0,13⟩,⟨98,0,139⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_5_ok : h2Chunk6_5.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_6 : List PosRun := [⟨99,0,14⟩,⟨100,0,138⟩,⟨101,0,16⟩,⟨102,0,137⟩,⟨103,0,17⟩,⟨104,0,136⟩,⟨105,0,19⟩,⟨106,0,135⟩,⟨107,0,20⟩,⟨108,0,134⟩,⟨109,0,22⟩,⟨110,0,132⟩,⟨111,0,23⟩,⟨112,0,131⟩,⟨113,0,24⟩,⟨114,0,129⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_6_ok : h2Chunk6_6.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_7 : List PosRun := [⟨115,0,25⟩,⟨116,0,126⟩,⟨117,0,26⟩,⟨118,0,124⟩,⟨119,0,27⟩,⟨120,0,121⟩,⟨121,0,28⟩,⟨122,0,119⟩,⟨123,0,29⟩,⟨124,0,116⟩,⟨125,0,29⟩,⟨126,0,113⟩,⟨127,0,29⟩,⟨128,0,110⟩,⟨129,0,30⟩,⟨130,0,107⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_7_ok : h2Chunk6_7.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_8 : List PosRun := [⟨131,0,30⟩,⟨132,0,103⟩,⟨133,0,30⟩,⟨134,0,100⟩,⟨135,0,29⟩,⟨136,0,96⟩,⟨137,0,29⟩,⟨138,0,92⟩,⟨139,0,28⟩,⟨140,0,88⟩,⟨141,0,27⟩,⟨142,0,83⟩,⟨143,0,26⟩,⟨144,0,79⟩,⟨145,0,25⟩,⟨146,0,74⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_8_ok : h2Chunk6_8.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_9 : List PosRun := [⟨147,0,24⟩,⟨148,0,69⟩,⟨149,0,22⟩,⟨150,0,63⟩,⟨151,0,21⟩,⟨152,0,58⟩,⟨153,0,19⟩,⟨154,0,51⟩,⟨155,0,16⟩,⟨156,0,44⟩,⟨157,0,14⟩,⟨158,0,35⟩,⟨159,0,11⟩,⟨159,65,72⟩,⟨160,0,24⟩,⟨161,0,7⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_9_ok : h2Chunk6_9.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_10 : List PosRun := [⟨161,52,79⟩,⟨162,0,6⟩,⟨163,0,0⟩,⟨163,43,82⟩,⟨165,35,84⟩,⟨167,30,84⟩,⟨169,25,85⟩,⟨171,19,85⟩,⟨173,14,85⟩,⟨175,10,85⟩,⟨177,6,86⟩,⟨179,3,86⟩,⟨181,0,85⟩,⟨182,0,2⟩,⟨183,0,85⟩,⟨184,0,4⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_10_ok : h2Chunk6_10.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_11 : List PosRun := [⟨185,0,84⟩,⟨186,0,7⟩,⟨187,0,84⟩,⟨188,0,9⟩,⟨189,0,83⟩,⟨190,0,11⟩,⟨191,0,82⟩,⟨192,0,13⟩,⟨193,0,81⟩,⟨194,0,15⟩,⟨195,0,80⟩,⟨196,0,16⟩,⟨197,0,79⟩,⟨198,0,18⟩,⟨199,0,78⟩,⟨200,0,20⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_11_ok : h2Chunk6_11.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_12 : List PosRun := [⟨201,0,77⟩,⟨202,0,21⟩,⟨203,0,76⟩,⟨204,0,22⟩,⟨205,0,75⟩,⟨206,0,24⟩,⟨207,0,73⟩,⟨208,0,25⟩,⟨209,0,72⟩,⟨210,0,26⟩,⟨211,0,70⟩,⟨212,0,27⟩,⟨213,0,69⟩,⟨214,0,28⟩,⟨215,0,67⟩,⟨216,0,29⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_12_ok : h2Chunk6_12.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_13 : List PosRun := [⟨217,0,65⟩,⟨218,0,30⟩,⟨219,0,63⟩,⟨220,0,30⟩,⟨221,0,61⟩,⟨222,0,30⟩,⟨223,0,59⟩,⟨224,0,31⟩,⟨225,0,57⟩,⟨226,0,31⟩,⟨227,0,55⟩,⟨228,0,31⟩,⟨229,0,52⟩,⟨230,0,31⟩,⟨231,0,50⟩,⟨232,0,31⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_13_ok : h2Chunk6_13.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_14 : List PosRun := [⟨233,0,48⟩,⟨234,0,31⟩,⟨235,0,45⟩,⟨236,0,31⟩,⟨237,0,43⟩,⟨238,0,31⟩,⟨239,0,40⟩,⟨240,0,31⟩,⟨241,0,37⟩,⟨242,0,31⟩,⟨243,0,35⟩,⟨244,0,31⟩,⟨245,0,32⟩,⟨246,0,30⟩,⟨247,0,29⟩,⟨248,0,30⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_14_ok : h2Chunk6_14.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_15 : List PosRun := [⟨249,0,26⟩,⟨250,0,30⟩,⟨251,0,24⟩,⟨252,0,30⟩,⟨253,0,21⟩,⟨254,0,30⟩,⟨255,0,18⟩,⟨256,0,30⟩,⟨257,0,14⟩,⟨258,0,29⟩,⟨259,0,10⟩,⟨260,0,28⟩,⟨261,0,6⟩,⟨262,0,27⟩,⟨263,0,2⟩,⟨264,7,26⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_15_ok : h2Chunk6_15.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_16 : List PosRun := [⟨268,0,1⟩,⟨269,0,8⟩,⟨270,0,3⟩,⟨271,0,13⟩,⟨272,0,4⟩,⟨273,0,17⟩,⟨274,0,4⟩,⟨275,0,20⟩,⟨276,0,4⟩,⟨277,0,22⟩,⟨278,0,4⟩,⟨279,0,24⟩,⟨280,0,3⟩,⟨281,0,25⟩,⟨282,0,2⟩,⟨283,0,25⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_16_ok : h2Chunk6_16.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_17 : List PosRun := [⟨284,0,0⟩,⟨285,0,24⟩,⟨287,3,22⟩,⟨370,0,7⟩,⟨371,0,18⟩,⟨372,0,12⟩,⟨373,0,30⟩,⟨374,0,14⟩,⟨375,0,39⟩,⟨376,0,16⟩,⟨377,0,46⟩,⟨378,0,18⟩,⟨379,0,53⟩,⟨380,0,20⟩,⟨381,0,59⟩,⟨382,0,21⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_17_ok : h2Chunk6_17.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_18 : List PosRun := [⟨383,0,66⟩,⟨384,0,23⟩,⟨385,0,71⟩,⟨386,0,25⟩,⟨387,0,77⟩,⟨388,0,27⟩,⟨389,0,82⟩,⟨390,0,29⟩,⟨391,0,88⟩,⟨392,0,30⟩,⟨393,0,92⟩,⟨394,0,32⟩,⟨395,0,97⟩,⟨396,0,35⟩,⟨397,0,102⟩,⟨398,0,37⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_18_ok : h2Chunk6_18.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_19 : List PosRun := [⟨399,0,106⟩,⟨400,0,39⟩,⟨401,0,111⟩,⟨402,0,41⟩,⟨403,0,115⟩,⟨404,0,44⟩,⟨405,0,119⟩,⟨406,0,46⟩,⟨407,0,123⟩,⟨408,0,49⟩,⟨409,0,126⟩,⟨410,0,51⟩,⟨411,0,130⟩,⟨412,0,54⟩,⟨413,0,133⟩,⟨414,0,56⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_19_ok : h2Chunk6_19.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_20 : List PosRun := [⟨415,0,137⟩,⟨416,0,58⟩,⟨417,0,140⟩,⟨418,0,59⟩,⟨419,0,143⟩,⟨420,0,60⟩,⟨421,0,145⟩,⟨422,0,60⟩,⟨423,0,148⟩,⟨424,0,60⟩,⟨425,0,151⟩,⟨426,0,60⟩,⟨427,0,153⟩,⟨428,0,59⟩,⟨429,0,155⟩,⟨430,0,58⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_20_ok : h2Chunk6_20.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_21 : List PosRun := [⟨431,0,157⟩,⟨432,0,57⟩,⟨433,0,159⟩,⟨434,0,55⟩,⟨435,0,161⟩,⟨436,0,52⟩,⟨437,0,163⟩,⟨438,0,50⟩,⟨439,0,164⟩,⟨440,0,47⟩,⟨441,0,165⟩,⟨442,0,44⟩,⟨443,0,167⟩,⟨444,0,41⟩,⟨445,0,168⟩,⟨446,0,38⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_21_ok : h2Chunk6_21.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_22 : List PosRun := [⟨447,0,169⟩,⟨448,0,35⟩,⟨449,0,169⟩,⟨450,0,31⟩,⟨451,0,170⟩,⟨452,0,28⟩,⟨453,0,170⟩,⟨454,0,24⟩,⟨455,0,171⟩,⟨456,0,21⟩,⟨457,0,171⟩,⟨458,0,17⟩,⟨459,0,171⟩,⟨460,0,13⟩,⟨461,0,171⟩,⟨462,0,9⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_22_ok : h2Chunk6_22.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_23 : List PosRun := [⟨463,0,171⟩,⟨464,0,5⟩,⟨465,0,171⟩,⟨466,0,1⟩,⟨467,0,171⟩,⟨469,6,170⟩,⟨471,17,170⟩,⟨472,0,10⟩,⟨473,0,1⟩,⟨473,24,169⟩,⟨474,0,20⟩,⟨475,0,6⟩,⟨475,29,168⟩,⟨476,0,26⟩,⟨477,0,12⟩,⟨477,32,166⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_23_ok : h2Chunk6_23.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_24 : List PosRun := [⟨478,0,32⟩,⟨479,0,18⟩,⟨479,34,165⟩,⟨480,0,37⟩,⟨481,0,27⟩,⟨481,31,164⟩,⟨482,0,41⟩,⟨483,0,40⟩,⟨483,41,81⟩,⟨483,82,162⟩,⟨484,0,44⟩,⟨485,0,40⟩,⟨485,41,80⟩,⟨485,81,160⟩,⟨486,0,47⟩,⟨487,0,39⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_24_ok : h2Chunk6_24.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_25 : List PosRun := [⟨487,40,79⟩,⟨487,80,158⟩,⟨488,0,50⟩,⟨489,0,39⟩,⟨489,40,78⟩,⟨489,79,156⟩,⟨490,0,53⟩,⟨491,0,77⟩,⟨491,78,154⟩,⟨492,0,55⟩,⟨493,0,76⟩,⟨493,77,152⟩,⟨494,0,57⟩,⟨495,0,75⟩,⟨495,76,150⟩,⟨496,0,59⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_25_ok : h2Chunk6_25.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_26 : List PosRun := [⟨497,0,73⟩,⟨497,74,147⟩,⟨498,0,60⟩,⟨499,0,72⟩,⟨499,73,145⟩,⟨500,0,61⟩,⟨501,0,71⟩,⟨501,72,142⟩,⟨502,0,62⟩,⟨503,0,69⟩,⟨503,70,139⟩,⟨504,0,63⟩,⟨505,0,68⟩,⟨505,69,136⟩,⟨506,0,64⟩,⟨507,0,66⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_26_ok : h2Chunk6_26.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Chunk6_27 : List PosRun := [⟨507,67,133⟩,⟨508,0,65⟩,⟨509,0,65⟩,⟨509,66,130⟩,⟨510,0,65⟩,⟨511,0,63⟩,⟨511,64,127⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk6_27_ok : h2Chunk6_27.all (directCheckCached h2CertifiedBox6) = true := by decide +kernel
def h2Certificate6 : List PosRun := ((((h2Chunk6_0 ++ (h2Chunk6_1 ++ h2Chunk6_2)) ++ ((h2Chunk6_3 ++ h2Chunk6_4) ++ (h2Chunk6_5 ++ h2Chunk6_6))) ++ ((h2Chunk6_7 ++ (h2Chunk6_8 ++ h2Chunk6_9)) ++ ((h2Chunk6_10 ++ h2Chunk6_11) ++ (h2Chunk6_12 ++ h2Chunk6_13)))) ++ (((h2Chunk6_14 ++ (h2Chunk6_15 ++ h2Chunk6_16)) ++ ((h2Chunk6_17 ++ h2Chunk6_18) ++ (h2Chunk6_19 ++ h2Chunk6_20))) ++ ((h2Chunk6_21 ++ (h2Chunk6_22 ++ h2Chunk6_23)) ++ ((h2Chunk6_24 ++ h2Chunk6_25) ++ (h2Chunk6_26 ++ h2Chunk6_27)))))

set_option maxHeartbeats 0 in
theorem h2Structure6 : (structurallyValid 0 h2Certificate6 && decide (25992 ≤ runCount h2Certificate6)) = true := by
  decide +kernel
theorem h2Verified6 : directVerify h2CertifiedBox6 h2Certificate6 = true := by
  have hc : h2Certificate6.all (directCheckCached h2CertifiedBox6) = true := by
    simp only [h2Certificate6,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h2Chunk6_0_ok,⟨h2Chunk6_1_ok,h2Chunk6_2_ok⟩⟩,⟨⟨h2Chunk6_3_ok,h2Chunk6_4_ok⟩,⟨h2Chunk6_5_ok,h2Chunk6_6_ok⟩⟩⟩,⟨⟨h2Chunk6_7_ok,⟨h2Chunk6_8_ok,h2Chunk6_9_ok⟩⟩,⟨⟨h2Chunk6_10_ok,h2Chunk6_11_ok⟩,⟨h2Chunk6_12_ok,h2Chunk6_13_ok⟩⟩⟩⟩,⟨⟨⟨h2Chunk6_14_ok,⟨h2Chunk6_15_ok,h2Chunk6_16_ok⟩⟩,⟨⟨h2Chunk6_17_ok,h2Chunk6_18_ok⟩,⟨h2Chunk6_19_ok,h2Chunk6_20_ok⟩⟩⟩,⟨⟨h2Chunk6_21_ok,⟨h2Chunk6_22_ok,h2Chunk6_23_ok⟩⟩,⟨⟨h2Chunk6_24_ok,h2Chunk6_25_ok⟩,⟨h2Chunk6_26_ok,h2Chunk6_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h2Structure6,Bool.true_and]
  have he : directCheckCached h2CertifiedBox6 = directCheck h2CertifiedBox6 := funext (directCheckCached_eq h2CertifiedBox6)
  exact (congrArg (fun f => h2Certificate6.all f = true) he).mp hc
def h2CertifiedBox7 : H4Box := h2Box 2 1 4 1 0 3
def h2Chunk7_0 : List PosRun := [⟨0,0,63⟩,⟨0,64,126⟩,⟨1,0,65⟩,⟨2,0,60⟩,⟨2,61,121⟩,⟨3,0,64⟩,⟨4,0,58⟩,⟨4,59,117⟩,⟨5,0,64⟩,⟨6,0,56⟩,⟨6,57,112⟩,⟨7,0,63⟩,⟨8,0,53⟩,⟨8,54,107⟩,⟨9,0,61⟩,⟨10,0,98⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_0_ok : h2Chunk7_0.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_1 : List PosRun := [⟨11,0,60⟩,⟨12,0,86⟩,⟨13,0,58⟩,⟨14,0,77⟩,⟨15,0,56⟩,⟨16,0,72⟩,⟨17,0,54⟩,⟨18,0,68⟩,⟨19,0,52⟩,⟨20,0,64⟩,⟨21,0,50⟩,⟨22,0,61⟩,⟨23,0,48⟩,⟨24,0,58⟩,⟨25,0,46⟩,⟨26,0,56⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_1_ok : h2Chunk7_1.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_2 : List PosRun := [⟨27,0,44⟩,⟨28,0,53⟩,⟨29,0,42⟩,⟨30,0,51⟩,⟨31,0,41⟩,⟨32,0,48⟩,⟨33,0,39⟩,⟨34,0,46⟩,⟨35,0,38⟩,⟨36,0,43⟩,⟨37,0,36⟩,⟨38,0,41⟩,⟨39,0,35⟩,⟨40,0,38⟩,⟨41,0,33⟩,⟨42,0,36⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_2_ok : h2Chunk7_2.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_3 : List PosRun := [⟨43,0,32⟩,⟨44,0,33⟩,⟨45,0,30⟩,⟨46,0,30⟩,⟨47,0,28⟩,⟨48,0,27⟩,⟨49,0,27⟩,⟨50,0,24⟩,⟨51,0,25⟩,⟨52,0,21⟩,⟨53,0,23⟩,⟨54,0,18⟩,⟨54,84,101⟩,⟨55,0,21⟩,⟨56,0,14⟩,⟨56,70,111⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_3_ok : h2Chunk7_3.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_4 : List PosRun := [⟨57,0,17⟩,⟨58,0,10⟩,⟨58,59,117⟩,⟨59,0,13⟩,⟨60,49,122⟩,⟨62,41,125⟩,⟨64,35,128⟩,⟨66,31,130⟩,⟨68,26,132⟩,⟨70,22,134⟩,⟨72,17,136⟩,⟨74,13,137⟩,⟨76,9,138⟩,⟨78,5,140⟩,⟨80,0,140⟩,⟨82,0,141⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_4_ok : h2Chunk7_4.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_5 : List PosRun := [⟨83,0,1⟩,⟨84,0,142⟩,⟨85,0,2⟩,⟨86,0,142⟩,⟨87,0,4⟩,⟨88,0,142⟩,⟨89,0,6⟩,⟨90,0,143⟩,⟨91,0,7⟩,⟨92,0,143⟩,⟨93,0,9⟩,⟨94,0,142⟩,⟨95,0,10⟩,⟨96,0,142⟩,⟨97,0,12⟩,⟨98,0,141⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_5_ok : h2Chunk7_5.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_6 : List PosRun := [⟨99,0,13⟩,⟨100,0,141⟩,⟨101,0,15⟩,⟨102,0,140⟩,⟨103,0,16⟩,⟨104,0,139⟩,⟨105,0,18⟩,⟨106,0,138⟩,⟨107,0,19⟩,⟨108,0,136⟩,⟨109,0,20⟩,⟨110,0,135⟩,⟨111,0,22⟩,⟨112,0,133⟩,⟨113,0,23⟩,⟨114,0,131⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_6_ok : h2Chunk7_6.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_7 : List PosRun := [⟨115,0,24⟩,⟨116,0,129⟩,⟨117,0,25⟩,⟨118,0,126⟩,⟨119,0,26⟩,⟨120,0,124⟩,⟨121,0,27⟩,⟨122,0,121⟩,⟨123,0,27⟩,⟨124,0,118⟩,⟨125,0,28⟩,⟨126,0,115⟩,⟨127,0,28⟩,⟨128,0,112⟩,⟨129,0,28⟩,⟨130,0,109⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_7_ok : h2Chunk7_7.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_8 : List PosRun := [⟨131,0,28⟩,⟨132,0,105⟩,⟨133,0,28⟩,⟨134,0,102⟩,⟨135,0,28⟩,⟨136,0,98⟩,⟨137,0,28⟩,⟨138,0,94⟩,⟨139,0,27⟩,⟨140,0,90⟩,⟨141,0,27⟩,⟨142,0,85⟩,⟨143,0,26⟩,⟨144,0,80⟩,⟨145,0,25⟩,⟨146,0,76⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_8_ok : h2Chunk7_8.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_9 : List PosRun := [⟨147,0,24⟩,⟨148,0,70⟩,⟨149,0,22⟩,⟨150,0,65⟩,⟨151,0,21⟩,⟨152,0,59⟩,⟨153,0,19⟩,⟨154,0,52⟩,⟨155,0,17⟩,⟨156,0,44⟩,⟨157,0,14⟩,⟨158,0,36⟩,⟨159,0,11⟩,⟨160,0,25⟩,⟨161,0,8⟩,⟨161,61,70⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_9_ok : h2Chunk7_9.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_10 : List PosRun := [⟨162,0,6⟩,⟨163,0,1⟩,⟨163,48,77⟩,⟨165,40,79⟩,⟨167,35,79⟩,⟨169,30,80⟩,⟨171,25,81⟩,⟨173,20,81⟩,⟨175,15,81⟩,⟨177,11,82⟩,⟨179,7,82⟩,⟨181,4,82⟩,⟨183,1,81⟩,⟨184,0,0⟩,⟨185,0,81⟩,⟨186,0,2⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_10_ok : h2Chunk7_10.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_11 : List PosRun := [⟨187,0,80⟩,⟨188,0,5⟩,⟨189,0,80⟩,⟨190,0,7⟩,⟨191,0,79⟩,⟨192,0,8⟩,⟨193,0,78⟩,⟨194,0,10⟩,⟨195,0,77⟩,⟨196,0,12⟩,⟨197,0,76⟩,⟨198,0,14⟩,⟨199,0,75⟩,⟨200,0,15⟩,⟨201,0,74⟩,⟨202,0,17⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_11_ok : h2Chunk7_11.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_12 : List PosRun := [⟨203,0,73⟩,⟨204,0,18⟩,⟨205,0,72⟩,⟨206,0,19⟩,⟨207,0,71⟩,⟨208,0,21⟩,⟨209,0,69⟩,⟨210,0,22⟩,⟨211,0,68⟩,⟨212,0,23⟩,⟨213,0,66⟩,⟨214,0,24⟩,⟨215,0,65⟩,⟨216,0,25⟩,⟨217,0,63⟩,⟨218,0,25⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_12_ok : h2Chunk7_12.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_13 : List PosRun := [⟨219,0,61⟩,⟨220,0,26⟩,⟨221,0,59⟩,⟨222,0,26⟩,⟨223,0,57⟩,⟨224,0,27⟩,⟨225,0,55⟩,⟨226,0,27⟩,⟨227,0,53⟩,⟨228,0,27⟩,⟨229,0,50⟩,⟨230,0,27⟩,⟨231,0,48⟩,⟨232,0,28⟩,⟨233,0,46⟩,⟨234,0,28⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_13_ok : h2Chunk7_13.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_14 : List PosRun := [⟨235,0,43⟩,⟨236,0,28⟩,⟨237,0,41⟩,⟨238,0,28⟩,⟨239,0,38⟩,⟨240,0,28⟩,⟨241,0,36⟩,⟨242,0,27⟩,⟨243,0,33⟩,⟨244,0,27⟩,⟨245,0,31⟩,⟨246,0,27⟩,⟨247,0,28⟩,⟨248,0,27⟩,⟨249,0,25⟩,⟨250,0,27⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_14_ok : h2Chunk7_14.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_15 : List PosRun := [⟨251,0,23⟩,⟨252,0,27⟩,⟨253,0,20⟩,⟨254,0,27⟩,⟨255,0,17⟩,⟨256,0,27⟩,⟨257,0,13⟩,⟨258,0,26⟩,⟨259,0,10⟩,⟨260,0,25⟩,⟨261,0,6⟩,⟨262,0,24⟩,⟨263,0,1⟩,⟨264,8,24⟩,⟨268,0,1⟩,⟨269,0,8⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_15_ok : h2Chunk7_15.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_16 : List PosRun := [⟨270,0,2⟩,⟨271,0,14⟩,⟨272,0,4⟩,⟨273,0,17⟩,⟨274,0,4⟩,⟨275,0,20⟩,⟨276,0,4⟩,⟨277,0,22⟩,⟨278,0,3⟩,⟨279,0,24⟩,⟨280,0,3⟩,⟨281,0,25⟩,⟨282,0,1⟩,⟨283,0,25⟩,⟨284,0,0⟩,⟨285,0,24⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_16_ok : h2Chunk7_16.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_17 : List PosRun := [⟨287,4,22⟩,⟨370,0,8⟩,⟨371,0,19⟩,⟨372,0,13⟩,⟨373,0,31⟩,⟨374,0,16⟩,⟨375,0,40⟩,⟨376,0,18⟩,⟨377,0,47⟩,⟨378,0,19⟩,⟨379,0,54⟩,⟨380,0,21⟩,⟨381,0,61⟩,⟨382,0,22⟩,⟨383,0,67⟩,⟨384,0,24⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_17_ok : h2Chunk7_17.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_18 : List PosRun := [⟨385,0,73⟩,⟨386,0,25⟩,⟨387,0,79⟩,⟨388,0,27⟩,⟨389,0,84⟩,⟨390,0,29⟩,⟨391,0,89⟩,⟨392,0,30⟩,⟨393,0,94⟩,⟨394,0,32⟩,⟨395,0,99⟩,⟨396,0,34⟩,⟨397,0,104⟩,⟨398,0,36⟩,⟨399,0,108⟩,⟨400,0,38⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_18_ok : h2Chunk7_18.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_19 : List PosRun := [⟨401,0,113⟩,⟨402,0,40⟩,⟨403,0,117⟩,⟨404,0,42⟩,⟨405,0,121⟩,⟨406,0,44⟩,⟨407,0,125⟩,⟨408,0,46⟩,⟨409,0,129⟩,⟨410,0,49⟩,⟨411,0,132⟩,⟨412,0,51⟩,⟨413,0,136⟩,⟨414,0,53⟩,⟨415,0,139⟩,⟨416,0,55⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_19_ok : h2Chunk7_19.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_20 : List PosRun := [⟨417,0,142⟩,⟨418,0,56⟩,⟨419,0,145⟩,⟨420,0,57⟩,⟨421,0,148⟩,⟨422,0,58⟩,⟨423,0,151⟩,⟨424,0,58⟩,⟨425,0,153⟩,⟨426,0,58⟩,⟨427,0,155⟩,⟨428,0,57⟩,⟨429,0,158⟩,⟨430,0,56⟩,⟨431,0,160⟩,⟨432,0,55⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_20_ok : h2Chunk7_20.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_21 : List PosRun := [⟨433,0,162⟩,⟨434,0,53⟩,⟨435,0,164⟩,⟨436,0,51⟩,⟨437,0,165⟩,⟨438,0,48⟩,⟨439,0,167⟩,⟨440,0,45⟩,⟨441,0,168⟩,⟨442,0,43⟩,⟨443,0,169⟩,⟨444,0,40⟩,⟨445,0,170⟩,⟨446,0,37⟩,⟨447,0,171⟩,⟨448,0,33⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_21_ok : h2Chunk7_21.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_22 : List PosRun := [⟨449,0,172⟩,⟨450,0,30⟩,⟨451,0,173⟩,⟨452,0,27⟩,⟨453,0,173⟩,⟨454,0,23⟩,⟨455,0,174⟩,⟨456,0,20⟩,⟨457,0,174⟩,⟨458,0,16⟩,⟨459,0,174⟩,⟨460,0,12⟩,⟨461,0,174⟩,⟨462,0,9⟩,⟨463,0,174⟩,⟨464,0,4⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_22_ok : h2Chunk7_22.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_23 : List PosRun := [⟨465,0,174⟩,⟨466,0,0⟩,⟨467,0,173⟩,⟨469,7,173⟩,⟨471,17,172⟩,⟨472,0,10⟩,⟨473,0,2⟩,⟨473,25,171⟩,⟨474,0,20⟩,⟨475,0,6⟩,⟨475,30,170⟩,⟨476,0,27⟩,⟨477,0,12⟩,⟨477,34,169⟩,⟨478,0,32⟩,⟨479,0,17⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_23_ok : h2Chunk7_23.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_24 : List PosRun := [⟨479,36,168⟩,⟨480,0,37⟩,⟨481,0,24⟩,⟨481,36,166⟩,⟨482,0,41⟩,⟨483,0,20⟩,⟨483,21,41⟩,⟨483,42,82⟩,⟨483,83,165⟩,⟨484,0,44⟩,⟨485,0,40⟩,⟨485,41,81⟩,⟨485,82,163⟩,⟨486,0,48⟩,⟨487,0,40⟩,⟨487,41,80⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_24_ok : h2Chunk7_24.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_25 : List PosRun := [⟨487,81,161⟩,⟨488,0,50⟩,⟨489,0,39⟩,⟨489,40,79⟩,⟨489,80,159⟩,⟨490,0,53⟩,⟨491,0,39⟩,⟨491,40,78⟩,⟨491,79,157⟩,⟨492,0,55⟩,⟨493,0,77⟩,⟨493,78,155⟩,⟨494,0,57⟩,⟨495,0,76⟩,⟨495,77,152⟩,⟨496,0,59⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_25_ok : h2Chunk7_25.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_26 : List PosRun := [⟨497,0,75⟩,⟨497,76,150⟩,⟨498,0,60⟩,⟨499,0,73⟩,⟨499,74,147⟩,⟨500,0,61⟩,⟨501,0,72⟩,⟨501,73,145⟩,⟨502,0,62⟩,⟨503,0,71⟩,⟨503,72,142⟩,⟨504,0,63⟩,⟨505,0,69⟩,⟨505,70,139⟩,⟨506,0,64⟩,⟨507,0,68⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_26_ok : h2Chunk7_26.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Chunk7_27 : List PosRun := [⟨507,69,136⟩,⟨508,0,65⟩,⟨509,0,66⟩,⟨509,67,132⟩,⟨510,0,65⟩,⟨511,0,64⟩,⟨511,65,129⟩]
set_option maxHeartbeats 0 in
theorem h2Chunk7_27_ok : h2Chunk7_27.all (directCheckCached h2CertifiedBox7) = true := by decide +kernel
def h2Certificate7 : List PosRun := ((((h2Chunk7_0 ++ (h2Chunk7_1 ++ h2Chunk7_2)) ++ ((h2Chunk7_3 ++ h2Chunk7_4) ++ (h2Chunk7_5 ++ h2Chunk7_6))) ++ ((h2Chunk7_7 ++ (h2Chunk7_8 ++ h2Chunk7_9)) ++ ((h2Chunk7_10 ++ h2Chunk7_11) ++ (h2Chunk7_12 ++ h2Chunk7_13)))) ++ (((h2Chunk7_14 ++ (h2Chunk7_15 ++ h2Chunk7_16)) ++ ((h2Chunk7_17 ++ h2Chunk7_18) ++ (h2Chunk7_19 ++ h2Chunk7_20))) ++ ((h2Chunk7_21 ++ (h2Chunk7_22 ++ h2Chunk7_23)) ++ ((h2Chunk7_24 ++ h2Chunk7_25) ++ (h2Chunk7_26 ++ h2Chunk7_27)))))

set_option maxHeartbeats 0 in
theorem h2Structure7 : (structurallyValid 0 h2Certificate7 && decide (25992 ≤ runCount h2Certificate7)) = true := by
  decide +kernel
theorem h2Verified7 : directVerify h2CertifiedBox7 h2Certificate7 = true := by
  have hc : h2Certificate7.all (directCheckCached h2CertifiedBox7) = true := by
    simp only [h2Certificate7,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨h2Chunk7_0_ok,⟨h2Chunk7_1_ok,h2Chunk7_2_ok⟩⟩,⟨⟨h2Chunk7_3_ok,h2Chunk7_4_ok⟩,⟨h2Chunk7_5_ok,h2Chunk7_6_ok⟩⟩⟩,⟨⟨h2Chunk7_7_ok,⟨h2Chunk7_8_ok,h2Chunk7_9_ok⟩⟩,⟨⟨h2Chunk7_10_ok,h2Chunk7_11_ok⟩,⟨h2Chunk7_12_ok,h2Chunk7_13_ok⟩⟩⟩⟩,⟨⟨⟨h2Chunk7_14_ok,⟨h2Chunk7_15_ok,h2Chunk7_16_ok⟩⟩,⟨⟨h2Chunk7_17_ok,h2Chunk7_18_ok⟩,⟨h2Chunk7_19_ok,h2Chunk7_20_ok⟩⟩⟩,⟨⟨h2Chunk7_21_ok,⟨h2Chunk7_22_ok,h2Chunk7_23_ok⟩⟩,⟨⟨h2Chunk7_24_ok,h2Chunk7_25_ok⟩,⟨h2Chunk7_26_ok,h2Chunk7_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,h2Structure7,Bool.true_and]
  have he : directCheckCached h2CertifiedBox7 = directCheck h2CertifiedBox7 := funext (directCheckCached_eq h2CertifiedBox7)
  exact (congrArg (fun f => h2Certificate7.all f = true) he).mp hc

theorem h2_proof : H2Local := by
  apply exact_H2_from_direct
  intro b hb
  have h : b = h2CertifiedBox0 ∨ b = h2CertifiedBox1 ∨ b = h2CertifiedBox2 ∨ b = h2CertifiedBox3 ∨ b = h2CertifiedBox4 ∨ b = h2CertifiedBox5 ∨ b = h2CertifiedBox6 ∨ b = h2CertifiedBox7 := by
    simpa only [h2Boxes,List.mem_cons,List.not_mem_nil,or_false,h2CertifiedBox0,h2CertifiedBox1,h2CertifiedBox2,h2CertifiedBox3,h2CertifiedBox4,h2CertifiedBox5,h2CertifiedBox6,h2CertifiedBox7] using hb
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨h2Certificate0,h2Verified0⟩
  · exact ⟨h2Certificate1,h2Verified1⟩
  · exact ⟨h2Certificate2,h2Verified2⟩
  · exact ⟨h2Certificate3,h2Verified3⟩
  · exact ⟨h2Certificate4,h2Verified4⟩
  · exact ⟨h2Certificate5,h2Verified5⟩
  · exact ⟨h2Certificate6,h2Verified6⟩
  · exact ⟨h2Certificate7,h2Verified7⟩
end DotErdos114
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 :=
  DotErdos114.h2_proof
