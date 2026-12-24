/- Erdős 114 H4: certified interval bounds and Bernstein positivity; AI-assisted. -/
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
def directBox0 : H4Box := anisoBox 2 2 2 0 0 0
def certificate0_0 : List PosRun := [⟨0,0,59⟩,⟨0,60,118⟩,⟨1,0,57⟩,⟨2,0,56⟩,⟨2,57,113⟩,⟨3,0,56⟩,⟨4,0,53⟩,⟨4,54,107⟩,⟨5,0,55⟩,⟨6,0,49⟩,⟨6,50,99⟩,⟨7,0,54⟩,⟨8,0,89⟩,⟨9,0,53⟩,⟨10,0,77⟩,⟨11,0,52⟩]
set_option maxHeartbeats 0 in
theorem certificate0_0_ok : certificate0_0.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_1 : List PosRun := [⟨12,0,70⟩,⟨13,0,50⟩,⟨14,0,65⟩,⟨15,0,49⟩,⟨16,0,62⟩,⟨17,0,47⟩,⟨18,0,59⟩,⟨19,0,46⟩,⟨20,0,57⟩,⟨21,0,45⟩,⟨22,0,54⟩,⟨23,0,43⟩,⟨24,0,52⟩,⟨25,0,42⟩,⟨26,0,50⟩,⟨27,0,41⟩]
set_option maxHeartbeats 0 in
theorem certificate0_1_ok : certificate0_1.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_2 : List PosRun := [⟨28,0,48⟩,⟨29,0,40⟩,⟨30,0,46⟩,⟨31,0,39⟩,⟨32,0,44⟩,⟨33,0,38⟩,⟨34,0,42⟩,⟨35,0,37⟩,⟨36,0,39⟩,⟨37,0,36⟩,⟨38,0,37⟩,⟨39,0,35⟩,⟨40,0,35⟩,⟨41,0,34⟩,⟨42,0,32⟩,⟨43,0,33⟩]
set_option maxHeartbeats 0 in
theorem certificate0_2_ok : certificate0_2.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_3 : List PosRun := [⟨44,0,30⟩,⟨45,0,32⟩,⟨46,0,28⟩,⟨47,0,31⟩,⟨48,0,25⟩,⟨49,0,30⟩,⟨50,0,23⟩,⟨51,0,28⟩,⟨52,0,20⟩,⟨52,86,96⟩,⟨53,0,27⟩,⟨54,0,17⟩,⟨54,72,108⟩,⟨55,0,24⟩,⟨56,0,14⟩,⟨56,63,114⟩]
set_option maxHeartbeats 0 in
theorem certificate0_3_ok : certificate0_3.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_4 : List PosRun := [⟨57,0,21⟩,⟨58,0,11⟩,⟨58,55,118⟩,⟨59,0,18⟩,⟨60,0,6⟩,⟨60,46,122⟩,⟨61,0,11⟩,⟨62,37,125⟩,⟨64,30,128⟩,⟨66,25,130⟩,⟨68,21,132⟩,⟨70,16,134⟩,⟨72,11,135⟩,⟨74,7,137⟩,⟨76,2,138⟩,⟨78,0,139⟩]
set_option maxHeartbeats 0 in
theorem certificate0_4_ok : certificate0_4.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_5 : List PosRun := [⟨79,0,0⟩,⟨80,0,139⟩,⟨81,0,3⟩,⟨82,0,140⟩,⟨83,0,5⟩,⟨84,0,141⟩,⟨85,0,8⟩,⟨86,0,141⟩,⟨87,0,10⟩,⟨88,0,141⟩,⟨89,0,12⟩,⟨90,0,141⟩,⟨91,0,15⟩,⟨92,0,141⟩,⟨93,0,17⟩,⟨94,0,141⟩]
set_option maxHeartbeats 0 in
theorem certificate0_5_ok : certificate0_5.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_6 : List PosRun := [⟨95,0,19⟩,⟨96,0,140⟩,⟨97,0,21⟩,⟨98,0,140⟩,⟨99,0,23⟩,⟨100,0,139⟩,⟨101,0,25⟩,⟨102,0,138⟩,⟨103,0,27⟩,⟨104,0,137⟩,⟨105,0,29⟩,⟨106,0,136⟩,⟨107,0,31⟩,⟨108,0,135⟩,⟨109,0,32⟩,⟨110,0,134⟩]
set_option maxHeartbeats 0 in
theorem certificate0_6_ok : certificate0_6.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_7 : List PosRun := [⟨111,0,34⟩,⟨112,0,132⟩,⟨113,0,36⟩,⟨114,0,130⟩,⟨115,0,37⟩,⟨116,0,128⟩,⟨117,0,38⟩,⟨118,0,126⟩,⟨119,0,39⟩,⟨120,0,123⟩,⟨121,0,39⟩,⟨122,0,121⟩,⟨123,0,40⟩,⟨124,0,118⟩,⟨125,0,40⟩,⟨126,0,115⟩]
set_option maxHeartbeats 0 in
theorem certificate0_7_ok : certificate0_7.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_8 : List PosRun := [⟨127,0,40⟩,⟨128,0,112⟩,⟨129,0,40⟩,⟨130,0,109⟩,⟨131,0,40⟩,⟨132,0,106⟩,⟨133,0,39⟩,⟨134,0,102⟩,⟨135,0,38⟩,⟨136,0,99⟩,⟨137,0,37⟩,⟨138,0,95⟩,⟨139,0,36⟩,⟨140,0,91⟩,⟨141,0,35⟩,⟨142,0,87⟩]
set_option maxHeartbeats 0 in
theorem certificate0_8_ok : certificate0_8.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_9 : List PosRun := [⟨143,0,33⟩,⟨144,0,82⟩,⟨145,0,31⟩,⟨146,0,78⟩,⟨147,0,29⟩,⟨148,0,73⟩,⟨149,0,26⟩,⟨150,0,67⟩,⟨151,0,24⟩,⟨152,0,62⟩,⟨153,0,21⟩,⟨154,0,56⟩,⟨155,0,19⟩,⟨156,0,49⟩,⟨157,0,16⟩,⟨157,70,74⟩]
set_option maxHeartbeats 0 in
theorem certificate0_9_ok : certificate0_9.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_10 : List PosRun := [⟨158,0,41⟩,⟨159,0,13⟩,⟨159,60,81⟩,⟨160,0,32⟩,⟨161,0,9⟩,⟨161,53,84⟩,⟨162,0,21⟩,⟨163,0,5⟩,⟨163,45,86⟩,⟨165,37,87⟩,⟨167,31,88⟩,⟨169,26,87⟩,⟨171,21,87⟩,⟨173,15,87⟩,⟨175,11,86⟩,⟨177,7,86⟩]
set_option maxHeartbeats 0 in
theorem certificate0_10_ok : certificate0_10.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_11 : List PosRun := [⟨179,3,85⟩,⟨181,0,85⟩,⟨182,0,2⟩,⟨183,0,84⟩,⟨184,0,4⟩,⟨185,0,84⟩,⟨186,0,6⟩,⟨187,0,83⟩,⟨188,0,9⟩,⟨189,0,82⟩,⟨190,0,11⟩,⟨191,0,81⟩,⟨192,0,13⟩,⟨193,0,80⟩,⟨194,0,14⟩,⟨195,0,79⟩]
set_option maxHeartbeats 0 in
theorem certificate0_11_ok : certificate0_11.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_12 : List PosRun := [⟨196,0,16⟩,⟨197,0,78⟩,⟨198,0,18⟩,⟨199,0,77⟩,⟨200,0,19⟩,⟨201,0,76⟩,⟨202,0,21⟩,⟨203,0,75⟩,⟨204,0,22⟩,⟨205,0,73⟩,⟨206,0,23⟩,⟨207,0,72⟩,⟨208,0,24⟩,⟨209,0,70⟩,⟨210,0,26⟩,⟨211,0,69⟩]
set_option maxHeartbeats 0 in
theorem certificate0_12_ok : certificate0_12.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_13 : List PosRun := [⟨212,0,27⟩,⟨213,0,67⟩,⟨214,0,28⟩,⟨215,0,66⟩,⟨216,0,28⟩,⟨217,0,64⟩,⟨218,0,29⟩,⟨219,0,62⟩,⟨220,0,29⟩,⟨221,0,60⟩,⟨222,0,30⟩,⟨223,0,58⟩,⟨224,0,30⟩,⟨225,0,55⟩,⟨226,0,30⟩,⟨227,0,53⟩]
set_option maxHeartbeats 0 in
theorem certificate0_13_ok : certificate0_13.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_14 : List PosRun := [⟨228,0,30⟩,⟨229,0,51⟩,⟨230,0,30⟩,⟨231,0,49⟩,⟨232,0,30⟩,⟨233,0,46⟩,⟨234,0,30⟩,⟨235,0,44⟩,⟨236,0,30⟩,⟨237,0,41⟩,⟨238,0,29⟩,⟨239,0,39⟩,⟨240,0,29⟩,⟨241,0,36⟩,⟨242,0,29⟩,⟨243,0,34⟩]
set_option maxHeartbeats 0 in
theorem certificate0_14_ok : certificate0_14.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_15 : List PosRun := [⟨244,0,28⟩,⟨245,0,31⟩,⟨246,0,28⟩,⟨247,0,28⟩,⟨248,0,27⟩,⟨249,0,26⟩,⟨250,0,27⟩,⟨251,0,23⟩,⟨252,0,26⟩,⟨253,0,20⟩,⟨254,0,26⟩,⟨255,0,17⟩,⟨256,0,25⟩,⟨257,0,14⟩,⟨258,0,24⟩,⟨259,0,11⟩]
set_option maxHeartbeats 0 in
theorem certificate0_15_ok : certificate0_15.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_16 : List PosRun := [⟨260,0,22⟩,⟨261,0,7⟩,⟨262,0,21⟩,⟨263,0,3⟩,⟨264,1,19⟩,⟨266,12,18⟩,⟨269,0,2⟩,⟨270,0,1⟩,⟨271,0,9⟩,⟨272,0,2⟩,⟨273,0,14⟩,⟨274,0,3⟩,⟨275,0,17⟩,⟨276,0,3⟩,⟨277,0,20⟩,⟨278,0,3⟩]
set_option maxHeartbeats 0 in
theorem certificate0_16_ok : certificate0_16.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_17 : List PosRun := [⟨279,0,22⟩,⟨280,0,2⟩,⟨281,0,23⟩,⟨282,0,1⟩,⟨283,0,23⟩,⟨285,0,22⟩,⟨287,6,19⟩,⟨338,40,43⟩,⟨340,34,50⟩,⟨342,32,54⟩,⟨344,31,58⟩,⟨346,30,61⟩,⟨348,30,64⟩,⟨350,30,66⟩,⟨352,30,69⟩,⟨354,31,71⟩]
set_option maxHeartbeats 0 in
theorem certificate0_17_ok : certificate0_17.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_18 : List PosRun := [⟨356,32,73⟩,⟨358,33,75⟩,⟨360,34,78⟩,⟨362,36,79⟩,⟨364,38,81⟩,⟨366,41,83⟩,⟨368,43,84⟩,⟨370,48,85⟩,⟨372,0,7⟩,⟨372,57,83⟩,⟨373,0,21⟩,⟨374,0,11⟩,⟨374,68,79⟩,⟨375,0,32⟩,⟨376,0,14⟩,⟨377,0,40⟩]
set_option maxHeartbeats 0 in
theorem certificate0_18_ok : certificate0_18.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_19 : List PosRun := [⟨378,0,16⟩,⟨379,0,48⟩,⟨380,0,19⟩,⟨381,0,55⟩,⟨382,0,21⟩,⟨383,0,62⟩,⟨384,0,23⟩,⟨385,0,68⟩,⟨386,0,26⟩,⟨387,0,73⟩,⟨388,0,28⟩,⟨389,0,79⟩,⟨390,0,31⟩,⟨391,0,84⟩,⟨392,0,34⟩,⟨393,0,89⟩]
set_option maxHeartbeats 0 in
theorem certificate0_19_ok : certificate0_19.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_20 : List PosRun := [⟨394,0,36⟩,⟨395,0,94⟩,⟨396,0,39⟩,⟨397,0,98⟩,⟨398,0,42⟩,⟨399,0,103⟩,⟨400,0,45⟩,⟨401,0,107⟩,⟨402,0,48⟩,⟨403,0,111⟩,⟨404,0,51⟩,⟨405,0,115⟩,⟨406,0,54⟩,⟨407,0,119⟩,⟨408,0,57⟩,⟨409,0,123⟩]
set_option maxHeartbeats 0 in
theorem certificate0_20_ok : certificate0_20.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_21 : List PosRun := [⟨410,0,59⟩,⟨411,0,126⟩,⟨412,0,62⟩,⟨413,0,129⟩,⟨414,0,63⟩,⟨415,0,133⟩,⟨416,0,65⟩,⟨417,0,136⟩,⟨418,0,66⟩,⟨419,0,139⟩,⟨420,0,66⟩,⟨421,0,141⟩,⟨422,0,66⟩,⟨423,0,144⟩,⟨424,0,65⟩,⟨425,0,146⟩]
set_option maxHeartbeats 0 in
theorem certificate0_21_ok : certificate0_21.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_22 : List PosRun := [⟨426,0,64⟩,⟨427,0,149⟩,⟨428,0,62⟩,⟨429,0,151⟩,⟨430,0,60⟩,⟨431,0,153⟩,⟨432,0,58⟩,⟨433,0,155⟩,⟨434,0,55⟩,⟨435,0,156⟩,⟨436,0,53⟩,⟨437,0,158⟩,⟨438,0,51⟩,⟨439,0,160⟩,⟨440,0,48⟩,⟨441,0,161⟩]
set_option maxHeartbeats 0 in
theorem certificate0_22_ok : certificate0_22.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_23 : List PosRun := [⟨442,0,46⟩,⟨443,0,162⟩,⟨444,0,43⟩,⟨445,0,163⟩,⟨446,0,40⟩,⟨447,0,164⟩,⟨448,0,37⟩,⟨449,0,165⟩,⟨450,0,34⟩,⟨451,0,166⟩,⟨452,0,31⟩,⟨453,0,167⟩,⟨454,0,28⟩,⟨455,0,167⟩,⟨456,0,24⟩,⟨457,0,167⟩]
set_option maxHeartbeats 0 in
theorem certificate0_23_ok : certificate0_23.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_24 : List PosRun := [⟨458,0,21⟩,⟨459,0,168⟩,⟨460,0,17⟩,⟨461,0,168⟩,⟨462,0,13⟩,⟨463,0,168⟩,⟨464,0,9⟩,⟨465,0,167⟩,⟨466,0,5⟩,⟨467,0,167⟩,⟨468,0,0⟩,⟨469,0,167⟩,⟨471,8,166⟩,⟨473,17,165⟩,⟨474,0,12⟩,⟨475,0,2⟩]
set_option maxHeartbeats 0 in
theorem certificate0_24_ok : certificate0_24.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_25 : List PosRun := [⟨475,24,164⟩,⟨476,0,20⟩,⟨477,0,7⟩,⟨477,29,163⟩,⟨478,0,26⟩,⟨479,0,13⟩,⟨479,31,162⟩,⟨480,0,32⟩,⟨481,0,19⟩,⟨481,32,160⟩,⟨482,0,36⟩,⟨483,0,19⟩,⟨483,20,39⟩,⟨483,40,79⟩,⟨483,80,159⟩,⟨484,0,39⟩]
set_option maxHeartbeats 0 in
theorem certificate0_25_ok : certificate0_25.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_26 : List PosRun := [⟨485,0,39⟩,⟨485,40,78⟩,⟨485,79,157⟩,⟨486,0,43⟩,⟨487,0,38⟩,⟨487,39,77⟩,⟨487,78,155⟩,⟨488,0,46⟩,⟨489,0,38⟩,⟨489,39,76⟩,⟨489,77,153⟩,⟨490,0,48⟩,⟨491,0,37⟩,⟨491,38,75⟩,⟨491,76,151⟩,⟨492,0,50⟩]
set_option maxHeartbeats 0 in
theorem certificate0_26_ok : certificate0_26.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_27 : List PosRun := [⟨493,0,74⟩,⟨493,75,149⟩,⟨494,0,52⟩,⟨495,0,73⟩,⟨495,74,146⟩,⟨496,0,53⟩,⟨497,0,72⟩,⟨497,73,144⟩,⟨498,0,55⟩,⟨499,0,70⟩,⟨499,71,141⟩,⟨500,0,56⟩,⟨501,0,69⟩,⟨501,70,138⟩,⟨502,0,57⟩,⟨503,0,68⟩]
set_option maxHeartbeats 0 in
theorem certificate0_27_ok : certificate0_27.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0_28 : List PosRun := [⟨503,69,136⟩]
set_option maxHeartbeats 0 in
theorem certificate0_28_ok : certificate0_28.all (directCheckCached directBox0) = true := by decide +kernel
def certificate0 : List PosRun := ((((certificate0_0 ++ (certificate0_1 ++ certificate0_2)) ++ ((certificate0_3 ++ certificate0_4) ++ (certificate0_5 ++ certificate0_6))) ++ ((certificate0_7 ++ (certificate0_8 ++ certificate0_9)) ++ ((certificate0_10 ++ certificate0_11) ++ (certificate0_12 ++ certificate0_13)))) ++ (((certificate0_14 ++ (certificate0_15 ++ certificate0_16)) ++ ((certificate0_17 ++ certificate0_18) ++ (certificate0_19 ++ certificate0_20))) ++ (((certificate0_21 ++ certificate0_22) ++ (certificate0_23 ++ certificate0_24)) ++ ((certificate0_25 ++ certificate0_26) ++ (certificate0_27 ++ certificate0_28)))))

set_option maxHeartbeats 0 in
theorem structure0 : (structurallyValid 0 certificate0 && decide (25992 ≤ runCount certificate0)) = true := by
  decide +kernel
theorem verified0 : directVerify directBox0 certificate0 = true := by
  have hc : certificate0.all (directCheckCached directBox0) = true := by
    simp only [certificate0,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨certificate0_0_ok,⟨certificate0_1_ok,certificate0_2_ok⟩⟩,⟨⟨certificate0_3_ok,certificate0_4_ok⟩,⟨certificate0_5_ok,certificate0_6_ok⟩⟩⟩,⟨⟨certificate0_7_ok,⟨certificate0_8_ok,certificate0_9_ok⟩⟩,⟨⟨certificate0_10_ok,certificate0_11_ok⟩,⟨certificate0_12_ok,certificate0_13_ok⟩⟩⟩⟩,⟨⟨⟨certificate0_14_ok,⟨certificate0_15_ok,certificate0_16_ok⟩⟩,⟨⟨certificate0_17_ok,certificate0_18_ok⟩,⟨certificate0_19_ok,certificate0_20_ok⟩⟩⟩,⟨⟨⟨certificate0_21_ok,certificate0_22_ok⟩,⟨certificate0_23_ok,certificate0_24_ok⟩⟩,⟨⟨certificate0_25_ok,certificate0_26_ok⟩,⟨certificate0_27_ok,certificate0_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,structure0,Bool.true_and]
  have he : directCheckCached directBox0 = directCheck directBox0 := funext (directCheckCached_eq directBox0)
  exact (congrArg (fun f => certificate0.all f = true) he).mp hc

def directBox1 : H4Box := anisoBox 2 2 2 0 0 1
def certificate1_0 : List PosRun := [⟨0,0,60⟩,⟨0,61,121⟩,⟨1,0,58⟩,⟨2,0,57⟩,⟨2,58,115⟩,⟨3,0,57⟩,⟨4,0,54⟩,⟨4,55,109⟩,⟨5,0,56⟩,⟨6,0,49⟩,⟨6,50,99⟩,⟨7,0,55⟩,⟨8,0,84⟩,⟨9,0,55⟩,⟨10,0,76⟩,⟨11,0,54⟩]
set_option maxHeartbeats 0 in
theorem certificate1_0_ok : certificate1_0.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_1 : List PosRun := [⟨12,0,70⟩,⟨13,0,53⟩,⟨14,0,67⟩,⟨15,0,51⟩,⟨16,0,64⟩,⟨17,0,50⟩,⟨18,0,62⟩,⟨19,0,49⟩,⟨20,0,59⟩,⟨21,0,48⟩,⟨22,0,57⟩,⟨23,0,47⟩,⟨24,0,55⟩,⟨25,0,45⟩,⟨26,0,53⟩,⟨27,0,44⟩]
set_option maxHeartbeats 0 in
theorem certificate1_1_ok : certificate1_1.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_2 : List PosRun := [⟨28,0,51⟩,⟨29,0,43⟩,⟨30,0,49⟩,⟨31,0,42⟩,⟨32,0,47⟩,⟨33,0,41⟩,⟨34,0,45⟩,⟨35,0,40⟩,⟨36,0,42⟩,⟨37,0,39⟩,⟨38,0,40⟩,⟨39,0,38⟩,⟨40,0,38⟩,⟨41,0,37⟩,⟨42,0,35⟩,⟨43,0,36⟩]
set_option maxHeartbeats 0 in
theorem certificate1_2_ok : certificate1_2.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_3 : List PosRun := [⟨44,0,33⟩,⟨45,0,35⟩,⟨46,0,30⟩,⟨47,0,34⟩,⟨48,0,28⟩,⟨49,0,32⟩,⟨50,0,25⟩,⟨51,0,30⟩,⟨52,0,22⟩,⟨52,87,103⟩,⟨53,0,28⟩,⟨54,0,19⟩,⟨54,74,113⟩,⟨55,0,26⟩,⟨56,0,16⟩,⟨56,65,119⟩]
set_option maxHeartbeats 0 in
theorem certificate1_3_ok : certificate1_3.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_4 : List PosRun := [⟨57,0,23⟩,⟨58,0,12⟩,⟨58,57,123⟩,⟨59,0,19⟩,⟨60,0,7⟩,⟨60,48,127⟩,⟨61,0,12⟩,⟨62,39,130⟩,⟨64,33,133⟩,⟨66,28,135⟩,⟨68,23,137⟩,⟨70,18,138⟩,⟨72,14,140⟩,⟨74,9,141⟩,⟨76,5,142⟩,⟨78,0,143⟩]
set_option maxHeartbeats 0 in
theorem certificate1_4_ok : certificate1_4.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_5 : List PosRun := [⟨80,0,144⟩,⟨81,0,1⟩,⟨82,0,144⟩,⟨83,0,4⟩,⟨84,0,145⟩,⟨85,0,6⟩,⟨86,0,145⟩,⟨87,0,9⟩,⟨88,0,145⟩,⟨89,0,11⟩,⟨90,0,145⟩,⟨91,0,13⟩,⟨92,0,145⟩,⟨93,0,15⟩,⟨94,0,145⟩,⟨95,0,17⟩]
set_option maxHeartbeats 0 in
theorem certificate1_5_ok : certificate1_5.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_6 : List PosRun := [⟨96,0,145⟩,⟨97,0,19⟩,⟨98,0,144⟩,⟨99,0,21⟩,⟨100,0,143⟩,⟨101,0,23⟩,⟨102,0,142⟩,⟨103,0,25⟩,⟨104,0,141⟩,⟨105,0,27⟩,⟨106,0,140⟩,⟨107,0,28⟩,⟨108,0,139⟩,⟨109,0,30⟩,⟨110,0,137⟩,⟨111,0,31⟩]
set_option maxHeartbeats 0 in
theorem certificate1_6_ok : certificate1_6.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_7 : List PosRun := [⟨112,0,136⟩,⟨113,0,33⟩,⟨114,0,134⟩,⟨115,0,34⟩,⟨116,0,132⟩,⟨117,0,35⟩,⟨118,0,129⟩,⟨119,0,36⟩,⟨120,0,127⟩,⟨121,0,36⟩,⟨122,0,124⟩,⟨123,0,37⟩,⟨124,0,122⟩,⟨125,0,37⟩,⟨126,0,119⟩,⟨127,0,37⟩]
set_option maxHeartbeats 0 in
theorem certificate1_7_ok : certificate1_7.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_8 : List PosRun := [⟨128,0,116⟩,⟨129,0,37⟩,⟨130,0,112⟩,⟨131,0,36⟩,⟨132,0,109⟩,⟨133,0,36⟩,⟨134,0,105⟩,⟨135,0,35⟩,⟨136,0,102⟩,⟨137,0,34⟩,⟨138,0,98⟩,⟨139,0,33⟩,⟨140,0,94⟩,⟨141,0,32⟩,⟨142,0,89⟩,⟨143,0,31⟩]
set_option maxHeartbeats 0 in
theorem certificate1_8_ok : certificate1_8.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_9 : List PosRun := [⟨144,0,85⟩,⟨145,0,29⟩,⟨146,0,80⟩,⟨147,0,27⟩,⟨148,0,75⟩,⟨149,0,25⟩,⟨150,0,70⟩,⟨151,0,23⟩,⟨152,0,64⟩,⟨153,0,21⟩,⟨154,0,58⟩,⟨155,0,19⟩,⟨156,0,51⟩,⟨157,0,16⟩,⟨158,0,43⟩,⟨159,0,13⟩]
set_option maxHeartbeats 0 in
theorem certificate1_9_ok : certificate1_9.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_10 : List PosRun := [⟨160,0,34⟩,⟨161,0,10⟩,⟨161,65,70⟩,⟨162,0,22⟩,⟨163,0,6⟩,⟨163,53,77⟩,⟨165,43,80⟩,⟨167,37,81⟩,⟨169,33,81⟩,⟨171,28,80⟩,⟨173,23,80⟩,⟨175,19,80⟩,⟨177,15,79⟩,⟨179,11,79⟩,⟨181,8,78⟩,⟨183,5,78⟩]
set_option maxHeartbeats 0 in
theorem certificate1_10_ok : certificate1_10.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_11 : List PosRun := [⟨185,2,78⟩,⟨186,0,0⟩,⟨187,0,77⟩,⟨188,0,2⟩,⟨189,0,76⟩,⟨190,0,4⟩,⟨191,0,76⟩,⟨192,0,6⟩,⟨193,0,75⟩,⟨194,0,7⟩,⟨195,0,74⟩,⟨196,0,9⟩,⟨197,0,73⟩,⟨198,0,10⟩,⟨199,0,72⟩,⟨200,0,12⟩]
set_option maxHeartbeats 0 in
theorem certificate1_11_ok : certificate1_11.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_12 : List PosRun := [⟨201,0,71⟩,⟨202,0,13⟩,⟨203,0,69⟩,⟨204,0,15⟩,⟨205,0,68⟩,⟨206,0,16⟩,⟨207,0,67⟩,⟨208,0,17⟩,⟨209,0,65⟩,⟨210,0,18⟩,⟨211,0,64⟩,⟨212,0,19⟩,⟨213,0,63⟩,⟨214,0,20⟩,⟨215,0,61⟩,⟨216,0,21⟩]
set_option maxHeartbeats 0 in
theorem certificate1_12_ok : certificate1_12.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_13 : List PosRun := [⟨217,0,59⟩,⟨218,0,22⟩,⟨219,0,57⟩,⟨220,0,22⟩,⟨221,0,55⟩,⟨222,0,22⟩,⟨223,0,53⟩,⟨224,0,23⟩,⟨225,0,51⟩,⟨226,0,23⟩,⟨227,0,49⟩,⟨228,0,23⟩,⟨229,0,47⟩,⟨230,0,23⟩,⟨231,0,45⟩,⟨232,0,23⟩]
set_option maxHeartbeats 0 in
theorem certificate1_13_ok : certificate1_13.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_14 : List PosRun := [⟨233,0,43⟩,⟨234,0,23⟩,⟨235,0,40⟩,⟨236,0,23⟩,⟨237,0,38⟩,⟨238,0,23⟩,⟨239,0,36⟩,⟨240,0,23⟩,⟨241,0,33⟩,⟨242,0,23⟩,⟨243,0,31⟩,⟨244,0,22⟩,⟨245,0,28⟩,⟨246,0,22⟩,⟨247,0,26⟩,⟨248,0,22⟩]
set_option maxHeartbeats 0 in
theorem certificate1_14_ok : certificate1_14.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_15 : List PosRun := [⟨249,0,23⟩,⟨250,0,21⟩,⟨251,0,21⟩,⟨252,0,21⟩,⟨253,0,18⟩,⟨254,0,21⟩,⟨255,0,15⟩,⟨256,0,20⟩,⟨257,0,12⟩,⟨258,0,19⟩,⟨259,0,9⟩,⟨260,0,17⟩,⟨261,0,5⟩,⟨262,0,15⟩,⟨263,0,1⟩,⟨269,0,2⟩]
set_option maxHeartbeats 0 in
theorem certificate1_15_ok : certificate1_15.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_16 : List PosRun := [⟨270,0,1⟩,⟨271,0,10⟩,⟨272,0,2⟩,⟨273,0,14⟩,⟨274,0,3⟩,⟨275,0,18⟩,⟨276,0,3⟩,⟨277,0,21⟩,⟨278,0,2⟩,⟨279,0,22⟩,⟨280,0,2⟩,⟨281,0,23⟩,⟨282,0,0⟩,⟨283,0,24⟩,⟨285,0,23⟩,⟨287,8,19⟩]
set_option maxHeartbeats 0 in
theorem certificate1_16_ok : certificate1_16.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_17 : List PosRun := [⟨358,51,61⟩,⟨360,50,65⟩,⟨362,51,68⟩,⟨364,52,70⟩,⟨366,53,72⟩,⟨368,54,74⟩,⟨370,61,73⟩,⟨372,0,8⟩,⟨373,0,22⟩,⟨374,0,13⟩,⟨375,0,33⟩,⟨376,0,15⟩,⟨377,0,42⟩,⟨378,0,18⟩,⟨379,0,50⟩,⟨380,0,20⟩]
set_option maxHeartbeats 0 in
theorem certificate1_17_ok : certificate1_17.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_18 : List PosRun := [⟨381,0,57⟩,⟨382,0,22⟩,⟨383,0,64⟩,⟨384,0,24⟩,⟨385,0,70⟩,⟨386,0,26⟩,⟨387,0,76⟩,⟨388,0,28⟩,⟨389,0,81⟩,⟨390,0,31⟩,⟨391,0,87⟩,⟨392,0,33⟩,⟨393,0,92⟩,⟨394,0,35⟩,⟨395,0,97⟩,⟨396,0,37⟩]
set_option maxHeartbeats 0 in
theorem certificate1_18_ok : certificate1_18.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_19 : List PosRun := [⟨397,0,102⟩,⟨398,0,40⟩,⟨399,0,106⟩,⟨400,0,42⟩,⟨401,0,110⟩,⟨402,0,44⟩,⟨403,0,115⟩,⟨404,0,47⟩,⟨405,0,119⟩,⟨406,0,49⟩,⟨407,0,122⟩,⟨408,0,51⟩,⟨409,0,126⟩,⟨410,0,54⟩,⟨411,0,130⟩,⟨412,0,56⟩]
set_option maxHeartbeats 0 in
theorem certificate1_19_ok : certificate1_19.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_20 : List PosRun := [⟨413,0,133⟩,⟨414,0,58⟩,⟨415,0,136⟩,⟨416,0,59⟩,⟨417,0,139⟩,⟨418,0,61⟩,⟨419,0,142⟩,⟨420,0,62⟩,⟨421,0,145⟩,⟨422,0,62⟩,⟨423,0,148⟩,⟨424,0,61⟩,⟨425,0,150⟩,⟨426,0,60⟩,⟨427,0,153⟩,⟨428,0,58⟩]
set_option maxHeartbeats 0 in
theorem certificate1_20_ok : certificate1_20.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_21 : List PosRun := [⟨429,0,155⟩,⟨430,0,57⟩,⟨431,0,157⟩,⟨432,0,55⟩,⟨433,0,159⟩,⟨434,0,53⟩,⟨435,0,161⟩,⟨436,0,51⟩,⟨437,0,162⟩,⟨438,0,48⟩,⟨439,0,164⟩,⟨440,0,46⟩,⟨441,0,165⟩,⟨442,0,43⟩,⟨443,0,167⟩,⟨444,0,41⟩]
set_option maxHeartbeats 0 in
theorem certificate1_21_ok : certificate1_21.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_22 : List PosRun := [⟨445,0,168⟩,⟨446,0,38⟩,⟨447,0,169⟩,⟨448,0,35⟩,⟨449,0,170⟩,⟨450,0,32⟩,⟨451,0,170⟩,⟨452,0,29⟩,⟨453,0,171⟩,⟨454,0,26⟩,⟨455,0,171⟩,⟨456,0,23⟩,⟨457,0,172⟩,⟨458,0,19⟩,⟨459,0,172⟩,⟨460,0,16⟩]
set_option maxHeartbeats 0 in
theorem certificate1_22_ok : certificate1_22.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_23 : List PosRun := [⟨461,0,172⟩,⟨462,0,12⟩,⟨463,0,172⟩,⟨464,0,8⟩,⟨465,0,172⟩,⟨466,0,4⟩,⟨467,0,172⟩,⟨469,0,171⟩,⟨471,9,171⟩,⟨473,19,170⟩,⟨474,0,12⟩,⟨475,0,2⟩,⟨475,26,169⟩,⟨476,0,21⟩,⟨477,0,7⟩,⟨477,31,167⟩]
set_option maxHeartbeats 0 in
theorem certificate1_23_ok : certificate1_23.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_24 : List PosRun := [⟨478,0,27⟩,⟨479,0,12⟩,⟨479,34,166⟩,⟨480,0,32⟩,⟨481,0,18⟩,⟨481,35,165⟩,⟨482,0,36⟩,⟨483,0,25⟩,⟨483,35,163⟩,⟨484,0,40⟩,⟨485,0,20⟩,⟨485,21,40⟩,⟨485,41,80⟩,⟨485,81,161⟩,⟨486,0,43⟩,⟨487,0,39⟩]
set_option maxHeartbeats 0 in
theorem certificate1_24_ok : certificate1_24.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_25 : List PosRun := [⟨487,40,79⟩,⟨487,80,159⟩,⟨488,0,46⟩,⟨489,0,39⟩,⟨489,40,78⟩,⟨489,79,157⟩,⟨490,0,48⟩,⟨491,0,38⟩,⟨491,39,77⟩,⟨491,78,155⟩,⟨492,0,50⟩,⟨493,0,38⟩,⟨493,39,76⟩,⟨493,77,153⟩,⟨494,0,52⟩,⟨495,0,37⟩]
set_option maxHeartbeats 0 in
theorem certificate1_25_ok : certificate1_25.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_26 : List PosRun := [⟨495,38,75⟩,⟨495,76,151⟩,⟨496,0,53⟩,⟨497,0,74⟩,⟨497,75,148⟩,⟨498,0,55⟩,⟨499,0,72⟩,⟨499,73,145⟩,⟨500,0,56⟩,⟨501,0,71⟩,⟨501,72,142⟩,⟨502,0,56⟩,⟨503,0,69⟩,⟨503,70,139⟩,⟨504,0,57⟩,⟨505,0,68⟩]
set_option maxHeartbeats 0 in
theorem certificate1_26_ok : certificate1_26.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1_27 : List PosRun := [⟨505,69,136⟩,⟨506,0,57⟩,⟨507,0,66⟩,⟨507,67,133⟩,⟨508,0,58⟩,⟨509,0,64⟩,⟨509,65,129⟩,⟨510,0,58⟩,⟨511,0,62⟩,⟨511,63,125⟩]
set_option maxHeartbeats 0 in
theorem certificate1_27_ok : certificate1_27.all (directCheckCached directBox1) = true := by decide +kernel
def certificate1 : List PosRun := ((((certificate1_0 ++ (certificate1_1 ++ certificate1_2)) ++ ((certificate1_3 ++ certificate1_4) ++ (certificate1_5 ++ certificate1_6))) ++ ((certificate1_7 ++ (certificate1_8 ++ certificate1_9)) ++ ((certificate1_10 ++ certificate1_11) ++ (certificate1_12 ++ certificate1_13)))) ++ (((certificate1_14 ++ (certificate1_15 ++ certificate1_16)) ++ ((certificate1_17 ++ certificate1_18) ++ (certificate1_19 ++ certificate1_20))) ++ ((certificate1_21 ++ (certificate1_22 ++ certificate1_23)) ++ ((certificate1_24 ++ certificate1_25) ++ (certificate1_26 ++ certificate1_27)))))

set_option maxHeartbeats 0 in
theorem structure1 : (structurallyValid 0 certificate1 && decide (25992 ≤ runCount certificate1)) = true := by
  decide +kernel
theorem verified1 : directVerify directBox1 certificate1 = true := by
  have hc : certificate1.all (directCheckCached directBox1) = true := by
    simp only [certificate1,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨certificate1_0_ok,⟨certificate1_1_ok,certificate1_2_ok⟩⟩,⟨⟨certificate1_3_ok,certificate1_4_ok⟩,⟨certificate1_5_ok,certificate1_6_ok⟩⟩⟩,⟨⟨certificate1_7_ok,⟨certificate1_8_ok,certificate1_9_ok⟩⟩,⟨⟨certificate1_10_ok,certificate1_11_ok⟩,⟨certificate1_12_ok,certificate1_13_ok⟩⟩⟩⟩,⟨⟨⟨certificate1_14_ok,⟨certificate1_15_ok,certificate1_16_ok⟩⟩,⟨⟨certificate1_17_ok,certificate1_18_ok⟩,⟨certificate1_19_ok,certificate1_20_ok⟩⟩⟩,⟨⟨certificate1_21_ok,⟨certificate1_22_ok,certificate1_23_ok⟩⟩,⟨⟨certificate1_24_ok,certificate1_25_ok⟩,⟨certificate1_26_ok,certificate1_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,structure1,Bool.true_and]
  have he : directCheckCached directBox1 = directCheck directBox1 := funext (directCheckCached_eq directBox1)
  exact (congrArg (fun f => certificate1.all f = true) he).mp hc

def directBox2 : H4Box := anisoBox 2 2 2 0 1 0
def certificate2_0 : List PosRun := [⟨0,0,55⟩,⟨0,56,110⟩,⟨1,0,52⟩,⟨2,0,51⟩,⟨2,52,103⟩,⟨3,0,51⟩,⟨4,0,76⟩,⟨5,0,50⟩,⟨6,0,67⟩,⟨7,0,49⟩,⟨8,0,63⟩,⟨9,0,49⟩,⟨10,0,61⟩,⟨11,0,48⟩,⟨12,0,59⟩,⟨13,0,47⟩]
set_option maxHeartbeats 0 in
theorem certificate2_0_ok : certificate2_0.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_1 : List PosRun := [⟨14,0,56⟩,⟨15,0,46⟩,⟨16,0,55⟩,⟨17,0,46⟩,⟨18,0,53⟩,⟨19,0,45⟩,⟨20,0,51⟩,⟨21,0,44⟩,⟨22,0,50⟩,⟨23,0,43⟩,⟨24,0,48⟩,⟨25,0,43⟩,⟨26,0,46⟩,⟨27,0,42⟩,⟨28,0,45⟩,⟨29,0,41⟩]
set_option maxHeartbeats 0 in
theorem certificate2_1_ok : certificate2_1.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_2 : List PosRun := [⟨30,0,42⟩,⟨31,0,41⟩,⟨32,0,40⟩,⟨33,0,40⟩,⟨34,0,39⟩,⟨35,0,39⟩,⟨36,0,37⟩,⟨37,0,39⟩,⟨38,0,35⟩,⟨39,0,38⟩,⟨40,0,32⟩,⟨41,0,37⟩,⟨42,0,30⟩,⟨43,0,36⟩,⟨44,0,28⟩,⟨45,0,35⟩]
set_option maxHeartbeats 0 in
theorem certificate2_2_ok : certificate2_2.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_3 : List PosRun := [⟨46,0,26⟩,⟨47,0,34⟩,⟨48,0,23⟩,⟨49,0,32⟩,⟨50,0,21⟩,⟨50,83,104⟩,⟨51,0,31⟩,⟨52,0,18⟩,⟨52,73,112⟩,⟨53,0,29⟩,⟨54,0,16⟩,⟨54,65,118⟩,⟨55,0,26⟩,⟨56,0,13⟩,⟨56,58,122⟩,⟨57,0,23⟩]
set_option maxHeartbeats 0 in
theorem certificate2_3_ok : certificate2_3.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_4 : List PosRun := [⟨58,0,10⟩,⟨58,50,125⟩,⟨59,0,19⟩,⟨60,0,5⟩,⟨60,42,128⟩,⟨61,0,12⟩,⟨62,34,131⟩,⟨64,27,134⟩,⟨66,22,136⟩,⟨68,17,137⟩,⟨70,12,139⟩,⟨72,7,140⟩,⟨74,2,141⟩,⟨76,0,142⟩,⟨77,0,0⟩,⟨78,0,142⟩]
set_option maxHeartbeats 0 in
theorem certificate2_4_ok : certificate2_4.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_5 : List PosRun := [⟨79,0,3⟩,⟨80,0,143⟩,⟨81,0,6⟩,⟨82,0,144⟩,⟨83,0,8⟩,⟨84,0,144⟩,⟨85,0,11⟩,⟨86,0,144⟩,⟨87,0,13⟩,⟨88,0,144⟩,⟨89,0,16⟩,⟨90,0,144⟩,⟨91,0,18⟩,⟨92,0,144⟩,⟨93,0,20⟩,⟨94,0,143⟩]
set_option maxHeartbeats 0 in
theorem certificate2_5_ok : certificate2_5.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_6 : List PosRun := [⟨95,0,23⟩,⟨96,0,143⟩,⟨97,0,25⟩,⟨98,0,142⟩,⟨99,0,27⟩,⟨100,0,142⟩,⟨101,0,29⟩,⟨102,0,141⟩,⟨103,0,31⟩,⟨104,0,140⟩,⟨105,0,33⟩,⟨106,0,138⟩,⟨107,0,35⟩,⟨108,0,137⟩,⟨109,0,37⟩,⟨110,0,135⟩]
set_option maxHeartbeats 0 in
theorem certificate2_6_ok : certificate2_6.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_7 : List PosRun := [⟨111,0,39⟩,⟨112,0,134⟩,⟨113,0,41⟩,⟨114,0,132⟩,⟨115,0,42⟩,⟨116,0,130⟩,⟨117,0,43⟩,⟨118,0,127⟩,⟨119,0,44⟩,⟨120,0,125⟩,⟨121,0,44⟩,⟨122,0,122⟩,⟨123,0,45⟩,⟨124,0,119⟩,⟨125,0,45⟩,⟨126,0,117⟩]
set_option maxHeartbeats 0 in
theorem certificate2_7_ok : certificate2_7.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_8 : List PosRun := [⟨127,0,45⟩,⟨128,0,114⟩,⟨129,0,45⟩,⟨130,0,110⟩,⟨131,0,44⟩,⟨132,0,107⟩,⟨133,0,43⟩,⟨134,0,103⟩,⟨135,0,42⟩,⟨136,0,100⟩,⟨137,0,41⟩,⟨138,0,96⟩,⟨139,0,39⟩,⟨140,0,92⟩,⟨141,0,37⟩,⟨142,0,87⟩]
set_option maxHeartbeats 0 in
theorem certificate2_8_ok : certificate2_8.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_9 : List PosRun := [⟨143,0,35⟩,⟨144,0,83⟩,⟨145,0,33⟩,⟨146,0,78⟩,⟨147,0,30⟩,⟨148,0,73⟩,⟨149,0,28⟩,⟨150,0,68⟩,⟨151,0,25⟩,⟨152,0,62⟩,⟨153,0,22⟩,⟨154,0,56⟩,⟨155,0,19⟩,⟨156,0,49⟩,⟨157,0,16⟩,⟨157,64,80⟩]
set_option maxHeartbeats 0 in
theorem certificate2_9_ok : certificate2_9.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_10 : List PosRun := [⟨158,0,42⟩,⟨159,0,13⟩,⟨159,58,83⟩,⟨160,0,33⟩,⟨161,0,9⟩,⟨161,52,85⟩,⟨162,0,21⟩,⟨163,0,5⟩,⟨163,45,87⟩,⟨165,37,88⟩,⟨167,31,87⟩,⟨169,26,87⟩,⟨171,21,86⟩,⟨173,16,86⟩,⟨175,12,85⟩,⟨177,8,84⟩]
set_option maxHeartbeats 0 in
theorem certificate2_10_ok : certificate2_10.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_11 : List PosRun := [⟨179,4,84⟩,⟨181,1,83⟩,⟨182,0,0⟩,⟨183,0,82⟩,⟨184,0,3⟩,⟨185,0,81⟩,⟨186,0,5⟩,⟨187,0,81⟩,⟨188,0,7⟩,⟨189,0,80⟩,⟨190,0,8⟩,⟨191,0,79⟩,⟨192,0,10⟩,⟨193,0,78⟩,⟨194,0,12⟩,⟨195,0,76⟩]
set_option maxHeartbeats 0 in
theorem certificate2_11_ok : certificate2_11.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_12 : List PosRun := [⟨196,0,13⟩,⟨197,0,75⟩,⟨198,0,15⟩,⟨199,0,74⟩,⟨200,0,16⟩,⟨201,0,72⟩,⟨202,0,17⟩,⟨203,0,71⟩,⟨204,0,18⟩,⟨205,0,70⟩,⟨206,0,19⟩,⟨207,0,68⟩,⟨208,0,20⟩,⟨209,0,66⟩,⟨210,0,21⟩,⟨211,0,65⟩]
set_option maxHeartbeats 0 in
theorem certificate2_12_ok : certificate2_12.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_13 : List PosRun := [⟨212,0,22⟩,⟨213,0,63⟩,⟨214,0,22⟩,⟨215,0,61⟩,⟨216,0,23⟩,⟨217,0,59⟩,⟨218,0,23⟩,⟨219,0,57⟩,⟨220,0,23⟩,⟨221,0,55⟩,⟨222,0,23⟩,⟨223,0,53⟩,⟨224,0,23⟩,⟨225,0,50⟩,⟨226,0,23⟩,⟨227,0,48⟩]
set_option maxHeartbeats 0 in
theorem certificate2_13_ok : certificate2_13.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_14 : List PosRun := [⟨228,0,23⟩,⟨229,0,46⟩,⟨230,0,23⟩,⟨231,0,43⟩,⟨232,0,22⟩,⟨233,0,41⟩,⟨234,0,22⟩,⟨235,0,38⟩,⟨236,0,21⟩,⟨237,0,36⟩,⟨238,0,21⟩,⟨239,0,33⟩,⟨240,0,20⟩,⟨241,0,31⟩,⟨242,0,20⟩,⟨243,0,28⟩]
set_option maxHeartbeats 0 in
theorem certificate2_14_ok : certificate2_14.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_15 : List PosRun := [⟨244,0,19⟩,⟨245,0,26⟩,⟨246,0,18⟩,⟨247,0,23⟩,⟨248,0,17⟩,⟨249,0,20⟩,⟨250,0,17⟩,⟨251,0,17⟩,⟨252,0,16⟩,⟨253,0,15⟩,⟨254,0,15⟩,⟨255,0,12⟩,⟨256,0,14⟩,⟨257,0,9⟩,⟨258,0,12⟩,⟨259,0,5⟩]
set_option maxHeartbeats 0 in
theorem certificate2_15_ok : certificate2_15.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_16 : List PosRun := [⟨260,0,9⟩,⟨261,0,1⟩,⟨269,0,1⟩,⟨270,0,0⟩,⟨271,0,8⟩,⟨272,0,0⟩,⟨273,0,12⟩,⟨274,0,0⟩,⟨275,0,15⟩,⟨276,0,0⟩,⟨277,0,16⟩,⟨278,0,0⟩,⟨279,0,17⟩,⟨281,1,16⟩,⟨318,24,38⟩,⟨320,21,42⟩]
set_option maxHeartbeats 0 in
theorem certificate2_16_ok : certificate2_16.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_17 : List PosRun := [⟨322,19,46⟩,⟨324,18,49⟩,⟨326,17,52⟩,⟨328,16,55⟩,⟨330,15,57⟩,⟨332,15,60⟩,⟨334,15,62⟩,⟨336,15,64⟩,⟨338,15,66⟩,⟨340,15,68⟩,⟨342,15,70⟩,⟨344,16,72⟩,⟨346,17,74⟩,⟨348,18,76⟩,⟨350,19,78⟩,⟨352,20,79⟩]
set_option maxHeartbeats 0 in
theorem certificate2_17_ok : certificate2_17.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_18 : List PosRun := [⟨354,22,81⟩,⟨356,23,83⟩,⟨358,25,84⟩,⟨360,27,86⟩,⟨362,30,87⟩,⟨364,33,88⟩,⟨366,36,90⟩,⟨368,39,91⟩,⟨370,44,91⟩,⟨372,0,7⟩,⟨372,53,90⟩,⟨373,0,21⟩,⟨374,0,11⟩,⟨374,61,88⟩,⟨375,0,32⟩,⟨376,0,14⟩]
set_option maxHeartbeats 0 in
theorem certificate2_18_ok : certificate2_18.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_19 : List PosRun := [⟨376,69,86⟩,⟨377,0,41⟩,⟨378,0,16⟩,⟨379,0,49⟩,⟨380,0,19⟩,⟨381,0,56⟩,⟨382,0,22⟩,⟨383,0,62⟩,⟨384,0,24⟩,⟨385,0,68⟩,⟨386,0,27⟩,⟨387,0,74⟩,⟨388,0,30⟩,⟨389,0,80⟩,⟨390,0,33⟩,⟨391,0,85⟩]
set_option maxHeartbeats 0 in
theorem certificate2_19_ok : certificate2_19.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_20 : List PosRun := [⟨392,0,36⟩,⟨393,0,90⟩,⟨394,0,39⟩,⟨395,0,95⟩,⟨396,0,42⟩,⟨397,0,99⟩,⟨398,0,45⟩,⟨399,0,104⟩,⟨400,0,49⟩,⟨401,0,108⟩,⟨402,0,52⟩,⟨403,0,112⟩,⟨404,0,55⟩,⟨405,0,116⟩,⟨406,0,58⟩,⟨407,0,120⟩]
set_option maxHeartbeats 0 in
theorem certificate2_20_ok : certificate2_20.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_21 : List PosRun := [⟨408,0,61⟩,⟨409,0,123⟩,⟨410,0,63⟩,⟨411,0,127⟩,⟨412,0,65⟩,⟨413,0,130⟩,⟨414,0,67⟩,⟨415,0,133⟩,⟨416,0,68⟩,⟨417,0,136⟩,⟨418,0,68⟩,⟨419,0,139⟩,⟨420,0,67⟩,⟨421,0,141⟩,⟨422,0,66⟩,⟨423,0,144⟩]
set_option maxHeartbeats 0 in
theorem certificate2_21_ok : certificate2_21.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_22 : List PosRun := [⟨424,0,64⟩,⟨425,0,146⟩,⟨426,0,62⟩,⟨427,0,148⟩,⟨428,0,60⟩,⟨429,0,150⟩,⟨430,0,58⟩,⟨431,0,152⟩,⟨432,0,56⟩,⟨433,0,154⟩,⟨434,0,53⟩,⟨435,0,156⟩,⟨436,0,51⟩,⟨437,0,157⟩,⟨438,0,49⟩,⟨439,0,159⟩]
set_option maxHeartbeats 0 in
theorem certificate2_22_ok : certificate2_22.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_23 : List PosRun := [⟨440,0,46⟩,⟨441,0,160⟩,⟨442,0,44⟩,⟨443,0,161⟩,⟨444,0,41⟩,⟨445,0,162⟩,⟨446,0,38⟩,⟨447,0,163⟩,⟨448,0,35⟩,⟨449,0,164⟩,⟨450,0,32⟩,⟨451,0,165⟩,⟨452,0,29⟩,⟨453,0,165⟩,⟨454,0,26⟩,⟨455,0,166⟩]
set_option maxHeartbeats 0 in
theorem certificate2_23_ok : certificate2_23.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_24 : List PosRun := [⟨456,0,23⟩,⟨457,0,166⟩,⟨458,0,19⟩,⟨459,0,166⟩,⟨460,0,16⟩,⟨461,0,166⟩,⟨462,0,12⟩,⟨463,0,166⟩,⟨464,0,8⟩,⟨465,0,166⟩,⟨466,0,4⟩,⟨467,0,165⟩,⟨468,0,0⟩,⟨469,0,165⟩,⟨471,8,164⟩,⟨473,18,163⟩]
set_option maxHeartbeats 0 in
theorem certificate2_24_ok : certificate2_24.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_25 : List PosRun := [⟨474,0,11⟩,⟨475,0,2⟩,⟨475,25,162⟩,⟨476,0,20⟩,⟨477,0,7⟩,⟨477,29,161⟩,⟨478,0,25⟩,⟨479,0,12⟩,⟨479,32,159⟩,⟨480,0,30⟩,⟨481,0,17⟩,⟨481,34,158⟩,⟨482,0,34⟩,⟨483,0,23⟩,⟨483,35,156⟩,⟨484,0,38⟩]
set_option maxHeartbeats 0 in
theorem certificate2_25_ok : certificate2_25.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_26 : List PosRun := [⟨485,0,19⟩,⟨485,20,38⟩,⟨485,39,77⟩,⟨485,78,154⟩,⟨486,0,40⟩,⟨487,0,38⟩,⟨487,39,76⟩,⟨487,77,152⟩,⟨488,0,43⟩,⟨489,0,37⟩,⟨489,38,75⟩,⟨489,76,150⟩,⟨490,0,45⟩,⟨491,0,37⟩,⟨491,38,74⟩,⟨491,75,148⟩]
set_option maxHeartbeats 0 in
theorem certificate2_26_ok : certificate2_26.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_27 : List PosRun := [⟨492,0,47⟩,⟨493,0,36⟩,⟨493,37,73⟩,⟨493,74,146⟩,⟨494,0,48⟩,⟨495,0,35⟩,⟨495,36,71⟩,⟨495,72,143⟩,⟨496,0,49⟩,⟨497,0,70⟩,⟨497,71,140⟩,⟨498,0,50⟩,⟨499,0,69⟩,⟨499,70,138⟩,⟨500,0,51⟩,⟨501,0,67⟩]
set_option maxHeartbeats 0 in
theorem certificate2_27_ok : certificate2_27.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2_28 : List PosRun := [⟨501,68,135⟩]
set_option maxHeartbeats 0 in
theorem certificate2_28_ok : certificate2_28.all (directCheckCached directBox2) = true := by decide +kernel
def certificate2 : List PosRun := ((((certificate2_0 ++ (certificate2_1 ++ certificate2_2)) ++ ((certificate2_3 ++ certificate2_4) ++ (certificate2_5 ++ certificate2_6))) ++ ((certificate2_7 ++ (certificate2_8 ++ certificate2_9)) ++ ((certificate2_10 ++ certificate2_11) ++ (certificate2_12 ++ certificate2_13)))) ++ (((certificate2_14 ++ (certificate2_15 ++ certificate2_16)) ++ ((certificate2_17 ++ certificate2_18) ++ (certificate2_19 ++ certificate2_20))) ++ (((certificate2_21 ++ certificate2_22) ++ (certificate2_23 ++ certificate2_24)) ++ ((certificate2_25 ++ certificate2_26) ++ (certificate2_27 ++ certificate2_28)))))

set_option maxHeartbeats 0 in
theorem structure2 : (structurallyValid 0 certificate2 && decide (25992 ≤ runCount certificate2)) = true := by
  decide +kernel
theorem verified2 : directVerify directBox2 certificate2 = true := by
  have hc : certificate2.all (directCheckCached directBox2) = true := by
    simp only [certificate2,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨certificate2_0_ok,⟨certificate2_1_ok,certificate2_2_ok⟩⟩,⟨⟨certificate2_3_ok,certificate2_4_ok⟩,⟨certificate2_5_ok,certificate2_6_ok⟩⟩⟩,⟨⟨certificate2_7_ok,⟨certificate2_8_ok,certificate2_9_ok⟩⟩,⟨⟨certificate2_10_ok,certificate2_11_ok⟩,⟨certificate2_12_ok,certificate2_13_ok⟩⟩⟩⟩,⟨⟨⟨certificate2_14_ok,⟨certificate2_15_ok,certificate2_16_ok⟩⟩,⟨⟨certificate2_17_ok,certificate2_18_ok⟩,⟨certificate2_19_ok,certificate2_20_ok⟩⟩⟩,⟨⟨⟨certificate2_21_ok,certificate2_22_ok⟩,⟨certificate2_23_ok,certificate2_24_ok⟩⟩,⟨⟨certificate2_25_ok,certificate2_26_ok⟩,⟨certificate2_27_ok,certificate2_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,structure2,Bool.true_and]
  have he : directCheckCached directBox2 = directCheck directBox2 := funext (directCheckCached_eq directBox2)
  exact (congrArg (fun f => certificate2.all f = true) he).mp hc

def directBox3 : H4Box := anisoBox 2 2 2 0 1 1
def certificate3_0 : List PosRun := [⟨0,0,56⟩,⟨0,57,113⟩,⟨1,0,53⟩,⟨2,0,52⟩,⟨2,53,78⟩,⟨2,79,104⟩,⟨3,0,52⟩,⟨4,0,70⟩,⟨5,0,52⟩,⟨6,0,67⟩,⟨7,0,52⟩,⟨8,0,64⟩,⟨9,0,51⟩,⟨10,0,63⟩,⟨11,0,51⟩,⟨12,0,61⟩]
set_option maxHeartbeats 0 in
theorem certificate3_0_ok : certificate3_0.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_1 : List PosRun := [⟨13,0,50⟩,⟨14,0,59⟩,⟨15,0,49⟩,⟨16,0,58⟩,⟨17,0,49⟩,⟨18,0,56⟩,⟨19,0,48⟩,⟨20,0,55⟩,⟨21,0,48⟩,⟨22,0,53⟩,⟨23,0,47⟩,⟨24,0,51⟩,⟨25,0,46⟩,⟨26,0,50⟩,⟨27,0,46⟩,⟨28,0,48⟩]
set_option maxHeartbeats 0 in
theorem certificate3_1_ok : certificate3_1.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_2 : List PosRun := [⟨29,0,45⟩,⟨30,0,46⟩,⟨31,0,44⟩,⟨32,0,44⟩,⟨33,0,43⟩,⟨34,0,42⟩,⟨35,0,42⟩,⟨36,0,40⟩,⟨37,0,42⟩,⟨38,0,38⟩,⟨39,0,41⟩,⟨40,0,35⟩,⟨41,0,40⟩,⟨42,0,33⟩,⟨43,0,39⟩,⟨44,0,31⟩]
set_option maxHeartbeats 0 in
theorem certificate3_2_ok : certificate3_2.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_3 : List PosRun := [⟨45,0,37⟩,⟨46,0,28⟩,⟨47,0,36⟩,⟨48,0,26⟩,⟨49,0,34⟩,⟨50,0,23⟩,⟨50,86,109⟩,⟨51,0,33⟩,⟨52,0,20⟩,⟨52,76,117⟩,⟨53,0,30⟩,⟨54,0,18⟩,⟨54,68,122⟩,⟨55,0,28⟩,⟨56,0,15⟩,⟨56,60,126⟩]
set_option maxHeartbeats 0 in
theorem certificate3_3_ok : certificate3_3.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_4 : List PosRun := [⟨57,0,24⟩,⟨58,0,11⟩,⟨58,53,130⟩,⟨59,0,20⟩,⟨60,0,6⟩,⟨60,45,133⟩,⟨61,0,12⟩,⟨62,36,136⟩,⟨64,29,138⟩,⟨66,24,140⟩,⟨68,19,142⟩,⟨70,14,143⟩,⟨72,10,144⟩,⟨74,5,145⟩,⟨76,0,146⟩,⟨78,0,147⟩]
set_option maxHeartbeats 0 in
theorem certificate3_4_ok : certificate3_4.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_5 : List PosRun := [⟨79,0,2⟩,⟨80,0,147⟩,⟨81,0,4⟩,⟨82,0,148⟩,⟨83,0,7⟩,⟨84,0,148⟩,⟨85,0,9⟩,⟨86,0,148⟩,⟨87,0,12⟩,⟨88,0,148⟩,⟨89,0,14⟩,⟨90,0,148⟩,⟨91,0,17⟩,⟨92,0,148⟩,⟨93,0,19⟩,⟨94,0,148⟩]
set_option maxHeartbeats 0 in
theorem certificate3_5_ok : certificate3_5.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_6 : List PosRun := [⟨95,0,21⟩,⟨96,0,147⟩,⟨97,0,23⟩,⟨98,0,146⟩,⟨99,0,25⟩,⟨100,0,146⟩,⟨101,0,27⟩,⟨102,0,145⟩,⟨103,0,29⟩,⟨104,0,143⟩,⟨105,0,31⟩,⟨106,0,142⟩,⟨107,0,33⟩,⟨108,0,141⟩,⟨109,0,34⟩,⟨110,0,139⟩]
set_option maxHeartbeats 0 in
theorem certificate3_6_ok : certificate3_6.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_7 : List PosRun := [⟨111,0,36⟩,⟨112,0,137⟩,⟨113,0,37⟩,⟨114,0,135⟩,⟨115,0,39⟩,⟨116,0,133⟩,⟨117,0,39⟩,⟨118,0,131⟩,⟨119,0,40⟩,⟨120,0,128⟩,⟨121,0,40⟩,⟨122,0,126⟩,⟨123,0,41⟩,⟨124,0,123⟩,⟨125,0,41⟩,⟨126,0,120⟩]
set_option maxHeartbeats 0 in
theorem certificate3_7_ok : certificate3_7.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_8 : List PosRun := [⟨127,0,41⟩,⟨128,0,117⟩,⟨129,0,40⟩,⟨130,0,113⟩,⟨131,0,40⟩,⟨132,0,110⟩,⟨133,0,39⟩,⟨134,0,106⟩,⟨135,0,38⟩,⟨136,0,103⟩,⟨137,0,37⟩,⟨138,0,99⟩,⟨139,0,36⟩,⟨140,0,94⟩,⟨141,0,34⟩,⟨142,0,90⟩]
set_option maxHeartbeats 0 in
theorem certificate3_8_ok : certificate3_8.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_9 : List PosRun := [⟨143,0,33⟩,⟨144,0,85⟩,⟨145,0,31⟩,⟨146,0,81⟩,⟨147,0,29⟩,⟨148,0,76⟩,⟨149,0,26⟩,⟨150,0,70⟩,⟨151,0,24⟩,⟨152,0,64⟩,⟨153,0,22⟩,⟨154,0,58⟩,⟨155,0,19⟩,⟨156,0,51⟩,⟨157,0,16⟩,⟨158,0,43⟩]
set_option maxHeartbeats 0 in
theorem certificate3_9_ok : certificate3_9.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_10 : List PosRun := [⟨159,0,14⟩,⟨160,0,34⟩,⟨161,0,10⟩,⟨161,61,75⟩,⟨162,0,22⟩,⟨163,0,6⟩,⟨163,52,78⟩,⟨165,43,80⟩,⟨167,38,80⟩,⟨169,34,80⟩,⟨171,29,79⟩,⟨173,24,78⟩,⟨175,20,78⟩,⟨177,16,77⟩,⟨179,13,77⟩,⟨181,9,76⟩]
set_option maxHeartbeats 0 in
theorem certificate3_10_ok : certificate3_10.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_11 : List PosRun := [⟨183,7,76⟩,⟨185,4,75⟩,⟨187,2,74⟩,⟨188,0,0⟩,⟨189,0,73⟩,⟨190,0,1⟩,⟨191,0,73⟩,⟨192,0,3⟩,⟨193,0,71⟩,⟨194,0,4⟩,⟨195,0,70⟩,⟨196,0,6⟩,⟨197,0,69⟩,⟨198,0,7⟩,⟨199,0,68⟩,⟨200,0,8⟩]
set_option maxHeartbeats 0 in
theorem certificate3_11_ok : certificate3_11.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_12 : List PosRun := [⟨201,0,67⟩,⟨202,0,9⟩,⟨203,0,65⟩,⟨204,0,10⟩,⟨205,0,64⟩,⟨206,0,11⟩,⟨207,0,62⟩,⟨208,0,12⟩,⟨209,0,61⟩,⟨210,0,13⟩,⟨211,0,59⟩,⟨212,0,14⟩,⟨213,0,58⟩,⟨214,0,15⟩,⟨215,0,56⟩,⟨216,0,15⟩]
set_option maxHeartbeats 0 in
theorem certificate3_12_ok : certificate3_12.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_13 : List PosRun := [⟨217,0,54⟩,⟨218,0,15⟩,⟨219,0,52⟩,⟨220,0,16⟩,⟨221,0,50⟩,⟨222,0,16⟩,⟨223,0,48⟩,⟨224,0,16⟩,⟨225,0,46⟩,⟨226,0,15⟩,⟨227,0,43⟩,⟨228,0,15⟩,⟨229,0,41⟩,⟨230,0,15⟩,⟨231,0,39⟩,⟨232,0,15⟩]
set_option maxHeartbeats 0 in
theorem certificate3_13_ok : certificate3_13.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_14 : List PosRun := [⟨233,0,36⟩,⟨234,0,15⟩,⟨235,0,34⟩,⟨236,0,14⟩,⟨237,0,32⟩,⟨238,0,14⟩,⟨239,0,29⟩,⟨240,0,13⟩,⟨241,0,27⟩,⟨242,0,13⟩,⟨243,0,24⟩,⟨244,0,12⟩,⟨245,0,22⟩,⟨246,0,12⟩,⟨247,0,19⟩,⟨248,0,11⟩]
set_option maxHeartbeats 0 in
theorem certificate3_14_ok : certificate3_14.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_15 : List PosRun := [⟨249,0,17⟩,⟨250,0,10⟩,⟨251,0,14⟩,⟨252,0,10⟩,⟨253,0,11⟩,⟨254,0,9⟩,⟨255,0,8⟩,⟨256,0,8⟩,⟨257,0,5⟩,⟨258,0,5⟩,⟨259,0,1⟩,⟨269,0,1⟩,⟨270,0,0⟩,⟨271,0,9⟩,⟨272,0,0⟩,⟨273,0,13⟩]
set_option maxHeartbeats 0 in
theorem certificate3_15_ok : certificate3_15.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_16 : List PosRun := [⟨274,0,0⟩,⟨275,0,15⟩,⟨276,0,0⟩,⟨277,0,17⟩,⟨278,0,0⟩,⟨279,0,18⟩,⟨281,1,17⟩,⟨328,34,42⟩,⟨330,31,46⟩,⟨332,30,50⟩,⟨334,29,53⟩,⟨336,28,55⟩,⟨338,28,58⟩,⟨340,28,60⟩,⟨342,28,62⟩,⟨344,28,64⟩]
set_option maxHeartbeats 0 in
theorem certificate3_16_ok : certificate3_16.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_17 : List PosRun := [⟨346,29,66⟩,⟨348,30,68⟩,⟨350,31,70⟩,⟨352,32,72⟩,⟨354,33,74⟩,⟨356,34,76⟩,⟨358,36,77⟩,⟨360,38,79⟩,⟨362,40,80⟩,⟨364,42,82⟩,⟨366,45,83⟩,⟨368,47,84⟩,⟨370,52,84⟩,⟨372,0,8⟩,⟨372,63,81⟩,⟨373,0,22⟩]
set_option maxHeartbeats 0 in
theorem certificate3_17_ok : certificate3_17.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_18 : List PosRun := [⟨374,0,12⟩,⟨375,0,33⟩,⟨376,0,15⟩,⟨377,0,43⟩,⟨378,0,18⟩,⟨379,0,50⟩,⟨380,0,20⟩,⟨381,0,58⟩,⟨382,0,23⟩,⟨383,0,64⟩,⟨384,0,25⟩,⟨385,0,71⟩,⟨386,0,27⟩,⟨387,0,77⟩,⟨388,0,30⟩,⟨389,0,82⟩]
set_option maxHeartbeats 0 in
theorem certificate3_18_ok : certificate3_18.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_19 : List PosRun := [⟨390,0,32⟩,⟨391,0,88⟩,⟨392,0,35⟩,⟨393,0,93⟩,⟨394,0,37⟩,⟨395,0,98⟩,⟨396,0,39⟩,⟨397,0,102⟩,⟨398,0,42⟩,⟨399,0,107⟩,⟨400,0,45⟩,⟨401,0,111⟩,⟨402,0,47⟩,⟨403,0,115⟩,⟨404,0,50⟩,⟨405,0,119⟩]
set_option maxHeartbeats 0 in
theorem certificate3_19_ok : certificate3_19.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_20 : List PosRun := [⟨406,0,52⟩,⟨407,0,123⟩,⟨408,0,55⟩,⟨409,0,127⟩,⟨410,0,57⟩,⟨411,0,130⟩,⟨412,0,59⟩,⟨413,0,134⟩,⟨414,0,61⟩,⟨415,0,137⟩,⟨416,0,62⟩,⟨417,0,140⟩,⟨418,0,62⟩,⟨419,0,143⟩,⟨420,0,62⟩,⟨421,0,145⟩]
set_option maxHeartbeats 0 in
theorem certificate3_20_ok : certificate3_20.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_21 : List PosRun := [⟨422,0,61⟩,⟨423,0,148⟩,⟨424,0,60⟩,⟨425,0,150⟩,⟨426,0,58⟩,⟨427,0,152⟩,⟨428,0,56⟩,⟨429,0,155⟩,⟨430,0,54⟩,⟨431,0,157⟩,⟨432,0,52⟩,⟨433,0,158⟩,⟨434,0,50⟩,⟨435,0,160⟩,⟨436,0,48⟩,⟨437,0,162⟩]
set_option maxHeartbeats 0 in
theorem certificate3_21_ok : certificate3_21.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_22 : List PosRun := [⟨438,0,46⟩,⟨439,0,163⟩,⟨440,0,44⟩,⟨441,0,165⟩,⟨442,0,41⟩,⟨443,0,166⟩,⟨444,0,39⟩,⟨445,0,167⟩,⟨446,0,36⟩,⟨447,0,168⟩,⟨448,0,33⟩,⟨449,0,169⟩,⟨450,0,31⟩,⟨451,0,169⟩,⟨452,0,28⟩,⟨453,0,170⟩]
set_option maxHeartbeats 0 in
theorem certificate3_22_ok : certificate3_22.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_23 : List PosRun := [⟨454,0,24⟩,⟨455,0,170⟩,⟨456,0,21⟩,⟨457,0,170⟩,⟨458,0,18⟩,⟨459,0,171⟩,⟨460,0,14⟩,⟨461,0,171⟩,⟨462,0,11⟩,⟨463,0,170⟩,⟨464,0,7⟩,⟨465,0,170⟩,⟨466,0,3⟩,⟨467,0,170⟩,⟨469,0,169⟩,⟨471,10,169⟩]
set_option maxHeartbeats 0 in
theorem certificate3_23_ok : certificate3_23.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_24 : List PosRun := [⟨473,19,168⟩,⟨474,0,12⟩,⟨475,0,2⟩,⟨475,26,167⟩,⟨476,0,20⟩,⟨477,0,7⟩,⟨477,31,165⟩,⟨478,0,26⟩,⟨479,0,12⟩,⟨479,35,164⟩,⟨480,0,31⟩,⟨481,0,16⟩,⟨481,37,162⟩,⟨482,0,35⟩,⟨483,0,22⟩,⟨483,39,161⟩]
set_option maxHeartbeats 0 in
theorem certificate3_24_ok : certificate3_24.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_25 : List PosRun := [⟨484,0,38⟩,⟨485,0,28⟩,⟨485,39,159⟩,⟨486,0,41⟩,⟨487,0,19⟩,⟨487,20,39⟩,⟨487,40,78⟩,⟨487,79,157⟩,⟨488,0,43⟩,⟨489,0,38⟩,⟨489,39,77⟩,⟨489,78,155⟩,⟨490,0,45⟩,⟨491,0,38⟩,⟨491,39,76⟩,⟨491,77,152⟩]
set_option maxHeartbeats 0 in
theorem certificate3_25_ok : certificate3_25.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_26 : List PosRun := [⟨492,0,47⟩,⟨493,0,37⟩,⟨493,38,75⟩,⟨493,76,150⟩,⟨494,0,48⟩,⟨495,0,36⟩,⟨495,37,73⟩,⟨495,74,147⟩,⟨496,0,50⟩,⟨497,0,36⟩,⟨497,37,72⟩,⟨497,73,145⟩,⟨498,0,51⟩,⟨499,0,71⟩,⟨499,72,142⟩,⟨500,0,51⟩]
set_option maxHeartbeats 0 in
theorem certificate3_26_ok : certificate3_26.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_27 : List PosRun := [⟨501,0,69⟩,⟨501,70,139⟩,⟨502,0,52⟩,⟨503,0,67⟩,⟨503,68,135⟩,⟨504,0,52⟩,⟨505,0,66⟩,⟨505,67,132⟩,⟨506,0,53⟩,⟨507,0,64⟩,⟨507,65,128⟩,⟨508,0,53⟩,⟨509,0,62⟩,⟨509,63,124⟩,⟨510,0,53⟩,⟨511,0,59⟩]
set_option maxHeartbeats 0 in
theorem certificate3_27_ok : certificate3_27.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3_28 : List PosRun := [⟨511,60,119⟩]
set_option maxHeartbeats 0 in
theorem certificate3_28_ok : certificate3_28.all (directCheckCached directBox3) = true := by decide +kernel
def certificate3 : List PosRun := ((((certificate3_0 ++ (certificate3_1 ++ certificate3_2)) ++ ((certificate3_3 ++ certificate3_4) ++ (certificate3_5 ++ certificate3_6))) ++ ((certificate3_7 ++ (certificate3_8 ++ certificate3_9)) ++ ((certificate3_10 ++ certificate3_11) ++ (certificate3_12 ++ certificate3_13)))) ++ (((certificate3_14 ++ (certificate3_15 ++ certificate3_16)) ++ ((certificate3_17 ++ certificate3_18) ++ (certificate3_19 ++ certificate3_20))) ++ (((certificate3_21 ++ certificate3_22) ++ (certificate3_23 ++ certificate3_24)) ++ ((certificate3_25 ++ certificate3_26) ++ (certificate3_27 ++ certificate3_28)))))

set_option maxHeartbeats 0 in
theorem structure3 : (structurallyValid 0 certificate3 && decide (25992 ≤ runCount certificate3)) = true := by
  decide +kernel
theorem verified3 : directVerify directBox3 certificate3 = true := by
  have hc : certificate3.all (directCheckCached directBox3) = true := by
    simp only [certificate3,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨certificate3_0_ok,⟨certificate3_1_ok,certificate3_2_ok⟩⟩,⟨⟨certificate3_3_ok,certificate3_4_ok⟩,⟨certificate3_5_ok,certificate3_6_ok⟩⟩⟩,⟨⟨certificate3_7_ok,⟨certificate3_8_ok,certificate3_9_ok⟩⟩,⟨⟨certificate3_10_ok,certificate3_11_ok⟩,⟨certificate3_12_ok,certificate3_13_ok⟩⟩⟩⟩,⟨⟨⟨certificate3_14_ok,⟨certificate3_15_ok,certificate3_16_ok⟩⟩,⟨⟨certificate3_17_ok,certificate3_18_ok⟩,⟨certificate3_19_ok,certificate3_20_ok⟩⟩⟩,⟨⟨⟨certificate3_21_ok,certificate3_22_ok⟩,⟨certificate3_23_ok,certificate3_24_ok⟩⟩,⟨⟨certificate3_25_ok,certificate3_26_ok⟩,⟨certificate3_27_ok,certificate3_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,structure3,Bool.true_and]
  have he : directCheckCached directBox3 = directCheck directBox3 := funext (directCheckCached_eq directBox3)
  exact (congrArg (fun f => certificate3.all f = true) he).mp hc

def directBox4 : H4Box := anisoBox 2 2 2 1 0 0
def certificate4_0 : List PosRun := [⟨0,0,54⟩,⟨0,55,109⟩,⟨1,0,56⟩,⟨2,0,51⟩,⟨2,52,102⟩,⟨3,0,55⟩,⟨4,0,45⟩,⟨4,46,90⟩,⟨5,0,54⟩,⟨6,0,75⟩,⟨7,0,53⟩,⟨8,0,69⟩,⟨9,0,52⟩,⟨10,0,65⟩,⟨11,0,50⟩,⟨12,0,62⟩]
set_option maxHeartbeats 0 in
theorem certificate4_0_ok : certificate4_0.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_1 : List PosRun := [⟨13,0,49⟩,⟨14,0,59⟩,⟨15,0,48⟩,⟨16,0,57⟩,⟨17,0,46⟩,⟨18,0,54⟩,⟨19,0,45⟩,⟨20,0,52⟩,⟨21,0,44⟩,⟨22,0,50⟩,⟨23,0,42⟩,⟨24,0,48⟩,⟨25,0,41⟩,⟨26,0,46⟩,⟨27,0,40⟩,⟨28,0,45⟩]
set_option maxHeartbeats 0 in
theorem certificate4_1_ok : certificate4_1.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_2 : List PosRun := [⟨29,0,39⟩,⟨30,0,43⟩,⟨31,0,38⟩,⟨32,0,41⟩,⟨33,0,38⟩,⟨34,0,38⟩,⟨35,0,36⟩,⟨36,0,36⟩,⟨37,0,36⟩,⟨38,0,34⟩,⟨39,0,35⟩,⟨40,0,32⟩,⟨41,0,34⟩,⟨42,0,30⟩,⟨43,0,33⟩,⟨44,0,27⟩]
set_option maxHeartbeats 0 in
theorem certificate4_2_ok : certificate4_2.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_3 : List PosRun := [⟨45,0,32⟩,⟨46,0,25⟩,⟨47,0,30⟩,⟨48,0,22⟩,⟨49,0,29⟩,⟨50,0,20⟩,⟨50,80,105⟩,⟨51,0,27⟩,⟨52,0,17⟩,⟨52,70,112⟩,⟨53,0,25⟩,⟨54,0,14⟩,⟨54,62,117⟩,⟨55,0,22⟩,⟨56,0,11⟩,⟨56,54,121⟩]
set_option maxHeartbeats 0 in
theorem certificate4_3_ok : certificate4_3.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_4 : List PosRun := [⟨57,0,18⟩,⟨58,0,7⟩,⟨58,45,125⟩,⟨59,0,13⟩,⟨60,37,128⟩,⟨62,29,131⟩,⟨64,24,133⟩,⟨66,19,135⟩,⟨68,15,136⟩,⟨70,10,137⟩,⟨72,5,139⟩,⟨74,1,140⟩,⟨76,0,141⟩,⟨77,0,1⟩,⟨78,0,141⟩,⟨79,0,4⟩]
set_option maxHeartbeats 0 in
theorem certificate4_4_ok : certificate4_4.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_5 : List PosRun := [⟨80,0,142⟩,⟨81,0,6⟩,⟨82,0,142⟩,⟨83,0,9⟩,⟨84,0,143⟩,⟨85,0,11⟩,⟨86,0,143⟩,⟨87,0,13⟩,⟨88,0,143⟩,⟨89,0,16⟩,⟨90,0,143⟩,⟨91,0,18⟩,⟨92,0,142⟩,⟨93,0,20⟩,⟨94,0,142⟩,⟨95,0,22⟩]
set_option maxHeartbeats 0 in
theorem certificate4_5_ok : certificate4_5.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_6 : List PosRun := [⟨96,0,141⟩,⟨97,0,24⟩,⟨98,0,141⟩,⟨99,0,26⟩,⟨100,0,140⟩,⟨101,0,28⟩,⟨102,0,139⟩,⟨103,0,30⟩,⟨104,0,138⟩,⟨105,0,32⟩,⟨106,0,136⟩,⟨107,0,34⟩,⟨108,0,135⟩,⟨109,0,35⟩,⟨110,0,133⟩,⟨111,0,37⟩]
set_option maxHeartbeats 0 in
theorem certificate4_6_ok : certificate4_6.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_7 : List PosRun := [⟨112,0,131⟩,⟨113,0,39⟩,⟨114,0,129⟩,⟨115,0,39⟩,⟨116,0,127⟩,⟨117,0,40⟩,⟨118,0,125⟩,⟨119,0,41⟩,⟨120,0,122⟩,⟨121,0,41⟩,⟨122,0,120⟩,⟨123,0,42⟩,⟨124,0,117⟩,⟨125,0,42⟩,⟨126,0,114⟩,⟨127,0,42⟩]
set_option maxHeartbeats 0 in
theorem certificate4_7_ok : certificate4_7.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_8 : List PosRun := [⟨128,0,111⟩,⟨129,0,41⟩,⟨130,0,107⟩,⟨131,0,41⟩,⟨132,0,104⟩,⟨133,0,40⟩,⟨134,0,100⟩,⟨135,0,39⟩,⟨136,0,96⟩,⟨137,0,37⟩,⟨138,0,92⟩,⟨139,0,36⟩,⟨140,0,88⟩,⟨141,0,34⟩,⟨142,0,84⟩,⟨143,0,32⟩]
set_option maxHeartbeats 0 in
theorem certificate4_8_ok : certificate4_8.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_9 : List PosRun := [⟨144,0,79⟩,⟨145,0,30⟩,⟨146,0,74⟩,⟨147,0,27⟩,⟨148,0,69⟩,⟨149,0,25⟩,⟨150,0,63⟩,⟨151,0,22⟩,⟨152,0,57⟩,⟨153,0,19⟩,⟨154,0,51⟩,⟨155,0,16⟩,⟨155,69,76⟩,⟨156,0,43⟩,⟨157,0,13⟩,⟨157,60,82⟩]
set_option maxHeartbeats 0 in
theorem certificate4_9_ok : certificate4_9.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_10 : List PosRun := [⟨158,0,34⟩,⟨159,0,10⟩,⟨159,54,85⟩,⟨160,0,24⟩,⟨161,0,6⟩,⟨161,47,87⟩,⟨162,0,6⟩,⟨163,0,0⟩,⟨163,39,88⟩,⟨165,32,89⟩,⟨167,27,89⟩,⟨169,22,88⟩,⟨171,17,88⟩,⟨173,12,87⟩,⟨175,8,87⟩,⟨177,4,86⟩]
set_option maxHeartbeats 0 in
theorem certificate4_10_ok : certificate4_10.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_11 : List PosRun := [⟨179,1,86⟩,⟨180,0,1⟩,⟨181,0,85⟩,⟨182,0,3⟩,⟨183,0,84⟩,⟨184,0,5⟩,⟨185,0,84⟩,⟨186,0,8⟩,⟨187,0,83⟩,⟨188,0,10⟩,⟨189,0,82⟩,⟨190,0,11⟩,⟨191,0,81⟩,⟨192,0,13⟩,⟨193,0,80⟩,⟨194,0,15⟩]
set_option maxHeartbeats 0 in
theorem certificate4_11_ok : certificate4_11.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_12 : List PosRun := [⟨195,0,79⟩,⟨196,0,16⟩,⟨197,0,78⟩,⟨198,0,18⟩,⟨199,0,77⟩,⟨200,0,19⟩,⟨201,0,75⟩,⟨202,0,21⟩,⟨203,0,74⟩,⟨204,0,22⟩,⟨205,0,73⟩,⟨206,0,23⟩,⟨207,0,71⟩,⟨208,0,24⟩,⟨209,0,70⟩,⟨210,0,25⟩]
set_option maxHeartbeats 0 in
theorem certificate4_12_ok : certificate4_12.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_13 : List PosRun := [⟨211,0,68⟩,⟨212,0,26⟩,⟨213,0,66⟩,⟨214,0,27⟩,⟨215,0,64⟩,⟨216,0,27⟩,⟨217,0,62⟩,⟨218,0,28⟩,⟨219,0,60⟩,⟨220,0,28⟩,⟨221,0,58⟩,⟨222,0,28⟩,⟨223,0,56⟩,⟨224,0,28⟩,⟨225,0,54⟩,⟨226,0,28⟩]
set_option maxHeartbeats 0 in
theorem certificate4_13_ok : certificate4_13.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_14 : List PosRun := [⟨227,0,51⟩,⟨228,0,28⟩,⟨229,0,49⟩,⟨230,0,28⟩,⟨231,0,47⟩,⟨232,0,28⟩,⟨233,0,44⟩,⟨234,0,28⟩,⟨235,0,42⟩,⟨236,0,27⟩,⟨237,0,39⟩,⟨238,0,27⟩,⟨239,0,37⟩,⟨240,0,27⟩,⟨241,0,34⟩,⟨242,0,26⟩]
set_option maxHeartbeats 0 in
theorem certificate4_14_ok : certificate4_14.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_15 : List PosRun := [⟨243,0,32⟩,⟨244,0,26⟩,⟨245,0,29⟩,⟨246,0,25⟩,⟨247,0,26⟩,⟨248,0,24⟩,⟨249,0,23⟩,⟨250,0,24⟩,⟨251,0,21⟩,⟨252,0,23⟩,⟨253,0,18⟩,⟨254,0,23⟩,⟨255,0,15⟩,⟨256,0,22⟩,⟨257,0,12⟩,⟨258,0,21⟩]
set_option maxHeartbeats 0 in
theorem certificate4_15_ok : certificate4_15.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_16 : List PosRun := [⟨259,0,8⟩,⟨260,0,19⟩,⟨261,0,4⟩,⟨262,0,17⟩,⟨263,0,0⟩,⟨264,11,15⟩,⟨268,0,0⟩,⟨269,0,8⟩,⟨270,0,2⟩,⟨271,0,12⟩,⟨272,0,2⟩,⟨273,0,16⟩,⟨274,0,2⟩,⟨275,0,18⟩,⟨276,0,2⟩,⟨277,0,19⟩]
set_option maxHeartbeats 0 in
theorem certificate4_16_ok : certificate4_16.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_17 : List PosRun := [⟨278,0,1⟩,⟨279,0,20⟩,⟨280,0,0⟩,⟨281,0,19⟩,⟨283,4,17⟩,⟨334,35,43⟩,⟨336,31,49⟩,⟨338,29,53⟩,⟨340,28,56⟩,⟨342,27,59⟩,⟨344,27,62⟩,⟨346,27,65⟩,⟨348,27,67⟩,⟨350,28,69⟩,⟨352,29,72⟩,⟨354,30,74⟩]
set_option maxHeartbeats 0 in
theorem certificate4_17_ok : certificate4_17.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_18 : List PosRun := [⟨356,31,76⟩,⟨358,32,78⟩,⟨360,35,79⟩,⟨362,37,81⟩,⟨364,39,83⟩,⟨366,41,84⟩,⟨368,46,85⟩,⟨370,0,6⟩,⟨370,54,84⟩,⟨371,0,18⟩,⟨372,0,10⟩,⟨372,64,81⟩,⟨373,0,30⟩,⟨374,0,13⟩,⟨375,0,39⟩,⟨376,0,16⟩]
set_option maxHeartbeats 0 in
theorem certificate4_18_ok : certificate4_18.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_19 : List PosRun := [⟨377,0,47⟩,⟨378,0,18⟩,⟨379,0,54⟩,⟨380,0,21⟩,⟨381,0,60⟩,⟨382,0,23⟩,⟨383,0,67⟩,⟨384,0,25⟩,⟨385,0,72⟩,⟨386,0,28⟩,⟨387,0,78⟩,⟨388,0,31⟩,⟨389,0,83⟩,⟨390,0,33⟩,⟨391,0,88⟩,⟨392,0,36⟩]
set_option maxHeartbeats 0 in
theorem certificate4_19_ok : certificate4_19.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_20 : List PosRun := [⟨393,0,93⟩,⟨394,0,39⟩,⟨395,0,98⟩,⟨396,0,42⟩,⟨397,0,102⟩,⟨398,0,45⟩,⟨399,0,106⟩,⟨400,0,48⟩,⟨401,0,110⟩,⟨402,0,51⟩,⟨403,0,114⟩,⟨404,0,54⟩,⟨405,0,118⟩,⟨406,0,57⟩,⟨407,0,122⟩,⟨408,0,60⟩]
set_option maxHeartbeats 0 in
theorem certificate4_20_ok : certificate4_20.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_21 : List PosRun := [⟨409,0,125⟩,⟨410,0,62⟩,⟨411,0,129⟩,⟨412,0,64⟩,⟨413,0,132⟩,⟨414,0,65⟩,⟨415,0,135⟩,⟨416,0,66⟩,⟨417,0,138⟩,⟨418,0,67⟩,⟨419,0,141⟩,⟨420,0,66⟩,⟨421,0,143⟩,⟨422,0,65⟩,⟨423,0,146⟩,⟨424,0,63⟩]
set_option maxHeartbeats 0 in
theorem certificate4_21_ok : certificate4_21.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_22 : List PosRun := [⟨425,0,148⟩,⟨426,0,61⟩,⟨427,0,150⟩,⟨428,0,59⟩,⟨429,0,152⟩,⟨430,0,57⟩,⟨431,0,154⟩,⟨432,0,55⟩,⟨433,0,156⟩,⟨434,0,52⟩,⟨435,0,157⟩,⟨436,0,50⟩,⟨437,0,159⟩,⟨438,0,48⟩,⟨439,0,160⟩,⟨440,0,45⟩]
set_option maxHeartbeats 0 in
theorem certificate4_22_ok : certificate4_22.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_23 : List PosRun := [⟨441,0,161⟩,⟨442,0,42⟩,⟨443,0,163⟩,⟨444,0,39⟩,⟨445,0,164⟩,⟨446,0,37⟩,⟨447,0,164⟩,⟨448,0,34⟩,⟨449,0,165⟩,⟨450,0,30⟩,⟨451,0,166⟩,⟨452,0,27⟩,⟨453,0,166⟩,⟨454,0,24⟩,⟨455,0,166⟩,⟨456,0,20⟩]
set_option maxHeartbeats 0 in
theorem certificate4_23_ok : certificate4_23.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_24 : List PosRun := [⟨457,0,167⟩,⟨458,0,17⟩,⟨459,0,167⟩,⟨460,0,13⟩,⟨461,0,167⟩,⟨462,0,9⟩,⟨463,0,166⟩,⟨464,0,5⟩,⟨465,0,166⟩,⟨466,0,1⟩,⟨467,0,166⟩,⟨469,6,165⟩,⟨471,16,164⟩,⟨472,0,10⟩,⟨473,0,1⟩,⟨473,24,163⟩]
set_option maxHeartbeats 0 in
theorem certificate4_24_ok : certificate4_24.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_25 : List PosRun := [⟨474,0,19⟩,⟨475,0,6⟩,⟨475,29,162⟩,⟨476,0,25⟩,⟨477,0,11⟩,⟨477,32,161⟩,⟨478,0,31⟩,⟨479,0,17⟩,⟨479,34,159⟩,⟨480,0,35⟩,⟨481,0,23⟩,⟨481,34,158⟩,⟨482,0,39⟩,⟨483,0,19⟩,⟨483,20,39⟩,⟨483,40,78⟩]
set_option maxHeartbeats 0 in
theorem certificate4_25_ok : certificate4_25.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_26 : List PosRun := [⟨483,79,156⟩,⟨484,0,42⟩,⟨485,0,38⟩,⟨485,39,77⟩,⟨485,78,154⟩,⟨486,0,45⟩,⟨487,0,38⟩,⟨487,39,76⟩,⟨487,77,152⟩,⟨488,0,47⟩,⟨489,0,37⟩,⟨489,38,75⟩,⟨489,76,150⟩,⟨490,0,49⟩,⟨491,0,37⟩,⟨491,38,74⟩]
set_option maxHeartbeats 0 in
theorem certificate4_26_ok : certificate4_26.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_27 : List PosRun := [⟨491,75,148⟩,⟨492,0,51⟩,⟨493,0,72⟩,⟨493,73,145⟩,⟨494,0,53⟩,⟨495,0,71⟩,⟨495,72,143⟩,⟨496,0,54⟩,⟨497,0,70⟩,⟨497,71,140⟩,⟨498,0,55⟩,⟨499,0,68⟩,⟨499,69,137⟩,⟨500,0,56⟩,⟨501,0,67⟩,⟨501,68,134⟩]
set_option maxHeartbeats 0 in
theorem certificate4_27_ok : certificate4_27.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4_28 : List PosRun := [⟨502,0,56⟩,⟨503,0,65⟩,⟨503,66,131⟩]
set_option maxHeartbeats 0 in
theorem certificate4_28_ok : certificate4_28.all (directCheckCached directBox4) = true := by decide +kernel
def certificate4 : List PosRun := ((((certificate4_0 ++ (certificate4_1 ++ certificate4_2)) ++ ((certificate4_3 ++ certificate4_4) ++ (certificate4_5 ++ certificate4_6))) ++ ((certificate4_7 ++ (certificate4_8 ++ certificate4_9)) ++ ((certificate4_10 ++ certificate4_11) ++ (certificate4_12 ++ certificate4_13)))) ++ (((certificate4_14 ++ (certificate4_15 ++ certificate4_16)) ++ ((certificate4_17 ++ certificate4_18) ++ (certificate4_19 ++ certificate4_20))) ++ (((certificate4_21 ++ certificate4_22) ++ (certificate4_23 ++ certificate4_24)) ++ ((certificate4_25 ++ certificate4_26) ++ (certificate4_27 ++ certificate4_28)))))

set_option maxHeartbeats 0 in
theorem structure4 : (structurallyValid 0 certificate4 && decide (25992 ≤ runCount certificate4)) = true := by
  decide +kernel
theorem verified4 : directVerify directBox4 certificate4 = true := by
  have hc : certificate4.all (directCheckCached directBox4) = true := by
    simp only [certificate4,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨certificate4_0_ok,⟨certificate4_1_ok,certificate4_2_ok⟩⟩,⟨⟨certificate4_3_ok,certificate4_4_ok⟩,⟨certificate4_5_ok,certificate4_6_ok⟩⟩⟩,⟨⟨certificate4_7_ok,⟨certificate4_8_ok,certificate4_9_ok⟩⟩,⟨⟨certificate4_10_ok,certificate4_11_ok⟩,⟨certificate4_12_ok,certificate4_13_ok⟩⟩⟩⟩,⟨⟨⟨certificate4_14_ok,⟨certificate4_15_ok,certificate4_16_ok⟩⟩,⟨⟨certificate4_17_ok,certificate4_18_ok⟩,⟨certificate4_19_ok,certificate4_20_ok⟩⟩⟩,⟨⟨⟨certificate4_21_ok,certificate4_22_ok⟩,⟨certificate4_23_ok,certificate4_24_ok⟩⟩,⟨⟨certificate4_25_ok,certificate4_26_ok⟩,⟨certificate4_27_ok,certificate4_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,structure4,Bool.true_and]
  have he : directCheckCached directBox4 = directCheck directBox4 := funext (directCheckCached_eq directBox4)
  exact (congrArg (fun f => certificate4.all f = true) he).mp hc

def directBox5 : H4Box := anisoBox 2 2 2 1 1 0
def certificate5_0 : List PosRun := [⟨0,0,68⟩,⟨1,0,51⟩,⟨2,0,63⟩,⟨3,0,50⟩,⟨4,0,61⟩,⟨5,0,49⟩,⟨6,0,59⟩,⟨7,0,49⟩,⟨8,0,58⟩,⟨9,0,48⟩,⟨10,0,56⟩,⟨11,0,47⟩,⟨12,0,54⟩,⟨13,0,47⟩,⟨14,0,53⟩,⟨15,0,46⟩]
set_option maxHeartbeats 0 in
theorem certificate5_0_ok : certificate5_0.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_1 : List PosRun := [⟨16,0,52⟩,⟨17,0,45⟩,⟨18,0,50⟩,⟨19,0,45⟩,⟨20,0,49⟩,⟨21,0,44⟩,⟨22,0,47⟩,⟨23,0,43⟩,⟨24,0,45⟩,⟨25,0,43⟩,⟨26,0,44⟩,⟨27,0,42⟩,⟨28,0,42⟩,⟨29,0,41⟩,⟨30,0,40⟩,⟨31,0,40⟩]
set_option maxHeartbeats 0 in
theorem certificate5_1_ok : certificate5_1.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_2 : List PosRun := [⟨32,0,38⟩,⟨33,0,40⟩,⟨34,0,36⟩,⟨35,0,39⟩,⟨36,0,34⟩,⟨37,0,39⟩,⟨38,0,32⟩,⟨39,0,38⟩,⟨40,0,30⟩,⟨41,0,37⟩,⟨42,0,27⟩,⟨43,0,36⟩,⟨44,0,25⟩,⟨45,0,34⟩,⟨46,0,23⟩,⟨47,0,33⟩]
set_option maxHeartbeats 0 in
theorem certificate5_2_ok : certificate5_2.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_3 : List PosRun := [⟨48,0,21⟩,⟨48,79,110⟩,⟨49,0,31⟩,⟨50,0,18⟩,⟨50,71,116⟩,⟨51,0,29⟩,⟨52,0,16⟩,⟨52,64,121⟩,⟨53,0,27⟩,⟨54,0,13⟩,⟨54,57,125⟩,⟨55,0,24⟩,⟨56,0,10⟩,⟨56,50,128⟩,⟨57,0,20⟩,⟨58,0,6⟩]
set_option maxHeartbeats 0 in
theorem certificate5_3_ok : certificate5_3.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_4 : List PosRun := [⟨58,42,131⟩,⟨59,0,13⟩,⟨60,34,134⟩,⟨62,26,136⟩,⟨64,21,138⟩,⟨66,16,139⟩,⟨68,11,141⟩,⟨70,6,142⟩,⟨72,1,143⟩,⟨74,0,144⟩,⟨75,0,1⟩,⟨76,0,144⟩,⟨77,0,4⟩,⟨78,0,145⟩,⟨79,0,7⟩,⟨80,0,145⟩]
set_option maxHeartbeats 0 in
theorem certificate5_4_ok : certificate5_4.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_5 : List PosRun := [⟨81,0,9⟩,⟨82,0,146⟩,⟨83,0,12⟩,⟨84,0,146⟩,⟨85,0,14⟩,⟨86,0,146⟩,⟨87,0,17⟩,⟨88,0,146⟩,⟨89,0,19⟩,⟨90,0,145⟩,⟨91,0,21⟩,⟨92,0,145⟩,⟨93,0,24⟩,⟨94,0,144⟩,⟨95,0,26⟩,⟨96,0,144⟩]
set_option maxHeartbeats 0 in
theorem certificate5_5_ok : certificate5_5.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_6 : List PosRun := [⟨97,0,28⟩,⟨98,0,143⟩,⟨99,0,30⟩,⟨100,0,142⟩,⟨101,0,32⟩,⟨102,0,141⟩,⟨103,0,34⟩,⟨104,0,140⟩,⟨105,0,36⟩,⟨106,0,138⟩,⟨107,0,38⟩,⟨108,0,137⟩,⟨109,0,40⟩,⟨110,0,135⟩,⟨111,0,42⟩,⟨112,0,133⟩]
set_option maxHeartbeats 0 in
theorem certificate5_6_ok : certificate5_6.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_7 : List PosRun := [⟨113,0,43⟩,⟨114,0,131⟩,⟨115,0,44⟩,⟨116,0,129⟩,⟨117,0,45⟩,⟨118,0,126⟩,⟨119,0,46⟩,⟨120,0,123⟩,⟨121,0,46⟩,⟨122,0,121⟩,⟨123,0,46⟩,⟨124,0,118⟩,⟨125,0,46⟩,⟨126,0,115⟩,⟨127,0,46⟩,⟨128,0,112⟩]
set_option maxHeartbeats 0 in
theorem certificate5_7_ok : certificate5_7.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_8 : List PosRun := [⟨129,0,45⟩,⟨130,0,108⟩,⟨131,0,45⟩,⟨132,0,105⟩,⟨133,0,44⟩,⟨134,0,101⟩,⟨135,0,42⟩,⟨136,0,97⟩,⟨137,0,41⟩,⟨138,0,93⟩,⟨139,0,39⟩,⟨140,0,89⟩,⟨141,0,36⟩,⟨142,0,84⟩,⟨143,0,34⟩,⟨144,0,80⟩]
set_option maxHeartbeats 0 in
theorem certificate5_8_ok : certificate5_8.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_9 : List PosRun := [⟨145,0,31⟩,⟨146,0,75⟩,⟨147,0,29⟩,⟨148,0,69⟩,⟨149,0,26⟩,⟨150,0,64⟩,⟨151,0,23⟩,⟨152,0,58⟩,⟨153,0,20⟩,⟨154,0,51⟩,⟨155,0,17⟩,⟨155,65,81⟩,⟨156,0,43⟩,⟨157,0,14⟩,⟨157,59,84⟩,⟨158,0,35⟩]
set_option maxHeartbeats 0 in
theorem certificate5_9_ok : certificate5_9.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_10 : List PosRun := [⟨159,0,10⟩,⟨159,53,86⟩,⟨160,0,24⟩,⟨161,0,6⟩,⟨161,47,87⟩,⟨162,0,6⟩,⟨163,0,0⟩,⟨163,39,88⟩,⟨165,32,88⟩,⟨167,28,88⟩,⟨169,23,87⟩,⟨171,18,86⟩,⟨173,13,86⟩,⟨175,9,85⟩,⟨177,6,84⟩,⟨179,2,84⟩]
set_option maxHeartbeats 0 in
theorem certificate5_10_ok : certificate5_10.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_11 : List PosRun := [⟨181,0,83⟩,⟨182,0,1⟩,⟨183,0,82⟩,⟨184,0,4⟩,⟨185,0,81⟩,⟨186,0,5⟩,⟨187,0,80⟩,⟨188,0,7⟩,⟨189,0,79⟩,⟨190,0,9⟩,⟨191,0,78⟩,⟨192,0,10⟩,⟨193,0,77⟩,⟨194,0,12⟩,⟨195,0,76⟩,⟨196,0,13⟩]
set_option maxHeartbeats 0 in
theorem certificate5_11_ok : certificate5_11.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_12 : List PosRun := [⟨197,0,74⟩,⟨198,0,14⟩,⟨199,0,73⟩,⟨200,0,16⟩,⟨201,0,72⟩,⟨202,0,17⟩,⟨203,0,70⟩,⟨204,0,18⟩,⟨205,0,68⟩,⟨206,0,19⟩,⟨207,0,67⟩,⟨208,0,19⟩,⟨209,0,65⟩,⟨210,0,20⟩,⟨211,0,63⟩,⟨212,0,21⟩]
set_option maxHeartbeats 0 in
theorem certificate5_12_ok : certificate5_12.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_13 : List PosRun := [⟨213,0,62⟩,⟨214,0,21⟩,⟨215,0,60⟩,⟨216,0,22⟩,⟨217,0,58⟩,⟨218,0,22⟩,⟨219,0,55⟩,⟨220,0,22⟩,⟨221,0,53⟩,⟨222,0,21⟩,⟨223,0,51⟩,⟨224,0,21⟩,⟨225,0,48⟩,⟨226,0,21⟩,⟨227,0,46⟩,⟨228,0,21⟩]
set_option maxHeartbeats 0 in
theorem certificate5_13_ok : certificate5_13.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_14 : List PosRun := [⟨229,0,44⟩,⟨230,0,20⟩,⟨231,0,41⟩,⟨232,0,20⟩,⟨233,0,39⟩,⟨234,0,19⟩,⟨235,0,36⟩,⟨236,0,19⟩,⟨237,0,34⟩,⟨238,0,18⟩,⟨239,0,31⟩,⟨240,0,17⟩,⟨241,0,28⟩,⟨242,0,17⟩,⟨243,0,26⟩,⟨244,0,16⟩]
set_option maxHeartbeats 0 in
theorem certificate5_14_ok : certificate5_14.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_15 : List PosRun := [⟨245,0,23⟩,⟨246,0,15⟩,⟨247,0,21⟩,⟨248,0,14⟩,⟨249,0,18⟩,⟨250,0,13⟩,⟨251,0,15⟩,⟨252,0,12⟩,⟨253,0,12⟩,⟨254,0,12⟩,⟨255,0,10⟩,⟨256,0,10⟩,⟨257,0,6⟩,⟨258,0,8⟩,⟨259,0,2⟩,⟨268,0,0⟩]
set_option maxHeartbeats 0 in
theorem certificate5_15_ok : certificate5_15.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_16 : List PosRun := [⟨269,0,6⟩,⟨270,0,0⟩,⟨271,0,10⟩,⟨272,0,0⟩,⟨273,0,13⟩,⟨274,0,0⟩,⟨275,0,14⟩,⟨277,0,13⟩,⟨314,22,35⟩,⟨316,19,40⟩,⟨318,17,44⟩,⟨320,16,47⟩,⟨322,15,50⟩,⟨324,14,53⟩,⟨326,13,56⟩,⟨328,13,58⟩]
set_option maxHeartbeats 0 in
theorem certificate5_16_ok : certificate5_16.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_17 : List PosRun := [⟨330,12,60⟩,⟨332,12,63⟩,⟨334,12,65⟩,⟨336,12,67⟩,⟨338,13,69⟩,⟨340,13,71⟩,⟨342,14,73⟩,⟨344,15,74⟩,⟨346,16,76⟩,⟨348,17,78⟩,⟨350,18,79⟩,⟨352,20,81⟩,⟨354,21,83⟩,⟨356,23,84⟩,⟨358,26,86⟩,⟨360,29,87⟩]
set_option maxHeartbeats 0 in
theorem certificate5_17_ok : certificate5_17.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_18 : List PosRun := [⟨362,32,88⟩,⟨364,35,89⟩,⟨366,38,90⟩,⟨368,42,91⟩,⟨370,0,6⟩,⟨370,51,90⟩,⟨371,0,18⟩,⟨372,0,10⟩,⟨372,59,89⟩,⟨373,0,30⟩,⟨374,0,13⟩,⟨374,66,86⟩,⟨375,0,39⟩,⟨376,0,16⟩,⟨376,77,80⟩,⟨377,0,47⟩]
set_option maxHeartbeats 0 in
theorem certificate5_18_ok : certificate5_18.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_19 : List PosRun := [⟨378,0,19⟩,⟨379,0,55⟩,⟨380,0,21⟩,⟨381,0,61⟩,⟨382,0,24⟩,⟨383,0,67⟩,⟨384,0,27⟩,⟨385,0,73⟩,⟨386,0,30⟩,⟨387,0,79⟩,⟨388,0,32⟩,⟨389,0,84⟩,⟨390,0,35⟩,⟨391,0,89⟩,⟨392,0,39⟩,⟨393,0,94⟩]
set_option maxHeartbeats 0 in
theorem certificate5_19_ok : certificate5_19.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_20 : List PosRun := [⟨394,0,42⟩,⟨395,0,98⟩,⟨396,0,45⟩,⟨397,0,103⟩,⟨398,0,49⟩,⟨399,0,107⟩,⟨400,0,52⟩,⟨401,0,111⟩,⟨402,0,55⟩,⟨403,0,115⟩,⟨404,0,58⟩,⟨405,0,119⟩,⟨406,0,61⟩,⟨407,0,122⟩,⟨408,0,64⟩,⟨409,0,126⟩]
set_option maxHeartbeats 0 in
theorem certificate5_20_ok : certificate5_20.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_21 : List PosRun := [⟨410,0,65⟩,⟨411,0,129⟩,⟨412,0,67⟩,⟨413,0,132⟩,⟨414,0,67⟩,⟨415,0,135⟩,⟨416,0,67⟩,⟨417,0,138⟩,⟨418,0,66⟩,⟨419,0,141⟩,⟨420,0,65⟩,⟨421,0,143⟩,⟨422,0,63⟩,⟨423,0,145⟩,⟨424,0,61⟩,⟨425,0,148⟩]
set_option maxHeartbeats 0 in
theorem certificate5_21_ok : certificate5_21.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_22 : List PosRun := [⟨426,0,59⟩,⟨427,0,150⟩,⟨428,0,57⟩,⟨429,0,152⟩,⟨430,0,55⟩,⟨431,0,153⟩,⟨432,0,52⟩,⟨433,0,155⟩,⟨434,0,50⟩,⟨435,0,157⟩,⟨436,0,48⟩,⟨437,0,158⟩,⟨438,0,45⟩,⟨439,0,159⟩,⟨440,0,43⟩,⟨441,0,161⟩]
set_option maxHeartbeats 0 in
theorem certificate5_22_ok : certificate5_22.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_23 : List PosRun := [⟨442,0,40⟩,⟨443,0,162⟩,⟨444,0,37⟩,⟨445,0,162⟩,⟨446,0,35⟩,⟨447,0,163⟩,⟨448,0,32⟩,⟨449,0,164⟩,⟨450,0,29⟩,⟨451,0,164⟩,⟨452,0,26⟩,⟨453,0,165⟩,⟨454,0,22⟩,⟨455,0,165⟩,⟨456,0,19⟩,⟨457,0,165⟩]
set_option maxHeartbeats 0 in
theorem certificate5_23_ok : certificate5_23.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_24 : List PosRun := [⟨458,0,15⟩,⟨459,0,165⟩,⟨460,0,12⟩,⟨461,0,165⟩,⟨462,0,8⟩,⟨463,0,165⟩,⟨464,0,4⟩,⟨465,0,164⟩,⟨466,0,0⟩,⟨467,0,164⟩,⟨469,7,163⟩,⟨471,17,162⟩,⟨472,0,9⟩,⟨473,0,1⟩,⟨473,24,161⟩,⟨474,0,18⟩]
set_option maxHeartbeats 0 in
theorem certificate5_24_ok : certificate5_24.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_25 : List PosRun := [⟨475,0,6⟩,⟨475,30,160⟩,⟨476,0,24⟩,⟨477,0,10⟩,⟨477,33,158⟩,⟨478,0,29⟩,⟨479,0,15⟩,⟨479,36,157⟩,⟨480,0,33⟩,⟨481,0,20⟩,⟨481,38,155⟩,⟨482,0,37⟩,⟨483,0,26⟩,⟨483,38,153⟩,⟨484,0,40⟩,⟨485,0,18⟩]
set_option maxHeartbeats 0 in
theorem certificate5_25_ok : certificate5_25.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_26 : List PosRun := [⟨485,19,28⟩,⟨485,29,37⟩,⟨485,38,75⟩,⟨485,76,151⟩,⟨486,0,42⟩,⟨487,0,37⟩,⟨487,38,74⟩,⟨487,75,149⟩,⟨488,0,44⟩,⟨489,0,36⟩,⟨489,37,73⟩,⟨489,74,147⟩,⟨490,0,46⟩,⟨491,0,36⟩,⟨491,37,72⟩,⟨491,73,144⟩]
set_option maxHeartbeats 0 in
theorem certificate5_26_ok : certificate5_26.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_27 : List PosRun := [⟨492,0,47⟩,⟨493,0,35⟩,⟨493,36,71⟩,⟨493,72,142⟩,⟨494,0,49⟩,⟨495,0,34⟩,⟨495,35,69⟩,⟨495,70,139⟩,⟨496,0,50⟩,⟨497,0,68⟩,⟨497,69,136⟩,⟨498,0,50⟩,⟨499,0,66⟩,⟨499,67,133⟩,⟨500,0,51⟩,⟨501,0,64⟩]
set_option maxHeartbeats 0 in
theorem certificate5_27_ok : certificate5_27.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5_28 : List PosRun := [⟨501,65,129⟩]
set_option maxHeartbeats 0 in
theorem certificate5_28_ok : certificate5_28.all (directCheckCached directBox5) = true := by decide +kernel
def certificate5 : List PosRun := ((((certificate5_0 ++ (certificate5_1 ++ certificate5_2)) ++ ((certificate5_3 ++ certificate5_4) ++ (certificate5_5 ++ certificate5_6))) ++ ((certificate5_7 ++ (certificate5_8 ++ certificate5_9)) ++ ((certificate5_10 ++ certificate5_11) ++ (certificate5_12 ++ certificate5_13)))) ++ (((certificate5_14 ++ (certificate5_15 ++ certificate5_16)) ++ ((certificate5_17 ++ certificate5_18) ++ (certificate5_19 ++ certificate5_20))) ++ (((certificate5_21 ++ certificate5_22) ++ (certificate5_23 ++ certificate5_24)) ++ ((certificate5_25 ++ certificate5_26) ++ (certificate5_27 ++ certificate5_28)))))

set_option maxHeartbeats 0 in
theorem structure5 : (structurallyValid 0 certificate5 && decide (25992 ≤ runCount certificate5)) = true := by
  decide +kernel
theorem verified5 : directVerify directBox5 certificate5 = true := by
  have hc : certificate5.all (directCheckCached directBox5) = true := by
    simp only [certificate5,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨certificate5_0_ok,⟨certificate5_1_ok,certificate5_2_ok⟩⟩,⟨⟨certificate5_3_ok,certificate5_4_ok⟩,⟨certificate5_5_ok,certificate5_6_ok⟩⟩⟩,⟨⟨certificate5_7_ok,⟨certificate5_8_ok,certificate5_9_ok⟩⟩,⟨⟨certificate5_10_ok,certificate5_11_ok⟩,⟨certificate5_12_ok,certificate5_13_ok⟩⟩⟩⟩,⟨⟨⟨certificate5_14_ok,⟨certificate5_15_ok,certificate5_16_ok⟩⟩,⟨⟨certificate5_17_ok,certificate5_18_ok⟩,⟨certificate5_19_ok,certificate5_20_ok⟩⟩⟩,⟨⟨⟨certificate5_21_ok,certificate5_22_ok⟩,⟨certificate5_23_ok,certificate5_24_ok⟩⟩,⟨⟨certificate5_25_ok,certificate5_26_ok⟩,⟨certificate5_27_ok,certificate5_28_ok⟩⟩⟩⟩⟩
  simp only [directVerify,structure5,Bool.true_and]
  have he : directCheckCached directBox5 = directCheck directBox5 := funext (directCheckCached_eq directBox5)
  exact (congrArg (fun f => certificate5.all f = true) he).mp hc

def directBox6 : H4Box := anisoBox 4 2 2 2 0 1
def certificate6_0 : List PosRun := [⟨0,0,58⟩,⟨0,59,117⟩,⟨1,0,59⟩,⟨2,0,55⟩,⟨2,56,111⟩,⟨3,0,58⟩,⟨4,0,51⟩,⟨4,52,103⟩,⟨5,0,57⟩,⟨6,0,86⟩,⟨7,0,56⟩,⟨8,0,76⟩,⟨9,0,55⟩,⟨10,0,71⟩,⟨11,0,54⟩,⟨12,0,67⟩]
set_option maxHeartbeats 0 in
theorem certificate6_0_ok : certificate6_0.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_1 : List PosRun := [⟨13,0,53⟩,⟨14,0,64⟩,⟨15,0,52⟩,⟨16,0,62⟩,⟨17,0,51⟩,⟨18,0,60⟩,⟨19,0,49⟩,⟨20,0,57⟩,⟨21,0,48⟩,⟨22,0,55⟩,⟨23,0,47⟩,⟨24,0,54⟩,⟨25,0,46⟩,⟨26,0,52⟩,⟨27,0,45⟩,⟨28,0,50⟩]
set_option maxHeartbeats 0 in
theorem certificate6_1_ok : certificate6_1.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_2 : List PosRun := [⟨29,0,44⟩,⟨30,0,48⟩,⟨31,0,43⟩,⟨32,0,46⟩,⟨33,0,42⟩,⟨34,0,44⟩,⟨35,0,41⟩,⟨36,0,42⟩,⟨37,0,40⟩,⟨38,0,39⟩,⟨39,0,39⟩,⟨40,0,37⟩,⟨41,0,39⟩,⟨42,0,35⟩,⟨43,0,38⟩,⟨44,0,32⟩]
set_option maxHeartbeats 0 in
theorem certificate6_2_ok : certificate6_2.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_3 : List PosRun := [⟨45,0,36⟩,⟨46,0,30⟩,⟨47,0,35⟩,⟨48,0,27⟩,⟨48,95,98⟩,⟨49,0,33⟩,⟨50,0,25⟩,⟨50,79,111⟩,⟨51,0,32⟩,⟨52,0,22⟩,⟨52,70,118⟩,⟨53,0,29⟩,⟨54,0,19⟩,⟨54,62,122⟩,⟨55,0,27⟩,⟨56,0,16⟩]
set_option maxHeartbeats 0 in
theorem certificate6_3_ok : certificate6_3.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_4 : List PosRun := [⟨56,54,126⟩,⟨57,0,23⟩,⟨58,0,12⟩,⟨58,46,130⟩,⟨59,0,18⟩,⟨60,0,5⟩,⟨60,37,133⟩,⟨61,0,8⟩,⟨62,29,135⟩,⟨64,25,137⟩,⟨66,20,139⟩,⟨68,16,141⟩,⟨70,11,142⟩,⟨72,7,143⟩,⟨74,3,144⟩,⟨76,0,145⟩]
set_option maxHeartbeats 0 in
theorem certificate6_4_ok : certificate6_4.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_5 : List PosRun := [⟨77,0,0⟩,⟨78,0,146⟩,⟨79,0,3⟩,⟨80,0,147⟩,⟨81,0,5⟩,⟨82,0,147⟩,⟨83,0,8⟩,⟨84,0,147⟩,⟨85,0,10⟩,⟨86,0,147⟩,⟨87,0,13⟩,⟨88,0,147⟩,⟨89,0,15⟩,⟨90,0,147⟩,⟨91,0,17⟩,⟨92,0,147⟩]
set_option maxHeartbeats 0 in
theorem certificate6_5_ok : certificate6_5.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_6 : List PosRun := [⟨93,0,19⟩,⟨94,0,147⟩,⟨95,0,22⟩,⟨96,0,146⟩,⟨97,0,24⟩,⟨98,0,145⟩,⟨99,0,25⟩,⟨100,0,144⟩,⟨101,0,27⟩,⟨102,0,143⟩,⟨103,0,29⟩,⟨104,0,142⟩,⟨105,0,31⟩,⟨106,0,141⟩,⟨107,0,32⟩,⟨108,0,139⟩]
set_option maxHeartbeats 0 in
theorem certificate6_6_ok : certificate6_6.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_7 : List PosRun := [⟨109,0,34⟩,⟨110,0,138⟩,⟨111,0,35⟩,⟨112,0,136⟩,⟨113,0,37⟩,⟨114,0,134⟩,⟨115,0,38⟩,⟨116,0,132⟩,⟨117,0,39⟩,⟨118,0,129⟩,⟨119,0,39⟩,⟨120,0,127⟩,⟨121,0,40⟩,⟨122,0,124⟩,⟨123,0,40⟩,⟨124,0,121⟩]
set_option maxHeartbeats 0 in
theorem certificate6_7_ok : certificate6_7.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_8 : List PosRun := [⟨125,0,41⟩,⟨126,0,118⟩,⟨127,0,41⟩,⟨128,0,115⟩,⟨129,0,40⟩,⟨130,0,112⟩,⟨131,0,40⟩,⟨132,0,108⟩,⟨133,0,40⟩,⟨134,0,105⟩,⟨135,0,39⟩,⟨136,0,101⟩,⟨137,0,38⟩,⟨138,0,97⟩,⟨139,0,37⟩,⟨140,0,93⟩]
set_option maxHeartbeats 0 in
theorem certificate6_8_ok : certificate6_8.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_9 : List PosRun := [⟨141,0,35⟩,⟨142,0,88⟩,⟨143,0,34⟩,⟨144,0,84⟩,⟨145,0,32⟩,⟨146,0,79⟩,⟨147,0,30⟩,⟨148,0,73⟩,⟨149,0,28⟩,⟨150,0,68⟩,⟨151,0,26⟩,⟨152,0,62⟩,⟨153,0,23⟩,⟨154,0,55⟩,⟨155,0,21⟩,⟨156,0,48⟩]
set_option maxHeartbeats 0 in
theorem certificate6_9_ok : certificate6_9.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_10 : List PosRun := [⟨157,0,18⟩,⟨157,62,77⟩,⟨158,0,40⟩,⟨159,0,15⟩,⟨159,54,81⟩,⟨160,0,30⟩,⟨161,0,11⟩,⟨161,47,83⟩,⟨162,0,16⟩,⟨163,0,6⟩,⟨163,39,84⟩,⟨165,32,85⟩,⟨167,28,84⟩,⟨169,24,84⟩,⟨171,20,83⟩,⟨173,16,83⟩]
set_option maxHeartbeats 0 in
theorem certificate6_10_ok : certificate6_10.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_11 : List PosRun := [⟨175,12,82⟩,⟨177,9,82⟩,⟨179,6,81⟩,⟨181,4,81⟩,⟨183,1,80⟩,⟨184,0,0⟩,⟨185,0,80⟩,⟨186,0,2⟩,⟨187,0,79⟩,⟨188,0,4⟩,⟨189,0,78⟩,⟨190,0,6⟩,⟨191,0,77⟩,⟨192,0,8⟩,⟨193,0,76⟩,⟨194,0,9⟩]
set_option maxHeartbeats 0 in
theorem certificate6_11_ok : certificate6_11.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_12 : List PosRun := [⟨195,0,75⟩,⟨196,0,11⟩,⟨197,0,74⟩,⟨198,0,12⟩,⟨199,0,73⟩,⟨200,0,14⟩,⟨201,0,72⟩,⟨202,0,15⟩,⟨203,0,70⟩,⟨204,0,16⟩,⟨205,0,69⟩,⟨206,0,17⟩,⟨207,0,68⟩,⟨208,0,18⟩,⟨209,0,66⟩,⟨210,0,19⟩]
set_option maxHeartbeats 0 in
theorem certificate6_12_ok : certificate6_12.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_13 : List PosRun := [⟨211,0,65⟩,⟨212,0,20⟩,⟨213,0,63⟩,⟨214,0,21⟩,⟨215,0,62⟩,⟨216,0,22⟩,⟨217,0,60⟩,⟨218,0,23⟩,⟨219,0,58⟩,⟨220,0,23⟩,⟨221,0,56⟩,⟨222,0,24⟩,⟨223,0,54⟩,⟨224,0,24⟩,⟨225,0,52⟩,⟨226,0,24⟩]
set_option maxHeartbeats 0 in
theorem certificate6_13_ok : certificate6_13.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_14 : List PosRun := [⟨227,0,50⟩,⟨228,0,24⟩,⟨229,0,48⟩,⟨230,0,25⟩,⟨231,0,45⟩,⟨232,0,25⟩,⟨233,0,43⟩,⟨234,0,25⟩,⟨235,0,41⟩,⟨236,0,25⟩,⟨237,0,39⟩,⟨238,0,25⟩,⟨239,0,36⟩,⟨240,0,25⟩,⟨241,0,34⟩,⟨242,0,25⟩]
set_option maxHeartbeats 0 in
theorem certificate6_14_ok : certificate6_14.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_15 : List PosRun := [⟨243,0,31⟩,⟨244,0,24⟩,⟨245,0,29⟩,⟨246,0,24⟩,⟨247,0,26⟩,⟨248,0,24⟩,⟨249,0,24⟩,⟨250,0,24⟩,⟨251,0,21⟩,⟨252,0,23⟩,⟨253,0,19⟩,⟨254,0,23⟩,⟨255,0,16⟩,⟨256,0,23⟩,⟨257,0,13⟩,⟨258,0,22⟩]
set_option maxHeartbeats 0 in
theorem certificate6_15_ok : certificate6_15.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_16 : List PosRun := [⟨259,0,10⟩,⟨260,0,21⟩,⟨261,0,6⟩,⟨262,0,20⟩,⟨263,0,2⟩,⟨264,1,19⟩,⟨266,12,16⟩,⟨268,0,1⟩,⟨269,0,8⟩,⟨270,0,3⟩,⟨271,0,13⟩,⟨272,0,4⟩,⟨273,0,17⟩,⟨274,0,4⟩,⟨275,0,20⟩,⟨276,0,3⟩]
set_option maxHeartbeats 0 in
theorem certificate6_16_ok : certificate6_16.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_17 : List PosRun := [⟨277,0,21⟩,⟨278,0,2⟩,⟨279,0,23⟩,⟨280,0,1⟩,⟨281,0,23⟩,⟨283,0,22⟩,⟨285,6,19⟩,⟨344,46,47⟩,⟨346,41,54⟩,⟨348,40,58⟩,⟨350,39,61⟩,⟨352,39,64⟩,⟨354,39,67⟩,⟨356,39,69⟩,⟨358,39,72⟩,⟨360,40,74⟩]
set_option maxHeartbeats 0 in
theorem certificate6_17_ok : certificate6_17.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_18 : List PosRun := [⟨362,41,76⟩,⟨364,43,78⟩,⟨366,44,80⟩,⟨368,45,81⟩,⟨370,0,9⟩,⟨370,54,80⟩,⟨371,0,19⟩,⟨372,0,14⟩,⟨372,65,76⟩,⟨373,0,31⟩,⟨374,0,17⟩,⟨375,0,41⟩,⟨376,0,20⟩,⟨377,0,49⟩,⟨378,0,22⟩,⟨379,0,56⟩]
set_option maxHeartbeats 0 in
theorem certificate6_18_ok : certificate6_18.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_19 : List PosRun := [⟨380,0,24⟩,⟨381,0,63⟩,⟨382,0,26⟩,⟨383,0,69⟩,⟨384,0,29⟩,⟨385,0,75⟩,⟨386,0,31⟩,⟨387,0,81⟩,⟨388,0,33⟩,⟨389,0,86⟩,⟨390,0,36⟩,⟨391,0,91⟩,⟨392,0,38⟩,⟨393,0,96⟩,⟨394,0,40⟩,⟨395,0,101⟩]
set_option maxHeartbeats 0 in
theorem certificate6_19_ok : certificate6_19.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_20 : List PosRun := [⟨396,0,43⟩,⟨397,0,105⟩,⟨398,0,45⟩,⟨399,0,110⟩,⟨400,0,48⟩,⟨401,0,114⟩,⟨402,0,50⟩,⟨403,0,118⟩,⟨404,0,53⟩,⟨405,0,122⟩,⟨406,0,55⟩,⟨407,0,125⟩,⟨408,0,57⟩,⟨409,0,129⟩,⟨410,0,59⟩,⟨411,0,132⟩]
set_option maxHeartbeats 0 in
theorem certificate6_20_ok : certificate6_20.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_21 : List PosRun := [⟨412,0,60⟩,⟨413,0,136⟩,⟨414,0,62⟩,⟨415,0,139⟩,⟨416,0,63⟩,⟨417,0,142⟩,⟨418,0,64⟩,⟨419,0,145⟩,⟨420,0,64⟩,⟨421,0,147⟩,⟨422,0,63⟩,⟨423,0,150⟩,⟨424,0,62⟩,⟨425,0,152⟩,⟨426,0,60⟩,⟨427,0,154⟩]
set_option maxHeartbeats 0 in
theorem certificate6_21_ok : certificate6_21.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_22 : List PosRun := [⟨428,0,58⟩,⟨429,0,156⟩,⟨430,0,57⟩,⟨431,0,158⟩,⟨432,0,55⟩,⟨433,0,160⟩,⟨434,0,53⟩,⟨435,0,162⟩,⟨436,0,50⟩,⟨437,0,163⟩,⟨438,0,48⟩,⟨439,0,165⟩,⟨440,0,46⟩,⟨441,0,166⟩,⟨442,0,43⟩,⟨443,0,167⟩]
set_option maxHeartbeats 0 in
theorem certificate6_22_ok : certificate6_22.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_23 : List PosRun := [⟨444,0,41⟩,⟨445,0,168⟩,⟨446,0,38⟩,⟨447,0,169⟩,⟨448,0,35⟩,⟨449,0,170⟩,⟨450,0,32⟩,⟨451,0,171⟩,⟨452,0,29⟩,⟨453,0,171⟩,⟨454,0,26⟩,⟨455,0,171⟩,⟨456,0,22⟩,⟨457,0,172⟩,⟨458,0,19⟩,⟨459,0,172⟩]
set_option maxHeartbeats 0 in
theorem certificate6_23_ok : certificate6_23.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_24 : List PosRun := [⟨460,0,15⟩,⟨461,0,172⟩,⟨462,0,11⟩,⟨463,0,172⟩,⟨464,0,7⟩,⟨465,0,171⟩,⟨466,0,3⟩,⟨467,0,171⟩,⟨469,2,170⟩,⟨471,11,170⟩,⟨472,0,11⟩,⟨473,0,3⟩,⟨473,21,169⟩,⟨474,0,20⟩,⟨475,0,8⟩,⟨475,26,168⟩]
set_option maxHeartbeats 0 in
theorem certificate6_24_ok : certificate6_24.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_25 : List PosRun := [⟨476,0,27⟩,⟨477,0,13⟩,⟨477,30,166⟩,⟨478,0,33⟩,⟨479,0,20⟩,⟨479,31,165⟩,⟨480,0,37⟩,⟨481,0,20⟩,⟨481,21,30⟩,⟨481,31,40⟩,⟨481,41,81⟩,⟨481,82,163⟩,⟨482,0,41⟩,⟨483,0,40⟩,⟨483,41,81⟩,⟨483,82,162⟩]
set_option maxHeartbeats 0 in
theorem certificate6_25_ok : certificate6_25.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_26 : List PosRun := [⟨484,0,44⟩,⟨485,0,40⟩,⟨485,41,80⟩,⟨485,81,160⟩,⟨486,0,47⟩,⟨487,0,39⟩,⟨487,40,79⟩,⟨487,80,158⟩,⟨488,0,50⟩,⟨489,0,39⟩,⟨489,40,78⟩,⟨489,79,156⟩,⟨490,0,52⟩,⟨491,0,38⟩,⟨491,39,77⟩,⟨491,78,154⟩]
set_option maxHeartbeats 0 in
theorem certificate6_26_ok : certificate6_26.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6_27 : List PosRun := [⟨492,0,54⟩,⟨493,0,75⟩,⟨493,76,151⟩,⟨494,0,55⟩,⟨495,0,74⟩,⟨495,75,149⟩,⟨496,0,57⟩,⟨497,0,73⟩,⟨497,74,146⟩,⟨498,0,58⟩,⟨499,0,71⟩,⟨499,72,143⟩]
set_option maxHeartbeats 0 in
theorem certificate6_27_ok : certificate6_27.all (directCheckCached directBox6) = true := by decide +kernel
def certificate6 : List PosRun := ((((certificate6_0 ++ (certificate6_1 ++ certificate6_2)) ++ ((certificate6_3 ++ certificate6_4) ++ (certificate6_5 ++ certificate6_6))) ++ ((certificate6_7 ++ (certificate6_8 ++ certificate6_9)) ++ ((certificate6_10 ++ certificate6_11) ++ (certificate6_12 ++ certificate6_13)))) ++ (((certificate6_14 ++ (certificate6_15 ++ certificate6_16)) ++ ((certificate6_17 ++ certificate6_18) ++ (certificate6_19 ++ certificate6_20))) ++ ((certificate6_21 ++ (certificate6_22 ++ certificate6_23)) ++ ((certificate6_24 ++ certificate6_25) ++ (certificate6_26 ++ certificate6_27)))))

set_option maxHeartbeats 0 in
theorem structure6 : (structurallyValid 0 certificate6 && decide (25992 ≤ runCount certificate6)) = true := by
  decide +kernel
theorem verified6 : directVerify directBox6 certificate6 = true := by
  have hc : certificate6.all (directCheckCached directBox6) = true := by
    simp only [certificate6,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨certificate6_0_ok,⟨certificate6_1_ok,certificate6_2_ok⟩⟩,⟨⟨certificate6_3_ok,certificate6_4_ok⟩,⟨certificate6_5_ok,certificate6_6_ok⟩⟩⟩,⟨⟨certificate6_7_ok,⟨certificate6_8_ok,certificate6_9_ok⟩⟩,⟨⟨certificate6_10_ok,certificate6_11_ok⟩,⟨certificate6_12_ok,certificate6_13_ok⟩⟩⟩⟩,⟨⟨⟨certificate6_14_ok,⟨certificate6_15_ok,certificate6_16_ok⟩⟩,⟨⟨certificate6_17_ok,certificate6_18_ok⟩,⟨certificate6_19_ok,certificate6_20_ok⟩⟩⟩,⟨⟨certificate6_21_ok,⟨certificate6_22_ok,certificate6_23_ok⟩⟩,⟨⟨certificate6_24_ok,certificate6_25_ok⟩,⟨certificate6_26_ok,certificate6_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,structure6,Bool.true_and]
  have he : directCheckCached directBox6 = directCheck directBox6 := funext (directCheckCached_eq directBox6)
  exact (congrArg (fun f => certificate6.all f = true) he).mp hc

def directBox7 : H4Box := anisoBox 4 2 2 3 0 1
def certificate7_0 : List PosRun := [⟨0,0,56⟩,⟨0,57,113⟩,⟨1,0,59⟩,⟨2,0,52⟩,⟨2,53,104⟩,⟨3,0,58⟩,⟨4,0,86⟩,⟨5,0,57⟩,⟨6,0,74⟩,⟨7,0,56⟩,⟨8,0,70⟩,⟨9,0,55⟩,⟨10,0,67⟩,⟨11,0,54⟩,⟨12,0,64⟩,⟨13,0,53⟩]
set_option maxHeartbeats 0 in
theorem certificate7_0_ok : certificate7_0.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_1 : List PosRun := [⟨14,0,62⟩,⟨15,0,51⟩,⟨16,0,60⟩,⟨17,0,50⟩,⟨18,0,58⟩,⟨19,0,49⟩,⟨20,0,56⟩,⟨21,0,48⟩,⟨22,0,54⟩,⟨23,0,47⟩,⟨24,0,52⟩,⟨25,0,46⟩,⟨26,0,50⟩,⟨27,0,45⟩,⟨28,0,48⟩,⟨29,0,44⟩]
set_option maxHeartbeats 0 in
theorem certificate7_1_ok : certificate7_1.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_2 : List PosRun := [⟨30,0,47⟩,⟨31,0,43⟩,⟨32,0,45⟩,⟨33,0,42⟩,⟨34,0,42⟩,⟨35,0,41⟩,⟨36,0,40⟩,⟨37,0,40⟩,⟨38,0,38⟩,⟨39,0,39⟩,⟨40,0,36⟩,⟨41,0,38⟩,⟨42,0,33⟩,⟨43,0,37⟩,⟨44,0,31⟩,⟨45,0,36⟩]
set_option maxHeartbeats 0 in
theorem certificate7_2_ok : certificate7_2.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_3 : List PosRun := [⟨46,0,28⟩,⟨47,0,34⟩,⟨48,0,26⟩,⟨48,82,110⟩,⟨49,0,33⟩,⟨50,0,23⟩,⟨50,73,117⟩,⟨51,0,31⟩,⟨52,0,20⟩,⟨52,65,122⟩,⟨53,0,28⟩,⟨54,0,17⟩,⟨54,57,126⟩,⟨55,0,25⟩,⟨56,0,14⟩,⟨56,50,129⟩]
set_option maxHeartbeats 0 in
theorem certificate7_3_ok : certificate7_3.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_4 : List PosRun := [⟨57,0,21⟩,⟨58,0,10⟩,⟨58,41,132⟩,⟨59,0,15⟩,⟨60,32,135⟩,⟨62,26,138⟩,⟨64,22,139⟩,⟨66,17,141⟩,⟨68,13,143⟩,⟨70,9,144⟩,⟨72,4,145⟩,⟨74,0,146⟩,⟨76,0,147⟩,⟨77,0,2⟩,⟨78,0,147⟩,⟨79,0,5⟩]
set_option maxHeartbeats 0 in
theorem certificate7_4_ok : certificate7_4.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_5 : List PosRun := [⟨80,0,148⟩,⟨81,0,7⟩,⟨82,0,148⟩,⟨83,0,10⟩,⟨84,0,148⟩,⟨85,0,12⟩,⟨86,0,148⟩,⟨87,0,15⟩,⟨88,0,148⟩,⟨89,0,17⟩,⟨90,0,148⟩,⟨91,0,19⟩,⟨92,0,148⟩,⟨93,0,21⟩,⟨94,0,147⟩,⟨95,0,23⟩]
set_option maxHeartbeats 0 in
theorem certificate7_5_ok : certificate7_5.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_6 : List PosRun := [⟨96,0,146⟩,⟨97,0,25⟩,⟨98,0,146⟩,⟨99,0,27⟩,⟨100,0,145⟩,⟨101,0,29⟩,⟨102,0,144⟩,⟨103,0,31⟩,⟨104,0,142⟩,⟨105,0,32⟩,⟨106,0,141⟩,⟨107,0,34⟩,⟨108,0,139⟩,⟨109,0,35⟩,⟨110,0,138⟩,⟨111,0,37⟩]
set_option maxHeartbeats 0 in
theorem certificate7_6_ok : certificate7_6.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_7 : List PosRun := [⟨112,0,136⟩,⟨113,0,38⟩,⟨114,0,134⟩,⟨115,0,39⟩,⟨116,0,131⟩,⟨117,0,40⟩,⟨118,0,129⟩,⟨119,0,40⟩,⟨120,0,126⟩,⟨121,0,41⟩,⟨122,0,123⟩,⟨123,0,41⟩,⟨124,0,121⟩,⟨125,0,41⟩,⟨126,0,118⟩,⟨127,0,41⟩]
set_option maxHeartbeats 0 in
theorem certificate7_7_ok : certificate7_7.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_8 : List PosRun := [⟨128,0,114⟩,⟨129,0,41⟩,⟨130,0,111⟩,⟨131,0,41⟩,⟨132,0,107⟩,⟨133,0,40⟩,⟨134,0,104⟩,⟨135,0,39⟩,⟨136,0,100⟩,⟨137,0,38⟩,⟨138,0,95⟩,⟨139,0,37⟩,⟨140,0,91⟩,⟨141,0,35⟩,⟨142,0,87⟩,⟨143,0,34⟩]
set_option maxHeartbeats 0 in
theorem certificate7_8_ok : certificate7_8.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_9 : List PosRun := [⟨144,0,82⟩,⟨145,0,32⟩,⟨146,0,77⟩,⟨147,0,30⟩,⟨148,0,71⟩,⟨149,0,27⟩,⟨150,0,66⟩,⟨151,0,25⟩,⟨152,0,59⟩,⟨153,0,23⟩,⟨154,0,53⟩,⟨155,0,20⟩,⟨155,66,75⟩,⟨156,0,45⟩,⟨157,0,17⟩,⟨157,58,80⟩]
set_option maxHeartbeats 0 in
theorem certificate7_9_ok : certificate7_9.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_10 : List PosRun := [⟨158,0,36⟩,⟨159,0,14⟩,⟨159,51,82⟩,⟨160,0,25⟩,⟨161,0,10⟩,⟨161,44,84⟩,⟨162,0,6⟩,⟨163,0,1⟩,⟨163,35,85⟩,⟨165,30,85⟩,⟨167,26,85⟩,⟨169,22,84⟩,⟨171,18,84⟩,⟨173,15,83⟩,⟨175,11,83⟩,⟨177,8,82⟩]
set_option maxHeartbeats 0 in
theorem certificate7_10_ok : certificate7_10.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_11 : List PosRun := [⟨179,6,82⟩,⟨181,3,81⟩,⟨183,0,80⟩,⟨184,0,1⟩,⟨185,0,80⟩,⟨186,0,3⟩,⟨187,0,79⟩,⟨188,0,4⟩,⟨189,0,78⟩,⟨190,0,6⟩,⟨191,0,77⟩,⟨192,0,8⟩,⟨193,0,76⟩,⟨194,0,9⟩,⟨195,0,75⟩,⟨196,0,11⟩]
set_option maxHeartbeats 0 in
theorem certificate7_11_ok : certificate7_11.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_12 : List PosRun := [⟨197,0,74⟩,⟨198,0,12⟩,⟨199,0,73⟩,⟨200,0,14⟩,⟨201,0,71⟩,⟨202,0,15⟩,⟨203,0,70⟩,⟨204,0,16⟩,⟨205,0,69⟩,⟨206,0,17⟩,⟨207,0,67⟩,⟨208,0,18⟩,⟨209,0,66⟩,⟨210,0,19⟩,⟨211,0,64⟩,⟨212,0,20⟩]
set_option maxHeartbeats 0 in
theorem certificate7_12_ok : certificate7_12.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_13 : List PosRun := [⟨213,0,63⟩,⟨214,0,21⟩,⟨215,0,61⟩,⟨216,0,22⟩,⟨217,0,59⟩,⟨218,0,22⟩,⟨219,0,57⟩,⟨220,0,23⟩,⟨221,0,55⟩,⟨222,0,23⟩,⟨223,0,53⟩,⟨224,0,23⟩,⟨225,0,51⟩,⟨226,0,24⟩,⟨227,0,49⟩,⟨228,0,24⟩]
set_option maxHeartbeats 0 in
theorem certificate7_13_ok : certificate7_13.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_14 : List PosRun := [⟨229,0,47⟩,⟨230,0,24⟩,⟨231,0,45⟩,⟨232,0,24⟩,⟨233,0,42⟩,⟨234,0,24⟩,⟨235,0,40⟩,⟨236,0,24⟩,⟨237,0,38⟩,⟨238,0,24⟩,⟨239,0,35⟩,⟨240,0,24⟩,⟨241,0,33⟩,⟨242,0,24⟩,⟨243,0,31⟩,⟨244,0,23⟩]
set_option maxHeartbeats 0 in
theorem certificate7_14_ok : certificate7_14.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_15 : List PosRun := [⟨245,0,28⟩,⟨246,0,23⟩,⟨247,0,26⟩,⟨248,0,23⟩,⟨249,0,23⟩,⟨250,0,23⟩,⟨251,0,20⟩,⟨252,0,22⟩,⟨253,0,18⟩,⟨254,0,22⟩,⟨255,0,15⟩,⟨256,0,22⟩,⟨257,0,12⟩,⟨258,0,21⟩,⟨259,0,9⟩,⟨260,0,19⟩]
set_option maxHeartbeats 0 in
theorem certificate7_15_ok : certificate7_15.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_16 : List PosRun := [⟨261,0,5⟩,⟨262,0,18⟩,⟨263,0,1⟩,⟨264,5,18⟩,⟨266,0,0⟩,⟨267,0,4⟩,⟨268,0,2⟩,⟨269,0,10⟩,⟨270,0,3⟩,⟨271,0,14⟩,⟨272,0,3⟩,⟨273,0,17⟩,⟨274,0,3⟩,⟨275,0,19⟩,⟨276,0,2⟩,⟨277,0,21⟩]
set_option maxHeartbeats 0 in
theorem certificate7_16_ok : certificate7_16.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_17 : List PosRun := [⟨278,0,1⟩,⟨279,0,21⟩,⟨280,0,0⟩,⟨281,0,21⟩,⟨283,5,18⟩,⟨342,43,48⟩,⟨344,40,53⟩,⟨346,38,57⟩,⟨348,37,60⟩,⟨350,37,63⟩,⟨352,37,66⟩,⟨354,37,68⟩,⟨356,38,71⟩,⟨358,39,73⟩,⟨360,40,75⟩,⟨362,41,77⟩]
set_option maxHeartbeats 0 in
theorem certificate7_17_ok : certificate7_17.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_18 : List PosRun := [⟨364,42,79⟩,⟨366,44,80⟩,⟨368,0,2⟩,⟨368,47,81⟩,⟨369,0,6⟩,⟨370,0,12⟩,⟨370,57,79⟩,⟨371,0,25⟩,⟨372,0,16⟩,⟨373,0,35⟩,⟨374,0,18⟩,⟨375,0,44⟩,⟨376,0,21⟩,⟨377,0,52⟩,⟨378,0,23⟩,⟨379,0,59⟩]
set_option maxHeartbeats 0 in
theorem certificate7_18_ok : certificate7_18.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_19 : List PosRun := [⟨380,0,25⟩,⟨381,0,66⟩,⟨382,0,27⟩,⟨383,0,72⟩,⟨384,0,30⟩,⟨385,0,78⟩,⟨386,0,32⟩,⟨387,0,83⟩,⟨388,0,34⟩,⟨389,0,88⟩,⟨390,0,37⟩,⟨391,0,93⟩,⟨392,0,39⟩,⟨393,0,98⟩,⟨394,0,41⟩,⟨395,0,103⟩]
set_option maxHeartbeats 0 in
theorem certificate7_19_ok : certificate7_19.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_20 : List PosRun := [⟨396,0,44⟩,⟨397,0,107⟩,⟨398,0,46⟩,⟨399,0,111⟩,⟨400,0,49⟩,⟨401,0,116⟩,⟨402,0,51⟩,⟨403,0,119⟩,⟨404,0,54⟩,⟨405,0,123⟩,⟨406,0,56⟩,⟨407,0,127⟩,⟨408,0,58⟩,⟨409,0,130⟩,⟨410,0,60⟩,⟨411,0,134⟩]
set_option maxHeartbeats 0 in
theorem certificate7_20_ok : certificate7_20.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_21 : List PosRun := [⟨412,0,61⟩,⟨413,0,137⟩,⟨414,0,62⟩,⟨415,0,140⟩,⟨416,0,63⟩,⟨417,0,143⟩,⟨418,0,64⟩,⟨419,0,146⟩,⟨420,0,63⟩,⟨421,0,148⟩,⟨422,0,62⟩,⟨423,0,151⟩,⟨424,0,61⟩,⟨425,0,153⟩,⟨426,0,59⟩,⟨427,0,155⟩]
set_option maxHeartbeats 0 in
theorem certificate7_21_ok : certificate7_21.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_22 : List PosRun := [⟨428,0,57⟩,⟨429,0,157⟩,⟨430,0,55⟩,⟨431,0,159⟩,⟨432,0,53⟩,⟨433,0,161⟩,⟨434,0,51⟩,⟨435,0,162⟩,⟨436,0,49⟩,⟨437,0,164⟩,⟨438,0,47⟩,⟨439,0,165⟩,⟨440,0,44⟩,⟨441,0,166⟩,⟨442,0,42⟩,⟨443,0,167⟩]
set_option maxHeartbeats 0 in
theorem certificate7_22_ok : certificate7_22.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_23 : List PosRun := [⟨444,0,39⟩,⟨445,0,168⟩,⟨446,0,36⟩,⟨447,0,169⟩,⟨448,0,33⟩,⟨449,0,170⟩,⟨450,0,30⟩,⟨451,0,170⟩,⟨452,0,27⟩,⟨453,0,171⟩,⟨454,0,24⟩,⟨455,0,171⟩,⟨456,0,20⟩,⟨457,0,171⟩,⟨458,0,17⟩,⟨459,0,171⟩]
set_option maxHeartbeats 0 in
theorem certificate7_23_ok : certificate7_23.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_24 : List PosRun := [⟨460,0,13⟩,⟨461,0,171⟩,⟨462,0,9⟩,⟨463,0,171⟩,⟨464,0,5⟩,⟨465,0,171⟩,⟨466,0,0⟩,⟨467,0,170⟩,⟨469,6,170⟩,⟨471,15,169⟩,⟨472,0,15⟩,⟨473,0,5⟩,⟨473,24,168⟩,⟨474,0,23⟩,⟨475,0,10⟩,⟨475,29,166⟩]
set_option maxHeartbeats 0 in
theorem certificate7_24_ok : certificate7_24.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_25 : List PosRun := [⟨476,0,29⟩,⟨477,0,15⟩,⟨477,32,165⟩,⟨478,0,34⟩,⟨479,0,22⟩,⟨479,33,164⟩,⟨480,0,39⟩,⟨481,0,20⟩,⟨481,21,30⟩,⟨481,31,40⟩,⟨481,41,81⟩,⟨481,82,162⟩,⟨482,0,42⟩,⟨483,0,40⟩,⟨483,41,80⟩,⟨483,81,160⟩]
set_option maxHeartbeats 0 in
theorem certificate7_25_ok : certificate7_25.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_26 : List PosRun := [⟨484,0,45⟩,⟨485,0,39⟩,⟨485,40,79⟩,⟨485,80,158⟩,⟨486,0,48⟩,⟨487,0,39⟩,⟨487,40,78⟩,⟨487,79,156⟩,⟨488,0,51⟩,⟨489,0,38⟩,⟨489,39,77⟩,⟨489,78,154⟩,⟨490,0,53⟩,⟨491,0,38⟩,⟨491,39,76⟩,⟨491,77,152⟩]
set_option maxHeartbeats 0 in
theorem certificate7_26_ok : certificate7_26.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7_27 : List PosRun := [⟨492,0,54⟩,⟨493,0,37⟩,⟨493,38,74⟩,⟨493,75,149⟩,⟨494,0,56⟩,⟨495,0,73⟩,⟨495,74,147⟩,⟨496,0,57⟩,⟨497,0,72⟩,⟨497,73,144⟩,⟨498,0,58⟩,⟨499,0,70⟩,⟨499,71,141⟩]
set_option maxHeartbeats 0 in
theorem certificate7_27_ok : certificate7_27.all (directCheckCached directBox7) = true := by decide +kernel
def certificate7 : List PosRun := ((((certificate7_0 ++ (certificate7_1 ++ certificate7_2)) ++ ((certificate7_3 ++ certificate7_4) ++ (certificate7_5 ++ certificate7_6))) ++ ((certificate7_7 ++ (certificate7_8 ++ certificate7_9)) ++ ((certificate7_10 ++ certificate7_11) ++ (certificate7_12 ++ certificate7_13)))) ++ (((certificate7_14 ++ (certificate7_15 ++ certificate7_16)) ++ ((certificate7_17 ++ certificate7_18) ++ (certificate7_19 ++ certificate7_20))) ++ ((certificate7_21 ++ (certificate7_22 ++ certificate7_23)) ++ ((certificate7_24 ++ certificate7_25) ++ (certificate7_26 ++ certificate7_27)))))

set_option maxHeartbeats 0 in
theorem structure7 : (structurallyValid 0 certificate7 && decide (25992 ≤ runCount certificate7)) = true := by
  decide +kernel
theorem verified7 : directVerify directBox7 certificate7 = true := by
  have hc : certificate7.all (directCheckCached directBox7) = true := by
    simp only [certificate7,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨certificate7_0_ok,⟨certificate7_1_ok,certificate7_2_ok⟩⟩,⟨⟨certificate7_3_ok,certificate7_4_ok⟩,⟨certificate7_5_ok,certificate7_6_ok⟩⟩⟩,⟨⟨certificate7_7_ok,⟨certificate7_8_ok,certificate7_9_ok⟩⟩,⟨⟨certificate7_10_ok,certificate7_11_ok⟩,⟨certificate7_12_ok,certificate7_13_ok⟩⟩⟩⟩,⟨⟨⟨certificate7_14_ok,⟨certificate7_15_ok,certificate7_16_ok⟩⟩,⟨⟨certificate7_17_ok,certificate7_18_ok⟩,⟨certificate7_19_ok,certificate7_20_ok⟩⟩⟩,⟨⟨certificate7_21_ok,⟨certificate7_22_ok,certificate7_23_ok⟩⟩,⟨⟨certificate7_24_ok,certificate7_25_ok⟩,⟨certificate7_26_ok,certificate7_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,structure7,Bool.true_and]
  have he : directCheckCached directBox7 = directCheck directBox7 := funext (directCheckCached_eq directBox7)
  exact (congrArg (fun f => certificate7.all f = true) he).mp hc

def directBox8 : H4Box := anisoBox 4 2 2 2 1 1
def certificate8_0 : List PosRun := [⟨0,0,54⟩,⟨0,55,81⟩,⟨0,82,108⟩,⟨1,0,54⟩,⟨2,0,72⟩,⟨3,0,54⟩,⟨4,0,67⟩,⟨5,0,53⟩,⟨6,0,65⟩,⟨7,0,53⟩,⟨8,0,63⟩,⟨9,0,52⟩,⟨10,0,61⟩,⟨11,0,52⟩,⟨12,0,59⟩,⟨13,0,51⟩]
set_option maxHeartbeats 0 in
theorem certificate8_0_ok : certificate8_0.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_1 : List PosRun := [⟨14,0,58⟩,⟨15,0,50⟩,⟨16,0,56⟩,⟨17,0,50⟩,⟨18,0,55⟩,⟨19,0,49⟩,⟨20,0,53⟩,⟨21,0,48⟩,⟨22,0,52⟩,⟨23,0,48⟩,⟨24,0,51⟩,⟨25,0,47⟩,⟨26,0,49⟩,⟨27,0,47⟩,⟨28,0,47⟩,⟨29,0,46⟩]
set_option maxHeartbeats 0 in
theorem certificate8_1_ok : certificate8_1.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_2 : List PosRun := [⟨30,0,45⟩,⟨31,0,45⟩,⟨32,0,43⟩,⟨33,0,45⟩,⟨34,0,41⟩,⟨35,0,44⟩,⟨36,0,39⟩,⟨37,0,43⟩,⟨38,0,37⟩,⟨39,0,42⟩,⟨40,0,35⟩,⟨41,0,41⟩,⟨42,0,33⟩,⟨43,0,40⟩,⟨44,0,30⟩,⟨45,0,39⟩]
set_option maxHeartbeats 0 in
theorem certificate8_2_ok : certificate8_2.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_3 : List PosRun := [⟨46,0,28⟩,⟨46,90,107⟩,⟨47,0,38⟩,⟨48,0,26⟩,⟨48,79,116⟩,⟨49,0,36⟩,⟨50,0,23⟩,⟨50,72,121⟩,⟨51,0,34⟩,⟨52,0,20⟩,⟨52,64,126⟩,⟨53,0,31⟩,⟨54,0,18⟩,⟨54,58,129⟩,⟨55,0,28⟩,⟨56,0,15⟩]
set_option maxHeartbeats 0 in
theorem certificate8_3_ok : certificate8_3.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_4 : List PosRun := [⟨56,50,132⟩,⟨57,0,24⟩,⟨58,0,11⟩,⟨58,43,135⟩,⟨59,0,18⟩,⟨60,0,5⟩,⟨60,34,138⟩,⟨61,0,8⟩,⟨62,26,140⟩,⟨64,21,142⟩,⟨66,16,144⟩,⟨68,12,145⟩,⟨70,7,146⟩,⟨72,3,147⟩,⟨74,0,148⟩,⟨75,0,0⟩]
set_option maxHeartbeats 0 in
theorem certificate8_4_ok : certificate8_4.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_5 : List PosRun := [⟨76,0,149⟩,⟨77,0,3⟩,⟨78,0,149⟩,⟨79,0,6⟩,⟨80,0,150⟩,⟨81,0,8⟩,⟨82,0,150⟩,⟨83,0,11⟩,⟨84,0,150⟩,⟨85,0,14⟩,⟨86,0,150⟩,⟨87,0,16⟩,⟨88,0,150⟩,⟨89,0,19⟩,⟨90,0,150⟩,⟨91,0,21⟩]
set_option maxHeartbeats 0 in
theorem certificate8_5_ok : certificate8_5.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_6 : List PosRun := [⟨92,0,150⟩,⟨93,0,23⟩,⟨94,0,149⟩,⟨95,0,25⟩,⟨96,0,148⟩,⟨97,0,27⟩,⟨98,0,147⟩,⟨99,0,29⟩,⟨100,0,147⟩,⟨101,0,31⟩,⟨102,0,145⟩,⟨103,0,33⟩,⟨104,0,144⟩,⟨105,0,35⟩,⟨106,0,143⟩,⟨107,0,37⟩]
set_option maxHeartbeats 0 in
theorem certificate8_6_ok : certificate8_6.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_7 : List PosRun := [⟨108,0,141⟩,⟨109,0,38⟩,⟨110,0,139⟩,⟨111,0,40⟩,⟨112,0,137⟩,⟨113,0,41⟩,⟨114,0,135⟩,⟨115,0,42⟩,⟨116,0,133⟩,⟨117,0,43⟩,⟨118,0,131⟩,⟨119,0,44⟩,⟨120,0,128⟩,⟨121,0,44⟩,⟨122,0,125⟩,⟨123,0,44⟩]
set_option maxHeartbeats 0 in
theorem certificate8_7_ok : certificate8_7.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_8 : List PosRun := [⟨124,0,122⟩,⟨125,0,45⟩,⟨126,0,119⟩,⟨127,0,45⟩,⟨128,0,116⟩,⟨129,0,44⟩,⟨130,0,113⟩,⟨131,0,44⟩,⟨132,0,109⟩,⟨133,0,43⟩,⟨134,0,106⟩,⟨135,0,42⟩,⟨136,0,102⟩,⟨137,0,41⟩,⟨138,0,98⟩,⟨139,0,39⟩]
set_option maxHeartbeats 0 in
theorem certificate8_8_ok : certificate8_8.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_9 : List PosRun := [⟨140,0,93⟩,⟨141,0,38⟩,⟨142,0,89⟩,⟨143,0,36⟩,⟨144,0,84⟩,⟨145,0,34⟩,⟨146,0,79⟩,⟨147,0,32⟩,⟨148,0,74⟩,⟨149,0,29⟩,⟨150,0,68⟩,⟨151,0,27⟩,⟨152,0,62⟩,⟨153,0,24⟩,⟨154,0,56⟩,⟨155,0,21⟩]
set_option maxHeartbeats 0 in
theorem certificate8_9_ok : certificate8_9.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_10 : List PosRun := [⟨155,66,76⟩,⟨156,0,48⟩,⟨157,0,18⟩,⟨157,59,80⟩,⟨158,0,40⟩,⟨159,0,15⟩,⟨159,53,82⟩,⟨160,0,30⟩,⟨161,0,11⟩,⟨161,47,83⟩,⟨162,0,16⟩,⟨163,0,6⟩,⟨163,39,84⟩,⟨165,32,84⟩,⟨167,28,84⟩,⟨169,24,83⟩]
set_option maxHeartbeats 0 in
theorem certificate8_10_ok : certificate8_10.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_11 : List PosRun := [⟨171,21,82⟩,⟨173,17,81⟩,⟨175,14,81⟩,⟨177,11,80⟩,⟨179,8,79⟩,⟨181,5,79⟩,⟨183,3,78⟩,⟨185,1,77⟩,⟨186,0,0⟩,⟨187,0,76⟩,⟨188,0,2⟩,⟨189,0,75⟩,⟨190,0,3⟩,⟨191,0,74⟩,⟨192,0,5⟩,⟨193,0,73⟩]
set_option maxHeartbeats 0 in
theorem certificate8_11_ok : certificate8_11.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_12 : List PosRun := [⟨194,0,6⟩,⟨195,0,72⟩,⟨196,0,7⟩,⟨197,0,70⟩,⟨198,0,8⟩,⟨199,0,69⟩,⟨200,0,10⟩,⟨201,0,68⟩,⟨202,0,11⟩,⟨203,0,66⟩,⟨204,0,12⟩,⟨205,0,65⟩,⟨206,0,13⟩,⟨207,0,63⟩,⟨208,0,13⟩,⟨209,0,62⟩]
set_option maxHeartbeats 0 in
theorem certificate8_12_ok : certificate8_12.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_13 : List PosRun := [⟨210,0,14⟩,⟨211,0,60⟩,⟨212,0,15⟩,⟨213,0,58⟩,⟨214,0,15⟩,⟨215,0,56⟩,⟨216,0,16⟩,⟨217,0,55⟩,⟨218,0,16⟩,⟨219,0,53⟩,⟨220,0,16⟩,⟨221,0,50⟩,⟨222,0,17⟩,⟨223,0,48⟩,⟨224,0,17⟩,⟨225,0,46⟩]
set_option maxHeartbeats 0 in
theorem certificate8_13_ok : certificate8_13.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_14 : List PosRun := [⟨226,0,17⟩,⟨227,0,44⟩,⟨228,0,17⟩,⟨229,0,42⟩,⟨230,0,17⟩,⟨231,0,40⟩,⟨232,0,17⟩,⟨233,0,37⟩,⟨234,0,16⟩,⟨235,0,35⟩,⟨236,0,16⟩,⟨237,0,33⟩,⟨238,0,16⟩,⟨239,0,30⟩,⟨240,0,16⟩,⟨241,0,28⟩]
set_option maxHeartbeats 0 in
theorem certificate8_14_ok : certificate8_14.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_15 : List PosRun := [⟨242,0,15⟩,⟨243,0,25⟩,⟨244,0,15⟩,⟨245,0,23⟩,⟨246,0,14⟩,⟨247,0,21⟩,⟨248,0,14⟩,⟨249,0,18⟩,⟨250,0,13⟩,⟨251,0,16⟩,⟨252,0,13⟩,⟨253,0,13⟩,⟨254,0,13⟩,⟨255,0,11⟩,⟨256,0,12⟩,⟨257,0,8⟩]
set_option maxHeartbeats 0 in
theorem certificate8_15_ok : certificate8_15.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_16 : List PosRun := [⟨258,0,11⟩,⟨259,0,5⟩,⟨260,0,9⟩,⟨261,0,1⟩,⟨262,1,6⟩,⟨268,0,0⟩,⟨269,0,7⟩,⟨270,0,1⟩,⟨271,0,12⟩,⟨272,0,1⟩,⟨273,0,14⟩,⟨274,0,0⟩,⟨275,0,16⟩,⟨276,0,0⟩,⟨277,0,17⟩,⟨279,1,16⟩]
set_option maxHeartbeats 0 in
theorem certificate8_16_ok : certificate8_16.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_17 : List PosRun := [⟨281,9,12⟩,⟨318,29,36⟩,⟨320,26,41⟩,⟨322,24,45⟩,⟨324,23,48⟩,⟨326,22,51⟩,⟨328,22,53⟩,⟨330,21,56⟩,⟨332,21,58⟩,⟨334,21,60⟩,⟨336,21,62⟩,⟨338,21,64⟩,⟨340,21,66⟩,⟨342,22,68⟩,⟨344,23,70⟩,⟨346,23,72⟩]
set_option maxHeartbeats 0 in
theorem certificate8_17_ok : certificate8_17.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_18 : List PosRun := [⟨348,24,74⟩,⟨350,25,75⟩,⟨352,26,77⟩,⟨354,28,78⟩,⟨356,29,80⟩,⟨358,31,82⟩,⟨360,32,83⟩,⟨362,35,84⟩,⟨364,37,86⟩,⟨366,39,87⟩,⟨368,41,88⟩,⟨370,0,9⟩,⟨370,49,87⟩,⟨371,0,19⟩,⟨372,0,14⟩,⟨372,58,86⟩]
set_option maxHeartbeats 0 in
theorem certificate8_18_ok : certificate8_18.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_19 : List PosRun := [⟨373,0,32⟩,⟨374,0,17⟩,⟨374,66,84⟩,⟨375,0,41⟩,⟨376,0,20⟩,⟨377,0,49⟩,⟨378,0,22⟩,⟨379,0,57⟩,⟨380,0,25⟩,⟨381,0,64⟩,⟨382,0,27⟩,⟨383,0,70⟩,⟨384,0,30⟩,⟨385,0,76⟩,⟨386,0,32⟩,⟨387,0,82⟩]
set_option maxHeartbeats 0 in
theorem certificate8_19_ok : certificate8_19.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_20 : List PosRun := [⟨388,0,35⟩,⟨389,0,87⟩,⟨390,0,37⟩,⟨391,0,92⟩,⟨392,0,40⟩,⟨393,0,97⟩,⟨394,0,43⟩,⟨395,0,102⟩,⟨396,0,45⟩,⟨397,0,106⟩,⟨398,0,48⟩,⟨399,0,110⟩,⟨400,0,51⟩,⟨401,0,115⟩,⟨402,0,53⟩,⟨403,0,119⟩]
set_option maxHeartbeats 0 in
theorem certificate8_20_ok : certificate8_20.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_21 : List PosRun := [⟨404,0,56⟩,⟨405,0,122⟩,⟨406,0,58⟩,⟨407,0,126⟩,⟨408,0,60⟩,⟨409,0,129⟩,⟨410,0,62⟩,⟨411,0,133⟩,⟨412,0,63⟩,⟨413,0,136⟩,⟨414,0,64⟩,⟨415,0,139⟩,⟨416,0,64⟩,⟨417,0,142⟩,⟨418,0,64⟩,⟨419,0,145⟩]
set_option maxHeartbeats 0 in
theorem certificate8_21_ok : certificate8_21.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_22 : List PosRun := [⟨420,0,63⟩,⟨421,0,147⟩,⟨422,0,61⟩,⟨423,0,150⟩,⟨424,0,60⟩,⟨425,0,152⟩,⟨426,0,58⟩,⟨427,0,154⟩,⟨428,0,56⟩,⟨429,0,156⟩,⟨430,0,54⟩,⟨431,0,158⟩,⟨432,0,52⟩,⟨433,0,160⟩,⟨434,0,50⟩,⟨435,0,161⟩]
set_option maxHeartbeats 0 in
theorem certificate8_22_ok : certificate8_22.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_23 : List PosRun := [⟨436,0,48⟩,⟨437,0,163⟩,⟨438,0,46⟩,⟨439,0,164⟩,⟨440,0,44⟩,⟨441,0,165⟩,⟨442,0,41⟩,⟨443,0,166⟩,⟨444,0,39⟩,⟨445,0,167⟩,⟨446,0,36⟩,⟨447,0,168⟩,⟨448,0,33⟩,⟨449,0,169⟩,⟨450,0,30⟩,⟨451,0,169⟩]
set_option maxHeartbeats 0 in
theorem certificate8_23_ok : certificate8_23.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_24 : List PosRun := [⟨452,0,27⟩,⟨453,0,170⟩,⟨454,0,24⟩,⟨455,0,170⟩,⟨456,0,21⟩,⟨457,0,170⟩,⟨458,0,17⟩,⟨459,0,170⟩,⟨460,0,14⟩,⟨461,0,170⟩,⟨462,0,10⟩,⟨463,0,170⟩,⟨464,0,6⟩,⟨465,0,170⟩,⟨466,0,2⟩,⟨467,0,169⟩]
set_option maxHeartbeats 0 in
theorem certificate8_24_ok : certificate8_24.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_25 : List PosRun := [⟨469,3,169⟩,⟨471,11,168⟩,⟨472,0,10⟩,⟨473,0,3⟩,⟨473,21,167⟩,⟨474,0,20⟩,⟨475,0,8⟩,⟨475,27,165⟩,⟨476,0,26⟩,⟨477,0,13⟩,⟨477,31,164⟩,⟨478,0,31⟩,⟨479,0,18⟩,⟨479,34,163⟩,⟨480,0,36⟩,⟨481,0,24⟩]
set_option maxHeartbeats 0 in
theorem certificate8_25_ok : certificate8_25.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_26 : List PosRun := [⟨481,35,161⟩,⟨482,0,39⟩,⟨483,0,19⟩,⟨483,20,29⟩,⟨483,30,39⟩,⟨483,40,79⟩,⟨483,80,159⟩,⟨484,0,42⟩,⟨485,0,39⟩,⟨485,40,78⟩,⟨485,79,157⟩,⟨486,0,45⟩,⟨487,0,38⟩,⟨487,39,77⟩,⟨487,78,155⟩,⟨488,0,47⟩]
set_option maxHeartbeats 0 in
theorem certificate8_26_ok : certificate8_26.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8_27 : List PosRun := [⟨489,0,38⟩,⟨489,39,76⟩,⟨489,77,153⟩,⟨490,0,49⟩,⟨491,0,37⟩,⟨491,38,75⟩,⟨491,76,151⟩,⟨492,0,50⟩,⟨493,0,37⟩,⟨493,38,74⟩,⟨493,75,148⟩,⟨494,0,52⟩,⟨495,0,36⟩,⟨495,37,73⟩,⟨495,74,146⟩]
set_option maxHeartbeats 0 in
theorem certificate8_27_ok : certificate8_27.all (directCheckCached directBox8) = true := by decide +kernel
def certificate8 : List PosRun := ((((certificate8_0 ++ (certificate8_1 ++ certificate8_2)) ++ ((certificate8_3 ++ certificate8_4) ++ (certificate8_5 ++ certificate8_6))) ++ ((certificate8_7 ++ (certificate8_8 ++ certificate8_9)) ++ ((certificate8_10 ++ certificate8_11) ++ (certificate8_12 ++ certificate8_13)))) ++ (((certificate8_14 ++ (certificate8_15 ++ certificate8_16)) ++ ((certificate8_17 ++ certificate8_18) ++ (certificate8_19 ++ certificate8_20))) ++ ((certificate8_21 ++ (certificate8_22 ++ certificate8_23)) ++ ((certificate8_24 ++ certificate8_25) ++ (certificate8_26 ++ certificate8_27)))))

set_option maxHeartbeats 0 in
theorem structure8 : (structurallyValid 0 certificate8 && decide (25992 ≤ runCount certificate8)) = true := by
  decide +kernel
theorem verified8 : directVerify directBox8 certificate8 = true := by
  have hc : certificate8.all (directCheckCached directBox8) = true := by
    simp only [certificate8,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨certificate8_0_ok,⟨certificate8_1_ok,certificate8_2_ok⟩⟩,⟨⟨certificate8_3_ok,certificate8_4_ok⟩,⟨certificate8_5_ok,certificate8_6_ok⟩⟩⟩,⟨⟨certificate8_7_ok,⟨certificate8_8_ok,certificate8_9_ok⟩⟩,⟨⟨certificate8_10_ok,certificate8_11_ok⟩,⟨certificate8_12_ok,certificate8_13_ok⟩⟩⟩⟩,⟨⟨⟨certificate8_14_ok,⟨certificate8_15_ok,certificate8_16_ok⟩⟩,⟨⟨certificate8_17_ok,certificate8_18_ok⟩,⟨certificate8_19_ok,certificate8_20_ok⟩⟩⟩,⟨⟨certificate8_21_ok,⟨certificate8_22_ok,certificate8_23_ok⟩⟩,⟨⟨certificate8_24_ok,certificate8_25_ok⟩,⟨certificate8_26_ok,certificate8_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,structure8,Bool.true_and]
  have he : directCheckCached directBox8 = directCheck directBox8 := funext (directCheckCached_eq directBox8)
  exact (congrArg (fun f => certificate8.all f = true) he).mp hc

def directBox9 : H4Box := anisoBox 4 2 2 3 1 1
def certificate9_0 : List PosRun := [⟨0,0,69⟩,⟨1,0,54⟩,⟨2,0,65⟩,⟨3,0,54⟩,⟨4,0,63⟩,⟨5,0,53⟩,⟨6,0,62⟩,⟨7,0,52⟩,⟨8,0,61⟩,⟨9,0,52⟩,⟨10,0,59⟩,⟨11,0,51⟩,⟨12,0,58⟩,⟨13,0,51⟩,⟨14,0,56⟩,⟨15,0,50⟩]
set_option maxHeartbeats 0 in
theorem certificate9_0_ok : certificate9_0.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_1 : List PosRun := [⟨16,0,55⟩,⟨17,0,49⟩,⟨18,0,54⟩,⟨19,0,49⟩,⟨20,0,52⟩,⟨21,0,48⟩,⟨22,0,51⟩,⟨23,0,48⟩,⟨24,0,49⟩,⟨25,0,47⟩,⟨26,0,48⟩,⟨27,0,46⟩,⟨28,0,46⟩,⟨29,0,46⟩,⟨30,0,44⟩,⟨31,0,45⟩]
set_option maxHeartbeats 0 in
theorem certificate9_1_ok : certificate9_1.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_2 : List PosRun := [⟨32,0,42⟩,⟨33,0,45⟩,⟨34,0,40⟩,⟨35,0,44⟩,⟨36,0,38⟩,⟨37,0,43⟩,⟨38,0,36⟩,⟨39,0,42⟩,⟨40,0,34⟩,⟨41,0,41⟩,⟨42,0,31⟩,⟨43,0,40⟩,⟨44,0,29⟩,⟨44,95,103⟩,⟨45,0,39⟩,⟨46,0,27⟩]
set_option maxHeartbeats 0 in
theorem certificate9_2_ok : certificate9_2.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_3 : List PosRun := [⟨46,82,114⟩,⟨47,0,37⟩,⟨48,0,24⟩,⟨48,74,120⟩,⟨49,0,35⟩,⟨50,0,22⟩,⟨50,67,125⟩,⟨51,0,33⟩,⟨52,0,19⟩,⟨52,61,129⟩,⟨53,0,30⟩,⟨54,0,16⟩,⟨54,54,132⟩,⟨55,0,27⟩,⟨56,0,13⟩,⟨56,47,135⟩]
set_option maxHeartbeats 0 in
theorem certificate9_3_ok : certificate9_3.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_4 : List PosRun := [⟨57,0,22⟩,⟨58,0,9⟩,⟨58,39,138⟩,⟨59,0,15⟩,⟨60,29,140⟩,⟨62,23,142⟩,⟨64,18,144⟩,⟨66,14,145⟩,⟨68,9,147⟩,⟨70,5,148⟩,⟨72,0,149⟩,⟨74,0,149⟩,⟨75,0,2⟩,⟨76,0,150⟩,⟨77,0,5⟩,⟨78,0,150⟩]
set_option maxHeartbeats 0 in
theorem certificate9_4_ok : certificate9_4.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_5 : List PosRun := [⟨79,0,8⟩,⟨80,0,151⟩,⟨81,0,10⟩,⟨82,0,151⟩,⟨83,0,13⟩,⟨84,0,151⟩,⟨85,0,15⟩,⟨86,0,151⟩,⟨87,0,18⟩,⟨88,0,151⟩,⟨89,0,20⟩,⟨90,0,151⟩,⟨91,0,23⟩,⟨92,0,150⟩,⟨93,0,25⟩,⟨94,0,149⟩]
set_option maxHeartbeats 0 in
theorem certificate9_5_ok : certificate9_5.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_6 : List PosRun := [⟨95,0,27⟩,⟨96,0,149⟩,⟨97,0,29⟩,⟨98,0,148⟩,⟨99,0,31⟩,⟨100,0,147⟩,⟨101,0,33⟩,⟨102,0,145⟩,⟨103,0,35⟩,⟨104,0,144⟩,⟨105,0,36⟩,⟨106,0,143⟩,⟨107,0,38⟩,⟨108,0,141⟩,⟨109,0,40⟩,⟨110,0,139⟩]
set_option maxHeartbeats 0 in
theorem certificate9_6_ok : certificate9_6.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_7 : List PosRun := [⟨111,0,41⟩,⟨112,0,137⟩,⟨113,0,42⟩,⟨114,0,135⟩,⟨115,0,43⟩,⟨116,0,133⟩,⟨117,0,44⟩,⟨118,0,130⟩,⟨119,0,45⟩,⟨120,0,127⟩,⟨121,0,45⟩,⟨122,0,125⟩,⟨123,0,45⟩,⟨124,0,122⟩,⟨125,0,45⟩,⟨126,0,118⟩]
set_option maxHeartbeats 0 in
theorem certificate9_7_ok : certificate9_7.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_8 : List PosRun := [⟨127,0,45⟩,⟨128,0,115⟩,⟨129,0,45⟩,⟨130,0,112⟩,⟨131,0,44⟩,⟨132,0,108⟩,⟨133,0,43⟩,⟨134,0,104⟩,⟨135,0,42⟩,⟨136,0,100⟩,⟨137,0,41⟩,⟨138,0,96⟩,⟨139,0,39⟩,⟨140,0,92⟩,⟨141,0,37⟩,⟨142,0,87⟩]
set_option maxHeartbeats 0 in
theorem certificate9_8_ok : certificate9_8.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_9 : List PosRun := [⟨143,0,35⟩,⟨144,0,82⟩,⟨145,0,33⟩,⟨146,0,77⟩,⟨147,0,31⟩,⟨148,0,72⟩,⟨149,0,28⟩,⟨150,0,66⟩,⟨151,0,26⟩,⟨152,0,60⟩,⟨153,0,23⟩,⟨154,0,53⟩,⟨155,0,20⟩,⟨155,63,79⟩,⟨156,0,45⟩,⟨157,0,17⟩]
set_option maxHeartbeats 0 in
theorem certificate9_9_ok : certificate9_9.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_10 : List PosRun := [⟨157,57,82⟩,⟨158,0,36⟩,⟨159,0,14⟩,⟨159,51,83⟩,⟨160,0,25⟩,⟨161,0,10⟩,⟨161,44,84⟩,⟨162,0,6⟩,⟨163,0,1⟩,⟨163,36,85⟩,⟨165,31,84⟩,⟨167,27,84⟩,⟨169,23,83⟩,⟨171,19,82⟩,⟨173,16,82⟩,⟨175,13,81⟩]
set_option maxHeartbeats 0 in
theorem certificate9_10_ok : certificate9_10.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_11 : List PosRun := [⟨177,10,80⟩,⟨179,7,79⟩,⟨181,5,78⟩,⟨183,3,78⟩,⟨185,1,77⟩,⟨186,0,0⟩,⟨187,0,76⟩,⟨188,0,2⟩,⟨189,0,75⟩,⟨190,0,3⟩,⟨191,0,74⟩,⟨192,0,5⟩,⟨193,0,72⟩,⟨194,0,6⟩,⟨195,0,71⟩,⟨196,0,7⟩]
set_option maxHeartbeats 0 in
theorem certificate9_11_ok : certificate9_11.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_12 : List PosRun := [⟨197,0,70⟩,⟨198,0,8⟩,⟨199,0,69⟩,⟨200,0,9⟩,⟨201,0,67⟩,⟨202,0,10⟩,⟨203,0,66⟩,⟨204,0,11⟩,⟨205,0,64⟩,⟨206,0,12⟩,⟨207,0,63⟩,⟨208,0,13⟩,⟨209,0,61⟩,⟨210,0,14⟩,⟨211,0,59⟩,⟨212,0,14⟩]
set_option maxHeartbeats 0 in
theorem certificate9_12_ok : certificate9_12.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_13 : List PosRun := [⟨213,0,58⟩,⟨214,0,15⟩,⟨215,0,56⟩,⟨216,0,15⟩,⟨217,0,54⟩,⟨218,0,16⟩,⟨219,0,52⟩,⟨220,0,16⟩,⟨221,0,50⟩,⟨222,0,16⟩,⟨223,0,48⟩,⟨224,0,16⟩,⟨225,0,45⟩,⟨226,0,16⟩,⟨227,0,43⟩,⟨228,0,16⟩]
set_option maxHeartbeats 0 in
theorem certificate9_13_ok : certificate9_13.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_14 : List PosRun := [⟨229,0,41⟩,⟨230,0,16⟩,⟨231,0,39⟩,⟨232,0,16⟩,⟨233,0,36⟩,⟨234,0,15⟩,⟨235,0,34⟩,⟨236,0,15⟩,⟨237,0,32⟩,⟨238,0,15⟩,⟨239,0,29⟩,⟨240,0,14⟩,⟨241,0,27⟩,⟨242,0,14⟩,⟨243,0,25⟩,⟨244,0,14⟩]
set_option maxHeartbeats 0 in
theorem certificate9_14_ok : certificate9_14.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_15 : List PosRun := [⟨245,0,22⟩,⟨246,0,13⟩,⟨247,0,20⟩,⟨248,0,13⟩,⟨249,0,17⟩,⟨250,0,12⟩,⟨251,0,15⟩,⟨252,0,12⟩,⟨253,0,12⟩,⟨254,0,11⟩,⟨255,0,10⟩,⟨256,0,11⟩,⟨257,0,7⟩,⟨258,0,9⟩,⟨259,0,3⟩,⟨260,0,7⟩]
set_option maxHeartbeats 0 in
theorem certificate9_15_ok : certificate9_15.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_16 : List PosRun := [⟨261,0,0⟩,⟨267,0,3⟩,⟨268,0,0⟩,⟨269,0,9⟩,⟨270,0,1⟩,⟨271,0,12⟩,⟨272,0,0⟩,⟨273,0,14⟩,⟨274,0,0⟩,⟨275,0,15⟩,⟨277,0,15⟩,⟨279,8,11⟩,⟨316,28,35⟩,⟨318,25,40⟩,⟨320,23,44⟩,⟨322,22,47⟩]
set_option maxHeartbeats 0 in
theorem certificate9_16_ok : certificate9_16.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_17 : List PosRun := [⟨324,21,50⟩,⟨326,20,52⟩,⟨328,20,55⟩,⟨330,20,57⟩,⟨332,20,59⟩,⟨334,20,61⟩,⟨336,20,64⟩,⟨338,20,65⟩,⟨340,21,67⟩,⟨342,21,69⟩,⟨344,22,71⟩,⟨346,23,73⟩,⟨348,24,74⟩,⟨350,25,76⟩,⟨352,26,78⟩,⟨354,27,79⟩]
set_option maxHeartbeats 0 in
theorem certificate9_17_ok : certificate9_17.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_18 : List PosRun := [⟨356,29,81⟩,⟨358,31,82⟩,⟨360,33,83⟩,⟨362,35,85⟩,⟨364,37,86⟩,⟨366,39,87⟩,⟨368,0,2⟩,⟨368,43,88⟩,⟨369,0,6⟩,⟨370,0,11⟩,⟨370,52,87⟩,⟨371,0,25⟩,⟨372,0,15⟩,⟨372,61,85⟩,⟨373,0,36⟩,⟨374,0,18⟩]
set_option maxHeartbeats 0 in
theorem certificate9_18_ok : certificate9_18.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_19 : List PosRun := [⟨374,69,82⟩,⟨375,0,45⟩,⟨376,0,21⟩,⟨377,0,52⟩,⟨378,0,23⟩,⟨379,0,60⟩,⟨380,0,26⟩,⟨381,0,66⟩,⟨382,0,28⟩,⟨383,0,72⟩,⟨384,0,31⟩,⟨385,0,78⟩,⟨386,0,33⟩,⟨387,0,84⟩,⟨388,0,36⟩,⟨389,0,89⟩]
set_option maxHeartbeats 0 in
theorem certificate9_19_ok : certificate9_19.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_20 : List PosRun := [⟨390,0,38⟩,⟨391,0,94⟩,⟨392,0,41⟩,⟨393,0,99⟩,⟨394,0,44⟩,⟨395,0,103⟩,⟨396,0,47⟩,⟨397,0,108⟩,⟨398,0,49⟩,⟨399,0,112⟩,⟨400,0,52⟩,⟨401,0,116⟩,⟨402,0,55⟩,⟨403,0,120⟩,⟨404,0,57⟩,⟨405,0,124⟩]
set_option maxHeartbeats 0 in
theorem certificate9_20_ok : certificate9_20.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_21 : List PosRun := [⟨406,0,59⟩,⟨407,0,127⟩,⟨408,0,61⟩,⟨409,0,131⟩,⟨410,0,63⟩,⟨411,0,134⟩,⟨412,0,64⟩,⟨413,0,137⟩,⟨414,0,64⟩,⟨415,0,140⟩,⟨416,0,63⟩,⟨417,0,143⟩,⟨418,0,63⟩,⟨419,0,145⟩,⟨420,0,61⟩,⟨421,0,148⟩]
set_option maxHeartbeats 0 in
theorem certificate9_21_ok : certificate9_21.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_22 : List PosRun := [⟨422,0,60⟩,⟨423,0,150⟩,⟨424,0,58⟩,⟨425,0,153⟩,⟨426,0,57⟩,⟨427,0,155⟩,⟨428,0,55⟩,⟨429,0,157⟩,⟨430,0,53⟩,⟨431,0,158⟩,⟨432,0,51⟩,⟨433,0,160⟩,⟨434,0,49⟩,⟨435,0,162⟩,⟨436,0,47⟩,⟨437,0,163⟩]
set_option maxHeartbeats 0 in
theorem certificate9_22_ok : certificate9_22.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_23 : List PosRun := [⟨438,0,44⟩,⟨439,0,164⟩,⟨440,0,42⟩,⟨441,0,165⟩,⟨442,0,40⟩,⟨443,0,166⟩,⟨444,0,37⟩,⟨445,0,167⟩,⟨446,0,34⟩,⟨447,0,168⟩,⟨448,0,31⟩,⟨449,0,169⟩,⟨450,0,28⟩,⟨451,0,169⟩,⟨452,0,25⟩,⟨453,0,170⟩]
set_option maxHeartbeats 0 in
theorem certificate9_23_ok : certificate9_23.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_24 : List PosRun := [⟨454,0,22⟩,⟨455,0,170⟩,⟨456,0,19⟩,⟨457,0,170⟩,⟨458,0,15⟩,⟨459,0,170⟩,⟨460,0,12⟩,⟨461,0,170⟩,⟨462,0,8⟩,⟨463,0,169⟩,⟨464,0,4⟩,⟨465,0,169⟩,⟨466,0,0⟩,⟨467,0,168⟩,⟨469,7,168⟩,⟨471,16,167⟩]
set_option maxHeartbeats 0 in
theorem certificate9_24_ok : certificate9_24.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_25 : List PosRun := [⟨472,0,15⟩,⟨473,0,5⟩,⟨473,24,166⟩,⟨474,0,23⟩,⟨475,0,9⟩,⟨475,30,164⟩,⟨476,0,28⟩,⟨477,0,14⟩,⟨477,33,163⟩,⟨478,0,33⟩,⟨479,0,19⟩,⟨479,36,161⟩,⟨480,0,37⟩,⟨481,0,25⟩,⟨481,37,159⟩,⟨482,0,40⟩]
set_option maxHeartbeats 0 in
theorem certificate9_25_ok : certificate9_25.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_26 : List PosRun := [⟨483,0,19⟩,⟨483,20,29⟩,⟨483,30,34⟩,⟨483,35,39⟩,⟨483,40,79⟩,⟨483,80,158⟩,⟨484,0,43⟩,⟨485,0,39⟩,⟨485,40,78⟩,⟨485,79,156⟩,⟨486,0,46⟩,⟨487,0,38⟩,⟨487,39,76⟩,⟨487,77,153⟩,⟨488,0,48⟩,⟨489,0,37⟩]
set_option maxHeartbeats 0 in
theorem certificate9_26_ok : certificate9_26.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9_27 : List PosRun := [⟨489,38,75⟩,⟨489,76,151⟩,⟨490,0,49⟩,⟨491,0,37⟩,⟨491,38,74⟩,⟨491,75,149⟩,⟨492,0,51⟩,⟨493,0,36⟩,⟨493,37,73⟩,⟨493,74,146⟩,⟨494,0,52⟩,⟨495,0,35⟩,⟨495,36,71⟩,⟨495,72,143⟩]
set_option maxHeartbeats 0 in
theorem certificate9_27_ok : certificate9_27.all (directCheckCached directBox9) = true := by decide +kernel
def certificate9 : List PosRun := ((((certificate9_0 ++ (certificate9_1 ++ certificate9_2)) ++ ((certificate9_3 ++ certificate9_4) ++ (certificate9_5 ++ certificate9_6))) ++ ((certificate9_7 ++ (certificate9_8 ++ certificate9_9)) ++ ((certificate9_10 ++ certificate9_11) ++ (certificate9_12 ++ certificate9_13)))) ++ (((certificate9_14 ++ (certificate9_15 ++ certificate9_16)) ++ ((certificate9_17 ++ certificate9_18) ++ (certificate9_19 ++ certificate9_20))) ++ ((certificate9_21 ++ (certificate9_22 ++ certificate9_23)) ++ ((certificate9_24 ++ certificate9_25) ++ (certificate9_26 ++ certificate9_27)))))

set_option maxHeartbeats 0 in
theorem structure9 : (structurallyValid 0 certificate9 && decide (25992 ≤ runCount certificate9)) = true := by
  decide +kernel
theorem verified9 : directVerify directBox9 certificate9 = true := by
  have hc : certificate9.all (directCheckCached directBox9) = true := by
    simp only [certificate9,List.all_append,Bool.and_eq_true]
    exact ⟨⟨⟨⟨certificate9_0_ok,⟨certificate9_1_ok,certificate9_2_ok⟩⟩,⟨⟨certificate9_3_ok,certificate9_4_ok⟩,⟨certificate9_5_ok,certificate9_6_ok⟩⟩⟩,⟨⟨certificate9_7_ok,⟨certificate9_8_ok,certificate9_9_ok⟩⟩,⟨⟨certificate9_10_ok,certificate9_11_ok⟩,⟨certificate9_12_ok,certificate9_13_ok⟩⟩⟩⟩,⟨⟨⟨certificate9_14_ok,⟨certificate9_15_ok,certificate9_16_ok⟩⟩,⟨⟨certificate9_17_ok,certificate9_18_ok⟩,⟨certificate9_19_ok,certificate9_20_ok⟩⟩⟩,⟨⟨certificate9_21_ok,⟨certificate9_22_ok,certificate9_23_ok⟩⟩,⟨⟨certificate9_24_ok,certificate9_25_ok⟩,⟨certificate9_26_ok,certificate9_27_ok⟩⟩⟩⟩⟩
  simp only [directVerify,structure9,Bool.true_and]
  have he : directCheckCached directBox9 = directCheck directBox9 := funext (directCheckCached_eq directBox9)
  exact (congrArg (fun f => certificate9.all f = true) he).mp hc


theorem h4_proof : H4 := by
  apply exact_H4_from_direct
  intro b hb
  have h : b = directBox0 ∨ b = directBox1 ∨ b = directBox2 ∨ b = directBox3 ∨ b = directBox4 ∨ b = directBox5 ∨ b = directBox6 ∨ b = directBox7 ∨ b = directBox8 ∨ b = directBox9 := by
    simpa only [smallBoxes,List.mem_cons,List.not_mem_nil,or_false,directBox0,directBox1,directBox2,directBox3,directBox4,directBox5,directBox6,directBox7,directBox8,directBox9] using hb
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨certificate0,verified0⟩
  · exact ⟨certificate1,verified1⟩
  · exact ⟨certificate2,verified2⟩
  · exact ⟨certificate3,verified3⟩
  · exact ⟨certificate4,verified4⟩
  · exact ⟨certificate5,verified5⟩
  · exact ⟨certificate6,verified6⟩
  · exact ⟨certificate7,verified7⟩
  · exact ⟨certificate8,verified8⟩
  · exact ⟨certificate9,verified9⟩

end DotErdos114

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 :=
  DotErdos114.h4_proof
