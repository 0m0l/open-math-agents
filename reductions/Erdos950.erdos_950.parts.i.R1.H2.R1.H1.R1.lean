import OMAReductions.R_Erdos950_erdos_950_parts_i_R1_H2_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring

/-!
Use the counts of primes in `[n-d,n)` and the telescoping weight
`1/d - 1/(d+1)`. The logarithmic mass above the cutoff tends to one
as the cutoff exponent tends to zero. The two inputs separate the
short polynomial windows from the larger windows, beyond the
classical short-interval prime number theorem threshold.

Problem source: https://www.erdosproblems.com/950
The larger-window input is covered by the short-interval prime number
theorem of Huxley, `On the difference between consecutive primes`, 1972.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1_H1_R1

private theorem telescope (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ d ∈ Ico a b, (f d - f (d + 1)) = f a - f b := by
  revert hab
  induction b with
  | zero =>
    intro ha
    have h : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    intro ha
    by_cases h : a ≤ b
    · rw [sum_Ico_succ_top h, ih h]
      ring
    · have heq : a = b + 1 := by omega
      subst a
      simp

private theorem window_weight_le (n a : ℕ) (ha : a ≤ n) :
    ∑ d ∈ Ico a n, (((Ico (n - d) n).filter Nat.Prime).card : ℝ) *
        ((d : ℝ)⁻¹ - ((d : ℝ) + 1)⁻¹) ≤
      ∑ p ∈ (range n).filter Nat.Prime, ((n : ℝ) - p)⁻¹ := by
  classical
  let s := (range n).filter Nat.Prime
  let w (d : ℕ) : ℝ := (d : ℝ)⁻¹ - ((d : ℝ) + 1)⁻¹
  have window (d : ℕ) :
      (Ico (n - d) n).filter Nat.Prime = s.filter (fun p => n - p ≤ d) := by
    ext p
    simp only [s, mem_filter, mem_Ico, mem_range, Nat.sub_le_iff_le_add, Nat.add_comm]
    tauto
  have expand (d : ℕ) :
      (((Ico (n - d) n).filter Nat.Prime).card : ℝ) * w d =
        ∑ p ∈ s, if n - p ≤ d then w d else 0 := by
    rw [window d, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
  change ∑ d ∈ Ico a n, (((Ico (n - d) n).filter Nat.Prime).card : ℝ) * w d ≤
    ∑ p ∈ s, ((n : ℝ) - p)⁻¹
  calc
    _ = ∑ d ∈ Ico a n, ∑ p ∈ s, if n - p ≤ d then w d else 0 :=
      sum_congr rfl (fun d _ => expand d)
    _ = ∑ p ∈ s, ∑ d ∈ Ico a n, if n - p ≤ d then w d else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hpn := mem_range.mp (mem_filter.mp (show p ∈ (range n).filter Nat.Prime from hp)).1
      have hset : (Ico a n).filter (fun d => n - p ≤ d) = Ico (max a (n - p)) n := by
        ext d
        simp only [mem_filter, mem_Ico, max_le_iff]
        tauto
      have hmax : max a (n - p) ≤ n := max_le ha (Nat.sub_le _ _)
      have ht := telescope (fun d : ℕ => (d : ℝ)⁻¹) (max a (n - p)) n hmax
      simp only [Nat.cast_add, Nat.cast_one] at ht
      rw [← sum_filter, hset]
      change (∑ d ∈ Ico (max a (n - p)) n, ((d : ℝ)⁻¹ - ((d : ℝ) + 1)⁻¹)) ≤
        ((n : ℝ) - p)⁻¹
      rw [ht]
      have hd : 0 < (n : ℝ) - p := sub_pos.mpr (by exact_mod_cast hpn)
      have hbound : (n : ℝ) - p ≤ (max a (n - p) : ℕ) := by
        rw [← Nat.cast_sub hpn.le]
        exact_mod_cast le_max_right a (n - p)
      have h_inv := inv_anti₀ hd hbound
      have hn_inv : 0 ≤ (n : ℝ)⁻¹ := by positivity
      linarith

private theorem harmonic_block (a n : ℕ) (ha : a ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log ((a : ℝ) + 1) ≤
      ∑ d ∈ Ico a n, ((d : ℝ) + 1)⁻¹ := by
  have ht :
      (∑ d ∈ Ico a n,
      (-Real.log ((d : ℝ) + 1) - -Real.log (((d + 1 : ℕ) : ℝ) + 1))) =
        Real.log ((n : ℝ) + 1) - Real.log ((a : ℝ) + 1) := by
    rw [telescope (fun d : ℕ => -Real.log ((d : ℝ) + 1)) a n ha]
    ring
  rw [← ht]
  apply sum_le_sum
  intro d hd
  have hpos : 0 < (d : ℝ) + 1 := by positivity
  have hpos' : 0 < (d : ℝ) + 1 + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hpos' hpos)
  rw [Real.log_div hpos'.ne' hpos.ne'] at hlog
  have hquot : ((d : ℝ) + 1 + 1) / ((d : ℝ) + 1) - 1 = ((d : ℝ) + 1)⁻¹ := by
    field_simp [hpos.ne'] <;> ring
  rw [hquot] at hlog
  push_cast
  linarith

/-- Uniform lower counts in short polynomial windows. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, 1 ≤ d → d < n →
    d ^ 3 < n ^ 2 → Real.log (n : ℝ) ≤ (4 * (m : ℝ)) * Real.log ((d : ℝ) + 1) →
    (1 - (4 * (m : ℝ))⁻¹) * (d : ℝ) ≤
      Real.log (n : ℝ) * (((Ico (n - d) n).filter Nat.Prime).card : ℝ)

/-- The larger windows, starting at length `n^(2/3)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, 1 ≤ d → d < n →
    n ^ 2 ≤ d ^ 3 →
    (1 - (4 * (m : ℝ))⁻¹) * (d : ℝ) ≤
      Real.log (n : ℝ) * (((Ico (n - d) n).filter Nat.Prime).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1.H1 := by
  intro hlower hupper m hm
  obtain ⟨Nl, hNl⟩ := hlower m hm
  obtain ⟨Nu, hNu⟩ := hupper m hm
  refine ⟨max (max Nl Nu) (max 2 (2 ^ (4 * m))), ?_⟩
  intro n hn
  have hnNl : Nl ≤ n := (le_max_left Nl Nu).trans ((le_max_left _ _).trans hn)
  have hnNu : Nu ≤ n := (le_max_right Nl Nu).trans ((le_max_left _ _).trans hn)
  have hn₂ : 2 ≤ n := (le_max_left 2 _).trans ((le_max_right _ _).trans hn)
  have hnp : 2 ^ (4 * m) ≤ n := (le_max_right 2 _).trans ((le_max_right _ _).trans hn)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hnpos : 0 < (n : ℝ) := by linarith
  have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let b : ℝ := 4 * (m : ℝ)
  let c : ℝ := b⁻¹
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 ≤ c := inv_nonneg.mpr hb.le
  have hbc : b * c = 1 := mul_inv_cancel₀ hb.ne'
  have hc₁ : c ≤ 1 := by
    change b⁻¹ ≤ 1
    rw [← one_div]
    exact (div_le_iff₀ hb).2 (by dsimp [b]; linarith)
  have hblog : b * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (4 * m) ≤ n := by exact_mod_cast hnp
    simpa [Real.log_pow, b] using Real.log_le_log (by positivity) hpow
  have hlog₂ : Real.log 2 ≤ c * Real.log (n : ℝ) := calc
    _ = c * (b * Real.log 2) := by rw [← mul_assoc, mul_comm c b, hbc, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hblog hc
  let x := Real.exp (c * Real.log (n : ℝ))
  let a := Nat.floor x
  have hx₁ : 1 ≤ x := by
    change 1 ≤ Real.exp (c * Real.log (n : ℝ))
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hc hnlog.le)
  have hxpos : 0 < x := by linarith
  have hxn : x ≤ n := calc
    _ ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₁ hnlog.le)
    _ = _ := Real.exp_log hnpos
  have hax : (a : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hxa : x < (a : ℝ) + 1 := Nat.lt_floor_add_one x
  have ha₁ : 1 ≤ a := Nat.le_floor (by exact_mod_cast hx₁)
  have han : a ≤ n := by exact_mod_cast hax.trans hxn
  have hlogx : Real.log x = c * Real.log (n : ℝ) := Real.log_exp _
  have hcut : Real.log ((a : ℝ) + 1) ≤ 2 * c * Real.log (n : ℝ) := calc
    _ ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + c * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxpos.ne', hlogx]
    _ ≤ _ := by nlinarith only [hlog₂]
  have hscale (d : ℕ) (hd : d ∈ Ico a n) :
      (1 - c) * (d : ℝ) ≤
        Real.log (n : ℝ) * (((Ico (n - d) n).filter Nat.Prime).card : ℝ) := by
    obtain ⟨had, hdn⟩ := mem_Ico.mp hd
    have hdpos : 1 ≤ d := ha₁.trans had
    by_cases hshort : d ^ 3 < n ^ 2
    · have hdR : (a : ℝ) ≤ d := by exact_mod_cast had
      have hdx : x ≤ (d : ℝ) + 1 := hxa.le.trans (by linarith)
      have hlogd := Real.log_le_log hxpos hdx
      rw [hlogx] at hlogd
      have hwidth : Real.log (n : ℝ) ≤ b * Real.log ((d : ℝ) + 1) := calc
        _ = b * (c * Real.log (n : ℝ)) := by rw [← mul_assoc, hbc, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogd hb.le
      exact hNl n hnNl d hdpos hdn hshort hwidth
    · exact hNu n hnNu d hdpos hdn (le_of_not_gt hshort)
  let w (d : ℕ) : ℝ := (d : ℝ)⁻¹ - ((d : ℝ) + 1)⁻¹
  have hweighted :
      (1 - c) * ∑ d ∈ Ico a n, ((d : ℝ) + 1)⁻¹ ≤
        Real.log (n : ℝ) * ∑ d ∈ Ico a n,
          (((Ico (n - d) n).filter Nat.Prime).card : ℝ) * w d := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro d hd
    have hdpos : 0 < (d : ℝ) := by
      exact_mod_cast (show 0 < d from ha₁.trans (mem_Ico.mp hd).1)
    have hdpos' : 0 < (d : ℝ) + 1 := by linarith
    have hw : 0 ≤ w d := sub_nonneg.mpr (inv_anti₀ hdpos (by linarith))
    have hw_eq : (d : ℝ) * w d = ((d : ℝ) + 1)⁻¹ := by
      dsimp [w]
      field_simp [hdpos.ne', hdpos'.ne'] <;> ring
    calc
      _ = ((1 - c) * (d : ℝ)) * w d := by rw [← hw_eq, mul_assoc]
      _ ≤ (Real.log (n : ℝ) * (((Ico (n - d) n).filter Nat.Prime).card : ℝ)) * w d :=
        mul_le_mul_of_nonneg_right (hscale d hd) hw
      _ = _ := by ring
  have hmass : (1 - 2 * c) * Real.log (n : ℝ) ≤ ∑ d ∈ Ico a n, ((d : ℝ) + 1)⁻¹ := by
    have hgrow : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log hnpos (by linarith)
    nlinarith only [hcut, hgrow, harmonic_block a n han]
  have hcoef : 1 - 4 * c ≤ (1 - c) * (1 - 2 * c) := by
    nlinarith only [hc, sq_nonneg c]
  have hc4 : 4 * c = 1 / (m : ℝ) := by
    dsimp [c, b]
    field_simp [show (m : ℝ) ≠ 0 by linarith] <;> ring
  have hreal :
      1 - 1 / (m : ℝ) ≤ ∑ p ∈ (range n).filter Nat.Prime, ((n : ℝ) - p)⁻¹ := by
    rw [← hc4]
    apply (mul_le_mul_iff_left₀ hnlog).mp
    calc
      (1 - 4 * c) * Real.log (n : ℝ) ≤ ((1 - c) * (1 - 2 * c)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hnlog.le
      _ = (1 - c) * ((1 - 2 * c) * Real.log (n : ℝ)) := mul_assoc _ _ _
      _ ≤ (1 - c) * ∑ d ∈ Ico a n, ((d : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hc₁)
      _ ≤ Real.log (n : ℝ) * ∑ d ∈ Ico a n,
          (((Ico (n - d) n).filter Nat.Prime).card : ℝ) * w d := hweighted
      _ ≤ (∑ p ∈ (range n).filter Nat.Prime, ((n : ℝ) - p)⁻¹) * Real.log (n : ℝ) := by
        rw [mul_comm _ (Real.log (n : ℝ))]
        exact mul_le_mul_of_nonneg_left (window_weight_le n a han) hnlog.le
  have hcast : ((1 - 1 / (m : ℚ) : ℚ) : ℝ) ≤
      (((∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ)) : ℚ) : ℝ) := by
    push_cast
    simpa only [one_div] using hreal
  exact Rat.cast_le.mp hcast

end OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1_H1_R1
