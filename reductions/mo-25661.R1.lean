import OMAStatements.S_mo_25661
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Reduction mo-25661.R1 of MathOverflow 25661: for t > 0, m > 1, real k > 1 satisfying
-- sum_{a=1}^{m-1} a^k = t * m^k, the ratio k / m is irrational.
-- Credit: @vmancier
-- Proves via the Mean Value Theorem that t * (k + 1) < m, which eliminates losslessly
-- all m <= 3 (including m = 3, t = 1 via strict rpow inequality), all 2*t >= m, all r <= 0,
-- and all r >= 1/t, splitting the remaining conjecture into H1 (classical Erdos-Moser t = 1)
-- and H2 (generalized t >= 2).

namespace OMA.R_mo_25661_R1

open OMA.S_mo_25661

/-- Classical Erdos-Moser slice t = 1, reduced to m >= 4 and 0 < r < 1. -/
def H1 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ (k : ℝ), 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) = Real.rpow (m : ℝ) k →
    ∀ r : ℚ, (0 : ℚ) < r → r < 1 → k / (m : ℝ) ≠ (r : ℝ)

/-- Generalized slice t >= 2, reduced to 2*t < m and 0 < r < 1/t. -/
def H2 : Prop :=
  ∀ (t m : ℕ), 2 ≤ t → 2 * t < m → ∀ (k : ℝ), 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) = (t : ℝ) * Real.rpow (m : ℝ) k →
    ∀ r : ℚ, (0 : ℚ) < r → (r : ℝ) < 1 / (t : ℝ) → k / (m : ℝ) ≠ (r : ℝ)

section Helpers

private theorem rpow_step_lt {a : ℕ} {k : ℝ} (hk : 0 < k) :
    ((a : ℝ) + 1) ^ k < (((a : ℝ) + 2) ^ (k + 1) - ((a : ℝ) + 1) ^ (k + 1)) / (k + 1) := by
  let x1 : ℝ := (a : ℝ) + 1
  let x2 : ℝ := (a : ℝ) + 2
  have hx1 : 0 < x1 := by positivity
  have hlt : x1 < x2 := by dsimp only [x1, x2]; linarith
  have hdiff_eq : x2 - x1 = 1 := by dsimp only [x1, x2]; ring
  have hcont : ContinuousOn (fun x : ℝ => x ^ (k + 1)) (Set.Icc x1 x2) := by
    refine ContinuousOn.rpow_const continuousOn_id ?_
    intro x hx
    left
    have : 0 < x := lt_of_lt_of_le hx1 hx.1
    exact ne_of_gt this
  have hderiv : ∀ x ∈ Set.Ioo x1 x2,
      HasDerivAt (fun t : ℝ => t ^ (k + 1)) ((k + 1) * x ^ (k + 1 - 1)) x := by
    intro x hx
    have hxpos : 0 < x := lt_trans hx1 hx.1
    exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxpos))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (k + 1))
    (fun x : ℝ => (k + 1) * x ^ (k + 1 - 1)) hlt hcont hderiv
  rw [hdiff_eq, div_one] at hslope
  have hsim : k + 1 - 1 = k := by ring
  rw [hsim] at hslope
  have hpow_lt : x1 ^ k < c ^ k := Real.rpow_lt_rpow hx1.le hc.1 hk
  have hk1 : 0 < k + 1 := by linarith
  have hmul : (k + 1) * x1 ^ k < (k + 1) * c ^ k := mul_lt_mul_of_pos_left hpow_lt hk1
  rw [hslope] at hmul
  exact (lt_div_iff₀' hk1).mpr hmul

private theorem sum_rpow_lt_div {m : ℕ} (hm : 2 ≤ m) {k : ℝ} (hk : 0 < k) :
    (∑ a ∈ Finset.range (m - 1), ((a : ℝ) + 1) ^ k) < (m : ℝ) ^ (k + 1) / (k + 1) := by
  have hne : (Finset.range (m - 1)).Nonempty := by
    exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum : (∑ a ∈ Finset.range (m - 1), ((a : ℝ) + 1) ^ k) <
      ∑ a ∈ Finset.range (m - 1), (((a : ℝ) + 2) ^ (k + 1) - ((a : ℝ) + 1) ^ (k + 1)) / (k + 1) :=
    Finset.sum_lt_sum_of_nonempty hne (fun _ _ => rpow_step_lt hk)
  have htel : ∑ a ∈ Finset.range (m - 1),
      (((a : ℝ) + 2) ^ (k + 1) - ((a : ℝ) + 1) ^ (k + 1)) =
      (m : ℝ) ^ (k + 1) - 1 := by
    have h1 := Finset.sum_range_sub (fun a : ℕ => ((a : ℝ) + 1) ^ (k + 1)) (m - 1)
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
    have hrew : (∑ a ∈ Finset.range (m - 1),
        (((a : ℝ) + 2) ^ (k + 1) - ((a : ℝ) + 1) ^ (k + 1))) =
        ∑ a ∈ Finset.range (m - 1),
        ((((a + 1 : ℕ) : ℝ) + 1) ^ (k + 1) - ((a : ℝ) + 1) ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast; ring_nf
    rw [hrew, h1, hcast]
    simp
  have hdiv : (∑ a ∈ Finset.range (m - 1),
      (((a : ℝ) + 2) ^ (k + 1) - ((a : ℝ) + 1) ^ (k + 1)) / (k + 1)) =
      ((m : ℝ) ^ (k + 1) - 1) / (k + 1) := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, htel]
  have hdrop : ((m : ℝ) ^ (k + 1) - 1) / (k + 1) < (m : ℝ) ^ (k + 1) / (k + 1) := by
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  exact lt_trans hsum (by rw [hdiv]; exact hdrop)

private theorem bound_t_mul_k_add_one {t m : ℕ} (hm : 1 < m) {k : ℝ} (hk : 1 < k)
    (heq : (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) =
      (t : ℝ) * Real.rpow (m : ℝ) k) :
    (t : ℝ) * (k + 1) < (m : ℝ) := by
  have hlt := sum_rpow_lt_div (by omega : 2 ≤ m) (by linarith : 0 < k)
  rw [show (∑ a ∈ Finset.range (m - 1), ((a : ℝ) + 1) ^ k) =
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) from rfl, heq] at hlt
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpowpos : (0 : ℝ) < (m : ℝ) ^ k := Real.rpow_pos_of_pos hmpos k
  have hsplit : (m : ℝ) ^ (k + 1) = (m : ℝ) * (m : ℝ) ^ k := by
    rw [Real.rpow_add hmpos, Real.rpow_one, mul_comm]
  rw [hsplit] at hlt
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  have h1 : (t : ℝ) * (m : ℝ) ^ k * (k + 1) < (m : ℝ) * (m : ℝ) ^ k :=
    (lt_div_iff₀ hk1).mp hlt
  have h2 : (t : ℝ) * (k + 1) * (m : ℝ) ^ k < (m : ℝ) * (m : ℝ) ^ k := by linarith
  exact lt_of_mul_lt_mul_right h2 hpowpos.le

private theorem no_sol_t1_m3 {k : ℝ} (hk : 1 < k)
    (heq : (∑ a ∈ Finset.range (3 - 1), Real.rpow ((a : ℝ) + 1) k) =
      (1 : ℝ) * Real.rpow (3 : ℝ) k) : False := by
  have hsum : (1 : ℝ) ^ k + (2 : ℝ) ^ k = (3 : ℝ) ^ k := by
    have : (Finset.range 2) = {0, 1} := by decide
    simp only [show (3 - 1 : ℕ) = 2 by decide, this, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
      one_mul] at heq
    norm_num at heq
    simpa [Real.one_rpow] using heq
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  have hdiv : ((1 : ℝ) / 3) ^ k + ((2 : ℝ) / 3) ^ k = 1 := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num)]
    rw [← add_div, hsum, div_self h3pos.ne']
  have hlt1 : ((1 : ℝ) / 3) ^ k < (1 : ℝ) / 3 := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
      (show (0 : ℝ) < 1 / 3 by norm_num) (show (1 : ℝ) / 3 < 1 by norm_num) hk
  have hlt2 : ((2 : ℝ) / 3) ^ k < (2 : ℝ) / 3 := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
      (show (0 : ℝ) < 2 / 3 by norm_num) (show (2 : ℝ) / 3 < 1 by norm_num) hk
  linarith

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_25661.main := by
  intro h1 h2 t m ht hm k hk heq r
  have hbd : (t : ℝ) * (k + 1) < (m : ℝ) := bound_t_mul_k_add_one hm hk heq
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2t_lt : 2 * t < m := by
    have : (2 * (t : ℝ)) < (m : ℝ) := by nlinarith
    exact_mod_cast this
  have hpos_rat : 0 < k / (m : ℝ) := div_pos (by linarith) hmpos
  have hub_rat : k / (m : ℝ) < 1 / (t : ℝ) := by
    rw [div_lt_div_iff₀ hmpos htpos]
    nlinarith
  by_cases hr0 : r ≤ 0
  · have : (r : ℝ) ≤ 0 := by exact_mod_cast hr0
    linarith
  have hrpos : (0 : ℚ) < r := lt_of_not_ge hr0
  by_cases hrub : (1 : ℝ) / (t : ℝ) ≤ (r : ℝ)
  · linarith
  have hrl : (r : ℝ) < 1 / (t : ℝ) := lt_of_not_ge hrub
  by_cases ht1 : t = 1
  · subst ht1
    have h4 : 4 ≤ m := by
      have h3 : 3 ≤ m := by omega
      by_contra hlt4
      have hm3 : m = 3 := by omega
      subst hm3
      exact no_sol_t1_m3 hk (by simpa using heq)
    have hr1 : r < 1 := by
      have : (r : ℝ) < (1 : ℝ) := by simpa using hrl
      exact_mod_cast this
    exact h1 m h4 k hk (by simpa using heq) r hrpos hr1
  · exact h2 t m (by omega) h2t_lt k hk heq r hrpos hrl

end OMA.R_mo_25661_R1
