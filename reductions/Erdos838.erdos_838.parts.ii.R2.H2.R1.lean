import OMAReductions.R_Erdos838_erdos_838_parts_ii_R2
import Mathlib

/-! The corrected cost per block bounds the limiting rate from above by replication
and from below by taking its infimum over all positive block lengths. -/

open Finset Filter EuclideanGeometry Erdos838
open scoped EuclideanGeometry Topology Classical

namespace OMA.R_Erdos838_erdos_838_parts_ii_R2_H2_R1

private noncomputable def countShort (P : Finset ℝ²) (k : ℕ) : ℕ :=
  (P.powerset.filter fun (S : Finset ℝ²) ↦ ConvexIndep (S : Set ℝ²) ∧ S.card ≤ k).card

private noncomputable def cost (K j : ℕ) : ℝ :=
  Real.log ((sInf {m : ℕ | ∃ P : Finset ℝ², P.card = 2 ^ j ∧ NonTrilinear (P : Set ℝ²) ∧
    countShort P (K * j) = m} : ℕ) : ℝ) / (j : ℝ)

/-- Replication at exact multiples with bounded overhead per block. -/
def H1 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ m q : ℕ, 0 < m → 0 < q →
    cost K (q * m) ≤ q * (cost K m + C)

/-- A one-step upper bound for the logarithmic cost per scale. -/
def H2 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, 0 < j →
    cost K (j + 1) ≤ cost K j + D

theorem main : H1 → H2 → OMA.R_Erdos838_erdos_838_parts_ii_R2.H2 := by
  intro blocks step K hk
  obtain ⟨C, hc, rep⟩ := blocks K hk
  obtain ⟨D, hd, inc⟩ := step K hk
  let rate := fun m : ℕ => (cost K (m+1) + C) / ((m+1 : ℕ) : ℝ)
  have pos (m : ℕ) : 0 ≤ rate m := by
    have h : 0 ≤ cost K (m+1) := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    exact div_nonneg (add_nonneg h hc) (by positivity)
  have bd : BddBelow (Set.range rate) := ⟨0, by rintro _ ⟨m, rfl⟩; exact pos m⟩
  let c := ⨅ m, rate m
  refine ⟨c, ?_⟩
  suffices lim : Tendsto (fun j : ℕ => cost K j / j) atTop (𝓝 c) by
    simp only [cost, div_div, ← pow_two] at lim
    exact lim
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have small := (tendsto_const_div_atTop_nhds_zero_nat C).eventually
      (gt_mem_nhds (sub_pos.mpr ha))
    filter_upwards [small, eventually_ge_atTop 1] with j hj hj1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have low : c ≤ rate m := ciInf_le bd m
    unfold rate at low
    rw [add_div] at low
    change C / ((m+1 : ℕ) : ℝ) < c - a at hj
    linarith
  · intro b hb
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt hb
    let m := i + 1
    have hm : 0 < m := Nat.succ_pos i
    have tail (n r : ℕ) (hn : 0 < n) : cost K (n + r) ≤ cost K n + r * D := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [← Nat.add_assoc, Nat.cast_succ]
        linarith [inc (n+r) (by omega)]
    have small := (tendsto_const_div_atTop_nhds_zero_nat ((m : ℝ) * D)).eventually
      (gt_mem_nhds (sub_pos.mpr hi))
    filter_upwards [small, eventually_ge_atTop m] with j hj hjm
    let q := j / m
    let r := j % m
    have hq : 0 < q := Nat.div_pos hjm hm
    have he : q * m + r = j := Nat.div_add_mod' j m
    have hqm : (q : ℝ) * m ≤ j := by exact_mod_cast (show q * m ≤ j by omega)
    have hr : (r : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt j hm).le
    have iden : (m : ℝ) * rate i = cost K m + C :=
      mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)
    have upper : cost K j ≤ j * rate i + m * D := by
      have ht := tail (q*m) r (Nat.mul_pos hq hm)
      rw [he] at ht
      refine ht.trans (add_le_add ((rep m q hm hq).trans ?_) (mul_le_mul_of_nonneg_right hr hd))
      rw [← iden, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hqm (pos i)
    have jp : 0 < (j : ℝ) := by exact_mod_cast hm.trans_le hjm
    change (m : ℝ) * D / j < b - rate i at hj
    rw [div_lt_iff₀ jp] at hj ⊢
    nlinarith

end OMA.R_Erdos838_erdos_838_parts_ii_R2_H2_R1
