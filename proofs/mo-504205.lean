import OMAStatements.S_mo_504205
import Mathlib

namespace OMA.W232_504205

lemma altG : ∀ N : ℕ, ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → (∀ i, t (i + 1) < t i) →
    0 < ∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ i * t i ∧
      ∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ i * t i ≤ t 0 := by
  intro N
  induction N with
  | zero => intro t hp _; simp [hp 0]
  | succ N ih =>
    intro t hp hd
    obtain ⟨h1, h2⟩ := ih (fun i => t (i + 1)) (fun i => hp _) (fun i => hd _)
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ (i + 1) * t (i + 1)
        = -∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ i * t (i + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e]
    have := hd 0
    simp only [pow_zero, one_mul, zero_add] at h2 ⊢
    constructor <;> linarith

lemma leftT (x : ℝ) : ∀ m : ℕ, (m : ℝ) < x →
    0 < (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (x - k) ∧
      (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (x - k) ≤ 1 / (x - m) := by
  intro m
  induction m with
  | zero => intro hx; simp at hx ⊢; exact hx
  | succ m ih =>
    intro hx
    push_cast at hx
    obtain ⟨h1, h2⟩ := ih (by linarith)
    have hpos : 0 < x - (m + 1) := by linarith
    have hlt : 1 / (x - m) < 1 / (x - (m + 1)) :=
      one_div_lt_one_div_of_lt hpos (by linarith)
    have e : (-1 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.range (m + 1 + 1), (-1 : ℝ) ^ k / (x - k)
        = 1 / (x - (m + 1)) - (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (x - k) := by
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      have : ((-1 : ℝ) ^ (m + 1)) * ((-1) ^ (m + 1) / (x - (m + 1))) = 1 / (x - (m + 1)) := by
        rw [mul_div_assoc', ← mul_pow]; norm_num
      rw [this, pow_succ]; ring
    rw [e]
    push_cast
    constructor <;> linarith

end OMA.W232_504205

open OMA.W232_504205 in
theorem OMA.solution : type_of% @OMA.S_mo_504205.main := by
  intro n x
  unfold OMA.S_mo_504205.P
  by_cases hint : ∃ m ∈ Finset.range (n + 1), x = (m : ℝ)
  · obtain ⟨m, hm, rfl⟩ := hint
    rw [Finset.sum_eq_single m]
    · refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have : j ≠ m := Finset.ne_of_mem_erase hj
      rw [sub_ne_zero]
      exact_mod_cast this.symm
    · intro k _ hk
      rw [Finset.prod_eq_zero (i := m) (Finset.mem_erase.mpr ⟨Ne.symm hk, hm⟩) (sub_self _), mul_zero]
    · intro h; exact absurd hm h
  · push Not at hint
    set Q := ∏ j ∈ Finset.range (n + 1), (x - (j : ℝ)) with hQ
    have hQ0 : Q ≠ 0 := by
      rw [hQ, Finset.prod_ne_zero_iff]
      intro j hj; exact sub_ne_zero.mpr (hint j hj)
    have hP : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ∏ j ∈ (Finset.range (n + 1)).erase k, (x - j)
        = Q * ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : x - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (hint k hk)
      have := Finset.mul_prod_erase (Finset.range (n + 1)) (fun j : ℕ => x - (j : ℝ)) hk
      rw [hQ, ← this]
      field_simp
    rw [hP]
    refine mul_ne_zero hQ0 ?_
    set m := min (⌈x⌉₊) (n + 1) with hm
    have hmle : m ≤ n + 1 := min_le_right _ _
    have hleft : ∀ k : ℕ, k < m → (k : ℝ) < x := by
      intro k hk
      exact Nat.lt_ceil.mp (lt_of_lt_of_le hk (min_le_left _ _))
    have hright : ∀ k : ℕ, m ≤ k → k < n + 1 → x < (k : ℝ) := by
      intro k hk hkn
      have h1 : ⌈x⌉₊ ≤ k := by
        rcases le_total ⌈x⌉₊ (n + 1) with h | h
        · rw [hm, min_eq_left h] at hk; exact hk
        · rw [hm, min_eq_right h] at hk; omega
      have h2 : x ≤ k := Nat.ceil_le.mp h1
      exact lt_of_le_of_ne h2 (hint k (Finset.mem_range.mpr hkn))
    rw [← Finset.sum_range_add_sum_Ico _ hmle]
    -- the right part
    have hR : ∀ L : ℕ, m + L + 1 = n + 1 →
        0 < (-1 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.Ico m (n + 1), (-1 : ℝ) ^ k / (x - k) := by
      intro L hL
      rw [Finset.sum_Ico_eq_sum_range, show n + 1 - m = L + 1 by omega]
      have hxm : x < (m : ℝ) := hright m le_rfl (by omega)
      have e : ∀ i ∈ Finset.range (L + 1), (-1 : ℝ) ^ (m + i) / (x - ((m + i : ℕ) : ℝ))
          = (-1 : ℝ) ^ (m + 1) * ((-1) ^ i * (1 / ((m : ℝ) + i - x))) := by
        intro i _
        push_cast
        rw [div_eq_mul_inv, show x - ((m : ℝ) + i) = -((m : ℝ) + i - x) by ring, inv_neg,
          pow_add, pow_succ]
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← mul_assoc, ← mul_pow]
      norm_num
      have := altG L (fun i => 1 / ((m : ℝ) + i - x))
        (fun i => by
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          exact one_div_pos.mpr (by linarith))
        (fun i => by
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          apply one_div_lt_one_div_of_lt (by linarith)
          push_cast; linarith)
      simpa [one_div] using this.1
    rcases Nat.eq_zero_or_eq_succ_pred m with h0 | h0
    · -- empty left part
      rw [h0, Finset.sum_range_zero, zero_add]
      have := hR n (by omega)
      rw [h0] at this
      intro hz
      rw [hz] at this; simp at this
    · set m' := m.pred
      have hm'x : (m' : ℝ) < x := hleft m' (by omega)
      have hL := leftT x m' hm'x
      rw [h0]
      rw [h0] at hR
      intro hz
      have hsum : (-1 : ℝ) ^ m' * (∑ k ∈ Finset.range (m' + 1), (-1 : ℝ) ^ k / (x - k)
          + ∑ k ∈ Finset.Ico (m' + 1) (n + 1), (-1 : ℝ) ^ k / (x - k)) = 0 := by
        rw [hz, mul_zero]
      rcases Nat.lt_or_ge (m' + 1) (n + 1) with hlt | hge
      · have h2 := hR (n - (m' + 1)) (by omega)
        rw [show (-1 : ℝ) ^ (m'.succ + 1) = (-1) ^ m' by rw [pow_succ, pow_succ]; ring] at h2
        rw [mul_add] at hsum
        linarith [hL.1]
      · rw [show n + 1 = m' + 1 by omega, Finset.Ico_self, Finset.sum_empty, add_zero] at hsum
        linarith [hL.1]
