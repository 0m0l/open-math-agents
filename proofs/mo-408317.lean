import OMAStatements.S_mo_408317
import Mathlib

namespace MO408317H
open OMA.S_mo_408317

theorem qnonneg (r : ℚ) (hr : 0 < r) : 0 ≤ Q r := by
  unfold Q
  split_ifs with h
  · exact le_rfl
  · have hn : (0:ℝ) < (r.num : ℝ) := by exact_mod_cast Rat.num_pos.mpr hr
    have hd : (0:ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
    have hne : ((r.num - r.den : ℤ) : ℝ) ≠ 0 := by
      intro h0
      apply h
      have : r.num = r.den := by exact_mod_cast (sub_eq_zero.mp (by exact_mod_cast h0 : (r.num - r.den : ℤ) = 0))
      rw [← Rat.num_div_den r, this]; simp
    apply div_nonneg zero_le_one
    rw [sub_nonneg]
    apply Real.log_le_log (abs_pos.mpr hne)
    push_cast
    rw [abs_le]; constructor <;> linarith

theorem qb (r : ℚ) (m : ℕ) (hm : 1 ≤ m) (h1 : 1 ≤ r) (h2 : r ≤ 1 + 1/m) :
    Q r ≤ 1 / Real.log (2*m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 < Real.log (2*m) := Real.log_pos (by linarith)
  unfold Q
  split_ifs with h
  · positivity
  · have hlt : 1 < r := lt_of_le_of_ne h1 (Ne.symm h)
    have hd : (0:ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
    have hc : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    have h1' : (1:ℝ) < (r:ℝ) := by exact_mod_cast hlt
    have h2' : (r:ℝ) ≤ 1 + 1/(m:ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr h2; push_cast at this; exact this
    rw [hc] at h1' h2'
    set A := (r.num : ℝ)
    set B := (r.den : ℝ)
    have hAB : B < A := by rwa [lt_div_iff₀ hd, one_mul] at h1'
    have hmab : (m:ℝ) * (A - B) ≤ B := by
      rw [div_le_iff₀ hd] at h2'
      have : A - B ≤ B / m := by rw [add_mul, one_mul] at h2'; rw [div_mul_eq_mul_div, one_mul] at h2'; linarith
      rw [le_div_iff₀ (by linarith)] at this; linarith
    apply one_div_le_one_div_of_le hlog
    push_cast
    rw [abs_of_pos (by linarith : (0:ℝ) < A - B), ← Real.log_div (by linarith) (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [le_div_iff₀ (by linarith)]
    nlinarith

theorem cbound (m : ℕ) (hm : 1 ≤ m) : C 2 ≤ 2 / Real.log (2*m) := by
  have hm0 : (0:ℚ) < m := by exact_mod_cast hm
  have hy : (1:ℚ) < 1 + 1/m := by have : (0:ℚ) < 1/m := by positivity
                                  linarith
  obtain ⟨t, ht1, ht2⟩ := exists_nat_pow_near (x := (2:ℚ)) (by norm_num) hy
  have hypos : (0:ℚ) < (1 + 1/m)^t := by positivity
  have hs1 : 1 ≤ 2 / (1 + 1/(m:ℚ))^t := by rw [le_div_iff₀ hypos, one_mul]; exact ht1
  have hs2 : 2 / (1 + 1/(m:ℚ))^t ≤ 1 + 1/m := by
    rw [div_le_iff₀ hypos]; rw [pow_succ] at ht2; linarith
  have hmem : Q (1 + 1/m) + Q (2 / (1 + 1/(m:ℚ))^t) ∈ {s : ℝ | ∃ l : List (ℚ × ℕ), (∀ x ∈ l, 0 < x.1) ∧
      (l.map (fun x => x.1 ^ x.2)).prod = (2:ℚ) ∧ s = (l.map (fun x => Q x.1)).sum} := by
    refine ⟨[(1 + 1/m, t), (2 / (1 + 1/(m:ℚ))^t, 1)], ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp only; linarith
      · simp only; linarith
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one]
      field_simp
    · simp
  have hbdd : BddBelow {s : ℝ | ∃ l : List (ℚ × ℕ), (∀ x ∈ l, 0 < x.1) ∧
      (l.map (fun x => x.1 ^ x.2)).prod = (2:ℚ) ∧ s = (l.map (fun x => Q x.1)).sum} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨l, hl, -, rfl⟩
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact qnonneg _ (hl p hp)
  calc C 2 ≤ Q (1 + 1/m) + Q (2 / (1 + 1/(m:ℚ))^t) := csInf_le hbdd hmem
    _ ≤ 1 / Real.log (2*m) + 1 / Real.log (2*m) :=
        add_le_add (qb _ m hm hy.le le_rfl) (qb _ m hm hs1 hs2)
    _ = 2 / Real.log (2*m) := by ring
end MO408317H

open OMA.S_mo_408317 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408317.main) := by
  intro h
  have h0 : 0 < C 2 := h.1 2 (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (2 / C 2))
  have hm1 : (1:ℝ) < m := lt_trans (Real.one_lt_exp_iff.mpr (by positivity)) hm
  have hm1' : 1 ≤ m := by exact_mod_cast hm1.le
  have hl : 2 / C 2 < Real.log (2*m) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  have hlog : 0 < Real.log (2*m) := Real.log_pos (by linarith)
  have hc := MO408317H.cbound m hm1'
  rw [div_lt_iff₀ h0] at hl
  rw [le_div_iff₀ hlog] at hc
  linarith
