import OMAStatements.S_mo_117692
import Mathlib

open OMA.S_mo_117692

theorem OMA.solution : type_of% @OMA.S_mo_117692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n d
    refine ⟨?_, by norm_num, by norm_num, mul_comm n d⟩
    have hev : Even (n * (n - 1)) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
    obtain ⟨m, hm⟩ := hev
    rw [hm, show m + m = 2 * m by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  · intro R _ x0 x1; dsimp only; ring
  · intro R _ x0 x1 x2; dsimp only; ring
  · intro c1Z c2Z
    refine ⟨by simp [chernIdeal2], by simp [chernIdeal2]; ring, by unfold chernIdeal2; apply Prod.ext <;> ring⟩
  · intro R _ a1 a2 b1 b2 delta
    exact ⟨by ring, by ring⟩
  · refine ⟨by norm_num [hilb2Rank], by norm_num [hilb2Rank], by norm_num [hilb2Rank], ?_⟩
    intro d B _
    unfold hilb2Rank
    have hev : Even (B * (B + 1)) := by
      rcases Nat.even_or_odd B with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    obtain ⟨m, hm⟩ := hev
    rw [hm, show m + m = 2 * m by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    ring
  · refine ⟨fun K _ h2 E => ?_, by decide, by decide⟩
    refine ⟨E / 2, by field_simp [h2], fun d hd => ?_⟩
    apply mul_left_cancel₀ h2
    rw [hd]; field_simp [h2]
