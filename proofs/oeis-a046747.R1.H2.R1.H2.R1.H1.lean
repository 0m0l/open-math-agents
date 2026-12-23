import OMAReductions.R_oeis_a046747_R1_H2_R1_H2_R1
import Mathlib

private lemma nat_mul_le_to_real {m A B : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hm : 1 / ε < (m : ℝ)) (h : m * A ≤ B) :
    (A : ℝ) ≤ ε * (B : ℝ) := by
  have hm_pos : (0 : ℝ) < m := (one_div_pos.mpr hε).trans hm
  have h1m : 1 < ε * m := (div_lt_iff₀ hε).mp hm |>.trans_eq (mul_comm _ _)
  have hleR : (m : ℝ) * (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  nlinarith

private lemma two_mul_choose_two (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  rw [Nat.choose_two_right]
  have heven : Even ((n + 2) * (n + 1)) := by
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
  obtain ⟨k, hk⟩ := heven
  rw [show n + 2 - 1 = n + 1 by omega, hk]
  omega

theorem OMA.solution : OMA.R_oeis_a046747_R1_H2_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
    have : (0 : ℝ) < m := this.trans hm
    exact_mod_cast this
  obtain ⟨N, hN⟩ := h m hm1
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  rw [two_mul_choose_two]
  exact nat_mul_le_to_real hε hm (hN n hn)
