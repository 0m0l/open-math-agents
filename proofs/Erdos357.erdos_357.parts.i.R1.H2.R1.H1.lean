import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1.H1 := by
  intro h j hj ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC⟩ := h j hj (m + 1) (by omega)
  refine ⟨C, fun c hc k a ha hd => ?_⟩
  have h1 := hC c hc k a ha hd
  set X := ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card : ℝ)
  have h2 : ((m : ℝ) + 1) * X ≤ c := by
    have : (((m + 1) * (univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card : ℕ) : ℝ) ≤ c := by
      exact_mod_cast h1
    push_cast at this; exact this
  have hX : 0 ≤ X := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc X = (1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * X) := by field_simp
    _ ≤ (1 / ((m : ℝ) + 1)) * c := by gcongr
    _ ≤ ε * c := by gcongr
