import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H1_R1_H1_R1.H1 := by
  classical
  intro α σ _ M reach x y
  let valid (w : List α) := (∀ a ∈ w, Function.Bijective (fun q => M.step q a)) ∧
    M.evalFrom x w = y
  have existsLen : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ valid w := by
    obtain ⟨w, hw⟩ := reach x y
    exact ⟨w.length, w, rfl, hw⟩
  obtain ⟨w, hw, hletters, hxy⟩ := Nat.find_spec existsLen
  refine ⟨w, ?_, hletters, hxy⟩
  -- Delete the loop obtained by splitting a shortest word at a repeated state.
  by_contra! hlong
  obtain ⟨q, a, b, c, hsplit, _, hb, ha, _, hc⟩ := M.evalFrom_split hlong hxy
  have hshort : valid (a ++ c) := by
    refine ⟨?_, by rw [DFA.evalFrom_of_append, ha, hc]⟩
    intro l hl
    apply hletters l
    rw [hsplit]
    simp only [List.mem_append] at hl ⊢
    exact hl.imp_left Or.inl
  have hmin := Nat.find_min' existsLen (m := (a ++ c).length) ⟨a ++ c, rfl, hshort⟩
  have hbpos : 0 < b.length := List.length_pos_iff.mpr hb
  rw [hsplit, List.length_append, List.length_append] at hw
  rw [List.length_append] at hmin
  omega
