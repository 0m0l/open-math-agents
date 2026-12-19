import OMAStatements.S_mo_268774
import Mathlib

open Finset OMA.S_mo_268774

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268774.main) := by
  intro H
  let F : Fin 2 → Fin 3 → ℚ := fun h s => ![![0,0,1],![0,1,0]] h s
  let R : Fin 2 → Fin 3 → ℚ := fun h s => ![![1/100,1/100,1/100],![2,2,1/100]] h s
  have hF : ∀ h s, F h s = 0 ∨ F h s = 1 := by
    intro h s; fin_cases h <;> fin_cases s <;> simp [F]
  have hm0 : mean (F 0) = 1/3 := by simp [mean, F, Fin.sum_univ_succ]
  have hm1 : mean (F 1) = 1/3 := by simp [mean, F, Fin.sum_univ_succ]
  have hE : ∀ e : ℚ, 0 < e → lhs F (fun _ _ => e) ≤ rhs F (fun _ _ => e) := by
    intro e he
    unfold lhs rhs; dsimp only
    by_cases h2 : e < 2
    · have hset : (univ.filter fun p : Fin 3 × Fin 3 => ∃ h, e / 2 < |F h p.2 - F h p.1|)
          = univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2) := by
        ext ⟨a, b⟩
        have h1 : e / 2 < 1 := by linarith
        fin_cases a <;> fin_cases b <;> simp [F, Fin.exists_fin_two] <;> first | linarith | (left; linarith) | (right; linarith)
      rw [hset]
      have hc : (univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2)).card = 6 := by decide
      rw [hc]
      have : (univ.filter fun s : Fin 3 => ∃ h, e < |mean (F h) - F h s|).card ≤ 3 := by
        simpa using card_le_univ (univ.filter fun s : Fin 3 => ∃ h, e < |mean (F h) - F h s|)
      omega
    · have h2 : 2 ≤ e := not_lt.mp h2
      have hempty : (univ.filter fun s : Fin 3 => ∃ h, e < |mean (F h) - F h s|) = ∅ := by
        apply filter_false_of_mem
        intro s _
        rw [not_exists]
        intro h
        fin_cases h <;> fin_cases s <;> simp [hm0, hm1] <;> simp [F] <;> norm_num [abs_of_pos, abs_of_neg] <;> linarith
      rw [hempty]; simp
  have hR : ∀ h s, 0 < R h s := by
    intro h s; fin_cases h <;> fin_cases s <;> simp [R]
  have key := H 3 2 (by norm_num) (by norm_num) F hF hE R hR
  have hl : (univ.filter fun s : Fin 3 => ∃ h, R h s < |mean (F h) - F h s|) = univ := by
    apply filter_true_of_mem
    intro s _
    refine ⟨0, ?_⟩
    fin_cases s <;> simp [hm0] <;> simp [F, R] <;> norm_num [abs_of_pos, abs_of_neg]
  have hr : (univ.filter fun p : Fin 3 × Fin 3 => ∃ h, R h p.1 / 2 < |F h p.2 - F h p.1|)
      = {(0,2),(1,2),(2,0),(2,1)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [F, R, Fin.exists_fin_two] <;> norm_num
  unfold lhs rhs at key
  rw [hl, hr] at key
  simp at key
