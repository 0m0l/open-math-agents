import OMAStatements.S_mo_392409

open OMA.S_mo_392409

namespace OMA.P_mo_392409

lemma cnt2 (p : Fin 2 → Prop) [DecidablePred p] :
    count p = (if p 0 then 1 else 0) + (if p 1 then 1 else 0) := by
  unfold count
  rw [Finset.card_filter, Fin.sum_univ_two]
  congr 1 <;> split_ifs <;> simp_all

end OMA.P_mo_392409

open OMA.P_mo_392409 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392409.main) := by
  classical
  intro h
  let Y : ℝ → Fin 2 → ℝ := fun x w => x + ((w : ℕ) : ℝ)
  have hY0 : ∀ x, Y x 0 = x := fun x => by simp [Y]
  have hY1 : ∀ x, Y x 1 = x + 1 := fun x => by simp [Y]
  let a : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have hu : ∃! x : ℝ, (∑ w, Y x w) / ((2 : ℕ) : ℝ) = 1 / 2 := by
    refine ⟨0, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, hY0, hY1]; norm_num
    · intro y hy
      simp only [Fin.sum_univ_two, hY0, hY1] at hy
      norm_num at hy
      linarith
  have hs : Summable (fun n => (a n) ^ 2) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp at hn
    simp [a, hn]
  obtain ⟨X, Z, h0, hstep, hcdf⟩ := h 2 (by norm_num) Y (1 / 2) 0 hu a hs
  have H0 := hcdf 0 0 0
  rw [cnt2, cnt2, cnt2] at H0
  simp only [h0, hY0, hY1, true_and] at H0
  norm_num at H0
  have hz : Z 0 0 ≠ Z 0 1 := by
    intro e
    rw [e] at H0
    split_ifs at H0 <;> omega
  have ha0 : a 0 = 1 := by simp [a]
  have e0 := hstep 0 0
  have e1 := hstep 0 1
  rw [h0, ha0] at e0 e1
  have hx : X 1 0 ≠ X 1 1 := by
    intro e
    apply hz
    linarith
  have H1 := hcdf 1 (X 1 0) (X 1 0)
  rw [cnt2, cnt2, cnt2] at H1
  simp only [hY0, hY1, Ne.symm hx, false_and, true_and, if_true, if_false, le_refl] at H1
  have hlt : ¬ (X 1 0 + 1 ≤ X 1 0) := by linarith
  simp only [hlt, if_false] at H1
  split_ifs at H1 <;> omega
