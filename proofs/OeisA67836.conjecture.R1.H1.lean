import OMAReductions.R_OeisA67836_conjecture_R1
import Mathlib

-- Step OeisA67836.conjecture.R1.H1: hypothesis H1 of reduction OeisA67836.conjecture.R1
-- Credit: @ehsanmok

theorem OeisA67836_step_eq (m P p : ℕ) (hP : (OeisA67836.state m).product = P)
    (hp : 2 ≤ p) (hprime : (P + p).Prime)
    (hmin : ∀ q : ℕ, P + 1 < q → q < P + p → ¬ q.Prime) :
    OeisA67836.state (m + 1) = ⟨p, P * p⟩ := by
  have hl : OeisA67836.leastPrimeAbove (P + 1) = P + p :=
    OeisA67836.leastPrimeAbove_eq _ _ (by omega) hprime hmin
  have hs : OeisA67836.state (m + 1) =
      ⟨OeisA67836.leastPrimeAbove ((OeisA67836.state m).product + 1) -
          (OeisA67836.state m).product,
        (OeisA67836.state m).product *
          (OeisA67836.leastPrimeAbove ((OeisA67836.state m).product + 1) -
            (OeisA67836.state m).product)⟩ := rfl
  rw [hs, hP, hl, Nat.add_sub_cancel_left]

theorem OeisA67836_state1 : OeisA67836.state 1 = ⟨2, 2⟩ :=
  OeisA67836_step_eq 0 1 2 rfl (by norm_num) (by norm_num) (by intro q h1 h2; omega)

theorem OeisA67836_state2 : OeisA67836.state 2 = ⟨3, 6⟩ :=
  OeisA67836_step_eq 1 2 3 (by rw [OeisA67836_state1]) (by norm_num) (by norm_num)
    (by intro q h1 h2; interval_cases q; norm_num)

theorem OeisA67836_state3 : OeisA67836.state 3 = ⟨5, 30⟩ :=
  OeisA67836_step_eq 2 6 5 (by rw [OeisA67836_state2]) (by norm_num) (by norm_num)
    (by intro q h1 h2; interval_cases q <;> norm_num)

theorem OeisA67836_state4 : OeisA67836.state 4 = ⟨7, 210⟩ :=
  OeisA67836_step_eq 3 30 7 (by rw [OeisA67836_state3]) (by norm_num) (by norm_num)
    (by intro q h1 h2; interval_cases q <;> norm_num)

theorem OeisA67836_state5 : OeisA67836.state 5 = ⟨13, 2730⟩ :=
  OeisA67836_step_eq 4 210 13 (by rw [OeisA67836_state4]) (by norm_num) (by norm_num)
    (by intro q h1 h2; interval_cases q <;> norm_num)

theorem OeisA67836_state6 : OeisA67836.state 6 = ⟨11, 30030⟩ :=
  OeisA67836_step_eq 5 2730 11 (by rw [OeisA67836_state5]) (by norm_num) (by norm_num)
    (by intro q h1 h2; interval_cases q <;> norm_num)

theorem OMA.solution : OMA.R_OeisA67836_conjecture_R1.H1 := by
  intro p hp hle
  have ha : ∀ n, OeisA67836.a n = (OeisA67836.state n).term := fun n => rfl
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, le_refl _, by rw [ha, OeisA67836_state1]⟩
  · exact ⟨2, by norm_num, by rw [ha, OeisA67836_state2]⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, by rw [ha, OeisA67836_state3]⟩
  · exact absurd hp (by norm_num)
  · exact ⟨4, by norm_num, by rw [ha, OeisA67836_state4]⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, by norm_num, by rw [ha, OeisA67836_state6]⟩
  · exact absurd hp (by norm_num)
  · exact ⟨5, by norm_num, by rw [ha, OeisA67836_state5]⟩
