import OMAReductions.R_oeis_a098699_R1
import Mathlib

open OMA.S_oeis_a098699 in
theorem OMA.solution : OMA.R_oeis_a098699_R1.H1 := by
  intro k h2 h8
  have key : ∀ x, arithDeriv x = 2 * k → x ≤ k ^ 2 → 0 < a (2 * k) ∧ a (2 * k) ≤ k ^ 2 := by
    intro x hx hxk
    have hne : ({y : ℕ | arithDeriv y = 2 * k} : Set ℕ).Nonempty := ⟨x, hx⟩
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, le_trans (Nat.sInf_le hx) hxk⟩
    have hm := Nat.sInf_mem hne
    unfold a at h0
    rw [h0] at hm
    have hm' : arithDeriv 0 = 2 * k := hm
    have h00 : arithDeriv 0 = 0 := by simp [arithDeriv]
    omega
  interval_cases k
  · exact key 4 (by decide +kernel) (by norm_num)
  · exact key 9 (by decide +kernel) (by norm_num)
  · exact key 15 (by decide +kernel) (by norm_num)
  · exact key 21 (by decide +kernel) (by norm_num)
  · exact key 35 (by decide +kernel) (by norm_num)
  · exact key 33 (by decide +kernel) (by norm_num)
  · exact key 12 (by decide +kernel) (by norm_num)
