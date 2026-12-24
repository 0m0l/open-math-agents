import OMAStatements.S_fractran_23_no47
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

-- Reduction fractran-23-no47.R1 of A six-fraction program tied to Frankenstein's Monster
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the macro rule of the program (one round from 5^c * 11^e, e ≥ 1, back to 5^c' * 11^e').
-- H2 is the accelerated integer map (c, e) from (1, 2) (the state 5 * 11^2 reached at step 3):
--   c = 3k: (5k+1, e+1),  c = 3k+1: (5k+3, e+3),  c = 3k+2: (5k+4, e-1); e never reaches 0.

namespace OMA.R_fractran_23_no47_R1

/-- One round of the program: from 5^c * 11^(e+1) it reaches the next state 5^c' * 11^e'
    after a positive number of steps, without stopping on the way. -/
def H1 : Prop := ∀ k e : ℕ,
  (∃ m, 0 < m ∧ (fun o : Option ℕ => o.bind OMA.S_fractran_23_no47.step)^[m]
      (some (5 ^ (3 * k) * 11 ^ (e + 1))) = some (5 ^ (5 * k + 1) * 11 ^ (e + 2))) ∧
  (∃ m, 0 < m ∧ (fun o : Option ℕ => o.bind OMA.S_fractran_23_no47.step)^[m]
      (some (5 ^ (3 * k + 1) * 11 ^ (e + 1))) = some (5 ^ (5 * k + 3) * 11 ^ (e + 4))) ∧
  (∃ m, 0 < m ∧ (fun o : Option ℕ => o.bind OMA.S_fractran_23_no47.step)^[m]
      (some (5 ^ (3 * k + 2) * 11 ^ (e + 1))) = some (5 ^ (5 * k + 4) * 11 ^ e))

/-- The accelerated map never brings the second coordinate down to 0. -/
def H2 : Prop := ∀ n : ℕ,
  ((fun p : ℕ × ℕ => if p.1 % 3 = 0 then (5 * (p.1 / 3) + 1, p.2 + 1)
      else if p.1 % 3 = 1 then (5 * (p.1 / 3) + 3, p.2 + 3)
      else (5 * (p.1 / 3) + 4, p.2 - 1))^[n] (1, 2)).2 ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_fractran_23_no47.main := by
  intro h1 h2
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → ℕ × ℕ, F = fun p => if p.1 % 3 = 0 then (5 * (p.1 / 3) + 1, p.2 + 1)
      else if p.1 % 3 = 1 then (5 * (p.1 / 3) + 3, p.2 + 3)
      else (5 * (p.1 / 3) + 4, p.2 - 1) := ⟨_, rfl⟩
  have h2' : ∀ n, (F^[n] (1, 2)).2 ≠ 0 := by rw [hF]; exact h2
  obtain ⟨G, hG⟩ : ∃ G : Option ℕ → Option ℕ, G = fun o => o.bind OMA.S_fractran_23_no47.step :=
    ⟨_, rfl⟩
  have h1' : ∀ k e : ℕ,
      (∃ m, 0 < m ∧ G^[m] (some (5 ^ (3 * k) * 11 ^ (e + 1))) = some (5 ^ (5 * k + 1) * 11 ^ (e + 2))) ∧
      (∃ m, 0 < m ∧ G^[m] (some (5 ^ (3 * k + 1) * 11 ^ (e + 1))) =
        some (5 ^ (5 * k + 3) * 11 ^ (e + 4))) ∧
      (∃ m, 0 < m ∧ G^[m] (some (5 ^ (3 * k + 2) * 11 ^ (e + 1))) = some (5 ^ (5 * k + 4) * 11 ^ e)) := by
    rw [hG]; exact h1
  have hrun : ∀ m t, OMA.S_fractran_23_no47.run (m + t) = G^[m] (OMA.S_fractran_23_no47.run t) := by
    intro m t
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← ih, Nat.add_right_comm, hG]
      rfl
  have hnone : ∀ m, G^[m] none = none := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hG]; rfl
  have key : ∀ n, ∃ t, n ≤ t ∧
      OMA.S_fractran_23_no47.run t = some (5 ^ (F^[n] (1, 2)).1 * 11 ^ (F^[n] (1, 2)).2) := by
    intro n
    induction n with
    | zero => exact ⟨3, by omega, by simp; rfl⟩
    | succ n ih =>
      obtain ⟨t, ht, hrt⟩ := ih
      have hne := h2' n
      rw [Function.iterate_succ_apply']
      generalize F^[n] (1, 2) = p at hrt hne ⊢
      obtain ⟨c, e⟩ := p
      obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by simp at hne; omega⟩
      obtain ⟨A, B, C⟩ := h1' (c / 3) e
      by_cases h0 : c % 3 = 0
      · obtain ⟨m, hm, hA⟩ := A
        refine ⟨m + t, by omega, ?_⟩
        have hc : c = 3 * (c / 3) := by omega
        rw [hrun, hrt, hF]
        simp only [h0, if_true]
        rw [← hc] at hA
        convert hA using 4
      · by_cases h1'' : c % 3 = 1
        · obtain ⟨m, hm, hB⟩ := B
          refine ⟨m + t, by omega, ?_⟩
          have hc : c = 3 * (c / 3) + 1 := by omega
          rw [hrun, hrt, hF]
          simp only [h0, h1'', if_true, if_false]
          rw [← hc] at hB
          convert hB using 4 <;> simp
        · obtain ⟨m, hm, hC⟩ := C
          refine ⟨m + t, by omega, ?_⟩
          have hc : c = 3 * (c / 3) + 2 := by omega
          rw [hrun, hrt, hF]
          simp only [h0, h1'', if_false]
          rw [← hc] at hC
          convert hC using 4 <;> simp
  intro N hN
  obtain ⟨t, ht, hrt⟩ := key N
  have : OMA.S_fractran_23_no47.run ((t - N) + N) = none := by rw [hrun, hN, hnone]
  rw [Nat.sub_add_cancel ht, hrt] at this
  exact Option.some_ne_none _ this

end OMA.R_fractran_23_no47_R1
