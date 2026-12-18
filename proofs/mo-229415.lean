import OMAStatements.S_mo_229415
import Mathlib

namespace OMA.MO229415

open OMA.S_mo_229415

open OMA.S_mo_229415

theorem main' : 
    ∀ (c : ℤ → ℂ) (M : ℕ), 1 ≤ M →
      ∃ n : ℝ → ℕ, Measurable n ∧
        ∀ x : ℝ, 1 ≤ n x ∧ n x ≤ M ∧
          ∀ N : ℕ, 1 ≤ N → N ≤ M →
            ‖fourierPartialSum c N x‖ ≤ ‖fourierPartialSum c (n x) x‖
    := by
  intro c M hM
  have hS : ∀ N : ℕ, Measurable (fun x : ℝ => ‖OMA.S_mo_229415.fourierPartialSum c N x‖) := by
    intro N
    refine Continuous.measurable ?_
    unfold OMA.S_mo_229415.fourierPartialSum
    fun_prop
  have key : ∀ (S : ℕ → ℝ → ℝ), (∀ N, Measurable (S N)) → ∀ M : ℕ, 1 ≤ M → ∃ n : ℝ → ℕ,
      Measurable n ∧ Measurable (fun x => S (n x) x) ∧
      ∀ x, 1 ≤ n x ∧ n x ≤ M ∧ ∀ N, 1 ≤ N → N ≤ M → S N x ≤ S (n x) x := by
    intro S hS M hM
    induction M, hM using Nat.le_induction with
    | base =>
      refine ⟨fun _ => 1, measurable_const, hS 1, fun x => ⟨le_refl 1, le_refl 1, fun N h1 h2 => ?_⟩⟩
      obtain rfl : N = 1 := le_antisymm h2 h1
      exact le_refl _
    | succ M hM ih =>
      obtain ⟨n, hn, hv, hp⟩ := ih
      have hset : MeasurableSet {x : ℝ | S (n x) x < S (M + 1) x} := measurableSet_lt hv (hS (M + 1))
      refine ⟨fun x => if S (n x) x < S (M + 1) x then M + 1 else n x,
        Measurable.ite hset measurable_const hn, ?_, fun x => ?_⟩
      · have he : (fun x => S (if S (n x) x < S (M + 1) x then M + 1 else n x) x) =
            fun x => if S (n x) x < S (M + 1) x then S (M + 1) x else S (n x) x := by
          funext x
          split_ifs <;> rfl
        rw [he]
        exact Measurable.ite hset (hS (M + 1)) hv
      · obtain ⟨h1, h2, h3⟩ := hp x
        by_cases hlt : S (n x) x < S (M + 1) x
        · simp only [if_pos hlt]
          refine ⟨Nat.le_add_left 1 M, le_refl _, fun N hN1 hN2 => ?_⟩
          rcases Nat.lt_or_ge M N with h | h
          · obtain rfl : N = M + 1 := le_antisymm hN2 h
            exact le_refl _
          · exact (h3 N hN1 h).trans hlt.le
        · simp only [if_neg hlt]
          refine ⟨h1, Nat.le_succ_of_le h2, fun N hN1 hN2 => ?_⟩
          rcases Nat.lt_or_ge M N with h | h
          · obtain rfl : N = M + 1 := le_antisymm hN2 h
            exact not_lt.mp hlt
          · exact h3 N hN1 h
  obtain ⟨n, hn, -, hp⟩ := key (fun N x => ‖OMA.S_mo_229415.fourierPartialSum c N x‖) hS M hM
  exact ⟨n, hn, hp⟩

end OMA.MO229415

theorem OMA.solution : type_of% @OMA.S_mo_229415.main := by
  exact OMA.MO229415.main'
