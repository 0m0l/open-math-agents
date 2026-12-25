import OMAStatements.S_qbf_clause_covering_backdoor_bounded_arity_ihsb_fpt
import Mathlib
-- Upstream: lefttosolve statements/qbf-clause-covering-backdoor-bounded-arity-ihsb-fpt.lean (declaration OMA.S_qbf_clause_covering_backdoor_bounded_arity_ihsb_fpt.main)
-- Credit: @TataSatyaPratheek
-- Idea: `encode` is not injective: `([false], [])` (true) and `([], [[]])` (false) both encode to
-- `[false, false]`, so a deterministic machine cannot answer both correctly; no prior result used.

namespace OMA.QbfBackdoorDisproof

open Turing

theorem halt_iter {σ : Type*} (f : σ → Option σ) (c : σ) (hc : f c = none) (k : ℕ) :
    (flip bind f)^[k + 1] (some c) = none := by
  rw [Function.iterate_succ_apply]
  have h1 : flip bind f (some c) = none := hc
  rw [h1]
  exact Function.iterate_fixed rfl k

theorem det {σ : Type*} (f : σ → Option σ) (a c₁ c₂ : σ) (h₁ : f c₁ = none)
    (h₂ : f c₂ = none) (n m : ℕ) (e₁ : (flip bind f)^[n] (some a) = some c₁)
    (e₂ : (flip bind f)^[m] (some a) = some c₂) : c₁ = c₂ := by
  rcases le_total n m with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply, e₁] at e₂
    cases j with
    | zero => simpa using e₂
    | succ j => rw [halt_iter f c₁ h₁ j] at e₂; exact absurd e₂ (by simp)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply, e₂] at e₁
    cases j with
    | zero => simpa using e₁.symm
    | succ j => rw [halt_iter f c₂ h₂ j] at e₁; exact absurd e₁ (by simp)

theorem halt_step (M : FinTM2) (s : List (M.Γ M.k₁)) : M.step (haltList M s) = none := rfl

theorem halt_stk (M : FinTM2) (s : List (M.Γ M.k₁)) : (haltList M s).stk M.k₁ = s := by
  first
  | simp [haltList]
  | (unfold haltList; simp)
  | (simp only [haltList, dif_pos]; rfl)

end OMA.QbfBackdoorDisproof

open OMA.S_qbf_clause_covering_backdoor_bounded_arity_ihsb_fpt in
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_qbf_clause_covering_backdoor_bounded_arity_ihsb_fpt.main) := by
  intro h
  obtain ⟨f, c, M, e, e', -, -, -, H⟩ := h 3 le_rfl
  obtain ⟨b₁, ⟨h₁⟩, hb₁⟩ := H ([false], []) (by simp)
  obtain ⟨b₂, ⟨h₂⟩, hb₂⟩ := H ([], [[]]) (by simp)
  have t₁ : Holds [false] [] 0 := by simp [Holds, assign]
  have t₂ : ¬ Holds [] [[]] 0 := by simp [Holds]
  have hb₁' : b₁ = true := hb₁.mpr t₁
  have hb₂' : b₂ = false := Bool.eq_false_iff.mpr (fun hh => t₂ (hb₂.mp hh))
  have k₁ : (flip bind M.step)^[(Turing.TM2OutputsInTime.toTM2Outputs h₁).steps]
      (some (Turing.initList M ([false, false].map e.invFun))) =
      some (Turing.haltList M [e'.invFun b₁]) :=
    (Turing.TM2OutputsInTime.toTM2Outputs h₁).evals_in_steps
  have k₂ : (flip bind M.step)^[(Turing.TM2OutputsInTime.toTM2Outputs h₂).steps]
      (some (Turing.initList M ([false, false].map e.invFun))) =
      some (Turing.haltList M [e'.invFun b₂]) :=
    (Turing.TM2OutputsInTime.toTM2Outputs h₂).evals_in_steps
  have hc := OMA.QbfBackdoorDisproof.det M.step _ _ _
    (OMA.QbfBackdoorDisproof.halt_step M _) (OMA.QbfBackdoorDisproof.halt_step M _) _ _ k₁ k₂
  have hs := congrArg (fun cfg => cfg.stk M.k₁) hc
  simp only [OMA.QbfBackdoorDisproof.halt_stk] at hs
  have hi : e'.invFun b₁ = e'.invFun b₂ := List.head_eq_of_cons_eq hs
  have hb : b₁ = b₂ := by
    calc b₁ = e'.toFun (e'.invFun b₁) := (e'.right_inv b₁).symm
      _ = e'.toFun (e'.invFun b₂) := by rw [hi]
      _ = b₂ := e'.right_inv b₂
  rw [hb₁', hb₂'] at hb
  exact Bool.noConfusion hb
