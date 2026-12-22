import OMAStatements.S_mo_281856

-- Problem: Torsors for discrete groups in the etale topology
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_281856.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281856.main := by
  intro P G X _ _ _ _ _ _ _ _ _ htf huniq hcomm hcont
  obtain ⟨x0⟩ := ‹Nonempty X›
  refine ⟨x0, fun p => ?_⟩
  obtain ⟨g, hg, -⟩ := huniq x0 (p • x0)
  have hpow : ∀ n : ℕ, p ^ n • x0 = g ^ n • x0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_smul, ← hg, hcomm, ih, ← mul_smul, ← pow_succ']
  have hfin : (Set.range (fun q : P => q • x0)).Finite :=
    (isCompact_range (hcont x0)).finite_of_discrete
  have hinj : Function.Injective (fun a : G => a • x0) := by
    intro a b hab
    exact (huniq x0 (b • x0)).unique hab rfl
  have hof : IsOfFinOrder g := by
    by_contra hno
    have h1 : Function.Injective (fun n : ℕ => g ^ n) :=
      injective_pow_iff_not_isOfFinOrder.mpr hno
    have h2 : Function.Injective (fun n : ℕ => g ^ n • x0) := hinj.comp h1
    have h3 : ∀ n : ℕ, (fun n : ℕ => g ^ n • x0) n ∈ Set.range (fun q : P => q • x0) :=
      fun n => ⟨p ^ n, hpow n⟩
    exact (Set.infinite_of_injective_forall_mem h2 h3) hfin
  rw [← hg, htf g hof, one_smul]
