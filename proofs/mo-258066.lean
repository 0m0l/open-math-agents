import OMAStatements.S_mo_258066

-- Problem: Finitistic dimension of Nakayama algebras
-- Upstream: formal-conjectures statements/mo-258066.lean:0 (declaration OMA.S_mo_258066.main)
-- Credit: @minimumnz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section DisproofMo258066

open OMA.S_mo_258066

private def nakF (a : ℕ) : ℕ := 3 * ((a + 2) / 3) + 2

private def nakG (a : ℕ) : ℕ := 3 * ((a + 1) / 3) + 5

private lemma kup_nakF : Kup 3 nakF := by
  refine ⟨fun a => ?_, fun a b hab => ?_, fun a => ?_, by decide⟩ <;> dsimp [nakF] <;> omega

private lemma kup_nakG : Kup 3 nakG := by
  refine ⟨fun a => ?_, fun a b hab => ?_, fun a => ?_, by decide⟩ <;> dsimp [nakG] <;> omega

private lemma mod_eq_nakFG (a : ℕ) : nakF a % 3 = nakG a % 3 := by
  dsimp [nakF, nakG]; omega

private lemma not_pd_nakG_periodic {u v m : ℕ} (h : PD nakG u v m) :
    ¬ (u % 3 = 2 ∧ v = u + 3) := by
  induction h with
  | proj a =>
    rintro ⟨ha, hEq⟩
    dsimp [nakG] at hEq
    omega
  | step hab hbGa hsub ih =>
    rintro ⟨hu, rfl⟩
    refine ih ⟨by omega, ?_⟩
    dsimp [nakG]
    omega

private lemma bound_nakG : Bound nakG 1 := by
  intro a b k h
  cases h with
  | proj _ => omega
  | step hab hbGa hsub =>
    generalize hc : nakG a = c at hsub hbGa
    cases hsub with
    | proj _ => omega
    | step hbc hcGb hsub2 =>
      exfalso
      refine not_pd_nakG_periodic hsub2 ⟨?_, ?_⟩
      · subst hc; dsimp [nakG]; omega
      · subst hc; dsimp [nakG] at hbGa hcGb ⊢; omega

private lemma not_bound_nakF : ¬ Bound nakF 1 := by
  intro hB
  have h0 : PD nakF 2 5 0 := PD.proj 2
  have h1 : PD nakF 1 2 1 := PD.step (by omega) (by decide) h0
  have h2 : PD nakF 0 1 2 := PD.step (by omega) (by decide) h1
  have hle : 2 ≤ 1 := hB 0 1 2 h2
  omega

end DisproofMo258066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258066.main) := by
  intro hmain
  have hiff := hmain 3 (by omega) nakF nakG kup_nakF kup_nakG mod_eq_nakFG 1
  exact not_bound_nakF (hiff.mpr bound_nakG)
