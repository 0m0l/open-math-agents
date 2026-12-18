import OMAStatements.S_mo_418731
import Mathlib

-- Problem: mo-418731
-- Upstream: https://mathoverflow.net/questions/418731
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_418731

open Filter

theorem transfer (U : Ultrafilter ℕ) (hu : ∀ n : ℕ, ({n} : Set ℕ) ∉ U)
    (P : ℕ → Prop) :
    Set.Infinite {n | P n} ↔
      ∃ x : (U : Filter ℕ).Germ ℕ, (∀ k : ℕ, (k : (U : Filter ℕ).Germ ℕ) < x) ∧
        x.LiftPred P := by
  constructor
  · intro hs
    have hc : (U : Filter ℕ) ≤ cofinite :=
      le_cofinite_iff_compl_singleton_mem.mpr fun n =>
        Ultrafilter.compl_mem_iff_notMem.mpr (hu n)
    have ht := hc.trans_eq Nat.cofinite_eq_atTop
    choose f hf hgt using hs.exists_gt
    refine ⟨↑f, ?_, Germ.liftPred_coe.mpr (Eventually.of_forall hf)⟩
    intro k
    have h : ∀ᶠ n in (U : Filter ℕ), k < f n :=
      ((eventually_ge_atTop k).filter_mono ht).mono fun n hn => hn.trans_lt (hgt n)
    apply lt_of_le_not_ge
    · exact h.mono fun _ hn => hn.le
    · intro he
      change ∀ᶠ n in (U : Filter ℕ), f n ≤ k at he
      obtain ⟨n, hn, hn'⟩ := (h.and he).exists
      exact hn.not_ge hn'
  · rintro ⟨x, hx, hp⟩ hfin
    obtain ⟨k, hk⟩ := hfin.bddAbove
    apply (hx k).not_ge
    clear hx
    induction x using Germ.inductionOn with
    | _ f =>
      exact (Germ.liftPred_coe.mp hp).mono fun _ hn => hk hn

end OMA.Aux_mo_418731

theorem OMA.solution : type_of% @OMA.S_mo_418731.main := by
  intro U hu
  exact ⟨OMA.Aux_mo_418731.transfer U hu _, OMA.Aux_mo_418731.transfer U hu _⟩
