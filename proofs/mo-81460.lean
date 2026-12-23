import OMAStatements.S_mo_81460
import Mathlib

-- Problem: mo-81460
-- Upstream: https://mathoverflow.net/questions/81460
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_81460
open Filter Topology OMA.S_mo_81460

variable {K : Type} [Field K]

lemma convergence (f : Filter (ValuationSubring K)) (V : ValuationSubring K) :
    f ≤ @nhds _ (zariskiRiemannTopology K) V ↔
      ∀ x ∈ V, {W : ValuationSubring K | x ∈ W} ∈ f := by
  rw [zariskiRiemannTopology, TopologicalSpace.nhds_generateFrom]
  constructor
  · intro h x hx
    exact le_principal_iff.mp (le_iInf₂_iff.mp h _ ⟨hx, x, rfl⟩)
  · intro h
    refine le_iInf₂ ?_
    rintro s ⟨hs, x, rfl⟩
    exact le_principal_iff.mpr (h x hs)

lemma compactBasic (x : K) :
    @IsCompact _ (zariskiRiemannTopology K) {V | x ∈ V} := by
  let := zariskiRiemannTopology K
  refine isCompact_iff_ultrafilter_le_nhds.mpr ?_
  intro f hf
  let A : ValuationSubring K := {
    carrier := {a | ∀ᶠ V in (f : Filter (ValuationSubring K)), a ∈ V}
    zero_mem' := Eventually.of_forall fun V => V.zero_mem
    one_mem' := Eventually.of_forall fun V => V.one_mem
    add_mem' := fun ha hb => Eventually.mono (Eventually.and ha hb)
      fun _ h => add_mem h.1 h.2
    mul_mem' := fun ha hb => Eventually.mono (Eventually.and ha hb)
      fun _ h => mul_mem h.1 h.2
    neg_mem' := fun ha => Eventually.mono ha fun _ h => neg_mem h
    mem_or_inv_mem' := by
      intro a
      apply Ultrafilter.union_mem_iff.mp
      exact mem_of_superset univ_mem fun V _ => V.mem_or_inv_mem a
  }
  exact ⟨A, le_principal_iff.mp hf, (convergence _ A).mpr fun _ ha => ha⟩

lemma spec (V W : ValuationSubring K) :
    W ∈ @closure _ (zariskiRiemannTopology K) {V} ↔ W ≤ V := by
  let := zariskiRiemannTopology K
  rw [← specializes_iff_mem_closure, specializes_iff_pure, convergence]
  exact ⟨fun h _ hx => h _ hx, fun h _ hx => h hx⟩

lemma nonHaus (h : ∃ V : ValuationSubring K, V ≠ ⊤) :
    ¬ @T2Space _ (zariskiRiemannTopology K) := by
  let := zariskiRiemannTopology K
  intro ht
  obtain ⟨V, hv⟩ := h
  have hm := (spec ⊤ V).mpr le_top
  rw [closure_singleton] at hm
  exact hv hm

end OMA.Aux_mo_81460

open OMA.Aux_mo_81460 OMA.S_mo_81460 in
theorem OMA.solution : type_of% @OMA.S_mo_81460.main := by
  constructor
  · intro K inst
    let := zariskiRiemannTopology K
    refine ⟨spec, ?_, ?_, nonHaus, ⟨?_⟩, compactBasic⟩
    · refine (t0Space_iff_inseparable _).mpr fun V W h => le_antisymm ?_ ?_
      · exact (spec W V).mp h.specializes'.mem_closure
      · exact (spec V W).mp h.specializes.mem_closure
    · exact Set.eq_univ_of_forall fun V => (spec ⊤ V).mpr le_top
    · have he : {V : ValuationSubring K | (0 : K) ∈ V} = Set.univ :=
        Set.eq_univ_of_forall fun V => V.zero_mem
      rw [← he]
      exact compactBasic 0
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine nonHaus ⟨(Rat.padicValuation 2).valuationSubring, ?_⟩
    intro he
    apply (Valuation.valuationSubring_eq_top_iff _).mp he
    refine ⟨(2 : ℕ), ?_, ?_⟩ <;> rw [Rat.padicValuation_self] <;> simp
