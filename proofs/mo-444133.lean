import OMAStatements.S_mo_444133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_444133.main := by
  refine fun A _ n M => ⟨fun h => eq_bot_iff.2 fun x hx => ?_,
    fun hr h => eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 <| funext fun i => ?_⟩
  · obtain ⟨a, ha, he⟩ := h x hx
    exact funext fun i => (mem_nonZeroDivisors_iff.mp ha).1 _ (congrFun he i)
  · have : x i ∈ sInf (⊥ : Ideal A).minimalPrimes := Ideal.mem_sInf.2 fun p hp => ?_
    · rwa [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at this
    obtain ⟨a, ha, he⟩ := h p hp x hx
    exact (hp.1.1.mem_or_mem_of_mul_eq_zero (congrFun he i)).resolve_left ha
