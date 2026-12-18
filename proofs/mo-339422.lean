import OMAStatements.S_mo_339422
import Mathlib
open OMA.S_mo_339422
theorem OMA.solution : type_of% @OMA.S_mo_339422.main := by
  refine fun p q hp hq => ⟨fun H => ?_, fun ⟨h, e⟩ s t => by rw [← e, ← e, h.injective.eq_iff]⟩
  obtain ⟨a, ha⟩ := hp.hasRightInverse
  obtain ⟨b, hb⟩ := hq.hasRightInverse
  have hf t : q (a (p t)) = q t := (H _ _).1 (ha _)
  have hg t : p (b (q t)) = p t := (H _ _).2 (hb _)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := ⟨q ∘ a, p ∘ b, hp.forall.2 fun t => by simp [hf, hg], hq.forall.2 fun t => by simp [hf, hg]⟩) ((Topology.IsQuotientMap.of_surjective_continuous hp p.continuous).continuous_iff.2 (by convert q.continuous; exact funext hf)), hf⟩
