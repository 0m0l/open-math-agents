import OMAStatements.S_mo_149874
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_149874.main := by
  intro G X Y _ _ _ _ _ _ _ _ _ e F hF
  have hq : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X)) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hπ : IsOpenQuotientMap (e ∘ Quotient.mk (MulAction.orbitRel G X)) :=
    e.isOpenQuotientMap.comp hq
  have hcl : IsClosed ((e ∘ Quotient.mk (MulAction.orbitRel G X)) ⁻¹' F) :=
    hF.preimage hπ.continuous
  have : LocallyCompactSpace ((e ∘ Quotient.mk (MulAction.orbitRel G X)) ⁻¹' F) :=
    hcl.locallyCompactSpace
  exact (hπ.restrictPreimage F).baireSpace
