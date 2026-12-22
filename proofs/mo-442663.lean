import OMAStatements.S_mo_442663

open OMA.S_mo_442663

namespace OMA.MO442663

variable {k M : Type*} [Field k] [Monoid M] [PartialOrder M]

private theorem arrow_with_endpoints {h : OrderCompatible M} {m n : M}
    (a : orderArrows h)
    (hs : orderSource k h (MonoidAlgebra.single a 1) = MonoidAlgebra.single m 1)
    (ht : orderTarget k h (MonoidAlgebra.single a 1) = MonoidAlgebra.single n 1) :
    a.val = (m, n) := by
  rw [orderSource, MonoidAlgebra.mapDomainBialgHom_single] at hs
  rw [orderTarget, MonoidAlgebra.mapDomainBialgHom_single] at ht
  exact Prod.ext ((MonoidAlgebra.single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp hs)
    ((MonoidAlgebra.single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp ht)

end OMA.MO442663

theorem OMA.solution : type_of% @OMA.S_mo_442663.main := by
  intro k M _ _ _ h m n
  constructor
  · intro hmn
    let a : orderArrows h := ⟨(m, n), hmn⟩
    refine ⟨MonoidAlgebra.single a 1, ⟨MonoidAlgebra.isGroupLikeElem_single_one a, ?_, ?_⟩, ?_⟩
    · rw [orderSource, MonoidAlgebra.mapDomainBialgHom_single] <;> rfl
    · rw [orderTarget, MonoidAlgebra.mapDomainBialgHom_single] <;> rfl
    · intro g hg
      obtain ⟨b, rfl⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.mp hg.1
      have hba : b = a := Subtype.ext (OMA.MO442663.arrow_with_endpoints b hg.2.1 hg.2.2)
      rw [hba]
  · rintro ⟨g, hg, _⟩
    obtain ⟨b, rfl⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.mp hg.1
    have hEnds := OMA.MO442663.arrow_with_endpoints b hg.2.1 hg.2.2
    have hb : b.val.1 ≤ b.val.2 := b.property
    rw [hEnds] at hb
    exact hb
