import OMAStatements.S_mo_441060

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  have hit_eq (U : Set X) : S_mo_441060.hit R U = Quotient.mk R ⁻¹' (Quotient.mk R '' U) := by
    ext x
    change (∃ u ∈ U, R.r x u) ↔ ∃ u ∈ U, Quotient.mk R u = Quotient.mk R x
    constructor
    · rintro ⟨u, hu, hxu⟩
      exact ⟨u, hu, (Quotient.sound hxu).symm⟩
    · rintro ⟨u, hu, hux⟩
      exact ⟨u, hu, Quotient.exact hux.symm⟩
  have hq : IsQuotientMap (Quotient.mk R) := isQuotientMap_quotient_mk'
  have hclosed : (∀ C : Set X, IsClosed C → IsClosed (S_mo_441060.hit R C)) ↔
      IsClosedMap (Quotient.mk R) := by
    unfold IsClosedMap
    simp_rw [hit_eq, hq.isCoinducing.isClosed_preimage]
  refine ⟨?_, hclosed, ?_⟩
  · unfold IsOpenMap
    simp_rw [hit_eq, hq.isCoinducing.isOpen_preimage]
  · intro _ h
    constructor
    intro q
    obtain ⟨x, rfl⟩ := hq.surjective q
    simpa only [image_singleton] using hclosed.mp h {x} isClosed_singleton
