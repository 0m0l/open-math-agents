import OMAStatements.S_mo_76579

-- One lemma: preimage commutes with dn on a union of regular sets; the singleton case gives regularity.

open OMA.S_mo_76579

theorem OMA.solution : type_of% @OMA.S_mo_76579.main := by
  intro P Q _ _ f lift
  have C : ∀ S : Set (Set Q), (∀ U ∈ S, Regular U) → f ⁻¹' dn (⋃₀ S) = dn (f ⁻¹' ⋃₀ S) := fun S hS => Set.ext fun p =>
    ⟨fun H s hs => let ⟨t, ht, V, hV, hu⟩ := H _ (f.2 hs); let ⟨r, hr, hr'⟩ := lift s t ht; ⟨r, hr, V, hV, hS V hV ▸ fun q hq => (hS V hV ▸ hu) q (hq.trans hr')⟩,
     fun H t ht => let ⟨s, hs, hs'⟩ := lift p t ht; let ⟨r, hr, hu⟩ := H s hs; ⟨f r, (f.2 hr).trans hs', hu⟩⟩
  refine ⟨fun U h => by simpa [Regular, show dn U = U from h] using (C {U} (by simp [h])).symm, rfl, fun _ _ => rfl, fun S hS => ?_⟩
  rw [C S hS, Set.sUnion_image, Set.preimage_sUnion]
