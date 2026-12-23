import OMAStatements.S_mo_136178

open Ideal.Quotient

-- If a x is nonzero, essentiality gives r (a x) = j (mk s) nonzero; every f : R -> E kills s, since f lifts to R/I,
-- extends along j to g, and g ((r a) x) = 0 because r a lies in I. So s is in I, contradiction.
theorem OMA.solution : type_of% @OMA.S_mo_136178.main := fun R _ I _ H _ _ _ j hj hess =>
  ⟨fun ⟨E, _, _, _, hI⟩ a ha x => by
    by_contra hx
    obtain ⟨r, q, hb, hq⟩ := hess _ hx
    obtain ⟨s, rfl⟩ := mk_surjective q
    refine hq ((eq_zero_iff_mem.2 <| (hI s).2 fun f => ?_) ▸ map_zero j)
    obtain ⟨g, hg⟩ := Module.Injective.out j hj (I.liftQ f fun t => ((hI t).1 · f))
    rw [← mul_smul] at hb
    exact (hg (mk I s)).symm.trans (hb ▸ (hI _).1 (I.mul_mem_left r ha) (g ∘ₗ .toSpanSingleton R H x)),
  fun h => ⟨H, _, _, ‹_›, fun a => ⟨fun ha f => mul_one a ▸ (f.map_smul a 1).trans (h a ha _),
    fun ha => eq_zero_iff_mem.1 ((j.map_eq_zero_iff hj).1 (ha (j ∘ₗ I.mkQ)))⟩⟩⟩
