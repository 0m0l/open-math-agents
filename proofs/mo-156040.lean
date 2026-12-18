import OMAStatements.S_mo_156040
open OMA.S_mo_156040

-- C: p is a minimal prime over ann x iff p = m and x is nonzero; both module statements reduce to it.
theorem C {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {m p : Ideal R} (hm : m.IsMaximal) (hs : ∀ a ∈ m, ∀ b ∈ m, a * b = 0) {x : L} : p ∈ (ann x).minimalPrimes ↔ m = p ∧ x ≠ 0 := by
  have K {p : Ideal R} (hp : p.IsPrime) : m = p := hm.eq_of_le hp.ne_top fun a ha => (hp.mem_or_mem (hs a ha a ha ▸ p.zero_mem)).elim id id
  refine ⟨fun ⟨⟨hp, h⟩, _⟩ => ⟨K hp, ?_⟩, ?_⟩
  · rintro rfl
    exact hp.ne_top (top_le_iff.1 fun r _ => h (smul_zero r))
  · rintro ⟨rfl, hx⟩
    obtain ⟨q, hq, h⟩ := (ann x).exists_le_maximal fun e => hx ((one_smul R x).symm.trans ((Ideal.eq_top_iff_one _).1 e))
    exact ⟨⟨hm.isPrime, K hq.isPrime ▸ h⟩, fun q hq _ => (K hq.1).le⟩

theorem OMA.solution : type_of% @OMA.S_mo_156040.main := by
  intro R _ m hm hfg hs
  refine ⟨fun h => hfg (h.1 m), fun L _ _ => Set.ext fun p => ⟨fun ⟨x, h⟩ => ?_, fun ⟨hp, x, e⟩ => ⟨x, ⟨hp, e.le⟩, fun _ h _ => e ▸ h.2⟩⟩, fun M N _ _ _ _ f hf he => Set.ext fun p => ⟨fun ⟨x, h⟩ => ⟨f x, (C hm hs).2 (((C hm hs).1 h).imp_right (map_ne_zero_iff f hf).2)⟩, fun ⟨y, h⟩ => let ⟨e, hy⟩ := (C hm hs).1 h; let ⟨r, hr, x, hx⟩ := he y hy; ⟨x, (C hm hs).2 ⟨e, fun h0 => hr (hx ▸ h0 ▸ map_zero f)⟩⟩⟩⟩
  obtain ⟨rfl, hx⟩ := (C hm hs).1 h
  have H (y : L) (h : m ≤ ann y) (hy : y ≠ 0) : m.IsPrime ∧ ∃ x : L, ann x = m := ⟨hm.isPrime, y, ((C hm hs).2 ⟨rfl, hy⟩).1.2.antisymm h⟩
  by_cases h : ∀ a ∈ m, a • x = 0
  · exact H x h hx
  let ⟨a, ha, hax⟩ := not_forall₂.1 h
  exact H _ (fun b hb => (smul_smul b a x).trans (hs b hb a ha ▸ zero_smul R x)) hax
