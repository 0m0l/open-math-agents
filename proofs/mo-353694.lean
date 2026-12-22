import OMAStatements.S_mo_353694

open OMA.S_mo_353694 in
theorem OMA.solution : type_of% @OMA.S_mo_353694.main := by
  intro A ι _ e hp horth
  classical
  have idem : ∀ i, e i * e i = e i := fun i => (hp i).1
  have hR : ∀ (u : Finset ι) i, i ∈ u → e i * (∑ j ∈ u, e j) = e i := by
    intro u i hi
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact idem i
    · intro j _ hj; exact horth i j (Ne.symm hj)
    · intro h; exact absurd hi h
  have hL : ∀ (u : Finset ι) i, i ∈ u → (∑ j ∈ u, e j) * e i = e i := by
    intro u i hi
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact idem i
    · intro j _ hj; exact horth j i hj
    · intro h; exact absurd hi h
  constructor
  · rintro ⟨⟨hl, _⟩, ⟨hr, _⟩⟩ a
    obtain ⟨s, f, hf, hs⟩ := hl a
    obtain ⟨t, g, hg, ht⟩ := hr a
    refine ⟨s ∪ t, ?_, ?_⟩
    · conv_rhs => rw [← ht]
      conv_lhs => rw [← ht]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨b, hb⟩ := hg i hi
      rw [hb, ← mul_assoc, hL _ i (Finset.mem_union_right _ hi)]
    · conv_rhs => rw [← hs]
      conv_lhs => rw [← hs]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨b, hb⟩ := hf i hi
      rw [hb, mul_assoc, hR _ i (Finset.mem_union_left _ hi)]
  · intro H
    refine ⟨⟨fun a => ?_, ?_⟩, ⟨fun a => ?_, ?_⟩⟩
    · obtain ⟨s, h1, h2⟩ := H a
      refine ⟨s, fun i => a * e i, fun i _ => ⟨a, rfl⟩, ?_⟩
      rw [← Finset.mul_sum, h2]
    · intro s f hf hs j hj
      have : (∑ i ∈ s, f i) * e j = f j := by
        rw [Finset.sum_mul, Finset.sum_eq_single j]
        · obtain ⟨b, hb⟩ := hf j hj
          rw [hb, mul_assoc, idem]
        · intro i hi hij
          obtain ⟨b, hb⟩ := hf i hi
          rw [hb, mul_assoc, horth i j hij, mul_zero]
        · intro h; exact absurd hj h
      rw [← this, hs, zero_mul]
    · obtain ⟨s, h1, h2⟩ := H a
      refine ⟨s, fun i => e i * a, fun i _ => ⟨a, rfl⟩, ?_⟩
      rw [← Finset.sum_mul, h1]
    · intro s f hf hs j hj
      have : e j * (∑ i ∈ s, f i) = f j := by
        rw [Finset.mul_sum, Finset.sum_eq_single j]
        · obtain ⟨b, hb⟩ := hf j hj
          rw [hb, ← mul_assoc, idem]
        · intro i hi hij
          obtain ⟨b, hb⟩ := hf i hi
          rw [hb, ← mul_assoc, horth j i (Ne.symm hij), zero_mul]
        · intro h; exact absurd hj h
      rw [← this, hs, mul_zero]
