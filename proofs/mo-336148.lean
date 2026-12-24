import OMAStatements.S_mo_336148

open Set OMA.S_mo_336148

theorem OMA.solution : type_of% @OMA.S_mo_336148.main := by
  intro X K L _ _ _ _ _ _ _ i j _ _ hi hj
  constructor
  · rintro ⟨f, ⟨hf, _, he⟩, _⟩
    have sub : joint i j ⊆ {p : K × L | f p.1 = p.2} := by
      apply closure_minimal _ (isClosed_eq (hf.comp continuous_fst) continuous_snd)
      rintro _ ⟨x, rfl⟩
      exact he x
    intro k a b ha hb
    exact (show f k = a from sub ha).symm.trans (sub hb)
  intro single
  have diag (x : X) : (i x, j x) ∈ joint i j := subset_closure ⟨x, rfl⟩
  have compact : IsCompact (joint i j) := isClosed_closure.isCompact
  have total (k : K) : ∃ a, (k,a) ∈ joint i j := by
    have h : range i ⊆ Prod.fst '' joint i j := by
      rintro _ ⟨x,rfl⟩
      exact ⟨_, diag x, rfl⟩
    obtain ⟨⟨u,v⟩, huv, rfl⟩ :=
      closure_minimal h (compact.image continuous_fst).isClosed (hi k)
    exact ⟨v, huv⟩
  choose f hf using total
  have extn (x : X) : f (i x) = j x := single _ _ _ (hf _) (diag x)
  have cont : Continuous f := by
    rw [continuous_iff_isClosed]
    intro s hs
    have e : f ⁻¹' s = Prod.fst '' (joint i j ∩ Prod.snd ⁻¹' s) := by
      ext k
      constructor
      · intro h
        exact ⟨(k,f k), ⟨hf k, h⟩, rfl⟩
      · rintro ⟨⟨u,v⟩, ⟨huv, hv⟩, rfl⟩
        change f u ∈ s
        rw [single u _ v (hf _) huv]
        exact hv
    rw [e]
    exact ((compact.inter_right (hs.preimage continuous_snd)).image continuous_fst).isClosed
  refine ⟨f, ⟨cont, ?_, extn⟩, ?_⟩
  · have h : range j ⊆ range f := by
      rintro _ ⟨x,rfl⟩
      exact ⟨i x, extn x⟩
    intro y
    exact closure_minimal h (isCompact_range cont).isClosed (hj y)
  · rintro g ⟨hg, _, eg⟩
    have h : range i ⊆ {k | g k = f k} := by
      rintro _ ⟨x,rfl⟩
      exact (eg x).trans (extn x).symm
    exact funext fun k => closure_minimal h (isClosed_eq hg cont) (hi k)
