import OMAStatements.S_arxiv_2611_29782

open OMA.S_arxiv_2611_29782 Finsupp

theorem occurs_refl (p : Permutation) : occurs p p :=
  ⟨(OrderIso.refl _).toOrderEmbedding, fun _ _ => Iff.rfl⟩

theorem occurs_trans {p q r : Permutation} (hpq : occurs p q) (hqr : occurs q r) :
    occurs p r := by
  obtain ⟨e, he⟩ := hpq
  obtain ⟨f, hf⟩ := hqr
  exact ⟨e.trans f, fun i j => (he i j).trans (hf (e i) (e j))⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29782.main := by
  intro K _ A hinf hanti F hF hle
  classical
  let U := supportUnion K F
  have hU : U = ↑(F.biUnion support) := by
    ext p
    simp [U, supportUnion]
  have hfinite : U.Finite := hU ▸ (F.biUnion support).finite_toSet
  have hcover (p : U) : ∃ a ∈ A, occurs a p := by
    obtain ⟨f, hf, hp⟩ := p.property
    exact (mem_supported K f).mp (hF f hf) hp
  choose g hgA hg using hcover
  letI : Finite U := hfinite
  obtain ⟨a, ha, hna⟩ := hinf.exists_notMem_finite (Set.finite_range g)
  have hsingle : single a (1 : K) ∈ monomialIdeal K A :=
    single_mem_supported K 1 ⟨a, ha, occurs_refl a⟩
  have hasupp : a ∈ (single a (1 : K)).support := by simp
  obtain ⟨p, hp, hpa⟩ := (mem_supported K (single a (1 : K))).mp (hle hsingle) hasupp
  let q : U := ⟨p, hp⟩
  have hga : g q = a := by
    by_contra hne
    exact hanti (hgA q) ha hne (occurs_trans (hg q) hpa)
  exact hna ⟨q, hga⟩

