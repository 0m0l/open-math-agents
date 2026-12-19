-- Credit: @zhibuzhibu
import OMAStatements.S_mo_302993

namespace OMA.Work

open Set OMA.S_mo_302993

theorem finite_tree_three {Y : Type*} [MetricSpace Y] (hT : FiniteTree Y)
    {A B C : Set Y} (hAc : IsCompact A) (hBc : IsCompact B) (hCc : IsCompact C)
    (hAk : IsConnected A) (hBk : IsConnected B) (hCk : IsConnected C)
    (hAB : (A ∩ B).Nonempty) (hAC : (A ∩ C).Nonempty)
    (hBC : (B ∩ C).Nonempty) : (A ∩ B ∩ C).Nonempty := by
  by_contra hn
  have hp : IsPreconnected (C ∩ (A ∪ B)) :=
    hT.2.2.2 C (A ∪ B) hCc (hAc.union hBc) hCk (hAk.union hAB hBk)
  have hcover : C ∩ (A ∪ B) ⊆ Aᶜ ∪ Bᶜ := by
    intro x hx
    by_cases ha : x ∈ A
    · right
      intro hb
      exact hn ⟨x, ⟨ha, hb⟩, hx.1⟩
    · exact Or.inl ha
  have hleft : ((C ∩ (A ∪ B)) ∩ Aᶜ).Nonempty := by
    rcases hBC with ⟨x, hxB, hxC⟩
    exact ⟨x, ⟨hxC, Or.inr hxB⟩, fun hxA => hn ⟨x, ⟨hxA, hxB⟩, hxC⟩⟩
  have hright : ((C ∩ (A ∪ B)) ∩ Bᶜ).Nonempty := by
    rcases hAC with ⟨x, hxA, hxC⟩
    exact ⟨x, ⟨hxC, Or.inl hxA⟩, fun hxB => hn ⟨x, ⟨hxA, hxB⟩, hxC⟩⟩
  obtain ⟨x, hx, hxa, hxb⟩ :=
    hp Aᶜ Bᶜ hAc.isClosed.isOpen_compl hBc.isClosed.isOpen_compl hcover hleft hright
  exact hx.2.elim hxa hxb

theorem tree_like_three {X : Type} [MetricSpace X] (hT : TreeLike X)
    {A B C : Set X} (hAc : IsCompact A) (hBc : IsCompact B) (hCc : IsCompact C)
    (hAk : IsConnected A) (hBk : IsConnected B) (hCk : IsConnected C)
    (hAB : (A ∩ B).Nonempty) (hAC : (A ∩ C).Nonempty)
    (hBC : (B ∩ C).Nonempty) : (A ∩ B ∩ C).Nonempty := by
  by_contra hn
  let S : Set (X × X × X) := A ×ˢ (B ×ˢ C)
  let g : X × X × X → ℝ := fun q => dist q.1 q.2.1 + dist q.1 q.2.2
  have hSc : IsCompact S := hAc.prod (hBc.prod hCc)
  have hSne : S.Nonempty := hAk.nonempty.prod (hBk.nonempty.prod hCk.nonempty)
  have hg : Continuous g := by fun_prop
  obtain ⟨q, hq, hmin⟩ := hSc.exists_isMinOn hSne hg.continuousOn
  have hd : 0 < g q := by
    by_contra h
    have hab : q.1 = q.2.1 := dist_eq_zero.mp (by
      have h1 := dist_nonneg (x := q.1) (y := q.2.1)
      have h2 := dist_nonneg (x := q.1) (y := q.2.2)
      dsimp [g] at h
      linarith)
    have hac : q.1 = q.2.2 := dist_eq_zero.mp (by
      have h1 := dist_nonneg (x := q.1) (y := q.2.1)
      have h2 := dist_nonneg (x := q.1) (y := q.2.2)
      dsimp [g] at h
      linarith)
    exact hn ⟨q.1, ⟨hq.1, hab.symm ▸ hq.2.1⟩, hac.symm ▸ hq.2.2⟩
  obtain ⟨Y, m, f, hY, hf, _, hfiber⟩ := hT (g q / 2) (by linarith)
  letI : MetricSpace Y := m
  have hABf : (f '' A ∩ f '' B).Nonempty := by
    rcases hAB with ⟨x, hxA, hxB⟩
    exact ⟨f x, ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
  have hACf : (f '' A ∩ f '' C).Nonempty := by
    rcases hAC with ⟨x, hxA, hxC⟩
    exact ⟨f x, ⟨x, hxA, rfl⟩, ⟨x, hxC, rfl⟩⟩
  have hBCf : (f '' B ∩ f '' C).Nonempty := by
    rcases hBC with ⟨x, hxB, hxC⟩
    exact ⟨f x, ⟨x, hxB, rfl⟩, ⟨x, hxC, rfl⟩⟩
  obtain ⟨z, ⟨hza, hzb⟩, hzc⟩ := finite_tree_three hY
    (hAc.image hf) (hBc.image hf) (hCc.image hf)
    (hAk.image f hf.continuousOn) (hBk.image f hf.continuousOn)
    (hCk.image f hf.continuousOn) hABf hACf hBCf
  rcases hza with ⟨a, ha, hfa⟩
  rcases hzb with ⟨b, hb, hfb⟩
  rcases hzc with ⟨c, hc, hfc⟩
  have hab := hfiber a b (hfa.trans hfb.symm)
  have hac := hfiber a c (hfa.trans hfc.symm)
  have hm : g q ≤ g (a, b, c) := hmin (show (a, b, c) ∈ S from ⟨ha, hb, hc⟩)
  dsimp [g] at hm
  linarith

theorem linear_triod_tree_impossible {X : Type} [MetricSpace X]
    (hL : Linear X) (hR : Triodic X) (hT : TreeLike X) : False := by
  classical
  rcases hL with ⟨f, hf, hfinj, hfsurj⟩
  rcases hR with ⟨p, a, ha, hint⟩
  obtain ⟨s, hs⟩ := hfsurj p
  let t : Fin 3 → J := fun i => Classical.choose (hfsurj (a i oneI))
  have ht (i : Fin 3) : f (t i) = a i oneI := Classical.choose_spec (hfsurj (a i oneI))
  have hpne (i : Fin 3) : p ≠ a i oneI := by
    intro he
    have hz : zeroI = oneI := (ha i).1.2 ((ha i).2.trans he)
    have hz' : (0 : ℝ) = 1 := congrArg Subtype.val hz
    norm_num at hz'
  have hts (i : Fin 3) : t i ≠ s := by
    intro he
    apply hpne i
    rw [← hs, ← ht i, he]
  have hcompact (i : Fin 3) : IsCompact (range (a i)) := isCompact_range (ha i).1.1
  have hconnected (i : Fin 3) : IsConnected (range (a i)) := by
    exact isConnected_range (ha i).1.1
  have hbetween (i j : Fin 3) (hij : i ≠ j) : s ∈ uIcc (t i) (t j) := by
    let K : Set ℝ := uIcc (t i : ℝ) (t j : ℝ)
    have hKJ : K ⊆ J := by
      intro r hr
      exact ⟨(le_min (t i).property.1 (t j).property.1).trans hr.1,
        hr.2.trans_lt (max_lt (t i).property.2 (t j).property.2)⟩
    let c : K → J := fun r => ⟨r.val, hKJ r.property⟩
    have hc : Continuous c := by fun_prop
    let e : K → X := f ∘ c
    have he : Continuous e := hf.comp hc
    letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_uIcc
    letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp
      (isConnected_Icc (min_le_max : min (t i : ℝ) (t j : ℝ) ≤ max (t i : ℝ) (t j : ℝ)))
    let C : Set X := range e
    have hCc : IsCompact C := isCompact_range he
    have hCk : IsConnected C := isConnected_range he
    have hAB : (range (a i) ∩ range (a j)).Nonempty := by
      rw [hint i j hij]
      exact singleton_nonempty p
    have hAC : (range (a i) ∩ C).Nonempty :=
      ⟨a i oneI, ⟨oneI, rfl⟩, ⟨⟨(t i : ℝ), left_mem_uIcc⟩, ht i⟩⟩
    have hBC : (range (a j) ∩ C).Nonempty :=
      ⟨a j oneI, ⟨oneI, rfl⟩, ⟨⟨(t j : ℝ), right_mem_uIcc⟩, ht j⟩⟩
    obtain ⟨x, hxab, hxc⟩ := tree_like_three hT (hcompact i) (hcompact j) hCc
      (hconnected i) (hconnected j) hCk hAB hAC hBC
    have hxp : x = p := by
      have := hxab
      rw [hint i j hij] at this
      exact this
    rcases hxc with ⟨r, hfr⟩
    have hrs : c r = s := hfinj (hfr.trans (hxp.trans hs.symm))
    have hr : c r ∈ uIcc (t i) (t j) := by
      change min (t i : ℝ) (t j : ℝ) ≤ (r : ℝ) ∧
        (r : ℝ) ≤ max (t i : ℝ) (t j : ℝ)
      exact r.property
    exact hrs ▸ hr
  have hbelow (i j : Fin 3) (hij : i ≠ j) (hi : t i < s) (hj : t j < s) : False := by
    have hb := (hbetween i j hij).2
    exact (not_lt_of_ge hb) (max_lt hi hj)
  have habove (i j : Fin 3) (hij : i ≠ j) (hi : s < t i) (hj : s < t j) : False := by
    have hb := (hbetween i j hij).1
    exact (not_lt_of_ge hb) (lt_min hi hj)
  rcases lt_or_gt_of_ne (hts 0) with h0 | h0
  · rcases lt_or_gt_of_ne (hts 1) with h1 | h1
    · exact hbelow 0 1 (by decide) h0 h1
    · rcases lt_or_gt_of_ne (hts 2) with h2 | h2
      · exact hbelow 0 2 (by decide) h0 h2
      · exact habove 1 2 (by decide) h1 h2
  · rcases lt_or_gt_of_ne (hts 1) with h1 | h1
    · rcases lt_or_gt_of_ne (hts 2) with h2 | h2
      · exact hbelow 1 2 (by decide) h1 h2
      · exact habove 0 2 (by decide) h0 h2
    · exact habove 0 1 (by decide) h0 h1

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_302993.main := by
  rintro ⟨X, _, _, hL, hR, hT⟩
  exact OMA.Work.linear_triod_tree_impossible hL hR hT
