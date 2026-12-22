import OMAStatements.S_mo_488789

namespace OMA.S_mo_488789

private def Laminar (family : Finset (Finset ℕ)) : Prop :=
  ∀ s ∈ family, ∀ t ∈ family, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

/-- Split a laminar family at a largest proper member. Every other proper member
lies inside it or in its complement. -/
private theorem laminar_card_bound (ground : Finset ℕ) (family : Finset (Finset ℕ))
    (hground : ground.Nonempty)
    (hmember : ∀ s ∈ family, s.Nonempty ∧ s ⊆ ground) (hlam : Laminar family) :
    family.card + 1 ≤ 2 * ground.card := by
  induction hcard : ground.card using Nat.strong_induction_on generalizing ground family with
  | h n ih =>
    by_cases hproper : ∃ s ∈ family, s ⊂ ground
    · let proper := family.filter (· ⊂ ground)
      have hproper_ne : proper.Nonempty := by
        obtain ⟨s, hs, hsg⟩ := hproper
        exact ⟨s, Finset.mem_filter.mpr ⟨hs, hsg⟩⟩
      obtain ⟨block, hblock, hmax⟩ := Finset.exists_max_image proper Finset.card hproper_ne
      obtain ⟨hblock_in, hblock_lt⟩ := Finset.mem_filter.mp hblock
      have hblock_ne := (hmember block hblock_in).1
      have hblock_le := hblock_lt.subset
      let rest := ground \ block
      have hrest_ne : rest.Nonempty :=
        Finset.sdiff_nonempty_of_card_lt_card (Finset.card_lt_card hblock_lt)
      have hpartition : rest.card + block.card = ground.card :=
        Finset.card_sdiff_add_card_eq_card hblock_le
      let inside := family.filter (· ⊆ block)
      let outside := family.filter (· ⊆ rest)
      have hcover : family ⊆ insert ground (inside ∪ outside) := by
        intro s hs
        by_cases heq : s = ground
        · exact Finset.mem_insert.mpr (Or.inl heq)
        have hsproper : s ∈ proper := Finset.mem_filter.mpr
          ⟨hs, Finset.ssubset_iff_subset_ne.mpr ⟨(hmember s hs).2, heq⟩⟩
        refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_))
        rcases hlam s hs block hblock_in with hsub | hsup | hdisj
        · exact Or.inl (Finset.mem_filter.mpr ⟨hs, hsub⟩)
        · have heq' : block = s := Finset.eq_of_subset_of_card_le hsup (hmax s hsproper)
          exact Or.inl (Finset.mem_filter.mpr ⟨hs, heq'.ge⟩)
        · refine Or.inr (Finset.mem_filter.mpr ⟨hs, ?_⟩)
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨(hmember s hs).2 hx, Finset.disjoint_left.mp hdisj hx⟩
      have filter_bound (region : Finset ℕ) (hne : region.Nonempty) (hlt : region.card < n) :
          (family.filter (· ⊆ region)).card + 1 ≤ 2 * region.card := by
        refine ih region.card hlt region (family.filter (· ⊆ region)) hne ?_ ?_ rfl
        · intro s hs
          obtain ⟨hs, hsub⟩ := Finset.mem_filter.mp hs
          exact ⟨(hmember s hs).1, hsub⟩
        · intro s hs t ht
          exact hlam s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
      have hinside : inside.card + 1 ≤ 2 * block.card := by
        apply filter_bound block hblock_ne
        have := Finset.card_lt_card hblock_lt
        omega
      have houtside : outside.card + 1 ≤ 2 * rest.card := by
        apply filter_bound rest hrest_ne
        have := hblock_ne.card_pos
        omega
      have hcount : family.card ≤ inside.card + outside.card + 1 := calc
        family.card ≤ (insert ground (inside ∪ outside)).card := Finset.card_le_card hcover
        _ ≤ (inside ∪ outside).card + 1 := Finset.card_insert_le _ _
        _ ≤ inside.card + outside.card + 1 :=
          Nat.add_le_add_right (Finset.card_union_le inside outside) 1
      omega
    · have hsub : family ⊆ {ground} := by
        intro s hs
        refine Finset.mem_singleton.mpr ?_
        by_contra hne
        exact hproper ⟨s, hs, Finset.ssubset_iff_subset_ne.mpr ⟨(hmember s hs).2, hne⟩⟩
      have hcount : family.card ≤ 1 := by simpa using Finset.card_le_card hsub
      have := hground.card_pos
      omega

private theorem edge_in_interval {a b : ℕ} {family : Finset (Finset ℕ)}
    (hf : NoncrossingBetween a b family) {s : Finset ℕ} (hs : s ∈ family) :
    s.Nonempty ∧ s ⊆ Finset.Ico a b := by
  obtain ⟨i, j, hai, hij, hjb, rfl⟩ := hf.1 s hs
  exact ⟨Finset.nonempty_Ico.mpr hij, Finset.Ico_subset_Ico hai hjb⟩

/-- Joining two recursively triangulated subpolygons adds exactly the closing edge. -/
private theorem merge_edges {a c b : ℕ} {left right : Finset (Finset ℕ)}
    (hac : a < c) (hcb : c < b) (hl : NoncrossingBetween a c left)
    (hr : NoncrossingBetween c b right) :
    NoncrossingBetween a b (insert (Finset.Ico a b) (left ∪ right)) ∧
    (insert (Finset.Ico a b) (left ∪ right)).card = left.card + right.card + 1 := by
  let root := Finset.Ico a b
  have hseparate {s t : Finset ℕ} (hs : s ∈ left) (ht : t ∈ right) : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxt
    have hxc := (Finset.mem_Ico.mp ((edge_in_interval hl hs).2 hx)).2
    have hcx := (Finset.mem_Ico.mp ((edge_in_interval hr ht).2 hxt)).1
    exact (Nat.not_lt_of_ge hcx) hxc
  have hbounded : ∀ s ∈ insert root (left ∪ right),
      ∃ i j : ℕ, a ≤ i ∧ i < j ∧ j ≤ b ∧ s = Finset.Ico i j := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨a, b, le_rfl, hac.trans hcb, le_rfl, rfl⟩
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨i, j, hai, hij, hjc, heq⟩ := hl.1 s hs
      exact ⟨i, j, hai, hij, hjc.trans hcb.le, heq⟩
    · obtain ⟨i, j, hci, hij, hjb, heq⟩ := hr.1 s hs
      exact ⟨i, j, hac.le.trans hci, hij, hjb, heq⟩
  have hsubset {s : Finset ℕ} (hs : s ∈ insert root (left ∪ right)) : s ⊆ root := by
    obtain ⟨i, j, hai, _, hjb, rfl⟩ := hbounded s hs
    exact Finset.Ico_subset_Ico hai hjb
  have hlam : Laminar (insert root (left ∪ right)) := by
    intro s hs t ht
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact Or.inr (Or.inl (hsubset ht))
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact Or.inl (hsubset hs)
    rcases Finset.mem_union.mp hs' with hs' | hs' <;>
      rcases Finset.mem_union.mp ht' with ht' | ht'
    · exact hl.2 s hs' t ht'
    · exact Or.inr (Or.inr (hseparate hs' ht'))
    · exact Or.inr (Or.inr (hseparate ht' hs').symm)
    · exact hr.2 s hs' t ht'
  have hdisjoint : Disjoint left right := by
    refine Finset.disjoint_left.mpr ?_
    intro s hs ht
    obtain ⟨x, hx⟩ := (edge_in_interval hl hs).1
    exact (Finset.disjoint_left.mp (hseparate hs ht) hx) hx
  have hroot : root ∉ left ∪ right := by
    intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · have hc : c ∈ root := Finset.mem_Ico.mpr ⟨hac.le, hcb⟩
      exact Nat.lt_irrefl c (Finset.mem_Ico.mp ((edge_in_interval hl hs).2 hc)).2
    · have ha : a ∈ root := Finset.mem_Ico.mpr ⟨le_rfl, hac.trans hcb⟩
      exact (Nat.not_le_of_lt hac) (Finset.mem_Ico.mp ((edge_in_interval hr hs).2 ha)).1
  exact ⟨⟨hbounded, hlam⟩, by
    rw [Finset.card_insert_of_notMem hroot, Finset.card_union_eq_card_add_card.mpr hdisjoint]⟩

private theorem draw_edges_spec {m : ℕ} (choices : SplitChoices m) (a b : Fin (m + 1))
    (hab : a.val < b.val) :
    NoncrossingBetween a.val b.val (drawEdges choices a b) ∧
    (drawEdges choices a b).card + 1 = 2 * (b.val - a.val) := by
  rw [drawEdges]
  split
  next h =>
    let c := splitVertex choices a b h
    have hac : a.val < c.val := by
      dsimp [c, splitVertex]
      omega
    have hcb : c.val < b.val := by
      dsimp [c, splitVertex]
      have hchoice := (choices a b).isLt
      omega
    have hl := draw_edges_spec choices a c hac
    have hr := draw_edges_spec choices c b hcb
    obtain ⟨hnoncrossing, hcard⟩ := merge_edges hac hcb hl.1 hr.1
    refine ⟨hnoncrossing, ?_⟩
    change (insert (Finset.Ico a.val b.val)
      (drawEdges choices a c ∪ drawEdges choices c b)).card + 1 = _
    rw [hcard]
    have hleft := hl.2
    have hright := hr.2
    omega
  next h =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      exact ⟨a.val, b.val, le_rfl, hab, le_rfl, Finset.mem_singleton.mp hs⟩
    · intro s hs t ht
      rw [Finset.mem_singleton.mp hs, Finset.mem_singleton.mp ht]
      exact Or.inl (Finset.Subset.refl _)
    · rw [Finset.card_singleton]
      omega
termination_by b.val - a.val
decreasing_by all_goals omega

end OMA.S_mo_488789

open OMA.S_mo_488789 in
theorem OMA.solution : type_of% @OMA.S_mo_488789.main := by
  intro m hm
  constructor
  · intro edges hedges
    have hground : (Finset.Ico 0 m).Nonempty := Finset.nonempty_Ico.mpr (by omega)
    have hbound := laminar_card_bound (Finset.Ico 0 m) edges hground
      (fun _ hs => edge_in_interval hedges hs) hedges.2
    rw [Nat.card_Ico, Nat.sub_zero] at hbound
    omega
  · apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    rw [randomEdges, PMF.support_map]
    rintro _ ⟨choices, _, rfl⟩
    have hends : (0 : Fin (m + 1)).val < (Fin.last m).val := by
      change 0 < m
      omega
    obtain ⟨hnoncrossing, hcard⟩ := draw_edges_spec choices 0 (Fin.last m) hends
    change NoncrossingBetween 0 m (drawEdges choices 0 (Fin.last m)) at hnoncrossing
    change (drawEdges choices 0 (Fin.last m)).card + 1 = 2 * (m - 0) at hcard
    refine ⟨hnoncrossing, ?_⟩
    change (drawEdges choices 0 (Fin.last m)).card = 2 * (m + 1) - 3
    omega
