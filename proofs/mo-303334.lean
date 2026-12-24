import OMAStatements.S_mo_303334

-- Source: https://mathoverflow.net/questions/303334
-- Credit: @JeremyDevs (#63038) and Veronica Phan (https://mathoverflow.net/a/516728).

namespace OMA.P303334

open OMA.S_mo_303334 Finset

theorem count_mono (K : Finset (ℝ × ℝ)) {P Q : Finset ℝ} (h : P ⊆ Q) :
    count K P ≤ count K Q := by
  classical
  unfold count
  apply Finset.card_le_card
  intro ab hab
  rw [Finset.mem_filter] at hab ⊢
  obtain ⟨p, hp, h1, h2⟩ := hab.2
  exact ⟨hab.1, p, h hp, h1, h2⟩

theorem hits_union {P Q : Finset ℝ} {ab : ℝ × ℝ} : hits (P ∪ Q) ab ↔ hits P ab ∨ hits Q ab := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩
    rcases Finset.mem_union.1 hp with h' | h'
    · exact Or.inl ⟨p, h', h⟩
    · exact Or.inr ⟨p, h', h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, Finset.mem_union_left _ hp, h⟩
    · exact ⟨p, Finset.mem_union_right _ hp, h⟩

open Classical in
/-- Inclusion-exclusion on the intervals hit by two point sets. -/
theorem split_count (K : Finset (ℝ × ℝ)) (P R : Finset ℝ) :
    count K (P ∪ R) + (K.filter (hits P) ∩ K.filter (hits R)).card = count K P + count K R := by
  have hu : K.filter (hits (P ∪ R)) = K.filter (hits P) ∪ K.filter (hits R) := by
    ext ab
    simp only [mem_filter, mem_union, hits_union, and_or_left]
  unfold count
  rw [hu, card_union_add_card_inter]

end OMA.P303334

set_option maxHeartbeats 1000000 in
open OMA.S_mo_303334 OMA.P303334 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_303334.main := by
  classical
  rintro I J _ hle ⟨A, hA⟩
  by_contra hfail
  -- One tight set missing each interval suffices to make the search finite.
  have miss (ab) (ha : ab ∈ I) :
      ∃ Q : Finset ℝ, count I Q = count J Q + 1 ∧ ¬ hits Q ab := by
    by_contra hn
    apply hfail
    refine ⟨ab, ha, ?_⟩
    intro Q hQ
    by_contra h
    exact hn ⟨Q, hQ, h⟩
  choose! bad tight avoids using miss
  let S := A ∪ I.biUnion bad
  let family := S.powerset.filter fun P => count I P = count J P + 1
  have hfamily : A ∈ family := mem_filter.mpr ⟨mem_powerset.mpr subset_union_left, hA⟩
  obtain ⟨P, hP, hmin⟩ := exists_min_image family Finset.max ⟨A, hfamily⟩
  obtain ⟨hp, he⟩ := mem_filter.mp hP
  have hPS := mem_powerset.mp hp
  have tight_ne (R : Finset ℝ) (ht : count I R = count J R + 1) : R.Nonempty := by
    rcases R.eq_empty_or_nonempty with rfl | h
    · simp [count, hits] at ht
    · exact h
  obtain ⟨x, hx⟩ := max_of_nonempty (tight_ne P he)
  have hxP := mem_of_max hx
  -- No subset lying strictly to the left of x can be tight.
  have earlier (R : Finset ℝ) (hs : R ⊆ S) (hr : ∀ r ∈ R, r < x) :
      count I R ≤ count J R := by
    by_contra hn
    have ht : count I R = count J R + 1 := by have := hle R; omega
    obtain ⟨y, hy⟩ := max_of_nonempty (tight_ne R ht)
    have hm := hmin R (mem_filter.mpr ⟨mem_powerset.mpr hs, ht⟩)
    rw [hx, hy] at hm
    exact (hr y (mem_of_max hy)).not_ge (WithBot.coe_le_coe.mp hm)
  -- Removing x decreases the number of intervals hit in I.
  have drop : count I (P.erase x) < count I P := by
    have hleft := earlier (P.erase x) ((erase_subset _ _).trans hPS) fun p hp =>
      lt_of_le_of_ne (le_max_of_eq (mem_of_mem_erase hp) hx) (mem_erase.mp hp).1
    have := count_mono J (erase_subset x P)
    omega
  have crossing : (I.filter (fun ab => ab.1 < x ∧ x < ab.2)).Nonempty := by
    by_contra hn
    apply drop.not_ge
    unfold count
    apply card_le_card
    intro ab hab
    obtain ⟨hi, p, hp, h⟩ := mem_filter.mp hab
    have hne : p ≠ x := by
      rintro rfl
      exact hn ⟨ab, mem_filter.mpr ⟨hi, h⟩⟩
    exact mem_filter.mpr ⟨hi, p, mem_erase.mpr ⟨hne, hp⟩, h⟩
  -- Choose the crossing interval reaching farthest to the right.
  obtain ⟨a, ha, hmax⟩ := exists_max_image _ Prod.snd crossing
  obtain ⟨hi, ha₁, _⟩ := mem_filter.mp ha
  let Q := bad a
  have hQ : count I Q = count J Q + 1 := tight a hi
  have hQS : Q ⊆ S := fun q hq => mem_union_right _ (mem_biUnion.mpr ⟨a, hi, hq⟩)
  let L := Q.filter (fun q => q < x)
  let R := Q.filter (fun q => ¬ q < x)
  have hsplit : L ∪ R = Q := filter_union_filter_not_eq _ _
  have hL (q) (hq : q ∈ L) : q < x := (mem_filter.mp hq).2
  have hR (r) (hr : r ∈ R) : x ≤ r := le_of_not_gt (mem_filter.mp hr).2
  have hleft := earlier L ((filter_subset _ _).trans hQS) hL
  -- Any interval meeting L and R contains x, hence meets P.
  have overlap : J.filter (hits L) ∩ J.filter (hits R) ⊆
      J.filter (hits P) ∩ J.filter (hits R) := by
    intro ab hab
    obtain ⟨hl, hr⟩ := mem_inter.mp hab
    obtain ⟨hj, q, hq, hq₁, _⟩ := mem_filter.mp hl
    obtain ⟨r, hm, _, hr₂⟩ := (mem_filter.mp hr).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hj, x, hxP, hq₁.trans (hL q hq),
      (hR r hm).trans_lt hr₂⟩, hr⟩
  -- An interval in I meeting P and R would force Q to hit a.
  have disj : I.filter (hits P) ∩ I.filter (hits R) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ab hab
    obtain ⟨hp, hr⟩ := mem_inter.mp hab
    obtain ⟨hib, p, hpm, hp₁, _⟩ := mem_filter.mp hp
    obtain ⟨r, hm, _, hr₂⟩ := (mem_filter.mp hr).2
    have hb : ab.2 ≤ a.2 := hmax ab (mem_filter.mpr ⟨hib,
      hp₁.trans_le (le_max_of_eq hpm hx), (hR r hm).trans_lt hr₂⟩)
    exact avoids a hi ⟨r, (mem_filter.mp hm).1, ha₁.trans_le (hR r hm), hr₂.trans_le hb⟩
  have hIP := split_count I P R
  have hIQ := split_count I L R
  have hJP := split_count J P R
  have hJQ := split_count J L R
  rw [disj, card_empty] at hIP
  rw [hsplit] at hIQ hJQ
  have hsub := card_le_card overlap
  have := hle (P ∪ R)
  omega
