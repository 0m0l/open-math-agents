import OMAStatements.S_mo_97825

open OMA.S_mo_97825 Finset Set
open scoped BigOperators

namespace TransversalCocircuitProof

variable {Slot Item : Type*} [DecidableEq Item]

private theorem union_after_deletion (R : Slot → Finset Item) (S : Finset Slot)
    (D : Finset Item) : S.biUnion (fun i => R i \ D) = neighbors R S \ D := by
  ext e
  simp only [neighbors, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨i, hi, he, hd⟩
    exact ⟨⟨i, hi, he⟩, hd⟩
  · rintro ⟨⟨i, hi, he⟩, hd⟩
    exact ⟨i, hi, he, hd⟩

variable [Finite Slot]

private theorem hall_iff (R : Slot → Finset Item) (D : Finset Item) :
    survives R D ↔ ∀ S : Finset Slot, S.card ≤ (neighbors R S \ D).card := by
  unfold survives
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i => R i \ D)]
  simp only [union_after_deletion]

private theorem initial_hall (R : Slot → Finset Item) (hfull : survives R ∅)
    (S : Finset Slot) : S.card ≤ (neighbors R S).card := by
  simpa only [Finset.sdiff_empty] using (hall_iff R ∅).mp hfull S

private theorem delete_for_hall_set (R : Slot → Finset Item) (hfull : survives R ∅)
    (S : Finset Slot) (hS : S.Nonempty) :
    ∃ D : Finset Item, D ⊆ neighbors R S ∧ D.card = deletionSize R S ∧
      (neighbors R S \ D).card < S.card ∧ ¬survives R D := by
  have hhall := initial_hall R hfull S
  have hpositive := Finset.card_pos.mpr hS
  have hsize : deletionSize R S ≤ (neighbors R S).card := by
    unfold deletionSize
    omega
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq hsize
  have hdeficit : (neighbors R S \ D).card < S.card := by
    rw [Finset.card_sdiff_of_subset hD, hcard, deletionSize]
    omega
  exact ⟨D, hD, hcard, hdeficit, fun h => (not_lt_of_ge ((hall_iff R D).mp h S)) hdeficit⟩

private theorem failure_witness (R : Slot → Finset Item) (hfull : survives R ∅) (D : Finset Item)
    (hD : ¬survives R D) :
    ∃ S : Finset Slot, S.Nonempty ∧ (neighbors R S \ D).card < S.card ∧
      deletionSize R S ≤ D.card := by
  rw [hall_iff] at hD
  obtain ⟨S, hSnot⟩ := not_forall.mp hD
  have hS := lt_of_not_ge hSnot
  have hne : S.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hS)
  have hhall := initial_hall R hfull S
  have hpartition := Finset.card_sdiff_add_card_inter (neighbors R S) D
  have hiver : ((neighbors R S) ∩ D).card ≤ D.card :=
    Finset.card_le_card (Finset.inter_subset_right)
  refine ⟨S, hne, hS, ?_⟩
  unfold deletionSize
  omega

variable [DecidableEq Slot] [Fintype Slot] [Fintype Item]

omit [Finite Slot] in
private theorem normal_cut (R : Slot → Finset Item) (p : Slot) (S : Finset Slot)
    (T : Finset Item) (hp : p ∈ S) (ht : neighbors R S ⊆ T) :
    cutCost R p S T = Fintype.card Slot - S.card + T.card := by
  have hsum : (∑ i ∈ S, largeCapacity (Slot := Slot) (Item := Item) * (R i \ T).card) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hsub : R i ⊆ T := fun e he => ht (Finset.mem_biUnion.mpr ⟨i, hi, he⟩)
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty, Nat.mul_zero]
  simp [cutCost, hp, hsum]

omit [Finite Slot] in
private theorem low_cut (R : Slot → Finset Item) (p : Slot) (S : Finset Slot)
    (T : Finset Item) (hcut : cutCost R p S T < largeCapacity (Slot := Slot) (Item := Item)) :
    p ∈ S ∧ neighbors R S ⊆ T := by
  have hp : p ∈ S := by
    by_contra hnot
    simp only [cutCost, if_neg hnot] at hcut
    omega
  refine ⟨hp, ?_⟩
  intro e he
  by_contra hnot
  obtain ⟨i, hi, hitem⟩ := Finset.mem_biUnion.mp he
  have hcard : 1 ≤ (R i \ T).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_sdiff.mpr ⟨hitem, hnot⟩⟩
  let cap := largeCapacity (Slot := Slot) (Item := Item)
  have hproduct : cap ≤ cap * (R i \ T).card := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left cap hcard
  have hsum : cap * (R i \ T).card ≤ ∑ j ∈ S, cap * (R j \ T).card :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (cap * (R j \ T).card)) hi
  change _ < cap at hcut
  change (Fintype.card Slot - S.card) + T.card +
    (if p ∈ S then 0 else cap) + (∑ j ∈ S, cap * (R j \ T).card) < cap at hcut
  omega

private theorem common_minimum [Nonempty Slot] (R : Slot → Finset Item)
    (hfull : survives R ∅) :
    ∃ d : ℕ,
      IsLeast {k : ℕ | ∃ D : Finset Item, ¬survives R D ∧ D.card = k} d ∧
      IsLeast {k : ℕ | ∃ S : Finset Slot, S.Nonempty ∧ deletionSize R S = k} d ∧
      IsLeast {k : ℕ | ∃ (p : Slot) (S : Finset Slot) (T : Finset Item), cutCost R p S T = k}
        (Fintype.card Slot + d - 1) := by
  let candidates := (Finset.univ : Finset Slot).powerset.erase ∅
  have hmem (S : Finset Slot) : S ∈ candidates ↔ S.Nonempty := by
    simp [candidates, Finset.nonempty_iff_ne_empty]
  obtain ⟨p⟩ := ‹Nonempty Slot›
  have hcand : candidates.Nonempty := ⟨{p}, (hmem _).mpr (Finset.singleton_nonempty p)⟩
  obtain ⟨S, hS, hmin⟩ := candidates.exists_min_image (deletionSize R) hcand
  have hS' := (hmem _).mp hS
  let d := deletionSize R S
  obtain ⟨D, hD, hDcard, _, hfail⟩ := delete_for_hall_set R hfull S hS'
  have hDsize : d ≤ Fintype.card Item := by
    change D.card = d at hDcard
    rw [← hDcard]
    exact D.card_le_univ
  have hsmall : Fintype.card Slot + d - 1 < largeCapacity (Slot := Slot) (Item := Item) := by
    unfold largeCapacity
    omega
  refine ⟨d, ⟨⟨D, hfail, hDcard⟩, ?_⟩, ⟨⟨S, hS', rfl⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro k ⟨D', hD', rfl⟩
    obtain ⟨S', hS', _, hsize⟩ := failure_witness R hfull D' hD'
    exact (hmin S' ((hmem _).mpr hS')).trans hsize
  · rintro k ⟨S', hS', rfl⟩
    exact hmin S' ((hmem _).mpr hS')
  · obtain ⟨u, hu⟩ := hS'
    refine ⟨u, S, neighbors R S, ?_⟩
    rw [normal_cut R u S (neighbors R S) hu subset_rfl]
    have hhall := initial_hall R hfull S
    have hsize := S.card_le_univ
    dsimp [d, deletionSize]
    omega
  · rintro k ⟨u, S', T, rfl⟩
    by_cases hcost : cutCost R u S' T < largeCapacity (Slot := Slot) (Item := Item)
    · obtain ⟨hu, hsub⟩ := low_cut R u S' T hcost
      have hbound := hmin S' ((hmem _).mpr ⟨u, hu⟩)
      have hT := Finset.card_le_card hsub
      have hSsize := S'.card_le_univ
      have hhall := initial_hall R hfull S'
      rw [normal_cut R u S' T hu hsub]
      change d ≤ (neighbors R S').card - S'.card + 1 at hbound
      omega
    · exact hsmall.le.trans (Nat.le_of_not_gt hcost)

end TransversalCocircuitProof

theorem OMA.solution : type_of% @OMA.S_mo_97825.main := by
  intro Slot Item _ _ _ _ _ R hfull
  exact ⟨TransversalCocircuitProof.delete_for_hall_set R hfull,
    TransversalCocircuitProof.failure_witness R hfull,
    TransversalCocircuitProof.common_minimum R hfull⟩
