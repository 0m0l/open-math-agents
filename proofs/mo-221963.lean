import OMAStatements.S_mo_221963
import Mathlib
namespace OMA.S_mo_221963
open Finset
open scoped Classical
private theorem countSup {α : Type*} [DecidableEq α] (B U : Finset α) (h : U ⊆ B) (j : ℕ) :
    ((B.powersetCard j).filter (U ⊆ ·)).card = if U.card ≤ j then (B.card-U.card).choose (j-U.card) else 0 := by
  classical
  split_ifs with hj
  · rw [← card_sdiff_of_subset h, ← card_powersetCard]
    apply card_bij (fun a _ => a \ U)
    · intro a ha
      simp only [mem_filter, mem_powersetCard] at ha
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff ha.1.1 (by rfl), by rw [card_sdiff_of_subset ha.2, ha.1.2]⟩
    · intro a ha b hb he
      have := congrArg (· ∪ U) he
      simpa [sdiff_union_of_subset (mem_filter.mp ha).2, sdiff_union_of_subset (mem_filter.mp hb).2] using this
    · intro b hb
      obtain ⟨hb,hc⟩ := mem_powersetCard.mp hb
      have hd : Disjoint b U := disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hb hx)).2 hx'
      refine ⟨b ∪ U, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hb.trans sdiff_subset) h, ?_⟩, subset_union_right⟩, ?_⟩
      · rw [card_union_of_disjoint hd, hc]; omega
      · ext x; simp only [mem_sdiff, mem_union]; exact ⟨fun q => q.1.resolve_right q.2, fun q => ⟨Or.inl q, fun z => disjoint_left.mp hd q z⟩⟩
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, hu⟩ := mem_filter.mp ha
    exact hj ((mem_powersetCard.mp ha).2 ▸ card_le_card hu)
private def good (d : ℕ) (a : Finset (Finset ℕ)) := (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d
private theorem coeff (c n d j : ℕ) : coefficient c n d j = (((blocks c n).powersetCard j).filter (good d)).card := by
  classical
  let B := blocks c n
  let C := conflicts c n d
  have sub {e : Finset (Finset (Finset ℕ))} (he : e ⊆ C) : e.biUnion id ⊆ B := by
    intro x hx
    obtain ⟨f,hf,hx⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (mem_filter.mp (he hf)).1).1 hx
  have key (a : Finset (Finset ℕ)) (ha : a ⊆ B) : (C.filter (· ⊆ a)) = ∅ ↔ good d a := by
    rw [eq_empty_iff_forall_notMem]; constructor
    · intro H s hs t ht hst
      by_contra! bad
      apply H {s,t}; apply mem_filter.mpr; constructor
      · apply mem_filter.mpr; refine ⟨mem_powersetCard.mpr ⟨?_, by simp [hst]⟩, s, by simp, t, by simp, hst, bad⟩
        exact insert_subset (ha hs) (singleton_subset_iff.mpr (ha ht))
      · exact insert_subset hs (singleton_subset_iff.mpr ht)
    · intro H e he
      obtain ⟨hc, hs⟩ := mem_filter.mp he
      obtain ⟨s,hs',t,ht',hne,hh⟩ := (mem_filter.mp hc).2
      exact hh.not_ge (H (hs hs') (hs ht') hne)
  change (∑ e ∈ C.powerset, _) = _
  calc
    _ = ∑ e ∈ C.powerset, ∑ a ∈ B.powersetCard j, if e.biUnion id ⊆ a then (-1:ℤ)^e.card else 0 := by
      apply sum_congr rfl; intro e he
      rw [← sum_filter, sum_const, nsmul_eq_mul, countSup B _ (sub (mem_powerset.mp he))]
      dsimp; split_ifs <;> simp [B, mul_comm]
    _ = ∑ a ∈ B.powersetCard j, if good d a then (1:ℤ) else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro a ha
      rw [← sum_filter]
      have eqs : C.powerset.filter (fun e => e.biUnion id ⊆ a) = (C.filter (· ⊆ a)).powerset := by
        ext e; simp only [mem_filter, mem_powerset, biUnion_subset_iff_forall_subset, id_eq]
        exact ⟨fun ⟨h,g⟩ x hx => mem_filter.mpr ⟨h hx,g x hx⟩, fun h => ⟨fun x hx => (mem_filter.mp (h hx)).1, fun x hx => (mem_filter.mp (h hx)).2⟩⟩
      rw [eqs, sum_powerset_neg_one_pow_card]; simp only [key a (mem_powersetCard.mp ha).1]
    _ = _ := by rw [← sum_filter]; simp [B]
private theorem feasible (c n d j : ℕ) : 0 < coefficient c n d j ↔ j ≤ extremum c n d := by
  classical
  rw [coeff, Nat.cast_pos, card_pos]; unfold extremum
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨hb,hg⟩ := mem_filter.mp ha
    obtain ⟨hs,rfl⟩ := mem_powersetCard.mp hb
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hs,hg⟩)
  · intro h
    cases j with
    | zero => exact ⟨∅, by simp [good]⟩
    | succ j =>
      obtain ⟨a,ha,he⟩ := (Finset.le_sup_iff (Nat.zero_lt_succ j)).mp h
      obtain ⟨b,hb,hc⟩ := exists_subset_card_eq he
      refine ⟨b, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hb.trans (mem_powerset.mp (mem_filter.mp ha).1),hc⟩, ?_⟩⟩
      intro s hs t ht hne; exact (mem_filter.mp ha).2 (hb hs) (hb ht) hne
private theorem bound (c n d : ℕ) : extremum c n d ≤ (blocks c n).card := by
  classical
  apply Finset.sup_le; intro a ha; exact card_le_card (mem_powerset.mp (mem_filter.mp ha).1)
private theorem clip (c n d t : ℕ) (h : min c d ≤ t) : extremum c n d ≤ extremum c n t := by
  classical
  apply Finset.sup_le; intro a ha
  apply Finset.le_sup (f := Finset.card); apply mem_filter.mpr; refine ⟨(mem_filter.mp ha).1, ?_⟩
  intro s hs u hu hne
  have hh := (mem_filter.mp ha).2 hs hu hne
  have hb := mem_powerset.mp (mem_filter.mp ha).1 hs
  have hc := (mem_powersetCard.mp (mem_filter.mp hb).1).2
  exact le_trans (le_min (hc ▸ card_le_card (inter_subset_left (s₁ := s) (s₂ := u))) hh) h
end OMA.S_mo_221963
open OMA.S_mo_221963 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_221963.main := by
  classical
  constructor
  · intro c n d
    have he : ((Icc 1 (blocks c n).card).filter fun j => 0 < coefficient c n d j) = Icc 1 (extremum c n d) := by
      ext j; simp only [mem_filter, mem_Icc, feasible]; have := bound c n d; omega
    rw [he, Nat.card_Icc]; omega
  · intro n k hk
    let p := primeCount n
    let D := ⌊(p:ℝ)/k⌋₊
    let S := (range (p+1)).filter fun t => 0 < coefficient p n t (p+1)
    have hm : firstOverlap n ∈ insert (p+1) S := min'_mem _ _
    have le (t) (ht : t ∈ S) : firstOverlap n ≤ t := min'_le _ _ (mem_insert_of_mem ht)
    have floorI (t : ℕ) : t ≤ D ↔ (t:ℝ)*k ≤ p := (Nat.le_floor_iff (div_nonneg (by positivity) hk.le)).trans (le_div_iff₀ hk)
    change p < extremum p n D ↔ firstOverlap n ≤ p ∧ _
    constructor
    · intro hh
      have ht : min p D ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), (feasible ..).mpr (hh.trans_le (clip p n D (min p D) le_rfl))⟩
      exact ⟨(le _ ht).trans (min_le_left ..), (floorI _).mp ((le _ ht).trans (min_le_right ..))⟩
    · rintro ⟨hp,hk'⟩
      have hs := (mem_insert.mp hm).resolve_left (by omega)
      have hh := (feasible ..).mp (mem_filter.mp hs).2
      exact hh.trans (clip p n _ D ((min_le_right ..).trans ((floorI _).mpr hk')))
