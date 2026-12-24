import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1

open Finset
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

namespace SubsetGrowth

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
  (a : ι → G) (s : Finset ι)

-- Include the empty sum in the induction.
private def sums : Finset G :=
  s.powerset.image fun t => ∑ i ∈ t, a i

private def free : Prop :=
  ∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, a i ≠ 0

omit [DecidableEq ι] in
private lemma mem_sums {x : G} :
    x ∈ sums a s ↔ ∃ t ⊆ s, ∑ i ∈ t, a i = x := by
  simp [sums]

omit [DecidableEq ι] in
private lemma empty_sum : 0 ∈ sums a s :=
  (mem_sums a s).mpr ⟨∅, empty_subset _, sum_empty⟩

omit [DecidableEq G] in
private lemma restrict (hf : free a s) (i : ι) : free a (s.erase i) :=
  fun t ht => hf t (ht.trans (erase_subset _ _))

-- Only the full index set can give the total sum.
omit [DecidableEq G] in
private lemma below_total (hf : free a s) {t : Finset ι} (ht : t ⊂ s) :
    ∑ i ∈ t, a i ≠ ∑ i ∈ s, a i := by
  intro h
  have he := sum_sdiff (f := a) ht.1
  rw [← h] at he
  exact hf _ sdiff_subset (sdiff_nonempty.mpr ht.2) (add_right_cancel (he.trans (zero_add _).symm))

private lemma drop_one (hf : free a s) (i : ι) (hi : i ∈ s) :
    sums a (s.erase i) ⊆ (sums a s).erase (∑ j ∈ s, a j) := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := (mem_sums a _).mp hx
  have hts : t ⊂ s := ⟨ht.trans (erase_subset _ _),
    fun h => (erase_ssubset hi).2 (h.trans ht)⟩
  exact mem_erase.mpr ⟨below_total a s hf hts, (mem_sums a s).mpr ⟨t, hts.1, rfl⟩⟩

private lemma include_one (hf : free a s) (i : ι) (hi : i ∈ s) :
    (sums a (s.erase i)).image (fun x => x + a i) ⊆ (sums a s).erase 0 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨t, ht, rfl⟩ := (mem_sums a _).mp hy
  obtain ⟨hts, hit⟩ := subset_erase.mp ht
  have hu := insert_subset hi hts
  rw [add_comm, ← sum_insert hit]
  exact mem_erase.mpr ⟨hf _ hu (insert_nonempty _ _), (mem_sums a s).mpr ⟨_, hu, rfl⟩⟩

private lemma basic (hf : free a s) : s.card + 1 ≤ (sums a s).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · simp [h, sums]
    have h₁ := ih _ (erase_ssubset hi) (restrict a s hf i)
    have h₂ := card_le_card (drop_one a s hf i hi)
    have h₃ : (∑ j ∈ s, a j) ∈ sums a s := (mem_sums a s).mpr ⟨s, Subset.rfl, rfl⟩
    rw [card_erase_of_mem h₃] at h₂
    rw [card_erase_of_mem hi] at h₁
    omega

-- If every deletion costs just one sum, the proper sums translate to the
-- nonempty sums by every term. The difference of any two terms is a period.
private lemma constant_of_tight (hf : free a s)
    (ht : ∀ i ∈ s, (sums a s).card ≤ (sums a (s.erase i)).card + 1)
    (i j : ι) (hi : i ∈ s) (hj : j ∈ s) : a i = a j := by
  let T := ∑ k ∈ s, a k
  let A := (sums a s).erase T
  have hT : T ∈ sums a s := (mem_sums a s).mpr ⟨s, Subset.rfl, rfl⟩
  have shift (k : ι) (hk : k ∈ s) : A.image (fun z => z + a k) = (sums a s).erase 0 := by
    have hc := ht k hk
    have hd : sums a (s.erase k) = A := by
      apply eq_of_subset_of_card_le (drop_one a s hf k hk)
      rw [card_erase_of_mem hT]
      omega
    rw [← hd]
    apply eq_of_subset_of_card_le (include_one a s hf k hk)
    rw [card_erase_of_mem (empty_sum a s), card_image_of_injective _ (add_left_injective (a k))]
    omega
  have step (x : G) (hx : x ∈ A) : x + a i - a j ∈ A := by
    have hm := mem_image_of_mem (fun z => z + a i) hx
    rw [shift i hi, ← shift j hj] at hm
    obtain ⟨y, hy, he⟩ := mem_image.mp hm
    rwa [← he, add_sub_cancel_right]
  have hz : (0 : G) ∈ A := mem_erase.mpr ⟨(hf s Subset.rfl ⟨i, hi⟩).symm, empty_sum a s⟩
  have hp := step 0 hz
  rw [zero_add] at hp
  obtain ⟨t, hts, he⟩ := (mem_sums a s).mp (mem_erase.mp hp).2
  by_contra hne
  have hne' : t.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he'
    rw [he', sum_empty] at he
    exact hne (sub_eq_zero.mp he.symm)
  have hc : (∑ k ∈ s \ t, a k) ∈ A := by
    have hlt : s \ t ⊂ s := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      obtain ⟨k, hk⟩ := hne'
      exact (mem_sdiff.mp (h (hts hk))).2 hk
    exact mem_erase.mpr ⟨below_total a s hf hlt, (mem_sums a s).mpr ⟨_, hlt.1, rfl⟩⟩
  have bad := step _ hc
  rw [add_sub_assoc, ← he, sum_sdiff hts] at bad
  exact (mem_erase.mp bad).1 rfl

-- Small growth forces containment in the image of a cyclic group.
private lemma growth {n : ℕ} (a : ι → ZMod n × ZMod n) (hf : free a s) :
    2 * s.card ≤ (sums a s).card ∨
      ∃ f : ZMod n →+ ZMod n × ZMod n, ∀ i ∈ s, a i ∈ f.range := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ht : ∀ i ∈ s, (sums a s).card ≤ (sums a (s.erase i)).card + 1
    · rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · exact Or.inl (by simp [h])
      let f := (AddMonoidHom.mulRight (a i).1).prod (AddMonoidHom.mulRight (a i).2)
      refine Or.inr ⟨f, fun j hj => ?_⟩
      apply AddMonoidHom.mem_range.mpr
      refine ⟨1, ?_⟩
      rw [← constant_of_tight a s hf ht i j hi hj]
      change (1 * (a i).1, 1 * (a i).2) = a i
      simp
    push Not at ht
    obtain ⟨i, hi, hlt⟩ := ht
    have hc := card_erase_of_mem hi
    rcases ih _ (erase_ssubset hi) (restrict a s hf i) with h | ⟨f, h⟩
    · left
      omega
    by_cases hi' : a i ∈ f.range
    · right
      refine ⟨f, fun j hj => ?_⟩
      by_cases hji : j = i
      · rwa [hji]
      exact h j (mem_erase.mpr ⟨hji, hj⟩)
    -- Removing i leaves sums in a subgroup, disjoint from its translate by a i.
    left
    let B := sums a (s.erase i)
    have hB (x) (hx : x ∈ B) : x ∈ f.range := by
      obtain ⟨t, ht, rfl⟩ := (mem_sums a _).mp hx
      exact f.range.sum_mem fun j hj => h j (ht hj)
    have dis : Disjoint B (B.image fun x => x + a i) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨y, hym, rfl⟩ := mem_image.mp hy
      have hh := f.range.sub_mem (hB _ hx) (hB y hym)
      rw [add_sub_cancel_left] at hh
      exact hi' hh
    have sub : B ∪ B.image (fun x => x + a i) ⊆ sums a s :=
      union_subset ((drop_one a s hf i hi).trans (erase_subset _ _))
        ((include_one a s hf i hi).trans (erase_subset _ _))
    have hb := card_le_card sub
    rw [card_union_of_disjoint dis, card_image_of_injective _ (add_left_injective (a i))] at hb
    have hlow : (s.erase i).card + 1 ≤ B.card := basic a _ (restrict a s hf i)
    omega

end SubsetGrowth

open SubsetGrowth

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1.H1 := by
  intro n hn a h0
  let : NeZero n := ⟨by omega⟩
  let s : Finset (Fin (n - 1 + 1)) := univ
  have hs : s.card = n := by simp [s, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hf : free a s := by
    intro t ht ht' he
    apply h0
    exact mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_powerset.mpr ht, ht'⟩, he⟩
  have hg : 2 * s.card ≤ (sums a s).card := by
    rcases growth s a hf with h | ⟨f, h⟩
    · exact h
    have hsub : sums a s ⊆ univ.image f := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := (mem_sums a _).mp hx
      obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.mp
        (f.range.sum_mem fun i hi => h i (ht hi))
      exact mem_image.mpr ⟨y, mem_univ _, hy⟩
    have hu := (card_le_card hsub).trans card_image_le
    rw [card_univ, ZMod.card] at hu
    have hl := basic a s hf
    omega
  have hsub : sums a s ⊆ insert 0 (subseqSums a) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (mem_sums a _).mp hx
    rcases t.eq_empty_or_nonempty with he | he
    · simp [he]
    exact mem_insert_of_mem (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_powerset.mpr ht, he⟩, rfl⟩)
  have hc := card_le_card hsub
  rw [card_insert_of_notMem h0] at hc
  omega
