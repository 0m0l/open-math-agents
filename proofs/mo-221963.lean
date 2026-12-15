import OMAStatements.S_mo_221963


namespace MO221963Proof

open Finset

section General

variable {α : Type*} [DecidableEq α]

/-- Number of `j`-subsets of `B` containing a fixed subset `U`. -/
theorem card_superset (B U : Finset α) (hU : U ⊆ B) (j : ℕ) :
    ((B.powersetCard j).filter (fun A => U ⊆ A)).card =
      if U.card ≤ j then (B.card - U.card).choose (j - U.card) else 0 := by
  split_ifs with h
  · rw [← card_sdiff_of_subset hU, ← card_powersetCard]
    apply card_nbij' (fun A => A \ U) (fun A => A ∪ U)
    · intro A hA
      simp only [mem_coe, mem_filter, mem_powersetCard] at hA
      simp only [mem_coe, mem_powersetCard]
      refine ⟨sdiff_subset_sdiff hA.1.1 le_rfl, ?_⟩
      rw [card_sdiff_of_subset hA.2, hA.1.2]
    · intro A hA
      simp only [mem_coe, mem_powersetCard] at hA
      simp only [mem_coe, mem_filter, mem_powersetCard]
      have hd : Disjoint A U := by
        rw [disjoint_left]; intro x hx hxU; exact (mem_sdiff.1 (hA.1 hx)).2 hxU
      refine ⟨⟨union_subset (fun x hx => (mem_sdiff.1 (hA.1 hx)).1) hU, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint hd, hA.2]; omega
    · intro A hA
      simp only [mem_coe, mem_filter, mem_powersetCard] at hA
      exact sdiff_union_of_subset hA.2
    · intro A hA
      simp only [mem_coe, mem_powersetCard] at hA
      have hd : Disjoint A U := by
        rw [disjoint_left]; intro x hx hxU; exact (mem_sdiff.1 (hA.1 hx)).2 hxU
      exact union_sdiff_cancel_right hd
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro A hA hUA
    have := card_le_card hUA
    rw [(mem_powersetCard.1 hA).2] at this
    omega

/-- Inclusion–exclusion over the forbidden pairs counts the `j`-subsets of `B`
containing no member of `G`. -/
theorem ie (B : Finset α) (G : Finset (Finset α)) (hG : ∀ e ∈ G, e ⊆ B) (j : ℕ) :
    (∑ E ∈ G.powerset, if (E.biUnion id).card ≤ j then
        (-1 : ℤ) ^ E.card * (((B.card - (E.biUnion id).card).choose (j - (E.biUnion id).card) : ℕ) : ℤ)
        else 0)
      = (((B.powersetCard j).filter (fun A => ∀ e ∈ G, ¬ e ⊆ A)).card : ℤ) := by
  have key : ∀ A : Finset α, (if ∀ e ∈ G, ¬ e ⊆ A then (1 : ℤ) else 0) =
      ∑ E ∈ G.powerset, if E.biUnion id ⊆ A then (-1 : ℤ) ^ E.card else 0 := by
    intro A
    rw [← sum_filter]
    have : G.powerset.filter (fun E => E.biUnion id ⊆ A) = (G.filter (· ⊆ A)).powerset := by
      ext E
      simp only [mem_filter, mem_powerset, biUnion_subset, id]
      constructor
      · rintro ⟨h1, h2⟩ e he
        exact mem_filter.2 ⟨h1 he, h2 e he⟩
      · intro h
        exact ⟨fun e he => (mem_filter.1 (h he)).1, fun e he => (mem_filter.1 (h he)).2⟩
    rw [this, sum_powerset_neg_one_pow_card]
    simp only [filter_eq_empty_iff]
  rw [show (((B.powersetCard j).filter (fun A => ∀ e ∈ G, ¬ e ⊆ A)).card : ℤ) =
      ∑ A ∈ B.powersetCard j, (if ∀ e ∈ G, ¬ e ⊆ A then (1 : ℤ) else 0) by
    rw [card_filter]; push_cast; rfl]
  rw [sum_congr rfl (fun A _ => key A), sum_comm]
  refine sum_congr rfl (fun E hE => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hU : E.biUnion id ⊆ B := biUnion_subset.2 (fun e he => hG e (mem_powerset.1 hE he))
  rw [card_superset B _ hU j]
  split_ifs <;> simp [mul_comm]

end General

open OMA.S_mo_221963

theorem block_card {c n : ℕ} {s : Finset ℕ} (hs : s ∈ blocks c n) : s.card = c := by
  unfold blocks at hs
  exact (mem_powersetCard.1 (mem_filter.1 hs).1).2

/-- A family of blocks is admissible exactly when it contains no conflicting pair. -/
theorem indep_iff (c n d : ℕ) (A : Finset (Finset ℕ)) (hA : A ⊆ blocks c n) :
    (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d) ↔
      ∀ e ∈ conflicts c n d, ¬ e ⊆ A := by
  constructor
  · intro hP e he heA
    unfold conflicts at he
    obtain ⟨-, s, hs, t, ht, hst, hlt⟩ := mem_filter.1 he
    exact absurd (hP (heA hs) (heA ht) hst) (not_le.2 hlt)
  · intro h s hs t ht hst
    by_contra hlt
    rw [not_le] at hlt
    apply h {s, t} _ (by
      intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    unfold conflicts
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, card_pair hst⟩, s, by simp, t, by simp, hst, hlt⟩
    intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
    · exact hA hs
    · exact hA ht

theorem coef_eq (c n d j : ℕ) :
    coefficient c n d j = ((((blocks c n).powersetCard j).filter (fun A : Finset (Finset ℕ) =>
      (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d))).card : ℤ) := by
  classical
  have hG : ∀ e ∈ conflicts c n d, e ⊆ blocks c n := by
    intro e he; unfold conflicts at he; exact (mem_powersetCard.1 (mem_filter.1 he).1).1
  unfold coefficient
  convert ie (blocks c n) (conflicts c n d) hG j using 3
  · exact filter_congr (fun A hA => indep_iff c n d A (mem_powersetCard.1 hA).1)

/-- The admissible families of size `j` exist exactly when the coefficient is positive. -/
theorem coef_pos_iff (c n d j : ℕ) :
    0 < coefficient c n d j ↔ ∃ A ∈ (blocks c n).powersetCard j,
      (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d) := by
  classical
  rw [coef_eq, Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨A, hA⟩; exact ⟨A, (mem_filter.1 hA).1, (mem_filter.1 hA).2⟩
  · rintro ⟨A, h1, h2⟩; exact ⟨A, mem_filter.2 ⟨h1, h2⟩⟩

theorem le_extremum_iff (c n d j : ℕ) :
    j ≤ extremum c n d ↔ ∃ A ∈ (blocks c n).powersetCard j,
      (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d) := by
  classical
  unfold extremum
  constructor
  · intro hj
    have hne : ((blocks c n).powerset.filter fun a : Finset (Finset ℕ) =>
        (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d).Nonempty :=
      ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
    obtain ⟨A0, hA0, hsup⟩ := exists_mem_eq_sup _ hne card
    rw [hsup] at hj
    obtain ⟨A, hAA0, hAc⟩ := exists_subset_card_eq hj
    have h0 := mem_filter.1 hA0
    refine ⟨A, mem_powersetCard.2 ⟨hAA0.trans (mem_powerset.1 h0.1), hAc⟩, ?_⟩
    exact h0.2.mono (by simpa using hAA0)
  · rintro ⟨A, hA, hP⟩
    have := le_sup (f := card) (s := (blocks c n).powerset.filter fun a : Finset (Finset ℕ) =>
        (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d)
      (mem_filter.2 ⟨mem_powerset.2 (mem_powersetCard.1 hA).1, hP⟩)
    rw [(mem_powersetCard.1 hA).2] at this
    convert this

theorem part1 (c n d : ℕ) : extremum c n d =
    ((Finset.Icc 1 (blocks c n).card).filter fun j => 0 < coefficient c n d j).card := by
  have : ((Finset.Icc 1 (blocks c n).card).filter fun j => 0 < coefficient c n d j) =
      Finset.Icc 1 (extremum c n d) := by
    ext j
    simp only [mem_filter, mem_Icc, coef_pos_iff, ← le_extremum_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      obtain ⟨A, hA, -⟩ := (le_extremum_iff c n d j).1 h3
      have := card_le_card (mem_powersetCard.1 hA).1
      rw [(mem_powersetCard.1 hA).2] at this; exact this
  rw [this, Nat.card_Icc]; omega

theorem mono {c n d d' j : ℕ} (h : d ≤ d') :
    (∃ A ∈ (blocks c n).powersetCard j, (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d)) →
    ∃ A ∈ (blocks c n).powersetCard j, (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d') := by
  rintro ⟨A, hA, hP⟩
  exact ⟨A, hA, hP.mono' (fun s t hst => hst.trans h)⟩

theorem cap {p n d j : ℕ} (h : p ≤ d) :
    (∃ A ∈ (blocks p n).powersetCard j, (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ d)) →
    ∃ A ∈ (blocks p n).powersetCard j, (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ p) := by
  rintro ⟨A, hA, -⟩
  refine ⟨A, hA, fun s hs t _ _ => ?_⟩
  have := card_le_card (inter_subset_left (s₁ := s) (s₂ := t))
  rw [block_card ((mem_powersetCard.1 hA).1 hs)] at this
  exact this

theorem part2 (n : ℕ) (k : ℝ) (hk : 0 < k) :
    primeCount n < extremum (primeCount n) n ⌊(primeCount n : ℝ) / k⌋₊ ↔
      firstOverlap n ≤ primeCount n ∧ (firstOverlap n : ℝ) * k ≤ (primeCount n : ℝ) := by
  classical
  set p := primeCount n with hp
  set D := ⌊(p : ℝ) / k⌋₊ with hD
  have hfo : ∀ f : ℕ, ((f : ℝ) * k ≤ p ↔ f ≤ D) := by
    intro f
    rw [hD, Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg _) hk.le), le_div_iff₀ hk]
  rw [hfo, Nat.lt_iff_add_one_le, le_extremum_iff]
  have fo_def : firstOverlap n = (insert (p + 1) ((Finset.range (p + 1)).filter
      fun d => 0 < coefficient p n d (p + 1))).min' (Finset.insert_nonempty _ _) := by
    unfold firstOverlap; rfl
  constructor
  · intro hQ
    have hQ0 : ∃ A ∈ (blocks p n).powersetCard (p + 1),
        (A : Set (Finset ℕ)).Pairwise (fun s t => (s ∩ t).card ≤ min D p) := by
      rcases le_total D p with h | h
      · rw [min_eq_left h]; exact hQ
      · rw [min_eq_right h]; exact cap h hQ
    have hmem : min D p ∈ insert (p + 1) ((Finset.range (p + 1)).filter
        fun d => 0 < coefficient p n d (p + 1)) :=
      mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 (by omega), (coef_pos_iff _ _ _ _).2 hQ0⟩)
    have := min'_le _ _ hmem
    rw [← fo_def] at this
    exact ⟨this.trans (min_le_right _ _), this.trans (min_le_left _ _)⟩
  · rintro ⟨h1, h2⟩
    have hmem := min'_mem (insert (p + 1) ((Finset.range (p + 1)).filter
        fun d => 0 < coefficient p n d (p + 1))) (Finset.insert_nonempty _ _)
    rw [← fo_def] at hmem
    rcases mem_insert.1 hmem with h | h
    · rw [h] at h1; omega
    · exact mono h2 ((coef_pos_iff _ _ _ _).1 (mem_filter.1 h).2)

end MO221963Proof

theorem OMA.solution : type_of% @OMA.S_mo_221963.main :=
  ⟨MO221963Proof.part1, MO221963Proof.part2⟩
