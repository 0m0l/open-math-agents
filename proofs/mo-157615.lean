import OMAStatements.S_mo_157615

namespace OMA.P_mo_157615

open OMA.S_mo_157615 Finset
open scoped BigOperators

/-! Crux. Partition the admissible words by their head. Inverse descents
are precedence constraints on neighboring values. Removing the head
preserves the constraints on the remaining values and removes exactly
one inversion for each smaller value that remains. -/

private lemma mem_orderings {n : ℕ} {s : Finset (Fin n)} {w : List (Fin n)} :
    w ∈ orderings s ↔ w.Nodup ∧ w.toFinset = s := by
  rw [orderings, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr s.nodup_toList, ?_⟩
    ext a
    simpa only [List.mem_toFinset, Finset.mem_toList] using h.mem_iff
  · rintro ⟨hn,hs⟩
    exact List.perm_ext_iff_of_nodup hn s.nodup_toList |>.mpr
      (fun a => by rw [← List.mem_toFinset, hs, Finset.mem_toList])

private def prepend {n : ℕ} (a : Fin n) : List (Fin n) ↪ List (Fin n) :=
  ⟨List.cons a, fun _ _ h => (List.cons.inj h).2⟩

private lemma head_partition {n : ℕ} (s : Finset (Fin n)) (hs : s ≠ ∅) :
    orderings s =
      s.biUnion (fun a => (orderings (s.erase a)).map (prepend a)) := by
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · intro hw
    obtain ⟨hn,heq⟩ := mem_orderings.mp hw
    cases w with
    | nil => exact False.elim (hs (by simpa using heq.symm))
    | cons a w =>
      obtain ⟨ha',hn'⟩ := List.nodup_cons.mp hn
      rw [List.toFinset_cons] at heq
      have ha : a ∈ s := heq ▸ Finset.mem_insert_self a w.toFinset
      refine ⟨a,ha,w,mem_orderings.mpr ⟨hn',?_⟩,rfl⟩
      rw [← heq, Finset.erase_insert (by simpa using ha')]
  · rintro ⟨a,ha,w',hw',rfl⟩
    obtain ⟨hn,heq⟩ := mem_orderings.mp hw'
    apply mem_orderings.mpr
    refine ⟨List.nodup_cons.mpr ⟨?_,hn⟩, ?_⟩
    · simpa only [← List.mem_toFinset, heq] using Finset.notMem_erase a s
    · change (a :: w').toFinset = s
      rw [List.toFinset_cons, heq, Finset.insert_erase ha]

private lemma pairwise_precedes_iff {n : ℕ} (r : Fin n → Fin n → Prop)
    (hr : ∀ a, ¬r a a) {w : List (Fin n)} (hn : w.Nodup) :
    w.Pairwise (fun a b => ¬r b a) ↔
      ∀ a ∈ w, ∀ b ∈ w, r a b → w.idxOf a < w.idxOf b := by
  induction w with
  | nil => simp
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.nodup_cons.mp hn
    rw [List.pairwise_cons, ih hw]
    constructor
    · rintro ⟨hhead,htail⟩ a ha b hb hab
      rcases List.mem_cons.mp ha with hax | ha
      · subst a
        rcases List.mem_cons.mp hb with hbx | hb
        · subst b
          exact (hr x hab).elim
        · have hb' : x ≠ b := by intro h; exact hx (h ▸ hb)
          rw [List.idxOf_cons_eq _ rfl, List.idxOf_cons_ne _ hb']
          omega
      · have ha' : x ≠ a := by intro h; exact hx (h ▸ ha)
        rcases List.mem_cons.mp hb with hbx | hb
        · subst b
          exact (hhead a ha hab).elim
        · have hb' : x ≠ b := by intro h; exact hx (h ▸ hb)
          rw [List.idxOf_cons_ne _ ha', List.idxOf_cons_ne _ hb']
          exact Nat.succ_lt_succ (htail a ha b hb hab)
    · intro h
      constructor
      · intro a ha hax
        have ha' : x ≠ a := by intro h'; exact hx (h' ▸ ha)
        have hbad := h a (List.mem_cons_of_mem _ ha) x List.mem_cons_self hax
        rw [List.idxOf_cons_ne _ ha', List.idxOf_cons_eq _ rfl] at hbad
        omega
      · intro a ha b hb hab
        have ha' : x ≠ a := by intro h'; exact hx (h' ▸ ha)
        have hb' : x ≠ b := by intro h'; exact hx (h' ▸ hb)
        have hlt := h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab
        rw [List.idxOf_cons_ne _ ha', List.idxOf_cons_ne _ hb'] at hlt
        exact Nat.lt_of_succ_lt_succ hlt

private lemma inverse_iff {n : ℕ} (down : Bool) {w : List (Fin n)}
    (hn : w.Nodup) (hall : ∀ a : Fin n, a ∈ w) :
    inverseAlternates down w ↔ w.Pairwise (fun a b => ¬before down b a) := by
  rw [pairwise_precedes_iff (before down) (by intro a; unfold before; omega) hn]
  constructor
  · intro hi a ha b hb h
    rcases h with ⟨hab, hd⟩ | ⟨hba, hd⟩
    · simpa only [hd, Bool.false_eq_true, if_false] using hi a b hab
    · simpa only [hd, if_true] using hi b a hba
  · intro h a b hab
    cases hd : directionAt down a.val
    · simpa only [hd, Bool.false_eq_true, if_false] using h a (hall a) b (hall b) (Or.inl ⟨hab,hd⟩)
    · simpa only [hd, if_true] using h b (hall b) a (hall a) (Or.inr ⟨hab,hd⟩)

/-- The polynomial obtained by summing admissible suffixes directly. -/
private noncomputable def suffixSum {n : ℕ} (idown : Bool) (s : Finset (Fin n))
    (down : Bool) (prev : Option (Fin n)) : Polynomial ℕ := by
  classical
  exact ∑ w ∈ orderings s,
    if forward down prev w ∧ w.Pairwise (fun a b => ¬ before idown b a) then
      Polynomial.X ^ inversions w else 0

private lemma suffix_empty {n : ℕ} (idown down : Bool) (prev : Option (Fin n)) :
    suffixSum idown ∅ down prev = 1 := by
  classical
  have he : orderings (∅ : Finset (Fin n)) = {[]} := by
    ext w
    simp only [mem_orderings, Finset.mem_singleton]
    constructor
    · rintro ⟨hn,hs⟩
      cases w with
      | nil => rfl
      | cons a w =>
        have ha : a ∈ (a :: w).toFinset := by simp
        rw [hs] at ha
        exact (Finset.notMem_empty a ha).elim
    · rintro rfl
      simp
  simp [suffixSum, he, forward, inversions]

private lemma recurrence {n : ℕ} (idown : Bool) (s : Finset (Fin n)) (hs : s ≠ ∅)
    (down : Bool) (prev : Option (Fin n)) :
    suffixSum idown s down prev = (by
      classical
      exact ∑ a ∈ s, if headOK down prev a ∧ (∀ b ∈ s.erase a, ¬ before idown b a) then
        Polynomial.X ^ smaller a (s.erase a) *
          suffixSum idown (s.erase a) (nextDirection down prev) (some a)
      else 0) := by
  classical
  let f (a : Fin n) := (orderings (s.erase a)).map (prepend a)
  have hd : (s : Set (Fin n)).PairwiseDisjoint f := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro w hwa hwb
    obtain ⟨u,hu,hu'⟩ := Finset.mem_map.mp hwa
    obtain ⟨v,hv,hv'⟩ := Finset.mem_map.mp hwb
    exact hab (List.cons.inj (hu'.trans hv'.symm)).1
  unfold suffixSum
  rw [head_partition s hs, Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_map]
  by_cases h : headOK down prev a ∧ (∀ b ∈ s.erase a, ¬ before idown b a)
  · rw [if_pos h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    have hset := (mem_orderings.mp hw).2
    have hp : ∀ b ∈ w, ¬ before idown b a := by simpa [← hset] using h.2
    change (if forward down prev (a :: w) ∧ (a :: w).Pairwise
      (fun a b => ¬ before idown b a) then Polynomial.X ^ inversions (a :: w) else 0) = _
    have hiff : (forward down prev (a :: w) ∧ (a :: w).Pairwise (fun a b =>
        ¬ before idown b a)) ↔ forward (nextDirection down prev) (some a) w ∧
        w.Pairwise (fun a b => ¬ before idown b a) := by
      rw [forward, List.pairwise_cons]
      exact ⟨fun h' => ⟨h'.1.2,h'.2.2⟩, fun h' => ⟨⟨h.1,h'.1⟩,⟨hp,h'.2⟩⟩⟩
    rw [if_congr hiff rfl rfl]
    simp only [inversions, hset, pow_add]
    split_ifs <;> simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w hw
    have hset := (mem_orderings.mp hw).2
    change (if forward down prev (a :: w) ∧ (a :: w).Pairwise
      (fun a b => ¬ before idown b a) then Polynomial.X ^ inversions (a :: w) else 0) = 0
    apply if_neg
    intro ⟨hf, hp⟩
    refine h ⟨hf.1, ?_⟩
    simpa [← hset] using (List.pairwise_cons.mp hp).1

private lemma suffix_eq_table {n : ℕ} (idown : Bool) (fuel : ℕ)
    (s : Finset (Fin n)) (hs : s.card ≤ fuel) (down : Bool) (prev : Option (Fin n)) :
    suffixSum idown s down prev = table idown fuel s down prev := by
  induction fuel generalizing s down prev with
  | zero =>
    have h : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst s
    simp [table, suffix_empty]
  | succ k ih =>
    by_cases h : s = ∅
    · subst s
      simp [table, suffix_empty]
    · rw [recurrence idown s h, table]
      rw [if_neg h]
      apply Finset.sum_congr rfl
      intro a ha
      have hk : (s.erase a).card ≤ k := by
        rw [Finset.card_erase_of_mem ha]
        omega
      rw [ih _ hk]

end OMA.P_mo_157615

theorem OMA.solution : type_of% @OMA.S_mo_157615.main := by
  classical
  intro n down idown
  have h := OMA.P_mo_157615.suffix_eq_table idown n (Finset.univ : Finset (Fin n))
    (by simp) down none
  rw [← h]
  unfold OMA.S_mo_157615.inversionEnumerator OMA.P_mo_157615.suffixSum
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hn,hs⟩ := OMA.P_mo_157615.mem_orderings.mp hw
  have hall (a : Fin n) : a ∈ w := by
    rw [← List.mem_toFinset, hs]
    exact Finset.mem_univ _
  have hi := OMA.P_mo_157615.inverse_iff idown hn hall
  exact if_congr (and_congr_right fun _ => hi) rfl rfl
