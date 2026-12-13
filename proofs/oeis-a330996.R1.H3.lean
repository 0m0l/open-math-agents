import OMAReductions.R_oeis_a330996_R1

namespace PartitionValues

open OMA.S_oeis_a330996

private def Good (distinct : Bool) (k : ℕ) (s : Multiset ℕ) : Prop :=
  (∀ i ∈ s, i ≤ k) ∧ (distinct = true → s.Nodup)

private noncomputable def bounded (b : Bool) (k n : ℕ) : Finset (Nat.Partition n) := by
  classical exact Finset.univ.filter (fun u => Good b k u.parts)

private noncomputable def count (b : Bool) (k n : ℕ) := (bounded b k n).card

private theorem mem_bounded {b : Bool} {k n : ℕ} (u : Nat.Partition n) :
    u ∈ bounded b k n ↔ Good b k u.parts := by classical simp [bounded]

private theorem good_cons (b : Bool) (k : ℕ) (s : Multiset ℕ) :
    Good b (k+1) ((k+1) ::ₘ s) ↔ Good b (if b then k else k+1) s := by
  cases b
  · simp [Good]
  · simp only [Good, if_true, true_implies, Multiset.nodup_cons]
    constructor
    · rintro ⟨bound,hn,hd⟩
      refine ⟨fun i hi => ?_, hd⟩
      have hi' := bound i (Multiset.mem_cons_of_mem hi)
      have ne : i ≠ k+1 := fun e => hn (e ▸ hi)
      omega
    · rintro ⟨bound,hd⟩
      refine ⟨fun i hi => ?_, fun h => ?_, hd⟩
      · rcases Multiset.mem_cons.mp hi with rfl | h
        · rfl
        · have := bound i h
          omega
      · have := bound _ h
        omega

private theorem restricted_step (b : Bool) (k n : ℕ) :
    count b (k+1) n = count b k n +
      if k+1 ≤ n then count b (if b then k else k+1) (n-(k+1)) else 0 := by
  classical
  let S := bounded b (k+1) n
  have withoutPart : S.filter (fun u => k+1 ∉ u.parts) = bounded b k n := by
    ext u
    simp only [S, Finset.mem_filter, mem_bounded, Good]
    constructor
    · rintro ⟨⟨bound,nd⟩,h⟩
      refine ⟨fun i hi => ?_,nd⟩
      have := bound i hi
      have ne : i ≠ k+1 := fun e => h (e ▸ hi)
      omega
    · rintro ⟨bound,nd⟩
      exact ⟨⟨fun i hi => Nat.le_succ_of_le (bound i hi),nd⟩,fun h => by have := bound _ h; omega⟩
  have includePart : (S.filter (fun u => k+1 ∈ u.parts)).card =
      if k+1 ≤ n then count b (if b then k else k+1) (n-(k+1)) else 0 := by
    by_cases hle : k+1 ≤ n
    · rw [if_pos hle]
      let e := Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ k+1) hle
      have spec (u : Nat.Partition n) (hu : k+1 ∈ u.parts) :
          u ∈ S ↔ e ⟨u,hu⟩ ∈ bounded b (if b then k else k+1) (n-(k+1)) := by
        have eq : (k+1) ::ₘ (e ⟨u,hu⟩).parts = u.parts := by
          simpa [e] using Multiset.cons_erase hu
        change u ∈ bounded b (k+1) n ↔ _
        rw [mem_bounded, mem_bounded]
        exact (congrArg (Good b (k+1)) eq).symm.to_iff.trans (good_cons b k _)
      refine Finset.card_bij' (fun u hu => e ⟨u,(Finset.mem_filter.mp hu).2⟩)
        (fun v _ => (e.symm v).val) ?_ ?_ ?_ ?_
      · intro u hu
        exact (spec u _).mp (Finset.mem_filter.mp hu).1
      · intro v hv
        apply Finset.mem_filter.mpr
        refine ⟨(spec _ (e.symm v).property).mpr ?_,(e.symm v).property⟩
        simpa only [e.apply_symm_apply] using hv
      · intro u hu
        exact congrArg Subtype.val (e.symm_apply_apply ⟨u,(Finset.mem_filter.mp hu).2⟩)
      · intro v hv
        exact e.apply_symm_apply v
    · rw [if_neg hle]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hle (Nat.Partition.le_of_mem_parts (Finset.mem_filter.mp hu).2)
  have split := Finset.card_filter_add_card_filter_not (s := S) (fun u : Nat.Partition n => k+1 ∈ u.parts)
  rw [withoutPart, includePart] at split
  change S.card = (bounded b k n).card + _
  omega

private theorem initial (b : Bool) (n : ℕ) : count b 0 n = if n = 0 then 1 else 0 := by
  classical
  cases n with
  | zero =>
    have h : bounded b 0 0 = Finset.univ := by
      ext u
      simp only [mem_bounded, Finset.mem_univ, iff_true]
      simp [Good]
    simp [count,h]
  | succ n =>
    have h : bounded b 0 (n+1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h0 : u.parts = 0 := by
        by_contra h'
        obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero h'
        have := ((mem_bounded u).mp hu).1 x hx
        have := u.parts_pos hx
        omega
      have us := u.parts_sum
      rw [h0, Multiset.sum_zero] at us
      omega
    simp [count,h]

private theorem unrestricted (n : ℕ) (hn : n ≤ 92) :
    count false 92 n = p n ∧ count true 92 n = q n := by
  have bound (u : Nat.Partition n) : ∀ i ∈ u.parts, i ≤ 92 :=
    fun _ hi => (Nat.Partition.le_of_mem_parts hi).trans hn
  have h₁ : bounded false 92 n = Finset.univ := by
    ext u
    simp [mem_bounded, Good]
    exact bound u
  have h₂ : bounded true 92 n = Nat.Partition.distincts n := by
    ext u
    simp [mem_bounded, Good, Nat.Partition.distincts]
    exact fun _ => bound u
  simp [count,p,q,h₁,h₂]

/- The digits are candidate counts in base 2^32. Multiplying by a truncated
geometric series allows repeated copies of a part. Using just the first two
terms proposes counts for distinct parts. The kernel checks the initial row
and every recurrence entry independently of how these candidates were made. -/
private def packed (distinct : Bool) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let step := 2 ^ (32*(k+1))
    let factor := if distinct then 1+step else (step ^ (92/(k+1)+1)-1)/(step-1)
    (packed distinct k * factor) % 2 ^ (32*93)

private def valAt (b : Bool) (k n : ℕ) := (packed b k >>> (32*n)) % 2^32

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem digits_ok : ∀ (b : Bool) (k : Fin 92) (i : Fin 93),
    valAt b (k.val+1) i.val = valAt b k.val i.val +
      if k.val+1 ≤ i.val then valAt b (if b then k.val else k.val+1) (i.val-(k.val+1)) else 0 := by
  decide +kernel

private theorem counts_correct (b : Bool) (k : ℕ) (hk : k ≤ 92) (n : ℕ) (hn : n ≤ 92) :
    count b k n = valAt b k n := by
  induction k generalizing n with
  | zero =>
    rw [initial]
    have check : ∀ i : Fin 93, (if i.val = 0 then 1 else 0) = valAt false 0 i.val := by decide
    exact check ⟨n,by omega⟩
  | succ k ih =>
    induction n using Nat.strong_induction_on with
    | h n prev =>
      have step := digits_ok b ⟨k,by omega⟩ ⟨n,by omega⟩
      change valAt b (k+1) n = valAt b k n + _ at step
      rw [restricted_step, step, ih (by omega) n hn]
      by_cases hle : k+1 ≤ n
      · simp only [if_pos hle, Nat.add_left_cancel_iff]
        cases b
        · exact prev (n-(k+1)) (by omega) (by omega)
        · exact ih (by omega) _ (by omega)
      · simp only [if_neg hle]

private abbrev pv := valAt false 92
private abbrev qv := valAt true 92

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked_comparisons :
    (∀ n : Fin 91, 5 < n.val → pv n.val*qv (n.val+1) ≤ pv (n.val+1)*qv n.val) ∧
    (∀ m : Fin 33, 2 ≤ m.val → m.val ≠ 3 → 12*qv m.val ≤ 11*qv (m.val+1)) ∧
    (11*qv 92 ≤ 12*qv 91) ∧
    qv 0=1 ∧ qv 1=1 ∧ qv 2=1 ∧ qv 3=2 ∧ qv 4=2 ∧ qv 5=3 ∧ qv 6=4 := by
  decide +kernel

end PartitionValues

open PartitionValues OMA.S_oeis_a330996

theorem OMA.solution : OMA.R_oeis_a330996_R1.H3 := by
  have pval (n : ℕ) (h : n ≤ 92) : p n = pv n :=
    (unrestricted n h).1.symm.trans (counts_correct false 92 le_rfl n h)
  have qval (n : ℕ) (h : n ≤ 92) : q n = qv n :=
    (unrestricted n h).2.symm.trans (counts_correct true 92 le_rfl n h)
  obtain ⟨first, second, finalBound, small⟩ := checked_comparisons
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n lo hi
    rw [pval n (by omega), qval (n+1) (by omega), pval (n+1) (by omega), qval n (by omega)]
    exact first ⟨n,hi⟩ lo
  · intro m lo hi ne
    rw [qval m (by omega), qval (m+1) (by omega)]
    exact second ⟨m,by omega⟩ lo ne
  · simpa only [qval 92 (by decide), qval 91 (by decide)] using finalBound
  · simpa only [qval 0 (by decide), qval 1 (by decide), qval 2 (by decide),
      qval 3 (by decide), qval 4 (by decide), qval 5 (by decide), qval 6 (by decide)] using small
