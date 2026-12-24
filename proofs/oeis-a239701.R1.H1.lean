import OMAReductions.R_oeis_a239701_R1

open OMA.S_oeis_a239701

-- Count distinct-part partitions by the largest allowed part.
namespace StrictCount

private def forget (n : ℕ) : Nat.Partition n ↪ Multiset ℕ :=
  ⟨Nat.Partition.parts, fun _ _ e => Nat.Partition.ext e⟩

private def addPart (d : ℕ) : Multiset ℕ ↪ Multiset ℕ :=
  ⟨fun s => d ::ₘ s, fun _ _ e => (Multiset.cons_inj_right d).mp e⟩

private noncomputable def bags (k n : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact ((Nat.Partition.distincts n).map (forget n)).filter (fun s => ∀ x ∈ s, x ≤ k)

private theorem memBags (s : Multiset ℕ) (k n : ℕ) :
    s ∈ bags k n ↔ s.Nodup ∧ s.sum = n ∧ ∀ x ∈ s, 0 < x ∧ x ≤ k := by
  classical
  rw [bags, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hb⟩
    exact ⟨(Finset.mem_filter.mp hp).2, p.parts_sum, fun x hx => ⟨p.parts_pos hx, hb x hx⟩⟩
  · rintro ⟨hd, hs, hb⟩
    let p : Nat.Partition n := ⟨s, fun {x} hx => (hb x hx).1, hs⟩
    exact ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩, fun x hx => (hb x hx).2⟩

private def count : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => count k n + if k+1 ≤ n then count k (n-(k+1)) else 0

private theorem cardBags (k n : ℕ) : (bags k n).card = count k n := by
  induction k generalizing n with
  | zero =>
    have he : bags 0 n = if n = 0 then {0} else ∅ := by
      ext s
      rw [memBags]
      constructor
      · rintro ⟨_,hs,hb⟩
        have eq : s = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
          have := hb x hx
          omega
        subst s
        simp at hs
        simp [← hs]
      · split
        · simp only [Finset.mem_singleton]
          rintro rfl
          simp_all
        · simp
    rw [he, count]
    split <;> simp
  | succ k ih =>
    by_cases h : k+1 ≤ n
    · have splitBags : bags (k+1) n =
          bags k n ∪ (bags k (n-(k+1))).map (addPart (k+1)) := by
        ext s
        rw [memBags, Finset.mem_union, memBags, Finset.mem_map]
        constructor
        · rintro ⟨hd, hs, hb⟩
          by_cases hm : k+1 ∈ s
          · right
            obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hm
            obtain ⟨hn, ht⟩ := Multiset.nodup_cons.mp hd
            rw [Multiset.sum_cons] at hs
            refine ⟨t, (memBags _ _ _).mpr ⟨ht, by omega, ?_⟩, rfl⟩
            intro x hx
            have ne : x ≠ k+1 := by rintro rfl; exact hn hx
            have hx' := hb x (Multiset.mem_cons.mpr (.inr hx))
            omega
          · left
            refine ⟨hd,hs,?_⟩
            intro x hx
            have ne : x ≠ k+1 := by rintro rfl; exact hm hx
            have := hb x hx
            omega
        · rintro (⟨hd, hs, hb⟩ | ⟨t,ht,rfl⟩)
          · exact ⟨hd,hs,fun x hx => ⟨(hb x hx).1, Nat.le_succ_of_le (hb x hx).2⟩⟩
          · obtain ⟨hd, hs, hb⟩ := (memBags _ _ _).mp ht
            change ((k+1) ::ₘ t).Nodup ∧ ((k+1) ::ₘ t).sum = n ∧ ∀ x ∈ (k+1) ::ₘ t, 0 < x ∧ x ≤ k+1
            rw [Multiset.nodup_cons, Multiset.sum_cons]
            refine ⟨⟨?_,hd⟩, by omega, ?_⟩
            · intro hm
              have := hb _ hm
              omega
            · intro x hx
              rcases Multiset.mem_cons.mp hx with rfl | hx
              · omega
              · have := hb x hx
                omega
      have dis : Disjoint (bags k n) ((bags k (n-(k+1))).map (addPart (k+1))) := by
        rw [Finset.disjoint_left]
        intro s hs ht
        obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp ht
        have bad := ((memBags _ _ _).mp hs).2.2 (k+1) (Multiset.mem_cons_self _ _)
        omega
      rw [splitBags, Finset.card_union_of_disjoint dis, Finset.card_map, ih, ih, count, if_pos h]
    · have he : bags (k+1) n = bags k n := by
        ext s
        rw [memBags, memBags]
        constructor
        · rintro ⟨hd, hs, hb⟩
          refine ⟨hd,hs,fun x hx => ⟨(hb x hx).1,?_⟩⟩
          have := Multiset.le_sum_of_mem hx
          omega
        · rintro ⟨hd, hs, hb⟩
          exact ⟨hd,hs,fun x hx => ⟨(hb x hx).1,Nat.le_succ_of_le (hb x hx).2⟩⟩
      rw [he, ih, count, if_neg h, Nat.add_zero]

private theorem number (n : ℕ) : strictPartitionNumber n = count n n := by
  classical
  have he : bags n n = (Nat.Partition.distincts n).map (forget n) := by
    rw [bags, Finset.filter_eq_self]
    intro s hs x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hs
    exact Nat.Partition.le_of_mem_parts (p := p) hx
  rw [← cardBags, he, Finset.card_map]
  rfl

set_option maxRecDepth 4096 in
private theorem table (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 25) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Nat.Prime (strictPartitionNumber n + k) := by
  rw [number]
  interval_cases n
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩

end StrictCount

theorem OMA.solution : OMA.R_oeis_a239701_R1.H1 := by
  exact StrictCount.table
