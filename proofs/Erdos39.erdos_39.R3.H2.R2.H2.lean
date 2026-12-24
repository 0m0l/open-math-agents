import OMAReductions.R_Erdos39_erdos_39_R3_H2_R2

-- Credit: @Cameron-Lyons
-- The maximal extension argument is suggested by @NotAnonymous33 in
-- reductions/Erdos39.erdos_39.R3.H2.R2.lean for https://www.erdosproblems.com/39.
-- We retain a covering certificate at every level, before counting.

open Finset
open scoped Classical

private def separated {V : Type} (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, R x y → x = y

private theorem extend_cover {V : Type} (R : V → V → Prop)
    (refl : ∀ x, R x x) (symm : ∀ x y, R x y → R y x)
    {S U : Finset V} (sub : S ⊆ U) (sep : separated R S) :
    ∃ T : Finset V, S ⊆ T ∧ T ⊆ U ∧ separated R T ∧
      ∀ x ∈ U, ∃ y ∈ T, R x y := by
  let D := U.powerset.filter fun T => S ⊆ T ∧ separated R T
  have init : S ∈ D := mem_filter.mpr ⟨mem_powerset.mpr sub, Subset.rfl, sep⟩
  obtain ⟨T, ht, best⟩ := D.exists_max_image card ⟨S, init⟩
  obtain ⟨htu, hst, good⟩ := mem_filter.mp ht
  have incl := mem_powerset.mp htu
  refine ⟨T, hst, incl, good, ?_⟩
  intro x hx
  by_contra! h
  have fresh : x ∉ T := fun ht' => h x ht' (refl x)
  have plus : insert x T ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx incl),
      hst.trans (subset_insert _ _), ?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · rfl
    · exact (h b hb' hab).elim
    · exact (h a ha' (symm _ _ hab)).elim
    · exact good a ha' b hb' hab
  have hsize := best _ plus
  rw [card_insert_of_notMem fresh] at hsize
  omega

private theorem prefix_cover {V : Type} (U : ℕ → Finset V)
    (R : V → V → Prop) (mono : Monotone U)
    (refl : ∀ x, R x x) (symm : ∀ x y, R x y → R y x) (M : ℕ) :
    ∃ S : Finset V, S ⊆ U M ∧ separated R S ∧
      ∀ n ≤ M, ∀ x ∈ U n, ∃ y ∈ S ∩ U n, R x y := by
  induction M with
  | zero =>
    obtain ⟨S, _, sub, sep, cover⟩ := extend_cover R refl symm
      (empty_subset (U 0)) (by simp [separated])
    refine ⟨S, sub, sep, ?_⟩
    intro n hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    rwa [inter_eq_left.mpr sub]
  | succ M ih =>
    obtain ⟨S, sub, sep, cover⟩ := ih
    obtain ⟨T, incl, top, ok, last⟩ := extend_cover R refl symm
      (sub.trans (mono (Nat.le_succ M))) sep
    refine ⟨T, top, ok, ?_⟩
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | lt
    · rwa [inter_eq_left.mpr top]
    · intro x hx
      obtain ⟨y, hy, hr⟩ := cover n (Nat.le_of_lt_succ lt) x hx
      exact ⟨y, mem_inter.mpr ⟨incl (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩, hr⟩

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3_H2_R2.H2 := by
  intro V U R d M mono refl symm deg
  obtain ⟨S, sub, sep, cover⟩ := prefix_cover U R mono refl symm M
  refine ⟨S, sub, sep, ?_⟩
  intro n hn
  let N := fun y => (U n).filter fun x => R x y
  have inc : U n ⊆ (S ∩ U n).biUnion N := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := cover n hn x hx
    exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hx, hxy⟩⟩
  exact (card_le_card inc).trans (card_biUnion_le_card_mul _ N (d n)
    fun y hy => deg n hn y (mem_inter.mp hy).2)
