import OMAStatements.S_mo_32329

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_32329.main := by
  classical
  intro S
  let e := S.orderEmbOfFin rfl
  have mem (i : Fin S.card) : e i ∈ S := S.orderEmbOfFin_mem rfl i
  change Even S.card ↔ _
  rw [Nat.even_iff]
  constructor
  · intro even
    let A := S.filter fun x => ∃ i : Fin S.card, e i = x ∧ i.val % 2 = 0
    have left (i : Fin S.card) : e i ∈ A ↔ i.val % 2 = 0 := by
      simp [A,mem,e.injective.eq_iff]
    have right (i : Fin S.card) : e i ∈ S \ A ↔ i.val % 2 ≠ 0 := by
      rw [mem_sdiff, left, and_iff_right (mem i)]
    refine ⟨A,S \ A,disjoint_sdiff_self_right, ?_, ?_, ?_, ?_⟩
    · exact union_sdiff_of_subset (filter_subset _ _)
    · intro h
      exact (left _).mpr rfl
    · intro h
      apply (right _).mpr
      simp only
      omega
    · intro i hi
      change e _ ∈ A ↔ e _ ∈ S \ A
      rw [left,right]
      simp only
      omega
  · rintro ⟨A,B,d,u,first,last,adj⟩
    have other (i : Fin S.card) : e i ∈ B ↔ e i ∉ A := by
      have m := mem_union.mp (show e i ∈ A ∪ B by rw [u]; exact mem i)
      exact ⟨fun hb ha => disjoint_left.mp d ha hb, fun na => m.resolve_left na⟩
    have step (i : ℕ) (hi : i < S.card) : e ⟨i,hi⟩ ∈ A ↔ i%2 = 0 := by
      induction i with
      | zero => exact iff_of_true (first hi) rfl
      | succ i ih =>
        have a := (adj i hi).trans (other _)
        have b := (ih (by omega)).symm.trans a
        rw [← not_iff_not, ← b]
        omega
    by_cases h : 0 < S.card
    · have hlast := (other _).mp (last h)
      have := mt (step _ (Nat.sub_lt h Nat.one_pos)).mpr hlast
      omega
    omega
