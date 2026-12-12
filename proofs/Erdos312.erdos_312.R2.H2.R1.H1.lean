import OMAReductions.R_Erdos312_erdos_312_R2_H2_R1

/-! Merge equal denominators on a shrinking set of indices. -/

open Finset

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R2_H2_R1.H1 := by
  intro D n a T ha
  induction T using Finset.strongInductionOn generalizing a with
  | _ T ih =>
    by_cases red : ∀ i ∈ T, ∀ p : ℕ, 1 < p → p ∣ a i →
        (T.filter fun j => a j = a i).card < p
    · let e : Fin T.card → Fin n := fun i => (T.equivFin.symm i).val
      have inj : Function.Injective e :=
        fun _ _ h => T.equivFin.symm.injective (Subtype.ext h)
      have mem (i) : e i ∈ T := (T.equivFin.symm i).property
      have all : univ.image e = T := by
        ext i
        constructor
        · rintro hi
          obtain ⟨j, _, rfl⟩ := mem_image.mp hi
          exact mem j
        · intro hi
          exact mem_image.mpr ⟨T.equivFin ⟨i, hi⟩, mem_univ _, by simp [e]⟩
      refine ⟨T.card, fun i => a (e i), fun i => ha _ (mem i), ?_, ?_, ?_⟩
      · intro i p hp hd
        apply lt_of_le_of_lt _ (red _ (mem i) p hp hd)
        rw [← card_image_of_injective _ inj]
        apply card_le_card
        intro k hk
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
        exact mem_filter.mpr ⟨mem j, (mem_filter.mp hj).2⟩
      · exact (sum_image (f := fun j => (a j : ℚ)⁻¹) (s := univ) inj.injOn).symm.trans
          (congrArg (fun S => ∑ j ∈ S, (a j : ℚ)⁻¹) all)
      · intro U
        exact ⟨U.image e, image_subset_iff.mpr (fun j _ => mem j), sum_image inj.injOn⟩
    push Not at red
    obtain ⟨i, hi, p, hp, hd, hc⟩ := red
    obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq hc
    have sub : B ⊆ T := hB.trans (filter_subset _ _)
    obtain ⟨k, hk⟩ := card_pos.mp (show 0 < B.card by omega)
    let R := T \ B
    let S := insert k R
    let c : Fin n → ℕ := fun j => if j = k then a i / p else a j
    have kn : k ∉ R := fun h => (mem_sdiff.mp h).2 hk
    have st : S ⊆ T := insert_subset (sub hk) sdiff_subset
    have strict : S ⊂ T := by
      refine ⟨st, fun rev => ?_⟩
      have hle := card_le_card rev
      unfold S R at hle
      rw [card_insert_of_notMem kn, card_sdiff_of_subset sub] at hle
      have := card_le_card sub
      omega
    have pos := (ha i hi).1
    have pq : 0 < a i / p := Nat.div_pos (Nat.le_of_dvd pos hd) (by omega)
    have good (j) (hj : j ∈ S) : 0 < c j ∧ c j < D := by
      unfold c
      split
      · exact ⟨pq, lt_of_le_of_lt (Nat.div_le_self _ _) (ha i hi).2⟩
      · exact ha j (st hj)
    have block : (∑ j ∈ B, (a j : ℚ)⁻¹) = (c k : ℚ)⁻¹ := by
      calc
        _ = ∑ _j ∈ B, (a i : ℚ)⁻¹ := sum_congr rfl fun j hj => by
          rw [(mem_filter.mp (hB hj)).2]
        _ = _ := by
          simp only [sum_const, hcard, nsmul_eq_mul, c, if_pos rfl]
          have he : (a i : ℚ) = (↑(a i / p) : ℚ) * p := by
            exact_mod_cast (Nat.div_mul_cancel hd).symm
          rw [he, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have same (W : Finset (Fin n)) (hw : k ∉ W) :
        (∑ j ∈ W, (a j : ℚ)⁻¹) = ∑ j ∈ W, (c j : ℚ)⁻¹ := by
      apply sum_congr rfl
      intro j hj
      simp [c, show j ≠ k from fun h => hw (h ▸ hj)]
    obtain ⟨r, b, hb, hr, ht, lift⟩ := ih S strict c good
    refine ⟨r, b, hb, hr, ht.trans ?_, ?_⟩
    · unfold S
      rw [sum_insert kn, ← block, ← same R kn, add_comm]
      exact sum_sdiff sub
    intro U
    obtain ⟨W, hw, eq⟩ := lift U
    rw [← eq]
    by_cases h : k ∈ W
    · have rest : W.erase k ⊆ R := by
        intro j hj
        exact (mem_insert.mp (hw (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
      have dis : Disjoint B (W.erase k) :=
        disjoint_left.mpr fun _ hj hl => (mem_sdiff.mp (rest hl)).2 hj
      refine ⟨B ∪ W.erase k, union_subset sub (rest.trans sdiff_subset), ?_⟩
      rw [sum_union dis, block, same _ (notMem_erase _ _), add_sum_erase W (fun j => (c j : ℚ)⁻¹) h]
    · exact ⟨W, hw.trans st, same W h⟩
