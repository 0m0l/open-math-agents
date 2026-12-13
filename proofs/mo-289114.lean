import OMAStatements.S_mo_289114

open Finset

private theorem sum_incidence_card (n : ℕ) (S : Finset (Finset (Fin n))) :
    (∑ i : Fin n, (S.filter fun t => i ∈ t).card) = ∑ t ∈ S, t.card := by
  have hfilter (t : Finset (Fin n)) : (univ.filter fun i => i ∈ t) = t := by
    ext i
    simp
  simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow, hfilter] using
    (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := univ) (fun (t : Finset (Fin n)) (i : Fin n) => i ∈ t)).symm

theorem OMA.solution : type_of% @OMA.S_mo_289114.main := by
  intro q T hT
  constructor
  · rintro ⟨C, hCT, hC⟩
    have hcard : 3 * q = C.card * 3 := by
      calc
        3 * q = ∑ i : Fin (3 * q), (C.filter fun t => i ∈ t).card := by simp [hC]
        _ = ∑ t ∈ C, t.card := sum_incidence_card _ _
        _ = C.card * 3 := by
          calc
            _ = ∑ _t ∈ C, (3 : ℕ) := sum_congr rfl fun t ht => hT t (hCT ht)
            _ = _ := by simp
    refine ⟨C, hCT.trans subset_union_left, by omega, fun _ => 1, ?_⟩
    intro i
    rw [← sum_filter]
    simpa using congrArg (fun m : ℕ => (m : ℤ)) (hC i)
  · rintro ⟨S, hSG, hSq, a, ha⟩
    have hgenerator (t : Finset (Fin (3 * q))) (ht : t ∈ S) : t ∈ T ∨ t.card = 1 := by
      rcases mem_union.mp (hSG ht) with htT | htSingleton
      · exact Or.inl htT
      · obtain ⟨i, _, rfl⟩ := mem_image.mp htSingleton
        exact Or.inr (card_singleton i)
    have hsize (t : Finset (Fin (3 * q))) (ht : t ∈ S) : t.card ≤ 3 := by
      rcases hgenerator t ht with htT | ht1
      · exact (hT t htT).le
      · simp [ht1]
    have hcover (i : Fin (3 * q)) : 1 ≤ (S.filter fun t => i ∈ t).card := by
      rw [one_le_card]
      by_contra h
      have hzero : (∑ t ∈ S, if i ∈ t then a t else 0) = 0 := by
        apply sum_eq_zero
        intro t ht
        exact if_neg fun hi => h ⟨t, mem_filter.mpr ⟨ht, hi⟩⟩
      exact zero_ne_one (hzero.symm.trans (ha i))
    -- Count incidences first by coordinate and then by selected set.
    have hlower : (∑ _i : Fin (3 * q), (1 : ℕ)) ≤
        ∑ i : Fin (3 * q), (S.filter fun t => i ∈ t).card :=
      sum_le_sum fun i _ => hcover i
    have hupper : (∑ t ∈ S, t.card) ≤ ∑ _t ∈ S, (3 : ℕ) :=
      sum_le_sum hsize
    have hbudget : (∑ _t ∈ S, (3 : ℕ)) ≤ ∑ _i : Fin (3 * q), (1 : ℕ) := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right 3 hSq
    have hcount := sum_incidence_card (3 * q) S
    have hcoordinates := le_antisymm hlower (hcount.le.trans (hupper.trans hbudget))
    have hsets := le_antisymm hupper (hbudget.trans (hlower.trans hcount.le))
    refine ⟨S, ?_, ?_⟩
    · intro t ht
      have ht3 := (sum_eq_sum_iff_of_le hsize).mp hsets t ht
      rcases hgenerator t ht with htT | ht1
      · exact htT
      · omega
    · intro i
      exact ((sum_eq_sum_iff_of_le fun j _ => hcover j).mp hcoordinates i (mem_univ i)).symm
