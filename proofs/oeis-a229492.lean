import OMAStatements.S_oeis_a229492

open OMA.S_oeis_a229492

-- E: away from 4 the odd-prime and all-prime fibers agree; the encard identities follow by removing 4.
theorem OMA.solution : type_of% @OMA.S_oeis_a229492.main := by
  have E n : fiber true n \ {4} = fiber false n \ {4} := Set.ext fun N => and_congr_left fun h => and_congr_right fun _ => and_congr_right fun _ => by
    congr! 2; ext; simp [reps] at h ⊢; intro _ _ hp hq; have := hp.eq_two_or_odd; have := hq.eq_two_or_odd; omega
  have h5 : {2, 4} ⊆ fiber true 0 := by simp [Set.insert_subset_iff, fiber]; decide
  refine ⟨⟨fun g => ?_, fun h N h2 he => ?_⟩, ?_, ?_, fun n hn => ?_⟩
  · rw [← h5.antisymm fun N ⟨a, b, c⟩ => ?_, Set.encard_pair (by decide)]
    by_contra h
    simp at h
    have c := ((E 0).subset ⟨⟨a, b, c⟩, h.2⟩).1.2.2
    obtain ⟨p, q, hp, hq, rfl⟩ := g N (by omega) b
    simp [reps] at c
    rcases le_total p q with h | h
    exacts [c (x := p) (by omega) (by omega) hp (by simpa), c (x := q) (by omega) (by omega) hq (by simpa)]
  · by_cases h4 : N = 4
    · exact ⟨2, 2, by norm_num [h4]⟩
    obtain ⟨p, hp⟩ := Finset.card_ne_zero.1 fun c => by
      have := ((Set.toFinite _).eq_of_subset_of_encard_le h5 (by rw [h, Set.encard_pair (by decide)])).superset ⟨by omega, he, c⟩
      simp at this; omega
    simp [reps] at hp
    exact ⟨p, N - p, hp.2.2.1, hp.2.2.2.1, by omega⟩
  · rw [← Set.encard_sdiff_singleton_add_one (h5 (.inr rfl)), E, Set.sdiff_singleton_eq_self (by rintro ⟨-, -, ⟨⟩⟩)]
  · rw [← Set.encard_sdiff_singleton_add_one (show 4 ∈ fiber false 1 from ⟨by decide, rfl, rfl⟩), ← E, Set.sdiff_singleton_eq_self (by rintro ⟨-, -, ⟨⟩⟩)]
  · rw [← Set.sdiff_singleton_eq_self (?_ : 4 ∉ fiber true n), E, Set.sdiff_singleton_eq_self] <;> rintro ⟨-, -, rfl⟩ <;> revert hn <;> decide
