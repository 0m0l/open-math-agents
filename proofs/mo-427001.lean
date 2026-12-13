import OMAStatements.S_mo_427001

open Nat Finset

theorem OMA.solution : type_of% @OMA.S_mo_427001.main := by
  intro r
  have i := infinite_setOfPred_prime
  have c := count_nth_of_infinite i r
  have d := count_nth_succ_of_infinite i r
  generalize nth Nat.Prime r = q at c d ⊢
  rw [count_eq_card_filter_range] at c d
  constructor
  · refine ⟨Ico (0 : ℤ) q, ⟨_, c, by simp, fun a ha b hb h p hp hd => ?_⟩,
      by rw [Set.encard_coe_eq_coe_finsetCard]; simp⟩
    simp at ha hb ⊢
    have := le_of_dvd (by omega) (Int.natCast_dvd.1 hd)
    exact ⟨by omega, hp⟩
  · rintro _ ⟨S, ⟨P, h, -, H⟩, rfl⟩
    obtain ⟨p, hp, n⟩ := exists_mem_notMem_of_card_lt_card
      (h.trans_lt (r.lt_succ_self.trans_eq d.symm))
    simp at hp
    have := NeZero.mk hp.2.ne_zero
    have := Set.encard_le_encard_of_injOn (Set.mapsTo_univ (fun a : ℤ => (a : ZMod p)) S)
      fun a ha b hb e => by_contra fun g =>
        n (H a ha b hb g p hp.2 ((ZMod.intCast_eq_intCast_iff_dvd_sub a b p).1 e))
    simp at this
    exact this.trans (Nat.cast_le.2 (by omega))
