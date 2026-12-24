import OMAStatements.S_oeis_a227285

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a227285.lean#L9-L42 (via LTS Wiki)
-- Each prime q ≤ 11 either divides d or occurs in the progression. Only the first
-- term can be that small, leaving ten possible differences when the start is 11.
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227285.main := by
  refine ⟨⟨by decide, 60858179, fun i hi => by interval_cases i <;> norm_num⟩, ?_⟩
  rintro d ⟨hd, p, hp⟩
  by_contra! hlt
  have h0 : p.Prime := by simpa using hp 0 (by decide)
  have h11 : 11 ≤ p := by
    by_contra! h
    exact Nat.not_prime_of_mul_eq (mul_one_add p d) h0.ne_one (by omega) (hp p h)
  have key : ∀ q, q.Prime ∧ q ≤ 11 → q ∣ d ∨ p = q := fun q ⟨hq, hq'⟩ => by
    have := Fact.mk hq
    by_contra! h
    have : q ∣ p + (-(p : ZMod q) / d).val * d := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : (d : ZMod q) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h.1
      push_cast
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ this, add_neg_cancel]
    have := (Nat.prime_dvd_prime_iff_eq hq (hp _ ((ZMod.val_lt _).trans_le hq'))).1 this
    omega
  have h2 := key 2 (by decide)
  have h3 := key 3 (by decide)
  have h5 := key 5 (by decide)
  have h7 := key 7 (by decide)
  obtain ⟨c,rfl⟩ : 210 ∣ d := by omega
  clear h2 h3 h5 h7
  have := key 11 (by decide)
  obtain rfl : p = 11 := by omega
  have : c < 11 := by omega
  have : 0 < c := by omega
  interval_cases c <;> norm_num [Nat.forall_lt_succ_right] at hp
