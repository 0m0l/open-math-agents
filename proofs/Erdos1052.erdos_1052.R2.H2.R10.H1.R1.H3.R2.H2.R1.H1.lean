import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R2_H2_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- The statement and descending-shift idea are from @bennybuoy's reduction.
-- https://github.com/lefttosolve2/open-math-agents/pull/101347

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R2_H2_R1.H1 := by
  classical
  intro b u S _ he hu sub hs bal
  have forced (p : ℕ) (pp : p.Prime) (pb : ¬ p ∣ b) (hd : p ∣ u * ∏ t ∈ S, (1+t)) : p ∈ S := by
    rw [bal] at hd
    obtain ⟨q, hq, d⟩ := pp.prime.exists_mem_finset_dvd ((pp.dvd_mul.1 hd).resolve_left
      fun h => pb ((pp.dvd_mul.1 h).elim (·.trans he) id))
    exact (Nat.prime_dvd_prime_iff_eq pp (hs q hq).1).1 d ▸ hq
  ext p
  rw [Finset.mem_filter]
  refine ⟨fun hp => ⟨sub hp, ?_⟩, ?_⟩
  · induction' h : u - p using Nat.strong_induction_on with n ih generalizing p
    obtain ⟨pp, pb⟩ := hs p hp
    rcases pp.dvd_mul.1 (bal ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _ :
      p ∣ u * ∏ t ∈ S, (1+t)) with root | next
    · exact ⟨p, pp.mem_primeFactors root hu.ne', pb, .refl⟩
    obtain ⟨q, hq, hd⟩ := pp.prime.exists_mem_finset_dvd next
    have := (hs q hq).1.eq_two_or_odd
    have := pp.eq_two_or_odd
    have := Finset.mem_Icc.1 (sub hq)
    have := (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd ·)
    obtain ⟨r, hr, rb, path⟩ := ih _ (by omega) q hq rfl
    exact ⟨r, hr, rb, path.tail ⟨pp, pb, add_comm 1 q ▸ hd⟩⟩
  · rintro ⟨-, r, hr, rb, path⟩
    induction path with
    | refl =>
      exact forced r (Nat.prime_of_mem_primeFactors hr) rb
        (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hr) _)
    | tail _ e ih =>
      exact forced _ e.1 e.2.1 (dvd_mul_of_dvd_right
        (e.2.2.trans (add_comm 1 _ ▸ Finset.dvd_prod_of_mem (fun t => 1+t) ih)) _)
