import OMAReductions.R_oeis_a368133_R1_H1_R1

-- Credit: @para1lel. Uses the merged prime-pair persistence theorem.
open OMA.S_oeis_a368133 Sycamore368133

theorem OMA.solution : OMA.R_oeis_a368133_R1_H1_R1.H2 := by
  classical
  intro a ha p n e hp hl hm hg
  let S := (Finset.range (n+2)).biUnion (fun i => (a i).primeFactors) \ (a (n+2)).primeFactors
  have hmem : p ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
    ⟨n+1, Finset.mem_range.mpr (by omega), Nat.mem_primeFactors.mpr ⟨hp,hl,(term_pos ha _).ne'⟩⟩,
    fun h => hm (Nat.mem_primeFactors.mp h).2.1⟩
  have hs : S.Nonempty := ⟨p,hmem⟩
  have hd := (ha.2.2.2 n).1.2.2
  change (if S.Nonempty then ∏ q ∈ S, q else _) ∣ a (n+3) at hd
  rw [if_pos hs] at hd
  have only (q : ℕ) (hq : q ∈ S) : q = p := by
    obtain ⟨hf,hmf⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨i,hi,hfact⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨hprime,hi',_⟩ := Nat.mem_primeFactors.mp hfact
    have hleft : q ∣ a (n+1) := by
      have hil := Finset.mem_range.mp hi
      by_cases last : i = n+1
      · simpa only [last] using hi'
      cases n with
      | zero =>
        have hzero : i = 0 := by omega
        have hunit : q ∣ 1 := by simpa only [hzero,ha.1] using hi'
        exact (hprime.ne_one (Nat.dvd_one.mp hunit)).elim
      | succ k =>
        exact (prime_in_pairs ha hprime (n := k) (by omega) hi').resolve_right
          (fun h => hmf (Nat.mem_primeFactors.mpr ⟨hprime,h,(term_pos ha _).ne'⟩))
    have hpow := Nat.dvd_gcd hleft ((Finset.dvd_prod_of_mem id hq).trans hd)
    rw [hg] at hpow
    exact (Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hpow)
  have heq := Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem,only⟩
  change (if S.Nonempty then ∏ q ∈ S, q else _) = p
  simp [heq]
