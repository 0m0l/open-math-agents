import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1

-- Step Erdos200.erdos_200.R1.H2.R1.H1: hypothesis H1 of reduction Erdos200.erdos_200.R1.H2.R1
-- Credit: @poyih
-- H1 := ∀ a d k : ℕ, 0 < k → 0 < d →     (∀ i < k, (a + i * d).Prime) →     k ≤ a ∧ primorial (k - 1) ∣ d ∧ a.Coprime (primorial (k - 1))

namespace Erdos200Step

/-- The first term of `k` primes in arithmetic progression `a, a + d, …` is at least `k`:
otherwise the term with index `a` is `a * (1 + d)`, which is composite. -/
lemma k_le_first {a d k : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hp : ∀ i < k, (a + i * d).Prime) : k ≤ a := by
  by_contra h
  have ha : a.Prime := by simpa using hp 0 hk
  have hpa : (a + a * d).Prime := hp a (by omega)
  have e : a + a * d = a * (1 + d) := by ring
  rw [e] at hpa
  exact Nat.not_prime_mul ha.one_lt.ne' (by omega) hpa

/-- Every prime `p < k` divides the common difference: otherwise one of the first `p` terms is
divisible by `p`, hence equal to `p`, although every term is at least `a ≥ k > p`. -/
lemma dvd_diff {a d k p : ℕ} (hka : k ≤ a) (hp : ∀ i < k, (a + i * d).Prime)
    (pp : p.Prime) (hpk : p < k) : p ∣ d := by
  by_contra hnd
  haveI : Fact p.Prime := ⟨pp⟩
  haveI : NeZero p := ⟨pp.ne_zero⟩
  have hdu : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff d p).mp h)
  obtain ⟨i, hip, hdiv⟩ : ∃ i, i < p ∧ p ∣ a + i * d := by
    refine ⟨((-(a : ZMod p)) * (d : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc,
      inv_mul_cancel₀ hdu, mul_one]
    ring
  have hq := hp i (by omega)
  have heq := (Nat.prime_dvd_prime_iff_eq pp hq).mp hdiv
  have hge : a ≤ a + i * d := Nat.le_add_right _ _
  omega

end Erdos200Step

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1_H2_R1.H1 := by
  intro a d k hk hd hp
  have hka : k ≤ a := Erdos200Step.k_le_first hk hd hp
  have ha : a.Prime := by simpa using hp 0 hk
  refine ⟨hka, ?_, ?_⟩
  · unfold primorial
    refine Finset.prod_primes_dvd d (fun q hq => (Finset.mem_filter.mp hq).2.prime) ?_
    intro q hq
    obtain ⟨hr, pq⟩ := Finset.mem_filter.mp hq
    have hqk : q < k := by
      have := Finset.mem_range.mp hr
      omega
    exact Erdos200Step.dvd_diff hka hp pq hqk
  · unfold primorial
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro q hq
    obtain ⟨hr, pq⟩ := Finset.mem_filter.mp hq
    have hqk : q < k := by
      have := Finset.mem_range.mp hr
      omega
    exact (Nat.coprime_primes ha pq).mpr (by omega)
