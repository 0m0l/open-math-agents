import OMAReductions.R_oeis_a268000_R1

namespace A268000H1

/-- Modulo a prime `q ∣ k` every summand `k / p` with `p ≠ q` vanishes, so the congruence forces
`q` to occur in the sum, and then `k / q ≡ 1 (mod q)`. -/
theorem key (k : ℕ) (hk : 2 ≤ k)
    (hS : (k : ℤ) ∣
      (∑ p ∈ k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)), ((k / p : ℕ) : ℤ)) - 1)
    (q : ℕ) (hq : q ∈ k.primeFactors) :
    q ∈ k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)) ∧ q ∣ k / q - 1 := by
  set T := k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)) with hT
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
  have hother : ∀ p ∈ T, p ≠ q → (q : ℤ) ∣ ((k / p : ℕ) : ℤ) := by
    intro p hp hpq
    have hp' : p ∈ k.primeFactors := (Finset.mem_filter.mp hp).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp'
    have hqdvd : q ∣ p * (k / p) := by
      rw [Nat.mul_div_cancel' hpk]
      exact hqk
    rcases (Nat.Prime.dvd_mul hqp).mp hqdvd with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp h) (Ne.symm hpq)
    · exact Int.natCast_dvd_natCast.mpr h
  have hqS : (q : ℤ) ∣ (∑ p ∈ T, ((k / p : ℕ) : ℤ)) - 1 :=
    (Int.natCast_dvd_natCast.mpr hqk).trans hS
  by_cases hqT : q ∈ T
  · refine ⟨hqT, ?_⟩
    have hsplit : ∑ p ∈ T, ((k / p : ℕ) : ℤ) =
        ((k / q : ℕ) : ℤ) + ∑ p ∈ T.erase q, ((k / p : ℕ) : ℤ) :=
      (Finset.add_sum_erase T (fun p => ((k / p : ℕ) : ℤ)) hqT).symm
    have hrest : (q : ℤ) ∣ ∑ p ∈ T.erase q, ((k / p : ℕ) : ℤ) :=
      Finset.dvd_sum fun p hp => hother p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    have h1 : (q : ℤ) ∣ ((k / q : ℕ) : ℤ) - 1 := by
      have h := dvd_sub hqS hrest
      have e : (∑ p ∈ T, ((k / p : ℕ) : ℤ)) - 1 - ∑ p ∈ T.erase q, ((k / p : ℕ) : ℤ) =
          ((k / q : ℕ) : ℤ) - 1 := by
        rw [hsplit]
        ring
      rwa [e] at h
    have hkq : 1 ≤ k / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) hqp.pos
    have h1' : ((q : ℕ) : ℤ) ∣ ((k / q - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hkq, Nat.cast_one]
      exact h1
    exact Int.natCast_dvd_natCast.mp h1'
  · exfalso
    have hall : (q : ℤ) ∣ ∑ p ∈ T, ((k / p : ℕ) : ℤ) :=
      Finset.dvd_sum fun p hp => hother p hp (fun h => hqT (h ▸ hp))
    have h1 : (q : ℤ) ∣ 1 := by
      have h := dvd_sub hall hqS
      rwa [sub_sub_cancel] at h
    have h2 : q ∣ 1 := by exact_mod_cast h1
    exact hqp.not_dvd_one h2

end A268000H1

theorem OMA.solution : OMA.R_oeis_a268000_R1.H1 := by
  intro k hk hS
  have hk0 : k ≠ 0 := by omega
  refine ⟨?_, fun p hp => ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxk : x ∣ k := (dvd_mul_right x x).trans hxx
    have hxmem : x ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hx, hxk, hk0⟩
    obtain ⟨_, h2⟩ := A268000H1.key k hk hS x hxmem
    have h3 : x ∣ k / x := by
      obtain ⟨c, hc⟩ := hxx
      refine ⟨c, ?_⟩
      rw [hc, mul_assoc, Nat.mul_div_cancel_left _ hx.pos]
    have hkx : 1 ≤ k / x := Nat.div_pos (Nat.le_of_dvd (by omega) hxk) hx.pos
    have h4 : x ∣ (k / x - 1) + 1 := by
      rw [Nat.sub_add_cancel hkx]
      exact h3
    exact hx.not_dvd_one ((Nat.dvd_add_right h2).mp h4)
  · obtain ⟨h1, h2⟩ := A268000H1.key k hk hS p hp
    exact ⟨(Finset.mem_filter.mp h1).2, h2⟩
