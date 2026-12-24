import OMAStatements.S_mse_49627

-- Credit: @bigdegenenergy

namespace OMA.R_mse_49627_R1

open OMA.S_mse_49627 (N)

/-- A Fortunate number at most the square of the primorial's index is prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → N (primorial p + 2) - primorial p ≤ p ^ 2 →
    (N (primorial p + 2) - primorial p).Prime

/-- The remaining question: infinitely many prime indices have a gap at most their square. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ N (primorial p + 2) - primorial p ≤ p ^ 2}

/-- A composite gap would have a prime factor at most its square root,
but all prime factors of the gap are strictly greater than `p`. -/
theorem bounded_gap_prime : H1 := by
  intro p hp hbound
  let q := N (primorial p + 2)
  let d := q - primorial p
  change d ≤ p ^ 2 at hbound
  change d.Prime
  have hq : primorial p + 2 ≤ q ∧ q.Prime :=
    Nat.find_spec (Nat.exists_infinite_primes (primorial p + 2))
  have hpd : p ≤ primorial p := Nat.le_of_dvd (primorial_pos p) hp.dvd_primorial
  have hd : 2 ≤ d := by
    dsimp [d]
    omega
  by_contra hn
  have hfac : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hlarge : p < d.minFac := by
    by_contra! hsmall
    have hdiv : d.minFac ∣ primorial p := hfac.dvd_primorial_iff.mpr hsmall
    have hadd : d + primorial p = q := Nat.sub_add_cancel (by omega)
    have hdivq : d.minFac ∣ q := hadd ▸ dvd_add (Nat.minFac_dvd d) hdiv
    rcases (Nat.dvd_prime hq.2).mp hdivq with h | h
    · exact hfac.ne_one h
    · omega
  have hsq : p ^ 2 < d.minFac ^ 2 := by
    rw [pow_two, pow_two]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left p hlarge.le)
      (Nat.mul_lt_mul_of_pos_right hlarge hfac.pos)
  exact (not_lt_of_ge (le_trans (Nat.minFac_sq_le_self (by omega) hn) hbound)) hsq

theorem main : H1 → H2 → type_of% @OMA.S_mse_49627.main := by
  intro h1 h2
  exact h2.mono (fun p hp => ⟨hp.1, h1 p hp.1 hp.2⟩)

end OMA.R_mse_49627_R1
