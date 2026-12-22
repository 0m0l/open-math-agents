import OMAStatements.S_oeis_a117825

-- Reduction oeis-a117825.R1 of A117825: Distance from n-th highly composite number (cf. A002182) to nearest prime.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a117825_R1

/-- A prime dividing a highly composite centre never divides its distance to the nearest prime.
This is the transfer step: a common prime factor would force the lower prime to be that factor
itself, and then Bertrand's postulate produces a strictly closer prime. -/
def H1 : Prop :=
  ∀ h q : ℕ, 1 ≤ h → 1 < OMA.S_oeis_a117825.dist h → q.Prime → q ∣ h →
    ¬ q ∣ OMA.S_oeis_a117825.dist h

/-- The gap bound at the centre: the nearest prime to a highly composite `h` is closer than
the square of the least prime that does not divide `h`. This is the Cramer-type core. -/
def H2 : Prop :=
  ∀ h : ℕ, OMA.S_oeis_a117825.IsHighlyComposite h →
    OMA.S_oeis_a117825.dist h < (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ h}) ^ 2

/-- A composite distance has its least prime factor at most the least prime missing from the
centre, while the gap bound puts it strictly below: no composite distance can occur. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117825.main := by
  intro h1 h2 h hc hd
  by_contra hnp
  have hd0 : 0 < OMA.S_oeis_a117825.dist h := by omega
  have hd1 : OMA.S_oeis_a117825.dist h ≠ 1 := by omega
  have hsq : (OMA.S_oeis_a117825.dist h).minFac ^ 2 ≤ OMA.S_oeis_a117825.dist h :=
    Nat.minFac_sq_le_self hd0 hnp
  have hprime : (OMA.S_oeis_a117825.dist h).minFac.Prime := Nat.minFac_prime hd1
  have hdvd : (OMA.S_oeis_a117825.dist h).minFac ∣ OMA.S_oeis_a117825.dist h := Nat.minFac_dvd _
  have hpos : 0 < h := hc.1
  have hge : 1 ≤ h := by omega
  have hndvd : ¬ (OMA.S_oeis_a117825.dist h).minFac ∣ h :=
    fun hdiv => h1 h _ hge hd hprime hdiv hdvd
  have hmem : (OMA.S_oeis_a117825.dist h).minFac ∈ {q : ℕ | q.Prime ∧ ¬ q ∣ h} :=
    ⟨hprime, hndvd⟩
  have hle : sInf {q : ℕ | q.Prime ∧ ¬ q ∣ h} ≤ (OMA.S_oeis_a117825.dist h).minFac :=
    Nat.sInf_le hmem
  have hsq2 : (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ h}) ^ 2
      ≤ (OMA.S_oeis_a117825.dist h).minFac ^ 2 := Nat.pow_le_pow_left hle 2
  have hgap := h2 h hc
  exact absurd (lt_of_lt_of_le hgap hsq2) (not_lt_of_ge hsq)

end OMA.R_oeis_a117825_R1
