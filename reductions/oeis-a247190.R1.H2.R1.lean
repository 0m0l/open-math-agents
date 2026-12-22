import OMAReductions.R_oeis_a247190_R1

/-!
A247190. Use the Rokowska-Schinzel restrictions, with the cubic in
root-free form, and keep the parity of the opposite factorial residues.
See Trudgian, arXiv 1310.6403, section 1.
-/

namespace OMA.R_oeis_a247190_R1_H2_R1

/-- Without a collision the interior indices apart from the center are
paired with distinct indices of the same parity by negating factorials. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p%4 = 1 →
    (∀ i j : ℕ, 2 ≤ i → i < j → j ≤ p-1 → i.factorial % p ≠ j.factorial % p) →
    p%8 = 5 ∧ (∀ x : ZMod p, x^2 ≠ 5) ∧ (∀ x : ZMod p, x^3 - x ≠ 1) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ p-3 → i ≠ (p-1)/2 →
        ∃ j : ℕ, 2 ≤ j ∧ j ≤ p-3 ∧ j ≠ (p-1)/2 ∧ i ≠ j ∧
          i%2 = j%2 ∧ p ∣ i.factorial + j.factorial)

/-- Only primes with both polynomial obstructions and the full pairing remain. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p%8 = 5 →
    (∀ x : ZMod p, x^2 ≠ 5) → (∀ x : ZMod p, x^3 - x ≠ 1) →
    (∀ i : ℕ, 2 ≤ i → i ≤ p-3 → i ≠ (p-1)/2 →
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ p-3 ∧ j ≠ (p-1)/2 ∧ i ≠ j ∧
        i%2 = j%2 ∧ p ∣ i.factorial + j.factorial) →
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j ≤ p-1 ∧ i.factorial % p = j.factorial % p

theorem main : H1 → H2 → OMA.R_oeis_a247190_R1.H2 := by
  intro narrow rest p hp h5 h4
  by_contra! h
  obtain ⟨h8,hq,hc,hn⟩ := narrow p hp h5 h4 h
  obtain ⟨i,j,hi,hij,hj,he⟩ := rest p hp h5 h8 hq hc hn
  exact h i j hi hij hj he

end OMA.R_oeis_a247190_R1_H2_R1
