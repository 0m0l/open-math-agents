import OMAReductions.R_oeis_a188672_R1

-- Reduction oeis-a188672.R1.H2.R1 of step oeis-a188672.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a188672_R1_H2_R1

/-- The finite certificate checks at most sixteen possible interval lengths per starting value. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 12000 →
    n ∉ ({1,2,3,4,5,6,9,12,13,14,24,56} : Finset ℕ) →
    ∃ r : ℕ, 1 < r ∧ r ≤ 16 ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j)

/-- Each remaining length has an offset avoiding every simple prime divisor up to 17.
This condition is a finite residue test with period `(2*3*5*7*11*13*17)^2`. -/
def H2 : Prop := ∀ n : ℕ, 12000 < n →
    IsPrimePow (2*n+1) → (IsPrimePow (3*n+1) ∨ IsPrimePow (3*n+2)) →
    (IsPrimePow (4*n+1) ∨ IsPrimePow (4*n+3)) →
    (∀ r : ℕ, 5 ≤ r → r ≤ 16 → ∃ j : ℕ, 0 < j ∧ j < r ∧
      ∀ p : ℕ, p.Prime → p ≤ 17 → p ∣ r*n+j → p^2 ∣ r*n+j) →
    ∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j)

lemma square_dvd_of_primePow {p m : ℕ} (hp : p.Prime) (hlt : p < m)
    (hd : p ∣ m) (hm : IsPrimePow m) : p^2 ∣ m := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff m).mp hm
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  subst q
  have htwo : 2 ≤ k := by
    by_contra! he
    have : k=1 := by omega
    simp [this] at hlt
  exact pow_dvd_pow p htwo

theorem main : H1 → H2 → OMA.R_oeis_a188672_R1.H2 := by
  intro h₁ h₂ n hn hnexc ha hb hc
  by_cases hsmall : n ≤ 12000
  · obtain ⟨r,hr,_,h⟩ := h₁ n hn hsmall hnexc
    exact ⟨r,hr,h⟩
  by_contra hnone
  apply hnone
  apply h₂ n (by omega) ha hb hc
  intro r hr _
  have hex : ∃ j : ℕ, 0 < j ∧ j < r ∧ IsPrimePow (r*n+j) := by
    by_contra! h
    exact hnone ⟨r,by omega,h⟩
  obtain ⟨j,hj,hjr,hpp⟩ := hex
  refine ⟨j,hj,hjr,?_⟩
  intro p hp hp17 hd
  have hh : n ≤ r*n := Nat.le_mul_of_pos_left n (by omega)
  exact square_dvd_of_primePow hp (by omega) hd hpp

end OMA.R_oeis_a188672_R1_H2_R1
