import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1

-- Credit: @JinhyeokYun
/-! Recover a uniform bound for the exceptional primes by testing their
count at a single, possibly variable, small scale per exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1_H1_R1

/- A balance with a bounded denominator coefficient forces a full sequence
of small primes. The scale is independent of the exponent, the number of
roots, and the length of each branch. -/
def H1 : Prop :=
  ∀ a C D : ℕ, 0 < C → 0 < D → D ≤ 2^32 →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ D) →
    (2^a+1)*C*(∏ q ∈ S, (q+1)) = 2^a*D*(∏ q ∈ S, q) →
    ∀ k : ℕ, 64*2^k ≤ a → k < (S.filter (fun q => q ≤ 2^(64*2^k))).card

/- It remains to miss a single scale below 4r for each large r. Only
primes in that initial segment are counted. The order condition already
excludes every divisor of b from this segment. -/
def H2 : Prop :=
  ∃ R : ℕ, ∀ r b : ℕ, Odd r → r.Prime → 37 ≤ r → R ≤ r →
    17*b = 2^(4*r)+1 →
    (∀ p : ℕ, p.Prime → p ∣ b → 2*(4*r) ∣ p-1) →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧
      q ∉ ({17,5,19,23,137,151,547,4831,9661} : Finset ℕ)) →
    b*2^22*(∏ q ∈ S, (q+1)) = 2^(4*r+1)*173889*(∏ q ∈ S,q) →
    ∃ k : ℕ, 2^(64*2^k) ≤ 4*r ∧ (S.filter (fun q => q ≤ 2^(64*2^k))).card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1.H1 := by
  rintro force ⟨R, miss⟩
  refine ⟨4*R+1, ?_⟩
  intro r b odd prime hr hb ord S good bal
  have h2 (q : ℕ) (hq : q ∈ S) : ¬2 ∣ q := fun hd =>
    (good q hq).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (good q hq).1).mp hd).symm
  by_cases high : R ≤ r
  · obtain ⟨k, hscale, hk⟩ := miss r b odd prime hr high hb ord S good bal
    have hg (q : ℕ) (hq : q ∈ S) : q.Prime ∧ q ≠ 2 ∧ ¬q ∣ 34*173889 := by
      obtain ⟨hp, hn, h3, h139, hrest⟩ := good q hq
      refine ⟨hp, hn, ?_⟩
      rw [show 34*173889 = 2*17*(3^2*139^2) by decide]
      simp only [hp.dvd_mul]
      intro hd
      rcases hd with (h|h)|(h|h)
      · exact hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact hrest (by rw [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h]; simp)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h))
      · exact h139 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 139)).mp (hp.dvd_of_dvd_pow h))
    have eqn : (2^(4*r)+1)*2^22*(∏ q ∈ S, (q+1)) =
        2^(4*r)*(34*173889)*(∏ q ∈ S, q) := by
      rw [← hb]
      rw [pow_succ] at bal
      linear_combination (norm := ring) 17 * bal
    exact False.elim ((not_lt_of_ge hk) (force _ _ _ (by decide) (by decide) (by decide)
      S hg eqn k ((64*2^k).lt_two_pow_self.le.trans hscale)))
  have hd : 2^S.card ∣ ∏ q ∈ S, (q+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => by have := h2 q hq; omega
  have hodd : ¬2 ∣ 173889*(∏ q ∈ S,q) := by
    rw [Nat.prime_two.dvd_mul, Nat.prime_two.prime.dvd_finsetProd_iff]
    exact fun h => h.elim (by decide) (fun ⟨q,hq,h⟩ => h2 q hq h)
  have hd' : 2^S.card ∣ 2^(4*r+1)*(173889*(∏ q ∈ S,q)) := by
    rw [← mul_assoc, ← bal]
    exact dvd_mul_of_dvd_right hd _
  have hpow := ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left S.card).dvd_of_dvd_mul_right hd'
  have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow
  exact (Finset.card_filter_le _ _).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1_H1_R1
