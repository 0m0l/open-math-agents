import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H1_R2

-- Extract the whole prime power from the one factor that can supply it.
def H1 : Prop :=
  ∀ (p a u v x : ℕ), p.Prime → u * v = p ^ a * x →
    ¬ p ∣ v → ∃ t, u = p ^ a * t ∧ t * v = x

-- After removing the two distinguished components, bound the number of
-- remaining primes in the resulting product equation.
def H2 : Prop :=
  ∃ B : ℕ, ∀ (s : Finset ℕ) (e : ℕ → ℕ) (p q a b t : ℕ),
    p.Prime → q.Prime → p ≠ 2 → p ≠ q → (q ≠ 2 → p ≤ q) →
    p ∉ s → q ∉ s → (∀ r ∈ s, r.Prime ∧ 0 < e r ∧ (r ≠ 2 → p ≤ r)) →
    2 ≤ a → 0 < b → 1 + q ^ b = p ^ a * t →
    t * ((1 + p ^ a) * ∏ r ∈ s, (1 + r ^ e r)) =
      2 * (q ^ b * ∏ r ∈ s, r ^ e r) →
    s.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1.H1 := by
  rintro extract ⟨B, hB⟩
  refine ⟨B + 2, ?_⟩
  intro n p q hn hp hp2 hmin hq hsq huniq
  let e := n.factorization
  let S := n.primeFactors.erase q
  let s := S.erase p
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  have pos (r : ℕ) (hr : r ∈ n.primeFactors) : 0 < e r :=
    (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hr)
  have hd : p ∣ 1 + q ^ e q :=
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  have hne : p ≠ q := by
    rintro rfl
    have hpow := dvd_pow_self p (pos p hp).ne'
    have := (Nat.dvd_add_iff_left hpow).mpr hd
    exact pp.not_dvd_one this
  have hpS : p ∈ S := Finset.mem_erase.mpr ⟨hne, hp⟩
  have split (f : ℕ → ℕ) :
      ∏ r ∈ n.primeFactors, f r = f q * (f p * ∏ r ∈ s, f r) := by
    rw [← Finset.mul_prod_erase n.primeFactors f hq]
    rw [← Finset.mul_prod_erase S f hpS]
  have eqn : (∏ r ∈ n.primeFactors, (1 + r ^ e r)) = 2 * ∏ r ∈ n.primeFactors, r ^ e r :=
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn).trans
      (congrArg (2 * ·) (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne').symm)
  rw [split, split] at eqn
  have hv : ¬ p ∣ ∏ r ∈ S, (1 + r ^ e r) := by
    intro h
    obtain ⟨r, hr, hdr⟩ := (pp.prime.dvd_finsetProd_iff _).mp h
    exact huniq r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1 hdr
  rw [← Finset.mul_prod_erase S _ hpS] at hv
  obtain ⟨t, ht, hbalance⟩ := extract p (e p) (1 + q ^ e q)
    ((1 + p ^ e p) * ∏ r ∈ s, (1 + r ^ e r))
    (2 * (q ^ e q * ∏ r ∈ s, r ^ e r)) pp (eqn.trans (by ring)) hv
  have htotal : p ^ 2 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, split]
    exact dvd_mul_of_dvd_left hsq _
  have hndeux : ¬ p ∣ 2 := fun h => hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left pp.ne_one)
  have hrepeated := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp
    (pp.prime.pow_dvd_of_dvd_mul_left 2 hndeux htotal)
  have hsub (r : ℕ) (hr : r ∈ s) : r ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have hcard := hB s e p q (e p) (e q) t pp pq hp2 hne (hmin q hq)
    (Finset.notMem_erase _ _) (fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h))
    (fun r hr => ⟨Nat.prime_of_mem_primeFactors (hsub r hr), pos r (hsub r hr), hmin r (hsub r hr)⟩)
    hrepeated (pos q hq) ht hbalance
  have h₁ := Finset.card_erase_add_one hq
  have h₂ := Finset.card_erase_add_one hpS
  change S.card + 1 = n.primeFactors.card at h₁
  change s.card + 1 = S.card at h₂
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H1_R2
