import OMAReductions.R_GoldbachConjecture_goldbach_R5

-- Credit: @ledester
/- Count rough complements of a prime, then charge each composite
complement to an ordered pair of primes with the smaller factor first.
The cutoff p^5 ≥ N² permits at most two factors with multiplicity. -/
namespace OMA.R_GoldbachConjecture_goldbach_R5_H1_R1

open Finset

/-- Lower estimate for complements surviving the two-fifths power sieve. -/
def H1 : Prop := ∀ N : ℕ, 24 ≤ N → 4 ∣ N →
  N^2 < N.totient * (Nat.log 2 N)^2 *
    ((Icc 2 (N-2)).filter fun m => (N-m).Prime ∧ N^2 ≤ m.minFac^5).card

/-- Upper estimate for prime pairs whose product has prime complement. -/
def H2 : Prop := ∀ N : ℕ, 24 ≤ N → 4 ∣ N →
  N.totient * (Nat.log 2 N)^2 *
    (((Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter fun z =>
      z.1 ≤ z.2 ∧ N^2 ≤ z.1^5 ∧ (N-z.1*z.2).Prime).card ≤ N^2

section Proof

private theorem split_composite {m N : ℕ} (hm : 2 ≤ m) (lt : m < N)
    (cut : N^2 ≤ m.minFac^5) (hc : ¬ m.Prime) :
    ∃ q : ℕ, q.Prime ∧ m.minFac ≤ q ∧ q ≤ m ∧ m = m.minFac*q := by
  obtain ⟨q,hq⟩ := Nat.minFac_dvd m
  have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hc
  have hq2 : 2 ≤ q := by
    by_contra! small
    have := Nat.mul_le_mul_left m.minFac (show q ≤ 1 by omega)
    omega
  have hd : q ∣ m := ⟨m.minFac, hq.trans (Nat.mul_comm _ _)⟩
  refine ⟨q, ?_, Nat.minFac_le_of_dvd hq2 hd, Nat.le_of_dvd (by omega) hd, hq⟩
  by_contra h
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    (dvd_trans (Nat.minFac_dvd q) hd)
  have cube : m.minFac^3 ≤ m := by
    calc
      m.minFac^3 = m.minFac * m.minFac^2 := by ring
      _ ≤ m.minFac*q := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) h))
      _ = m := hq.symm
  have bound : N^2 ≤ m^2 := by
    calc
      _ ≤ m.minFac^5 := cut
      _ ≤ m.minFac^6 := Nat.pow_le_pow_right (Nat.minFac_pos m) (by decide)
      _ = (m.minFac^3)^2 := by ring
      _ ≤ m^2 := Nat.pow_le_pow_left cube 2
  nlinarith

private theorem large (lower : H1) (upper : H2) (N : ℕ) (hn : 24 ≤ N) (hd : 4 ∣ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q := by
  let S := (Icc 2 (N-2)).filter fun m => (N-m).Prime ∧ N^2 ≤ m.minFac^5
  let B := ((Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter fun z =>
      z.1 ≤ z.2 ∧ N^2 ≤ z.1^5 ∧ (N-z.1*z.2).Prime
  by_contra noPair
  have cover : S ⊆ B.image (fun z => z.1*z.2) := by
    intro m hm
    obtain ⟨hi, hp, cut⟩ := mem_filter.mp hm
    obtain ⟨lo,hu⟩ := mem_Icc.mp hi
    have comp : ¬ m.Prime := fun h => noPair ⟨m,N-m,h,hp,by omega⟩
    obtain ⟨q,hq,hmin,hqm,eq⟩ := split_composite lo (by omega : m < N) cut comp
    refine mem_image.mpr ⟨(m.minFac,q), mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨by omega, Nat.minFac_prime (by omega)⟩,
       Nat.mem_primesLE.mpr ⟨by omega,hq⟩⟩, hmin,cut,?_⟩,eq.symm⟩
    change (N-m.minFac*q).Prime
    rwa [← eq]
  have size : S.card ≤ B.card := (card_le_card cover).trans card_image_le
  exact (lower N hn hd).not_ge ((Nat.mul_le_mul_left (N.totient * (Nat.log 2 N)^2)
    size).trans (upper N hn hd))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R5.H1 := by
  intro lower upper k
  rw [OMA.R_GoldbachConjecture_goldbach_R5.nonhalt_correct (4*k+4)]
  by_cases h : k < 5
  · interval_cases k
    · exact ⟨2,2,by decide⟩
    · exact ⟨3,5,by decide⟩
    · exact ⟨5,7,by decide⟩
    · exact ⟨3,13,by decide⟩
    · exact ⟨3,17,by decide⟩
  exact large lower upper _ (by omega) (by omega)

end Proof
end OMA.R_GoldbachConjecture_goldbach_R5_H1_R1
