import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R1

-- Credit: @ledester
/- At the cube-root cutoff, a composite survivor has exactly two prime
factors. Grouping by its least factor converts the loss into increments
of the prime-counting function in shorter quotient intervals. -/
namespace OMA.R_Andrica_andrica_conjecture_R1_H1_R1_H2_R1

open Finset

/-- Lower bound after removing multiples of primes below the cube-root cutoff. -/
def H1 : Prop := ∀ x : ℕ, 50 ≤ x →
  4*(x+1) < 5 * Nat.log 2 (x+1) *
    ((Ioo ((x*(x+1))) ((x+1)^2)).filter fun n => (x+1)^2 ≤ n.minFac^3).card

/-- Upper bound for the sum of prime counts over the quotient intervals. -/
def H2 : Prop := ∀ x : ℕ, 50 ≤ x →
  5 * Nat.log 2 (x+1) *
    (∑ p ∈ (Nat.primesLE x).filter (fun p => (x+1)^2 ≤ p^3),
      (Nat.primeCounting (((x+1)^2-1)/p) - Nat.primeCounting ((x*(x+1))/p))) ≤ 4*(x+1)

section Proof

private theorem cofactor {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (cut : n < n.minFac^3) : ∃ q : ℕ, q.Prime ∧ n = n.minFac*q := by
  obtain ⟨q,hq⟩ := Nat.minFac_dvd n
  have hlt := (Nat.not_prime_iff_minFac_lt hn).mp hc
  have hq2 : 2 ≤ q := by
    by_contra! small
    have := Nat.mul_le_mul_left n.minFac (show q ≤ 1 by omega)
    omega
  refine ⟨q, ?_, hq⟩
  by_contra h
  have hd : q ∣ n := ⟨n.minFac, hq.trans (Nat.mul_comm _ _)⟩
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    (dvd_trans (Nat.minFac_dvd q) hd)
  apply cut.not_ge
  calc
    n.minFac^3 = n.minFac * n.minFac^2 := by ring
    _ ≤ n.minFac*q := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) h))
    _ = n := hq.symm

private theorem tail : H1 → H2 → ∀ x : ℕ, 50 ≤ x →
    ∃ n ∈ Ioo (x*(x+1)) ((x+1)^2), Nat.Prime n := by
  intro lower upper x hx
  let U := (x+1)^2
  let S := (Ioo ((x*(x+1))) U).filter fun n => U ≤ n.minFac^3
  let P := (Nat.primesLE x).filter fun p => U ≤ p^3
  let Q := fun p : ℕ => Nat.primesLE ((U-1)/p) \ Nat.primesLE ((x*(x+1))/p)
  by_contra! none
  have cover : S ⊆ P.biUnion (fun p => (Q p).image (p * ·)) := by
    intro n hn
    obtain ⟨hi,cut⟩ := mem_filter.mp hn
    obtain ⟨lo,hu⟩ := mem_Ioo.mp hi
    have big : 1 < n := by nlinarith
    have comp := none n hi
    have sq := Nat.minFac_sq_le_self (show 0 < n by omega) comp
    have small : n.minFac ≤ x := by unfold U at hu; nlinarith
    have hp := Nat.minFac_prime big.ne'
    obtain ⟨q,hq,eq⟩ := cofactor big comp (hu.trans_le cut)
    refine mem_biUnion.mpr ⟨n.minFac, mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨small,hp⟩,cut⟩, mem_image.mpr ⟨q,?_,eq.symm⟩⟩
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hq⟩,?_⟩
    · rw [Nat.le_div_iff_mul_le hp.pos, Nat.mul_comm, ← eq]
      omega
    · intro h
      have bad := (Nat.le_div_iff_mul_le hp.pos).mp (Nat.mem_primesLE.mp h).1
      rw [Nat.mul_comm, ← eq] at bad
      omega
  have size : S.card ≤ ∑ p ∈ P,
      (Nat.primeCounting ((U-1)/p) - Nat.primeCounting ((x*(x+1))/p)) := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    apply sum_le_sum
    intro p _
    have hu : (x*(x+1)) ≤ U-1 := by unfold U; nlinarith [Nat.sub_add_cancel (show 1 ≤ (x+1)^2 by nlinarith)]
    have sub := Nat.primesLE_mono (Nat.div_le_div_right hu : (x*(x+1))/p ≤ (U-1)/p)
    refine card_image_le.trans ?_
    simp only [Q, card_sdiff_of_subset sub, Nat.primesLE_card_eq_primeCounting, le_refl]
  exact (lower x hx).not_ge ((Nat.mul_le_mul_left (5 * Nat.log 2 (x+1)) size).trans (upper x hx))

/- The sieve bounds need not hold for small x. Certify these intervals directly. -/
set_option maxHeartbeats 2000000 in
private theorem initial : ∀ x < 50, 9 ≤ x →
    ∃ n ∈ Ioo (x*(x+1)) ((x+1)^2), Nat.Prime n := by
  intro x hi lo
  interval_cases x
  · exact ⟨97, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨113, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨137, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨157, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨191, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨211, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨241, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨277, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨307, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨347, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨383, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨421, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨463, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨509, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨557, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨601, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨653, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨709, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨757, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨821, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨877, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨937, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨997, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1061, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1123, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1193, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1277, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1361, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1409, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1483, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1567, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1657, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1723, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1811, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1901, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨1987, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨2081, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨2179, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨2267, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨2357, Finset.mem_Ioo.mpr (by decide), by norm_num⟩
  · exact ⟨2459, Finset.mem_Ioo.mpr (by decide), by norm_num⟩

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1_H1_R1.H2 := by
  intro lower upper k hk
  obtain ⟨p, hi, hp⟩ := (lt_or_ge k 50).elim
    (fun h => initial k h hk) (fun h => tail lower upper k h)
  obtain ⟨lo, hu⟩ := mem_Ioo.mp hi
  have big : k < p := by nlinarith
  have avoid : ∀ q : ℕ, q.Prime → q ≤ k → ¬ q ∣ p := by
    intro q hq le hd
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    omega
  refine ⟨p, lo, hu, ?_, fun q hq _ le => avoid q hq le⟩
  have h2 := avoid 2 Nat.prime_two (by omega)
  have h3 := avoid 3 Nat.prime_three (by omega)
  omega

end Proof
end OMA.R_Andrica_andrica_conjecture_R1_H1_R1_H2_R1

