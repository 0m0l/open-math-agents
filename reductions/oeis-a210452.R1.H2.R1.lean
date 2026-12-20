import OMAReductions.R_oeis_a210452_R1
import Mathlib

/-!
# A210452 reduces to covering primes by divisor-sum intervals

The OEIS comment (also desk note #537650) observes the necessary bound
p ≤ σ(k)+1 for a prime input. We prove necessity below. Conversely, a
practical k works for any product of primes at most σ(k)+1 by H1.
The single centre 420 has σ(420)=1344 and covers all inputs above
1000 with no prime factor exceeding 1345. Otherwise use the interval
covering the largest prime factor. Thus H2 is also necessary.

Source: https://oeis.org/A210452
-/

namespace OMA.R_oeis_a210452_R1_H2_R1

open OMA.S_oeis_a210452

private theorem finiteP (n : ℕ) : {k | P n k}.Finite :=
  (Set.finite_Iio n).subset fun _ hk => hk.1

/-- Multiplication by a number with bounded prime factors preserves practicality. -/
def H1 : Prop := ∀ k n : ℕ, Practical k → 0 < n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≤ (∑ d ∈ k.divisors, d) + 1) → Practical (k*n)

/-- The intervals (k, σ(k)+1] at practical twin centres cover all primes above 1345. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 1345 < p →
    ∃ k : ℕ, k < p ∧ (k-1).Prime ∧ (k+1).Prime ∧ Practical k ∧
      p ≤ (∑ d ∈ k.divisors, d) + 1

theorem necessary (h : OMA.R_oeis_a210452_R1.H2) : H2 := by
  intro p hp big
  obtain ⟨k,hk⟩ := (Set.ncard_pos (finiteP p)).mp (h p (by omega))
  obtain ⟨lt,l,r,pr,prod⟩ := hk
  refine ⟨k,lt,l,r,pr,?_⟩
  have pos := pr.1
  have mem : p ∈ (k*p).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,prod.1.ne'⟩
  have le : p ≤ ∑ d ∈ (k*p).divisors, d :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) mem
  obtain ⟨s,sub,total⟩ := prod.2 (p-1) (by omega)
  have ss : s ⊆ k.divisors := by
    intro i hi
    have small : i ≤ ∑ d ∈ s, d := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi
    have cp : p.Coprime i := hp.coprime_iff_not_dvd.mpr fun dv =>
      (show i < p by omega).not_ge (Nat.le_of_dvd (Nat.pos_of_mem_divisors (sub hi)) dv)
    exact Nat.mem_divisors.mpr ⟨cp.symm.dvd_of_dvd_mul_right
      (Nat.mem_divisors.mp (sub hi)).1,pos.ne'⟩
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := id) ss (by intros; omega)
  simp only [id] at this
  omega

private theorem start (h : H1) : Practical 420 := by
  have one : Practical 1 := by
    refine ⟨by decide, fun n hn => ?_⟩
    simp at hn
    interval_cases n
    · exact ⟨∅,by simp,by simp⟩
    · exact ⟨{1},by simp,by simp⟩
  have step (k p : ℕ) (hk : Practical k) (pp : p.Prime)
      (le : p ≤ (∑ d ∈ k.divisors, d)+1) : Practical (k*p) :=
    h k p hk pp.pos fun q _ dv => (Nat.le_of_dvd pp.pos dv).trans le
  have two := step 1 2 one (by decide) (by decide)
  have four := step 2 2 two (by decide) (by decide)
  have twelve := step 4 3 four (by decide) (by decide)
  have sixty := step 12 5 twelve (by decide) (by decide)
  exact step 60 7 sixty (by decide) (by decide)

theorem main : H1 → H2 → OMA.R_oeis_a210452_R1.H2 := by
  intro mul cover n hn
  apply (Set.ncard_pos (finiteP n)).mpr
  have ne : n.primeFactors.Nonempty :=
    ⟨n.minFac, Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩⟩
  let p := n.primeFactors.max' ne
  obtain ⟨hp,dv,_⟩ := Nat.mem_primeFactors.mp (Finset.max'_mem _ ne)
  have top (q : ℕ) (hq : q.Prime) (qd : q ∣ n) : q ≤ p :=
    Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq,qd,by omega⟩)
  by_cases large : 1345 < p
  · obtain ⟨k,lt,l,r,pr,le⟩ := cover p hp large
    exact ⟨k,lt.trans_le (Nat.le_of_dvd (by omega : 0 < n) dv),l,r,pr,
      mul k n pr (by omega) fun q hq qd => (top q hq qd).trans le⟩
  · have pr := start mul
    refine ⟨420,by omega,by norm_num,by norm_num,pr,mul 420 n pr (by omega) ?_⟩
    intro q hq qd
    exact (top q hq qd).trans ((le_of_not_gt large).trans (by decide +kernel))

end OMA.R_oeis_a210452_R1_H2_R1
