import OMAReductions.R_oeis_a264025_R1_H2_R1

-- Reduction oeis-a264025.R1.H2.R1.H3.R1 of step oeis-a264025.R1.H2.R1.H3
-- Credit: @minimumnz

namespace OMA.R_oeis_a264025_R1_H2_R1_H3_R1
open Finset

private lemma noThree {m : ℕ} (hm : m % 4 = 3) :
    ∃ p ∈ m.primeFactors, p % 4 = 3 ∧ ¬ Even (padicValNat p m) := by
  by_contra! h
  obtain ⟨x,y,rfl⟩ := Nat.eq_sq_add_sq_iff.mpr h
  have sq (a : ℕ) : a^2 % 4 ≤ 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt a (by decide : 0 < 4)
    generalize a%4 = t at *
    interval_cases t <;> decide
  rw [Nat.add_mod] at hm
  have := sq x
  have := sq y
  omega

-- Dividing by an exceptional prime flips 1 to 3 modulo four.
-- The residual obstruction must be a different prime.
private lemma pair {m p : ℕ} (hm : m % 4 = 1) (mem : p ∈ m.primeFactors)
    (hp : p % 4 = 3) (hodd : ¬ Even (padicValNat p m)) :
    ∃ q ∈ m.primeFactors, q % 4 = 3 ∧ ¬ Even (padicValNat q m) ∧ p ≠ q := by
  have pp := Nat.prime_of_mem_primeFactors mem
  obtain ⟨b,rfl⟩ := Nat.dvd_of_mem_primeFactors mem
  have h : b % 4 = 3 := by
    rw [Nat.mul_mod,hp] at hm
    omega
  have nz : b ≠ 0 := by omega
  obtain ⟨q,hq,modq,oddq⟩ := noThree h
  have pq := Nat.prime_of_mem_primeFactors hq
  have ne : p ≠ q := by
    rintro rfl
    have : Fact p.Prime := ⟨pp⟩
    rw [padicValNat.mul pp.ne_zero nz, padicValNat.self pp.one_lt,add_comm,
      Nat.even_add_one] at hodd
    exact hodd oddq
  refine ⟨q,Nat.primeFactors_mono (dvd_mul_left b p) (mul_ne_zero pp.ne_zero nz) hq,modq,?_,ne⟩
  have : Fact q.Prime := ⟨pq⟩
  have nd : ¬ q ∣ p := fun d => ne ((Nat.dvd_prime pp).mp d |>.resolve_left pq.ne_one).symm
  rwa [padicValNat.mul pp.ne_zero nz,padicValNat.eq_zero_of_not_dvd nd,zero_add]

private lemma countGood (S : Finset ℕ) (F : ℕ → ℕ)
    (hm : ∀ z ∈ S, F z % 4 = 1)
    (sieve : ∀ z ∈ S, ∀ p ∈ (F z).primeFactors, p % 4 = 3 → F z < p^5)
    (upper : 10 * (∑ z ∈ S, ((F z).primeFactors.filter
      (fun p => p % 4 = 3 ∧ F z < p^5)).card) ≤ 19 * S.card) :
    S.card ≤ 20 * (S.filter (fun z => ∀ p ∈ (F z).primeFactors, p % 4 = 3 →
      Even (padicValNat p (F z)))).card := by
  classical
  let good (z : ℕ) := ∀ p ∈ (F z).primeFactors, p % 4 = 3 → Even (padicValNat p (F z))
  let large (z : ℕ) := (F z).primeFactors.filter (fun p => p % 4 = 3 ∧ F z < p^5)
  have each (z : ℕ) (hz : z ∈ S) : 2 ≤ (large z).card + (if good z then 2 else 0) := by
    split
    · omega
    rename_i bad
    unfold good at bad
    push Not at bad
    obtain ⟨p,mem,modp,op⟩ := bad
    obtain ⟨q,mq,modq,_,ne⟩ := pair (hm z hz) mem modp op
    exact one_lt_card_iff.mpr ⟨p,q,mem_filter.mpr ⟨mem,modp,sieve z hz p mem modp⟩,
      mem_filter.mpr ⟨mq,modq,sieve z hz q mq modq⟩,ne⟩
  have tot := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at tot
  change S.card ≤ 20 * (S.filter good).card
  change 10 * (∑ z ∈ S, (large z).card) ≤ 19 * S.card at upper
  change S.card * 2 ≤ (∑ z ∈ S, (large z).card) + (S.filter good).card * 2 at tot
  omega

open OMA.S_oeis_a264025

-- A lower sieve at the fifth root. Allow a full logarithm of loss.
def H1 : Prop := ∀ n : ℕ, 2000 < n → ∀ c : ℕ, c = 4 ∨ c = 8 →
  let Z := (range (n+1)).filter (fun z => PP z ∧ z*(z+1) ≤ n)
  let F := fun z => c * (n - z*(z+1)) + 1
  let S := Z.filter (fun z => ∀ p ∈ (F z).primeFactors, p % 4 = 3 → F z < p^5)
  Z.card ≤ Nat.log 2 n * S.card

-- An upper estimate on incidences, counting distinct large primes even
-- when they divide to even order. There is no valuation test in either step.
def H2 : Prop := ∀ n : ℕ, 2000 < n → ∀ c : ℕ, c = 4 ∨ c = 8 →
  let Z := (range (n+1)).filter (fun z => PP z ∧ z*(z+1) ≤ n)
  let F := fun z => c * (n - z*(z+1)) + 1
  let S := Z.filter (fun z => ∀ p ∈ (F z).primeFactors, p % 4 = 3 → F z < p^5)
  10 * (∑ z ∈ S, ((F z).primeFactors.filter (fun p => p % 4 = 3 ∧ F z < p^5)).card)
    ≤ 19 * S.card

theorem main : H1 → H2 → OMA.R_oeis_a264025_R1_H2_R1.H3 := by
  intro lower upper n hn c hc
  let Z := (range (n+1)).filter (fun z => PP z ∧ z*(z+1) ≤ n)
  let F := fun z => c * (n - z*(z+1)) + 1
  let S := Z.filter (fun z => ∀ p ∈ (F z).primeFactors, p % 4 = 3 → F z < p^5)
  have inZ : 2 ∈ Z := mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl Nat.prime_two,by omega⟩
  have pos : 0 < S.card := by
    have h : Z.card ≤ Nat.log 2 n * S.card := lower n hn c hc
    have g := card_pos.mpr ⟨2,inZ⟩
    by_contra! fail
    rw [show S.card = 0 by omega,mul_zero] at h
    omega
  have bound := countGood S F (by
    intro z _
    unfold F
    rcases hc with rfl | rfl <;> omega)
    (fun _ hz => (mem_filter.mp hz).2) (upper n hn c hc)
  have ok := Nat.pos_of_mul_pos_left (pos.trans_le bound)
  obtain ⟨z,hz⟩ := card_pos.mp ok
  obtain ⟨s,g⟩ := mem_filter.mp hz
  have zprop := (mem_filter.mp (mem_filter.mp s).1).2
  exact ⟨z,zprop.1,zprop.2,g⟩

end OMA.R_oeis_a264025_R1_H2_R1_H3_R1
