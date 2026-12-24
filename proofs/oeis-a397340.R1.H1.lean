import OMAReductions.R_oeis_a397340_R1

-- Step oeis-a397340.R1.H1: hypothesis H1 of reduction oeis-a397340.R1
-- Credit: @minimumnz

namespace OMA.PrimeRuns
open OMA.S_oeis_a397340 Finset

def can (a : ℕ → ℕ) (n z : ℕ) :=
  Squarefree z ∧ 1 < z ∧ ¬ z.Prime ∧ (∀ i < n, a i ≠ z) ∧
    ∀ i, n = i+1 → ∀ p : ℕ, p.Prime → p ∣ a i →
      ((i ≠ 0 ∧ p ∣ a (i-1)) ↔ ¬p ∣ z)

lemma depend {a b : ℕ → ℕ} {n : ℕ} (same : ∀ i < n, a i = b i) (z : ℕ) :
    can a n z = can b n z := by
  have step {a b : ℕ → ℕ} (e : ∀ i < n, a i = b i) (h : can a n z) : can b n z := by
    obtain ⟨sq,lt,np,old,run⟩ := h
    refine ⟨sq,lt,np,fun i hi => by rw [← e i hi]; exact old i hi,?_⟩
    intro i hn p hp
    rw [← e i (by omega),← e (i-1) (by omega)]
    exact run i hn p hp
  exact propext ⟨step same,step (fun i hi => (same i hi).symm)⟩

-- Carry precisely the unmatched primes. Two larger fresh primes
-- ensure a new composite even if there is nothing to carry.
lemma next (a : ℕ → ℕ) (n : ℕ) (pos : ∀ i < n, 0 < a i) :
    {z | can a n z}.Nonempty := by
  let m := (range n).sup a
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (m+1)
  obtain ⟨r,hr,pr⟩ := Nat.exists_infinite_primes (q+1)
  let T := (a (n-1)).primeFactors.filter fun p => ¬(n-1 ≠ 0 ∧ p ∣ a (n-2))
  let S := insert q (insert r T)
  let z := ∏ p ∈ S, p
  have prime (p : ℕ) (hp : p ∈ S) : p.Prime := by
    simp only [S,mem_insert] at hp
    rcases hp with rfl|rfl|hp
    · exact pq
    · exact pr
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have sq : Squarefree z := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp s hs ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime s hs)).mpr ne)
    exact fun p hp => (prime p hp).squarefree
  have factors : z.primeFactors = S := Nat.primeFactors_prod prime
  have qz : q ∣ z := Nat.dvd_of_mem_primeFactors (by rw [factors];simp [S])
  have rz : r ∣ z := Nat.dvd_of_mem_primeFactors (by rw [factors];simp [S])
  have big := Nat.le_of_dvd (Nat.pos_of_ne_zero sq.ne_zero) qz
  have bnd (i : ℕ) (hi : i < n) : a i ≤ m := le_sup (mem_range.mpr hi)
  refine ⟨z,sq,pq.one_lt.trans_le big,?_,fun i hi => by have := bnd i hi; omega,?_⟩
  · intro hp
    have := (hp.dvd_iff_eq pq.ne_one).mp qz
    have := (hp.dvd_iff_eq pr.ne_one).mp rz
    omega
  · rintro i rfl p hp d
    have hi : i < i+1 := by omega
    have small := (Nat.le_of_dvd (pos i hi) d).trans (bnd i hi)
    have key : p ∈ (a i).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,d,(pos i hi).ne'⟩
    have iff : p ∣ z ↔ p ∈ z.primeFactors := by simp [Nat.mem_primeFactors_of_ne_zero sq.ne_zero,hp]
    rw [iff]
    simp [factors,S,T,show p ≠ q by omega,show p ≠ r by omega,key,
      show i+1-2 = i-1 by omega]

theorem build (a : ℕ → ℕ) (N : ℕ) (ha : ∀ i < N, can a i (a i)) :
    ∃ b : ℕ → ℕ, Valid b ∧ (∀ i < N, b i = a i) ∧
      ∀ i ≥ N, ∀ z, can b i z → b i ≤ z := by
  classical
  let F (i : ℕ) (prev : (j : ℕ) → j < i → ℕ) :=
    if i < N then a i else sInf {z | can (fun j => if h : j < i then prev j h else 0) i z}
  let b := Nat.strongRec (motive := fun _ => ℕ) F
  have rule (i : ℕ) : b i = if i < N then a i else sInf {z | can b i z} := by
    have seteq : {z | can (fun j => if j < i then b j else 0) i z} = {z | can b i z} := by
      ext z
      exact iff_of_eq (depend (fun j hj => if_pos hj) z)
    rw [← seteq]
    simpa only [F,b,dite_eq_ite] using Nat.strongRec_eq (motive := fun _ => ℕ) F i
  have same (i : ℕ) (hi : i < N) : b i = a i := by rw [rule,if_pos hi]
  have ok (i : ℕ) : can b i (b i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [rule]
      split
      · rename_i hi
        rw [depend (a := b) (b := a) (fun j hj => same j (hj.trans hi))]
        exact ha i hi
      · exact Nat.sInf_mem (next b i (fun j hj => Nat.zero_lt_of_lt (ih j hj).2.1))
  refine ⟨b,⟨?_,fun i => ⟨(ok i).1,(ok i).2.1,(ok i).2.2.1⟩,?_⟩,same,?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact ((ok j).2.2.2.1 i h eq).elim
    · exact h
    · exact ((ok i).2.2.2.1 j h eq.symm).elim
  · intro p hp i
    exact (ok (i+1)).2.2.2.2 i rfl p hp
  · intro i hi z hz
    rw [rule,if_neg hi.not_gt]
    exact Nat.sInf_le (s := {z | can b i z}) hz

open OMA.R_oeis_a397340_R1

-- The same construction with an empty prefix justifies existence.
theorem exists_earliest : ∃ b, IsLexEarliest b := by
  obtain ⟨b,v,_,least⟩ := build (fun _ => 0) 0 (by simp)
  refine ⟨b,v,?_⟩
  intro a va n same
  apply least n (Nat.zero_le _)
  rw [depend (a := b) (b := a) (fun i hi => (same i hi).symm)]
  exact valid_available va n

theorem extend (a : ℕ → ℕ) (va : Valid a) (n z : ℕ) (h : can a n z) :
    ∃ b : ℕ → ℕ, Valid b ∧ (∀ i < n, b i = a i) ∧ b n = z := by
  let c (i : ℕ) := if i < n then a i else z
  have hc (i : ℕ) (hi : i < n+1) : can c i (c i) := by
    rw [depend (a := c) (b := a) (fun j hj => if_pos (show j < n by omega))]
    by_cases lt : i < n
    · rw [show c i = a i from if_pos lt]
      exact valid_available va i
    · have e : i = n := by omega
      subst i
      rwa [show c n = z from if_neg (lt_irrefl n)]
  obtain ⟨b,v,s,_⟩ := build c (n+1) hc
  exact ⟨b,v,fun i hi => (s i (by omega)).trans (if_pos hi),
    (s n (by omega)).trans (if_neg (lt_irrefl n))⟩

end OMA.PrimeRuns

theorem OMA.solution : OMA.R_oeis_a397340_R1.H1 := by
  exact OMA.PrimeRuns.extend
