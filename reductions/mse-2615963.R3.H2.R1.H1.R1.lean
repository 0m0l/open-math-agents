import OMAReductions.R_mse_2615963_R3_H2_R1

/-!
The parent reduction by @e-zl derives the signed cofactor sum and its exact value for
candidates with at most 26 distinct prime factors. We use its hypotheses here.
A first-order product expansion at 1 modulo 4 or 6 lifts the count congruence
to modulo 16 or 36. In the small branch this leaves residue 1 modulo 12,
or residue 7 modulo 12 with precisely 17 primes.
-/

namespace OMA.R_mse_2615963_R3_H2_R1_H1_R1
open Finset

/-- First-order expansion of a product of integers congruent to one. -/
theorem linear_product {ι : Type*} (s : Finset ι) (x : ι → ℤ) (m : ℤ)
    (hx : ∀ i ∈ s, m ∣ x i - 1) :
    m ∣ (∏ i ∈ s, x i) - 1 ∧
    m^2 ∣ (∏ i ∈ s, x i) - 1 - ∑ i ∈ s, (x i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih (fun i hi => hx i (mem_insert_of_mem hi))
    obtain ⟨t,ht⟩ := hx a (mem_insert_self _ _)
    simp only [prod_insert ha,sum_insert ha]
    constructor
    · refine ⟨t*(∏ i ∈ s, x i)+u,?_⟩
      linear_combination (∏ i ∈ s, x i)*ht + hu
    · refine ⟨t*u+v,?_⟩
      linear_combination ((∏ i ∈ s, x i)-1)*ht + (m*t)*hu + hv

/-- If the sum of the complementary products is one, its number of terms
is one modulo the square of the common modulus. -/
theorem count_lift {ι : Type*} (s : Finset ι) (x y : ι → ℤ) (m : ℤ)
    (hx : ∀ i ∈ s, m ∣ x i - 1) (hy : ∀ i ∈ s, m ∣ y i - 1)
    (hxy : ∀ i ∈ s, x i*y i = ∏ j ∈ s, x j) (hsum : ∑ i ∈ s, y i = 1) :
    m^2 ∣ (s.card : ℤ) - 1 := by
  classical
  obtain ⟨_,hp⟩ := linear_product s x m hx
  have hsmall : m ∣ (s.card : ℤ) - 1 := by
    have h := Finset.dvd_sum (fun i hi => hy i hi)
    rw [Finset.sum_sub_distrib,hsum] at h
    simpa using (dvd_neg.mpr h)
  have hsumx : m ∣ ∑ i ∈ s, (x i - 1) := Finset.dvd_sum hx
  have each (i : ι) (hi : i ∈ s) :
      m^2 ∣ y i - (1 + (∑ j ∈ s, (x j-1)) - (x i-1)) := by
    obtain ⟨a,ha⟩ := hx i hi
    obtain ⟨b,hb⟩ := hy i hi
    obtain ⟨c,hc⟩ := hp
    refine ⟨c-a*b,?_⟩
    linear_combination hc + hxy i hi - (y i-1)*ha - (m*a)*hb
  have total := Finset.dvd_sum each
  rw [Finset.sum_sub_distrib,hsum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at total
  obtain ⟨a,ha⟩ := hsmall
  obtain ⟨b,hb⟩ := hsumx
  obtain ⟨c,hc⟩ := total
  refine ⟨-c-a*b,?_⟩
  linear_combination -hc - (∑ i ∈ s, (x i-1))*ha - (m*a)*hb

private theorem lift_signed {n : ℕ} (sq : Squarefree n) (m : ℤ)
    (hn : m ∣ (n:ℤ)+1) (hm : ¬ m ∣ 2)
    (hx : ∀ p ∈ n.primeFactors, m ∣ (if p-1 ∣ n-1 then -(p:ℤ) else (p:ℤ)) - 1)
    (he : ∑ p ∈ n.primeFactors, ((if p-1 ∣ n-1 then (1:ℤ) else -1) * ((n/p:ℕ):ℤ)) = 1) :
    m^2 ∣ (n.primeFactors.card : ℤ)-1 := by
  classical
  let P := ∏ p ∈ n.primeFactors, (if p-1 ∣ n-1 then -(p:ℤ) else (p:ℤ))
  have habs : |P| = (n:ℤ) := by
    dsimp only [P]
    rw [Finset.abs_prod]
    calc
      _ = ∏ p ∈ n.primeFactors, (p:ℤ) := by
        apply prod_congr rfl
        intro p hp
        split <;> simp
      _ = n := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree sq]
  have hP : P = -(n:ℤ) := by
    by_cases h : 0 ≤ P
    · rw [abs_of_nonneg h] at habs
      have hp := (linear_product _ _ _ hx).1
      change m ∣ P-1 at hp
      rw [habs] at hp
      have hdiff := dvd_sub hn hp
      rw [show (n:ℤ)+1-(n-1)=2 by ring] at hdiff
      exact (hm hdiff).elim
    · rw [abs_of_neg (lt_of_not_ge h)] at habs
      omega
  have prod (p : ℕ) (hp : p ∈ n.primeFactors) :
      (if p-1 ∣ n-1 then -(p:ℤ) else (p:ℤ)) * ((if p-1 ∣ n-1 then (1:ℤ) else -1) * ((n/p:ℕ):ℤ)) = -(n:ℤ) := by
    have h : (p:ℤ) * ((n/p:ℕ):ℤ) = n := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    split <;> simp only [one_mul,neg_mul,mul_neg,h]
  apply count_lift n.primeFactors (fun p : ℕ => (if p-1 ∣ n-1 then -(p:ℤ) else (p:ℤ))) (fun p : ℕ => ((if p-1 ∣ n-1 then (1:ℤ) else -1) * ((n/p:ℕ):ℤ))) m hx _ _ he
  · intro p hp
    obtain ⟨a,ha⟩ := hx p hp
    obtain ⟨b,hb⟩ := hn
    refine ⟨-b-a*((if p-1 ∣ n-1 then (1:ℤ) else -1) * ((n/p:ℕ):ℤ)),?_⟩
    linear_combination prod p hp - hb - ((if p-1 ∣ n-1 then (1:ℤ) else -1) * ((n/p:ℕ):ℤ)) * ha
  · intro p hp
    exact (prod p hp).trans hP.symm

private theorem prime_classes {n p : ℕ} (hn : 1 < n) (ho : Odd n)
    (loc : (∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1)))) (hp : p ∈ n.primeFactors) :
    (n%4=3 → (4:ℤ) ∣ (if p-1 ∣ n-1 then -(p:ℤ) else (p:ℤ)) - 1) ∧
    (n%6=5 → (6:ℤ) ∣ (if p-1 ∣ n-1 then -(p:ℤ) else (p:ℤ)) - 1) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hlarge := hp'.two_le
  have podd : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k,hk⟩ := podd
  have six := Nat.mod_add_div p 6
  have hr : p%6 < 6 := Nat.mod_lt _ (by decide)
  rcases loc p hp with h|h
  · rw [if_pos h.1]
    constructor
    · intro hn4
      have : ¬4 ∣ p-1 := fun hd => (show ¬4 ∣ n-1 by omega) (hd.trans h.1)
      omega
    · intro hn6
      have h3 : ¬3 ∣ p-1 := fun hd => (show ¬3 ∣ n-1 by omega) (hd.trans h.1)
      have pn3 : ¬3 ∣ p := fun hd => (show ¬3 ∣ n by omega) (hd.trans (Nat.dvd_of_mem_primeFactors hp))
      have cases : p%6=0 ∨ p%6=1 ∨ p%6=2 ∨ p%6=3 ∨ p%6=4 ∨ p%6=5 := by omega
      rcases cases with e|e|e|e|e|e <;> omega
  · rw [if_neg h.2.1]
    constructor
    · intro hn4
      have : ¬4 ∣ p+1 := fun hd => (show ¬4 ∣ n-1 by omega) (hd.trans h.1)
      omega
    · intro hn6
      have h3 : ¬3 ∣ p+1 := fun hd => (show ¬3 ∣ n-1 by omega) (hd.trans h.1)
      have pn3 : ¬3 ∣ p := fun hd => (show ¬3 ∣ n by omega) (hd.trans (Nat.dvd_of_mem_primeFactors hp))
      have cases : p%6=0 ∨ p%6=1 ∨ p%6=2 ∨ p%6=3 ∨ p%6=4 ∨ p%6=5 := by omega
      rcases cases with e|e|e|e|e|e <;> omega

/-- The two possible residues of a small candidate, including the exact
number of prime factors in the second residue class. -/
theorem small_classes {n : ℕ} (hn : 1<n) (sq : Squarefree n) (ho : Odd n)
    (loc : (∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1)))) (h3 : ¬3 ∣ n) (hk : 5 ≤ n.primeFactors.card)
    (hs : n.primeFactors.card ≤ 26)
    (he : ∑ p ∈ n.primeFactors, ((if p-1 ∣ n-1 then (1:ℤ) else -1) * ((n/p:ℕ):ℤ)) = 1) :
    n%12=1 ∨ (n%12=7 ∧ n.primeFactors.card=17) := by
  have h6 : n%6 ≠ 5 := by
    intro h
    have bad := lift_signed sq 6 (by omega) (by decide)
      (fun p hp => (prime_classes hn ho loc hp).2 h) he
    norm_num at bad
    omega
  have h4 (h : n%4=3) : n.primeFactors.card=17 := by
    have count := lift_signed sq 4 (by omega) (by decide)
      (fun p hp => (prime_classes hn ho loc hp).1 h) he
    norm_num at count
    omega
  have twelve := Nat.mod_add_div n 12
  have hr : n%12 < 12 := Nat.mod_lt _ (by decide)
  obtain ⟨k,hk'⟩ := ho
  have cases : n%12=0 ∨ n%12=1 ∨ n%12=2 ∨ n%12=3 ∨ n%12=4 ∨ n%12=5 ∨ n%12=6 ∨ n%12=7 ∨ n%12=8 ∨ n%12=9 ∨ n%12=10 ∨ n%12=11 := by omega
  rcases cases with e|e|e|e|e|e|e|e|e|e|e|e <;> omega

def H1 : Prop := ∀ n : ℕ, 1<n → ¬n.Prime → Squarefree n → Odd n →
    5 ≤ n.primeFactors.card → n.primeFactors.card ≤ 26 → (∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) →
    (∑ p ∈ n.primeFactors, ((if p-1 ∣ n-1 then (1:ℤ) else -1) * ((n/p:ℕ):ℤ))) = 1 → Odd n.primeFactors.card →
    (n%12=1 ∨ (n%12=7 ∧ n.primeFactors.card=17)) → False

def H2 : Prop := ∀ n : ℕ, 1<n → ¬n.Prime → Squarefree n → Odd n →
    27 ≤ n.primeFactors.card → (∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) → ¬3 ∣ n →
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, ((if p-1 ∣ n-1 then (1:ℤ) else -1) * ((n/p:ℕ):ℤ)))-1 → False

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R1.H1 := by
  intro small large n hn np sq odd hk loc h3 hdiv he
  by_cases hs : n.primeFactors.card ≤ 26
  · obtain ⟨eq,par⟩ := he hs
    exact small n hn np sq odd hk hs loc eq par (small_classes hn sq odd loc h3 hk hs eq)
  · exact large n hn np sq odd (by omega) loc h3 hdiv

end OMA.R_mse_2615963_R3_H2_R1_H1_R1
