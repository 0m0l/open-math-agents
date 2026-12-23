import OMAReductions.R_oeis_a100351_R1

/-! A semiprime divisible by a prime square equals that square.  The powers of
two hit every unit modulo 9 and 25 and every lift of 1, 2, and 4 modulo 7
to a residue modulo 49.  These certificates leave four classes modulo 105
before the original modulo-four condition is imposed. -/

namespace OMA.R_oeis_a100351_R1_H1_R1

open OMA.S_oeis_a100351

private lemma square_eq {p m : ℕ} (hp : p.Prime) (hm : IsSemiprime m)
    (hd : p * p ∣ m) : m = p * p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hm
  have h := hp.dvd_mul.mp (dvd_trans (dvd_mul_right p p) hd)
  rcases h with h | h
  · have ea : p = a := (Nat.prime_dvd_prime_iff_eq hp ha).mp h
    subst a
    have eb := (Nat.prime_dvd_prime_iff_eq hp hb).mp
      ((Nat.dvd_of_mul_dvd_mul_left hp.pos hd) : p ∣ b)
    rw [eb]
  · have eb : p = b := (Nat.prime_dvd_prime_iff_eq hp hb).mp h
    subst b
    rw [Nat.mul_comm a p] at hd ⊢
    have ea := (Nat.prime_dvd_prime_iff_eq hp ha).mp
      ((Nat.dvd_of_mul_dvd_mul_left hp.pos hd) : p ∣ a)
    rw [ea]

private lemma exclude_square {n p : ℕ} (hp : p.Prime) (small : p * p ≤ 49)
    (large : 2 ^ 21 + 49 < n)
    (qual : ∀ k : ℕ, 0 < k → 2 ^ k < n → IsSemiprime (n - 2 ^ k))
    (hit : ∃ k : Fin 22, 0 < k.val ∧ n % (p*p) = 2 ^ k.val % (p*p)) : False := by
  obtain ⟨k,hk,he⟩ := hit
  have bound : 2 ^ k.val ≤ (2:ℕ)^21 :=
    Nat.pow_le_pow_right (by decide) (by have := k.isLt; omega)
  have le : 2 ^ k.val ≤ n := by omega
  have hd : p*p ∣ n - 2^k.val := (Nat.modEq_iff_dvd' le).mp he.symm
  have eq := square_eq hp (qual _ hk (by omega)) hd
  omega

def H1 : Prop :=
  {n : ℕ | (∀ k : ℕ, 0 < k → 2 ^ k < n → IsSemiprime (n - 2 ^ k)) ∧
    n % 4 = 1 ∧ 105 ∣ n}.Finite

def H2 : Prop :=
  {n : ℕ | (∀ k : ℕ, 0 < k → 2 ^ k < n → IsSemiprime (n - 2 ^ k)) ∧
    n % 4 = 1 ∧ 15 ∣ n ∧ n % 7 ∈ ([3,5,6] : List ℕ)}.Finite

section

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a100351_R1.H1 := by
  intro h1 h2
  apply (((Set.finite_Iic (2 ^ 21 + 49 : ℕ)).union h1).union h2).subset
  rintro n ⟨qual,h4,_⟩
  by_cases sm : n ≤ 2^21+49
  · exact Or.inl (Or.inl sm)
  have cert3 : ∀ r : Fin 9, r.val % 3 ≠ 0 → ∃ k : Fin 22, 0 < k.val ∧ r.val = 2^k.val % 9 := by decide +kernel
  have cert5 : ∀ r : Fin 25, r.val % 5 ≠ 0 → ∃ k : Fin 22, 0 < k.val ∧ r.val = 2^k.val % 25 := by decide +kernel
  have cert7 : ∀ r : Fin 49, r.val % 7 ∈ ([1,2,4] : List ℕ) → ∃ k : Fin 22, 0 < k.val ∧ r.val = 2^k.val % 49 := by decide +kernel
  have h3 : n % 3 = 0 := by
    by_contra hn
    exact exclude_square (p:=3) (by decide) (by decide) (by omega) qual
      (cert3 ⟨n%9,by omega⟩ (by change n%9%3 ≠ 0; rwa [Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)]))
  have h5 : n % 5 = 0 := by
    by_contra hn
    exact exclude_square (p:=5) (by decide) (by decide) (by omega) qual
      (cert5 ⟨n%25,by omega⟩ (by change n%25%5 ≠ 0; rwa [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 25)]))
  have d15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_of_mod_eq_zero h5)
  by_cases hz : n % 7 = 0
  · exact Or.inl (Or.inr ⟨qual,h4,(by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd d15 (Nat.dvd_of_mod_eq_zero hz)⟩)
  · apply Or.inr
    refine ⟨qual,h4,d15,?_⟩
    by_contra hn
    apply exclude_square (p:=7) (by decide) (by decide) (by omega) qual
    apply cert7 ⟨n%49,by omega⟩
    change n%49%7 ∈ ([1,2,4] : List ℕ)
    rw [Nat.mod_mod_of_dvd n (by decide : 7 ∣ 49)]
    have split7 : ∀ r : Fin 7, r.val ≠ 0 → r.val ∉ ([3,5,6] : List ℕ) → r.val ∈ ([1,2,4] : List ℕ) := by decide
    exact split7 ⟨n%7,Nat.mod_lt _ (by decide)⟩ hz hn

end

end OMA.R_oeis_a100351_R1_H1_R1

