import OMAStatements.S_oeis_a230811

/-!
The divisors 3, 5 and 7 impose different branches of the strong test.
After sieving all six positions there are just ten possible starts modulo
2520. In particular at least three positions are composite, as the two
multiples of 3 cannot account for the multiple of 5.
-/

namespace OMA.R_oeis_a230811_R1

open OMA.S_oeis_a230811

private theorem sieve :
    ∀ x : Fin 2520, x.val % 2 = 1 →
      (∀ i : Fin 6, let n := x.val + 2*i.val
        (3 ∣ n → (n % 8 = 1 ∨ n % 8 = 3) ∧ ¬ 9 ∣ n ∧ ¬ 5 ∣ n) ∧
        (5 ∣ n → n % 4 = 1) ∧
        (7 ∣ n → n % 3 = 1 ∧ (n % 8 = 1 ∨ n % 8 = 7) ∧ ¬ 5 ∣ n)) →
      x.val ∈ ({121,839,841,843,1199,1343,1559,1561,1563,1703} : Finset ℕ) := by
  decide +kernel

def H1 : Prop :=
  ∀ n : ℕ, n.Prime ∨ IsSPSP2 n →
    (3 ∣ n → (n % 8 = 1 ∨ n % 8 = 3) ∧ ¬ 9 ∣ n ∧ ¬ 5 ∣ n) ∧
    (5 ∣ n → n % 4 = 1 ∧ ¬ 25 ∣ n) ∧
    (7 ∣ n → n % 3 = 1 ∧ (n % 8 = 1 ∨ n % 8 = 7) ∧ ¬ 5 ∣ n)

def H2 : Prop :=
  ∀ x : ℕ, x % 2520 ∈ ({121,839,841,843,1199,1343,1559,1561,1563,1703} : Finset ℕ) →
    ¬ 25 ∣ x → ¬ 25 ∣ x+2 → ¬ 25 ∣ x+4 → ¬ 25 ∣ x+6 → ¬ 25 ∣ x+8 → ¬ 25 ∣ x+10 →
    ∃ i < 6, ¬ (x+2*i).Prime ∧ ¬ IsSPSP2 (x+2*i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230811.main := by
  rintro localTest clear ⟨x,odd,run⟩
  have rule (i : ℕ) (hi : i < 6) := localTest _ (run i hi)
  have no (i : ℕ) (hi : i < 6) : ¬ 25 ∣ x+2*i := by
    intro h
    exact ((rule i hi).2.1 (dvd_trans (by decide : 5 ∣ 25) h)).2 h
  have ok : x % 2520 ∈ ({121,839,841,843,1199,1343,1559,1561,1563,1703} : Finset ℕ) := by
    apply sieve ⟨x%2520, Nat.mod_lt _ (by decide)⟩
    · have h := Nat.odd_iff.mp odd
      dsimp
      omega
    intro i
    dsimp
    obtain ⟨a,b,c⟩ := rule i i.isLt
    refine ⟨?_,?_,?_⟩
    · intro h
      have hh := a (by omega)
      omega
    · intro h
      have hh := (b (by omega)).1
      omega
    · intro h
      have hh := c (by omega)
      omega
  obtain ⟨i,hi,np,ns⟩ := clear x ok (by simpa using no 0 (by decide)) (no 1 (by decide))
    (no 2 (by decide)) (no 3 (by decide)) (no 4 (by decide)) (no 5 (by decide))
  exact (run i hi).elim np ns

end OMA.R_oeis_a230811_R1
