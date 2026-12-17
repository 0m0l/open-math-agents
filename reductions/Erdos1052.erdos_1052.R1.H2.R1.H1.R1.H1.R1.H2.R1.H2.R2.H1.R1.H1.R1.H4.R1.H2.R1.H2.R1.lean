import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1

/-! The odd-exponent balance pays for every exceptional shifted prime factor
from the same set of at most seven primes that consume a factor of three. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1

open Finset

/-- In the symmetric balance the exceptional shifts inject into at most seven
prime denominators, each congruent to two modulo three. -/
def H1 : Prop :=
  ∀ (a : ℕ) (S : Finset ℕ), Odd a → (∀ p ∈ S, p.Prime ∧ p ≠ 3) →
    (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) =
      2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p) →
    (S.filter (fun p => ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2)).card ≤ 7

/-- Bound the ordinary primes congruent to one modulo three whose shifts
have only primes congruent to one modulo three in their odd part. -/
def H2 : Prop :=
  ∃K₀:ℕ, ∀(a q:ℕ)(V:Finset ℕ),
    let K := (q+1)/43
    let P := (K.primeFactors.erase 2).erase 3
    let B (u:ℕ) (W:Finset ℕ) := (2^u+1)*2^19*K*(∏p∈W,(p+1))=2^(u+1)*(3^8*q)*(∏p∈W,p)
    q.Prime → (q=1031 ∨ 2063≤q) → 43∣q+1 → ¬43∣(q+1)/43 → ¬11∣q+1 →
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    Odd a →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    B a V →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ 47∈V) → 
    (q+1=43*2^(K.factorization 2)*3^(K.factorization 3)*(∏r∈P,r) ∧
      (∀r∈P,r∈V ∧ K.factorization r=1 ∧ ¬r∣2^a+1 ∧ ∀p∈V,¬r∣p+1) ∧
      (let m:=P.card-(8-K.factorization 3-(2^a+1).factorization 3); 2^(m*(m+3))≤∏r∈P,r) ∧
      (∀u t:ℕ,14≤u → u<a → a=u*t → Odd t → (∃W⊆V,B u W) ∧ (q∣2^a+1 ↔ q∣2^u+1))) →
    (q∣2^a+1 ∧ q%8≠7 ∧ q≠2^a+1 ∧ 3*q≠2^a+1 ∧
      (Odd a → a.Prime ∧ 2*a∣q-1 ∧ ∃r∈V,r≠q ∧ q*r∣(2^a+1)/3 ∧ 2*a∣r-1) ∧
      (∀h:ℕ,3≤h → 2^h∣a → 2^(h+2)∣q-1) ∧ (1048576∣a → 20384317441≤q)) → (V.filter (fun p => p%3=1 ∧ ¬(∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2))).card ≤ K₀

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  let mixed (p : ℕ) : Prop := ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2
  intro exceptional
  rintro ⟨K, clean⟩
  refine ⟨K + 7, ?_⟩
  intro a q V
  dsimp only
  intro qp sizes edge no43 no11 floor sieve odd ordinary seed bal shifts present ledger direct
  have pureBound := clean a q V qp sizes edge no43 no11 floor sieve odd ordinary seed
    bal shifts present ledger direct
  have fresh : q ∉ V := fun h => (ordinary q h).2.2 rfl
  let S := insert q V
  have prime : ∀ p ∈ S, p.Prime ∧ p ≠ 3 := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact ⟨qp, by rcases sizes with eq | le <;> omega⟩
    · refine ⟨(ordinary _ h).1, ?_⟩
      rintro rfl
      exact (ordinary _ h).2.1 (by decide)
  have normal : (2^a+1)*2^19*(∏ p ∈ S,(p+1)) =
      2^(a+1)*(3^8*43)*(∏ p ∈ S,p) := by
    simp only [S, prod_insert fresh]
    calc
      _ = ((2^a+1)*2^19*(∏ p ∈ V,(p+1)))*(q+1) := by ring
      _ = ((2^a+1)*2^19*(∏ p ∈ V,(p+1)))*(((q+1)/43)*43) := by
        rw [Nat.div_mul_cancel edge]
      _ = 43*((2^a+1)*2^19*((q+1)/43)*(∏ p ∈ V,(p+1))) := by ring
      _ = _ := by rw [bal]; ring
  have total := exceptional a S odd prime normal
  let T := V.filter (fun p => p%3=1)
  have incl : T.filter mixed ⊆ S.filter mixed := by
    intro p hp
    obtain ⟨t, w⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp t).1, w⟩
  have paid := card_le_card incl
  have good : T.filter (fun p => ¬mixed p) = V.filter (fun p => p%3=1 ∧ ¬mixed p) := by
    ext p
    simp [T, and_assoc]
  have part := card_filter_add_card_filter_not (s := T) mixed
  rw [good] at part
  calc
    T.card = (T.filter mixed).card + (V.filter (fun p => p%3=1 ∧ ¬mixed p)).card := part.symm
    _ ≤ 7 + K := Nat.add_le_add (paid.trans total) pureBound
    _ = K + 7 := Nat.add_comm _ _

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
