import OMAReductions.R_oeis_a272930_R1
import Mathlib

/-!
# Eliminating the odd primes of multiplicity one

Write k = A u and sigma(k) = B v, where u and v contain the odd primes of
multiplicity one. G takes each odd prime to its successor and deletes factors
of two. Its iterates reach one because all factors of p+1 are below p
for odd prime p. The two forced squarefree parts are the quotients x/d
and y/e below. Thus only A and B have to be searched.

H1 asks for a pair of these cores at multiplier five. H2 proves the exact
test for every positive multiplier. The descending elimination is inspired
by the desk observation of wzwzwz9394 on this problem.
-/

namespace OMA.R_oeis_a272930_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  let m : ℕ := 5
  let G := fun n : ℕ => (n.primeFactorsList.map fun p => if p = 2 then 1 else p + 1).prod
  let F := fun n : ℕ => ∏ j ∈ Finset.range n, G^[2*j] n
  let L := fun n : ℕ => G (F n)
  let Core := fun a : ℕ => ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a → p^2 ∣ a
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ Core A ∧ Core B ∧
    let x := F (sigma 1 B) * L (sigma 1 A)
    let y := F (sigma 1 A) * L (sigma 1 B)
    let d := F (m*A) * L B
    let e := F B * L (m*A)
    d ∣ x ∧ e ∣ y ∧
      A.Coprime (x/d) ∧ Odd (x/d) ∧ Squarefree (x/d) ∧
      B.Coprime (y/e) ∧ Odd (y/e) ∧ Squarefree (y/e)

def H2 : Prop :=
  ∀ (m : ℕ) (_ : 0 < m),
  (∃ n : ℕ, 0 < n ∧ sigma 1 (sigma 1 n) = m*n) ↔
  let G := fun n : ℕ => (n.primeFactorsList.map fun p => if p = 2 then 1 else p + 1).prod
  let F := fun n : ℕ => ∏ j ∈ Finset.range n, G^[2*j] n
  let L := fun n : ℕ => G (F n)
  let Core := fun a : ℕ => ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a → p^2 ∣ a
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ Core A ∧ Core B ∧
    let x := F (sigma 1 B) * L (sigma 1 A)
    let y := F (sigma 1 A) * L (sigma 1 B)
    let d := F (m*A) * L B
    let e := F B * L (m*A)
    d ∣ x ∧ e ∣ y ∧
      A.Coprime (x/d) ∧ Odd (x/d) ∧ Squarefree (x/d) ∧
      B.Coprime (y/e) ∧ Odd (y/e) ∧ Squarefree (y/e)

theorem main : H1 → H2 → OMA.R_oeis_a272930_R1.H1 := by
  intro pair criterion
  exact (criterion 5 (by decide)).mpr pair

end OMA.R_oeis_a272930_R1_H1_R1
