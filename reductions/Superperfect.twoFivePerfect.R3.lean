import FormalConjectures.Wikipedia.Superperfectnumbers
import Mathlib

/-!
# A finite exclusion and a test using only two cores

H1 excludes every positive input through 2^64 by following forced prime powers.
H2 recovers each possible input from two cores. A core retains the full power
of two and the odd primes of multiplicity at least two. The squarefree parts
are uniquely determined by the two cores because the odd factors of p+1 are
smaller than p for each odd prime p. H3 is the remaining bound on recovered
inputs. Its test involves only the cores and their divisor sums.

Joint with Codex 4e1cd5b1. The elimination of odd primes of multiplicity one
was inspired by the desk observation of wzwzwz9394.
-/
namespace OMA.R_Superperfect_twoFivePerfect_R3
open ArithmeticFunction

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 2^64 → sigma 1 (sigma 1 k) ≠ 5*k

def H2 : Prop :=
  ∀ (m : ℕ) (_ : 0 < m) (n : ℕ),
  (0 < n ∧ sigma 1 (sigma 1 n) = m*n) ↔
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
      B.Coprime (y/e) ∧ Odd (y/e) ∧ Squarefree (y/e) ∧
      n = A * (x/d)

def H3 : Prop :=
  let m : ℕ := 5
  let G := fun n : ℕ => (n.primeFactorsList.map fun p => if p = 2 then 1 else p + 1).prod
  let F := fun n : ℕ => ∏ j ∈ Finset.range n, G^[2*j] n
  let L := fun n : ℕ => G (F n)
  let Core := fun a : ℕ => ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a → p^2 ∣ a
  ∀ A B : ℕ, 0 < A → 0 < B → Core A → Core B →
    let x := F (sigma 1 B) * L (sigma 1 A)
    let y := F (sigma 1 A) * L (sigma 1 B)
    let d := F (m*A) * L B
    let e := F B * L (m*A)
    d ∣ x ∧ e ∣ y ∧
      A.Coprime (x/d) ∧ Odd (x/d) ∧ Squarefree (x/d) ∧
      B.Coprime (y/e) ∧ Odd (y/e) ∧ Squarefree (y/e) →
      A * (x/d) ≤ 2^64

theorem main : H1 → H2 → H3 → type_of% @Superperfect.twoFivePerfect := by
  intro small recover bound ⟨n, hn, he⟩
  change sigma 1 (sigma 1 n) = 5*n at he
  obtain ⟨A,B,ha,hb,hca,hcb,hd,he',hc,ho,hs,hc',ho',hs',eq⟩ :=
    (recover 5 (by decide) n).mp ⟨hn,he⟩
  have le := bound A B ha hb hca hcb ⟨hd,he',hc,ho,hs,hc',ho',hs'⟩
  exact small n hn (eq.symm ▸ le) he

end OMA.R_Superperfect_twoFivePerfect_R3
