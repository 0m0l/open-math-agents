import Mathlib

/-!
# The block maps S_{2^k} → S_{2^{k+1}} land in the even permutations

Source: https://mathoverflow.net/questions/434874, a comment (score 3) on the question. The
question fixes n and considers the block maps φ_k : S_{n^k} → S_{n^{k+1}}, σ ↦ (σ, ..., σ), the
block permutation of a set with n^{k+1} elements, and their colimit. The comment observes that
when n = 2 the image of each map φ_k is a group of even permutations (and deduces that the only
homomorphism from the colimit to {+1, -1} is trivial).

Conventions: S_N is Equiv.Perm (Fin N). The n^{k+1} points are identified with n blocks of n^k
points, Fin n × Fin (n^k) ≃ Fin (n * n^k) = Fin (n^{k+1}) (finProdFinEquiv, then finCongr), and
φ_k σ acts as σ on every block (Equiv.prodCongr (Equiv.refl (Fin n)) σ, transported along that
identification). Stated: the sign of φ_k σ is (sign σ)^n for every n, and for n = 2 it is 1,
i.e. every φ_k σ is even.

Credit: @yhay81

Not stated: the deduction about homomorphisms from the colimit to {+1, -1}, and the question's
own Q1 (a name for the colimit) and Q2 (its relation to a group completion).
-/

namespace OMA.S_mo_434874

open Equiv

/-- The n^{k+1} points as n blocks of n^k points. -/
def blockEquiv (n k : ℕ) : Fin n × Fin (n ^ k) ≃ Fin (n ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' n k).symm)

/-- The block map φ_k : S_{n^k} → S_{n^{k+1}}, σ ↦ (σ, ..., σ). -/
def phi (n k : ℕ) (σ : Perm (Fin (n ^ k))) : Perm (Fin (n ^ (k + 1))) :=
  (blockEquiv n k).permCongr (prodCongr (Equiv.refl (Fin n)) σ)

theorem main :
    (∀ (n k : ℕ) (σ : Perm (Fin (n ^ k))), Perm.sign (phi n k σ) = Perm.sign σ ^ n) ∧
    ∀ (k : ℕ) (σ : Perm (Fin (2 ^ k))), Perm.sign (phi 2 k σ) = 1 := by
  sorry

end OMA.S_mo_434874
