import Mathlib

/-!
# The symmetric group on four letters has global breadth 5 and lies in the class H

Source: https://arxiv.org/abs/2506.19675, Theorem 1.4 (i) together with equation (4.1) of its proof
(Seid Kassaw Muhie, Daniele Ettore Otera and Francesco G. Russo, "On the global breadth of finite
groups with nontrivial partitions")

For a finite group G and a divisor k of |G|, the paper considers the Frobenius set
L_k(G) = {x ∈ G : x^k = 1}, the local breadth b_k(G) = |L_k(G)| / k, the global breadth
B(G) = max {b_k(G) : k divides |G|}, and the class H of all finite groups G with
|G| ≤ B(G) (B(G) + 1). Theorem 1.4 (i) says that the symmetric group S_4 belongs to H; the proof
rests on the value B(S_4) = 5 of equation (4.1). Both facts are stated here.

Modelling notes: the notions are defined for an arbitrary finite group (a `Group` with `Fintype`
and `DecidableEq` instances). The local and global breadth are rational numbers; the maximum is
`Finset.sup'` over `Nat.divisors (Fintype.card G)`, which is nonempty as |G| ≠ 0. S_4 is
`Equiv.Perm (Fin 4)`. Parts (ii)-(iv) of Theorem 1.4 (the families PSL(2, q), Sz(q), PGL(2, q)) and
the paper's open problem and conjecture on the class H are not what is stated.
-/

namespace OMA.S_arxiv_2506_19675

/-- The Frobenius set L_k(G) = {x ∈ G : x^k = 1}. -/
def frobeniusSet (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) : Finset G :=
  Finset.univ.filter (fun x => x ^ k = 1)

/-- The local breadth b_k(G) = |L_k(G)| / k. -/
def localBreadth (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) : ℚ :=
  ((frobeniusSet G k).card : ℚ) / (k : ℚ)

/-- The global breadth B(G) = max {b_k(G) : k divides |G|}. -/
def globalBreadth (G : Type) [Group G] [Fintype G] [DecidableEq G] : ℚ :=
  (Nat.divisors (Fintype.card G)).sup' (Nat.nonempty_divisors.mpr Fintype.card_ne_zero)
    (localBreadth G)

/-- Membership in the class H: |G| ≤ B(G) (B(G) + 1). -/
def InClassH (G : Type) [Group G] [Fintype G] [DecidableEq G] : Prop :=
  (Fintype.card G : ℚ) ≤ globalBreadth G * (globalBreadth G + 1)

theorem main :
    globalBreadth (Equiv.Perm (Fin 4)) = 5 ∧ InClassH (Equiv.Perm (Fin 4)) := by
  sorry

end OMA.S_arxiv_2506_19675
