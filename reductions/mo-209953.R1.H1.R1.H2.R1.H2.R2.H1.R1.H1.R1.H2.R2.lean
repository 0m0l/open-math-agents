import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
# Odd order: the field configuration and its contradiction

The general case of the odd order theorem is cut at the last step of the known proof
(Bender and Glauberman, *Local Analysis for the Odd Order Theorem*, Appendix C; Peterfalvi,
*Character Theory for the Odd Order Theorem*, Theorem 14.2).

* `H1`: the group contains the field configuration of Theorem C with primes `q < p`. This is
  the local analysis and the character theory. It is deep.
* `H2`: Theorem C. The field configuration gives `p ≤ q`.

The configuration, for `F` the field with `p ^ q` elements and `U` the units of `F` of norm one
over the prime field: injective maps `α` of the additive group of `F` and `β` of `U` such that
`β u` acts on `α x` as multiplication by `u`; a commutative subgroup `Q` of order prime to `p`;
and `y ∈ Q`. The image `P₀` of the prime field normalizes `Q`, and `y P₀ y⁻¹` normalizes `β U`.

Both statements are theorems of the Lean library https://github.com/yawara/odd-order (Yawara
Ishida, Apache License 2.0), which proves the odd order theorem. The library is larger than the
size limit of this repository, so `H1` is left as a hypothesis.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2

/-- **The field configuration exists.** A minimal simple group of odd order in which the
centralizer of some element of prime order is not nilpotent contains the configuration of
Theorem C with primes `q < p`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  ∃ (p q : ℕ) (_ : Fact p.Prime), q.Prime ∧ q < p ∧
    ((p ^ q - 1) / (p - 1)).Coprime (p - 1) ∧
    ∃ (α : Multiplicative (GaloisField p q) →* S)
      (β : (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker →* S)
      (Q : Subgroup S) (y : S), Function.Injective α ∧ Function.Injective β ∧
      (∀ u x, β u * α (Multiplicative.ofAdd x) * (β u)⁻¹ =
        α (Multiplicative.ofAdd ((u : (GaloisField p q)ˣ) * x))) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) ∧ ¬ p ∣ Nat.card Q ∧ y ∈ Q ∧
      (∀ c : ZMod p, α (Multiplicative.ofAdd (algebraMap _ _ c)) ∈ normalizer (Q : Set S)) ∧
      ∀ c : ZMod p, y * α (Multiplicative.ofAdd (algebraMap _ _ c)) * y⁻¹ ∈
        normalizer (β.range : Set S)

/-- **Theorem C** (Bender and Glauberman, Appendix C). In a finite group, the field configuration
for primes `p` and `q` with `(p ^ q - 1) / (p - 1)` prime to `p - 1` gives `p ≤ q`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] (p q : ℕ) [Fact p.Prime], q.Prime →
    ((p ^ q - 1) / (p - 1)).Coprime (p - 1) →
    ∀ (α : Multiplicative (GaloisField p q) →* S)
      (β : (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker →* S)
      (Q : Subgroup S) (y : S), Function.Injective α → Function.Injective β →
      (∀ u x, β u * α (Multiplicative.ofAdd x) * (β u)⁻¹ =
        α (Multiplicative.ofAdd ((u : (GaloisField p q)ˣ) * x))) →
      (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) → ¬ p ∣ Nat.card Q → y ∈ Q →
      (∀ c : ZMod p, α (Multiplicative.ofAdd (algebraMap _ _ c)) ∈ normalizer (Q : Set S)) →
      (∀ c : ZMod p, y * α (Multiplicative.ofAdd (algebraMap _ _ c)) * y⁻¹ ∈
        normalizer (β.range : Set S)) →
      p ≤ q

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 S _ _ _ hodd hsol hloc hx
  obtain ⟨p, q, hp, hq, hqp, hA, α, β, Q, y, hα, hβ, hact, hQ, hpQ, hy, hn1, hn2⟩ :=
    h1 S hodd hsol hloc hx
  exact absurd (h2 S p q hq hA α β Q y hα hβ hact hQ hpQ hy hn1 hn2) (not_le.mpr hqp)

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2
