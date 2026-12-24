import Mathlib

/-!
# Higher Dimensional Local Class Field Theory: Unit Filtration and Unique Sylow Subgroup

Source: https://arxiv.org/abs/2609.34437
(Morten Luders, "Higher dimensional local class field theory": Section 2 classical local
field structure `Kˣ ≃ ℤ × U^{(0)}`, the unit filtration quotients `U^{(0)}/U^{(1)} ≅ kˣ`
and `U^{(i)}/U^{(i+1)} ≅ k` (`i ≥ 1`), and the conclusion that `U^{(1)}` is the unique
`p`-Sylow subgroup of `U^{(0)}`.)

Conventions mapped to Mathlib:
- The valuation splitting `Kˣ ≃* Multiplicative ℤ × v.ker` is stated for any field `K`,
  group homomorphism `v : Kˣ →* Multiplicative ℤ`, and uniformizer `π : Kˣ` with
  `v π = Multiplicative.ofAdd 1`.
- Finite residue field orders are proved for any finite field `k` of characteristic `p`:
  `Nat.Coprime p (Fintype.card kˣ)` and `IsPGroup p (Multiplicative k)`.
- Uniqueness of a normal Sylow `p`-subgroup and the finite-filtration tower induction
  (`U 1` is the unique Sylow `p`-subgroup of `U 0` whenever `p` is coprime to `|U 0 / U 1|`
  and each successive quotient `U (i+1) / U (i+2)` is a `p`-group down to `U (m+1) = ⊥`)
  use Mathlib's `IsPGroup` and `Sylow`.

Not stated:
- Artin's local reciprocity map, Nakayama-Tate duality, higher Chow groups, Milnor K-theory,
  Kato-Saito / Jannsen-Saito / Forre higher dimensional reciprocity (Theorem `theorem_main_intro`),
  and the conjecture on `p`-coefficients.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2609_34437

open scoped Classical

def MainClaim : Prop :=
  (∀ (K : Type) [Field K] (v : Kˣ →* Multiplicative ℤ) (π : Kˣ),
    v π = Multiplicative.ofAdd (1 : ℤ) →
    Nonempty (Kˣ ≃* Multiplicative ℤ × v.ker)) ∧
  (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p],
    Nat.Coprime p (Fintype.card kˣ) ∧
    IsPGroup p (Multiplicative k)) ∧
  (∀ (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] (P : Subgroup G) [P.Normal],
    IsPGroup p P →
    Nat.Coprime p (Fintype.card (G ⧸ P)) →
    ∀ Q : Sylow p G, Q.toSubgroup = P) ∧
  (∀ (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] (m : ℕ)
    (U : ℕ → Subgroup G) [∀ i : ℕ, (U i).Normal],
    U 0 = ⊤ →
    U (m + 1) = ⊥ →
    (∀ i : ℕ, U (i + 1) ≤ U i) →
    Nat.Coprime p (Fintype.card (G ⧸ U 1)) →
    (∀ i : ℕ, i < m →
      IsPGroup p ((U (i + 1)) ⧸ (U (i + 2)).subgroupOf (U (i + 1)))) →
    IsPGroup p (U 1) ∧ ∀ Q : Sylow p G, Q.toSubgroup = U 1)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2609_34437
