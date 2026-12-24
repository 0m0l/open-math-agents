import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.Frattini
import Mathlib.Data.Set.Card

/-!
# Reduction Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1: even vs odd `m`

The parent is an eventual upper bound on a class of 2-groups of order `2 ^ m`
(wide class-3 groups off the rank strip). That family splits into even `m` (H1) and odd `m` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

open Filter CategoryTheory Erdos1160
open scoped commutatorElement

/-- Eventual bound for even `m`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
  Even m →
  (96 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} |
    (Nat.card G = 2 ^ m ∧ ¬ commutator G ≤ Subgroup.center G ∧
      ((⊤ : Subgroup G).lowerCentralSeries 2) ≤ Subgroup.center G ∧
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ m ∧ m < 100000000 * (k + 5) ^ 2 + 10000000 ∧
        Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) = 2 ^ k) ∧
    (let F := Subgroup.closure (Set.range fun x : G => x * x);
     let K := Subgroup.closure (Set.range (fun x : F => x.val * x.val) ∪
       Set.range (fun z : F × G => ⁅z.1.val, z.2⁆));
     2 ^ 192000 * Nat.card K < Nat.card F) ∧
    ¬ (let d := Nat.log 2 (frattini G).index;
     1000 * (2 * m - 3 * d) ≤ 2 * d ∧ 1000 * (3 * d - 2 * m) ≤ 2 * d)}).ncard) ^ 27 *
    2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)

/-- Eventual bound for odd `m`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
  Odd m →
  (96 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} |
    (Nat.card G = 2 ^ m ∧ ¬ commutator G ≤ Subgroup.center G ∧
      ((⊤ : Subgroup G).lowerCentralSeries 2) ≤ Subgroup.center G ∧
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ m ∧ m < 100000000 * (k + 5) ^ 2 + 10000000 ∧
        Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) = 2 ^ k) ∧
    (let F := Subgroup.closure (Set.range fun x : G => x * x);
     let K := Subgroup.closure (Set.range (fun x : F => x.val * x.val) ∪
       Set.range (fun z : F × G => ⁅z.1.val, z.2⁆));
     2 ^ 192000 * Nat.card K < Nat.card F) ∧
    ¬ (let d := Nat.log 2 (frattini G).index;
     1000 * (2 * m - 3 * d) ≤ 2 * d ∧ 1000 * (3 * d - 2 * m) ≤ 2 * d)}).ncard) ^ 27 *
    2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro heven hodd
  filter_upwards [heven, hodd] with m hE hO
  rcases Nat.even_or_odd m with h | h
  · exact hE h
  · exact hO h

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
