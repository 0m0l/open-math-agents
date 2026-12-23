import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.GroupTheory.Frattini
import Mathlib.Data.Set.Card

/-!
# Reduction Erdos1160.erdos_1160.variants.sum.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1: even vs odd `t`

The parent bounds the non-root automorphism moment off the rank strip or with
large index `[F : K]`, uniformly in the parameter `t`. That family splits into
even `t` (H1) and odd `t` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open CategoryTheory Filter Erdos1160
open scoped commutatorElement

/-- Off-strip or wide moment for even `t`. -/
def H1 : Prop :=
  ∀ t : ℕ, Even t → ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    ¬strip ∨ Nat.card F < 2^(192*((t+1)*1000)) * Nat.card K}^27 * 2^(8*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

/-- Off-strip or wide moment for odd `t`. -/
def H2 : Prop :=
  ∀ t : ℕ, Odd t → ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    ¬strip ∨ Nat.card F < 2^(192*((t+1)*1000)) * Nat.card K}^27 * 2^(8*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro heven hodd t
  rcases Nat.even_or_odd t with h | h
  · exact heven t h
  · exact hodd t h

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
