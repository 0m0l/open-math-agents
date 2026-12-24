import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic

/-!
Source: https://mathoverflow.net/questions/78045
Credit: @Kay0k1

Group induction for the closed direct factor P in P times C2.
In the two coset model P acts diagonally and the involution swaps the
coordinates. Sum and difference give the trivial and sign extensions.
We compute the entire commutant in these coordinates and its center
when the original commutant has scalar center (factoriality). In particular
induction need not remain factorial even for a type II_1 input. Each
extension has the original commutant, so the two factors retain its type.
The computation uses bounded complex operators, without dimension or
irreducibility assumptions. It concerns group induction, not a general
enveloping algebra construction or a connected simple ambient group.
-/
namespace OMA.S_mo_78045

variable {P H : Type} [Group P] [NormedAddCommGroup H] [NormedSpace ℂ H]

abbrev Op (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] := V →L[ℂ] V

def Inter (ρ : P →* Op H) (T : Op H) : Prop :=
  ∀ p x, T (ρ p x) = ρ p (T x)

def Central (C : Op H → Prop) (T : Op H) : Prop :=
  C T ∧ ∀ S, C S → ∀ x, T (S x) = S (T x)

def IndComm (ρ : P →* Op H) (T : Op (H × H)) : Prop :=
  (∀ p x y, T (ρ p x, ρ p y) = (ρ p (T (x,y)).1, ρ p (T (x,y)).2)) ∧
  ∀ x y, T (x,-y) = ((T (x,y)).1,-(T (x,y)).2)

theorem main :
    ∀ (P H : Type) [Group P] [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
      (ρ : P →* Op H),
      (∀ T, Central (Inter ρ) T → ∃ c : ℂ, ∀ x, T x = c • x) →
      Function.Bijective (fun z : H × H => (z.1 + z.2, z.1 - z.2)) ∧
      (∀ T, IndComm ρ T ↔ ∃ A B, Inter ρ A ∧ Inter ρ B ∧
        ∀ x y, T (x,y) = (A x,B y)) ∧
      (∀ T, Central (IndComm ρ) T ↔ ∃ a b : ℂ, ∀ x y, T (x,y) = (a • x,b • y)) ∧
      ∃ T, Central (IndComm ρ) T ∧ ¬ ∃ c : ℂ, ∀ z, T z = c • z := by
  sorry

end OMA.S_mo_78045
