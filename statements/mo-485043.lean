import Mathlib

/-!
# Centralizers of regular unipotents in reductive monoids

Source: https://mathoverflow.net/questions/485043
Credit: @qadmium
Conventions: Zariski closure on points, including the relative closure inside the unit group when testing its unipotent radical. No normality is assumed. Closed matrix realizations suffice by Perepechko, arXiv:0809.2356, §1. The unit group is connected and open (Brion, arXiv:0709.1255, p. 1); in characteristic zero its connected closed subgroups are irreducible. For regular unipotents see Bate, Martin and Röhrle, arXiv:2107.01925, §4, before Example 4.1.
-/

namespace OMA.S_mo_485043

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k

abbrev Poly (k : Type) [Field k] (n : ℕ) := MvPolynomial (Fin n × Fin n) k

variable {k : Type} [Field k] {n : ℕ}

noncomputable def value (p : Poly k n) (a : Mat k n) : k :=
  MvPolynomial.eval (fun ij => a ij.1 ij.2) p

def InClosure (S : Set (Mat k n)) (a : Mat k n) : Prop :=
  ∀ p : Poly k n, (∀ b ∈ S, value p b = 0) → value p a = 0

def IrreducibleSet (S : Set (Mat k n)) : Prop :=
  S.Nonempty ∧ ∀ p q : Poly k n,
    (∀ a ∈ S, value p a * value q a = 0) →
      (∀ a ∈ S, value p a = 0) ∨ (∀ a ∈ S, value q a = 0)

variable (M : Submonoid (Mat k n))

def unitMatrix (g : Mˣ) : Mat k n := (g.val : Mat k n)

def ReductiveUnits : Prop :=
  ∀ H : Subgroup Mˣ, H.Normal →
    (∀ h ∈ H, IsNilpotent (unitMatrix M h - 1)) →
    IrreducibleSet (unitMatrix M '' (H : Set Mˣ)) →
    (∀ g : Mˣ, InClosure (unitMatrix M '' (H : Set Mˣ)) (unitMatrix M g) → g ∈ H) →
    H = ⊥

def RegularUnipotent (x : Mˣ) : Prop :=
  IsNilpotent (unitMatrix M x - 1) ∧
    ∀ y : Mˣ, IsNilpotent (unitMatrix M y - 1) →
      InClosure (Set.range (fun g : Mˣ => unitMatrix M (g * x * g⁻¹))) (unitMatrix M y)

theorem main :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (d : ℕ) (A : Submonoid (Mat K d)),
      (∀ a : Mat K d, InClosure (A : Set (Mat K d)) a → a ∈ A) ∧
      IrreducibleSet (A : Set (Mat K d)) ∧ ReductiveUnits A ∧
      ∃ x : Aˣ, RegularUnipotent A x ∧
        ∃ a ∈ A, Commute a (unitMatrix A x) ∧
          ¬ InClosure (unitMatrix A '' {g : Aˣ | Commute g x}) a := by
  sorry

end OMA.S_mo_485043
