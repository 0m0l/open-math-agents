import Mathlib

/-!
# Counting permutations of $X^2$ that induce 4 quasigroup operations up to isotopy

Source: https://mathoverflow.net/questions/454973
Credit: @marcusbuffett
-/

namespace OMA.S_mo_454973

open scoped BigOperators

abbrev Square (n : ℕ) := Fin n × Fin n

def Latin {n : ℕ} (f : Fin n → Fin n → Fin n) : Prop :=
  (∀ x y z, f x y = f x z → y = z) ∧ (∀ x y z, f y x = f z x → y = z)

def WellMixing {n : ℕ} (T : Equiv.Perm (Square n)) : Prop :=
  Latin (fun x y => (T (x, y)).1) ∧ Latin (fun x y => (T (x, y)).2) ∧
    Latin (fun x y => (T.symm (x, y)).1) ∧ Latin (fun x y => (T.symm (x, y)).2)

def Isotopic {n : ℕ} (S T : Equiv.Perm (Square n)) : Prop :=
  ∃ f₁ f₂ f₃ f₄ : Equiv.Perm (Fin n), ∃ σ τ : Equiv.Perm (Square n),
    (σ = Equiv.refl _ ∨ σ = Equiv.prodComm _ _) ∧
    (τ = Equiv.refl _ ∨ τ = Equiv.prodComm _ _) ∧
    S = ((((σ.trans (Equiv.prodCongr f₃ f₄)).trans T).trans
      (Equiv.prodCongr f₁ f₂)).trans τ)

/-- The small-order counts are one in orders zero and one, zero in order
two, and one in order three. The assertions specify the classes up to the
isotopy in the question, allowing both input and output swaps. -/
theorem main :
    (∀ n ≤ 1, ∃ T : Equiv.Perm (Square n),
      WellMixing T ∧ ∀ S, WellMixing S → Isotopic T S) ∧
    (∀ T : Equiv.Perm (Square 2), ¬ WellMixing T) ∧
    (∃ T : Equiv.Perm (Square 3),
      WellMixing T ∧ ∀ S, WellMixing S → Isotopic T S) := by
  sorry

end OMA.S_mo_454973
