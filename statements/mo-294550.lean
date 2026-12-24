import Mathlib

/-!
Source: https://mathoverflow.net/questions/294550
Credit: @Kay0k1

Conditional isogeny test for 1109.a: if the Galois action is transitive on nonzero p-torsion, any stable kernel containing an element of exact p-power order contains the whole p-torsion. No computation of Galois images or unconditional isolation claim.
-/

namespace OMA.S_mo_294550

theorem main :
  ∀ (A G : Type) [AddCommGroup A] (act : G → A → A) (p : ℕ)
    (K : AddSubgroup A), (∀ g x, x ∈ K → act g x ∈ K) →
    (∀ x y : A, x ≠ 0 → p • x = 0 → y ≠ 0 → p • y = 0 → ∃ g, act g x = y) →
    (∀ (n : ℕ) (z : A), z ∈ K → p^n • z ≠ 0 → p^(n+1) • z = 0 →
      ∀ y : A, p • y = 0 → y ∈ K) := by
  sorry

end OMA.S_mo_294550
