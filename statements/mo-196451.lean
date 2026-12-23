import Mathlib.Init

/-!
Use the context clarified by the author: proper flat family, normal
surface, general fiber P¹ over an algebraically closed ground field.
Work over the local DVR A at the point. A ruled model exists birationally
(Tsen for the generic conic). Elimination of indeterminacy on a smooth
surface gives a sequence Y₀=P¹_A, ..., Yₙ of point blowups and a proper
birational map Yₙ → S. No reducedness assumption on F is needed.

We use the low-degree Leray and divisor exact sequences, written here
on elements. H i is H¹(Yᵢ,O), E i is H⁰ of the higher direct image
R¹ for a point blowup, which vanishes by the standard blowup formula.
Normality gives pushforward of the structure sheaf for Yₙ → S and
hence the injective edge map j. Also H⁰(S,O)=A by Stein factorization.
For multiplication by the uniformizer, exactness identifies equal
restrictions with equal residues and identifies the zero fiber of the
connecting map with the image. We deduce that restriction gives a
bijection from the residue field k to all global functions on F; it
is the constant-function map, hence h⁰=1.
-/
namespace OMA.S_mo_196451

theorem main : ∀ (n : Nat) (H E : Nat → Type)
    (z : ∀ i, H i) (zero : ∀ i, E i)
    (pull : ∀ i, H i → H (i+1)) (edge : ∀ i, H (i+1) → E i),
    (∀ v : H 0, v = z 0) →
    (∀ i, i < n → ∀ e, e = zero i) →
    (∀ i, i < n → pull i (z i) = z (i+1)) →
    (∀ i, i < n → ∀ v, edge i v = zero i → ∃ u, pull i u = v) →
    ∀ (A k V G : Type) (modπ : A → k) (restrict : A → V)
      (delta : V → G) (j : G → H n) (zeroG : G),
    (∀ a b, j a = j b → a = b) →
    (∀ v, delta v = zeroG ↔ ∃ a, restrict a = v) →
    (∀ a b, restrict a = restrict b ↔ modπ a = modπ b) →
    (∀ t, ∃ a, modπ a = t) →
    (∀ v : G, v = zeroG) ∧
    ∃ c : k → V, (∀ a, c (modπ a) = restrict a) ∧
      (∀ s t, c s = c t → s = t) ∧ ∀ v, ∃ t, c t = v := by
  sorry
end OMA.S_mo_196451
