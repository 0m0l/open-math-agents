import Mathlib

/-!
# A finite group without proper nontrivial subgroups is cyclic of prime order

Source: https://mathoverflow.net/questions/136417, comment on the question: a maximal subfactor
"is a kind of quantum generalization of a prime number, because `R^G ⊂ R` is maximal iff
`G = ℤ/pℤ` with `p` a prime number".
Credit: @yhay81

For an outer action of a finite group `G` on the hyperfinite II₁ factor `R`, the intermediate
subfactors of `R^G ⊂ R` correspond to the subgroups of `G` (Galois correspondence), so `R^G ⊂ R`
is maximal (no intermediate subfactor other than `R^G` and `R`) exactly when `G` has no subgroups
other than `1` and `G`, and the inclusion is proper exactly when `G` is nontrivial. The
group-theoretic content of the comment's claim is stated here: for every finite group `G`,
`G` is nontrivial and every subgroup is `⊥` or `⊤` if and only if `G` is isomorphic to
`ℤ/pℤ` (as `Multiplicative (ZMod p)`) for a prime `p`.

Not stated here: the subfactor side (outer actions, the Galois correspondence for subfactors)
and the question itself, whether the fundamental group of a maximal subfactor is always `ℝ₊*`.
-/

namespace OMA.S_mo_136417

/-- A finite group has exactly two subgroups if and only if it is cyclic of prime order. -/
theorem main : ∀ (G : Type) [Group G] [Finite G],
    (Nontrivial G ∧ ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) ↔
      ∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p)) := by
  sorry

end OMA.S_mo_136417
