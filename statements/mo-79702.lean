import Mathlib

/-!
# Unitary unit conjecture for group rings

Source: https://mathoverflow.net/questions/79702 (Joerg Sixt, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "The famous 'unit conjecture' for group rings states that all units of a group ring
`K[G]` are trivial for a field `K` and a torsion-free group `G`. [...] I wonder whether more is
known about unitary units: Given a group homomorphism `w : G → ℤ/2ℤ = {±1}` we can define an
involution on `K[G]` via `g ∈ G ↦ ḡ = w(g) g⁻¹`. The unitary units are those elements `x` of the
group ring with `x̄ x = 1`. Do we know they are trivial for torsion-free groups?"

`main` states the unitary unit conjecture: for every field `K`, every torsion-free group `G`
and every homomorphism `w : G → {±1}`, each `x ∈ K[G]` with `x̄ x = 1` is a trivial unit.

Reading choices, where the source leaves something implicit:
* The involution is the `K`-linear map of `K[G]` that sends `g` to `w(g) g⁻¹`, with `±1` read
  in `K`.
* `G` is torsion-free when no element other than `1` has finite order.
* A trivial unit of `K[G]` is an element `k g` with `k` a nonzero element of `K` and `g ∈ G`.

Status (not part of the statement): no answer was posted. A comment says that these
involutions were introduced by Novikov and that the commenter knows of no results on the
question. Since the question was asked, the unit conjecture itself was disproved (G. Gardam,
"A counterexample to the unit conjecture for group rings", Ann. of Math. 194 (2021)); this is
not recorded on the source page.
-/

namespace OMA.S_mo_79702

universe u v

/-- The involution `x ↦ x̄` of `K[G]`: the `K`-linear map with `ḡ = w(g) g⁻¹`. -/
noncomputable def bar {K : Type u} {G : Type v} [Field K] [Group G] (w : G →* ℤˣ)
    (x : MonoidAlgebra K G) : MonoidAlgebra K G :=
  ∑ g ∈ x.coeff.support, MonoidAlgebra.single g⁻¹ ((((w g : ℤˣ) : ℤ) : K) * x.coeff g)

theorem main :
    ∀ (K : Type u) [Field K] (G : Type v) [Group G], (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) →
      ∀ (w : G →* ℤˣ) (x : MonoidAlgebra K G), bar w x * x = 1 →
        ∃ (k : Kˣ) (g : G), x = MonoidAlgebra.single g (k : K) := by
  sorry

end OMA.S_mo_79702
