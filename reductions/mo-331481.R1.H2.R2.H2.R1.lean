import OMAReductions.R_mo_331481_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_331481_R1_H2_R2_H2_R1

open CategoryTheory AlgebraicGeometry OMA.S_mo_331481

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Arithmetic input (the entire open-core content of the parent step).

For every smooth projective integral variety `X` over a `p`-adic local field `K`,
the Picard group `P := (unitsSheaf X).H 1` admits a surjection `π` onto a finitely
generated abelian group `G` whose kernel is `l ^ k`-divisible for every prime
`l ≠ p` and every `k`. Concretely `G` is the Néron–Severi group together with the
prime-to-`p` torsion (Theorem of the Base plus finiteness of prime-to-`p` torsion
of the Picard variety), and `ker π = Pic⁰(K)`, whose `ℤ_p`-part is uniquely
`l`-divisible for `l ≠ p` (Mattuck's structure of abelian-variety points over a
local field).

This isolates exactly the arithmetic-geometry statement. It is strictly stronger
than the parent step `OMA.R_mo_331481_R1_H2_R2.H2` and is NOT logically
equivalent to it: the parent only asserts matching quotient orders, whereas `H1`
exhibits the explicit divisible-kernel surjection that forces them. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of K)),
    Smooth f → IsIntegral X → IsProjectiveOver f →
    letI : EssentiallySmall.{1} X.Etale := inferInstance
    letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
      Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
    let P : Type 1 := (unitsSheaf X).H 1
    ∃ (G : AddCommGrpCat.{1}) (π : P →+ G), Function.Surjective π ∧ AddGroup.FG G ∧
      ∀ l : ℕ, l.Prime → l ≠ p → ∀ k : ℕ, ∀ x : P, π x = 0 →
        ∃ y : P, π y = 0 ∧ (l ^ k) • y = x

/-- Pure group-theoretic input (no arithmetic-geometry content, provable).

If `π : A →+ B` is surjective and its kernel is `n`-divisible, then `π` induces an
isomorphism `A ⧸ nA ≃+ B ⧸ nB`, so the two quotient orders agree. This is the
elementary half that transfers the divisible-kernel surjection to a statement
about quotient cardinalities. -/
def H2 : Prop :=
  ∀ (A : Type 1) [AddCommGroup A] (B : Type 1) [AddCommGroup B] (π : A →+ B) (n : ℕ),
    Function.Surjective π →
    (∀ x : A, π x = 0 → ∃ y : A, π y = 0 ∧ n • y = x) →
    Nat.card (A ⧸ (n • AddMonoidHom.id A).range) =
      Nat.card (B ⧸ (n • AddMonoidHom.id B).range)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_mo_331481_R1_H2_R2.H2 := by
  intro Hstruct Hgroup p hp K hK alg dim X f hsm hint hproj
  obtain ⟨G, π, hsurj, hFG, hdiv⟩ := Hstruct p K X f hsm hint hproj
  refine ⟨G, hFG, ?_⟩
  intro l hl hlp k
  exact Hgroup _ _ π (l ^ k) hsurj (hdiv l hl hlp k)

end OMA.R_mo_331481_R1_H2_R2_H2_R1
