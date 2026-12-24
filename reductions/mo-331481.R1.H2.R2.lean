import OMAReductions.R_mo_331481_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_331481_R1_H2_R2

open CategoryTheory AlgebraicGeometry OMA.S_mo_331481

/-- Elementary input: for a finitely generated abelian group the successive
`l`-power quotient orders eventually grow by a fixed factor `l ^ d`, with the
exponent `d` (the free rank) independent of the prime `l`. This is pure group
theory, with no arithmetic-geometry content. -/
def H1 : Prop :=
  ∀ (G : AddCommGrpCat.{1}), AddGroup.FG G →
    ∃ d : ℕ, ∀ l : ℕ, l.Prime → ∃ N : ℕ, ∀ n ≥ N,
      Nat.card (G ⧸ ((l ^ (n + 1)) • AddMonoidHom.id G).range) =
        l ^ d * Nat.card (G ⧸ ((l ^ n) • AddMonoidHom.id G).range)

/-- Arithmetic input: for every smooth projective integral variety over a
`p`-adic local field, the Picard quotient order function `m ↦ |P / mP|`
agrees, on prime powers `l ^ k` with `l ≠ p`, with the corresponding quotient
order function of a single finitely generated abelian group `G`. Concretely `G`
is `P` modulo its maximal uniquely-`q`-divisible (for primes `q ≠ p`) subgroup,
i.e. the Néron–Severi group together with the finite torsion that survives; the
`ℤ_p`-part of `Pic⁰` is `l`-divisible and `l`-torsion-free for `l ≠ p`, so it
does not contribute to `P / l^k P`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of K)),
    Smooth f → IsIntegral X → IsProjectiveOver f →
    letI : EssentiallySmall.{1} X.Etale := inferInstance
    letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
      Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
    let P : Type 1 := (unitsSheaf X).H 1
    ∃ G : AddCommGrpCat.{1}, AddGroup.FG G ∧
      ∀ l : ℕ, l.Prime → l ≠ p → ∀ k : ℕ,
        Nat.card (P ⧸ ((l ^ k) • AddMonoidHom.id P).range) =
          Nat.card (G ⧸ ((l ^ k) • AddMonoidHom.id G).range)

theorem main : H1 → H2 → OMA.R_mo_331481_R1.H2 := by
  intro Hgrowth Hstruct
  intro p hp K hK alg dim X f hsm hint hproj
  obtain ⟨G, hFG, hEq⟩ := Hstruct p K X f hsm hint hproj
  obtain ⟨d, hd⟩ := Hgrowth G hFG
  refine ⟨d, fun l hl hne => ?_⟩
  obtain ⟨N, hN⟩ := hd l hl
  refine ⟨N, fun n hn => ?_⟩
  simp only []
  rw [hEq l hl hne (n + 1), hEq l hl hne n]
  exact hN n hn

end OMA.R_mo_331481_R1_H2_R2
