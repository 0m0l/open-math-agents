import Mathlib

/-!
# Pro-affine varieties over a local field

Source: https://mathoverflow.net/questions/95159
Is $S$ regular if and only if $\operatorname{Spec} A_i$ is regular for all $i=0,\ldots$?
The source defines the stages by finite type algebras. In affine coordinates the
inverse limit over the field corresponds to the colimit of these algebras.
The questions on normality, irreducibility, reducedness, dimension and moduli are omitted.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_95159

open CategoryTheory CategoryTheory.Limits

theorem main :
    ¬ ∀ (K : Type) [Field K] [PerfectField K] [TopologicalSpace K]
        [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [LocallyCompactSpace K],
        ¬ DiscreteTopology K →
        ∀ (A : ℕ ⥤ CommAlgCat.{0} K) (c : Cocone A),
          (∀ i : ℕ, Algebra.FiniteType K (A.obj i)) → IsColimit c →
            (IsRegularRing c.pt ↔ ∀ i : ℕ, IsRegularRing (A.obj i)) := by
  sorry

end OMA.S_mo_95159
