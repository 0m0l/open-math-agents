import OMAStatements.S_mo_401577

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_401577_R1

open OMA.S_mo_401577
open MeasureTheory Set Filter
open scoped Topology

/-- If the gradient has an invertible strict derivative at every critical point,
    the critical set has Hausdorff dimension zero. No equation is needed here. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ),
    (∀ x ∈ criticalSet Ω u,
      ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        HasStrictFDerivAt (gradient u) (e : _ →L[ℝ] _) x) →
    dimH (criticalSet Ω u) = 0

/-- The open remainder: bound the dimension of the critical points where the
    gradient does not have an invertible strict derivative. -/
def H2 : Prop :=
  ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ),
    IsSmoothDomain Ω → (∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) →
    1 < p → p < (n : ℝ) → IsPHarmonicOn Ω p u →
    dimH (criticalSet Ω u \ {x | ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n), HasStrictFDerivAt (gradient u) (e : _ →L[ℝ] _) x})
      ≤ ENNReal.ofReal ((n : ℝ) - 2)

/-- Local invertibility isolates each point in the critical set; second countability
    then gives countability and hence Hausdorff dimension zero. -/
theorem nondegenerate_case : H1 := by
  intro n Ω u h
  apply dimH_countable
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply IsDiscrete.of_nhdsWithin
  intro x hx
  obtain ⟨e, he⟩ := h x hx
  apply Filter.le_pure_iff.mpr
  have hInv := he.eventually_left_inverse
  have hInvX := hInv.self_of_nhds
  have hInvWithin := eventually_nhdsWithin_of_eventually_nhds
    (s := criticalSet Ω u) hInv
  have hCrit : ∀ᶠ y in 𝓝[criticalSet Ω u] x, y ∈ criticalSet Ω u :=
    self_mem_nhdsWithin
  filter_upwards [hInvWithin, hCrit] with y hy hyCrit
  exact Set.mem_singleton_iff.mpr (hy.symm.trans ((congrArg _
    (hyCrit.2.trans hx.2.symm)).trans hInvX))

 theorem main : H1 → H2 → type_of% @OMA.S_mo_401577.main := by
  classical
  intro h1 h2 n Ω hΩ u hnc ⟨p, hp1, hpn, hu⟩
  let R : Set (EuclideanSpace ℝ (Fin n)) := {x |
    ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      HasStrictFDerivAt (gradient u) (e : _ →L[ℝ] _) x}
  have hgood : dimH (criticalSet (Ω ∩ R) u) = 0 :=
    h1 n (Ω ∩ R) u (fun _ hx => hx.1.2)
  have hbad : dimH (criticalSet Ω u \ R) ≤ ENNReal.ofReal ((n : ℝ) - 2) :=
    h2 n Ω u p hΩ hnc hp1 hpn hu
  have hsplit : criticalSet Ω u = criticalSet (Ω ∩ R) u ∪ (criticalSet Ω u \ R) := by
    ext x
    constructor
    · intro hx
      by_cases hr : x ∈ R
      · exact Or.inl ⟨⟨hx.1, hr⟩, hx.2⟩
      · exact Or.inr ⟨hx, hr⟩
    · rintro (hx | hx)
      · exact ⟨hx.1.1, hx.2⟩
      · exact hx.1
  rw [hsplit, dimH_union, hgood, zero_max]
  exact hbad

end OMA.R_mo_401577_R1
