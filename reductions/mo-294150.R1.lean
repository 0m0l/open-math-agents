import OMAStatements.S_mo_294150

-- Credit: @bigdegenenergy

namespace OMA.R_mo_294150_R1

open Filter Topology
open OMA.S_mo_294150 (ClosedRiemannian Alexandrov BundlesOver)

/-- Flat tori presented by arbitrary real linear images of the standard integer lattice.
The circle in the base is only required up to homeomorphism. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ (Y : Type) [MetricSpace Y],
    Nonempty (Y ≃ₜ AddCircle (1 : ℝ)) →
    ∀ (X : Type) [MetricSpace X],
      (∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
        Nonempty (X ≃ₜ ((Fin n → ℝ) ⧸
          (AddSubgroup.pi Set.univ (fun _ : Fin n => AddSubgroup.zmultiples (1 : ℝ))).map
            e.toLinearEquiv.toAddEquiv.toAddMonoidHom))) →
      BundlesOver X Y

/-- The complement within the geometric and convergence assumptions of the question. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (k : ℝ), m < n →
    ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
      ClosedRiemannian m Y →
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
        [∀ i, Nonempty (X i)],
        (∀ i, Alexandrov n k (X i)) →
        Tendsto (fun i => GromovHausdorff.ghDist (X i) Y) atTop (𝓝 0) →
        ¬ (m = 1 ∧ Nonempty (Y ≃ₜ AddCircle (1 : ℝ)) ∧
          ∀ᶠ i in atTop, ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
            Nonempty (X i ≃ₜ ((Fin n → ℝ) ⧸
              (AddSubgroup.pi Set.univ (fun _ : Fin n => AddSubgroup.zmultiples (1 : ℝ))).map
                e.toLinearEquiv.toAddEquiv.toAddMonoidHom))) →
        ∀ᶠ i in atTop, BundlesOver (X i) Y

/-- Use the flat-torus result pointwise on a tail in the circle case, and the
complementary fibration statement otherwise. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_294150.main := by
  classical
  intro hflat hrest n m k hmn Y _ _ _ hY X _ _ _ hX hlim
  by_cases h : m = 1 ∧ Nonempty (Y ≃ₜ AddCircle (1 : ℝ)) ∧
      ∀ᶠ i in atTop, ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
        Nonempty (X i ≃ₜ ((Fin n → ℝ) ⧸
          (AddSubgroup.pi Set.univ (fun _ : Fin n => AddSubgroup.zmultiples (1 : ℝ))).map
            e.toLinearEquiv.toAddEquiv.toAddMonoidHom))
  · have hn : 1 < n := h.1 ▸ hmn
    exact h.2.2.mono (fun i hi => hflat n hn Y h.2.1 (X i) hi)
  · exact hrest n m k hmn Y hY X hX hlim h

end OMA.R_mo_294150_R1
