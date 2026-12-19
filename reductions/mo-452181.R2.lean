import OMAStatements.S_mo_452181

-- Credit: @bigdegenenergy

open MeasureTheory Filter Topology
open OMA.S_mo_452181 (IsMixing pseudoThreeMixingIncrement)

namespace OMA.R_mo_452181_R2

/-- Exactness implies uniform pullback independence for each fixed measurable event.
The tail assumption says that every event in every pullback sigma-algebra has
measure zero or one. The reverse martingale theorem gives L¹ convergence of the
conditional expectations of the indicator of `A` onto those decreasing
sigma-algebras to the constant `μ A`. Integrating the centered expectation on
`T^[k] ⁻¹' D` bounds the error by that same L¹ norm, independently of `D`. -/
def H1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X), MeasurePreserving T μ μ →
    (∀ S : Set X, (∀ n : ℕ, ∃ D : Set X, MeasurableSet D ∧ S = T^[n] ⁻¹' D) →
      μ S = 0 ∨ μ S = 1) →
    ∀ (A : Set X), MeasurableSet A → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, ∀ D : Set X, MeasurableSet D →
        |(μ (A ∩ T^[k] ⁻¹' D)).toReal - (μ A).toReal * (μ D).toReal| < ε

/-- Open remainder: three-fold mixing in the mixing, non-exact case. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X), Continuous T → MeasurePreserving T μ μ → IsMixing T μ →
    (¬ ∀ S : Set X, (∀ n : ℕ, ∃ D : Set X, MeasurableSet D ∧ S = T^[n] ⁻¹' D) →
      μ S = 0 ∨ μ S = 1) →
    ∀ ⦃A B C : Set X⦄, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      Tendsto (fun p : ℕ × ℕ => (μ (A ∩ T^[p.1] ⁻¹' B ∩ T^[p.1 + p.2] ⁻¹' C)).toReal)
        atTop (nhds ((μ A).toReal * (μ B).toReal * (μ C).toReal))

theorem triple_of_uniform {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : Measurable T) (hmix : IsMixing T μ)
    {A B C : Set X} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ D : Set X, MeasurableSet D →
      |(μ (A ∩ T^[k] ⁻¹' D)).toReal - (μ A).toReal * (μ D).toReal| < ε) :
    Tendsto (fun p : ℕ × ℕ => (μ (A ∩ T^[p.1] ⁻¹' B ∩ T^[p.1 + p.2] ⁻¹' C)).toReal)
      atTop (nhds ((μ A).toReal * (μ B).toReal * (μ C).toReal)) := by
  let D : ℕ → Set X := fun l => B ∩ T^[l] ⁻¹' C
  have hD (l : ℕ) : MeasurableSet (D l) := hB.inter (hC.preimage (hT.iterate l))
  have herr : Tendsto (fun p : ℕ × ℕ =>
      (μ (A ∩ T^[p.1] ⁻¹' (D p.2))).toReal - (μ A).toReal * (μ (D p.2)).toReal)
      atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    filter_upwards [eventually_ge_atTop (N, (0 : ℕ))] with p hp
    simpa only [Real.dist_eq, sub_zero] using hN p.1 hp.1 (D p.2) (hD p.2)
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hprod : Tendsto (fun p : ℕ × ℕ => (μ A).toReal * (μ (D p.2)).toReal)
      atTop (nhds ((μ A).toReal * ((μ B).toReal * (μ C).toReal))) :=
    tendsto_const_nhds.mul ((hmix hB hC).comp hsnd)
  have hset (k l : ℕ) : A ∩ T^[k] ⁻¹' D l = A ∩ T^[k] ⁻¹' B ∩ T^[k + l] ⁻¹' C := by
    rw [Nat.add_comm k l, Function.iterate_add]
    simp only [D, Set.preimage_inter, Set.preimage_comp, Set.inter_assoc]
  simpa only [sub_add_cancel, zero_add, hset, mul_assoc] using herr.add hprod

theorem main : H1 → H2 → type_of% @OMA.S_mo_452181.main := by
  classical
  intro h1 h2 X _ _ _ _ _ μ _ T hcont hmp hmix A B C hA hB hC
  have htriple : Tendsto (fun p : ℕ × ℕ =>
      (μ (A ∩ T^[p.1] ⁻¹' B ∩ T^[p.1 + p.2] ⁻¹' C)).toReal)
      atTop (nhds ((μ A).toReal * (μ B).toReal * (μ C).toReal)) := by
    by_cases hex : ∀ S : Set X, (∀ n : ℕ, ∃ D : Set X, MeasurableSet D ∧ S = T^[n] ⁻¹' D) →
        μ S = 0 ∨ μ S = 1
    · exact triple_of_uniform hmp.measurable hmix hB hC (h1 X μ T hmp hex A hA)
    · exact h2 X μ T hcont hmp hmix hex hA hB hC
  have hshift : Tendsto (fun p : ℕ × ℕ => (p.1, p.2 + 1)) atTop atTop :=
    tendsto_atTop_mono (fun p => show p ≤ (p.1, p.2 + 1) from ⟨le_rfl, Nat.le_succ _⟩)
      tendsto_id
  have hdiff := htriple.sub (htriple.comp hshift)
  simpa only [Function.comp_apply, ← Nat.add_assoc, sub_self, pseudoThreeMixingIncrement]
    using hdiff

end OMA.R_mo_452181_R2
