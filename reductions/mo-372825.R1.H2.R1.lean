import OMAReductions.R_mo_372825_R1

namespace OMA.R_mo_372825_R1_H2_R1

open OMA.S_mo_372825

/-- Low-dimensional factor case: the complementary manifold `P` has real dimension `d ≤ 1`. -/
def H1 : Prop :=
  ∃ (n : ℕ) (X : Type) (_topX : TopologicalSpace X),
    T2Space X ∧ CompactSpace X ∧ SimplyConnectedSpace X ∧
    ∃ A : Atlas n X, ComplexAtlas A ∧ Projective A ∧ BrodyHyperbolic A ∧
      ∃ (d : ℕ), d ≤ 1 ∧ ∃ (P : Type) (_topP : TopologicalSpace P),
        T2Space P ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) P) ∧
        ∃ e : X ≃ₜ P × SphereTwo,
          ¬ ∃ (q : SphereTwo) (j : ℂ ≃ₜ ↥({q}ᶜ : Set SphereTwo)) (a : ℂ → X → X),
            ContinuousOn (fun v : ℂ × X => a v.1 v.2) {v | v.1 ≠ 0} ∧
            (∀ s : ℂ, s ≠ 0 → ∀ (p : P) (w : ℂ),
              a s (e.symm (p, (j w).val)) = e.symm (p, (j (s * w)).val)) ∧
            (∀ s : ℂ, s ≠ 0 → ∀ p : P, a s (e.symm (p, q)) = e.symm (p, q)) ∧
            ∀ i k x s, s ≠ 0 → x ∈ (A i).source → a s x ∈ (A k).source →
              DifferentiableAt ℂ (fun v : ℂ × Coord n => A k (a v.1 ((A i).symm v.2)))
                (s, A i x)

/-- Higher-dimensional factor case: the complementary manifold `P` has real dimension `d ≥ 2`. -/
def H2 : Prop :=
  ∃ (n : ℕ) (X : Type) (_topX : TopologicalSpace X),
    T2Space X ∧ CompactSpace X ∧ SimplyConnectedSpace X ∧
    ∃ A : Atlas n X, ComplexAtlas A ∧ Projective A ∧ BrodyHyperbolic A ∧
      ∃ (d : ℕ), 2 ≤ d ∧ ∃ (P : Type) (_topP : TopologicalSpace P),
        T2Space P ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) P) ∧
        ∃ e : X ≃ₜ P × SphereTwo,
          ¬ ∃ (q : SphereTwo) (j : ℂ ≃ₜ ↥({q}ᶜ : Set SphereTwo)) (a : ℂ → X → X),
            ContinuousOn (fun v : ℂ × X => a v.1 v.2) {v | v.1 ≠ 0} ∧
            (∀ s : ℂ, s ≠ 0 → ∀ (p : P) (w : ℂ),
              a s (e.symm (p, (j w).val)) = e.symm (p, (j (s * w)).val)) ∧
            (∀ s : ℂ, s ≠ 0 → ∀ p : P, a s (e.symm (p, q)) = e.symm (p, q)) ∧
            ∀ i k x s, s ≠ 0 → x ∈ (A i).source → a s x ∈ (A k).source →
              DifferentiableAt ℂ (fun v : ℂ × Coord n => A k (a v.1 ((A i).symm v.2)))
                (s, A i x)

theorem main : H1 → H2 → OMA.R_mo_372825_R1.H2 := by
  intro _ h2
  rcases h2 with ⟨n, X, topX, tX, cX, sX, A, hA, hPr, hB, d, _, P, topP, tP, hP, e, hno⟩
  exact ⟨n, X, topX, tX, cX, sX, A, hA, hPr, hB, d, P, topP, tP, hP, e, hno⟩

end OMA.R_mo_372825_R1_H2_R1
