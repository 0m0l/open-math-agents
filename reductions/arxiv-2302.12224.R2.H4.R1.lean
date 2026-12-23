import OMAReductions.R_arxiv_2302_12224_R2
import Mathlib

namespace OMA.R_arxiv_2302_12224_R2_H4_R1

open MeasureTheory Filter Topology OMA.S_arxiv_2302_12224

private def forest {d : ℕ} (ω : Configuration d) :=
  edgeGraph fun e => ω e = true

private def infSite {d : ℕ} (ω : Configuration d) (x : Vertex ℤ d) : Prop :=
  ((forest ω).connectedComponentMk x).supp.Infinite

private noncomputable def step {d : ℕ} (ω : Configuration d)
    (x z : Vertex ℤ d) : Vertex ℤ d := by
  classical
  exact if infSite ω z then z else x

private noncomputable def prob {d : ℕ} (ω : Configuration d)
    (x y : Vertex ℤ d) : ℝ :=
  (∑ i : Fin d, ((if step ω x (x + Pi.single i 1) = y then 1 else 0) +
    (if step ω x (x - Pi.single i 1) = y then 1 else 0))) / (2*d : ℝ)

private def pathLaw {d : ℕ} (ω : Configuration d) (x : Vertex ℤ d)
    (ρ : Measure (ℕ → Vertex ℤ d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ (u : ℕ → Vertex ℤ d) (n : ℕ),
    ρ.real {w | ∀ i ≤ n, w i = u i} =
      if u 0 = x then ∏ i ∈ Finset.range n, prob ω (u i) (u (i+1)) else 0

/-- Restricted endpoint masses and the independent-pair collision identity. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (ρ : Measure (ℕ → V)) [IsProbabilityMeasure ρ] (E : Set (ℕ → V)), MeasurableSet E →
    let p (i : ℕ) (z : V) := ρ.real (E ∩ {w | w i = z})
    (∀ n, Summable (p n)) ∧ (∀ n, (∑' z, p n z) ≤ 1) ∧
    ∀ i j, (ρ.prod ρ).real ((E ×ˢ E) ∩ {w | w.1 i = w.2 j}) = ∑' z, p i z * p j z

/-- A power strictly above two suffices for the first moment. -/
def H2 : Prop :=
  ∀ C α : ℝ, 2 < α →
    Summable (fun n : ℕ => ((n:ℝ)+1) * (C / ((n:ℝ)+1)^α))

/-- The quenched estimate on a countable exhaustion by typical paths. -/
def H3 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ < β → ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ → ∀ᵐ ω ∂μ, ∃ x ρ, infSite ω x ∧ pathLaw ω x ρ ∧
        ∃ E : ℕ → Set (ℕ → Vertex ℤ d),
          (∀ᵐ w ∂ρ.prod ρ, ∃ l, w ∈ (E l) ×ˢ (E l)) ∧
          ∀ l, MeasurableSet (E l) ∧ ∃ C α : ℝ, 0 ≤ C ∧ 2 < α ∧
            ∀ (n : ℕ) z, ρ.real (E l ∩ {w | w n = z}) ≤ C / ((n:ℝ)+1)^α

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2302_12224_R2.H4 := by
  intro pairs powers typical d hd
  obtain ⟨b,hb,h⟩ := typical d hd
  refine ⟨b,hb,?_⟩
  intro β hβ μ hμ tor
  filter_upwards [h β hβ μ tor] with ω hw
  obtain ⟨x,ρ,hi,law,E,cover,est⟩ := hw
  let inst : IsProbabilityMeasure ρ := law.1
  refine ⟨x,ρ,hi,law,E,cover,?_⟩
  intro l
  obtain ⟨me,C,α,hC,hα,bd⟩ := est l
  obtain ⟨hs,hm,eq⟩ := pairs _ ρ _ me
  exact ⟨fun i z => ρ.real (E l ∩ {w | w i = z}), fun n => C / ((n:ℝ)+1)^α,
    fun _ _ => measureReal_nonneg,hs,hm,fun _ => by positivity,bd,powers C α hα,
    fun i j => (eq i j).le⟩

end OMA.R_arxiv_2302_12224_R2_H4_R1
