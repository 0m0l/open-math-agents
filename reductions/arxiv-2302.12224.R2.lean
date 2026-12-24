import OMAStatements.S_arxiv_2302_12224
import Mathlib

namespace OMA.R_arxiv_2302_12224_R2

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

/-- Spatial collision sums are summable on the time quadrant if the endpoint
subprobabilities have an envelope with finite first moment. -/
def H1 : Prop :=
  ∀ (V : Type) (p : ℕ → V → ℝ) (b : ℕ → ℝ),
    (∀ n z, 0 ≤ p n z) → (∀ n, Summable (p n)) →
    (∀ n, (∑' z, p n z) ≤ 1) → (∀ n, 0 ≤ b n) → (∀ n z, p n z ≤ b n) →
    Summable (fun n : ℕ => ((n:ℝ)+1) * b n) →
    Summable (fun t : ℕ × ℕ => ∑' z, p t.1 z * p t.2 z)

/-- Borel-Cantelli with an increasing exhaustion of the path space. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (E : ℕ → Set Ω) (B : ℕ × ℕ → Set Ω),
    (∀ᵐ w ∂ν, ∃ l, w ∈ E l) →
    (∀ l, Summable fun t => ν.real (E l ∩ B t)) →
    ∀ᵐ w ∂ν, {t | w ∈ B t}.Finite

/-- Resampling and Wilson's algorithm from late walk positions. -/
def H3 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ], IsTorusLimit β μ →
    (∀ᵐ ω ∂μ, ∃ x ρ, infSite ω x ∧ pathLaw ω x ρ ∧
      ∀ᵐ w ∂ρ.prod ρ, {t : ℕ × ℕ | w.1 t.1 = w.2 t.2}.Finite) →
    ∀ᵐ ω ∂μ, HasInfinitelyManyInfiniteTrees ω

/-- Endpoint estimates after restricting to typical paths. No bound on the
probability of the exceptional paths at a given cutoff is required. -/
def H4 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ < β → ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ → ∀ᵐ ω ∂μ, ∃ x ρ, infSite ω x ∧ pathLaw ω x ρ ∧
        ∃ E : ℕ → Set (ℕ → Vertex ℤ d),
          (∀ᵐ w ∂ρ.prod ρ, ∃ l, w ∈ (E l) ×ˢ (E l)) ∧
          ∀ l, ∃ (p : ℕ → Vertex ℤ d → ℝ) (b : ℕ → ℝ),
            (∀ n z, 0 ≤ p n z) ∧ (∀ n, Summable (p n)) ∧
            (∀ n, (∑' z, p n z) ≤ 1) ∧ (∀ n, 0 ≤ b n) ∧
            (∀ n z, p n z ≤ b n) ∧ Summable (fun n : ℕ => ((n:ℝ)+1)*b n) ∧
            ∀ i j, (ρ.prod ρ).real ((E l ×ˢ E l) ∩ {w | w.1 i = w.2 j}) ≤
              ∑' z, p i z * p j z

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2302_12224.main := by
  intro sum bc wilson trim d hd
  obtain ⟨b,hb,h⟩ := trim d hd
  refine ⟨b,hb,?_⟩
  intro β hβ μ hμ tor
  apply wilson d hd β (hb.trans hβ) μ tor
  filter_upwards [h β hβ μ tor] with ω hw
  obtain ⟨x,ρ,hi,law,E,cover,est⟩ := hw
  let inst : IsProbabilityMeasure ρ := law.1
  refine ⟨x,ρ,hi,law,bc _ (ρ.prod ρ) (fun l => E l ×ˢ E l)
    (fun t => {w | w.1 t.1 = w.2 t.2}) cover ?_⟩
  intro l
  obtain ⟨p,f,hn,hs,hm,hf,hu,ht,he⟩ := est l
  exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
    (fun t => he t.1 t.2) (sum _ p f hn hs hm hf hu ht)

end OMA.R_arxiv_2302_12224_R2
