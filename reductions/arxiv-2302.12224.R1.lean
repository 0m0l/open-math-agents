import OMAStatements.S_arxiv_2302_12224
import Mathlib

namespace OMA.R_arxiv_2302_12224_R1

open MeasureTheory Filter Topology OMA.S_arxiv_2302_12224

private def forest {d : ℕ} (ω : Configuration d) :=
  edgeGraph fun e => ω e = true

private def infSite {d : ℕ} (ω : Configuration d) (x : Vertex ℤ d) : Prop :=
  ((forest ω).connectedComponentMk x).supp.Infinite

private noncomputable def step {d : ℕ} (ω : Configuration d)
    (x z : Vertex ℤ d) : Vertex ℤ d := by
  classical
  exact if infSite ω z then z else x

private noncomputable def walk {d : ℕ} (ω : Configuration d)
    (x y : Vertex ℤ d) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => Vertex ℤ d → ℝ) (fun u => if u = y then 1 else 0)
    (fun _ f u => (∑ i : Fin d, (f (step ω u (u + Pi.single i 1)) +
      f (step ω u (u - Pi.single i 1)))) / (2 * d : ℝ)) n x

private noncomputable def green {d : ℕ} (ω : Configuration d)
    (x y : Vertex ℤ d) := ∑' k, walk ω x y k

private lemma positive {d : ℕ} (ω : Configuration d) (x y : Vertex ℤ d) :
    0 ≤ green ω x y := by
  apply tsum_nonneg
  intro k
  induction k generalizing x with
  | zero =>
    change 0 ≤ if x = y then (1:ℝ) else 0
    split <;> simp
  | succ k ih =>
    exact div_nonneg (Finset.sum_nonneg fun i _ => add_nonneg
      (ih (step ω x (x + Pi.single i 1))) (ih (step ω x (x - Pi.single i 1)))) (by positivity)

/-- Pointwise decay on a bounded subset of the positive cone of square summable rows. -/
def H1 : Prop :=
  ∀ (V : Type) (g : ℕ → V → ℝ) (M : ℝ), 0 < M →
    (∀ i z, 0 ≤ g i z) → (∀ i, Summable (fun z => g i z ^ 2)) →
    (∀ i, (∑' z, g i z ^ 2) ≤ M) →
    (∀ z, Tendsto (fun i => g i z) atTop (𝓝 0)) →
    ∀ i, Tendsto (fun j => ∑' z, g i z * g j z) atTop (𝓝 0)

/-- Finitely many random labels cannot have vanishing pairwise coincidence tails. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → Type) (f : ∀ ω, ℕ → A ω),
    (∀ i, Tendsto (fun j => ν.real {ω | f ω i = f ω j}) atTop (𝓝 0)) →
    ∀ᵐ ω ∂ν, (Set.range (f ω)).Infinite

/-- Resampling on the infinite sites with the Wilson intersection bound. -/
def H3 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ], IsTorusLimit β μ →
    ∃ ν : Configuration d → Measure (Configuration d),
      ((∀ᵐ ω ∂μ, ∀ᵐ η ∂ν ω, HasInfinitelyManyInfiniteTrees η) →
        ∀ᵐ η ∂μ, HasInfinitelyManyInfiniteTrees η) ∧
      ∀ᵐ ω ∂μ, IsProbabilityMeasure (ν ω) ∧
        (∀ᵐ η ∂ν ω, (forest η).IsAcyclic ∧ ∀ x, infSite ω x → infSite η x) ∧
        ∀ x y, infSite ω x → infSite ω y →
          (∀ z, Summable (walk ω x z)) → (∀ z, Summable (walk ω y z)) →
          Summable (fun z => green ω x z ^ 2) → Summable (fun z => green ω y z ^ 2) →
          (ν ω).real {η | (forest η).connectedComponentMk x =
            (forest η).connectedComponentMk y} ≤ ∑' z, green ω x z * green ω y z

/-- A sequence of sites with bounded bubble diagrams on the infinite trace. -/
def H4 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ < β → ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ → ∀ᵐ ω ∂μ, ∃ (x : ℕ → Vertex ℤ d) (M : ℝ), 0 < M ∧
        (∀ i, infSite ω (x i)) ∧ (∀ i z, Summable (walk ω (x i) z)) ∧
        (∀ i, Summable (fun z => green ω (x i) z ^ 2)) ∧
        (∀ i, (∑' z, green ω (x i) z ^ 2) ≤ M) ∧
        ∀ z, Tendsto (fun i => green ω (x i) z) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2302_12224.main := by
  intro weak labels sample rows d hd
  obtain ⟨b,hb,h⟩ := rows d hd
  refine ⟨b,hb,?_⟩
  intro β hβ μ hμ tor
  obtain ⟨ν,liftLaw,hs⟩ := sample d hd β (hb.trans hβ) μ tor
  apply liftLaw
  filter_upwards [hs,h β hβ μ tor] with ω hs hx
  obtain ⟨inst,stable,bound⟩ := hs
  obtain ⟨x,M,hM,inf,tr,sq,bub,lim⟩ := hx
  have vanish := weak _ (fun i => green ω (x i)) M hM (fun i => positive ω (x i))
    sq bub lim
  have many := labels _ (ν ω) (fun η => (forest η).ConnectedComponent)
    (fun η i => (forest η).connectedComponentMk (x i)) (by
      intro i
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (vanish i)
        (fun _ => measureReal_nonneg)
        (fun j => bound _ _ (inf i) (inf j) (tr i) (tr j) (sq i) (sq j)))
  filter_upwards [many,stable] with η hm he
  refine ⟨he.1, hm.mono ?_⟩
  rintro _ ⟨i,rfl⟩
  exact he.2 _ (inf i)

end OMA.R_arxiv_2302_12224_R1
