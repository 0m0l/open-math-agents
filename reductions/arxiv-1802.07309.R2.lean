import OMAStatements.S_arxiv_1802_07309
import Mathlib

namespace OMA.R_arxiv_1802_07309_R2

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_1802_07309

private abbrev Mat (N M : ℕ) := Fin N → Fin M → ℝ
private abbrev Test := BoundedContinuousFunction ℝ ℝ

private noncomputable def variance (α β : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 - α * β ^ 2)

private noncomputable def target (α β : ℝ) (g : Test) : ℝ :=
  ∫ x, g (Real.exp x) ∂(gaussianReal (1 / 4 * Real.log (1 - α * β ^ 2))
    (variance α β).toNNReal)

/-- A one-sided posterior bound controls the error of a bounded proxy.
The defect t can be a scaled conditional mean overlap, and B the
conditional truncated second moment including both likelihood factors. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L t B F : Ω → ℝ) (g : Test) (a K : ℝ),
    0 < a → (∀ x y, |g x - g y| ≤ |x-y|) →
    Integrable (fun y => g (L y)) P → Integrable (fun y => g (F y)) P →
    Integrable (fun y => L y * t y) P → Integrable B P →
    Integrable (fun y => F y ^ 2 - 2 * L y * F y) P →
    (∀ᵐ y ∂P, 0 ≤ L y ∧ 0 ≤ t y ∧
        (L y * max 0 (1 - t y)) ^ 2 ≤ B y) →
    (∀ᵐ y ∂P, 0 ≤ F y ∧ F y ≤ K) →
    a * |(∫ y, g (L y) ∂P) - ∫ y, g (F y) ∂P| ≤
      a^2 + (a + 2*K) * (∫ y, L y * t y ∂P) + (∫ y, B y ∂P) +
      ∫ y, F y ^ 2 - 2 * L y * F y ∂P

/-- Squeeze by bounded proxies with an arbitrary accuracy-dependent
bound K. No rate of decay for the posterior defect is required. -/
def H2 : Prop :=
  ∀ (X D B : ℕ → ℝ) (x C : ℝ),
    Tendsto D atTop (𝓝 0) →
    (∀ b > (0:ℝ), ∀ᶠ n in atTop, B n ≤ C + b) →
    (∀ a > (0:ℝ), ∀ b > (0:ℝ), ∃ K : ℝ, ∀ᶠ n in atTop,
      ∃ z : ℝ, |z - x| ≤ b ∧
        a * |X n - z| ≤ a^2 + (a + 2*K) * D n + B n + (b - C)) →
    Tendsto X atTop (𝓝 x)

/-- Overlap estimate and the local prior-pair Laplace integral. -/
def H3 : Prop :=
  ∀ (Pu Pv : Measure ℝ), IsAdmissiblePrior Pu → IsAdmissiblePrior Pv →
    ∀ α β : ℝ, (α, β) ∈ interior (Gamma Pu Pv) →
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        let L := fun N => likelihoodRatio Pu Pv β N (M N)
        let P := fun N => nullLaw N (M N)
        ∃ t B : (N : ℕ) → Mat N (M N) → ℝ,
          Tendsto (fun N => ∫ y, L N y * t N y ∂P N) atTop (𝓝 0) ∧
          (∀ b > (0:ℝ), ∀ᶠ N in atTop, (∫ y, B N y ∂P N) ≤ Real.exp (variance α β) + b) ∧
          ∀ᶠ N in atTop, IsProbabilityMeasure (P N) ∧
            (∀ g : Test, Integrable (fun y => g (L N y)) (P N)) ∧
            Integrable (fun y => L N y * t N y) (P N) ∧ Integrable (B N) (P N) ∧
            ∀ᵐ y ∂P N, 0 ≤ L N y ∧ 0 ≤ t N y ∧
              (L N y * max 0 (1 - t N y)) ^ 2 ≤ B N y

/-- Bounded cycle approximants with the limiting Gaussian projection
score, and transfer from bounded Lipschitz tests by change of law. -/
def H4 : Prop :=
  ∀ (Pu Pv : Measure ℝ), IsAdmissiblePrior Pu → IsAdmissiblePrior Pv →
    ∀ α β : ℝ, (α, β) ∈ interior (Gamma Pu Pv) →
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        let L := fun N => likelihoodRatio Pu Pv β N (M N)
        let P := fun N => nullLaw N (M N)
        (∀ g : Test, (∀ x y, |g x - g y| ≤ |x-y|) →
          ∀ b > (0:ℝ), ∃ K : ℝ, ∀ᶠ N in atTop, ∃ F : Mat N (M N) → ℝ,
            Integrable (fun y => g (F y)) (P N) ∧
            Integrable (fun y => F y ^ 2 - 2 * L N y * F y) (P N) ∧
            (∀ᵐ y ∂P N, 0 ≤ F y ∧ F y ≤ K) ∧
            |(∫ y, g (F y) ∂P N) - target α β g| ≤ b ∧
            (∫ y, F y ^ 2 - 2 * L N y * F y ∂P N) ≤ b - Real.exp (variance α β)) ∧
        ((∀ g : Test, (∀ x y, |g x - g y| ≤ |x-y|) →
            Tendsto (fun N => ∫ y, g (L N y) ∂P N) atTop (𝓝 (target α β g))) →
          ∀ f : Test,
            Tendsto (fun N => ∫ y, f (Real.log (L N y)) ∂P N) atTop
              (𝓝 (∫ x, f x ∂(gaussianReal (1 / 4 * Real.log (1 - α * β ^ 2))
                (variance α β).toNNReal))) ∧
            Tendsto (fun N => ∫ y, f (Real.log (L N y)) ∂(spikedLaw Pu Pv β N (M N))) atTop
              (𝓝 (∫ x, f x ∂(gaussianReal (-(1 / 4) * Real.log (1 - α * β ^ 2))
                (variance α β).toNNReal))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1802_07309.main := by
  intro proj squeeze trim cycles Pu Pv hu hv α β hi M hm
  let L := fun N => likelihoodRatio Pu Pv β N (M N)
  let P := fun N => nullLaw N (M N)
  obtain ⟨t,B,hd,hb,hr⟩ := trim Pu Pv hu hv α β hi M hm
  obtain ⟨approx,transfer⟩ := cycles Pu Pv hu hv α β hi M hm
  apply transfer
  intro g hg
  apply squeeze _ _ _ _ _ hd hb
  intro a ha b hpos
  obtain ⟨K,hK⟩ := approx g hg b hpos
  refine ⟨K,?_⟩
  filter_upwards [hK, hr] with N hf hN
  obtain ⟨F,ig,ifn,bf,distc,score⟩ := hf
  obtain ⟨hp,il,it,ib,post⟩ := hN
  refine ⟨_,distc,?_⟩
  haveI : IsProbabilityMeasure (P N) := hp
  exact (proj _ (P N) (L N) (t N) (B N) F g a K ha hg (il g) ig it ib ifn post bf).trans
    (add_le_add le_rfl score)

end OMA.R_arxiv_1802_07309_R2
