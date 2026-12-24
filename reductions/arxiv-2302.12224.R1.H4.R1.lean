import OMAReductions.R_arxiv_2302_12224_R1
import Mathlib

namespace OMA.R_arxiv_2302_12224_R1_H4_R1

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

private def good {d : ℕ} (ω : Configuration d) (x : Vertex ℤ d) (m : ℕ) :=
  infSite ω x ∧ (∑' z, green ω x z ^ 2) ≤ (m : ℝ)

/-- The return diagram implies transience and square summability of occupation times. -/
def H1 : Prop :=
  ∀ (V : Type) (k : V → ℕ → ℝ) (p : ℕ → ℝ),
    (∀ z n, 0 ≤ k z n) →
    (∀ i j, HasSum (fun z => k z i * k z j) (p (i+j))) →
    Summable (fun ij : ℕ × ℕ => p (ij.1 + ij.2)) →
    (∀ z, Summable (k z)) ∧ Summable (fun z => (∑' n, k z n) ^ 2)

/-- A stationary family of site events recurs along an injective orbit. -/
def H2 : Prop :=
  ∀ (Ω V : Type) [MeasurableSpace Ω] [Countable V] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → V → ℕ → Prop),
    (∀ x m, MeasurableSet {ω | A ω x m}) →
    (∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ ∀ x, ∃ y : ℕ → V,
      Function.Injective y ∧ ∀ ω m n, A (T^[n] ω) x m → A ω (y n) m) →
    ∀ᵐ ω ∂μ, ∀ x m, A ω x m → {y | A ω y m}.Infinite

/-- Translation covariance of the level sets and the symmetric transition law
on the sites belonging to infinite trees. -/
def H3 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ], IsTorusLimit β μ →
    (∀ x m, MeasurableSet {ω : Configuration d | good ω x m}) ∧
    (∃ T : Configuration d → Configuration d, MeasurePreserving T μ μ ∧
      ∀ x, ∃ y : ℕ → Vertex ℤ d, Function.Injective y ∧
        ∀ ω m n, good (T^[n] ω) x m → good ω (y n) m) ∧
    ∀ (ω : Configuration d) x, infSite ω x →
      (∀ z n, 0 ≤ walk ω x z n) ∧
      (∀ i j, HasSum (fun z => walk ω x z i * walk ω x z j) (walk ω x x (i+j))) ∧
      ∀ z, (infSite ω z → green ω x z = green ω z x) ∧ (¬infSite ω z → green ω x z = 0)

/-- Percolation and the summable return diagram at large activity. -/
def H4 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ < β → ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ → ∀ᵐ ω ∂μ, (∃ x, infSite ω x) ∧
        ∀ x, infSite ω x → Summable (fun ij : ℕ × ℕ => walk ω x x (ij.1 + ij.2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2302_12224_R1.H4 := by
  classical
  intro bubble recur trace returns d hd
  obtain ⟨b,hb,h⟩ := returns d hd
  refine ⟨b,hb,?_⟩
  intro β hβ μ hμ tor
  obtain ⟨hm,shift,kernel⟩ := trace d hd β (hb.trans hβ) μ tor
  filter_upwards [recur _ _ μ good hm shift,h β hβ μ tor] with ω hr hw
  obtain ⟨⟨a,ha⟩,hp⟩ := hw
  have sq (x) (hx : infSite ω x) := bubble _ (walk ω x) (walk ω x x)
    (kernel ω x hx).1 (kernel ω x hx).2.1 (hp x hx)
  obtain ⟨m,hm⟩ := exists_nat_gt (∑' z, green ω a z ^ 2)
  let e := Set.Infinite.natEmbedding _ (hr a m ⟨ha,hm.le⟩)
  let x (i : ℕ) : Vertex ℤ d := (e i).val
  have hi (i) : infSite ω (x i) := (e i).property.1
  refine ⟨x,(m:ℝ)+1,by positivity,hi,fun i => (sq _ (hi i)).1,
    fun i => (sq _ (hi i)).2,fun i => (e i).property.2.trans (by linarith),?_⟩
  intro z
  change Tendsto (fun i => green ω (x i) z) atTop (𝓝 0)
  by_cases hz : infSite ω z
  · have inj : Function.Injective x := fun i j h => e.injective (Subtype.ext h)
    have lim := ((sq z hz).2.comp_injective inj).tendsto_atTop_zero
    have lim' := lim.sqrt
    have eq (i : ℕ) : green ω (x i) z = √(green ω z (x i) ^ 2) := by
      rw [((kernel ω _ (hi i)).2.2 z).1 hz, Real.sqrt_sq]
      exact tsum_nonneg ((kernel ω z hz).1 (x i))
    simp_rw [eq]
    simpa [green,Function.comp_def] using lim'
  · have eq (i : ℕ) : green ω (x i) z = 0 := by
      rw [((kernel ω _ (hi i)).2.2 z).2 hz]
    simp_rw [eq]
    exact tendsto_const_nhds

end OMA.R_arxiv_2302_12224_R1_H4_R1
