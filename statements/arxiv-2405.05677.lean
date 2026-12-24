import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The stable quadrangulation scaling limit

Source: Eleanor Archer, Ariane Carrance and Laurent Ménard,
*Stable quadrangulations and stable spheres*, Conjecture 1.1 and its
sphericity assertion in the abstract, https://arxiv.org/html/2405.05677v1.
Credit: @samuelmichelich

The Laplace transform of X uses exp(t λ^α), as fixed by the Lévy
triplet (4)–(5) and the normalization in Marzouk, Section 1.1,
https://arxiv.org/html/1802.08137#S1.SS1. For a fixed increment law (36),
the scale may depend on the offspring law. The size limit is through
sizes of positive conditioning probability, so it also covers periodic
offspring distributions. The extra CVS vertex is included in the
discrete uniform measure as in Conjecture 1.1.
-/

namespace OMA.S_arxiv_2405_05677

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal Topology

noncomputable section

structure RootedSpace where
  carrier : Type
  [metric : MetricSpace carrier]
  [compact : CompactSpace carrier]
  [measurable : MeasurableSpace carrier]
  [borel : BorelSpace carrier]
  measure : Measure carrier
  [probability : IsProbabilityMeasure measure]
  fullSupport : measure.support = Set.univ
  root : carrier

instance (A : RootedSpace) : MetricSpace A.carrier := A.metric
instance (A : RootedSpace) : CompactSpace A.carrier := A.compact
instance (A : RootedSpace) : MeasurableSpace A.carrier := A.measurable
instance (A : RootedSpace) : BorelSpace A.carrier := A.borel
instance (A : RootedSpace) : IsProbabilityMeasure A.measure := A.probability

def ghp (A B : RootedSpace) : ℝ :=
  sInf {r | ∃ (S : Type) (metric : MetricSpace S),
    letI : MetricSpace S := metric
    letI : MeasurableSpace S := borel S
    ∃ (i : A.carrier → S) (j : B.carrier → S), Isometry i ∧ Isometry j ∧
      r = Metric.hausdorffDist (range i) (range j) + dist (i A.root) (j B.root) +
        levyProkhorovDist (A.measure.map i) (B.measure.map j)}

/-- Bounded Lipschitz tests determine weak convergence on the pointed GHP space. -/
def IsTest (f : RootedSpace → ℝ) : Prop :=
  (∃ M : ℝ, ∀ A, |f A| ≤ M) ∧
    ∃ L : ℝ, 0 ≤ L ∧ ∀ A B, |f A - f B| ≤ L * ghp A B

abbrev Time := Set.Icc (0 : ℝ) 1
abbrev Profile := C(Time, ℝ)

instance : MeasurableSpace Profile := borel Profile

def time0 : Time := ⟨0, by norm_num⟩
def time1 : Time := ⟨1, by norm_num⟩

def runningInf (x : ℝ → ℝ) (t : ℝ) : ℝ := sInf (x '' Icc 0 t)

def excursionStart (x : ℝ → ℝ) : ℝ := sSup {t ∈ Icc (0 : ℝ) 1 | x t = runningInf x t}

def excursionEnd (x : ℝ → ℝ) : ℝ := sInf {t > (1 : ℝ) | x t = runningInf x t}

def excursion (α : ℝ) (x : ℝ → ℝ) (s : ℝ) : ℝ :=
  let start := excursionStart x
  let duration := excursionEnd x - start
  duration ^ (-1 / α) * (x (start + s * duration) - x start)

def heightApprox (x : ℝ → ℝ) (t ε : ℝ) : ℝ :=
  (1 / ε) * ∫ s in (0 : ℝ)..t,
    if x s < sInf (x '' Icc s t) + ε then (1 : ℝ) else 0

def minHeight (h : Profile) (s t : Time) : ℝ :=
  sInf (h '' Icc (min s t) (max s t))

def treeDistance (h : Profile) (s t : Time) : ℝ :=
  h s + h t - 2 * minHeight h s t

def HasStableLaw {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  HasIndepIncrements X P ∧ Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2) ∧
  (∀ᵐ ω ∂P, X 0 ω = 0 ∧
    (∀ t : ℝ≥0, Tendsto (fun s => X s ω) (𝓝[≥] t) (𝓝 (X t ω))) ∧
    ∀ t : ℝ≥0, 0 < t →
      ∃ left : ℝ, Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 left) ∧ left ≤ X t ω) ∧
  ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 < q →
    Integrable (fun ω => Real.exp (-q * (X t ω - X s ω))) P ∧
    (∫ ω, Real.exp (-q * (X t ω - X s ω)) ∂P) =
      Real.exp (((t : ℝ) - s) * q ^ α)

def IsStableSnake {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (X : ℝ≥0 → Ω → ℝ) (H Z : Ω → Profile) : Prop :=
  HasStableLaw P α X ∧ Measurable H ∧ Measurable Z ∧
  (∀ t : Time,
    TendstoInMeasure P (fun ε ω =>
      heightApprox (excursion α (fun s => X (Real.toNNReal s) ω)) t ε) (𝓝[>] 0)
      (fun ω => H ω t)) ∧
  (∀ᵐ ω ∂P, H ω time0 = 0 ∧ H ω time1 = 0 ∧
    (∀ t : Time, 0 ≤ H ω t) ∧ Z ω time0 = 0 ∧
    ∀ s t : Time, treeDistance (H ω) s t = 0 → Z ω s = Z ω t) ∧
  ∀ (k : ℕ) (t : Fin k → Time) (a : Fin k → ℝ) (U : Set Profile), MeasurableSet U →
    (∫ ω in H ⁻¹' U, Complex.exp (Complex.I * ((∑ i, a i * Z ω (t i) : ℝ) : ℂ)) ∂P) =
    ∫ ω in H ⁻¹' U,
      (Real.exp (-(1 / 2) * ∑ i, ∑ j, a i * a j * minHeight (H ω) (t i) (t j)) : ℂ) ∂P

def cyclicCost (z : Profile) (s t : Time) : ℝ :=
  z s + z t - 2 * max (sInf (z '' Icc (min s t) (max s t)))
    (sInf (z '' (Iic (min s t) ∪ Ici (max s t))))

/-- Zero-cost links between equivalent tree times allow any contour representative
of a vertex to be used in the chain formula (2). -/
def sphereDistance (h z : Profile) (s t : Time) : ℝ :=
  sInf {r | ∃ (n : ℕ) (p : Fin (n + 1) → Time),
    p 0 = s ∧ p (Fin.last n) = t ∧
    r = ∑ i : Fin n, if treeDistance h (p i.castSucc) (p i.succ) = 0
      then 0 else cyclicCost z (p i.castSucc) (p i.succ)}

def IsSphereQuotient (κ : ℝ) (h z : Profile) (Q : RootedSpace) : Prop :=
  ∃ π : Time → Q.carrier, Continuous π ∧ Function.Surjective π ∧ π time0 = Q.root ∧
    Q.measure = (volume : Measure Time).map π ∧
    ∀ s t, dist (π s) (π t) = κ * sphereDistance h z s t

abbrev TreeCode (n : ℕ) := Fin (n + 1) → List ℕ

def IsPlaneTree {n : ℕ} (T : TreeCode n) : Prop :=
  T 0 = [] ∧
  (∀ i j, i < j → List.Lex (· < ·) (T i) (T j)) ∧
  ∀ i, i ≠ 0 → ∃ p j, T i = T p ++ [j] ∧
    ∀ k < j, ∃ c, T c = T p ++ [k]

def children {n : ℕ} (T : TreeCode n) (p : Fin (n + 1)) : List (Fin (n + 1)) :=
  (List.finRange (n + 1)).filter (fun i => decide (∃ j, T i = T p ++ [j]))

def contour {n : ℕ} (T : TreeCode n) :
    ℕ → Fin (n + 1) → List (Fin (n + 1))
  | 0, _ => []
  | fuel + 1, p => (children T p).flatMap fun c => p :: contour T fuel c ++ [c]

structure DiscreteCode (n : ℕ) where
  tree : TreeCode n
  increments : Fin (n + 1) → Fin 3
  reverseRoot : Bool

def label {n : ℕ} (D : DiscreteCode n) (i : Fin (n + 1)) : ℤ :=
  ∑ j : Fin (n + 1), if j ≠ 0 ∧ (D.tree j).IsPrefix (D.tree i)
    then (D.increments j : ℤ) - 1 else 0

def successor {n : ℕ} (D : DiscreteCode n)
    (corners : List (Fin (n + 1))) (i : ℕ) : Option (Fin (n + 1)) :=
  let start := corners[i]?.getD 0
  let after := corners.drop (i + 1) ++ corners.take i
  after.find? (fun j => label D j = label D start - 1)

def CVSArc {n : ℕ} (D : DiscreteCode n) (u v : Option (Fin (n + 1))) : Prop :=
  let corners := contour D.tree n 0
  ∃ i < corners.length, u = corners[i]? ∧ v = successor D corners i

def CVSGraph {n : ℕ} (D : DiscreteCode n) : SimpleGraph (Option (Fin (n + 1))) where
  Adj u v := u ≠ v ∧ (CVSArc D u v ∨ CVSArc D v u)
  symm := ⟨fun {_ _} h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def cvsRoot {n : ℕ} (D : DiscreteCode n) : Option (Fin (n + 1)) :=
  if D.reverseRoot then successor D (contour D.tree n 0) 0 else some 0

def CVSRealization (α : ℝ) {n : ℕ} (D : DiscreteCode n) (Q : RootedSpace) : Prop :=
  ∃ e : Option (Fin (n + 1)) ≃ Q.carrier,
    e (cvsRoot D) = Q.root ∧
    Q.measure = ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ • (∑ v, Measure.dirac (e v)) ∧
    ∀ v w, dist (e v) (e w) =
      (n : ℝ) ^ (-(α - 1) / (2 * α)) * ((CVSGraph D).dist v w : ℝ)

def IsOffspringLaw (α : ℝ) (μ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ μ k) ∧ 0 < μ 0 ∧ (∑' k, μ k) = 1 ∧
    (∑' k : ℕ, (k : ℝ) * μ k) = 1 ∧
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ α * ∑' k : ℕ, μ (n + k)) atTop (𝓝 c)

def incrementWeight (p0 : ℝ) (j : Fin 3) : ℝ :=
  if j.val = 1 then p0 else (1 - p0) / 2

def sampleWeight (μ : ℕ → ℝ) (p0 : ℝ) {n : ℕ} (D : DiscreteCode n) : ℝ :=
  if IsPlaneTree D.tree ∧ D.increments 0 = 1 then
    (1 / 2) * (∏ i, μ (children D.tree i).length) *
      (∏ i : Fin (n + 1), if i = 0 then 1 else incrementWeight p0 (D.increments i))
  else 0

def sampleMass (μ : ℕ → ℝ) (p0 : ℝ) (n : ℕ) : ℝ :=
  ∑' D : DiscreteCode n, sampleWeight μ p0 D

def quadExpectation (μ : ℕ → ℝ) (p0 : ℝ)
    (Q : (n : ℕ) → DiscreteCode n → RootedSpace) (f : RootedSpace → ℝ) (n : ℕ) : ℝ :=
  (∑' D : DiscreteCode n, sampleWeight μ p0 D * f (Q n D)) / sampleMass μ p0 n

theorem main :
    ∀ (α : ℝ), 1 < α → α < 2 →
      ∀ (μ : ℕ → ℝ), IsOffspringLaw α μ →
      ∀ (p0 : ℝ), 0 ≤ p0 → p0 < 1 →
        ∃ κ : ℝ, 0 < κ ∧
          ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X : ℝ≥0 → Ω → ℝ) (H Z : Ω → Profile), IsStableSnake P α X H Z →
            ∀ (limit : Ω → RootedSpace), (∀ᵐ ω ∂P, IsSphereQuotient κ (H ω) (Z ω) (limit ω)) →
              (∀ f : RootedSpace → ℝ, IsTest f → AEMeasurable (f ∘ limit) P) →
              (∀ᵐ ω ∂P,
                Nonempty ((limit ω).carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
              (∀ Q : (n : ℕ) → DiscreteCode n → RootedSpace,
                (∀ n ≥ 2, ∀ D : DiscreteCode n, 0 < sampleWeight μ p0 D →
                  CVSRealization α D (Q n D)) →
                ∀ f : RootedSpace → ℝ, IsTest f →
                  Tendsto (quadExpectation μ p0 Q f)
                    (atTop ⊓ 𝓟 {n | 2 ≤ n ∧ 0 < sampleMass μ p0 n})
                    (𝓝 (∫ ω, f (limit ω) ∂P))) := by
  sorry

end

end OMA.S_arxiv_2405_05677
