import OMAStatements.S_arxiv_2509_21253
import Mathlib

namespace OMA.R_arxiv_2509_21253_R1

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

private abbrev Lattice (d : ℕ) := Fin d → ℤ
private abbrev Bond (d : ℕ) := Sym2 (Lattice d)
private abbrev UnitInterval := Set.Icc (0 : ℝ) 1

private noncomputable def euclideanNorm {d : ℕ} (x : Lattice d) : ℝ :=
  Real.sqrt (∑ i, (x i : ℝ) ^ 2)

private def connected {d : ℕ} (radius : ℝ) (ω : Bond d → Bool) (x y : Lattice d) : Prop :=
  Relation.ReflTransGen (fun u v =>
    u ≠ v ∧ euclideanNorm (v - u) ≤ radius ∧ ω (s(u, v)) = true) x y

/-- Each unordered pair has an independent Bernoulli coordinate. The
connection relation only uses pairs within the permitted bond range. -/
private noncomputable def law (d : ℕ) (p : UnitInterval) : Measure (Bond d → Bool) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)

private noncomputable def criticalParameter (d : ℕ) (radius : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p : UnitInterval, (p : ℝ) = r ∧
    0 < law d p {ω | {x | connected radius ω 0 x}.Infinite}}

private noncomputable def hitProbability {d : ℕ} (radius : ℝ) (p : UnitInterval)
    (z : Lattice d) (A : Finset (Lattice d)) : ℝ :=
  (law d p {ω | ∃ x ∈ A, connected radius ω z x}).toReal

private noncomputable def tau {d : ℕ} (radius : ℝ) (p : UnitInterval) (z : Lattice d) : ℝ :=
  (law d p {ω | connected radius ω 0 z}).toReal

private noncomputable def rieszCapacity {d : ℕ} (A : Finset (Lattice d)) : ℝ :=
  (sInf {energy : ℝ | ∃ μ : Lattice d → ℝ, (∀ x ∈ A, 0 ≤ μ x) ∧
    (∑ x ∈ A, μ x) = 1 ∧
    energy = ∑ x ∈ A, ∑ y ∈ A,
      (1 + euclideanNorm (y - x)) ^ (4 - (d : ℝ)) * μ x * μ y})⁻¹


/-- Absorb the part charged to the next generation and telescope
the drops of the sum of squared masses over capacities. -/
def H1 : Prop :=
  ∀ (N : ℕ) (E V : ℕ → ℝ) (K : ℝ), 0 ≤ K → 0 ≤ E 0 →
    E N = 0 → V N = 0 →
    (∀ i < N, E i ≤ K * (V i - V (i+1)) + E (i+1)/2) →
    ∑ i ∈ Finset.range N, E i ≤ 2*K*V 0

/-- Normalize a finite measure with a linear energy bound. -/
def H2 : Prop :=
  ∀ (X : Type) (A : Finset X) (k : X → X → ℝ) (m : X → ℝ) (P L : ℝ),
    0 < P → 0 < L → (∀ x ∈ A, 0 ≤ m x) → (∑ x ∈ A, m x) = P →
    (∀ x ∈ A, ∀ y ∈ A, 0 < k x y) →
    (∑ x ∈ A, ∑ y ∈ A, k x y * m x * m y) ≤ L*P →
    P ≤ L * (sInf {e : ℝ | ∃ μ : X → ℝ, (∀ x ∈ A, 0 ≤ μ x) ∧
      (∑ x ∈ A, μ x) = 1 ∧ e = ∑ x ∈ A, ∑ y ∈ A, k x y * μ x * μ y})⁻¹

/-- Construct the mass distribution by splitting in proportion to
capacity. E and V record generation sums with weight respectively
the scale kernel and the reciprocal of the capacity. -/
def H3 : Prop :=
  ∀ (d : ℕ), 6 < d → ∀ (F : Finset (Lattice d) → ℝ) (η κ : ℝ),
    0 < η → 0 < κ →
    ((∀ A B, A ⊆ B → F A ≤ F B) ∧
      (∀ B C, F (B ∪ C) ≤ F B + F C) ∧ (∀ x, F {x} = 1) ∧ F ∅ = 0 ∧
      (∀ (B C : Finset (Lattice d)) (x y : Lattice d), x ≠ y →
        (∀ u ∈ B, euclideanNorm (u-x) ≤ η * euclideanNorm (y-x)) →
        (∀ v ∈ C, euclideanNorm (v-y) ≤ η * euclideanNorm (y-x)) →
        κ * (1 + euclideanNorm (y-x)) ^ (4 - (d:ℝ)) * F B * F C ≤
          F B + F C - F (B ∪ C))) →
    ∃ K : ℝ, 0 < K ∧ ∀ A : Finset (Lattice d), A.Nonempty →
    ∃ (m : Lattice d → ℝ) (N : ℕ) (E V : ℕ → ℝ),
      (∀ x ∈ A, 0 ≤ m x) ∧ (∑ x ∈ A, m x) = F A ∧
      0 ≤ E 0 ∧ V 0 = F A ∧ E N = 0 ∧ V N = 0 ∧
      (∀ i < N, E i ≤ K * (V i - V (i+1)) + E (i+1)/2) ∧
      (∑ x ∈ A, ∑ y ∈ A, (1 + euclideanNorm (y - x)) ^ (4 - (d:ℝ)) * m x * m y)
        ≤ K * ∑ i ∈ Finset.range N, E i

/-- Percolation input with a gain in subadditivity for separated targets. -/
def H4 : Prop :=
  ∀ d : ℕ, 6 < d → ∀ radius : ℝ, 1 ≤ radius → ∀ p : UnitInterval,
      (p : ℝ) = criticalParameter d radius →
      let far := Filter.comap (@euclideanNorm d) atTop
      (∃ a : ℝ, 0 < a ∧ Tendsto (fun z => tau radius p z *
        euclideanNorm z ^ ((d : ℝ) - 2)) far (𝓝 a)) →
    ∃ (c η κ : ℝ) (F : Finset (Lattice d) → ℝ), 0 < c ∧ 0 < η ∧ 0 < κ ∧
      (∀ A, Tendsto (fun z => hitProbability radius p z A / tau radius p z) far (𝓝 (F A)) ∧
        c * rieszCapacity A ≤ F A) ∧
      (∀ A B, A ⊆ B → F A ≤ F B) ∧
      (∀ B C, F (B ∪ C) ≤ F B + F C) ∧ (∀ x, F {x} = 1) ∧ F ∅ = 0 ∧
      (∀ (B C : Finset (Lattice d)) (x y : Lattice d), x ≠ y →
        (∀ u ∈ B, euclideanNorm (u-x) ≤ η * euclideanNorm (y-x)) →
        (∀ v ∈ C, euclideanNorm (v-y) ≤ η * euclideanNorm (y-x)) →
        κ * (1 + euclideanNorm (y-x)) ^ (4 - (d:ℝ)) * F B * F C ≤
          F B + F C - F (B ∪ C))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2509_21253.main := by
  intro telescope normalize tree arms d hd r hr p hp far ht
  obtain ⟨c,η,κ,F,hc,hη,hκ,hf,hgap⟩ := arms d hd r hr p hp ht
  obtain ⟨K,hK,build⟩ := tree d hd F η κ hη hκ hgap
  refine ⟨c,2*K*K,hc,by positivity,?_⟩
  intro A
  refine ⟨F A,(hf A).1,(hf A).2,?_⟩
  rcases A.eq_empty_or_nonempty with h|h
  · subst A
    rw [hgap.2.2.2.1]
    change 0 ≤ 2*K*K*rieszCapacity (∅ : Finset (Lattice d))
    simp [rieszCapacity]
  obtain ⟨a,ha⟩ := h
  have pos : 0 < F A := by
    have hi := hgap.1 {a} A (Finset.singleton_subset_iff.mpr ha)
    rw [hgap.2.2.1] at hi
    linarith
  obtain ⟨m,N,E,V,nn,tot,e0,v0,en,vn,step,energy⟩ := build A ⟨a,ha⟩
  have bound := telescope N E V K hK.le e0 en vn step
  rw [v0] at bound
  apply normalize _ A (fun x y => (1 + euclideanNorm (y-x)) ^ (4 - (d:ℝ)))
    m (F A) (2*K*K) pos (by positivity) nn tot
  · intro x _ y _
    unfold euclideanNorm
    positivity
  · exact energy.trans ((mul_le_mul_of_nonneg_left bound hK.le).trans (by apply le_of_eq; ring))

end OMA.R_arxiv_2509_21253_R1
