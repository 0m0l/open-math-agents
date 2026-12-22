import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Sym2
import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Derivative formula for capacity in critical percolation

Source: Amine Asselah, Bruno Schapira, and Perla Sousi,
*Derivative formula for capacities*, Section 1,
https://arxiv.org/abs/2511.01424.
The exact percolation conjecture, including its denominator and coefficient,
is Conjecture 1.5 of the cited companion paper, *Capacity in high dimensional
critical percolation*, https://arxiv.org/html/2509.21253v2.

The capacity uses the limit from Theorem 1.1 of the companion paper. The
incipient infinite cluster is defined there by conditioning the cluster of
zero on reaching a distant vertex and passing to the limit. Its two-point
function uses the conditional probability of reaching the specified vertex.
-/

namespace OMA.S_arxiv_2511_01424

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

noncomputable section

abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Bond (d : ℕ) := Sym2 (Lattice d)
abbrev Configuration (d : ℕ) := Set (Bond d)
abbrev UnitInterval := Set.Icc (0 : ℝ) 1

def euclideanNorm {d : ℕ} (x : Lattice d) : ℝ :=
  Real.sqrt (∑ i, (x i : ℝ) ^ 2)

def atInfinity (d : ℕ) : Filter (Lattice d) :=
  Filter.comap (@euclideanNorm d) atTop

/-- The finite-range bond model, with the nearest-neighbor model at range one.
The configuration has independent Bernoulli coordinates on unordered pairs.
Only pairs within the bond range participate in open paths. -/
def connected {d : ℕ} (radius : ℝ) (ω : Configuration d) :
    Lattice d → Lattice d → Prop :=
  Relation.ReflTransGen (fun x y =>
    x ≠ y ∧ euclideanNorm (y - x) ≤ radius ∧ s(x, y) ∈ ω)

def bondLaw (d : ℕ) (p : UnitInterval) : Measure (Configuration d) :=
  setBernoulli Set.univ p

def criticalParameter (d : ℕ) (radius : ℝ) : ℝ :=
  sInf {r | ∃ p : UnitInterval, (p : ℝ) = r ∧
    0 < bondLaw d p {ω | Set.Infinite {x | connected radius ω 0 x}}}

def hitEvent {d : ℕ} (radius : ℝ) (z : Lattice d)
    (A : Finset (Lattice d)) : Set (Configuration d) :=
  {ω | ∃ a ∈ A, connected radius ω z a}

def twoPoint {d : ℕ} (radius : ℝ) (p : UnitInterval) (z : Lattice d) : ℝ :=
  (bondLaw d p {ω | connected radius ω 0 z}).toReal

def capacityRatio {d : ℕ} (radius : ℝ) (p : UnitInterval)
    (A : Finset (Lattice d)) (z : Lattice d) : ℝ :=
  (bondLaw d p (hitEvent radius z A)).toReal / twoPoint radius p z

/-- Conditional probability that the cluster of zero contains `z`, given
that it contains `w`. Its limit as `w` goes to infinity is the incipient
infinite cluster two-point function at `z`. -/
def conditionalTwoPoint {d : ℕ} (radius : ℝ) (p : UnitInterval)
    (z w : Lattice d) : ℝ :=
  (bondLaw d p {ω | connected radius ω 0 z ∧ connected radius ω 0 w}).toReal /
    twoPoint radius p w

theorem main :
    ∀ (d : ℕ), 6 < d → ∀ (radius : ℝ), 1 ≤ radius →
      ∀ (p : UnitInterval), (p : ℝ) = criticalParameter d radius →
        (∃ a : ℝ, 0 < a ∧
          Tendsto (fun z => twoPoint radius p z * euclideanNorm z ^ ((d : ℝ) - 2))
            (atInfinity d) (𝓝 a)) →
        ∃ (pCapacity : Finset (Lattice d) → ℝ) (incipientTwoPoint : Lattice d → ℝ),
          (∀ A, Tendsto (capacityRatio radius p A) (atInfinity d) (𝓝 (pCapacity A))) ∧
          (∀ z, Tendsto (conditionalTwoPoint radius p z)
            (atInfinity d) (𝓝 (incipientTwoPoint z))) ∧
          ∀ A B : Finset (Lattice d),
            Tendsto
              (fun z => (pCapacity A + pCapacity B -
                  pCapacity (A ∪ B.image (fun b => z + b))) / incipientTwoPoint z)
              (atInfinity d) (𝓝 (pCapacity A * pCapacity B)) := by
  sorry

end

end OMA.S_arxiv_2511_01424
