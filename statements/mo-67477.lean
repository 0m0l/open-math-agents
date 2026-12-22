import Mathlib

/-!
# Topological entropy and L² mixing in the same Markov system

Source: https://mathoverflow.net/questions/67477/how-can-the-topological-entropy-and-l2-mixing-rate-be-related
Credit: @kent234535

The symbolic system is the support shift of the time-one transition graph of
a reversible finite-state continuous-time Markov semigroup. The L² norm uses
the uniform stationary probability. The lag covariance of coordinate
observables is computed by summing the Markov cylinder weights. For the
rate-one complete-graph walk the entropy determines the decay exponent.
Four-state reversible walks with the same exit rate and the same symbolic
entropy can nonetheless have arbitrarily small positive decay exponents.
For independently evolving coordinates, the sampled shift has additive
entropy and the fully centered tensor has the sum of the coordinate decay
exponents. The sampling interval is one for every choice of speeds.
-/

namespace OMA.S_mo_67477

open scoped ENNReal Uniformity
noncomputable section

scoped instance finiteDiscreteUniformity (n : ℕ) : UniformSpace (Fin n) := ⊥

abbrev State (n : ℕ) := Fin (n + 2)
abbrev Path (n : ℕ) := ℕ → State n

variable {n : ℕ}

def average (f : State n → ℝ) : ℝ :=
  (∑ i, f i) / (n + 2 : ℕ)

def variance (f : State n → ℝ) : ℝ :=
  average (fun i => (f i - average f) ^ 2)

def l2Deviation (f : State n → ℝ) : ℝ := Real.sqrt (variance f)

def transition (c t : ℝ) (i j : State n) : ℝ :=
  (if i = j then Real.exp (-c * t) else 0) +
    (1 - Real.exp (-c * t)) / (n + 2 : ℕ)

def evolve (c t : ℝ) (f : State n → ℝ) : State n → ℝ :=
  fun i => ∑ j, transition c t i j * f j

def generator (c : ℝ) (f : State n → ℝ) : State n → ℝ :=
  fun i => c * (average f - f i)

def energy (c : ℝ) (f : State n → ℝ) : ℝ :=
  -average (fun i => f i * generator c f i)

def admissiblePaths (n : ℕ) (c : ℝ) : Set (Path n) :=
  {x | ∀ k : ℕ, 0 < transition c 1 (x k) (x (k + 1))}

def cylinderMass (c : ℝ) (x : Path n) (m : ℕ) : ℝ :=
  (∏ k : Fin m, transition c 1 (x k.val) (x (k.val + 1))) / (n + 2 : ℕ)

def wordPath {m : ℕ} (w : Fin m → State n) : Path n :=
  fun j => if hj : j < m then w ⟨j, hj⟩ else 0

def shift (n : ℕ) : Path n → Path n :=
  SymbolicDynamics.FullShift.shift 1

def iterateKernel (c : ℝ) : ℕ → (State n → ℝ) → State n → ℝ
  | 0, f => f
  | k + 1, f => evolve c 1 (iterateKernel c k f)

/-- The covariance of the observables at positions zero and `k`, obtained by
summing over the intermediate symbols with the stationary cylinder weights. -/
def lagCovariance (c : ℝ) (k : ℕ) (f g : State n → ℝ) : ℝ :=
  average (fun i => (f i - average f) * iterateKernel c k (fun j => g j - average g) i)

def completeGraphRate (n : ℕ) : ℝ := (n + 2 : ℕ) / ((n + 2 : ℕ) - (1 : ℝ))

def completeGraphRelation : Prop :=
  (∀ (n : ℕ) (c : ℝ) (k : ℕ) (f g : State n → ℝ),
    lagCovariance c k f g =
      ∑ w : Fin (k + 1) → State n, cylinderMass c (wordPath w) k *
        (f (w 0) - average f) * (g (w (Fin.last k)) - average g) ∧
    lagCovariance c k f g = Real.exp (-c * k) * lagCovariance c 0 f g) ∧
  (∀ n : ℕ, ∃ h : ℝ,
    Dynamics.coverEntropy (shift n) (admissiblePaths n (completeGraphRate n)) = (h : EReal) ∧
    completeGraphRate n = Real.exp h / (Real.exp h - 1) ∧
    (∀ i j : State n, generator (completeGraphRate n) (fun k => if j = k then 1 else 0) i =
      if i = j then -1 else 1 / ((n + 2 : ℕ) - (1 : ℝ))))

def swapRate (c : ℝ) : ℝ := 1 - 3 * c / 4

def swapWeight (c t : ℝ) : ℝ := (1 - Real.exp (-(2 * swapRate c) * t)) / 2

def fixedEvolve (c t : ℝ) (f : State 2 → ℝ) : State 2 → ℝ :=
  fun i => evolve c t f i + swapWeight c t * (evolve c t f i.rev - evolve c t f i)

def fixedTransition (c t : ℝ) (i j : State 2) : ℝ :=
  (1 - swapWeight c t) * transition c t i j + swapWeight c t * transition c t i.rev j

def fixedGenerator (c : ℝ) (f : State 2 → ℝ) (i : State 2) : ℝ :=
  generator c f i + swapRate c * (f i.rev - f i)

def fixedPaths (c : ℝ) : Set (Path 2) :=
  {x | ∀ k : ℕ, 0 < fixedTransition c 1 (x k) (x (k + 1))}

def fixedClockSeparation : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 4 / 3 →
    (∀ t ≥ 0, ∀ i : State 2,
      (∀ j, 0 ≤ fixedTransition c t i j ∧ fixedTransition c t i j = fixedTransition c t j i) ∧
      ∑ j, fixedTransition c t i j = 1) ∧
    (∀ t : ℝ, ∀ f : State 2 → ℝ, ∀ i,
      fixedEvolve c t f i = ∑ j, fixedTransition c t i j * f j) ∧
    (∀ t u : ℝ, ∀ f : State 2 → ℝ,
      fixedEvolve c 0 f = f ∧ fixedEvolve c (t + u) f = fixedEvolve c t (fixedEvolve c u f)) ∧
    (∀ f : State 2 → ℝ, ∀ i,
      HasDerivAt (fun t => fixedEvolve c t f i) (fixedGenerator c f i) 0) ∧
    (∀ i : State 2, fixedGenerator c (fun j => if i = j then 1 else 0) i = -1) ∧
    (∀ t ≥ 0, ∀ f : State 2 → ℝ,
      l2Deviation (fixedEvolve c t f) ≤ Real.exp (-c * t) * l2Deviation f) ∧
    (∃ f : State 2 → ℝ, 0 < l2Deviation f ∧ ∀ t ≥ 0,
      l2Deviation (fixedEvolve c t f) = Real.exp (-c * t) * l2Deviation f) ∧
    (Dynamics.coverEntropy (shift 2) (fixedPaths c) = ((Real.log 4) : EReal))

abbrev Configuration (n m : ℕ) := Fin (m + 2) → State n

def productTransition {m : ℕ} (rates : Fin (m + 2) → ℝ) (t : ℝ)
    (i j : Configuration n m) : ℝ :=
  ∏ a, transition (rates a) t (i a) (j a)

def productEvolve {m : ℕ} (rates : Fin (m + 2) → ℝ) (t : ℝ)
    (f : Configuration n m → ℝ) (i : Configuration n m) : ℝ :=
  ∑ j, productTransition rates t i j * f j

def tensorObservable {m : ℕ} (f : Fin (m + 2) → State n → ℝ) (i : Configuration n m) : ℝ :=
  ∏ a, f a (i a)

def productPaths {m : ℕ} (n : ℕ) (rates : Fin (m + 2) → ℝ) : Set (ℕ → Configuration n m) :=
  {x | ∀ k : ℕ, 0 < productTransition rates 1 (x k) (x (k + 1))}

def productShift (n m : ℕ) : (ℕ → Configuration n m) → (ℕ → Configuration n m) :=
  SymbolicDynamics.FullShift.shift 1

def sampledProductRelation : Prop :=
  ∀ (n m : ℕ) (rates : Fin (m + 2) → ℝ), (∀ a, 0 < rates a) →
    (∀ (t : ℝ) (f : Fin (m + 2) → State n → ℝ) (i : Configuration n m),
      productEvolve rates t (tensorObservable f) i = ∏ a, evolve (rates a) t (f a) (i a)) ∧
    (∀ (t : ℝ) (f : State n → ℝ), average f = 0 → ∀ i : Configuration n m,
      productEvolve rates t (tensorObservable (fun _ => f)) i =
        Real.exp (-(∑ a, rates a) * t) * tensorObservable (fun _ => f) i) ∧
    (∀ (t : ℝ) (f : State n → ℝ), average f = 0 → ∀ (a : Fin (m + 2)) (i : Configuration n m),
      productEvolve rates t (fun j => f (j a)) i = Real.exp (-(rates a) * t) * f (i a)) ∧
    (productPaths n rates = Set.univ ∧
      Dynamics.coverEntropy (productShift n m) (productPaths n rates) =
        ((((m + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ) : ℝ) : EReal))

def separation : Prop :=
  ∀ (n : ℕ) (c : ℝ), 0 < c →
    (∀ t ≥ 0, ∀ i : State n,
      (∀ j : State n, 0 ≤ transition c t i j ∧ transition c t i j = transition c t j i) ∧
      (∑ j, transition c t i j) = 1) ∧
    (∀ t u : ℝ, ∀ f : State n → ℝ,
      evolve c 0 f = f ∧ evolve c (t + u) f = evolve c t (evolve c u f) ∧
      average (evolve c t f) = average f) ∧
    (∀ f : State n → ℝ, ∀ i,
      HasDerivAt (fun t => evolve c t f i) (generator c f i) 0) ∧
    (∀ f : State n → ℝ, ∀ t : ℝ,
      l2Deviation (evolve c t f) = Real.exp (-c * t) * l2Deviation f ∧
      energy c f = c * variance f) ∧
    (∃ f : State n → ℝ, 0 < l2Deviation f) ∧
    (∀ x : Path n, ∀ m, 0 < cylinderMass c x m) ∧
    (admissiblePaths n c = Set.univ ∧
      Dynamics.coverEntropy (shift n) (admissiblePaths n c) =
        ((Real.log (n + 2 : ℕ)) : EReal))

theorem main : separation ∧ completeGraphRelation ∧ fixedClockSeparation ∧ sampledProductRelation := by
  sorry

end
end OMA.S_mo_67477
