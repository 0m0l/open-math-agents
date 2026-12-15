import Mathlib

/-!
# Mutual dependencies of BSDE solutions with markovian drivers with different starting points

Source: https://mathoverflow.net/questions/314499
Credit: @bufoproover

Let T ≥ 0 and let (Ω, ℱ, P) be a complete probability space carrying a
standard real Brownian motion W on [0,T]. Let (ℱ_s) be its usual augmented
natural filtration, with ℱ_T = ℱ. The augmentation adds all P-null sets
before taking the right-continuous modification of the filtration. For this
construction only, the Brownian path is held constant after T. Brownian
motion on [0,T] means the standard Brownian finite-dimensional laws at times
in that interval and almost sure path continuity there.

Let f : [0,T] × ℝ × ℝ → ℝ be bounded and jointly Lipschitz, using the
product max metric. For each t ∈ [0,T] and x ∈ ℝ, the source takes the
continuous, predictable, square-integrable solution Y^{t,x} on [0,T−t]
given by the Pardoux–Peng theorem, with uniqueness understood up to
indistinguishability. A solution here is a real-valued process with
continuous paths, predictable for the restriction of (ℱ_s) to [0,T−t],
whose path supremum of the absolute value is square-integrable, and which
satisfies, for each s ∈ [0,T−t], P-almost surely,
  Y^{t,x}_s = 1 + E_P[∫_s^{T−t} f(t+u, x+W_u, Y^{t,x}_u) du | ℱ_s].
The time integral is with respect to Lebesgue measure. The time argument of
Y and the conditioning time are both elapsed time, not calendar time.
Functions of time are represented on all nonnegative reals, but only their
restrictions to the stated domains enter the problem.

The requested assertion is that for every x ∈ ℝ, every ω ∈ Ω, and all
s,t ∈ [0,T] with s+t ≤ T,
  Y^{t,x}_s(ω) = E_P[Y^{t+s,x+W_s(ω)}_0].
On the right, the outer sample point ω fixes the starting position before
the expectation is taken over a separate sample variable. The conclusion
retains the source's literal pointwise quantifier for the given solution
representatives. This is not an assertion up to indistinguishability or
one restricted to a specially chosen Markov version, and it can fail on
an initial null event.
-/

namespace OMA.S_mo_314499

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [m : MeasurableSpace Ω]

def IsBrownianOn (P : Measure Ω) (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ContinuousOn (fun r => W r ω) (Set.Iic T)) ∧
    ∀ I : Finset ℝ≥0, (∀ r ∈ I, r ≤ T) →
      HasLaw (fun ω => I.restrict (fun r => W r ω))
        (BrownianReal.projectiveFamily I) P

noncomputable def standardFiltration (P : Measure Ω) [P.IsComplete]
    (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (hW : ∀ r ≤ T, StronglyMeasurable (W r)) : Filtration ℝ≥0 m := by
  let N := MeasurableSpace.generateFrom {A : Set Ω | P A = 0}
  have hN : N ≤ m := by
    apply MeasurableSpace.generateFrom_le
    intro A hA
    change P A = 0 at hA
    first
    | exact MeasurableSet.of_null hA
    | exact Measure.IsComplete.out hA
    | exact Measure.IsComplete.out A hA
    | exact?
  exact
    ((Filtration.natural (fun r : ℝ≥0 => W (min r T))
        (fun r => hW _ (min_le_right r T))) ⊔ Filtration.const ℝ≥0 N hN).rightCont

def filtrationUntil (F : Filtration ℝ≥0 m) (U : ℝ≥0) :
    Filtration (Set.Iic U) m where
  seq r := F r.val
  mono' := fun _ _ hrs => F.mono hrs
  le' r := F.le r.val

def IsBSDESolution (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (f : ℝ≥0 × ℝ × ℝ → ℝ)
    (t : ℝ≥0) (x : ℝ) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ ω, ContinuousOn (fun r => Y r ω) (Set.Iic (T - t))) ∧
    IsStronglyPredictable (filtrationUntil F (T - t)) (fun r => Y r.val) ∧
    MemLp (fun ω => ⨆ r : Set.Iic (T - t), |Y r.val ω|) 2 P ∧
    ∀ s ≤ T - t,
      let g : Ω → ℝ := fun ω =>
        ∫ u in (s : ℝ)..(↑(T - t) : ℝ),
          f (t + u.toNNReal, x + W u.toNNReal ω, Y u.toNNReal ω)
      Y s =ᵐ[P] fun ω => 1 + (P[g | F s]) ω

theorem main :
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
      (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
      (hW : ∀ r ≤ T, StronglyMeasurable (W r))
      (F : Filtration ℝ≥0 m) (f : ℝ≥0 × ℝ × ℝ → ℝ),
      IsBrownianOn P T W →
      F = standardFiltration P T W hW →
      F T = m →
      (∃ K : ℝ≥0, LipschitzOnWith K f {p | p.1 ≤ T}) →
      (∃ C : ℝ, ∀ p, p.1 ≤ T → |f p| ≤ C) →
      ∀ Y : ℝ≥0 → ℝ → ℝ≥0 → Ω → ℝ,
        (∀ t ≤ T, ∀ x, IsBSDESolution P F T W f t x (Y t x)) →
        ∀ (x : ℝ) (ω : Ω) (s t : ℝ≥0), s ≤ T → t ≤ T → s + t ≤ T →
          Y t x s ω = ∫ ω', Y (t + s) (x + W s ω) 0 ω' ∂P := by
  sorry

end OMA.S_mo_314499
