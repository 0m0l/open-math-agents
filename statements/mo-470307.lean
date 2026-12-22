import Mathlib

/-!
# Computability of the sampling distribution of a graphon limit

MathOverflow question 470307 (by Christopher King):
https://mathoverflow.net/questions/470307

Let G_i be a computable sequence of finite simple graphs that is effectively Cauchy
in the cut distance delta_square with a computable Cauchy modulus N : Q -> N,
converging to a limit graphon W. Is there a computable function that, given a
finite labeled simple graph H, outputs a computable real number equal to the exact
probability of sampling H from G(|H|, W) (with exact labeled graph equality, not up
to graph isomorphism)?
-/

namespace OMA.S_mo_470307

/-- A finite labeled simple graph encoded by its vertex count n and a list of
undirected edges among vertices 0, ..., n - 1. -/
abbrev FinGraph := ℕ × List (ℕ × ℕ)

/-- Symmetric, irreflexive adjacency indicator for a finite simple graph G. -/
def graphAdj (G : FinGraph) (u v : ℕ) : Bool :=
  decide (u ≠ v ∧ u < G.1 ∧ v < G.1 ∧ ((u, v) ∈ G.2 ∨ (v, u) ∈ G.2))

/-- Lebesgue probability measure restricted to the unit interval [0, 1]. -/
noncomputable def unitMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

/-- A graphon is a measurable, symmetric function W : R x R -> [0, 1]. -/
def IsGraphon (W : ℝ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry W) ∧
  (∀ x y : ℝ, W x y = W y x) ∧
  (∀ x y : ℝ, 0 ≤ W x y ∧ W x y ≤ 1)

/-- The step-function graphon W_G associated to a finite graph G on G.1 vertices,
partitioning [0, 1) into G.1 equal intervals. -/
noncomputable def stepGraphon (G : FinGraph) (x y : ℝ) : ℝ :=
  if graphAdj G (Int.toNat ⌊(G.1 : ℝ) * x⌋) (Int.toNat ⌊(G.1 : ℝ) * y⌋) then 1 else 0

/-- The cut norm ||U||_square = sup_{S, T measurable} |integral_{S x T} U(x, y) dx dy|. -/
noncomputable def cutNorm (U : ℝ → ℝ → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ S T : Set ℝ, MeasurableSet S ∧ MeasurableSet T ∧
    r = |∫ p in S ×ˢ T, U p.1 p.2 ∂(unitMeasure.prod unitMeasure)| }

/-- A measure-preserving bijection of [0, 1] with respect to Lebesgue measure. -/
def IsMeasurePreservingBij (φ : ℝ → ℝ) : Prop :=
  Set.BijOn φ (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ∧
  MeasureTheory.MeasurePreserving φ unitMeasure unitMeasure

/-- The cut distance delta_square(U, W) = inf_phi ||U - W^phi||_square over
measure-preserving bijections phi of [0, 1]. -/
noncomputable def cutDist (U W : ℝ → ℝ → ℝ) : ℝ :=
  sInf { d : ℝ | ∃ φ : ℝ → ℝ, IsMeasurePreservingBij φ ∧
    d = cutNorm (fun x y => U x y - W (φ x) (φ y)) }

/-- The ordered pairs (u, v) of vertices in Fin k with u < v. -/
def edgePairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun p => p.1 < p.2)

/-- The exact probability of sampling the labeled graph H on Fin H.1 from G(H.1, W). -/
noncomputable def sampleProb (H : FinGraph) (W : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x : Fin H.1 → ℝ,
    (∏ e ∈ edgePairs H.1,
      if graphAdj H e.1.1 e.2.1 then W (x e.1) (x e.2) else 1 - W (x e.1) (x e.2))
    ∂(MeasureTheory.Measure.pi fun _ : Fin H.1 => unitMeasure)

theorem main :
    ∀ (G : ℕ → FinGraph) (N : ℚ → ℕ) (W : ℝ → ℝ → ℝ),
      (∀ i : ℕ, 0 < (G i).1) →
      Computable G →
      Computable N →
      (∀ ε : ℚ, 0 < ε → ∀ n m : ℕ, N ε < n → N ε < m →
        cutDist (stepGraphon (G n)) (stepGraphon (G m)) < (ε : ℝ)) →
      IsGraphon W →
      Filter.Tendsto (fun n => cutDist (stepGraphon (G n)) W) Filter.atTop (nhds 0) →
      ∃ approx : FinGraph → ℕ → ℚ,
        Computable₂ approx ∧
        ∀ (H : FinGraph) (r : ℕ),
          |((approx H r : ℚ) : ℝ) - sampleProb H W| < (1 / 2 : ℝ) ^ r := by
  sorry

end OMA.S_mo_470307
