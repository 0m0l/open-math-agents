import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic

/-!
# Compatible local convex combinations on the two-sphere

Source: https://mathoverflow.net/questions/472744
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The post asks whether the sphere has an open cover carrying continuous convex
combination operations that agree on overlaps. We state the author's proposed
negative answer. The operations satisfy the binary endpoint and idempotence laws,
permutation invariance, and the flattening law for a mixture with one more point.
-/

namespace OMA.S_mo_472744

abbrev Weights (n : ℕ) := ↥(stdSimplex ℝ (Fin n))

/-- Continuous operations with the convex combination laws from the post. -/
structure ConvexOperations (X : Type) [TopologicalSpace X] where
  combine (n : ℕ) : Weights n → (Fin n → X) → X
  continuous_combine (n : ℕ) (hn : 2 ≤ n) :
    Continuous (fun q : Weights n × (Fin n → X) => combine n q.1 q.2)
  endpoint (t : Weights 2) (p : Fin 2 → X) (h : t.val 0 = 1) :
    combine 2 t p = p 0
  idempotent (t : Weights 2) (x : X) : combine 2 t (fun _ => x) = x
  permute (n : ℕ) (σ : Equiv.Perm (Fin n)) (w w' : Weights n) (p : Fin n → X)
      (hw : ∀ i, w'.val i = w.val (σ i)) :
    combine n w' (p ∘ σ) = combine n w p
  flatten (n : ℕ) (t : Weights 2) (w : Weights n) (w' : Weights (n + 1))
      (p : Fin n → X) (x : X)
      (hw : ∀ i : Fin n, w'.val i.castSucc = t.val 0 * w.val i)
      (hlast : w'.val (Fin.last n) = t.val 1) :
    combine 2 t ![combine n w p, x] = combine (n + 1) w' (Fin.snoc p x)

/-- A cover with convex operations agreeing on all tuples in each overlap. -/
def LocallyConvexable (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (cover : Set (Set X)) (ops : ∀ U : cover, ConvexOperations (↥U.val)),
    (∀ U : cover, IsOpen U.val) ∧ (∀ x : X, ∃ U : cover, x ∈ U.val) ∧
    ∀ (U V : cover) (n : ℕ) (w : Weights n) (p : Fin n → X)
      (hU : ∀ i, p i ∈ U.val) (hV : ∀ i, p i ∈ V.val),
        (ops U |>.combine n w (fun i => ⟨p i, hU i⟩)).val =
          (ops V |>.combine n w (fun i => ⟨p i, hV i⟩)).val

/-- The two-sphere has no compatible continuous local convex combination operations. -/
theorem main : ¬ LocallyConvexable (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  sorry

end OMA.S_mo_472744
