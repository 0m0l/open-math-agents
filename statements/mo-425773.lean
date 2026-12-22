import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Data.Fin.Tuple.Basic

namespace OMA.S_mo_425773

open Set

/- Source: https://mathoverflow.net/questions/425773 by asv.
This is the equal-dimension step from the complementary-function lemma,
as in Perelman and Kapovitch, Corollary 6.10. The hypotheses on the fiber
maximum and on the augmented map are the geometric inputs. -/

def IsFiberMaximum {X Y : Type} (U : Set X) (f : X → Y) (h : X → ℝ) (x : X) : Prop :=
  ∀ y ∈ U, f y = f x → h y ≤ h x

theorem main :
    ∀ (X : Type) [MetricSpace X] (n : ℕ) (p : X)
      (f : X → Fin n → ℝ) (U : Set X),
    dimH (univ : Set X) ≤ n → IsOpen U → p ∈ U →
    (∃ K, LipschitzOnWith K f U) → IsOpenMap (fun x : U => f x.val) →
    (∃ h : X → ℝ,
      (∀ x ∈ U, ∀ y ∈ U, f x = f y →
        IsFiberMaximum U f h x → IsFiberMaximum U f h y → x = y) ∧
      (∀ x ∈ U, ¬ IsFiberMaximum U f h x →
        ∃ (V : Set X) (K : NNReal), x ∈ V ∧
          LipschitzOnWith K (fun z => Fin.snoc (α := fun _ => ℝ) (f z) (h z)) V ∧
          IsOpen ((fun z => Fin.snoc (α := fun _ => ℝ) (f z) (h z)) '' V))) →
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
      Topology.IsOpenEmbedding (fun x : W => f x.val) := by sorry

end OMA.S_mo_425773
