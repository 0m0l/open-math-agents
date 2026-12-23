import Mathlib

/-!
Source: https://mathoverflow.net/questions/255793

The post asks for estimates of the noncompactness coefficients of the critical Sobolev
embedding (I : W^{1,p}(\Omega) \to L^{np/(n-p)}(\Omega)). It states the general bound
`[T]φ ≤ ess ‖T‖ ≤ ‖T‖` for the Kuratowski, Istrățescu and Hausdorff measures and
uses noncompactness of the critical embedding to obtain `0 < [I]φ`. We formalize both
claims for continuous linear operators with complete target. We also give the
factorization estimate `[T ∘ S]φ ≤ ess ‖T‖ * ‖S‖` used in the edit when factoring
the critical embedding through the space with the localized Sobolev norm.

The covering definitions use infima of admissible radii or diameter bounds.
Closed balls give the same infimum as open balls. Separated sequences have all
their terms in the set. We include zero in the separation supremum so the
measure is zero when there is no separated sequence.
-/

namespace OMA.S_mo_255793

open Set

inductive MeasureKind
  | kuratowski
  | istratescu
  | hausdorff

/-- A finite cover by sets in which every pair has distance at most `r`. -/
def DiameterCover {E : Type} [MetricSpace E] (s : Set E) (r : ℝ) : Prop :=
  ∃ C : Set (Set E), C.Finite ∧ (∀ x ∈ s, ∃ A ∈ C, x ∈ A) ∧
    ∀ A ∈ C, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r

/-- A finite cover by closed balls with centers in the ambient space. -/
def BallCover {E : Type} [MetricSpace E] (s : Set E) (r : ℝ) : Prop :=
  ∃ C : Set E, C.Finite ∧ ∀ x ∈ s, ∃ c ∈ C, dist x c ≤ r

def Separated {E : Type} [MetricSpace E] (s : Set E) (r : ℝ) : Prop :=
  ∃ f : ℕ → E, (∀ i, f i ∈ s) ∧ ∀ i j, i ≠ j → r < dist (f i) (f j)

noncomputable def measure {E : Type} [MetricSpace E] (φ : MeasureKind) (s : Set E) : ℝ :=
  match φ with
  | .kuratowski => sInf {r | 0 ≤ r ∧ DiameterCover s r}
  | .istratescu => sSup ({0} ∪ {r | 0 ≤ r ∧ Separated s r})
  | .hausdorff => sInf {r | 0 ≤ r ∧ BallCover s r}

def Admissible {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : MeasureKind) (T : E →L[ℝ] F) (k : ℝ) : Prop :=
  0 < k ∧ ∀ s : Set E, Bornology.IsBounded s → measure φ (T '' s) ≤ k * measure φ s

noncomputable def coefficient {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : MeasureKind) (T : E →L[ℝ] F) : ℝ :=
  sInf {k | Admissible φ T k}

/-- Distance in operator norm to the compact continuous linear operators. -/
noncomputable def essentialNorm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) : ℝ :=
  sInf {r | ∃ K : E →L[ℝ] F, IsCompactOperator K ∧ r = ‖T - K‖}

theorem main :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (φ : MeasureKind),
    0 ≤ coefficient φ T ∧ coefficient φ T ≤ essentialNorm T ∧ essentialNorm T ≤ ‖T‖ ∧
      (0 < coefficient φ T ↔ ¬ IsCompactOperator T) ∧
      (∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (S : D →L[ℝ] E),
        coefficient φ (T.comp S) ≤ essentialNorm T * ‖S‖) := by
  sorry

end OMA.S_mo_255793
