import Mathlib

/-!
# Stationary diagonal differences in last-passage percolation

Source: https://mathoverflow.net/questions/210138

The edited question asks for a model with a known law for the difference of passage times
to two sites on the same diagonal, preserved as the diagonal advances. We give a geometric
model with independent weights. Each positive site on either axis has a geometric weight
with success probability 1/2. Each interior site has a geometric weight with success
probability 3/4. The geometric variables count failures before the first success.

For every natural i, j, d, the law of G(i+d,j) − G(i,j+d) is the law of the sum
of d independent geometric weights with success probability 1/2 minus a second sum of d
such weights, independent of the first. The law is exact on every diagonal where the
pair fits. This is the geometric version of the stationary boundary model in the second
answer. Any pair of reachable sites on one diagonal has this form up to exchanging them.

The passage-time recurrence is the up-right path maximum: on the axes there is one
predecessor, and in the interior a path chooses one of two predecessors. The origin
weight is set to zero, since the same origin weight cancels from each difference.
The finite rectangles used here give the finite marginals of the independent weights
on the quadrant. In a rectangle of side lengths m,n, coordinate (a,b) in the interior
weights corresponds to the lattice site (a+1,b+1).
-/

namespace OMA.S_mo_210138

open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev Slot (m n : ℕ) := Fin m ⊕ (Fin n ⊕ (Fin m × Fin n))
abbrev Weights (m n : ℕ) := Slot m n → ℕ

noncomputable def boundaryProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
noncomputable def bulkProb : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

noncomputable def siteLaw {m n : ℕ} : Slot m n → Measure ℕ
  | .inl _ | .inr (.inl _) => geometricMeasure boundaryProb
  | .inr (.inr _) => geometricMeasure bulkProb

noncomputable def rectangleLaw (m n : ℕ) : Measure (Weights m n) :=
  Measure.pi siteLaw

def passage (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | a + 1, 0 => passage H V W a 0 + H a
  | 0, b + 1 => passage H V W 0 b + V b
  | a + 1, b + 1 => max (passage H V W a (b + 1)) (passage H V W (a + 1) b) + W a b
termination_by a b => a + b
decreasing_by all_goals omega

def axisH {m n : ℕ} (w : Weights m n) (a : ℕ) : ℕ :=
  if h : a < m then w (.inl ⟨a, h⟩) else 0

def axisV {m n : ℕ} (w : Weights m n) (b : ℕ) : ℕ :=
  if h : b < n then w (.inr (.inl ⟨b, h⟩)) else 0

def interior {m n : ℕ} (w : Weights m n) (a b : ℕ) : ℕ :=
  if ha : a < m then
    if hb : b < n then w (.inr (.inr (⟨a, ha⟩, ⟨b, hb⟩))) else 0
  else 0

def lastPassage {m n : ℕ} (w : Weights m n) : ℕ → ℕ → ℕ :=
  passage (axisH w) (axisV w) (interior w)

def signedSum (d : ℕ) (z : Fin d ⊕ Fin d → ℕ) : ℤ :=
  (∑ a : Fin d, (z (.inl a) : ℤ)) - ∑ b : Fin d, (z (.inr b) : ℤ)

noncomputable def differenceLaw (d : ℕ) : Measure ℤ :=
  (Measure.pi (fun _ : Fin d ⊕ Fin d => geometricMeasure boundaryProb)).map (signedSum d)

theorem main :
    ∀ i j d : ℕ,
    (rectangleLaw (i + d) (j + d)).map
      (fun w => (lastPassage w (i + d) j : ℤ) - (lastPassage w i (j + d) : ℤ)) =
      differenceLaw d := by
  sorry

end OMA.S_mo_210138
