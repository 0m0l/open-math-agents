import Mathlib

/-!
# Classical multidimensional scaling can increase distance stress

Source: https://mathoverflow.net/questions/68530

The sampled vertices are two apices and eight rim vertices. Each apex is at
distance one from each rim vertex by a mesh edge, and the apices share an edge
of length `√2`. Distinct rim vertices are at graph distance two. This graph
can occur on a triangulated disk in three dimensions. Put the apices at heights
`±1/√2` and the rim vertices on an arc of radius `1/√2` in the middle plane.
Between consecutive rim vertices place a vertex on radius four. Cone this
zigzag path to each apex, then close one end with the triangle joining the
first rim vertex to both apices. Edges incident to a radius-four vertex are
longer than two, so these auxiliary vertices do not shorten sample distances.

Classical scaling takes positive spectral components of the double-centered
squared distances. The four projections below describe the eigenspaces
explicitly. Truncation keeps the first projection in dimension seven and
adds the second in dimension eight. Squared raw stress sums each unordered
pair twice. Metric stress MDS directly minimizes this objective and accepts
the same graph distances as input.
-/

namespace OMA.S_mo_68530

open scoped BigOperators

abbrev Vertex := Fin 10
abbrev QMatrix := Matrix Vertex Vertex ℚ

def apex (i : Vertex) : Prop := i.val < 2

instance (i : Vertex) : Decidable (apex i) := inferInstanceAs (Decidable (i.val < 2))

def pairType (i j : Vertex) : Fin 4 :=
  if i = j then 0 else
  if apex i then (if apex j then 1 else 2) else
  if apex j then 2 else 3

def inputSquare (k : Fin 4) : ℚ :=
  if k = 0 then 0 else if k = 1 then 2 else if k = 2 then 1 else 4

def squaredInput : QMatrix := fun i j => inputSquare (pairType i j)

noncomputable def graphDist (i j : Vertex) : ℝ :=
  Real.sqrt (squaredInput i j : ℝ)

def Edge (i j : Vertex) : Prop :=
  i ≠ j ∧ (apex i ∨ apex j)

/-- Triangle inequalities bound the cost of every edge path from below.
The one-edge or two-edge witnesses attain the bound for every distinct pair. -/
def GraphDistanceCertificate : Prop :=
  (∀ i j, graphDist i j = graphDist j i) ∧
  (∀ i j, graphDist i j = 0 ↔ i = j) ∧
  (∀ i j k, graphDist i k ≤ graphDist i j + graphDist j k) ∧
  ∀ i j, i = j ∨ Edge i j ∨
    ∃ k, Edge i k ∧ Edge k j ∧ graphDist i j = graphDist i k + graphDist k j

def between (i : Vertex) : ℚ := if apex i then -4 else 1

def projection (k : Fin 4) : QMatrix := fun i j =>
  if k = 0 then
    if ¬ apex i ∧ ¬ apex j then (if i = j then 1 else 0) - 1/8 else 0
  else if k = 1 then
    if apex i ∧ apex j then (if i = j then 1 else 0) - 1/2 else 0
  else if k = 2 then between i * between j / 40
  else 1/10

def centering : QMatrix := 1 - projection 3

def centeredGram : QMatrix := (-1/2 : ℚ) • (centering * squaredInput * centering)

def eigenvalue (k : Fin 4) : ℚ :=
  if k = 0 then 2 else if k = 1 then 1 else if k = 2 then -2 else 0

/-- The traces give the dimensions of the four mutually orthogonal projections. -/
def multiplicity (k : Fin 4) : ℚ := if k = 0 then 7 else 1

def SpectralCertificate : Prop :=
  (∀ a i j, projection a i j = projection a j i) ∧
  (∀ a b i j, (projection a * projection b) i j =
    if a = b then projection a i j else 0) ∧
  (∀ i j, (∑ a : Fin 4, projection a i j) = (1 : QMatrix) i j) ∧
  (∀ a, (∑ i : Vertex, projection a i i) = multiplicity a) ∧
  ∀ i j, centeredGram i j = ∑ a : Fin 4, eigenvalue a * projection a i j

/-- The positive Gram components kept in dimensions seven and eight. -/
def classicalGram (last : Bool) : QMatrix :=
  eigenvalue 0 • projection 0 +
    if last then eigenvalue 1 • projection 1 else 0

def squaredGramDist (B : QMatrix) (i j : Vertex) : ℚ :=
  B i i + B j j - 2 * B i j

noncomputable def rawStress (d : Vertex → Vertex → ℝ) : ℝ :=
  ∑ i, ∑ j, (d i j - graphDist i j)^2

noncomputable def classicalStress (last : Bool) : ℝ :=
  rawStress fun i j => Real.sqrt (squaredGramDist (classicalGram last) i j : ℝ)

def configurationSqDist {n : ℕ} (x : Vertex → Fin n → ℝ) (i j : Vertex) : ℝ :=
  ∑ k, (x i k - x j k)^2

/-- Metric stress MDS is distance least squares on the input geodesics. -/
noncomputable def metricStress {n : ℕ} (x : Vertex → Fin n → ℝ) : ℝ :=
  rawStress fun i j => Real.sqrt (configurationSqDist x i j)

noncomputable def bestStress (n : ℕ) : ℝ :=
  sInf (Set.range (fun x : Vertex → Fin n → ℝ => metricStress x))

theorem main :
    GraphDistanceCertificate ∧ SpectralCertificate ∧
    classicalStress false < classicalStress true ∧
    (∃ x : Vertex → Fin 8 → ℝ, metricStress x < classicalStress true) ∧
    ∀ n ≥ 1, bestStress (n + 1) ≤ bestStress n := by
  sorry

end OMA.S_mo_68530
