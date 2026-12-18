import Mathlib

/-!
# Sudakov minoration for empirical Rademacher complexity

Source https://mathoverflow.net/questions/306747

A Gaussian packing minoration yields a pointwise Rademacher packing bound in
empirical mean absolute distance. Covering bounds follow by extending finite
separated sets, and the bounds persist when both sides are averaged over the
sample. The displayed mixed inequality, with a fixed sample on the left, can
fail. The supremum over samples can also fail with the averaged left side.
The stronger replacement of empirical entropy by supremum-norm entropy also
fails: the same rare-point example has two functions separated in the
supremum norm, while a sample avoiding the rare point has zero empirical
Rademacher complexity and the sample average can be made arbitrarily small.

The conclusion holds at every positive scale. Finite packings witness lower
bounds on the packing number. The bound for a covering number uses centers in
the evaluation set. This convention also bounds covering numbers with
unrestricted centers.

The sign space is finite. For a class with finite Rademacher complexity, the
same upper bounds hold for the full class and for all its finite subclasses.
For each sign vector, one may select a vector arbitrarily close to its
supremum and take the union of these finitely many selections. This avoids a
compactness assumption on the evaluation set.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_306747

abbrev Vec (n : ℕ) := Fin n → ℝ

def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def average {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

noncomputable def dot {n : ℕ} (v w : Vec n) : ℝ := ∑ i, v i * w i

noncomputable def peak {n : ℕ} (s : Finset (Vec n)) (absVal : Bool) (w : Vec n) : ℝ := by
  classical
  exact (insert 0 s).sup' (Finset.insert_nonempty _ _) fun v =>
    if absVal then |dot v w| else dot v w

noncomputable def rad {n : ℕ} (s : Finset (Vec n)) : ℝ :=
  average (fun b : Fin n → Bool => peak s true (fun i => sign (b i))) / n

def RadUpper {n : ℕ} (S : Set (Vec n)) (r : ℝ) : Prop :=
  ∀ s : Finset (Vec n), (↑s : Set (Vec n)) ⊆ S → rad s ≤ r

noncomputable def gaussian (n : ℕ) : Measure (Vec n) :=
  Measure.pi fun _ => gaussianReal 0 1

noncomputable def width {n : ℕ} (s : Finset (Vec n)) : ℝ :=
  ∫ g, peak s false g ∂gaussian n

noncomputable def euclidean {n : ℕ} (v w : Vec n) : ℝ :=
  Real.sqrt (∑ i, (v i - w i) ^ 2)

noncomputable def empirical {n : ℕ} (v w : Vec n) : ℝ :=
  (∑ i, |v i - w i|) / n

def Separated {V : Type*} (d : V → V → ℝ) (t : ℝ) (s : Finset V) : Prop :=
  (↑s : Set V).Pairwise fun v w => t < d v w

def PackLower {n : ℕ} (S : Set (Vec n)) (t : ℝ) (k : ℕ) : Prop :=
  ∃ s : Finset (Vec n), (↑s : Set (Vec n)) ⊆ S ∧ k ≤ s.card ∧ Separated empirical t s

def CoverLower {n : ℕ} (S : Set (Vec n)) (t : ℝ) (k : ℕ) : Prop :=
  ∀ s : Finset (Vec n), (↑s : Set (Vec n)) ⊆ S →
    (∀ v ∈ S, ∃ w ∈ s, empirical v w ≤ t) → k ≤ s.card

/-- The finite packing consequence of Gaussian Sudakov minoration. The width
uses the set with zero adjoined, and the original packing remains a packing of
that larger set. -/
def GaussianMinoration (C : ℝ) : Prop :=
  ∀ (n : ℕ) (s : Finset (Vec n)) (t : ℝ), 0 < t →
    Separated euclidean t s → t * Real.sqrt (Real.log s.card) ≤ C * width s

noncomputable def entropy (n k : ℕ) (t : ℝ) : ℝ :=
  t * Real.sqrt (Real.log k / n)

def evaluations {n : ℕ} {D : Type} (F : Set (D → ℝ)) (x : Fin n → D) : Set (Vec n) :=
  Set.range fun f : F => fun i => f.1 (x i)

noncomputable def finiteEvaluations {n : ℕ} {D : Type} (F : Finset (D → ℝ))
    (x : Fin n → D) : Finset (Vec n) := by
  classical
  exact F.image fun f i => f (x i)

/-- The supremum norm on real-valued functions on a finite nonempty domain. -/
noncomputable def supDist {D : Type} [Fintype D] [Nonempty D] (f g : D → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x => |f x - g x|

/-- A lower bound on the supremum-norm packing number of a function class. -/
def SupPackLower {D : Type} [Fintype D] [Nonempty D]
    (F : Set (D → ℝ)) (t : ℝ) (k : ℕ) : Prop :=
  ∃ s : Finset (D → ℝ), (↑s : Set (D → ℝ)) ⊆ F ∧ k ≤ s.card ∧
    Separated supDist t s

/-- A lower bound on the supremum-norm covering number of a function class,
with covering centers taken from the class as in the empirical metrics above. -/
def SupCoverLower {D : Type} [Fintype D] [Nonempty D]
    (F : Set (D → ℝ)) (t : ℝ) (k : ℕ) : Prop :=
  ∀ s : Finset (D → ℝ), (↑s : Set (D → ℝ)) ⊆ F →
    (∀ f ∈ F, ∃ g ∈ s, supDist f g ≤ t) → k ≤ s.card

/-- Gaussian minoration implies empirical packing and covering bounds, pointwise
and in expectation. The two versions with unmatched sample quantifiers fail, and
so does the stronger scalewise bound using supremum-norm packing or covering
entropy, both for a fixed sample and after averaging over samples. -/
theorem main :
    (∀ C > 0, GaussianMinoration C →
      ∃ K > 0,
        (∀ n ≥ 2, ∀ (S : Set (Vec n)) (t : ℝ) (k : ℕ) (r : ℝ), 0 < t →
          RadUpper S r → (PackLower S t k ∨ CoverLower S t k) →
          entropy n k t ≤ K * Real.log n * r) ∧
        (∀ (D : Type) [Fintype D] [Nonempty D], ∀ n ≥ 2,
          ∀ (F : Set (D → ℝ)) (t : ℝ) (k : (Fin n → D) → ℕ)
              (r : (Fin n → D) → ℝ), 0 < t →
          (∀ x, RadUpper (evaluations F x) (r x)) →
          (∀ x, PackLower (evaluations F x) t (k x) ∨
                CoverLower (evaluations F x) t (k x)) →
          average (fun x => entropy n (k x) t) ≤ K * Real.log n * average r)) ∧
    (∀ K > 0, ∃ (m : ℕ) (F : Finset (Fin (m + 2) → ℝ))
        (t : ℝ) (k : (Fin 2 → Fin (m + 2)) → ℕ) (x y : Fin 2 → Fin (m + 2)),
      0 < t ∧
      (∀ z, PackLower (evaluations (↑F) z) t (k z) ∧
            CoverLower (evaluations (↑F) z) t (k z)) ∧
      K * Real.log 2 * rad (finiteEvaluations F x) <
        average (fun z => entropy 2 (k z) t) ∧
      K * Real.log 2 * average (fun z : Fin 2 → Fin (m + 2) => rad (finiteEvaluations F z)) <
        entropy 2 (k y) t) ∧
    (∀ K > 0, ∃ (m : ℕ) (F : Finset (Fin (m + 2) → ℝ))
        (t : ℝ) (x : Fin 2 → Fin (m + 2)),
      0 < t ∧
      SupPackLower (↑F : Set (Fin (m + 2) → ℝ)) t 2 ∧
      SupCoverLower (↑F : Set (Fin (m + 2) → ℝ)) t 2 ∧
      K * Real.log 2 * rad (finiteEvaluations F x) < entropy 2 2 t ∧
      K * Real.log 2 * average (fun z : Fin 2 → Fin (m + 2) => rad (finiteEvaluations F z)) <
        entropy 2 2 t) := by sorry

end OMA.S_mo_306747
