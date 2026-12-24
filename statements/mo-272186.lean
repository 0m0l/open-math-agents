import Mathlib

/-!
# MO 272186: Infinite and Uncountable Brunnian Links in 3-Dimensional Euclidean Space

Source: https://mathoverflow.net/questions/272186

Question (Garabed Gulbenkian): Let `E(3)` be 3-dimensional Euclidean space with its standard
topology. Brunnian rings are subsets of `E(3)` which are simple closed curves. It is known that
an arbitrarily large finite set of Brunnian rings can be linked together in such a way that if
any one of them is removed, the remaining rings become unlinked (in particular, each distinct
pair of the remaining ones is unlinked). Is this still possible if the set of rings is infinite
or even uncountable?

We formalize the affirmative answer in its strongest form (for an uncountable, hence infinite,
compact family of pairwise disjoint simple closed curves in `E(3)`):
- Every ring is a simple closed curve (topological embedding of `Circle` into `E3`).
- A family of simple closed curves is simultaneously unlinked (`IsSimultaneouslyUnlinked`) if
  there exists a family of pairwise disjoint embedded closed 2-disks in `E3` bounding them
  (in particular, every distinct pair bounds disjoint embedded closed 2-disks).
- The full family is genuinely linked (`IsLinked`): it is not simultaneously unlinked, and in
  fact some ring is not even null-homotopic in the complement of the union of the remaining rings
  (for every parametrization of that ring as a simple closed curve).
- Removing any single ring leaves a simultaneously unlinked family.
-/

namespace OMA.S_mo_272186

/-- Three-dimensional Euclidean space `E(3)` with its standard topology. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed unit 2-disk in `ℂ` with its standard subspace topology. -/
abbrev ClosedDisk : Type := Metric.closedBall (0 : ℂ) 1

/-- The boundary inclusion of the unit circle into the closed unit 2-disk. -/
def circleToDisk (z : Circle) : ClosedDisk :=
  ⟨z.1, Metric.sphere_subset_closedBall z.2⟩

/-- A subset of `E3` is a simple closed curve if it is the image of a topological embedding of
the unit circle `Circle`. -/
def IsSimpleClosedCurve (C : Set E3) : Prop :=
  ∃ γ : Circle → E3, Topology.IsEmbedding γ ∧ Set.range γ = C

/-- A subset `D` of `E3` is an embedded closed 2-disk bounding `C` if there is a topological
embedding of `ClosedDisk` onto `D` sending the boundary circle onto `C`. -/
def IsEmbeddedDisk (D C : Set E3) : Prop :=
  ∃ e : ClosedDisk → E3,
    Topology.IsEmbedding e ∧ Set.range e = D ∧ Set.range (e ∘ circleToDisk) = C

/-- A family of curves in `E3` is simultaneously unlinked if they bound pairwise disjoint
embedded closed 2-disks in `E3`. In particular, every distinct pair bounds disjoint embedded
closed 2-disks. -/
def IsSimultaneouslyUnlinked {ι : Type*} (C : ι → Set E3) : Prop :=
  ∃ D : ι → Set E3,
    (∀ i, IsEmbeddedDisk (D i) (C i)) ∧ Pairwise (fun i j => Disjoint (D i) (D j))

/-- A family of curves in `E3` is linked if it is not simultaneously unlinked and some component
`C i₀` is not null-homotopic in the complement of the remaining components (for every topological
embedding `γ : Circle → E3` with range `C i₀`). -/
def IsLinked {ι : Type*} (C : ι → Set E3) : Prop :=
  ¬ IsSimultaneouslyUnlinked C ∧
  ∃ i₀ : ι, ∀ γ : Circle → E3, Topology.IsEmbedding γ → Set.range γ = C i₀ →
    ¬ ∃ F : ClosedDisk → E3,
      Continuous F ∧
      (∀ z : Circle, F (circleToDisk z) = γ z) ∧
      (∀ (w : ClosedDisk) (i : ι), i ≠ i₀ → F w ∉ C i)

/-- Affirmative answer to MO 272186: there exists an uncountable (hence infinite) family of
pairwise disjoint simple closed curves in `E3` with compact union which is linked as a whole,
yet removing any single curve leaves a simultaneously unlinked family. -/
theorem main :
    ∃ (ι : Type) (C : ι → Set E3),
      Uncountable ι ∧
      (∀ i, IsSimpleClosedCurve (C i)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      IsCompact (⋃ i, C i) ∧
      IsLinked C ∧
      ∀ j : ι, IsSimultaneouslyUnlinked (fun i : {i : ι // i ≠ j} => C i.1) := by sorry

end OMA.S_mo_272186
