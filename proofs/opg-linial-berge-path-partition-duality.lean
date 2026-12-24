import OMAStatements.S_opg_linial_berge_path_partition_duality
import Mathlib

/-
Adapted from Marc Lelarge, The numerical Linial–Berge path partition inequality.
https://github.com/mlelarge/linial-berge-lean/tree/8ac1f5dfd538f95d3d21225ae4dc197a442183ae
PALOMAR-2026-12-18-000183. Ported to this toolchain and converted to indexed paths and global colours.

MIT License

Copyright (c) 2026 Marc Lelarge

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
namespace LinialBerge

universe u

/-- A loopless digraph on `V`. Opposite arcs are allowed. Finiteness is supplied
by a `Fintype V` instance where finite enumerations are needed. -/
structure Digraph (V : Type u) where
  arc : V → V → Prop
  loopless : ∀ v, ¬ arc v v

variable {V : Type u}

/-- Spanning inclusion of digraphs on the same vertex type. -/
def ArcIncluded (H D : Digraph V) : Prop :=
  ∀ u v, H.arc u v → D.arc u v

/-- A directed path is a nonempty, repetition-free list whose consecutive
vertices are joined by arcs. -/
def IsPath (D : Digraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ List.IsChain D.arc p

/-- A finite path partition. The unique-path condition, together with nodupness
of each path, says that every vertex occurs exactly once. -/
structure PathPartition (D : Digraph V) where
  paths : Finset (List V)
  path_spec : ∀ p ∈ paths, IsPath D p
  cover : ∀ v, ∃! p, p ∈ paths ∧ v ∈ p

/-- The `k`-norm of a path partition. In particular, a singleton path
contributes `min k 1`, hence one when `k` is positive. -/
def PathPartition.norm {D : Digraph V} (P : PathPartition D) (k : ℕ) : ℕ :=
  P.paths.sum fun p => min k p.length

lemma isPath_singleton (D : Digraph V) (v : V) : IsPath D [v] := by
  simp [IsPath]

section FiniteVertices

variable [Fintype V] [DecidableEq V]

/-- The partition into singleton paths, also valid when `V` is empty. -/
def singletonPartition (D : Digraph V) : PathPartition D where
  paths := Finset.univ.image fun v => [v]
  path_spec := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    exact isPath_singleton D v
  cover := by
    intro v
    refine ⟨[v], ?_, ?_⟩
    · exact ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, by simp⟩
    · intro q hq
      rcases Finset.mem_image.mp hq.1 with ⟨w, _, rfl⟩
      have hvw : v = w := by simpa using hq.2
      cases hvw
      rfl

end FiniteVertices

/-- Stability in a digraph: no arc has both endpoints in the set. Since the
endpoint quantifiers range over all ordered pairs, arcs in either direction
are excluded. -/
def Stable (D : Digraph V) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ¬ D.arc u v

/-- A partial coloring by `k` pairwise disjoint stable classes. -/
structure PartialColoring (D : Digraph V) (k : ℕ) where
  classes : Fin k → Finset V
  stable_classes : ∀ i, Stable D (classes i)
  disjoint_classes : ∀ i j, i ≠ j → Disjoint (classes i) (classes j)

/-- The number of colored vertices, counted by class. -/
def PartialColoring.size {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) : ℕ :=
  ∑ i, (C.classes i).card

/-- The all-empty partial coloring. -/
def emptyPartialColoring (D : Digraph V) (k : ℕ) : PartialColoring D k where
  classes := fun _ => ∅
  stable_classes := by
    intro i
    simp [Stable]
  disjoint_classes := by
    intro i j _
    simp

/-- Transport a path partition along spanning arc inclusion. The underlying
finite set of vertex lists is unchanged. -/
def PathPartition.lift {H D : Digraph V} (P : PathPartition H)
    (h : ArcIncluded H D) : PathPartition D where
  paths := P.paths
  path_spec := by
    intro p hp
    rcases P.path_spec p hp with ⟨hne, hnodup, hchain⟩
    refine ⟨hne, hnodup, ?_⟩
    refine List.IsChain.imp ?_ hchain
    intro u v huv
    exact h u v huv
  cover := P.cover

@[simp] theorem lift_norm_eq {H D : Digraph V} (P : PathPartition H)
    (h : ArcIncluded H D) (k : ℕ) :
    (P.lift h).norm k = P.norm k := by
  rfl

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]

/-- The norm of a path partition is attained at some natural number. -/
lemma exists_pathPartition_norm (D : Digraph V) (k : ℕ) :
    ∃ n : ℕ, ∃ P : PathPartition D, P.norm k = n := by
  exact ⟨(singletonPartition D).norm k, singletonPartition D, rfl⟩

/-- The minimum norm of a path partition of `D`.  The singleton partition
ensures that the defining search is nonempty, including when `V` is empty. -/
noncomputable def minPathNorm (D : Digraph V) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_pathPartition_norm D k)

/-- The minimum path-partition norm is attained. -/
lemma minPathNorm_attained (D : Digraph V) (k : ℕ) :
    ∃ P : PathPartition D, P.norm k = minPathNorm D k := by
  classical
  unfold minPathNorm
  exact Nat.find_spec (exists_pathPartition_norm D k)

/-- A chosen path partition attaining `minPathNorm`. -/
noncomputable def optimalPathPartition (D : Digraph V) (k : ℕ) : PathPartition D :=
  Classical.choose (minPathNorm_attained D k)

@[simp] lemma optimalPathPartition_norm (D : Digraph V) (k : ℕ) :
    (optimalPathPartition D k).norm k = minPathNorm D k := by
  unfold optimalPathPartition
  exact Classical.choose_spec (minPathNorm_attained D k)

/-- Every path-partition norm bounds the minimum from above. -/
lemma minPathNorm_le (D : Digraph V) (k : ℕ) (P : PathPartition D) :
    minPathNorm D k ≤ P.norm k := by
  classical
  unfold minPathNorm
  apply le_of_not_gt
  intro hlt
  exact (Nat.find_min (exists_pathPartition_norm D k) hlt) ⟨P, rfl⟩

/-- Transporting a partition along arc inclusion gives the corresponding
comparison with an arbitrary partition of the spanning subgraph. -/
lemma minPathNorm_le_lift {H D : Digraph V} (hHD : ArcIncluded H D)
    (k : ℕ) (P : PathPartition H) :
    minPathNorm D k ≤ P.norm k := by
  calc
    minPathNorm D k ≤ (P.lift hHD).norm k := minPathNorm_le D k _
    _ = P.norm k := lift_norm_eq P hHD k

/-- Adding arcs cannot increase the minimum path-partition norm. -/
theorem minPathNorm_le_of_arcIncluded {H D : Digraph V}
    (hHD : ArcIncluded H D) (k : ℕ) :
    minPathNorm D k ≤ minPathNorm H k := by
  calc
    minPathNorm D k ≤ (optimalPathPartition H k).norm k :=
      minPathNorm_le_lift hHD k (optimalPathPartition H k)
    _ = minPathNorm H k := optimalPathPartition_norm H k

/-- For positive `k`, the singleton partition has exactly `|V|` as its norm. -/
lemma singletonPartition_norm (D : Digraph V) {k : ℕ} (hk : 0 < k) :
    (singletonPartition D).norm k = Fintype.card V := by
  classical
  have hk1 : 1 ≤ k := hk
  change ((Finset.univ.image fun v : V => [v]).sum fun p => min k p.length) =
    Fintype.card V
  have hinj : ∀ x ∈ (Finset.univ : Finset V), ∀ y ∈ (Finset.univ : Finset V),
      [x] = [y] → x = y := by
    intro x _ y _ hxy
    simpa using hxy
  rw [Finset.sum_image hinj]
  simp [min_eq_right hk1]

/-- Consequently all minimum norms lie in the range `0, …, |V|` for positive
`k`. -/
lemma minPathNorm_le_card (D : Digraph V) {k : ℕ} (hk : 0 < k) :
    minPathNorm D k ≤ Fintype.card V := by
  calc
    minPathNorm D k ≤ (singletonPartition D).norm k := minPathNorm_le D k _
    _ = Fintype.card V := singletonPartition_norm D hk

end FiniteVertices

end LinialBerge

-- Handoff: minimum path norms are attained, bounded by `|V|` for positive `k`,
-- and monotone under adding arcs.  Next: develop the union/cardinality facts
-- for partial colorings and define an attained, finitely bounded maximum
-- coloring size, with its monotonicity under arc inclusion.

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- The set of vertices occurring in some class of a partial coloring. -/
def PartialColoring.vertices {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) : Finset V :=
  Finset.univ.biUnion C.classes

@[simp] lemma PartialColoring.mem_vertices {D : Digraph V} {k : ℕ}
    {C : PartialColoring D k} {v : V} :
    v ∈ C.vertices ↔ ∃ i, v ∈ C.classes i := by
  classical
  simp [PartialColoring.vertices]

/-- Pairwise disjointness makes the coloring size the cardinality of its union. -/
lemma PartialColoring.card_vertices {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) :
    C.vertices.card = C.size := by
  classical
  unfold PartialColoring.vertices PartialColoring.size
  apply Finset.card_biUnion
  intro i _ j _ hij
  exact C.disjoint_classes i j hij

/-- A partial coloring colors at most all the vertices. -/
lemma PartialColoring.size_le_card {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) :
    C.size ≤ Fintype.card V := by
  calc
    C.size = C.vertices.card := C.card_vertices.symm
    _ ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

/-- Restrict a partial coloring to a spanning subgraph. Stability is preserved
because the subgraph has fewer arcs. -/
def PartialColoring.toSubgraph {H D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) (hHD : ArcIncluded H D) :
    PartialColoring H k where
  classes := C.classes
  stable_classes := by
    intro i u hu v hv huv
    exact C.stable_classes i u hu v hv (hHD u v huv)
  disjoint_classes := C.disjoint_classes

@[simp] lemma PartialColoring.size_toSubgraph {H D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) (hHD : ArcIncluded H D) :
    (C.toSubgraph hHD).size = C.size := by
  rfl

/-- The finite search space of attainable coloring sizes. -/
noncomputable def attainableColoringSizes (D : Digraph V) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V + 1)).filter fun n =>
    ∃ C : PartialColoring D k, C.size = n

lemma zero_mem_attainableColoringSizes (D : Digraph V) (k : ℕ) :
    0 ∈ attainableColoringSizes D k := by
  classical
  rw [attainableColoringSizes, Finset.mem_filter]
  refine ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
  refine ⟨emptyPartialColoring D k, ?_⟩
  simp [PartialColoring.size, emptyPartialColoring]

lemma attainableColoringSizes_nonempty (D : Digraph V) (k : ℕ) :
    (attainableColoringSizes D k).Nonempty := by
  exact ⟨0, zero_mem_attainableColoringSizes D k⟩

/-- The largest size of a partial coloring by `k` classes. -/
noncomputable def maxColoringSize (D : Digraph V) (k : ℕ) : ℕ :=
  (attainableColoringSizes D k).max' (attainableColoringSizes_nonempty D k)

/-- The maximum coloring size is attained. -/
lemma maxColoringSize_attained (D : Digraph V) (k : ℕ) :
    ∃ C : PartialColoring D k, C.size = maxColoringSize D k := by
  classical
  have hmem : maxColoringSize D k ∈ attainableColoringSizes D k := by
    unfold maxColoringSize
    exact Finset.max'_mem _ _
  rw [attainableColoringSizes, Finset.mem_filter] at hmem
  exact hmem.2

/-- Every partial coloring is bounded by the maximum coloring size. -/
lemma partialColoringSize_le_max (D : Digraph V) (k : ℕ)
    (C : PartialColoring D k) :
    C.size ≤ maxColoringSize D k := by
  classical
  have hmem : C.size ∈ attainableColoringSizes D k := by
    rw [attainableColoringSizes, Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le C.size_le_card), ⟨C, rfl⟩⟩
  unfold maxColoringSize
  exact Finset.le_max' _ _ hmem

lemma maxColoringSize_le_card (D : Digraph V) (k : ℕ) :
    maxColoringSize D k ≤ Fintype.card V := by
  rcases maxColoringSize_attained D k with ⟨C, hC⟩
  calc
    maxColoringSize D k = C.size := hC.symm
    _ ≤ Fintype.card V := C.size_le_card

/-- A chosen partial coloring attaining `maxColoringSize`. -/
noncomputable def optimalPartialColoring (D : Digraph V) (k : ℕ) :
    PartialColoring D k :=
  Classical.choose (maxColoringSize_attained D k)

@[simp] lemma optimalPartialColoring_size (D : Digraph V) (k : ℕ) :
    (optimalPartialColoring D k).size = maxColoringSize D k := by
  unfold optimalPartialColoring
  exact Classical.choose_spec (maxColoringSize_attained D k)

/-- Adding arcs cannot increase the maximum partial-coloring size. -/
theorem maxColoringSize_le_of_arcIncluded {H D : Digraph V}
    (hHD : ArcIncluded H D) (k : ℕ) :
    maxColoringSize D k ≤ maxColoringSize H k := by
  calc
    maxColoringSize D k = (optimalPartialColoring D k).size :=
      (optimalPartialColoring_size D k).symm
    _ = ((optimalPartialColoring D k).toSubgraph hHD).size := by
      rfl
    _ ≤ maxColoringSize H k := partialColoringSize_le_max H k _

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- A colored vertex belongs to exactly one class of a partial coloring. -/
lemma PartialColoring.exists_unique_class {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) {v : V} (hv : v ∈ C.vertices) :
    ∃! i : Fin k, v ∈ C.classes i := by
  classical
  rcases PartialColoring.mem_vertices.mp hv with ⟨i, hi⟩
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact (Finset.disjoint_left.mp (C.disjoint_classes j i hji)) hj hi

/-- The canonical class function on the colored-vertex subtype. -/
noncomputable def PartialColoring.classOf {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) (v : C.vertices) : Fin k :=
  Classical.choose (C.exists_unique_class v.property)

/-- The canonical class function picks a class containing the vertex. -/
lemma PartialColoring.mem_classes_classOf {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) (v : C.vertices) :
    (v : V) ∈ C.classes (C.classOf v) := by
  classical
  unfold PartialColoring.classOf
  exact (Classical.choose_spec (C.exists_unique_class v.property)).1

/-- The class containing a colored vertex determines its canonical class. -/
lemma PartialColoring.classOf_eq_of_mem {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) {v : C.vertices} {i : Fin k}
    (hi : (v : V) ∈ C.classes i) :
    C.classOf v = i := by
  by_contra hne
  exact (Finset.disjoint_left.mp
    (C.disjoint_classes (C.classOf v) i hne))
    (C.mem_classes_classOf v) hi

@[simp] lemma PartialColoring.classOf_eq_iff {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) {v : C.vertices} {i : Fin k} :
    C.classOf v = i ↔ (v : V) ∈ C.classes i := by
  constructor
  · intro h
    rw [← h]
    exact C.mem_classes_classOf v
  · intro h
    exact C.classOf_eq_of_mem h

/-- The canonical class function is proper: adjacent colored vertices receive
different classes. -/
lemma PartialColoring.classOf_ne_of_arc {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) {u v : C.vertices}
    (huv : D.arc (u : V) (v : V)) :
    C.classOf u ≠ C.classOf v := by
  intro h
  have hv : (v : V) ∈ C.classes (C.classOf u) := by
    rw [h]
    exact C.mem_classes_classOf v
  exact C.stable_classes (C.classOf u) (u : V) (C.mem_classes_classOf u)
    (v : V) hv huv

/-- The digraph induced on a finite set of vertices. -/
def Digraph.induced (D : Digraph V) (s : Finset V) : Digraph s where
  arc u v := D.arc u v
  loopless v := D.loopless v

/-- Inverse construction: the fibers of a proper `Fin k`-coloring form a
partial coloring. -/
def PartialColoring.ofProper (D : Digraph V) (k : ℕ)
    (f : V → Fin k) (hf : ∀ u v, D.arc u v → f u ≠ f v) :
    PartialColoring D k where
  classes i := Finset.univ.filter fun v => f v = i
  stable_classes := by
    intro i u hu v hv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hf u v huv (hu.trans hv.symm)
  disjoint_classes := by
    intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)

@[simp] lemma PartialColoring.mem_classes_ofProper (D : Digraph V) (k : ℕ)
    (f : V → Fin k) (hf : ∀ u v, D.arc u v → f u ≠ f v)
    (i : Fin k) (v : V) :
    v ∈ (PartialColoring.ofProper D k f hf).classes i ↔ f v = i := by
  simp [PartialColoring.ofProper]

/-- The fiber classes of a total proper coloring cover every vertex. -/
lemma PartialColoring.vertices_ofProper (D : Digraph V) (k : ℕ)
    (f : V → Fin k) (hf : ∀ u v, D.arc u v → f u ≠ f v) :
    (PartialColoring.ofProper D k f hf).vertices = Finset.univ := by
  ext v
  constructor
  · intro _
    exact Finset.mem_univ v
  · intro _
    exact PartialColoring.mem_vertices.mpr ⟨f v, by simp⟩

/-- The partial coloring obtained from a total proper coloring has size
exactly the number of vertices. -/
@[simp] lemma PartialColoring.size_ofProper (D : Digraph V) (k : ℕ)
    (f : V → Fin k) (hf : ∀ u v, D.arc u v → f u ≠ f v) :
    (PartialColoring.ofProper D k f hf).size = Fintype.card V := by
  calc
    (PartialColoring.ofProper D k f hf).size =
        (PartialColoring.ofProper D k f hf).vertices.card :=
      (PartialColoring.ofProper D k f hf).card_vertices.symm
    _ = (Finset.univ : Finset V).card := by
      rw [PartialColoring.vertices_ofProper D k f hf]
    _ = Fintype.card V := Finset.card_univ

/-- Rebuild a partial coloring on its colored vertices from the canonical
proper class function. -/
noncomputable def PartialColoring.inducedColoring {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) :
    PartialColoring (D.induced C.vertices) k :=
  PartialColoring.ofProper (D.induced C.vertices) k C.classOf
    (fun _ _ huv => C.classOf_ne_of_arc huv)

/-- Passing to the canonical proper coloring and back preserves coloring size. -/
@[simp] theorem PartialColoring.size_inducedColoring {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) :
    C.inducedColoring.size = C.size := by
  calc
    C.inducedColoring.size = Fintype.card C.vertices := by
      unfold PartialColoring.inducedColoring
      apply PartialColoring.size_ofProper
    _ = C.vertices.card := Fintype.card_coe C.vertices
    _ = C.size := C.card_vertices

/-- A total proper coloring uses the largest possible number of colored
vertices. -/
theorem maxColoringSize_eq_card_ofProper (D : Digraph V) (k : ℕ)
    (f : V → Fin k) (hf : ∀ u v, D.arc u v → f u ≠ f v) :
    maxColoringSize D k = Fintype.card V := by
  apply le_antisymm (maxColoringSize_le_card D k)
  calc
    Fintype.card V = (PartialColoring.ofProper D k f hf).size :=
      (PartialColoring.size_ofProper D k f hf).symm
    _ ≤ maxColoringSize D k := partialColoringSize_le_max D k _

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]

/-- A partial coloring that colors every vertex extends to a total proper
coloring, compatibly with every original color class. -/
theorem PartialColoring.exists_proper_extension_of_size_eq_card
    {D : Digraph V} {k : ℕ} (C : PartialColoring D k)
    (hC : C.size = Fintype.card V) :
    ∃ f : V → Fin k,
      (∀ u v, D.arc u v → f u ≠ f v) ∧
      (∀ v i, v ∈ C.classes i → f v = i) := by
  have hcard : C.vertices.card = Fintype.card V := by
    calc
      C.vertices.card = C.size := C.card_vertices
      _ = Fintype.card V := hC
  have hvertices : C.vertices = Finset.univ :=
    Finset.eq_univ_of_card C.vertices hcard
  have hmem (v : V) : v ∈ C.vertices := by
    rw [hvertices]
    exact Finset.mem_univ v
  let f : V → Fin k := fun v => C.classOf ⟨v, hmem v⟩
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    change C.classOf ⟨u, hmem u⟩ ≠ C.classOf ⟨v, hmem v⟩
    exact C.classOf_ne_of_arc huv
  · intro v i hvi
    change C.classOf ⟨v, hmem v⟩ = i
    exact C.classOf_eq_of_mem hvi

/-- Total proper `k`-colorability is equivalent to attaining the absolute
upper bound `|V|` for the size of a partial `k`-coloring. -/
theorem maxColoringSize_eq_card_iff (D : Digraph V) (k : ℕ) :
    maxColoringSize D k = Fintype.card V ↔
      ∃ f : V → Fin k, ∀ u v, D.arc u v → f u ≠ f v := by
  constructor
  · intro hmax
    rcases maxColoringSize_attained D k with ⟨C, hC⟩
    have hsize : C.size = Fintype.card V := hC.trans hmax
    rcases C.exists_proper_extension_of_size_eq_card hsize with ⟨f, hf, _⟩
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    exact maxColoringSize_eq_card_ofProper D k f hf

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

/-- The numerical Linial–Berge conjecture in witness form. Taking the least
partition norm and greatest coloring size yields the usual inequality.
Conversely, an optimal partition and an optimal coloring supply these witnesses.
Total coverage and directed paths are part of `PathPartition`. Stability and
disjointness of the `k` color classes are part of `PartialColoring`. -/
def FullConjecture : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ),
    0 < k → ∃ P : PathPartition D, ∃ C : PartialColoring D k, P.norm k ≤ C.size

end LinialBerge

namespace LinialBerge

universe u

/-- Properties of a directed DFS forest used in the stable-cut argument.
`above a b` means that `a` is a strict ancestor of `b`. The rank can be the
finish number. The interior list may be empty when `b` is a child of `a`. -/
structure NormalForest {V : Type u} (D : Digraph V) where
  kept : Digraph V
  included : ArcIncluded kept D
  rank : V → ℕ
  arc_decreases : ∀ {a b}, kept.arc a b → rank b < rank a
  above : V → V → Prop
  above_decreases : ∀ {a b}, above a b → rank b < rank a
  above_trans : ∀ {a b c}, above a b → above b c → above a c
  ancestors_comparable : ∀ {a b c}, above a c → above b c →
    a = b ∨ above a b ∨ above b a
  omitted : ∀ {a b}, D.arc a b → ¬ kept.arc a b → above b a
  segment : ∀ {a b}, above a b → ∃ inner : List V,
    IsPath kept (a :: (inner ++ [b])) ∧
      ∀ t ∈ inner, above a t ∧ above t b

/-- Every finite loopless digraph admits a ranked spanning subdigraph and
forest satisfying the properties needed by the main argument. -/
def DFSConjecture : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V), Nonempty (NormalForest D)

/-- Integral duality for a bounded, nonnegative, square assignment matrix.
The cover bounds every permutation weight. The supplied tight permutation
attains the sum of its labels, hence is optimal. -/
def AssignmentDuality : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (k : ℕ) (w : V → V → ℤ),
    (∀ i j, 0 ≤ w i j ∧ w i j ≤ (k : ℤ)) →
    ∃ (σ : Equiv.Perm V) (a b : V → ℤ),
      (∀ i, 0 ≤ a i ∧ a i ≤ (k : ℤ)) ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ (k : ℤ)) ∧
      (∀ i j, w i j ≤ a i + b j) ∧
      (∀ i, a i + b (σ i) = w i (σ i))

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

/-- A stable set `S` with a cut set `T`: every directed path in `H` between
distinct vertices of `S` has an internal vertex in `T`. -/
structure StableCutPair (H : Digraph V) where
  S : Finset V
  T : Finset V
  disjoint_ST : Disjoint S T
  stable_S : Stable H S
  cut : ∀ {u v : V}, u ∈ S → v ∈ S → u ≠ v →
    ∀ p : List V, IsPath H p → p.head? = some u →
      p.getLast? = some v → ∃ t ∈ T, t ∈ p.tail.dropLast

/-- An arc of `D` absent from `H` points from a vertex to one of its strict
ancestors. -/
def OmittedArcsToAncestors (D H : Digraph V) (A : V → V → Prop) : Prop :=
  ∀ u v, D.arc u v → ¬ H.arc u v → A v u

/-- Any two strict ancestors of a vertex are comparable. -/
def AncestorsComparable (A : V → V → Prop) : Prop :=
  ∀ ⦃u v t : V⦄, A u t → A v t → A u v ∨ u = v ∨ A v u

/-- `u` is a nearest strict `S`-ancestor of `t` if there is no vertex of `S`
strictly between `u` and `t`. -/
def IsNearestAncestor (A : V → V → Prop) (S : Finset V)
    (u t : V) : Prop :=
  u ∈ S ∧ A u t ∧ ∀ w ∈ S, A u w → ¬ A w t

/-- The vertices of `S` having no strict descendant in `S`. -/
noncomputable def minimalElements (A : V → V → Prop) (S : Finset V) :
    Finset V := by
  classical
  exact S.filter fun u => ∀ v ∈ S, ¬ A u v

@[simp] lemma mem_minimalElements (A : V → V → Prop) (S : Finset V)
    {u : V} :
    u ∈ minimalElements A S ↔ u ∈ S ∧ ∀ v ∈ S, ¬ A u v := by
  classical
  simp [minimalElements]

/-- Stability in `H`, together with the omitted-arc property, makes the
vertices without strict `S`-descendants stable in the original digraph. -/
theorem stable_minimalElements {D H : Digraph V} {A : V → V → Prop}
    (homitted : OmittedArcsToAncestors D H A)
    {S : Finset V} (hS : Stable H S) :
    Stable D (minimalElements A S) := by
  classical
  intro u hu v hv huv
  rcases (mem_minimalElements A S).mp hu with ⟨huS, _⟩
  rcases (mem_minimalElements A S).mp hv with ⟨hvS, hvmin⟩
  by_cases hHuv : H.arc u v
  · exact hS u huS v hvS hHuv
  · exact hvmin u huS (homitted u v huv hHuv)

/-- Comparability of ancestors makes the nearest strict `S`-ancestor unique. -/
theorem nearestAncestor_unique {A : V → V → Prop}
    (hcomp : AncestorsComparable A) {S : Finset V} {u v t : V}
    (hu : IsNearestAncestor A S u t)
    (hv : IsNearestAncestor A S v t) :
    u = v := by
  rcases hu with ⟨huS, hut, huNearest⟩
  rcases hv with ⟨hvS, hvt, hvNearest⟩
  rcases hcomp hut hvt with huv | huv | hvu
  · exact False.elim (huNearest v hvS huv hvt)
  · exact huv
  · exact False.elim (hvNearest u huS hvu hut)

section DecidableVertices

variable [DecidableEq V]

/-- Split `S` into its minimal part and the complement. An injection of the
complement into `T` gives the basic stable-cut cardinality inequality. -/
lemma card_le_minimalElements_add_card_of_injOn
    (A : V → V → Prop) (S T : Finset V) (f : V → V)
    (hf : ∀ u ∈ S \ minimalElements A S, f u ∈ T)
    (hinj : ∀ u ∈ S \ minimalElements A S,
      ∀ v ∈ S \ minimalElements A S, f u = f v → u = v) :
    S.card ≤ (minimalElements A S).card + T.card := by
  classical
  have hcard : (S \ minimalElements A S).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      exact hf u hu
    · intro u hu v hv huv
      exact hinj u hu v hv huv
  have hMsub : minimalElements A S ⊆ S := by
    intro u hu
    exact ((mem_minimalElements A S).mp hu).1
  have hunion : minimalElements A S ∪ (S \ minimalElements A S) = S := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hu
      rcases hu with hu | hu
      · exact hMsub hu
      · exact hu.1
    · intro hu
      by_cases huM : u ∈ minimalElements A S
      · exact Or.inl huM
      · exact Or.inr ⟨hu, huM⟩
  have hdisj : Disjoint (minimalElements A S) (S \ minimalElements A S) := by
    refine Finset.disjoint_left.mpr ?_
    intro u huM hu
    exact (Finset.mem_sdiff.mp hu).2 huM
  have hpartition :
      (minimalElements A S).card + (S \ minimalElements A S).card =
        S.card := by
    calc
      (minimalElements A S).card + (S \ minimalElements A S).card =
          (minimalElements A S ∪ (S \ minimalElements A S)).card :=
        (Finset.card_union_of_disjoint hdisj).symm
      _ = S.card := by rw [hunion]
  calc
    S.card = (minimalElements A S).card + (S \ minimalElements A S).card :=
      hpartition.symm
    _ ≤ (minimalElements A S).card + T.card :=
      Nat.add_le_add_left hcard (minimalElements A S).card

/-- Assigning each nonminimal vertex its nearest strict `S`-ancestor's cut
vertex gives the required injection, and hence the single-pair bound. -/
theorem StableCutPair.card_le_minimalElements_add_card_of_nearest
    {H : Digraph V} (C : StableCutPair H) {A : V → V → Prop}
    (hcomp : AncestorsComparable A) (f : V → V)
    (hfT : ∀ u ∈ C.S \ minimalElements A C.S, f u ∈ C.T)
    (hfnearest : ∀ u ∈ C.S \ minimalElements A C.S,
      IsNearestAncestor A C.S u (f u)) :
    C.S.card ≤ (minimalElements A C.S).card + C.T.card := by
  refine card_le_minimalElements_add_card_of_injOn
    A C.S C.T f hfT ?_
  intro u hu v hv huv
  have hvnearest := hfnearest v hv
  rw [← huv] at hvnearest
  exact nearestAncestor_unique hcomp (hfnearest u hu) hvnearest

/-- Abstract single-pair bound: there is a `D`-stable subset `M ⊆ S` with
`|S| ≤ |M| + |T|`. The remaining forest work is to construct the nearest
ancestor assignment required here. -/
theorem StableCutPair.exists_stable_subset_card_bound_of_nearest
    {D H : Digraph V} (C : StableCutPair H) {A : V → V → Prop}
    (homitted : OmittedArcsToAncestors D H A)
    (hcomp : AncestorsComparable A) (f : V → V)
    (hfT : ∀ u ∈ C.S \ minimalElements A C.S, f u ∈ C.T)
    (hfnearest : ∀ u ∈ C.S \ minimalElements A C.S,
      IsNearestAncestor A C.S u (f u)) :
    ∃ M : Finset V, M ⊆ C.S ∧ Stable D M ∧
      C.S.card ≤ M.card + C.T.card := by
  refine ⟨minimalElements A C.S, ?_, ?_, ?_⟩
  · intro u hu
    exact ((mem_minimalElements A C.S).mp hu).1
  · exact stable_minimalElements (D := D) (H := H) (A := A)
      homitted C.stable_S
  · exact C.card_le_minimalElements_add_card_of_nearest
      hcomp f hfT hfnearest

end DecidableVertices

end LinialBerge

namespace LinialBerge.Assignment

universe u

/-- Shift all column labels by their minimum and compensate on the row labels.
If the original cover has a tight permutation, the shifted labels lie in
`[0,k]`, while coverage and tightness are preserved. -/
theorem normalize_tight_cover
    {V : Type u} (k : ℕ) (w : V → V → ℤ)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ (k : ℤ))
    (σ : Equiv.Perm V) (a b : V → ℤ)
    (hcover : ∀ i j, w i j ≤ a i + b j)
    (htight : ∀ i, a i + b (σ i) = w i (σ i))
    (j₀ : V) (hj₀ : ∀ j, b j₀ ≤ b j) :
    ∃ a' b' : V → ℤ,
      (∀ i, 0 ≤ a' i ∧ a' i ≤ (k : ℤ)) ∧
      (∀ j, 0 ≤ b' j ∧ b' j ≤ (k : ℤ)) ∧
      (∀ i j, w i j ≤ a' i + b' j) ∧
      (∀ i, a' i + b' (σ i) = w i (σ i)) := by
  have ha_nonneg (i : V) : 0 ≤ a i + b j₀ := by
    have h₀ := (hw i j₀).1
    have h₁ := hcover i j₀
    linarith
  have hb_nonneg (j : V) : 0 ≤ b j - b j₀ :=
    sub_nonneg.mpr (hj₀ j)
  have ha_le (i : V) : a i + b j₀ ≤ (k : ℤ) := by
    have h₀ := hb_nonneg (σ i)
    have h₁ := htight i
    have h₂ := (hw i (σ i)).2
    linarith
  have hb_le (j : V) : b j - b j₀ ≤ (k : ℤ) := by
    obtain ⟨i, rfl⟩ := σ.surjective j
    have h₀ := ha_nonneg i
    have h₁ := htight i
    have h₂ := (hw i (σ i)).2
    linarith
  refine ⟨fun i => a i + b j₀, fun j => b j - b j₀, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨ha_nonneg i, ha_le i⟩
  · intro j
    exact ⟨hb_nonneg j, hb_le j⟩
  · intro i j
    have h := hcover i j
    linarith
  · intro i
    have h := htight i
    linarith

/-- The assignment-duality witnesses on an empty vertex type. -/
theorem duality_of_isEmpty
    {V : Type u} [IsEmpty V] (k : ℕ) (w : V → V → ℤ) :
    ∃ (σ : Equiv.Perm V) (a b : V → ℤ),
      (∀ i, 0 ≤ a i ∧ a i ≤ (k : ℤ)) ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ (k : ℤ)) ∧
      (∀ i j, w i j ≤ a i + b j) ∧
      (∀ i, a i + b (σ i) = w i (σ i)) := by
  refine ⟨Equiv.refl V, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
  all_goals
    intro i
    exact isEmptyElim i

end LinialBerge.Assignment

namespace LinialBerge.Assignment

universe u

open scoped BigOperators

/-- Among all signed integer covers of a bounded square matrix, there is one
whose total label weight is minimal. The excess over the diagonal lower bound
is a natural number, so its least attainable value can be selected. -/
theorem exists_minimal_cover
    {V : Type u} [Fintype V] (k : ℕ) (w : V → V → ℤ)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ (k : ℤ)) :
    ∃ a b : V → ℤ,
      (∀ i j, w i j ≤ a i + b j) ∧
      ∀ a' b' : V → ℤ,
        (∀ i j, w i j ≤ a' i + b' j) →
        (∑ i, a i) + (∑ j, b j) ≤
          (∑ i, a' i) + (∑ j, b' j) := by
  classical
  let L : ℤ := ∑ i, w i i
  let P : ℕ → Prop := fun n =>
    ∃ a b : V → ℤ,
      (∀ i j, w i j ≤ a i + b j) ∧
      (∑ i, a i) + (∑ j, b j) = L + (n : ℤ)
  have hlower (a b : V → ℤ)
      (hab : ∀ i j, w i j ≤ a i + b j) :
      L ≤ (∑ i, a i) + (∑ j, b j) := by
    have hdiag : (∑ i, w i i) ≤ ∑ i, (a i + b i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hab i i
    calc
      L = ∑ i, w i i := rfl
      _ ≤ ∑ i, (a i + b i) := hdiag
      _ = (∑ i, a i) + (∑ j, b j) := by
        rw [Finset.sum_add_distrib]
  have encode (a b : V → ℤ)
      (hab : ∀ i j, w i j ≤ a i + b j) :
      P (((∑ i, a i) + (∑ j, b j) - L).toNat) := by
    have hbase : L ≤ (∑ i, a i) + (∑ j, b j) := hlower a b hab
    have hcast :
        (↑(((∑ i, a i) + (∑ j, b j) - L).toNat) : ℤ) =
          (∑ i, a i) + (∑ j, b j) - L :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hbase)
    refine ⟨a, b, hab, ?_⟩
    change (∑ i, a i) + (∑ j, b j) =
      L + (↑(((∑ i, a i) + (∑ j, b j) - L).toNat) : ℤ)
    linarith
  have hP : ∃ n, P n := by
    let a₀ : V → ℤ := fun _ => (k : ℤ)
    let b₀ : V → ℤ := fun _ => 0
    have hab₀ : ∀ i j, w i j ≤ a₀ i + b₀ j := by
      intro i j
      dsimp [a₀, b₀]
      simpa using (hw i j).2
    refine ⟨(((∑ i, a₀ i) + (∑ j, b₀ j) - L).toNat), ?_⟩
    exact encode a₀ b₀ hab₀
  obtain ⟨a, b, hab, htotal⟩ := Nat.find_spec hP
  refine ⟨a, b, hab, ?_⟩
  intro a' b' hab'
  have hP' := encode a' b' hab'
  have hle : Nat.find hP ≤
      (((∑ i, a' i) + (∑ j, b' j) - L).toNat) :=
    Nat.find_le hP'
  have hleZ : (Nat.find hP : ℤ) ≤
      (↑(((∑ i, a' i) + (∑ j, b' j) - L).toNat) : ℤ) := by
    exact_mod_cast hle
  have hcast' :
      (↑(((∑ i, a' i) + (∑ j, b' j) - L).toNat) : ℤ) =
        (∑ i, a' i) + (∑ j, b' j) - L :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hlower a' b' hab'))
  linarith

end LinialBerge.Assignment

namespace LinialBerge.Assignment

universe u

open scoped BigOperators

/-- Columns whose entry in row `i` is tight for the cover `(a,b)`. -/
def tightNeighbors {V : Type u} [Fintype V]
    (w : V → V → ℤ) (a b : V → ℤ) (i : V) : Finset V :=
  Finset.univ.filter fun j => w i j = a i + b j

@[simp] theorem mem_tightNeighbors {V : Type u} [Fintype V]
    (w : V → V → ℤ) (a b : V → ℤ) (i j : V) :
    j ∈ tightNeighbors w a b i ↔ w i j = a i + b j := by
  simp [tightNeighbors]

/-- All tight neighbors of a set of rows. -/
def tightNeighborhood {V : Type u} [Fintype V] [DecidableEq V]
    (w : V → V → ℤ) (a b : V → ℤ) (X : Finset V) : Finset V :=
  X.biUnion (tightNeighbors w a b)

/-- A minimum-total integral cover satisfies Hall's condition for its tight
entries. Otherwise, decreasing the row labels on a deficient set and increasing
the column labels on its tight neighborhood preserves coverage and strictly
decreases the total. -/
theorem tightNeighborhood_hall
    {V : Type u} [Fintype V] [DecidableEq V]
    (w : V → V → ℤ) (a b : V → ℤ)
    (hcover : ∀ i j, w i j ≤ a i + b j)
    (hmin : ∀ a' b' : V → ℤ,
      (∀ i j, w i j ≤ a' i + b' j) →
      (∑ i, a i) + (∑ j, b j) ≤
        (∑ i, a' i) + (∑ j, b' j))
    (X : Finset V) :
    X.card ≤ (tightNeighborhood w a b X).card := by
  classical
  let N : Finset V := tightNeighborhood w a b X
  change X.card ≤ N.card
  by_contra hcard
  have hlt : N.card < X.card := by omega
  have hmem {i j : V} (hi : i ∈ X)
      (htight : w i j = a i + b j) : j ∈ N := by
    change j ∈ X.biUnion (tightNeighbors w a b)
    exact Finset.mem_biUnion.mpr
      ⟨i, hi, (mem_tightNeighbors w a b i j).2 htight⟩
  let a' : V → ℤ := fun i => a i - if i ∈ X then 1 else 0
  let b' : V → ℤ := fun j => b j + if j ∈ N then 1 else 0
  have hcover' : ∀ i j, w i j ≤ a' i + b' j := by
    intro i j
    by_cases hi : i ∈ X
    · by_cases hj : j ∈ N
      · change w i j ≤
          (a i - if i ∈ X then (1 : ℤ) else 0) +
            (b j + if j ∈ N then (1 : ℤ) else 0)
        rw [if_pos hi, if_pos hj]
        linarith [hcover i j]
      · have hne : w i j ≠ a i + b j := by
          intro heq
          exact hj (hmem hi heq)
        have hslack : w i j + 1 ≤ a i + b j := by
          have hcov := hcover i j
          omega
        change w i j ≤
          (a i - if i ∈ X then (1 : ℤ) else 0) +
            (b j + if j ∈ N then (1 : ℤ) else 0)
        rw [if_pos hi, if_neg hj]
        linarith
    · by_cases hj : j ∈ N
      · change w i j ≤
          (a i - if i ∈ X then (1 : ℤ) else 0) +
            (b j + if j ∈ N then (1 : ℤ) else 0)
        rw [if_neg hi, if_pos hj]
        linarith [hcover i j]
      · change w i j ≤
          (a i - if i ∈ X then (1 : ℤ) else 0) +
            (b j + if j ∈ N then (1 : ℤ) else 0)
        rw [if_neg hi, if_neg hj]
        simpa using hcover i j
  have hsum_one (s : Finset V) :
      (∑ i, if i ∈ s then (1 : ℤ) else 0) = (s.card : ℤ) := by
    simp [Finset.sum_ite]
  have hsum_a : (∑ i, a' i) = (∑ i, a i) - (X.card : ℤ) := by
    change (∑ i, (a i - if i ∈ X then (1 : ℤ) else 0)) = _
    rw [Finset.sum_sub_distrib, hsum_one]
  have hsum_b : (∑ j, b' j) = (∑ j, b j) + (N.card : ℤ) := by
    change (∑ j, (b j + if j ∈ N then (1 : ℤ) else 0)) = _
    rw [Finset.sum_add_distrib, hsum_one]
  have hle := hmin a' b' hcover'
  rw [hsum_a, hsum_b] at hle
  have hltZ : (N.card : ℤ) < (X.card : ℤ) := by
    exact_mod_cast hlt
  linarith

end LinialBerge.Assignment

namespace LinialBerge

universe u

namespace Assignment

open scoped BigOperators

/-- A minimum-total signed integer cover admits a permutation all of whose
entries are tight. Hall's theorem supplies an injective system of tight
entries, which is surjective because the vertex type is finite. -/
theorem exists_tight_permutation
    {V : Type u} [Fintype V] [DecidableEq V]
    (w : V → V → ℤ) (a b : V → ℤ)
    (hcover : ∀ i j, w i j ≤ a i + b j)
    (hmin : ∀ a' b' : V → ℤ,
      (∀ i j, w i j ≤ a' i + b' j) →
      (∑ i, a i) + (∑ j, b j) ≤
        (∑ i, a' i) + (∑ j, b' j)) :
    ∃ σ : Equiv.Perm V, ∀ i, a i + b (σ i) = w i (σ i) := by
  have hHall : ∀ X : Finset V,
      X.card ≤ (X.biUnion (tightNeighbors w a b)).card := by
    intro X
    simpa only [tightNeighborhood] using
      (tightNeighborhood_hall w a b hcover hmin X)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (tightNeighbors w a b)).mp hHall
  have hf_surj : Function.Surjective f :=
    Finite.surjective_of_injective hf_inj
  refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, ?_⟩
  intro i
  have hi : w i (f i) = a i + b (f i) :=
    (mem_tightNeighbors w a b i (f i)).mp (hf_mem i)
  exact hi.symm

end Assignment

/-- Integral assignment duality for a bounded nonnegative square matrix. -/
theorem integralAssignmentDuality : AssignmentDuality.{u} := by
  intro V _ _ k w hw
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
      letI : IsEmpty V := hV
      exact Assignment.duality_of_isEmpty k w
  | inr hV =>
      letI : Nonempty V := hV
      obtain ⟨a, b, hcover, hmin⟩ :=
        Assignment.exists_minimal_cover k w hw
      obtain ⟨σ, htight⟩ :=
        Assignment.exists_tight_permutation w a b hcover hmin
      obtain ⟨j₀, hj₀⟩ := Finite.exists_min b
      obtain ⟨a', b', ha', hb', hcover', htight'⟩ :=
        Assignment.normalize_tight_cover
          k w hw σ a b hcover htight j₀ hj₀
      exact ⟨σ, a', b', ha', hb', hcover', htight'⟩

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

section DecidableVertices

variable [DecidableEq V]



/-- Among the strict `S`-descendants of `u`, one of greatest forest rank has
no intermediate strict `S`-descendant. -/
lemma NormalForest.exists_closest_descendant {D : Digraph V}
    (F : NormalForest D) {S : Finset V} {u : V}
    (h : ∃ v ∈ S, F.above u v) :
    ∃ v ∈ S, F.above u v ∧
      ∀ w ∈ S, F.above u w → ¬ F.above w v := by
  classical
  rcases h with ⟨v₀, hv₀S, huv₀⟩
  let desc : Finset V := S.filter fun v => F.above u v
  have hdesc : desc.Nonempty := by
    refine ⟨v₀, ?_⟩
    change v₀ ∈ S.filter (fun v => F.above u v)
    exact Finset.mem_filter.mpr ⟨hv₀S, huv₀⟩
  have hranks : (desc.image F.rank).Nonempty := by
    rcases hdesc with ⟨v, hv⟩
    exact ⟨F.rank v, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
  rcases Finset.mem_image.mp
      (Finset.max'_mem (desc.image F.rank) hranks) with ⟨v, hv, hrank⟩
  have hv' : v ∈ S ∧ F.above u v := by
    change v ∈ S.filter (fun v => F.above u v) at hv
    exact Finset.mem_filter.mp hv
  refine ⟨v, hv'.1, hv'.2, ?_⟩
  intro w hwS huw hwv
  have hwd : w ∈ desc := by
    change w ∈ S.filter (fun v => F.above u v)
    exact Finset.mem_filter.mpr ⟨hwS, huw⟩
  have hwr : F.rank w ∈ desc.image F.rank :=
    Finset.mem_image.mpr ⟨w, hwd, rfl⟩
  have hle : F.rank w ≤ (desc.image F.rank).max' hranks :=
    Finset.le_max' _ _ hwr
  have hlt : F.rank v < F.rank w := F.above_decreases hwv
  rw [hrank] at hlt
  exact (Nat.not_lt_of_ge hle) hlt

/-- Cutting the directed tree segment to a closest strict `S`-descendant
produces a cut vertex of which `u` is the nearest strict `S`-ancestor. -/
lemma NormalForest.exists_nearest_cut {D : Digraph V}
    (F : NormalForest D) (C : StableCutPair F.kept) {u v : V}
    (huS : u ∈ C.S) (hvS : v ∈ C.S) (huv : F.above u v)
    (hclosest : ∀ w ∈ C.S, F.above u w → ¬ F.above w v) :
    ∃ t ∈ C.T, IsNearestAncestor F.above C.S u t := by
  classical
  rcases F.segment huv with ⟨inner, hpath, hinner⟩
  have hne : u ≠ v := by
    intro h
    subst v
    exact Nat.lt_irrefl _ (F.above_decreases huv)
  have hhead : (u :: (inner ++ [v])).head? = some u := by
    rfl
  have hlast_aux : ∀ (l : List V) (x y : V),
      (x :: (l ++ [y])).getLast? = some y := by
    intro l
    induction l with
    | nil =>
        intro x y
        rfl
    | cons a l ih =>
        intro x y
        change (a :: (l ++ [y])).getLast? = some y
        exact ih a y
  have hlast : (u :: (inner ++ [v])).getLast? = some v :=
    hlast_aux inner u v
  rcases C.cut huS hvS hne (u :: (inner ++ [v])) hpath hhead hlast with
    ⟨t, htT, ht⟩
  have htinner : t ∈ inner := by
    simpa using ht
  have htabove := hinner t htinner
  refine ⟨t, htT, huS, htabove.1, ?_⟩
  intro w hwS huw hwt
  exact hclosest w hwS huw (F.above_trans hwt htabove.2)

/-- The single-pair forest estimate, assuming only the normal-forest
interface. The nearest-ancestor assignment is constructed from directed tree
segments and the cut property. -/
theorem StableCutPair.exists_stable_subset_card_bound_of_normalForest
    {D : Digraph V} (F : NormalForest D) (C : StableCutPair F.kept) :
    ∃ M : Finset V, M ⊆ C.S ∧ Stable D M ∧
      C.S.card ≤ M.card + C.T.card := by
  classical
  have homitted : OmittedArcsToAncestors D F.kept F.above := by
    intro u v huv hnot
    exact F.omitted huv hnot
  have hcomp : AncestorsComparable F.above := by
    intro u v t hut hvt
    rcases F.ancestors_comparable hut hvt with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hex : ∀ u : V, ∃ t : V,
      u ∈ C.S \ minimalElements F.above C.S →
        t ∈ C.T ∧ IsNearestAncestor F.above C.S u t := by
    intro u
    by_cases hu : u ∈ C.S \ minimalElements F.above C.S
    · have huS : u ∈ C.S := (Finset.mem_sdiff.mp hu).1
      have hdesc : ∃ v ∈ C.S, F.above u v := by
        by_contra h
        push_neg at h
        exact (Finset.mem_sdiff.mp hu).2
          ((mem_minimalElements F.above C.S).mpr ⟨huS, h⟩)
      rcases F.exists_closest_descendant hdesc with
        ⟨v, hvS, huv, hclosest⟩
      rcases F.exists_nearest_cut C huS hvS huv hclosest with
        ⟨t, htT, htnear⟩
      exact ⟨t, fun _ => ⟨htT, htnear⟩⟩
    · exact ⟨u, fun h => (hu h).elim⟩
  choose f hf using hex
  refine C.exists_stable_subset_card_bound_of_nearest
    (D := D) (A := F.above) homitted hcomp f ?_ ?_
  · intro u hu
    exact (hf u hu).1
  · intro u hu
    exact (hf u hu).2

end DecidableVertices

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

/-- An acyclic certificate consists of a path partition and stable-cut pairs
whose signed cardinalities pay for its norm. The stable sets are pairwise
disjoint, while the cut sets need not be. Integer subtraction is essential:
negative individual contributions must not be truncated. -/
structure AcyclicCertificate (H : Digraph V) (k : ℕ) where
  partition : PathPartition H
  pairs : Fin k → StableCutPair H
  disjoint_S : ∀ i j, i ≠ j → Disjoint (pairs i).S (pairs j).S
  norm_le_sum : (partition.norm k : ℤ) ≤
    ∑ i, (((pairs i).S.card : ℤ) - ((pairs i).T.card : ℤ))

section FiniteVertices

variable [Fintype V] [DecidableEq V]

/-- Thin every stable set in an acyclic certificate using the normal forest.
The resulting stable sets form a partial coloring of the original digraph,
and summing the single-pair estimates proves the required norm bound. -/
theorem NormalForest.exists_witness_of_acyclicCertificate
    {D : Digraph V} (F : NormalForest D) {k : ℕ}
    (A : AcyclicCertificate F.kept k) :
    ∃ P : PathPartition D, ∃ C : PartialColoring D k,
      P.norm k ≤ C.size := by
  classical
  have hex : ∀ i : Fin k, ∃ M : Finset V,
      M ⊆ (A.pairs i).S ∧ Stable D M ∧
        (A.pairs i).S.card ≤ M.card + (A.pairs i).T.card := by
    intro i
    exact StableCutPair.exists_stable_subset_card_bound_of_normalForest
      F (A.pairs i)
  choose M hM using hex
  let C : PartialColoring D k :=
    { classes := M
      stable_classes := fun i => (hM i).2.1
      disjoint_classes := by
        intro i j hij
        refine Finset.disjoint_left.mpr ?_
        intro v hvi hvj
        exact (Finset.disjoint_left.mp (A.disjoint_S i j hij))
          ((hM i).1 hvi) ((hM j).1 hvj) }
  have hterm (i : Fin k) :
      ((A.pairs i).S.card : ℤ) - ((A.pairs i).T.card : ℤ) ≤
        ((M i).card : ℤ) := by
    have hi : ((A.pairs i).S.card : ℤ) ≤
        ((M i).card : ℤ) + ((A.pairs i).T.card : ℤ) := by
      exact_mod_cast (hM i).2.2
    linarith
  have hsum :
      (∑ i, (((A.pairs i).S.card : ℤ) -
        ((A.pairs i).T.card : ℤ))) ≤
        ∑ i, ((M i).card : ℤ) := by
    exact Finset.sum_le_sum fun i _ => hterm i
  have hnormZ : (A.partition.norm k : ℤ) ≤
      ∑ i, ((M i).card : ℤ) :=
    A.norm_le_sum.trans hsum
  have hnorm : A.partition.norm k ≤ ∑ i, (M i).card := by
    exact_mod_cast hnormZ
  refine ⟨A.partition.lift F.included, C, ?_⟩
  rw [lift_norm_eq]
  change A.partition.norm k ≤ ∑ i, (M i).card
  exact hnorm

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

open scoped BigOperators

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- Retained arcs have weight `k`, diagonal entries have weight `k − 1`,
and all remaining entries have weight zero. -/
noncomputable def splitWeight (H : Digraph V) (k : ℕ) (u v : V) : ℤ := by
  classical
  exact if H.arc u v then (k : ℤ) else if u = v then (k : ℤ) - 1 else 0

/-- The path-partition cost left available by a successor entry. -/
noncomputable def splitBudget (H : Digraph V) (k : ℕ)
    (σ : Equiv.Perm V) (v : V) : ℤ :=
  (k : ℤ) - splitWeight H k v (σ v)

/-- The splitting weights are admissible for integral assignment duality. -/
lemma splitWeight_bounds (H : Digraph V) {k : ℕ} (hk : 0 < k) (u v : V) :
    0 ≤ splitWeight H k u v ∧ splitWeight H k u v ≤ (k : ℤ) := by
  classical
  unfold splitWeight
  split_ifs with huv h
  · exact ⟨by positivity, le_rfl⟩
  · constructor <;> omega
  · exact ⟨le_rfl, by positivity⟩

lemma splitBudget_nonneg (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ}
    (hk : 0 < k) (v : V) :
    0 ≤ splitBudget H k σ v := by
  exact sub_nonneg.mpr (splitWeight_bounds H hk v (σ v)).2

/-- A non-arc jump pays one at a fixed point and `k` otherwise. -/
lemma splitBudget_of_not_arc (H : Digraph V) (k : ℕ)
    (σ : Equiv.Perm V) (v : V) (harc : ¬ H.arc v (σ v)) :
    splitBudget H k σ v = if v = σ v then 1 else (k : ℤ) := by
  classical
  by_cases hfixed : v = σ v
  · have hweight : splitWeight H k v (σ v) = (k : ℤ) - 1 := by
      unfold splitWeight
      rw [if_neg harc, if_pos hfixed]
    unfold splitBudget
    rw [hweight, if_pos hfixed]
    ring
  · have hweight : splitWeight H k v (σ v) = 0 := by
      unfold splitWeight
      rw [if_neg harc, if_neg hfixed]
    unfold splitBudget
    rw [hweight, if_neg hfixed]
    ring

namespace PathPartition

/-- Summing over the vertex finsets of a path partition is summing over all
vertices. Coverage and uniqueness give both disjointness and totality. -/
lemma sum_toFinset {D : Digraph V} (P : PathPartition D) (f : V → ℤ) :
    (∑ p ∈ P.paths, ∑ v ∈ p.toFinset, f v) = ∑ v, f v := by
  have hdisjoint : ∀ p ∈ P.paths, ∀ q ∈ P.paths, p ≠ q →
      Disjoint p.toFinset q.toFinset := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr ?_
    intro v hvp hvq
    rcases P.cover v with ⟨r, hr, hunique⟩
    have hpr : p = r := hunique p ⟨hp, by simpa using hvp⟩
    have hqr : q = r := hunique q ⟨hq, by simpa using hvq⟩
    exact hpq (hpr.trans hqr.symm)
  have hcover : P.paths.biUnion (fun p => p.toFinset) = Finset.univ := by
    ext v
    constructor
    · intro _
      exact Finset.mem_univ v
    · intro _
      rcases P.cover v with ⟨p, hp, _⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp.1, by simpa using hp.2⟩
  calc
    (∑ p ∈ P.paths, ∑ v ∈ p.toFinset, f v) =
        ∑ v ∈ P.paths.biUnion (fun p => p.toFinset), f v := by
      symm
      exact Finset.sum_biUnion hdisjoint
    _ = ∑ v ∈ (Finset.univ : Finset V), f v := by rw [hcover]
    _ = ∑ v, f v := rfl

/-- If every path has a vertex whose budget pays its norm, the total successor
budget pays the norm of the entire partition. -/
theorem norm_le_sum_splitBudget_of_charges
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} (hk : 0 < k)
    (P : PathPartition H)
    (hcharge : ∀ p ∈ P.paths, ∃ z ∈ p,
      ((min k p.length : ℕ) : ℤ) ≤ splitBudget H k σ z) :
    (P.norm k : ℤ) ≤ ∑ v, splitBudget H k σ v := by
  calc
    (P.norm k : ℤ) =
        ∑ p ∈ P.paths, ((min k p.length : ℕ) : ℤ) := by
      simp [PathPartition.norm]
    _ ≤ ∑ p ∈ P.paths, ∑ v ∈ p.toFinset, splitBudget H k σ v := by
      apply Finset.sum_le_sum
      intro p hp
      rcases hcharge p hp with ⟨z, hzp, hz⟩
      calc
        ((min k p.length : ℕ) : ℤ) ≤ splitBudget H k σ z := hz
        _ ≤ ∑ v ∈ p.toFinset, splitBudget H k σ v := by
          apply Finset.single_le_sum
          · intro v _
            exact splitBudget_nonneg H σ hk v
          · exact List.mem_toFinset.mpr hzp
    _ = ∑ v, splitBudget H k σ v := P.sum_toFinset _

/-- Suitable non-arc jump charges bound a path-partition norm by the total
permutation budget. A singleton costs one; a longer path costs at most `k`
and is charged to a nonfixed, zero-weight jump. -/
theorem norm_le_sum_splitBudget_of_jumpCharges
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} (hk : 0 < k)
    (P : PathPartition H)
    (hcharge : ∀ p ∈ P.paths, ∃ z ∈ p,
      ¬ H.arc z (σ z) ∧ (1 < p.length → z ≠ σ z)) :
    (P.norm k : ℤ) ≤ ∑ v, splitBudget H k σ v := by
  apply norm_le_sum_splitBudget_of_charges H σ hk P
  intro p hp
  rcases hcharge p hp with ⟨z, hzp, hzarc, hzne⟩
  refine ⟨z, hzp, ?_⟩
  have hbudget := splitBudget_of_not_arc H k σ z hzarc
  have hpos : 0 < p.length := by
    cases p with
    | nil => simp at hzp
    | cons a l => simp
  have hk1 : 1 ≤ k := hk
  by_cases hlen : p.length = 1
  · have hmin : ((min k p.length : ℕ) : ℤ) = 1 := by
      simp [hlen, min_eq_right hk1]
    rw [hmin, hbudget]
    split_ifs with hfixed
    · norm_num
    · exact_mod_cast hk1
  · have hgt : 1 < p.length := by omega
    rw [hbudget, if_neg (hzne hgt)]
    exact_mod_cast Nat.min_le_left k p.length

end PathPartition

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- A finite nonempty set closed under a permutation successor contains a
successor jump which is not an arc, whenever arcs strictly decrease rank.
Indeed, such an arc issuing from a minimum-rank vertex would contradict
minimality. -/
lemma exists_not_arc_of_invariant
    {H : Digraph V} {rank : V → ℕ}
    (hdecreases : ∀ {u v}, H.arc u v → rank v < rank u)
    (σ : Equiv.Perm V) (s : Finset V) (hs : s.Nonempty)
    (hclosed : ∀ z ∈ s, σ z ∈ s) :
    ∃ z ∈ s, ¬ H.arc z (σ z) := by
  classical
  have hranks : (s.image rank).Nonempty := by
    rcases hs with ⟨x, hx⟩
    exact ⟨rank x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  rcases Finset.mem_image.mp
      (Finset.min'_mem (s.image rank) hranks) with ⟨z, hzs, hzrank⟩
  refine ⟨z, hzs, ?_⟩
  intro harc
  have hle : (s.image rank).min' hranks ≤ rank (σ z) := by
    exact Finset.min'_le (s.image rank) (rank (σ z))
      (Finset.mem_image.mpr ⟨σ z, hclosed z hzs, rfl⟩)
  have hlt : rank (σ z) < rank z := hdecreases harc
  omega

/-- Every nonempty permutation-invariant set on which the permutation has no
fixed points contains a nonfixed jump outside the retained forest.  Applied
to a nontrivial permutation cycle, this supplies the compulsory non-arc at
which the cycle must be split. -/
theorem NormalForest.exists_nonfixed_not_arc_of_invariant
    {D : Digraph V} (F : NormalForest D) (σ : Equiv.Perm V)
    (s : Finset V) (hs : s.Nonempty)
    (hclosed : ∀ z ∈ s, σ z ∈ s)
    (hmoved : ∀ z ∈ s, z ≠ σ z) :
    ∃ z ∈ s, z ≠ σ z ∧ ¬ F.kept.arc z (σ z) := by
  rcases exists_not_arc_of_invariant (H := F.kept) (rank := F.rank)
      F.arc_decreases σ s hs hclosed with ⟨z, hzs, hzarc⟩
  exact ⟨z, hzs, hmoved z hzs, hzarc⟩

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

open scoped BigOperators

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- The assignment-duality branch specializes to the splitting weights. -/
theorem exists_tight_split_assignment (H : Digraph V) {k : ℕ} (hk : 0 < k) :
    ∃ (σ : Equiv.Perm V) (a b : V → ℤ),
      (∀ i, 0 ≤ a i ∧ a i ≤ (k : ℤ)) ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ (k : ℤ)) ∧
      (∀ i j, splitWeight H k i j ≤ a i + b j) ∧
      (∀ i, a i + b (σ i) = splitWeight H k i (σ i)) := by
  exact integralAssignmentDuality k (splitWeight H k)
    (splitWeight_bounds H hk)

/-- Covering an arc entry gives the level inequality `k - bᵥ ≤ aᵤ`. -/
lemma arc_level_inequality_of_splitWeight_cover
    (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v)
    {u v : V} (huv : H.arc u v) :
    (k : ℤ) - b v ≤ a u := by
  classical
  have h := hcover u v
  have hw : splitWeight H k u v = (k : ℤ) := by
    simp [splitWeight, huv]
  rw [hw] at h
  omega

/-- Covering a diagonal entry gives the other level inequality used to define
and compare the positive and negative classes. -/
lemma diagonal_level_inequality_of_splitWeight_cover
    (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v)
    (v : V) :
    (k : ℤ) - b v ≤ a v + 1 := by
  classical
  have h := hcover v v
  have hw : splitWeight H k v v = (k : ℤ) - 1 := by
    simp [splitWeight, H.loopless v]
  rw [hw] at h
  omega

/-- Tightness turns the budget issuing from `v` into the difference between
the level value at `σ v` and the label at `v`. -/
lemma splitBudget_eq_levelDifference_of_tight
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} {a b : V → ℤ}
    (htight : ∀ v, a v + b (σ v) = splitWeight H k v (σ v))
    (v : V) :
    splitBudget H k σ v = ((k : ℤ) - b (σ v)) - a v := by
  unfold splitBudget
  rw [← htight v]
  ring

/-- Reindexing the successor terms removes the permutation from the total
assignment budget. -/
theorem sum_splitBudget_eq_sum_levelDifferences
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} {a b : V → ℤ}
    (htight : ∀ v, a v + b (σ v) = splitWeight H k v (σ v)) :
    (∑ v, splitBudget H k σ v) =
      ∑ v, (((k : ℤ) - b v) - a v) := by
  calc
    (∑ v, splitBudget H k σ v) =
        ∑ v, (((k : ℤ) - b (σ v)) - a v) := by
      apply Finset.sum_congr rfl
      intro v _
      exact splitBudget_eq_levelDifference_of_tight H σ htight v
    _ = (∑ v, ((k : ℤ) - b (σ v))) - ∑ v, a v := by
      simp only [Finset.sum_sub_distrib]
    _ = (∑ v, ((k : ℤ) - b v)) - ∑ v, a v := by
      rw [Equiv.sum_comp σ (fun v => (k : ℤ) - b v)]
    _ = ∑ v, (((k : ℤ) - b v) - a v) := by
      simp only [Finset.sum_sub_distrib]

namespace PathPartition

/-- With jump-charged paths, tight assignment labels bound the partition norm
by exactly the signed level sum that will be counted by the certificate's
stable and cut classes. -/
theorem norm_le_sum_levelDifferences_of_jumpCharges
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} (hk : 0 < k)
    (P : PathPartition H) (a b : V → ℤ)
    (htight : ∀ v, a v + b (σ v) = splitWeight H k v (σ v))
    (hcharge : ∀ p ∈ P.paths, ∃ z ∈ p,
      ¬ H.arc z (σ z) ∧ (1 < p.length → z ≠ σ z)) :
    (P.norm k : ℤ) ≤ ∑ v, (((k : ℤ) - b v) - a v) := by
  calc
    (P.norm k : ℤ) ≤ ∑ v, splitBudget H k σ v :=
      norm_le_sum_splitBudget_of_jumpCharges H σ hk P hcharge
    _ = ∑ v, (((k : ℤ) - b v) - a v) :=
      sum_splitBudget_eq_sum_levelDifferences H σ htight

end PathPartition

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

open scoped BigOperators

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- The indicator that the level `i + 1` lies at or below an integer height. -/
def levelIndicator (p : ℤ) (i : ℕ) : ℤ :=
  if (i : ℤ) + 1 ≤ p then 1 else 0

/-- The signed contribution of one level to the interval between `q` and `p`. -/
def signedLevelWeight (p q : ℤ) (i : ℕ) : ℤ :=
  (if q < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ p then 1 else 0) -
    (if p < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ q then 1 else 0)

/-- The signed interval count telescopes into two one-sided level counts. -/
lemma signedLevelWeight_eq (p q : ℤ) (i : ℕ) :
    signedLevelWeight p q i = levelIndicator p i - levelIndicator q i := by
  classical
  unfold signedLevelWeight levelIndicator
  split_ifs <;> omega

/-- For a nonnegative height, the number of the first `k` positive levels at
or below it is the height truncated at `k`. -/
lemma sum_range_levelIndicator (k : ℕ) (p : ℤ) (hp : 0 ≤ p) :
    (∑ i ∈ Finset.range k, levelIndicator p i) = min (k : ℤ) p := by
  induction k with
  | zero =>
      simp [min_eq_left hp]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by
        simp
      rw [hcast]
      by_cases hlast : (k : ℤ) + 1 ≤ p
      · have hpk : (k : ℤ) ≤ p := by omega
        simp only [levelIndicator, if_pos hlast, min_eq_left hpk,
          min_eq_left hlast]
      · have hpk : p ≤ (k : ℤ) := by omega
        have hpnext : p ≤ (k : ℤ) + 1 := by omega
        simp only [levelIndicator, if_neg hlast, min_eq_right hpk,
          min_eq_right hpnext, add_zero]

/-- Signed level counting over `k` levels recovers `p - q` whenever both
heights lie between zero and `k`. -/
lemma sum_range_signedLevelWeight (k : ℕ) (p q : ℤ)
    (hp0 : 0 ≤ p) (hpk : p ≤ (k : ℤ))
    (hq0 : 0 ≤ q) (hqk : q ≤ (k : ℤ)) :
    (∑ i ∈ Finset.range k, signedLevelWeight p q i) = p - q := by
  calc
    (∑ i ∈ Finset.range k, signedLevelWeight p q i) =
        (∑ i ∈ Finset.range k, levelIndicator p i) -
          (∑ i ∈ Finset.range k, levelIndicator q i) := by
      simp only [signedLevelWeight_eq, Finset.sum_sub_distrib]
    _ = min (k : ℤ) p - min (k : ℤ) q := by
      rw [sum_range_levelIndicator k p hp0,
        sum_range_levelIndicator k q hq0]
    _ = p - q := by
      rw [min_eq_right hpk, min_eq_right hqk]

/-- The positive class at level `i + 1`, using the heights
`qᵥ = aᵥ` and `pᵥ = k - bᵥ`. -/
noncomputable def positiveLevelClass {k : ℕ} (a b : V → ℤ) (i : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    a v < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (k : ℤ) - b v

/-- The negative class at level `i + 1`. -/
noncomputable def negativeLevelClass {k : ℕ} (a b : V → ℤ) (i : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    (k : ℤ) - b v < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ a v

@[simp] lemma mem_positiveLevelClass {k : ℕ} (a b : V → ℤ)
    (i : ℕ) {v : V} :
    v ∈ positiveLevelClass (k := k) a b i ↔
      a v < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (k : ℤ) - b v := by
  classical
  simp [positiveLevelClass]

@[simp] lemma mem_negativeLevelClass {k : ℕ} (a b : V → ℤ)
    (i : ℕ) {v : V} :
    v ∈ negativeLevelClass (k := k) a b i ↔
      (k : ℤ) - b v < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ a v := by
  classical
  simp [negativeLevelClass]

/-- A finite set's cardinality is the sum of its membership indicators over
the entire vertex type. -/
lemma sum_univ_ite_mem (s : Finset V) :
    (∑ v : V, if v ∈ s then (1 : ℤ) else 0) = (s.card : ℤ) := by
  classical
  calc
    (∑ v : V, if v ∈ s then (1 : ℤ) else 0) =
        ∑ v ∈ s, (if v ∈ s then (1 : ℤ) else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro x _ hxs
      simp [hxs]
    _ = ∑ v ∈ s, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [hx]
    _ = (s.card : ℤ) := by simp

/-- Per vertex, the excess of positive over negative level memberships is
exactly the signed level difference appearing in the assignment estimate. -/
theorem sum_range_levelClass_indicators
    {k : ℕ} (a b : V → ℤ)
    (ha : ∀ v, 0 ≤ a v ∧ a v ≤ (k : ℤ))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ (k : ℤ)) (v : V) :
    (∑ i ∈ Finset.range k,
      ((if v ∈ positiveLevelClass (k := k) a b i then (1 : ℤ) else 0) -
        (if v ∈ negativeLevelClass (k := k) a b i then (1 : ℤ) else 0))) =
      ((k : ℤ) - b v) - a v := by
  classical
  have hp0 : 0 ≤ (k : ℤ) - b v := by
    have h := (hb v).2
    omega
  have hpk : (k : ℤ) - b v ≤ (k : ℤ) := by
    have h := (hb v).1
    omega
  calc
    (∑ i ∈ Finset.range k,
      ((if v ∈ positiveLevelClass (k := k) a b i then (1 : ℤ) else 0) -
        (if v ∈ negativeLevelClass (k := k) a b i then (1 : ℤ) else 0))) =
        ∑ i ∈ Finset.range k,
          signedLevelWeight ((k : ℤ) - b v) (a v) i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [signedLevelWeight]
    _ = ((k : ℤ) - b v) - a v :=
      sum_range_signedLevelWeight k ((k : ℤ) - b v) (a v)
        hp0 hpk (ha v).1 (ha v).2

/-- Summing signed cardinalities of the positive and negative level classes
gives precisely the total signed level difference. -/
theorem sum_range_levelClass_cards_eq_sum_levelDifferences
    {k : ℕ} (a b : V → ℤ)
    (ha : ∀ v, 0 ≤ a v ∧ a v ≤ (k : ℤ))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ (k : ℤ)) :
    (∑ i ∈ Finset.range k,
      (((positiveLevelClass (k := k) a b i).card : ℤ) -
        ((negativeLevelClass (k := k) a b i).card : ℤ))) =
      ∑ v, (((k : ℤ) - b v) - a v) := by
  classical
  calc
    (∑ i ∈ Finset.range k,
      (((positiveLevelClass (k := k) a b i).card : ℤ) -
        ((negativeLevelClass (k := k) a b i).card : ℤ))) =
        ∑ i ∈ Finset.range k,
          ((∑ v : V,
            if v ∈ positiveLevelClass (k := k) a b i then (1 : ℤ) else 0) -
            (∑ v : V,
              if v ∈ negativeLevelClass (k := k) a b i then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_univ_ite_mem, sum_univ_ite_mem]
    _ = ∑ i ∈ Finset.range k, ∑ v : V,
        ((if v ∈ positiveLevelClass (k := k) a b i then (1 : ℤ) else 0) -
          (if v ∈ negativeLevelClass (k := k) a b i then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_sub_distrib]
    _ = ∑ v : V, ∑ i ∈ Finset.range k,
        ((if v ∈ positiveLevelClass (k := k) a b i then (1 : ℤ) else 0) -
          (if v ∈ negativeLevelClass (k := k) a b i then (1 : ℤ) else 0)) := by
      rw [Finset.sum_comm]
    _ = ∑ v, (((k : ℤ) - b v) - a v) := by
      apply Finset.sum_congr rfl
      intro v _
      exact sum_range_levelClass_indicators a b ha hb v

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

open scoped BigOperators

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- The positive level classes reindexed by `Fin k`. -/
noncomputable def positiveFinLevelClass {k : ℕ} (a b : V → ℤ) (i : Fin k) :
    Finset V :=
  positiveLevelClass (k := k) a b i.val

/-- The negative level classes reindexed by `Fin k`. -/
noncomputable def negativeFinLevelClass {k : ℕ} (a b : V → ℤ) (i : Fin k) :
    Finset V :=
  negativeLevelClass (k := k) a b i.val

@[simp] lemma mem_positiveFinLevelClass {k : ℕ} (a b : V → ℤ)
    (i : Fin k) {v : V} :
    v ∈ positiveFinLevelClass a b i ↔
      a v < (i.val : ℤ) + 1 ∧
        (i.val : ℤ) + 1 ≤ (k : ℤ) - b v := by
  simp [positiveFinLevelClass]

@[simp] lemma mem_negativeFinLevelClass {k : ℕ} (a b : V → ℤ)
    (i : Fin k) {v : V} :
    v ∈ negativeFinLevelClass a b i ↔
      (k : ℤ) - b v < (i.val : ℤ) + 1 ∧
        (i.val : ℤ) + 1 ≤ a v := by
  simp [negativeFinLevelClass]

/-- Arc covering makes each positive level class stable. -/
theorem stable_positiveFinLevelClass (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v) (i : Fin k) :
    Stable H (positiveFinLevelClass a b i) := by
  intro u hu v hv huv
  have hu' := (mem_positiveFinLevelClass a b i).mp hu
  have hv' := (mem_positiveFinLevelClass a b i).mp hv
  have harc := arc_level_inequality_of_splitWeight_cover H hcover huv
  omega

/-- The positive level classes are pairwise disjoint. -/
theorem disjoint_positiveFinLevelClass (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v)
    {i j : Fin k} (hij : i ≠ j) :
    Disjoint (positiveFinLevelClass a b i) (positiveFinLevelClass a b j) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro v hvi hvj
  have hi := (mem_positiveFinLevelClass a b i).mp hvi
  have hj := (mem_positiveFinLevelClass a b j).mp hvj
  have hdiag := diagonal_level_inequality_of_splitWeight_cover H hcover v
  apply hij
  apply Fin.ext
  omega

/-- At a fixed level, the prospective stable set and cut set are disjoint. -/
theorem disjoint_positiveFinLevelClass_negativeFinLevelClass
    {k : ℕ} (a b : V → ℤ) (i : Fin k) :
    Disjoint (positiveFinLevelClass (k := k) a b i)
      (negativeFinLevelClass (k := k) a b i) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro v hp hn
  have hp' := (mem_positiveFinLevelClass a b i).mp hp
  have hn' := (mem_negativeFinLevelClass a b i).mp hn
  omega

/-- Reindexing the signed level-class cardinality identity from a range to
`Fin k` preserves the total assignment level difference. -/
theorem sum_fin_levelClass_cards_eq_sum_levelDifferences
    {k : ℕ} (a b : V → ℤ)
    (ha : ∀ v, 0 ≤ a v ∧ a v ≤ (k : ℤ))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ (k : ℤ)) :
    (∑ i : Fin k,
      (((positiveFinLevelClass (k := k) a b i).card : ℤ) -
        ((negativeFinLevelClass (k := k) a b i).card : ℤ))) =
      ∑ v, (((k : ℤ) - b v) - a v) := by
  classical
  calc
    (∑ i : Fin k,
      (((positiveFinLevelClass (k := k) a b i).card : ℤ) -
        ((negativeFinLevelClass (k := k) a b i).card : ℤ))) =
        ∑ i ∈ Finset.range k,
          (((positiveLevelClass (k := k) a b i).card : ℤ) -
            ((negativeLevelClass (k := k) a b i).card : ℤ)) := by
      simpa only [positiveFinLevelClass, negativeFinLevelClass] using
        (Fin.sum_univ_eq_sum_range
          (fun i : ℕ =>
            (((positiveLevelClass (k := k) a b i).card : ℤ) -
              ((negativeLevelClass (k := k) a b i).card : ℤ))) k)
    _ = ∑ v, (((k : ℤ) - b v) - a v) :=
      sum_range_levelClass_cards_eq_sum_levelDifferences a b ha hb

/-- The structural part of the level-certificate construction: its positive
classes are stable and pairwise disjoint, each positive class is disjoint
from the corresponding negative class, and their signed cardinalities carry
exactly the assignment bound. -/
theorem finLevelClasses_spec (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (ha : ∀ v, 0 ≤ a v ∧ a v ≤ (k : ℤ))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ (k : ℤ))
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v) :
    (∀ i, Stable H (positiveFinLevelClass (k := k) a b i)) ∧
    (∀ i j, i ≠ j →
      Disjoint (positiveFinLevelClass (k := k) a b i)
        (positiveFinLevelClass (k := k) a b j)) ∧
    (∀ i, Disjoint (positiveFinLevelClass (k := k) a b i)
      (negativeFinLevelClass (k := k) a b i)) ∧
    ((∑ i : Fin k,
      (((positiveFinLevelClass (k := k) a b i).card : ℤ) -
        ((negativeFinLevelClass (k := k) a b i).card : ℤ))) =
      ∑ v, (((k : ℤ) - b v) - a v)) := by
  refine ⟨fun i => stable_positiveFinLevelClass H hcover i, ?_,
    fun i => disjoint_positiveFinLevelClass_negativeFinLevelClass
      (k := k) a b i,
    sum_fin_levelClass_cards_eq_sum_levelDifferences a b ha hb⟩
  intro i j hij
  exact disjoint_positiveFinLevelClass H hcover hij

end FiniteVertices

end LinialBerge

namespace LinialBerge.DFS

universe u

variable {V : Type u}

/-- A digraph with no arcs has a normal forest whose retained digraph is the
original digraph and whose ancestor relation is empty. -/
def arcFreeNormalForest (D : Digraph V)
    (hD : ∀ a b, ¬ D.arc a b) : NormalForest D where
  kept := D
  included := fun _ _ h => h
  rank := fun _ => 0
  arc_decreases := by
    intro a b hab
    exact (hD a b hab).elim
  above := fun _ _ => False
  above_decreases := by
    intro a b hab
    exact False.elim hab
  above_trans := by
    intro a b c hab _
    exact False.elim hab
  ancestors_comparable := by
    intro a b c hac _
    exact False.elim hac
  omitted := by
    intro a b hab _
    exact (hD a b hab).elim
  segment := by
    intro a b hab
    exact False.elim hab

/-- Every arc-free digraph, including every edgeless or empty digraph, admits a
normal forest. No finiteness hypothesis is needed for this base case. -/
theorem normalForest_of_arcFree (D : Digraph V)
    (hD : ∀ a b, ¬ D.arc a b) : Nonempty (NormalForest D) :=
  ⟨arcFreeNormalForest D hD⟩

/-- The empty-vertex base case for the DFS forest construction. -/
theorem normalForest_of_isEmpty [IsEmpty V] (D : Digraph V) :
    Nonempty (NormalForest D) := by
  apply normalForest_of_arcFree D
  intro a
  exact isEmptyElim a

/-- Looplessness makes every digraph on a subsingleton vertex type arc-free. -/
theorem normalForest_of_subsingleton [Subsingleton V] (D : Digraph V) :
    Nonempty (NormalForest D) := by
  apply normalForest_of_arcFree D
  intro a b hab
  have h : a = b := Subsingleton.elim a b
  subst b
  exact D.loopless a hab

end LinialBerge.DFS

namespace LinialBerge.DFS

universe u

variable {V : Type u}

/-- Reachability by a finite directed walk, including the empty walk. -/
def Reachable (D : Digraph V) (a b : V) : Prop :=
  Relation.ReflTransGen D.arc a b

namespace Reachable

theorem refl (D : Digraph V) (a : V) : Reachable D a a :=
  Relation.ReflTransGen.refl

theorem tail {D : Digraph V} {a b c : V}
    (h : Reachable D a b) (hbc : D.arc b c) : Reachable D a c :=
  Relation.ReflTransGen.tail h hbc

theorem single {D : Digraph V} {a b : V} (hab : D.arc a b) :
    Reachable D a b :=
  (Reachable.refl D a).tail hab

theorem trans {D : Digraph V} {a b c : V}
    (hab : Reachable D a b) (hbc : Reachable D b c) : Reachable D a c :=
  Relation.ReflTransGen.trans hab hbc

end Reachable

/-- Reachability in which every vertex after the starting vertex avoids `r`.
This describes one DFS excursion after deleting its root `r`. -/
def AvoidReachable (D : Digraph V) (r a b : V) : Prop :=
  Relation.ReflTransGen (fun x y => D.arc x y ∧ y ≠ r) a b

namespace AvoidReachable

theorem refl {D : Digraph V} {r a : V} : AvoidReachable D r a a :=
  Relation.ReflTransGen.refl

theorem tail {D : Digraph V} {r a b c : V}
    (h : AvoidReachable D r a b) (hbc : D.arc b c) (hc : c ≠ r) :
    AvoidReachable D r a c :=
  Relation.ReflTransGen.tail h ⟨hbc, hc⟩

theorem target_ne {D : Digraph V} {r a b : V}
    (h : AvoidReachable D r a b) (ha : a ≠ r) : b ≠ r := by
  cases h with
  | refl => exact ha
  | tail _ hstep => exact hstep.2

theorem toReachable {D : Digraph V} {r a b : V}
    (h : AvoidReachable D r a b) : Reachable D a b := by
  induction h with
  | refl => exact Reachable.refl D a
  | tail _ hstep ih => exact ih.tail hstep.1

end AvoidReachable

/-- The block reached from `x` without returning to the prescribed root `r`.
If `r → x` is an arc, arcs can leave this block only by returning to `r`. -/
def excursionBlock (D : Digraph V) (r x : V) : Set V :=
  {y | AvoidReachable D r x y}

/-- The full reachable block of a vertex, used for the outer forest
decomposition on disconnected graphs. -/
def reachableBlock (D : Digraph V) (r : V) : Set V :=
  {y | Reachable D r y}

theorem reachableBlock_spec (D : Digraph V) (r : V) :
    r ∈ reachableBlock D r ∧
      ∀ {a b : V}, a ∈ reachableBlock D r → D.arc a b →
        b ∈ reachableBlock D r := by
  refine ⟨Reachable.refl D r, ?_⟩
  intro a b ha hab
  exact Reachable.tail ha hab

/-- Basic specification of the residual reachable block used in recursive DFS.
Its vertices avoid `r`, are reachable from `r` in the original digraph, and no
arc leaves the block except an arc back to `r`. -/
theorem excursionBlock_spec (D : Digraph V) {r x : V} (hrx : D.arc r x) :
    x ≠ r ∧
    x ∈ excursionBlock D r x ∧
    (∀ y ∈ excursionBlock D r x, y ≠ r ∧ Reachable D r y) ∧
    (∀ {a b : V}, a ∈ excursionBlock D r x → D.arc a b →
      b = r ∨ b ∈ excursionBlock D r x) := by
  have hx : x ≠ r := by
    intro h
    subst x
    exact D.loopless r hrx
  refine ⟨hx, AvoidReachable.refl, ?_, ?_⟩
  · intro y hy
    have hy' : AvoidReachable D r x y := hy
    refine ⟨hy'.target_ne hx, ?_⟩
    exact (Reachable.single hrx).trans hy'.toReachable
  · intro a b ha hab
    by_cases hb : b = r
    · exact Or.inl hb
    · exact Or.inr (AvoidReachable.tail ha hab hb)

theorem excursionBlock_finite [Finite V] (D : Digraph V) (r x : V) :
    (excursionBlock D r x).Finite :=
  Set.toFinite _

end LinialBerge.DFS

namespace LinialBerge.DFS

universe u

variable {V : Type u}

/-- The digraph induced on a set of vertices. -/
def induced (D : Digraph V) (s : Set V) : Digraph s where
  arc a b := D.arc a.1 b.1
  loopless a haa := D.loopless a.1 haa

/-- Reachability in an induced digraph projects to reachability in the original
digraph. -/
theorem reachable_of_induced {D : Digraph V} {s : Set V} {a b : s}
    (h : Reachable (induced D s) a b) : Reachable D a.1 b.1 := by
  induction h with
  | refl => exact Reachable.refl D a.1
  | tail _ hstep ih => exact ih.tail hstep

/-- After choosing the excursion rooted at `x`, the residual vertices are
those other than `r` which have not already been included in its block. -/
def residual (D : Digraph V) (r x : V) : Set V :=
  {y | y ≠ r ∧ y ∉ excursionBlock D r x}

/-- The root, the excursion block, and the residual vertex set exhaust the
vertex type. -/
theorem root_or_excursion_or_residual (D : Digraph V) (r x y : V) :
    y = r ∨ y ∈ excursionBlock D r x ∨ y ∈ residual D r x := by
  by_cases hyr : y = r
  · exact Or.inl hyr
  by_cases hy : y ∈ excursionBlock D r x
  · exact Or.inr (Or.inl hy)
  · exact Or.inr (Or.inr ⟨hyr, hy⟩)

theorem residual_finite [Finite V] (D : Digraph V) (r x : V) :
    (residual D r x).Finite :=
  Set.toFinite _

/-- A vertex reachable from `r` in the residual complement can be reached by
first taking an arc from `r` directly into that complement and then remaining
in its induced digraph. Thus, after deleting repeated visits to `r`, a reachability
witness cannot pass through the completed excursion block: such a block has no
exit other than an arc back to `r`. -/
theorem reachable_root_to_residual (D : Digraph V) {r x b : V}
    (hrx : D.arc r x) (h : Reachable D r b) :
    ∀ hb : b ∈ residual D r x,
      ∃ a : residual D r x,
        D.arc r a.1 ∧
          Reachable (induced D (residual D r x)) a ⟨b, hb⟩ := by
  induction h with
  | refl =>
      intro hb
      exact (hb.1 rfl).elim
  | @tail y z hry hyz ih =>
      intro hz
      by_cases hy : y = r
      · subst y
        exact ⟨⟨z, hz⟩, hyz, Reachable.refl _ _⟩
      · have hyE : y ∉ excursionBlock D r x := by
          intro hyE
          rcases (excursionBlock_spec D hrx).2.2.2 hyE hyz with hzr | hzE
          · exact hz.1 hzr
          · exact hz.2 hzE
        have hyr : y ∈ residual D r x := ⟨hy, hyE⟩
        rcases ih hyr with ⟨a, hra, hay⟩
        exact ⟨a, hra, hay.tail hyz⟩

end LinialBerge.DFS

namespace LinialBerge.DFS

universe u v

variable {V : Type u} {W : Type v}

/-- Pull a digraph back along a function on vertices. No injectivity is needed. -/
def digraphComap (f : W → V) (D : Digraph V) : Digraph W where
  arc a b := D.arc (f a) (f b)
  loopless a haa := D.loopless (f a) haa

/-- Chains transport along a map preserving the arc relation. -/
theorem isChain_map {H : Digraph W} {D : Digraph V} (f : W → V)
    (harcs : ∀ {a b}, H.arc a b → D.arc (f a) (f b))
    {p : List W} (hp : List.IsChain H.arc p) :
    List.IsChain D.arc (p.map f) := by
  induction p with
  | nil => simp
  | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t =>
          simp only [List.map_cons]
          rw [List.isChain_cons_cons] at hp ⊢
          exact ⟨harcs hp.1, ih hp.2⟩

/-- An injective arc-preserving map transports directed simple paths. -/
theorem isPath_map {H : Digraph W} {D : Digraph V} (f : W → V)
    (hf : Function.Injective f)
    (harcs : ∀ {a b}, H.arc a b → D.arc (f a) (f b))
    {p : List W} (hp : IsPath H p) : IsPath D (p.map f) := by
  rcases hp with ⟨hne, hnodup, hchain⟩
  refine ⟨?_, hnodup.map hf, isChain_map f harcs hchain⟩
  simpa using hne

/-- In particular, a path in an induced digraph projects to a path in the
original digraph. -/
theorem isPath_induced {D : Digraph V} {s : Set V} {p : List s}
    (hp : IsPath (induced D s) p) :
    IsPath D (p.map Subtype.val) :=
  isPath_map Subtype.val Subtype.val_injective (fun h => h) hp

/-- Transport a normal forest along an equivalence of vertex types. The
segment paths are mapped back by the inverse equivalence, so their simplicity
and all their internal-vertex conditions are preserved. -/
def normalForestComap {D : Digraph V} (F : NormalForest D) (e : W ≃ V) :
    NormalForest (digraphComap e D) where
  kept := digraphComap e F.kept
  included := by
    intro a b hab
    exact F.included (e a) (e b) hab
  rank := fun a => F.rank (e a)
  arc_decreases := by
    intro a b hab
    exact F.arc_decreases hab
  above := fun a b => F.above (e a) (e b)
  above_decreases := by
    intro a b hab
    exact F.above_decreases hab
  above_trans := by
    intro a b c hab hbc
    exact F.above_trans hab hbc
  ancestors_comparable := by
    intro a b c hac hbc
    rcases F.ancestors_comparable hac hbc with hab | hab | hba
    · exact Or.inl (e.injective hab)
    · exact Or.inr (Or.inl hab)
    · exact Or.inr (Or.inr hba)
  omitted := by
    intro a b hab hnot
    exact F.omitted hab hnot
  segment := by
    intro a b hab
    rcases F.segment hab with ⟨inner, hpath, hinner⟩
    refine ⟨inner.map e.symm, ?_, ?_⟩
    · have hpath' := isPath_map (H := F.kept)
        (D := digraphComap (e : W → V) F.kept)
        e.symm e.symm.injective (by
          intro x y hxy
          change F.kept.arc (e (e.symm x)) (e (e.symm y))
          simpa only [Equiv.apply_symm_apply] using hxy) hpath
      simpa only [List.map_cons, List.map_append, List.map_nil,
        Equiv.symm_apply_apply] using hpath'
    · intro t ht
      rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
      simpa only [Equiv.apply_symm_apply] using hinner v hv

/-- Existence of a normal forest is invariant under relabelling the vertices
and pulling back the digraph. This will transport recursive forests on induced
subtypes back to any equivalent decomposition of the original vertex type. -/
theorem normalForest_comap {D : Digraph V} (F : NormalForest D) (e : W ≃ V) :
    Nonempty (NormalForest (digraphComap e D)) :=
  ⟨normalForestComap F e⟩

/-- Extend the ambient digraph without changing a normal forest. Every newly
added arc must already point from a descendant to an ancestor whenever it is
not one of the retained arcs. -/
def normalForestExtend {H D : Digraph V} (F : NormalForest H)
    (hHD : ArcIncluded H D)
    (hnew : ∀ {a b}, D.arc a b → ¬ H.arc a b → F.above b a) :
    NormalForest D where
  kept := F.kept
  included := by
    intro a b hab
    exact hHD a b (F.included a b hab)
  rank := F.rank
  arc_decreases := F.arc_decreases
  above := F.above
  above_decreases := F.above_decreases
  above_trans := F.above_trans
  ancestors_comparable := F.ancestors_comparable
  omitted := by
    intro a b hab hnot
    by_cases hH : H.arc a b
    · exact F.omitted hH hnot
    · exact hnew hab hH
  segment := F.segment

/-- Packaged existence form of `normalForestExtend`. -/
theorem normalForest_extend {H D : Digraph V} (F : NormalForest H)
    (hHD : ArcIncluded H D)
    (hnew : ∀ {a b}, D.arc a b → ¬ H.arc a b → F.above b a) :
    Nonempty (NormalForest D) :=
  ⟨normalForestExtend F hHD hnew⟩

end LinialBerge.DFS

namespace LinialBerge.DFS

universe u v

variable {V : Type u} {W : Type v}

/-- The two vertex-induced digraphs associated with a digraph on a sum type. -/
def sumLeft (D : Digraph (V ⊕ W)) : Digraph V :=
  digraphComap (Sum.inl : V → V ⊕ W) D

def sumRight (D : Digraph (V ⊕ W)) : Digraph W :=
  digraphComap (Sum.inr : W → V ⊕ W) D

/-- Join the retained digraphs of two component forests. All arcs from the
right component to the left component are retained, while arcs in the opposite
direction will be excluded by hypothesis. -/
def componentKept {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) (R : NormalForest (sumRight D)) :
    Digraph (V ⊕ W) where
  arc
    | Sum.inl a, Sum.inl b => L.kept.arc a b
    | Sum.inr a, Sum.inr b => R.kept.arc a b
    | Sum.inr a, Sum.inl b => D.arc (Sum.inr a) (Sum.inl b)
    | Sum.inl _, Sum.inr _ => False
  loopless := by
    intro a haa
    cases a with
    | inl a => exact L.kept.loopless a haa
    | inr a => exact R.kept.loopless a haa

/-- The ancestor relations on the two components are left unchanged. In
particular, the join introduces no cross-component ancestor pairs. -/
def componentAbove {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) (R : NormalForest (sumRight D)) :
    V ⊕ W → V ⊕ W → Prop
  | Sum.inl a, Sum.inl b => L.above a b
  | Sum.inr a, Sum.inr b => R.above a b
  | _, _ => False

/-- A strict upper bound for all ranks in the left component. -/
def rankOffset [Fintype V] {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) : ℕ :=
  (∑ a, L.rank a) + 1

theorem rank_lt_rankOffset [Fintype V] {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) (a : V) :
    L.rank a < rankOffset L := by
  have hle : L.rank a ≤ ∑ i : V, L.rank i := by
    exact Finset.single_le_sum
      (fun i _ => Nat.zero_le (L.rank i)) (Finset.mem_univ a)
  unfold rankOffset
  omega

/-- Shift the right-hand ranks above every left-hand rank. Consequently every
retained arc from the right component to the left component decreases rank. -/
def componentRank [Fintype V] {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) (R : NormalForest (sumRight D)) :
    V ⊕ W → ℕ
  | Sum.inl a => L.rank a
  | Sum.inr a => rankOffset L + R.rank a

/-- Combine normal forests on the two sides of a sum type. There must be no
arc from the left side to the right side. Arcs in the reverse direction can
all be retained after offsetting the right-hand ranks. This is the component
join needed when a reachable block is separated from the remaining graph. -/
def componentNormalForest [Fintype V] {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) (R : NormalForest (sumRight D))
    (hsep : ∀ (a : V) (b : W), ¬ D.arc (Sum.inl a) (Sum.inr b)) :
    NormalForest D where
  kept := componentKept L R
  included := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.included a b hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b => exact hab
        | inr b => exact R.included a b hab
  rank := componentRank L R
  arc_decreases := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.arc_decreases hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b =>
            change L.rank b < rankOffset L + R.rank a
            have hb := rank_lt_rankOffset L b
            omega
        | inr b =>
            change rankOffset L + R.rank b < rankOffset L + R.rank a
            have h := R.arc_decreases hab
            omega
  above := componentAbove L R
  above_decreases := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.above_decreases hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b => exact False.elim hab
        | inr b =>
            change rankOffset L + R.rank b < rankOffset L + R.rank a
            have h := R.above_decreases hab
            omega
  above_trans := by
    intro a b c hab hbc
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            cases c with
            | inl c => exact L.above_trans hab hbc
            | inr c => exact False.elim hbc
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b => exact False.elim hab
        | inr b =>
            cases c with
            | inl c => exact False.elim hbc
            | inr c => exact R.above_trans hab hbc
  ancestors_comparable := by
    intro a b c hac hbc
    cases c with
    | inl c =>
        cases a with
        | inl a =>
            cases b with
            | inl b =>
                rcases L.ancestors_comparable hac hbc with h | h | h
                · exact Or.inl (congrArg (Sum.inl : V → V ⊕ W) h)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
            | inr b => exact False.elim hbc
        | inr a => exact False.elim hac
    | inr c =>
        cases a with
        | inl a => exact False.elim hac
        | inr a =>
            cases b with
            | inl b => exact False.elim hbc
            | inr b =>
                rcases R.ancestors_comparable hac hbc with h | h | h
                · exact Or.inl (congrArg (Sum.inr : W → V ⊕ W) h)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
  omitted := by
    intro a b hab hnot
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            apply L.omitted hab
            intro hkept
            exact hnot hkept
        | inr b => exact (hsep a b hab).elim
    | inr a =>
        cases b with
        | inl b => exact (hnot hab).elim
        | inr b =>
            apply R.omitted hab
            intro hkept
            exact hnot hkept
  segment := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            rcases L.segment hab with ⟨inner, hpath, hinner⟩
            refine ⟨inner.map (Sum.inl : V → V ⊕ W), ?_, ?_⟩
            · have hp := isPath_map (H := L.kept) (D := componentKept L R)
                (Sum.inl : V → V ⊕ W) (by
                  intro x y hxy
                  simpa using hxy) (by
                  intro x y hxy
                  exact hxy) hpath
              simpa only [List.map_cons, List.map_append, List.map_nil] using hp
            · intro t ht
              rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
              exact hinner v hv
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b => exact False.elim hab
        | inr b =>
            rcases R.segment hab with ⟨inner, hpath, hinner⟩
            refine ⟨inner.map (Sum.inr : W → V ⊕ W), ?_, ?_⟩
            · have hp := isPath_map (H := R.kept) (D := componentKept L R)
                (Sum.inr : W → V ⊕ W) (by
                  intro x y hxy
                  simpa using hxy) (by
                  intro x y hxy
                  exact hxy) hpath
              simpa only [List.map_cons, List.map_append, List.map_nil] using hp
            · intro t ht
              rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
              exact hinner v hv

/-- Existence form of the rank-offset component join. -/
theorem normalForest_sum [Fintype V] (D : Digraph (V ⊕ W))
    (hsep : ∀ (a : V) (b : W), ¬ D.arc (Sum.inl a) (Sum.inr b))
    (hL : Nonempty (NormalForest (sumLeft D)))
    (hR : Nonempty (NormalForest (sumRight D))) :
    Nonempty (NormalForest D) := by
  rcases hL with ⟨L⟩
  rcases hR with ⟨R⟩
  exact ⟨componentNormalForest L R hsep⟩

end LinialBerge.DFS

namespace LinialBerge.DFS

universe u v

variable {V : Type u} {W : Type v}

/-- The equivalence between a vertex type and the sum of a set of vertices and
its complement. -/
noncomputable def setSumEquiv (s : Set V) :
    (s ⊕ {x : V // x ∉ s}) ≃ V := by
  classical
  refine
    { toFun := fun
        | Sum.inl a => a.1
        | Sum.inr a => a.1
      invFun := fun y =>
        if hy : y ∈ s then Sum.inl ⟨y, hy⟩ else Sum.inr ⟨y, hy⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    cases x with
    | inl a => simp [a.2]
    | inr a => simp [a.2]
  · intro y
    by_cases hy : y ∈ s
    · simp [hy]
    · simp [hy]

/-- Transport a normal forest back from a digraph pulled back along an
equivalence. The two pullbacks around the round trip have exactly the same
arcs as the original digraph, so extension along their inclusion adds no new
arcs. -/
def normalForestOfComap {D : Digraph V} (e : W ≃ V)
    (F : NormalForest (digraphComap e D)) : NormalForest D :=
  normalForestExtend (normalForestComap F e.symm)
    (by
      intro a b hab
      change D.arc (e (e.symm a)) (e (e.symm b)) at hab
      simpa only [Equiv.apply_symm_apply] using hab)
    (by
      intro a b hab hnot
      exfalso
      apply hnot
      change D.arc (e (e.symm a)) (e (e.symm b))
      simpa only [Equiv.apply_symm_apply] using hab)

/-- Existence form of transport back along an equivalence. -/
theorem normalForest_of_comap {D : Digraph V} (e : W ≃ V)
    (h : Nonempty (NormalForest (digraphComap e D))) :
    Nonempty (NormalForest D) := by
  rcases h with ⟨F⟩
  exact ⟨normalForestOfComap e F⟩

/-- Reduce the forest construction to the reachable block of a prescribed
vertex and its complement. The reachable block is closed under outgoing arcs,
so the component join applies: every cross-component arc goes from the
complement into the reachable block and is retained after the rank offset. -/
theorem normalForest_reachableBlock [Fintype V] [DecidableEq V]
    (D : Digraph V) (r : V)
    (hBlock : Nonempty (NormalForest
      (induced D (reachableBlock D r))))
    (hCompl : Nonempty (NormalForest
      (induced D {y | y ∉ reachableBlock D r}))) :
    Nonempty (NormalForest D) := by
  classical
  let s : Set V := reachableBlock D r
  let e : (s ⊕ {x : V // x ∉ s}) ≃ V := setSumEquiv s
  let E : Digraph (s ⊕ {x : V // x ∉ s}) := digraphComap e D
  have hsep : ∀ (a : s) (b : {x : V // x ∉ s}),
      ¬ E.arc (Sum.inl a) (Sum.inr b) := by
    intro a b hab
    have ha : Reachable D r a.1 := a.2
    change D.arc a.1 b.1 at hab
    have hb : Reachable D r b.1 := ha.tail hab
    exact b.2 hb
  have hL : Nonempty (NormalForest (sumLeft E)) := by
    change Nonempty (NormalForest (induced D s))
    exact hBlock
  have hR : Nonempty (NormalForest (sumRight E)) := by
    change Nonempty (NormalForest (induced D {y | y ∉ s}))
    exact hCompl
  have hE : Nonempty (NormalForest E) :=
    normalForest_sum E hsep hL hR
  exact normalForest_of_comap e hE

end LinialBerge.DFS

namespace LinialBerge.DFS

universe u v

variable {V : Type u} {W : Type v}

/-- A normal forest with a prescribed root which is a strict ancestor of every
other vertex. The `segment` field then supplies a directed simple path from the
root to every other vertex. -/
structure RootedNormalForest {V : Type u} (D : Digraph V) (r : V) where
  forest : NormalForest D
  root_above : ∀ {b : V}, b ≠ r → forest.above r b

namespace RootedNormalForest

variable {D : Digraph V} {r : V}

theorem rank_lt_root (F : RootedNormalForest D r) {b : V} (hb : b ≠ r) :
    F.forest.rank b < F.forest.rank r :=
  F.forest.above_decreases (F.root_above hb)

/-- Nothing is a strict ancestor of the root of a rooted normal forest. -/
theorem not_above_root (F : RootedNormalForest D r) (a : V) :
    ¬ F.forest.above a r := by
  intro har
  by_cases ha : a = r
  · subst a
    exact Nat.lt_irrefl _ (F.forest.above_decreases har)
  · have hra : F.forest.above r a := F.root_above ha
    have h₁ := F.forest.above_decreases har
    have h₂ := F.forest.above_decreases hra
    omega

/-- The root-to-vertex paths required by the recursive grafting construction. -/
theorem root_segment (F : RootedNormalForest D r) {b : V} (hb : b ≠ r) :
    ∃ inner : List V,
      IsPath F.forest.kept (r :: (inner ++ [b])) ∧
        ∀ t ∈ inner, F.forest.above r t ∧ F.forest.above t b :=
  F.forest.segment (F.root_above hb)

end RootedNormalForest

/-- A one-vertex reachable component, and more generally any subsingleton vertex
type, has a rooted normal forest. -/
def rootedNormalForestOfSubsingleton [Subsingleton V] (D : Digraph V) (r : V) :
    RootedNormalForest D r where
  forest := arcFreeNormalForest D (by
    intro a b hab
    have h : a = b := Subsingleton.elim a b
    subst b
    exact D.loopless a hab)
  root_above := by
    intro b hb
    exact (hb (Subsingleton.elim b r)).elim

/-- Transport a rooted normal forest along an equivalence of vertex types. -/
def rootedNormalForestComap {D : Digraph V} {r : V}
    (F : RootedNormalForest D r) (e : W ≃ V) :
    RootedNormalForest (digraphComap e D) (e.symm r) where
  forest := normalForestComap F.forest e
  root_above := by
    intro b hb
    change F.forest.above (e (e.symm r)) (e b)
    rw [Equiv.apply_symm_apply]
    apply F.root_above
    intro hbr
    apply hb
    calc
      b = e.symm (e b) := (e.symm_apply_apply b).symm
      _ = e.symm r := congrArg e.symm hbr

/-- Transport a rooted normal forest back along an equivalence. -/
def rootedNormalForestOfComap {D : Digraph V} (e : W ≃ V) {r : W}
    (F : RootedNormalForest (digraphComap e D) r) :
    RootedNormalForest D (e r) where
  forest := normalForestOfComap e F.forest
  root_above := by
    intro b hb
    change F.forest.above (e.symm (e r)) (e.symm b)
    rw [Equiv.symm_apply_apply]
    apply F.root_above
    intro hbr
    apply hb
    calc
      b = e (e.symm b) := (e.apply_symm_apply b).symm
      _ = e r := congrArg e hbr

/-- Reachability transports along an arc-preserving map. -/
theorem Reachable.map {H : Digraph W} {D : Digraph V} (f : W → V)
    (harcs : ∀ {a b}, H.arc a b → D.arc (f a) (f b))
    {a b : W} (h : Reachable H a b) :
    Reachable D (f a) (f b) := by
  induction h with
  | refl => exact Reachable.refl _ _
  | @tail y z hyz hstep ih =>
      exact Reachable.tail ih (harcs hstep)

/-- Reachability in an induced subdigraph restricts to reachability in any
larger induced subdigraph, without changing the visited vertices. -/
theorem reachable_induced_mono {D : Digraph V} {s t : Set V}
    (hst : ∀ a, a ∈ s → a ∈ t) {a b : s}
    (h : Reachable (induced D s) a b) :
    Reachable (induced D t) ⟨a.1, hst a.1 a.2⟩ ⟨b.1, hst b.1 b.2⟩ := by
  let f : s → t := fun z => ⟨z.1, hst z.1 z.2⟩
  change Reachable (induced D t) (f a) (f b)
  exact Reachable.map f (fun hxy => hxy) h

/-- Every vertex of the excursion block is reached from `x` inside the induced
subdigraph on that block. Thus the first recursive call has the required rooted
reachability hypothesis. -/
theorem reachable_excursionBlock (D : Digraph V) (r x : V) :
    ∀ {y : V} (hy : AvoidReachable D r x y),
      Reachable (induced D (excursionBlock D r x))
        ⟨x, AvoidReachable.refl⟩ ⟨y, hy⟩ := by
  intro y hy
  induction hy with
  | refl =>
      exact Reachable.refl _ _
  | @tail a b hya hab ih =>
      exact Reachable.tail ih hab.1

/-- Subtype-valued form of reachability within an excursion block. -/
theorem reachable_on_excursionBlock (D : Digraph V) (r x : V) :
    ∀ y : excursionBlock D r x,
      Reachable (induced D (excursionBlock D r x))
        ⟨x, AvoidReachable.refl⟩ y := by
  intro y
  simpa using reachable_excursionBlock D r x y.2

/-- The deleted root never belongs to its excursion block. -/
theorem root_not_mem_excursionBlock (D : Digraph V) {r x : V}
    (hrx : D.arc r x) : r ∉ excursionBlock D r x := by
  intro hr
  have hx : x ≠ r := (excursionBlock_spec D hrx).1
  exact (AvoidReachable.target_ne hr hx) rfl

/-- After removing an excursion block, every vertex of the complement that was
reachable from `r` remains reachable from `r` in the induced complement. The
path either is trivial or enters the residual set directly from `r` and then
stays outside the completed excursion. -/
theorem reachable_root_to_excursionComplement (D : Digraph V) {r x y : V}
    (hrx : D.arc r x) (hry : Reachable D r y)
    (hy : y ∉ excursionBlock D r x) :
    Reachable (induced D {z : V | z ∉ excursionBlock D r x})
      ⟨r, root_not_mem_excursionBlock D hrx⟩ ⟨y, hy⟩ := by
  by_cases hyr : y = r
  · subst y
    exact Reachable.refl _ _
  · have hyres : y ∈ residual D r x := ⟨hyr, hy⟩
    rcases reachable_root_to_residual D hrx hry hyres with ⟨a, hra, hay⟩
    have hsub : ∀ z, z ∈ residual D r x →
        z ∈ {z : V | z ∉ excursionBlock D r x} := by
      intro z hz
      exact hz.2
    have hstart :
        Reachable (induced D {z : V | z ∉ excursionBlock D r x})
          ⟨r, root_not_mem_excursionBlock D hrx⟩ ⟨a.1, a.2.2⟩ :=
      Reachable.single hra
    have hrest := reachable_induced_mono hsub hay
    exact hstart.trans hrest

/-- If all vertices are reachable from `r`, the complement of an excursion block
satisfies the rooted reachability hypothesis for the second recursive call. -/
theorem reachable_on_excursionComplement (D : Digraph V) {r x : V}
    (hrx : D.arc r x) (hreach : ∀ y, Reachable D r y) :
    ∀ y : {z : V | z ∉ excursionBlock D r x},
      Reachable (induced D {z : V | z ∉ excursionBlock D r x})
        ⟨r, root_not_mem_excursionBlock D hrx⟩ y := by
  intro y
  simpa using
    reachable_root_to_excursionComplement D hrx (hreach y.1) y.2

end LinialBerge.DFS

namespace LinialBerge.DFS

universe u v

variable {V : Type u} {W : Type v}

/-- Prefix a directed simple path by a new vertex and an arc to its first
vertex, provided the new vertex does not already occur on the path. -/
theorem isPath_cons_new {D : Digraph V} {a b : V} {p : List V}
    (hab : D.arc a b) (hp : IsPath D (b :: p)) (ha : a ∉ b :: p) :
    IsPath D (a :: b :: p) := by
  rcases hp with ⟨hne, hnodup, hchain⟩
  refine ⟨by simp, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨ha, hnodup⟩
  · cases p with
    | nil =>
        rw [List.isChain_cons_cons]
        exact ⟨hab, by simp⟩
    | cons c p =>
        rw [List.isChain_cons_cons]
        exact ⟨hab, hchain⟩

/-- Retained arcs for grafting a rooted left forest below the root of a rooted
right forest. Every arc from the right side to the left side is retained;
arcs from the left side to the right side are omitted. -/
def graftKept {D : Digraph (V ⊕ W)} {x : V} {r : W}
    (L : RootedNormalForest (sumLeft D) x)
    (R : RootedNormalForest (sumRight D) r) : Digraph (V ⊕ W) where
  arc
    | Sum.inl a, Sum.inl b => L.forest.kept.arc a b
    | Sum.inr a, Sum.inr b => R.forest.kept.arc a b
    | Sum.inr a, Sum.inl b => D.arc (Sum.inr a) (Sum.inl b)
    | Sum.inl _, Sum.inr _ => False
  loopless := by
    intro a haa
    cases a with
    | inl a => exact L.forest.kept.loopless a haa
    | inr a => exact R.forest.kept.loopless a haa

/-- The ancestor relation after grafting. The only new strict ancestor pairs
are those from the right-hand root to a vertex of the left excursion. -/
def graftAbove {D : Digraph (V ⊕ W)} {x : V} {r : W}
    (L : RootedNormalForest (sumLeft D) x)
    (R : RootedNormalForest (sumRight D) r) :
    V ⊕ W → V ⊕ W → Prop
  | Sum.inl a, Sum.inl b => L.forest.above a b
  | Sum.inr a, Sum.inr b => R.forest.above a b
  | Sum.inr a, Sum.inl _ => a = r
  | Sum.inl _, Sum.inr _ => False

/-- Rank the entire left excursion below the right-hand forest. -/
def graftRank [Fintype V] {D : Digraph (V ⊕ W)} {x : V} {r : W}
    (L : RootedNormalForest (sumLeft D) x)
    (R : RootedNormalForest (sumRight D) r) : V ⊕ W → ℕ
  | Sum.inl a => L.forest.rank a
  | Sum.inr a => rankOffset (D := D) L.forest + R.forest.rank a

/-- Graft a rooted normal forest onto the root of another rooted normal forest.
The arc `r → x` attaches the left root. Every arc leaving the left component
must return to `r`; all arcs in the opposite direction can safely be retained.
The new segment paths are obtained by prefixing the left root-to-vertex paths
with the attaching arc. -/
def graftNormalForest [Fintype V] {D : Digraph (V ⊕ W)} {x : V} {r : W}
    (L : RootedNormalForest (sumLeft D) x)
    (R : RootedNormalForest (sumRight D) r)
    (hback : ∀ {a : V} {b : W},
      D.arc (Sum.inl a) (Sum.inr b) → b = r)
    (hrx : D.arc (Sum.inr r) (Sum.inl x)) : NormalForest D where
  kept := graftKept L R
  included := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.forest.included a b hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b => exact hab
        | inr b => exact R.forest.included a b hab
  rank := graftRank L R
  arc_decreases := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.forest.arc_decreases hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b =>
            change L.forest.rank b <
              rankOffset (D := D) L.forest + R.forest.rank a
            have hb := rank_lt_rankOffset (D := D) L.forest b
            omega
        | inr b =>
            change rankOffset (D := D) L.forest + R.forest.rank b <
              rankOffset (D := D) L.forest + R.forest.rank a
            have h := R.forest.arc_decreases hab
            omega
  above := graftAbove L R
  above_decreases := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.forest.above_decreases hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b =>
            change L.forest.rank b <
              rankOffset (D := D) L.forest + R.forest.rank a
            have hb := rank_lt_rankOffset (D := D) L.forest b
            omega
        | inr b =>
            change rankOffset (D := D) L.forest + R.forest.rank b <
              rankOffset (D := D) L.forest + R.forest.rank a
            have h := R.forest.above_decreases hab
            omega
  above_trans := by
    intro a b c hab hbc
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            cases c with
            | inl c => exact L.forest.above_trans hab hbc
            | inr c => exact False.elim hbc
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b =>
            cases c with
            | inl c => exact hab
            | inr c => exact False.elim hbc
        | inr b =>
            cases c with
            | inl c =>
                change b = r at hbc
                subst b
                exact (R.not_above_root a hab).elim
            | inr c => exact R.forest.above_trans hab hbc
  ancestors_comparable := by
    intro a b c hac hbc
    cases c with
    | inl c =>
        cases a with
        | inl a =>
            cases b with
            | inl b =>
                rcases L.forest.ancestors_comparable hac hbc with h | h | h
                · exact Or.inl (congrArg (Sum.inl : V → V ⊕ W) h)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
            | inr b =>
                change b = r at hbc
                exact Or.inr (Or.inr hbc)
        | inr a =>
            cases b with
            | inl b =>
                change a = r at hac
                exact Or.inr (Or.inl hac)
            | inr b =>
                change a = r at hac
                change b = r at hbc
                have hab : a = b := hac.trans hbc.symm
                exact Or.inl (congrArg (Sum.inr : W → V ⊕ W) hab)
    | inr c =>
        cases a with
        | inl a => exact False.elim hac
        | inr a =>
            cases b with
            | inl b => exact False.elim hbc
            | inr b =>
                rcases R.forest.ancestors_comparable hac hbc with h | h | h
                · exact Or.inl (congrArg (Sum.inr : W → V ⊕ W) h)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
  omitted := by
    intro a b hab hnot
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            apply L.forest.omitted hab
            intro hkept
            exact hnot hkept
        | inr b =>
            change b = r
            exact hback hab
    | inr a =>
        cases b with
        | inl b => exact (hnot hab).elim
        | inr b =>
            apply R.forest.omitted hab
            intro hkept
            exact hnot hkept
  segment := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            rcases L.forest.segment hab with ⟨inner, hpath, hinner⟩
            refine ⟨inner.map (Sum.inl : V → V ⊕ W), ?_, ?_⟩
            · have hp := isPath_map (H := L.forest.kept)
                (D := graftKept L R) (Sum.inl : V → V ⊕ W)
                (by
                  intro x y hxy
                  simpa using hxy)
                (by
                  intro x y hxy
                  exact hxy) hpath
              simpa only [List.map_cons, List.map_append, List.map_nil] using hp
            · intro t ht
              rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
              exact hinner v hv
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b =>
            change a = r at hab
            subst a
            by_cases hbx : b = x
            · subst b
              refine ⟨[], ?_, by simp⟩
              have hp : IsPath (graftKept L R)
                  [Sum.inr r, Sum.inl x] :=
                isPath_cons_new (D := graftKept L R) hrx
                  (isPath_singleton (graftKept L R) (Sum.inl x)) (by simp)
              simpa using hp
            · rcases L.root_segment hbx with ⟨inner, hpath, hinner⟩
              refine ⟨Sum.inl x :: inner.map (Sum.inl : V → V ⊕ W), ?_, ?_⟩
              · have hp := isPath_map (H := L.forest.kept)
                  (D := graftKept L R) (Sum.inl : V → V ⊕ W)
                  (by
                    intro x y hxy
                    simpa using hxy)
                  (by
                    intro x y hxy
                    exact hxy) hpath
                have hp' : IsPath (graftKept L R)
                    (Sum.inl x ::
                      (inner.map (Sum.inl : V → V ⊕ W) ++ [Sum.inl b])) := by
                  simpa only [List.map_cons, List.map_append, List.map_nil] using hp
                have hnot : Sum.inr r ∉
                    Sum.inl x ::
                      (inner.map (Sum.inl : V → V ⊕ W) ++ [Sum.inl b]) := by
                  simp
                exact isPath_cons_new (D := graftKept L R) hrx hp' hnot
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | ht
                · exact ⟨rfl, L.root_above hbx⟩
                · rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
                  exact ⟨rfl, (hinner v hv).2⟩
        | inr b =>
            rcases R.forest.segment hab with ⟨inner, hpath, hinner⟩
            refine ⟨inner.map (Sum.inr : W → V ⊕ W), ?_, ?_⟩
            · have hp := isPath_map (H := R.forest.kept)
                (D := graftKept L R) (Sum.inr : W → V ⊕ W)
                (by
                  intro x y hxy
                  simpa using hxy)
                (by
                  intro x y hxy
                  exact hxy) hpath
              simpa only [List.map_cons, List.map_append, List.map_nil] using hp
            · intro t ht
              rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
              exact hinner v hv

/-- The grafted forest is rooted at the original right-hand root. -/
def rootedNormalForestGraft [Fintype V] {D : Digraph (V ⊕ W)} {x : V} {r : W}
    (L : RootedNormalForest (sumLeft D) x)
    (R : RootedNormalForest (sumRight D) r)
    (hback : ∀ {a : V} {b : W},
      D.arc (Sum.inl a) (Sum.inr b) → b = r)
    (hrx : D.arc (Sum.inr r) (Sum.inl x)) :
    RootedNormalForest D (Sum.inr r) where
  forest := graftNormalForest L R hback hrx
  root_above := by
    intro b hb
    cases b with
    | inl b =>
        change r = r
        rfl
    | inr b =>
        change R.forest.above r b
        apply R.root_above
        intro hbr
        apply hb
        exact congrArg (Sum.inr : W → V ⊕ W) hbr

/-- Existence form of rooted excursion grafting. -/
theorem rootedNormalForest_graft [Fintype V] {D : Digraph (V ⊕ W)}
    {x : V} {r : W}
    (hback : ∀ {a : V} {b : W},
      D.arc (Sum.inl a) (Sum.inr b) → b = r)
    (hrx : D.arc (Sum.inr r) (Sum.inl x))
    (hL : Nonempty (RootedNormalForest (sumLeft D) x))
    (hR : Nonempty (RootedNormalForest (sumRight D) r)) :
    Nonempty (RootedNormalForest D (Sum.inr r)) := by
  rcases hL with ⟨L⟩
  rcases hR with ⟨R⟩
  exact ⟨rootedNormalForestGraft L R hback hrx⟩

end LinialBerge.DFS

namespace LinialBerge.DFS

universe u

variable {V : Type u}

/-- If no arc leaves `r`, then `r` is the only vertex reachable from `r`. -/
theorem eq_root_of_reachable_of_no_outgoing {D : Digraph V} {r y : V}
    (hry : Reachable D r y) (hno : ∀ z, ¬ D.arc r z) : y = r := by
  induction hry with
  | refl => rfl
  | @tail a b hra hab ih =>
      have ha : a = r := ih
      subst a
      exact (hno b hab).elim

/-- Base case of the rooted recursion: if every vertex is reachable from `r`
and no arc leaves `r`, the vertex type is a subsingleton. -/
theorem rootedNormalForest_of_no_outgoing (D : Digraph V) (r : V)
    (hreach : ∀ y, Reachable D r y) (hno : ∀ z, ¬ D.arc r z) :
    Nonempty (RootedNormalForest D r) := by
  letI : Subsingleton V :=
    ⟨fun a b =>
      (eq_root_of_reachable_of_no_outgoing (D := D) (hreach a) hno).trans
        (eq_root_of_reachable_of_no_outgoing (D := D) (hreach b) hno).symm⟩
  exact ⟨rootedNormalForestOfSubsingleton D r⟩

/-- Specialized excursion/complement grafting step. The left forest is rooted
at the first discovered vertex `x`, and the right forest is rooted at `r` after
deleting the entire excursion. Every arc leaving the excursion returns to `r`,
so the general graft supplies a rooted normal forest on the original digraph. -/
theorem rootedNormalForest_excursion [Fintype V] [DecidableEq V]
    (D : Digraph V) {r x : V} (hrx : D.arc r x)
    (hL : Nonempty (RootedNormalForest
      (induced D (excursionBlock D r x)) ⟨x, AvoidReachable.refl⟩))
    (hR : Nonempty (RootedNormalForest
      (induced D {z : V | z ∉ excursionBlock D r x})
      ⟨r, root_not_mem_excursionBlock D hrx⟩)) :
    Nonempty (RootedNormalForest D r) := by
  classical
  let s : Set V := excursionBlock D r x
  let e : (s ⊕ {z : V // z ∉ s}) ≃ V := setSumEquiv s
  let E : Digraph (s ⊕ {z : V // z ∉ s}) := digraphComap e D
  let x' : s := ⟨x, AvoidReachable.refl⟩
  let r' : {z : V // z ∉ s} :=
    ⟨r, root_not_mem_excursionBlock D hrx⟩
  have hback : ∀ {a : s} {b : {z : V // z ∉ s}},
      E.arc (Sum.inl a) (Sum.inr b) → b = r' := by
    intro a b hab
    change D.arc a.1 b.1 at hab
    rcases (excursionBlock_spec D hrx).2.2.2 a.2 hab with hbr | hbE
    · apply Subtype.ext
      exact hbr
    · exact (b.2 hbE).elim
  have hrx' : E.arc (Sum.inr r') (Sum.inl x') := by
    change D.arc r x
    exact hrx
  have hL' : Nonempty (RootedNormalForest (sumLeft E) x') := by
    change Nonempty (RootedNormalForest (induced D s) x')
    exact hL
  have hR' : Nonempty (RootedNormalForest (sumRight E) r') := by
    change Nonempty (RootedNormalForest
      (induced D {z : V | z ∉ excursionBlock D r x}) r')
    exact hR
  rcases rootedNormalForest_graft (D := E) hback hrx' hL' hR' with ⟨F⟩
  have hF := rootedNormalForestOfComap e F
  have her : e (Sum.inr r') = r := rfl
  rw [her] at hF
  exact ⟨hF⟩

end LinialBerge.DFS

namespace LinialBerge.DFS

universe u

variable {V : Type u}

/-- Cardinality decomposition of a finite vertex type into a set and its
complement. -/
theorem card_subtype_add_card_compl [Fintype V] (s : Set V)
    [Fintype s] [Fintype {x : V // x ∉ s}] :
    Fintype.card s + Fintype.card {x : V // x ∉ s} = Fintype.card V := by
  have h := Fintype.card_congr (setSumEquiv s)
  simpa only [Fintype.card_sum] using h

/-- A subtype is strictly smaller than the ambient finite type when some
ambient vertex lies outside it. -/
theorem card_subtype_lt_card_of_not_mem [Fintype V] (s : Set V)
    [Fintype s] [Fintype {x : V // x ∉ s}] {a : V} (ha : a ∉ s) :
    Fintype.card s < Fintype.card V := by
  have hcard := card_subtype_add_card_compl s
  have hpos : 0 < Fintype.card {x : V // x ∉ s} :=
    Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
  omega

/-- The complementary subtype is strictly smaller when the original subtype
has at least one vertex. -/
theorem card_complSubtype_lt_card_of_mem [Fintype V] (s : Set V)
    [Fintype s] [Fintype {x : V // x ∉ s}] {a : V} (ha : a ∈ s) :
    Fintype.card {x : V // x ∉ s} < Fintype.card V := by
  have hcard := card_subtype_add_card_compl s
  have hpos : 0 < Fintype.card s :=
    Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
  omega

/-- An excursion omits its root, so its induced subproblem has strictly smaller
cardinality. -/
theorem card_excursionBlock_lt [Fintype V] (D : Digraph V) {r x : V}
    [Fintype (excursionBlock D r x)]
    [Fintype {z : V // z ∉ excursionBlock D r x}]
    (hrx : D.arc r x) :
    Fintype.card (excursionBlock D r x) < Fintype.card V := by
  apply card_subtype_lt_card_of_not_mem (excursionBlock D r x)
  exact root_not_mem_excursionBlock D hrx

/-- The complement of an excursion omits its first discovered vertex `x`, so
it too is a strictly smaller induced subproblem. -/
theorem card_excursionComplement_lt [Fintype V] (D : Digraph V) {r x : V}
    [Fintype (excursionBlock D r x)]
    [Fintype {z : V // z ∉ excursionBlock D r x}]
    (_hrx : D.arc r x) :
    Fintype.card {z : V // z ∉ excursionBlock D r x} < Fintype.card V := by
  apply card_complSubtype_lt_card_of_mem (excursionBlock D r x) (a := x)
  exact AvoidReachable.refl

/-- One decreasing-cardinality step of the rooted DFS recursion. The recursive
hypothesis applies to every strictly smaller vertex type in the same universe. -/
theorem rootedNormalForest_recStep [Fintype V] [DecidableEq V]
    (D : Digraph V) (r : V) (hreach : ∀ y, Reachable D r y)
    (hrec : ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (E : Digraph W) (q : W),
      Fintype.card W < Fintype.card V →
      (∀ y, Reachable E q y) →
      Nonempty (RootedNormalForest E q)) :
    Nonempty (RootedNormalForest D r) := by
  classical
  by_cases hno : ∀ z, ¬ D.arc r z
  · exact rootedNormalForest_of_no_outgoing D r hreach hno
  · have hex : ∃ x, D.arc r x := by
      by_contra h
      exact hno (fun z hz => h ⟨z, hz⟩)
    rcases hex with ⟨x, hrx⟩
    apply rootedNormalForest_excursion D hrx
    · apply hrec (induced D (excursionBlock D r x))
        ⟨x, AvoidReachable.refl⟩
      · exact card_excursionBlock_lt D hrx
      · exact reachable_on_excursionBlock D r x
    · apply hrec (induced D {z : V | z ∉ excursionBlock D r x})
        ⟨r, root_not_mem_excursionBlock D hrx⟩
      · exact card_excursionComplement_lt D hrx
      · exact reachable_on_excursionComplement D hrx hreach

/-- Bounded form of the rooted construction. Induction on the cardinal upper
bound makes both excursion recursive calls available simultaneously. -/
theorem rootedNormalForest_of_reachable_of_card_le (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) (r : V),
      Fintype.card V ≤ n →
      (∀ y, Reachable D r y) →
      Nonempty (RootedNormalForest D r) := by
  induction n with
  | zero =>
      intro V _ _ D r hcard _
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
  | succ n ih =>
      intro V _ _ D r hcard hreach
      apply rootedNormalForest_recStep D r hreach
      intro W _ _ E q hlt hqreach
      exact ih E q (by omega) hqreach

/-- Every finite digraph in which all vertices are reachable from a prescribed
root admits a normal forest rooted at that vertex. -/
theorem rootedNormalForest_of_reachable [Fintype V] [DecidableEq V]
    (D : Digraph V) (r : V) (hreach : ∀ y, Reachable D r y) :
    Nonempty (RootedNormalForest D r) :=
  rootedNormalForest_of_reachable_of_card_le
    (Fintype.card V) D r (Nat.le_refl _) hreach

end LinialBerge.DFS

namespace LinialBerge

universe u

namespace DFS

variable {V : Type u}

/-- Reachability from a vertex restricts to the induced digraph on its full
reachable block. -/
theorem reachable_in_reachableBlock (D : Digraph V) (r : V) :
    ∀ {y : V} (hy : Reachable D r y),
      Reachable (induced D (reachableBlock D r))
        ⟨r, Reachable.refl D r⟩ ⟨y, hy⟩ := by
  intro y hy
  induction hy with
  | refl =>
      exact Reachable.refl _ _
  | @tail a b hra hab ih =>
      exact Reachable.tail ih hab

/-- Subtype-valued form of rooted reachability in a full reachable block. -/
theorem reachable_on_reachableBlock (D : Digraph V) (r : V) :
    ∀ y : reachableBlock D r,
      Reachable (induced D (reachableBlock D r))
        ⟨r, Reachable.refl D r⟩ y := by
  intro y
  simpa using reachable_in_reachableBlock D r y.2

/-- Bounded form of the unrooted DFS construction. A reachable block is handled
by the rooted construction, while its strictly smaller complement is handled by
the induction hypothesis. -/
theorem normalForest_of_card_le (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V),
      Fintype.card V ≤ n → Nonempty (NormalForest D) := by
  induction n with
  | zero =>
      intro V _ _ D hcard
      by_cases hV : Nonempty V
      · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hV
        omega
      · letI : IsEmpty V := ⟨fun v => hV ⟨v⟩⟩
        exact normalForest_of_isEmpty D
  | succ n ih =>
      intro V _ _ D hcard
      classical
      by_cases hV : Nonempty V
      · let r : V := Classical.choice hV
        have hBlock : Nonempty (NormalForest
            (induced D (reachableBlock D r))) := by
          rcases rootedNormalForest_of_reachable
              (induced D (reachableBlock D r))
              ⟨r, Reachable.refl D r⟩
              (reachable_on_reachableBlock D r) with ⟨F⟩
          exact ⟨F.forest⟩
        have hcardCompl :
            Fintype.card ↥({y : V | y ∉ reachableBlock D r} : Set V) <
              Fintype.card V := by
          apply card_complSubtype_lt_card_of_mem
            (reachableBlock D r) (a := r)
          exact Reachable.refl D r
        have hCompl : Nonempty (NormalForest
            (induced D {y : V | y ∉ reachableBlock D r})) :=
          ih (induced D {y : V | y ∉ reachableBlock D r}) (by omega)
        exact normalForest_reachableBlock D r hBlock hCompl
      · letI : IsEmpty V := ⟨fun v => hV ⟨v⟩⟩
        exact normalForest_of_isEmpty D

end DFS

/-- Every finite loopless digraph admits a normal DFS forest. -/
theorem dfsNormalForest : DFSConjecture.{u} := by
  intro V _ _ D
  exact DFS.normalForest_of_card_le (Fintype.card V) D (Nat.le_refl _)

end LinialBerge

namespace LinialBerge

universe u

open scoped BigOperators

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- A nonempty list with a specified last entry is obtained by appending that
entry to an initial list. -/
lemma exists_append_singleton_of_getLast :
    ∀ (l : List V) (v : V), l ≠ [] → l.getLast? = some v →
      ∃ front : List V, l = front ++ [v] := by
  intro l
  induction l with
  | nil =>
      intro v hnil _
      exact (hnil rfl).elim
  | cons x xs ih =>
      intro v _ hlast
      by_cases hxs : xs = []
      · subst xs
        have hxv : x = v := by
          simpa using hlast
        subst v
        exact ⟨[], rfl⟩
      · have hlast_tail : xs.getLast? = some v := by
          cases xs with
          | nil => exact (hxs rfl).elim
          | cons y ys => exact hlast
        rcases ih v hxs hlast_tail with ⟨front, hfront⟩
        refine ⟨x :: front, ?_⟩
        change x :: xs = x :: (front ++ [v])
        rw [hfront]

/-- A path between distinct head and last vertices can be written with its
interior displayed explicitly. -/
lemma exists_interior_of_head_getLast {p : List V} {u v : V}
    (huv : u ≠ v) (hhead : p.head? = some u)
    (hlast : p.getLast? = some v) :
    ∃ inner : List V, p = u :: (inner ++ [v]) := by
  cases p with
  | nil => simp at hhead
  | cons x xs =>
      have hxu : x = u := by
        simpa using hhead
      subst x
      have hxs : xs ≠ [] := by
        intro hxs
        subst xs
        apply huv
        simpa using hlast
      have hlast_tail : xs.getLast? = some v := by
        cases xs with
        | nil => exact (hxs rfl).elim
        | cons y ys => exact hlast
      rcases exists_append_singleton_of_getLast xs v hxs hlast_tail with
        ⟨inner, hinner⟩
      refine ⟨inner, ?_⟩
      change u :: xs = u :: (inner ++ [v])
      rw [hinner]

/-- Abstract directed-path cut argument for two height functions. Along an
arc `x → y`, the height `r y` is at most `q x`. If both endpoint `q`-heights
are below a level, while the final `r`-height reaches it, an interior vertex
has `r`-height below the level and `q`-height at or above it.

The proof follows the first interior vertex whose `q`-height reaches the
level. The arc entering that vertex supplies the required `r`-inequality. -/
lemma exists_cut_interior_of_chain
    (H : Digraph V) {q r : V → ℤ} {level : ℤ}
    (harcs : ∀ {u v : V}, H.arc u v → r v ≤ q u) :
    ∀ (u v : V) (inner : List V),
      List.IsChain H.arc (u :: (inner ++ [v])) →
      q u < level → q v < level → level ≤ r v →
      ∃ t ∈ inner, r t < level ∧ level ≤ q t := by
  intro u v inner
  induction inner generalizing u with
  | nil =>
      intro hchain hqu _ hrv
      have huv : H.arc u v := by
        cases hchain with
        | cons_cons huv _ => exact huv
      have hle := harcs huv
      omega
  | cons w ws ih =>
      intro hchain hqu hqv hrv
      have hsplit : H.arc u w ∧
          List.IsChain H.arc (w :: (ws ++ [v])) := by
        cases hchain with
        | cons_cons huw htail => exact ⟨huw, htail⟩
      rcases hsplit with ⟨huw, htail⟩
      by_cases hqw : q w < level
      · rcases ih w htail hqw hqv hrv with ⟨t, ht, htr, htq⟩
        refine ⟨t, ?_, htr, htq⟩
        simp only [List.mem_cons]
        exact Or.inr ht
      · have hqwl : level ≤ q w := le_of_not_gt hqw
        have hrw : r w ≤ q u := harcs huw
        refine ⟨w, by simp, ?_, hqwl⟩
        omega

/-- Every directed path between distinct vertices of a positive level class
has an internal vertex in the corresponding negative level class. In
particular, a single arc between two such vertices is impossible. -/
theorem finLevelClasses_cut (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v)
    {i : Fin k} {u v : V}
    (hu : u ∈ positiveFinLevelClass (k := k) a b i)
    (hv : v ∈ positiveFinLevelClass (k := k) a b i)
    (huv : u ≠ v) (p : List V) (hp : IsPath H p)
    (hhead : p.head? = some u) (hlast : p.getLast? = some v) :
    ∃ t ∈ negativeFinLevelClass (k := k) a b i,
      t ∈ p.tail.dropLast := by
  rcases hp with ⟨_, _, hchain⟩
  rcases exists_interior_of_head_getLast huv hhead hlast with
    ⟨inner, hpath⟩
  rw [hpath] at hchain
  have hu' := (mem_positiveFinLevelClass a b i).mp hu
  have hv' := (mem_positiveFinLevelClass a b i).mp hv
  rcases exists_cut_interior_of_chain H
      (q := a) (r := fun z => (k : ℤ) - b z)
      (level := (i.val : ℤ) + 1)
      (fun {x y} hxy =>
        arc_level_inequality_of_splitWeight_cover H hcover hxy)
      u v inner hchain hu'.1 hv'.1 hv'.2 with
    ⟨t, ht, htr, htq⟩
  refine ⟨t, (mem_negativeFinLevelClass a b i).mpr ⟨htr, htq⟩, ?_⟩
  rw [hpath]
  simpa using ht

/-- The stable-cut pair formed by the positive and negative classes at one
assignment level. -/
noncomputable def levelStableCutPair (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v) (i : Fin k) :
    StableCutPair H where
  S := positiveFinLevelClass (k := k) a b i
  T := negativeFinLevelClass (k := k) a b i
  disjoint_ST :=
    disjoint_positiveFinLevelClass_negativeFinLevelClass (k := k) a b i
  stable_S := stable_positiveFinLevelClass H hcover i
  cut := by
    intro u v hu hv huv p hp hhead hlast
    exact finLevelClasses_cut (i := i) H hcover hu hv huv p hp hhead hlast

/-- A path partition with suitable non-arc jump charges, together with a
bounded tight assignment cover, yields an acyclic certificate for that same
partition. -/
theorem exists_acyclicCertificate_of_jumpCharges
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} (hk : 0 < k)
    (P : PathPartition H) (a b : V → ℤ)
    (ha : ∀ v, 0 ≤ a v ∧ a v ≤ (k : ℤ))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ (k : ℤ))
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v)
    (htight : ∀ v, a v + b (σ v) = splitWeight H k v (σ v))
    (hcharge : ∀ p ∈ P.paths, ∃ z ∈ p,
      ¬ H.arc z (σ z) ∧ (1 < p.length → z ≠ σ z)) :
    ∃ A : AcyclicCertificate H k, A.partition = P := by
  refine ⟨{
    partition := P
    pairs := fun i => levelStableCutPair H hcover i
    disjoint_S := ?_
    norm_le_sum := ?_
  }, rfl⟩
  · intro i j hij
    change Disjoint (positiveFinLevelClass (k := k) a b i)
      (positiveFinLevelClass (k := k) a b j)
    exact disjoint_positiveFinLevelClass H hcover hij
  · calc
      (P.norm k : ℤ) ≤ ∑ v, (((k : ℤ) - b v) - a v) :=
        PathPartition.norm_le_sum_levelDifferences_of_jumpCharges
          H σ hk P a b htight hcharge
      _ = ∑ i : Fin k,
          (((positiveFinLevelClass (k := k) a b i).card : ℤ) -
            ((negativeFinLevelClass (k := k) a b i).card : ℤ)) :=
        (sum_fin_levelClass_cards_eq_sum_levelDifferences a b ha hb).symm
      _ = ∑ i : Fin k,
          (((levelStableCutPair H hcover i).S.card : ℤ) -
            ((levelStableCutPair H hcover i).T.card : ℤ)) := rfl

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

/-- A path partition is jump-charged for a permutation when every path has a
vertex whose successor jump is not an arc; on a nonsingleton path this vertex
can moreover be chosen not to be a fixed point. -/
def JumpChargedPartition (H : Digraph V) (σ : Equiv.Perm V)
    (P : PathPartition H) : Prop :=
  ∀ p ∈ P.paths, ∃ z ∈ p,
    ¬ H.arc z (σ z) ∧ (1 < p.length → z ≠ σ z)

/-- Every permutation has a path partition whose paths can be paid for by
non-arc successor jumps. -/
def JumpChargedPartitionExists (H : Digraph V) : Prop :=
  ∀ σ : Equiv.Perm V, ∃ P : PathPartition H, JumpChargedPartition H σ P

section FiniteVertices

variable [Fintype V] [DecidableEq V]

/-- Once jump-charged partitions are available on the retained forest, the
checked assignment, certificate, and forest-thinning arguments provide the
desired partition and coloring witnesses. -/
theorem NormalForest.exists_witness_of_jumpChargedPartition
    {D : Digraph V} (F : NormalForest D) {k : ℕ} (hk : 0 < k)
    (hcharges : JumpChargedPartitionExists F.kept) :
    ∃ P : PathPartition D, ∃ C : PartialColoring D k, P.norm k ≤ C.size := by
  classical
  obtain ⟨σ, a, b, ha, hb, hcover, htight⟩ :=
    exists_tight_split_assignment F.kept hk
  obtain ⟨P, hP⟩ := hcharges σ
  obtain ⟨A, _⟩ := exists_acyclicCertificate_of_jumpCharges
    F.kept σ hk P a b ha hb hcover htight hP
  exact F.exists_witness_of_acyclicCertificate A

end FiniteVertices

/-- The entire conjecture is reduced to constructing jump-charged partitions
on normal-forest subgraphs. Both independent existence branches are discharged
here by their checked theorems. -/
theorem linialBerge_of_jumpChargedPartitions
    (hcharges : ∀ {W : Type u} [Fintype W] [DecidableEq W]
      {D : Digraph W} (F : NormalForest D),
      JumpChargedPartitionExists F.kept) :
    FullConjecture.{u} := by
  intro W _ _ D k hk
  rcases dfsNormalForest D with ⟨F⟩
  exact F.exists_witness_of_jumpChargedPartition hk (hcharges F)

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- Every nonempty list has a last entry. -/
lemma exists_getLast_of_ne_nil :
    ∀ {p : List V}, p ≠ [] → ∃ z : V, p.getLast? = some z := by
  intro p
  induction p with
  | nil =>
      intro hp
      exact (hp rfl).elim
  | cons a t ih =>
      intro _
      cases t with
      | nil =>
          exact ⟨a, rfl⟩
      | cons b t =>
          rcases ih (by simp) with ⟨z, hz⟩
          exact ⟨z, hz⟩

/-- A specified last entry of a nonempty list belongs to the list. -/
lemma mem_of_getLast_eq_some {p : List V} {z : V}
    (hp : p ≠ []) (hlast : p.getLast? = some z) : z ∈ p := by
  rcases exists_append_singleton_of_getLast p z hp hlast with ⟨front, hfront⟩
  rw [hfront]
  simp

/-- The last arc of a chain ending in the displayed pair. -/
lemma step_of_isChain_append_pair {R : V → V → Prop} :
    ∀ (l : List V) {w z : V},
      List.IsChain R (l ++ [w, z]) → R w z := by
  intro l
  induction l with
  | nil =>
      intro w z hchain
      change List.IsChain R [w, z] at hchain
      cases hchain with
      | cons_cons hwz _ => exact hwz
  | cons a l ih =>
      intro w z hchain
      cases l with
      | nil =>
          change List.IsChain R [a, w, z] at hchain
          cases hchain with
          | cons_cons _ htail =>
              cases htail with
              | cons_cons hwz _ => exact hwz
      | cons b l =>
          change List.IsChain R (a :: b :: (l ++ [w, z])) at hchain
          cases hchain with
          | cons_cons _ htail =>
              exact ih htail

/-- A processed successor step: its source has been processed, its target is
the permutation successor, and the step is an arc of `H`. -/
def sigmaStep (H : Digraph V) (σ : Equiv.Perm V) (s : Finset V)
    (u v : V) : Prop :=
  u ∈ s ∧ v = σ u ∧ H.arc u v

/-- A path partition compatible with the processed successor steps. Every
path follows those steps, and its last vertex has no processed outgoing
successor arc. -/
def SigmaPartitionSpec (H : Digraph V) (σ : Equiv.Perm V)
    (s : Finset V) (P : PathPartition H) : Prop :=
  (∀ p ∈ P.paths, List.IsChain (sigmaStep H σ s) p) ∧
    (∀ p ∈ P.paths, ∀ {z : V}, p.getLast? = some z →
      ¬ sigmaStep H σ s z (σ z))

/-- The terminal vertex of a nonsingleton successor-arc path is not fixed by
the permutation. Otherwise its predecessor would also be that same vertex,
forcing a loop. -/
lemma getLast_ne_sigma_of_isChain_of_length
    (H : Digraph V) (σ : Equiv.Perm V) (s : Finset V)
    {p : List V} {z : V}
    (hchain : List.IsChain (sigmaStep H σ s) p)
    (hlen : 1 < p.length) (hlast : p.getLast? = some z) :
    z ≠ σ z := by
  intro hz
  have hp : p ≠ [] := by
    intro hp
    subst p
    simp at hlen
  rcases exists_append_singleton_of_getLast p z hp hlast with
    ⟨front, hfront⟩
  have hfne : front ≠ [] := by
    intro hf
    subst front
    have hp' : p = [z] := by simpa using hfront
    simp [hp'] at hlen
  rcases exists_getLast_of_ne_nil hfne with ⟨w, hwlast⟩
  rcases exists_append_singleton_of_getLast front w hfne hwlast with
    ⟨front', hfront'⟩
  rw [hfront, hfront'] at hchain
  have hchain' : List.IsChain (sigmaStep H σ s) (front' ++ [w, z]) := by
    simpa [List.append_assoc] using hchain
  have hstep : sigmaStep H σ s w z :=
    step_of_isChain_append_pair front' hchain'
  have hσ : σ w = σ z := hstep.2.1.symm.trans hz
  have hwz : w = z := σ.injective hσ
  subst w
  exact H.loopless z hstep.2.2

/-- Once all vertices have been processed, the terminal vertex of every path
is precisely the required non-arc jump charge. -/
theorem jumpChargedPartition_of_sigmaPartitionSpec
    (H : Digraph V) (σ : Equiv.Perm V) {P : PathPartition H}
    (hP : SigmaPartitionSpec H σ Finset.univ P) :
    JumpChargedPartition H σ P := by
  intro p hp
  have hpPath := P.path_spec p hp
  rcases exists_getLast_of_ne_nil hpPath.1 with ⟨z, hzlast⟩
  have hzmem : z ∈ p := mem_of_getLast_eq_some hpPath.1 hzlast
  have hzstep : ¬ sigmaStep H σ Finset.univ z (σ z) :=
    hP.2 p hp hzlast
  have hzarc : ¬ H.arc z (σ z) := by
    intro harc
    exact hzstep ⟨Finset.mem_univ z, rfl, harc⟩
  refine ⟨z, hzmem, hzarc, ?_⟩
  intro hlen
  exact getLast_ne_sigma_of_isChain_of_length
    H σ Finset.univ (hP.1 p hp) hlen hzlast

/-- The empty set of processed vertices is realized by singleton paths. -/
lemma sigmaPartitionSpec_empty (H : Digraph V) (σ : Equiv.Perm V) :
    SigmaPartitionSpec H σ ∅ (singletonPartition H) := by
  classical
  constructor
  · intro p hp
    change p ∈ Finset.univ.image (fun v : V => [v]) at hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    simp
  · intro p hp z _ hstep
    have hzmem : z ∈ (∅ : Finset V) := hstep.1
    simp at hzmem

/-- Processing a vertex whose successor is not an arc requires no change to
the compatible path partition. -/
lemma SigmaPartitionSpec.insert_of_not_arc
    {H : Digraph V} {σ : Equiv.Perm V} {s : Finset V}
    {P : PathPartition H} (hP : SigmaPartitionSpec H σ s P)
    {z : V} (hz : ¬ H.arc z (σ z)) :
    SigmaPartitionSpec H σ (insert z s) P := by
  classical
  constructor
  · intro p hp
    refine List.IsChain.imp ?_ (hP.1 p hp)
    intro u v huv
    exact ⟨Finset.mem_insert_of_mem huv.1, huv.2.1, huv.2.2⟩
  · intro p hp w hw hstep
    rcases Finset.mem_insert.mp hstep.1 with hwz | hws
    · subst w
      exact hz hstep.2.2
    · exact hP.2 p hp hw ⟨hws, hstep.2.1, hstep.2.2⟩

/-- The sole remaining incremental obligation: processing a new vertex whose
successor step is an arc must preserve a compatible path partition. -/
def SigmaPartitionArcExtension (H : Digraph V) : Prop :=
  ∀ (σ : Equiv.Perm V) (s : Finset V) (P : PathPartition H),
    SigmaPartitionSpec H σ s P →
      ∀ z : V, z ∉ s → H.arc z (σ z) →
        ∃ Q : PathPartition H, SigmaPartitionSpec H σ (insert z s) Q

/-- Compatible partitions exist for every processed set if arc steps can be
inserted. Non-arc steps leave the partition unchanged. -/
lemma exists_sigmaPartitionSpec_of_arcExtension
    (H : Digraph V) (σ : Equiv.Perm V)
    (hext : SigmaPartitionArcExtension H) :
    ∀ s : Finset V, ∃ P : PathPartition H, SigmaPartitionSpec H σ s P := by
  classical
  intro s
  refine Finset.induction_on s ?_ ?_
  · exact ⟨singletonPartition H, sigmaPartitionSpec_empty H σ⟩
  · intro z s hz ih
    rcases ih with ⟨P, hP⟩
    by_cases harc : H.arc z (σ z)
    · exact hext σ s P hP z hz harc
    · exact ⟨P, hP.insert_of_not_arc harc⟩

/-- Jump-charged partitions reduce to the one-vertex arc-extension operation. -/
theorem jumpChargedPartitionExists_of_arcExtension
    (H : Digraph V) (hext : SigmaPartitionArcExtension H) :
    JumpChargedPartitionExists H := by
  classical
  intro σ
  rcases exists_sigmaPartitionSpec_of_arcExtension H σ hext Finset.univ with
    ⟨P, hP⟩
  exact ⟨P, jumpChargedPartition_of_sigmaPartitionSpec H σ hP⟩

/-- Any nonterminal member of a successor-step chain has its permutation
successor as the next entry of the chain. -/
lemma sigmaStep_of_mem_of_getLast_ne
    (H : Digraph V) (σ : Equiv.Perm V) (s : Finset V) :
    ∀ (p : List V), List.IsChain (sigmaStep H σ s) p →
      ∀ {z : V}, z ∈ p → p.getLast? ≠ some z →
        sigmaStep H σ s z (σ z) := by
  intro p
  induction p with
  | nil =>
      intro _ z hz _
      simp at hz
  | cons a t ih =>
      intro hchain z hz hlast
      cases t with
      | nil =>
          have hza : z = a := by simpa using hz
          subst z
          simp at hlast
      | cons b t =>
          have hsplit : sigmaStep H σ s a b ∧
              List.IsChain (sigmaStep H σ s) (b :: t) := by
            cases hchain with
            | cons_cons hab htail => exact ⟨hab, htail⟩
          rcases hsplit with ⟨hab, htail⟩
          rcases List.mem_cons.mp hz with hza | hzt
          · subst z
            rcases hab with ⟨has, hba, haarc⟩
            refine ⟨has, rfl, ?_⟩
            rw [← hba]
            exact haarc
          · exact ih htail hzt (by simpa using hlast)

/-- Any noninitial member of a successor-step chain has a predecessor in the
chain, together with the corresponding processed step. -/
lemma exists_sigmaStep_of_mem_of_head_ne
    (H : Digraph V) (σ : Equiv.Perm V) (s : Finset V) :
    ∀ (p : List V), List.IsChain (sigmaStep H σ s) p →
      ∀ {z : V}, z ∈ p → p.head? ≠ some z →
        ∃ w : V, sigmaStep H σ s w z := by
  intro p
  induction p with
  | nil =>
      intro _ z hz _
      simp at hz
  | cons a t ih =>
      intro hchain z hz hhead
      cases t with
      | nil =>
          have hza : z = a := by simpa using hz
          subst z
          simp at hhead
      | cons b t =>
          have hsplit : sigmaStep H σ s a b ∧
              List.IsChain (sigmaStep H σ s) (b :: t) := by
            cases hchain with
            | cons_cons hab htail => exact ⟨hab, htail⟩
          rcases hsplit with ⟨hab, htail⟩
          rcases List.mem_cons.mp hz with hza | hzt
          · subst z
            simp at hhead
          · by_cases hzb : z = b
            · subst z
              exact ⟨a, hab⟩
            · apply ih htail hzt
              intro hh
              have hbz : b = z := by simpa using hh
              exact hzb hbz.symm

/-- An unprocessed vertex occurring in a compatible path is its last vertex:
otherwise the chain would contain a processed outgoing step from it. -/
lemma getLast_eq_some_of_mem_of_not_mem
    {H : Digraph V} {σ : Equiv.Perm V} {s : Finset V}
    {p : List V} (hchain : List.IsChain (sigmaStep H σ s) p)
    {z : V} (hzmem : z ∈ p) (hzs : z ∉ s) :
    p.getLast? = some z := by
  by_contra hlast
  exact hzs (sigmaStep_of_mem_of_getLast_ne
    H σ s p hchain hzmem hlast).1

/-- If `z` is unprocessed, the permutation successor of `z` must be the first
vertex of any compatible path containing it. A predecessor would otherwise be
a processed vertex with the same permutation image, forcing it to equal `z`. -/
lemma head_eq_some_sigma_of_mem_of_not_mem
    {H : Digraph V} {σ : Equiv.Perm V} {s : Finset V}
    {p : List V} (hchain : List.IsChain (sigmaStep H σ s) p)
    {z : V} (hzmem : σ z ∈ p) (hzs : z ∉ s) :
    p.head? = some (σ z) := by
  by_contra hhead
  rcases exists_sigmaStep_of_mem_of_head_ne
      H σ s p hchain hzmem hhead with ⟨w, hw⟩
  have hzw : z = w := σ.injective hw.2.1
  apply hzs
  rw [hzw]
  exact hw.1

/-- For an unprocessed vertex `z`, a compatible partition supplies a path
ending at `z` and a path beginning at `σ z`. These are the two paths that an
arc insertion must concatenate. -/
theorem SigmaPartitionSpec.exists_ending_and_starting_paths
    {H : Digraph V} {σ : Equiv.Perm V} {s : Finset V}
    {P : PathPartition H} (hP : SigmaPartitionSpec H σ s P)
    {z : V} (hz : z ∉ s) :
    ∃ p q : List V,
      p ∈ P.paths ∧ q ∈ P.paths ∧ z ∈ p ∧ σ z ∈ q ∧
        p.getLast? = some z ∧ q.head? = some (σ z) := by
  rcases P.cover z with ⟨p, hp, _⟩
  rcases P.cover (σ z) with ⟨q, hq, _⟩
  refine ⟨p, q, hp.1, hq.1, hp.2, hq.2, ?_, ?_⟩
  · exact getLast_eq_some_of_mem_of_not_mem
      (hP.1 p hp.1) hp.2 hz
  · exact head_eq_some_sigma_of_mem_of_not_mem
      (hP.1 q hq.1) hq.2 hz

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- Along a directed chain whose arcs strictly decrease rank, the rank at the
last vertex is strictly below the rank at the head whenever these vertices
differ. The distinction hypothesis excludes the singleton-chain case. -/
lemma rank_getLast_lt_rank_head_of_isChain
    {H : Digraph V} {rank : V → ℕ}
    (hdecreases : ∀ {u v : V}, H.arc u v → rank v < rank u) :
    ∀ (p : List V) {u v : V}, List.IsChain H.arc p →
      p.head? = some u → p.getLast? = some v → u ≠ v →
      rank v < rank u := by
  intro p
  induction p with
  | nil =>
      intro u v _ hhead _ _
      simp at hhead
  | cons a t ih =>
      intro u v hchain hhead hlast huv
      have hau : a = u := by
        simpa using hhead
      subst u
      cases t with
      | nil =>
          have hav : a = v := by
            simpa using hlast
          subst v
          exact (huv rfl).elim
      | cons b t =>
          have hsplit : H.arc a b ∧ List.IsChain H.arc (b :: t) := by
            cases hchain with
            | cons_cons hab htail => exact ⟨hab, htail⟩
          rcases hsplit with ⟨hab, htail⟩
          have hlast' : (b :: t).getLast? = some v := by
            simpa using hlast
          by_cases hbv : b = v
          · subst v
            exact hdecreases hab
          · have hvb : rank v < rank b :=
              ih (u := b) (v := v) htail rfl hlast' hbv
            exact Nat.lt_trans hvb (hdecreases hab)

/-- Geometry for inserting the arc `z → σ z`. The two paths supplied by the
compatible partition are distinct: otherwise, together with the new arc, they
would form a directed cycle and force a strict rank inequality to contradict
itself. Their endpoint descriptions are also expanded into the exact lists
that will be concatenated in the arc-extension construction. -/
theorem SigmaPartitionSpec.exists_arc_join_geometry
    {H : Digraph V} {rank : V → ℕ}
    (hdecreases : ∀ {u v : V}, H.arc u v → rank v < rank u)
    {σ : Equiv.Perm V} {s : Finset V} {P : PathPartition H}
    (hP : SigmaPartitionSpec H σ s P)
    {z : V} (hz : z ∉ s) (harc : H.arc z (σ z)) :
    ∃ (p q front back : List V),
      p ∈ P.paths ∧ q ∈ P.paths ∧ p ≠ q ∧
      p = front ++ [z] ∧ q = σ z :: back ∧
      p.getLast? = some z ∧ q.head? = some (σ z) := by
  rcases hP.exists_ending_and_starting_paths hz with
    ⟨p, q, hp, hq, _, _, hplast, hqhead⟩
  have hpq : p ≠ q := by
    intro hpq
    subst q
    have hne : σ z ≠ z := by
      intro hfixed
      have hloop : H.arc z z := by
        simpa only [hfixed] using harc
      exact H.loopless z hloop
    have hforward : rank z < rank (σ z) :=
      rank_getLast_lt_rank_head_of_isChain
        (H := H) (rank := rank) hdecreases p
        (P.path_spec p hp).2.2 hqhead hplast hne
    have hbackward : rank (σ z) < rank z := hdecreases harc
    omega
  have hpne : p ≠ [] := (P.path_spec p hp).1
  rcases exists_append_singleton_of_getLast p z hpne hplast with
    ⟨front, hfront⟩
  have hqform : ∃ back : List V, q = σ z :: back := by
    cases q with
    | nil =>
        simp at hqhead
    | cons w back =>
        have hw : w = σ z := by
          simpa using hqhead
        subst w
        exact ⟨back, rfl⟩
  rcases hqform with ⟨back, hback⟩
  exact ⟨p, q, front, back, hp, hq, hpq, hfront, hback, hplast, hqhead⟩

end FiniteVertices

end LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]



/-- Two paths of a path partition containing a common vertex coincide. -/
lemma PathPartition.eq_of_mem_of_mem {D : Digraph V}
    (P : PathPartition D) {p q : List V}
    (hp : p ∈ P.paths) (hq : q ∈ P.paths) {v : V}
    (hvp : v ∈ p) (hvq : v ∈ q) : p = q := by
  rcases P.cover v with ⟨r, hr, hunique⟩
  exact (hunique p ⟨hp, hvp⟩).trans (hunique q ⟨hq, hvq⟩).symm

/-- Appending a nonempty list on the right does not change the last entry. -/
lemma getLast_append_right :
    ∀ {p q : List V}, q ≠ [] →
      (p ++ q).getLast? = q.getLast? := by
  intro p
  induction p with
  | nil =>
      intro q _
      rfl
  | cons a t ih =>
      intro q hq
      cases q with
      | nil =>
          exact (hq rfl).elim
      | cons b back =>
          cases t with
          | nil =>
              rfl
          | cons c t =>
              simpa using (ih (q := b :: back) (by simp))

/-- Two chains concatenate when the last entry of the first is related to the
head of the second. -/
lemma isChain_append_of_getLast_head {R : V → V → Prop} :
    ∀ (p q : List V) {u v : V},
      List.IsChain R p → List.IsChain R q →
      p.getLast? = some u → q.head? = some v → R u v →
      List.IsChain R (p ++ q) := by
  intro p
  induction p with
  | nil =>
      intro q u v _ _ hlast _ _
      simp at hlast
  | cons a t ih =>
      intro q u v hp hq hlast hhead huv
      cases t with
      | nil =>
          have hau : a = u := by simpa using hlast
          subst u
          cases q with
          | nil =>
              simp at hhead
          | cons b back =>
              have hbv : b = v := by simpa using hhead
              subst v
              simpa using (List.IsChain.cons_cons huv hq)
      | cons c t =>
          cases hp with
          | cons_cons hac htail =>
              have hlast' : (c :: t).getLast? = some u := by
                simpa using hlast
              have htail' : List.IsChain R ((c :: t) ++ q) :=
                ih q htail hq hlast' hhead huv
              simpa using (List.IsChain.cons_cons hac htail')

/-- The paths obtained by replacing two selected paths with their
concatenation. -/
noncomputable def PathPartition.joinPaths {D : Digraph V}
    (P : PathPartition D) (p q : List V) : Finset (List V) :=
  insert (p ++ q) ((P.paths.erase p).erase q)

lemma PathPartition.mem_joinPaths {D : Digraph V}
    (P : PathPartition D) (p q : List V) {r : List V} :
    r ∈ P.joinPaths p q ↔
      r = p ++ q ∨ (r ∈ P.paths ∧ r ≠ p ∧ r ≠ q) := by
  classical
  simp only [joinPaths, Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro h
    rcases h with h | ⟨hrq, hrp, hrP⟩
    · exact Or.inl h
    · exact Or.inr ⟨hrP, hrp, hrq⟩
  · intro h
    rcases h with h | ⟨hrP, hrp, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨hrq, hrp, hrP⟩

/-- Concatenating the paths ending and beginning at the endpoints of an arc
produces another path partition. -/
theorem PathPartition.exists_join {D : Digraph V}
    (P : PathPartition D) {p q : List V}
    (hp : p ∈ P.paths) (hq : q ∈ P.paths) (hpq : p ≠ q)
    {z w : V} (hplast : p.getLast? = some z)
    (hqhead : q.head? = some w) (hzw : D.arc z w) :
    ∃ Q : PathPartition D, Q.paths = P.joinPaths p q := by
  classical
  have hpPath := P.path_spec p hp
  have hqPath := P.path_spec q hq
  have hjoined : IsPath D (p ++ q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      cases p with
      | nil =>
          exact hpPath.1 rfl
      | cons a t =>
          simp at hnil
    · rw [List.nodup_append]
      refine ⟨hpPath.2.1, hqPath.2.1, ?_⟩
      intro v hvp w hwq hvw
      subst w
      exact hpq (P.eq_of_mem_of_mem hp hq hvp hwq)
    · exact isChain_append_of_getLast_head p q
        hpPath.2.2 hqPath.2.2 hplast hqhead hzw
  let Q : PathPartition D :=
    { paths := P.joinPaths p q
      path_spec := by
        intro r hr
        rcases (P.mem_joinPaths p q).mp hr with hrr | ⟨hrP, _, _⟩
        · rw [hrr]
          exact hjoined
        · exact P.path_spec r hrP
      cover := by
        intro v
        rcases P.cover v with ⟨t, ⟨htP, hvt⟩, htuniq⟩
        by_cases hvp : v ∈ p
        · refine ⟨p ++ q, ?_, ?_⟩
          · exact ⟨(P.mem_joinPaths p q).mpr (Or.inl rfl),
              List.mem_append.mpr (Or.inl hvp)⟩
          · intro r hr
            rcases (P.mem_joinPaths p q).mp hr.1 with hrr |
              ⟨hrP, hrp, hrq⟩
            · exact hrr
            · exfalso
              apply hrp
              calc
                r = t := htuniq r ⟨hrP, hr.2⟩
                _ = p := (htuniq p ⟨hp, hvp⟩).symm
        · by_cases hvq : v ∈ q
          · refine ⟨p ++ q, ?_, ?_⟩
            · exact ⟨(P.mem_joinPaths p q).mpr (Or.inl rfl),
                List.mem_append.mpr (Or.inr hvq)⟩
            · intro r hr
              rcases (P.mem_joinPaths p q).mp hr.1 with hrr |
                ⟨hrP, hrp, hrq⟩
              · exact hrr
              · exfalso
                apply hrq
                calc
                  r = t := htuniq r ⟨hrP, hr.2⟩
                  _ = q := (htuniq q ⟨hq, hvq⟩).symm
          · have htp : t ≠ p := by
              intro htp
              apply hvp
              rw [← htp]
              exact hvt
            have htq : t ≠ q := by
              intro htq
              apply hvq
              rw [← htq]
              exact hvt
            refine ⟨t, ?_, ?_⟩
            · exact ⟨(P.mem_joinPaths p q).mpr
                (Or.inr ⟨htP, htp, htq⟩), hvt⟩
            · intro r hr
              rcases (P.mem_joinPaths p q).mp hr.1 with hrr |
                ⟨hrP, _, _⟩
              · exfalso
                have hvr : v ∈ p ++ q := by
                  rw [← hrr]
                  exact hr.2
                rcases List.mem_append.mp hvr with hvp' | hvq'
                · exact hvp hvp'
                · exact hvq hvq'
              · exact htuniq r ⟨hrP, hr.2⟩ }
  exact ⟨Q, rfl⟩

/-- On a digraph whose arcs strictly decrease rank, every new processed arc
step can be inserted by concatenating its two compatible paths. -/
theorem SigmaPartitionSpec.arcExtension_of_rank
    {H : Digraph V} {rank : V → ℕ}
    (hdecreases : ∀ {u v : V}, H.arc u v → rank v < rank u) :
    SigmaPartitionArcExtension H := by
  classical
  intro σ s P hP z hz harc
  rcases SigmaPartitionSpec.exists_arc_join_geometry
      hdecreases hP hz harc with
    ⟨p, q, _front, _back, hp, hq, hpq, _hfront, _hback,
      hplast, hqhead⟩
  rcases P.exists_join hp hq hpq hplast hqhead harc with ⟨Q, hQpaths⟩
  have hQmem : ∀ {r : List V}, r ∈ Q.paths →
      r = p ++ q ∨ (r ∈ P.paths ∧ r ≠ p ∧ r ≠ q) := by
    intro r hr
    rw [hQpaths] at hr
    exact (P.mem_joinPaths p q).mp hr
  have hweak : ∀ {r : List V},
      List.IsChain (sigmaStep H σ s) r →
        List.IsChain (sigmaStep H σ (insert z s)) r := by
    intro r hr
    refine List.IsChain.imp ?_ hr
    intro u v huv
    exact ⟨Finset.mem_insert_of_mem huv.1, huv.2.1, huv.2.2⟩
  refine ⟨Q, ?_⟩
  constructor
  · intro r hrQ
    rcases hQmem hrQ with hrr | ⟨hrP, _, _⟩
    · rw [hrr]
      exact isChain_append_of_getLast_head p q
        (hweak (hP.1 p hp)) (hweak (hP.1 q hq)) hplast hqhead
        ⟨Finset.mem_insert_self z s, rfl, harc⟩
    · exact hweak (hP.1 r hrP)
  · intro r hrQ w hwlast hstep
    rcases hQmem hrQ with hrr | ⟨hrP, hrp, hrq⟩
    · rw [hrr] at hwlast
      have hqne : q ≠ [] := (P.path_spec q hq).1
      rw [getLast_append_right hqne] at hwlast
      rcases Finset.mem_insert.mp hstep.1 with hwz | hws
      · subst w
        have hzq : z ∈ q := mem_of_getLast_eq_some hqne hwlast
        have hzp : z ∈ p :=
          mem_of_getLast_eq_some (P.path_spec p hp).1 hplast
        exact hpq (P.eq_of_mem_of_mem hp hq hzp hzq)
      · exact hP.2 q hq hwlast ⟨hws, hstep.2.1, hstep.2.2⟩
    · rcases Finset.mem_insert.mp hstep.1 with hwz | hws
      · subst w
        have hzr : z ∈ r :=
          mem_of_getLast_eq_some (P.path_spec r hrP).1 hwlast
        have hzp : z ∈ p :=
          mem_of_getLast_eq_some (P.path_spec p hp).1 hplast
        exact hrp (P.eq_of_mem_of_mem hrP hp hzr hzp)
      · exact hP.2 r hrP hwlast ⟨hws, hstep.2.1, hstep.2.2⟩

/-- Every normal forest admits jump-charged path partitions for every
permutation. -/
theorem NormalForest.jumpChargedPartitionExists {D : Digraph V}
    (F : NormalForest D) : JumpChargedPartitionExists F.kept := by
  apply jumpChargedPartitionExists_of_arcExtension
  exact SigmaPartitionSpec.arcExtension_of_rank F.arc_decreases

end FiniteVertices

/-- The Linial–Berge path-partition duality conjecture. -/
theorem linialBerge : FullConjecture.{u} := by
  apply linialBerge_of_jumpChargedPartitions
  intro W _ _ D F
  exact F.jumpChargedPartitionExists

end LinialBerge

open OMA.S_opg_linial_berge_path_partition_duality

/-- Reindex the vertices of one directed path by a nonempty finite ordinal. -/
theorem toIndexedPath {V : Type} (D : Digraph V) (q : List V)
    (hq : q ≠ [] ∧ q.Nodup ∧ q.IsChain D.Adj) :
    ∃ (l : ℕ) (p : Fin (l + 1) → V), l + 1 = q.length ∧
      IsDirectedPath D p ∧ ∀ v, v ∈ q ↔ ∃ i, p i = v := by
  cases q with
  | nil => exact (hq.1 rfl).elim
  | cons a t =>
    refine ⟨t.length, (a :: t).get, rfl,
      ⟨List.nodup_iff_injective_get.mp hq.2.1, ?_⟩, fun _ => List.mem_iff_get⟩
    intro i
    exact List.isChain_iff_getElem.mp hq.2.2 i.val (Nat.succ_lt_succ i.isLt)

theorem OMA.solution : type_of% @OMA.S_opg_linial_berge_path_partition_duality.main := by
  classical
  intro V inst D hD k hk
  let G : LinialBerge.Digraph V := ⟨D.Adj, hD⟩
  obtain ⟨P,C,hPC⟩ := LinialBerge.linialBerge G k hk
  let e := P.paths.equivFin.symm
  have hpaths := fun j => toIndexedPath D (e j).val (P.path_spec _ (e j).property)
  choose len p hlen hp hm using hpaths
  refine ⟨P.paths.card, len, p, hp, ?_, ?_⟩
  · intro v
    obtain ⟨q,⟨hq,hv⟩,uniq⟩ := P.cover v
    let j := e.symm ⟨q,hq⟩
    have ej : (e j).val = q := congrArg Subtype.val (e.apply_symm_apply ⟨q,hq⟩)
    obtain ⟨i,hi⟩ := (hm j v).mp (ej.symm ▸ hv)
    refine ⟨⟨j,i⟩,hi,?_⟩
    rintro ⟨l,m⟩ he
    have hl : l = j := e.injective (Subtype.ext
      ((uniq _ ⟨(e l).property,(hm l v).mpr ⟨m,he⟩⟩).trans ej.symm))
    subst l
    have hmi := (hp j).1 (show p j m = p j i from he.trans hi.symm)
    rw [hmi]
  · let c : V → Fin k := fun v => if h : v ∈ C.vertices then C.classOf ⟨v,h⟩ else ⟨0,hk⟩
    refine ⟨C.vertices,c,?_,?_⟩
    · intro u hu v hv huv
      simp only [c, dif_pos hu, dif_pos hv]
      exact C.classOf_ne_of_arc huv
    · rw [C.card_vertices]
      refine le_trans (le_of_eq ?_) hPC
      calc
        _ = ∑ j, min k (e j).val.length := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hlen, min_comm]
        _ = ∑ q : P.paths, min k q.val.length :=
          Equiv.sum_comp e (fun q => min k q.val.length)
        _ = P.norm k := Finset.sum_coe_sort P.paths (fun q => min k q.length)
