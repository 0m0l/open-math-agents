import OMAStatements.S_mo_498158

/-!
Both geometric realizations are star-convex at vertex 6. For the
combinatorial checks, the tetrahedra have explicit paths to a common
root, while a clique on five vertices occurs only in the first complex.

The faces are numbered lexicographically in each degree. For the
resulting integer Laplacians, the matrices below certify an intertwiner
and its scaled inverse. Passing to the rationals gives a similarity and
therefore the same characteristic polynomial.
-/

namespace OMA.S_mo_498158

private noncomputable def apex : Vertex → ℝ := Pi.single 6 1

private theorem apex_nonneg (v : Vertex) : 0 ≤ apex v := by
  by_cases hv : v = 6
  · simp [apex, hv]
  · simp [apex, Pi.single_eq_of_ne hv]

private theorem apex_sum : ∑ v, apex v = 1 := by
  simp [apex]

private theorem apex_mem (edges : Finset (Finset Vertex)) (hne : edges.Nonempty) :
    apex ∈ realization (joinEdge edges) := by
  classical
  obtain ⟨e, he⟩ := hne
  refine ⟨apex_nonneg, apex_sum, ⟨e, he, ?_⟩⟩
  intro v hv
  have hne := (Finset.mem_filter.mp hv).2
  have hv6 : v = 6 := by
    by_contra hc
    apply hne
    simp [apex, Pi.single_eq_of_ne hc]
  simp [hv6]

private theorem realization_starConvex (edges : Finset (Finset Vertex)) :
    StarConvex ℝ apex (realization (joinEdge edges)) := by
  classical
  rintro y ⟨hy_nonneg, hy_sum, e, he, hys⟩ a b ha hb hab
  refine ⟨?_, ?_, ⟨e, he, ?_⟩⟩
  · intro v
    change 0 ≤ a * apex v + b * y v
    exact add_nonneg (mul_nonneg ha (apex_nonneg _)) (mul_nonneg hb (hy_nonneg _))
  · change ∑ v, (a * apex v + b * y v) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, apex_sum, hy_sum,
      mul_one, mul_one, hab]
  · intro v hv
    by_cases hv6 : v = 6
    · simp [hv6]
    · apply hys
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hv0
      have hn := (Finset.mem_filter.mp hv).2
      apply hn
      change a * apex v + b * y v = 0
      simp [apex, Pi.single_eq_of_ne hv6, hv0]

theorem simplyConnected_joinEdge (edges : Finset (Finset Vertex)) (hne : edges.Nonempty) :
    SimplyConnectedSpace ↥(realization (joinEdge edges)) := by
  have := (realization_starConvex edges).contractibleSpace ⟨apex, apex_mem edges hne⟩
  infer_instance

end OMA.S_mo_498158

namespace OMA.S_mo_498158

def graph (second : Bool) : Finset (Finset Vertex) :=
  if second then edgesB else edgesA

instance (edges : Finset (Finset Vertex)) (s : Finset Vertex) :
    Decidable (joinEdge edges s) := by
  unfold joinEdge
  infer_instance

def faceCount : ℕ → ℕ
  | 0 => 8
  | 1 => 20
  | 2 => 20
  | 3 => 7
  | _ + 4 => 0

def faceAt (second : Bool) : (k : ℕ) → Fin (faceCount k) → Finset Vertex
  | 0 => ![{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}]
  | 1 => if second then
      ![{0, 2}, {0, 4}, {0, 5}, {0, 6}, {0, 7}, {1, 2}, {1, 4}, {1, 5}, {1, 6}, {1, 7}, {2, 3}, {2, 6}, {2, 7}, {3, 6}, {3, 7}, {4, 6}, {4, 7}, {5, 6}, {5, 7}, {6, 7}]
    else
      ![{0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {0, 7}, {1, 4}, {1, 5}, {1, 6}, {1, 7}, {2, 3}, {2, 6}, {2, 7}, {3, 6}, {3, 7}, {4, 6}, {4, 7}, {5, 6}, {5, 7}, {6, 7}]
  | 2 => if second then
      ![{0, 2, 6}, {0, 2, 7}, {0, 4, 6}, {0, 4, 7}, {0, 5, 6}, {0, 5, 7}, {0, 6, 7}, {1, 2, 6}, {1, 2, 7}, {1, 4, 6}, {1, 4, 7}, {1, 5, 6}, {1, 5, 7}, {1, 6, 7}, {2, 3, 6}, {2, 3, 7}, {2, 6, 7}, {3, 6, 7}, {4, 6, 7}, {5, 6, 7}]
    else
      ![{0, 2, 6}, {0, 2, 7}, {0, 3, 6}, {0, 3, 7}, {0, 4, 6}, {0, 4, 7}, {0, 5, 6}, {0, 5, 7}, {0, 6, 7}, {1, 4, 6}, {1, 4, 7}, {1, 5, 6}, {1, 5, 7}, {1, 6, 7}, {2, 3, 6}, {2, 3, 7}, {2, 6, 7}, {3, 6, 7}, {4, 6, 7}, {5, 6, 7}]
  | 3 => if second then
      ![{0, 2, 6, 7}, {0, 4, 6, 7}, {0, 5, 6, 7}, {1, 2, 6, 7}, {1, 4, 6, 7}, {1, 5, 6, 7}, {2, 3, 6, 7}]
    else
      ![{0, 2, 6, 7}, {0, 3, 6, 7}, {0, 4, 6, 7}, {0, 5, 6, 7}, {1, 4, 6, 7}, {1, 5, 6, 7}, {2, 3, 6, 7}]
  | _ + 4 => Fin.elim0

set_option maxRecDepth 10000 in
theorem tet_card (second : Bool) :
    ∀ e ∈ graph second, (insert 6 (insert 7 e)).card = 4 := by
  cases second <;> decide +kernel

theorem face_card_le (second : Bool) (s : Finset Vertex) (h : joinEdge (graph second) s) :
    s.card ≤ 4 := by
  obtain ⟨e, he, hs⟩ := h
  exact (Finset.card_le_card hs).trans_eq (tet_card second e he)

set_option maxHeartbeats 5000000 in
theorem faceAt_valid (second : Bool) (k : ℕ) :
    ∀ i : Fin (faceCount k), joinEdge (graph second) (faceAt second k i) ∧
      (faceAt second k i).card = k + 1 := by
  match k with
  | 0 | 1 | 2 | 3 => cases second <;> decide +kernel
  | _ + 4 => exact fun i => Fin.elim0 i

set_option maxHeartbeats 5000000 in
theorem faceAt_injective (second : Bool) (k : ℕ) : Function.Injective (faceAt second k) := by
  match k with
  | 0 | 1 | 2 | 3 => cases second <;> decide +kernel
  | _ + 4 => exact fun i => Fin.elim0 i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem faceAt_complete (second : Bool) (k : ℕ) :
    ∀ s : Finset Vertex, joinEdge (graph second) s → s.card = k + 1 →
      ∃ i, faceAt second k i = s := by
  match k with
  | 0 | 1 | 2 | 3 => cases second <;> decide +kernel
  | j + 4 =>
    intro s hs hcard
    have := face_card_le second s hs
    omega

noncomputable def numberedFace (second : Bool) (k : ℕ) :
    Fin (faceCount k) ≃ Face (joinEdge (graph second)) k :=
  Equiv.ofBijective (fun i => ⟨faceAt second k i, faceAt_valid second k i⟩)
    ⟨fun _ _ h => faceAt_injective second k (congrArg Subtype.val h),
      fun s => by
        obtain ⟨i, hi⟩ := faceAt_complete second k s s.property.1 s.property.2
        exact ⟨i, Subtype.ext hi⟩⟩

end OMA.S_mo_498158

namespace OMA.S_mo_498158

private def tetrahedron (e : Finset Vertex) : Finset Vertex := insert 6 (insert 7 e)

private def AdjacentTet (second : Bool) (a b : Finset Vertex) : Prop :=
  joinEdge (graph second) a ∧ a.card = 4 ∧
    joinEdge (graph second) b ∧ b.card = 4 ∧ (a ∩ b).card = 3

private instance (second : Bool) (a b : Finset Vertex) :
    Decidable (AdjacentTet second a b) := by
  unfold AdjacentTet
  infer_instance

private instance (second : Bool) : Std.Symm (AdjacentTet second) where
  symm a b h := ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, (congrArg Finset.card (Finset.inter_comm b a)).trans h.2.2.2.2⟩

private theorem graph_nonempty (second : Bool) : (graph second).Nonempty := by
  cases second <;> decide

theorem pureThree_graph (second : Bool) : PureThree (joinEdge (graph second)) := by
  obtain ⟨e, he⟩ := graph_nonempty second
  refine ⟨⟨tetrahedron e, ⟨e, he, Finset.Subset.rfl⟩, tet_card second e he⟩, ?_⟩
  rintro s ⟨d, hd, hs⟩
  exact ⟨tetrahedron d, ⟨d, hd, Finset.Subset.rfl⟩, tet_card second d hd, hs⟩

private theorem toRootA (e : Finset Vertex) (he : e ∈ edgesA) :
    Relation.ReflTransGen (AdjacentTet false) (tetrahedron e) (tetrahedron {0, 2}) := by
  have reach02 : Relation.ReflTransGen (AdjacentTet false)
      (tetrahedron {0, 2}) (tetrahedron {0, 2}) :=
    .refl
  have reach03 : Relation.ReflTransGen (AdjacentTet false)
      (tetrahedron {0, 3}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 2}) (by decide) reach02
  have reach04 : Relation.ReflTransGen (AdjacentTet false)
      (tetrahedron {0, 4}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 2}) (by decide) reach02
  have reach05 : Relation.ReflTransGen (AdjacentTet false)
      (tetrahedron {0, 5}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 2}) (by decide) reach02
  have reach23 : Relation.ReflTransGen (AdjacentTet false)
      (tetrahedron {2, 3}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 2}) (by decide) reach02
  have reach14 : Relation.ReflTransGen (AdjacentTet false)
      (tetrahedron {1, 4}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 4}) (by decide) reach04
  have reach15 : Relation.ReflTransGen (AdjacentTet false)
      (tetrahedron {1, 5}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 5}) (by decide) reach05
  simp only [edgesA, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reach02
  · exact reach03
  · exact reach04
  · exact reach05
  · exact reach14
  · exact reach15
  · exact reach23

private theorem toRootB (e : Finset Vertex) (he : e ∈ edgesB) :
    Relation.ReflTransGen (AdjacentTet true) (tetrahedron e) (tetrahedron {0, 2}) := by
  have reach02 : Relation.ReflTransGen (AdjacentTet true)
      (tetrahedron {0, 2}) (tetrahedron {0, 2}) :=
    .refl
  have reach04 : Relation.ReflTransGen (AdjacentTet true)
      (tetrahedron {0, 4}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 2}) (by decide) reach02
  have reach05 : Relation.ReflTransGen (AdjacentTet true)
      (tetrahedron {0, 5}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 2}) (by decide) reach02
  have reach12 : Relation.ReflTransGen (AdjacentTet true)
      (tetrahedron {1, 2}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 2}) (by decide) reach02
  have reach23 : Relation.ReflTransGen (AdjacentTet true)
      (tetrahedron {2, 3}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 2}) (by decide) reach02
  have reach14 : Relation.ReflTransGen (AdjacentTet true)
      (tetrahedron {1, 4}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 4}) (by decide) reach04
  have reach15 : Relation.ReflTransGen (AdjacentTet true)
      (tetrahedron {1, 5}) (tetrahedron {0, 2}) :=
    .head (b := tetrahedron {0, 5}) (by decide) reach05
  simp only [edgesB, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reach02
  · exact reach04
  · exact reach05
  · exact reach12
  · exact reach14
  · exact reach15
  · exact reach23

theorem faceConnected_graph (second : Bool) : FaceConnected (joinEdge (graph second)) := by
  have reach (s : Finset Vertex) (hs : joinEdge (graph second) s) (hc : s.card = 4) :
      Relation.ReflTransGen (AdjacentTet second) s (tetrahedron {0, 2}) := by
    obtain ⟨e, he, hsub⟩ := hs
    have hEq : s = tetrahedron e :=
      Finset.eq_of_subset_of_card_le hsub ((tet_card second e he).trans hc.symm).le
    subst s
    cases second
    · exact toRootA e he
    · exact toRootB e he
  intro s t hs hsc ht htc
  exact (reach s hs hsc).trans (Std.Symm.symm _ _ (reach t ht htc))

private def Clique (X : Complex) (s : Finset Vertex) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → X {a, b}

private instance (edges : Finset (Finset Vertex)) (s : Finset Vertex) :
    Decidable (Clique (joinEdge edges) s) := by
  unfold Clique
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem noFiveCliqueB :
    ∀ s : Finset Vertex, s.card = 5 → ¬ Clique (joinEdge edgesB) s := by
  decide +kernel

theorem nonisomorphic_graph : ¬ Isomorphic (joinEdge edgesA) (joinEdge edgesB) := by
  rintro ⟨e, he⟩
  let s : Finset Vertex := {0, 2, 3, 6, 7}
  have hsCard : s.card = 5 := by decide
  have hs : Clique (joinEdge edgesA) s := by decide
  apply noFiveCliqueB (s.map e.toEmbedding) (by simpa only [Finset.card_map] using hsCard)
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  have hxy : x ≠ y := fun h => hab (congrArg e.toEmbedding h)
  have h := (he {x, y}).mp (hs x hx y hy hxy)
  simpa only [Finset.map_insert, Finset.map_singleton] using h

end OMA.S_mo_498158

open Matrix

namespace OMA.S_mo_498158

def indexedBoundary (second : Bool) (k : ℕ) :
    Matrix (Fin (faceCount k)) (Fin (faceCount (k + 1))) ℤ :=
  fun i j =>
    let s := faceAt second k i
    let t := faceAt second (k + 1) j
    ∑ v ∈ t, if t.erase v = s then (-1 : ℤ) ^ (t.filter (fun w => w < v)).card else 0

def indexedLaplacian (second : Bool) : (k : ℕ) →
    Matrix (Fin (faceCount k)) (Fin (faceCount k)) ℤ
  | 0 => indexedBoundary second 0 * (indexedBoundary second 0).transpose
  | k + 1 => (indexedBoundary second k).transpose * indexedBoundary second k +
      indexedBoundary second (k + 1) * (indexedBoundary second (k + 1)).transpose

noncomputable local instance (X : Complex) (k : ℕ) : Fintype (Face X k) :=
  Fintype.ofFinite (Face X k)

noncomputable local instance (X : Complex) (k : ℕ) : DecidableEq (Face X k) :=
  Classical.decEq _

theorem boundary_submatrix (second : Bool) (k : ℕ) :
    (boundary (joinEdge (graph second)) k).submatrix
        (numberedFace second k) (numberedFace second (k + 1)) =
      indexedBoundary second k := rfl

private theorem submatrix_add_apply {ι κ : Type} (A B : Matrix ι ι ℤ) (e : κ → ι) :
    (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl

theorem laplacian_submatrix (second : Bool) (k : ℕ) :
    (laplacian (joinEdge (graph second)) k).submatrix
        (numberedFace second k) (numberedFace second k) =
      indexedLaplacian second k := by
  cases k with
  | zero =>
    simp only [laplacian, indexedLaplacian, ← Matrix.submatrix_mul_equiv _
      _ _ (numberedFace second 1) _, ← Matrix.transpose_submatrix, boundary_submatrix]
  | succ k =>
    simp only [laplacian, indexedLaplacian, submatrix_add_apply,
      ← Matrix.submatrix_mul_equiv _ _ _ (numberedFace second k) _,
      ← Matrix.submatrix_mul_equiv _ _ _ (numberedFace second (k + 2)) _,
      ← Matrix.transpose_submatrix, boundary_submatrix]

theorem same_charpoly_as_indexed (second : Bool) (k : ℕ) :
    (laplacian (joinEdge (graph second)) k).charpoly = (indexedLaplacian second k).charpoly := by
  rw [← laplacian_submatrix]
  let e := (numberedFace second k).symm
  exact (Matrix.charpoly_reindex e _).symm

theorem charpoly_eq_of_scaled_inverse {n : ℕ} (A B P Q : Matrix (Fin n) (Fin n) ℤ)
    (c : ℤ) (hc : c ≠ 0) (hIntertwine : A * P = P * B) (hInv : P * Q = c • 1) :
    A.charpoly = B.charpoly := by
  let f := Int.castRingHom ℚ
  let F : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ := f.mapMatrix
  let invP : Matrix (Fin n) (Fin n) ℚ := (c : ℚ)⁻¹ • F Q
  have h1 : F P * F Q = (c : ℚ) • 1 := by
    have h := congrArg F hInv
    rw [map_mul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℚ] at h
    exact h
  have hc' : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hRight : F P * invP = 1 := by
    dsimp only [invP]
    rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hc', one_smul]
  have hLeft : invP * F P = 1 := mul_eq_one_comm.mp hRight
  have hAB : F A * F P = F P * F B := by
    rw [← map_mul, hIntertwine, map_mul]
  have hA : F A = (F P * F B) * invP := by
    rw [← hAB, mul_assoc, hRight, mul_one]
  have hB : invP * (F P * F B) = F B := by rw [← mul_assoc, hLeft, one_mul]
  have hEq : (F A).charpoly = (F B).charpoly := by
    conv_lhs => rw [hA]
    rw [Matrix.charpoly_mul_comm _ invP, hB]
  apply Polynomial.map_injective (f := f) Int.cast_injective
  simpa only [F, RingHom.mapMatrix_apply, Matrix.charpoly_map] using hEq

end OMA.S_mo_498158

namespace OMA.S_mo_498158
open Matrix

private def P0 : Matrix (Fin (faceCount 0)) (Fin (faceCount 0)) ℤ :=
  Matrix.of
    ![![1, 1, -1, 1, 0, 0, 0, 0],
      ![1, 1, 1, -1, 0, 0, 0, 0],
      ![1, -1, 1, 1, 0, 0, 0, 0],
      ![-1, 1, 1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 2, 0, 0, 0],
      ![0, 0, 0, 0, 0, 2, 0, 0],
      ![0, 0, 0, 0, 0, 0, 2, 0],
      ![0, 0, 0, 0, 0, 0, 0, 2]]

private def Q0 : Matrix (Fin (faceCount 0)) (Fin (faceCount 0)) ℤ :=
  Matrix.of
    ![![1, 1, 1, -1, 0, 0, 0, 0],
      ![1, 1, -1, 1, 0, 0, 0, 0],
      ![-1, 1, 1, 1, 0, 0, 0, 0],
      ![1, -1, 1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 2, 0, 0, 0],
      ![0, 0, 0, 0, 0, 2, 0, 0],
      ![0, 0, 0, 0, 0, 0, 2, 0],
      ![0, 0, 0, 0, 0, 0, 0, 2]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem intertwine0 :
    ∀ i j, (indexedLaplacian false 0 * P0) i j =
      (P0 * indexedLaplacian true 0) i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem scaledInverse0 :
    ∀ i j, (P0 * Q0) i j =
      ((4 : ℤ) • (1 : Matrix (Fin (faceCount 0)) (Fin (faceCount 0)) ℤ)) i j := by
  decide +kernel

private theorem spectra0 :
    (indexedLaplacian false 0).charpoly = (indexedLaplacian true 0).charpoly :=
  charpoly_eq_of_scaled_inverse _ _ P0 Q0 4 (by decide)
    (Matrix.ext intertwine0) (Matrix.ext scaledInverse0)

private def P1 : Matrix (Fin (faceCount 1)) (Fin (faceCount 1)) ℤ :=
  Matrix.of
    ![![20, 20, -10, 28, 0, -20, -20, 10, -32, 0, -30, -8, 0, 4, 0, 4, 0, 4, 0, 0],
      ![0, 0, 30, -28, 0, 0, 0, -30, 32, 0, -30, 8, 0, -4, 0, -4, 0, -4, 0, 0],
      ![25, -5, -5, 0, 0, 5, 35, -25, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![5, 5, 5, 0, 0, 25, -35, 25, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 30, 0, 0, 0, 0, 30, 0, 0, -30, 0, 30, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 30, 0, 0, 0, 0, 30, 0, 0, -30, 0, 30, 0, 0, 0, 0, 0],
      ![-45, 30, -30, 0, 0, 15, 30, 30, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-25, -40, 20, 0, 0, -5, 40, 40, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 30, 0, 0, 0, 0, 30, 0, 0, 30, 0, -30, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 30, 0, 0, 0, 0, 30, 0, 0, 30, 0, -30, 0, 0, 0, 0, 0],
      ![10, 10, -20, -56, 0, -10, -10, 20, 64, 0, 0, 16, 0, -8, 0, -8, 0, -8, 0, 0],
      ![0, 0, 0, 2, 28, 0, 0, 0, 2, -32, 0, 38, -8, 26, 4, -4, 4, -4, 4, 0],
      ![12, -12, -12, 0, 2, 12, -12, -12, 0, 2, -24, 0, 38, 0, 26, 0, -4, 0, -4, 0],
      ![0, 0, 0, -2, -28, 0, 0, 0, -2, 32, 0, 22, 8, 34, -4, 4, -4, 4, -4, 0],
      ![-12, 12, 12, 0, -2, -12, 12, 12, 0, -2, 24, 0, 22, 0, 34, 0, 4, 0, 4, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]]

private def Q1 : Matrix (Fin (faceCount 1)) (Fin (faceCount 1)) ℤ :=
  Matrix.of
    ![![50, 10, 75, 45, 0, 0, -15, 15, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![42, 42, 30, 30, 0, -4, 36, -24, 0, 8, 0, 0, -28, 0, 32, 0, -4, 0, -4, 0],
      ![22, 62, 15, 45, 0, -4, -9, 21, 0, 8, -20, 0, -28, 0, 32, 0, -4, 0, -4, 0],
      ![10, -10, 0, 0, 26, 0, 0, 0, 38, 0, -20, 2, 0, 2, 0, -4, 0, -4, 0, 0],
      ![0, 0, 0, 0, 4, 26, 0, 0, -8, 38, 0, 28, 2, -32, 2, 4, -4, 4, -4, 0],
      ![-2, 38, 45, 75, 0, 4, 39, 9, 0, -8, -20, 0, 28, 0, -32, 0, 4, 0, 4, 0],
      ![30, 30, 60, 0, 0, 0, 30, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![50, 10, 15, 45, 0, 0, 15, 45, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-10, 10, 0, 0, 34, 0, 0, 0, 22, 0, 20, -2, 0, -2, 0, 4, 0, 4, 0, 0],
      ![0, 0, 0, 0, -4, 34, 0, 0, 8, 22, 0, -28, -2, 32, -2, -4, 4, -4, 4, 0],
      ![-48, -48, 0, 0, 0, -4, -24, -24, 0, 8, 0, 0, -28, 0, 32, 0, -4, 0, -4, 0],
      ![0, 0, 0, 0, -30, 0, 0, 0, 30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -30, 0, 0, 0, 30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 30, 0, 0, 0, -30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 30, 0, 0, 0, -30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem intertwine1 :
    ∀ i j, (indexedLaplacian false 1 * P1) i j =
      (P1 * indexedLaplacian true 1) i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem scaledInverse1 :
    ∀ i j, (P1 * Q1) i j =
      ((3600 : ℤ) • (1 : Matrix (Fin (faceCount 1)) (Fin (faceCount 1)) ℤ)) i j := by
  decide +kernel

private theorem spectra1 :
    (indexedLaplacian false 1).charpoly = (indexedLaplacian true 1).charpoly :=
  charpoly_eq_of_scaled_inverse _ _ P1 Q1 3600 (by decide)
    (Matrix.ext intertwine1) (Matrix.ext scaledInverse1)

private def P2 : Matrix (Fin (faceCount 2)) (Fin (faceCount 2)) ℤ :=
  Matrix.of
    ![![20, 0, 20, 0, -10, 0, 28, -20, 0, -20, 0, 10, 0, -32, -30, 0, -8, 4, 4, 4],
      ![12, 20, -12, 20, -12, -10, 0, 12, -20, -12, -20, -12, 10, 0, -24, -30, 0, 0, 0, 0],
      ![0, 0, 0, 0, 30, 0, -28, 0, 0, 0, 0, -30, 0, 32, -30, 0, 8, -4, -4, -4],
      ![-12, 0, 12, 0, 12, 30, 0, -12, 0, 12, 0, 12, -30, 0, 24, -30, 0, 0, 0, 0],
      ![25, 0, -5, 0, -5, 0, 0, 5, 0, 35, 0, -25, 0, 0, 15, 0, 0, 0, 0, 0],
      ![0, 25, 0, -5, 0, -5, 0, 0, 5, 0, 35, 0, -25, 0, 0, 15, 0, 0, 0, 0],
      ![5, 0, 5, 0, 5, 0, 0, 25, 0, -35, 0, 25, 0, 0, 15, 0, 0, 0, 0, 0],
      ![0, 5, 0, 5, 0, 5, 0, 0, 25, 0, -35, 0, 25, 0, 0, 15, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 30, 0, 0, -30, 30, 0, 0],
      ![-45, 0, 30, 0, -30, 0, 0, 15, 0, 30, 0, 30, 0, 0, 15, 0, 0, 0, 0, 0],
      ![0, -45, 0, 30, 0, -30, 0, 0, 15, 0, 30, 0, 30, 0, 0, 15, 0, 0, 0, 0],
      ![-25, 0, -40, 0, 20, 0, 0, -5, 0, 40, 0, 40, 0, 0, 15, 0, 0, 0, 0, 0],
      ![0, -25, 0, -40, 0, 20, 0, 0, -5, 0, 40, 0, 40, 0, 0, 15, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 30, 0, 0, 30, -30, 0, 0],
      ![10, 0, 10, 0, -20, 0, -56, -10, 0, -10, 0, 20, 0, 64, 0, 0, 16, -8, -8, -8],
      ![-24, 10, 24, 10, 24, -20, 0, -24, -10, 24, -10, 24, 20, 0, 48, 0, 0, 0, 0, 0],
      ![0, 12, 0, -12, 0, -12, 2, 0, 12, 0, -12, 0, -12, 2, 0, -24, 38, 26, -4, -4],
      ![0, -12, 0, 12, 0, 12, -2, 0, -12, 0, 12, 0, 12, -2, 0, 24, 22, 34, 4, 4],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]]

private def Q2 : Matrix (Fin (faceCount 2)) (Fin (faceCount 2)) ℤ :=
  Matrix.of
    ![![50, 0, 10, 0, 75, 0, 45, 0, 0, -15, 0, 15, 0, 0, 20, 0, 0, 0, 0, 0],
      ![0, 50, 0, 10, 0, 75, 0, 45, 0, 0, -15, 0, 15, 0, 0, 20, 0, 0, 0, 0],
      ![42, -10, 42, 10, 30, 0, 30, 0, 0, 36, 0, -24, 0, 0, 0, 20, 0, 0, 0, 0],
      ![0, 42, 0, 42, 0, 30, 0, 30, -4, 0, 36, 0, -24, 8, 0, 0, -28, 32, -4, -4],
      ![22, -10, 62, 10, 15, 0, 45, 0, 0, -9, 0, 21, 0, 0, -20, 20, 0, 0, 0, 0],
      ![0, 22, 0, 62, 0, 15, 0, 45, -4, 0, -9, 0, 21, 8, 0, -20, -28, 32, -4, -4],
      ![10, 0, -10, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 38, -20, 0, 2, 2, -4, -4],
      ![-2, 10, 38, -10, 45, 0, 75, 0, 0, 39, 0, 9, 0, 0, -20, -20, 0, 0, 0, 0],
      ![0, -2, 0, 38, 0, 45, 0, 75, 4, 0, 39, 0, 9, -8, 0, -20, 28, -32, 4, 4],
      ![30, 0, 30, 0, 60, 0, 0, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 30, 0, 30, 0, 60, 0, 0, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0, 0, 0],
      ![50, 0, 10, 0, 15, 0, 45, 0, 0, 15, 0, 45, 0, 0, 20, 0, 0, 0, 0, 0],
      ![0, 50, 0, 10, 0, 15, 0, 45, 0, 0, 15, 0, 45, 0, 0, 20, 0, 0, 0, 0],
      ![-10, 0, 10, 0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 22, 20, 0, -2, -2, 4, 4],
      ![-48, -10, -48, 10, 0, 0, 0, 0, 0, -24, 0, -24, 0, 0, 0, 20, 0, 0, 0, 0],
      ![0, -48, 0, -48, 0, 0, 0, 0, -4, 0, -24, 0, -24, 8, 0, 0, -28, 32, -4, -4],
      ![0, 0, 0, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 30, 0, 0, 30, 30, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, -30, 0, 0, 30, 30, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem intertwine2 :
    ∀ i j, (indexedLaplacian false 2 * P2) i j =
      (P2 * indexedLaplacian true 2) i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem scaledInverse2 :
    ∀ i j, (P2 * Q2) i j =
      ((3600 : ℤ) • (1 : Matrix (Fin (faceCount 2)) (Fin (faceCount 2)) ℤ)) i j := by
  decide +kernel

private theorem spectra2 :
    (indexedLaplacian false 2).charpoly = (indexedLaplacian true 2).charpoly :=
  charpoly_eq_of_scaled_inverse _ _ P2 Q2 3600 (by decide)
    (Matrix.ext intertwine2) (Matrix.ext scaledInverse2)

private def P3 : Matrix (Fin (faceCount 3)) (Fin (faceCount 3)) ℤ :=
  Matrix.of
    ![![32, 8, -22, -8, -32, -2, -54],
      ![-12, 12, 42, -12, 12, -18, -6],
      ![25, -5, -5, 5, 35, -25, 15],
      ![5, 5, 5, 25, -35, 25, 15],
      ![-45, 30, -30, 15, 30, 30, 15],
      ![-25, -40, 20, -5, 40, 40, 15],
      ![-14, 34, 4, -34, 14, 44, 48]]

private def Q3 : Matrix (Fin (faceCount 3)) (Fin (faceCount 3)) ℤ :=
  Matrix.of
    ![![50, 10, 75, 45, -15, 15, 20],
      ![32, 52, 30, 30, 36, -24, 20],
      ![12, 72, 15, 45, -9, 21, 0],
      ![8, 28, 45, 75, 39, 9, -40],
      ![30, 30, 60, 0, 30, 30, 0],
      ![50, 10, 15, 45, 15, 45, 20],
      ![-58, -38, 0, 0, -24, -24, 20]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem intertwine3 :
    ∀ i j, (indexedLaplacian false 3 * P3) i j =
      (P3 * indexedLaplacian true 3) i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem scaledInverse3 :
    ∀ i j, (P3 * Q3) i j =
      ((3600 : ℤ) • (1 : Matrix (Fin (faceCount 3)) (Fin (faceCount 3)) ℤ)) i j := by
  decide +kernel

private theorem spectra3 :
    (indexedLaplacian false 3).charpoly = (indexedLaplacian true 3).charpoly :=
  charpoly_eq_of_scaled_inverse _ _ P3 Q3 3600 (by decide)
    (Matrix.ext intertwine3) (Matrix.ext scaledInverse3)

theorem same_indexed_spectra (k : ℕ) :
    (indexedLaplacian false k).charpoly = (indexedLaplacian true k).charpoly := by
  match k with
  | 0 => exact spectra0
  | 1 => exact spectra1
  | 2 => exact spectra2
  | 3 => exact spectra3
  | j + 4 =>
    let : IsEmpty (Fin (faceCount (j + 4))) := ⟨fun i => Fin.elim0 i⟩
    rw [Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]

end OMA.S_mo_498158

open OMA.S_mo_498158

theorem OMA.solution : type_of% @OMA.S_mo_498158.main := by
  change
    (PureThree (joinEdge edgesA) ∧ FaceConnected (joinEdge edgesA) ∧
      SimplyConnectedSpace ↥(realization (joinEdge edgesA))) ∧
    (PureThree (joinEdge edgesB) ∧ FaceConnected (joinEdge edgesB) ∧
      SimplyConnectedSpace ↥(realization (joinEdge edgesB))) ∧
    ¬ Isomorphic (joinEdge edgesA) (joinEdge edgesB) ∧ _
  refine ⟨⟨pureThree_graph false, faceConnected_graph false, simplyConnected_joinEdge _ (by decide)⟩,
    ⟨pureThree_graph true, faceConnected_graph true, simplyConnected_joinEdge _ (by decide)⟩,
    nonisomorphic_graph, ?_⟩
  intro k
  exact (same_charpoly_as_indexed false k).trans
    ((same_indexed_spectra k).trans (same_charpoly_as_indexed true k).symm)
