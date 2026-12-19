import OMAStatements.S_mo_498158

namespace MO498158

open OMA.S_mo_498158

private noncomputable def apex : Vertex → ℝ := Pi.single 6 1

private theorem apex_mem {edges : Finset (Finset Vertex)} (he : edges.Nonempty) :
    apex ∈ realization (joinEdge edges) := by
  classical
  obtain ⟨e, he⟩ := he
  refine ⟨?_, ?_, e, he, ?_⟩
  · intro v
    by_cases h : v = 6 <;> simp [apex, h]
  · simp [apex]
  · intro v hv
    have hn := (Finset.mem_filter.mp hv).2
    have hv6 : v = 6 := by
      by_contra h
      exact hn (by simp [apex, h])
    simp [hv6]

theorem simplyConnected_joinEdge {edges : Finset (Finset Vertex)} (he : edges.Nonempty) :
    SimplyConnectedSpace ↥(realization (joinEdge edges)) := by
  classical
  have hs : StarConvex ℝ apex (realization (joinEdge edges)) := by
    intro x hx a b ha hb hab
    obtain ⟨hx0, hx1, e, he', hxe⟩ := hx
    refine ⟨?_, ?_, e, he', ?_⟩
    · intro v
      exact add_nonneg (mul_nonneg ha ((apex_mem he).1 v)) (mul_nonneg hb (hx0 v))
    · change ∑ v, (a * apex v + b * x v) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (apex_mem he).2.1, hx1, mul_one, mul_one, hab]
    · intro v hv
      have hn := (Finset.mem_filter.mp hv).2
      by_contra hout
      have hv6 : v ≠ 6 := fun h => hout (by simp [h])
      have hapex : apex v = 0 := by simp [apex, hv6]
      have hzero : x v = 0 := by
        by_contra hp
        exact hout (hxe (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
      exact hn (by simp [Pi.add_apply, Pi.smul_apply, hapex, hzero])
  have : ContractibleSpace ↥(realization (joinEdge edges)) :=
    hs.contractibleSpace ⟨apex, apex_mem he⟩
  infer_instance

end MO498158

namespace MO498158

open OMA.S_mo_498158

private def tetra (e : Finset Vertex) : Finset Vertex := insert 6 (insert 7 e)

private theorem pure_joinEdge {edges : Finset (Finset Vertex)} (hne : edges.Nonempty)
    (hcard : ∀ e : ↥edges, (tetra e).card = 4) : PureThree (joinEdge edges) := by
  constructor
  · obtain ⟨e, he⟩ := hne
    exact ⟨tetra e, ⟨e, he, Finset.Subset.rfl⟩, hcard ⟨e, he⟩⟩
  · rintro s ⟨e, he, hs⟩
    exact ⟨tetra e, ⟨e, he, Finset.Subset.rfl⟩, hcard ⟨e, he⟩, hs⟩

private def adjacentOrSame (e f : Finset Vertex) : Prop :=
  tetra e = tetra f ∨ (tetra e ∩ tetra f).card = 3

private instance (e f : Finset Vertex) : Decidable (adjacentOrSame e f) := by
  unfold adjacentOrSame
  infer_instance

private theorem connected_joinEdge {edges : Finset (Finset Vertex)}
    (hcard : ∀ e : ↥edges, (tetra e).card = 4)
    (hub : ↥edges)
    (hpath : ∀ e : ↥edges, ∃ f : ↥edges, adjacentOrSame e f ∧ adjacentOrSame f hub) :
    FaceConnected (joinEdge edges) := by
  let R (a b : Finset Vertex) :=
    joinEdge edges a ∧ a.card = 4 ∧ joinEdge edges b ∧ b.card = 4 ∧ (a ∩ b).card = 3
  have hedge (e f : ↥edges) (h : adjacentOrSame e f) :
      Relation.ReflTransGen R (tetra e) (tetra f) := by
    rcases h with heq | hadj
    · rw [heq]
    · exact Relation.ReflTransGen.single
        ⟨⟨e, e.property, Finset.Subset.rfl⟩, hcard e,
          ⟨f, f.property, Finset.Subset.rfl⟩, hcard f, hadj⟩
  have hsym {a b} : R a b → R b a := by
    rintro ⟨ha, ha4, hb, hb4, hab⟩
    exact ⟨hb, hb4, ha, ha4, by rwa [Finset.inter_comm]⟩
  have toHub (s : Finset Vertex) (hs : joinEdge edges s) (h4 : s.card = 4) :
      Relation.ReflTransGen R s (tetra hub) := by
    obtain ⟨e, he, hse⟩ := hs
    have heq : s = tetra e := Finset.eq_of_subset_of_card_le hse (by rw [hcard ⟨e, he⟩, h4])
    obtain ⟨f, hsf, hfh⟩ := hpath ⟨e, he⟩
    rw [heq]
    exact (hedge ⟨e, he⟩ f hsf).trans (hedge f hub hfh)
  have reverse {a b} (path : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
    induction path with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (hsym h)).trans ih
  intro s t hs hs4 ht ht4
  exact (toHub s hs hs4).trans (reverse (toHub t ht ht4))

private def neighbors (edges : Finset (Finset Vertex)) (v : Vertex) : Finset Vertex :=
  Finset.univ.filter fun w => v ≠ w ∧
    (edges.filter fun e => {v, w} ⊆ tetra e).Nonempty

private theorem mem_neighbors {edges : Finset (Finset Vertex)} {v w : Vertex} :
    w ∈ neighbors edges v ↔ v ≠ w ∧ joinEdge edges {v, w} := by
  unfold neighbors
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, e, he⟩
    exact ⟨hne, e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  · rintro ⟨hne, e, he, hsub⟩
    exact ⟨hne, e, Finset.mem_filter.mpr ⟨he, hsub⟩⟩

private theorem neighbors_card_eq {edges edges' : Finset (Finset Vertex)}
    (e : Equiv.Perm Vertex)
    (he : ∀ s, joinEdge edges s ↔ joinEdge edges' (s.map e.toEmbedding)) (v : Vertex) :
    (neighbors edges v).card = (neighbors edges' (e v)).card := by
  have hmap : (neighbors edges v).map e.toEmbedding = neighbors edges' (e v) := by
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_neighbors, mem_neighbors, ← e.injective.ne_iff]
    have h : joinEdge edges {v, w} ↔ joinEdge edges' {e v, e w} := by
      simpa [Finset.map_insert] using he {v, w}
    rw [h]
  rw [← hmap, Finset.card_map]

theorem pureA : PureThree (joinEdge edgesA) :=
  pure_joinEdge (by decide) (by decide +kernel)

theorem pureB : PureThree (joinEdge edgesB) :=
  pure_joinEdge (by decide) (by decide +kernel)

theorem connectedA : FaceConnected (joinEdge edgesA) :=
  connected_joinEdge (by decide +kernel) ⟨{0, 4}, by decide⟩ (by decide +kernel)

theorem connectedB : FaceConnected (joinEdge edgesB) :=
  connected_joinEdge (by decide +kernel) ⟨{0, 2}, by decide⟩ (by decide +kernel)

theorem not_isomorphic : ¬ Isomorphic (joinEdge edgesA) (joinEdge edgesB) := by
  rintro ⟨e, he⟩
  have hA : ∀ v, (neighbors edgesA v).card ≠ 3 := by decide +kernel
  have hB : (neighbors edgesB 3).card = 3 := by decide
  obtain ⟨v, hv⟩ := e.surjective 3
  exact hA v ((neighbors_card_eq e he v).trans (by rwa [hv]))

end MO498158

namespace MO498158

open OMA.S_mo_498158 Matrix Polynomial
open scoped Matrix

private noncomputable local instance (X : OMA.S_mo_498158.Complex) (k : ℕ) : Fintype (Face X k) :=
  Fintype.ofFinite (Face X k)

private noncomputable local instance (X : OMA.S_mo_498158.Complex) (k : ℕ) : DecidableEq (Face X k) :=
  Classical.decEq _

private theorem charpoly_of_certificate {n : ℕ} (A B P R : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (hd : d ≠ 0) (hPR : P * R = d • 1) (hAB : A * P = P * B) :
    A.charpoly = B.charpoly := by
  have hp : P.det ≠ 0 := by
    have := congrArg Matrix.det hPR
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    intro hz
    rw [hz, zero_mul] at this
    exact (pow_ne_zero _ hd) this.symm
  let f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℤ[X] :=
    (C : ℤ →+* ℤ[X]).mapMatrix
  have hmap : f A * f P = f P * f B := by rw [← map_mul, ← map_mul, hAB]
  have hch : A.charmatrix * f P = f P * B.charmatrix := by
    change (Matrix.scalar _ X - f A) * f P = f P * (Matrix.scalar _ X - f B)
    rw [sub_mul, mul_sub, (Matrix.scalar_commute _ (fun r => show X * r = r * X from mul_comm _ _) _).eq, hmap]
  have hdet := congrArg Matrix.det hch
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (f P).det] at hdet
  have hp' : (f P).det ≠ 0 := by
    change ((C : ℤ →+* ℤ[X]).mapMatrix P).det ≠ 0
    rw [← RingHom.map_det]
    exact C_ne_zero.mpr hp
  exact mul_right_cancel₀ hp' hdet

private def supported (edges : Finset (Finset Vertex)) (s : Finset Vertex) : Prop :=
  (edges.filter fun e => s ⊆ insert 6 (insert 7 e)).Nonempty

private instance (edges : Finset (Finset Vertex)) (s : Finset Vertex) :
    Decidable (supported edges s) := by
  unfold supported
  infer_instance

private theorem supported_iff (edges : Finset (Finset Vertex)) (s : Finset Vertex) :
    supported edges s ↔ joinEdge edges s := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  · rintro ⟨e, he, hs⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hs⟩⟩

private noncomputable def faceEquiv {edges : Finset (Finset Vertex)} {k n : ℕ}
    (xs : Fin n → Finset Vertex)
    (hxs : ∀ i, supported edges (xs i) ∧ (xs i).card = k+1)
    (hinj : Function.Injective xs)
    (hcov : ∀ s : Finset Vertex, supported edges s → s.card = k+1 → ∃ i, xs i = s) :
    Fin n ≃ Face (joinEdge edges) k :=
  Equiv.ofBijective
    (fun i => ⟨xs i, (supported_iff _ _).mp (hxs i).1, (hxs i).2⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h),
     fun s => by
       obtain ⟨i, hi⟩ := hcov s.val ((supported_iff _ _).mpr s.property.1) s.property.2
       exact ⟨i, Subtype.ext hi⟩⟩

private theorem laplacian_zero_submatrix {X : OMA.S_mo_498158.Complex} {n m : ℕ}
    (e : Fin n ≃ Face X 0) (f : Fin m ≃ Face X 1) :
    (laplacian X 0).submatrix e e =
      ((boundary X 0).submatrix e f) * ((boundary X 0).submatrix e f)ᵀ := by
  rw [laplacian, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]

private theorem laplacian_succ_submatrix {X : OMA.S_mo_498158.Complex} {k n m l : ℕ}
    (e : Fin n ≃ Face X k) (f : Fin m ≃ Face X (k+1)) (g : Fin l ≃ Face X (k+2)) :
    (laplacian X (k+1)).submatrix f f =
      ((boundary X k).submatrix e f)ᵀ * ((boundary X k).submatrix e f) +
      ((boundary X (k+1)).submatrix f g) * ((boundary X (k+1)).submatrix f g)ᵀ := by
  rw [laplacian, Matrix.submatrix_add, Matrix.transpose_submatrix, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

-- Compute incidence using explicit face lists, with the same orientation as boundary.
private def incidence {n m : ℕ} (xs : Fin n → Finset Vertex) (ys : Fin m → Finset Vertex) :
    Matrix (Fin n) (Fin m) ℤ :=
  fun i j => ∑ v ∈ ys j, if (ys j).erase v = xs i then
    (-1 : ℤ) ^ ((ys j).filter (fun w => w < v)).card else 0

private theorem charpoly_reindexed {X : OMA.S_mo_498158.Complex} {k n : ℕ}
    (e : Fin n ≃ Face X k) :
    ((laplacian X k).submatrix e e).charpoly = (laplacian X k).charpoly :=
  Matrix.charpoly_reindex e.symm _

private theorem certificate_from_entries {n : ℕ} (A B P R : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (hd : d ≠ 0)
    (hPR : ∀ i j, (P * R) i j = (d • (1 : Matrix (Fin n) (Fin n) ℤ)) i j)
    (hAB : ∀ i j, (A * P) i j = (P * B) i j) :
    A.charpoly = B.charpoly :=
  charpoly_of_certificate A B P R d hd (funext fun i => funext (hPR i))
    (funext fun i => funext (hAB i))

-- Coverage can be computed on each tetrahedron's powerset.
private theorem covers_faces {edges : Finset (Finset Vertex)} {k n : ℕ}
    (xs : Fin n → Finset Vertex)
    (h : ∀ e ∈ edges, ∀ s ∈ (insert 6 (insert 7 e)).powerset,
      s.card = k+1 → ∃ i, xs i = s) :
    ∀ s : Finset Vertex, supported edges s → s.card = k+1 → ∃ i, xs i = s := by
  intro s hs hc
  obtain ⟨e, he, hse⟩ := (supported_iff _ _).mp hs
  exact h e he s (Finset.mem_powerset.mpr hse) hc

-- Keep literal rows small so both elaboration and kernel lookup stay bounded.
private def table {n m : ℕ} (rows : Array (Array ℤ)) : Matrix (Fin n) (Fin m) ℤ :=
  fun i j => (rows[i.val]?.getD #[])[j.val]?.getD 0

-- Explicit face enumerations in each dimension, followed by integer certificates.

private def facesA0 : Fin 8 → Finset Vertex :=
  ![{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}]

private noncomputable def indexA0 : Fin 8 ≃ Face (joinEdge edgesA) 0 :=
  faceEquiv facesA0 (by decide +kernel) (by decide +kernel) (covers_faces facesA0 (by decide +kernel))

private def facesA1 : Fin 20 → Finset Vertex :=
  ![{0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {0, 7}, {1, 4}, {1, 5}, {1, 6}, {1, 7}, {2, 3}, {2, 6}, {2, 7}, {3, 6}, {3, 7}, {4, 6}, {4, 7}, {5, 6}, {5, 7}, {6, 7}]

private noncomputable def indexA1 : Fin 20 ≃ Face (joinEdge edgesA) 1 :=
  faceEquiv facesA1 (by decide +kernel) (by decide +kernel) (covers_faces facesA1 (by decide +kernel))

private def facesA2 : Fin 20 → Finset Vertex :=
  ![{0, 2, 6}, {0, 2, 7}, {0, 3, 6}, {0, 3, 7}, {0, 4, 6}, {0, 4, 7}, {0, 5, 6}, {0, 5, 7}, {0, 6, 7}, {1, 4, 6}, {1, 4, 7}, {1, 5, 6}, {1, 5, 7}, {1, 6, 7}, {2, 3, 6}, {2, 3, 7}, {2, 6, 7}, {3, 6, 7}, {4, 6, 7}, {5, 6, 7}]

private noncomputable def indexA2 : Fin 20 ≃ Face (joinEdge edgesA) 2 :=
  faceEquiv facesA2 (by decide +kernel) (by decide +kernel) (covers_faces facesA2 (by decide +kernel))

private def facesA3 : Fin 7 → Finset Vertex :=
  ![{0, 2, 6, 7}, {0, 3, 6, 7}, {0, 4, 6, 7}, {0, 5, 6, 7}, {1, 4, 6, 7}, {1, 5, 6, 7}, {2, 3, 6, 7}]

private noncomputable def indexA3 : Fin 7 ≃ Face (joinEdge edgesA) 3 :=
  faceEquiv facesA3 (by decide +kernel) (by decide +kernel) (covers_faces facesA3 (by decide +kernel))

private def facesA4 : Fin 0 → Finset Vertex :=
  Fin.elim0

private noncomputable def indexA4 : Fin 0 ≃ Face (joinEdge edgesA) 4 :=
  faceEquiv facesA4 (by decide +kernel) (by decide +kernel) (covers_faces facesA4 (by decide +kernel))

private def DA0 : Matrix (Fin 8) (Fin 20) ℤ :=
  table #[
    #[-1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1],
    #[0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1]]

private theorem boundaryA0 :
    (boundary (joinEdge edgesA) 0).submatrix indexA0 indexA1 = DA0 := by
  change incidence facesA0 facesA1 = DA0
  have h : ∀ i : Fin 8, ∀ j : Fin 20,
      incidence facesA0 facesA1 i j = DA0 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext fun i => funext (h i)

private def DA1 : Matrix (Fin 20) (Fin 20) ℤ :=
  table #[
    #[1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, -1, 0, -1, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1]]

private theorem boundaryA1 :
    (boundary (joinEdge edgesA) 1).submatrix indexA1 indexA2 = DA1 := by
  change incidence facesA1 facesA2 = DA1
  have h : ∀ i : Fin 20, ∀ j : Fin 20,
      incidence facesA1 facesA2 i j = DA1 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext fun i => funext (h i)

private def DA2 : Matrix (Fin 20) (Fin 7) ℤ :=
  table #[
    #[-1, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0],
    #[0, -1, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0],
    #[0, 0, -1, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 0, -1, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0],
    #[-1, -1, -1, -1, 0, 0, 0],
    #[0, 0, 0, 0, -1, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, -1, 0],
    #[0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, -1, -1, 0],
    #[0, 0, 0, 0, 0, 0, -1],
    #[0, 0, 0, 0, 0, 0, 1],
    #[1, 0, 0, 0, 0, 0, -1],
    #[0, 1, 0, 0, 0, 0, 1],
    #[0, 0, 1, 0, 1, 0, 0],
    #[0, 0, 0, 1, 0, 1, 0]]

private theorem boundaryA2 :
    (boundary (joinEdge edgesA) 2).submatrix indexA2 indexA3 = DA2 := by
  change incidence facesA2 facesA3 = DA2
  have h : ∀ i : Fin 20, ∀ j : Fin 7,
      incidence facesA2 facesA3 i j = DA2 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext fun i => funext (h i)

private def DA3 : Matrix (Fin 7) (Fin 0) ℤ :=
  table #[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[]]

private theorem boundaryA3 :
    (boundary (joinEdge edgesA) 3).submatrix indexA3 indexA4 = DA3 := by
  change incidence facesA3 facesA4 = DA3
  have h : ∀ i : Fin 7, ∀ j : Fin 0,
      incidence facesA3 facesA4 i j = DA3 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext fun i => funext (h i)

private def LA0 : Matrix (Fin 8) (Fin 8) ℤ :=
  table #[
    #[6, 0, -1, -1, -1, -1, -1, -1],
    #[0, 4, 0, 0, -1, -1, -1, -1],
    #[-1, 0, 4, -1, 0, 0, -1, -1],
    #[-1, 0, -1, 4, 0, 0, -1, -1],
    #[-1, -1, 0, 0, 4, 0, -1, -1],
    #[-1, -1, 0, 0, 0, 4, -1, -1],
    #[-1, -1, -1, -1, -1, -1, 7, -1],
    #[-1, -1, -1, -1, -1, -1, -1, 7]]

private theorem laplacianA0 :
    ((laplacian (joinEdge edgesA) 0).submatrix indexA0 indexA0).charpoly =
      LA0.charpoly := by
  rw [laplacian_zero_submatrix indexA0 indexA1, boundaryA0]
  have h : ∀ i j : Fin 8, (DA0 * DA0ᵀ) i j = LA0 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact congrArg Matrix.charpoly (funext fun i => funext (h i))

private def LA1 : Matrix (Fin 20) (Fin 20) ℤ :=
  table #[
    #[4, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 4, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 1, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 1, 1, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    #[-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 0, 1, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 0, 1, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5, 0, 1, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5, 0, 1, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]]

private theorem laplacianA1 :
    ((laplacian (joinEdge edgesA) 1).submatrix indexA1 indexA1).charpoly =
      LA1.charpoly := by
  rw [laplacian_succ_submatrix indexA0 indexA1 indexA2, boundaryA0, boundaryA1]
  have h : ∀ i j : Fin 20, (DA0ᵀ * DA0 + DA1 * DA1ᵀ) i j = LA1 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact congrArg Matrix.charpoly (funext fun i => funext (h i))

private def LA2 : Matrix (Fin 20) (Fin 20) ℤ :=
  table #[
    #[4, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    #[0, 4, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    #[1, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 1, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    #[1, 0, 1, 0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 1, 0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5, 0, 0, 1, 1, 0, 0],
    #[-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0],
    #[0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 1, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 1, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 5, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 5]]

private theorem laplacianA2 :
    ((laplacian (joinEdge edgesA) 2).submatrix indexA2 indexA2).charpoly =
      LA2.charpoly := by
  rw [laplacian_succ_submatrix indexA1 indexA2 indexA3, boundaryA1, boundaryA2]
  have h : ∀ i j : Fin 20, (DA1ᵀ * DA1 + DA2 * DA2ᵀ) i j = LA2 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact congrArg Matrix.charpoly (funext fun i => funext (h i))

private def LA3 : Matrix (Fin 7) (Fin 7) ℤ :=
  table #[
    #[4, 1, 1, 1, 0, 0, -1],
    #[1, 4, 1, 1, 0, 0, 1],
    #[1, 1, 4, 1, 1, 0, 0],
    #[1, 1, 1, 4, 0, 1, 0],
    #[0, 0, 1, 0, 4, 1, 0],
    #[0, 0, 0, 1, 1, 4, 0],
    #[-1, 1, 0, 0, 0, 0, 4]]

private theorem laplacianA3 :
    ((laplacian (joinEdge edgesA) 3).submatrix indexA3 indexA3).charpoly =
      LA3.charpoly := by
  rw [laplacian_succ_submatrix indexA2 indexA3 indexA4, boundaryA2, boundaryA3]
  have h : ∀ i j : Fin 7, (DA2ᵀ * DA2 + DA3 * DA3ᵀ) i j = LA3 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact congrArg Matrix.charpoly (funext fun i => funext (h i))

private def facesB0 : Fin 8 → Finset Vertex :=
  ![{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}]

private noncomputable def indexB0 : Fin 8 ≃ Face (joinEdge edgesB) 0 :=
  faceEquiv facesB0 (by decide +kernel) (by decide +kernel) (covers_faces facesB0 (by decide +kernel))

private def facesB1 : Fin 20 → Finset Vertex :=
  ![{0, 2}, {0, 4}, {0, 5}, {0, 6}, {0, 7}, {1, 2}, {1, 4}, {1, 5}, {1, 6}, {1, 7}, {2, 3}, {2, 6}, {2, 7}, {3, 6}, {3, 7}, {4, 6}, {4, 7}, {5, 6}, {5, 7}, {6, 7}]

private noncomputable def indexB1 : Fin 20 ≃ Face (joinEdge edgesB) 1 :=
  faceEquiv facesB1 (by decide +kernel) (by decide +kernel) (covers_faces facesB1 (by decide +kernel))

private def facesB2 : Fin 20 → Finset Vertex :=
  ![{0, 2, 6}, {0, 2, 7}, {0, 4, 6}, {0, 4, 7}, {0, 5, 6}, {0, 5, 7}, {0, 6, 7}, {1, 2, 6}, {1, 2, 7}, {1, 4, 6}, {1, 4, 7}, {1, 5, 6}, {1, 5, 7}, {1, 6, 7}, {2, 3, 6}, {2, 3, 7}, {2, 6, 7}, {3, 6, 7}, {4, 6, 7}, {5, 6, 7}]

private noncomputable def indexB2 : Fin 20 ≃ Face (joinEdge edgesB) 2 :=
  faceEquiv facesB2 (by decide +kernel) (by decide +kernel) (covers_faces facesB2 (by decide +kernel))

private def facesB3 : Fin 7 → Finset Vertex :=
  ![{0, 2, 6, 7}, {0, 4, 6, 7}, {0, 5, 6, 7}, {1, 2, 6, 7}, {1, 4, 6, 7}, {1, 5, 6, 7}, {2, 3, 6, 7}]

private noncomputable def indexB3 : Fin 7 ≃ Face (joinEdge edgesB) 3 :=
  faceEquiv facesB3 (by decide +kernel) (by decide +kernel) (covers_faces facesB3 (by decide +kernel))

private def facesB4 : Fin 0 → Finset Vertex :=
  Fin.elim0

private noncomputable def indexB4 : Fin 0 ≃ Face (joinEdge edgesB) 4 :=
  faceEquiv facesB4 (by decide +kernel) (by decide +kernel) (covers_faces facesB4 (by decide +kernel))

private def DB0 : Matrix (Fin 8) (Fin 20) ℤ :=
  table #[
    #[-1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1],
    #[0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1]]

private theorem boundaryB0 :
    (boundary (joinEdge edgesB) 0).submatrix indexB0 indexB1 = DB0 := by
  change incidence facesB0 facesB1 = DB0
  have h : ∀ i : Fin 8, ∀ j : Fin 20,
      incidence facesB0 facesB1 i j = DB0 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext fun i => funext (h i)

private def DB1 : Matrix (Fin 20) (Fin 20) ℤ :=
  table #[
    #[1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[-1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, -1, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1],
    #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1]]

private theorem boundaryB1 :
    (boundary (joinEdge edgesB) 1).submatrix indexB1 indexB2 = DB1 := by
  change incidence facesB1 facesB2 = DB1
  have h : ∀ i : Fin 20, ∀ j : Fin 20,
      incidence facesB1 facesB2 i j = DB1 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext fun i => funext (h i)

private def DB2 : Matrix (Fin 20) (Fin 7) ℤ :=
  table #[
    #[-1, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0],
    #[0, -1, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0],
    #[0, 0, -1, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0],
    #[-1, -1, -1, 0, 0, 0, 0],
    #[0, 0, 0, -1, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 0, -1, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, -1, 0],
    #[0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, -1, -1, -1, 0],
    #[0, 0, 0, 0, 0, 0, -1],
    #[0, 0, 0, 0, 0, 0, 1],
    #[1, 0, 0, 1, 0, 0, -1],
    #[0, 0, 0, 0, 0, 0, 1],
    #[0, 1, 0, 0, 1, 0, 0],
    #[0, 0, 1, 0, 0, 1, 0]]

private theorem boundaryB2 :
    (boundary (joinEdge edgesB) 2).submatrix indexB2 indexB3 = DB2 := by
  change incidence facesB2 facesB3 = DB2
  have h : ∀ i : Fin 20, ∀ j : Fin 7,
      incidence facesB2 facesB3 i j = DB2 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext fun i => funext (h i)

private def DB3 : Matrix (Fin 7) (Fin 0) ℤ :=
  table #[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[]]

private theorem boundaryB3 :
    (boundary (joinEdge edgesB) 3).submatrix indexB3 indexB4 = DB3 := by
  change incidence facesB3 facesB4 = DB3
  have h : ∀ i : Fin 7, ∀ j : Fin 0,
      incidence facesB3 facesB4 i j = DB3 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact funext fun i => funext (h i)

private def LB0 : Matrix (Fin 8) (Fin 8) ℤ :=
  table #[
    #[5, 0, -1, 0, -1, -1, -1, -1],
    #[0, 5, -1, 0, -1, -1, -1, -1],
    #[-1, -1, 5, -1, 0, 0, -1, -1],
    #[0, 0, -1, 3, 0, 0, -1, -1],
    #[-1, -1, 0, 0, 4, 0, -1, -1],
    #[-1, -1, 0, 0, 0, 4, -1, -1],
    #[-1, -1, -1, -1, -1, -1, 7, -1],
    #[-1, -1, -1, -1, -1, -1, -1, 7]]

private theorem laplacianB0 :
    ((laplacian (joinEdge edgesB) 0).submatrix indexB0 indexB0).charpoly =
      LB0.charpoly := by
  rw [laplacian_zero_submatrix indexB0 indexB1, boundaryB0]
  have h : ∀ i j : Fin 8, (DB0 * DB0ᵀ) i j = LB0 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact congrArg Matrix.charpoly (funext fun i => funext (h i))

private def LB1 : Matrix (Fin 20) (Fin 20) ℤ :=
  table #[
    #[4, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 4, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 1, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 4, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 1, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    #[-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 1, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]]

private theorem laplacianB1 :
    ((laplacian (joinEdge edgesB) 1).submatrix indexB1 indexB1).charpoly =
      LB1.charpoly := by
  rw [laplacian_succ_submatrix indexB0 indexB1 indexB2, boundaryB0, boundaryB1]
  have h : ∀ i j : Fin 20, (DB0ᵀ * DB0 + DB1 * DB1ᵀ) i j = LB1 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact congrArg Matrix.charpoly (funext fun i => funext (h i))

private def LB2 : Matrix (Fin 20) (Fin 20) ℤ :=
  table #[
    #[4, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    #[0, 4, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    #[1, 0, 4, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 0],
    #[-1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0],
    #[0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 1],
    #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 1, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 5, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 5]]

private theorem laplacianB2 :
    ((laplacian (joinEdge edgesB) 2).submatrix indexB2 indexB2).charpoly =
      LB2.charpoly := by
  rw [laplacian_succ_submatrix indexB1 indexB2 indexB3, boundaryB1, boundaryB2]
  have h : ∀ i j : Fin 20, (DB1ᵀ * DB1 + DB2 * DB2ᵀ) i j = LB2 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact congrArg Matrix.charpoly (funext fun i => funext (h i))

private def LB3 : Matrix (Fin 7) (Fin 7) ℤ :=
  table #[
    #[4, 1, 1, 1, 0, 0, -1],
    #[1, 4, 1, 0, 1, 0, 0],
    #[1, 1, 4, 0, 0, 1, 0],
    #[1, 0, 0, 4, 1, 1, -1],
    #[0, 1, 0, 1, 4, 1, 0],
    #[0, 0, 1, 1, 1, 4, 0],
    #[-1, 0, 0, -1, 0, 0, 4]]

private theorem laplacianB3 :
    ((laplacian (joinEdge edgesB) 3).submatrix indexB3 indexB3).charpoly =
      LB3.charpoly := by
  rw [laplacian_succ_submatrix indexB2 indexB3 indexB4, boundaryB2, boundaryB3]
  have h : ∀ i j : Fin 7, (DB2ᵀ * DB2 + DB3 * DB3ᵀ) i j = LB3 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact congrArg Matrix.charpoly (funext fun i => funext (h i))

private def P0 : Matrix (Fin 8) (Fin 8) ℤ :=
  table #[
    #[-5, -5, 3, 1, 5, 5, 1, 1],
    #[1, 1, 7, -3, -1, -1, 1, 1],
    #[1, 6, 7, -2, -4, -4, 1, 1],
    #[3, -2, -5, 4, 2, 2, 1, 1],
    #[2, 2, -4, 2, -2, 4, 1, 1],
    #[2, 2, -4, 2, 4, -2, 1, 1],
    #[2, 2, 2, 2, 2, 2, -4, -2],
    #[0, 0, 0, 0, 0, 0, 4, 2]]

private def R0 : Matrix (Fin 8) (Fin 8) ℤ :=
  table #[
    #[-35, 55, -35, 25, -5, -5, 25, 25],
    #[1, -17, 7, -53, 31, 31, 25, 25],
    #[7, 1, 19, 19, -23, -23, 25, 25],
    #[19, -83, 73, 73, -41, -41, 25, 25],
    #[4, 22, -32, -32, -6, 44, 25, 25],
    #[4, 22, -32, -32, 44, -6, 25, 25],
    #[-50, -50, -50, -50, -50, -50, 100, 250],
    #[100, 100, 100, 100, 100, 100, -200, -350]]

private theorem spectrum0 :
    (laplacian (joinEdge edgesA) 0).charpoly = (laplacian (joinEdge edgesB) 0).charpoly := by
  rw [← charpoly_reindexed indexA0, ← charpoly_reindexed indexB0, laplacianA0, laplacianB0]
  exact certificate_from_entries LA0 LB0 P0 R0 300 (by decide)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)

private def P1 : Matrix (Fin 20) (Fin 20) ℤ :=
  table #[
    #[0, -6, -2, -1, -5, -8, 2, -2, 3, -1, 4, -4, 0, -2, -6, 2, 6, 2, 6, 0],
    #[-6, 2, -2, -1, -3, 0, -8, -4, 5, -1, 2, 0, 4, -4, -8, 0, 4, 0, 4, 0],
    #[-4, 0, -6, 0, -6, -4, -4, -2, 0, -6, 2, 0, 6, 4, 6, 2, -2, -6, 2, 0],
    #[-4, -6, 0, 0, -6, -4, -2, -4, 0, -6, 2, 0, 6, 4, 6, -6, 2, 2, -2, 0],
    #[6, 2, 2, 6, 7, 6, 2, 2, 4, 7, -4, -6, -11, 0, 3, -2, -3, -2, -3, -4],
    #[6, 5, 5, -3, 3, 6, 5, 5, -3, 3, -2, 1, -9, -1, 1, 3, -3, 3, -3, 4],
    #[-2, -4, -2, 6, 2, 0, 2, -4, -4, -4, 0, 0, 2, -2, -4, 4, 0, -4, 4, 0],
    #[-2, -2, -4, 6, 2, 0, -4, 2, -4, -4, 0, 0, 2, -2, -4, -4, 4, 4, 0, 0],
    #[-4, 4, 4, -2, 3, -4, 4, 4, 2, 3, 0, 2, 5, 6, -1, -4, -5, -4, -5, -4],
    #[0, 1, 1, -1, 1, 0, 1, 1, -1, 1, -6, 5, 3, 3, -3, -3, -5, -3, -5, 4],
    #[6, -4, 0, 0, 2, -4, 2, -2, 2, 0, -2, 4, 4, -2, -2, -2, -2, -2, -2, 0],
    #[6, 6, 6, 2, -1, -6, -6, -6, 0, 2, 8, 2, 9, -8, -6, 2, -2, 2, -2, -4],
    #[3, 8, 8, 3, -1, -9, -4, -4, 0, -4, 12, -3, -1, -4, -2, 2, 0, 2, 0, 4],
    #[-4, -8, -8, -2, -1, 8, 4, 4, 2, -4, 4, -2, -3, -6, 0, 4, 4, 4, 4, -4],
    #[-1, -12, -12, 1, -3, 11, 0, 0, 4, 0, -4, 1, 3, -6, -4, 0, -2, 0, -2, 4],
    #[-2, 0, -4, -2, -4, -2, 0, -4, -4, -4, -4, 2, 0, 4, 2, -2, 4, 2, 2, -4],
    #[-4, -2, 0, 0, -4, -4, -2, 0, 0, -4, 0, -2, -2, 4, 0, 2, -2, -4, 4, 4],
    #[-2, -4, 0, -2, -4, -2, -4, 0, -4, -4, -4, 2, 0, 4, 2, 2, 2, -2, 4, -4],
    #[-4, 0, -2, 0, -4, -4, 0, -2, 0, -4, 0, -2, -2, 4, 0, -4, 4, 2, -2, 4],
    #[0, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0, -2, 0, -2, 0, -2, 0, -2, 0, 0]]

private def R1 : Matrix (Fin 20) (Fin 20) ℤ :=
  table #[
    #[-35032, 406420, 214440, 119640, -132268, 1111554, 222012, 316812, 780056, -1730628, 631052, -171835, -39762, -798937, 607248, 161492, 25794, 161492, 25794, 0],
    #[205112, 136540, 277800, 126120, 160988, 104166, 8388, 46308, -211096, 580788, -163372, 50015, -90198, 193637, -310608, 16988, -142074, -210532, -142074, 0],
    #[205112, 136540, 78720, 325200, 160988, 104166, 93708, -39012, -211096, 580788, -163372, 50015, -90198, 193637, -310608, -210532, -142074, 16988, -142074, 0],
    #[940944, -403320, 184320, 184320, 511656, -1257708, -242424, -242424, -866352, 3078456, -1344264, -651870, 1173324, 668694, -357696, 168936, -1318188, 168936, -1318188, -189600],
    #[-1351632, 424920, -286560, -286560, -611568, 1374804, 401112, 401112, 912456, -3824928, 1776552, 926190, -1678212, -731862, 213048, -389808, 1815444, -389808, 1815444, 0],
    #[104008, 362180, 119640, 214440, -50108, 684954, 222012, 127212, 615736, -877428, 68572, -454655, 386838, -598277, 607248, 243652, -400806, 243652, -400806, 0],
    #[533752, -97300, 183000, 220920, 243148, -322434, 8388, -143292, -375416, 1433988, -536252, -232805, 336402, 394297, -310608, 99148, -568674, -128372, -568674, 0],
    #[533752, -97300, 268320, 135600, 243148, -322434, -190692, 55788, -375416, 1433988, -536252, -232805, 336402, 394297, -310608, -128372, -568674, 99148, -568674, 0],
    #[-54456, 293460, 184320, 184320, 108756, 370482, 56196, 56196, -60552, -177924, 347916, 271245, -511746, 148479, -300816, -233964, 310002, -233964, 310002, -189600],
    #[629688, -688980, -286560, -286560, 132612, -1675386, -466308, -466308, -575904, 2275452, -1318668, -821685, 1428858, 271833, 156168, 354372, -1234746, 354372, -1234746, 0],
    #[404784, -294840, -236880, -236880, -111384, -710748, -207144, -207144, 516528, 335736, -699624, -1285830, 1925244, -515106, 1057824, 697896, -1304028, 697896, -1304028, 0],
    #[1182576, -810120, -184320, -184320, 398424, -2458452, -667656, -667656, -953808, 4353864, -1992696, -1661250, 2770356, 734346, 130176, 741144, -2397972, 741144, -2397972, -189600],
    #[-392688, 523080, 286560, 286560, -203712, 1355436, 395208, 395208, 433704, -1919952, 915768, 732810, -1393308, -396258, -156168, -425472, 914796, -425472, 914796, 0],
    #[-517848, 478500, -73440, -73440, -463452, 1450266, 370548, 370548, 1455384, -3342612, 996348, -147855, -219498, -1345653, 1100592, 250788, 505626, 250788, 505626, -189600],
    #[148824, -309060, 47520, 47520, 168276, -774738, -221364, -221364, -753792, 1459116, -457884, 28335, 55314, 592869, -563256, -160044, -230418, -160044, -230418, 0],
    #[-775608, 220740, 39360, -150240, -277692, 947706, 336468, 146868, 212664, -1955892, 996348, 1094865, -1606218, -102933, -286128, -653052, 1260666, -273852, 1639866, -189600],
    #[482904, 25020, 195360, 43680, 114996, -282258, 21516, -130164, -150432, 862956, -457884, -575025, 651474, -10491, 32904, -97164, -1153938, 433716, -395538, 0],
    #[-775608, 220740, -150240, 39360, -277692, 947706, 146868, 336468, 212664, -1955892, 996348, 1094865, -1606218, -102933, -286128, -273852, 1639866, -653052, 1260666, -189600],
    #[482904, 25020, 43680, 195360, 114996, -282258, -130164, 21516, -150432, 862956, -457884, -575025, 651474, -10491, 32904, 433716, -395538, -97164, -1153938, 0],
    #[0, 0, 0, 0, -94800, 0, 0, 0, -94800, 0, 0, -94800, 0, -94800, 0, -94800, 0, -94800, 0, 0]]

private theorem spectrum1 :
    (laplacian (joinEdge edgesA) 1).charpoly = (laplacian (joinEdge edgesB) 1).charpoly := by
  rw [← charpoly_reindexed indexA1, ← charpoly_reindexed indexB1, laplacianA1, laplacianB1]
  exact certificate_from_entries LA1 LB1 P1 R1 2275200 (by decide)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)

private def P2 : Matrix (Fin 20) (Fin 20) ℤ :=
  table #[
    #[-8, 2, 1, 8, 13, 20, -18, -13, 1, 8, 7, -4, -5, -12, -3, -3, 0, 6, 12, 12],
    #[5, -11, -7, -8, 5, 4, 0, 13, 14, 1, -7, -11, -19, 9, 6, -3, 6, 15, -15, -15],
    #[-2, 8, 7, 14, -5, 2, -12, -7, -5, -10, 1, 2, 13, -6, -15, -3, 24, -6, 0, 0],
    #[11, 13, 5, 4, -7, -8, -12, 1, -22, -5, -7, 7, 5, 9, 12, 9, -18, 27, -3, -3],
    #[2, 10, -10, 10, 8, -2, -12, 10, 8, -14, 2, 4, 8, -12, 12, 0, 12, -6, 6, 12],
    #[-14, -10, 10, 2, 4, -4, 12, 2, -2, -10, 4, 8, -14, 12, -12, 0, -12, -18, 6, 0],
    #[10, 8, 4, -1, -14, 11, -12, 2, 10, 8, 7, -10, 1, -12, 12, 0, 12, -6, 12, 6],
    #[2, -2, -4, -8, 2, -2, 12, -14, -10, 16, -10, -2, 8, 12, -12, 0, -12, -18, 0, 6],
    #[-6, -12, 0, -3, 0, -3, -24, -12, -18, -6, -9, -6, -9, -24, 0, 12, 30, -6, 15, 15],
    #[-4, -2, -16, -11, 2, -5, 0, -2, 14, -2, 11, 16, -1, -12, -6, -12, 6, 0, 0, 6],
    #[10, -4, -14, 2, 4, -16, 18, -4, -2, 8, 10, 2, 4, -12, 6, 6, 6, 6, -6, -12],
    #[-12, 0, 6, -6, -12, -12, 0, 6, 12, 12, 0, -6, 12, -12, -6, -12, 6, 0, 6, 0],
    #[-6, -12, 12, -12, -6, 6, 18, 12, 6, -6, 0, 0, 6, -12, 6, 6, 6, 6, -12, -6],
    #[6, 0, -12, -15, -12, -15, -6, 18, 12, 0, -3, 0, -3, -6, 18, -6, 0, 0, 9, 9],
    #[6, -6, -12, -6, 0, 6, 6, 6, 6, 0, 6, -12, -6, 6, -12, 0, 24, -12, -12, -12],
    #[-6, -12, 0, 12, 12, 24, -12, 0, 0, 6, 0, -6, -12, 0, 6, 12, -24, 12, 12, 12],
    #[-6, 9, -6, 6, -6, 6, 15, 0, -3, 0, -6, 0, -6, 12, -36, -12, 24, -9, -18, -18],
    #[-18, -9, 12, -6, 12, -6, -3, -18, 9, 12, 12, 12, 12, 0, -6, -6, -36, 21, 12, 12],
    #[12, 6, 0, 0, 6, 18, 12, 6, 0, -6, -6, 0, 12, 12, 12, 6, -6, 0, -6, -6],
    #[12, 6, 6, 18, 0, 0, 12, 6, 0, 0, 12, -6, -6, 12, 12, 6, -6, 0, -6, -6]]

private def R2 : Matrix (Fin 20) (Fin 20) ℤ :=
  table #[
    #[21741692, 10954540, 26969464, 3749084, 5281200, 13328550, 9039600, 15207750, -15355704, -23034156, 17983926, -26792556, 16104726, 29553108, -1349428, -4386656, 4220814, 6817590, -12617904, -12617904],
    #[-313156, -3642320, -9498152, -627712, 8100000, -2057400, 6220800, -2997000, -2014428, -10082292, 430632, -8203092, 1370232, -183144, 211004, -4502192, 7573098, 5392530, -5384028, -5384028],
    #[8444932, 11012990, 8152844, 8410414, 6951150, 11811825, 8527950, 11196225, -1915134, -2173026, 4777371, -1222626, 7920171, 1882218, -1858088, -3385576, 438594, 2266290, -2388984, -282984],
    #[-3837264, 334320, 2918112, -2232528, -2581200, -2203200, -3315600, -745200, 1299168, 5185152, -952992, 5077152, -3253392, -3019536, -3893424, 4323552, -1622088, -3467880, 1720368, 5089968],
    #[11681332, 10595390, 4916444, 8828014, 10407150, 12135825, 5071950, 10872225, -1915134, -3101826, 6980571, -293826, 5716971, 1882218, 1378312, -3803176, 438594, 2266290, -282984, -2388984],
    #[129936, -1753680, -1049088, -144528, -4255200, -1215000, -1641600, -1733400, 1299168, 6016752, -2783592, 4245552, -1422792, -3019536, 73776, 2235552, -1622088, -3467880, 5089968, 1720368],
    #[5540652, -4701060, 3246984, -7252596, -2106000, -2579850, -2106000, -2579850, -2395224, -13631436, 4951206, -13631436, 4951206, 16268148, -2293668, -2551536, 7733934, 6349590, -1763424, -1763424],
    #[8704568, 10794460, 5655856, 15798236, 9039600, 15207750, 5281200, 13328550, -32916, 7558176, 4215654, 11316576, 6094854, -1092468, 3528488, 2184976, -1228344, -3056040, 2704884, 2704884],
    #[-8741136, 1519680, -2133312, -5518272, 6220800, -2997000, 8100000, -2057400, -1720368, -7139952, 1098792, -9019152, 159192, -771264, -2788176, 478848, 5412888, 7258680, -5089968, -5089968],
    #[-7932992, 13254110, -9819964, 18058366, 7264350, 9932625, 8214750, 13075425, 13407654, 31864506, -5232501, 33441306, -5848101, -28763358, -320972, 5587256, -5010564, -7607340, 12933804, 15039804],
    #[1097956, -4108480, -3080248, 2481712, -2894400, -324000, -3002400, -2624400, 1593228, 6561492, -3103632, 5827092, -1645632, -3607656, 6470596, -300208, -3782298, -1601730, 2014428, 5384028],
    #[-11169392, 13671710, -6583564, 17640766, 6335550, 12135825, 9143550, 10872225, 13407654, 35320506, -4908501, 29985306, -6172101, -28763358, -3557372, 6004856, -5010564, -7607340, 15039804, 12933804],
    #[-2869244, -2020480, 886952, 393712, -2062800, -2154600, -3834000, -793800, 1593228, 4887492, -2115432, 7501092, -2633832, -3607656, 2503396, 1787792, -3782298, -1601730, 5384028, 2014428],
    #[-13616980, 305500, -11181560, 3592940, -2106000, -2579850, -2106000, -2579850, 13963560, 19954740, -10900890, 19954740, -10900890, -16449420, 2435420, 3287440, -1567410, -707850, 14595360, 14595360],
    #[-13808860, -4269200, -15987920, -2067520, -8318700, -8739900, -8318700, -8739900, 12650820, 23794680, -13459680, 23794680, -13459680, -22563840, -2179060, 2201680, -8889270, -9658350, 14230320, 14230320],
    #[-17060108, 1280240, -14482936, 5303584, 13057200, 421200, 13057200, 421200, 7104396, 4165044, -1950624, 4165044, -1950624, -17578392, 2577172, 4023344, 5546814, 5881590, -477204, -477204],
    #[-6465056, 5213780, -6181552, 6685588, 2106000, 2579850, 2106000, 2579850, 12922572, 17490408, -4896918, 17490408, -4896918, -12893244, 283504, 1471808, 434148, -615420, 12290772, 12290772],
    #[3864328, -764140, 3722576, -1500044, -631800, -1842750, -631800, -1842750, -90636, -8429304, 3369834, -8429304, 3369834, 11869572, -141752, -735904, 6574776, 7099560, -511836, -511836],
    #[5338528, -27040, 5196776, -762944, -737100, 6212700, 3474900, -1790100, 14664, -9798204, 7739784, -5586204, -263016, 12817272, -141752, -735904, 5627076, 6151860, 4542564, -4723836],
    #[5338528, -27040, 5196776, -762944, 3474900, -1790100, -737100, 6212700, 14664, -5586204, -263016, -9798204, 7739784, 12817272, -141752, -735904, 5627076, 6151860, -4723836, 4542564]]

private theorem spectrum2 :
    (laplacian (joinEdge edgesA) 2).charpoly = (laplacian (joinEdge edgesB) 2).charpoly := by
  rw [← charpoly_reindexed indexA2, ← charpoly_reindexed indexB2, laplacianA2, laplacianB2]
  exact certificate_from_entries LA2 LB2 P2 R2 146577600 (by decide)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)

private def P3 : Matrix (Fin 7) (Fin 7) ℤ :=
  table #[
    #[0, 1, 5, 7, 0, -4, -3],
    #[4, 1, -3, -1, 4, 8, 1],
    #[0, 6, 0, 4, 0, 2, -2],
    #[4, -2, 4, 0, 4, 2, -2],
    #[4, 0, 2, -2, 4, -2, 0],
    #[0, 4, 2, 2, -4, 2, 0],
    #[-8, 0, 4, 4, 4, 0, 4]]

private def R3 : Matrix (Fin 7) (Fin 7) ℤ :=
  table #[
    #[10, 10, -10, -8, 8, 6, -4],
    #[-6, -4, 11, -2, 8, 3, 1],
    #[-4, -6, -1, 10, 2, 9, 3],
    #[16, 12, -8, -10, -2, 0, 0],
    #[-2, 0, 7, 2, 4, -9, 3],
    #[-4, 2, 1, 8, -8, 3, 1],
    #[10, 14, -18, -18, 12, 12, 4]]

private theorem spectrum3 :
    (laplacian (joinEdge edgesA) 3).charpoly = (laplacian (joinEdge edgesB) 3).charpoly := by
  rw [← charpoly_reindexed indexA3, ← charpoly_reindexed indexB3, laplacianA3, laplacianB3]
  exact certificate_from_entries LA3 LB3 P3 R3 72 (by decide)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)

private theorem charpoly_above_three {X : OMA.S_mo_498158.Complex} (h : PureThree X)
    (k : ℕ) (hk : 4 ≤ k) : (laplacian X k).charpoly = 1 := by
  let : IsEmpty (Face X k) := ⟨fun s => by
    obtain ⟨t, _, ht, hs⟩ := h.2 s.val s.property.1
    have hc := Finset.card_le_card hs
    rw [s.property.2, ht] at hc
    omega⟩
  exact Matrix.det_isEmpty

theorem spectrum (k : ℕ) :
    (laplacian (joinEdge edgesA) k).charpoly = (laplacian (joinEdge edgesB) k).charpoly := by
  rcases k with _ | _ | _ | _ | k
  · exact spectrum0
  · exact spectrum1
  · exact spectrum2
  · exact spectrum3
  · rw [charpoly_above_three pureA _ (by omega), charpoly_above_three pureB _ (by omega)]

end MO498158
theorem OMA.solution : type_of% @OMA.S_mo_498158.main := by
  exact ⟨⟨MO498158.pureA, MO498158.connectedA, MO498158.simplyConnected_joinEdge (by decide)⟩,
    ⟨MO498158.pureB, MO498158.connectedB, MO498158.simplyConnected_joinEdge (by decide)⟩,
    MO498158.not_isomorphic, MO498158.spectrum⟩
