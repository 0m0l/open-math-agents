import OMAStatements.S_mo_512496

/-!
# Spanning trees on twins of Aztec diamond graphs

For the ordinary two-label graph, splitting functions into symmetric and alternating
parts separates its Laplacian into the unordered action and an alternating tensor
derivation of the path Laplacian. The unordered action is a weighted symmetric tensor
derivation on the shorter path. The cosine spectrum and the matrix-tree theorem give
the two factors in the ordinary tree count.

The signed tensor action preserves three sets of ordered pairs according to whether
their letters are equal, opposite, or have distinct absolute values. A rank-three
correction acts on the constants of these blocks. Its determinant uses the one-letter
tree counts, one for a path and four for a graph with one four-cycle. The matrix
determinant lemma gives the signed formulas in the statement.
-/


/- Adapted from Carles Marín, formalizations, commit 6dace345f767287c2b7348e7f6685d696de91280.
   Module imports are consolidated for the standalone proof file. -/

/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/


/-!
# The Cauchy–Binet formula

For a rectangular pair `A : Matrix m n R`, `B : Matrix n m R` over a commutative ring,
the determinant of the (square) product `A * B` is the sum, over all `Fintype.card m`-element
subsets `S` of `n`, of the products of the two maximal minors selected by `S`:

`det (A * B) = ∑ S, det (A.submatrix e.symm (S.orderEmbOfFin _)) *
  det (B.submatrix (S.orderEmbOfFin _) e.symm)`

where `e : m ≃ Fin (Fintype.card m)` is the canonical enumeration and `S.orderEmbOfFin`
enumerates `S` in increasing order. If `Fintype.card m > Fintype.card n` the sum is empty and
the determinant vanishes; if `m ≃ n` the formula reduces to `det_mul`.

## Main results

* `Matrix.det_mul_eq_sum_det_submatrix_mul_prod`: the Leibniz-type expansion of `det (A * B)`
  over *all* index functions `g : m → n`, with the column-minor `det (A.submatrix id g)`
  weighted by `∏ i, B (g i) i`.
* `Matrix.det_mul_cauchyBinet`: the Cauchy–Binet formula.

## Implementation notes

The proof expands `det (A * B)` over all functions `g : m → n`
(`det_mul_eq_sum_det_submatrix_mul_prod`), discards the non-injective `g` (a repeated column),
and groups the injective ones by their image `S`: summing over the `(Fintype.card m)!`
relabellings of the columns of one minor reassembles the determinant of the other
(`Matrix.fiberSum`). A linear order on `n` is required only to name the sorted minors.
-/


open Equiv Finset

namespace Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- Leibniz-type expansion of the determinant of a product: `det (A * B)` is the sum, over
*all* index functions `g : m → n`, of the column-minor `det (A.submatrix id g)` weighted by
`∏ i, B (g i) i`. This is the Cauchy–Binet formula before grouping the functions `g` by their
image. -/
theorem det_mul_eq_sum_det_submatrix_mul_prod (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ g : m → n, (A.submatrix id g).det * ∏ i, B (g i) i := by
  conv_lhs => rw [det_apply']
  simp_rw [mul_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id_eq, Finset.prod_mul_distrib]
  ring

omit [Fintype n] in
/-- For a fixed column indexing `φ : Fin (card m) → n`, summing the summand of
`det_mul_eq_sum_det_submatrix_mul_prod` over all relabellings `π` of those columns rebuilds the
product of the two minors: the `A`-minor carries `sign π`, and summing the plain `B`-products
against that sign reconstructs the `B`-determinant. Holds for any `φ`. -/
private theorem fiberSum (A : Matrix m n R) (B : Matrix n m R)
    (φ : Fin (Fintype.card m) → n) :
    ∑ π : Equiv.Perm (Fin (Fintype.card m)),
        (A.submatrix id fun j => φ (π (Fintype.equivFin m j))).det
          * ∏ i, B (φ (π (Fintype.equivFin m i))) i
      = (A.submatrix (Fintype.equivFin m).symm φ).det
          * (B.submatrix φ (Fintype.equivFin m).symm).det := by
  set e := Fintype.equivFin m
  have hA : ∀ π : Equiv.Perm (Fin (Fintype.card m)),
      (A.submatrix id fun j => φ (π (e j))).det
        = ((Equiv.Perm.sign π : ℤ) : R) * (A.submatrix e.symm φ).det := by
    intro π
    have e1 : (A.submatrix id fun j => φ (π (e j)))
        = ((A.submatrix e.symm φ).submatrix id ⇑π).submatrix ⇑e ⇑e := by
      ext i j; simp [submatrix_apply]
    rw [e1, Matrix.det_submatrix_equiv_self e, det_permute']
  have hB : ∀ π : Equiv.Perm (Fin (Fintype.card m)),
      (∏ i, B (φ (π (e i))) i) = ∏ a, B (φ (π a)) (e.symm a) :=
    fun π => Fintype.prod_equiv e _ _ fun i => by simp
  simp_rw [hA, hB]
  rw [det_apply' (B.submatrix φ e.symm), Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [submatrix_apply]
  ring

section Regroup

variable [LinearOrder n]

omit [DecidableEq m] [Fintype n] in
private theorem card_image_univ {g : m → n} (hg : Function.Injective g) :
    (Finset.image g Finset.univ).card = Fintype.card m := by
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ]

/-- The permutation of `Fin (card m)` recovered from an injective `g : m → n`: it relabels the
sorted image `S = image g` so that `S.orderEmbOfFin ∘ cbPerm ∘ equivFin = g`. -/
private noncomputable def cbPerm {g : m → n} (hg : Function.Injective g) :
    Equiv.Perm (Fin (Fintype.card m)) :=
  Equiv.ofBijective
    (fun a => ((Finset.image g Finset.univ).orderIsoOfFin (card_image_univ hg)).symm
      ⟨g ((Fintype.equivFin m).symm a), Finset.mem_image_of_mem g (Finset.mem_univ _)⟩)
    (Function.Injective.bijective_of_finite (by
      intro a b hab
      have h3 := ((Finset.image g Finset.univ).orderIsoOfFin
        (card_image_univ hg)).symm.injective hab
      exact (Fintype.equivFin m).symm.injective (hg (Subtype.ext_iff.mp h3))))

omit [DecidableEq m] [Fintype n] in
private theorem cbPerm_spec {g : m → n} (hg : Function.Injective g) (j : m) :
    (Finset.image g Finset.univ).orderEmbOfFin (card_image_univ hg)
      (cbPerm hg (Fintype.equivFin m j)) = g j := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp only [cbPerm, Equiv.ofBijective_apply, Equiv.symm_apply_apply,
    OrderIso.apply_symm_apply]

omit [DecidableEq m] [Fintype n] in
private theorem image_comp_orderEmbOfFin (S : Finset n) (hS : S.card = Fintype.card m)
    (π : Equiv.Perm (Fin (Fintype.card m))) :
    Finset.image (fun j => S.orderEmbOfFin hS (π (Fintype.equivFin m j))) Finset.univ = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact S.orderEmbOfFin_mem hS _
  · intro hx
    have hx' : x ∈ Finset.image (S.orderEmbOfFin hS) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]; exact hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx'
    obtain ⟨a, ha⟩ := hx'
    exact ⟨(Fintype.equivFin m).symm (π.symm a), by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ha⟩

/-- **The Cauchy–Binet formula.** The determinant of `A * B`, for a rectangular pair
`A : Matrix m n R` and `B : Matrix n m R`, is the sum over all `Fintype.card m`-element
subsets `S` of `n` of the product of the two maximal minors with columns (resp. rows)
selected by `S` in increasing order. -/
theorem det_mul_cauchyBinet (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det =
      ∑ S : {s : Finset n // s.card = Fintype.card m},
        (A.submatrix (Fintype.equivFin m).symm (S.1.orderEmbOfFin S.2)).det *
        (B.submatrix (S.1.orderEmbOfFin S.2) (Fintype.equivFin m).symm).det := by
  classical
  rw [det_mul_eq_sum_det_submatrix_mul_prod]
  simp_rw [← fiberSum A B]
  rw [Finset.sum_sigma']
  have hvanish : ∀ g : m → n, ¬ Function.Injective g →
      (A.submatrix id g).det * ∏ i, B (g i) i = 0 := by
    intro g hg
    rw [Function.not_injective_iff] at hg
    obtain ⟨a, b, hgab, hab⟩ := hg
    rw [det_zero_of_column_eq hab fun x => by simp [submatrix_apply, hgab], zero_mul]
  rw [← Finset.sum_subset (Finset.filter_subset (fun g => Function.Injective g) Finset.univ)
    (fun g _ hgf => hvanish g fun hinj => hgf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩))]
  symm
  refine Finset.sum_bij
    (fun p _ => fun j => p.1.1.orderEmbOfFin p.1.2 (p.2 (Fintype.equivFin m j)))
    ?hi ?inj ?surj ?h
  case hi =>
    intro p _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    exact (Fintype.equivFin m).injective
      (p.2.injective ((p.1.1.orderEmbOfFin p.1.2).injective hab))
  case inj =>
    rintro ⟨⟨S1, hS1⟩, π1⟩ _ ⟨⟨S2, hS2⟩, π2⟩ _ heq
    dsimp only at heq
    have hSeq : S1 = S2 := by
      rw [← image_comp_orderEmbOfFin S1 hS1 π1, ← image_comp_orderEmbOfFin S2 hS2 π2, heq]
    subst hSeq
    have hπ : π1 = π2 := by
      refine Equiv.ext fun a => ?_
      have h3 := congrFun heq ((Fintype.equivFin m).symm a)
      simp only [Equiv.apply_symm_apply] at h3
      exact (S1.orderEmbOfFin hS1).injective h3
    rw [hπ]
  case surj =>
    intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨⟨⟨Finset.image g Finset.univ, card_image_univ hg.2⟩, cbPerm hg.2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    funext j
    exact cbPerm_spec hg.2 j
  case h =>
    intro p _
    rfl

end Regroup

end Matrix

/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/


/-!
# Oriented incidence matrix

This file defines the oriented incidence matrix `G.orientedIncMatrix R` of a simple graph `G`
over a linearly ordered vertex type, and proves the Gram factorization

`G.orientedIncMatrix R * (G.orientedIncMatrix R)ᵀ = G.lapMatrix R`,

the standard factorization of the graph Laplacian `D - A`. This complements the unoriented
`G.incMatrix R`, whose Gram matrix is the signless Laplacian `D + A`
(`incMatrix_mul_transpose_diag` ff.): the signs are what produce the Laplacian.

## Main definitions

* `SimpleGraph.orientedIncMatrix`: the `α × Sym2 α` matrix with, in the column of an edge
  `e = s(u, w)` with `u < w`, entry `+1` at row `w` (the larger endpoint), `-1` at row `u`,
  and `0` elsewhere; columns of non-edges are zero.

## Main results

* `SimpleGraph.orientedIncMatrix_mul_transpose`: `N * Nᵀ = D - A`.

## Implementation notes

The orientation (each edge points from its smaller to its larger endpoint) is induced by the
linear order on the vertex type. Any orientation yields the same Gram matrix, since each edge
contributes `(±1)²` to a diagonal entry and `(+1) * (-1)` to an off-diagonal one.
-/


open Finset Matrix Sym2

namespace SimpleGraph

variable (R : Type*) {α : Type*} (G : SimpleGraph α)

/-- The oriented incidence matrix: for an edge `e` incident to `v`, the entry is `+1` if `v` is
the larger endpoint of `e` and `-1` if it is the smaller one; entries vanish off the incidence
set. -/
def orientedIncMatrix [Zero R] [One R] [Neg R] [LinearOrder α] [DecidableRel G.Adj] :
    Matrix α (Sym2 α) R :=
  .of fun v e => if e ∈ G.incidenceSet v then (if v = e.sup then 1 else -1) else 0

variable {R}

section Ring

variable [Ring R] [LinearOrder α] [DecidableRel G.Adj] {u v w : α} {e : Sym2 α}

theorem orientedIncMatrix_apply :
    G.orientedIncMatrix R v e
      = if e ∈ G.incidenceSet v then (if v = e.sup then 1 else -1) else 0 := rfl

theorem orientedIncMatrix_of_notMem_incidenceSet (h : e ∉ G.incidenceSet v) :
    G.orientedIncMatrix R v e = 0 := by
  rw [orientedIncMatrix_apply, if_neg h]

/-- On its incidence set the oriented entry squares to `1`, so the square of any entry is the
corresponding unoriented incidence entry. -/
theorem orientedIncMatrix_mul_self :
    G.orientedIncMatrix R v e * G.orientedIncMatrix R v e = G.incMatrix R v e := by
  rw [orientedIncMatrix_apply, incMatrix_apply']
  by_cases h : e ∈ G.incidenceSet v
  · rw [if_pos h, if_pos h]
    by_cases hs : v = e.sup <;> simp [hs]
  · simp [h]

/-- The two endpoints of an edge carry opposite signs: the product of the oriented entries of
`u ≠ w` at their common edge `s(u, w)` is `-1`. -/
theorem orientedIncMatrix_apply_mul_apply_of_adj (hadj : G.Adj u w) :
    G.orientedIncMatrix R u s(u, w) * G.orientedIncMatrix R w s(u, w) = -1 := by
  have hne : u ≠ w := hadj.ne
  have hu : s(u, w) ∈ G.incidenceSet u := G.mk'_mem_incidenceSet_left_iff.2 hadj
  have hw : s(u, w) ∈ G.incidenceSet w := G.mk'_mem_incidenceSet_right_iff.2 hadj
  rw [orientedIncMatrix_apply, orientedIncMatrix_apply, if_pos hu, if_pos hw, sup_mk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : u ⊔ w = w := sup_eq_right.2 hlt.le
    rw [if_neg (fun h => hlt.ne (h.trans hs)), if_pos hs.symm]
    simp
  · have hs : u ⊔ w = u := sup_eq_left.2 hgt.le
    rw [if_pos hs.symm, if_neg (fun h => hgt.ne (h.trans hs))]
    simp

/-- The two endpoints of an edge carry cancelling signs: the column of an edge sums to zero
over its two endpoints. -/
theorem orientedIncMatrix_apply_add_apply_of_adj (hadj : G.Adj u w) :
    G.orientedIncMatrix R u s(u, w) + G.orientedIncMatrix R w s(u, w) = 0 := by
  have hne : u ≠ w := hadj.ne
  have hu : s(u, w) ∈ G.incidenceSet u := G.mk'_mem_incidenceSet_left_iff.2 hadj
  have hw : s(u, w) ∈ G.incidenceSet w := G.mk'_mem_incidenceSet_right_iff.2 hadj
  rw [orientedIncMatrix_apply, orientedIncMatrix_apply, if_pos hu, if_pos hw, sup_mk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : u ⊔ w = w := sup_eq_right.2 hlt.le
    rw [if_neg (fun h => hlt.ne (h.trans hs)), if_pos hs.symm]
    simp
  · have hs : u ⊔ w = u := sup_eq_left.2 hgt.le
    rw [if_pos hs.symm, if_neg (fun h => hgt.ne (h.trans hs))]
    simp

/-- Distinct vertices see disjoint signed columns away from their common edge: the product of
oriented entries vanishes at every `e ≠ s(u, w)`. -/
theorem orientedIncMatrix_apply_mul_apply_of_ne (hne : u ≠ w) (he : e ≠ s(u, w)) :
    G.orientedIncMatrix R u e * G.orientedIncMatrix R w e = 0 := by
  by_cases hu : e ∈ G.incidenceSet u
  · by_cases hw : e ∈ G.incidenceSet w
    · exact absurd (G.incidenceSet_inter_incidenceSet_subset hne ⟨hu, hw⟩) he
    · rw [G.orientedIncMatrix_of_notMem_incidenceSet hw, mul_zero]
  · rw [G.orientedIncMatrix_of_notMem_incidenceSet hu, zero_mul]

end Ring

section Lap

variable [Ring R] [Fintype α] [LinearOrder α] [DecidableRel G.Adj]

/-- **Laplacian factorization.** The Gram matrix of the oriented incidence matrix is the graph
Laplacian: `N * Nᵀ = D - A`. (The unoriented incidence matrix gives `D + A` instead; the signs
are what make the Laplacian.) -/
theorem orientedIncMatrix_mul_transpose :
    G.orientedIncMatrix R * (G.orientedIncMatrix R)ᵀ = G.lapMatrix R := by
  ext u w
  rw [mul_apply]
  simp_rw [transpose_apply]
  by_cases huw : u = w
  · subst huw
    simp_rw [G.orientedIncMatrix_mul_self]
    rw [sum_incMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_eq,
      adjMatrix_apply, if_neg (G.irrefl), sub_zero]
  · rw [lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_ne _ huw, adjMatrix_apply, zero_sub]
    by_cases hadj : G.Adj u w
    · rw [if_pos hadj, Finset.sum_eq_single s(u, w)
        (fun e _ he => G.orientedIncMatrix_apply_mul_apply_of_ne huw he)
        (fun he => absurd (mem_univ _) he)]
      exact G.orientedIncMatrix_apply_mul_apply_of_adj hadj
    · rw [if_neg hadj, neg_zero]
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases eq_or_ne e s(u, w) with rfl | he
      · rw [G.orientedIncMatrix_of_notMem_incidenceSet
          (fun hmem => hadj (G.mk'_mem_incidenceSet_left_iff.1 hmem)), zero_mul]
      · exact G.orientedIncMatrix_apply_mul_apply_of_ne huw he

end Lap

end SimpleGraph

/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/


/-!
# The reduced Laplacian and its Cauchy–Binet expansion

Deleting the row of a root vertex `v₀` from the oriented incidence matrix `N` of a simple graph gives
the reduced incidence matrix `N₀`, and `N₀ N₀ᵀ` is the reduced Laplacian `L₀` (the Laplacian with
the row and column of `v₀` removed). By the Cauchy–Binet formula, `det L₀` is the sum of the squares
of the maximal minors of `N₀`.

## Main definitions

* `SimpleGraph.reducedIncMatrix G R v₀`, `SimpleGraph.reducedLapMatrix G R v₀`.

## Main results

* `SimpleGraph.reducedLapMatrix_eq_mul_transpose`: `L₀ = N₀ N₀ᵀ`.
* `SimpleGraph.det_reducedLapMatrix_eq_sum_sq`: `det L₀ = ∑_S det(N₀[S])²` over the
  `(n - 1)`-subsets `S` of `Sym2 V`.
-/


open Finset Matrix Sym2

namespace SimpleGraph

/-- Linear order on unordered pairs, via the lexicographic order on `(inf, sup)`.  Scoped: this is
just the indexing device Cauchy–Binet needs, not a canonical structure. -/
scoped instance sym2LinearOrder {V : Type*} [LinearOrder V] : LinearOrder (Sym2 V) :=
  LinearOrder.lift' (fun e => toLex (e.inf, e.sup)) fun e₁ e₂ h =>
    Sym2.inf_eq_inf_and_sup_eq_sup.1 (by
      have := toLex.injective h
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩)

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)

/-- The reduced oriented incidence matrix: delete the row of the root `v₀`. -/
def reducedIncMatrix [Zero R] [One R] [Neg R] : Matrix {v // v ≠ v₀} (Sym2 V) R :=
  (G.orientedIncMatrix R).submatrix Subtype.val id

/-- The reduced Laplacian: delete row and column of the root `v₀`. -/
def reducedLapMatrix [AddGroupWithOne R] : Matrix {v // v ≠ v₀} {v // v ≠ v₀} R :=
  (G.lapMatrix R).submatrix Subtype.val Subtype.val

variable {R}

/-- Lemma 1 restricted: the reduced Laplacian is the Gram matrix of the reduced oriented
incidence matrix. -/
theorem reducedLapMatrix_eq_mul_transpose [Ring R] :
    G.reducedLapMatrix R v₀ = G.reducedIncMatrix R v₀ * (G.reducedIncMatrix R v₀)ᵀ := by
  rw [reducedLapMatrix, ← orientedIncMatrix_mul_transpose,
    submatrix_mul _ _ _ id _ Function.bijective_id, reducedIncMatrix, transpose_submatrix]

/-- **Sum-of-squared-minors identity.** Cauchy–Binet applied to `L₀ = N₀ * N₀ᵀ`: the determinant
of the reduced Laplacian is the sum, over all `(card V − 1)`-subsets `S` of `Sym2 V`, of the
square of the maximal minor of `N₀` with columns `S`. -/
theorem det_reducedLapMatrix_eq_sum_sq [CommRing R] :
    (G.reducedLapMatrix R v₀).det
      = ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v // v ≠ v₀}},
          ((G.reducedIncMatrix R v₀).submatrix
            (Fintype.equivFin {v // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2 := by
  rw [reducedLapMatrix_eq_mul_transpose, Matrix.det_mul_cauchyBinet]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sq]
  congr 1
  rw [← Matrix.det_transpose, transpose_submatrix, Matrix.transpose_transpose]

end SimpleGraph

/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/


/-!
# Maximal minors of the reduced incidence matrix

For an `(n - 1)`-subset `S` of `Sym2 V`, the square of the maximal minor of the reduced incidence
matrix selected by `S` is `1` if the edges of `S` are edges of `G` and form a connected spanning
subgraph, and `0` otherwise. In the connected case the minor is made triangular by ordering the
vertices by distance to the root and matching each vertex with the edge to its parent, so the
minor is `±1`; otherwise a column is zero or the rows of a component away from the root sum to
zero.

## Main definitions

* `SimpleGraph.treeParent`, `SimpleGraph.parentEdge`: a parent of each non-root vertex, one step
  closer to the root, and the corresponding edge.

## Main results

* `SimpleGraph.det_minor_eq_zero_of_not_subset_edgeSet`,
  `SimpleGraph.det_minor_eq_zero_of_not_connected`: the vanishing cases.
* `SimpleGraph.sq_det_minor_eq_one_of_connected`: the connected case.
* `SimpleGraph.sq_det_minor_eq_ite`: the dichotomy.
-/


open Finset Matrix Sym2

namespace SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {v₀ : V}

/-- Every non-root vertex of a connected graph has a neighbour strictly closer to the root:
the second vertex of a geodesic walk to the root. -/
theorem Connected.exists_adj_dist_succ (hconn : H.Connected) {u : V} (hu : u ≠ v₀) :
    ∃ w, H.Adj u w ∧ H.dist w v₀ + 1 = H.dist u v₀ := by
  obtain ⟨p, hp⟩ := (hconn u v₀).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hu
  | @cons _ w _ h q =>
    refine ⟨w, h, le_antisymm ?_ ?_⟩
    · -- dist w v₀ + 1 ≤ dist u v₀ : the tail of a geodesic bounds dist w v₀
      have hq : H.dist w v₀ ≤ q.length := dist_le q
      have : q.length + 1 = H.dist u v₀ := by simpa using hp
      omega
    · -- dist u v₀ ≤ dist w v₀ + 1 : prepend the edge to a geodesic from w
      obtain ⟨r, hr⟩ := (hconn w v₀).exists_walk_length_eq_dist
      have := dist_le (Walk.cons h r)
      simpa [hr] using this

variable (hconn : H.Connected) (v₀)

/-- The parent of a non-root vertex: a fixed neighbour strictly closer to the root. -/
noncomputable def treeParent (u : {v : V // v ≠ v₀}) : V :=
  (hconn.exists_adj_dist_succ u.2).choose

theorem treeParent_adj (u : {v : V // v ≠ v₀}) : H.Adj ↑u (treeParent v₀ hconn u) :=
  (hconn.exists_adj_dist_succ u.2).choose_spec.1

theorem treeParent_dist (u : {v : V // v ≠ v₀}) :
    H.dist (treeParent v₀ hconn u) v₀ + 1 = H.dist ↑u v₀ :=
  (hconn.exists_adj_dist_succ u.2).choose_spec.2

/-- The parent edge of a non-root vertex. -/
noncomputable def parentEdge (u : {v : V // v ≠ v₀}) : Sym2 V :=
  s(↑u, treeParent v₀ hconn u)

theorem parentEdge_mem_edgeSet (u : {v : V // v ≠ v₀}) :
    parentEdge v₀ hconn u ∈ H.edgeSet := (treeParent_adj v₀ hconn u)

/-- Distance arithmetic kills the swap case: the parent-edge map is injective. -/
theorem parentEdge_injective : Function.Injective (parentEdge v₀ hconn) := by
  intro u u' h
  rw [parentEdge, parentEdge, Sym2.eq_iff] at h
  rcases h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact Subtype.ext h₁
  · -- u = parent u' and parent u = u' force dist u = dist u + 2
    have d₁ := treeParent_dist v₀ hconn u
    have d₂ := treeParent_dist v₀ hconn u'
    rw [← h₁] at d₂
    rw [h₂] at d₁
    omega

/-- Membership of a vertex in a parent edge pins it down: the vertex itself, or the parent
(which is strictly closer to the root). -/
theorem eq_or_dist_lt_of_mem_parentEdge {x : V} {w : {v : V // v ≠ v₀}}
    (hx : x ∈ parentEdge v₀ hconn w) :
    x = ↑w ∨ H.dist x v₀ < H.dist ↑w v₀ := by
  rw [parentEdge, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · right
    have := treeParent_dist v₀ hconn w
    omega

/-!
## Part B — the degenerate cases: `det = 0`

(a) a non-edge in `S` gives a zero column; (b) if `fromEdgeSet S` is disconnected, the rows of a
component avoiding the root sum to zero.
-/

section PartB

variable {R : Type*} {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {v₀ : V}

variable (R G v₀)

/-- **Case (a).** A `(card V − 1)`-subset containing a non-edge has a zero column in the reduced
incidence minor, so the minor is singular. -/
theorem det_minor_eq_zero_of_not_subset_edgeSet [CommRing R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hx : ¬ ↑S ⊆ G.edgeSet) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det = 0 := by
  obtain ⟨x, hxS, hxE⟩ := Set.not_subset.1 hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, S.orderEmbOfFin hS j₀ = x := by
    have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := (S.range_orderEmbOfFin hS).symm ▸ hxS
    exact hx'
  refine det_eq_zero_of_column_eq_zero j₀ fun i => ?_
  rw [submatrix_apply, hj₀, reducedIncMatrix, submatrix_apply]
  exact G.orientedIncMatrix_of_notMem_incidenceSet fun hmem =>
    hxE (G.incidenceSet_subset _ hmem)

/-- **Case (b).** If the spanning subgraph on `S` is disconnected, some component misses the
root; its rows sum to zero, so the reduced incidence minor is singular. -/
theorem det_minor_eq_zero_of_not_connected [CommRing R] [IsDomain R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hsub : ↑S ⊆ G.edgeSet) (hdis : ¬ (fromEdgeSet (↑S : Set (Sym2 V))).Connected) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det = 0 := by
  classical
  set H : SimpleGraph V := fromEdgeSet (↑S : Set (Sym2 V)) with hH
  -- a vertex unreachable from the root
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, ¬ H.Reachable v₀ u₀ := by
    by_contra hall
    push Not at hall
    have : Nonempty V := ⟨v₀⟩
    exact hdis ⟨fun u v => (hall u).symm.trans (hall v)⟩
  have hu₀v₀ : u₀ ≠ v₀ := by rintro rfl; exact hu₀ (Reachable.refl u₀)
  -- the component indicator, on all of V
  set wt : V → R := fun v => if H.Reachable v u₀ then 1 else 0 with hwt
  have hwt_v₀ : wt v₀ = 0 := if_neg fun h => hu₀ h
  -- the full-vertex-sum of any S-edge column against wt vanishes
  have hcol : ∀ x ∈ S, ∑ v, wt v * G.orientedIncMatrix R v x = 0 := by
    intro x hxS
    induction x with | _ a b =>
    have hGadj : G.Adj a b := G.mem_edgeSet.1 (hsub hxS)
    have hHadj : H.Adj a b := by
      rw [hH, fromEdgeSet_adj]; exact ⟨hxS, hGadj.ne⟩
    have hsupp : ∀ v ∈ (Finset.univ : Finset V), v ∉ ({a, b} : Finset V) →
        wt v * G.orientedIncMatrix R v s(a, b) = 0 := by
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [G.orientedIncMatrix_of_notMem_incidenceSet, mul_zero]
      intro hmem
      rcases (Sym2.mem_iff).1 hmem.2 with rfl | rfl
      · exact hv.1 rfl
      · exact hv.2 rfl
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V)) hsupp,
      Finset.sum_pair hGadj.ne]
    have hreach : wt a = wt b := by
      simp only [hwt]
      by_cases h : H.Reachable a u₀
      · rw [if_pos h, if_pos (hHadj.symm.reachable.trans h)]
      · rw [if_neg h, if_neg fun h' => h (hHadj.reachable.trans h')]
    rw [hreach, ← mul_add, orientedIncMatrix_apply_add_apply_of_adj _ hGadj, mul_zero]
  -- transport to a vecMul kernel vector of the minor
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  set e := Fintype.equivFin {v : V // v ≠ v₀} with he
  refine ⟨fun i => wt ↑(e.symm i), ?_, ?_⟩
  · intro hzero
    have h1 : wt ↑(e.symm (e ⟨u₀, hu₀v₀⟩)) = (0 : R) := congrFun hzero (e ⟨u₀, hu₀v₀⟩)
    rw [Equiv.symm_apply_apply] at h1
    have : wt u₀ = 1 := if_pos (Reachable.refl u₀)
    rw [this] at h1
    exact one_ne_zero h1
  · funext j
    have hxS : S.orderEmbOfFin hS j ∈ S := S.orderEmbOfFin_mem hS j
    have hsum := hcol _ hxS
    rw [Matrix.vecMul, Pi.zero_apply]
    simp only [dotProduct, submatrix_apply, reducedIncMatrix]
    -- sum over the subtype = sum over V minus the (vanishing) root term
    calc ∑ i, wt ↑(e.symm i)
          * G.orientedIncMatrix R ↑(e.symm i) (S.orderEmbOfFin hS j)
        = ∑ u : {v : V // v ≠ v₀}, wt ↑u
          * G.orientedIncMatrix R ↑u (S.orderEmbOfFin hS j) :=
          Fintype.sum_equiv e.symm _ _ fun i => rfl
      _ = ∑ v ∈ Finset.univ.erase v₀, wt v
          * G.orientedIncMatrix R v (S.orderEmbOfFin hS j) := by
          exact (Finset.sum_subtype (Finset.univ.erase v₀)
            (fun x => by simp [Finset.mem_erase])
            (fun v => wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j))).symm
      _ = 0 := by
          have h2 : (∑ v ∈ Finset.univ.erase v₀,
                wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j))
              + wt v₀ * G.orientedIncMatrix R v₀ (S.orderEmbOfFin hS j)
              = ∑ v, wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j) :=
            Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v₀)
          rw [hwt_v₀, zero_mul, add_zero] at h2
          rw [h2]
          exact hsum

end PartB

/-!
## Part C — the connected case: `det² = 1`

Recolumn the minor by the parent-edge bijection and sort by the key `(dist · v₀, ·)`: the result
is upper-triangular with `±1` diagonal.  No acyclicity needed — connectivity plus the edge count
do all the work (and force `fromEdgeSet S` to be a spanning tree a posteriori).
-/

section PartC

variable {R : Type*} {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {v₀ : V}

variable (R G v₀)

/-- **Case (c).** If `S` consists of `card V − 1` genuine edges spanning a connected graph, the
reduced incidence minor has determinant `±1`. -/
theorem sq_det_minor_eq_one_of_connected [CommRing R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hsub : ↑S ⊆ G.edgeSet) (hconn : (fromEdgeSet (↑S : Set (Sym2 V))).Connected) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2 = 1 := by
  classical
  set k := Fintype.card {v : V // v ≠ v₀} with hk
  set e := Fintype.equivFin {v : V // v ≠ v₀} with he
  set M := (G.reducedIncMatrix R v₀).submatrix e.symm (S.orderEmbOfFin hS) with hM
  -- parent edges live in S
  have hpe_mem : ∀ u : {v : V // v ≠ v₀}, parentEdge v₀ hconn u ∈ S := by
    intro u
    have h1 : (fromEdgeSet (↑S : Set (Sym2 V))).Adj ↑u (treeParent v₀ hconn u) :=
      treeParent_adj v₀ hconn u
    rw [fromEdgeSet_adj] at h1
    rw [parentEdge]
    exact Finset.mem_coe.1 h1.1
  -- parent edges are G-edges, incident to their vertex
  have hpe_inc : ∀ u : {v : V // v ≠ v₀}, parentEdge v₀ hconn u ∈ G.incidenceSet ↑u := by
    intro u
    exact ⟨hsub (hpe_mem u), by rw [parentEdge]; exact Sym2.mem_mk_left _ _⟩
  -- the sorting key
  set key : {v : V // v ≠ v₀} → ℕ ×ₗ V :=
    fun u => toLex ((fromEdgeSet (↑S : Set (Sym2 V))).dist ↑u v₀, ↑u) with hkey
  have hkey_inj : Function.Injective key := by
    intro u u' h
    have h2 := congrArg (Prod.snd ∘ ofLex) h
    exact Subtype.ext h2
  -- entry analysis: a nonzero entry against a parent edge forces equality or a key drop
  have hentry : ∀ u w : {v : V // v ≠ v₀},
      G.orientedIncMatrix R ↑u (parentEdge v₀ hconn w) ≠ 0 → u = w ∨ key u < key w := by
    intro u w hne
    have hmem : ↑u ∈ parentEdge v₀ hconn w := by
      by_contra hmem
      exact hne (G.orientedIncMatrix_of_notMem_incidenceSet fun hinc => hmem hinc.2)
    rcases eq_or_dist_lt_of_mem_parentEdge v₀ hconn hmem with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
  -- squared diagonal entries are 1
  have hdiag : ∀ u : {v : V // v ≠ v₀},
      G.orientedIncMatrix R ↑u (parentEdge v₀ hconn u) ^ 2 = 1 := by
    intro u
    rw [sq, G.orientedIncMatrix_mul_self, G.incMatrix_of_mem_incidenceSet (hpe_inc u)]
  -- the parent-edge bijection onto S, as an equiv to Fin k
  have hbij : Function.Bijective
      (fun u : {v : V // v ≠ v₀} => (⟨parentEdge v₀ hconn u, hpe_mem u⟩ : {x // x ∈ S})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => parentEdge_injective v₀ hconn (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hS]
  set ce : {v : V // v ≠ v₀} ≃ Fin k :=
    (Equiv.ofBijective _ hbij).trans (S.orderIsoOfFin hS).toEquiv.symm with hce
  have hce_apply : ∀ u, S.orderEmbOfFin hS (ce u) = parentEdge v₀ hconn u := by
    intro u
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [hce]
  -- the recolumned matrix is M reindexed by (e, ce)
  set T : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} R :=
    Matrix.of fun u w => G.orientedIncMatrix R ↑u (parentEdge v₀ hconn w) with hT
  have hTM : T = M.submatrix e ce := by
    ext u w
    rw [hT, hM]
    simp only [Matrix.of_apply, submatrix_apply, Equiv.symm_apply_apply,
      reducedIncMatrix, hce_apply]
    rfl
  -- det T = ± det M, so the squares agree
  have hdet_sq : T.det ^ 2 = M.det ^ 2 := by
    have hsplit : T = (M.submatrix e e).submatrix id ⇑(ce.trans e.symm) := by
      rw [hTM]; ext u w
      simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hsplit, det_permute', Matrix.det_submatrix_equiv_self, mul_pow]
    have hsgn : ((Equiv.Perm.sign (ce.trans e.symm) : ℤ) : R) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    rw [hsgn, one_mul]
  -- sort the index by the key: an equiv Fin k ≃ {v ≠ v₀} along which the key is strictly mono
  have hkeycard : (Finset.univ.image key).card = k := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  have hbij2 : Function.Bijective
      (fun u : {v : V // v ≠ v₀} =>
        (⟨key u, Finset.mem_image_of_mem key (Finset.mem_univ u)⟩ :
          {x // x ∈ Finset.univ.image key})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => hkey_inj (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hkeycard]
  set σ : Fin k ≃ {v : V // v ≠ v₀} :=
    ((Finset.univ.image key).orderIsoOfFin hkeycard).toEquiv.trans
      (Equiv.ofBijective _ hbij2).symm with hσ
  have hσ_key : ∀ i, key (σ i) = (Finset.univ.image key).orderEmbOfFin hkeycard i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    have h3 : (⟨key (σ i), Finset.mem_image_of_mem key (Finset.mem_univ _)⟩ :
        {x // x ∈ Finset.univ.image key})
        = (Finset.univ.image key).orderIsoOfFin hkeycard i := by
      rw [hσ]
      exact (Equiv.ofBijective _ hbij2).apply_symm_apply _
    exact Subtype.ext_iff.1 h3
  have hσ_mono : StrictMono fun i => key (σ i) := by
    intro i j hij
    show key (σ i) < key (σ j)
    rw [hσ_key, hσ_key]
    exact ((Finset.univ.image key).orderEmbOfFin hkeycard).strictMono hij
  -- triangularity of the sorted matrix
  have htri : (T.submatrix σ σ).BlockTriangular id := by
    intro i j hji
    by_contra hne
    rcases hentry (σ i) (σ j) hne with h | h
    · exact absurd (σ.injective h) (fun h' => absurd (h' ▸ hji) (lt_irrefl _))
    · exact absurd (hσ_mono.lt_iff_lt.1 h) (not_lt.2 hji.le)
  -- assemble
  have hdet' : (T.submatrix σ σ).det = T.det := Matrix.det_submatrix_equiv_self σ T
  rw [← hdet_sq, ← hdet', Matrix.det_of_isUpperTriangular htri, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [submatrix_apply]
  exact hdiag (σ i)

end PartC

/-!
## Lemma 3 — the dichotomy, packaged for Lemma 4
-/

section Dichotomy

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)

open scoped Classical in
/-- **The spanning-tree minor dichotomy.**  The squared maximal minor of the reduced oriented
incidence matrix is `1` when `S` spans a connected subgraph of genuine edges (with
`card V − 1` of them, a spanning tree), and `0` otherwise. -/
theorem sq_det_minor_eq_ite [CommRing R] [IsDomain R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀}) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2
      = if ↑S ⊆ G.edgeSet ∧ (fromEdgeSet (↑S : Set (Sym2 V))).Connected then 1 else 0 := by
  classical
  by_cases hsub : (↑S : Set (Sym2 V)) ⊆ G.edgeSet
  · by_cases hconn : (fromEdgeSet (↑S : Set (Sym2 V))).Connected
    · rw [if_pos ⟨hsub, hconn⟩]
      exact sq_det_minor_eq_one_of_connected R G v₀ S hS hsub hconn
    · rw [if_neg fun h => hconn h.2,
        det_minor_eq_zero_of_not_connected R G v₀ S hS hsub hconn]
      ring
  · rw [if_neg fun h => hsub h.1,
      det_minor_eq_zero_of_not_subset_edgeSet R G v₀ S hS hsub]
    ring

end Dichotomy

end SimpleGraph

/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín
-/


/-!
# Kirchhoff's matrix-tree theorem

The determinant of the reduced Laplacian of a finite simple graph, over any integral domain, is the
number of its spanning trees. The Cauchy–Binet expansion writes the determinant as a sum of squared
maximal minors of the reduced incidence matrix, and each squared minor is `1` exactly when its
`n - 1` edges form a spanning tree.

## Main results

* `SimpleGraph.connected_fromEdgeSet_iff_isTree`: `n - 1` edges span a connected graph iff they
  form a tree.
* `SimpleGraph.det_reducedLapMatrix_eq_card_spanningTrees`: `det L₀ = #spanning trees`.

## References

* G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. 148 (1847) 497–508.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Chapter 6.
-/


open Finset Matrix Sym2

namespace SimpleGraph

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)

/-- Deleting one vertex drops the cardinality by exactly one. -/
theorem card_ne_root_add_one : Fintype.card {v : V // v ≠ v₀} + 1 = Fintype.card V := by
  classical
  have h1 : Fintype.card {v : V // v ≠ v₀}
      = Fintype.card V - Fintype.card {v : V // v = v₀} :=
    Fintype.card_subtype_compl _
  rw [Fintype.card_subtype_eq] at h1
  have h2 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  omega

omit [DecidableRel G.Adj] in
/-- For a `(card V − 1)`-set of genuine edges, the spanning subgraph is connected iff it is a
tree: the edge count is exactly the tree count, so acyclicity is free. -/
theorem connected_fromEdgeSet_iff_isTree (S : Finset (Sym2 V))
    (hS : S.card = Fintype.card {v : V // v ≠ v₀}) (hsub : ↑S ⊆ G.edgeSet) :
    (fromEdgeSet (↑S : Set (Sym2 V))).Connected ↔ (fromEdgeSet (↑S : Set (Sym2 V))).IsTree := by
  constructor
  · intro hconn
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hno_diag : (↑S : Set (Sym2 V)) \ Sym2.diagSet = ↑S :=
      sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e heS hediag =>
        G.not_isDiag_of_mem_edgeSet (hsub heS) hediag)
    have hcard_edge : Nat.card (fromEdgeSet (↑S : Set (Sym2 V))).edgeSet = S.card := by
      rw [edgeSet_fromEdgeSet, hno_diag, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard_edge, hS, Nat.card_eq_fintype_card]
    exact card_ne_root_add_one v₀
  · exact fun h => h.connected

open scoped Classical in
/-- **Kirchhoff's matrix-tree theorem.**  Over any integral domain, the determinant of the
reduced Laplacian of `G` (delete the row and column of any root `v₀`) equals the number of
spanning trees of `G`, counted as the `(card V − 1)`-subsets of `Sym2 V` consisting of edges of
`G` that span a tree. -/
theorem det_reducedLapMatrix_eq_card_spanningTrees [CommRing R] [IsDomain R] :
    (G.reducedLapMatrix R v₀).det
      = ((Finset.univ.filter
          (fun S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}} =>
            ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree)).card : R) := by
  rw [det_reducedLapMatrix_eq_sum_sq]
  calc ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
        ((G.reducedIncMatrix R v₀).submatrix
          (Fintype.equivFin {v : V // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2
      = ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
          if ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree
            then (1 : R) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [sq_det_minor_eq_ite R G v₀ S.1 S.2]
        refine if_congr (and_congr_right fun hsub => ?_) rfl rfl
        exact connected_fromEdgeSet_iff_isTree G v₀ S.1 S.2 hsub
    _ = _ := by
        rw [Finset.sum_boole]

end SimpleGraph



open scoped BigOperators
open Matrix SimpleGraph

namespace AztecTreeCount

noncomputable def treeCount {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

open scoped Classical in
theorem det_reduced_eq_treeCount {V K : Type*} [Fintype V] [LinearOrder V]
    [CommRing K] [IsDomain K] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    (G.reducedLapMatrix K r).det = (treeCount G : K) := by
  rw [G.det_reducedLapMatrix_eq_card_spanningTrees K r]
  let S := {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ r}}
  let F : Finset S := Finset.univ.filter fun s =>
    ↑s.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑s.1 : Set (Sym2 V))).IsTree
  have hmem (s : F) : ↑s.val.val ⊆ G.edgeSet ∧
      (fromEdgeSet (↑s.val.val : Set (Sym2 V))).IsTree := (Finset.mem_filter.1 s.property).2
  let f (s : F) : {T : SimpleGraph V // T ≤ G ∧ T.IsTree} :=
    ⟨fromEdgeSet (↑s.val.val : Set (Sym2 V)),
      G.fromEdgeSet_le.2 (Set.sdiff_subset.trans (hmem s).1), (hmem s).2⟩
  have hedges (s : F) : (f s).val.edgeSet = (↑s.val.val : Set (Sym2 V)) := by
    change (fromEdgeSet (↑s.val.val : Set (Sym2 V))).edgeSet = ↑s.val.val
    rw [edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun _ he hdiag =>
      G.not_isDiag_of_mem_edgeSet ((hmem s).1 he) hdiag)
  have hj : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.coe_injective
    rw [← hedges s, ← hedges t, he]
  have hs : Function.Surjective f := by
    intro T
    let _ : Fintype T.val.edgeSet := Fintype.ofFinite _
    have hc : T.val.edgeFinset.card = Fintype.card {v : V // v ≠ r} :=
      Nat.add_right_cancel (T.property.2.card_edgeFinset.trans (card_ne_root_add_one r).symm)
    let s : S := ⟨T.val.edgeFinset, hc⟩
    have hS : s ∈ F := by
      apply Finset.mem_filter.2
      refine ⟨Finset.mem_univ _, ?_⟩
      change (↑T.val.edgeFinset : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (fromEdgeSet (↑T.val.edgeFinset : Set (Sym2 V))).IsTree
      rw [coe_edgeFinset, fromEdgeSet_edgeSet]
      exact ⟨edgeSet_mono T.property.1, T.property.2⟩
    refine ⟨⟨s, hS⟩, Subtype.ext ?_⟩
    change fromEdgeSet (↑T.val.edgeFinset : Set (Sym2 V)) = T.val
    rw [coe_edgeFinset, fromEdgeSet_edgeSet]
  have hcard : F.card = treeCount G := by
    rw [← Fintype.card_coe F, ← Nat.card_eq_fintype_card, treeCount]
    exact Nat.card_congr (Equiv.ofBijective f ⟨hj, hs⟩)
  exact congrArg (fun c : ℕ => (c : K)) hcard

set_option maxHeartbeats 1500000 in
theorem det_lap_submatrix_eq_treeCount {V K : Type*} [Fintype V] [decV : DecidableEq V]
    [CommRing K] [IsDomain K] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    ((G.lapMatrix K).submatrix (Subtype.val : {v : V // v ≠ r} → V) Subtype.val).det =
      (treeCount G : K) := by
  let e := Fintype.equivFin V
  let ord : LinearOrder V := LinearOrder.lift' e e.injective
  have hd : decV = ord.toDecidableEq := Subsingleton.elim _ _
  subst decV
  let _ : LinearOrder V := ord
  exact det_reduced_eq_treeCount (V := V) (K := K) G r

theorem treeCount_of_tree {V : Type*} [Finite V] {G : SimpleGraph V} (h : G.IsTree) :
    treeCount G = 1 := by
  apply Nat.card_eq_one_iff_unique.2
  have hunique (T : {F : SimpleGraph V // F ≤ G ∧ F.IsTree}) : T.val = G :=
    le_antisymm T.property.1 ((isTree_iff_minimal_connected.1 h).2 T.property.2.connected T.property.1)
  exact ⟨⟨fun F T => Subtype.ext ((hunique F).trans (hunique T).symm)⟩, ⟨⟨G, le_rfl, h⟩⟩⟩

theorem treeCount_iso {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : treeCount G = treeCount H := by
  let translate : {T : SimpleGraph V // T ≤ G ∧ T.IsTree} →
      {T : SimpleGraph W // T ≤ H ∧ T.IsTree} := fun T =>
    ⟨T.val.comap e.symm,
      fun _ _ h => e.symm.map_rel_iff.1 (T.property.1 h),
      (SimpleGraph.Iso.comap e.symm.toEquiv T.val).isTree_iff.2 T.property.2⟩
  let undo : {T : SimpleGraph W // T ≤ H ∧ T.IsTree} →
      {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := fun T =>
    ⟨T.val.comap e,
      fun _ _ h => e.map_rel_iff.1 (T.property.1 h),
      (SimpleGraph.Iso.comap e.toEquiv T.val).isTree_iff.2 T.property.2⟩
  exact Nat.card_congr ⟨translate, undo,
    fun T => Subtype.ext (by ext u v; simp [translate, undo]),
    fun T => Subtype.ext (by ext u v; simp [translate, undo])⟩

end AztecTreeCount



open Matrix Finset
open scoped BigOperators

namespace AztecCofactor

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

def principal (A : Matrix ι ι K) (i : ι) : K :=
  (A.submatrix (Subtype.val : {j : ι // j ≠ i} → ι) Subtype.val).det

theorem erase_minor (A : Matrix ι ι K) (i : ι) :
    (A.submatrix (Subtype.val : ↑(univ.erase i) → ι) Subtype.val).det = principal A i := by
  let e : ↑(univ.erase i) ≃ {j : ι // j ≠ i} := Equiv.subtypeEquivRight (fun j => by simp)
  let P := Subtype.val (p := fun j : ι => j ≠ i)
  let B := A.submatrix P P
  change (B.submatrix e e).det = B.det
  exact Matrix.det_submatrix_equiv_self e B

theorem coeff_one_eq [Nonempty ι] (A : Matrix ι ι K) :
    A.charpoly.coeff 1 = (-1 : K) ^ (Fintype.card ι - 1) * ∑ i, principal A i := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hindex : Fintype.card ι - (Fintype.card ι - 1) = 1 := by omega
  have h := Matrix.charpoly_coeff_eq_sum_minors A (Fintype.card ι - 1) (Nat.sub_le ..)
  rw [hindex] at h
  rw [h]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => univ.erase i) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_powersetCard.2 ⟨subset_univ _, card_erase_of_mem hi⟩
  · intro i hi j _ hij
    exact (erase_inj univ hi).1 hij
  · intro s hs
    have hc : sᶜ.card = 1 := by
      rw [card_compl, (mem_powersetCard.1 hs).2, hindex]
    obtain ⟨i, hi⟩ := card_eq_one.1 hc
    refine ⟨i, mem_univ _, ?_⟩
    ext j
    have hh : j ∉ s ↔ j = i := by
      rw [← mem_compl, hi, mem_singleton]
    simpa only [mem_erase, mem_univ, and_true, not_not] using (not_congr hh).symm
  · exact fun i _ => (erase_minor A i).symm

theorem sum_principal_eq_of_charpoly_eq [Nonempty ι] [IsDomain K]
    {A B : Matrix ι ι K} (h : A.charpoly = B.charpoly) :
    (∑ i, principal A i) = ∑ i, principal B i := by
  have he := congrArg (fun p : Polynomial K => p.coeff 1) h
  change A.charpoly.coeff 1 = B.charpoly.coeff 1 at he
  rw [coeff_one_eq, coeff_one_eq] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

theorem principal_diagonal_mul (d : ι → K) (A : Matrix ι ι K) (i : ι) :
    principal (diagonal d * A) i = (∏ j : {j : ι // j ≠ i}, d j) * principal A i := by
  let P := Subtype.val (p := fun j : ι => j ≠ i)
  have hm : (diagonal d * A).submatrix P P = diagonal (d ∘ P) * A.submatrix P P := by
    ext j k
    simp only [submatrix_apply, diagonal_mul, Function.comp_apply]
  unfold principal
  change ((diagonal d * A).submatrix P P).det = _
  rw [hm, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem principal_diagonal (d : ι → K) (i : ι) :
    principal (diagonal d) i = ∏ j : {j : ι // j ≠ i}, d j := by
  classical
  let P := Subtype.val (p := fun j : ι => j ≠ i)
  have he : (diagonal d).submatrix P P = diagonal (d ∘ P) := by
    ext j k
    by_cases hj : j = k
    · subst k
      simp only [submatrix_apply, diagonal_apply_eq, Function.comp_apply]
    · have hne : P j ≠ P k := fun h => hj (Subtype.ext h)
      simp only [submatrix_apply, diagonal_apply_ne _ hj, diagonal_apply_ne _ hne]
  unfold principal
  change ((diagonal d).submatrix P P).det = _
  rw [he, Matrix.det_diagonal]
  rfl

theorem sum_principal_diagonal_of_zero (d : ι → K) (i : ι) (hi : d i = 0) :
    (∑ j, principal (diagonal d) j) = ∏ j : {j : ι // j ≠ i}, d j := by
  classical
  rw [Finset.sum_eq_single i, principal_diagonal]
  · intro j _ hj
    rw [principal_diagonal]
    exact Finset.prod_eq_zero (mem_univ (⟨i, hj.symm⟩ : {u : ι // u ≠ j})) hi
  · exact fun h => (h (mem_univ _)).elim

end AztecCofactor



open scoped BigOperators
open Matrix SimpleGraph

namespace AztecPathSpectrum

instance pathAdjDecidable (m : ℕ) : DecidableRel (pathGraph m).Adj :=
  fun _ _ => decidable_of_iff _ pathGraph_adj.symm

noncomputable def angle {m : ℕ} (j : Fin m) : ℝ := Real.pi * (j.val : ℝ) / m

noncomputable def wave {m : ℕ} (j : Fin m) (t : ℝ) : ℝ :=
  Real.cos ((t + 1 / 2) * angle j)

noncomputable def mode {m : ℕ} (j : Fin m) (i : Fin m) : ℝ := wave j i.val

noncomputable def eigenvalue {m : ℕ} (j : Fin m) : ℝ := 2 - 2 * Real.cos (angle j)

theorem wave_left {m : ℕ} (j : Fin m) : wave j (-1) = wave j 0 := by
  unfold wave
  rw [show ((-1 : ℝ) + 1 / 2) * angle j = -((0 + 1 / 2) * angle j) by ring,
    Real.cos_neg]

theorem wave_right {m : ℕ} (j : Fin m) : wave j m = wave j ((m : ℝ) - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  have h : ((m : ℝ) + 1 / 2) * angle j =
      j.val * (2 * Real.pi) - (((m : ℝ) - 1) + 1 / 2) * angle j := by
    unfold angle
    field_simp
    ring
  unfold wave
  rw [h, Real.cos_nat_mul_two_pi_sub]

theorem wave_laplacian {m : ℕ} (j : Fin m) (t : ℝ) :
    (wave j t - wave j (t - 1)) + (wave j t - wave j (t + 1)) =
      eigenvalue j * wave j t := by
  have hl : (t - 1 + 1 / 2) * angle j = (t + 1 / 2) * angle j - angle j := by ring
  have hr : (t + 1 + 1 / 2) * angle j = (t + 1 / 2) * angle j + angle j := by ring
  unfold wave eigenvalue
  rw [hl, hr, Real.cos_sub, Real.cos_add]
  ring

def leftNeighbors {m : ℕ} (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun v => v.val + 1 = i.val

def rightNeighbors {m : ℕ} (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun v => i.val + 1 = v.val

theorem disjoint_neighbors {m : ℕ} (i : Fin m) :
    Disjoint (leftNeighbors i) (rightNeighbors i) := by
  rw [Finset.disjoint_left]
  intro v hl hr
  simp only [leftNeighbors, rightNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
  omega

theorem path_neighbors {m : ℕ} (i : Fin m) :
    (pathGraph m).neighborFinset i = leftNeighbors i ∪ rightNeighbors i := by
  ext v
  simp only [mem_neighborFinset, pathGraph_adj, leftNeighbors, rightNeighbors,
    Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact or_comm

theorem left_wave_sum {m : ℕ} (i j : Fin m) :
    (∑ v ∈ leftNeighbors i, (mode j i - mode j v)) =
      mode j i - wave j ((i.val : ℝ) - 1) := by
  by_cases h : 0 < i.val
  · let p : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hset : leftNeighbors i = {p} := by
      ext v
      simp only [leftNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [Fin.ext_iff]
      change v.val + 1 = i.val ↔ v.val = i.val - 1
      omega
    rw [hset, Finset.sum_singleton]
    have hv : (p.val : ℝ) = (i.val : ℝ) - 1 := by
      change ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1
      rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
    simp only [mode, hv]
  · have hi : i.val = 0 := Nat.eq_zero_of_not_pos h
    have hset : leftNeighbors i = ∅ := by
      ext v
      simp [leftNeighbors, hi]
    rw [hset, Finset.sum_empty, mode, hi, Nat.cast_zero, zero_sub, wave_left, sub_self]

theorem right_wave_sum {m : ℕ} (i j : Fin m) :
    (∑ v ∈ rightNeighbors i, (mode j i - mode j v)) =
      mode j i - wave j ((i.val : ℝ) + 1) := by
  by_cases h : i.val + 1 < m
  · let q : Fin m := ⟨i.val + 1, h⟩
    have hset : rightNeighbors i = {q} := by
      ext v
      simp only [rightNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [Fin.ext_iff]
      exact eq_comm
    rw [hset, Finset.sum_singleton]
    have hv : (q.val : ℝ) = (i.val : ℝ) + 1 := by
      change ((i.val + 1 : ℕ) : ℝ) = _
      push_cast
      rfl
    simp only [mode, hv]
  · have hi : i.val + 1 = m := by have := i.isLt; omega
    have hset : rightNeighbors i = ∅ := by
      ext v
      simp only [rightNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, hi]
      exact (Nat.ne_of_lt v.isLt).symm
    have hr : (i.val : ℝ) + 1 = m := by exact_mod_cast hi
    rw [hset, Finset.sum_empty, hr, wave_right, show (m : ℝ) - 1 = i.val by linarith]
    exact (sub_self _).symm

theorem path_mode_mulVec {m : ℕ} (j : Fin m) :
    (pathGraph m).lapMatrix ℝ *ᵥ mode j = eigenvalue j • mode j := by
  ext i
  rw [lapMatrix_mulVec_apply]
  have hsum : (↑((pathGraph m).degree i) : ℝ) * mode j i -
      ∑ v ∈ (pathGraph m).neighborFinset i, mode j v =
        ∑ v ∈ (pathGraph m).neighborFinset i, (mode j i - mode j v) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
  rw [hsum, path_neighbors, Finset.sum_union (disjoint_neighbors i), left_wave_sum, right_wave_sum]
  exact wave_laplacian j i.val

theorem angle_mem_Ico {m : ℕ} (j : Fin m) : angle j ∈ Set.Ico 0 Real.pi := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hj : (j.val : ℝ) < m := by exact_mod_cast j.isLt
  refine ⟨by unfold angle; positivity, ?_⟩
  unfold angle
  apply (div_lt_iff₀ hm).2
  exact mul_lt_mul_of_pos_left hj Real.pi_pos

theorem strictMono_eigenvalue {m : ℕ} : StrictMono (eigenvalue (m := m)) := by
  intro i j hij
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hcast : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have hlt : angle i < angle j :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcast Real.pi_pos) hm
  have hcos := Real.strictAntiOn_cos (Set.Ico_subset_Icc_self (angle_mem_Ico i))
    (Set.Ico_subset_Icc_self (angle_mem_Ico j)) hlt
  dsimp [eigenvalue]
  linarith

theorem mode_ne_zero {m : ℕ} (j : Fin m) : mode j ≠ 0 := by
  let i : Fin m := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  have hangle := angle_mem_Ico j
  have hpos : 0 < mode j i := by
    apply Real.cos_pos_of_mem_Ioo
    have hi : i.val = 0 := rfl
    rw [hi, Nat.cast_zero]
    constructor <;> linarith [hangle.1, hangle.2, Real.pi_pos]
  exact fun h => hpos.ne' (congrFun h i)

noncomputable def modes (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun i j => mode j i

theorem isUnit_modes (m : ℕ) : IsUnit (modes m) := by
  apply Matrix.linearIndependent_cols_iff_isUnit.1
  exact Module.End.eigenvectors_linearIndependent' ((pathGraph m).lapMatrix ℝ).toLin'
    eigenvalue strictMono_eigenvalue.injective mode fun j =>
      ⟨(Module.End.mem_eigenspace_iff).2 (path_mode_mulVec j), mode_ne_zero j⟩

theorem path_modes_diagonalize (m : ℕ) :
    (pathGraph m).lapMatrix ℝ * modes m = modes m * diagonal eigenvalue := by
  ext i j
  rw [Matrix.mul_diagonal]
  change ((pathGraph m).lapMatrix ℝ *ᵥ mode j) i = mode j i * eigenvalue j
  rw [path_mode_mulVec]
  exact mul_comm _ _

end AztecPathSpectrum



open Matrix
open scoped BigOperators

namespace AztecTensor

abbrev WeakPair (I : Type*) [LE I] := {p : I × I // p.1 ≤ p.2}
abbrev StrictPair (I : Type*) [LT I] := {p : I × I // p.1 < p.2}

section Coordinates

variable {I J : Type*} [Fintype I]

structure Coordinates (I J : Type*) (sign : ℝ) where
  lift : (J → ℝ) →ₗ[ℝ] Matrix I I ℝ
  read : Matrix I I ℝ →ₗ[ℝ] (J → ℝ)
  read_lift : ∀ z, read (lift z) = z
  transpose_lift : ∀ z, (lift z)ᵀ = sign • lift z
  lift_read : ∀ X, Xᵀ = sign • X → lift (read X) = X

namespace Coordinates

variable {sign : ℝ} (coords : Coordinates I J sign)

def congruence (A : Matrix I I ℝ) : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun X := A * X * Aᵀ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

def derivation (A : Matrix I I ℝ) : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun X := A * X + X * Aᵀ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add]

@[simp] theorem congruence_apply (A X : Matrix I I ℝ) : congruence A X = A * X * Aᵀ := rfl
@[simp] theorem derivation_apply (A X : Matrix I I ℝ) : derivation A X = A * X + X * Aᵀ := rfl

theorem congruence_preserves {sign : ℝ} (A X : Matrix I I ℝ) (h : Xᵀ = sign • X) :
    (congruence A X)ᵀ = sign • congruence A X := by
  simp only [congruence_apply, transpose_mul, transpose_transpose, h,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem derivation_preserves {sign : ℝ} (A X : Matrix I I ℝ) (h : Xᵀ = sign • X) :
    (derivation A X)ᵀ = sign • derivation A X := by
  simp only [derivation_apply, transpose_add, transpose_mul, transpose_transpose, h,
    Matrix.mul_smul, Matrix.smul_mul, smul_add]
  exact add_comm _ _

def basisChange (A : Matrix I I ℝ) : (J → ℝ) →ₗ[ℝ] (J → ℝ) :=
  coords.read.comp ((congruence A).comp coords.lift)

def liftDerivation (A : Matrix I I ℝ) : (J → ℝ) →ₗ[ℝ] (J → ℝ) :=
  coords.read.comp ((derivation A).comp coords.lift)

theorem lift_change (A : Matrix I I ℝ) (z : J → ℝ) :
    coords.lift (coords.basisChange A z) = congruence A (coords.lift z) :=
  coords.lift_read _ (congruence_preserves A _ (coords.transpose_lift z))

theorem lift_liftDerivation (A : Matrix I I ℝ) (z : J → ℝ) :
    coords.lift (coords.liftDerivation A z) = derivation A (coords.lift z) :=
  coords.lift_read _ (derivation_preserves A _ (coords.transpose_lift z))

theorem change_comp (A B : Matrix I I ℝ) :
    (coords.basisChange A).comp (coords.basisChange B) = coords.basisChange (A * B) := by
  apply LinearMap.ext
  intro z
  funext i
  change coords.read (congruence A (coords.lift (coords.basisChange B z))) i =
    coords.read (congruence (A * B) (coords.lift z)) i
  rw [lift_change]
  simp only [congruence_apply, transpose_mul, Matrix.mul_assoc]

theorem change_one [DecidableEq I] : coords.basisChange (1 : Matrix I I ℝ) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  funext i
  change coords.read (congruence 1 (coords.lift z)) i = z i
  simp only [congruence_apply, one_mul, transpose_one, mul_one, coords.read_lift]

theorem derivation_intertwines {A L D : Matrix I I ℝ} (h : L * A = A * D) (X : Matrix I I ℝ) :
    derivation L (congruence A X) = congruence A (derivation D X) := by
  have ht : Aᵀ * Lᵀ = Dᵀ * Aᵀ := by
    simpa only [transpose_mul] using congrArg Matrix.transpose h
  simp only [derivation_apply, congruence_apply, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L A, h, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, ht]

theorem liftDerivation_intertwines {A L D : Matrix I I ℝ} (h : L * A = A * D) :
    (coords.liftDerivation L).comp (coords.basisChange A) =
      (coords.basisChange A).comp (coords.liftDerivation D) := by
  apply LinearMap.ext
  intro z
  funext i
  change coords.read (derivation L (coords.lift (coords.basisChange A z))) i =
    coords.read (congruence A (coords.lift (coords.liftDerivation D z))) i
  rw [lift_change, lift_liftDerivation, derivation_intertwines h]

variable [Fintype J] [DecidableEq J]

theorem isUnit_change_matrix [DecidableEq I] {A : Matrix I I ℝ} (h : IsUnit A) :
    IsUnit (LinearMap.toMatrix' (coords.basisChange A)) := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨⟨_, LinearMap.toMatrix' (coords.basisChange ((↑u⁻¹ : Matrix I I ℝ))), ?_, ?_⟩, rfl⟩
  · rw [← LinearMap.toMatrix'_comp, coords.change_comp, Units.mul_inv, coords.change_one]
    exact LinearMap.toMatrix'_one
  · rw [← LinearMap.toMatrix'_comp, coords.change_comp, Units.inv_mul, coords.change_one]
    exact LinearMap.toMatrix'_one

theorem charpoly_eq_of_intertwines {A L D : Matrix J J ℝ}
    (hu : IsUnit A) (h : L * A = A * D) : L.charpoly = D.charpoly := by
  obtain ⟨u, rfl⟩ := hu
  have hl : L = u.val * D * u.val⁻¹ := by
    rw [← h, Matrix.mul_assoc]
    simp
  rw [hl]
  exact Matrix.charpoly_units_conj u D

theorem liftDerivation_charpoly [DecidableEq I] {A L D : Matrix I I ℝ}
    (hu : IsUnit A) (h : L * A = A * D) :
    (LinearMap.toMatrix' (coords.liftDerivation L)).charpoly =
      (LinearMap.toMatrix' (coords.liftDerivation D)).charpoly := by
  apply charpoly_eq_of_intertwines (isUnit_change_matrix coords hu)
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, liftDerivation_intertwines coords h]

end Coordinates

end Coordinates

section Ordered

variable {I : Type*} [LinearOrder I]

def weakRead : Matrix I I ℝ →ₗ[ℝ] (WeakPair I → ℝ) where
  toFun X p := X p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def weakLift : (WeakPair I → ℝ) →ₗ[ℝ] Matrix I I ℝ where
  toFun z := of fun i j => z ⟨(min i j, max i j), min_le_max⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weak_lift_apply (z : WeakPair I → ℝ) (i j : I) :
    weakLift z i j = z ⟨(min i j, max i j), min_le_max⟩ := rfl

theorem weak_lift_apply_of_le (z : WeakPair I → ℝ) {i j : I} (h : i ≤ j) :
    weakLift z i j = z ⟨(i, j), h⟩ := by simp [weak_lift_apply, min_eq_left h, max_eq_right h]

def symmetric : Coordinates I (WeakPair I) 1 where
  lift := weakLift
  read := weakRead
  read_lift z := by
    funext p
    exact weak_lift_apply_of_le z p.property
  transpose_lift z := by
    ext i j
    simp only [transpose_apply, one_smul, weak_lift_apply, min_comm j, max_comm j]
  lift_read X hX := by
    rw [one_smul] at hX
    ext i j
    by_cases h : i ≤ j
    · rw [weak_lift_apply_of_le _ h]
      rfl
    · have h' := le_of_not_ge h
      have htranspose : X j i = X i j := congrFun (congrFun hX i) j
      rw [weak_lift_apply]
      change X (min i j) (max i j) = X i j
      rw [min_eq_right h', max_eq_left h']
      exact htranspose

def strictRead : Matrix I I ℝ →ₗ[ℝ] (StrictPair I → ℝ) where
  toFun X p := X p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def strictLift : (StrictPair I → ℝ) →ₗ[ℝ] Matrix I I ℝ where
  toFun z := of fun i j => if h : i < j then z ⟨(i, j), h⟩
    else if h : j < i then -z ⟨(j, i), h⟩ else 0
  map_add' x y := by
    ext i j
    change (if h : i < j then x ⟨(i, j), h⟩ + y ⟨(i, j), h⟩
        else if h : j < i then -(x ⟨(j, i), h⟩ + y ⟨(j, i), h⟩) else 0) = _
    simp only [Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> ring
  map_smul' a x := by
    ext i j
    change (if h : i < j then a * x ⟨(i, j), h⟩
        else if h : j < i then -(a * x ⟨(j, i), h⟩) else 0) = _
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem strict_lift_apply (z : StrictPair I → ℝ) (i j : I) :
    strictLift z i j = if h : i < j then z ⟨(i, j), h⟩
      else if h : j < i then -z ⟨(j, i), h⟩ else 0 := rfl

theorem strict_lift_apply_of_lt (z : StrictPair I → ℝ) {i j : I} (h : i < j) :
    strictLift z i j = z ⟨(i, j), h⟩ := by simp only [strict_lift_apply, dif_pos h]

def alternating : Coordinates I (StrictPair I) (-1) where
  lift := strictLift
  read := strictRead
  read_lift z := by
    funext p
    exact strict_lift_apply_of_lt z p.property
  transpose_lift z := by
    ext i j
    simp only [transpose_apply, Matrix.smul_apply, smul_eq_mul, neg_one_mul, strict_lift_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [dif_pos h, dif_neg h.not_gt]
    · simp
    · simp only [dif_pos h, dif_neg h.not_gt, neg_neg]
  lift_read X hX := by
    ext i j
    have hflip : X j i = -X i j := by
      simpa only [transpose_apply, Matrix.smul_apply, smul_eq_mul, neg_one_mul] using
        congrFun (congrFun hX i) j
    rcases lt_trichotomy i j with h | h | h
    · exact strict_lift_apply_of_lt _ h
    · subst j
      have hi : strictLift (strictRead X) i i = 0 := by simp [strict_lift_apply]
      rw [hi]
      linarith
    · rw [strict_lift_apply, dif_neg h.not_gt, dif_pos h]
      change -X j i = X i j
      rw [hflip, neg_neg]

end Ordered

section Diagonal

variable {I : Type*} [Fintype I] [LinearOrder I]

theorem symmetric_derivation_diagonal_apply (d : I → ℝ) (z : WeakPair I → ℝ) (q : WeakPair I) :
    (symmetric.liftDerivation (diagonal d)) z q = (d q.val.1 + d q.val.2) * z q := by
  change Coordinates.derivation (diagonal d) (weakLift z) q.val.1 q.val.2 = _
  simp only [Coordinates.derivation_apply, Matrix.add_apply, diagonal_transpose,
    diagonal_mul, mul_diagonal, weak_lift_apply_of_le z q.property]
  ring

theorem alternating_derivation_diagonal_apply (d : I → ℝ) (z : StrictPair I → ℝ)
    (q : StrictPair I) :
    (alternating.liftDerivation (diagonal d)) z q = (d q.val.1 + d q.val.2) * z q := by
  change Coordinates.derivation (diagonal d) (strictLift z) q.val.1 q.val.2 = _
  simp only [Coordinates.derivation_apply, Matrix.add_apply, diagonal_transpose,
    diagonal_mul, mul_diagonal, strict_lift_apply_of_lt z q.property]
  ring

theorem symmetric_derivation_diagonal (d : I → ℝ) :
    LinearMap.toMatrix' (symmetric.liftDerivation (diagonal d)) =
      diagonal (fun q : WeakPair I => d q.val.1 + d q.val.2) := by
  ext i j
  rw [LinearMap.toMatrix'_apply, symmetric_derivation_diagonal_apply]
  by_cases h : i = j <;> simp [h]

theorem alternating_derivation_diagonal (d : I → ℝ) :
    LinearMap.toMatrix' (alternating.liftDerivation (diagonal d)) =
      diagonal (fun q : StrictPair I => d q.val.1 + d q.val.2) := by
  ext i j
  rw [LinearMap.toMatrix'_apply, alternating_derivation_diagonal_apply]
  by_cases h : i = j <;> simp [h]

end Diagonal

end AztecTensor



open scoped BigOperators
open Matrix SimpleGraph

namespace AztecPathSpectrum

theorem pathGraph_edgeSet_card (m : ℕ) : Nat.card (pathGraph (m + 1)).edgeSet = m := by
  let P := pathGraph (m + 1)
  let enc (i : Fin m) : P.edgeSet :=
    ⟨s(i.castSucc, i.succ), (mem_edgeSet P).2 (pathGraph_adj.2 (Or.inl rfl))⟩
  have he : Function.Injective enc := by
    intro i j h
    have hc : s(i.castSucc, i.succ) = s(j.castSucc, j.succ) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 hc with ⟨hp, _⟩ | ⟨hp, hq⟩
    · exact Fin.ext (congrArg (fun a : Fin (m + 1) => a.val) hp)
    · have h₁ := congrArg Fin.val hp
      have h₂ := congrArg Fin.val hq
      change i.val = j.val + 1 at h₁
      change i.val + 1 = j.val at h₂
      omega
  have hs : Function.Surjective enc := by
    rintro ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e ?_
    intro a b hab
    have hv := pathGraph_adj.1 ((mem_edgeSet P).1 hab)
    rcases hv with h | h
    · let i : Fin m := ⟨a.val, by have := b.isLt; omega⟩
      refine ⟨i, Subtype.ext ?_⟩
      change s(i.castSucc, i.succ) = s(a, b)
      exact Sym2.eq_iff.2 (Or.inl ⟨Fin.ext rfl, Fin.ext h⟩)
    · let i : Fin m := ⟨b.val, by have := a.isLt; omega⟩
      refine ⟨i, Subtype.ext ?_⟩
      change s(i.castSucc, i.succ) = s(a, b)
      exact Sym2.eq_iff.2 (Or.inr ⟨Fin.ext rfl, Fin.ext h⟩)
  rw [← Nat.card_congr (Equiv.ofBijective enc ⟨he, hs⟩), Nat.card_fin]

theorem pathGraph_isTree (m : ℕ) : (pathGraph (m + 1)).IsTree := by
  exact isTree_iff_connected_and_card.2 ⟨pathGraph_connected m, by
    rw [pathGraph_edgeSet_card, Nat.card_fin]⟩

theorem eigenvalue_zero (m : ℕ) : eigenvalue (0 : Fin (m + 1)) = 0 := by
  simp [eigenvalue, angle]

theorem path_eigenvalue_prod (m : ℕ) :
    (∏ j : {j : Fin (m + 1) // j ≠ 0}, eigenvalue j.val) = (m : ℝ) + 1 := by
  let L := (pathGraph (m + 1)).lapMatrix ℝ
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := diagonal eigenvalue
  have hp : L.charpoly = D.charpoly :=
    AztecTensor.Coordinates.charpoly_eq_of_intertwines (isUnit_modes _) (path_modes_diagonalize _)
  have hsum := AztecCofactor.sum_principal_eq_of_charpoly_eq hp
  rw [AztecCofactor.sum_principal_diagonal_of_zero eigenvalue 0 (eigenvalue_zero m)] at hsum
  have hco (i : Fin (m + 1)) : AztecCofactor.principal L i = (1 : ℝ) := by
    change ((pathGraph (m + 1)).reducedLapMatrix ℝ i).det = 1
    rw [AztecTreeCount.det_reduced_eq_treeCount, AztecTreeCount.treeCount_of_tree (pathGraph_isTree m),
      Nat.cast_one]
  simpa only [hco, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one] using hsum.symm

end AztecPathSpectrum



open scoped BigOperators
open OMA.S_mo_512496 AztecTensor AztecPathSpectrum

namespace AztecQuarter

abbrev PositiveStrictPair (m : ℕ) := {p : StrictPair (Fin m) // 0 < p.val.1.val}

noncomputable def pairValue {m : ℕ} (p : Fin m × Fin m) : ℝ :=
  eigenvalue p.1 + eigenvalue p.2

theorem quarter_eq_positive_product (m : ℕ) :
    quarter m = ∏ p : PositiveStrictPair m, pairValue p.val.val := by
  classical
  let P : Fin m × Fin m → Prop := fun p => 0 < p.1.val ∧ p.1 < p.2
  let e : PositiveStrictPair m ≃ {p : Fin m × Fin m // P p} :=
    ⟨fun q => ⟨q.val.val, q.property, q.val.property⟩,
      fun q => ⟨⟨q.val, q.property.2⟩, q.property.1⟩, fun _ => rfl, fun _ => rfl⟩
  calc
    quarter m = ∏ p : Fin m × Fin m, if P p then pairValue p else 1 := by
      unfold quarter
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : 0 < i.val ∧ i < j
      · simp only [P, h, pairValue, eigenvalue, angle]
        ring
      · simp [P, h]
    _ = ∏ p : {p : Fin m × Fin m // P p}, pairValue p.val := by
      rw [← Finset.prod_filter]
      exact Finset.prod_subtype _ (by simp) _
    _ = _ := (Fintype.prod_equiv e _ _ fun _ => rfl).symm

theorem strict_pair_eigenvalue_product (m : ℕ) :
    (∏ p : StrictPair (Fin (m + 1)), pairValue p.val) =
      ((m : ℝ) + 1) * quarter (m + 1) := by
  classical
  let P : StrictPair (Fin (m + 1)) → Prop := fun p => p.val.1 = 0
  let zeroFirst : {p : StrictPair (Fin (m + 1)) // P p} ≃ {j : Fin (m + 1) // j ≠ 0} := {
    toFun := fun p => ⟨p.val.val.2, by
      have h := p.val.property
      have hz : p.val.val.1 = 0 := p.property
      rw [hz] at h
      exact (Fin.pos_iff_ne_zero.1 h)⟩
    invFun := fun j => ⟨⟨(0, j.val), Fin.pos_iff_ne_zero.2 j.property⟩, rfl⟩
    left_inv := fun p => by
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext p.property.symm rfl
    right_inv := fun _ => rfl }
  let positiveFirst : {p : StrictPair (Fin (m + 1)) // ¬P p} ≃ PositiveStrictPair (m + 1) := {
    toFun := fun p => ⟨p.val, Fin.pos_iff_ne_zero.2 p.property⟩
    invFun := fun p => ⟨p.val, Fin.pos_iff_ne_zero.1 p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hzero : (∏ p : {p : StrictPair (Fin (m + 1)) // P p}, pairValue p.val.val) =
      ∏ j : {j : Fin (m + 1) // j ≠ 0}, eigenvalue j.val := by
    apply Fintype.prod_equiv zeroFirst
    intro p
    have hp : p.val.val.1 = 0 := p.property
    change eigenvalue p.val.val.1 + eigenvalue p.val.val.2 = eigenvalue p.val.val.2
    rw [hp, eigenvalue_zero, zero_add]
  have hpos : (∏ p : {p : StrictPair (Fin (m + 1)) // ¬P p}, pairValue p.val.val) =
      ∏ p : PositiveStrictPair (m + 1), pairValue p.val.val :=
    Fintype.prod_equiv positiveFirst _ _ fun _ => rfl
  rw [← Fintype.prod_subtype_mul_prod_subtype P (fun p => pairValue p.val), hzero, hpos,
    path_eigenvalue_prod, ← quarter_eq_positive_product]

def weakOrigin (m : ℕ) : WeakPair (Fin (m + 1)) := ⟨(0, 0), le_rfl⟩

theorem weak_pair_eigenvalue_product (m : ℕ) :
    (∏ p : {p : WeakPair (Fin (m + 1)) // p ≠ weakOrigin m}, pairValue p.val.val) =
      2 ^ m * ((m : ℝ) + 1) ^ 2 * quarter (m + 1) := by
  classical
  let I := Fin (m + 1)
  let W := {p : WeakPair I // p ≠ weakOrigin m}
  let A := StrictPair I
  let D := {i : I // i ≠ 0}
  let split (p : W) : A ⊕ D :=
    if h : p.val.val.1 = p.val.val.2 then
      .inr ⟨p.val.val.1, fun hz => p.property (Subtype.ext (Prod.ext hz (h.symm.trans hz)))⟩
    else
      .inl ⟨p.val.val, lt_of_le_of_ne p.val.property h⟩
  let join : A ⊕ D → W := fun q => match q with
    | .inl p => ⟨⟨p.val, p.property.le⟩, by
        intro he
        have h₁ : p.val.1 = 0 := congrArg (fun q : WeakPair I => q.val.1) he
        have h₂ : p.val.2 = 0 := congrArg (fun q : WeakPair I => q.val.2) he
        exact p.property.ne (h₁.trans h₂.symm)⟩
    | .inr j => ⟨⟨(j.val, j.val), le_rfl⟩, fun he => j.property
        (congrArg (fun q : WeakPair I => q.val.1) he)⟩
  let e : W ≃ A ⊕ D := {
    toFun := split
    invFun := join
    left_inv := by
      rintro ⟨⟨⟨a,b⟩,hab⟩,hn⟩
      by_cases h : a = b
      · subst b
        simp [split, join]
      · simp [split, join, h]
    right_inv := by
      rintro (p | j)
      · simp [split, join, p.property.ne]
      · simp [split, join] }
  let v : A ⊕ D → ℝ := fun q => match q with
    | .inl p => pairValue p.val
    | .inr j => 2 * eigenvalue j.val
  have heq : (∏ p : W, pairValue p.val.val) = ∏ q : A ⊕ D, v q := by
    apply Fintype.prod_equiv e
    intro p
    change pairValue p.val.val = v (split p)
    by_cases h : p.val.val.1 = p.val.val.2
    · simp only [split, dif_pos h, v, pairValue, ← h]
      ring
    · simp only [split, dif_neg h, v]
  rw [heq, Fintype.prod_sum_type]
  change (∏ p : StrictPair I, pairValue p.val) * (∏ j : D, 2 * eigenvalue j.val) = _
  have hcard : Fintype.card D = m := by
    unfold D I
    rw [Fintype.card_subtype_compl (fun j : Fin (m + 1) => j = 0), Fintype.card_subtype_eq,
      Fintype.card_fin, Nat.add_sub_cancel]
  rw [strict_pair_eigenvalue_product, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    hcard, path_eigenvalue_prod]
  ring

end AztecQuarter



open OMA.S_mo_512496 Matrix
open scoped BigOperators

namespace AztecSigned

abbrev Distinct (k : ℕ) := {p : Square k // p.1.1 ≠ p.2.1}

open scoped Classical in
set_option maxHeartbeats 1400000 in
theorem signed_cofactor (k : ℕ) (fork : Bool) (r : Distinct k) :
    (((signed k fork).lapMatrix ℚ).submatrix
      (Subtype.val : {p : Distinct k // p ≠ r} → Distinct k) Subtype.val).det =
      (trees (signed k fork) : ℚ) := by
  exact AztecTreeCount.det_lap_submatrix_eq_treeCount (V := Distinct k) (K := ℚ) (signed k fork) r

theorem card_distinct (k : ℕ) : Fintype.card (Distinct k) =
    (2 * (k + 2)) * (2 * (k + 2) - 2) := by
  classical
  let E : Distinct k ≃ Σ x : Letter k, {y : Letter k // x.1 ≠ y.1} :=
    ⟨fun p => ⟨p.val.1, p.val.2, p.property⟩, fun p => ⟨(p.1, p.2.val), p.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hD (x : Letter k) : Fintype.card {y : Letter k // x.1 ≠ y.1} = (k + 1) * 2 := by
    let F : {y : Letter k // x.1 ≠ y.1} ≃ ({y : Fin (k + 2) // y ≠ x.1} × Bool) :=
      ⟨fun y => (⟨y.val.1, Ne.symm y.property⟩, y.val.2),
        fun y => ⟨(y.1.val, y.2), Ne.symm y.1.property⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr F, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_subtype_compl (fun y : Fin (k + 2) => y = x.1), Fintype.card_subtype_eq,
      Fintype.card_fin]
    rfl
  rw [Fintype.card_congr E, Fintype.card_sigma]
  simp only [hD, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  have hm : 2 * (k + 2) - 2 = (k + 1) * 2 := by omega
  rw [hm, Nat.mul_comm 2 (k + 2)]
  rfl

end AztecSigned



open Matrix SimpleGraph
open scoped BigOperators Classical

namespace AztecMoves

variable {V S K : Type*} [Fintype V] [DecidableEq V] [Fintype S] [Ring K]

def moveGraph (gen : S → V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j => ∃ g, gen g i = j

omit [Fintype V] [DecidableEq V] [Fintype S] in
theorem moveGraph_adj (gen : S → V → V) (hinv : ∀ g, Function.Involutive (gen g)) (i j : V) :
    (moveGraph gen).Adj i j ↔ i ≠ j ∧ ∃ g, gen g i = j := by
  rw [moveGraph, fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, Or.inl⟩
  rintro (h | ⟨g, hg⟩)
  · exact h
  · exact ⟨g, (congrArg (gen g) hg).symm.trans (hinv g j)⟩

noncomputable def moveLaplacian (K : Type*) [Ring K] (gen : S → V → V) : Matrix V V K :=
  fun i j => ∑ g, ((if i = j then 1 else 0) - (if gen g i = j then 1 else 0))

theorem row_sum_moveLaplacian (gen : S → V → V) (i : V) :
    ∑ j, moveLaplacian K gen i j = 0 := by
  simp only [moveLaplacian]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ => ?_
  simp [Finset.sum_sub_distrib]

theorem row_sum_lapMatrix (G : SimpleGraph V) (i : V) :
    ∑ j, G.lapMatrix K i j = 0 := by
  simpa [Matrix.mulVec_apply, dotProduct] using
    congrFun (G.lapMatrix_mulVec_const_eq_zero (R := K)) i

theorem lapMatrix_eq_moveLaplacian (gen : S → V → V)
    (hinv : ∀ g, Function.Involutive (gen g))
    (huniq : ∀ ⦃g h : S⦄ ⦃i : V⦄, gen g i ≠ i → gen g i = gen h i → g = h) :
    (moveGraph gen).lapMatrix K = moveLaplacian K gen := by
  let G := moveGraph gen
  let L := G.lapMatrix K
  let A := moveLaplacian K gen
  have hoff {i j : V} (hij : i ≠ j) : L i j = A i j := by
    have hL : L i j = -(if G.Adj i j then 1 else 0) := by
      simp [L, lapMatrix, degMatrix, diagonal_apply_ne _ hij, adjMatrix_apply]
    have hA : A i j = -(∑ g : S, if gen g i = j then (1 : K) else 0) := by
      simp [A, moveLaplacian, hij, Finset.sum_neg_distrib]
    rw [hL, hA]
    congr 1
    by_cases ht : ∃ g, gen g i = j
    · obtain ⟨g, hg⟩ := ht
      have hG : G.Adj i j := (moveGraph_adj gen hinv i j).2 ⟨hij, g, hg⟩
      rw [if_pos hG, Finset.sum_eq_single g, if_pos hg]
      · intro r _ hr
        apply if_neg
        intro hri
        exact hr (huniq (hri.trans_ne hij.symm) (hri.trans hg.symm))
      · simp
    · have hG : ¬G.Adj i j := fun h => ht ((moveGraph_adj gen hinv i j).1 h).2
      rw [if_neg hG]
      exact (Finset.sum_eq_zero fun g _ => if_neg (fun hg => ht ⟨g, hg⟩)).symm
  apply Matrix.ext
  intro i j
  change L i j = A i j
  by_cases h : i = j
  · subst j
    have hz : ∑ k, (L i k - A i k) = 0 := by
      rw [Finset.sum_sub_distrib, row_sum_lapMatrix G i, row_sum_moveLaplacian gen i, sub_zero]
    have hsingle : (∑ k, (L i k - A i k)) = L i i - A i i := by
      apply Finset.sum_eq_single i
      · intro k _ hk
        rw [hoff hk.symm, sub_self]
      · simp
    exact sub_eq_zero.mp (hsingle.symm.trans hz)
  · exact hoff h

theorem moveLaplacian_mulVec (gen : S → V → V) (z : V → K) (i : V) :
    (moveLaplacian K gen *ᵥ z) i = ∑ g, (z i - z (gen g i)) := by
  change (∑ j, (∑ g, ((if i = j then 1 else 0) - (if gen g i = j then 1 else 0))) * z j) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul]

omit [Fintype S] in
theorem lapMatrix_congr {G H : SimpleGraph V} [dG : DecidableRel G.Adj]
    [dH : DecidableRel H.Adj] (h : G = H) : G.lapMatrix K = H.lapMatrix K := by
  subst H
  have hEq : dG = dH := Subsingleton.elim _ _
  cases hEq
  rfl

end AztecMoves



open Matrix

namespace AztecBlockDet

def blockThree {I J H K : Type*} [Zero K] (A : Matrix I I K) (B : Matrix J J K)
    (C : Matrix H H K) : Matrix (I ⊕ J ⊕ H) (I ⊕ J ⊕ H) K :=
  fromBlocks A 0 0 (fromBlocks B 0 0 C)

section Update

variable {V C K : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable [CommRing K]

/-- The block-normalized operator is the identity on the component constants. The
determinant of an update on these constants is therefore a small determinant. -/
theorem det_update_of_fixed_columns (B : Matrix V V K) (U : Matrix V C K)
    (M D : Matrix C C K) (hB : B * U = U) (hD : (Uᵀ * U) * D = 1) :
    (B + U * (M - D) * Uᵀ).det = B.det * (M * (Uᵀ * U)).det := by
  have hfact : B + U * (M - D) * Uᵀ = B * (1 + U * (M - D) * Uᵀ) := by
    rw [Matrix.mul_add, mul_one, ← Matrix.mul_assoc B, ← Matrix.mul_assoc B, hB]
  rw [hfact, Matrix.det_mul, Matrix.det_one_add_mul_comm]
  have hsmall : 1 + Uᵀ * (U * (M - D)) = (Uᵀ * U) * M := by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, hD]
    abel
  rw [hsmall, Matrix.det_mul, Matrix.det_mul M, mul_comm (Uᵀ * U).det M.det]

end Update

section Swap

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

/-- In a two-sheet matrix with exchange symmetry, the two eigenspaces of the
exchange give the sum and the difference of its blocks. -/
theorem det_swap_blocks (B C : Matrix ι ι K) :
    (fromBlocks B C C B).det = (B + C).det * (B - C).det := by
  let P : Matrix (ι ⊕ ι) (ι ⊕ ι) K := fromBlocks 1 1 1 (-1)
  have hcomm : fromBlocks B C C B * P = P * fromBlocks (B + C) 0 0 (B - C) := by
    unfold P
    simp only [fromBlocks_multiply, mul_one, mul_neg, one_mul, neg_mul, mul_zero,
      zero_add, add_zero, sub_eq_add_neg, neg_add, neg_neg]
    rw [add_comm C B, add_comm (-B) C]
  have hP : P * P = (2 : K) • 1 := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;>
      simp [P, fromBlocks_multiply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    all_goals split_ifs <;> norm_num
  have hn : P.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hP
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, hz, zero_mul] at h
    exact pow_ne_zero _ (by norm_num : (2 : K) ≠ 0) h.symm
  have h := congrArg Matrix.det hcomm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁] at h
  exact mul_right_cancel₀ hn (h.trans (mul_comm _ _))

end Swap

end AztecBlockDet



open SimpleGraph

namespace AztecTreeCount

open scoped Classical in
/-- A connected graph with as many edges as vertices has one spanning tree
for each edge of any one of its cycles. -/
theorem treeCount_eq_cycle_card {V : Type*} [Fintype V] [DecidableEq (Sym2 V)] {G : SimpleGraph V}
    {u : V} (hG : G.Connected) (hn : Nat.card G.edgeSet = Nat.card V)
    {p : G.Walk u u} (hp : p.IsCycle) : treeCount G = p.edges.toFinset.card := by
  let S := p.edges.toFinset
  have hnotBridge (e : S) : ¬G.IsBridge e.val := fun h =>
    h.notMem_edges_of_isCycle hp (List.mem_toFinset.mp e.property)
  have hdelete (e : S) : (G.deleteEdges {e.val}).IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.2
    refine ⟨?_, ?_⟩
    · have h := hnotBridge e
      generalize e.val = a at h ⊢
      obtain ⟨x, y⟩ := a
      exact hG.connected_delete_edge_of_not_isBridge h
    · rw [Nat.card_coe_set_eq, edgeSet_deleteEdges, Set.ncard_sdiff_singleton_add_one]
      · rwa [← Nat.card_coe_set_eq]
      · exact p.edges_subset_edgeSet (List.mem_toFinset.mp e.property)
  let f (e : S) : {T : SimpleGraph V // T ≤ G ∧ T.IsTree} :=
    ⟨G.deleteEdges {e.val}, G.deleteEdges_le _, hdelete e⟩
  have hinj : Function.Injective f := by
    intro e d he
    apply Subtype.ext
    by_contra hne
    have heg : e.val ∈ G.edgeSet := p.edges_subset_edgeSet (List.mem_toFinset.mp e.property)
    have hmem : e.val ∈ (f d).val.edgeSet := by
      change e.val ∈ (G.deleteEdges {d.val}).edgeSet
      rw [edgeSet_deleteEdges]
      exact ⟨heg, hne⟩
    rw [← he] at hmem
    change e.val ∈ (G.deleteEdges {e.val}).edgeSet at hmem
    rw [edgeSet_deleteEdges] at hmem
    exact hmem.2 rfl
  have hsurj : Function.Surjective f := by
    intro T
    have hT : T.val.edgeSet ⊆ G.edgeSet := edgeSet_mono T.property.1
    have hc : (G.edgeSet \ T.val.edgeSet).ncard = 1 := by
      have h := Set.ncard_sdiff_add_ncard_of_subset hT
      have htree := (SimpleGraph.isTree_iff_connected_and_card.1 T.property.2).2
      rw [Nat.card_coe_set_eq, ← hn, Nat.card_coe_set_eq] at htree
      omega
    obtain ⟨e, he⟩ := Set.ncard_eq_one.1 hc
    have hsub : G.edgeSet \ {e} = T.val.edgeSet := by
      ext a
      constructor
      · intro ha
        by_contra hat
        have hm : a ∈ G.edgeSet \ T.val.edgeSet := ⟨ha.1, hat⟩
        rw [he] at hm
        exact ha.2 hm
      · intro ha
        refine ⟨hT ha, ?_⟩
        intro hh
        have hm : a ∈ G.edgeSet \ T.val.edgeSet := he.symm ▸ hh
        exact hm.2 ha
    have heC : e ∈ p.edges := by
      by_contra h
      have hmem : ∀ a ∈ p.edges, a ∈ T.val.edgeSet := by
        intro a ha
        rw [← hsub]
        exact ⟨p.edges_subset_edgeSet ha, fun heq => h (heq ▸ ha)⟩
      exact T.property.2.isAcyclic (p.transfer T.val hmem) (hp.transfer hmem)
    refine ⟨⟨e, List.mem_toFinset.mpr heC⟩, Subtype.ext (edgeSet_injective ?_)⟩
    change (G.deleteEdges {e}).edgeSet = T.val.edgeSet
    rw [edgeSet_deleteEdges, hsub]
  calc
    treeCount G = Nat.card S := (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
    _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end AztecTreeCount



open OMA.S_mo_512496
open scoped BigOperators

namespace AztecSigned

abbrev Gen (k : ℕ) := Fin (k + 1) ⊕ Unit

def swaps (k : ℕ) (fork : Bool) : Gen k → List (Letter k × Letter k)
  | .inl i => [((i.castSucc, false), (i.succ, false)), ((i.castSucc, true), (i.succ, true))]
  | .inr _ => if fork then [((0, false), (1, true)), ((0, true), (1, false))]
    else [((0, false), (0, true))]

def moved (k : ℕ) (fork : Bool) (g : Gen k) : Letter k → Letter k := applySwaps (swaps k fork g)

theorem signedSwaps_eq (k : ℕ) (fork : Bool) :
    signedSwaps k fork = List.ofFn (fun i => swaps k fork (.inl i)) ++ [swaps k fork (.inr ())] := by
  unfold signedSwaps adjacent
  rw [List.map_ofFn]
  rfl

theorem mem_signedSwaps_iff {k : ℕ} {fork : Bool} {a : List (Letter k × Letter k)} :
    a ∈ signedSwaps k fork ↔ ∃ g, swaps k fork g = a := by
  rw [signedSwaps_eq, List.mem_append, List.mem_ofFn, List.mem_singleton, Sum.exists]
  simp only [eq_comm]
  apply or_congr Iff.rfl
  exact ⟨fun h => ⟨(), h⟩, fun ⟨⟨⟩, h⟩ => h⟩

theorem sum_signedSwaps {R : Type*} [AddCommMonoid R] (k : ℕ) (fork : Bool)
    (f : List (Letter k × Letter k) → R) :
    ((signedSwaps k fork).map f).sum = ∑ g : Gen k, f (swaps k fork g) := by
  rw [signedSwaps_eq, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    Fintype.sum_sum_type]
  simp

theorem moved_left {k : ℕ} {fork : Bool} (i : Fin (k + 1)) (x : Letter k) :
    moved k fork (.inl i) x = (Equiv.swap i.castSucc i.succ x.1, x.2) := by
  rcases x with ⟨j,s⟩
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have h' := congrArg (fun z : Fin (k + 2) => z.val) h
    change i.val = i.val + 1 at h'
    omega
  cases s <;> by_cases h₁ : j = i.castSucc <;> by_cases h₂ : j = i.succ <;>
    simp_all [moved, swaps, applySwaps, Equiv.swap_apply_def]

theorem moved_right_B {k : ℕ} (x : Letter k) :
    moved k false (.inr ()) x = if x.1 = 0 then (x.1, !x.2) else x := by
  rcases x with ⟨i,s⟩
  cases s <;> by_cases hi : i = 0 <;>
    simp_all [moved, swaps, applySwaps, Equiv.swap_apply_def]

theorem moved_right_D {k : ℕ} (x : Letter k) :
    moved k true (.inr ()) x = if x.1 = 0 ∨ x.1 = 1 then
      (Equiv.swap 0 1 x.1, !x.2) else x := by
  rcases x with ⟨i,s⟩
  cases s <;> by_cases h₀ : i = 0 <;> by_cases h₁ : i = 1 <;>
    simp_all [moved, swaps, applySwaps, Equiv.swap_apply_def]

def absolutePermutation (k : ℕ) (fork : Bool) : Gen k → Equiv.Perm (Fin (k + 2))
  | .inl i => Equiv.swap i.castSucc i.succ
  | .inr _ => if fork then Equiv.swap 0 1 else Equiv.refl _

theorem moved_absolute (k : ℕ) (fork : Bool) (g : Gen k) (x : Letter k) :
    (moved k fork g x).1 = absolutePermutation k fork g x.1 := by
  rcases g with i | ⟨⟩
  · rw [moved_left]
    rfl
  · cases fork
    · rw [moved_right_B]
      split_ifs <;> rfl
    · rw [moved_right_D]
      by_cases h : x.1 = 0 ∨ x.1 = 1
      · rw [if_pos h]
        rfl
      · rw [if_neg h, absolutePermutation, if_pos rfl,
          Equiv.swap_apply_of_ne_of_ne (fun h₀ => h (.inl h₀)) (fun h₁ => h (.inr h₁))]

def opposite {k : ℕ} (x : Letter k) : Letter k := (x.1, !x.2)

theorem moved_opposite {k : ℕ} {fork : Bool} (g : Gen k) (x : Letter k) :
    moved k fork g (opposite x) = opposite (moved k fork g x) := by
  rcases g with i | ⟨⟩
  · simp only [moved_left, opposite]
  · cases fork
    · rw [moved_right_B, moved_right_B]
      by_cases h : x.1 = 0 <;> simp [opposite, h]
    · rw [moved_right_D, moved_right_D]
      by_cases h : x.1 = 0 ∨ x.1 = 1 <;> simp [opposite, h]

theorem moved_involution {k : ℕ} (fork : Bool) (g : Gen k) :
    Function.Involutive (moved k fork g) := by
  intro x
  rcases g with i | ⟨⟩
  · simp only [moved_left]
    exact Prod.ext (Equiv.swap_apply_self _ _ _) rfl
  · rcases x with ⟨a,b⟩
    cases fork
    · rw [moved_right_B, moved_right_B]
      by_cases h : a = 0 <;> simp [h]
    · rw [moved_right_D, moved_right_D]
      rcases eq_or_ne a 0 with h₀ | h₀
      · simp [h₀]
      · rcases eq_or_ne a 1 with h₁ | h₁
        · simp [h₁]
        · simp [h₀, h₁]

theorem moved_right_flips_sign {k : ℕ} {fork : Bool} {x : Letter k}
    (hm : moved k fork (.inr ()) x ≠ x) : (moved k fork (.inr ()) x).2 ≠ x.2 := by
  cases fork
  · by_cases hx : x.1 = 0
    · simp [moved_right_B, hx]
    · exact (hm (by simp [moved_right_B, hx])).elim
  · by_cases hx : x.1 = 0 ∨ x.1 = 1
    · simp [moved_right_D, hx]
    · exact (hm (by simp [moved_right_D, hx])).elim

theorem moved_left_endpoints {k : ℕ} {fork : Bool} (i : Fin (k + 1)) (x : Letter k)
    (hm : moved k fork (.inl i) x ≠ x) :
    (x.1 = i.castSucc ∧ (moved k fork (.inl i) x).1 = i.succ) ∨
      (x.1 = i.succ ∧ (moved k fork (.inl i) x).1 = i.castSucc) := by
  by_cases ha : x.1 = i.castSucc
  · exact Or.inl ⟨ha, by simp [moved_left, ha]⟩
  by_cases hb : x.1 = i.succ
  · exact Or.inr ⟨hb, by simp [moved_left, hb]⟩
  exact (hm (by rw [moved_left, Equiv.swap_apply_of_ne_of_ne ha hb])).elim

theorem generator_unique {k : ℕ} {fork : Bool} {g h : Gen k} {x : Letter k}
    (hm : moved k fork g x ≠ x) (he : moved k fork g x = moved k fork h x) : g = h := by
  have hm' : moved k fork h x ≠ x := he ▸ hm
  rcases g with i | ⟨⟩ <;> rcases h with j | ⟨⟩
  · have hEq := congrArg Prod.fst he
    rcases moved_left_endpoints i x hm with ⟨hix,hiY⟩ | ⟨hix,hiY⟩ <;>
      rcases moved_left_endpoints j x hm' with ⟨hjx,hjY⟩ | ⟨hjx,hjY⟩
    · exact congrArg Sum.inl (Fin.ext (congrArg (fun z : Fin (k + 2) => z.val) (hix.symm.trans hjx)))
    · have h₁ := congrArg (fun z : Fin (k + 2) => z.val) (hix.symm.trans hjx)
      have h₂ := congrArg (fun z : Fin (k + 2) => z.val) (hiY.symm.trans (hEq.trans hjY))
      change i.val = j.val + 1 at h₁
      change i.val + 1 = j.val at h₂
      omega
    · have h₁ := congrArg (fun z : Fin (k + 2) => z.val) (hix.symm.trans hjx)
      have h₂ := congrArg (fun z : Fin (k + 2) => z.val) (hiY.symm.trans (hEq.trans hjY))
      change i.val + 1 = j.val at h₁
      change i.val = j.val + 1 at h₂
      omega
    · exact congrArg Sum.inl (Fin.ext (Nat.add_right_cancel
        (congrArg (fun z : Fin (k + 2) => z.val) (hix.symm.trans hjx))))
  · exact (moved_right_flips_sign hm' (by rw [← he, moved_left])).elim
  · exact (moved_right_flips_sign hm (by rw [he, moved_left])).elim
  · rfl

def simultaneously (k : ℕ) (fork : Bool) (g : Gen k) (p : Square k) : Square k :=
  (moved k fork g p.1, moved k fork g p.2)

theorem simultaneous_involution {k : ℕ} (fork : Bool) (g : Gen k) :
    Function.Involutive (simultaneously k fork g) := by
  intro p
  exact Prod.ext (moved_involution fork g p.1) (moved_involution fork g p.2)

theorem simultaneous_unique {k : ℕ} {fork : Bool} {g h : Gen k} {p : Square k}
    (hm : simultaneously k fork g p ≠ p)
    (he : simultaneously k fork g p = simultaneously k fork h p) : g = h := by
  by_cases hp : moved k fork g p.1 = p.1
  · exact generator_unique (fun h₂ => hm (Prod.ext hp h₂)) (congrArg Prod.snd he)
  · exact generator_unique hp (congrArg Prod.fst he)

end AztecSigned



open OMA.S_mo_512496 Matrix SimpleGraph
open scoped BigOperators

namespace AztecSigned

def letterGraph (k : ℕ) (fork : Bool) : SimpleGraph (Letter k) :=
  AztecMoves.moveGraph (moved k fork)

def pairActionGraph (k : ℕ) (fork : Bool) : SimpleGraph (Square k) :=
  AztecMoves.moveGraph (simultaneously k fork)

def distinctMove (k : ℕ) (fork : Bool) (g : Gen k) (x : Distinct k) : Distinct k :=
  ⟨simultaneously k fork g x.val, by
    change (moved k fork g x.val.1).1 ≠ (moved k fork g x.val.2).1
    rw [moved_absolute, moved_absolute]
    exact (absolutePermutation k fork g).injective.ne x.property⟩

theorem distinct_involution {k : ℕ} (fork : Bool) (g : Gen k) :
    Function.Involutive (distinctMove k fork g) :=
  fun x => Subtype.ext (simultaneous_involution fork g x.val)

theorem distinct_unique {k : ℕ} {fork : Bool} {g h : Gen k} {x : Distinct k}
    (hm : distinctMove k fork g x ≠ x)
    (he : distinctMove k fork g x = distinctMove k fork h x) : g = h :=
  simultaneous_unique (fun a => hm (Subtype.ext a)) (congrArg Subtype.val he)

theorem signed_eq_moveGraph (k : ℕ) (fork : Bool) :
    signed k fork = AztecMoves.moveGraph (distinctMove k fork) := by
  unfold signed pairGraph AztecMoves.moveGraph
  congr 1
  funext x y
  apply propext
  constructor
  · rintro ⟨f, h, he⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    obtain ⟨g, rfl⟩ := mem_signedSwaps_iff.mp hs
    exact ⟨g, Subtype.ext he⟩
  · rintro ⟨g, hg⟩
    exact ⟨applySwaps (swaps k fork g),
      List.mem_map.mpr ⟨swaps k fork g, mem_signedSwaps_iff.mpr ⟨g, rfl⟩, rfl⟩,
      congrArg Subtype.val hg⟩

open scoped Classical in
theorem letter_lap (k : ℕ) (fork : Bool) :
    (letterGraph k fork).lapMatrix ℚ = singleLap k fork := by
  have he : (letterGraph k fork).lapMatrix ℚ = AztecMoves.moveLaplacian ℚ (moved k fork) :=
    AztecMoves.lapMatrix_eq_moveLaplacian (K := ℚ) (moved k fork) (moved_involution fork)
      (@generator_unique k fork)
  rw [he]
  apply Matrix.ext
  intro i j
  unfold AztecMoves.moveLaplacian singleLap
  rw [sum_signedSwaps]
  apply Finset.sum_congr rfl
  intro g _
  rfl

theorem delta_prod {I J : Type} [DecidableEq I] [DecidableEq J] (x y : I × J) :
    delta x.1 y.1 * delta x.2 y.2 = delta x y := by
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp [delta, Prod.ext_iff, h₁, h₂]

open scoped Classical in
theorem pair_lap_apply (k : ℕ) (fork : Bool) (x y : Square k) :
    (pairActionGraph k fork).lapMatrix ℚ x y =
      ((signedSwaps k fork).map fun es => delta x.1 y.1 * delta x.2 y.2 -
        delta (applySwaps es x.1) y.1 * delta (applySwaps es x.2) y.2).sum := by
  have he : (pairActionGraph k fork).lapMatrix ℚ = AztecMoves.moveLaplacian ℚ (simultaneously k fork) :=
    AztecMoves.lapMatrix_eq_moveLaplacian (K := ℚ) (simultaneously k fork)
      (simultaneous_involution fork) (@simultaneous_unique k fork)
  rw [he, sum_signedSwaps]
  unfold AztecMoves.moveLaplacian
  apply Finset.sum_congr rfl
  intro g _
  rw [delta_prod]
  change delta x y - delta (simultaneously k fork g x) y = _
  rw [← delta_prod (simultaneously k fork g x) y]
  rfl

def pack (k : ℕ) : Letter k ⊕ Letter k ⊕ Distinct k → Square k
  | .inl x => (x,x)
  | .inr (.inl x) => (x, opposite x)
  | .inr (.inr p) => p.val

def unpack (k : ℕ) (p : Square k) : Letter k ⊕ Letter k ⊕ Distinct k :=
  if h : p.1.1 = p.2.1 then
    if p.1.2 = p.2.2 then .inl p.1 else .inr (.inl p.1)
  else .inr (.inr ⟨p,h⟩)

def componentEquiv (k : ℕ) : (Letter k ⊕ Letter k ⊕ Distinct k) ≃ Square k where
  toFun := pack k
  invFun := unpack k
  left_inv := by
    rintro (x | x | p)
    · simp [pack, unpack]
    · simp [pack, unpack, opposite]
    · simp [pack, unpack, p.property]
  right_inv p := by
    by_cases h : p.1.1 = p.2.1
    · by_cases hs : p.1.2 = p.2.2
      · simp only [unpack, dif_pos h, if_pos hs, pack]
        exact Prod.ext rfl (Prod.ext h hs)
      · simp only [unpack, dif_pos h, if_neg hs, pack, opposite]
        refine Prod.ext rfl (Prod.ext h ?_)
        cases ha : p.1.2 <;> cases hb : p.2.2 <;> simp_all
    · simp [unpack, h, pack]

def movesOnComponents (k : ℕ) (fork : Bool) (g : Gen k) :
    (Letter k ⊕ Letter k ⊕ Distinct k) → (Letter k ⊕ Letter k ⊕ Distinct k)
  | .inl x => .inl (moved k fork g x)
  | .inr (.inl x) => .inr (.inl (moved k fork g x))
  | .inr (.inr x) => .inr (.inr (distinctMove k fork g x))

theorem pack_moved {k : ℕ} (fork : Bool) (g : Gen k) (p : Letter k ⊕ Letter k ⊕ Distinct k) :
    simultaneously k fork g (pack k p) = pack k (movesOnComponents k fork g p) := by
  rcases p with x | x | x
  · rfl
  · simp only [pack, simultaneously, movesOnComponents, moved_opposite]
  · rfl

open scoped Classical in
theorem pair_lap_blocks (k : ℕ) (fork : Bool) :
    ((pairActionGraph k fork).lapMatrix ℚ).submatrix (pack k) (pack k) =
      AztecBlockDet.blockThree ((letterGraph k fork).lapMatrix ℚ)
        ((letterGraph k fork).lapMatrix ℚ) ((signed k fork).lapMatrix ℚ) := by
  have hP : (pairActionGraph k fork).lapMatrix ℚ = AztecMoves.moveLaplacian ℚ (simultaneously k fork) :=
    AztecMoves.lapMatrix_eq_moveLaplacian (K := ℚ) (simultaneously k fork)
      (simultaneous_involution fork) (@simultaneous_unique k fork)
  have hL : (letterGraph k fork).lapMatrix ℚ = AztecMoves.moveLaplacian ℚ (moved k fork) :=
    AztecMoves.lapMatrix_eq_moveLaplacian (K := ℚ) (moved k fork) (moved_involution fork)
      (@generator_unique k fork)
  have hD : (signed k fork).lapMatrix ℚ = AztecMoves.moveLaplacian ℚ (distinctMove k fork) :=
    (congrArg (fun G : SimpleGraph (Distinct k) => G.lapMatrix ℚ) (signed_eq_moveGraph k fork)).trans
      (AztecMoves.lapMatrix_eq_moveLaplacian (K := ℚ) (distinctMove k fork)
        (distinct_involution fork) (@distinct_unique k fork))
  rw [hP, hL, hD]
  have hinj : Function.Injective (pack k) := (componentEquiv k).injective
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, AztecMoves.moveLaplacian, pack_moved, hinj.eq_iff]
  cases i with
  | inl i =>
    rcases j with j | j | j <;>
      simp [AztecBlockDet.blockThree, movesOnComponents, AztecMoves.moveLaplacian]
  | inr i =>
    rcases i with i | i <;> rcases j with j | j | j <;>
      simp [AztecBlockDet.blockThree, movesOnComponents, AztecMoves.moveLaplacian]

end AztecSigned



open OMA.S_mo_512496 SimpleGraph

namespace AztecSigned

def Cross {k : ℕ} (fork : Bool) (x y : Letter k) : Prop :=
  x.2 ≠ y.2 ∧ (if fork then
    (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0)
  else x.1 = 0 ∧ y.1 = 0)

theorem letterGraph_adj_iff {k : ℕ} {fork : Bool} {x y : Letter k} :
    (letterGraph k fork).Adj x y ↔
      (x.2 = y.2 ∧ (pathGraph (k + 2)).Adj x.1 y.1) ∨ Cross fork x y := by
  rw [letterGraph, AztecMoves.moveGraph_adj (moved k fork) (moved_involution fork)]
  constructor
  · rintro ⟨hxy, g, hg⟩
    have hm : moved k fork g x ≠ x := fun h => hxy (h.symm.trans hg)
    rcases g with i | ⟨⟩
    · have hsign : x.2 = y.2 := by
        have h := congrArg Prod.snd hg
        rw [moved_left] at h
        exact h
      refine Or.inl ⟨hsign, pathGraph_adj.2 ?_⟩
      rcases moved_left_endpoints i x hm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · left
        rw [h₁, ← hg, h₂]
        rfl
      · right
        rw [h₁, ← hg, h₂]
        rfl
    · refine Or.inr ⟨fun h => moved_right_flips_sign hm ((congrArg Prod.snd hg).trans h.symm), ?_⟩
      have hg := hg
      change moved k fork (.inr ()) x = y at hg
      have hm := hm
      change moved k fork (.inr ()) x ≠ x at hm
      cases fork
      · have hx : x.1 = 0 := by
          by_contra h
          exact hm (by simp [moved_right_B, h])
        have hy : y.1 = 0 := by simpa [moved_right_B, hx] using (congrArg Prod.fst hg).symm
        exact ⟨hx, hy⟩
      · have hx : x.1 = 0 ∨ x.1 = 1 := by
          by_contra h
          exact hm (by simp [moved_right_D, h])
        rcases hx with h₀ | h₁
        · exact Or.inl ⟨h₀, by simpa [moved_right_D, h₀] using (congrArg Prod.fst hg).symm⟩
        · exact Or.inr ⟨h₁, by simpa [moved_right_D, h₁] using (congrArg Prod.fst hg).symm⟩
  · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
    · refine ⟨fun he => h.ne (congrArg Prod.fst he), ?_⟩
      rcases pathGraph_adj.1 h with h₁ | h₁
      · let i : Fin (k + 1) := ⟨x.1.val, by have := y.1.isLt; omega⟩
        have hx : i.castSucc = x.1 := Fin.ext rfl
        have hy : i.succ = y.1 := Fin.ext h₁
        exact ⟨.inl i, by rw [moved_left, hx, hy]; simp [hs]⟩
      · let i : Fin (k + 1) := ⟨y.1.val, by have := x.1.isLt; omega⟩
        have hx : i.succ = x.1 := Fin.ext h₁
        have hy : i.castSucc = y.1 := Fin.ext rfl
        exact ⟨.inl i, by rw [moved_left, hx, hy]; simp [hs]⟩
    · refine ⟨fun he => hs (congrArg Prod.snd he), .inr (), ?_⟩
      have hsign : (!x.2) = y.2 := by
        cases ha : x.2 <;> cases hb : y.2 <;> simp_all
      cases fork
      · obtain ⟨hx, hy⟩ := h
        rw [moved_right_B, if_pos hx]
        exact Prod.ext (hx.trans hy.symm) hsign
      · rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [moved_right_D, if_pos (Or.inl hx)]
          exact Prod.ext (by simp [hx, hy]) hsign
        · rw [moved_right_D, if_pos (Or.inr hx)]
          exact Prod.ext (by simp [hx, hy]) hsign

def intoLetterGraph {k : ℕ} (fork : Bool) (sign : Bool) :
    pathGraph (k + 2) →g letterGraph k fork where
  toFun i := (i, sign)
  map_rel' h := letterGraph_adj_iff.2 (Or.inl ⟨rfl, h⟩)

theorem same_sign_reachable {k : ℕ} (fork sign : Bool) (i j : Fin (k + 2)) :
    (letterGraph k fork).Reachable (i, sign) (j, sign) :=
  ((pathGraph_connected (k + 1)).preconnected i j).map (intoLetterGraph fork sign)

theorem letterGraph_connected (k : ℕ) (fork : Bool) : (letterGraph k fork).Connected := by
  have hsign : (letterGraph k fork).Reachable ((0 : Fin (k + 2)), false) (0, true) := by
    cases fork
    · exact (letterGraph_adj_iff.2 (Or.inr (by simp [Cross]))).reachable
    · have h : (letterGraph k true).Adj ((0 : Fin (k + 2)), false) (1, true) :=
        letterGraph_adj_iff.2 (Or.inr (by simp [Cross]))
      exact h.reachable.trans (same_sign_reachable true true 1 0)
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨((0 : Fin (k + 2)), false), ?_⟩
  rintro ⟨i, s⟩
  cases s
  · exact same_sign_reachable fork false 0 i
  · exact hsign.trans (same_sign_reachable fork true 0 i)

end AztecSigned



open OMA.S_mo_512496 SimpleGraph

namespace AztecSigned

def ordinaryEdge {k : ℕ} (p : Fin (k + 1) × Bool) : Sym2 (Letter k) :=
  s((p.1.castSucc, p.2), (p.1.succ, p.2))

theorem ordinaryEdge_injective (k : ℕ) : Function.Injective (ordinaryEdge (k := k)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  rcases Sym2.eq_iff.1 h with ⟨h₁, _⟩ | ⟨h₁,h₂⟩
  · have hs := congrArg (fun x : Letter k => x.2) h₁
    exact Prod.ext (Fin.ext (congrArg (fun x : Letter k => x.1.val) h₁)) hs
  · have h₁' := congrArg (fun x : Letter k => x.1.val) h₁
    have h₂' := congrArg (fun x : Letter k => x.1.val) h₂
    change i.val = j.val + 1 at h₁'
    change i.val + 1 = j.val at h₂'
    omega

def ordinaryEdges (k : ℕ) : Finset (Sym2 (Letter k)) := Finset.univ.image ordinaryEdge

def forkEdges (k : ℕ) (fork : Bool) : Finset (Sym2 (Letter k)) :=
  if fork then {s((0,false),(1,true)), s((0,true),(1,false))}
  else {s((0,false),(0,true))}

theorem mem_ordinaryEdges {k : ℕ} {x y : Letter k} : s(x,y) ∈ ordinaryEdges k ↔
    x.2 = y.2 ∧ (pathGraph (k + 2)).Adj x.1 y.1 := by
  constructor
  · intro h
    obtain ⟨⟨i,s⟩, _, hi⟩ := Finset.mem_image.1 h
    rcases Sym2.eq_iff.1 hi with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · rw [← hx, ← hy]
      exact ⟨rfl, pathGraph_adj.2 (Or.inl rfl)⟩
    · rw [← hx, ← hy]
      exact ⟨rfl, pathGraph_adj.2 (Or.inr rfl)⟩
  · rintro ⟨hs, ha⟩
    rcases pathGraph_adj.1 ha with h | h
    · let i : Fin (k + 1) := ⟨x.1.val, by have := y.1.isLt; omega⟩
      refine Finset.mem_image.2 ⟨(i, x.2), Finset.mem_univ _, Sym2.eq_iff.2 (.inl ?_)⟩
      exact ⟨Prod.ext (Fin.ext rfl) rfl, Prod.ext (Fin.ext h) hs⟩
    · let i : Fin (k + 1) := ⟨y.1.val, by have := x.1.isLt; omega⟩
      refine Finset.mem_image.2 ⟨(i, x.2), Finset.mem_univ _, Sym2.eq_iff.2 (.inr ?_)⟩
      exact ⟨Prod.ext (Fin.ext rfl) hs, Prod.ext (Fin.ext h) rfl⟩

theorem mem_forkEdges {k : ℕ} {fork : Bool} {x y : Letter k} :
    s(x,y) ∈ forkEdges k fork ↔ Cross fork x y := by
  rcases x with ⟨a,s⟩
  rcases y with ⟨b,t⟩
  cases fork <;> cases s <;> cases t <;>
    simp [forkEdges, Cross, Sym2.eq_iff, Prod.ext_iff] <;> tauto

theorem edgeSet_letterGraph (k : ℕ) (fork : Bool) :
    (letterGraph k fork).edgeSet = ↑(ordinaryEdges k ∪ forkEdges k fork) := by
  ext e
  obtain ⟨x,y⟩ := e
  rw [SimpleGraph.mem_edgeSet, letterGraph_adj_iff, Finset.mem_coe, Finset.mem_union,
    mem_ordinaryEdges, mem_forkEdges]

theorem letterGraph_edge_card (k : ℕ) (fork : Bool) :
    Nat.card (letterGraph k fork).edgeSet = (k + 1) * 2 + if fork then 2 else 1 := by
  have hd : Disjoint (ordinaryEdges k) (forkEdges k fork) := by
    apply Finset.disjoint_left.2
    intro e he₁ he₂
    obtain ⟨x,y⟩ := e
    exact (mem_forkEdges.1 he₂).1 (mem_ordinaryEdges.1 he₁).1
  have hOrd : (ordinaryEdges k).card = (k + 1) * 2 := by
    unfold ordinaryEdges
    rw [Finset.card_image_of_injective _ (ordinaryEdge_injective k), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hFork : (forkEdges k fork).card = if fork then 2 else 1 := by
    cases fork <;> simp [forkEdges, Sym2.eq_iff, Prod.ext_iff]
  rw [Nat.card_coe_set_eq, edgeSet_letterGraph, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint hd, hOrd, hFork]

theorem letterGraph_B_treeCount (k : ℕ) : AztecTreeCount.treeCount (letterGraph k false) = 1 := by
  apply AztecTreeCount.treeCount_of_tree
  apply SimpleGraph.isTree_iff_connected_and_card.2
  refine ⟨letterGraph_connected k false, ?_⟩
  rw [letterGraph_edge_card, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  simp
  omega

theorem letterGraph_D_treeCount (k : ℕ) : AztecTreeCount.treeCount (letterGraph k true) = 4 := by
  let u : Letter k := (0, false)
  let a : Letter k := (1, false)
  let b : Letter k := (0, true)
  let c : Letter k := (1, true)
  let G := letterGraph k true
  have hua : G.Adj u a := letterGraph_adj_iff.2 (Or.inl ⟨rfl, pathGraph_adj.2 (Or.inl (by simp [u, a]))⟩)
  have hab : G.Adj a b := letterGraph_adj_iff.2 (Or.inr (by simp [a, b, Cross]))
  have hbc : G.Adj b c := letterGraph_adj_iff.2 (Or.inl ⟨rfl, pathGraph_adj.2 (Or.inl (by simp [b, c]))⟩)
  have hcu : G.Adj c u := letterGraph_adj_iff.2 (Or.inr (by simp [c, u, Cross]))
  let q : G.Walk a u := .cons hab (.cons hbc (.cons hcu .nil))
  let p : G.Walk u u := .cons hua q
  have hp : p.IsCycle := by
    rw [show p = Walk.cons hua q from rfl, Walk.cons_isCycle_iff, Walk.isPath_def]
    constructor
    · simp [q, a, b, c, u, Walk.support_cons, Walk.support_nil, List.nodup_cons, Prod.ext_iff]
    · simp [q, a, b, c, u, Walk.edges_cons, Walk.edges_nil, Sym2.eq_iff, Prod.ext_iff]
  have hn : Nat.card G.edgeSet = Nat.card (Letter k) := by
    rw [letterGraph_edge_card, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    simp
    omega
  rw [AztecTreeCount.treeCount_eq_cycle_card (letterGraph_connected k true) hn hp,
    List.toFinset_card_of_nodup hp.isTrail.edges_nodup]
  rfl

end AztecSigned



open Matrix Polynomial
open scoped BigOperators

namespace AztecCofactor

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K] [CharZero K]

noncomputable def constantProjection : Matrix ι ι K :=
  fun _ _ => (Fintype.card ι : K)⁻¹

theorem det_stabilized_of_row_sum_zero (L : Matrix ι ι K) (hL : ∀ i, ∑ j, L i j = 0) :
    (L + constantProjection).det = ∑ i, principal L i := by
  let n : K := Fintype.card ι
  have hn : n ≠ 0 := by
    change (Fintype.card ι : K) ≠ 0
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := ι)))
  let P : Matrix ι ι K := constantProjection
  have hP : ∀ i j, P i j = n⁻¹ := fun _ _ => rfl
  have hPP : P * P = P := by
    ext i j
    simp only [Matrix.mul_apply, hP, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * (n⁻¹ * n⁻¹) = n⁻¹
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hLP : L * P = 0 := by
    ext i j
    simp only [Matrix.mul_apply, hP, ← Finset.sum_mul, hL, zero_mul, Matrix.zero_apply]
  let B := (C : K →+* K[X]).mapMatrix L
  let Q := (C : K →+* K[X]).mapMatrix P
  have hQQ : Q * Q = Q := by
    change (C : K →+* K[X]).mapMatrix P * _ = _
    rw [← map_mul, hPP]
  have hBQ : B * Q = 0 := by
    change (C : K →+* K[X]).mapMatrix L * (C : K →+* K[X]).mapMatrix P = _
    rw [← map_mul, hLP, map_zero]
  let F := B + (X : K[X]) • (1 - Q) + Q
  have hFQ : F * Q = Q := by
    simp only [F, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, one_mul, hQQ,
      sub_self, smul_zero, hBQ, add_zero, zero_add]
  have hfact : F * (1 + ((X : K[X]) - 1) • Q) = B + (X : K[X]) • 1 := by
    rw [Matrix.mul_add, mul_one, Matrix.mul_smul, hFQ]
    change B + (X : K[X]) • (1 - Q) + Q + (X - 1) • Q = B + X • 1
    rw [smul_sub, sub_smul, one_smul]
    abel
  let U : Matrix ι Unit K[X] := fun _ _ => C (n⁻¹)
  let W : Matrix Unit ι K[X] := fun _ _ => 1
  have hUW : U * W = Q := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    change (∑ _ : Unit, C (n⁻¹) * 1) = C (n⁻¹)
    simp
  have hWU : W * U = 1 := by
    apply Matrix.ext
    intro i j
    cases i
    cases j
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    change (∑ _ : ι, (1 : K[X]) * C (n⁻¹)) = 1
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (C n : K[X]) * C (n⁻¹) = 1
    rw [← C_mul, mul_inv_cancel₀ hn, C_1]
  have hsmall : (1 + ((X : K[X]) - 1) • Q).det = X := by
    rw [← hUW, ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul, hWU]
    rw [Matrix.det_eq_elem_of_subsingleton _ ()]
    simp [Matrix.add_apply, Matrix.smul_apply]
  have hcm : (-L).charmatrix = B + (X : K[X]) • 1 := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;>
      simp [Matrix.charmatrix_apply, Matrix.one_apply, Matrix.smul_apply, B, h, add_comm]
  have hpoly : (-L).charpoly = F.det * X := by
    rw [← hsmall, ← Matrix.det_mul, hfact, Matrix.charpoly, hcm]
  have hcoeff := congrArg (fun p : K[X] => p.coeff 1) hpoly
  change (-L).charpoly.coeff 1 = (F.det * X).coeff (0 + 1) at hcoeff
  rw [Polynomial.coeff_mul_X, ← Polynomial.constantCoeff_apply, RingHom.map_det] at hcoeff
  have hzero : Polynomial.constantCoeff.mapMatrix F = L + P := by
    ext i j
    simp [F, B, Q, Matrix.add_apply, Matrix.smul_apply, RingHom.mapMatrix_apply]
  rw [hzero, AztecCofactor.coeff_one_eq] at hcoeff
  have hsign (i : ι) : principal (-L) i = (-1 : K) ^ (Fintype.card ι - 1) * principal L i := by
    let p := Subtype.val (p := fun j : ι => j ≠ i)
    change (-(L.submatrix p p)).det = (-1 : K) ^ (Fintype.card ι - 1) * (L.submatrix p p).det
    rw [Matrix.det_neg]
    rw [Fintype.card_subtype_compl (fun j : ι => j = i), Fintype.card_subtype_eq]
  simp only [hsign, ← Finset.mul_sum, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    at hcoeff
  exact hcoeff.symm

end AztecCofactor



open Matrix
open scoped BigOperators

namespace AztecBlockDet

variable {I J H K : Type*} [Fintype I] [Fintype J] [Fintype H] [Field K] [CharZero K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq H] [Nonempty I] [Nonempty J] [Nonempty H]

def componentIndex : I ⊕ J ⊕ H → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def componentIndicators : Matrix (I ⊕ J ⊕ H) (Fin 3) K :=
  fun x i => if componentIndex x = i then 1 else 0

noncomputable def componentSizes : Fin 3 → K :=
  ![Fintype.card I, Fintype.card J, Fintype.card H]

theorem gram_componentIndicators :
    (componentIndicators (I := I) (J := J) (H := H) (K := K))ᵀ * componentIndicators =
      diagonal (componentSizes (I := I) (J := J) (H := H) (K := K)) := by
  apply Matrix.ext
  intro i j
  let U : Matrix (I ⊕ J ⊕ H) (Fin 3) K := componentIndicators
  change (∑ x : I ⊕ J ⊕ H, U x i * U x j) = diagonal componentSizes i j
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_sum_type, U, componentIndicators, componentIndex, componentSizes,
      Matrix.diagonal_apply]

theorem componentSizes_ne_zero (i : Fin 3) :
    componentSizes (I := I) (J := J) (H := H) (K := K) i ≠ 0 := by
  fin_cases i <;> simp [componentSizes, Nat.ne_of_gt Fintype.card_pos]

theorem component_projection :
    let U : Matrix (I ⊕ J ⊕ H) (Fin 3) K := componentIndicators
    let d : Fin 3 → K := componentSizes (I := I) (J := J) (H := H)
    U * diagonal (fun i => (d i)⁻¹) * Uᵀ =
      blockThree AztecCofactor.constantProjection AztecCofactor.constantProjection
        AztecCofactor.constantProjection := by
  intro U d
  apply Matrix.ext
  rintro (i | i | i) (j | j | j) <;>
    simp [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_three,
      U, d, componentIndicators, componentIndex, componentSizes, blockThree,
      AztecCofactor.constantProjection]

theorem normalized_row {W : Type*} [Fintype W] [Nonempty W]
    (A : Matrix W W K) (h : ∀ i, ∑ j, A i j = 0) (i : W) :
    ∑ j, (A + (AztecCofactor.constantProjection : Matrix W W K)) i j = 1 := by
  simp only [Matrix.add_apply, Finset.sum_add_distrib, h, zero_add,
    AztecCofactor.constantProjection, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := W))))

theorem normalized_blocks_fix (A : Matrix I I K) (B : Matrix J J K) (C : Matrix H H K)
    (hA : ∀ i, ∑ j, A i j = 0) (hB : ∀ i, ∑ j, B i j = 0)
    (hC : ∀ i, ∑ j, C i j = 0) :
    blockThree (A + AztecCofactor.constantProjection) (B + AztecCofactor.constantProjection)
      (C + AztecCofactor.constantProjection) * componentIndicators = componentIndicators := by
  apply Matrix.ext
  intro x i
  let L := blockThree (A + AztecCofactor.constantProjection) (B + AztecCofactor.constantProjection)
    (C + AztecCofactor.constantProjection)
  let U : Matrix (I ⊕ J ⊕ H) (Fin 3) K := componentIndicators
  change (∑ y : I ⊕ J ⊕ H, L x y * U y i) = U x i
  rcases x with x | x | x <;> fin_cases i <;>
    simp [Fintype.sum_sum_type, blockThree, componentIndicators, componentIndex, L, U]
  all_goals first | exact normalized_row A hA _ | exact normalized_row B hB _ |
    exact normalized_row C hC _

theorem determinant_three_components (A : Matrix I I K) (B : Matrix J J K) (C : Matrix H H K)
    (hA : ∀ i, ∑ j, A i j = 0) (hB : ∀ i, ∑ j, B i j = 0) (hC : ∀ i, ∑ j, C i j = 0)
    (M : Matrix (Fin 3) (Fin 3) K) :
    let U : Matrix (I ⊕ J ⊕ H) (Fin 3) K := componentIndicators
    let d : Fin 3 → K := componentSizes (I := I) (J := J) (H := H)
    (blockThree A B C + U * M * Uᵀ).det =
      (∑ i, AztecCofactor.principal A i) * (∑ j, AztecCofactor.principal B j) *
      (∑ h, AztecCofactor.principal C h) * (diagonal d * M).det := by
  intro U d
  let E := blockThree (A + AztecCofactor.constantProjection) (B + AztecCofactor.constantProjection)
    (C + AztecCofactor.constantProjection)
  let D := diagonal (fun i => (d i)⁻¹)
  have hProj : U * D * Uᵀ = blockThree AztecCofactor.constantProjection
      AztecCofactor.constantProjection AztecCofactor.constantProjection := component_projection
  have hGram : Uᵀ * U = diagonal d := gram_componentIndicators
  have hE : E = blockThree A B C + U * D * Uᵀ := by
    rw [hProj]
    apply Matrix.ext
    rintro (i | i | i) (j | j | j) <;> simp [E, blockThree]
  have hFix : E * U = U := normalized_blocks_fix A B C hA hB hC
  have hOne : (Uᵀ * U) * D = 1 := by
    rw [hGram, Matrix.diagonal_mul_diagonal]
    have hz : ∀ i, d i ≠ 0 := componentSizes_ne_zero
    simp [D, hz, ← Matrix.diagonal_one]
  have he : blockThree A B C + U * M * Uᵀ = E + U * (M - D) * Uᵀ := by
    rw [hE, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [he, det_update_of_fixed_columns E U M D hFix hOne, hGram]
  unfold E blockThree
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    AztecCofactor.det_stabilized_of_row_sum_zero A hA,
    AztecCofactor.det_stabilized_of_row_sum_zero B hB,
    AztecCofactor.det_stabilized_of_row_sum_zero C hC, mul_assoc]
  rw [Matrix.det_mul M, Matrix.det_mul (diagonal d)]
  ring

end AztecBlockDet



open OMA.S_mo_512496 Matrix AztecBlockDet
open scoped BigOperators

namespace AztecSigned

def letterSize (k : ℕ) : ℚ := 2 * (k + 2 : ℕ)

def componentCorrection (m : ℚ) : Matrix (Fin 3) (Fin 3) ℚ := fun i j =>
  1 / m^2 + (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) +
    (if i = 1 then 1 else 0) * (if j = 1 then 1 else 0)

def correction (k : ℕ) : Matrix (Square k) (Square k) ℚ := fun x y =>
  1 / (letterSize k)^2 + delta x.1 x.2 * delta y.1 y.2 +
    delta x.1 (opposite x.2) * delta y.1 (opposite y.2)

theorem equal_indicator (k : ℕ) (x : Letter k ⊕ Letter k ⊕ Distinct k) :
    delta (pack k x).1 (pack k x).2 = if componentIndex x = 0 then 1 else 0 := by
  rcases x with x | x | x
  · simp [pack, delta, componentIndex]
  · simp [pack, delta, componentIndex, opposite, Prod.ext_iff]
  · have hn : x.val.1 ≠ x.val.2 := fun he => x.property (congrArg Prod.fst he)
    simp [pack, delta, componentIndex, hn]

theorem opposite_indicator (k : ℕ) (x : Letter k ⊕ Letter k ⊕ Distinct k) :
    delta (pack k x).1 (opposite (pack k x).2) = if componentIndex x = 1 then 1 else 0 := by
  rcases x with x | x | x
  · simp [pack, delta, componentIndex, opposite, Prod.ext_iff]
  · simp [pack, delta, componentIndex, opposite]
  · have hn : x.val.1 ≠ opposite x.val.2 := fun he =>
      by
        have h := congrArg (fun a : Letter k => a.1) he
        exact x.property h
    simp [pack, delta, componentIndex, hn]

theorem correction_blocks (k : ℕ) :
    let U : Matrix (Letter k ⊕ Letter k ⊕ Distinct k) (Fin 3) ℚ := componentIndicators
    (correction k).submatrix (pack k) (pack k) = U * componentCorrection (letterSize k) * Uᵀ := by
  intro U
  apply Matrix.ext
  intro x y
  change correction k (pack k x) (pack k y) =
    ∑ i : Fin 3, (∑ j : Fin 3, U x j * componentCorrection (letterSize k) j i) * U y i
  have h : (∑ i : Fin 3, (∑ j : Fin 3, U x j * componentCorrection (letterSize k) j i) * U y i) =
      componentCorrection (letterSize k) (componentIndex x) (componentIndex y) := by
    simp [U, componentIndicators, ite_mul, mul_ite]
  rw [h]
  change 1 / (letterSize k)^2 + delta (pack k x).1 (pack k x).2 * delta (pack k y).1 (pack k y).2 +
    delta (pack k x).1 (opposite (pack k x).2) * delta (pack k y).1 (opposite (pack k y).2) = _
  rw [equal_indicator, equal_indicator, opposite_indicator, opposite_indicator]
  rfl

theorem small_correction_det (m N : ℚ) (hm : m ≠ 0) :
    (diagonal ![m, m, N] * componentCorrection m).det = N := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := Ne.symm h20
  have h12 : (1 : Fin 3) ≠ 2 := Ne.symm h21
  have hval : ![m, m, N] (2 : Fin 3) = N := rfl
  rw [Matrix.det_fin_three]
  norm_num [Matrix.diagonal_mul, componentCorrection, h20, h21, h02, h12, hval]
  field_simp
  ring

end AztecSigned



open OMA.S_mo_512496 Matrix SimpleGraph AztecBlockDet
open scoped BigOperators Classical

namespace AztecSigned

theorem sum_cofactors_lapMatrix {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] [IsDomain K] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, AztecCofactor.principal (G.lapMatrix K) i) =
      (Fintype.card V : K) * (AztecTreeCount.treeCount G : K) := by
  have h (i : V) : AztecCofactor.principal (G.lapMatrix K) i = (AztecTreeCount.treeCount G : K) :=
    AztecTreeCount.det_lap_submatrix_eq_treeCount G i
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem cast_card_letter (k : ℕ) : (Fintype.card (Letter k) : ℚ) = letterSize k := by
  simp [letterSize, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

theorem cast_card_distinct (k : ℕ) :
    (Fintype.card (Distinct k) : ℚ) = letterSize k * (letterSize k - 2) := by
  rw [card_distinct, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 * (k + 2))]
  simp [letterSize]

theorem cast_treeCount_letter (k : ℕ) (fork : Bool) :
    (AztecTreeCount.treeCount (letterGraph k fork) : ℚ) = if fork then 4 else 1 := by
  cases fork <;> norm_num [letterGraph_B_treeCount, letterGraph_D_treeCount]

theorem corrected_pair_det (k : ℕ) (fork : Bool) :
    ((pairActionGraph k fork).lapMatrix ℚ + correction k).det =
      let m := letterSize k
      let t : ℚ := if fork then 4 else 1
      (m*t)^2 * (m*(m-2))^2 * (trees (signed k fork) : ℚ) := by
  let P := (pairActionGraph k fork).lapMatrix ℚ + correction k
  have hP : P.det = (P.submatrix (pack k) (pack k)).det :=
    (Matrix.det_submatrix_equiv_self (componentEquiv k) P).symm
  change P.det = _
  rw [hP]
  unfold P
  rw [Matrix.submatrix_add]
  change (((pairActionGraph k fork).lapMatrix ℚ).submatrix (pack k) (pack k) +
    (correction k).submatrix (pack k) (pack k)).det = _
  rw [pair_lap_blocks, correction_blocks]
  let A := (letterGraph k fork).lapMatrix ℚ
  let C := (signed k fork).lapMatrix ℚ
  let M : Matrix (Fin 3) (Fin 3) ℚ := componentCorrection (letterSize k)
  let u : Fin (k + 2) := ⟨0, by omega⟩
  let v : Fin (k + 2) := ⟨1, by omega⟩
  letI : Nonempty (Distinct k) := ⟨⟨((u, false), (v, false)), by
    intro he
    have hv := congrArg Fin.val he
    change 0 = 1 at hv
    omega⟩⟩
  have hA : ∀ i, ∑ j, A i j = 0 := AztecMoves.row_sum_lapMatrix (letterGraph k fork)
  have hC : ∀ i, ∑ j, C i j = 0 := AztecMoves.row_sum_lapMatrix (signed k fork)
  rw [determinant_three_components A A C hA hA hC M]
  change (∑ i, AztecCofactor.principal ((letterGraph k fork).lapMatrix ℚ) i) *
      (∑ i, AztecCofactor.principal ((letterGraph k fork).lapMatrix ℚ) i) *
      (∑ i, AztecCofactor.principal ((signed k fork).lapMatrix ℚ) i) *
      (diagonal (componentSizes (I := Letter k) (J := Letter k) (H := Distinct k)) * M).det = _
  rw [sum_cofactors_lapMatrix, sum_cofactors_lapMatrix, cast_card_letter, cast_card_distinct,
    cast_treeCount_letter]
  let m := letterSize k
  let N := m * (m - 2)
  have hd : componentSizes (I := Letter k) (J := Letter k) (H := Distinct k) (K := ℚ) = ![m, m, N] := by
    funext i
    fin_cases i
    · exact cast_card_letter k
    · exact cast_card_letter k
    · exact cast_card_distinct k
  have hm : m ≠ 0 := by dsimp [m, letterSize]; positivity
  rw [hd, small_correction_det m N hm]
  change _ * _ * (N * (trees (signed k fork) : ℚ)) * N = _
  ring

end AztecSigned



/-!
# Spanning trees of the ordered two-label Coxeter graphs
The low-rank update and stabilized invertibility are adapted from @Oceanswave,
reductions/mo-512496.R1.lean at commit 7d88e7896d7858eac070a1eaaba9f60fe98bb9d8
of Oceanswave/open-math-agents (Apache 2.0).

For one generator, its one-letter displacement matrix is a sum of incidence
outer products of its disjoint swaps. On ordered pairs the simultaneous action
subtracts the tensor square of that displacement from the two separate
one-letter actions. The calculation below identifies the resulting full
matrix and transfers its determinant to the smaller matrix in the target.
-/

namespace OMA.R_mo_512496_R1
open OMA.S_mo_512496 Matrix
noncomputable section

private lemma single_swap {V : Type} [DecidableEq V] (a b x y : V) :
    delta x y - delta (Equiv.swap a b x) y =
      incidence (a,b) x * incidence (a,b) y := by
  by_cases hab : a = b
  · subst b; simp [incidence]
  by_cases x₁ : x = a <;> by_cases x₂ : x = b <;>
    by_cases y₁ : y = a <;> by_cases y₂ : y = b <;>
    simp_all [delta, incidence, Equiv.swap_apply_def, eq_comm]

private lemma two_swaps {V : Type} [DecidableEq V] (a b c d x y : V)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    delta x y - delta (applySwaps [(a,b),(c,d)] x) y =
      incidence (a,b) x * incidence (a,b) y + incidence (c,d) x * incidence (c,d) y := by
  have fixed (z : V) (hc : z ≠ c) (hd : z ≠ d) :
      delta (Equiv.swap c d x) z = delta x z := by
    have hz := Equiv.swap_apply_of_ne_of_ne hc hd
    have e : Equiv.swap c d x = z ↔ x = z := by
      conv_lhs => rhs; rw [← hz]
      exact (Equiv.swap c d).injective.eq_iff
    simp only [delta,e]
  have hinc : incidence (a,b) (Equiv.swap c d x) = incidence (a,b) x := by
    simp only [incidence, fixed a hac had, fixed b hbc hbd]
  have h := single_swap a b (Equiv.swap c d x) y
  rw [hinc] at h
  change delta x y - delta (Equiv.swap a b (Equiv.swap c d x)) y = _
  linarith [single_swap c d x y]

private lemma edge_sum {k : ℕ} {fork : Bool} {es : List (Letter k × Letter k)}
    (he : es ∈ signedSwaps k fork) (x y : Letter k) :
    (delta x y - delta (applySwaps es x) y) = (es.map fun a => incidence a x * incidence a y).sum := by
  rcases List.mem_append.mp he with h | h
  · obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp h
    simpa using two_swaps (a,false) (b,false) (a,true) (b,true) x y
      (by simp) (by simp) (by simp) (by simp)
  · simp only [List.mem_singleton] at h
    subst es
    cases fork with
    | false => simpa [applySwaps] using single_swap ((0 : Fin (k+2)),false) (0,true) x y
    | true =>
      simpa using two_swaps ((0 : Fin (k+2)),false) (1,true) (0,true) (1,false) x y
        (by simp) (by simp) (by simp) (by simp)

private lemma sum_rectangle {α β : Type*} (xs : List α) (ys : List β) (f : α → ℚ) (g : β → ℚ) :
    (xs.flatMap fun a => ys.map fun b => f a * g b).sum = (xs.map f).sum * (ys.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,List.sum_map_mul_left,add_mul]

private lemma tensor_block {k : ℕ} {fork : Bool} {es : List (Letter k × Letter k)}
    (he : es ∈ signedSwaps k fork) (x y : Square k) :
    ((es.flatMap fun a => es.map fun b (z : Square k) => incidence a z.1 * incidence b z.2).map fun col => col x * col y).sum =
      (delta x.1 y.1 - delta (applySwaps es x.1) y.1) * (delta x.2 y.2 - delta (applySwaps es x.2) y.2) := by
  rw [edge_sum he, edge_sum he]
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  convert sum_rectangle es es (fun a => incidence a x.1 * incidence a y.1)
    (fun b => incidence b x.2 * incidence b y.2) using 1
  congr! 4
  funext b
  ring


private lemma expand_pair {k : ℕ} {fork : Bool} (gs : List (List (Letter k × Letter k)))
    (ok : ∀ es ∈ gs, es ∈ signedSwaps k fork) (x y : Square k) :
    ((gs.map fun e => (delta x.1 y.1 - delta (applySwaps e x.1) y.1)).sum * delta x.2 y.2 +
      delta x.1 y.1 * (gs.map fun e => (delta x.2 y.2 - delta (applySwaps e x.2) y.2)).sum) -
      ((gs.flatMap fun es => es.flatMap fun a => es.map fun b (z : Square k) => incidence a z.1 * incidence b z.2).map fun col => col x * col y).sum =
      (gs.map fun es => delta x.1 y.1 * delta x.2 y.2 -
        delta (applySwaps es x.1) y.1 * delta (applySwaps es x.2) y.2).sum := by
  induction gs with
  | nil => simp
  | cons es gs ih =>
    have h := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      tensor_block (ok es List.mem_cons_self)]
    linarith only [h]

private lemma columns_sum {k : ℕ} {fork : Bool} (x y : Square k) :
    (∑ j : Fin (columns k fork).length, (columns k fork).get j x * (columns k fork).get j y) =
      ((columns k fork).map fun col => col x * col y).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map (columns k fork) (fun col => col x * col y)

/-- The explicit low-rank update is exactly the stabilized pair-action matrix. -/
theorem pairMatrix_eq (k : ℕ) (fork : Bool) :
    (Matrix.of fun (x y : Square k) =>
  let m : ℚ := 2 * (k + 2 : ℕ)
  ((signedSwaps k fork).map fun es => delta x.1 y.1 * delta x.2 y.2 -
      delta (applySwaps es x.1) y.1 * delta (applySwaps es x.2) y.2).sum +
    1 / m^2 + delta x.1 x.2 * delta y.1 y.2 +
      delta x.1 (x.2.1,!x.2.2) * delta y.1 (y.2.1,!y.2.2)) = stabilized k fork +
      updateMatrix k fork * (Matrix.diagonal (fun i => match i with | .inl _ => -1 | .inr _ => 1) : Matrix (Column k fork) (Column k fork) ℚ) * (updateMatrix k fork).transpose := by
  apply Matrix.ext
  intro x y
  have h := expand_pair (fork := fork) (signedSwaps k fork) (fun _ h => h) x y
  rw [Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply, Fintype.sum_sum_type, Fintype.sum_bool,updateMatrix]
  simp only [mul_neg_one, neg_mul, Finset.sum_neg_distrib,mul_one,columns_sum]
  simp only [Matrix.of_apply]
  unfold stabilized singleLap
  unfold columns
  linarith only [h]

/-- Replacing the full determinant by the smaller update determinant only needs
invertibility of the stabilized one-particle operator. -/
theorem det_update {k : ℕ} {fork : Bool} (h : IsUnit (stabilized k fork).det) :
    ((Matrix.of fun (x y : Square k) =>
  let m : ℚ := 2 * (k + 2 : ℕ)
  ((signedSwaps k fork).map fun es => delta x.1 y.1 * delta x.2 y.2 -
      delta (applySwaps es x.1) y.1 * delta (applySwaps es x.2) y.2).sum +
    1 / m^2 + delta x.1 x.2 * delta y.1 y.2 +
      delta x.1 (x.2.1,!x.2.2) * delta y.1 (y.2.1,!y.2.2))).det = (stabilized k fork).det *
      ((1 : Matrix (Column k fork) (Column k fork) ℚ) + (Matrix.diagonal (fun i => match i with | .inl _ => -1 | .inr _ => 1) : Matrix (Column k fork) (Column k fork) ℚ) * (updateMatrix k fork).transpose *
        (stabilized k fork)⁻¹ * updateMatrix k fork).det := by
  let H := stabilized k fork
  let R := updateMatrix k fork
  let J := (Matrix.diagonal (fun i => match i with | .inl _ => -1 | .inr _ => 1) : Matrix (Column k fork) (Column k fork) ℚ)
  rw [pairMatrix_eq]
  change (H + R * J * R.transpose).det = H.det * _
  have e : H + R * J * R.transpose = H * (1 + (H⁻¹ * R) * (J * R.transpose)) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv H h, Matrix.one_mul]
  rw [e,Matrix.det_mul,Matrix.det_one_add_mul_comm]
  simp only [Matrix.mul_assoc, H, R, J]


private lemma single_action {k : ℕ} (fork : Bool) (x : Letter k) (f : Letter k → ℚ) :
    ∑ y, singleLap k fork x y * f y =
      ((signedSwaps k fork).map fun e => f x - f (applySwaps e x)).sum := by
  unfold singleLap
  induction signedSwaps k fork with
  | nil => simp
  | cons e gs ih =>
    simp only [List.map_cons,List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih]
    simp only [sub_mul,
      Finset.sum_sub_distrib,delta,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private lemma stabilized_action {k : ℕ} (fork : Bool) (f : Square k → ℚ) (x : Square k) :
    (stabilized k fork *ᵥ f) x =
      (((((signedSwaps k fork).map fun e => (applySwaps e x.1,x.2)) ++
      ((signedSwaps k fork).map fun e => (x.1,applySwaps e x.2)))).map fun y => f x - f y).sum +
        (∑ y, f y) / (2*(k+2:ℕ):ℚ)^2 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [stabilized,add_mul,Finset.sum_add_distrib]
  conv_lhs => lhs; lhs; rw [Fintype.sum_prod_type]
  conv_lhs => lhs; rhs; rw [Fintype.sum_prod_type_right]
  simp only [delta, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    one_mul,Finset.mem_univ,if_true]
  rw [single_action, single_action]
  simp [List.map_map,Function.comp_def,div_eq_inv_mul, Finset.mul_sum]

private lemma letters_connected {k : ℕ} {fork : Bool} {P : Letter k → Prop}
    (step : ∀ x, P x → ∀ e ∈ signedSwaps k fork, P (applySwaps e x)) (start : ∃ x, P x) :
    ∀ x, P x := by
  have adj (i : Fin (k+1)) (s : Bool) : P (i.castSucc,s) ↔ P (i.succ,s) := by
    let e := [((i.castSucc,false),(i.succ,false)),((i.castSucc,true),(i.succ,true))]
    have he : e ∈ signedSwaps k fork := by
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨(i.castSucc,i.succ),List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
    have ne : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
    constructor <;> intro hp
    · have h := step _ hp e he
      cases s <;> simpa [e,applySwaps,Equiv.swap_apply_def,ne,Ne.symm ne] using h
    · have h := step _ hp e he
      cases s <;> simpa [e,applySwaps,Equiv.swap_apply_def,ne,Ne.symm ne] using h
  have atZero (i : Fin (k+2)) (s : Bool) : P (i,s) ↔ P (0,s) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (adj i s).symm.trans ih
  have flip (s : Bool) : P (0,s) → P (0,!s) := by
    intro hp
    let extra : List (Letter k × Letter k) :=
      if fork then [((0,false),(1,true)),((0,true),(1,false))] else [((0,false),(0,true))]
    have he : extra ∈ signedSwaps k fork := List.mem_append_right _ (List.mem_singleton_self _)
    have h := step _ hp extra he
    cases fork <;> cases s
    · simpa [extra,applySwaps,Equiv.swap_apply_def] using h
    · simpa [extra,applySwaps,Equiv.swap_apply_def] using h
    · apply (atZero 1 true).mp
      simpa [extra,applySwaps,Equiv.swap_apply_def] using h
    · apply (atZero 1 false).mp
      simpa [extra,applySwaps,Equiv.swap_apply_def] using h
  obtain ⟨⟨a,s⟩,hs⟩ := start
  rintro ⟨b,t⟩
  apply (atZero b t).mpr
  have hs' := (atZero a s).mp hs
  cases s <;> cases t <;> first | exact hs' | exact flip _ hs'

/-- The maximum principle on the Cartesian square gives invertibility after
the constant mode has been added back. -/
theorem stabilized_unit (k : ℕ) (fork : Bool) : IsUnit (stabilized k fork).det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro singular
  obtain ⟨f,hf,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let M : ℚ := 2*(k+2:ℕ)
  have hM : 0 < M := by dsimp [M]; positivity
  let neighbors (x : Square k) :=
    ((signedSwaps k fork).map fun e => (applySwaps e x.1,x.2)) ++
      ((signedSwaps k fork).map fun e => (x.1,applySwaps e x.2))
  have row (g : Square k → ℚ) (h : stabilized k fork *ᵥ g = 0) (x : Square k) :
      (((neighbors x)).map fun y => g x - g y).sum + (∑ y, g y)/M^2 = 0 := by
    exact (stabilized_action fork g x).symm.trans (congrFun h x)
  have sign (g : Square k → ℚ) (h : stabilized k fork *ᵥ g = 0) : (∑ y, g y)/M^2 ≤ 0 := by
    obtain ⟨x,_,hm⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
    have hn : 0 ≤ (((neighbors x)).map fun y => g x - g y).sum := by
      apply List.sum_nonneg
      intro r hr
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr
      exact sub_nonneg.mpr (hm _ (Finset.mem_univ y))
    linarith [row g h x]
  have negKer : stabilized k fork *ᵥ (-f) = 0 := by rw [Matrix.mulVec_neg,hzero,neg_zero]
  have hn := sign (-f) negKer
  simp only [Pi.neg_apply,Finset.sum_neg_distrib,neg_div] at hn
  have total : (∑ y, f y)/M^2 = 0 := by linarith [sign f hzero]
  obtain ⟨x,_,hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have step {z : Square k} (hz : f z = f x) {y : Square k} (hy : y ∈ (neighbors z)) :
      f y = f x := by
    have nonneg : ∀ w ∈ ((neighbors z)).map (fun j => f z - f j), 0 ≤ w := by
      intro w hw
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
      rw [hz]
      exact sub_nonneg.mpr (hm _ (Finset.mem_univ a))
    have zero := row f hzero z
    rw [total,add_zero] at zero
    have diff := List.all_zero_of_le_zero_le_of_sum_eq_zero nonneg zero
      (List.mem_map.mpr ⟨y,hy,rfl⟩ : f z - f y ∈ _)
    linarith
  have first (a : Letter k) : f (a,x.2) = f x := by
    apply letters_connected (fork := fork) (P := fun z => f (z,x.2) = f x) _ ⟨x.1,rfl⟩ a
    intro z hz e he
    exact step hz (List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩))
  have all (a b : Letter k) : f (a,b) = f x := by
    apply letters_connected (fork := fork) (P := fun z => f (a,z) = f x) _ ⟨x.2,first a⟩ b
    intro z hz e he
    exact step hz (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))
  have constant : f = fun _ => f x := funext fun z => all z.1 z.2
  have count : (Fintype.card (Square k) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have t := (div_eq_zero_iff.mp total).resolve_right (pow_ne_zero _ hM.ne')
  have tt : (∑ _ : Square k, f x) = 0 := by
    calc
      _ = ∑ y, f y := Finset.sum_congr rfl fun y _ => (all y.1 y.2).symm
      _ = 0 := t
  have fx : f x = 0 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at tt
    exact (mul_eq_zero.mp tt).resolve_left count
  exact hf (constant.trans (by rw [fx]; rfl))

end
end OMA.R_mo_512496_R1


open OMA.S_mo_512496 Matrix
open scoped BigOperators Classical

namespace AztecSigned

theorem signed_result (k : ℕ) (fork : Bool) : (trees (signed k fork) : ℚ) = signedCount k fork := by
  let m := letterSize k
  let t : ℚ := if fork then 4 else 1
  let den := (m * t)^2 * (m * (m - 2))^2
  let P : Matrix (Square k) (Square k) ℚ := Matrix.of fun x y =>
    ((signedSwaps k fork).map fun es => delta x.1 y.1 * delta x.2 y.2 -
      delta (applySwaps es x.1) y.1 * delta (applySwaps es x.2) y.2).sum +
    1 / m^2 + delta x.1 x.2 * delta y.1 y.2 +
      delta x.1 (x.2.1,!x.2.2) * delta y.1 (y.2.1,!y.2.2)
  have hm : 2 < m := by dsimp [m, letterSize]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) k]
  have ht : 0 < t := by cases fork <;> norm_num [t]
  have hden : den ≠ 0 := by dsimp [den]; positivity
  have hp : P = (pairActionGraph k fork).lapMatrix ℚ + correction k := by
    apply Matrix.ext
    intro x y
    rw [Matrix.add_apply, pair_lap_apply]
    unfold P correction
    simp only [Matrix.of_apply, m, opposite]
    ring
  let H := stabilized k fork
  let R := updateMatrix k fork
  let J : Matrix (Column k fork) (Column k fork) ℚ :=
    diagonal (fun i => match i with | .inl _ => -1 | .inr _ => 1)
  have hd : P.det = H.det * (1 + J * Rᵀ * H⁻¹ * R).det :=
    OMA.R_mo_512496_R1.det_update (OMA.R_mo_512496_R1.stabilized_unit k fork)
  change _ = H.det * (1 + J * Rᵀ * H⁻¹ * R).det / den
  rw [← hd]
  rw [hp, corrected_pair_det]
  exact (mul_div_cancel_left₀ _ hden).symm

end AztecSigned



open Matrix SimpleGraph AztecTensor
open scoped BigOperators

namespace AztecTriangle

abbrev Pair (m : ℕ) := WeakPair (Fin m)

def graph (m : ℕ) : SimpleGraph (Pair m) where
  Adj p q := (p.val.2 = q.val.2 ∧ (pathGraph m).Adj p.val.1 q.val.1) ∨
    (p.val.1 = q.val.1 ∧ (pathGraph m).Adj p.val.2 q.val.2)
  symm := ⟨fun _ _ h => h.imp (fun hx => ⟨hx.1.symm, hx.2.symm⟩)
    (fun hx => ⟨hx.1.symm, hx.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun hx => (pathGraph m).irrefl hx.2)
    (fun hx => (pathGraph m).irrefl hx.2)⟩

instance (m : ℕ) : DecidableRel (graph m).Adj := fun p q => by
  change Decidable ((p.val.2 = q.val.2 ∧ (pathGraph m).Adj p.val.1 q.val.1) ∨
    (p.val.1 = q.val.1 ∧ (pathGraph m).Adj p.val.2 q.val.2))
  infer_instance

def sort {I : Type*} [LinearOrder I] (i j : I) : WeakPair I := ⟨(min i j, max i j), min_le_max⟩

theorem sort_of_le {I : Type*} [LinearOrder I] {i j : I} (h : i ≤ j) :
    sort i j = ⟨(i, j), h⟩ := Subtype.ext (Prod.ext (min_eq_left h) (max_eq_right h))

theorem sort_comm {I : Type*} [LinearOrder I] (i j : I) : sort i j = sort j i :=
  Subtype.ext (Prod.ext (min_comm i j) (max_comm i j))

theorem sort_injective_left {I : Type*} [LinearOrder I] (b : I) :
    Function.Injective (fun a => sort a b) := by
  intro i j h
  have hmin : min i b = min j b := congrArg (fun q : WeakPair I => q.val.1) h
  have hmax : max i b = max j b := congrArg (fun q : WeakPair I => q.val.2) h
  rcases le_total i b with hi | hi <;> rcases le_total j b with hj | hj
  · simpa only [min_eq_left hi, min_eq_left hj] using hmin
  · rw [min_eq_left hi, min_eq_right hj] at hmin
    rw [max_eq_right hi, max_eq_left hj] at hmax
    exact hmin.trans hmax
  · rw [min_eq_right hi, min_eq_left hj] at hmin
    rw [max_eq_left hi, max_eq_right hj] at hmax
    exact hmax.trans hmin
  · simpa only [max_eq_left hi, max_eq_left hj] using hmax

theorem lap_mulVec_sum_diff {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (z : I → ℝ) (x : I) :
    (G.lapMatrix ℝ *ᵥ z) x = ∑ y ∈ G.neighborFinset x, (z x - z y) := by
  rw [lapMatrix_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    card_neighborFinset_eq_degree]

theorem liftDerivation_path_apply (m : ℕ) (z : Pair m → ℝ) (p : Pair m) :
    (symmetric.liftDerivation ((pathGraph m).lapMatrix ℝ)) z p =
      (∑ q ∈ (pathGraph m).neighborFinset p.val.1, (z p - z (sort q p.val.2))) +
      ∑ q ∈ (pathGraph m).neighborFinset p.val.2, (z p - z (sort p.val.1 q)) := by
  let L := (pathGraph m).lapMatrix ℝ
  let X := weakLift z
  let i := p.val.1
  let j := p.val.2
  change (L * X + X * Lᵀ) i j = _
  have hleft : (L * X) i j = (L *ᵥ (fun a => X a j)) i := rfl
  have hright : (X * Lᵀ) i j = (L *ᵥ X i) j := by
    rw [Matrix.mul_apply, Matrix.mulVec_apply]
    simp only [Matrix.transpose_apply, Matrix.row, dotProduct, mul_comm]
  have hx : X i j = z p := weak_lift_apply_of_le z p.property
  rw [Matrix.add_apply, hleft, hright, lap_mulVec_sum_diff, lap_mulVec_sum_diff, hx]
  rfl

theorem neighbors_of_offDiagonal {m : ℕ} {p : Pair m} (hp : p.val.1 < p.val.2) :
    let S := ((pathGraph m).neighborFinset p.val.1).image (fun q => sort q p.val.2)
    let T := ((pathGraph m).neighborFinset p.val.2).image (fun q => sort p.val.1 q)
    Disjoint S T ∧ (graph m).neighborFinset p = S ∪ T := by
  intro S T
  have hl {q : Fin m} (hq : (pathGraph m).Adj p.val.1 q) : q ≤ p.val.2 := by
    rw [pathGraph_adj] at hq
    change q.val ≤ p.val.2.val
    have hh : p.val.1.val < p.val.2.val := hp
    omega
  have hr {q : Fin m} (hq : (pathGraph m).Adj p.val.2 q) : p.val.1 ≤ q := by
    rw [pathGraph_adj] at hq
    change p.val.1.val ≤ q.val
    have hh : p.val.1.val < p.val.2.val := hp
    omega
  refine ⟨Finset.disjoint_left.2 ?_, ?_⟩
  · intro q hq hq'
    obtain ⟨a, ha, hpa⟩ := Finset.mem_image.1 hq
    obtain ⟨b, hb, hpb⟩ := Finset.mem_image.1 hq'
    have ha' := ((pathGraph m).mem_neighborFinset p.val.1 a).1 ha
    have hb' := ((pathGraph m).mem_neighborFinset p.val.2 b).1 hb
    have he := congrArg Subtype.val (hpa.trans hpb.symm)
    rw [sort_of_le (hl ha'), sort_of_le (hr hb')] at he
    exact ha'.ne (congrArg Prod.fst he).symm
  · ext q
    rw [mem_neighborFinset, Finset.mem_union]
    change (p.val.2 = q.val.2 ∧ (pathGraph m).Adj p.val.1 q.val.1) ∨
      (p.val.1 = q.val.1 ∧ (pathGraph m).Adj p.val.2 q.val.2) ↔ q ∈ S ∨ q ∈ T
    constructor
    · rintro (⟨h₂, hq⟩ | ⟨h₁, hq⟩)
      · refine Or.inl (Finset.mem_image.2 ⟨q.val.1,
          ((pathGraph m).mem_neighborFinset p.val.1 q.val.1).2 hq, ?_⟩)
        rw [sort_of_le (hl hq)]
        exact Subtype.ext (Prod.ext rfl h₂)
      · refine Or.inr (Finset.mem_image.2 ⟨q.val.2,
          ((pathGraph m).mem_neighborFinset p.val.2 q.val.2).2 hq, ?_⟩)
        rw [sort_of_le (hr hq)]
        exact Subtype.ext (Prod.ext h₁ rfl)
    · rintro (hq | hq)
      · obtain ⟨a, ha, hpa⟩ := Finset.mem_image.1 hq
        have ha' := ((pathGraph m).mem_neighborFinset p.val.1 a).1 ha
        rw [sort_of_le (hl ha')] at hpa
        have hh := congrArg Subtype.val hpa
        have h₁ := congrArg (fun a : Fin m × Fin m => a.1) hh
        have h₂ := congrArg (fun a : Fin m × Fin m => a.2) hh
        exact Or.inl ⟨h₂, h₁ ▸ ha'⟩
      · obtain ⟨b, hb, hpb⟩ := Finset.mem_image.1 hq
        have hb' := ((pathGraph m).mem_neighborFinset p.val.2 b).1 hb
        rw [sort_of_le (hr hb')] at hpb
        have hh := congrArg Subtype.val hpb
        have h₁ := congrArg (fun a : Fin m × Fin m => a.1) hh
        have h₂ := congrArg (fun a : Fin m × Fin m => a.2) hh
        exact Or.inr ⟨h₁, h₂ ▸ hb'⟩

theorem neighbors_of_diagonal {m : ℕ} {p : Pair m} (hp : p.val.1 = p.val.2) :
    (graph m).neighborFinset p =
      ((pathGraph m).neighborFinset p.val.1).image (fun q => sort q p.val.1) := by
  ext q
  rw [mem_neighborFinset, Finset.mem_image]
  change (p.val.2 = q.val.2 ∧ (pathGraph m).Adj p.val.1 q.val.1) ∨
    (p.val.1 = q.val.1 ∧ (pathGraph m).Adj p.val.2 q.val.2) ↔
      ∃ x, x ∈ (pathGraph m).neighborFinset p.val.1 ∧ sort x p.val.1 = q
  constructor
  · rintro (⟨h₂, hq⟩ | ⟨h₁, hq⟩)
    · have he : p.val.1 = q.val.2 := hp.trans h₂
      refine ⟨q.val.1, ((pathGraph m).mem_neighborFinset p.val.1 q.val.1).2 hq, ?_⟩
      rw [sort_of_le (he.symm ▸ q.property)]
      exact Subtype.ext (Prod.ext rfl he)
    · refine ⟨q.val.2, ((pathGraph m).mem_neighborFinset p.val.1 q.val.2).2 (hp.symm ▸ hq), ?_⟩
      rw [sort_comm, sort_of_le (h₁.symm ▸ q.property)]
      exact Subtype.ext (Prod.ext h₁ rfl)
  · rintro ⟨a, ha, he⟩
    have hadj := ((pathGraph m).mem_neighborFinset p.val.1 a).1 ha
    rcases le_total a p.val.1 with h | h
    · rw [sort_of_le h] at he
      have hh := congrArg Subtype.val he
      exact Or.inl ⟨hp.symm.trans (congrArg Prod.snd hh), (congrArg Prod.fst hh) ▸ hadj⟩
    · rw [sort_comm, sort_of_le h] at he
      have hh := congrArg Subtype.val he
      have h₁ := congrArg (fun a : Fin m × Fin m => a.1) hh
      have h₂ := congrArg (fun a : Fin m × Fin m => a.2) hh
      exact Or.inr ⟨h₁, h₂ ▸ (hp ▸ hadj)⟩

def rowFactor {m : ℕ} (p : Pair m) : ℝ := if p.val.1 = p.val.2 then 2 else 1

theorem derivation_eq_weighted_row (m : ℕ) (z : Pair m → ℝ) (p : Pair m) :
    (symmetric.liftDerivation ((pathGraph m).lapMatrix ℝ)) z p =
      rowFactor p * (((graph m).lapMatrix ℝ) *ᵥ z) p := by
  let S := ((pathGraph m).neighborFinset p.val.1).image (fun q => sort q p.val.2)
  let T := ((pathGraph m).neighborFinset p.val.2).image (fun q => sort p.val.1 q)
  have hS : (∑ q ∈ S, (z p - z q)) =
      ∑ q ∈ (pathGraph m).neighborFinset p.val.1, (z p - z (sort q p.val.2)) := by
    exact Finset.sum_image (sort_injective_left p.val.2).injOn
  have hinjT : Function.Injective (sort p.val.1) := by
    intro i j h
    exact sort_injective_left p.val.1 (by simpa only [sort_comm p.val.1] using h)
  have hT : (∑ q ∈ T, (z p - z q)) =
      ∑ q ∈ (pathGraph m).neighborFinset p.val.2, (z p - z (sort p.val.1 q)) := by
    exact Finset.sum_image hinjT.injOn
  rw [liftDerivation_path_apply, ← hS, ← hT, lap_mulVec_sum_diff, rowFactor]
  by_cases hp : p.val.1 = p.val.2
  · have hs : S = (graph m).neighborFinset p := by
      unfold S
      rw [← hp, neighbors_of_diagonal hp]
    have ht : T = (graph m).neighborFinset p := by
      unfold T
      rw [← hp, neighbors_of_diagonal hp]
      congr 1
      exact funext (sort_comm p.val.1)
    rw [hs, ht, if_pos hp]
    exact (two_mul _).symm
  · obtain ⟨hd, hG⟩ := neighbors_of_offDiagonal (lt_of_le_of_ne p.property hp)
    change Disjoint S T at hd
    change (graph m).neighborFinset p = S ∪ T at hG
    rw [hG, Finset.sum_union hd, if_neg hp, one_mul]

theorem derivation_matrix (m : ℕ) :
    LinearMap.toMatrix' (symmetric.liftDerivation ((pathGraph m).lapMatrix ℝ)) =
      diagonal rowFactor * (graph m).lapMatrix ℝ := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro z
  funext p
  rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  exact derivation_eq_weighted_row m z p

end AztecTriangle



open Matrix SimpleGraph AztecTensor AztecPathSpectrum
open scoped BigOperators Classical

namespace AztecTriangle

theorem sort_eq_iff {I : Type*} [LinearOrder I] (p : I × I) (q : WeakPair I) :
    sort p.1 p.2 = q ↔ p = q.val ∨ p = q.val.swap := by
  rcases le_total p.1 p.2 with h | h
  · rw [sort_of_le h]
    constructor
    · exact fun he => Or.inl (congrArg Subtype.val he)
    · rintro (he | he)
      · exact Subtype.ext he
      · have hg : q.val.2 ≤ q.val.1 := by simpa [he] using h
        have hh := le_antisymm q.property hg
        exact Subtype.ext (he.trans (Prod.ext hh.symm hh))
  · rw [sort_comm, sort_of_le h]
    constructor
    · intro he
      exact Or.inr (Prod.ext (congrArg (fun a : WeakPair I => a.val.2) he)
        (congrArg (fun a : WeakPair I => a.val.1) he))
    · rintro (he | he)
      · have hg : q.val.2 ≤ q.val.1 := by simpa [he] using h
        have hh := le_antisymm q.property hg
        exact Subtype.ext (Prod.ext ((congrArg Prod.snd he).trans hh.symm)
          ((congrArg Prod.fst he).trans hh))
      · exact Subtype.ext (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))

theorem sort_fiber_card {m : ℕ} (q : Pair m) :
    ((Finset.univ.filter (fun p : Fin m × Fin m => sort p.1 p.2 = q)).card : ℝ) =
      2 * (rowFactor q)⁻¹ := by
  have h : Finset.univ.filter (fun p : Fin m × Fin m => sort p.1 p.2 = q) =
      {q.val, q.val.swap} := by
    ext p
    simp [sort_eq_iff]
  rw [h, rowFactor]
  by_cases hh : q.val.1 = q.val.2
  · have hq : q.val.swap = q.val := Prod.ext hh.symm hh
    norm_num [hq, hh]
  · have hn : q.val ≠ q.val.swap := fun he => hh (congrArg Prod.fst he)
    norm_num [hh, Finset.card_pair hn]

theorem sum_inverse_rowFactor (m : ℕ) : (∑ p : Pair m, (rowFactor p)⁻¹) = (m : ℝ)^2 / 2 := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin m × Fin m)) (Finset.univ : Finset (Pair m))
    (fun p => sort p.1 p.2)
  have hr := congrArg (fun c : ℕ => (c : ℝ)) h
  simp only [Nat.cast_sum, sort_fiber_card, ← Finset.mul_sum, Finset.mem_univ] at hr
  have he : (Finset.univ.filter (fun _ : Fin m × Fin m => True)) = Finset.univ := by simp
  rw [he, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hr
  nlinarith

theorem prod_rowFactor (m : ℕ) : (∏ p : Pair m, rowFactor p) = 2^m := by
  unfold rowFactor
  rw [← Finset.prod_filter, Finset.prod_const]
  let diag (i : Fin m) : Pair m := ⟨(i,i), le_rfl⟩
  have he : (Finset.univ.filter fun p : Pair m => p.val.1 = p.val.2) = Finset.univ.image diag := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · exact fun h => ⟨q.val.1, Subtype.ext (Prod.ext rfl h)⟩
    · rintro ⟨i, rfl⟩
      rfl
  rw [he, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  exact fun _ _ h => congrArg (fun q : Pair m => q.val.1) h

theorem prod_rowFactor_except (m : ℕ) (p : Pair m) :
    (∏ q : {q : Pair m // q ≠ p}, rowFactor q.val) = 2^m * (rowFactor p)⁻¹ := by
  have h := Fintype.prod_eq_mul_prod_subtype_ne rowFactor p
  rw [prod_rowFactor] at h
  have hn : rowFactor p ≠ 0 := by unfold rowFactor; split_ifs <;> norm_num
  rw [← div_eq_mul_inv]
  apply (eq_div_iff hn).2
  rw [mul_comm]
  exact h.symm

theorem triangle_treeCount (m : ℕ) :
    (AztecTreeCount.treeCount (graph (m + 1)) : ℝ) = OMA.S_mo_512496.quarter (m + 1) := by
  let W := Pair (m + 1)
  let G := graph (m + 1)
  let p₀ := AztecQuarter.weakOrigin m
  let _ : Nonempty W := ⟨p₀⟩
  let L := G.lapMatrix ℝ
  let D := diagonal (fun p : W => AztecQuarter.pairValue p.val)
  have hchar := AztecTensor.Coordinates.liftDerivation_charpoly symmetric
    (isUnit_modes (m + 1)) (path_modes_diagonalize (m + 1))
  rw [derivation_matrix, symmetric_derivation_diagonal] at hchar
  change (diagonal rowFactor * L).charpoly = D.charpoly at hchar
  have hsum := AztecCofactor.sum_principal_eq_of_charpoly_eq hchar
  have hz : AztecQuarter.pairValue p₀.val = 0 := by
    change eigenvalue (0 : Fin (m + 1)) + eigenvalue (0 : Fin (m + 1)) = 0
    rw [eigenvalue_zero, zero_add]
  rw [AztecCofactor.sum_principal_diagonal_of_zero _ p₀ hz,
    AztecQuarter.weak_pair_eigenvalue_product] at hsum
  have hP (p : W) : AztecCofactor.principal L p = (AztecTreeCount.treeCount G : ℝ) :=
    AztecTreeCount.det_lap_submatrix_eq_treeCount G p
  simp only [AztecCofactor.principal_diagonal_mul, hP, prod_rowFactor_except] at hsum
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_inverse_rowFactor] at hsum
  have hf : (2 : ℝ)^(m+1) * (((m : ℝ) + 1)^2 / 2) = 2^m * ((m : ℝ) + 1)^2 := by
    rw [pow_succ]
    ring
  rw [Nat.cast_add, Nat.cast_one, hf] at hsum
  exact mul_left_cancel₀ (by positivity : (2 : ℝ)^m * ((m : ℝ) + 1)^2 ≠ 0) hsum

end AztecTriangle



open Matrix SimpleGraph OMA.S_mo_512496 AztecTensor
open scoped BigOperators

namespace AztecOrdinary

abbrev Ordered (k : ℕ) := {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2}
abbrev Unordered (k : ℕ) := StrictPair (Fin (k + 2))

def unorderedRel (k : ℕ) (x y : Unordered k) : Prop := ∃ e ∈ adjacent k,
  let g := Equiv.swap e.1 e.2
  (g x.val.1, g x.val.2) = y.val ∨ (g x.val.2, g x.val.1) = y.val

def unordered (k : ℕ) : SimpleGraph (Unordered k) := SimpleGraph.fromRel (unorderedRel k)

def oneCoordinate {k : ℕ} (x y : Unordered k) : Prop :=
  (x.val.2 = y.val.2 ∧ (pathGraph (k + 2)).Adj x.val.1 y.val.1) ∨
    (x.val.1 = y.val.1 ∧ (pathGraph (k + 2)).Adj x.val.2 y.val.2)

def swapAt {k : ℕ} (i : Fin (k + 1)) := Equiv.swap i.castSucc i.succ

theorem swap_moved_endpoints {k : ℕ} (i : Fin (k + 1)) {x : Fin (k + 2)}
    (hx : swapAt i x ≠ x) :
    (x = i.castSucc ∧ swapAt i x = i.succ) ∨ (x = i.succ ∧ swapAt i x = i.castSucc) := by
  by_cases h₁ : x = i.castSucc
  · exact Or.inl ⟨h₁, by simp [swapAt, h₁]⟩
  by_cases h₂ : x = i.succ
  · exact Or.inr ⟨h₂, by simp [swapAt, h₂]⟩
  exact (hx (Equiv.swap_apply_of_ne_of_ne h₁ h₂)).elim

theorem swap_move_adj {k : ℕ} (i : Fin (k + 1)) {x : Fin (k + 2)}
    (hx : swapAt i x ≠ x) : (pathGraph (k + 2)).Adj x (swapAt i x) := by
  rcases swap_moved_endpoints i hx with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [pathGraph_adj, hb, ha]
    exact Or.inl rfl
  · rw [pathGraph_adj, hb, ha]
    exact Or.inr rfl

theorem exists_swapAt {k : ℕ} {a b : Fin (k + 2)} (h : (pathGraph (k + 2)).Adj a b) :
    ∃ i : Fin (k + 1), (a = i.castSucc ∧ b = i.succ) ∨ (a = i.succ ∧ b = i.castSucc) := by
  rcases pathGraph_adj.1 h with h | h
  · let i : Fin (k + 1) := ⟨a.val, by have := b.isLt; omega⟩
    exact ⟨i, Or.inl ⟨Fin.ext rfl, Fin.ext h.symm⟩⟩
  · let i : Fin (k + 1) := ⟨b.val, by have := a.isLt; omega⟩
    exact ⟨i, Or.inr ⟨Fin.ext h.symm, Fin.ext rfl⟩⟩

theorem swapAt_fix_away {k : ℕ} {a b x : Fin (k + 2)} {i : Fin (k + 1)}
    (h : (a = i.castSucc ∧ b = i.succ) ∨ (a = i.succ ∧ b = i.castSucc))
    (ha : x ≠ a) (hb : x ≠ b) : swapAt i a = b ∧ swapAt i x = x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨by simp [swapAt], Equiv.swap_apply_of_ne_of_ne ha hb⟩
  · exact ⟨by simp [swapAt], Equiv.swap_apply_of_ne_of_ne hb ha⟩

theorem unorderedRel_of_oneCoordinate {k : ℕ} {x y : Unordered k} (h : oneCoordinate x y) :
    unorderedRel k x y := by
  rcases h with ⟨heq,h⟩ | ⟨heq,h⟩
  · obtain ⟨i, hi⟩ := exists_swapAt h
    have hx : x.val.2 ≠ y.val.1 := fun hh => y.property.ne' (heq.symm.trans hh)
    have hg := swapAt_fix_away hi x.property.ne' hx
    exact ⟨(i.castSucc, i.succ), List.mem_ofFn.2 ⟨i,rfl⟩, Or.inl (Prod.ext hg.1 (hg.2.trans heq))⟩
  · obtain ⟨i, hi⟩ := exists_swapAt h
    have hx : x.val.1 ≠ y.val.2 := fun hh => y.property.ne (heq.symm.trans hh)
    have hg := swapAt_fix_away hi x.property.ne hx
    exact ⟨(i.castSucc, i.succ), List.mem_ofFn.2 ⟨i,rfl⟩, Or.inl (Prod.ext (hg.2.trans heq) hg.1)⟩

theorem oneCoordinate_and_raw {k : ℕ} (i : Fin (k + 1)) {x y : Unordered k} (hne : x ≠ y)
    (he : (swapAt i x.val.1, swapAt i x.val.2) = y.val ∨
      (swapAt i x.val.2, swapAt i x.val.1) = y.val) :
    oneCoordinate x y ∧ (swapAt i x.val.1, swapAt i x.val.2) = y.val := by
  by_cases h₁ : swapAt i x.val.1 = x.val.1 <;> by_cases h₂ : swapAt i x.val.2 = x.val.2
  · rw [h₁,h₂] at he
    rcases he with he | he
    · exact (hne (Subtype.ext he)).elim
    · have hx := x.property
      have hy := y.property
      rw [← he] at hy
      exact (lt_asymm hx hy).elim
  · have hmove := swap_move_adj i h₂
    have hlt : x.val.1 < swapAt i x.val.2 := by
      have hinj : x.val.1 ≠ swapAt i x.val.2 := by
        rw [← h₁]
        exact (swapAt i).injective.ne x.property.ne
      have hq := x.property
      rw [pathGraph_adj] at hmove
      change x.val.1.val < (swapAt i x.val.2).val
      have hd : x.val.1.val ≠ (swapAt i x.val.2).val := fun h => hinj (Fin.ext h)
      have hx : x.val.1.val < x.val.2.val := hq
      omega
    rw [h₁] at he
    rcases he with h | h
    · have ha := congrArg (fun p : Fin (k + 2) × Fin (k + 2) => p.1) h
      have hb := congrArg (fun p : Fin (k + 2) × Fin (k + 2) => p.2) h
      exact ⟨Or.inr ⟨ha, hb ▸ hmove⟩, by simpa only [h₁] using h⟩
    · have hy := y.property
      rw [← h] at hy
      exact (lt_asymm hlt hy).elim
  · have hmove := swap_move_adj i h₁
    have hlt : swapAt i x.val.1 < x.val.2 := by
      have hinj : swapAt i x.val.1 ≠ x.val.2 := by
        rw [← h₂]
        exact (swapAt i).injective.ne x.property.ne
      have hq := x.property
      rw [pathGraph_adj] at hmove
      change (swapAt i x.val.1).val < x.val.2.val
      have hd : (swapAt i x.val.1).val ≠ x.val.2.val := fun h => hinj (Fin.ext h)
      have hx : x.val.1.val < x.val.2.val := hq
      omega
    rw [h₂] at he
    rcases he with h | h
    · have ha := congrArg (fun p : Fin (k + 2) × Fin (k + 2) => p.1) h
      have hb := congrArg (fun p : Fin (k + 2) × Fin (k + 2) => p.2) h
      exact ⟨Or.inl ⟨hb, ha ▸ hmove⟩, by simpa only [h₂] using h⟩
    · have hy := y.property
      rw [← h] at hy
      exact (lt_asymm hlt hy).elim
  · have hx := x.property
    rcases swap_moved_endpoints i h₁ with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rcases swap_moved_endpoints i h₂ with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
    · rw [ha,hb] at hx
      exact (lt_irrefl _ hx).elim
    · rw [ha', hb'] at he
      rcases he with h | h
      · have hy := y.property
        rw [← h] at hy
        have hf : i.val + 1 < i.val := hy
        omega
      · exact (hne (Subtype.ext ((Prod.ext ha hb).trans h))).elim
    · rw [ha,hb] at hx
      have hf : i.val + 1 < i.val := hx
      omega
    · rw [ha,hb] at hx
      exact (lt_irrefl _ hx).elim

theorem oneCoordinate_of_unorderedRel {k : ℕ} {x y : Unordered k} (hne : x ≠ y)
    (h : unorderedRel k x y) : oneCoordinate x y := by
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  exact (oneCoordinate_and_raw i hne he).1

theorem unordered_adj_iff {k : ℕ} {x y : Unordered k} :
    (unordered k).Adj x y ↔ oneCoordinate x y := by
  rw [unordered, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hxy, h | h⟩
    · exact oneCoordinate_of_unorderedRel hxy h
    · exact (oneCoordinate_of_unorderedRel hxy.symm h).imp
        (fun h' => ⟨h'.1.symm, h'.2.symm⟩) (fun h' => ⟨h'.1.symm, h'.2.symm⟩)
  · intro h
    refine ⟨?_, Or.inl (unorderedRel_of_oneCoordinate h)⟩
    rintro rfl
    exact h.elim (fun hx => (pathGraph (k + 2)).irrefl hx.2)
      (fun hx => (pathGraph (k + 2)).irrefl hx.2)

end AztecOrdinary



open SimpleGraph AztecTensor

namespace AztecOrdinary

def strictToWeak (k : ℕ) (p : Unordered k) : AztecTriangle.Pair (k + 1) := by
  have h : p.val.1.val < p.val.2.val := p.property
  have hn := p.val.2.isLt
  exact ⟨(⟨p.val.1.val, by omega⟩, ⟨p.val.2.val - 1, by omega⟩), by
    change p.val.1.val ≤ p.val.2.val - 1
    omega⟩

def weakToStrict (k : ℕ) (p : AztecTriangle.Pair (k + 1)) : Unordered k :=
  ⟨(p.val.1.castSucc, p.val.2.succ), by
    have h : p.val.1.val ≤ p.val.2.val := p.property
    change p.val.1.val < p.val.2.val + 1
    omega⟩

def strictWeakEquiv (k : ℕ) : Unordered k ≃ AztecTriangle.Pair (k + 1) where
  toFun := strictToWeak k
  invFun := weakToStrict k
  left_inv p := by
    have h : p.val.1.val < p.val.2.val := p.property
    exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (Nat.sub_add_cancel (by omega))))
  right_inv p := by
    exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel p.val.2.val 1)))

theorem strictToWeak_adj (k : ℕ) (p q : Unordered k) :
    (AztecTriangle.graph (k + 1)).Adj (strictToWeak k p) (strictToWeak k q) ↔
      (unordered k).Adj p q := by
  rw [unordered_adj_iff]
  have hp : 0 < p.val.2.val := Nat.zero_lt_of_lt p.property
  have hq : 0 < q.val.2.val := Nat.zero_lt_of_lt q.property
  simp only [AztecTriangle.graph, strictToWeak, oneCoordinate, Fin.ext_iff, pathGraph_adj]
  omega

def strictWeakIso (k : ℕ) : unordered k ≃g AztecTriangle.graph (k + 1) where
  toEquiv := strictWeakEquiv k
  map_rel_iff' := strictToWeak_adj k _ _

theorem unordered_treeCount (k : ℕ) : (OMA.S_mo_512496.trees (unordered k) : ℝ) =
    OMA.S_mo_512496.quarter (k + 1) := by
  change (AztecTreeCount.treeCount (unordered k) : ℝ) = _
  rw [AztecTreeCount.treeCount_iso (strictWeakIso k)]
  exact AztecTriangle.triangle_treeCount k

end AztecOrdinary



open SimpleGraph Matrix OMA.S_mo_512496
open scoped BigOperators Classical

namespace AztecOrdinary

def orderedMove (k : ℕ) (i : Fin (k + 1)) (x : Ordered k) : Ordered k :=
  ⟨(swapAt i x.val.1, swapAt i x.val.2), (swapAt i).injective.ne x.property⟩

theorem swapAt_involutive {k : ℕ} (i : Fin (k + 1)) : Function.Involutive (swapAt i) :=
  Equiv.swap_apply_self _ _

theorem orderedMove_involutive (k : ℕ) (i : Fin (k + 1)) : Function.Involutive (orderedMove k i) :=
  fun p => Subtype.ext (Prod.ext (swapAt_involutive i p.val.1) (swapAt_involutive i p.val.2))

theorem swapAt_unique {k : ℕ} {i j : Fin (k + 1)} {x : Fin (k + 2)}
    (hm : swapAt i x ≠ x) (he : swapAt i x = swapAt j x) : i = j := by
  have hm' : AztecSigned.moved k false (.inl i) (x,false) ≠ (x,false) := by
    intro h
    rw [AztecSigned.moved_left] at h
    exact hm (congrArg (fun x : Letter k => x.1) h)
  have he' : AztecSigned.moved k false (.inl i) (x,false) =
      AztecSigned.moved k false (.inl j) (x,false) := by
    rw [AztecSigned.moved_left, AztecSigned.moved_left]
    exact Prod.ext he rfl
  exact Sum.inl.inj (AztecSigned.generator_unique hm' he')

theorem orderedMove_unique {k : ℕ} {i j : Fin (k + 1)} {x : Ordered k}
    (hm : orderedMove k i x ≠ x) (he : orderedMove k i x = orderedMove k j x) : i = j := by
  have hs := congrArg Subtype.val he
  by_cases h₁ : swapAt i x.val.1 = x.val.1
  · have h₂ : swapAt i x.val.2 ≠ x.val.2 := fun h => hm (Subtype.ext (Prod.ext h₁ h))
    exact swapAt_unique h₂ (congrArg (fun p : Fin (k + 2) × Fin (k + 2) => p.2) hs)
  · exact swapAt_unique h₁ (congrArg (fun p : Fin (k + 2) × Fin (k + 2) => p.1) hs)

theorem ordinary_eq_moveGraph (k : ℕ) : ordinary k = AztecMoves.moveGraph (orderedMove k) := by
  unfold ordinary pairGraph AztecMoves.moveGraph
  congr 1
  funext x y
  apply propext
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨e,he',rfl⟩ := List.mem_map.1 hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 he'
    exact ⟨i, Subtype.ext he⟩
  · rintro ⟨i,he⟩
    exact ⟨swapAt i, List.mem_map.2 ⟨(i.castSucc, i.succ), List.mem_ofFn.2 ⟨i,rfl⟩, rfl⟩,
      congrArg Subtype.val he⟩

def sortDistinct {k : ℕ} (a b : Fin (k + 2)) (hne : a ≠ b) : Unordered k :=
  if h : a < b then ⟨(a,b), h⟩ else ⟨(b,a), lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩

theorem sortDistinct_eq_iff {k : ℕ} {a b : Fin (k + 2)} (hne : a ≠ b) (p : Unordered k) :
    sortDistinct a b hne = p ↔ (a,b) = p.val ∨ (b,a) = p.val := by
  unfold sortDistinct
  by_cases hab : a < b
  · rw [dif_pos hab]
    refine ⟨fun h => Or.inl (congrArg Subtype.val h), ?_⟩
    rintro (h | h)
    · exact Subtype.ext h
    · have hp := p.property
      rw [← h] at hp
      exact (lt_asymm hab hp).elim
  · rw [dif_neg hab]
    refine ⟨fun h => Or.inr (congrArg Subtype.val h), ?_⟩
    rintro (h | h)
    · have hp := p.property
      rw [← h] at hp
      exact (hab hp).elim
    · exact Subtype.ext h

def unorderedMove (k : ℕ) (i : Fin (k + 1)) (p : Unordered k) : Unordered k :=
  sortDistinct (swapAt i p.val.1) (swapAt i p.val.2) ((swapAt i).injective.ne p.property.ne)

theorem unorderedMove_involutive (k : ℕ) (i : Fin (k + 1)) :
    Function.Involutive (unorderedMove k i) := by
  intro p
  let q := unorderedMove k i p
  have hq := (sortDistinct_eq_iff ((swapAt i).injective.ne p.property.ne) q).1 rfl
  change sortDistinct (swapAt i q.val.1) (swapAt i q.val.2) _ = p
  apply (sortDistinct_eq_iff _ _).2
  rcases hq with h | h
  · left
    rw [← h, swapAt_involutive, swapAt_involutive]
  · right
    rw [← h, swapAt_involutive, swapAt_involutive]

theorem unorderedMove_unique {k : ℕ} {i j : Fin (k + 1)} {p : Unordered k}
    (hm : unorderedMove k i p ≠ p) (he : unorderedMove k i p = unorderedMove k j p) : i = j := by
  let q := unorderedMove k i p
  have hi := (sortDistinct_eq_iff ((swapAt i).injective.ne p.property.ne) q).1 rfl
  have hj := (sortDistinct_eq_iff ((swapAt j).injective.ne p.property.ne) q).1 he.symm
  have hraw := (oneCoordinate_and_raw i hm.symm hi).2
  have hraw' := (oneCoordinate_and_raw j hm.symm hj).2
  let x : Ordered k := ⟨p.val, p.property.ne⟩
  apply orderedMove_unique (x := x)
  · intro h
    exact hm (Subtype.ext (hraw.symm.trans (congrArg Subtype.val h)))
  · exact Subtype.ext (hraw.trans hraw'.symm)

theorem unordered_eq_moveGraph (k : ℕ) : unordered k = AztecMoves.moveGraph (unorderedMove k) := by
  unfold unordered unorderedRel AztecMoves.moveGraph
  congr 1
  funext x y
  apply propext
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 ha
    exact ⟨i, (sortDistinct_eq_iff _ _).2 h⟩
  · rintro ⟨i,h⟩
    exact ⟨(i.castSucc, i.succ), List.mem_ofFn.2 ⟨i,rfl⟩, (sortDistinct_eq_iff _ _).1 h⟩

theorem pathGraph_eq_moves (k : ℕ) :
    pathGraph (k + 2) = AztecMoves.moveGraph (fun (i : Fin (k + 1)) (a : Fin (k + 2)) => swapAt i a) := by
  ext a b
  rw [AztecMoves.moveGraph_adj _ (fun i => swapAt_involutive i)]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := exists_swapAt h
    refine ⟨h.ne, i, ?_⟩
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [swapAt]
  · rintro ⟨hne,i,he⟩
    exact he ▸ swap_move_adj i (he.symm ▸ hne.symm)

theorem path_action (k : ℕ) (z : Fin (k+2) → ℝ) (p : Fin (k+2)) :
    ((pathGraph (k+2)).lapMatrix ℝ *ᵥ z) p = ∑ i : Fin (k+1), (z p - z (swapAt i p)) := by
  rw [AztecMoves.lapMatrix_congr (K := ℝ) (pathGraph_eq_moves k),
    AztecMoves.lapMatrix_eq_moveLaplacian (fun (i : Fin (k + 1)) a => swapAt i a)
      (fun i => swapAt_involutive i) (@swapAt_unique k),
    AztecMoves.moveLaplacian_mulVec]

theorem unordered_action (k : ℕ) (z : Unordered k → ℝ) (p : Unordered k) :
    ((unordered k).lapMatrix ℝ *ᵥ z) p = ∑ i : Fin (k+1), (z p - z (unorderedMove k i p)) := by
  rw [AztecMoves.lapMatrix_congr (K := ℝ) (unordered_eq_moveGraph k),
    AztecMoves.lapMatrix_eq_moveLaplacian (unorderedMove k) (unorderedMove_involutive k)
      (@unorderedMove_unique k), AztecMoves.moveLaplacian_mulVec]

theorem ordered_action (k : ℕ) (z : Ordered k → ℝ) (p : Ordered k) :
    ((ordinary k).lapMatrix ℝ *ᵥ z) p = ∑ i : Fin (k+1), (z p - z (orderedMove k i p)) := by
  rw [AztecMoves.lapMatrix_congr (K := ℝ) (ordinary_eq_moveGraph k),
    AztecMoves.lapMatrix_eq_moveLaplacian (orderedMove k) (orderedMove_involutive k)
      (@orderedMove_unique k), AztecMoves.moveLaplacian_mulVec]

end AztecOrdinary



open Matrix SimpleGraph OMA.S_mo_512496 AztecTensor
open scoped BigOperators Classical

namespace AztecOrdinary

def packOrdered {k : ℕ} : Unordered k ⊕ Unordered k → Ordered k
  | .inl p => ⟨p.val, p.property.ne⟩
  | .inr p => ⟨p.val.swap, p.property.ne'⟩

def unpackOrdered {k : ℕ} (p : Ordered k) : Unordered k ⊕ Unordered k :=
  if h : p.val.1 < p.val.2 then .inl ⟨p.val, h⟩
  else .inr ⟨p.val.swap, lt_of_le_of_ne (le_of_not_gt h) p.property.symm⟩

def orderedEquiv (k : ℕ) : Unordered k ⊕ Unordered k ≃ Ordered k where
  toFun := packOrdered
  invFun := unpackOrdered
  left_inv := by
    rintro (p | p)
    · simp [packOrdered, unpackOrdered, p.property]
    · simp [packOrdered, unpackOrdered, p.property.not_gt]
  right_inv p := by
    by_cases h : p.val.1 < p.val.2 <;> simp [packOrdered, unpackOrdered, h]

def flipOrdered {k : ℕ} (p : Ordered k) : Ordered k := ⟨p.val.swap, p.property.symm⟩

theorem flipOrdered_involutive {k : ℕ} : Function.Involutive (flipOrdered (k := k)) :=
  fun _ => rfl

theorem orderedMove_flip {k : ℕ} (i : Fin (k+1)) (p : Ordered k) :
    orderedMove k i (flipOrdered p) = flipOrdered (orderedMove k i p) := rfl

theorem lap_flip {k : ℕ} (p q : Ordered k) :
    (ordinary k).lapMatrix ℝ (flipOrdered p) (flipOrdered q) = (ordinary k).lapMatrix ℝ p q := by
  rw [AztecMoves.lapMatrix_congr (K := ℝ) (ordinary_eq_moveGraph k),
    AztecMoves.lapMatrix_eq_moveLaplacian (orderedMove k) (orderedMove_involutive k)
      (@orderedMove_unique k)]
  unfold AztecMoves.moveLaplacian
  simp only [orderedMove_flip, flipOrdered_involutive.injective.eq_iff]

def evalSymmetric {k : ℕ} (z : Unordered k → ℝ) (p : Ordered k) : ℝ :=
  z (sortDistinct p.val.1 p.val.2 p.property)

def evalAlternating {k : ℕ} (z : Unordered k → ℝ) (p : Ordered k) : ℝ :=
  strictLift z p.val.1 p.val.2

theorem symmetric_pack_left {k : ℕ} (z : Unordered k → ℝ) (x : Unordered k) :
    evalSymmetric z (packOrdered (.inl x)) = z x := by
  simp [evalSymmetric,packOrdered,sortDistinct,x.property]

theorem symmetric_pack_right {k : ℕ} (z : Unordered k → ℝ) (x : Unordered k) :
    evalSymmetric z (packOrdered (.inr x)) = z x := by
  simp [evalSymmetric,packOrdered,sortDistinct,x.property,x.property.not_gt]

theorem alternating_pack_left {k : ℕ} (z : Unordered k → ℝ) (x : Unordered k) :
    evalAlternating z (packOrdered (.inl x)) = z x := by
  exact strict_lift_apply_of_lt z x.property

theorem alternating_pack_right {k : ℕ} (z : Unordered k → ℝ) (x : Unordered k) :
    evalAlternating z (packOrdered (.inr x)) = -z x := by
  simp [evalAlternating,packOrdered,strict_lift_apply,x.property,x.property.not_gt]

theorem both_move_swap {k : ℕ} (i : Fin (k+1)) {a b : Fin (k+2)} (hne : a ≠ b)
    (ha : swapAt i a ≠ a) (hb : swapAt i b ≠ b) : swapAt i a = b ∧ swapAt i b = a := by
  rcases swap_moved_endpoints i ha with ⟨ha,ha'⟩ | ⟨ha,ha'⟩ <;>
    rcases swap_moved_endpoints i hb with ⟨hb,hb'⟩ | ⟨hb,hb'⟩
  · exact (hne (ha.trans hb.symm)).elim
  · exact ⟨ha'.trans hb.symm, hb'.trans ha.symm⟩
  · exact ⟨ha'.trans hb.symm, hb'.trans ha.symm⟩
  · exact (hne (ha.trans hb.symm)).elim

theorem skew_move_diff {k : ℕ} (i : Fin (k+1)) (z : Unordered k → ℝ)
    {a b : Fin (k+2)} (hne : a ≠ b) :
    strictLift z a b - strictLift z (swapAt i a) (swapAt i b) =
      (strictLift z a b - strictLift z (swapAt i a) b) + (strictLift z a b - strictLift z a (swapAt i b)) := by
  by_cases ha : swapAt i a = a
  · rw [ha, sub_self, zero_add]
  by_cases hb : swapAt i b = b
  · rw [hb, sub_self, add_zero]
  obtain ⟨hsa,hsb⟩ := both_move_swap i hne ha hb
  have hflip : strictLift z b a = -strictLift z a b := by
    have h := alternating.transpose_lift z
    change (strictLift z)ᵀ = (-1 : ℝ) • strictLift z at h
    simpa only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, neg_one_mul] using
      congrFun (congrFun h a) b
  rw [hsa, hsb, hflip]
  simp only [strict_lift_apply z a a, strict_lift_apply z b b, lt_irrefl, dite_false, sub_zero]
  ring

theorem symmetric_lap_at {k : ℕ} (z : Unordered k → ℝ) (p : Unordered k) :
    ((ordinary k).lapMatrix ℝ *ᵥ evalSymmetric z) (packOrdered (.inl p)) =
      ((unordered k).lapMatrix ℝ *ᵥ z) p := by
  rw [ordered_action, unordered_action]
  simp only [symmetric_pack_left]
  rfl

theorem alternating_lap_at {k : ℕ} (z : Unordered k → ℝ) (p : Unordered k) :
    ((ordinary k).lapMatrix ℝ *ᵥ evalAlternating z) (packOrdered (.inl p)) =
      (alternating.liftDerivation ((pathGraph (k+2)).lapMatrix ℝ)) z p := by
  let X := strictLift z
  let a := p.val.1
  let b := p.val.2
  let L := (pathGraph (k+2)).lapMatrix ℝ
  rw [ordered_action]
  change (∑ i : Fin (k+1), (X a b - X (swapAt i a) (swapAt i b))) = (L * X + X * Lᵀ) a b
  have hs : (∑ i : Fin (k+1), (X a b - X (swapAt i a) (swapAt i b))) =
      (∑ i : Fin (k+1), (X a b - X (swapAt i a) b)) +
      (∑ i : Fin (k+1), (X a b - X a (swapAt i b))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => skew_move_diff i z p.property.ne
  have hleft : (L * X) a b = (L *ᵥ (fun v => X v b)) a := rfl
  have hright : (X * Lᵀ) a b = (L *ᵥ (fun v => X a v)) b := by
    rw [Matrix.mul_apply, Matrix.mulVec_apply]
    simp only [Matrix.transpose_apply, Matrix.row, dotProduct, mul_comm]
  rw [hs, Matrix.add_apply, hleft, hright, path_action, path_action]

def firstBlock {k : ℕ} (L : Matrix (Ordered k) (Ordered k) ℝ) : Matrix (Unordered k) (Unordered k) ℝ :=
  fun x y => L (packOrdered (.inl x)) (packOrdered (.inl y))

def secondBlock {k : ℕ} (L : Matrix (Ordered k) (Ordered k) ℝ) : Matrix (Unordered k) (Unordered k) ℝ :=
  fun x y => L (packOrdered (.inl x)) (packOrdered (.inr y))

theorem reindex_blocks {k : ℕ} (L : Matrix (Ordered k) (Ordered k) ℝ)
    (hflip : ∀ x y, L (flipOrdered x) (flipOrdered y) = L x y) :
    L.submatrix packOrdered packOrdered =
      fromBlocks (firstBlock L) (secondBlock L) (secondBlock L) (firstBlock L) := by
  apply Matrix.ext
  rintro (x | x) (y | y)
  · rfl
  · rfl
  · exact hflip (packOrdered (.inl x)) (packOrdered (.inr y))
  · exact hflip (packOrdered (.inl x)) (packOrdered (.inl y))

theorem first_row_blocks {k : ℕ} (L : Matrix (Ordered k) (Ordered k) ℝ)
    (z w : Unordered k → ℝ) (p : Unordered k) :
    (firstBlock L *ᵥ z) p + (secondBlock L *ᵥ w) p =
      (L *ᵥ (fun x => Sum.elim z w (unpackOrdered x))) (packOrdered (.inl p)) := by
  let e := orderedEquiv k
  have he := Fintype.sum_equiv e
    (fun q => L (packOrdered (.inl p)) (packOrdered q) * Sum.elim z w q)
    (fun x => L (packOrdered (.inl p)) x * Sum.elim z w (unpackOrdered x)) (fun q => by
      change _ = L (packOrdered (.inl p)) (packOrdered q) * Sum.elim z w (e.symm (e q))
      rw [e.symm_apply_apply])
  rw [Fintype.sum_sum_type] at he
  exact he

theorem symmetric_blocks (k : ℕ) :
    firstBlock ((ordinary k).lapMatrix ℝ) + secondBlock ((ordinary k).lapMatrix ℝ) =
      (unordered k).lapMatrix ℝ := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  funext p
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.add_mulVec, Pi.add_apply, first_row_blocks]
  have he : (fun x => Sum.elim z z (unpackOrdered x)) = evalSymmetric z := by
    funext x
    obtain ⟨q,rfl⟩ := (orderedEquiv k).surjective x
    change Sum.elim z z ((orderedEquiv k).symm ((orderedEquiv k) q)) =
      evalSymmetric z (packOrdered q)
    rw [(orderedEquiv k).symm_apply_apply]
    rcases q with q | q
    · exact (symmetric_pack_left z q).symm
    · exact (symmetric_pack_right z q).symm
  rw [he, symmetric_lap_at]

theorem alternating_blocks (k : ℕ) :
    firstBlock ((ordinary k).lapMatrix ℝ) - secondBlock ((ordinary k).lapMatrix ℝ) =
      LinearMap.toMatrix' (alternating.liftDerivation ((pathGraph (k+2)).lapMatrix ℝ)) := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro z
  funext p
  rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Pi.sub_apply, sub_eq_add_neg]
  have hn : -((secondBlock ((ordinary k).lapMatrix ℝ) *ᵥ z) p) =
      (secondBlock ((ordinary k).lapMatrix ℝ) *ᵥ (-z)) p := by
    rw [Matrix.mulVec_neg, Pi.neg_apply]
  rw [hn, first_row_blocks]
  have he : (fun x => Sum.elim z (-z) (unpackOrdered x)) = evalAlternating z := by
    funext x
    obtain ⟨q,rfl⟩ := (orderedEquiv k).surjective x
    change Sum.elim z (-z) ((orderedEquiv k).symm ((orderedEquiv k) q)) =
      evalAlternating z (packOrdered q)
    rw [(orderedEquiv k).symm_apply_apply]
    rcases q with q | q
    · exact (alternating_pack_left z q).symm
    · exact (alternating_pack_right z q).symm
  rw [he, alternating_lap_at]

end AztecOrdinary



open Matrix SimpleGraph OMA.S_mo_512496 AztecTensor AztecPathSpectrum AztecQuarter
open scoped BigOperators Classical

namespace AztecOrdinary

theorem alternating_det (k : ℕ) :
    (LinearMap.toMatrix' (alternating.liftDerivation ((pathGraph (k+2)).lapMatrix ℝ))).det =
      ((k : ℝ) + 2) * quarter (k + 2) := by
  have h := AztecTensor.Coordinates.liftDerivation_charpoly alternating
    (isUnit_modes (k+2)) (path_modes_diagonalize (k+2))
  rw [alternating_derivation_diagonal] at h
  change (LinearMap.toMatrix' (alternating.liftDerivation ((pathGraph (k+2)).lapMatrix ℝ))).charpoly =
    (diagonal (fun p : Unordered k => pairValue p.val)).charpoly at h
  rw [Matrix.det_eq_sign_charpoly_coeff, h, ← Matrix.det_eq_sign_charpoly_coeff, Matrix.det_diagonal,
    strict_pair_eigenvalue_product (k+1)]
  push_cast
  ring

theorem ordinary_ratio (k : ℕ) : (trees (ordinary k) : ℝ) =
    ((k : ℝ) + 2) / 2 * (trees (unordered k) : ℝ) * quarter (k + 2) := by
  let V := Ordered k
  let W := Unordered k
  let e := orderedEquiv k
  let n : ℝ := Fintype.card W
  let v : W := ⟨(0,1), by simp⟩
  let _ : Nonempty W := ⟨v⟩
  let _ : Nonempty V := ⟨packOrdered (.inl v)⟩
  have hn : n ≠ 0 := by
    change (Fintype.card W : ℝ) ≠ 0
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := W)))
  have hc0 := Fintype.card_congr e
  rw [Fintype.card_sum] at hc0
  have hc : (Fintype.card V : ℝ) = 2 * n := by
    change (Fintype.card V : ℝ) = 2 * (Fintype.card W : ℝ)
    rw [← hc0, Nat.cast_add, two_mul]
  let L := (ordinary k).lapMatrix ℝ
  let Q : Matrix V V ℝ := AztecCofactor.constantProjection
  let R : Matrix W W ℝ := fun _ _ => (Fintype.card V : ℝ)⁻¹
  let B := firstBlock (L + Q)
  let C := secondBlock (L + Q)
  have hflip (x y : V) : (L + Q) (flipOrdered x) (flipOrdered y) = (L + Q) x y := by
    simp only [Matrix.add_apply, L, lap_flip, Q, AztecCofactor.constantProjection]
  have hdet : (L + Q).det = (B + C).det * (B - C).det := by
    have hd := (Matrix.det_submatrix_equiv_self e (L + Q)).symm
    change (L + Q).det = ((L + Q).submatrix packOrdered packOrdered).det at hd
    rw [reindex_blocks (L + Q) hflip, AztecBlockDet.det_swap_blocks] at hd
    exact hd
  have hR : R + R = AztecCofactor.constantProjection := by
    apply Matrix.ext
    intro i j
    change (Fintype.card V : ℝ)⁻¹ + (Fintype.card V : ℝ)⁻¹ = n⁻¹
    rw [hc]
    field_simp
    ring
  have hB : B = firstBlock L + R := rfl
  have hC : C = secondBlock L + R := rfl
  have hplus : B + C = (unordered k).lapMatrix ℝ + AztecCofactor.constantProjection := by
    rw [hB, hC, ← hR, ← symmetric_blocks k]
    abel
  have hminus : B - C =
      LinearMap.toMatrix' (alternating.liftDerivation ((pathGraph (k+2)).lapMatrix ℝ)) := by
    rw [hB, hC, ← alternating_blocks k]
    abel
  have hU := AztecCofactor.det_stabilized_of_row_sum_zero ((unordered k).lapMatrix ℝ)
    (AztecMoves.row_sum_lapMatrix (unordered k))
  have hO := AztecCofactor.det_stabilized_of_row_sum_zero L
    (AztecMoves.row_sum_lapMatrix (ordinary k))
  change (L + Q).det = _ at hO
  rw [hplus, hminus, hU, hO, alternating_det, AztecSigned.sum_cofactors_lapMatrix,
    AztecSigned.sum_cofactors_lapMatrix, hc] at hdet
  change 2 * n * (trees (ordinary k) : ℝ) =
    n * (trees (unordered k) : ℝ) * (((k : ℝ) + 2) * quarter (k + 2)) at hdet
  have he : 2 * (trees (ordinary k) : ℝ) = (((k : ℝ) + 2) * quarter (k + 2)) * (trees (unordered k) : ℝ) := by
    apply mul_left_cancel₀ hn
    linear_combination hdet
  linear_combination (1 / 2 : ℝ) * he

end AztecOrdinary



theorem OMA.solution : type_of% @OMA.S_mo_512496.main := by
  refine ⟨?_, fun k => AztecSigned.signed_result k false,
    fun k _ => AztecSigned.signed_result k true⟩
  intro k
  rw [AztecOrdinary.ordinary_ratio, AztecOrdinary.unordered_treeCount]
  push_cast
  rfl


