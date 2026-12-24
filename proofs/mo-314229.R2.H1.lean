import OMAReductions.R_mo_314229_R2

/-!
The inventories are from yuka30240's note 1114138 and tharunekam's R2.
The finite-footprint lemma is from RGerhardt-Pressmind's merged R1.H1
proof (PR #174452), under Apache-2.0. The placements were reconstructed
independently and are checked from sparse tables by the Lean kernel.
-/
namespace Oblongs314229
open OMA.S_mo_314229

/-- Finite footprint of an oblong in the integer lattice. -/
def cells (x y : ℕ → ℕ) (r : ℕ → Bool) (k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (x k) (x k + wd k (r k)) ×ˢ Finset.Ico (y k) (y k + ht k (r k))

theorem mem_cells {x y : ℕ → ℕ} {r : ℕ → Bool} {i j k : ℕ} :
    (i,j) ∈ cells x y r k ↔ x k ≤ i ∧ i < x k + wd k (r k) ∧ y k ≤ j ∧ j < y k + ht k (r k) := by
  simp [cells, and_assoc]

theorem area_cells (x y : ℕ → ℕ) (r : ℕ → Bool) (k : ℕ) :
    (cells x y r k).card = k * (k + 1) := by
  cases h : r k <;> simp [cells, Finset.card_product, wd, ht, h, Nat.mul_comm]

/-- At fixed total area, pairwise nonoverlap and containment imply exact coverage.
The cost of checking a placement then depends on the number of rectangles,
rather than the number of cells in the square. -/
theorem tiles_of_packing {s : ℕ} (hs : 0 < s) (A : Finset ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool)
    (bounds : ∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s)
    (sep : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)
    (area : ∑ k ∈ A, k * (k+1) = s * s) : Tiles A := by
  have disj : (A : Set ℕ).PairwiseDisjoint (cells x y r) := by
    intro k hk l hl hne
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h1 h2
    have := (mem_cells.mp h1)
    have := (mem_cells.mp h2)
    rcases sep k hk l hl hne with h | h | h | h <;> omega
  let board := Finset.range s ×ˢ Finset.range s
  have inside : A.biUnion (cells x y r) ⊆ board := by
    rintro ⟨i,j⟩ h
    obtain ⟨k,hk,hmem⟩ := Finset.mem_biUnion.mp h
    have := mem_cells.mp hmem
    have := bounds k hk
    simpa [board] using (show i<s ∧ j<s by omega)
  have covers : A.biUnion (cells x y r) = board := by
    apply Finset.eq_of_subset_of_card_le inside
    rw [Finset.card_biUnion disj]
    simp [board, Finset.card_product, area_cells, area]
  refine ⟨s,hs,x,y,r,bounds,?_⟩
  intro i hi j hj
  have m : (i,j) ∈ A.biUnion (cells x y r) := by simpa [covers,board] using And.intro hi hj
  obtain ⟨k,hk,hcell⟩ := Finset.mem_biUnion.mp m
  refine ⟨k,⟨hk,mem_cells.mp hcell⟩,?_⟩
  rintro l ⟨hl,hm⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disj hl hk hne) (mem_cells.mpr hm) hcell

end Oblongs314229


namespace Side140Certificate
open OMA.S_mo_314229

private abbrev Table := List (ℕ × ℕ × ℕ × Bool)

/-- The entries are the label, lower-left x and y, and whether the width is the label. -/
private def placement (table : Table) (k : ℕ) : ℕ × ℕ × Bool :=
  (table.lookup k).getD (0, 0, false)

private def x (table : Table) (k : ℕ) := (placement table k).1
private def y (table : Table) (k : ℕ) := (placement table k).2.1
private def r (table : Table) (k : ℕ) := (placement table k).2.2

private theorem certify (A : Finset ℕ) (table : Table)
    (small : A ⊆ Finset.range 49)
    (bounds : ∀ k : Fin 49, (k : ℕ) ∈ A →
      x table k + wd k (r table k) ≤ 140 ∧ y table k + ht k (r table k) ≤ 140)
    (sep : ∀ k l : Fin 49, (k : ℕ) ∈ A → (l : ℕ) ∈ A → k ≠ l →
      x table k + wd k (r table k) ≤ x table l ∨
      x table l + wd l (r table l) ≤ x table k ∨
      y table k + ht k (r table k) ≤ y table l ∨
      y table l + ht l (r table l) ≤ y table k)
    (area : ∑ k ∈ A, k * (k + 1) = 140 * 140) : Tiles A := by
  have fit {k : ℕ} (hk : k ∈ A) : k < 49 := Finset.mem_range.mp (small hk)
  apply Oblongs314229.tiles_of_packing (by decide : 0 < 140) A (x table) (y table) (r table) ?_ ?_ area
  · intro k hk
    exact bounds ⟨k, fit hk⟩ hk
  · intro k hk l hl hne
    exact sep ⟨k, fit hk⟩ ⟨l, fit hl⟩ hk hl (fun h => hne (congrArg Fin.val h))

private def board1 : Table :=
  [(2, 31, 108, false), (3, 69, 69, true), (10, 40, 34, true),
   (16, 0, 0, false), (17, 0, 16, true), (18, 72, 92, false),
   (22, 72, 69, true), (24, 69, 45, false), (28, 40, 45, false),
   (29, 31, 110, true), (30, 60, 110, false), (31, 0, 108, true),
   (33, 17, 0, true), (34, 0, 73, true), (37, 34, 73, false),
   (39, 0, 34, false), (44, 50, 0, true), (45, 94, 0, false),
   (46, 94, 45, true), (48, 91, 92, false)]

private def board2 : Table :=
  [(2, 30, 34, false), (6, 96, 67, false), (12, 30, 36, true),
   (14, 0, 34, true), (15, 14, 34, false), (21, 96, 73, true),
   (22, 117, 73, false), (25, 70, 67, false), (27, 42, 36, false),
   (28, 42, 63, true), (32, 70, 35, false), (33, 0, 0, true),
   (34, 70, 0, true), (35, 104, 0, false), (36, 33, 0, false),
   (37, 103, 35, true), (42, 0, 49, true), (44, 96, 95, true),
   (47, 0, 92, true), (48, 47, 92, false)]

private def board3 : Table :=
  [(2, 30, 34, false), (5, 96, 67, true), (12, 30, 36, true),
   (14, 0, 34, true), (15, 14, 34, false), (21, 96, 73, true),
   (22, 117, 73, false), (25, 70, 67, false), (27, 42, 36, false),
   (28, 42, 63, true), (31, 70, 35, true), (33, 0, 0, true),
   (34, 70, 0, true), (35, 104, 0, false), (36, 33, 0, false),
   (38, 101, 35, false), (42, 0, 49, true), (44, 96, 95, true),
   (47, 0, 92, true), (48, 47, 92, false)]

private def board4 : Table :=
  [(1, 91, 90, true), (2, 31, 108, false), (4, 67, 69, false),
   (10, 40, 34, true), (16, 0, 0, false), (17, 0, 16, true),
   (19, 72, 90, true), (20, 72, 69, true), (24, 67, 45, false),
   (27, 40, 45, true), (29, 31, 110, true), (30, 60, 110, false),
   (31, 0, 108, true), (33, 17, 0, true), (34, 0, 73, true),
   (37, 34, 73, false), (39, 0, 34, false), (44, 50, 0, true),
   (45, 94, 0, false), (47, 92, 45, false), (48, 91, 92, false)]

private def board5 : Table :=
  [(1, 91, 90, true), (2, 31, 108, false), (3, 69, 69, true),
   (10, 40, 34, true), (16, 0, 0, false), (17, 0, 16, true),
   (19, 72, 90, true), (20, 72, 69, true), (23, 69, 45, true),
   (28, 40, 45, false), (29, 31, 110, true), (30, 60, 110, false),
   (31, 0, 108, true), (33, 17, 0, true), (34, 0, 73, true),
   (37, 34, 73, false), (39, 0, 34, false), (44, 50, 0, true),
   (45, 94, 0, false), (47, 92, 45, false), (48, 91, 92, false)]

private def board6 : Table :=
  [(3, 96, 92, false), (4, 70, 42, false), (5, 0, 46, true),
   (6, 5, 46, false), (11, 0, 52, false), (12, 100, 42, false),
   (17, 12, 46, false), (22, 0, 0, false), (23, 0, 22, true),
   (24, 75, 42, false), (25, 75, 66, true), (26, 113, 0, false),
   (27, 113, 26, true), (29, 0, 63, false), (40, 100, 54, true),
   (42, 70, 0, false), (44, 96, 95, true), (45, 30, 46, true),
   (46, 23, 0, false), (47, 0, 92, true), (48, 47, 92, false)]

private def board7 : Table :=
  [(3, 96, 92, false), (4, 70, 42, false), (12, 100, 42, false),
   (14, 0, 46, true), (15, 14, 46, false), (22, 0, 0, false),
   (23, 0, 22, true), (24, 75, 42, false), (25, 75, 66, true),
   (26, 113, 0, false), (27, 113, 26, true), (30, 0, 61, true),
   (40, 100, 54, true), (42, 70, 0, false), (44, 96, 95, true),
   (45, 30, 46, true), (46, 23, 0, false), (47, 0, 92, true),
   (48, 47, 92, false)]

end Side140Certificate

-- Keep the exported theorem at the root and the certificate tables private.
open Side140Certificate in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mo_314229_R2.H1 := by
  unfold OMA.R_mo_314229_R2.H1
  refine ⟨certify _ board1 ?_ ?_ ?_ ?_, certify _ board2 ?_ ?_ ?_ ?_,
    certify _ board3 ?_ ?_ ?_ ?_, certify _ board4 ?_ ?_ ?_ ?_,
    certify _ board5 ?_ ?_ ?_ ?_, certify _ board6 ?_ ?_ ?_ ?_,
    certify _ board7 ?_ ?_ ?_ ?_⟩
  all_goals decide +kernel
