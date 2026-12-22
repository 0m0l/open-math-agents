import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Option
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic

/-! A single-file proof of the checked Heawood reduction step. -/


section

-- Erdos151BipartiteCuts

open Finset
open SimpleGraph
namespace Erdos151BipartiteCuts
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Count the cut edges leaving the first part from vertices inside the cut. -/
def crossingCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (first second inside : Finset V) : ℕ :=
  ∑ u ∈ first ∩ inside, ((second \ inside).filter (G.Adj u)).card

private theorem degreeSum {G : SimpleGraph V} [DecidableRel G.Adj]
    {first second : Finset V} (bipartition : G.IsBipartiteWith first second)
    (inside : Finset V) :
    (∑ u ∈ first ∩ inside, G.degree u) =
      (∑ u ∈ first ∩ inside, ((second ∩ inside).filter (G.Adj u)).card) +
        crossingCount G first second inside := by
  rw [crossingCount, ← sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  rw [← card_neighborFinset_eq_degree,
    G.isBipartiteWith_neighborFinset bipartition (mem_inter.mp hu).1]
  have within : ((second.filter (G.Adj u)).filter fun w => w ∈ inside) =
      (second ∩ inside).filter (G.Adj u) := by
    ext w
    simp only [mem_filter, mem_inter]
    tauto
  have outside : ((second.filter (G.Adj u)).filter fun w => w ∉ inside) =
      (second \ inside).filter (G.Adj u) := by
    ext w
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [← within, ← outside]
  exact (card_filter_add_card_filter_not _).symm

/-- In a cubic bipartite graph the difference between the two oriented
cut counts is three times the imbalance of the two parts inside the cut. -/
theorem cutBalance {G : SimpleGraph V} [DecidableRel G.Adj] {left right : Finset V}
    (bipartition : G.IsBipartiteWith left right) (cubic : ∀ v, G.degree v = 3)
    (inside : Finset V) :
    3 * (left ∩ inside).card + crossingCount G right left inside =
      3 * (right ∩ inside).card + crossingCount G left right inside := by
  have leftDegrees := degreeSum bipartition inside
  have rightDegrees := degreeSum bipartition.symm inside
  have sameInternal :
      (∑ u ∈ left ∩ inside, ((right ∩ inside).filter (G.Adj u)).card) =
      ∑ v ∈ right ∩ inside, ((left ∩ inside).filter (G.Adj v)).card := by
    simpa only [bipartiteAbove, bipartiteBelow, G.adj_comm] using
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := left ∩ inside)
        (t := right ∩ inside) G.Adj)
  simp only [cubic, sum_const, smul_eq_mul] at leftDegrees rightDegrees
  rw [sameInternal] at leftDegrees
  omega

omit [Fintype V] [DecidableEq V] in
theorem reachable_stays_inside {G : SimpleGraph V} {inside : Finset V} {a b : V}
    (closed : ∀ ⦃x y⦄, x ∈ inside → G.Adj x y → y ∈ inside)
    (reachable : G.Reachable a b) (start : a ∈ inside) : b ∈ inside := by
  obtain ⟨walk⟩ := reachable
  induction walk with
  | nil => exact start
  | cons edge _ ih => exact ih (closed start edge)

/-- The undirected edges counted by `crossingCount`, oriented by their inside endpoint. -/
def crossingEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (first second inside : Finset V) : Finset (Sym2 V) :=
  (first ∩ inside).biUnion fun x => ((second \ inside).filter (G.Adj x)).image fun y => s(x, y)

omit [Fintype V] in
theorem mem_crossingEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {first second inside : Finset V} {e : Sym2 V} :
    e ∈ crossingEdges G first second inside ↔
      ∃ x ∈ first, ∃ y ∈ second, x ∈ inside ∧ y ∉ inside ∧ G.Adj x y ∧ s(x, y) = e := by
  simp only [crossingEdges, mem_biUnion, mem_inter, mem_image, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨x, ⟨hx, hxIn⟩, y, ⟨⟨hy, hyOut⟩, adj⟩, eq⟩
    exact ⟨x, hx, y, hy, hxIn, hyOut, adj, eq⟩
  · rintro ⟨x, hx, y, hy, hxIn, hyOut, adj, eq⟩
    exact ⟨x, ⟨hx, hxIn⟩, y, ⟨⟨hy, hyOut⟩, adj⟩, eq⟩

omit [Fintype V] in
theorem card_crossingEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    (first second inside : Finset V) :
    (crossingEdges G first second inside).card = crossingCount G first second inside := by
  unfold crossingEdges crossingCount
  have apart : (↑(first ∩ inside) : Set V).PairwiseDisjoint
      (fun x => ((second \ inside).filter (G.Adj x)).image fun y => s(x, y)) := by
    intro x hx x' hx' distinct
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨y, hy, eq⟩ := mem_image.mp he
    obtain ⟨y', _, eq'⟩ := mem_image.mp he'
    rcases Sym2.eq_iff.mp (eq.trans eq'.symm) with ⟨same, _⟩ | ⟨_, swap⟩
    · exact distinct same
    · exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (swap.symm ▸ (mem_inter.mp hx').2)
  rw [card_biUnion apart]
  apply sum_congr rfl
  intro x _
  apply card_image_of_injOn
  intro y _ y' _ sameEdge
  rcases Sym2.eq_iff.mp sameEdge with ⟨_, same⟩ | ⟨one, other⟩
  · exact same
  · exact other.trans one

omit [Fintype V] in
theorem crossingEdges_disjoint {G : SimpleGraph V} [DecidableRel G.Adj]
    {left right : Finset V} (bipartition : G.IsBipartiteWith left right) (inside : Finset V) :
    Disjoint (crossingEdges G left right inside) (crossingEdges G right left inside) := by
  apply Finset.disjoint_left.mpr
  intro e hleft hright
  obtain ⟨x, hx, y, _, hxIn, hyOut, _, eq⟩ := mem_crossingEdges.mp hleft
  obtain ⟨x', hx', y', _, hx'In, _, _, eq'⟩ := mem_crossingEdges.mp hright
  rcases Sym2.eq_iff.mp (eq.trans eq'.symm) with ⟨same, _⟩ | ⟨_, swap⟩
  · exact Set.disjoint_left.mp bipartition.disjoint hx (same ▸ hx')
  · exact hyOut (swap.symm ▸ hx'In)
end Erdos151BipartiteCuts

end

section

-- Erdos151MarkerMatchings

open Finset
namespace Erdos151MarkerMatchings
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem hall_bound (support : ι → ι → Prop) [DecidableRel support] (s : Finset ι)
    (rowBound : ∀ i, (univ.filter (support i)).card ≤ 3)
    (budget : 3 * s.card ≤ (∑ j ∈ s, (univ.filter fun i => support i j).card) + 2) :
    s.card ≤ (univ.filter fun i => ∃ j ∈ s, support i j).card := by
  let neighbors : Finset ι := univ.filter fun i => ∃ j ∈ s, support i j
  have same (j : ι) (hj : j ∈ s) :
      neighbors.filter (fun i => support i j) = univ.filter (fun i => support i j) := by
    ext i
    simp only [neighbors, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨j, hj, h⟩, h⟩⟩
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := neighbors)
    (fun j i => support i j)
  simp only [bipartiteAbove, bipartiteBelow] at count
  rw [sum_congr rfl (fun j hj => congrArg Finset.card (same j hj))] at count
  have upper : (∑ i ∈ neighbors, (s.filter (support i)).card) ≤ 3 * neighbors.card := by
    calc
      _ ≤ ∑ i ∈ neighbors, (3 : ℕ) :=
        sum_le_sum (fun i _ => (card_le_card (filter_subset_filter _ (subset_univ s))).trans (rowBound i))
      _ = _ := by simp [Nat.mul_comm]
  rw [← count] at upper
  change s.card ≤ neighbors.card
  omega

omit [DecidableEq ι] in
private theorem perm_of_hall (support : ι → ι → Prop) [DecidableRel support]
    (hall : ∀ s : Finset ι, s.card ≤ (univ.filter fun i => ∃ j ∈ s, support i j).card) :
    ∃ σ : Equiv.Perm ι, ∀ j, support (σ j) j := by
  obtain ⟨f, injective, supported⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective (fun j i => support i j)).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective, rfl⟩), supported⟩

/-- The two complementary matchings needed for transfer of matching signs
across a two-edge cut. Degrees here count just the original internal edges. -/
theorem marker_matching_witnesses (internal : ι → ι → Prop) [DecidableRel internal]
    (row col : ι) (rows : ∀ i, (univ.filter (internal i)).card = if i = row then 2 else 3)
    (cols : ∀ j, (univ.filter (fun i => internal i j)).card = if j = col then 2 else 3) :
    ∃ τ₀ τ₁ : Equiv.Perm ι, (∀ j, internal (τ₀ j) j) ∧ τ₁ col = row ∧
      (∀ j, j ≠ col → internal (τ₁ j) j) := by
  have rowUpper (i : ι) : (univ.filter (internal i)).card ≤ 3 := by
    rw [rows]
    split <;> decide
  have colBudget (s : Finset ι) :
      3 * s.card ≤ (∑ j ∈ s, (univ.filter fun i => internal i j).card) + 2 := by
    simp_rw [cols, show (fun j : ι => if j = col then (2 : ℕ) else 3) =
      fun j => 2 + (if j = col then 0 else 1) by ext j; split <;> rfl]
    rw [sum_add_distrib, sum_const, smul_eq_mul]
    have indicators : (∑ j ∈ s, (if j = col then 0 else 1 : ℕ)) = (s.erase col).card := by
      rw [show s.erase col = s.filter (fun j => j ≠ col) by ext; simp [and_comm],
        card_eq_sum_ones, sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases eq : j = col <;> simp [eq]
    have erased : s.card - 1 ≤ (s.erase col).card := pred_card_le_card_erase
    omega
  obtain ⟨τ₀, avoids⟩ := perm_of_hall internal (fun s => hall_bound internal s rowUpper (colBudget s))
  let withoutRow (i j : ι) : Prop := i ≠ row ∧ internal i j
  let _ : DecidableRel withoutRow := fun i j => inferInstanceAs (Decidable (i ≠ row ∧ internal i j))
  have rowUpperMinor (i : ι) : (univ.filter (withoutRow i)).card ≤ 3 := by
    have fits : univ.filter (withoutRow i) ⊆ univ.filter (internal i) :=
      fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩
    exact (card_le_card fits).trans (rowUpper i)
  have minorHall (s : Finset ι) (excludes : col ∉ s) :
      s.card ≤ (univ.filter fun i => ∃ j ∈ s, withoutRow i j).card := by
    apply hall_bound withoutRow s rowUpperMinor
    let rowCount (i : ι) := (s.filter (internal i)).card
    have full := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := (univ : Finset ι))
      (fun j i => internal i j)
    have minor := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := univ.erase row)
      (fun j i => internal i j)
    have same (j : ι) : ((univ.erase row).filter fun i => internal i j) =
        (univ.filter fun i => withoutRow i j) := by
      ext i
      simp [withoutRow]
    simp only [bipartiteAbove, bipartiteBelow, same] at full minor
    have fullCount : (∑ j ∈ s, (univ.filter fun i => internal i j).card) = 3 * s.card := by
      rw [show (∑ j ∈ s, (univ.filter fun i => internal i j).card) = ∑ j ∈ s, (3 : ℕ) from
        sum_congr rfl (fun j hj => by
          have different : j ≠ col := fun eq => excludes (eq ▸ hj)
          rw [cols, if_neg different])]
      simp [Nat.mul_comm]
    have difference := sum_erase_add (univ : Finset ι) rowCount (mem_univ row)
    change (∑ i ∈ univ.erase row, (s.filter (internal i)).card) + rowCount row =
      ∑ i ∈ univ, (s.filter (internal i)).card at difference
    rw [← minor, ← full, fullCount] at difference
    have rowLoss : rowCount row ≤ 2 := by
      have count := card_le_card (filter_subset_filter (internal row) (subset_univ s))
      rwa [rows, if_pos rfl] at count
    omega
  let forced (i j : ι) : Prop := if j = col then i = row else withoutRow i j
  let _ : DecidableRel forced := fun i j => inferInstanceAs
    (Decidable (if j = col then i = row else withoutRow i j))
  have forceHall (s : Finset ι) : s.card ≤ (univ.filter fun i => ∃ j ∈ s, forced i j).card := by
    let remaining := univ.filter fun i => ∃ j ∈ s.erase col, withoutRow i j
    let available := univ.filter fun i => ∃ j ∈ s, forced i j
    have enough : (s.erase col).card ≤ remaining.card := minorHall (s.erase col) (notMem_erase _ _)
    have allFound : remaining ⊆ available := by
      intro i hi
      obtain ⟨j, hj, edge⟩ := (mem_filter.mp hi).2
      obtain ⟨different, inS⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨mem_univ _, j, inS, by simpa [forced, different] using edge⟩
    by_cases colIn : col ∈ s
    · have rowAvailable : row ∈ available := mem_filter.mpr ⟨mem_univ _, col, colIn, by simp [forced]⟩
      have rowMissing : row ∉ remaining := by simp [remaining, withoutRow]
      have bound := card_le_card (insert_subset rowAvailable allFound)
      rw [card_insert_of_notMem rowMissing] at bound
      rw [card_erase_of_mem colIn] at enough
      have nonempty := card_pos.mpr ⟨col, colIn⟩
      change s.card ≤ available.card
      omega
    · rw [erase_eq_of_notMem colIn] at enough
      exact enough.trans (card_le_card allFound)
  obtain ⟨τ₁, supported⟩ := perm_of_hall forced forceHall
  refine ⟨τ₀, τ₁, avoids, ?_, ?_⟩
  · simpa [forced] using supported col
  · intro j different
    exact (show withoutRow (τ₁ j) j from by simpa only [forced, if_neg different] using supported j).2

/-- Every edge of a cubic bipartite support is in some perfect matching.
Remove the chosen edge to give the two deficits used by Hall's theorem. -/
theorem cubic_matching_through_edge (support : ι → ι → Prop) [DecidableRel support]
    (row col : ι) (edge : support row col)
    (rows : ∀ i, (univ.filter (support i)).card = 3)
    (cols : ∀ j, (univ.filter fun i => support i j).card = 3) :
    ∃ σ : Equiv.Perm ι, σ col = row ∧ ∀ j, support (σ j) j := by
  let remaining (i j : ι) : Prop := support i j ∧ ¬ (i = row ∧ j = col)
  let _ : DecidableRel remaining := fun i j => inferInstanceAs
    (Decidable (support i j ∧ ¬ (i = row ∧ j = col)))
  have rows' (i : ι) : (univ.filter (remaining i)).card = if i = row then 2 else 3 := by
    by_cases hi : i = row
    · subst i
      have eq : univ.filter (remaining row) = (univ.filter (support row)).erase col := by
        ext j
        simp [remaining, and_comm]
      rw [eq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, edge⟩), rows, if_pos rfl]
    · simpa [remaining, hi] using rows i
  have cols' (j : ι) : (univ.filter fun i => remaining i j).card = if j = col then 2 else 3 := by
    by_cases hj : j = col
    · subst j
      have eq : (univ.filter fun i => remaining i col) = (univ.filter fun i => support i col).erase row := by
        ext i
        simp [remaining, and_comm]
      have chosen : row ∈ univ.filter (fun i => support i col) := mem_filter.mpr ⟨mem_univ _, edge⟩
      rw [eq, card_erase_of_mem chosen, cols, if_pos rfl]
    · simpa [remaining, hj] using cols j
  obtain ⟨_, σ, _, chosen, rest⟩ := marker_matching_witnesses remaining row col rows' cols'
  refine ⟨σ, chosen, fun j => ?_⟩
  by_cases hj : j = col
  · rwa [hj, chosen]
  · exact (rest j hj).1

/-- Extend two prescribed edges once Hall's condition is known off their rows and columns. -/
theorem matching_of_minor_hall (support : ι → ι → Prop) [DecidableRel support]
    {r₁ r₂ c₁ c₂ : ι} (rowNe : r₁ ≠ r₂) (colNe : c₁ ≠ c₂)
    (chosen₁ : support r₁ c₁) (chosen₂ : support r₂ c₂)
    (minorHall : ∀ s : Finset ι, Disjoint s {c₁, c₂} →
      s.card ≤ (univ.filter fun i => ∃ j ∈ s, i ∉ ({r₁, r₂} : Finset ι) ∧ support i j).card) :
    ∃ σ : Equiv.Perm ι, σ c₁ = r₁ ∧ σ c₂ = r₂ ∧ ∀ j, support (σ j) j := by
  let removedRows : Finset ι := {r₁, r₂}
  let removedCols : Finset ι := {c₁, c₂}
  let remaining (i j : ι) : Prop := i ∉ removedRows ∧ support i j
  let _ : DecidableRel remaining := fun i j =>
    inferInstanceAs (Decidable (i ∉ removedRows ∧ support i j))
  let forceRow (j : ι) := if j = c₁ then r₁ else r₂
  have forcedSupport (j : ι) (hj : j ∈ removedCols) : forceRow j ∈ removedRows ∧ support (forceRow j) j := by
    have allowed : forceRow j ∈ removedRows := by
      by_cases h : j = c₁ <;> simp [forceRow, removedRows, h]
    refine ⟨allowed, ?_⟩
    have casesOf : j = c₁ ∨ j = c₂ := by simpa [removedCols] using hj
    rcases casesOf with rfl | rfl
    · simpa [forceRow] using chosen₁
    · simpa [forceRow, colNe.symm] using chosen₂
  have forcedInjective : Set.InjOn forceRow (removedCols : Set ι) := by
    intro x hx y hy same
    have casesOf (j : ι) (h : j ∈ removedCols) : j = c₁ ∨ j = c₂ := by simpa [removedCols] using h
    rcases casesOf x hx with rfl | rfl <;> rcases casesOf y hy with rfl | rfl
    · rfl
    · exact (rowNe (by simpa [forceRow, colNe.symm] using same)).elim
    · exact (rowNe (by simpa [forceRow, colNe.symm] using same.symm)).elim
    · rfl
  let forced (i j : ι) : Prop := if j ∈ removedCols then i = forceRow j else remaining i j
  let _ : DecidableRel forced := fun i j => inferInstanceAs
    (Decidable (if j ∈ removedCols then i = forceRow j else remaining i j))
  have hall (s : Finset ι) : s.card ≤ (univ.filter fun i => ∃ j ∈ s, forced i j).card := by
    let ordinary := univ.filter fun i => ∃ j ∈ s \ removedCols, remaining i j
    let assigned := (s ∩ removedCols).image forceRow
    let available := univ.filter fun i => ∃ j ∈ s, forced i j
    have ordinaryLower : (s \ removedCols).card ≤ ordinary.card :=
      minorHall _ (by
        apply Finset.disjoint_left.mpr
        intro j h₁ h₂
        exact (mem_sdiff.mp h₁).2 h₂)
    have assignedSize : assigned.card = (s ∩ removedCols).card :=
      card_image_of_injOn (forcedInjective.mono (by
        intro j hj
        exact (mem_inter.mp (show j ∈ s ∩ removedCols from hj)).2))
    have apart : Disjoint ordinary assigned := by
      apply Finset.disjoint_left.mpr
      intro i ordinaryMem assignedMem
      obtain ⟨j, _, edge⟩ := (mem_filter.mp ordinaryMem).2
      obtain ⟨k, kMem, rfl⟩ := mem_image.mp assignedMem
      exact edge.1 (forcedSupport k (mem_inter.mp kMem).2).1
    have fits : ordinary ∪ assigned ⊆ available := by
      intro i hi
      rcases mem_union.mp hi with ord | assn
      · obtain ⟨j, hj, edge⟩ := (mem_filter.mp ord).2
        exact mem_filter.mpr ⟨mem_univ _, j, (mem_sdiff.mp hj).1, by
          simpa only [forced, if_neg (mem_sdiff.mp hj).2] using edge⟩
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp assn
        exact mem_filter.mpr ⟨mem_univ _, j, (mem_inter.mp hj).1, by simp [forced, (mem_inter.mp hj).2]⟩
    have bound := card_le_card fits
    rw [card_union_of_disjoint apart, assignedSize] at bound
    have split := card_inter_add_card_sdiff s removedCols
    change s.card ≤ available.card
    omega
  obtain ⟨σ, matched⟩ := perm_of_hall forced hall
  refine ⟨σ, ?_, ?_, fun j => ?_⟩
  · simpa [forced, forceRow, removedCols] using matched c₁
  · simpa [forced, forceRow, removedCols, colNe.symm] using matched c₂
  · by_cases hj : j ∈ removedCols
    · have fixed : σ j = forceRow j := by simpa only [forced, if_pos hj] using matched j
      rw [fixed]
      exact (forcedSupport j hj).2
    · have edge : remaining (σ j) j := by simpa only [forced, if_neg hj] using matched j
      exact edge.2

/-- Either of the two matchings of a square in a cubic bipartite support
extends to a perfect matching. Removing the square loses at most two
incidences from any set of remaining columns. -/
theorem cubic_matching_through_square (support : ι → ι → Prop) [DecidableRel support]
    {r₁ r₂ c₁ c₂ : ι} (rowNe : r₁ ≠ r₂) (colNe : c₁ ≠ c₂)
    (square : ∀ i ∈ ({r₁, r₂} : Finset ι), ∀ j ∈ ({c₁, c₂} : Finset ι), support i j)
    (rows : ∀ i, (univ.filter (support i)).card = 3)
    (cols : ∀ j, (univ.filter fun i => support i j).card = 3) :
    ∃ σ : Equiv.Perm ι, σ c₁ = r₁ ∧ σ c₂ = r₂ ∧ ∀ j, support (σ j) j := by
  let removedRows : Finset ι := {r₁, r₂}
  let removedCols : Finset ι := {c₁, c₂}
  let remaining (i j : ι) : Prop := i ∉ removedRows ∧ support i j
  let _ : DecidableRel remaining := fun i j =>
    inferInstanceAs (Decidable (i ∉ removedRows ∧ support i j))
  have rowBound (i : ι) : (univ.filter (remaining i)).card ≤ 3 := by
    have fits : univ.filter (remaining i) ⊆ univ.filter (support i) :=
      fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩
    exact (card_le_card fits).trans (rows i).le
  have minorHall (s : Finset ι) (avoidsCols : Disjoint s removedCols) :
      s.card ≤ (univ.filter fun i => ∃ j ∈ s, remaining i j).card := by
    apply hall_bound remaining s rowBound
    let rowCount (i : ι) := (s.filter (support i)).card
    have lost (i : ι) (hi : i ∈ removedRows) : rowCount i ≤ 1 := by
      have apart : Disjoint (s.filter (support i)) removedCols := avoidsCols.mono_left (filter_subset _ _)
      have fits : s.filter (support i) ∪ removedCols ⊆ univ.filter (support i) := by
        apply union_subset (filter_subset_filter _ (subset_univ s))
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _, square i hi j hj⟩
      have bound := card_le_card fits
      rw [card_union_of_disjoint apart, rows] at bound
      have two : removedCols.card = 2 := card_pair colNe
      change rowCount i + removedCols.card ≤ 3 at bound
      omega
    have totalLoss : (∑ i ∈ removedRows, rowCount i) ≤ 2 := by
      change (∑ i ∈ ({r₁, r₂} : Finset ι), rowCount i) ≤ 2
      rw [sum_pair rowNe]
      exact Nat.add_le_add (lost r₁ (by simp [removedRows])) (lost r₂ (by simp [removedRows]))
    have full := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := (univ : Finset ι))
      (fun j i => support i j)
    have minor := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := univ \ removedRows)
      (fun j i => support i j)
    have same (j : ι) : ((univ \ removedRows).filter fun i => support i j) =
        (univ.filter fun i => remaining i j) := by
      ext i
      simp [remaining]
    simp only [bipartiteAbove, bipartiteBelow, same, cols, sum_const, smul_eq_mul] at full minor
    have difference := sum_sdiff (f := rowCount) (subset_univ removedRows)
    change (∑ i ∈ univ \ removedRows, (s.filter (support i)).card) +
      (∑ i ∈ removedRows, rowCount i) = ∑ i ∈ univ, (s.filter (support i)).card at difference
    rw [← minor, ← full] at difference
    omega
  exact matching_of_minor_hall support rowNe colNe
    (square r₁ (by simp) c₁ (by simp)) (square r₂ (by simp) c₂ (by simp)) minorHall
end Erdos151MarkerMatchings

end

section

-- Erdos151MatchingSigns

open Finset
namespace Erdos151MatchingSigns
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section TwoEdgeCut
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The allowance for a negative marker changes the sign exactly when it is
used by the permutation. -/
def markerWeight (sign : ℤˣ) (row col : ι) (σ : Equiv.Perm ι) : ℤˣ :=
  if σ col = row then sign else 1
end TwoEdgeCut
end Erdos151MatchingSigns

end

section

-- Erdos151CutMatrix

open Finset
open SimpleGraph
open Erdos151MatchingSigns
namespace Erdos151CutMatrix
variable {V : Type} [Fintype V] [DecidableEq V]

def splitPart (part side : Finset V) : ↥(part ∩ side) ⊕ ↥(part \ side) ≃ ↥part where
  toFun
    | .inl x => ⟨x.val, (mem_inter.mp x.property).1⟩
    | .inr x => ⟨x.val, (mem_sdiff.mp x.property).1⟩
  invFun x := if h : x.val ∈ side then .inl ⟨x.val, mem_inter.mpr ⟨x.property, h⟩⟩
    else .inr ⟨x.val, mem_sdiff.mpr ⟨x.property, h⟩⟩
  left_inv := by
    intro x
    cases x with
    | inl x => simp [(mem_inter.mp x.property).2]
    | inr x => simp [(mem_sdiff.mp x.property).2]
  right_inv := by
    intro x
    by_cases h : x.val ∈ side <;> simp [h]

omit [DecidableEq V] in
theorem count_at_part {ι : Type} [Fintype ι] {G : SimpleGraph V} [DecidableRel G.Adj]
    {part : Finset V} (label : ι ≃ ↥part) {x : V} (all : ∀ y, G.Adj x y → y ∈ part) :
    (univ.filter fun i => G.Adj x (label i).val).card = G.degree x := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let selected : Finset ι := univ.filter fun i => G.Adj x (label i).val
  let vertices : ι ↪ V := label.toEmbedding.trans (Function.Embedding.subtype (· ∈ part))
  have equals : selected.map vertices = G.neighborFinset x := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, h⟩ := mem_map.mp hy
      exact (G.mem_neighborFinset x y).mpr (show G.Adj x y from h ▸ (mem_filter.mp hi).2)
    · intro hy
      have edge := (G.mem_neighborFinset x y).mp hy
      let i := label.symm ⟨y, all y edge⟩
      have vertexEq : (label i).val = y := congrArg Subtype.val (label.apply_symm_apply ⟨y, all y edge⟩)
      refine mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, vertexEq⟩
      rwa [vertexEq]
  exact (card_map vertices).symm.trans (congrArg Finset.card equals)
end Erdos151CutMatrix

end

section

-- Erdos151CutSelection

open Finset
open SimpleGraph
open Erdos151BipartiteCuts hiding degreeSum
open scoped SimpleGraph
namespace Erdos151CutSelection
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The edges with exactly one endpoint on the chosen side. -/
def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) : Finset (Sym2 V) :=
  crossingEdges G univ univ side

theorem mem_boundary {G : SimpleGraph V} [DecidableRel G.Adj] {side : Finset V} {e : Sym2 V} :
    e ∈ boundary G side ↔ ∃ x ∈ side, ∃ y ∉ side, G.Adj x y ∧ s(x, y) = e := by
  simp only [boundary, mem_crossingEdges, mem_univ, true_and]
  constructor
  · rintro ⟨x, y, hx, hy, edge, eq⟩
    exact ⟨x, hx, y, hy, edge, eq⟩
  · rintro ⟨x, hx, y, hy, edge, eq⟩
    exact ⟨x, y, hx, hy, edge, eq⟩

theorem boundary_compl {G : SimpleGraph V} [DecidableRel G.Adj] (side : Finset V) :
    boundary G (univ \ side) = boundary G side := by
  ext e
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, edge, eq⟩ := mem_boundary.mp h
    exact mem_boundary.mpr ⟨y, by simpa using hy, x, (mem_sdiff.mp hx).2, edge.symm,
      (Sym2.eq_swap).trans eq⟩
  · intro h
    obtain ⟨x, hx, y, hy, edge, eq⟩ := mem_boundary.mp h
    exact mem_boundary.mpr ⟨y, by simpa using hy, x, by simpa using hx, edge.symm,
      (Sym2.eq_swap).trans eq⟩

theorem isEdgeReachable_iff_boundary {G : SimpleGraph V} [DecidableRel G.Adj] (k : ℕ) (a b : V) :
    G.IsEdgeReachable k a b ↔ ∀ side : Finset V, a ∈ side → b ∉ side → k ≤ (boundary G side).card := by
  classical
  constructor
  · intro connected side ha hb
    by_contra! few
    let cut := (↑(boundary G side) : Set (Sym2 V))
    have small : cut.encard < k := by
      rw [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_lt_natCast]
      exact few
    apply hb (reachable_stays_inside (G := G.deleteEdges cut) ?_ (connected small) ha)
    intro x y hx adjacent
    by_contra hy
    obtain ⟨edge, retained⟩ := deleteEdges_adj.mp adjacent
    exact retained (mem_boundary.mpr ⟨x, hx, y, hy, edge, rfl⟩)
  · intro lower removed few
    by_contra separated
    let reduced := G.deleteEdges removed
    let side : Finset V := univ.filter (reduced.Reachable a)
    have ha : a ∈ side := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩
    have hb : b ∉ side := fun h => separated (mem_filter.mp h).2
    have allRemoved : (↑(boundary G side) : Set (Sym2 V)) ⊆ removed := by
      intro e h
      obtain ⟨x, hx, y, hy, edge, rfl⟩ := mem_boundary.mp (show e ∈ boundary G side from h)
      by_contra retained
      have step : reduced.Adj x y := deleteEdges_adj.mpr ⟨edge, retained⟩
      exact hy (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans step.reachable⟩)
    have bound := (Set.encard_mono allRemoved).trans_lt few
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_lt_natCast] at bound
    exact (not_lt_of_ge (lower side ha hb)) bound

theorem isEdgeConnected_iff_boundary {G : SimpleGraph V} [DecidableRel G.Adj] (k : ℕ) :
    G.IsEdgeConnected k ↔ ∀ side : Finset V, side.Nonempty → (∃ b, b ∉ side) → k ≤ (boundary G side).card := by
  constructor
  · rintro connected side ⟨a, ha⟩ ⟨b, hb⟩
    exact (isEdgeReachable_iff_boundary k a b).mp (connected a b) side ha hb
  · intro lower a b
    exact (isEdgeReachable_iff_boundary k a b).mpr (fun side ha hb => lower side ⟨a, ha⟩ ⟨b, hb⟩)

theorem boundary_eq_union {G : SimpleGraph V} [DecidableRel G.Adj]
    {left right : Finset V} (partition : G.IsBipartiteWith left right) (side : Finset V) :
    boundary G side = crossingEdges G left right side ∪ crossingEdges G right left side := by
  ext e
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, edge, eq⟩ := mem_boundary.mp h
    rcases partition.mem_of_adj edge with ⟨xPart, yPart⟩ | ⟨xPart, yPart⟩
    · exact mem_union_left _ (mem_crossingEdges.mpr ⟨x, xPart, y, yPart, hx, hy, edge, eq⟩)
    · exact mem_union_right _ (mem_crossingEdges.mpr ⟨x, xPart, y, yPart, hx, hy, edge, eq⟩)
  · intro h
    rcases mem_union.mp h with first | second
    · obtain ⟨x, _, y, _, hx, hy, edge, eq⟩ := mem_crossingEdges.mp first
      exact mem_boundary.mpr ⟨x, hx, y, hy, edge, eq⟩
    · obtain ⟨x, _, y, _, hx, hy, edge, eq⟩ := mem_crossingEdges.mp second
      exact mem_boundary.mpr ⟨x, hx, y, hy, edge, eq⟩
end Erdos151CutSelection

end

section

-- Erdos151HeawoodCycles

open SimpleGraph
open scoped SimpleGraph
namespace Erdos151HeawoodCycles

/-- Points are `0` through `6`. Line `7 + j` contains the points `i` for which
`j - i` modulo seven belongs to the Fano difference set `{0, 1, 3}`. -/
private def incident (point line : Fin 14) : Prop :=
  point.val < 7 ∧ 7 ≤ line.val ∧ (line.val - point.val) % 7 ∈ ({0, 1, 3} : Finset ℕ)

private instance : DecidableRel incident := fun _ _ => by unfold incident; infer_instance

/-- The Levi graph of the cyclic Fano plane. -/
def heawood : SimpleGraph (Fin 14) := SimpleGraph.fromRel incident

private instance : DecidableRel heawood.Adj := by unfold heawood; infer_instance

def heawoodPoint : Fin 7 ↪ Fin 14 where
  toFun i := ⟨i.val, by omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun v : Fin 14 => v.val) h)

def heawoodLine : Fin 7 ↪ Fin 14 where
  toFun j := ⟨j.val + 7, by omega⟩
  inj' := fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg (fun v : Fin 14 => v.val) h))

def heawoodIncidence (i j : Fin 7) : Prop :=
  (j.val + 7 - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ)

instance : DecidableRel heawoodIncidence := fun _ _ => by unfold heawoodIncidence; infer_instance

theorem heawood_point_line : ∀ i j : Fin 7,
    heawood.Adj (heawoodPoint i) (heawoodLine j) ↔ heawoodIncidence i j := by decide

theorem heawood_point_step : ∀ i : Fin 7,
    heawood.Adj (heawoodPoint i) (heawoodLine (i + 1)) ∧
    heawood.Adj (heawoodPoint (i + 1)) (heawoodLine (i + 1)) := by decide

theorem heawood_diagonal : ∀ i : Fin 7, heawood.Adj (heawoodPoint i) (heawoodLine i) := by decide

theorem heawood_points_or_lines : ∀ v : Fin 14,
    (∃ i : Fin 7, heawoodPoint i = v) ∨ ∃ j : Fin 7, heawoodLine j = v := by decide

private def firstVertices : Fin 6 → Fin 14 := ![0, 8, 1, 9, 2, 10]

private def secondVertices : Fin 6 → Fin 14 := ![3, 11, 4, 12, 5, 13]

private def firstCycle : Copy (cycleGraph 6) heawood where
  toHom := ⟨firstVertices, by
    have edges : ∀ i j, (cycleGraph 6).Adj i j → heawood.Adj (firstVertices i) (firstVertices j) := by
      decide
    intro i j adjacent
    exact edges i j adjacent⟩
  injective' := by
    change ∀ i j, firstVertices i = firstVertices j → i = j
    decide

private def secondCycle : Copy (cycleGraph 6) heawood where
  toHom := ⟨secondVertices, by
    have edges : ∀ i j, (cycleGraph 6).Adj i j → heawood.Adj (secondVertices i) (secondVertices j) := by
      decide
    intro i j adjacent
    exact edges i j adjacent⟩
  injective' := by
    change ∀ i j, secondVertices i = secondVertices j → i = j
    decide

def HasDisjointSixCycles {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ left right : Copy (cycleGraph 6) G, Disjoint (Set.range left) (Set.range right)

theorem heawood_hasDisjointSixCycles : HasDisjointSixCycles heawood := by
  refine ⟨firstCycle, secondCycle, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨i, rfl⟩ ⟨j, overlap⟩
  have distinct : ∀ i j, firstVertices i ≠ secondVertices j := by decide
  exact distinct i j overlap.symm

private def restrictCycle {V : Type} {G : SimpleGraph V} {vertex : V}
    (cycle : Copy (cycleGraph 6) G) (avoids : ∀ i, cycle i ≠ vertex) :
    Copy (cycleGraph 6) (G.induce {x : V | x ≠ vertex}) where
  toHom := ⟨fun i => ⟨cycle i, avoids i⟩, fun edge => cycle.toHom.map_rel edge⟩
  injective' := fun _ _ same => cycle.injective (congrArg Subtype.val same)

theorem sixCycle_afterVertexDeletion {V : Type} {G : SimpleGraph V}
    (cycles : HasDisjointSixCycles G) (vertex : V) :
    cycleGraph 6 ⊑ G.induce {x : V | x ≠ vertex} := by
  classical
  obtain ⟨left, right, disjoint⟩ := cycles
  by_cases onLeft : vertex ∈ Set.range left
  · exact ⟨restrictCycle right (fun i same => Set.disjoint_left.mp disjoint onLeft ⟨i, same⟩)⟩
  · exact ⟨restrictCycle left (fun i same => onLeft ⟨i, same⟩)⟩

/-- The two surviving sides of a vertex-sum embed as disjoint subgraphs.
The new edges added between the sides play no role in these cycles. -/
theorem cycles_survive_gluing {U W V : Type} {A : SimpleGraph U} {B : SimpleGraph W}
    {G : SimpleGraph V} {a : U} {b : W}
    (leftCycles : HasDisjointSixCycles A) (rightCycles : HasDisjointSixCycles B)
    (left : Copy (A.induce {x : U | x ≠ a}) G)
    (right : Copy (B.induce {x : W | x ≠ b}) G)
    (disjoint : Disjoint (Set.range left) (Set.range right)) : HasDisjointSixCycles G := by
  obtain ⟨leftCycle⟩ := sixCycle_afterVertexDeletion leftCycles a
  obtain ⟨rightCycle⟩ := sixCycle_afterVertexDeletion rightCycles b
  refine ⟨left.comp leftCycle, right.comp rightCycle, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨i, hi⟩ ⟨j, hj⟩
  exact Set.disjoint_left.mp disjoint ⟨leftCycle i, hi⟩ ⟨rightCycle j, hj⟩

/-- Repeated vertex-sums satisfy this relation. The gluing rule also permits
extra edges because the cycle conclusion only requires subgraph containment. -/
inductive ContainsHeawoodVertexSum : {V : Type} → SimpleGraph V → Prop
  | base : ContainsHeawoodVertexSum heawood
  | relabel {U V : Type} {A : SimpleGraph U} {G : SimpleGraph V} :
      ContainsHeawoodVertexSum A → (A ≃g G) → ContainsHeawoodVertexSum G
  | glue {U W V : Type} {A : SimpleGraph U} {B : SimpleGraph W} {G : SimpleGraph V}
      {a : U} {b : W} :
      ContainsHeawoodVertexSum A → ContainsHeawoodVertexSum B →
      (left : Copy (A.induce {x : U | x ≠ a}) G) →
      (right : Copy (B.induce {x : W | x ≠ b}) G) →
      Disjoint (Set.range left) (Set.range right) → ContainsHeawoodVertexSum G

theorem vertexSum_hasDisjointSixCycles {V : Type} {G : SimpleGraph V}
    (sum : ContainsHeawoodVertexSum G) : HasDisjointSixCycles G := by
  induction sum with
  | base => exact heawood_hasDisjointSixCycles
  | relabel _ iso previous =>
      obtain ⟨left, right, disjoint⟩ := previous
      refine ⟨iso.toCopy.comp left, iso.toCopy.comp right, Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨i, hi⟩ ⟨j, hj⟩
      have same : left i = right j := iso.injective (hi.trans hj.symm)
      exact Set.disjoint_left.mp disjoint ⟨i, rfl⟩ ⟨j, same.symm⟩
  | glue _ _ left right disjoint leftCycles rightCycles =>
      exact cycles_survive_gluing leftCycles rightCycles left right disjoint

theorem vertexSum_sixCycle_afterEdgeDeletion {V : Type} {G : SimpleGraph V}
    (sum : ContainsHeawoodVertexSum G) (u v : V) :
    cycleGraph 6 ⊑ G.deleteEdges {s(u, v)} := by
  obtain ⟨cycle⟩ := sixCycle_afterVertexDeletion (vertexSum_hasDisjointSixCycles sum) u
  let keep : Copy (G.induce {x : V | x ≠ u}) (G.deleteEdges {s(u, v)}) := {
    toHom := ⟨Subtype.val, by
      intro x y edge
      refine deleteEdges_adj.mpr ⟨edge, ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨hx, _⟩ | ⟨_, hy⟩)
      · exact x.property hx
      · exact y.property hy⟩
    injective' := Subtype.val_injective }
  exact ⟨keep.comp cycle⟩
end Erdos151HeawoodCycles

end

section

-- Erdos151ClassificationBridge

open Finset
open SimpleGraph
open scoped SimpleGraph
open Erdos151MatchingSigns
open Erdos151HeawoodCycles hiding firstCycle firstVertices incident restrictCycle secondCycle secondVertices
namespace Erdos151ClassificationBridge

/-- A signing here has weight one on every edge except for an optional marker. -/
def signingWeight {ι : Type} [DecidableEq ι] (marker : Option (ι × ι))
    (markerSign : ℤˣ) (σ : Equiv.Perm ι) : ℤˣ :=
  match marker with
  | none => 1
  | some (row, col) => markerWeight markerSign row col σ

/-- The published structural input. In the case of one negative edge,
Funk, Jackson, Labbate and Sheehan's Lemma 4.9 excludes that signing.
The remaining case is the det-extremal classification of McCuaig. -/
def MarkerSignedHeawoodClassification : Prop :=
  ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (row col : ι ↪ V) (marker : Option (ι × ι)),
    Nonempty V → G.IsBipartiteWith (Set.range row) (Set.range col) →
    (∀ v, G.degree v = 3) → G.IsEdgeConnected 3 →
    (∃ markerSign commonSign : ℤˣ, ∀ σ : Equiv.Perm ι, (∀ j, G.Adj (row (σ j)) (col j)) →
      Equiv.Perm.sign σ * signingWeight marker markerSign σ = commonSign) →
    ContainsHeawoodVertexSum G

/-- McCuaig's classification as used here, in its common-matching-sign form. -/
def DetExtremalHeawoodClassification : Prop :=
  ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (row col : ι ↪ V),
    Nonempty V → G.IsBipartiteWith (Set.range row) (Set.range col) →
    (∀ v, G.degree v = 3) → G.IsEdgeConnected 3 →
    (∃ commonSign : ℤˣ, ∀ σ : Equiv.Perm ι, (∀ j, G.Adj (row (σ j)) (col j)) →
      Equiv.Perm.sign σ = commonSign) →
    ContainsHeawoodVertexSum G

/-- The one-negative-edge case of Funk, Jackson, Labbate and Sheehan's
Lemma 4.9, expressed by the sign of each supported permutation. -/
def NoSingleNegativePfaffianSigning : Prop :=
  ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (row col : ι ↪ V) (r c : ι),
    Nonempty V → G.IsBipartiteWith (Set.range row) (Set.range col) →
    (∀ v, G.degree v = 3) → G.IsEdgeConnected 3 → G.Adj (row r) (col c) →
    ¬ (∃ commonSign : ℤˣ, ∀ σ : Equiv.Perm ι, (∀ j, G.Adj (row (σ j)) (col j)) →
      Equiv.Perm.sign σ * markerWeight (-1) r c σ = commonSign)

theorem markerSignedClassification_of_published_inputs
    (classify : DetExtremalHeawoodClassification) (noSingleNegative : NoSingleNegativePfaffianSigning) :
    MarkerSignedHeawoodClassification := by
  intro V ι _ _ _ _ G _ row col marker nonempty partition cubic three signed
  obtain ⟨markerSign, commonSign, weighted⟩ := signed
  apply classify V ι G row col nonempty partition cubic three
  refine ⟨commonSign, fun σ matched => ?_⟩
  cases marker with
  | none => simpa [signingWeight] using weighted σ matched
  | some coordinates =>
    obtain ⟨r, c⟩ := coordinates
    rcases Int.units_eq_one_or markerSign with positive | negative
    · simpa [signingWeight, markerWeight, positive] using weighted σ matched
    · by_cases edge : G.Adj (row r) (col c)
      · exact (noSingleNegative V ι G row col r c nonempty partition cubic three edge
          ⟨commonSign, fun p matchesSupport => by simpa [signingWeight, negative] using weighted p matchesSupport⟩).elim
      · have skips : σ c ≠ r := fun eq => edge (eq ▸ matched c)
        simpa [signingWeight, markerWeight, skips] using weighted σ matched

noncomputable def enumerateImage {ι V : Type} [Fintype ι] (f : ι ↪ V) : ι ≃ ↥(univ.map f) :=
  Equiv.ofBijective (fun i => ⟨f i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩) ⟨
    fun _ _ h => f.injective (congrArg Subtype.val h),
    fun ⟨_, hw⟩ => by
      obtain ⟨i, _, eq⟩ := mem_map.mp hw
      exact ⟨i, Subtype.ext eq⟩⟩
end Erdos151ClassificationBridge

end

section

-- Erdos151ThreeCutSigns

open Finset
namespace Erdos151ThreeCutSigns
variable {I J : Type}

/-- The column of the left root and the row of the right root are omitted
when splicing. The common permutation type still has one `none` label. -/
def leftLabels (I J : Type) : Option I ⊕ J ≃ Option (I ⊕ J) where
  toFun
    | .inl i => i.map Sum.inl
    | .inr j => some (.inr j)
  invFun
    | none => .inl none
    | some (.inl i) => .inl (some i)
    | some (.inr j) => .inr j
  left_inv := by rintro ((_|_)|_) <;> rfl
  right_inv := by rintro (_|(_|_)) <;> rfl

def rightLabels (I J : Type) : I ⊕ Option J ≃ Option (I ⊕ J) where
  toFun
    | .inl i => some (.inl i)
    | .inr j => j.map Sum.inr
  invFun
    | none => .inr none
    | some (.inl i) => .inl i
    | some (.inr j) => .inr (some j)
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by rintro (_|(_|_)) <;> rfl

/-- A signed determinant term for a perfect matching. -/
def signedTerm {K : Type} [Fintype K] [DecidableEq K]
    (weight : K → K → ℤˣ) (p : Equiv.Perm K) : ℤˣ :=
  Equiv.Perm.sign p * ∏ j, weight (p j) j

def PfaffianSigning {K : Type} [Fintype K] [DecidableEq K]
    (support : K → K → Prop) (weight : K → K → ℤˣ) : Prop :=
  ∃ common : ℤˣ, ∀ p : Equiv.Perm K, (∀ j, support (p j) j) → signedTerm weight p = common

/-- The support with the two fictitious roots removed and the paired cut
edges put back. The left side has one extra row and the right one extra column. -/
def cutSupport (L : Option I → I → Prop) (R : J → Option J → Prop)
    (a : Fin 3 → Option I) (b : Fin 3 → Option J) (i j : Option (I ⊕ J)) : Prop :=
  match (leftLabels I J).symm i, (rightLabels I J).symm j with
  | .inl x, .inl y => L x y
  | .inr x, .inr y => R x y
  | .inl x, .inr y => ∃ k, a k = x ∧ b k = y
  | .inr _, .inl _ => False

def cutWeights (l : Option I → I → ℤˣ) (r : J → Option J → ℤˣ)
    (cross : Option I → Option J → ℤˣ) (i j : Option (I ⊕ J)) : ℤˣ :=
  match (leftLabels I J).symm i, (rightLabels I J).symm j with
  | .inl x, .inl y => l x y
  | .inr x, .inr y => r x y
  | .inl x, .inr y => cross x y
  | .inr _, .inl _ => 1

def leftSupport (L : Option I → I → Prop) (a : Fin 3 → Option I) (i : Option I) : Option I → Prop
  | some j => L i j
  | none => ∃ k, a k = i

def rightSupport (R : J → Option J → Prop) (b : Fin 3 → Option J) : Option J → Option J → Prop
  | some i, j => R i j
  | none, j => ∃ k, b k = j

def leftWeights (l : Option I → I → ℤˣ) (root : Option I → ℤˣ) (i : Option I) : Option I → ℤˣ
  | some j => l i j
  | none => root i

def rightWeights (r : J → Option J → ℤˣ) (root : Option J → ℤˣ) : Option J → Option J → ℤˣ
  | some i, j => r i j
  | none, j => root j

private def extendLeft (p : Equiv.Perm (Option I)) : Equiv.Perm (Option (I ⊕ J)) :=
  (leftLabels I J).permCongr (Equiv.sumCongr p (1 : Equiv.Perm J))

private def extendRight (q : Equiv.Perm (Option J)) : Equiv.Perm (Option (I ⊕ J)) :=
  (rightLabels I J).permCongr (Equiv.sumCongr (1 : Equiv.Perm I) q)

def splice (p : Equiv.Perm (Option I)) (q : Equiv.Perm (Option J)) : Equiv.Perm (Option (I ⊕ J)) :=
  extendLeft p * extendRight q

private theorem splice_left (p : Equiv.Perm (Option I)) (q : Equiv.Perm (Option J)) (j : I) :
    splice p q ((rightLabels I J) (.inl j)) = (leftLabels I J) (.inl (p (some j))) := by
  change extendLeft p (extendRight q (some (.inl j))) = _
  have stays : extendRight (I := I) q (some (.inl j)) = some (.inl j) := rfl
  rw [stays]
  rfl

private theorem splice_right (p : Equiv.Perm (Option I)) (q : Equiv.Perm (Option J)) (j : Option J) :
    splice p q ((rightLabels I J) (.inr j)) =
      (leftLabels I J) (match q j with | none => .inl (p none) | some i => .inr i) := by
  change extendLeft p (extendRight q ((rightLabels I J) (.inr j))) = _
  have acts : extendRight (I := I) q ((rightLabels I J) (.inr j)) = (rightLabels I J) (.inr (q j)) := by
    simp [extendRight]
  rw [acts]
  cases h : q j <;> rfl
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem splice_sign (p : Equiv.Perm (Option I)) (q : Equiv.Perm (Option J)) :
    Equiv.Perm.sign (splice p q) = Equiv.Perm.sign p * Equiv.Perm.sign q := by
  simp [splice, extendLeft, extendRight]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem splice_supported
    {L : Option I → I → Prop} {R : J → Option J → Prop}
    {a : Fin 3 → Option I} {b : Fin 3 → Option J}
    {p : Equiv.Perm (Option I)} {q : Equiv.Perm (Option J)} {k : Fin 3}
    (leftOld : ∀ j, L (p (some j)) j) (rightOld : ∀ i j, q j = some i → R i j)
    (leftRoot : p none = a k) (rightRoot : q (b k) = none) :
    ∀ j, cutSupport L R a b (splice p q j) j := by
  intro j
  obtain ⟨j, rfl⟩ := (rightLabels I J).surjective j
  cases j with
  | inl j => simpa [splice_left, cutSupport] using leftOld j
  | inr j =>
    rw [splice_right]
    cases h : q j with
    | none =>
      have same := q.injective (h.trans rightRoot.symm)
      simpa [cutSupport, leftRoot] using
        (show ∃ k', a k' = a k ∧ b k' = j from ⟨k, rfl, same.symm⟩)
    | some i => simpa [cutSupport] using rightOld i j h

theorem splice_signedTerm
    (l : Option I → I → ℤˣ) (r : J → Option J → ℤˣ) (cross : Option I → Option J → ℤˣ)
    (p : Equiv.Perm (Option I)) (q : Equiv.Perm (Option J)) (j₀ : Option J) (rightRoot : q j₀ = none) :
    signedTerm (cutWeights l r cross) (splice p q) =
      signedTerm (leftWeights l (fun _ => 1)) p * signedTerm (rightWeights r (fun _ => 1)) q * cross (p none) j₀ := by
  let f (j : Option (I ⊕ J)) := cutWeights l r cross (splice p q j) j
  have split : (∏ j, f j) = (∏ j : I, l (p (some j)) j) *
      ∏ j : Option J, (if j = j₀ then cross (p none) j₀ else 1) * rightWeights r (fun _ => 1) (q j) j := by
    rw [← (rightLabels I J).prod_comp f, Fintype.prod_sum_type]
    congr 1
    · apply prod_congr rfl
      intro j _
      simp [f, splice_left, cutWeights]
    · apply prod_congr rfl
      intro j _
      simp only [f, splice_right, cutWeights, Equiv.symm_apply_apply]
      cases h : q j with
      | none =>
        have same : j = j₀ := q.injective (h.trans rightRoot.symm)
        simp [same, rightWeights]
      | some i =>
        have different : j ≠ j₀ := by
          intro same
          rw [same, rightRoot] at h
          contradiction
        simp [different, rightWeights]
  unfold signedTerm
  rw [splice_sign]
  change (Equiv.Perm.sign p * Equiv.Perm.sign q) * (∏ j, f j) = _
  rw [split, prod_mul_distrib, Fintype.prod_option (fun j => leftWeights l (fun _ => 1) (p j) j)]
  simp only [prod_ite_eq', mem_univ, if_true, leftWeights, one_mul]
  ac_rfl

private theorem leftTerm_root (l : Option I → I → ℤˣ) (root : Option I → ℤˣ) (p : Equiv.Perm (Option I)) :
    signedTerm (leftWeights l root) p = signedTerm (leftWeights l (fun _ => 1)) p * root (p none) := by
  unfold signedTerm
  rw [Fintype.prod_option, Fintype.prod_option (fun j => leftWeights l (fun _ => 1) (p j) j)]
  simp only [leftWeights, one_mul]
  ac_rfl

private theorem rightTerm_root (r : J → Option J → ℤˣ) (root : Option J → ℤˣ) (q : Equiv.Perm (Option J)) :
    signedTerm (rightWeights r root) q =
      signedTerm (rightWeights r (fun _ => 1)) q * root (q.symm none) := by
  have factor (j : Option J) : rightWeights r root (q j) j =
      rightWeights r (fun _ => 1) (q j) j * (if j = q.symm none then root (q.symm none) else 1) := by
    cases h : q j with
    | none =>
      have eq := q.eq_symm_apply.mpr h
      simp [rightWeights, eq]
    | some i =>
      have different : j ≠ q.symm none := by
        intro eq
        rw [eq, Equiv.apply_symm_apply] at h
        contradiction
      simp [rightWeights, different]
  unfold signedTerm
  simp_rw [factor]
  rw [prod_mul_distrib]
  simp [mul_assoc]

/-- A left closure inherits a Pfaffian signing with the old weights unchanged.
Each root weight is the signed term of a fixed complementary matching,
multiplied by the weight of the corresponding cut edge. -/
theorem left_closure_has_pfaffian_signing
    {L : Option I → I → Prop} {R : J → Option J → Prop} {a : Fin 3 → Option I} {b : Fin 3 → Option J}
    (l : Option I → I → ℤˣ) (r : J → Option J → ℤˣ) (cross : Option I → Option J → ℤˣ)
    (distinct : Function.Injective a) (whole : PfaffianSigning (cutSupport L R a b) (cutWeights l r cross))
    (extensions : ∀ k : Fin 3, ∃ q : Equiv.Perm (Option J),
      q (b k) = none ∧ (∀ i j, q j = some i → R i j)) :
    ∃ root : Option I → ℤˣ, PfaffianSigning (leftSupport L a) (leftWeights l root) := by
  classical
  obtain ⟨common, coherent⟩ := whole
  choose q uses supported using extensions
  let contribution (k : Fin 3) := signedTerm (rightWeights r (fun _ => 1)) (q k) * cross (a k) (b k)
  let root := Function.extend a contribution (fun _ => 1)
  refine ⟨root, common, fun p matched => ?_⟩
  obtain ⟨k, hk⟩ := matched none
  have valid := splice_supported (L := L) (R := R) (a := a) (b := b) (p := p) (q := q k)
    (fun j => matched (some j)) (supported k) hk.symm (uses k)
  have global := coherent (splice p (q k)) valid
  rw [splice_signedTerm l r cross p (q k) (b k) (uses k), ← hk] at global
  have atPort : root (a k) = contribution k := distinct.extend_apply contribution (fun _ => 1) k
  rw [leftTerm_root, ← hk, atPort]
  simpa [contribution, mul_assoc] using global

/-- If the left closure has a Pfaffian signing with positive root edges,
the right closure can take its root weights directly from the three cut
edges. This preserves the number of negative signs when all inherited edges
on the left are positive. -/
theorem right_closure_inherits_cut_weights
    {L : Option I → I → Prop} {R : J → Option J → Prop} {a : Fin 3 → Option I} {b : Fin 3 → Option J}
    (l : Option I → I → ℤˣ) (r : J → Option J → ℤˣ) (cross : Option I → Option J → ℤˣ)
    (distinct : Function.Injective b) (whole : PfaffianSigning (cutSupport L R a b) (cutWeights l r cross))
    (left : PfaffianSigning (leftSupport L a) (leftWeights l (fun _ => 1)))
    (extensions : ∀ k : Fin 3, ∃ p : Equiv.Perm (Option I), p none = a k ∧ ∀ j, leftSupport L a (p j) j) :
    PfaffianSigning (rightSupport R b)
      (rightWeights r (Function.extend b (fun k => cross (a k) (b k)) (fun _ => 1))) := by
  classical
  obtain ⟨common, wholeCoherent⟩ := whole
  obtain ⟨leftCommon, leftCoherent⟩ := left
  refine ⟨leftCommon⁻¹ * common, fun q matching => ?_⟩
  obtain ⟨k, hk⟩ := (show ∃ k, b k = q.symm none from by simpa [rightSupport] using matching (q.symm none))
  have rightRoot : q (b k) = none := by rw [hk, Equiv.apply_symm_apply]
  obtain ⟨p, hp, validLeft⟩ := extensions k
  have validRight (i : J) (j : Option J) (eq : q j = some i) : R i j := by
    simpa [eq, rightSupport] using matching j
  have valid := splice_supported (a := a) (b := b) (p := p) (q := q)
    (fun j => validLeft (some j)) validRight hp rightRoot
  have global := wholeCoherent (splice p q) valid
  rw [splice_signedTerm l r cross p q (b k) rightRoot, leftCoherent p validLeft, hp, mul_assoc] at global
  rw [rightTerm_root, ← hk, distinct.extend_apply]
  exact eq_inv_mul_of_mul_eq global

/-- Flipping all signs incident with a root multiplies every signed term
by the same factor. -/
theorem scale_left_root {L : Option I → I → Prop} {a : Fin 3 → Option I}
    {l : Option I → I → ℤˣ} {root : Option I → ℤˣ} (factor : ℤˣ)
    (signed : PfaffianSigning (leftSupport L a) (leftWeights l root)) :
    PfaffianSigning (leftSupport L a) (leftWeights l (fun x => factor * root x)) := by
  obtain ⟨common, coherent⟩ := signed
  refine ⟨factor * common, fun p matched => ?_⟩
  calc
    _ = factor * signedTerm (leftWeights l root) p := by
      rw [leftTerm_root l (fun x => factor * root x) p, leftTerm_root l root p]
      ac_rfl
    _ = _ := congrArg (fun x => factor * x) (coherent p matched)

theorem normalize_three_root_signs (sign : Fin 3 → ℤˣ) :
    ∃ factor : ℤˣ, (univ.filter fun k => factor * sign k = -1).card ≤ 1 := by
  classical
  by_cases few : (univ.filter fun k => sign k = -1).card ≤ 1
  · exact ⟨1, by simpa using few⟩
  · refine ⟨-1, ?_⟩
    have switched (k : Fin 3) : (-1 : ℤˣ) * sign k = -1 ↔ sign k ≠ -1 := by
      rcases Int.units_eq_one_or (sign k) with h | h <;> simp [h]
    have complement : (univ.filter fun k => (-1 : ℤˣ) * sign k = -1) =
        univ.filter (fun k => ¬ sign k = -1) := by
      ext k
      simp only [mem_filter, mem_univ, true_and]
      exact switched k
    rw [complement]
    have total := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3))) (fun k => sign k = -1)
    simp only [card_univ, Fintype.card_fin] at total
    omega

/-- Every root edge of a cubic closure can be prescribed in a perfect matching. -/
theorem left_root_matching {L : Option I → I → Prop} {a : Fin 3 → Option I}
    [DecidableRel (leftSupport L a)]
    (rows : ∀ i, (univ.filter (leftSupport L a i)).card = 3)
    (cols : ∀ j, (univ.filter fun i => leftSupport L a i j).card = 3) (k : Fin 3) :
    ∃ p : Equiv.Perm (Option I), p none = a k ∧ ∀ j, leftSupport L a (p j) j :=
  Erdos151MarkerMatchings.cubic_matching_through_edge (leftSupport L a) (a k) none ⟨k, rfl⟩ rows cols

theorem right_root_matching {R : J → Option J → Prop} {b : Fin 3 → Option J}
    [DecidableRel (rightSupport R b)]
    (rows : ∀ i, (univ.filter (rightSupport R b i)).card = 3)
    (cols : ∀ j, (univ.filter fun i => rightSupport R b i j).card = 3) (k : Fin 3) :
    ∃ q : Equiv.Perm (Option J), q (b k) = none ∧ ∀ j, rightSupport R b (q j) j := by
  exact Erdos151MarkerMatchings.cubic_matching_through_edge
    (rightSupport R b) none (b k) ⟨k, rfl⟩ rows cols

/-- Exactly one supported edge has negative weight. -/
def HasSingleNegative {K : Type} (support : K → K → Prop) (weight : K → K → ℤˣ) : Prop :=
  ∃ i j, support i j ∧ weight i j = -1 ∧
    ∀ x y, support x y → weight x y = -1 → x = i ∧ y = j

private theorem left_positive_signing_of_no_single_negative
    {L : Option I → I → Prop} {a : Fin 3 → Option I} {l : Option I → I → ℤˣ}
    (oldPositive : ∀ i j, L i j → l i j = 1)
    (noSingle : ∀ root, PfaffianSigning (leftSupport L a) (leftWeights l root) →
      ¬ HasSingleNegative (leftSupport L a) (leftWeights l root))
    (canSign : ∃ root, PfaffianSigning (leftSupport L a) (leftWeights l root)) :
    PfaffianSigning (leftSupport L a) (leftWeights l (fun _ => 1)) := by
  classical
  obtain ⟨root, signed⟩ := canSign
  obtain ⟨factor, count⟩ := normalize_three_root_signs (fun k => root (a k))
  let normalized (x : Option I) := factor * root x
  have normalizedPfaffian := scale_left_root factor signed
  have positive (k : Fin 3) : normalized (a k) = 1 := by
    rcases Int.units_eq_one_or (normalized (a k)) with plus | minus
    · exact plus
    · exfalso
      apply noSingle normalized normalizedPfaffian
      refine ⟨a k, none, ⟨k, rfl⟩, minus, ?_⟩
      intro x y supported negative
      cases y with
      | some j =>
        have pos : l x j = 1 := oldPositive x j supported
        change l x j = -1 at negative
        simp [pos] at negative
      | none =>
        obtain ⟨k', chosen⟩ := supported
        have hk : k ∈ univ.filter (fun t => factor * root (a t) = -1) :=
          mem_filter.mpr ⟨mem_univ _, minus⟩
        have hk' : k' ∈ univ.filter (fun t => factor * root (a t) = -1) :=
          mem_filter.mpr ⟨mem_univ _, chosen.symm ▸ negative⟩
        have same : k' = k := card_le_one_iff.mp count hk' hk
        exact ⟨chosen.symm.trans (congrArg a same), rfl⟩
  obtain ⟨common, coherent⟩ := normalizedPfaffian
  refine ⟨common, fun p matched => ?_⟩
  obtain ⟨k, eq⟩ := matched none
  have same := coherent p matched
  have isOne : factor * root (a k) = 1 := positive k
  rwa [leftTerm_root, ← eq, isOne, mul_one] at same

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem right_single_negative_of_cut
    {L : Option I → I → Prop} {R : J → Option J → Prop}
    {a : Fin 3 → Option I} {b : Fin 3 → Option J}
    {l : Option I → I → ℤˣ} {r : J → Option J → ℤˣ} {cross : Option I → Option J → ℤˣ}
    (rightDistinct : Function.Injective b) (leftPositive : ∀ i j, L i j → l i j = 1)
    (single : HasSingleNegative (cutSupport L R a b) (cutWeights l r cross)) :
    HasSingleNegative (rightSupport R b)
      (rightWeights r (Function.extend b (fun k => cross (a k) (b k)) (fun _ => 1))) := by
  classical
  let root := Function.extend b (fun k => cross (a k) (b k)) (fun _ => 1)
  let portRow := Function.extend b a (fun _ => none)
  let rowImage (i j : Option J) : Option (I ⊕ J) :=
    (leftLabels I J) (match i with | none => .inl (portRow j) | some row => .inr row)
  let colImage (j : Option J) := (rightLabels I J) (.inr j)
  have image_supported (i j : Option J) (inside : rightSupport R b i j) :
      cutSupport L R a b (rowImage i j) (colImage j) ∧
        cutWeights l r cross (rowImage i j) (colImage j) = rightWeights r root i j := by
    cases i with
    | some i => simpa [rowImage, colImage, cutSupport, cutWeights, rightSupport, rightWeights] using inside
    | none =>
      obtain ⟨k, rfl⟩ := inside
      have rowAtPort : portRow (b k) = a k := rightDistinct.extend_apply a (fun _ => none) k
      have weightAtPort : root (b k) = cross (a k) (b k) :=
        rightDistinct.extend_apply (fun t => cross (a t) (b t)) (fun _ => 1) k
      simp [rowImage, colImage, cutSupport, cutWeights, rightWeights, rowAtPort, weightAtPort]
      exact ⟨k, rfl, rfl⟩
  obtain ⟨i, j, edge, negative, unique⟩ := single
  have comes_from_right : ∃ x y : Option J,
      rightSupport R b x y ∧ rowImage x y = i ∧ colImage y = j := by
    obtain ⟨i', rfl⟩ := (leftLabels I J).surjective i
    obtain ⟨j', rfl⟩ := (rightLabels I J).surjective j
    cases i' with
    | inl i =>
      cases j' with
      | inl j =>
        have existsEdge : L i j := by simpa [cutSupport] using edge
        have positive := leftPositive i j existsEdge
        simp [cutWeights, positive] at negative
      | inr j =>
        obtain ⟨k, hi, hj⟩ : ∃ k, a k = i ∧ b k = j := by simpa [cutSupport] using edge
        have rowAtPort : portRow (b k) = a k := rightDistinct.extend_apply a (fun _ => none) k
        refine ⟨none, b k, ⟨k, rfl⟩, ?_, ?_⟩
        · simp [rowImage, rowAtPort, hi]
        · simp [colImage, hj]
    | inr i =>
      cases j' with
      | inl j => simp [cutSupport] at edge
      | inr j =>
        have supported : R i j := by simpa [cutSupport] using edge
        exact ⟨some i, j, supported, rfl, rfl⟩
  obtain ⟨x, y, rightEdge, rowEq, colEq⟩ := comes_from_right
  refine ⟨x, y, rightEdge, ?_, ?_⟩
  · rw [← (image_supported x y rightEdge).2, rowEq, colEq, negative]
  · intro x' y' rightEdge' negative'
    have image := image_supported x' y' rightEdge'
    obtain ⟨iEq, jEq⟩ := unique _ _ image.1 (image.2.trans negative')
    have sameCol : y' = y := Sum.inr_injective ((rightLabels I J).injective (jEq.trans colEq.symm))
    subst y'
    have sameRow := (leftLabels I J).injective (iEq.trans rowEq.symm)
    exact ⟨by cases x <;> cases x' <;> simp_all [rowImage], rfl⟩

/-- The induction step for ruling out a single negative edge. Orient the
two shores so the left internal edges are positive. The left closure can be
signed with no negative weights after normalization and the induction
hypothesis. The right closure would then retain the lone negative sign. -/
theorem no_single_negative_across_threeCut
    {L : Option I → I → Prop} {R : J → Option J → Prop} {a : Fin 3 → Option I} {b : Fin 3 → Option J}
    (l : Option I → I → ℤˣ) (r : J → Option J → ℤˣ) (cross : Option I → Option J → ℤˣ)
    (leftDistinct : Function.Injective a) (rightDistinct : Function.Injective b)
    (leftPositive : ∀ i j, L i j → l i j = 1)
    (leftNoSingle : ∀ root, PfaffianSigning (leftSupport L a) (leftWeights l root) →
      ¬ HasSingleNegative (leftSupport L a) (leftWeights l root))
    (rightNoSingle : ∀ root, PfaffianSigning (rightSupport R b) (rightWeights r root) →
      ¬ HasSingleNegative (rightSupport R b) (rightWeights r root))
    (leftExtensions : ∀ k : Fin 3, ∃ p : Equiv.Perm (Option I),
      p none = a k ∧ (∀ j, leftSupport L a (p j) j))
    (rightExtensions : ∀ k : Fin 3, ∃ q : Equiv.Perm (Option J),
      q (b k) = none ∧ (∀ i j, q j = some i → R i j))
    (whole : PfaffianSigning (cutSupport L R a b) (cutWeights l r cross)) :
    ¬ HasSingleNegative (cutSupport L R a b) (cutWeights l r cross) := by
  classical
  intro single
  have leftSigned := left_closure_has_pfaffian_signing l r cross leftDistinct whole rightExtensions
  have left := left_positive_signing_of_no_single_negative leftPositive leftNoSingle leftSigned
  have right := right_closure_inherits_cut_weights l r cross rightDistinct whole left leftExtensions
  exact rightNoSingle _ right (right_single_negative_of_cut rightDistinct leftPositive single)

theorem pfaffian_transpose_relabel {U W : Type}
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {s : U → U → Prop} {t : W → W → Prop} {w : U → U → ℤˣ} {z : W → W → ℤˣ}
    (e : U ≃ W) (support : ∀ i j, t (e j) (e i) ↔ s i j)
    (weights : ∀ i j, z (e j) (e i) = w i j) (signed : PfaffianSigning s w) : PfaffianSigning t z := by
  obtain ⟨common, coherent⟩ := signed
  refine ⟨common, fun q matched => ?_⟩
  let p := (e.symm.permCongr q).symm
  have inverse (j : U) : q (e (p j)) = e j := by
    have replay : (e.symm.permCongr q) (p j) = j := (e.symm.permCongr q).apply_symm_apply j
    simpa only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using congrArg e replay
  have supported (j : U) : s (p j) j := by
    apply (support _ _).mp
    simpa only [inverse j] using matched (e (p j))
  have sign : Equiv.Perm.sign p = Equiv.Perm.sign q := by simp [p]
  have term : signedTerm z q = signedTerm w p := by
    unfold signedTerm
    rw [sign, ← (p.trans e).prod_comp (fun j => z (q j) j)]
    simp only [Equiv.trans_apply, inverse, weights]
  exact term.trans (coherent p supported)

private theorem singleNegative_transpose_relabel {U W : Type}
    {s : U → U → Prop} {t : W → W → Prop} {w : U → U → ℤˣ} {z : W → W → ℤˣ}
    (e : U ≃ W) (support : ∀ i j, t (e j) (e i) ↔ s i j)
    (weights : ∀ i j, z (e j) (e i) = w i j) (single : HasSingleNegative s w) : HasSingleNegative t z := by
  obtain ⟨i, j, edge, neg, unique⟩ := single
  refine ⟨e j, e i, (support i j).mpr edge, (weights i j).trans neg, ?_⟩
  intro x y edge' neg'
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨hy, hx⟩ := unique y x ((support y x).mp edge') ((weights y x).symm.trans neg')
  exact ⟨congrArg e hx, congrArg e hy⟩

/-- The induction step with either orientation of the bipartition. A lone
negative edge leaves the inherited weights on at least one shore positive. -/
theorem no_single_negative_of_threeCut
    {L : Option I → I → Prop} {R : J → Option J → Prop} {a : Fin 3 → Option I} {b : Fin 3 → Option J}
    (l : Option I → I → ℤˣ) (r : J → Option J → ℤˣ) (cross : Option I → Option J → ℤˣ)
    (leftDistinct : Function.Injective a) (rightDistinct : Function.Injective b)
    (leftNoSingle : ∀ root, PfaffianSigning (leftSupport L a) (leftWeights l root) →
      ¬ HasSingleNegative (leftSupport L a) (leftWeights l root))
    (rightNoSingle : ∀ root, PfaffianSigning (rightSupport R b) (rightWeights r root) →
      ¬ HasSingleNegative (rightSupport R b) (rightWeights r root))
    (leftExtensions : ∀ k : Fin 3, ∃ p : Equiv.Perm (Option I),
      p none = a k ∧ (∀ j, leftSupport L a (p j) j))
    (rightExtensions : ∀ k : Fin 3, ∃ q : Equiv.Perm (Option J),
      q (b k) = none ∧ (∀ j, rightSupport R b (q j) j))
    (whole : PfaffianSigning (cutSupport L R a b) (cutWeights l r cross)) :
    ¬ HasSingleNegative (cutSupport L R a b) (cutWeights l r cross) := by
  classical
  intro single
  by_cases leftPositive : ∀ i j, L i j → l i j = 1
  · apply no_single_negative_across_threeCut l r cross leftDistinct rightDistinct leftPositive
      leftNoSingle rightNoSingle leftExtensions ?_ whole single
    intro k
    obtain ⟨q, root, supported⟩ := rightExtensions k
    exact ⟨q, root, fun i j h => by simpa [rightSupport, h] using supported j⟩
  · push Not at leftPositive
    obtain ⟨x, y, leftEdge, notPos⟩ := leftPositive
    have leftNeg : l x y = -1 := (Int.units_eq_one_or (l x y)).resolve_left notPos
    obtain ⟨i₀, j₀, supported₀, negative₀, unique⟩ := single
    have leftKey := unique (leftLabels I J (.inl x)) (rightLabels I J (.inl y))
      (by simpa [cutSupport] using leftEdge) (by simpa [cutWeights] using leftNeg)
    have rightPositive (i : J) (j : Option J) (edge : R i j) : r i j = 1 := by
      rcases Int.units_eq_one_or (r i j) with plus | minus
      · exact plus
      · have rightKey := unique (leftLabels I J (.inr i)) (rightLabels I J (.inr j))
          (by simpa [cutSupport] using edge) (by simpa [cutWeights] using minus)
        exact (Sum.inr_ne_inl ((leftLabels I J).injective (rightKey.1.trans leftKey.1.symm))).elim
    let revL (i : Option J) (j : J) := R j i
    let revR (i : I) (j : Option I) := L j i
    let revl (i : Option J) (j : J) := r j i
    let revr (i : I) (j : Option I) := l j i
    let revCross (i : Option J) (j : Option I) := cross j i
    let e : Option (I ⊕ J) ≃ Option (J ⊕ I) := Equiv.optionCongr (Equiv.sumComm I J)
    have swapRow (v : Option I ⊕ J) : e (leftLabels I J v) = rightLabels J I v.swap := by
      rcases v with (_|_) | _ <;> rfl
    have swapCol (v : I ⊕ Option J) : e (rightLabels I J v) = leftLabels J I v.swap := by
      rcases v with _ | (_|_) <;> rfl
    have support (i j : Option (I ⊕ J)) :
        cutSupport revL revR b a (e j) (e i) ↔ cutSupport L R a b i j := by
      obtain ⟨i, rfl⟩ := (leftLabels I J).surjective i
      obtain ⟨j, rfl⟩ := (rightLabels I J).surjective j
      rw [swapRow, swapCol]
      cases i <;> cases j <;> simp [cutSupport, revL, revR, and_comm]
    have weights (i j : Option (I ⊕ J)) :
        cutWeights revl revr revCross (e j) (e i) = cutWeights l r cross i j := by
      obtain ⟨i, rfl⟩ := (leftLabels I J).surjective i
      obtain ⟨j, rfl⟩ := (rightLabels I J).surjective j
      rw [swapRow, swapCol]
      cases i <;> cases j <;> simp [cutWeights, revl, revr, revCross]
    have leftNoRev (root : Option J → ℤˣ) (pf : PfaffianSigning (leftSupport revL b) (leftWeights revl root)) :
        ¬ HasSingleNegative (leftSupport revL b) (leftWeights revl root) := by
      intro neg
      have hs (i j : Option J) : rightSupport R b j i ↔ leftSupport revL b i j := by cases j <;> rfl
      have hw (i j : Option J) : rightWeights r root j i = leftWeights revl root i j := by cases j <;> rfl
      exact rightNoSingle root (pfaffian_transpose_relabel (Equiv.refl _) hs hw pf)
        (singleNegative_transpose_relabel (Equiv.refl _) hs hw neg)
    have rightNoRev (root : Option I → ℤˣ) (pf : PfaffianSigning (rightSupport revR a) (rightWeights revr root)) :
        ¬ HasSingleNegative (rightSupport revR a) (rightWeights revr root) := by
      intro neg
      have hs (i j : Option I) : leftSupport L a j i ↔ rightSupport revR a i j := by cases i <;> rfl
      have hw (i j : Option I) : leftWeights l root j i = rightWeights revr root i j := by cases i <;> rfl
      exact leftNoSingle root (pfaffian_transpose_relabel (Equiv.refl _) hs hw pf)
        (singleNegative_transpose_relabel (Equiv.refl _) hs hw neg)
    have leftExtRev (k : Fin 3) : ∃ p : Equiv.Perm (Option J), p none = b k ∧ ∀ j, leftSupport revL b (p j) j := by
      obtain ⟨q, root, matched⟩ := rightExtensions k
      refine ⟨q.symm, q.symm_apply_eq.mpr root.symm, fun j => ?_⟩
      have edges := matched (q.symm j)
      rw [Equiv.apply_symm_apply] at edges
      cases j <;> exact edges
    have rightExtRev (k : Fin 3) : ∃ q : Equiv.Perm (Option I), q (a k) = none ∧
        ∀ i j, q j = some i → revR i j := by
      obtain ⟨p, root, matched⟩ := leftExtensions k
      refine ⟨p.symm, p.symm_apply_eq.mpr root.symm, fun i j eq => ?_⟩
      have eq' := p.symm_apply_eq.mp eq
      have edge := matched (some i)
      rw [← eq'] at edge
      exact edge
    exact no_single_negative_across_threeCut revl revr revCross rightDistinct leftDistinct
      (fun i j edge => rightPositive j i edge)
      leftNoRev rightNoRev leftExtRev rightExtRev (pfaffian_transpose_relabel e support weights whole)
      (singleNegative_transpose_relabel e support weights ⟨i₀, j₀, supported₀, negative₀, unique⟩)

/-- In the same induction, a positive signing on the whole graph gives
positive signings on both closures. It suffices to exclude one negative
edge on the left closure, and the right root signs then come from the cut. -/
theorem positive_closures_of_positive_threeCut
    {L : Option I → I → Prop} {R : J → Option J → Prop} {a : Fin 3 → Option I} {b : Fin 3 → Option J}
    (leftDistinct : Function.Injective a) (rightDistinct : Function.Injective b)
    (leftNoSingle : ∀ root, PfaffianSigning (leftSupport L a) (leftWeights (fun _ _ => 1) root) →
      ¬ HasSingleNegative (leftSupport L a) (leftWeights (fun _ _ => 1) root))
    (leftExtensions : ∀ k : Fin 3, ∃ p : Equiv.Perm (Option I),
      p none = a k ∧ (∀ j, leftSupport L a (p j) j))
    (rightExtensions : ∀ k : Fin 3, ∃ q : Equiv.Perm (Option J),
      q (b k) = none ∧ (∀ i j, q j = some i → R i j))
    (whole : PfaffianSigning (cutSupport L R a b) (fun _ _ => 1)) :
    PfaffianSigning (leftSupport L a) (fun _ _ => 1) ∧ PfaffianSigning (rightSupport R b) (fun _ _ => 1) := by
  classical
  have cutPositive : (cutWeights (fun _ _ => (1 : ℤˣ)) (fun _ _ => 1) (fun _ _ => 1) :
      Option (I ⊕ J) → Option (I ⊕ J) → ℤˣ) = fun _ _ => 1 := by
    funext i j
    unfold cutWeights
    split <;> rfl
  have wholeCut : PfaffianSigning (cutSupport L R a b)
      (cutWeights (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)) := cutPositive.symm ▸ whole
  have leftSigned := left_closure_has_pfaffian_signing (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
    leftDistinct wholeCut rightExtensions
  have left := left_positive_signing_of_no_single_negative (fun _ _ _ => rfl) leftNoSingle leftSigned
  have right := right_closure_inherits_cut_weights (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
    rightDistinct wholeCut left leftExtensions
  have leftWeightsPositive : (leftWeights (fun _ _ => (1 : ℤˣ)) (fun _ => 1) :
      Option I → Option I → ℤˣ) = fun _ _ => 1 := by
    funext i j
    cases j <;> rfl
  have rightWeightsPositive : (rightWeights (fun _ _ => (1 : ℤˣ))
      (Function.extend b (fun _ => 1) (fun _ => 1)) : Option J → Option J → ℤˣ) = fun _ _ => 1 := by
    funext i j
    cases i
    · simp [rightWeights, Function.extend]
    · rfl
  exact ⟨leftWeightsPositive ▸ left, rightWeightsPositive ▸ right⟩
end Erdos151ThreeCutSigns

end

section

-- Erdos151ThreeCuts

open Finset
open SimpleGraph
open Erdos151BipartiteCuts hiding degreeSum
open Erdos151CutSelection
open scoped SimpleGraph
namespace Erdos151ThreeCuts
variable {V : Type} [Fintype V] [DecidableEq V]

/-- In a cubic bipartite three-edge cut, the boundary incidences on either
shore all lie in its larger bipartition class. -/
theorem threeCut_larger_part {G : SimpleGraph V} [DecidableRel G.Adj]
    {left right side : Finset V} (partition : G.IsBipartiteWith left right)
    (cubic : ∀ x, G.degree x = 3) (size : (boundary G side).card = 3) :
    ((left ∩ side).card = (right ∩ side).card + 1 ∧
      ∀ x ∈ side, ∀ y ∉ side, G.Adj x y → x ∈ left ∧ y ∈ right) ∨
    ((right ∩ side).card = (left ∩ side).card + 1 ∧
      ∀ x ∈ side, ∀ y ∉ side, G.Adj x y → x ∈ right ∧ y ∈ left) := by
  rw [boundary_eq_union partition side,
    card_union_of_disjoint (crossingEdges_disjoint partition side), card_crossingEdges, card_crossingEdges] at size
  have balance := cutBalance partition cubic side
  have choices : ((left ∩ side).card = (right ∩ side).card + 1 ∧ crossingCount G right left side = 0) ∨
      ((right ∩ side).card = (left ∩ side).card + 1 ∧ crossingCount G left right side = 0) := by omega
  rcases choices with ⟨larger, noCrossing⟩ | ⟨larger, noCrossing⟩
  · refine Or.inl ⟨larger, fun x hx y hy edge => ?_⟩
    rcases partition.mem_of_adj edge with first | ⟨wrongX, wrongY⟩
    · exact first
    · have forbidden : s(x, y) ∈ crossingEdges G right left side :=
        mem_crossingEdges.mpr ⟨x, wrongX, y, wrongY, hx, hy, edge, rfl⟩
      have empty := card_eq_zero.mp ((card_crossingEdges right left side).trans noCrossing)
      simp [empty] at forbidden
  · refine Or.inr ⟨larger, fun x hx y hy edge => ?_⟩
    rcases partition.mem_of_adj edge with ⟨wrongX, wrongY⟩ | second
    · have forbidden : s(x, y) ∈ crossingEdges G left right side :=
        mem_crossingEdges.mpr ⟨x, wrongX, y, wrongY, hx, hy, edge, rfl⟩
      have empty := card_eq_zero.mp ((card_crossingEdges left right side).trans noCrossing)
      simp [empty] at forbidden
    · exact second

/-- A vertex of a nonsingleton shore is incident to at most one edge of a
three-edge cut. Applying this to the complement gives the other shore. -/
theorem threeCut_at_most_one_incidence {G : SimpleGraph V} [DecidableRel G.Adj]
    (three : G.IsEdgeConnected 3) (cubic : ∀ x, G.degree x = 3)
    {side : Finset V} (size : (boundary G side).card = 3) (nonsingleton : 1 < side.card)
    {x : V} (hx : x ∈ side) : (G.neighborFinset x \ side).card ≤ 1 := by
  let outside := (G.neighborFinset x \ side).image (fun w => s(x, w))
  let inside := (G.neighborFinset x ∩ side).image (fun w => s(x, w))
  have outSubset : outside ⊆ boundary G side := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    obtain ⟨neighbor, notInside⟩ := mem_sdiff.mp hy
    exact mem_boundary.mpr ⟨x, hx, y, notInside, (G.mem_neighborFinset x y).mp neighbor, rfl⟩
  have replaced : boundary G (side.erase x) ⊆ (boundary G side \ outside) ∪ inside := by
    intro e he
    obtain ⟨u, hu, v, hv, edge, rfl⟩ := mem_boundary.mp he
    obtain ⟨notX, uIn⟩ := mem_erase.mp hu
    by_cases vIn : v ∈ side
    · have isX : v = x := by
        by_contra different
        exact hv (mem_erase.mpr ⟨different, vIn⟩)
      subst v
      exact mem_union_right _ (mem_image.mpr ⟨u,
        mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr edge.symm, uIn⟩, Sym2.eq_swap⟩)
    · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_boundary.mpr ⟨u, uIn, v, vIn, edge, rfl⟩, ?_⟩)
      intro h
      obtain ⟨_, _, same⟩ := mem_image.mp h
      rcases Sym2.eq_iff.mp same with ⟨xu, _⟩ | ⟨xv, _⟩
      · exact notX xu.symm
      · exact vIn (xv ▸ hx)
  have countOutside : outside.card = (G.neighborFinset x \ side).card := by
    apply card_image_of_injOn
    intro y _ z _ same
    rcases Sym2.eq_iff.mp same with ⟨_, yz⟩ | ⟨xz, yx⟩
    · exact yz
    · exact yx.trans xz
  have countInside : inside.card ≤ (G.neighborFinset x ∩ side).card := card_image_le
  have neighborCount := card_inter_add_card_sdiff (G.neighborFinset x) side
  rw [card_neighborFinset_eq_degree, cubic x] at neighborCount
  have upper := (card_le_card replaced).trans (card_union_le _ _)
  rw [card_sdiff_of_subset outSubset, size, countOutside] at upper
  have remaining : (side.erase x).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hx]
    omega
  have lower := (isEdgeConnected_iff_boundary 3).mp three (side.erase x) remaining ⟨x, notMem_erase _ _⟩
  omega

/-- Replace the opposite shore by one root, keeping the old edges on the
chosen shore and putting a root edge at each of its boundary vertices. -/
def rootClosure (G : SimpleGraph V) (side : Finset V) : SimpleGraph (Option (side : Set V)) where
  Adj
    | some x, some y => G.Adj x.val y.val
    | some x, none => ∃ y ∉ side, G.Adj x.val y
    | none, some y => ∃ x ∉ side, G.Adj y.val x
    | none, none => False
  symm := ⟨by
    intro x y edge
    cases x <;> cases y
    · exact edge
    · exact edge
    · exact edge
    · exact G.adj_symm edge⟩
  loopless := ⟨by
    intro x
    cases x
    · exact id
    · exact G.irrefl⟩

instance {G : SimpleGraph V} [DecidableRel G.Adj] (side : Finset V) :
    DecidableRel (rootClosure G side).Adj := fun x y => by
  cases x <;> cases y <;> simp only [rootClosure] <;> infer_instance

private def projectToRoot (side : Finset V) (x : V) : Option (side : Set V) :=
  if h : x ∈ side then some ⟨x, h⟩ else none

omit [Fintype V] in
private theorem project_adj {G : SimpleGraph V} {side : Finset V} {x y : V}
    (inSide : x ∈ side) (edge : G.Adj x y) :
    (rootClosure G side).Adj (projectToRoot side x) (projectToRoot side y) := by
  by_cases yInside : y ∈ side
  · simpa only [projectToRoot, dif_pos inSide, dif_pos yInside, rootClosure] using edge
  · simp only [projectToRoot, dif_pos inSide, dif_neg yInside, rootClosure]
    exact ⟨y, yInside, edge⟩

/-- A cut on a root closure can be read on the shore avoiding the root. Its
preimage in the original graph has at most as many boundary edges, because
each old vertex has at most one edge to the opposite shore. -/
theorem rootClosure_threeEdgeConnected {G : SimpleGraph V} [DecidableRel G.Adj]
    {side : Finset V} (three : G.IsEdgeConnected 3) (cubic : ∀ w, G.degree w = 3)
    (size : (boundary G side).card = 3) (nonsingleton : 1 < side.card) :
    (rootClosure G side).IsEdgeConnected 3 := by
  apply (isEdgeConnected_iff_boundary 3).mpr
  have noRoot (part : Finset (Option (side : Set V))) (nonempty : part.Nonempty) (rootOut : none ∉ part) :
      3 ≤ (boundary (rootClosure G side) part).card := by
    let preimage : Finset V := univ.filter fun x => projectToRoot side x ∈ part
    have preimageAvail : preimage.Nonempty := by
      obtain ⟨z, hz⟩ := nonempty
      cases z with
      | none => exact (rootOut hz).elim
      | some z =>
        exact ⟨z.val, mem_filter.mpr ⟨mem_univ _, by simpa [projectToRoot] using hz⟩⟩
    have inSide {x : V} (hx : x ∈ preimage) : x ∈ side := by
      by_contra out
      exact rootOut (by simpa [projectToRoot, out] using (mem_filter.mp hx).2)
    have outsideSide : ∃ y, y ∉ side := by
      obtain ⟨e, he⟩ := card_pos.mp (show 0 < (boundary G side).card by omega)
      obtain ⟨_, _, y, hy, _, _⟩ := mem_boundary.mp he
      exact ⟨y, hy⟩
    obtain ⟨outside, outsideNotMem⟩ := outsideSide
    have lower := (isEdgeConnected_iff_boundary 3).mp three preimage preimageAvail
      ⟨outside, fun hin => outsideNotMem (inSide hin)⟩
    apply lower.trans
    apply card_le_card_of_injOn (Sym2.map (projectToRoot side))
    · intro e he
      obtain ⟨x, hx, y, hy, edge, rfl⟩ := mem_boundary.mp (show e ∈ boundary G preimage from he)
      exact mem_boundary.mpr ⟨projectToRoot side x, (mem_filter.mp hx).2,
        projectToRoot side y, fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩), project_adj (inSide hx) edge, rfl⟩
    · intro e he e' he' same
      obtain ⟨x, hx, y, hy, edge, rfl⟩ := mem_boundary.mp (show e ∈ boundary G preimage from he)
      obtain ⟨x', hx', y', hy', edge', rfl⟩ := mem_boundary.mp (show e' ∈ boundary G preimage from he')
      change s(projectToRoot side x, projectToRoot side y) = s(projectToRoot side x', projectToRoot side y') at same
      rcases Sym2.eq_iff.mp same with ⟨sameStart, sameEnd⟩ | ⟨swapped, _⟩
      · have sameX : x = x' := by
          have eq := Option.some.inj (by simpa only [projectToRoot, dif_pos (inSide hx), dif_pos (inSide hx')]
            using sameStart : some (⟨x, inSide hx⟩ : (side : Set V)) = some ⟨x', inSide hx'⟩)
          exact congrArg Subtype.val eq
        subst x'
        have sameY : y = y' := by
          by_cases yin : y ∈ side <;> by_cases yin' : y' ∈ side
          · have eq : (⟨y, yin⟩ : (side : Set V)) = ⟨y', yin'⟩ := by
              simpa [projectToRoot, yin, yin'] using sameEnd
            exact congrArg Subtype.val eq
          · simp [projectToRoot, yin, yin'] at sameEnd
          · simp [projectToRoot, yin, yin'] at sameEnd
          · have few := threeCut_at_most_one_incidence three cubic size nonsingleton (inSide hx)
            exact card_le_one_iff.mp few
              (mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr edge, yin⟩)
              (mem_sdiff.mpr ⟨(G.mem_neighborFinset x y').mpr edge', yin'⟩)
        rw [sameY]
      · exact (hy' (mem_filter.mpr ⟨mem_univ _, swapped ▸ (mem_filter.mp hx).2⟩)).elim
  intro part nonempty proper
  by_cases inside : none ∈ part
  · obtain ⟨outside, outsideNotMem⟩ := proper
    rw [← boundary_compl part]
    exact noRoot (univ \ part) ⟨outside, by simpa using outsideNotMem⟩ (by simpa using inside)
  · exact noRoot part nonempty inside

private theorem card_boundary_singleton {G : SimpleGraph V} [DecidableRel G.Adj] (x : V) :
    (boundary G {x}).card = G.degree x := by
  rw [boundary, card_crossingEdges, crossingCount, univ_inter, sum_singleton, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_singleton, G.mem_neighborFinset]
  exact and_iff_right_of_imp (fun edge => edge.ne.symm)

private theorem rootClosure_degree_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {side : Finset V} (cubic : ∀ x, G.degree x = 3) (size : (boundary G side).card = 3)
    (x : Option (side : Set V)) : (rootClosure G side).degree x ≤ 3 := by
  classical
  let H := rootClosure G side
  cases x with
  | some x =>
    have fits : H.neighborFinset (some x) ⊆ (G.neighborFinset x.val).image (projectToRoot side) := by
      intro y hy
      have edge := (H.mem_neighborFinset (some x) y).mp hy
      cases y with
      | none =>
        obtain ⟨z, hz, adj⟩ : ∃ z ∉ side, G.Adj x.val z := edge
        exact mem_image.mpr ⟨z, (G.mem_neighborFinset _ _).mpr adj, by simp [projectToRoot, hz]⟩
      | some y =>
        exact mem_image.mpr ⟨y.val, (G.mem_neighborFinset _ _).mpr edge, by simp [projectToRoot]⟩
    have bound := (card_le_card fits).trans card_image_le
    rwa [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, cubic] at bound
  | none =>
    let endpoint (e : Sym2 V) : Option (side : Set V) :=
      if h : e ∈ boundary G side then
        some ⟨(mem_boundary.mp h).choose, (mem_boundary.mp h).choose_spec.1⟩ else none
    have fits : H.neighborFinset none ⊆ (boundary G side).image endpoint := by
      intro y hy
      have edge := (H.mem_neighborFinset none y).mp hy
      cases y with
      | none => exact (show False from edge).elim
      | some y =>
        obtain ⟨z, hz, adj⟩ : ∃ z ∉ side, G.Adj y.val z := edge
        have cut : s(y.val, z) ∈ boundary G side := mem_boundary.mpr ⟨y.val, y.property, z, hz, adj, rfl⟩
        refine mem_image.mpr ⟨s(y.val, z), cut, ?_⟩
        unfold endpoint
        rw [dif_pos cut]
        congr 1
        apply Subtype.ext
        obtain ⟨other, _, _, eq⟩ := (mem_boundary.mp cut).choose_spec.2
        rcases Sym2.eq_iff.mp eq with ⟨same, _⟩ | ⟨wrong, _⟩
        · exact same
        · exact (hz (wrong ▸ (mem_boundary.mp cut).choose_spec.1)).elim
    have bound := (card_le_card fits).trans card_image_le
    rwa [card_neighborFinset_eq_degree, size] at bound

theorem rootClosure_cubic {G : SimpleGraph V} [DecidableRel G.Adj]
    {side : Finset V} (three : G.IsEdgeConnected 3) (cubic : ∀ w, G.degree w = 3)
    (size : (boundary G side).card = 3) (nonsingleton : 1 < side.card) :
    ∀ x, (rootClosure G side).degree x = 3 := by
  have threeClosed := rootClosure_threeEdgeConnected three cubic size nonsingleton
  intro x
  have other : ∃ w : Option (side : Set V), w ∉ ({x} : Finset _) := by
    cases x with
    | some x => exact ⟨none, by simp⟩
    | none =>
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < side.card by omega)
      exact ⟨some ⟨v, hv⟩, by simp⟩
  have lower := (isEdgeConnected_iff_boundary 3).mp threeClosed {x} (singleton_nonempty x) other
  rw [card_boundary_singleton] at lower
  exact le_antisymm (rootClosure_degree_le cubic size x) lower

omit [Fintype V] [DecidableEq V] in
/-- If all edges leaving the chosen shore start in the left part, the
new root belongs to the right part. -/
theorem rootClosure_bipartite {G : SimpleGraph V} {left right side : Finset V}
    (partition : G.IsBipartiteWith left right)
    (departures : ∀ x ∈ side, ∀ y ∉ side, G.Adj x y → x ∈ left) :
    (rootClosure G side).IsBipartiteWith (Option.some '' (Subtype.val ⁻¹' (left : Set V)))
      (insert none (Option.some '' (Subtype.val ⁻¹' (right : Set V)))) := by
  refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ h
    rcases Set.mem_insert_iff.mp h with impossible | ⟨y, hy, same⟩
    · cases impossible
    · exact Set.disjoint_left.mp partition.disjoint hx ((Option.some.inj same) ▸ hy)
  · intro x y edge
    cases x <;> cases y
    · exact (show False from edge).elim
    · rename_i y
      obtain ⟨z, hz, adj⟩ : ∃ z ∉ side, G.Adj y.val z := edge
      exact Or.inr ⟨Set.mem_insert _ _, Set.mem_image_of_mem _ (departures y.val y.property z hz adj)⟩
    · rename_i x
      obtain ⟨z, hz, adj⟩ : ∃ z ∉ side, G.Adj x.val z := edge
      exact Or.inl ⟨Set.mem_image_of_mem _ (departures x.val x.property z hz adj), Set.mem_insert _ _⟩
    · rcases partition.mem_of_adj edge with ⟨xl, yr⟩ | ⟨xr, yl⟩
      · exact Or.inl ⟨Set.mem_image_of_mem _ xl, Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ yr)⟩
      · exact Or.inr ⟨Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ xr), Set.mem_image_of_mem _ yl⟩

theorem rootClosure_order_lt (side : Finset V) (oppositeNonsingleton : 1 < (univ \ side).card) :
    Fintype.card (Option (side : Set V)) < Fintype.card V := by
  have split := card_inter_add_card_sdiff (univ : Finset V) side
  simp only [univ_inter, card_univ] at split
  change Fintype.card (Option ↥side) < Fintype.card V
  rw [Fintype.card_option, Fintype.card_coe]
  omega

omit [Fintype V] [DecidableEq V] in
/-- Deleting the new root leaves the part that sits in the original graph. -/
theorem rootClosure_delete_root_copy (G : SimpleGraph V) (side : Finset V) :
    ∃ copy : Copy ((rootClosure G side).induce {x | x ≠ none}) G,
      Set.range copy = (side : Set V) := by
  let xVal (x : ↑{w : Option (side : Set V) | w ≠ none}) : V :=
    ((x.val).get (Option.isSome_iff_ne_none.mpr x.property)).val
  have onSome (w : (side : Set V)) : xVal ⟨some w, by simp⟩ = w.val := rfl
  let copy : Copy ((rootClosure G side).induce {x | x ≠ none}) G := {
    toHom := ⟨xVal, by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ edge
      cases u with
      | none => exact (hu rfl).elim
      | some u =>
        cases v with
        | none => exact (hv rfl).elim
        | some v => exact edge⟩
    injective' := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ same
      cases u with
      | none => exact (hu rfl).elim
      | some u =>
        cases v with
        | none => exact (hv rfl).elim
        | some v => exact Subtype.ext (congrArg some (Subtype.ext same)) }
  refine ⟨copy, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨w, hw⟩, rfl⟩
    cases w with
    | none => exact (hw rfl).elim
    | some z => exact z.property
  · intro hx
    exact ⟨⟨some ⟨x, hx⟩, by simp⟩, onSome ⟨x, hx⟩⟩

/-- The three cut edges have matched labels on their two shores, with
distinct endpoints on each shore when both are nonsingletons. -/
theorem threeCut_label_edges {G : SimpleGraph V} [DecidableRel G.Adj]
    {side : Finset V} (three : G.IsEdgeConnected 3) (cubic : ∀ w, G.degree w = 3)
    (size : (boundary G side).card = 3) (leftNontrivial : 1 < side.card)
    (rightNontrivial : 1 < (univ \ side).card) :
    ∃ a b : Fin 3 → V, Function.Injective a ∧ Function.Injective b ∧
      (∀ k, a k ∈ side ∧ b k ∉ side ∧ G.Adj (a k) (b k)) ∧
      ∀ x ∈ side, ∀ y ∉ side, G.Adj x y ↔ ∃ k, x = a k ∧ y = b k := by
  let label : Fin 3 ≃ ↥(boundary G side) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, size])
  have named (k : Fin 3) := mem_boundary.mp (label k).property
  choose a aIn b bOut adjacent edgeEq using named
  have rightSize : (boundary G (univ \ side)).card = 3 := by rwa [boundary_compl]
  have aInjective : Function.Injective a := by
    intro i j same
    have few := threeCut_at_most_one_incidence three cubic size leftNontrivial (aIn i)
    have bSame : b i = b j := card_le_one_iff.mp few
      (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (adjacent i), bOut i⟩)
      (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (same.symm ▸ adjacent j), bOut j⟩)
    apply label.injective
    apply Subtype.ext
    rw [← edgeEq i, ← edgeEq j, same, bSame]
  have bInjective : Function.Injective b := by
    intro i j same
    have inside : b i ∈ univ \ side := by simpa using bOut i
    have few := threeCut_at_most_one_incidence three cubic rightSize rightNontrivial inside
    have aSame : a i = a j := card_le_one_iff.mp few
      (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (adjacent i).symm, by simpa using aIn i⟩)
      (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (same.symm ▸ (adjacent j).symm), by simpa using aIn j⟩)
    exact aInjective aSame
  refine ⟨a, b, aInjective, bInjective, fun k => ⟨aIn k, bOut k, adjacent k⟩, ?_⟩
  intro x hx y hy
  constructor
  · intro edge
    let e : ↥(boundary G side) := ⟨s(x, y), mem_boundary.mpr ⟨x, hx, y, hy, edge, rfl⟩⟩
    obtain ⟨k, found⟩ := label.surjective e
    have same : s(a k, b k) = s(x, y) := (edgeEq k).trans (congrArg Subtype.val found)
    rcases Sym2.eq_iff.mp same with ⟨first, second⟩ | ⟨wrong, _⟩
    · exact ⟨k, first.symm, second.symm⟩
    · exact (hy (wrong ▸ aIn k)).elim
  · rintro ⟨k, rfl, rfl⟩
    exact adjacent k

/-- Heawood vertex-sums on the two closures give one on the original graph. -/
theorem heawoodVertexSum_of_rootClosures {G : SimpleGraph V} (side : Finset V)
    (one : Erdos151HeawoodCycles.ContainsHeawoodVertexSum (rootClosure G side))
    (other : Erdos151HeawoodCycles.ContainsHeawoodVertexSum (rootClosure G (univ \ side))) :
    Erdos151HeawoodCycles.ContainsHeawoodVertexSum G := by
  obtain ⟨left, hl⟩ := rootClosure_delete_root_copy G side
  obtain ⟨right, hr⟩ := rootClosure_delete_root_copy G (univ \ side)
  have apart : Disjoint (Set.range left) (Set.range right) := by
    rw [hl, hr]
    exact Set.disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  exact .glue one other left right apart
end Erdos151ThreeCuts

end

section

-- Erdos151ThreeCutBridge

open Finset
open SimpleGraph
open Erdos151ThreeCuts hiding card_boundary_singleton projectToRoot project_adj rootClosure_degree_le
open Erdos151ThreeCutSigns hiding extendLeft extendRight leftTerm_root left_positive_signing_of_no_single_negative rightTerm_root right_single_negative_of_cut singleNegative_transpose_relabel splice_left splice_right
open Erdos151CutSelection
open Erdos151CutMatrix
open Erdos151ClassificationBridge
namespace Erdos151ThreeCutBridge

/-- The bipartite adjacency relation in a square indexing of the parts. -/
def support {V K : Type} (G : SimpleGraph V) (row col : K ↪ V) (i j : K) : Prop :=
  G.Adj (row i) (col j)

instance {V K : Type} {G : SimpleGraph V} [DecidableRel G.Adj] (row col : K ↪ V) :
    DecidableRel (support G row col) := fun i j => inferInstanceAs (Decidable (G.Adj (row i) (col j)))

def Claims {V K : Type} [Fintype K] [DecidableEq K] (G : SimpleGraph V) (row col : K ↪ V) : Prop :=
  (∀ weight, PfaffianSigning (support G row col) weight → ¬ HasSingleNegative (support G row col) weight) ∧
  (PfaffianSigning (support G row col) (fun _ _ => 1) → Erdos151HeawoodCycles.ContainsHeawoodVertexSum G)

def HasNontrivialThreeCut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ side : Finset V, (boundary G side).card = 3 ∧ 1 < side.card ∧ 1 < (univ \ side).card

/-- Both claims, on all graphs of the specified order. -/
def ClaimsAtOrder (n : ℕ) : Prop :=
  ∀ (V K : Type) [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (row col : K ↪ V),
    Fintype.card V = n → Nonempty V → G.IsBipartiteWith (Set.range row) (Set.range col) →
    (∀ x, G.degree x = 3) → G.IsEdgeConnected 3 → Claims G row col

/-- The two claims restricted to the case with no nontrivial three-edge cut. -/
def BaseCase : Prop :=
  ∀ (V K : Type) [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (row col : K ↪ V),
    Nonempty V → G.IsBipartiteWith (Set.range row) (Set.range col) →
    (∀ x, G.degree x = 3) → G.IsEdgeConnected 3 → ¬ HasNontrivialThreeCut G → Claims G row col

theorem pfaffian_reindex {K X : Type}
    [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    {s : K → K → Prop} {t : X → X → Prop} {w : K → K → ℤˣ} {z : X → X → ℤˣ}
    (rows cols : X ≃ K) (same : ∀ i j, t i j ↔ s (rows i) (cols j))
    (weights : ∀ i j, t i j → z i j = w (rows i) (cols j))
    (signed : PfaffianSigning s w) : PfaffianSigning t z := by
  obtain ⟨common, all⟩ := signed
  let factor := Equiv.Perm.sign (cols.symm.trans rows)
  refine ⟨common * factor⁻¹, fun q matched => ?_⟩
  let p := cols.symm.trans (q.trans rows)
  have pSupported (j : K) : s (p j) j := by
    simpa [p] using (same (q (cols.symm j)) (cols.symm j)).mp (matched (cols.symm j))
  have terms : signedTerm w p = signedTerm z q * factor := by
    unfold signedTerm
    rw [← cols.prod_comp (fun j => w (p j) j)]
    simp only [p, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.Perm.sign_trans_trans, ← weights _ _ (matched _), factor]
    ac_rfl
  have scaled := congrArg (fun u : ℤˣ => u * factor⁻¹) ((all p pSupported).symm.trans terms)
  simpa [mul_assoc] using scaled.symm

private theorem single_negative_reindex {K X : Type}
    {s : K → K → Prop} {t : X → X → Prop} {w : K → K → ℤˣ} {z : X → X → ℤˣ}
    (rows cols : X ≃ K) (same : ∀ i j, t i j ↔ s (rows i) (cols j))
    (weights : ∀ i j, t i j → z i j = w (rows i) (cols j))
    (single : HasSingleNegative s w) : HasSingleNegative t z := by
  obtain ⟨i, j, edge, negative, unique⟩ := single
  have edge' : t (rows.symm i) (cols.symm j) := (same _ _).mpr (by simpa using edge)
  refine ⟨rows.symm i, cols.symm j, edge', ?_, ?_⟩
  · simpa using (weights _ _ edge').trans (by simpa using negative)
  · intro x y edgeX negativeX
    obtain ⟨hx, hy⟩ := unique (rows x) (cols y) ((same _ _).mp edgeX)
      ((weights _ _ edgeX).symm.trans negativeX)
    exact ⟨rows.eq_symm_apply.mpr hx, cols.eq_symm_apply.mpr hy⟩

theorem range_map_univ {K V : Type} [Fintype K] (e : K ↪ V) :
    Set.range e = (univ.map e : Finset V) := by
  ext v
  simp

theorem support_degrees {V K : Type} [Fintype V] [Fintype K]
    {G : SimpleGraph V} [DecidableRel G.Adj] {row col : K ↪ V}
    (partition : G.IsBipartiteWith (Set.range row) (Set.range col)) (cubic : ∀ x, G.degree x = 3) :
    (∀ i, (univ.filter (support G row col i)).card = 3) ∧
    (∀ j, (univ.filter fun i => support G row col i j).card = 3) := by
  constructor
  · intro i
    have count := count_at_part (G := G) (enumerateImage col) (x := row i) (by
      intro y edge
      change y ∈ ((univ.map col : Finset V) : Set V)
      rw [← range_map_univ col]
      rcases partition.mem_of_adj edge with ⟨_, hy⟩ | ⟨wrong, _⟩
      · exact hy
      · exact (Set.disjoint_left.mp partition.disjoint ⟨i, rfl⟩ wrong).elim)
    change (univ.filter (support G row col i)).card = G.degree (row i) at count
    rw [count, cubic]
  · intro j
    have count := count_at_part (G := G) (enumerateImage row) (x := col j) (by
      intro y edge
      change y ∈ ((univ.map row : Finset V) : Set V)
      rw [← range_map_univ row]
      rcases partition.mem_of_adj edge with ⟨wrong, _⟩ | ⟨_, hy⟩
      · exact (Set.disjoint_left.mp partition.disjoint wrong ⟨j, rfl⟩).elim
      · exact hy)
    have filters : (univ.filter fun i => support G row col i j) =
        univ.filter (fun i => G.Adj (col j) ((enumerateImage row) i).val) := by
      ext i
      rw [mem_filter, mem_filter]
      exact and_congr_right (fun _ => G.adj_comm (row i) (col j))
    rw [filters, count, cubic]

private def includeInShore {V : Type} {part side : Finset V} (subset : part ⊆ side) :
    ↥part ↪ (side : Set V) where
  toFun x := ⟨x.val, subset x.property⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun w : (side : Set V) => w.val) h)

private theorem image_includeInShore {V K : Type} {part side : Finset V} {other : Set V}
    (subset : part ⊆ side) (index : K ≃ ↥part)
    (memPart : ∀ x : (side : Set V), x.val ∈ part ↔ x.val ∈ other) :
    Set.range (index.toEmbedding.trans (includeInShore subset)) = Subtype.val ⁻¹' other := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (memPart _).mp (index i).property
  · intro hx
    let u : ↥part := ⟨x.val, (memPart x).mpr hx⟩
    refine ⟨index.symm u, Subtype.ext ?_⟩
    exact congrArg (fun y : ↥part => y.val) (index.apply_symm_apply u)

private theorem range_some {K V : Type} (e : K ↪ V) :
    Set.range (e.trans Function.Embedding.some) = Option.some '' Set.range e := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

private theorem range_optionMap {K V : Type} (e : K ↪ V) :
    Set.range e.optionMap = insert none (Option.some '' Set.range e) := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Set.mem_insert _ _
    | some i => exact Set.mem_insert_of_mem _ ⟨e i, ⟨i, rfl⟩, rfl⟩
  · intro h
    rcases Set.mem_insert_iff.mp h with rfl | ⟨_, ⟨i, rfl⟩, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩

private theorem claims_of_forward_cut {V K : Type} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {G : SimpleGraph V} [DecidableRel G.Adj] {row col : K ↪ V}
    (smaller : ∀ n < Fintype.card V, ClaimsAtOrder n)
    (parts : G.IsBipartiteWith (Set.range row) (Set.range col))
    (cubic : ∀ v, G.degree v = 3) (three : G.IsEdgeConnected 3)
    (side : Finset V) (size : (boundary G side).card = 3)
    (leftProper : 1 < side.card) (rightProper : 1 < (univ \ side).card)
    (forward : ∀ x ∈ side, ∀ y ∉ side, G.Adj x y → x ∈ Set.range row ∧ y ∈ Set.range col) :
    Claims G row col := by
  classical
  let left := univ.map row
  let right := univ.map col
  let outside := (univ : Finset V) \ side
  have partition : G.IsBipartiteWith left right := by
    simpa only [range_map_univ] using parts
  have forward' (x : V) (hx : x ∈ side) (y : V) (hy : y ∉ side) (edge : G.Adj x y) :
      x ∈ left ∧ y ∈ right := by
    simpa only [range_map_univ, Finset.mem_coe] using forward x hx y hy edge
  obtain ⟨rawA, rawB, rawAInj, rawBInj, cutEdges, allCrosses⟩ :=
    threeCut_label_edges three cubic size leftProper rightProper
  have leftBalance : (left ∩ side).card = (right ∩ side).card + 1 := by
    rcases threeCut_larger_part partition cubic size with ⟨balance, _⟩ | ⟨_, reverse⟩
    · exact balance
    · obtain ⟨hx, hy, adj⟩ := cutEdges 0
      exact (Set.disjoint_left.mp partition.disjoint (forward' _ hx _ hy adj).1 (reverse _ hx _ hy adj).1).elim
  have rightBalance : (right \ side).card = (left \ side).card + 1 := by
    have sum := G.isBipartiteWith_sum_degrees_eq partition
    simp only [cubic, sum_const, smul_eq_mul] at sum
    have l := card_inter_add_card_sdiff left side
    have r := card_inter_add_card_sdiff right side
    omega
  let I := ↥(right ∩ side)
  let J := ↥(left \ side)
  let indexL : Option I ≃ ↥(left ∩ side) :=
    Fintype.equivOfCardEq (by simp only [I, Fintype.card_option, Fintype.card_coe, leftBalance])
  let indexR : Option J ≃ ↥(right \ side) :=
    Fintype.equivOfCardEq (by simp only [J, Fintype.card_option, Fintype.card_coe, rightBalance])
  let inA (k : Fin 3) : ↥(left ∩ side) :=
    ⟨rawA k, mem_inter.mpr ⟨(forward' _ (cutEdges k).1 _ (cutEdges k).2.1 (cutEdges k).2.2).1, (cutEdges k).1⟩⟩
  let outB (k : Fin 3) : ↥(right \ side) :=
    ⟨rawB k, mem_sdiff.mpr ⟨(forward' _ (cutEdges k).1 _ (cutEdges k).2.1 (cutEdges k).2.2).2, (cutEdges k).2.1⟩⟩
  let a (k : Fin 3) := indexL.symm (inA k)
  let b (k : Fin 3) := indexR.symm (outB k)
  have aVal (k : Fin 3) : (indexL (a k)).val = rawA k :=
    congrArg (fun x : ↥(left ∩ side) => x.val) (indexL.apply_symm_apply (inA k))
  have bVal (k : Fin 3) : (indexR (b k)).val = rawB k :=
    congrArg (fun x : ↥(right \ side) => x.val) (indexR.apply_symm_apply (outB k))
  have aInj : Function.Injective a := by
    intro i j eq
    apply rawAInj
    rw [← aVal i, ← aVal j, eq]
  have bInj : Function.Injective b := by
    intro i j eq
    apply rawBInj
    rw [← bVal i, ← bVal j, eq]
  let L (i : Option I) (j : I) : Prop := G.Adj (indexL i).val j.val
  let R (i : J) (j : Option J) : Prop := G.Adj i.val (indexR j).val
  have leftIn : left ∩ side ⊆ side := inter_subset_right
  have rightIn : right ∩ side ⊆ side := inter_subset_right
  have leftOut : left \ side ⊆ outside := fun _ h =>
    mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  have rightOut : right \ side ⊆ outside := fun _ h =>
    mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  let leftInside := indexL.toEmbedding.trans (includeInShore leftIn)
  let rightInside := includeInShore rightIn
  let leftOutside := includeInShore leftOut
  let rightOutside := indexR.toEmbedding.trans (includeInShore rightOut)
  let rowL := leftInside.trans Function.Embedding.some
  let colL := rightInside.optionMap
  let rowR := leftOutside.optionMap
  let colR := rightOutside.trans Function.Embedding.some
  let leftGraph := rootClosure G side
  let rightGraph := rootClosure G outside
  have LI : Set.range leftInside = Subtype.val ⁻¹' (left : Set V) :=
    image_includeInShore leftIn indexL (fun x => by simp)
  have RI : Set.range rightInside = Subtype.val ⁻¹' (right : Set V) :=
    image_includeInShore rightIn (Equiv.refl I) (fun x => by simp)
  have LO : Set.range leftOutside = Subtype.val ⁻¹' (left : Set V) :=
    image_includeInShore leftOut (Equiv.refl J) (fun x => by
      have out : x.val ∉ side := (mem_sdiff.mp x.property).2
      simp [out])
  have RO : Set.range rightOutside = Subtype.val ⁻¹' (right : Set V) :=
    image_includeInShore rightOut indexR (fun x => by
      have out : x.val ∉ side := (mem_sdiff.mp x.property).2
      simp [out])
  have leftParts : leftGraph.IsBipartiteWith (Set.range rowL) (Set.range colL) := by
    simpa only [rowL, colL, range_some, range_optionMap, LI, RI] using
      rootClosure_bipartite partition (fun x hx y hy adj => (forward' x hx y hy adj).1)
  have rightParts : rightGraph.IsBipartiteWith (Set.range rowR) (Set.range colR) := by
    have departs (x : V) (hx : x ∈ outside) (y : V) (hy : y ∉ outside) (adj : G.Adj x y) : x ∈ right :=
      (forward' y (by simpa [outside] using hy) x (mem_sdiff.mp hx).2 adj.symm).2
    simpa only [rowR, colR, range_some, range_optionMap, LO, RO] using
      (rootClosure_bipartite partition.symm departs).symm
  have leftShape : leftSupport L a = support leftGraph rowL colL := by
    funext i j
    apply propext
    cases j with
    | some j => rfl
    | none =>
      change (∃ k, a k = i) ↔ ∃ y ∉ side, G.Adj (indexL i).val y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨rawB k, (cutEdges k).2.1, by rw [aVal]; exact (cutEdges k).2.2⟩
      · rintro ⟨y, hy, adj⟩
        obtain ⟨k, same, _⟩ := (allCrosses _ (mem_inter.mp (indexL i).property).2 _ hy).mp adj
        exact ⟨k, indexL.injective (Subtype.ext ((aVal k).trans same.symm))⟩
  have rightShape : rightSupport R b = support rightGraph rowR colR := by
    funext i j
    apply propext
    cases i with
    | some i => rfl
    | none =>
      change (∃ k, b k = j) ↔ ∃ y ∉ outside, G.Adj (indexR j).val y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨rawA k, by simpa [outside] using (cutEdges k).1,
          by rw [bVal]; exact (cutEdges k).2.2.symm⟩
      · rintro ⟨y, hy, adj⟩
        obtain ⟨k, _, same⟩ := (allCrosses _ (by simpa [outside] using hy)
          _ (mem_sdiff.mp (indexR j).property).2).mp adj.symm
        exact ⟨k, indexR.injective (Subtype.ext ((bVal k).trans same.symm))⟩
  have rightSize : (boundary G outside).card = 3 := by simpa only [outside, boundary_compl] using size
  have leftCubic := rootClosure_cubic three cubic size leftProper
  have rightCubic := rootClosure_cubic three cubic rightSize rightProper
  have compOutside : (univ : Finset V) \ outside = side := by
    ext x
    simp [outside]
  have leftClaims := smaller _ (rootClosure_order_lt side rightProper)
    (Option (side : Set V)) (Option I) leftGraph rowL colL rfl ⟨none⟩ leftParts leftCubic
    (rootClosure_threeEdgeConnected three cubic size leftProper)
  have rightClaims := smaller _ (rootClosure_order_lt outside (by rwa [compOutside]))
    (Option (outside : Set V)) (Option J) rightGraph rowR colR rfl ⟨none⟩ rightParts rightCubic
    (rootClosure_threeEdgeConnected three cubic rightSize rightProper)
  have leftCounts := support_degrees leftParts leftCubic
  have rightCounts := support_degrees rightParts rightCubic
  have degreeTransport {T : Type} [Fintype T] (f g : T → T → Prop) [DecidableRel f] [DecidableRel g]
      (eq : f = g) (d : (∀ i, (univ.filter (g i)).card = 3) ∧ (∀ j, (univ.filter fun i => g i j).card = 3)) :
      (∀ i, (univ.filter (f i)).card = 3) ∧ (∀ j, (univ.filter fun i => f i j).card = 3) := by
    constructor
    · intro i
      have filters : univ.filter (f i) = univ.filter (g i) := by ext j; simp [eq]
      rw [filters]
      exact d.1 i
    · intro j
      have filters : (univ.filter fun i => f i j) = univ.filter (fun i => g i j) := by ext i; simp [eq]
      rw [filters]
      exact d.2 j
  have lCounts := degreeTransport _ _ leftShape leftCounts
  have rCounts := degreeTransport _ _ rightShape rightCounts
  have leftMatches := left_root_matching lCounts.1 lCounts.2
  have rightMatches := right_root_matching rCounts.1 rCounts.2
  let oldRow := enumerateImage row
  let oldCol := enumerateImage col
  let rowLabel := (leftLabels I J).symm.trans
    ((Equiv.sumCongr indexL (Equiv.refl J)).trans (splitPart left side))
  let colLabel := (rightLabels I J).symm.trans
    ((Equiv.sumCongr (Equiv.refl I) indexR).trans (splitPart right side))
  let newRows := rowLabel.trans oldRow.symm
  let newCols := colLabel.trans oldCol.symm
  have rowVal (i : Option (I ⊕ J)) : row (newRows i) = (rowLabel i).val := by
    change (oldRow (oldRow.symm (rowLabel i))).val = _
    rw [Equiv.apply_symm_apply]
  have colVal (j : Option (I ⊕ J)) : col (newCols j) = (colLabel j).val := by
    change (oldCol (oldCol.symm (colLabel j))).val = _
    rw [Equiv.apply_symm_apply]
  have wholeShape (i j : Option (I ⊕ J)) :
      cutSupport L R a b i j ↔ support G row col (newRows i) (newCols j) := by
    unfold support
    rw [rowVal, colVal]
    obtain ⟨i, rfl⟩ := (leftLabels I J).surjective i
    obtain ⟨j, rfl⟩ := (rightLabels I J).surjective j
    simp only [cutSupport, rowLabel, colLabel, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases i with
    | inl i =>
      cases j with
      | inl _ => rfl
      | inr j =>
        change (∃ k, a k = i ∧ b k = j) ↔ G.Adj (indexL i).val (indexR j).val
        constructor
        · rintro ⟨k, rfl, rfl⟩
          simpa only [aVal, bVal] using (cutEdges k).2.2
        · intro adj
          obtain ⟨k, xEq, yEq⟩ := (allCrosses _ (mem_inter.mp (indexL i).property).2 _
            (mem_sdiff.mp (indexR j).property).2).mp adj
          exact ⟨k, indexL.injective (Subtype.ext ((aVal k).trans xEq.symm)),
            indexR.injective (Subtype.ext ((bVal k).trans yEq.symm))⟩
    | inr i =>
      cases j with
      | inr _ => rfl
      | inl j =>
        change False ↔ G.Adj i.val j.val
        constructor
        · exact False.elim
        · intro adj
          have wrong := (forward' _ (mem_inter.mp j.property).2 _ (mem_sdiff.mp i.property).2 adj.symm).1
          exact Set.disjoint_left.mp partition.disjoint wrong (mem_inter.mp j.property).1
  constructor
  · intro weights pf single
    let l (i : Option I) (j : I) := weights (newRows (leftLabels I J (.inl i))) (newCols (rightLabels I J (.inl j)))
    let r (i : J) (j : Option J) := weights (newRows (leftLabels I J (.inr i))) (newCols (rightLabels I J (.inr j)))
    let cross (i : Option I) (j : Option J) :=
      weights (newRows (leftLabels I J (.inl i))) (newCols (rightLabels I J (.inr j)))
    have sameWeight (i j : Option (I ⊕ J)) (onEdge : cutSupport L R a b i j) :
        cutWeights l r cross i j = weights (newRows i) (newCols j) := by
      obtain ⟨i, rfl⟩ := (leftLabels I J).surjective i
      obtain ⟨j, rfl⟩ := (rightLabels I J).surjective j
      cases i with
      | inl i =>
        cases j <;> simp only [cutWeights, Equiv.symm_apply_apply, l, cross]
      | inr i =>
        cases j with
        | inl j => simp only [cutSupport, Equiv.symm_apply_apply] at onEdge
        | inr j => simp only [cutWeights, Equiv.symm_apply_apply, r]
    have pf' := pfaffian_reindex newRows newCols wholeShape sameWeight pf
    have single' := single_negative_reindex newRows newCols wholeShape sameWeight single
    have leftHyp (root : Option I → ℤˣ) :
        PfaffianSigning (leftSupport L a) (leftWeights l root) →
          ¬ HasSingleNegative (leftSupport L a) (leftWeights l root) := by
      rw [leftShape]
      exact leftClaims.1 (leftWeights l root)
    have rightHyp (root : Option J → ℤˣ) :
        PfaffianSigning (rightSupport R b) (rightWeights r root) →
          ¬ HasSingleNegative (rightSupport R b) (rightWeights r root) := by
      rw [rightShape]
      exact rightClaims.1 (rightWeights r root)
    exact no_single_negative_of_threeCut l r cross aInj bInj leftHyp rightHyp leftMatches rightMatches pf' single'
  · intro pf
    have pf' := pfaffian_reindex newRows newCols wholeShape
      (show ∀ i j, cutSupport L R a b i j → (1 : ℤˣ) = 1 from fun _ _ _ => rfl) pf
    have leftHyp (root : Option I → ℤˣ) :
        PfaffianSigning (leftSupport L a) (leftWeights (fun _ _ => 1) root) →
          ¬ HasSingleNegative (leftSupport L a) (leftWeights (fun _ _ => 1) root) := by
      rw [leftShape]
      exact leftClaims.1 _
    have rightExt (k : Fin 3) : ∃ q : Equiv.Perm (Option J), q (b k) = none ∧
        ∀ i j, q j = some i → R i j := by
      obtain ⟨q, root, matched⟩ := rightMatches k
      exact ⟨q, root, fun i j h => by simpa [rightSupport, h] using matched j⟩
    obtain ⟨lp, rp⟩ := positive_closures_of_positive_threeCut aInj bInj leftHyp leftMatches rightExt pf'
    exact heawoodVertexSum_of_rootClosures side (leftClaims.2 (leftShape ▸ lp))
      (rightClaims.2 (rightShape ▸ rp))

/-- The sign obstruction and Heawood classification propagate together
from graphs without a nontrivial three-edge cut to all 3-connected graphs. -/
theorem claims_at_order_of_base (base : BaseCase) (n : ℕ) : ClaimsAtOrder n := by
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    intro V K _ _ _ _ G _ row col order nonempty parts cubic three
    subst n
    by_cases split : HasNontrivialThreeCut G
    · obtain ⟨side, size, inside, outside⟩ := split
      have p : G.IsBipartiteWith (univ.map row : Finset V) (univ.map col : Finset V) := by
        simpa only [range_map_univ] using parts
      rcases threeCut_larger_part p cubic size with ⟨_, forward⟩ | ⟨_, backward⟩
      · exact claims_of_forward_cut smaller parts cubic three side size inside outside
          (fun x hx y hy adj => by simpa only [range_map_univ, Finset.mem_coe] using forward x hx y hy adj)
      · have comp : (univ : Finset V) \ (univ \ side) = side := by ext v; simp
        refine claims_of_forward_cut smaller parts cubic three (univ \ side)
          (by rwa [boundary_compl]) outside (by rwa [comp]) ?_
        intro x hx y hy edge
        obtain ⟨hyR, hxL⟩ := backward y (by simpa using hy) x (mem_sdiff.mp hx).2 edge.symm
        simpa only [range_map_univ, Finset.mem_coe] using And.intro hxL hyR
    · exact base V K G row col nonempty parts cubic three split

theorem classification_of_base (base : BaseCase) : DetExtremalHeawoodClassification := by
  intro V K _ _ _ _ G _ row col nonempty parts cubic three coherent
  have claim := claims_at_order_of_base base (Fintype.card V) V K G row col rfl nonempty parts cubic three
  apply claim.2
  obtain ⟨common, equal⟩ := coherent
  exact ⟨common, fun p matchesSupport => by simpa [signedTerm] using equal p matchesSupport⟩

private theorem signedTerm_of_one_negative {K : Type} [Fintype K] [DecidableEq K]
    (r c : K) (p : Equiv.Perm K) :
    signedTerm (fun i j => if i = r ∧ j = c then (-1 : ℤˣ) else 1) p =
      Equiv.Perm.sign p * Erdos151MatchingSigns.markerWeight (-1) r c p := by
  have factor (j : K) : (if p j = r ∧ j = c then (-1 : ℤˣ) else 1) =
      if j = c then Erdos151MatchingSigns.markerWeight (-1) r c p else 1 := by
    by_cases eq : j = c <;> simp [eq, Erdos151MatchingSigns.markerWeight]
  simp only [signedTerm, factor, prod_ite_eq', mem_univ, if_true]

theorem no_single_negative_of_base (base : BaseCase) : NoSingleNegativePfaffianSigning := by
  intro V K _ _ _ _ G _ row col r c nonempty parts cubic three edge signed
  have claim := claims_at_order_of_base base (Fintype.card V) V K G row col rfl nonempty parts cubic three
  let weight (i j : K) := if i = r ∧ j = c then (-1 : ℤˣ) else 1
  have pf : PfaffianSigning (support G row col) weight := by
    obtain ⟨common, all⟩ := signed
    refine ⟨common, fun p matched => ?_⟩
    exact (signedTerm_of_one_negative r c p).trans (all p matched)
  apply claim.1 weight pf
  refine ⟨r, c, edge, by simp [weight], fun x y _ neg => ?_⟩
  by_contra distinct
  simp [weight, distinct] at neg
end Erdos151ThreeCutBridge

end

section

-- Erdos151PfaffianSquares

open Finset
open SimpleGraph
open scoped SimpleGraph
open Erdos151ThreeCutSigns hiding extendLeft extendRight leftTerm_root left_positive_signing_of_no_single_negative rightTerm_root right_single_negative_of_cut singleNegative_transpose_relabel splice_left splice_right
open Erdos151ThreeCutBridge hiding claims_of_forward_cut image_includeInShore includeInShore range_optionMap range_some signedTerm_of_one_negative single_negative_reindex
namespace Erdos151PfaffianSquares

private theorem unit_ne_own_neg (a : ℤˣ) : a ≠ -a := by
  rcases Int.units_eq_one_or a with h | h <;> simp [h]

/-- A four-cycle of the indexed support must contain a negative sign. -/
theorem square_has_negative {K : Type} [Fintype K] [DecidableEq K]
    {s : K → K → Prop} [DecidableRel s] {weight : K → K → ℤˣ}
    (signed : PfaffianSigning s weight)
    (rows : ∀ i, (univ.filter (s i)).card = 3)
    (cols : ∀ j, (univ.filter fun i => s i j).card = 3)
    {r₁ r₂ c₁ c₂ : K} (rNe : r₁ ≠ r₂) (cNe : c₁ ≠ c₂)
    (square : ∀ i ∈ ({r₁, r₂} : Finset K), ∀ j ∈ ({c₁, c₂} : Finset K), s i j) :
    ∃ i ∈ ({r₁, r₂} : Finset K), ∃ j ∈ ({c₁, c₂} : Finset K), weight i j = -1 := by
  by_contra! noNegative
  have positive (i : K) (hi : i ∈ ({r₁, r₂} : Finset K)) (j : K) (hj : j ∈ ({c₁, c₂} : Finset K)) :
      weight i j = 1 :=
    (Int.units_eq_one_or (weight i j)).resolve_right (noNegative i hi j hj)
  obtain ⟨p, at₁, at₂, matched⟩ :=
    Erdos151MarkerMatchings.cubic_matching_through_square s rNe cNe square rows cols
  let q := p * Equiv.swap c₁ c₂
  have q₁ : q c₁ = r₂ := by simp [q, at₂]
  have q₂ : q c₂ = r₁ := by simp [q, at₁]
  have off (j : K) (h₁ : j ≠ c₁) (h₂ : j ≠ c₂) : q j = p j := by
    simp [q, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have qMatch (j : K) : s (q j) j := by
    by_cases h₁ : j = c₁
    · subst j
      rw [q₁]
      exact square _ (by simp) _ (by simp)
    · by_cases h₂ : j = c₂
      · subst j
        rw [q₂]
        exact square _ (by simp) _ (by simp)
      · rw [off j h₁ h₂]
        exact matched j
  have sameWeights : (∏ j, weight (q j) j) = ∏ j, weight (p j) j := by
    apply prod_congr rfl
    intro j _
    by_cases h₁ : j = c₁
    · subst j
      rw [q₁, at₁, positive r₂ (by simp) c₁ (by simp), positive r₁ (by simp) c₁ (by simp)]
    · by_cases h₂ : j = c₂
      · subst j
        rw [q₂, at₂, positive r₁ (by simp) c₂ (by simp), positive r₂ (by simp) c₂ (by simp)]
      · rw [off j h₁ h₂]
  have flip : signedTerm weight q = -signedTerm weight p := by
    unfold signedTerm
    rw [sameWeights]
    simp [q, Equiv.Perm.sign_swap cNe, neg_mul]
  obtain ⟨common, equal⟩ := signed
  rw [equal q qMatch, equal p matched] at flip
  exact unit_ne_own_neg common flip

/-- For a square in the graph, the negative edge can be chosen with both
endpoints on the given copy of that square. -/
theorem cycle_has_negative {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    {G : SimpleGraph V} [DecidableRel G.Adj] {row col : K ↪ V} {weight : K → K → ℤˣ}
    (parts : G.IsBipartiteWith (Set.range row) (Set.range col)) (cubic : ∀ v, G.degree v = 3)
    (signed : PfaffianSigning (support G row col) weight) (cycle : Copy (cycleGraph 4) G) :
    ∃ i j, row i ∈ Set.range cycle ∧ col j ∈ Set.range cycle ∧
      support G row col i j ∧ weight i j = -1 := by
  have edge (t : Fin 4) : G.Adj (cycle t) (cycle (t + 1)) :=
    cycle.toHom.map_rel ((show ∀ u : Fin 4, (cycleGraph 4).Adj u (u + 1) by decide) t)
  have start : ∃ t : Fin 4, cycle t ∈ Set.range row := by
    rcases parts.mem_of_adj (edge 0) with ⟨zero, _⟩ | ⟨_, one⟩
    · exact ⟨0, zero⟩
    · exact ⟨1, one⟩
  obtain ⟨t, first⟩ := start
  have rowNeighbor {x y : V} (hx : x ∈ Set.range row) (adj : G.Adj x y) : y ∈ Set.range col := by
    rcases parts.mem_of_adj adj with h | ⟨wrong, _⟩
    · exact h.2
    · exact (Set.disjoint_left.mp parts.disjoint hx wrong).elim
  have colNeighbor {x y : V} (hx : x ∈ Set.range col) (adj : G.Adj x y) : y ∈ Set.range row := by
    rcases parts.mem_of_adj adj with ⟨wrong, _⟩ | h
    · exact (Set.disjoint_left.mp parts.disjoint wrong hx).elim
    · exact h.2
  have edge₁ := edge (t + 1)
  have edge₂ := edge (t + 2)
  have edge₃ := edge (t + 3)
  have next₂ : ∀ t : Fin 4, t + 1 + 1 = t + 2 := by decide
  have next₃ : ∀ t : Fin 4, t + 2 + 1 = t + 3 := by decide
  have next₀ : ∀ t : Fin 4, t + 3 + 1 = t := by decide
  rw [next₂] at edge₁
  rw [next₃] at edge₂
  rw [next₀] at edge₃
  have second := rowNeighbor first (edge t)
  have third := colNeighbor second edge₁
  have fourth := rowNeighbor third edge₂
  obtain ⟨r₁, hr₁⟩ := first
  obtain ⟨c₁, hc₁⟩ := second
  obtain ⟨r₂, hr₂⟩ := third
  obtain ⟨c₂, hc₂⟩ := fourth
  have rNe : r₁ ≠ r₂ := by
    intro eq
    have distinct : t ≠ t + 2 := (show ∀ j : Fin 4, j ≠ j + 2 by decide) t
    exact distinct (cycle.injective (hr₁.symm.trans (eq ▸ hr₂)))
  have cNe : c₁ ≠ c₂ := by
    intro eq
    have distinct : t + 1 ≠ t + 3 := (show ∀ j : Fin 4, j + 1 ≠ j + 3 by decide) t
    exact distinct (cycle.injective (hc₁.symm.trans (eq ▸ hc₂)))
  have square (i : K) (hi : i ∈ ({r₁, r₂} : Finset K)) (j : K) (hj : j ∈ ({c₁, c₂} : Finset K)) :
      support G row col i j := by
    have ri : i = r₁ ∨ i = r₂ := by simpa using hi
    have cj : j = c₁ ∨ j = c₂ := by simpa using hj
    rcases ri with rfl | rfl <;> rcases cj with rfl | rfl
    · simpa [Erdos151ThreeCutBridge.support, hr₁, hc₁] using edge t
    · simpa [Erdos151ThreeCutBridge.support, hr₁, hc₂] using edge₃.symm
    · simpa [Erdos151ThreeCutBridge.support, hr₂, hc₁] using edge₁.symm
    · simpa [Erdos151ThreeCutBridge.support, hr₂, hc₂] using edge₂
  have d := support_degrees parts cubic
  obtain ⟨i, hi, j, hj, neg⟩ := square_has_negative signed d.1 d.2 rNe cNe square
  refine ⟨i, j, ?_, ?_, square i hi j hj, neg⟩
  · have casesOf : i = r₁ ∨ i = r₂ := by simpa using hi
    rcases casesOf with rfl | rfl
    · exact ⟨t, hr₁.symm⟩
    · exact ⟨t + 2, hr₂.symm⟩
  · have casesOf : j = c₁ ∨ j = c₂ := by simpa using hj
    rcases casesOf with rfl | rfl
    · exact ⟨t + 1, hc₁.symm⟩
    · exact ⟨t + 3, hc₂.symm⟩

theorem no_single_negative_of_disjoint_squares {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    {G : SimpleGraph V} [DecidableRel G.Adj] {row col : K ↪ V} {weight : K → K → ℤˣ}
    (parts : G.IsBipartiteWith (Set.range row) (Set.range col)) (cubic : ∀ v, G.degree v = 3)
    (signed : PfaffianSigning (support G row col) weight)
    {c₁ c₂ : Copy (cycleGraph 4) G} (apart : Disjoint (Set.range c₁) (Set.range c₂)) :
    ¬ HasSingleNegative (support G row col) weight := by
  rintro ⟨r, c, _, _, only⟩
  obtain ⟨i, j, on₁, _, edge₁, neg₁⟩ := cycle_has_negative parts cubic signed c₁
  obtain ⟨i', j', on₂, _, edge₂, neg₂⟩ := cycle_has_negative parts cubic signed c₂
  have same := (only i j edge₁ neg₁).1.trans (only i' j' edge₂ neg₂).1.symm
  exact Set.disjoint_left.mp apart on₁ (same.symm ▸ on₂)

/-- In a cubic support that already has a positive Pfaffian signing,
negating exactly one edge cannot give another Pfaffian signing. -/
theorem positive_pfaffian_excludes_single {K : Type} [Fintype K] [DecidableEq K]
    {s : K → K → Prop} [DecidableRel s] {weight : K → K → ℤˣ}
    (rows : ∀ i, (univ.filter (s i)).card = 3) (cols : ∀ j, (univ.filter fun i => s i j).card = 3)
    (positive : PfaffianSigning s (fun _ _ => 1)) (signed : PfaffianSigning s weight) :
    ¬ HasSingleNegative s weight := by
  rintro ⟨r, c, edge, negative, unique⟩
  have other : ∃ i, i ≠ r ∧ s i c := by
    by_contra! all
    have fits : (univ.filter fun i => s i c) ⊆ ({r} : Finset K) := by
      intro i hi
      by_contra! h
      exact all i (by simpa using h) (mem_filter.mp hi).2
    have bound := card_le_card fits
    simp [cols] at bound
  obtain ⟨i, different, another⟩ := other
  obtain ⟨p, uses, pMatch⟩ := Erdos151MarkerMatchings.cubic_matching_through_edge s r c edge rows cols
  obtain ⟨q, skips, qMatch⟩ := Erdos151MarkerMatchings.cubic_matching_through_edge s i c another rows cols
  obtain ⟨old, oldEqual⟩ := positive
  have sameSign : Equiv.Perm.sign p = Equiv.Perm.sign q := by
    simpa [signedTerm] using (oldEqual p pMatch).trans (oldEqual q qMatch).symm
  have one (i j : K) (adj : s i j) (off : ¬ (i = r ∧ j = c)) : weight i j = 1 :=
    (Int.units_eq_one_or (weight i j)).resolve_right (fun opposite => off (unique i j adj opposite))
  have prodP : (∏ j, weight (p j) j) = -1 := by
    have factors (j : K) : weight (p j) j = if j = c then -1 else 1 := by
      by_cases jEq : j = c
      · simpa [jEq, uses] using negative
      · simpa only [if_neg jEq] using one _ _ (pMatch j) (fun h => jEq h.2)
    simp only [factors, prod_ite_eq', mem_univ, if_true]
  have prodQ : (∏ j, weight (q j) j) = 1 := by
    apply prod_eq_one
    intro j _
    apply one _ _ (qMatch j)
    rintro ⟨rowEq, rfl⟩
    exact different (skips.symm.trans rowEq)
  obtain ⟨common, equal⟩ := signed
  have same := (equal q qMatch).trans (equal p pMatch).symm
  unfold signedTerm at same
  rw [prodP, prodQ, sameSign, mul_one, mul_neg, mul_one] at same
  exact unit_ne_own_neg _ same
end Erdos151PfaffianSquares

end

section

-- Erdos151PfaffianBase

open Finset
open SimpleGraph
open scoped SimpleGraph
open Erdos151ThreeCutSigns hiding extendLeft extendRight leftTerm_root left_positive_signing_of_no_single_negative rightTerm_root right_single_negative_of_cut singleNegative_transpose_relabel splice_left splice_right
open Erdos151ThreeCutBridge hiding claims_of_forward_cut image_includeInShore includeInShore range_optionMap range_some signedTerm_of_one_negative single_negative_reindex
open Erdos151HeawoodCycles hiding firstCycle firstVertices incident restrictCycle secondCycle secondVertices
namespace Erdos151PfaffianBase

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 100000 in
theorem heawood_matching_sign : ∀ p : Equiv.Perm (Fin 7),
    (∀ j, heawoodIncidence (p j) j) → Equiv.Perm.sign p = 1 := by
  decide +kernel

private theorem heawood_positive : PfaffianSigning heawoodIncidence (fun _ _ => 1) := by
  refine ⟨1, fun p matched => ?_⟩
  simpa [signedTerm] using heawood_matching_sign p matched

private noncomputable def relabelRange {A B V : Type} (a : A ↪ V) (b : B ↪ V)
    (same : Set.range a = Set.range b) : A ≃ B :=
  (Equiv.ofInjective a a.injective).trans ((Equiv.setCongr same).trans (Equiv.ofInjective b b.injective).symm)

private theorem relabelRange_apply {A B V : Type} (a : A ↪ V) (b : B ↪ V)
    (same : Set.range a = Set.range b) (i : A) : b (relabelRange a b same i) = a i := by
  let w := (Equiv.setCongr same) ((Equiv.ofInjective a a.injective) i)
  exact congrArg (fun x : Set.range b => x.val) ((Equiv.ofInjective b b.injective).apply_symm_apply w)

private theorem reindex_from_ranges {V A K : Type}
    [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    {G : SimpleGraph V} {row col : K ↪ V} (p q : A ↪ V) (pr : Set.range p = Set.range row)
    (qc : Set.range q = Set.range col)
    (positive : PfaffianSigning (support G p q) (fun _ _ => 1)) :
    PfaffianSigning (support G row col) (fun _ _ => 1) := by
  let rows := relabelRange p row pr
  let cols := relabelRange q col qc
  have rowVal (i : K) : p (rows.symm i) = row i := by
    have eq := relabelRange_apply p row pr (rows.symm i)
    change row (rows (rows.symm i)) = _ at eq
    simpa only [Equiv.apply_symm_apply] using eq.symm
  have colVal (j : K) : q (cols.symm j) = col j := by
    have eq := relabelRange_apply q col qc (cols.symm j)
    change col (cols (cols.symm j)) = _ at eq
    simpa only [Equiv.apply_symm_apply] using eq.symm
  exact pfaffian_reindex rows.symm cols.symm
    (fun i j => by simp only [Erdos151ThreeCutBridge.support, rowVal, colVal]) (fun _ _ _ => rfl) positive

private theorem same_ranges_of_cover {V : Type} {P Q L R : Set V}
    (apart : Disjoint L R) (cover : ∀ x, x ∈ P ∨ x ∈ Q)
    (pLeft : P ⊆ L) (qRight : Q ⊆ R) : P = L ∧ Q = R := by
  refine ⟨Set.Subset.antisymm pLeft ?_, Set.Subset.antisymm qRight ?_⟩
  · intro x hx
    exact (cover x).resolve_right (fun h => Set.disjoint_left.mp apart hx (qRight h))
  · intro x hx
    exact (cover x).resolve_left (fun h => Set.disjoint_left.mp apart (pLeft h) hx)

private theorem all_point_indices_agree (P : Fin 7 → Prop) (step : ∀ i, P i ↔ P (i + 1)) :
    ∀ i, P i ↔ P 0 := by
  have h₀ : P 0 ↔ P 1 := step 0
  have h₁ : P 1 ↔ P 2 := step 1
  have h₂ : P 2 ↔ P 3 := step 2
  have h₃ : P 3 ↔ P 4 := step 3
  have h₄ : P 4 ↔ P 5 := step 4
  have h₅ : P 5 ↔ P 6 := step 5
  intro i
  fin_cases i <;> tauto

/-- The Heawood graph has the positive signing in either bipartite indexing. -/
theorem positive_of_heawood {V K : Type} [Fintype K] [DecidableEq K]
    {G : SimpleGraph V} {row col : K ↪ V}
    (parts : G.IsBipartiteWith (Set.range row) (Set.range col)) (iso : heawood ≃g G) :
    PfaffianSigning (support G row col) (fun _ _ => 1) := by
  let p := heawoodPoint.trans iso.toEquiv.toEmbedding
  let q := heawoodLine.trans iso.toEquiv.toEmbedding
  have rowNeighbor {x y : V} (hx : x ∈ Set.range row) (edge : G.Adj x y) : y ∈ Set.range col := by
    rcases parts.mem_of_adj edge with h | ⟨bad, _⟩
    · exact h.2
    · exact (Set.disjoint_left.mp parts.disjoint hx bad).elim
  have colNeighbor {x y : V} (hx : x ∈ Set.range col) (edge : G.Adj x y) : y ∈ Set.range row := by
    rcases parts.mem_of_adj edge with ⟨bad, _⟩ | h
    · exact (Set.disjoint_left.mp parts.disjoint bad hx).elim
    · exact h.2
  have agree (i : Fin 7) : p i ∈ Set.range row ↔ p 0 ∈ Set.range row := by
    apply all_point_indices_agree (fun i => p i ∈ Set.range row) ?_ i
    intro j
    have first : G.Adj (p j) (q (j + 1)) := iso.toHom.map_rel (heawood_point_step j).1
    have second : G.Adj (p (j + 1)) (q (j + 1)) := iso.toHom.map_rel (heawood_point_step j).2
    exact ⟨fun h => colNeighbor (rowNeighbor h first) second.symm,
      fun h => colNeighbor (rowNeighbor h second) first.symm⟩
  have diag (i : Fin 7) : G.Adj (p i) (q i) := iso.toHom.map_rel (heawood_diagonal i)
  have covered (x : V) : x ∈ Set.range p ∨ x ∈ Set.range q := by
    obtain ⟨v, rfl⟩ := iso.surjective x
    rcases heawood_points_or_lines v with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i, congrArg iso hi⟩
    · exact Or.inr ⟨i, congrArg iso hi⟩
  have canonical (i j : Fin 7) : support G p q i j ↔ heawoodIncidence i j := by
    change G.Adj (iso (heawoodPoint i)) (iso (heawoodLine j)) ↔ _
    rw [← heawood_point_line]
    exact ⟨fun e => by simpa using iso.symm.toHom.map_rel e, fun e => iso.toHom.map_rel e⟩
  have untransposed : PfaffianSigning (support G p q) (fun _ _ => 1) :=
    pfaffian_reindex (Equiv.refl _) (Equiv.refl _) canonical (fun _ _ _ => rfl) heawood_positive
  by_cases zeroRow : p 0 ∈ Set.range row
  · have onRow : Set.range p ⊆ Set.range row := by
      rintro _ ⟨i, rfl⟩
      exact (agree i).mpr zeroRow
    have onCol : Set.range q ⊆ Set.range col := by
      rintro _ ⟨i, rfl⟩
      exact rowNeighbor (onRow ⟨i, rfl⟩) (diag i)
    obtain ⟨pr, qc⟩ := same_ranges_of_cover parts.disjoint covered onRow onCol
    exact reindex_from_ranges p q pr qc untransposed
  · have onCol : Set.range p ⊆ Set.range col := by
      rintro _ ⟨i, rfl⟩
      rcases parts.mem_of_adj (diag i) with ⟨bad, _⟩ | ⟨good, _⟩
      · exact (zeroRow ((agree i).mp bad)).elim
      · exact good
    have onRow : Set.range q ⊆ Set.range row := by
      rintro _ ⟨i, rfl⟩
      exact colNeighbor (onCol ⟨i, rfl⟩) (diag i)
    obtain ⟨pc, qr⟩ := same_ranges_of_cover parts.disjoint.symm covered onCol onRow
    have swap : PfaffianSigning (support G q p) (fun _ _ => 1) :=
      pfaffian_transpose_relabel (Equiv.refl (Fin 7))
        (fun i j => G.adj_comm (q j) (p i)) (fun _ _ => rfl) untransposed
    exact reindex_from_ranges q p qr pc swap

def HeawoodOrDisjointSquares {V : Type} (G : SimpleGraph V) : Prop :=
  Nonempty (heawood ≃g G) ∨
    ∃ c₁ c₂ : Copy (cycleGraph 4) G, Disjoint (Set.range c₁) (Set.range c₂)

/-- The structural statement with the no-nontrivial-cut hypothesis. -/
def BaseStructure : Prop :=
  ∀ (V K : Type) [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (row col : K ↪ V),
    Nonempty V → G.IsBipartiteWith (Set.range row) (Set.range col) →
    (∀ x, G.degree x = 3) → G.IsEdgeConnected 3 → ¬ HasNontrivialThreeCut G →
    (∃ weight, PfaffianSigning (support G row col) weight) → HeawoodOrDisjointSquares G

theorem base_of_structure (structural : BaseStructure) : BaseCase := by
  intro V K _ _ _ _ G _ row col nonempty parts cubic three noCut
  have base (weight : K → K → ℤˣ) (signed : PfaffianSigning (support G row col) weight) :=
    structural V K G row col nonempty parts cubic three noCut ⟨weight, signed⟩
  constructor
  · intro weight signed
    rcases base weight signed with heawoodCase | ⟨c₁, c₂, apart⟩
    · obtain ⟨iso⟩ := heawoodCase
      have counts := support_degrees parts cubic
      exact Erdos151PfaffianSquares.positive_pfaffian_excludes_single counts.1 counts.2
        (positive_of_heawood parts iso) signed
    · exact Erdos151PfaffianSquares.no_single_negative_of_disjoint_squares parts cubic signed apart
  · intro positive
    rcases base _ positive with heawoodCase | ⟨c₁, _, _⟩
    · obtain ⟨iso⟩ := heawoodCase
      exact .relabel .base iso
    · obtain ⟨i, j, _, _, _, negative⟩ := Erdos151PfaffianSquares.cycle_has_negative parts cubic positive c₁
      simp at negative
open Erdos151CutSelection
end Erdos151PfaffianBase

end

section

-- Erdos151ModelAugmentation

open Finset
open Equiv
open SimpleGraph
open Erdos151CutSelection
open Erdos151BipartiteCuts hiding degreeSum
open Erdos151ThreeCutBridge hiding claims_of_forward_cut image_includeInShore includeInShore range_optionMap range_some signedTerm_of_one_negative single_negative_reindex
open Erdos151ThreeCutSigns hiding extendLeft extendRight leftTerm_root left_positive_signing_of_no_single_negative rightTerm_root right_single_negative_of_cut singleNegative_transpose_relabel splice_left splice_right
namespace Erdos151ModelAugmentation

/-- The columns adjacent to at least one of a set of rows. -/
noncomputable def columnNeighbors {I : Type} [Fintype I] (s : I → I → Prop)
    (X : Finset I) : Finset I := by
  classical
  exact univ.filter fun j => ∃ i ∈ X, s i j

@[simp]
theorem mem_columnNeighbors {I : Type} [Fintype I] {s : I → I → Prop}
    {X : Finset I} {j : I} : j ∈ columnNeighbors s X ↔ ∃ i ∈ X, s i j := by
  classical
  simp [columnNeighbors]

/-- A nonempty row set that misses some column has at least two spare
neighbors. -/
def HasNeighborSlack {I : Type} [Fintype I] (s : I → I → Prop) : Prop :=
  ∀ X : Finset I, X.Nonempty → columnNeighbors s X ≠ univ →
    X.card + 2 ≤ (columnNeighbors s X).card

private theorem intersect_color_image {V I : Type} [Fintype I] [DecidableEq V]
    {r c : I ↪ V} (apart : Disjoint (Set.range r) (Set.range c)) (X Y : Finset I) :
    univ.map r ∩ (X.map r ∪ Y.map c) = X.map r := by
  ext v
  constructor
  · intro atBoth
    obtain ⟨inColor, inside⟩ := mem_inter.mp atBoth
    rcases mem_union.mp inside with inRows | inCols
    · exact inRows
    · obtain ⟨i, _, hi⟩ := mem_map.mp inColor
      obtain ⟨j, _, hj⟩ := mem_map.mp inCols
      exact (Set.disjoint_left.mp apart ⟨i, hi⟩ ⟨j, hj⟩).elim
  · intro hv
    exact mem_inter.mpr ⟨map_subset_map.mpr (subset_univ X) hv, mem_union_left _ hv⟩

/-- Neighbor slack in the cubic core follows by taking the cut around a
set of rows together with all of its neighbors. -/
theorem neighbor_slack_of_cubic_core {V I : Type}
    [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {row col : I ↪ V}
    (parts : G.IsBipartiteWith (Set.range row) (Set.range col))
    (cubic : ∀ v, G.degree v = 3) (three : G.IsEdgeConnected 3)
    (noCut : ¬ HasNontrivialThreeCut G) : HasNeighborSlack (support G row col) := by
  classical
  intro X nonempty proper
  let Y := columnNeighbors (support G row col) X
  let L := univ.map row
  let R := univ.map col
  let A := X.map row ∪ Y.map col
  have bip : G.IsBipartiteWith L R := by simpa only [range_map_univ] using parts
  have left : L ∩ A = X.map row := intersect_color_image parts.disjoint X Y
  have right : R ∩ A = Y.map col := by
    rw [show A = Y.map col ∪ X.map row from union_comm _ _]
    exact intersect_color_image parts.disjoint.symm Y X
  have inRow (i : I) (hi : i ∈ X) : row i ∈ A := mem_union_left _ (mem_map.mpr ⟨i, hi, rfl⟩)
  have inCol (j : I) (hj : j ∈ Y) : col j ∈ A := mem_union_right _ (mem_map.mpr ⟨j, hj, rfl⟩)
  have rowOff (i : I) (hi : i ∉ X) : row i ∉ A := by
    intro h
    have inColor : row i ∈ L := mem_map.mpr ⟨i, mem_univ _, rfl⟩
    have atBoth := mem_inter.mpr ⟨inColor, h⟩
    rw [left] at atBoth
    obtain ⟨k, hk, eq⟩ := mem_map.mp atBoth
    exact hi (row.injective eq ▸ hk)
  have colOff (j : I) (hj : j ∉ Y) : col j ∉ A := by
    intro h
    have inColor : col j ∈ R := mem_map.mpr ⟨j, mem_univ _, rfl⟩
    have atBoth := mem_inter.mpr ⟨inColor, h⟩
    rw [right] at atBoth
    obtain ⟨k, hk, eq⟩ := mem_map.mp atBoth
    exact hj (col.injective eq ▸ hk)
  have between (i j : I) : row i ≠ col j := fun eq =>
    Set.disjoint_left.mp parts.disjoint ⟨i, rfl⟩ ⟨j, eq.symm⟩
  have noForward : crossingCount G L R A = 0 := by
    rw [crossingCount]
    apply sum_eq_zero
    intro x hx
    rw [left] at hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨inR, off⟩ := mem_sdiff.mp (mem_filter.mp hy).1
    obtain ⟨j, _, rfl⟩ := mem_map.mp inR
    exact off (inCol j (mem_columnNeighbors.mpr ⟨i, hi, (mem_filter.mp hy).2⟩))
  have counts := support_degrees parts cubic
  obtain ⟨i, hi⟩ := nonempty
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (univ.filter (support G row col i)).card by simp [counts.1])
  have inner : 1 < A.card := one_lt_card.mpr
    ⟨row i, inRow i hi, col j, inCol j (mem_columnNeighbors.mpr ⟨i, hi, (mem_filter.mp hj).2⟩), between i j⟩
  obtain ⟨b, hb⟩ : ∃ b, b ∉ Y := by
    by_contra! all
    exact proper (eq_univ_of_forall all)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (univ.filter fun i => support G row col i b).card by simp [counts.2])
  have haOff : a ∉ X := fun h => hb (mem_columnNeighbors.mpr ⟨a, h, (mem_filter.mp ha).2⟩)
  have outer : 1 < (univ \ A : Finset V).card := one_lt_card.mpr
    ⟨row a, mem_sdiff.mpr ⟨mem_univ _, rowOff a haOff⟩,
      col b, mem_sdiff.mpr ⟨mem_univ _, colOff b hb⟩, between a b⟩
  have lower := (isEdgeConnected_iff_boundary 3).mp three A ⟨row i, inRow i hi⟩ ⟨col b, colOff b hb⟩
  have four : 4 ≤ (boundary G A).card := by
    by_contra! few
    exact noCut ⟨A, by omega, inner, outer⟩
  have balance := cutBalance bip cubic A
  rw [left, right, card_map, card_map, noForward, add_zero] at balance
  have countBoundary : (boundary G A).card = crossingCount G R L A := by
    rw [boundary_eq_union bip, card_union_of_disjoint (crossingEdges_disjoint bip A),
      card_crossingEdges, card_crossingEdges, noForward, zero_add]
  change X.card + 2 ≤ Y.card
  omega
end Erdos151ModelAugmentation

end

section

-- Erdos151MarkedPieceBridge

open Erdos151ClassificationBridge
open Erdos151HeawoodCycles hiding firstCycle firstVertices incident restrictCycle secondCycle secondVertices

/-- The structural inputs give a Heawood vertex-sum in the marked piece.
One of its two vertex-disjoint six-cycles survives deletion of the marker. -/
theorem erdos151MarkedPieceSixCycle_of_publishedInputs
    (classify : DetExtremalHeawoodClassification)
    (noSingleNegative : NoSingleNegativePfaffianSigning) :
    OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro U I _ _ _ P _ row col a b nonempty bipartite cubic threeConnected signed
  classical
  have pieces := markerSignedClassification_of_published_inputs classify noSingleNegative
    U I P row col (some (a, b)) nonempty bipartite cubic threeConnected
    (by simpa only [signingWeight, Erdos151MatchingSigns.markerWeight] using signed)
  exact vertexSum_sixCycle_afterEdgeDeletion pieces (row a) (col b)

end

/- Translate the reduction's structural hypothesis to the base case
of the existing three-edge-cut argument. -/

open Finset SimpleGraph

open Erdos151ThreeCutBridge Erdos151PfaffianBase Erdos151ModelAugmentation
open Erdos151ThreeCutSigns

namespace Erdos151FourSubdivisionSubmission

private theorem slack_filter {K : Type} [Fintype K] (s : K → K → Prop) [DecidableRel s] :
    HasNeighborSlack s ↔ ∀ X : Finset K, X.Nonempty →
      (univ.filter fun j => ∃ i ∈ X, s i j) ≠ univ →
      X.card + 2 ≤ (univ.filter fun j => ∃ i ∈ X, s i j).card := by
  have same (X : Finset K) :
      (univ.filter fun j => ∃ i ∈ X, s i j) = columnNeighbors s X := by
    ext j
    simp [columnNeighbors]
  simp only [same, HasNeighborSlack]

theorem marked_cycle_step :
    OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro classify
  have structural : BaseStructure := by
    intro V K _ _ _ _ G _ row col nonempty parts cubic three noCut proofs
    obtain ⟨w, ε, same⟩ := proofs
    obtain ⟨rows, cols⟩ := support_degrees parts cubic
    have forward := neighbor_slack_of_cubic_core parts cubic three noCut
    have reversed := neighbor_slack_of_cubic_core parts.symm cubic three noCut
    have backward : HasNeighborSlack (fun i j => support G row col j i) := by
      have rel : (fun i j => support G row col j i) = support G col row := by
        funext i j
        exact propext (G.adj_comm (row j) (col i))
      exact rel ▸ reversed
    have h := classify V K G row col nonempty parts cubic three (fun i => (rows i).le) (fun i => (cols i).le)
    apply h
    · exact (slack_filter (fun i j => G.Adj (row i) (col j))).mp forward
    · exact (slack_filter (fun i j => G.Adj (row j) (col i))).mp backward
    · exact ⟨w, ε, same⟩
  let base := base_of_structure structural
  exact erdos151MarkedPieceSixCycle_of_publishedInputs
    (classification_of_base base) (no_single_negative_of_base base)

end Erdos151FourSubdivisionSubmission

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 :=
  Erdos151FourSubdivisionSubmission.marked_cycle_step
