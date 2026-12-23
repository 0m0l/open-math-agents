import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1
-- Credit: @lee-pedri
--
-- Mathematical overview:
-- Refines the genus-0 spherical cover residual H1 of Zieve's conjecture for three
-- branch points (d >= 7, 3 <= a.card <= b.card <= c.card, a.card + b.card + c.card = d + 2):
-- 1. Unconditionally resolves degree d = 7 for all 63 ordered (19 S_3-sorted)
--    non-Euclidean Zieve-admissible triples via explicit kernel-checked transitive
--    factorizations in S_7 and the S_3 permutation symmetry from R1.
-- 2. Proves the sharp degree/cardinality lower bounds when 4 <= a.card:
--    10 <= d and c.card + 6 <= d.
-- 3. Splits the remaining open genus-0 range d >= 8 into:
--    - H1: three-part partition case (a.card = 3, 8 <= d, b.card + c.card = d - 1)
--    - H2: all partitions of length at least 4 (4 <= a.card, 10 <= d, c.card + 6 <= d).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1

open OMA.S_aist_zieve_conjecture_three_branch_points
open OMA.R_aist_zieve_conjecture_three_branch_points_R1

private lemma branch_seven_card_three_eq {l : Multiset ℕ}
    (hl : Branch 7 l) (hcard : l.card = 3) :
    l = {5, 1, 1} ∨ l = {4, 2, 1} ∨ l = {3, 3, 1} ∨ l = {3, 2, 2} := by
  rcases hl with ⟨hpos, hsum, ⟨u, hu_mem, _⟩, _⟩
  obtain ⟨l₁, rfl⟩ := Multiset.exists_cons_of_mem hu_mem
  simp only [Multiset.card_cons] at hcard
  have hc1 : l₁.card = 2 := by omega
  rw [Multiset.card_eq_two] at hc1
  rcases hc1 with ⟨v, w, rfl⟩
  have hu : 0 < u := hpos u (by simp)
  have hv : 0 < v := hpos v (by simp)
  have hw : 0 < w := hpos w (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  have hu5 : u ≤ 5 := by omega
  have hv5 : v ≤ 5 := by omega
  have hw5 : w ≤ 5 := by omega
  interval_cases u <;> interval_cases v <;> interval_cases w <;>
    first
    | omega
    | (left; decide)
    | (right; left; decide)
    | (right; right; left; decide)
    | (right; right; right; decide)

private lemma fullCycleType_five (l : List (Fin 7))
    (hl : l.Nodup) (hlen : l.length = 5) :
    fullCycleType l.formPerm = ({5, 1, 1} : Multiset ℕ) := by
  have hn : 2 ≤ l.length := by omega
  have hcyc : l.formPerm.cycleType = {(l.formPerm.support).card} :=
    (List.isCycle_formPerm hl hn).cycleType
  have hcard : (l.formPerm.support).card = 5 := by
    rw [List.support_formPerm_of_nodup l hl (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup hl] using hlen
  simp only [fullCycleType, hcyc, hcard, Multiset.sum_singleton]
  decide

private lemma fullCycleType_four_two (l₁ l₂ : List (Fin 7))
    (h₁ : l₁.Nodup) (hn₁ : l₁.length = 4)
    (h₂ : l₂.Nodup) (hn₂ : l₂.length = 2)
    (hd : ∀ i : Fin 7, l₁.formPerm i = i ∨ l₂.formPerm i = i) :
    fullCycleType (l₁.formPerm * l₂.formPerm) = ({4, 2, 1} : Multiset ℕ) := by
  have hc₁ : l₁.formPerm.cycleType = {(l₁.formPerm.support).card} :=
    (List.isCycle_formPerm h₁ (by omega)).cycleType
  have hc₂ : l₂.formPerm.cycleType = {(l₂.formPerm.support).card} :=
    (List.isCycle_formPerm h₂ (by omega)).cycleType
  have hcard₁ : (l₁.formPerm.support).card = 4 := by
    rw [List.support_formPerm_of_nodup l₁ h₁ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₁] using hn₁
  have hcard₂ : (l₂.formPerm.support).card = 2 := by
    rw [List.support_formPerm_of_nodup l₂ h₂ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₂] using hn₂
  have hd' : Equiv.Perm.Disjoint l₁.formPerm l₂.formPerm := hd
  have hmul : (l₁.formPerm * l₂.formPerm).cycleType = {4, 2} := by
    rw [hd'.cycleType_mul, hc₁, hc₂, hcard₁, hcard₂]
    rfl
  simp only [fullCycleType, hmul]
  decide

private lemma fullCycleType_three_three (l₁ l₂ : List (Fin 7))
    (h₁ : l₁.Nodup) (hn₁ : l₁.length = 3)
    (h₂ : l₂.Nodup) (hn₂ : l₂.length = 3)
    (hd : ∀ i : Fin 7, l₁.formPerm i = i ∨ l₂.formPerm i = i) :
    fullCycleType (l₁.formPerm * l₂.formPerm) = ({3, 3, 1} : Multiset ℕ) := by
  have hc₁ : l₁.formPerm.cycleType = {(l₁.formPerm.support).card} :=
    (List.isCycle_formPerm h₁ (by omega)).cycleType
  have hc₂ : l₂.formPerm.cycleType = {(l₂.formPerm.support).card} :=
    (List.isCycle_formPerm h₂ (by omega)).cycleType
  have hcard₁ : (l₁.formPerm.support).card = 3 := by
    rw [List.support_formPerm_of_nodup l₁ h₁ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₁] using hn₁
  have hcard₂ : (l₂.formPerm.support).card = 3 := by
    rw [List.support_formPerm_of_nodup l₂ h₂ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₂] using hn₂
  have hd' : Equiv.Perm.Disjoint l₁.formPerm l₂.formPerm := hd
  have hmul : (l₁.formPerm * l₂.formPerm).cycleType = {3, 3} := by
    rw [hd'.cycleType_mul, hc₁, hc₂, hcard₁, hcard₂]
    rfl
  simp only [fullCycleType, hmul]
  decide

private lemma fullCycleType_three_two_two (l₁ l₂ l₃ : List (Fin 7))
    (h₁ : l₁.Nodup) (hn₁ : l₁.length = 3)
    (h₂ : l₂.Nodup) (hn₂ : l₂.length = 2)
    (h₃ : l₃.Nodup) (hn₃ : l₃.length = 2)
    (hd₁₂ : ∀ i : Fin 7, l₁.formPerm i = i ∨ l₂.formPerm i = i)
    (hd₁₃ : ∀ i : Fin 7, l₁.formPerm i = i ∨ l₃.formPerm i = i)
    (hd₂₃ : ∀ i : Fin 7, l₂.formPerm i = i ∨ l₃.formPerm i = i) :
    fullCycleType ((l₁.formPerm * l₂.formPerm) * l₃.formPerm) = ({3, 2, 2} : Multiset ℕ) := by
  have hc₁ : l₁.formPerm.cycleType = {(l₁.formPerm.support).card} :=
    (List.isCycle_formPerm h₁ (by omega)).cycleType
  have hc₂ : l₂.formPerm.cycleType = {(l₂.formPerm.support).card} :=
    (List.isCycle_formPerm h₂ (by omega)).cycleType
  have hc₃ : l₃.formPerm.cycleType = {(l₃.formPerm.support).card} :=
    (List.isCycle_formPerm h₃ (by omega)).cycleType
  have hcard₁ : (l₁.formPerm.support).card = 3 := by
    rw [List.support_formPerm_of_nodup l₁ h₁ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₁] using hn₁
  have hcard₂ : (l₂.formPerm.support).card = 2 := by
    rw [List.support_formPerm_of_nodup l₂ h₂ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₂] using hn₂
  have hcard₃ : (l₃.formPerm.support).card = 2 := by
    rw [List.support_formPerm_of_nodup l₃ h₃ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₃] using hn₃
  have hd₁₂' : Equiv.Perm.Disjoint l₁.formPerm l₂.formPerm := hd₁₂
  have hd₁₂_₃ : Equiv.Perm.Disjoint (l₁.formPerm * l₂.formPerm) l₃.formPerm :=
    Equiv.Perm.Disjoint.mul_left hd₁₃ hd₂₃
  have hmul : ((l₁.formPerm * l₂.formPerm) * l₃.formPerm).cycleType = {3, 2, 2} := by
    rw [hd₁₂_₃.cycleType_mul, hd₁₂'.cycleType_mul, hc₁, hc₂, hc₃, hcard₁, hcard₂, hcard₃]
    decide
  simp only [fullCycleType, hmul]
  decide

private lemma transitive_of_seven_words {x y z : Equiv.Perm (Fin 7)}
    (g0 g1 g2 g3 g4 g5 g6 : Equiv.Perm (Fin 7))
    (h0 : g0 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7))))
    (h1 : g1 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7))))
    (h2 : g2 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7))))
    (h3 : g3 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7))))
    (h4 : g4 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7))))
    (h5 : g5 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7))))
    (h6 : g6 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7))))
    (hv : g0 0 = 0 ∧ g1 0 = 1 ∧ g2 0 = 2 ∧ g3 0 = 3 ∧ g4 0 = 4 ∧ g5 0 = 5 ∧ g6 0 = 6) :
    Transitive x y z := by
  have horb : ∀ k : Fin 7, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7))),
      g 0 = k := by
    intro k
    fin_cases k
    · exact ⟨g0, h0, hv.1⟩
    · exact ⟨g1, h1, hv.2.1⟩
    · exact ⟨g2, h2, hv.2.2.1⟩
    · exact ⟨g3, h3, hv.2.2.2.1⟩
    · exact ⟨g4, h4, hv.2.2.2.2.1⟩
    · exact ⟨g5, h5, hv.2.2.2.2.2.1⟩
    · exact ⟨g6, h6, hv.2.2.2.2.2.2⟩
  intro i j
  obtain ⟨gi, hgi, hgi0⟩ := horb i
  obtain ⟨gj, hgj, hgj0⟩ := horb j
  refine ⟨gj * gi⁻¹, Subgroup.mul_mem _ hgj (Subgroup.inv_mem _ hgi), ?_⟩
  change gj (gi⁻¹ i) = j
  have hinv : gi⁻¹ i = 0 := by
    rw [← hgi0]
    exact gi.symm_apply_apply 0
  rw [hinv, hgj0]

private lemma realizable_7_0_0_0 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {5, 1, 1} ∧ fullCycleType y = {5, 1, 1} ∧ fullCycleType z = {5, 1, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3, 4] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([2, 5, 6, 4, 3] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := ([0, 6, 5, 2, 1] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_five [0, 1, 2, 3, 4] (by decide) (by decide)
  · exact fullCycleType_five [2, 5, 6, 4, 3] (by decide) (by decide)
  · exact fullCycleType_five [0, 6, 5, 2, 1] (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (x * (x))) (y * (y * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_7_0_0_1 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {5, 1, 1} ∧ fullCycleType y = {5, 1, 1} ∧ fullCycleType z = {4, 2, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3, 4] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([2, 5, 4, 6, 3] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := ([0, 5, 2, 1] : List (Fin 7)).formPerm * ([4, 6] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_five [0, 1, 2, 3, 4] (by decide) (by decide)
  · exact fullCycleType_five [2, 5, 4, 6, 3] (by decide) (by decide)
  · exact fullCycleType_four_two [0, 5, 2, 1] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (x * (x))) (y * (x * (x * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_7_0_0_2 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {5, 1, 1} ∧ fullCycleType y = {5, 1, 1} ∧ fullCycleType z = {3, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3, 4] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([2, 4, 5, 6, 3] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := ([0, 2, 1] : List (Fin 7)).formPerm * ([4, 6, 5] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_five [0, 1, 2, 3, 4] (by decide) (by decide)
  · exact fullCycleType_five [2, 4, 5, 6, 3] (by decide) (by decide)
  · exact fullCycleType_three_three [0, 2, 1] [4, 6, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x * (x))) (y * (y * (x * (x)))) (y * (y * (y * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_7_0_0_3 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {5, 1, 1} ∧ fullCycleType y = {5, 1, 1} ∧ fullCycleType z = {3, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3, 4] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([2, 4, 6, 3, 5] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := (([0, 2, 1] : List (Fin 7)).formPerm * ([3, 5] : List (Fin 7)).formPerm) * ([4, 6] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_five [0, 1, 2, 3, 4] (by decide) (by decide)
  · exact fullCycleType_five [2, 4, 6, 3, 5] (by decide) (by decide)
  · exact fullCycleType_three_two_two [0, 2, 1] [3, 5] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x * (x))) (y * (x * (x * (x)))) (y * (y * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_7_0_1_1 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {5, 1, 1} ∧ fullCycleType y = {4, 2, 1} ∧ fullCycleType z = {4, 2, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3, 4] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([3, 5, 4, 6] : List (Fin 7)).formPerm * ([1, 2] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := ([0, 5, 3, 1] : List (Fin 7)).formPerm * ([4, 6] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_five [0, 1, 2, 3, 4] (by decide) (by decide)
  · exact fullCycleType_four_two [3, 5, 4, 6] [1, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_four_two [0, 5, 3, 1] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (x * (x * (x)))) (y * (x * (x * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_7_0_1_2 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {5, 1, 1} ∧ fullCycleType y = {4, 2, 1} ∧ fullCycleType z = {3, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3, 4] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([3, 4, 5, 6] : List (Fin 7)).formPerm * ([1, 2] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := ([0, 3, 1] : List (Fin 7)).formPerm * ([4, 6, 5] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_five [0, 1, 2, 3, 4] (by decide) (by decide)
  · exact fullCycleType_four_two [3, 4, 5, 6] [1, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_three [0, 3, 1] [4, 6, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (x * (x * (x * (x))))) (y * (y * (x * (x * (x * (x))))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))))) (by decide)

private lemma realizable_7_0_1_3 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {5, 1, 1} ∧ fullCycleType y = {4, 2, 1} ∧ fullCycleType z = {3, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3, 4] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([2, 3, 5, 6] : List (Fin 7)).formPerm * ([1, 4] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := (([3, 6, 5] : List (Fin 7)).formPerm * ([0, 1] : List (Fin 7)).formPerm) * ([2, 4] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_five [0, 1, 2, 3, 4] (by decide) (by decide)
  · exact fullCycleType_four_two [2, 3, 5, 6] [1, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [3, 6, 5] [0, 1] [2, 4] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x)) (y * (x * (x * (x)))) (y * (y * (x * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_7_0_2_2 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {5, 1, 1} ∧ fullCycleType y = {3, 3, 1} ∧ fullCycleType z = {3, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3, 4] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([1, 5, 4] : List (Fin 7)).formPerm * ([2, 6, 3] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := ([0, 5, 1] : List (Fin 7)).formPerm * ([2, 4, 6] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_five [0, 1, 2, 3, 4] (by decide) (by decide)
  · exact fullCycleType_three_three [1, 5, 4] [2, 6, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_three [0, 5, 1] [2, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (y * (x))) (y * (x)) (y * (x * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (by decide)

private lemma realizable_7_0_2_3 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {5, 1, 1} ∧ fullCycleType y = {3, 3, 1} ∧ fullCycleType z = {3, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3, 4] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([1, 2, 5] : List (Fin 7)).formPerm * ([3, 4, 6] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := (([0, 3, 1] : List (Fin 7)).formPerm * ([2, 5] : List (Fin 7)).formPerm) * ([4, 6] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_five [0, 1, 2, 3, 4] (by decide) (by decide)
  · exact fullCycleType_three_three [1, 2, 5] [3, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [0, 3, 1] [2, 5] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (x * (x))) (y * (x * (x * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_7_0_3_3 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {5, 1, 1} ∧ fullCycleType y = {3, 2, 2} ∧ fullCycleType z = {3, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3, 4] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := (([0, 1, 5] : List (Fin 7)).formPerm * ([2, 4] : List (Fin 7)).formPerm) * ([3, 6] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := (([3, 4, 6] : List (Fin 7)).formPerm * ([0, 2] : List (Fin 7)).formPerm) * ([1, 5] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_five [0, 1, 2, 3, 4] (by decide) (by decide)
  · exact fullCycleType_three_two_two [0, 1, 5] [2, 4] [3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [3, 4, 6] [0, 2] [1, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x * (x))) (y * (x)) (y * (x * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_7_1_1_1 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {4, 2, 1} ∧ fullCycleType y = {4, 2, 1} ∧ fullCycleType z = {4, 2, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3] : List (Fin 7)).formPerm * ([4, 5] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([3, 4, 6, 5] : List (Fin 7)).formPerm * ([1, 2] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := ([0, 5, 3, 1] : List (Fin 7)).formPerm * ([4, 6] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_four_two [0, 1, 2, 3] [4, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_four_two [3, 4, 6, 5] [1, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_four_two [0, 5, 3, 1] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x * (x * (x)))) (x * (y * (x * (x * (x))))) (y * (y * (x * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_7_1_1_2 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {4, 2, 1} ∧ fullCycleType y = {4, 2, 1} ∧ fullCycleType z = {3, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3] : List (Fin 7)).formPerm * ([4, 5] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([1, 4, 6, 2] : List (Fin 7)).formPerm * ([3, 5] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := ([0, 5, 1] : List (Fin 7)).formPerm * ([3, 6, 4] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_four_two [0, 1, 2, 3] [4, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_four_two [1, 4, 6, 2] [3, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_three [0, 5, 1] [3, 6, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x)) (x * (y * (x))) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_7_1_1_3 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {4, 2, 1} ∧ fullCycleType y = {4, 2, 1} ∧ fullCycleType z = {3, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3] : List (Fin 7)).formPerm * ([4, 5] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([2, 4, 6, 5] : List (Fin 7)).formPerm * ([1, 3] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := (([2, 3, 5] : List (Fin 7)).formPerm * ([0, 1] : List (Fin 7)).formPerm) * ([4, 6] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_four_two [0, 1, 2, 3] [4, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_four_two [2, 4, 6, 5] [1, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [2, 3, 5] [0, 1] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (y * (x)) (y * (x * (x))) (x * (y * (x * (x)))) (y * (y * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG))
      (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_7_1_2_2 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {4, 2, 1} ∧ fullCycleType y = {3, 3, 1} ∧ fullCycleType z = {3, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3] : List (Fin 7)).formPerm * ([4, 5] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([1, 4, 2] : List (Fin 7)).formPerm * ([3, 6, 5] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := ([0, 5, 1] : List (Fin 7)).formPerm * ([3, 4, 6] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_four_two [0, 1, 2, 3] [4, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_three [1, 4, 2] [3, 6, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_three [0, 5, 1] [3, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x)) (x * (y * (x))) (y * (x * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_7_1_2_3 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {4, 2, 1} ∧ fullCycleType y = {3, 3, 1} ∧ fullCycleType z = {3, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3] : List (Fin 7)).formPerm * ([4, 5] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([1, 3, 5] : List (Fin 7)).formPerm * ([2, 4, 6] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := (([3, 6, 4] : List (Fin 7)).formPerm * ([0, 1] : List (Fin 7)).formPerm) * ([2, 5] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_four_two [0, 1, 2, 3] [4, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_three [1, 3, 5] [2, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [3, 6, 4] [0, 1] [2, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (y * (x)) (y * (x * (x))) (y * (y * (x))) (y * (y * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG))
      (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_7_1_3_3 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {4, 2, 1} ∧ fullCycleType y = {3, 2, 2} ∧ fullCycleType z = {3, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2, 3] : List (Fin 7)).formPerm * ([4, 5] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := (([0, 1, 6] : List (Fin 7)).formPerm * ([2, 4] : List (Fin 7)).formPerm) * ([3, 5] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := (([0, 5, 2] : List (Fin 7)).formPerm * ([1, 6] : List (Fin 7)).formPerm) * ([3, 4] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_four_two [0, 1, 2, 3] [4, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [0, 1, 6] [2, 4] [3, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [0, 5, 2] [1, 6] [3, 4] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x * (x))) (y * (x * (x * (x)))) (y * (x))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (hxG)) (by decide)

private lemma realizable_7_2_2_3 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {3, 3, 1} ∧ fullCycleType y = {3, 3, 1} ∧ fullCycleType z = {3, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2] : List (Fin 7)).formPerm * ([3, 4, 5] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := ([1, 2, 3] : List (Fin 7)).formPerm * ([4, 5, 6] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := (([2, 3, 4] : List (Fin 7)).formPerm * ([0, 1] : List (Fin 7)).formPerm) * ([5, 6] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_three_three [0, 1, 2] [3, 4, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_three [1, 2, 3] [4, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [2, 3, 4] [0, 1] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (y * (x * (x))) (x * (y * (x * (x)))) (x * (x * (y * (x * (x))))) (y * (x * (x * (y * (x * (x))))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))
      (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))))) (by decide)

private lemma realizable_7_2_3_3 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {3, 3, 1} ∧ fullCycleType y = {3, 2, 2} ∧ fullCycleType z = {3, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := ([0, 1, 2] : List (Fin 7)).formPerm * ([3, 4, 5] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := (([1, 5, 6] : List (Fin 7)).formPerm * ([0, 3] : List (Fin 7)).formPerm) * ([2, 4] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := (([2, 6, 5] : List (Fin 7)).formPerm * ([0, 4] : List (Fin 7)).formPerm) * ([1, 3] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_three_three [0, 1, 2] [3, 4, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [1, 5, 6] [0, 3] [2, 4] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [2, 6, 5] [0, 4] [1, 3] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (y) (x * (y)) (y * (x)) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (hyG)
      (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_7_3_3_3 :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = {3, 2, 2} ∧ fullCycleType y = {3, 2, 2} ∧ fullCycleType z = {3, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 7) := (([0, 1, 2] : List (Fin 7)).formPerm * ([3, 4] : List (Fin 7)).formPerm) * ([5, 6] : List (Fin 7)).formPerm
  let y : Equiv.Perm (Fin 7) := (([1, 4, 6] : List (Fin 7)).formPerm * ([0, 3] : List (Fin 7)).formPerm) * ([2, 5] : List (Fin 7)).formPerm
  let z : Equiv.Perm (Fin 7) := (([0, 5, 4] : List (Fin 7)).formPerm * ([1, 3] : List (Fin 7)).formPerm) * ([2, 6] : List (Fin 7)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 7)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, by decide, ?_⟩
  · exact fullCycleType_three_two_two [0, 1, 2] [3, 4] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [1, 4, 6] [0, 3] [2, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_three_two_two [0, 5, 4] [1, 3] [2, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_seven_words
      (1) (x) (x * (x)) (y) (y * (x)) (y * (x * (x))) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (hyG)
      (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_7_ordered (a b c : Multiset ℕ)
    (ha : a = {5, 1, 1} ∨ a = {4, 2, 1} ∨ a = {3, 3, 1} ∨ a = {3, 2, 2})
    (hb : b = {5, 1, 1} ∨ b = {4, 2, 1} ∨ b = {3, 3, 1} ∨ b = {3, 2, 2})
    (hc : c = {5, 1, 1} ∨ c = {4, 2, 1} ∨ c = {3, 3, 1} ∨ c = {3, 2, 2})
    (hlcm : (1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) :
    ∃ x y z : Equiv.Perm (Fin 7),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl
  · exact realizable_7_0_0_0
  · exact realizable_7_0_0_1
  · exact realizable_7_0_0_2
  · exact realizable_7_0_0_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_0_0_1
  · exact realizable_7_0_1_1
  · exact realizable_7_0_1_2
  · exact realizable_7_0_1_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_0_0_2
  · apply realizable_swap_ab; apply realizable_cycle; exact realizable_7_0_1_2
  · exact realizable_7_0_2_2
  · exact realizable_7_0_2_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_0_0_3
  · apply realizable_swap_ab; apply realizable_cycle; exact realizable_7_0_1_3
  · apply realizable_swap_ab; apply realizable_cycle; exact realizable_7_0_2_3
  · exact realizable_7_0_3_3
  · apply realizable_cycle; exact realizable_7_0_0_1
  · apply realizable_cycle; exact realizable_7_0_1_1
  · apply realizable_swap_ab; exact realizable_7_0_1_2
  · apply realizable_swap_ab; exact realizable_7_0_1_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_0_1_1
  · exact realizable_7_1_1_1
  · exact realizable_7_1_1_2
  · exact realizable_7_1_1_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_0_1_2
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_1_1_2
  · exact realizable_7_1_2_2
  · exact realizable_7_1_2_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_0_1_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_1_1_3
  · apply realizable_swap_ab; apply realizable_cycle; exact realizable_7_1_2_3
  · exact realizable_7_1_3_3
  · apply realizable_cycle; exact realizable_7_0_0_2
  · apply realizable_cycle; exact realizable_7_0_1_2
  · apply realizable_cycle; exact realizable_7_0_2_2
  · apply realizable_swap_ab; exact realizable_7_0_2_3
  · apply realizable_cycle; apply realizable_swap_ab; exact realizable_7_0_1_2
  · apply realizable_cycle; exact realizable_7_1_1_2
  · apply realizable_cycle; exact realizable_7_1_2_2
  · apply realizable_swap_ab; exact realizable_7_1_2_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_0_2_2
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_1_2_2
  · exfalso; apply hlcm; have h3 : ({3, 3, 1} : Multiset ℕ).lcm = 3 := by decide
    simp only [h3]; norm_num
  · exact realizable_7_2_2_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_0_2_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_1_2_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_2_2_3
  · exact realizable_7_2_3_3
  · apply realizable_cycle; exact realizable_7_0_0_3
  · apply realizable_cycle; exact realizable_7_0_1_3
  · apply realizable_cycle; exact realizable_7_0_2_3
  · apply realizable_cycle; exact realizable_7_0_3_3
  · apply realizable_cycle; apply realizable_swap_ab; exact realizable_7_0_1_3
  · apply realizable_cycle; exact realizable_7_1_1_3
  · apply realizable_cycle; exact realizable_7_1_2_3
  · apply realizable_cycle; exact realizable_7_1_3_3
  · apply realizable_cycle; apply realizable_swap_ab; exact realizable_7_0_2_3
  · apply realizable_cycle; apply realizable_swap_ab; exact realizable_7_1_2_3
  · apply realizable_cycle; exact realizable_7_2_2_3
  · apply realizable_cycle; exact realizable_7_2_3_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_0_3_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_1_3_3
  · apply realizable_cycle; apply realizable_cycle; exact realizable_7_2_3_3
  · exact realizable_7_3_3_3

/-- Genus-0 spherical covers with d >= 8 and shortest branch partition of length 3. -/
def H1 : Prop :=
  ∀ (d : ℕ), 8 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    a.card = 3 → 3 ≤ b.card → b.card ≤ c.card →
    b.card + c.card = d - 1 →
    c.card + 4 ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Genus-0 spherical covers with all three branch partitions of length at least 4
(which forces d >= 10 and c.card + 6 <= d). -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1.H1 := by
  intro h1 h2 d hd7 a b c ha hb hc ha3 hab hbc hsum hc_ub hal hbl hcl hlcm
  by_cases hd_eq : d = 7
  · subst hd_eq
    have hca : a.card = 3 := by omega
    have hcb : b.card = 3 := by omega
    have hcc : c.card = 3 := by omega
    exact realizable_7_ordered a b c
      (branch_seven_card_three_eq ha hca)
      (branch_seven_card_three_eq hb hcb)
      (branch_seven_card_three_eq hc hcc)
      hlcm
  · have hd8 : 8 ≤ d := by omega
    by_cases ha_eq : a.card = 3
    · exact h1 d hd8 a b c ha hb hc ha_eq (by omega) hbc (by omega) hc_ub hal hbl hcl hlcm
    · have ha4 : 4 ≤ a.card := by omega
      have hd10 : 10 ≤ d := by omega
      have hc6 : c.card + 6 ≤ d := by omega
      exact h2 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1
