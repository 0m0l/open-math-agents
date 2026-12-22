import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2
-- Credit: @lee-pedri
--
-- Mathematical overview:
-- Refines the higher-genus residual H2 of Zieve's conjecture for three branch points
-- (1 <= h, 9 <= d, 7 + 2 * h <= d, 3 <= a.card <= b.card <= c.card,
-- a.card + b.card + c.card + 2 * h = d + 2):
-- 1. Unconditionally resolves the minimal positive-genus degree d = 9 (which forces
--    h = 1 and a.card = b.card = c.card = 3). The Branch gcd = 1 condition eliminates
--    {3, 3, 3}, leaving 6 admissible partitions and 56 S_3-sorted (216 ordered) triples,
--    every one of which is realized explicitly in S_9 via kernel-checked transitive
--    factorizations and the S_3 permutation symmetry from R1.
-- 2. Proves sharp degree and cardinality bounds for d >= 10:
--    - When h = 1: a.card + b.card + c.card = d and c.card + 6 <= d.
--    - When h >= 2: 11 <= d, a.card + b.card + c.card + 2 <= d, and c.card + 4 + 2 * h <= d.
-- 3. Splits the remaining open positive-genus range d >= 10 along the genus-1 vs.
--    higher-genus dichotomy into:
--    - H1: genus-1 torus covers (h = 1, 10 <= d, a.card + b.card + c.card = d, c.card + 6 <= d)
--    - H2: genus >= 2 hyperbolic covers (2 <= h, 11 <= d, 7 + 2 * h <= d).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R1

open OMA.S_aist_zieve_conjecture_three_branch_points
open OMA.R_aist_zieve_conjecture_three_branch_points_R1

private lemma branch_nine_card_three_eq {l : Multiset ℕ}
    (hl : Branch 9 l) (hcard : l.card = 3) :
    ∃ i : Fin 6, l = match i with
      | 0 => {7, 1, 1}
      | 1 => {6, 2, 1}
      | 2 => {5, 3, 1}
      | 3 => {5, 2, 2}
      | 4 => {4, 4, 1}
      | 5 => {4, 3, 2} := by
  rcases hl with ⟨hpos, hsum, ⟨u, hu_mem, _⟩, hgcd⟩
  obtain ⟨l₁, rfl⟩ := Multiset.exists_cons_of_mem hu_mem
  simp only [Multiset.card_cons] at hcard
  have hc1 : l₁.card = 2 := by omega
  rw [Multiset.card_eq_two] at hc1
  rcases hc1 with ⟨v, w, rfl⟩
  have hu : 0 < u := hpos u (by simp)
  have hv : 0 < v := hpos v (by simp)
  have hw : 0 < w := hpos w (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  have hu7 : u ≤ 7 := by omega
  have hv7 : v ≤ 7 := by omega
  have hw7 : w ≤ 7 := by omega
  interval_cases u <;> interval_cases v <;> interval_cases w <;>
    first
    | omega
    | (exfalso; revert hgcd; decide)
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩
    | exact ⟨4, by decide⟩
    | exact ⟨5, by decide⟩

private lemma fullCycleType_7 (l : List (Fin 9))
    (hl : l.Nodup) (hlen : l.length = 7) :
    fullCycleType l.formPerm = ({7, 1, 1} : Multiset ℕ) := by
  have hn : 2 ≤ l.length := by omega
  have hcyc : l.formPerm.cycleType = {(l.formPerm.support).card} :=
    (List.isCycle_formPerm hl hn).cycleType
  have hcard : (l.formPerm.support).card = 7 := by
    rw [List.support_formPerm_of_nodup l hl (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup hl] using hlen
  simp only [fullCycleType, hcyc, hcard, Multiset.sum_singleton]
  decide

private lemma fullCycleType_6_2 (l₁ l₂ : List (Fin 9))
    (h₁ : l₁.Nodup) (hn₁ : l₁.length = 6)
    (h₂ : l₂.Nodup) (hn₂ : l₂.length = 2)
    (hd : ∀ i : Fin 9, l₁.formPerm i = i ∨ l₂.formPerm i = i) :
    fullCycleType (l₁.formPerm * l₂.formPerm) = ({6, 2, 1} : Multiset ℕ) := by
  have hc₁ : l₁.formPerm.cycleType = {(l₁.formPerm.support).card} :=
    (List.isCycle_formPerm h₁ (by omega)).cycleType
  have hc₂ : l₂.formPerm.cycleType = {(l₂.formPerm.support).card} :=
    (List.isCycle_formPerm h₂ (by omega)).cycleType
  have hcard₁ : (l₁.formPerm.support).card = 6 := by
    rw [List.support_formPerm_of_nodup l₁ h₁ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₁] using hn₁
  have hcard₂ : (l₂.formPerm.support).card = 2 := by
    rw [List.support_formPerm_of_nodup l₂ h₂ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₂] using hn₂
  have hd' : Equiv.Perm.Disjoint l₁.formPerm l₂.formPerm := hd
  have hmul : (l₁.formPerm * l₂.formPerm).cycleType = {6, 2} := by
    rw [hd'.cycleType_mul, hc₁, hc₂, hcard₁, hcard₂]
    rfl
  simp only [fullCycleType, hmul]
  decide

private lemma fullCycleType_5_3 (l₁ l₂ : List (Fin 9))
    (h₁ : l₁.Nodup) (hn₁ : l₁.length = 5)
    (h₂ : l₂.Nodup) (hn₂ : l₂.length = 3)
    (hd : ∀ i : Fin 9, l₁.formPerm i = i ∨ l₂.formPerm i = i) :
    fullCycleType (l₁.formPerm * l₂.formPerm) = ({5, 3, 1} : Multiset ℕ) := by
  have hc₁ : l₁.formPerm.cycleType = {(l₁.formPerm.support).card} :=
    (List.isCycle_formPerm h₁ (by omega)).cycleType
  have hc₂ : l₂.formPerm.cycleType = {(l₂.formPerm.support).card} :=
    (List.isCycle_formPerm h₂ (by omega)).cycleType
  have hcard₁ : (l₁.formPerm.support).card = 5 := by
    rw [List.support_formPerm_of_nodup l₁ h₁ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₁] using hn₁
  have hcard₂ : (l₂.formPerm.support).card = 3 := by
    rw [List.support_formPerm_of_nodup l₂ h₂ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₂] using hn₂
  have hd' : Equiv.Perm.Disjoint l₁.formPerm l₂.formPerm := hd
  have hmul : (l₁.formPerm * l₂.formPerm).cycleType = {5, 3} := by
    rw [hd'.cycleType_mul, hc₁, hc₂, hcard₁, hcard₂]
    rfl
  simp only [fullCycleType, hmul]
  decide

private lemma fullCycleType_5_2_2 (l₁ l₂ l₃ : List (Fin 9))
    (h₁ : l₁.Nodup) (hn₁ : l₁.length = 5)
    (h₂ : l₂.Nodup) (hn₂ : l₂.length = 2)
    (h₃ : l₃.Nodup) (hn₃ : l₃.length = 2)
    (hd₁₂ : ∀ i : Fin 9, l₁.formPerm i = i ∨ l₂.formPerm i = i)
    (hd₁₃ : ∀ i : Fin 9, l₁.formPerm i = i ∨ l₃.formPerm i = i)
    (hd₂₃ : ∀ i : Fin 9, l₂.formPerm i = i ∨ l₃.formPerm i = i) :
    fullCycleType ((l₁.formPerm * l₂.formPerm) * l₃.formPerm) = ({5, 2, 2} : Multiset ℕ) := by
  have hc₁ : l₁.formPerm.cycleType = {(l₁.formPerm.support).card} :=
    (List.isCycle_formPerm h₁ (by omega)).cycleType
  have hc₂ : l₂.formPerm.cycleType = {(l₂.formPerm.support).card} :=
    (List.isCycle_formPerm h₂ (by omega)).cycleType
  have hc₃ : l₃.formPerm.cycleType = {(l₃.formPerm.support).card} :=
    (List.isCycle_formPerm h₃ (by omega)).cycleType
  have hcard₁ : (l₁.formPerm.support).card = 5 := by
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
  have hmul : ((l₁.formPerm * l₂.formPerm) * l₃.formPerm).cycleType = {5, 2, 2} := by
    rw [hd₁₂_₃.cycleType_mul, hd₁₂'.cycleType_mul, hc₁, hc₂, hc₃, hcard₁, hcard₂, hcard₃]
    decide
  simp only [fullCycleType, hmul]
  decide

private lemma fullCycleType_4_4 (l₁ l₂ : List (Fin 9))
    (h₁ : l₁.Nodup) (hn₁ : l₁.length = 4)
    (h₂ : l₂.Nodup) (hn₂ : l₂.length = 4)
    (hd : ∀ i : Fin 9, l₁.formPerm i = i ∨ l₂.formPerm i = i) :
    fullCycleType (l₁.formPerm * l₂.formPerm) = ({4, 4, 1} : Multiset ℕ) := by
  have hc₁ : l₁.formPerm.cycleType = {(l₁.formPerm.support).card} :=
    (List.isCycle_formPerm h₁ (by omega)).cycleType
  have hc₂ : l₂.formPerm.cycleType = {(l₂.formPerm.support).card} :=
    (List.isCycle_formPerm h₂ (by omega)).cycleType
  have hcard₁ : (l₁.formPerm.support).card = 4 := by
    rw [List.support_formPerm_of_nodup l₁ h₁ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₁] using hn₁
  have hcard₂ : (l₂.formPerm.support).card = 4 := by
    rw [List.support_formPerm_of_nodup l₂ h₂ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₂] using hn₂
  have hd' : Equiv.Perm.Disjoint l₁.formPerm l₂.formPerm := hd
  have hmul : (l₁.formPerm * l₂.formPerm).cycleType = {4, 4} := by
    rw [hd'.cycleType_mul, hc₁, hc₂, hcard₁, hcard₂]
    rfl
  simp only [fullCycleType, hmul]
  decide

private lemma fullCycleType_4_3_2 (l₁ l₂ l₃ : List (Fin 9))
    (h₁ : l₁.Nodup) (hn₁ : l₁.length = 4)
    (h₂ : l₂.Nodup) (hn₂ : l₂.length = 3)
    (h₃ : l₃.Nodup) (hn₃ : l₃.length = 2)
    (hd₁₂ : ∀ i : Fin 9, l₁.formPerm i = i ∨ l₂.formPerm i = i)
    (hd₁₃ : ∀ i : Fin 9, l₁.formPerm i = i ∨ l₃.formPerm i = i)
    (hd₂₃ : ∀ i : Fin 9, l₂.formPerm i = i ∨ l₃.formPerm i = i) :
    fullCycleType ((l₁.formPerm * l₂.formPerm) * l₃.formPerm) = ({4, 3, 2} : Multiset ℕ) := by
  have hc₁ : l₁.formPerm.cycleType = {(l₁.formPerm.support).card} :=
    (List.isCycle_formPerm h₁ (by omega)).cycleType
  have hc₂ : l₂.formPerm.cycleType = {(l₂.formPerm.support).card} :=
    (List.isCycle_formPerm h₂ (by omega)).cycleType
  have hc₃ : l₃.formPerm.cycleType = {(l₃.formPerm.support).card} :=
    (List.isCycle_formPerm h₃ (by omega)).cycleType
  have hcard₁ : (l₁.formPerm.support).card = 4 := by
    rw [List.support_formPerm_of_nodup l₁ h₁ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₁] using hn₁
  have hcard₂ : (l₂.formPerm.support).card = 3 := by
    rw [List.support_formPerm_of_nodup l₂ h₂ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₂] using hn₂
  have hcard₃ : (l₃.formPerm.support).card = 2 := by
    rw [List.support_formPerm_of_nodup l₃ h₃ (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
    simpa [List.toFinset_card_of_nodup h₃] using hn₃
  have hd₁₂' : Equiv.Perm.Disjoint l₁.formPerm l₂.formPerm := hd₁₂
  have hd₁₂_₃ : Equiv.Perm.Disjoint (l₁.formPerm * l₂.formPerm) l₃.formPerm :=
    Equiv.Perm.Disjoint.mul_left hd₁₃ hd₂₃
  have hmul : ((l₁.formPerm * l₂.formPerm) * l₃.formPerm).cycleType = {4, 3, 2} := by
    rw [hd₁₂_₃.cycleType_mul, hd₁₂'.cycleType_mul, hc₁, hc₂, hc₃, hcard₁, hcard₂, hcard₃]
    decide
  simp only [fullCycleType, hmul]
  decide

private lemma transitive_of_nine_words {x y z : Equiv.Perm (Fin 9)}
    (g0 g1 g2 g3 g4 g5 g6 g7 g8 : Equiv.Perm (Fin 9))
    (h0 : g0 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9))))
    (h1 : g1 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9))))
    (h2 : g2 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9))))
    (h3 : g3 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9))))
    (h4 : g4 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9))))
    (h5 : g5 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9))))
    (h6 : g6 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9))))
    (h7 : g7 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9))))
    (h8 : g8 ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9))))
    (hv : g0 0 = 0 ∧ g1 0 = 1 ∧ g2 0 = 2 ∧ g3 0 = 3 ∧ g4 0 = 4 ∧
          g5 0 = 5 ∧ g6 0 = 6 ∧ g7 0 = 7 ∧ g8 0 = 8) :
    Transitive x y z := by
  have horb : ∀ k : Fin 9, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9))),
      g 0 = k := by
    intro k
    fin_cases k
    · exact ⟨g0, h0, hv.1⟩
    · exact ⟨g1, h1, hv.2.1⟩
    · exact ⟨g2, h2, hv.2.2.1⟩
    · exact ⟨g3, h3, hv.2.2.2.1⟩
    · exact ⟨g4, h4, hv.2.2.2.2.1⟩
    · exact ⟨g5, h5, hv.2.2.2.2.2.1⟩
    · exact ⟨g6, h6, hv.2.2.2.2.2.2.1⟩
    · exact ⟨g7, h7, hv.2.2.2.2.2.2.2.1⟩
    · exact ⟨g8, h8, hv.2.2.2.2.2.2.2.2⟩
  intro i j
  obtain ⟨gi, hgi, hgi0⟩ := horb i
  obtain ⟨gj, hgj, hgj0⟩ := horb j
  refine ⟨gj * gi⁻¹, Subgroup.mul_mem _ hgj (Subgroup.inv_mem _ hgi), ?_⟩
  change gj (gi⁻¹ i) = j
  have hinv : gi⁻¹ i = 0 := by
    rw [← hgi0]
    exact gi.symm_apply_apply 0
  rw [hinv, hgj0]

private lemma realizable_9_0_0_0 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {7, 1, 1} ∧ fullCycleType z = {7, 1, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 1, 7, 6, 5, 4, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 7, 1, 8, 4, 3, 2] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_7 [0, 1, 7, 6, 5, 4, 8] (by decide) (by decide)
  · exact fullCycleType_7 [0, 7, 1, 8, 4, 3, 2] (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (y * (y * (x)))) (y * (y * (x))) (y * (x)) (y * (x * (x * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_9_0_0_1 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {7, 1, 1} ∧ fullCycleType z = {6, 2, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 6, 8, 2, 7, 1, 3] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([1, 3, 8, 6, 5, 4] : List (Fin 9)).formPerm * ([2, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_7 [0, 6, 8, 2, 7, 1, 3] (by decide) (by decide)
  · exact fullCycleType_6_2 [1, 3, 8, 6, 5, 4] [2, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (x)) (x * (y * (x))) (x * (x * (y * (x)))) (y) (y * (x * (x))) (y * (y))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG)))) (hyG) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hyG)) (by decide)

private lemma realizable_9_0_0_2 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {7, 1, 1} ∧ fullCycleType z = {5, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 6, 3, 8, 1, 7, 5] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([1, 5, 4, 6, 7] : List (Fin 9)).formPerm * ([2, 8, 3] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_7 [0, 6, 3, 8, 1, 7, 5] (by decide) (by decide)
  · exact fullCycleType_5_3 [1, 5, 4, 6, 7] [2, 8, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (y)) (x * (y * (y))) (y * (y * (x))) (y) (y * (x)) (y * (y * (y)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hyG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (hyG) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG))) (by decide)

private lemma realizable_9_0_0_3 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {7, 1, 1} ∧ fullCycleType z = {5, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 4, 2, 6, 8, 1, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 2, 8, 6, 5] : List (Fin 9)).formPerm * ([1, 7] : List (Fin 9)).formPerm) * ([3, 4] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_7 [0, 4, 2, 6, 8, 1, 7] (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 2, 8, 6, 5] [1, 7] [3, 4] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y) (x * (y)) (y * (x * (x))) (y * (x)) (y * (y * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_9_0_0_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {7, 1, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 2, 3, 8, 6, 5, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 8, 3, 1] : List (Fin 9)).formPerm * ([2, 7, 5, 4] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_7 [1, 2, 3, 8, 6, 5, 7] (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 8, 3, 1] [2, 7, 5, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (x * (x * (x * (x * (x))))) (y * (y * (x * (x * (x))))) (y * (x * (x * (x * (x * (x)))))) (y * (x * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_9_0_0_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {7, 1, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 7, 8, 2, 3, 6, 4] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 3, 8, 7] : List (Fin 9)).formPerm * ([1, 4, 2] : List (Fin 9)).formPerm) * ([5, 6] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_7 [0, 7, 8, 2, 3, 6, 4] (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 3, 8, 7] [1, 4, 2] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (x * (x * (x * (x * (x))))) (y * (x * (x * (x)))) (y) (y * (y))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (hyG) (Subgroup.mul_mem _ hyG (hyG)) (by decide)

private lemma realizable_9_0_1_1 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {6, 2, 1} ∧ fullCycleType z = {6, 2, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 5, 3, 2, 7, 8] : List (Fin 9)).formPerm * ([1, 4] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([1, 8, 7, 2, 4, 5] : List (Fin 9)).formPerm * ([0, 6] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_6_2 [0, 5, 3, 2, 7, 8] [1, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_6_2 [1, 8, 7, 2, 4, 5] [0, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (y)) (y * (x)) (y) (x * (y)) (y * (x * (x))) (y * (y * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hyG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_9_0_1_2 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {6, 2, 1} ∧ fullCycleType z = {5, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 4, 7, 2, 8, 5] : List (Fin 9)).formPerm * ([0, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([1, 6, 8, 2, 5] : List (Fin 9)).formPerm * ([3, 7, 4] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_6_2 [1, 4, 7, 2, 8, 5] [0, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [1, 6, 8, 2, 5] [3, 7, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x)) (x * (y * (x))) (y) (y * (y * (x))) (y * (x * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (hyG) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (by decide)

private lemma realizable_9_0_1_3 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {6, 2, 1} ∧ fullCycleType z = {5, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 3, 8, 2, 7, 6] : List (Fin 9)).formPerm * ([0, 4] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 7, 2, 6, 5] : List (Fin 9)).formPerm * ([1, 4] : List (Fin 9)).formPerm) * ([3, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_6_2 [1, 3, 8, 2, 7, 6] [0, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 7, 2, 6, 5] [1, 4] [3, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (x)) (y) (x * (y)) (x * (x * (y))) (y * (x * (x))) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_9_0_1_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {6, 2, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 2, 5, 8, 7, 3] : List (Fin 9)).formPerm * ([0, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([1, 6, 2, 3] : List (Fin 9)).formPerm * ([4, 7, 8, 5] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_6_2 [1, 2, 5, 8, 7, 3] [0, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [1, 6, 2, 3] [4, 7, 8, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (x * (x))) (y) (y * (y * (y * (x * (x))))) (y * (y * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (hyG) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_9_0_1_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {6, 2, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 2, 7, 5, 8, 4] : List (Fin 9)).formPerm * ([3, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([2, 4, 6, 7] : List (Fin 9)).formPerm * ([0, 3, 1] : List (Fin 9)).formPerm) * ([5, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_6_2 [1, 2, 7, 5, 8, 4] [3, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [2, 4, 6, 7] [0, 3, 1] [5, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (y * (x * (x)))) (y * (x * (x * (x)))) (y * (x * (x))) (y * (y * (y * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_9_0_2_2 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {5, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([3, 5, 4, 8, 7] : List (Fin 9)).formPerm * ([0, 1, 2] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 6, 3, 1, 2] : List (Fin 9)).formPerm * ([4, 7, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_5_3 [3, 5, 4, 8, 7] [0, 1, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [0, 6, 3, 1, 2] [4, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (x * (x * (x)))) (x * (y * (x * (x * (x))))) (y * (y * (x * (x * (x * (x)))))) (y * (x * (x * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_9_0_2_3 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {5, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 2, 3, 8, 4] : List (Fin 9)).formPerm * ([0, 7, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([1, 6, 5, 8, 3] : List (Fin 9)).formPerm * ([0, 7] : List (Fin 9)).formPerm) * ([2, 4] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_5_3 [1, 2, 3, 8, 4] [0, 7, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [1, 6, 5, 8, 3] [0, 7] [2, 4] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (x * (x * (x * (x * (x))))) (y * (y)) (y) (y * (x * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (hyG)) (hyG) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_9_0_2_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 8, 7, 2, 6] : List (Fin 9)).formPerm * ([0, 4, 3] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 2, 6, 5] : List (Fin 9)).formPerm * ([1, 3, 7, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_5_3 [1, 8, 7, 2, 6] [0, 4, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 2, 6, 5] [1, 3, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (y)) (y) (x * (y)) (y * (x * (x))) (y * (y * (x))) (y * (x))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hyG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (by decide)

private lemma realizable_9_0_2_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 8, 3, 1, 7] : List (Fin 9)).formPerm * ([2, 5, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 5, 4, 8] : List (Fin 9)).formPerm * ([2, 3, 6] : List (Fin 9)).formPerm) * ([1, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_5_3 [0, 8, 3, 1, 7] [2, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 5, 4, 8] [2, 3, 6] [1, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (y)) (x * (y * (y))) (y * (x * (x))) (x * (y * (x * (x)))) (y * (x)) (y)
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hyG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (hxG)) (hyG) (by decide)

private lemma realizable_9_0_3_3 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {5, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([0, 4, 8, 3, 6] : List (Fin 9)).formPerm * ([1, 5] : List (Fin 9)).formPerm) * ([2, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 3, 7, 2, 5] : List (Fin 9)).formPerm * ([1, 6] : List (Fin 9)).formPerm) * ([4, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 4, 8, 3, 6] [1, 5] [2, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 3, 7, 2, 5] [1, 6] [4, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y) (y * (x)) (x * (y * (x))) (y * (x * (x))) (y * (y))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (hyG) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hyG)) (by decide)

private lemma realizable_9_0_3_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([1, 4, 2, 3, 8] : List (Fin 9)).formPerm * ([0, 7] : List (Fin 9)).formPerm) * ([5, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 5, 1, 7] : List (Fin 9)).formPerm * ([2, 8, 3, 4] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_5_2_2 [1, 4, 2, 3, 8] [0, 7] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 5, 1, 7] [2, 8, 3, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x)) (x * (y * (x))) (x * (x * (y * (x)))) (y) (y * (x * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG)))) (hyG) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_9_0_3_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([1, 2, 7, 4, 5] : List (Fin 9)).formPerm * ([0, 3] : List (Fin 9)).formPerm) * ([6, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 8, 6, 4] : List (Fin 9)).formPerm * ([2, 5, 7] : List (Fin 9)).formPerm) * ([1, 3] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_5_2_2 [1, 2, 7, 4, 5] [0, 3] [6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 8, 6, 4] [2, 5, 7] [1, 3] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y) (x * (y)) (x * (x * (y))) (x * (x * (x * (y)))) (y * (x * (x))) (y * (x * (x * (x * (y)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))))) (by decide)

private lemma realizable_9_0_4_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {4, 4, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 2, 5, 4] : List (Fin 9)).formPerm * ([3, 7, 6, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 7, 3, 1] : List (Fin 9)).formPerm * ([2, 4, 8, 6] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_4_4 [1, 2, 5, 4] [3, 7, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 7, 3, 1] [2, 4, 8, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (x * (x))) (x * (y * (x * (x)))) (y * (x * (x * (x)))) (y * (x * (y * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_9_0_4_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {4, 4, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 2, 4, 8] : List (Fin 9)).formPerm * ([1, 3, 7, 5] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 6, 7, 3] : List (Fin 9)).formPerm * ([1, 8, 4] : List (Fin 9)).formPerm) * ([2, 5] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 2, 4, 8] [1, 3, 7, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 6, 7, 3] [1, 8, 4] [2, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (y) (y * (x)) (y * (y)) (x * (y * (y))) (x * (x * (y * (y)))) (y * (y * (x))) (y * (y * (y)))
      (Subgroup.one_mem _) (hxG) (hyG) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hyG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hyG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG))) (by decide)

private lemma realizable_9_0_5_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {7, 1, 1} ∧ fullCycleType y = {4, 3, 2} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([1, 7, 8, 4] : List (Fin 9)).formPerm * ([0, 3, 5] : List (Fin 9)).formPerm) * ([2, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([1, 5, 8, 7] : List (Fin 9)).formPerm * ([0, 2, 4] : List (Fin 9)).formPerm) * ([3, 6] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_7 [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  · exact fullCycleType_4_3_2 [1, 7, 8, 4] [0, 3, 5] [2, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [1, 5, 8, 7] [0, 2, 4] [3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y) (x * (y)) (y * (y)) (y * (x * (x))) (y * (x)) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_9_1_1_1 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {6, 2, 1} ∧ fullCycleType z = {6, 2, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 5, 4, 8, 2, 6] : List (Fin 9)).formPerm * ([3, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([2, 6, 3, 8, 4, 7] : List (Fin 9)).formPerm * ([0, 1] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_6_2 [1, 5, 4, 8, 2, 6] [3, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_6_2 [2, 6, 3, 8, 4, 7] [0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (y * (x))) (y * (x)) (y * (x * (x))) (y * (x * (x * (x)))) (y * (y * (y * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG)))) (by decide)

private lemma realizable_9_1_1_2 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {6, 2, 1} ∧ fullCycleType z = {5, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 2, 3, 7, 6, 4] : List (Fin 9)).formPerm * ([5, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 8, 5, 6, 3] : List (Fin 9)).formPerm * ([1, 4, 2] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_6_2 [0, 2, 3, 7, 6, 4] [5, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [0, 8, 5, 6, 3] [1, 4, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (y) (x * (y)) (x * (x * (y))) (x * (x * (x * (y)))) (x * (y * (x * (y)))) (y * (x * (y))) (y * (x * (x * (x * (y)))))
      (Subgroup.one_mem _) (hxG) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG)))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hyG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))))) (by decide)

private lemma realizable_9_1_1_3 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {6, 2, 1} ∧ fullCycleType z = {5, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 3, 8, 2, 7, 4] : List (Fin 9)).formPerm * ([5, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 6, 2, 1, 4] : List (Fin 9)).formPerm * ([3, 8] : List (Fin 9)).formPerm) * ([5, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_6_2 [0, 3, 8, 2, 7, 4] [5, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 6, 2, 1, 4] [3, 8] [5, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y) (x * (y)) (x * (x * (y))) (x * (y * (x * (x)))) (y * (x * (x))) (y * (y))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hyG)) (by decide)

private lemma realizable_9_1_1_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {6, 2, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 2, 6, 5, 8, 1] : List (Fin 9)).formPerm * ([4, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 6, 4, 3] : List (Fin 9)).formPerm * ([2, 8, 5, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_6_2 [0, 2, 6, 5, 8, 1] [4, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 6, 4, 3] [2, 8, 5, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (y) (x * (y)) (x * (x * (y))) (y * (y * (y))) (y * (y)) (x * (y * (y))) (y * (y * (y * (y))))
      (Subgroup.one_mem _) (hxG) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG))) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hyG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG)))) (by decide)

private lemma realizable_9_1_1_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {6, 2, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 3, 7, 2, 4, 8] : List (Fin 9)).formPerm * ([1, 5] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 1, 8, 4] : List (Fin 9)).formPerm * ([3, 7, 6] : List (Fin 9)).formPerm) * ([2, 5] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_6_2 [0, 3, 7, 2, 4, 8] [1, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 1, 8, 4] [3, 7, 6] [2, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y) (x * (y)) (y * (x)) (x * (y * (y))) (y * (y)) (y * (x * (y)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hyG))) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hyG))) (by decide)

private lemma realizable_9_1_2_2 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {5, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 5, 4, 2, 3] : List (Fin 9)).formPerm * ([0, 6, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 1, 8, 6, 7] : List (Fin 9)).formPerm * ([2, 3, 4] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [1, 5, 4, 2, 3] [0, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [0, 1, 8, 6, 7] [2, 3, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (y * (x))) (y * (x)) (y) (x * (y)) (y * (y))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (hyG)) (by decide)

private lemma realizable_9_1_2_3 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {5, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([3, 4, 7, 5, 6] : List (Fin 9)).formPerm * ([0, 1, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 7, 5, 3, 2] : List (Fin 9)).formPerm * ([1, 8] : List (Fin 9)).formPerm) * ([4, 6] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [3, 4, 7, 5, 6] [0, 1, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 7, 5, 3, 2] [1, 8] [4, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (x * (x * (x * (x * (x))))) (y * (x * (x * (x * (x * (x)))))) (y * (x * (x * (x * (x))))) (y * (x))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (hxG)) (by decide)

private lemma realizable_9_1_2_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 8, 3, 7, 4] : List (Fin 9)).formPerm * ([1, 5, 2] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 1, 4, 8] : List (Fin 9)).formPerm * ([3, 5, 7, 6] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [0, 8, 3, 7, 4] [1, 5, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 1, 4, 8] [3, 5, 7, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (y)) (x * (y * (y))) (y * (x)) (x * (y * (y * (y)))) (y * (y * (y))) (y)
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hyG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG))) (hyG) (by decide)

private lemma realizable_9_1_2_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 2, 6, 5, 8] : List (Fin 9)).formPerm * ([1, 3, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([1, 8, 5, 4] : List (Fin 9)).formPerm * ([0, 6, 3] : List (Fin 9)).formPerm) * ([2, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [0, 2, 6, 5, 8] [1, 3, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [1, 8, 5, 4] [0, 6, 3] [2, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (y) (y * (x)) (x * (y * (x))) (y * (y * (y))) (y * (y)) (y * (y * (x))) (y * (y * (y * (y))))
      (Subgroup.one_mem _) (hxG) (hyG) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG))) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG)))) (by decide)

private lemma realizable_9_1_3_3 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {5, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([0, 1, 3, 7, 4] : List (Fin 9)).formPerm * ([2, 6] : List (Fin 9)).formPerm) * ([5, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 8, 5, 7, 2] : List (Fin 9)).formPerm * ([1, 4] : List (Fin 9)).formPerm) * ([3, 6] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 1, 3, 7, 4] [2, 6] [5, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 8, 5, 7, 2] [1, 4] [3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (x)) (x * (y * (x))) (x * (x * (y * (x)))) (y * (x * (x))) (y * (y * (x))) (y * (x * (x * (y * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))))) (by decide)

private lemma realizable_9_1_3_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([0, 6, 7, 2, 5] : List (Fin 9)).formPerm * ([1, 3] : List (Fin 9)).formPerm) * ([4, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 2, 3, 7] : List (Fin 9)).formPerm * ([1, 5, 8, 4] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 6, 7, 2, 5] [1, 3] [4, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 2, 3, 7] [1, 5, 8, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (x)) (x * (y * (x))) (y * (x * (x))) (y) (x * (y)) (y * (x * (y * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG)))) (by decide)

private lemma realizable_9_1_3_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([0, 1, 3, 7, 5] : List (Fin 9)).formPerm * ([2, 6] : List (Fin 9)).formPerm) * ([4, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([1, 5, 8, 4] : List (Fin 9)).formPerm * ([0, 7, 2] : List (Fin 9)).formPerm) * ([3, 6] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 1, 3, 7, 5] [2, 6] [4, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [1, 5, 8, 4] [0, 7, 2] [3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (x)) (x * (y * (x))) (x * (x * (y * (x)))) (y * (x * (x))) (y * (y * (x))) (y * (x * (y * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG)))) (by decide)

private lemma realizable_9_1_4_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {4, 4, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 1, 7, 8] : List (Fin 9)).formPerm * ([2, 4, 3, 5] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 3, 5, 2] : List (Fin 9)).formPerm * ([1, 8, 7, 6] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 1, 7, 8] [2, 4, 3, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 3, 5, 2] [1, 8, 7, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x * (x))) (y * (x * (x * (x)))) (x * (y * (x))) (y * (x)) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_9_1_4_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {4, 4, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 3, 4, 2] : List (Fin 9)).formPerm * ([1, 6, 8, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 5, 3, 4] : List (Fin 9)).formPerm * ([1, 2, 7] : List (Fin 9)).formPerm) * ([6, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 3, 4, 2] [1, 6, 8, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 5, 3, 4] [1, 2, 7] [6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y) (x * (y)) (x * (x * (y))) (y * (x)) (x * (y * (x))) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_9_1_5_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {6, 2, 1} ∧ fullCycleType y = {4, 3, 2} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4, 5] : List (Fin 9)).formPerm * ([6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([0, 3, 4, 8] : List (Fin 9)).formPerm * ([1, 5, 7] : List (Fin 9)).formPerm) * ([2, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 1, 8, 4] : List (Fin 9)).formPerm * ([3, 6, 5] : List (Fin 9)).formPerm) * ([2, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_6_2 [0, 1, 2, 3, 4, 5] [6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 3, 4, 8] [1, 5, 7] [2, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 1, 8, 4] [3, 6, 5] [2, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y) (x * (y)) (y * (x)) (y * (x * (x))) (y * (y * (x))) (y * (x * (y)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hyG))) (by decide)

private lemma realizable_9_2_2_2 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 3, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {5, 3, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([1, 7, 5, 3, 8] : List (Fin 9)).formPerm * ([0, 4, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([1, 6, 7, 4, 5] : List (Fin 9)).formPerm * ([2, 8, 3] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_3 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [1, 7, 5, 3, 8] [0, 4, 6] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [1, 6, 7, 4, 5] [2, 8, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y) (x * (y * (x))) (y * (y)) (y * (x)) (y * (x * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (hyG) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_9_2_2_3 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 3, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {5, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 6, 8, 5, 3] : List (Fin 9)).formPerm * ([1, 7, 4] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([1, 3, 2, 4, 5] : List (Fin 9)).formPerm * ([0, 7] : List (Fin 9)).formPerm) * ([6, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_3 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [0, 6, 8, 5, 3] [1, 7, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [1, 3, 2, 4, 5] [0, 7] [6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (y * (x))) (x * (y * (x))) (y) (y * (x)) (y * (y))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (hyG) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (hyG)) (by decide)

private lemma realizable_9_2_2_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 3, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 5, 4, 8, 6] : List (Fin 9)).formPerm * ([1, 7, 2] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 5, 1, 6] : List (Fin 9)).formPerm * ([3, 7, 8, 4] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_3 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [0, 5, 4, 8, 6] [1, 7, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 5, 1, 6] [3, 7, 8, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (y)) (y) (x * (y)) (y * (x)) (y * (y * (y)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hyG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG))) (by decide)

private lemma realizable_9_2_2_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 3, 1} ∧ fullCycleType y = {5, 3, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 5, 6, 1, 3] : List (Fin 9)).formPerm * ([2, 8, 4] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 8, 2, 6] : List (Fin 9)).formPerm * ([1, 3, 4] : List (Fin 9)).formPerm) * ([5, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_3 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_3 [0, 5, 6, 1, 3] [2, 8, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 8, 2, 6] [1, 3, 4] [5, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (x)) (x * (y * (x))) (y) (x * (y)) (x * (x * (y))) (y * (x * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (by decide)

private lemma realizable_9_2_3_3 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 3, 1} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {5, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([1, 4, 8, 3, 7] : List (Fin 9)).formPerm * ([0, 5] : List (Fin 9)).formPerm) * ([2, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 1, 5, 3, 6] : List (Fin 9)).formPerm * ([2, 7] : List (Fin 9)).formPerm) * ([4, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_3 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [1, 4, 8, 3, 7] [0, 5] [2, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 1, 5, 3, 6] [2, 7] [4, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x)) (y) (x * (y)) (x * (x * (y))) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_9_2_3_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 3, 1} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([1, 4, 8, 2, 3] : List (Fin 9)).formPerm * ([0, 6] : List (Fin 9)).formPerm) * ([5, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 1, 6, 7] : List (Fin 9)).formPerm * ([2, 3, 8, 4] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_3 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [1, 4, 8, 2, 3] [0, 6] [5, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 1, 6, 7] [2, 3, 8, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x)) (x * (x * (y))) (y) (x * (y)) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_9_2_3_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 3, 1} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([0, 7, 5, 1, 8] : List (Fin 9)).formPerm * ([2, 4] : List (Fin 9)).formPerm) * ([3, 6] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([3, 4, 6, 7] : List (Fin 9)).formPerm * ([0, 2, 5] : List (Fin 9)).formPerm) * ([1, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_3 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 7, 5, 1, 8] [2, 4] [3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [3, 4, 6, 7] [0, 2, 5] [1, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x * (x))) (x * (y)) (x * (x * (y))) (y) (y * (x))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (hyG) (Subgroup.mul_mem _ hyG (hxG)) (by decide)

private lemma realizable_9_2_4_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 3, 1} ∧ fullCycleType y = {4, 4, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 5, 4, 1] : List (Fin 9)).formPerm * ([2, 6, 8, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 5, 8, 6] : List (Fin 9)).formPerm * ([2, 4, 3, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_3 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 5, 4, 1] [2, 6, 8, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 5, 8, 6] [2, 4, 3, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (y)) (y) (x * (y)) (x * (x * (y))) (y * (x * (y)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hyG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hyG))) (by decide)

private lemma realizable_9_2_4_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 3, 1} ∧ fullCycleType y = {4, 4, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 8, 4, 5] : List (Fin 9)).formPerm * ([1, 2, 7, 3] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([1, 5, 2, 3] : List (Fin 9)).formPerm * ([4, 7, 6] : List (Fin 9)).formPerm) * ([0, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_3 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 8, 4, 5] [1, 2, 7, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [1, 5, 2, 3] [4, 7, 6] [0, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (y)) (y * (y * (y))) (x * (y * (y * (y)))) (y * (x * (x))) (y)
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (hyG) (by decide)

private lemma realizable_9_2_5_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 3, 1} ∧ fullCycleType y = {4, 3, 2} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([0, 2, 4, 5] : List (Fin 9)).formPerm * ([1, 7, 3] : List (Fin 9)).formPerm) * ([6, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([4, 7, 8, 6] : List (Fin 9)).formPerm * ([0, 2, 3] : List (Fin 9)).formPerm) * ([1, 5] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_3 [0, 1, 2, 3, 4] [5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 2, 4, 5] [1, 7, 3] [6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [4, 7, 8, 6] [0, 2, 3] [1, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (y) (x * (y)) (y * (y)) (x * (y * (x))) (x * (x * (y * (x)))) (y * (x)) (y * (x * (x * (y * (x)))))
      (Subgroup.one_mem _) (hxG) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG)))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))))) (by decide)

private lemma realizable_9_3_3_3 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 2, 2} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {5, 2, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := (([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6] : List (Fin 9)).formPerm) * ([7, 8] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([0, 1, 5, 2, 6] : List (Fin 9)).formPerm * ([3, 8] : List (Fin 9)).formPerm) * ([4, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 7, 3, 5, 2] : List (Fin 9)).formPerm * ([1, 6] : List (Fin 9)).formPerm) * ([4, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_2_2 [0, 1, 2, 3, 4] [5, 6] [7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 1, 5, 2, 6] [3, 8] [4, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 7, 3, 5, 2] [1, 6] [4, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (x)) (y * (x * (x))) (y * (x * (x * (x * (x))))) (y * (x * (x * (x))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (by decide)

private lemma realizable_9_3_3_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 2, 2} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := (([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6] : List (Fin 9)).formPerm) * ([7, 8] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([2, 5, 3, 6, 7] : List (Fin 9)).formPerm * ([0, 1] : List (Fin 9)).formPerm) * ([4, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 8, 6, 2] : List (Fin 9)).formPerm * ([3, 7, 4, 5] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_2_2 [0, 1, 2, 3, 4] [5, 6] [7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [2, 5, 3, 6, 7] [0, 1] [4, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 8, 6, 2] [3, 7, 4, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (x * (x * (x)))) (y * (x * (x))) (y * (x * (x * (x)))) (y * (y * (x * (x * (x))))) (y * (x * (x * (x * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))))) (by decide)

private lemma realizable_9_3_3_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 2, 2} ∧ fullCycleType y = {5, 2, 2} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := (([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6] : List (Fin 9)).formPerm) * ([7, 8] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([0, 1, 3, 8, 6] : List (Fin 9)).formPerm * ([2, 7] : List (Fin 9)).formPerm) * ([4, 5] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 5, 8, 2] : List (Fin 9)).formPerm * ([1, 6, 4] : List (Fin 9)).formPerm) * ([3, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_2_2 [0, 1, 2, 3, 4] [5, 6] [7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_5_2_2 [0, 1, 3, 8, 6] [2, 7] [4, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 5, 8, 2] [1, 6, 4] [3, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (x)) (x * (y * (x))) (y * (x * (y * (x)))) (y * (y * (y * (x)))) (y * (x * (x))) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_9_3_4_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 2, 2} ∧ fullCycleType y = {4, 4, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := (([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6] : List (Fin 9)).formPerm) * ([7, 8] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 1, 4, 8] : List (Fin 9)).formPerm * ([2, 7, 5, 3] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 1, 8, 2] : List (Fin 9)).formPerm * ([4, 5, 6, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_2_2 [0, 1, 2, 3, 4] [5, 6] [7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 1, 4, 8] [2, 7, 5, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 1, 8, 2] [4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (x)) (y * (y * (x * (x)))) (x * (y * (y * (x * (x))))) (y * (x * (x))) (y * (y * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (by decide)

private lemma realizable_9_3_4_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 2, 2} ∧ fullCycleType y = {4, 4, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := (([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6] : List (Fin 9)).formPerm) * ([7, 8] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 7, 2, 5] : List (Fin 9)).formPerm * ([1, 6, 4, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([0, 6, 2, 8] : List (Fin 9)).formPerm * ([3, 7, 4] : List (Fin 9)).formPerm) * ([1, 5] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_2_2 [0, 1, 2, 3, 4] [5, 6] [7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 7, 2, 5] [1, 6, 4, 8] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [0, 6, 2, 8] [3, 7, 4] [1, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (y * (x))) (y * (x * (x))) (y * (x)) (y) (x * (y))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hxG)) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (by decide)

private lemma realizable_9_3_5_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {5, 2, 2} ∧ fullCycleType y = {4, 3, 2} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := (([0, 1, 2, 3, 4] : List (Fin 9)).formPerm * ([5, 6] : List (Fin 9)).formPerm) * ([7, 8] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([1, 6, 7, 4] : List (Fin 9)).formPerm * ([0, 2, 5] : List (Fin 9)).formPerm) * ([3, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([2, 4, 8, 6] : List (Fin 9)).formPerm * ([0, 7, 3] : List (Fin 9)).formPerm) * ([1, 5] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_5_2_2 [0, 1, 2, 3, 4] [5, 6] [7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [1, 6, 7, 4] [0, 2, 5] [3, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [2, 4, 8, 6] [0, 7, 3] [1, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (y) (x * (y)) (x * (x * (y))) (y * (y)) (y * (x)) (y * (y * (x))) (y * (x * (y)))
      (Subgroup.one_mem _) (hxG) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hyG))) (Subgroup.mul_mem _ hyG (hyG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hyG))) (by decide)

private lemma realizable_9_4_4_4 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {4, 4, 1} ∧ fullCycleType y = {4, 4, 1} ∧ fullCycleType z = {4, 4, 1} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3] : List (Fin 9)).formPerm * ([4, 5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 6, 7, 8] : List (Fin 9)).formPerm * ([1, 3, 4, 2] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := ([0, 1, 8, 7] : List (Fin 9)).formPerm * ([3, 4, 6, 5] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_4_4 [0, 1, 2, 3] [4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 6, 7, 8] [1, 3, 4, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 1, 8, 7] [3, 4, 6, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (x)) (y * (y * (x))) (x * (y * (y * (x)))) (y) (x * (y)) (y * (x * (y)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG)))) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hyG))) (by decide)

private lemma realizable_9_4_4_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {4, 4, 1} ∧ fullCycleType y = {4, 4, 1} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3] : List (Fin 9)).formPerm * ([4, 5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := ([0, 5, 8, 4] : List (Fin 9)).formPerm * ([1, 6, 2, 7] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([1, 4, 2, 7] : List (Fin 9)).formPerm * ([0, 3, 6] : List (Fin 9)).formPerm) * ([5, 8] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_4_4 [0, 1, 2, 3] [4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_4 [0, 5, 8, 4] [1, 6, 2, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [1, 4, 2, 7] [0, 3, 6] [5, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (y * (y * (y))) (y) (y * (x)) (y * (x * (x))) (y * (y))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hyG))) (hyG) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hyG (hyG)) (by decide)

private lemma realizable_9_4_5_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {4, 4, 1} ∧ fullCycleType y = {4, 3, 2} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := ([0, 1, 2, 3] : List (Fin 9)).formPerm * ([4, 5, 6, 7] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([2, 3, 6, 4] : List (Fin 9)).formPerm * ([0, 1, 7] : List (Fin 9)).formPerm) * ([5, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([1, 7, 3, 4] : List (Fin 9)).formPerm * ([5, 6, 8] : List (Fin 9)).formPerm) * ([0, 2] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_4_4 [0, 1, 2, 3] [4, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [2, 3, 6, 4] [0, 1, 7] [5, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [1, 7, 3, 4] [5, 6, 8] [0, 2] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (x * (x * (x))) (x * (y * (x))) (x * (x * (y * (x)))) (y * (x * (x * (x)))) (y * (x)) (y * (x * (x * (y * (x)))))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (hxG))))) (by decide)

private lemma realizable_9_5_5_5 :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = {4, 3, 2} ∧ fullCycleType y = {4, 3, 2} ∧ fullCycleType z = {4, 3, 2} ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let x : Equiv.Perm (Fin 9) := (([0, 1, 2, 3] : List (Fin 9)).formPerm * ([4, 5, 6] : List (Fin 9)).formPerm) * ([7, 8] : List (Fin 9)).formPerm
  let y : Equiv.Perm (Fin 9) := (([1, 3, 4, 7] : List (Fin 9)).formPerm * ([0, 5, 6] : List (Fin 9)).formPerm) * ([2, 8] : List (Fin 9)).formPerm
  let z : Equiv.Perm (Fin 9) := (([3, 8, 4, 5] : List (Fin 9)).formPerm * ([0, 1, 6] : List (Fin 9)).formPerm) * ([2, 7] : List (Fin 9)).formPerm
  let G := Subgroup.closure ({x, y, z} : Set (Equiv.Perm (Fin 9)))
  have hxG : x ∈ G := Subgroup.subset_closure (by simp)
  have hyG : y ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨x, y, z, ?_, ?_, ?_, Equiv.ext (fun i => by fin_cases i <;> decide), ?_⟩
  · exact fullCycleType_4_3_2 [0, 1, 2, 3] [4, 5, 6] [7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [1, 3, 4, 7] [0, 5, 6] [2, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fullCycleType_4_3_2 [3, 8, 4, 5] [0, 1, 6] [2, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact transitive_of_nine_words
      (1) (x) (x * (x)) (y * (x)) (y * (y * (x))) (y) (x * (y)) (x * (y * (x * (x)))) (y * (x * (x)))
      (Subgroup.one_mem _) (hxG) (Subgroup.mul_mem _ hxG (hxG)) (Subgroup.mul_mem _ hyG (hxG)) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hyG (hxG))) (hyG) (Subgroup.mul_mem _ hxG (hyG)) (Subgroup.mul_mem _ hxG (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG)))) (Subgroup.mul_mem _ hyG (Subgroup.mul_mem _ hxG (hxG))) (by decide)

private lemma realizable_9_sorted (i j k : Fin 6) :
    i ≤ j → j ≤ k →
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = (match i with | 0 => {7, 1, 1} | 1 => {6, 2, 1} | 2 => {5, 3, 1} | 3 => {5, 2, 2} | 4 => {4, 4, 1} | 5 => {4, 3, 2}) ∧
      fullCycleType y = (match j with | 0 => {7, 1, 1} | 1 => {6, 2, 1} | 2 => {5, 3, 1} | 3 => {5, 2, 2} | 4 => {4, 4, 1} | 5 => {4, 3, 2}) ∧
      fullCycleType z = (match k with | 0 => {7, 1, 1} | 1 => {6, 2, 1} | 2 => {5, 3, 1} | 3 => {5, 2, 2} | 4 => {4, 4, 1} | 5 => {4, 3, 2}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  intro hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd hij (by decide)
    | exact absurd hjk (by decide)
    | exact realizable_9_0_0_0
    | exact realizable_9_0_0_1
    | exact realizable_9_0_0_2
    | exact realizable_9_0_0_3
    | exact realizable_9_0_0_4
    | exact realizable_9_0_0_5
    | exact realizable_9_0_1_1
    | exact realizable_9_0_1_2
    | exact realizable_9_0_1_3
    | exact realizable_9_0_1_4
    | exact realizable_9_0_1_5
    | exact realizable_9_0_2_2
    | exact realizable_9_0_2_3
    | exact realizable_9_0_2_4
    | exact realizable_9_0_2_5
    | exact realizable_9_0_3_3
    | exact realizable_9_0_3_4
    | exact realizable_9_0_3_5
    | exact realizable_9_0_4_4
    | exact realizable_9_0_4_5
    | exact realizable_9_0_5_5
    | exact realizable_9_1_1_1
    | exact realizable_9_1_1_2
    | exact realizable_9_1_1_3
    | exact realizable_9_1_1_4
    | exact realizable_9_1_1_5
    | exact realizable_9_1_2_2
    | exact realizable_9_1_2_3
    | exact realizable_9_1_2_4
    | exact realizable_9_1_2_5
    | exact realizable_9_1_3_3
    | exact realizable_9_1_3_4
    | exact realizable_9_1_3_5
    | exact realizable_9_1_4_4
    | exact realizable_9_1_4_5
    | exact realizable_9_1_5_5
    | exact realizable_9_2_2_2
    | exact realizable_9_2_2_3
    | exact realizable_9_2_2_4
    | exact realizable_9_2_2_5
    | exact realizable_9_2_3_3
    | exact realizable_9_2_3_4
    | exact realizable_9_2_3_5
    | exact realizable_9_2_4_4
    | exact realizable_9_2_4_5
    | exact realizable_9_2_5_5
    | exact realizable_9_3_3_3
    | exact realizable_9_3_3_4
    | exact realizable_9_3_3_5
    | exact realizable_9_3_4_4
    | exact realizable_9_3_4_5
    | exact realizable_9_3_5_5
    | exact realizable_9_4_4_4
    | exact realizable_9_4_4_5
    | exact realizable_9_4_5_5
    | exact realizable_9_5_5_5

private lemma realizable_9_any (i j k : Fin 6) :
    ∃ x y z : Equiv.Perm (Fin 9),
      fullCycleType x = (match i with | 0 => {7, 1, 1} | 1 => {6, 2, 1} | 2 => {5, 3, 1} | 3 => {5, 2, 2} | 4 => {4, 4, 1} | 5 => {4, 3, 2}) ∧
      fullCycleType y = (match j with | 0 => {7, 1, 1} | 1 => {6, 2, 1} | 2 => {5, 3, 1} | 3 => {5, 2, 2} | 4 => {4, 4, 1} | 5 => {4, 3, 2}) ∧
      fullCycleType z = (match k with | 0 => {7, 1, 1} | 1 => {6, 2, 1} | 2 => {5, 3, 1} | 3 => {5, 2, 2} | 4 => {4, 4, 1} | 5 => {4, 3, 2}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases le_total i j with hij | hji
  · rcases le_total j k with hjk | hkj
    · exact realizable_9_sorted i j k hij hjk
    · rcases le_total i k with hik | hki
      · apply realizable_swap_ab; apply realizable_cycle
        exact realizable_9_sorted i k j hik hkj
      · apply realizable_cycle; apply realizable_cycle
        exact realizable_9_sorted k i j hki hij
  · rcases le_total i k with hik | hki
    · apply realizable_swap_ab
      exact realizable_9_sorted j i k hji hik
    · rcases le_total j k with hjk | hkj
      · apply realizable_cycle
        exact realizable_9_sorted j k i hjk hki
      · apply realizable_cycle; apply realizable_swap_ab
        exact realizable_9_sorted k j i hkj hji

/-- Genus-1 torus covers with degree d >= 10: a.card + b.card + c.card = d and c.card + 6 <= d. -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d →
    c.card + 6 ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Higher-genus covers (h >= 2): 11 <= d, 7 + 2 * h <= d,
a.card + b.card + c.card + 2 * h = d + 2, and c.card + 4 + 2 * h <= d. -/
def H2 : Prop :=
  ∀ (d h : ℕ), 2 ≤ h → 11 ≤ d → 7 + 2 * h ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card + 2 * h = d + 2 →
    a.card + b.card + c.card + 2 ≤ d →
    c.card + 4 + 2 * h ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1.H2 := by
  intro h1 h2 d h hh1 hd9 hdeg a b c ha hb hc ha3 hab hbc hsum hle hal hbl hcl hlcm
  by_cases hd_eq : d = 9
  · subst hd_eq
    have hh_eq : h = 1 := by omega
    have hca : a.card = 3 := by omega
    have hcb : b.card = 3 := by omega
    have hcc : c.card = 3 := by omega
    obtain ⟨i, rfl⟩ := branch_nine_card_three_eq ha hca
    obtain ⟨j, rfl⟩ := branch_nine_card_three_eq hb hcb
    obtain ⟨k, rfl⟩ := branch_nine_card_three_eq hc hcc
    exact realizable_9_any i j k
  · have hd10 : 10 ≤ d := by omega
    by_cases hh_eq : h = 1
    · subst hh_eq
      exact h1 d hd10 a b c ha hb hc ha3 hab hbc (by omega) (by omega) hal hbl hcl hlcm
    · have hh2 : 2 ≤ h := by omega
      have hd11 : 11 ≤ d := by omega
      exact h2 d h hh2 hd11 hdeg a b c ha hb hc ha3 hab hbc hsum (by omega) (by omega)
        hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R1
