import OMAStatements.S_mo_119023
open Finset

namespace PolygonTriangulations
open OMA.S_mo_119023

def combine (k : ℕ) (A B : Finset Tri) : Finset Tri :=
  (A ×ˢ B).map ⟨fun q => Tri.split k q.1 q.2, by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h⟩

@[simp] private theorem mem_combine {t : Tri} {k : ℕ} {A B : Finset Tri} :
    t ∈ combine k A B ↔ ∃ a ∈ A, ∃ b ∈ B, Tri.split k a b = t := by
  simp [combine, mem_map, Prod.exists, and_assoc]
  aesop

noncomputable def trees (p : ℕ → Point) (i j : ℕ) : Finset Tri :=
  if _h : i+1 < j then
    (Finset.Ioo i j).attach.biUnion (fun k =>
      if 0 < orient (p i) (p k.1) (p j) then
        combine k.1 (trees p i k.1) (trees p k.1 j) else ∅)
  else if j = i+1 then {.edge} else ∅
termination_by j-i
decreasing_by all_goals have hk := mem_Ioo.1 k.2; omega

lemma mem_trees (p : ℕ → Point) (i j : ℕ) (t : Tri) :
    t ∈ trees p i j ↔ Fits p i j t := by
  unfold trees
  split_ifs with h h₀
  · simp only [mem_biUnion, mem_attach, true_and, Subtype.exists,
      mem_Ioo]
    cases t with
    | edge =>
      simp [Fits, apply_ite (fun s : Finset Tri => Tri.edge ∈ s)]
      omega
    | split k a b =>
      simp [Fits, apply_ite (fun s : Finset Tri => Tri.split k a b ∈ s)]
      constructor
      · rintro ⟨hs, ha, hb, hl, hr⟩
        exact ⟨hl, hr, hs, (mem_trees p i k a).1 ha, (mem_trees p k j b).1 hb⟩
      · rintro ⟨hl, hr, hs, ha, hb⟩
        exact ⟨hs, (mem_trees p i k a).2 ha, (mem_trees p k j b).2 hb, hl, hr⟩
  · cases t <;> simp_all [Fits]
  · cases t <;> simp_all [Fits]
    omega
termination_by j-i
decreasing_by all_goals omega

lemma counts_trees (n : ℕ) (p : ℕ → Point) :
    Counts n p (fun i j => (trees p i j).card) := by
  classical
  constructor
  · intro i hi
    change (trees p i (i+1)).card = 1
    rw [trees]
    simp
  · intro i j hij hj
    change (trees p i j).card = _
    rw [trees, dif_pos hij, card_biUnion]
    · symm
      rw [← sum_attach (Finset.Ioo i j)]
      apply sum_congr rfl
      intro k hk
      by_cases hs : 0 < orient (p i) (p k.1) (p j)
      · simp [hs, combine]
      · simp [hs]
    · intro a ha b hb hab
      apply disjoint_left.2
      intro t ht hu
      dsimp only at ht hu
      split_ifs at ht hu <;> try simp_all only [notMem_empty]
      rcases mem_combine.1 ht with ⟨x, hx, y, hy, rfl⟩
      rcases mem_combine.1 hu with ⟨u, hu, v, hv, he⟩
      exact hab (Subtype.ext (Tri.split.inj he).1.symm)

lemma counts_unique {n : ℕ} {p : ℕ → Point} {C : ℕ → ℕ → ℕ}
    (hc : Counts n p C) (i j : ℕ) (hij : i < j) (hj : j < n) :
    C i j = (trees p i j).card := by
  have ht := counts_trees n p
  by_cases h : i+1 < j
  · have htree := ht.2 i j h hj
    dsimp only at htree
    rw [hc.2 i j h hj, htree]
    refine sum_congr rfl (fun k hk => ?_)
    have hmem := mem_Ioo.1 hk
    rw [counts_unique hc i k hmem.1 (by omega), counts_unique hc k j hmem.2 hj]
  · have he : j = i+1 := by omega
    subst j
    exact (hc.1 i hj).trans (ht.1 i hj).symm
termination_by j-i
decreasing_by all_goals omega

theorem characterization (n : ℕ) (F : Finset Tri) : Realizable n F ↔
    ∃ (p : ℕ → Point) (C : ℕ → ℕ → ℕ), SimpleCCW n p ∧ Counts n p C ∧
      (∀ t ∈ F, Fits p 0 (n-1) t) ∧ C 0 (n-1) = F.card := by
  classical
  constructor
  · rintro ⟨p, hp, hF⟩
    refine ⟨p, (fun i j => (trees p i j).card), hp, counts_trees n p,
      (fun t ht => (hF t).1 ht), ?_⟩
    have he : trees p 0 (n-1) = F := by
      ext t
      exact (mem_trees ..).trans (hF t).symm
    exact congrArg card he
  · rintro ⟨p, C, hp, hc, hF, hcard⟩
    have hn := hp.1
    have hsub : F ⊆ trees p 0 (n-1) := fun t ht => (mem_trees ..).2 (hF t ht)
    have heq := eq_of_subset_of_card_le hsub
      (le_of_eq ((counts_unique hc 0 (n-1) (by omega) (by omega)).symm.trans hcard))
    exact ⟨p, hp, fun t => heq ▸ mem_trees p 0 (n-1) t⟩

end PolygonTriangulations

theorem OMA.solution : type_of% @OMA.S_mo_119023.main := PolygonTriangulations.characterization
