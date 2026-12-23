import OMAStatements.S_mo_315477
import Mathlib

namespace OMA.G204
open OMA.S_mo_315477

lemma adj_c {m n : ℕ} (x : Grid m n) :
    Adjacent ((0, 0) : Grid m n) x ↔ x = (0, 1) ∨ x = (1, 0) := by
  obtain ⟨x1, x2⟩ := x
  simp only [Adjacent, Prod.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  omega

lemma card_fam {m n : ℕ} (k : ℕ) (c a b : Grid m n) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    (((Finset.univ \ {c, a, b}).powersetCard k).image
      (fun t => insert c (insert a t))).card =
      Nat.choose ((m + 2) * (n + 2) - 3) k := by
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_sdiff_of_subset
    (Finset.subset_univ _), Finset.card_univ]
  · simp [Finset.card_insert_of_notMem, hca, hcb, hab, Fintype.card_prod, Fintype.card_fin]
  · intro t ht u hu htu
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at ht hu
    have hc1 : c ∉ t := fun h => by simpa using ht.1 h
    have ha1 : a ∉ t := fun h => by simpa using ht.1 h
    have hc2 : c ∉ u := fun h => by simpa using hu.1 h
    have ha2 : a ∉ u := fun h => by simpa using hu.1 h
    ext x
    have := congrArg (fun s => x ∈ s) htu
    simp only [Finset.mem_insert, eq_iff_iff] at this
    by_cases hx : x = c
    · subst hx; simp [hc1, hc2]
    by_cases hy : x = a
    · subst hy; simp [ha1, ha2]
    simpa [hx, hy] using this

lemma not_even {m n : ℕ} (s : Finset (Grid m n)) (a b : Grid m n)
    (hab : (a = (0, 1) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 1)))
    (hc : ((0, 0) : Grid m n) ∈ s) (ha : a ∈ s) (hb : b ∉ s)
    [DecidablePred (Adjacent ((0, 0) : Grid m n))]
    (h : Even (s.filter (Adjacent ((0, 0) : Grid m n))).card) : False := by
  have : s.filter (Adjacent ((0, 0) : Grid m n)) = {a} := by
    ext x
    simp only [Finset.mem_filter, adj_c, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h1 | h1⟩
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · exact absurd (h1 ▸ hx) hb
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (h1 ▸ hx) hb
        · exact h1
    · rintro rfl
      refine ⟨ha, ?_⟩
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [this, Finset.card_singleton] at h
  exact Nat.not_even_one h

end OMA.G204

open OMA.S_mo_315477 OMA.G204 in
theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  intro m n k
  classical
  set c : Grid m n := (0, 0)
  set a : Grid m n := (0, 1)
  set b : Grid m n := (1, 0)
  have hca : c ≠ a := by simp [c, a, Prod.ext_iff, Fin.ext_iff]
  have hcb : c ≠ b := by simp [c, b, Prod.ext_iff, Fin.ext_iff]
  have hab : a ≠ b := by simp [a, b, Prod.ext_iff, Fin.ext_iff]
  set T := (Finset.univ \ {c, a, b}).powersetCard k
  set Fa := T.image (fun t => insert c (insert a t))
  set Fb := T.image (fun t => insert c (insert b t))
  set S := (Finset.univ : Finset (Grid m n)).powersetCard (k + 2)
  have hmemT : ∀ t ∈ T, c ∉ t ∧ a ∉ t ∧ b ∉ t ∧ t.card = k := by
    intro t ht
    simp only [T, Finset.mem_powersetCard] at ht
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ht.2⟩ <;> simpa using ht.1 h
  have hFS : Fa ∪ Fb ⊆ S := by
    intro s hs
    simp only [Fa, Fb, Finset.mem_union, Finset.mem_image] at hs
    simp only [S, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨h1, h2, -, h4⟩ := hmemT t ht
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem h2, h4]
      simp [h1, hca]
    · obtain ⟨h1, -, h3, h4⟩ := hmemT t ht
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem h3, h4]
      simp [h1, hcb]
  have hdisj : Disjoint Fa Fb := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Fa, Fb, Finset.mem_image] at hs1 hs2
    obtain ⟨t, ht, rfl⟩ := hs1
    obtain ⟨u, hu, hEq⟩ := hs2
    have : b ∈ insert c (insert a t) := by rw [← hEq]; simp
    simp [hcb.symm, hab.symm, (hmemT t ht).2.2.1] at this
  have hsub : evenSubsets m n (k + 2) ⊆ S \ (Fa ∪ Fb) := by
    intro s hs
    unfold evenSubsets at hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_sdiff]
    refine ⟨hs.1, ?_⟩
    intro hF
    simp only [Fa, Fb, Finset.mem_union, Finset.mem_image] at hF
    rcases hF with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨h1, h2, h3, -⟩ := hmemT t ht
      exact not_even _ a b (Or.inl ⟨rfl, rfl⟩) (by simp [c]) (by simp)
        (by simp [hcb.symm, hab.symm, h3]) (hs.2 _ (by simp [c]))
    · obtain ⟨h1, h2, h3, -⟩ := hmemT t ht
      exact not_even _ b a (Or.inr ⟨rfl, rfl⟩) (by simp [c]) (by simp)
        (by simp [hca.symm, hab, h2]) (hs.2 _ (by simp [c]))
  calc (evenSubsets m n (k + 2)).card ≤ (S \ (Fa ∪ Fb)).card := Finset.card_le_card hsub
    _ = S.card - (Fa.card + Fb.card) := by
        rw [Finset.card_sdiff_of_subset hFS, Finset.card_union_of_disjoint hdisj]
    _ = _ := by
        have hT : ({c, b, a} : Finset (Grid m n)) = {c, a, b} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have h2 := card_fam k c b a hcb hca hab.symm
        rw [hT] at h2
        rw [card_fam k c a b hca hcb hab, h2,
          Finset.card_powersetCard, Finset.card_univ]
        simp [Fintype.card_prod, Fintype.card_fin, two_mul]

