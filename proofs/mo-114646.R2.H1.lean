import OMAReductions.R_mo_114646_R2
import Mathlib

namespace OMA.P_mo_114646_R2_H1

open Finset OMA.S_mo_114646
open scoped BigOperators

private lemma isDiagonal_false_of_le_three {n : ℕ} (hn : n ≤ 3) {d : ℕ × ℕ}
    (hd : IsDiagonal n d) : False := by
  rcases hd with ⟨h1, h2, h3, h4⟩
  omega

private lemma noncrossing_card_le (n : ℕ) :
    ∀ U : Finset (ℕ × ℕ), (∀ d ∈ U, IsDiagonal n d) →
      (∀ d ∈ U, ∀ e ∈ U, ¬ Cross d e) → U.card ≤ n - 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hU hnc
    by_cases hn : n ≤ 3
    · have hU0 : U = ∅ := by
        ext d
        simp only [notMem_empty, iff_false]
        intro hd
        exact isDiagonal_false_of_le_three hn (hU d hd)
      simp [hU0]
    by_cases hne : U.Nonempty
    · obtain ⟨⟨a, b⟩, hab⟩ := hne
      have hdab := hU (a, b) hab
      rcases hdab with ⟨hab1, hab2, hab3, hab4⟩
      dsimp only at hab1 hab2 hab3 hab4
      let U' := U.erase (a, b)
      let U1 := U'.filter (fun d => a ≤ d.1 ∧ d.2 ≤ b)
      let U2 := U'.filter (fun d => ¬ (a ≤ d.1 ∧ d.2 ≤ b))
      have hcard : U.card = 1 + U1.card + U2.card := by
        have h1 : U'.card + 1 = U.card := card_erase_add_one hab
        have h2 : U1.card + U2.card = U'.card := card_filter_add_card_filter_not _
        omega
      -- Inner polygon of size n1 = b - a + 1
      let n1 := b - a + 1
      have hn1_lt : n1 < n := by dsimp [n1]; omega
      let f1 : ℕ × ℕ → ℕ × ℕ := fun d => (d.1 - a, d.2 - a)
      have hf1_inj : Set.InjOn f1 (U1 : Set (ℕ × ℕ)) := by
        intro d hd e he hfe
        have hd' := (mem_filter.mp hd).2
        have he' := (mem_filter.mp he).2
        have h1 : d.1 - a = e.1 - a := congrArg Prod.fst hfe
        have h2 : d.2 - a = e.2 - a := congrArg Prod.snd hfe
        have hd12 := (hU d (mem_of_mem_erase (mem_filter.mp hd).1)).1
        have he12 := (hU e (mem_of_mem_erase (mem_filter.mp he).1)).1
        exact Prod.ext (by omega) (by omega)
      have hU1_card : U1.card ≤ n1 - 3 := by
        rw [← card_image_of_injOn hf1_inj]
        apply ih n1 hn1_lt
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          have hmem := mem_filter.mp hd
          have hne_ab : d ≠ (a, b) := (mem_erase.mp hmem.1).1
          have hdd := hU d (mem_of_mem_erase hmem.1)
          rcases hdd with ⟨h1, h2, h3, h4⟩
          rcases hmem.2 with ⟨ha1, hb2⟩
          dsimp only [f1, n1]
          refine ⟨by omega, by omega, by omega, ?_⟩
          rintro ⟨hz, hm⟩
          apply hne_ab
          exact Prod.ext (by omega) (by omega)
        · intro x hx y hy hcr
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          have hd' := (mem_filter.mp hd).2
          have he' := (mem_filter.mp he).2
          have hd12 := (hU d (mem_of_mem_erase (mem_filter.mp hd).1)).1
          have he12 := (hU e (mem_of_mem_erase (mem_filter.mp he).1)).1
          apply hnc d (mem_of_mem_erase (mem_filter.mp hd).1)
            e (mem_of_mem_erase (mem_filter.mp he).1)
          rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · dsimp only [f1] at c1 c2 c3; exact Or.inl ⟨by omega, by omega, by omega⟩
          · dsimp only [f1] at c1 c2 c3; exact Or.inr ⟨by omega, by omega, by omega⟩
      -- Outer polygon of size n2 = n - (b - a - 1)
      let shift := b - a - 1
      let n2 := n - shift
      have hn2_lt : n2 < n := by dsimp [n2, shift]; omega
      let g : ℕ → ℕ := fun x => if x ≤ a then x else x - shift
      let f2 : ℕ × ℕ → ℕ × ℕ := fun d => (g d.1, g d.2)
      have hU2_ext : ∀ d ∈ U2, (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2) := by
        intro d hd
        have hmem := mem_filter.mp hd
        have hdU := mem_of_mem_erase hmem.1
        have hdd := hU d hdU
        have hnot := hmem.2
        have hnc1 := hnc (a, b) hab d hdU
        unfold Cross at hnc1
        dsimp only at hnc1
        constructor <;> omega
      have hg_mono : ∀ x y : ℕ, (x ≤ a ∨ b ≤ x) → (y ≤ a ∨ b ≤ y) → x < y → g x < g y := by
        intro x y hx hy hxy
        dsimp [g, shift]
        split_ifs <;> omega
      have hg_inj : ∀ x y : ℕ, (x ≤ a ∨ b ≤ x) → (y ≤ a ∨ b ≤ y) → g x = g y → x = y := by
        intro x y hx hy hxy
        rcases lt_trichotomy x y with hlt | heq | hgt
        · exact ((hg_mono x y hx hy hlt).ne hxy).elim
        · exact heq
        · exact ((hg_mono y x hy hx hgt).ne hxy.symm).elim
      have hf2_inj : Set.InjOn f2 (U2 : Set (ℕ × ℕ)) := by
        intro d hd e he hfe
        have hdx := hU2_ext d hd
        have hex := hU2_ext e he
        exact Prod.ext
          (hg_inj d.1 e.1 hdx.1 hex.1 (congrArg Prod.fst hfe))
          (hg_inj d.2 e.2 hdx.2 hex.2 (congrArg Prod.snd hfe))
      have hU2_card : U2.card ≤ n2 - 3 := by
        rw [← card_image_of_injOn hf2_inj]
        apply ih n2 hn2_lt
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          have hmem := mem_filter.mp hd
          have hne_ab : d ≠ (a, b) := (mem_erase.mp hmem.1).1
          have hdd := hU d (mem_of_mem_erase hmem.1)
          have hdx := hU2_ext d hd
          rcases hdd with ⟨h1, h2, h3, h4⟩
          refine ⟨hg_mono d.1 d.2 hdx.1 hdx.2 h1, ?_, ?_, ?_⟩
          · dsimp [f2, g, n2, shift]; split_ifs <;> omega
          · intro heq
            dsimp [f2, g, shift] at heq
            split_ifs at heq with h1a h2a
            · omega
            · apply hne_ab; exact Prod.ext (by omega) (by omega)
            · omega
            · omega
          · rintro ⟨hz, hm⟩
            dsimp [f2, g, n2, shift] at hz hm
            apply h4
            split_ifs at hz hm with h1a h2a <;> omega
        · intro x hx y hy hcr
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          have hdx := hU2_ext d hd
          have hex := hU2_ext e he
          have refl_lt {u v : ℕ} (hu : u ≤ a ∨ b ≤ u) (hv : v ≤ a ∨ b ≤ v) (h : g u < g v) :
              u < v := by
            by_contra! hle
            rcases eq_or_lt_of_le hle with rfl | hgt
            · exact lt_irrefl _ h
            · exact lt_asymm h (hg_mono v u hv hu hgt)
          apply hnc d (mem_of_mem_erase (mem_filter.mp hd).1)
            e (mem_of_mem_erase (mem_filter.mp he).1)
          rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · exact Or.inl ⟨refl_lt hdx.1 hex.1 c1, refl_lt hex.1 hdx.2 c2, refl_lt hdx.2 hex.2 c3⟩
          · exact Or.inr ⟨refl_lt hex.1 hdx.1 c1, refl_lt hdx.1 hex.2 c2, refl_lt hex.2 hdx.2 c3⟩
      dsimp [n1, n2, shift] at hU1_card hU2_card
      omega
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma triangulation_maximal {n : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T)
    {d : ℕ × ℕ} (hd : IsDiagonal n d) (hnc : ∀ e ∈ T, ¬ Cross d e) : d ∈ T := by
  by_contra hnot
  have hle : (insert d T).card ≤ n - 3 := by
    apply noncrossing_card_le n (insert d T)
    · intro e he
      rcases mem_insert.mp he with rfl | heT
      · exact hd
      · exact hT.2.1 e heT
    · intro e1 he1 e2 he2
      rcases mem_insert.mp he1 with rfl | h1 <;> rcases mem_insert.mp he2 with rfl | h2
      · unfold Cross; omega
      · exact hnc e2 h2
      · intro hcr; exact hnc e1 h1 (by unfold Cross at hcr ⊢; exact hcr.symm)
      · exact hT.2.2 e1 h1 e2 h2
  rw [card_insert_of_notMem hnot, hT.1] at hle
  omega

private lemma catalan_upper (n : ℕ) (hn : 3 ≤ n) :
    ∀ S : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ S, IsTriangulation n T) → S.card ≤ catalan (n - 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hS
    by_cases hn3 : n = 3
    · subst hn3
      have hsub : S ⊆ {∅} := by
        intro T hT
        rw [mem_singleton, ← card_eq_zero]
        exact (hS T hT).1
      exact (card_le_card hsub).trans (by simp)
    have hn4 : 4 ≤ n := by omega
    -- For each triangulation T, find apex k in Icc 1 (n - 2)
    let apex (T : Finset (ℕ × ℕ)) : ℕ :=
      ((Icc 1 (n - 2)).filter (fun m => m = 1 ∨ (0, m) ∈ T)).max'
        ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl rfl⟩⟩
    have hapex_mem (T : Finset (ℕ × ℕ)) :
        1 ≤ apex T ∧ apex T ≤ n - 2 ∧ (apex T = 1 ∨ (0, apex T) ∈ T) := by
      have hm := max'_mem ((Icc 1 (n - 2)).filter (fun m => m = 1 ∨ (0, m) ∈ T))
        ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl rfl⟩⟩
      have hmf := mem_filter.mp hm
      have hmi := mem_Icc.mp hmf.1
      exact ⟨hmi.1, hmi.2, hmf.2⟩
    have hapex_max (T : Finset (ℕ × ℕ)) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ n - 2)
        (h0m : (0, m) ∈ T) : m ≤ apex T := by
      apply le_max'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm2⟩, Or.inr h0m⟩
    have hapex_right {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T)
        (hk : apex T < n - 2) : (apex T, n - 1) ∈ T := by
      have ha := hapex_mem T
      apply triangulation_maximal hT ⟨by omega, by omega, by omega, by omega⟩
      intro e he hcr
      have hed := hT.2.1 e he
      rcases hed with ⟨he1, he2, he3, he4⟩
      rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · omega
      · by_cases he0 : e.1 = 0
        · have he2_le : e.2 ≤ n - 2 := by omega
          have := hapex_max T e.2 (by omega) he2_le (by rwa [← he0])
          omega
        · rcases ha.2.2 with hk1 | h0k
          · omega
          · exact hT.2.2 (0, apex T) h0k e he (Or.inl ⟨by omega, by omega, by omega⟩)
    -- Partition S by apex T ∈ Icc 1 (n - 2)
    have hpart : S.card = ∑ k ∈ Icc 1 (n - 2), (S.filter (fun T => apex T = k)).card := by
      rw [← card_biUnion]
      · congr 1
        ext T
        simp only [mem_biUnion, mem_filter, mem_Icc]
        constructor
        · intro hT
          have ha := hapex_mem T
          exact ⟨apex T, ⟨ha.1, ha.2.1⟩, hT, rfl⟩
        · rintro ⟨_, _, hT, _⟩
          exact hT
      · intro i _ j _ hij
        exact disjoint_filter.mpr (fun T _ h1 h2 => hij (h1.symm.trans h2))
    rw [hpart]
    -- Bound each slice S_k = S.filter (fun T => apex T = k) by catalan (k - 1) * catalan (n - 2 - k)
    have hslice (k : ℕ) (hk : k ∈ Icc 1 (n - 2)) :
        (S.filter (fun T => apex T = k)).card ≤ catalan (k - 1) * catalan (n - 2 - k) := by
      have hk1 := (mem_Icc.mp hk).1
      have hk2 := (mem_Icc.mp hk).2
      let Sk := S.filter (fun T => apex T = k)
      let leftPart (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
        T.filter (fun d => d.2 ≤ k ∧ d ≠ (0, k))
      let rightPart (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
        (T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1))).image (fun d => (d.1 - k, d.2 - k))
      have hdecomp : ∀ T ∈ Sk,
          (∀ d ∈ T, d = (0, k) ∨ d = (k, n - 1) ∨ (d.2 ≤ k ∧ d ≠ (0, k)) ∨
            (k ≤ d.1 ∧ d ≠ (k, n - 1))) := by
        intro T hT d hd
        have hTS := (mem_filter.mp hT).1
        have hTk : apex T = k := (mem_filter.mp hT).2
        have htri := hS T hTS
        have hdd := htri.2.1 d hd
        rcases hdd with ⟨h1, h2, h3, h4⟩
        by_cases hd0 : d = (0, k)
        · exact Or.inl hd0
        by_cases hdn : d = (k, n - 1)
        · exact Or.inr (Or.inl hdn)
        by_cases hle : d.2 ≤ k
        · exact Or.inr (Or.inr (Or.inl ⟨hle, hd0⟩))
        by_cases hge : k ≤ d.1
        · exact Or.inr (Or.inr (Or.inr ⟨hge, hdn⟩))
        -- Remaining impossible case: d.1 < k < d.2
        exfalso
        by_cases hd10 : d.1 = 0
        · have hd2_le : d.2 ≤ n - 2 := by omega
          have := hapex_max T d.2 (by omega) hd2_le (by rwa [← hd10])
          omega
        · have ha := hapex_mem T
          rw [hTk] at ha
          rcases ha.2.2 with hk1' | h0k
          · omega
          · exact htri.2.2 (0, k) h0k d hd (Or.inl ⟨by omega, by omega, by omega⟩)
      have hLR_tri : ∀ T ∈ Sk,
          (if k = 1 then leftPart T = ∅ else IsTriangulation (k + 1) (leftPart T)) ∧
          (if k = n - 2 then rightPart T = ∅ else IsTriangulation (n - k) (rightPart T)) := by
        intro T hT
        have hTS := (mem_filter.mp hT).1
        have hTk : apex T = k := (mem_filter.mp hT).2
        have htri := hS T hTS
        have hL_diag : ∀ d ∈ leftPart T, IsDiagonal (k + 1) d := by
          intro d hd
          have hm := mem_filter.mp hd
          have hdd := htri.2.1 d hm.1
          refine ⟨hdd.1, by omega, hdd.2.2.1, ?_⟩
          rintro ⟨h1, h2⟩
          exact hm.2.2 (Prod.ext h1 (by omega))
        have hL_nc : ∀ d ∈ leftPart T, ∀ e ∈ leftPart T, ¬ Cross d e := fun d hd e he =>
          htri.2.2 d (mem_filter.mp hd).1 e (mem_filter.mp he).1
        have hR_raw_diag : ∀ d ∈ T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1)),
            IsDiagonal (n - k) (d.1 - k, d.2 - k) := by
          intro d hd
          have hm := mem_filter.mp hd
          have hkd : k ≤ d.1 := hm.2.1
          have hne : d ≠ (k, n - 1) := hm.2.2
          have hdd := htri.2.1 d hm.1
          rcases hdd with ⟨h1, h2, h3, h4⟩
          refine ⟨by omega, by omega, by omega, ?_⟩
          rintro ⟨ha, hb⟩
          exact hne (Prod.ext (by omega) (by omega))
        have hR_inj : Set.InjOn (fun d : ℕ × ℕ => (d.1 - k, d.2 - k))
            (T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1)) : Set (ℕ × ℕ)) := by
          intro d hd e he hfe
          have hd' := (mem_filter.mp hd).2.1
          have he' := (mem_filter.mp he).2.1
          have hd1 := (htri.2.1 d (mem_filter.mp hd).1).1
          have he1 := (htri.2.1 e (mem_filter.mp he).1).1
          have h1 : d.1 - k = e.1 - k := congrArg Prod.fst hfe
          have h2 : d.2 - k = e.2 - k := congrArg Prod.snd hfe
          exact Prod.ext (by omega) (by omega)
        have hR_nc : ∀ x ∈ rightPart T, ∀ y ∈ rightPart T, ¬ Cross x y := by
          intro x hx y hy hcr
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          have hd' := (mem_filter.mp hd).2.1
          have he' := (mem_filter.mp he).2.1
          have hd1 := (htri.2.1 d (mem_filter.mp hd).1).1
          have he1 := (htri.2.1 e (mem_filter.mp he).1).1
          apply htri.2.2 d (mem_filter.mp hd).1 e (mem_filter.mp he).1
          rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · dsimp only at c1 c2 c3; exact Or.inl ⟨by omega, by omega, by omega⟩
          · dsimp only at c1 c2 c3; exact Or.inr ⟨by omega, by omega, by omega⟩
        have hL_le : (leftPart T).card ≤ k + 1 - 3 :=
          noncrossing_card_le (k + 1) (leftPart T) hL_diag hL_nc
        have hR_le : (rightPart T).card ≤ n - k - 3 :=
          noncrossing_card_le (n - k) (rightPart T)
            (fun x hx => by obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; exact hR_raw_diag d hd) hR_nc
        -- Card equality: T ⊆ leftPart T ∪ rightRaw T ∪ (if 1 < k then {(0, k)} else ∅) ∪ (if k < n - 2 then {(k, n - 1)} else ∅)
        let E0 : Finset (ℕ × ℕ) := if 1 < k then {(0, k)} else ∅
        let E1 : Finset (ℕ × ℕ) := if k < n - 2 then {(k, n - 1)} else ∅
        let Rraw := T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1))
        have hT_sub : T ⊆ leftPart T ∪ Rraw ∪ E0 ∪ E1 := by
          intro d hd
          rcases hdecomp T hT d hd with rfl | rfl | hL | hR
          · have : 1 < k := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
            simp [E0, this]
          · have : k < n - 2 := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
            simp [E1, this]
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hd, hL⟩)))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hd, hR⟩)))
        have hT_card_le : T.card ≤ (leftPart T).card + Rraw.card + E0.card + E1.card := by
          calc T.card ≤ (leftPart T ∪ Rraw ∪ E0 ∪ E1).card := card_le_card hT_sub
            _ ≤ (leftPart T ∪ Rraw ∪ E0).card + E1.card := card_union_le _ _
            _ ≤ (leftPart T ∪ Rraw).card + E0.card + E1.card := by linarith [card_union_le (leftPart T ∪ Rraw) E0]
            _ ≤ (leftPart T).card + Rraw.card + E0.card + E1.card := by linarith [card_union_le (leftPart T) Rraw]
        have hRcard : Rraw.card = (rightPart T).card := (card_image_of_injOn hR_inj).symm
        have hE0 : E0.card = if 1 < k then 1 else 0 := by dsimp [E0]; split_ifs <;> simp
        have hE1 : E1.card = if k < n - 2 then 1 else 0 := by dsimp [E1]; split_ifs <;> simp
        have hTcard : T.card = n - 3 := htri.1
        rw [hTcard, hRcard, hE0, hE1] at hT_card_le
        have hsum_eq : (leftPart T).card = k + 1 - 3 ∧ (rightPart T).card = n - k - 3 := by
          split_ifs at hT_card_le <;> omega
        constructor
        · split_ifs with hk1'
          · rw [← card_eq_zero]; omega
          · exact ⟨hsum_eq.1, hL_diag, hL_nc⟩
        · split_ifs with hk2'
          · rw [← card_eq_zero]; omega
          · exact ⟨hsum_eq.2, fun x hx => by obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; exact hR_raw_diag d hd, hR_nc⟩
      -- Injectivity of T ↦ (leftPart T, rightPart T) on Sk
      have hpair_inj : Set.InjOn (fun T => (leftPart T, rightPart T)) (Sk : Set (Finset (ℕ × ℕ))) := by
        intro T1 hT1 T2 hT2 heq
        have hL_eq : leftPart T1 = leftPart T2 := congrArg Prod.fst heq
        have hR_eq : rightPart T1 = rightPart T2 := congrArg Prod.snd heq
        have hrec (T : Finset (ℕ × ℕ)) (hT : T ∈ Sk) :
            T = leftPart T ∪ (rightPart T).image (fun d => (d.1 + k, d.2 + k)) ∪
              (if 1 < k then {(0, k)} else ∅) ∪ (if k < n - 2 then {(k, n - 1)} else ∅) := by
          have hTS := (mem_filter.mp hT).1
          have hTk : apex T = k := (mem_filter.mp hT).2
          have htri := hS T hTS
          ext d
          dsimp only [leftPart, rightPart]
          simp only [mem_union, mem_image, mem_filter]
          constructor
          · intro hd
            rcases hdecomp T hT d hd with rfl | rfl | hL | hR
            · have : 1 < k := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
              left; right; simp [this]
            · have : k < n - 2 := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
              right; simp [this]
            · left; left; left; exact ⟨hd, hL⟩
            · left; left; right
              refine ⟨(d.1 - k, d.2 - k), ⟨d, ⟨hd, hR⟩, rfl⟩, ?_⟩
              have hd1 := (htri.2.1 d hd).1
              exact Prod.ext (by omega) (by omega)
          · rintro (((⟨hd, _⟩ | ⟨x, ⟨e, ⟨he, he1, _⟩, rfl⟩, rfl⟩) | h0k) | hkn)
            · exact hd
            · have he_lt := (htri.2.1 e he).1
              convert he using 1
              exact Prod.ext (by omega) (by omega)
            · split_ifs at h0k with h1k
              · rw [mem_singleton.mp h0k]
                have ha := hapex_mem T; rw [hTk] at ha
                exact ha.2.2.resolve_left (by omega)
              · exact (notMem_empty _ h0k).elim
            · split_ifs at hkn with hkn'
              · rw [mem_singleton.mp hkn]
                have := hapex_right htri (by omega)
                rwa [hTk] at this
              · exact (notMem_empty _ hkn).elim
        rw [hrec T1 hT1, hrec T2 hT2, hL_eq, hR_eq]
      -- Bound Sk.card ≤ (Sk.image leftPart).card * (Sk.image rightPart).card
      have hprod_le : Sk.card ≤ (Sk.image leftPart).card * (Sk.image rightPart).card := by
        rw [← card_image_of_injOn hpair_inj, ← card_product]
        apply card_le_card
        intro p hp
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨mem_image_of_mem leftPart hT, mem_image_of_mem rightPart hT⟩
      have hL_bound : (Sk.image leftPart).card ≤ catalan (k - 1) := by
        by_cases hk1' : k = 1
        · subst hk1'
          have hsub : Sk.image leftPart ⊆ {∅} := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).1
            simp only [ite_true] at this
            exact mem_singleton.mpr this
          exact (card_le_card hsub).trans (by simp)
        · have hk3 : 3 ≤ k + 1 := by omega
          have hklt : k + 1 < n := by omega
          have htriL : ∀ A ∈ Sk.image leftPart, IsTriangulation (k + 1) A := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).1
            simpa [hk1'] using this
          simpa [show k + 1 - 2 = k - 1 by omega] using ih (k + 1) hklt hk3 (Sk.image leftPart) htriL
      have hR_bound : (Sk.image rightPart).card ≤ catalan (n - 2 - k) := by
        by_cases hk2' : k = n - 2
        · have hsub : Sk.image rightPart ⊆ {∅} := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).2
            simp only [hk2', ite_true] at this
            exact mem_singleton.mpr this
          rw [show n - 2 - k = 0 by omega]
          exact (card_le_card hsub).trans (by simp)
        · have hk3 : 3 ≤ n - k := by omega
          have hklt : n - k < n := by omega
          have htriR : ∀ A ∈ Sk.image rightPart, IsTriangulation (n - k) A := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).2
            simpa [hk2'] using this
          simpa [show n - k - 2 = n - 2 - k by omega] using ih (n - k) hklt hk3 (Sk.image rightPart) htriR
      exact hprod_le.trans (Nat.mul_le_mul hL_bound hR_bound)
    calc ∑ k ∈ Icc 1 (n - 2), (S.filter (fun T => apex T = k)).card
        ≤ ∑ k ∈ Icc 1 (n - 2), catalan (k - 1) * catalan (n - 2 - k) := sum_le_sum hslice
      _ = ∑ i ∈ range (n - 2), catalan i * catalan (n - 3 - i) := by
          symm
          apply sum_nbij (fun i => i + 1)
          · intro i hi; rw [mem_range] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro i _ j _ h; dsimp only at h; omega
          · intro k hk
            rw [mem_coe, mem_Icc] at hk
            exact ⟨k - 1, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro i hi
            rw [mem_range] at hi
            congr 1
            exact congrArg catalan (by omega)
      _ = catalan (n - 2) := by
          have hn2 : n - 2 = (n - 3) + 1 := by omega
          rw [hn2, catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => catalan i * catalan j)]

end OMA.P_mo_114646_R2_H1

theorem OMA.solution : OMA.R_mo_114646_R2.H1 :=
  fun n hn S hS => OMA.P_mo_114646_R2_H1.catalan_upper n hn S hS
