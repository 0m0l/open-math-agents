import OMAReductions.R_mo_114646_R2

-- Credit: @Ethant35
namespace OMA.R_mo_114646_R2_H2_R1

open Finset OMA.S_mo_114646
open scoped BigOperators

/-!
Contract the boundary edge 01. A triangulation of the smaller polygon has
one lift for each diagonal at 0 and two endpoint lifts. Let D be the family
of projections that have at least two lifts in the given family. The missing
projections include every triangulation disjoint from any member of D.

The two questions below concern only this disjoint neighborhood in the
smaller polygon. Neither involves lifting or maximality. In both, the
ordinary size bound on D follows by induction. Rotation in both directions
already supplies twice the size of D minus its overlap with a two-step shift.
-/

/-- Can the disjoint neighborhood pay for the total degree at vertex 0?
Only the range beyond the two rotations needs an additional argument. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ D : Finset (Finset (ℕ × ℕ)),
    (∀ X ∈ D, IsTriangulation m X) →
    (∀ X ∈ D, ∀ Y ∈ D, (X ∩ Y).Nonempty) →
    D.card ≤ catalan (m - 3) →
    let w := ∑ X ∈ D, (X.filter (fun d => d.1 = 0)).card
    let r := fun d : ℕ × ℕ =>
      if d.1 < d.2 ∧ d.2 < m then
        if d.2 + 1 = m then (0,d.1+1) else (d.1+1,d.2+1)
      else d
    let R := Finset.image r
    2 * D.card < w + (D ∩ (D.image R).image R).card →
    ∃ W : Finset (Finset (ℕ × ℕ)), w ≤ W.card ∧
      ∀ Y ∈ W, IsTriangulation m Y ∧ ∃ X ∈ D, Disjoint X Y

/-- A subfamily P meets all of D except B away from vertex 0. When P is
larger than B, does the disjoint neighborhood also pay for this difference?
P comes from projections with both endpoint lifts and B from those with neither. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ D : Finset (Finset (ℕ × ℕ)),
    (∀ X ∈ D, IsTriangulation m X) →
    (∀ X ∈ D, ∀ Y ∈ D, (X ∩ Y).Nonempty) →
    D.card ≤ catalan (m - 3) →
    ∀ P B : Finset (Finset (ℕ × ℕ)), P ⊆ D → B ⊆ D → Disjoint P B →
    B.card < P.card →
    (∀ X ∈ P, ∀ Y ∈ D, Y ∉ B → ∃ d ∈ X ∩ Y, d.1 ≠ 0) →
    let w := ∑ X ∈ D, (X.filter (fun d => d.1 = 0)).card
    let r := fun d : ℕ × ℕ =>
      if d.1 < d.2 ∧ d.2 < m then
        if d.2 + 1 = m then (0,d.1+1) else (d.1+1,d.2+1)
      else d
    let R := Finset.image r
    2 * D.card + B.card < w + P.card + (D ∩ (D.image R).image R).card →
    ∃ W : Finset (Finset (ℕ × ℕ)), w + P.card ≤ W.card + B.card ∧
      ∀ Y ∈ W, IsTriangulation m Y ∧ ∃ X ∈ D, Disjoint X Y

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-114646.R2.H1.lean#L9-L12 (via LTS Wiki)
private lemma isDiagonal_false_of_le_three {n : ℕ} (hn : n ≤ 3) {d : ℕ × ℕ}
    (hd : IsDiagonal n d) : False := by
  rcases hd with ⟨h1, h2, h3, h4⟩
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-114646.R2.H1.lean#L14-L154 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-114646.R2.H1.lean#L156-L172 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-114646.R2.H1.lean#L174-L461 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/mo-114646.R1.lean#L35-L77 (via LTS Wiki)
lemma rotate_tri (n : ℕ) (r : ℕ × ℕ → ℕ × ℕ)
    (hr : ∀ d, r d = if d.1 < d.2 ∧ d.2 < n then
        if d.2 + 1 = n then (0, d.1 + 1) else (d.1 + 1, d.2 + 1)
      else d) :
    Function.Injective r ∧ ∀ (T : Finset (ℕ × ℕ)), IsTriangulation n T →
      IsTriangulation n (T.image r) ∧ Disjoint T (T.image r) := by
  have hinj : Function.Injective r := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    rw [hr, hr] at he
    dsimp only at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega
  refine ⟨hinj, ?_⟩
  intro T ht
  have hrot (d : ℕ × ℕ) (hd : d ∈ T) : r d =
      if d.2 + 1 = n then (0, d.1 + 1) else (d.1 + 1, d.2 + 1) := by
    rw [hr, if_pos ⟨(ht.2.1 _ hd).1, (ht.2.1 _ hd).2.1⟩]
  constructor
  · refine ⟨(Finset.card_image_of_injective T hinj).trans ht.1, ?_, ?_⟩
    · intro a ha
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      have hg := ht.2.1 d hd
      rw [hrot d hd]
      unfold IsDiagonal at *
      split_ifs <;> dsimp only <;> simp only [false_and, not_false_eq_true, and_true] <;> omega
    · intro a ha b hb
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
      have hg := ht.2.2 d hd e he
      have hdg := ht.2.1 d hd
      have heg := ht.2.1 e he
      rw [hrot d hd, hrot e he]
      unfold IsDiagonal at hdg heg
      unfold Cross at hg ⊢
      split_ifs <;> dsimp only <;> omega
  · apply Finset.disjoint_left.mpr
    intro a ha hrange
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hrange
    have no := ht.2.2 d hd (r d) ha
    have hg := ht.2.1 d hd
    rw [hrot d hd] at no
    unfold Cross at no
    unfold IsDiagonal at hg
    split_ifs at no <;> dsimp only at no <;> omega

/-- The third vertex of the triangle on the edge from 0 to 1. -/
private lemma apex {m : ℕ} (hm : 5 ≤ m) {T : Finset (ℕ × ℕ)}
    (hT : IsTriangulation (m+1) T) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ m ∧
      (2 < k → (1,k) ∈ T) ∧ (k < m → (0,k) ∈ T) ∧
      (∀ d ∈ T, d.1 = 1 → d.2 ≤ k) ∧ (∀ d ∈ T, d.1 = 0 → k ≤ d.2) := by
  let L := insert 2 ((T.filter (fun d => d.1 = 1)).image Prod.snd)
  have hL : 2 ∈ L := mem_insert_self _ _
  let k := L.max' ⟨2, hL⟩
  have hk : k ∈ L := max'_mem _ _
  have hk2 : 2 ≤ k := le_max' _ _ hL
  have h1 : 2 < k → (1,k) ∈ T := by
    intro h
    obtain ⟨⟨x,y⟩,hxy,hy⟩ := mem_image.mp ((mem_insert.mp hk).resolve_left h.ne')
    obtain ⟨ht,hx⟩ := mem_filter.mp hxy
    change x = 1 at hx
    change y = k at hy
    rwa [← hx, ← hy]
  have hkm : k ≤ m := by
    by_cases h : 2 < k
    · have h' := (hT.2.1 _ (h1 h)).2.1
      change k < m + 1 at h'
      omega
    · omega
  have one : ∀ d ∈ T, d.1 = 1 → d.2 ≤ k := by
    intro d hd h
    exact le_max' L _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hd,h⟩)))
  have zero : ∀ d ∈ T, d.1 = 0 → k ≤ d.2 := by
    intro d hd h
    have hh := hT.2.1 d hd
    unfold IsDiagonal at hh
    by_contra! hbad
    have hcr := hT.2.2 d hd _ (h1 (by omega))
    simp only [Cross] at hcr
    omega
  refine ⟨k,hk2,hkm,h1,?_,one,zero⟩
  intro hlt
  apply triangulation_maximal hT (by simp only [IsDiagonal]; omega)
  intro d hd hcr
  simp only [Cross] at hcr
  have h := one d hd
  by_cases h2 : 2 < k
  · have := hT.2.2 (1,k) (h1 h2) d hd
    simp only [Cross] at this
    omega
  · omega

/-- Removing the diagonal lost at the boundary leaves exactly one representative
of each contracted diagonal. The strict side of the cut distinguishes 0 from 1. -/
private lemma contract_side {m k : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : IsTriangulation (m+1) T)
    (hk : 2 ≤ k ∧ k ≤ m ∧
      (2 < k → (1,k) ∈ T) ∧ (k < m → (0,k) ∈ T) ∧
      (∀ d ∈ T, d.1 = 1 → d.2 ≤ k) ∧ (∀ d ∈ T, d.1 = 0 → k ≤ d.2)) :
    let lost := if k < m then (0,k) else (1,k)
    let f := fun d : ℕ × ℕ => (d.1 - 1, d.2 - 1)
    (5 ≤ m → lost ∈ T) ∧
    (∀ d ∈ T.erase lost, IsDiagonal m (f d) ∧
      (d.1 = 0 → k < d.2) ∧ (d.1 = 1 → d.2 ≤ k)) := by
  obtain ⟨hk2,hkm,h1,h0,one,zero⟩ := hk
  dsimp only
  constructor
  · intro hm
    split
    · exact h0 (by omega)
    · exact h1 (by omega)
  · intro d hd
    obtain ⟨hne,hmem⟩ := mem_erase.mp hd
    have hz := zero d hmem
    have ho := one d hmem
    have hdiag := hT.2.1 d hmem
    rcases d with ⟨x,y⟩
    simp only [IsDiagonal] at hz ho hdiag ⊢
    split_ifs at hne <;> simp only [ne_eq, Prod.mk.injEq] at hne <;> omega

private lemma contract_inj {d e : ℕ × ℕ} {m k : ℕ}
    (hd : IsDiagonal (m+1) d) (he : IsDiagonal (m+1) e)
    (hd0 : d.1 = 0 → k < d.2) (hd1 : d.1 = 1 → d.2 ≤ k)
    (he0 : e.1 = 0 → k < e.2) (he1 : e.1 = 1 → e.2 ≤ k)
    (h : (d.1 - 1, d.2 - 1) = (e.1 - 1, e.2 - 1)) : d = e := by
  unfold IsDiagonal at hd he
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)
/-- Contract the edge from 0 to 1. In a fixed fiber, the apex distinguishes
all lifts. An interior apex records a diagonal incident with the merged vertex. -/
private lemma projection {m : ℕ} (hm : 5 ≤ m) (S : Finset (Finset (ℕ × ℕ)))
    (hs : ∀ T ∈ S, IsTriangulation (m+1) T) :
    ∃ (P : Finset (ℕ × ℕ) → Finset (ℕ × ℕ)) (K : Finset (ℕ × ℕ) → ℕ),
    (∀ T ∈ S, IsTriangulation m (P T)) ∧
    (∀ T ∈ S, ∀ U ∈ S, P T = P U → K T = K U → T = U) ∧
    (∀ T ∈ S, 2 ≤ K T ∧ K T ≤ m ∧
      (K T ≠ 2 → K T ≠ m → (0,K T - 1) ∈ P T)) ∧
    (∀ T ∈ S, ∀ d ∈ T,
      (d = (0,2) ∧ K T = 2) ∨ (d = (1,m) ∧ K T = m) ∨
      ((d.1 - 1, d.2 - 1) ∈ P T ∧ (d.1 = 0 → K T ≤ d.2) ∧
        (d.1 = 1 → d.2 ≤ K T))) := by
  classical
  choose! K hK using fun T h => apex hm (hs T h)
  let L := fun T => if K T < m then (0,K T) else (1,K T)
  let E := fun T : Finset (ℕ × ℕ) => T.erase (L T)
  let f := fun d : ℕ × ℕ => (d.1 - 1, d.2 - 1)
  let P := fun T => (E T).image f
  have lost {T} (h : T ∈ S) : L T ∈ T :=
    (contract_side (hs T h) (hK T h)).1 hm
  have side {T} (h : T ∈ S) {d} (hd : d ∈ E T) :
      IsDiagonal m (f d) ∧ (d.1 = 0 → K T < d.2) ∧ (d.1 = 1 → d.2 ≤ K T) :=
    (contract_side (hs T h) (hK T h)).2 d hd
  have inj {T U} (h : T ∈ S) (hu : U ∈ S) (he : K T = K U)
      {d e} (hd : d ∈ E T) (he' : e ∈ E U) (hde : f d = f e) : d = e := by
    have de := (side hu he').2
    rw [← he] at de
    exact contract_inj ((hs T h).2.1 _ (mem_of_mem_erase hd))
      ((hs U hu).2.1 _ (mem_of_mem_erase he')) (side h hd).2.1 (side h hd).2.2 de.1 de.2 hde
  have inner {T} (h : T ∈ S) (h2 : K T ≠ 2) (hm' : K T ≠ m) :
      (1,K T) ∈ E T := by
    obtain ⟨hl,hr,h1,_⟩ := hK T h
    exact mem_erase.mpr ⟨by simp [L, show K T < m by omega],h1 (by omega)⟩
  refine ⟨P,K,?_,?_,?_,?_⟩
  · intro T h
    refine ⟨?_,?_,?_⟩
    · have hc : (P T).card = (E T).card :=
        card_image_of_injOn (fun _ ha _ hb => inj h h rfl ha hb)
      have he : (E T).card + 1 = T.card := card_erase_add_one (lost h)
      have ht := (hs T h).1
      omega
    · intro d hd
      obtain ⟨e,he,rfl⟩ := mem_image.mp hd
      exact (side h he).1
    · intro d hd e he hcr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      have hh := (hs T h).2.2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
      simp only [f,Cross] at hh hcr
      omega
  · intro T h U hu hp he
    have sub {X Y} (hx : X ∈ S) (hy : Y ∈ S) (hxy : P X = P Y) (hK' : K X = K Y) :
        E X ⊆ E Y := by
      intro d hd
      have hd' : f d ∈ P X := mem_image_of_mem _ hd
      rw [hxy] at hd'
      obtain ⟨e,he',heq⟩ := mem_image.mp hd'
      exact (inj hy hx hK'.symm he' hd heq) ▸ he'
    have heq := Subset.antisymm (sub h hu hp he) (sub hu h hp.symm he.symm)
    have hL : L T = L U := by simp only [L,he]
    calc
      T = insert (L T) (E T) := (insert_erase (lost h)).symm
      _ = insert (L U) (E U) := by rw [hL,heq]
      _ = U := insert_erase (lost hu)
  · intro T h
    exact ⟨(hK T h).1, (hK T h).2.1, fun hl hr => mem_image_of_mem f (inner h hl hr)⟩
  · intro T h d hd
    have hl := (hK T h).1
    have hr := (hK T h).2.1
    by_cases hne : d = L T
    · rw [hne]
      by_cases h2 : K T = 2
      · exact Or.inl ⟨by simp [L,h2,show 2 < m by omega],h2⟩
      by_cases he : K T = m
      · exact Or.inr (Or.inl ⟨by simp [L,he],he⟩)
      right
      right
      simp only [L, if_pos (show K T < m by omega)]
      -- The lost representative has the same image as the other side of the triangle.
      exact ⟨mem_image_of_mem f (inner h h2 he), by omega, by omega⟩
    · have hd' : d ∈ E T := mem_erase.mpr ⟨hne,hd⟩
      exact Or.inr (Or.inr ⟨mem_image_of_mem f hd', fun hz => ((side h hd').2.1 hz).le, (side h hd').2.2⟩)

/-- Two different apexes cannot lose their shared diagonal. With opposite
endpoint apexes, the shared image must even miss the merged vertex. -/
private lemma projected_hits {m : ℕ} {S : Finset (Finset (ℕ × ℕ))}
    {P : Finset (ℕ × ℕ) → Finset (ℕ × ℕ)} {K : Finset (ℕ × ℕ) → ℕ}
    (hs : ∀ T ∈ S, IsTriangulation (m+1) T)
    (hi : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty)
    (hp : ∀ T ∈ S, IsTriangulation m (P T))
    (he : ∀ T ∈ S, ∀ d ∈ T,
      (d = (0,2) ∧ K T = 2) ∨ (d = (1,m) ∧ K T = m) ∨
      ((d.1 - 1, d.2 - 1) ∈ P T ∧ (d.1 = 0 → K T ≤ d.2) ∧
        (d.1 = 1 → d.2 ≤ K T)))
    {T U} (ht : T ∈ S) (hu : U ∈ S) (hne : K T ≠ K U) :
    ∃ d ∈ P T ∩ P U, K T = 2 → K U = m → d.1 ≠ 0 := by
  obtain ⟨d,hd⟩ := hi T ht U hu
  obtain ⟨dt,du⟩ := mem_inter.mp hd
  have diag := (hs T ht).2.1 d dt
  have valid {X} (hx : X ∈ S) (hdx : d ∈ X) :
      (d = (0,2) → K X = 2) ∧ (d = (1,m) → K X = m) := by
    rcases he X hx d hdx with ⟨h,r⟩ | ⟨h,r⟩ | ⟨h,_,_⟩
    · simp [h,r]
    · simp [h,r]
    · have := (hp X hx).2.1 _ h
      constructor <;> intro h' <;> rw [h'] at this <;> simp [IsDiagonal] at this
  have h₀ : d ≠ (0,2) := fun h => hne (((valid ht dt).1 h).trans ((valid hu du).1 h).symm)
  have h₁ : d ≠ (1,m) := fun h => hne (((valid ht dt).2 h).trans ((valid hu du).2 h).symm)
  have a := he T ht d dt
  have b := he U hu d du
  simp only [h₀,h₁,false_and,false_or] at a b
  refine ⟨_,mem_inter.mpr ⟨a.1,b.1⟩,?_⟩
  intro hl hr
  have h1 := a.2.2
  have h0 := b.2.1
  simp only [IsDiagonal] at diag
  dsimp only
  omega

/-- The number of distinct interior apexes over one projection is bounded by
the number of diagonals of that projection incident with 0. -/
private lemma fiber_count {m : ℕ} (hm : 5 ≤ m) (S : Finset (Finset (ℕ × ℕ)))
    (P : Finset (ℕ × ℕ) → Finset (ℕ × ℕ)) (K : Finset (ℕ × ℕ) → ℕ)
    (hinj : ∀ T ∈ S, ∀ U ∈ S, P T = P U → K T = K U → T = U)
    (hk : ∀ T ∈ S, 2 ≤ K T ∧ K T ≤ m ∧
      (K T ≠ 2 → K T ≠ m → (0,K T - 1) ∈ P T))
    (W : Finset (ℕ × ℕ)) :
    let F := S.filter (fun T => P T = W)
    F.card ≤ (W.filter (fun d => d.1 = 0)).card +
      (if 2 ∈ F.image K then 1 else 0) + (if m ∈ F.image K then 1 else 0) := by
  intro F
  let J := F.image K
  have hf : J.card = F.card := by
    apply card_image_of_injOn
    intro T ht U hu
    obtain ⟨ht',hp⟩ := mem_filter.mp ht
    obtain ⟨hu',hq⟩ := mem_filter.mp hu
    exact hinj T ht' U hu' (hp.trans hq.symm)
  have hc : ((J.erase 2).erase m).card ≤ (W.filter (fun d => d.1 = 0)).card := by
    apply card_le_card_of_injOn (fun k => (0,k-1))
    · intro k h
      obtain ⟨hm',h2'⟩ := mem_erase.mp h
      obtain ⟨h2,hj⟩ := mem_erase.mp h2'
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hj
      obtain ⟨ht,rfl⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨(hk T ht).2.2 h2 hm',rfl⟩
    · have low {k} (h : k ∈ (J.erase 2).erase m) : 2 ≤ k := by
        obtain ⟨T,hT,rfl⟩ := mem_image.mp (mem_of_mem_erase (mem_of_mem_erase h))
        exact (hk T (mem_filter.mp hT).1).1
      intro k h l h' e
      have := low h
      have := low h'
      have he : k - 1 = l - 1 := congrArg Prod.snd e
      omega
  change F.card ≤ _ + (if 2 ∈ J then 1 else 0) + (if m ∈ J then 1 else 0)
  have erase_eq (A : Finset ℕ) (k : ℕ) :
      (A.erase k).card + (if k ∈ A then 1 else 0) = A.card := by
    by_cases h : k ∈ A
    · rw [if_pos h,card_erase_add_one h]
    · rw [if_neg h,erase_eq_of_notMem h,Nat.add_zero]
  have h2 := erase_eq J 2
  have h3 := erase_eq (J.erase 2) m
  by_cases hj : m ∈ J
  · rw [if_pos (mem_erase.mpr ⟨show m ≠ 2 by omega,hj⟩)] at h3
    rw [if_pos hj]
    omega
  · have hn : m ∉ J.erase 2 := fun h => hj (mem_of_mem_erase h)
    rw [if_neg hn] at h3
    rw [if_neg hj]
    omega

/-- Separate the repeated projections D from the whole image I. Opposite
endpoint lifts define a cross-intersecting pair A,B in D, with intersections
away from 0. Only D has to pay for more than one lift. -/
private lemma projected_count {m : ℕ} (hm : 5 ≤ m) (S : Finset (Finset (ℕ × ℕ)))
    (hs : ∀ T ∈ S, IsTriangulation (m+1) T)
    (hi : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    ∃ I D A B : Finset (Finset (ℕ × ℕ)),
      (∀ X ∈ I, IsTriangulation m X) ∧ D ⊆ I ∧
      (∀ X ∈ D, ∀ Y ∈ I, (X ∩ Y).Nonempty) ∧ A ⊆ D ∧ B ⊆ D ∧
      (∀ X ∈ A, ∀ Y ∈ B, ∃ d ∈ X ∩ Y, d.1 ≠ 0) ∧
      S.card + D.card ≤ I.card +
        (∑ X ∈ D, (X.filter (fun d => d.1 = 0)).card) + A.card + B.card := by
  obtain ⟨P,K,hp,hinj,hk,he⟩ := projection hm S hs
  let I := S.image P
  let F := fun X => S.filter (fun T => P T = X)
  let D := I.filter (fun X => 2 ≤ (F X).card)
  let A := D.filter (fun X => 2 ∈ (F X).image K)
  let B := D.filter (fun X => m ∈ (F X).image K)
  have hdi : D ⊆ I := filter_subset _ _
  refine ⟨I,D,A,B,?_,hdi,?_,filter_subset _ _,filter_subset _ _,?_,?_⟩
  · intro X hX
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hX
    exact hp _ hT
  · intro X hX Y hY
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hY
    have hx : 1 < (F X).card := (mem_filter.mp hX).2
    obtain ⟨T,hT,V,hV,htv⟩ := one_lt_card.mp hx
    obtain ⟨ht,pt⟩ := mem_filter.mp hT
    obtain ⟨hv,pv⟩ := mem_filter.mp hV
    by_cases h : K T = K U
    · have h' : K V ≠ K U := fun hh =>
        htv (hinj T ht V hv (pt.trans pv.symm) (h.trans hh.symm))
      obtain ⟨d,hd,_⟩ := projected_hits hs hi hp he hv hU h'
      rw [← pv]
      exact ⟨d,hd⟩
    · obtain ⟨d,hd,_⟩ := projected_hits hs hi hp he ht hU h
      rw [← pt]
      exact ⟨d,hd⟩
  · intro X hX Y hY
    obtain ⟨T,hT,h2⟩ := mem_image.mp (mem_filter.mp hX).2
    obtain ⟨U,hU,hM⟩ := mem_image.mp (mem_filter.mp hY).2
    obtain ⟨ht,pt⟩ := mem_filter.mp hT
    obtain ⟨hu,pu⟩ := mem_filter.mp hU
    obtain ⟨d,hd,hne⟩ := projected_hits hs hi hp he ht hu (by omega)
    rw [← pt,← pu]
    exact ⟨d,hd,hne h2 hM⟩
  · have sum_all : ∑ X ∈ I, (F X).card = S.card := by
      unfold F
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      exact filter_true_of_mem (fun T ht => mem_image_of_mem _ ht)
    have sum_light : ∑ X ∈ I \ D, (F X).card ≤ (I \ D).card := by
      calc
        _ ≤ ∑ _X ∈ I \ D, 1 := by
          refine sum_le_sum ?_
          intro X hX
          obtain ⟨hx,hn⟩ := mem_sdiff.mp hX
          have : ¬ 2 ≤ (F X).card := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
          omega
        _ = _ := by simp
    have sum_heavy : (∑ X ∈ D, (F X).card) ≤
        (∑ X ∈ D, (X.filter (fun d => d.1 = 0)).card) + A.card + B.card := by
      calc
        _ ≤ ∑ X ∈ D, ((X.filter (fun d => d.1 = 0)).card +
            (if 2 ∈ (F X).image K then 1 else 0) +
            (if m ∈ (F X).image K then 1 else 0)) :=
          sum_le_sum (fun X _ => fiber_count hm S P K hinj hk X)
        _ = _ := by simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul,
          mul_one, A, B]
    have split_sum := sum_sdiff hdi (f := fun X => (F X).card)
    have split_card := card_sdiff_add_card_eq_card hdi
    omega

/-- One-step rotation always supplies one distinct missing projection per
repeated projection. This handles all families of average multiplicity at most two
on the repeated part. -/
private lemma rotation_supply (m : ℕ) (D : Finset (Finset (ℕ × ℕ)))
    (hd : ∀ X ∈ D, IsTriangulation m X) :
    ∃ W : Finset (Finset (ℕ × ℕ)), D.card ≤ W.card ∧
      ∀ Y ∈ W, IsTriangulation m Y ∧ ∃ X ∈ D, Disjoint X Y := by
  let r := fun d : ℕ × ℕ =>
    if d.1 < d.2 ∧ d.2 < m then
      if d.2 + 1 = m then (0,d.1 + 1) else (d.1 + 1,d.2 + 1)
    else d
  obtain ⟨hr, hrot⟩ := rotate_tri m r (fun _ => rfl)
  refine ⟨D.image (Finset.image r), ?_, ?_⟩
  · exact (card_image_of_injective _ (Finset.image_injective hr)).ge
  · intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    exact ⟨(hrot X (hd X hx)).1,X,hx,(hrot X (hd X hx)).2⟩

private lemma combine_supply {m : ℕ} (hm : 5 ≤ m) {I D W : Finset (Finset (ℕ × ℕ))}
    (hi : ∀ X ∈ I, IsTriangulation m X)
    (hh : ∀ X ∈ D, ∀ Y ∈ I, (X ∩ Y).Nonempty)
    (hw : ∀ Y ∈ W, IsTriangulation m Y ∧ ∃ X ∈ D, Disjoint X Y) :
    I.card + W.card ≤ catalan (m - 2) := by
  have hdis : Disjoint I W := by
    apply disjoint_left.mpr
    intro Y hy hy'
    obtain ⟨X,hx,hxy⟩ := (hw Y hy').2
    obtain ⟨d,hd⟩ := hh X hx Y hy
    exact disjoint_left.mp hxy (mem_inter.mp hd).1 (mem_inter.mp hd).2
  rw [← card_union_of_disjoint hdis]
  apply catalan_upper m (by omega)
  intro T ht
  rcases mem_union.mp ht with h | h
  · exact hi T h
  · exact (hw T h).1

/-- The images under a one-step rotation in either direction both lie in
the disjoint neighborhood. Their overlap is measured by a two-step shift. -/
private lemma two_rotations {m : ℕ} (D : Finset (Finset (ℕ × ℕ)))
    (hd : ∀ X ∈ D, IsTriangulation m X)
    (r : ℕ × ℕ → ℕ × ℕ)
    (hr : ∀ d, r d = if d.1 < d.2 ∧ d.2 < m then
        if d.2 + 1 = m then (0,d.1+1) else (d.1+1,d.2+1)
      else d) :
    let R := Finset.image r
    ∃ W : Finset (Finset (ℕ × ℕ)),
      W.card + (D ∩ (D.image R).image R).card = 2 * D.card ∧
      ∀ Y ∈ W, IsTriangulation m Y ∧ ∃ X ∈ D, Disjoint X Y := by
  classical
  intro R
  obtain ⟨hinj,hrot⟩ := rotate_tri m r hr
  have hir : Function.Injective R := Finset.image_injective hinj
  let V := ((range m ×ˢ range m).powerset).filter (IsTriangulation m)
  have hv {X} : X ∈ V ↔ IsTriangulation m X := by
    refine ⟨fun h => (mem_filter.mp h).2,fun ht => mem_filter.mpr ⟨mem_powerset.mpr ?_,ht⟩⟩
    intro d h
    have h' := ht.2.1 d h
    exact mem_product.mpr ⟨mem_range.mpr (h'.1.trans h'.2.1),mem_range.mpr h'.2.1⟩
  have onto : V.image R = V := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective _ hir).ge
    intro Y hY
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hY
    exact hv.mpr (hrot _ (hv.mp hx)).1
  let B := V.filter (fun X => R X ∈ D)
  have back : B.image R = D := by
    ext Y
    constructor
    · intro hy
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hX).2
    · intro hy
      have hy' : Y ∈ V.image R := onto.symm ▸ (hv.mpr (hd Y hy))
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hy'
      exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hX,hy⟩,rfl⟩
  refine ⟨B ∪ D.image R,?_,?_⟩
  · have hinter : (B ∩ D.image R).card = (D ∩ (D.image R).image R).card := by
      rw [← card_image_of_injective (B ∩ D.image R) hir,image_inter _ _ hir,back]
    have hb : B.card = D.card := (card_image_of_injective B hir).symm.trans (congrArg card back)
    have hd' := card_image_of_injective D hir
    have hh := card_union_add_card_inter B (D.image R)
    omega
  · intro Y hY
    rcases mem_union.mp hY with h | h
    · obtain ⟨hy,hy'⟩ := mem_filter.mp h
      exact ⟨hv.mp hy,R Y,hy',(hrot Y (hv.mp hy)).2.symm⟩
    · obtain ⟨X,hx,rfl⟩ := mem_image.mp h
      exact ⟨(hrot X (hd X hx)).1,X,hx,(hrot X (hd X hx)).2⟩

private lemma pentagon {S : Finset (Finset (ℕ × ℕ))}
    (hs : ∀ T ∈ S, IsTriangulation 5 T)
    (hi : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    S.card ≤ catalan (5-3) := by
  obtain ⟨W,hc,hw⟩ := rotation_supply 5 S hs
  have h := combine_supply (m := 5) le_rfl hs hi hw
  have h₃ : catalan (5-2) = 5 := catalan_three
  have h₂ : catalan (5-3) = 2 := catalan_two
  omega

/-- Combine the two endpoint families by taking their intersection P and
the complement B of their union. The difference of their sizes measures
the exact correction to the degree budget. -/
private lemma supply (h1 : H1) (h2 : H2) {m : ℕ} (hm : 5 ≤ m)
    {D A C : Finset (Finset (ℕ × ℕ))}
    (hd : ∀ X ∈ D, IsTriangulation m X)
    (hi : ∀ X ∈ D, ∀ Y ∈ D, (X ∩ Y).Nonempty)
    (hc : D.card ≤ catalan (m - 3))
    (ha : A ⊆ D) (hb : C ⊆ D)
    (hac : ∀ X ∈ A, ∀ Y ∈ C, ∃ d ∈ X ∩ Y, d.1 ≠ 0) :
    ∃ W : Finset (Finset (ℕ × ℕ)),
      (∑ X ∈ D, (X.filter (fun d => d.1 = 0)).card) + A.card + C.card ≤
        W.card + D.card ∧
      ∀ Y ∈ W, IsTriangulation m Y ∧ ∃ X ∈ D, Disjoint X Y := by
  let P := A ∩ C
  let B := D \ (A ∪ C)
  have hP : P ⊆ D := inter_subset_left.trans ha
  have hB : B ⊆ D := sdiff_subset
  have hpb : Disjoint P B := by
    apply disjoint_left.mpr
    intro X hx hx'
    exact (mem_sdiff.mp hx').2 (mem_union_left _ (mem_inter.mp hx).1)
  have meet : ∀ X ∈ P, ∀ Y ∈ D, Y ∉ B → ∃ d ∈ X ∩ Y, d.1 ≠ 0 := by
    intro X hx Y hy hno
    have hy' : Y ∈ A ∪ C := by
      by_contra h
      exact hno (mem_sdiff.mpr ⟨hy,h⟩)
    obtain ⟨hxa,hxc⟩ := mem_inter.mp hx
    rcases mem_union.mp hy' with h | h
    · rw [inter_comm]
      exact hac Y h X hxc
    · exact hac X hxa Y h
  have hp : (A ∪ C).card + P.card = A.card + C.card := card_union_add_card_inter A C
  have hq : B.card + (A ∪ C).card = D.card := card_sdiff_add_card_eq_card (union_subset ha hb)
  let w := ∑ X ∈ D, (X.filter (fun d => d.1 = 0)).card
  let r := fun d : ℕ × ℕ =>
    if d.1 < d.2 ∧ d.2 < m then
      if d.2 + 1 = m then (0,d.1+1) else (d.1+1,d.2+1)
    else d
  let R := Finset.image r
  obtain ⟨W,hw,hw'⟩ := two_rotations D hd r (fun _ => rfl)
  change W.card + (D ∩ (D.image R).image R).card = 2 * D.card at hw
  by_cases small : w + P.card ≤ W.card + B.card
  · exact ⟨W, by omega, hw'⟩
  by_cases h : P.card ≤ B.card
  · have needed : 2 * D.card < w + (D ∩ (D.image R).image R).card := by omega
    obtain ⟨V,hv,hv'⟩ := h1 m hm D hd hi hc needed
    exact ⟨V,by omega,hv'⟩
  · have needed : 2 * D.card + B.card < w + P.card + (D ∩ (D.image R).image R).card := by omega
    obtain ⟨V,hv,hv'⟩ := h2 m hm D hd hi hc P B hP hB hpb (by omega) meet needed
    exact ⟨V,by omega,hv'⟩

private lemma family_bound (h1 : H1) (h2 : H2) (n : ℕ) (hn : 5 ≤ n) :
    ∀ S : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ S, IsTriangulation n T) → (∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) →
    S.card ≤ catalan (n-3) := by
  induction n,hn using Nat.le_induction with
  | base => exact fun _ h h' => pentagon h h'
  | succ m hm ih =>
    intro S hs hi
    obtain ⟨I,D,A,B,ht,hdi,hh,ha,hb,hab,hcount⟩ := projected_count hm S hs hi
    have hd : ∀ X ∈ D, IsTriangulation m X := fun X hx => ht X (hdi hx)
    have hint : ∀ X ∈ D, ∀ Y ∈ D, (X ∩ Y).Nonempty :=
      fun X hx Y hy => hh X hx Y (hdi hy)
    obtain ⟨W,hw,hw'⟩ := supply h1 h2 hm hd hint (ih D hd hint) ha hb hab
    have bound := combine_supply hm ht hh hw'
    rw [show m + 1 - 3 = m - 2 by omega]
    omega

end

theorem main : H1 → H2 → OMA.R_mo_114646_R2.H2 := by
  intro h1 h2 n hn S hs hi _ _
  exact family_bound h1 h2 n (by omega) S hs hi

end OMA.R_mo_114646_R2_H2_R1
