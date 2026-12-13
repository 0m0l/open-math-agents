import OMAStatements.S_mo_369111
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369111.main := by
  intro Q openInQ a b m H
  have hQ : Q = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := rfl
  have hfr : ∀ x y : ℝ, (x, y) ∈ frontier Q ↔
      ((0 ≤ x ∧ x ≤ 1) ∧ (y = 0 ∨ y = 1)) ∨ ((x = 0 ∨ x = 1) ∧ (0 ≤ y ∧ y ≤ 1)) := by
    intro x y
    rw [hQ, frontier_prod_eq, closure_Icc, frontier_Icc (by norm_num)]
    simp [Set.mem_prod]
  let OU : Set (ℝ × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) \
    ({((1 : ℝ) / 2, (1 : ℝ) / 6)} ∪ ({(1 : ℝ) / 2} ×ˢ Set.Icc ((1 : ℝ) / 3) 1))
  let OV : Set (ℝ × ℝ) := (Set.Ioo ((1 : ℝ) / 3) (2 / 3) ×ˢ Set.Ioo (-1 : ℝ) (1 / 6)) ∪
    (Set.Ioo ((2 : ℝ) / 5) (3 / 5) ×ˢ Set.Ioo ((1 : ℝ) / 6) (1 / 3))
  have hOU : IsOpen OU :=
    (isOpen_Ioo.prod isOpen_Ioo).sdiff
      (isClosed_singleton.union (isClosed_singleton.prod isClosed_Icc))
  have hOV : IsOpen OV :=
    (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)
  have memU : ∀ x y : ℝ, (x, y) ∈ Q ∩ OU ↔ 0 ≤ y ∧ 0 < x ∧ x < 1 ∧ y < 1 ∧
      ¬ (x = 1 / 2 ∧ y = 1 / 6) ∧ ¬ (x = 1 / 2 ∧ 1 / 3 ≤ y) := by
    intro x y
    simp only [hQ, OU, Set.mem_inter_iff, Set.mem_prod, Set.mem_diff, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Icc, Set.mem_Ioo, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨⟨h5, h6⟩, h7, h8⟩, h9⟩
      refine ⟨h3, h5, h6, h8, fun h => h9 (Or.inl h), fun h => h9 (Or.inr ⟨h.1, h.2, h8.le⟩)⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨⟨⟨h2.le, h3.le⟩, h1, h4.le⟩, ⟨⟨h2, h3⟩, by linarith, h4⟩, ?_⟩
      rintro (h | h)
      · exact h5 h
      · exact h6 ⟨h.1, h.2.1⟩
  have memV : ∀ x y : ℝ, (x, y) ∈ Q ∩ OV ↔ 0 ≤ y ∧
      ((1 / 3 < x ∧ x < 2 / 3 ∧ y < 1 / 6) ∨ (2 / 5 < x ∧ x < 3 / 5 ∧ 1 / 6 < y ∧ y < 1 / 3)) := by
    intro x y
    simp only [hQ, OV, Set.mem_inter_iff, Set.mem_prod, Set.mem_union, Set.mem_Icc,
      Set.mem_Ioo]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, (⟨⟨h5, h6⟩, h7, h8⟩ | ⟨⟨h5, h6⟩, h7, h8⟩)⟩
      · exact ⟨h3, Or.inl ⟨h5, h6, h8⟩⟩
      · exact ⟨h3, Or.inr ⟨h5, h6, h7, h8⟩⟩
    · rintro ⟨h0, (⟨h5, h6, h8⟩ | ⟨h5, h6, h7, h8⟩)⟩
      · exact ⟨⟨⟨by linarith, by linarith⟩, h0, by linarith⟩,
          Or.inl ⟨⟨h5, h6⟩, by linarith, h8⟩⟩
      · exact ⟨⟨⟨by linarith, by linarith⟩, h0, by linarith⟩, Or.inr ⟨⟨h5, h6⟩, h7, h8⟩⟩
  -- connectedness of U
  have hUconn : IsConnected (Q ∩ OU) := by
    have hA : IsPreconnected (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ico (0 : ℝ) 1) :=
      isPreconnected_Ioo.prod isPreconnected_Ico
    have hB : IsPreconnected (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / 6)) :=
      isPreconnected_Ioo.prod isPreconnected_Ico
    have hC : IsPreconnected (Set.Ioo ((1 : ℝ) / 2) 1 ×ˢ Set.Ico (0 : ℝ) 1) :=
      isPreconnected_Ioo.prod isPreconnected_Ico
    have hE : IsPreconnected (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo ((1 : ℝ) / 6) (1 / 3)) :=
      isPreconnected_Ioo.prod isPreconnected_Ioo
    have hAB := IsPreconnected.union ((1 : ℝ) / 4, 0) (by norm_num [Set.mem_prod])
      (by norm_num [Set.mem_prod]) hA hB
    have hABC := IsPreconnected.union ((3 : ℝ) / 4, 0) (by norm_num [Set.mem_prod])
      (by norm_num [Set.mem_prod]) hAB hC
    have hABCE := IsPreconnected.union ((1 : ℝ) / 4, 1 / 4) (by norm_num [Set.mem_prod])
      (by norm_num [Set.mem_prod]) hABC hE
    have heq : Q ∩ OU = ((Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ico (0 : ℝ) 1 ∪
        Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) (1 / 6)) ∪
        Set.Ioo ((1 : ℝ) / 2) 1 ×ˢ Set.Ico (0 : ℝ) 1) ∪
        Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo ((1 : ℝ) / 6) (1 / 3) := by
      ext ⟨x, y⟩
      rw [memU]
      simp only [Set.mem_union, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        rcases lt_trichotomy x (1 / 2) with hx | hx | hx
        · exact Or.inl (Or.inl (Or.inl ⟨⟨h2, hx⟩, h1, h4⟩))
        · rcases lt_trichotomy y (1 / 6) with hy | hy | hy
          · exact Or.inl (Or.inl (Or.inr ⟨⟨h2, h3⟩, h1, hy⟩))
          · exact absurd ⟨hx, hy⟩ h5
          · have : y < 1 / 3 := by
              by_contra hc
              exact h6 ⟨hx, by linarith⟩
            exact Or.inr ⟨⟨h2, h3⟩, hy, this⟩
        · exact Or.inl (Or.inr ⟨⟨hx, h3⟩, h1, h4⟩)
      · rintro (((⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨⟨h1, h2⟩, h3, h4⟩) |
          ⟨⟨h1, h2⟩, h3, h4⟩)
        · refine ⟨h3, h1, by linarith, h4, ?_, ?_⟩ <;> rintro ⟨hx, _⟩ <;> linarith
        · refine ⟨h3, h1, h2, by linarith, ?_, ?_⟩ <;> rintro ⟨_, hy⟩ <;> linarith
        · refine ⟨h3, by linarith, h2, h4, ?_, ?_⟩ <;> rintro ⟨hx, _⟩ <;> linarith
        · refine ⟨by linarith, h1, h2, by linarith, ?_, ?_⟩ <;> rintro ⟨_, hy⟩ <;> linarith
    refine ⟨⟨((1 : ℝ) / 4, 0), ?_⟩, heq ▸ hABCE⟩
    rw [memU]; norm_num
  have hUfr : Q ∩ OU ∩ frontier Q = (Set.Ioo (0 : ℝ) 1).prod ({0} : Set ℝ) := by
    ext ⟨x, y⟩
    rw [Set.mem_inter_iff, memU, hfr]
    show _ ↔ x ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ ({0} : Set ℝ)
    simp only [Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, -, -⟩, (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)⟩
      · exact ⟨⟨h2, h3⟩, rfl⟩
      · linarith
      · linarith
      · linarith
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      refine ⟨⟨le_rfl, h1, h2, by norm_num, ?_, ?_⟩, Or.inl ⟨⟨h1.le, h2.le⟩, Or.inl rfl⟩⟩
      · rintro ⟨-, h⟩; norm_num at h
      · rintro ⟨-, h⟩; norm_num at h
  have hVU : Q ∩ OV ⊆ Q ∩ OU := by
    rintro ⟨x, y⟩ h
    rw [memV] at h
    rw [memU]
    rcases h with ⟨h0, (⟨h5, h6, h8⟩ | ⟨h5, h6, h7, h8⟩)⟩
    · refine ⟨h0, by linarith, by linarith, by linarith, ?_, ?_⟩ <;> rintro ⟨_, hy⟩ <;> linarith
    · refine ⟨h0, by linarith, by linarith, by linarith, ?_, ?_⟩ <;> rintro ⟨_, hy⟩ <;> linarith
  have hVfr : Q ∩ OV ∩ frontier Q = (Set.Ioo ((1 : ℝ) / 3) (2 / 3)).prod ({0} : Set ℝ) := by
    ext ⟨x, y⟩
    rw [Set.mem_inter_iff, memV, hfr]
    show _ ↔ x ∈ Set.Ioo ((1 : ℝ) / 3) (2 / 3) ∧ y ∈ ({0} : Set ℝ)
    simp only [Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, (⟨h5, h6, h8⟩ | ⟨h5, h6, h7, h8⟩)⟩, (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)⟩
      all_goals first
        | exact ⟨⟨h5, h6⟩, rfl⟩
        | (exfalso; linarith)
        | (exfalso; norm_num at h5 h6 h7 h8)
        | (exfalso; norm_num at h5 h6 h8)
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨⟨le_rfl, Or.inl ⟨h1, h2, by norm_num⟩⟩,
        Or.inl ⟨⟨by linarith, by linarith⟩, Or.inl rfl⟩⟩
  have haUV : a ∈ (Q ∩ OU) \ (Q ∩ OV) := by
    refine ⟨?_, ?_⟩
    · show ((1 : ℝ) / 4, (0 : ℝ)) ∈ Q ∩ OU
      rw [memU]; norm_num
    · show ((1 : ℝ) / 4, (0 : ℝ)) ∉ Q ∩ OV
      rw [memV]; norm_num
  have hsep : b ∉ connectedComponentIn ((Q ∩ OU) \ (Q ∩ OV)) a := by
    intro hb
    have hsub : connectedComponentIn ((Q ∩ OU) \ (Q ∩ OV)) a ⊆
        {p : ℝ × ℝ | p.1 < 1 / 2} ∪ {p : ℝ × ℝ | 1 / 2 < p.1} := by
      rintro ⟨x, y⟩ hp
      have hp' := connectedComponentIn_subset _ _ hp
      rcases hp' with ⟨hU, hV⟩
      rw [memU] at hU
      rw [memV] at hV
      rcases lt_trichotomy x (1 / 2) with hx | hx | hx
      · exact Or.inl hx
      · exfalso
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hU
        rcases lt_trichotomy y (1 / 6) with hy | hy | hy
        · exact hV ⟨h1, Or.inl ⟨by linarith, by linarith, hy⟩⟩
        · exact h5 ⟨hx, hy⟩
        · by_cases hy3 : y < 1 / 3
          · exact hV ⟨h1, Or.inr ⟨by linarith, by linarith, hy, hy3⟩⟩
          · exact h6 ⟨hx, by linarith⟩
      · exact Or.inr hx
    have hl := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt continuous_fst continuous_const) (isOpen_lt continuous_const continuous_fst)
      (by
        rw [Set.disjoint_left]
        intro p hp1 hp2
        simp only [Set.mem_setOf_eq] at hp1 hp2
        linarith)
      hsub ⟨a, mem_connectedComponentIn haUV, show (1 : ℝ) / 4 < 1 / 2 by norm_num⟩
    have := hl hb
    simp only [Set.mem_setOf_eq] at this
    norm_num [b] at this
  refine H (Q ∩ OU) (Q ∩ OV) ⟨OU, hOU, rfl⟩ hUconn hUfr hVU ⟨OV, hOV, rfl⟩ hVfr hsep ?_
  -- the component of V through m lies in the lower rectangle
  have hmV : m ∈ Q ∩ OV := by
    show ((1 : ℝ) / 2, (0 : ℝ)) ∈ Q ∩ OV
    rw [memV]; norm_num
  have hcomp : connectedComponentIn (Q ∩ OV) m ⊆
      {p : ℝ × ℝ | 1 / 3 < p.1 ∧ p.1 < 2 / 3 ∧ p.2 < 1 / 6} := by
    have hsub : connectedComponentIn (Q ∩ OV) m ⊆
        {p : ℝ × ℝ | p.2 < 1 / 6} ∪ {p : ℝ × ℝ | 1 / 6 < p.2} := by
      rintro ⟨x, y⟩ hp
      have hp' := connectedComponentIn_subset _ _ hp
      rw [memV] at hp'
      rcases hp' with ⟨_, (⟨_, _, h⟩ | ⟨_, _, h, _⟩)⟩
      · exact Or.inl h
      · exact Or.inr h
    have hl := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt continuous_snd continuous_const) (isOpen_lt continuous_const continuous_snd)
      (by
        rw [Set.disjoint_left]
        intro p hp1 hp2
        simp only [Set.mem_setOf_eq] at hp1 hp2
        linarith)
      hsub ⟨m, mem_connectedComponentIn hmV, show (0 : ℝ) < 1 / 6 by norm_num⟩
    rintro ⟨x, y⟩ hp
    have h1 := hl hp
    have hp' := connectedComponentIn_subset _ _ hp
    rw [memV] at hp'
    simp only [Set.mem_setOf_eq] at h1 ⊢
    rcases hp' with ⟨_, (⟨h5, h6, h8⟩ | ⟨h5, h6, h7, h8⟩)⟩
    · exact ⟨h5, h6, h8⟩
    · exfalso; linarith
  -- an explicit connected path from a to b avoiding that component
  let P : Set (ℝ × ℝ) := ({(1 : ℝ) / 4} ×ˢ Set.Icc (0 : ℝ) (1 / 4) ∪
      Set.Icc ((1 : ℝ) / 4) (3 / 4) ×ˢ {(1 : ℝ) / 4}) ∪ {(3 : ℝ) / 4} ×ˢ Set.Icc (0 : ℝ) (1 / 4)
  have hP : IsPreconnected P := by
    have h1 : IsPreconnected ({(1 : ℝ) / 4} ×ˢ Set.Icc (0 : ℝ) (1 / 4)) :=
      isPreconnected_singleton.prod isPreconnected_Icc
    have h2 : IsPreconnected (Set.Icc ((1 : ℝ) / 4) (3 / 4) ×ˢ {(1 : ℝ) / 4}) :=
      isPreconnected_Icc.prod isPreconnected_singleton
    have h3 : IsPreconnected ({(3 : ℝ) / 4} ×ˢ Set.Icc (0 : ℝ) (1 / 4)) :=
      isPreconnected_singleton.prod isPreconnected_Icc
    have h12 := IsPreconnected.union ((1 : ℝ) / 4, 1 / 4) (by norm_num [Set.mem_prod])
      (by norm_num [Set.mem_prod]) h1 h2
    exact IsPreconnected.union ((3 : ℝ) / 4, 1 / 4) (by norm_num [Set.mem_prod])
      (by norm_num [Set.mem_prod]) h12 h3
  have hPsub : P ⊆ (Q ∩ OU) \ connectedComponentIn (Q ∩ OV) m := by
    rintro ⟨x, y⟩ hp
    simp only [P, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc] at hp
    refine ⟨?_, fun hc => ?_⟩
    · rw [memU]
      rcases hp with ((⟨rfl, h1, h2⟩ | ⟨⟨h1, h2⟩, rfl⟩) | ⟨rfl, h1, h2⟩)
      · refine ⟨h1, by norm_num, by norm_num, by linarith, ?_, ?_⟩ <;>
          rintro ⟨hx, _⟩ <;> norm_num at hx
      · refine ⟨by norm_num, by linarith, by linarith, by norm_num, ?_, ?_⟩ <;>
          rintro ⟨_, hy⟩ <;> norm_num at hy
      · refine ⟨h1, by norm_num, by norm_num, by linarith, ?_, ?_⟩ <;>
          rintro ⟨hx, _⟩ <;> norm_num at hx
    · have := hcomp hc
      simp only [Set.mem_setOf_eq] at this
      rcases hp with ((⟨rfl, h1, h2⟩ | ⟨⟨h1, h2⟩, rfl⟩) | ⟨rfl, h1, h2⟩)
      · norm_num at this
      · norm_num at this
      · norm_num at this
  have hPsub' := hP.subset_connectedComponentIn
    (show a ∈ P by norm_num [P, a, Set.mem_prod]) hPsub
  exact hPsub' (show b ∈ P by norm_num [P, b, Set.mem_prod])
