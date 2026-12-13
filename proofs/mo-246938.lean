import OMAStatements.S_mo_246938
import Mathlib

theorem A246938 (z : ℝ × ℝ) : z ∈ segment ℝ ((1:ℝ), (0:ℝ)) ((0:ℝ), (0:ℝ)) ↔ z.2 = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ 1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h2, h0, h1⟩
    refine ⟨1 - z.1, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> simp [h2]

theorem B246938 (z : ℝ × ℝ) : z ∈ segment ℝ ((0:ℝ), (0:ℝ)) ((0:ℝ), (1:ℝ)) ↔ z.1 = 0 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h2, h0, h1⟩
    refine ⟨z.2, ⟨h0, h1⟩, ?_⟩
    ext <;> simp [h2]

theorem C246938 (a b : ℝ × ℝ)
    (h : segment ℝ a b ⊆ segment ℝ ((1:ℝ), (0:ℝ)) ((0:ℝ), (0:ℝ)) ∪ segment ℝ ((0:ℝ), (0:ℝ)) ((0:ℝ), (1:ℝ))) :
    segment ℝ a b ⊆ segment ℝ ((1:ℝ), (0:ℝ)) ((0:ℝ), (0:ℝ)) ∨
      segment ℝ a b ⊆ segment ℝ ((0:ℝ), (0:ℝ)) ((0:ℝ), (1:ℝ)) := by
  have ha := h (left_mem_segment ℝ a b)
  have hb := h (right_mem_segment ℝ a b)
  have hA := convex_segment (𝕜 := ℝ) ((1:ℝ), (0:ℝ)) ((0:ℝ), (0:ℝ))
  have hB := convex_segment (𝕜 := ℝ) ((0:ℝ), (0:ℝ)) ((0:ℝ), (1:ℝ))
  by_cases ha1 : a ∈ segment ℝ ((1:ℝ), (0:ℝ)) ((0:ℝ), (0:ℝ))
  · by_cases hb1 : b ∈ segment ℝ ((1:ℝ), (0:ℝ)) ((0:ℝ), (0:ℝ))
    · exact Or.inl (hA.segment_subset ha1 hb1)
    · have hb2 : b ∈ segment ℝ ((0:ℝ), (0:ℝ)) ((0:ℝ), (1:ℝ)) := hb.resolve_left hb1
      by_cases ha2 : a ∈ segment ℝ ((0:ℝ), (0:ℝ)) ((0:ℝ), (1:ℝ))
      · exact Or.inr (hB.segment_subset ha2 hb2)
      · exfalso
        rw [A246938] at ha1 hb1; rw [B246938] at ha2 hb2
        have hm : (1/2 : ℝ) • a + (1/2 : ℝ) • b ∈ segment ℝ a b :=
          ⟨(1/2 : ℝ), (1/2 : ℝ), by norm_num, by norm_num, by norm_num, rfl⟩
        rcases h hm with hm | hm
        · rw [A246938] at hm; simp at hm
          have : 0 < b.2 := by
            rcases lt_or_eq_of_le hb2.2.1 with h' | h'
            · exact h'
            · exact absurd ⟨h'.symm, by linarith, by linarith⟩ hb1
          linarith
        · rw [B246938] at hm; simp at hm
          have : 0 < a.1 := by
            rcases lt_or_eq_of_le ha1.2.1 with h' | h'
            · exact h'
            · exact absurd ⟨h'.symm, by linarith, by linarith⟩ ha2
          linarith
  · have ha2 : a ∈ segment ℝ ((0:ℝ), (0:ℝ)) ((0:ℝ), (1:ℝ)) := ha.resolve_left ha1
    by_cases hb2 : b ∈ segment ℝ ((0:ℝ), (0:ℝ)) ((0:ℝ), (1:ℝ))
    · exact Or.inr (hB.segment_subset ha2 hb2)
    · have hb1 : b ∈ segment ℝ ((1:ℝ), (0:ℝ)) ((0:ℝ), (0:ℝ)) := hb.resolve_right hb2
      exfalso
      rw [A246938] at ha1 hb1; rw [B246938] at ha2 hb2
      have hm : (1/2 : ℝ) • a + (1/2 : ℝ) • b ∈ segment ℝ a b :=
        ⟨(1/2 : ℝ), (1/2 : ℝ), by norm_num, by norm_num, by norm_num, rfl⟩
      rcases h hm with hm | hm
      · rw [A246938] at hm; simp at hm
        have : 0 < a.2 := by
          rcases lt_or_eq_of_le ha2.2.1 with h' | h'
          · exact h'
          · exact absurd ⟨h'.symm, by linarith, by linarith⟩ ha1
        linarith
      · rw [B246938] at hm; simp at hm
        have : 0 < b.1 := by
          rcases lt_or_eq_of_le hb1.2.1 with h' | h'
          · exact h'
          · exact absurd ⟨h'.symm, by linarith, by linarith⟩ hb2
        linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246938.main) := by
  intro H
  set p : ℝ × ℝ := ((1:ℝ), (0:ℝ)) with hp
  set q : ℝ × ℝ := ((0:ℝ), (0:ℝ)) with hq
  set r : ℝ × ℝ := ((0:ℝ), (1:ℝ)) with hr
  have hpq : p ≠ q := by simp [hp, hq]
  have hqr : q ≠ r := by simp [hq, hr]
  have hpr : p ≠ r := by simp [hp, hr]
  have hint : segment ℝ p q ∩ segment ℝ q r = {q} := by
    ext z; rw [Set.mem_inter_iff, hp, hq, hr, A246938, B246938, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩; ext <;> simp [h1, h2]
    · rintro rfl; simp
  have hpB : p ∉ segment ℝ q r := by rw [hq, hr, B246938]; simp [hp]
  have hrA : r ∉ segment ℝ p q := by rw [hp, hq, A246938]; simp [hr]
  have hAB : segment ℝ p q ≠ segment ℝ q r := by
    intro h; exact hpB (h ▸ left_mem_segment ℝ p q)
  have hL : OMA.S_mo_246938.straightFacets (segment ℝ p q ∪ segment ℝ q r) = {segment ℝ p q, segment ℝ q r} := by
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, b, hab, rfl⟩, hsub, hmax⟩
      rcases C246938 a b hsub with h | h
      · left
        exact le_antisymm h (hmax p q hpq h Set.subset_union_left)
      · right
        exact le_antisymm h (hmax q r hqr h Set.subset_union_right)
    · rintro (rfl | rfl)
      · refine ⟨⟨p, q, hpq, rfl⟩, Set.subset_union_left, fun a b hab h1 h2 => ?_⟩
        rcases C246938 a b h2 with h | h
        · exact h
        · exact absurd (h (h1 (left_mem_segment ℝ p q))) hpB
      · refine ⟨⟨q, r, hqr, rfl⟩, Set.subset_union_right, fun a b hab h1 h2 => ?_⟩
        rcases C246938 a b h2 with h | h
        · exact absurd (h (h1 (right_mem_segment ℝ q r))) hrA
        · exact h
  have hR : OMA.S_mo_246938.straightFacets (convexHull ℝ ({p, r} : Set (ℝ × ℝ))) ⊆ {segment ℝ p r} := by
    rintro e ⟨⟨a, b, hab, rfl⟩, hsub, hmax⟩
    rw [convexHull_pair] at hsub hmax
    exact le_antisymm hsub (hmax p r hpr hsub le_rfl)
  have h1 := H p q r hpq hqr hpr hint
  rw [hL, Set.ncard_pair hAB] at h1
  have h2 := Set.ncard_le_ncard hR (Set.finite_singleton _)
  rw [Set.ncard_singleton] at h2
  omega
