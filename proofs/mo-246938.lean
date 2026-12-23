import OMAStatements.S_mo_246938
import Mathlib

-- Problem: Facet counting argument for polytopes
-- Upstream: formal-conjectures statements/mo-246938.lean:0 (declaration OMA.S_mo_246938.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMAAux246938

open OMA.S_mo_246938

def P0 : Plane := (0, 0)
def Q0 : Plane := (1, 0)
def R0 : Plane := (1, 1)

lemma memA1 (z : Plane) : z ∈ segment ℝ P0 Q0 ↔ z.2 = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [P0, Q0, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero,
      zero_add]
    exact ⟨trivial, hb, by linarith⟩
  · rintro ⟨h2, h0, h1⟩
    refine ⟨1 - z.1, z.1, by linarith, h0, by ring, ?_⟩
    ext <;> simp [P0, Q0, h2]

lemma memA2 (z : Plane) : z ∈ segment ℝ Q0 R0 ↔ z.1 = 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Q0, R0, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, zero_add]
    exact ⟨hab, hb, by linarith⟩
  · rintro ⟨h1, h0, h2⟩
    refine ⟨1 - z.2, z.2, by linarith, h0, by ring, ?_⟩
    ext <;> simp [Q0, R0, h1]

lemma mid_mem (a b : Plane) : (1/2 : ℝ) • a + (1/2 : ℝ) • b ∈ segment ℝ a b :=
  ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩

lemma mixed (a b : Plane) (ha : a ∈ segment ℝ P0 Q0) (hb : b ∈ segment ℝ Q0 R0)
    (ha2 : a ∉ segment ℝ Q0 R0) (hb1 : b ∉ segment ℝ P0 Q0)
    (hU : segment ℝ a b ⊆ segment ℝ P0 Q0 ∪ segment ℝ Q0 R0) : False := by
  rw [memA1] at ha hb1
  rw [memA2] at hb ha2
  have ha1 : a.1 ≠ 1 := fun h => ha2 ⟨h, by rw [ha.1], by rw [ha.1]; norm_num⟩
  have hb2 : b.2 ≠ 0 := fun h => hb1 ⟨h, by rw [hb.1]; norm_num, by rw [hb.1]⟩
  have hm := hU (mid_mem a b)
  rcases hm with hm | hm
  · rw [memA1] at hm
    have := hm.1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ha.1] at this
    exact hb2 (by linarith)
  · rw [memA2] at hm
    have := hm.1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hb.1] at this
    exact ha1 (by linarith)

lemma arms (a b : Plane) (hU : segment ℝ a b ⊆ segment ℝ P0 Q0 ∪ segment ℝ Q0 R0) :
    segment ℝ a b ⊆ segment ℝ P0 Q0 ∨ segment ℝ a b ⊆ segment ℝ Q0 R0 := by
  have ha := hU (left_mem_segment ℝ a b)
  have hb := hU (right_mem_segment ℝ a b)
  by_cases h1 : a ∈ segment ℝ P0 Q0 ∧ b ∈ segment ℝ P0 Q0
  · exact Or.inl ((convex_segment P0 Q0).segment_subset h1.1 h1.2)
  by_cases h2 : a ∈ segment ℝ Q0 R0 ∧ b ∈ segment ℝ Q0 R0
  · exact Or.inr ((convex_segment Q0 R0).segment_subset h2.1 h2.2)
  exfalso
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact h1 ⟨ha, hb⟩
  · exact mixed a b ha hb (fun h => h2 ⟨h, hb⟩) (fun h => h1 ⟨ha, h⟩) hU
  · rw [segment_symm] at hU
    exact mixed b a hb ha (fun h => h2 ⟨ha, h⟩) (fun h => h1 ⟨h, hb⟩) hU
  · exact h2 ⟨ha, hb⟩

end OMAAux246938

open OMA.S_mo_246938 OMAAux246938 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246938.main) := by
  intro h
  have hPQ : P0 ≠ Q0 := by simp [P0, Q0]
  have hQR : Q0 ≠ R0 := by simp [Q0, R0]
  have hPR : P0 ≠ R0 := by simp [P0, R0]
  have hP2 : P0 ∉ segment ℝ Q0 R0 := by
    rw [memA2]; simp [P0]
  have hR1 : R0 ∉ segment ℝ P0 Q0 := by
    rw [memA1]; simp [R0]
  have hinter : segment ℝ P0 Q0 ∩ segment ℝ Q0 R0 = {Q0} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, memA1, memA2]
    constructor
    · rintro ⟨⟨h2, -, -⟩, h1, -, -⟩
      exact Prod.ext h1 h2
    · rintro rfl
      simp [Q0]
  have H := h P0 Q0 R0 hPQ hQR hPR hinter
  set U := segment ℝ P0 Q0 ∪ segment ℝ Q0 R0 with hUdef
  have hF : straightFacets U = {segment ℝ P0 Q0, segment ℝ Q0 R0} := by
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, b, hab, rfl⟩, hsub, hmax⟩
      rcases arms a b hsub with h1 | h1
      · left
        exact Set.Subset.antisymm h1 (hmax P0 Q0 hPQ h1 Set.subset_union_left)
      · right
        exact Set.Subset.antisymm h1 (hmax Q0 R0 hQR h1 Set.subset_union_right)
    · rintro (rfl | rfl)
      · refine ⟨⟨P0, Q0, hPQ, rfl⟩, Set.subset_union_left, fun a b _ h1 h2 => ?_⟩
        rcases arms a b h2 with h3 | h3
        · exact h3
        · exact absurd (h3 (h1 (left_mem_segment ℝ P0 Q0))) hP2
      · refine ⟨⟨Q0, R0, hQR, rfl⟩, Set.subset_union_right, fun a b _ h1 h2 => ?_⟩
        rcases arms a b h2 with h3 | h3
        · exact absurd (h3 (h1 (right_mem_segment ℝ Q0 R0))) hR1
        · exact h3
  have hne : segment ℝ P0 Q0 ≠ segment ℝ Q0 R0 := by
    intro he
    exact hP2 (he ▸ left_mem_segment ℝ P0 Q0)
  have hL : (straightFacets U).ncard = 2 := by
    rw [hF, Set.ncard_pair hne]
  have hRsub : straightFacets (convexHull ℝ ({P0, R0} : Set Plane)) ⊆ {segment ℝ P0 R0} := by
    rintro e ⟨⟨a, b, hab, rfl⟩, hsub, hmax⟩
    rw [convexHull_pair] at hsub hmax
    exact Set.Subset.antisymm hsub (hmax P0 R0 hPR hsub le_rfl)
  have hR : (straightFacets (convexHull ℝ ({P0, R0} : Set Plane))).ncard ≤ 1 := by
    calc _ ≤ ({segment ℝ P0 R0} : Set (Set Plane)).ncard :=
          Set.ncard_le_ncard hRsub (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  omega
