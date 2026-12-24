import OMAReductions.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1

/-! The nine-difference obstruction uses the argument in the Erdős 757 lower-bound reduction by @Dugongue. Each of the five progression edges has one of its three points as midpoint. Every one of the 243 midpoint patterns forces a parallelogram f i + f j = f u + f v among distinct points (a linear consequence found by linarith), which the nine-difference count rules out. -/

open scoped Pointwise Classical
open Finset

private lemma edgeMiddle757 {x y z : ℝ}
    (h : ∃ a b c : ℝ, a < b ∧ b < c ∧ a+c=2*b ∧ ({x,y,z} : Finset ℝ)={a,b,c})
    (hxy : x ≠ y := by simp) (hxz : x ≠ z := by simp) (hyz : y ≠ z := by simp) :
    x+y+z = 3*x ∨ x+y+z = 3*y ∨ x+y+z = 3*z := by
  obtain ⟨a,b,c,hab,hbc,hmid,he⟩ := h
  have hsum := congrArg (fun s : Finset ℝ => ∑ t ∈ s, t) he
  simp [hxy,hxz,hyz,hab.ne,hbc.ne,(hab.trans hbc).ne] at hsum
  have hb : b ∈ ({x,y,z} : Finset ℝ) := by rw [he]; simp
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with hb|hb|hb <;> [left; (right; left); (right; right)] <;> linarith

private lemma forbiddenFour757 {A : Finset ℝ}
    (hcond : ∀ B : Set ℝ, B ⊆ (A : Set ℝ) → B.ncard = 4 → 11 ≤ (B-B).ncard)
    (f : Fin 7 ↪ ℝ) (hf : ∀ i, f i ∈ A) (i j u v : Fin 7) (hn : [i,j,u,v].Nodup := by decide)
    (h : f i + f j = f u + f v := by linarith) : False := by
  let a := f i
  let b := f j
  let c := f u
  let d := f v
  change a+b=c+d at h
  have hBA : ({a,b,c,d} : Set ℝ) ⊆ A := by
    rintro t (rfl|rfl|rfl|rfl) <;> exact hf _
  have hB4 : ({a,b,c,d} : Set ℝ).ncard = 4 := by
    have he : ({a,b,c,d} : Set ℝ) = ↑([a,b,c,d].toFinset) := by ext t; simp
    rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
    · rfl
    · exact hn.map f.injective
  have hsub : ({a,b,c,d} : Set ℝ) - {a,b,c,d} ⊆
      {x | x ∈ [0,a-c,c-a,a-d,d-a,a-b,b-a,c-d,d-c]} := by
    rintro x ⟨t,ht,w,hw,rfl⟩
    simp only [Set.mem_setOf_eq,List.mem_cons]
    rcases ht with rfl|rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl|rfl <;>
      repeat (first | (left; linarith) | right)
  have h9 : _ ≤ 9 :=
    (Set.ncard_le_ncard hsub (List.finite_toSet _)).trans (OMA.R_Erdos757_erdos_757_variants_lowerBound_R1.ncard_list_le _)
  have := hcond _ hBA hB4
  omega

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1.H2 := by
  intro A c
  simp only [mem_filter, mem_powerset, insert_subset_iff, singleton_subset_iff]
  rintro ⟨f,p,q,r,s,t⟩
  have B := @forbiddenFour757 _ c f (fun i => by fin_cases i <;> simp [*])
  obtain ⟨h|h|h,h|h|h,h|h|h,h|h|h,h|h|h⟩ := edgeMiddle757 p.2, edgeMiddle757 q.2, edgeMiddle757 r.2,
    edgeMiddle757 s.2, edgeMiddle757 t.2
  all_goals first
    | exact B 1 4 3 6
    | exact B 0 4 1 5
    | exact B 0 3 2 6
    | exact B 3 4 5 6
    | exact B 0 2 3 5
    | exact B 0 6 1 3
    | exact B 3 6 4 5
    | exact B 1 2 3 4
    | exact B 1 3 2 6
    | exact B 1 3 4 6
    | exact B 1 5 2 4
    | exact B 1 5 4 6
    | exact B 2 4 3 5
    | exact B 2 6 3 5
    | exact B 1 2 5 6
    | exact B 1 6 3 4
    | exact B 1 4 2 5
    | exact B 0 1 2 4
