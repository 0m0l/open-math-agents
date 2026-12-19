import OMAReductions.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1

/-! The nine-difference obstruction uses the argument in the Erdős 757 lower-bound reduction by @Dugongue. For the five progression edges we enumerate their possible midpoints. Each leaf gives an explicit linear combination forcing a repeated point or a parallelogram. -/

open scoped Pointwise Classical
open Finset

private def middle757 (x y z : ℝ) : Prop :=
  x+y+z = 3*x ∨ x+y+z = 3*y ∨ x+y+z = 3*z

private lemma edgeMiddle757 {x y z : ℝ}
    (h : ∃ a b c : ℝ, a < b ∧ b < c ∧ a+c=2*b ∧ ({x,y,z} : Finset ℝ)={a,b,c})
    (hxy : x ≠ y := by simp) (hxz : x ≠ z := by simp) (hyz : y ≠ z := by simp) :
    middle757 x y z := by
  obtain ⟨a,b,c,hab,hbc,hmid,he⟩ := h
  have hsum := congrArg (fun s : Finset ℝ => ∑ t ∈ s, t) he
  simp [hxy,hxz,hyz,hab.ne,hbc.ne,(hab.trans hbc).ne] at hsum
  have hb : b ∈ ({x,y,z} : Finset ℝ) := by rw [he]; simp
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with hb|hb|hb
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

private lemma forbiddenFour757 {A : Finset ℝ}
    (hcond : ∀ B : Set ℝ, B ⊆ (A : Set ℝ) → B.ncard = 4 → 11 ≤ (B-B).ncard)
    (f : Fin 7 ↪ ℝ) (hf : ∀ i, f i ∈ A) (i j u v : Fin 7) (hn : [i,j,u,v].Nodup) :
    f i + f j ≠ f u + f v := by
  intro h
  let a := f i
  let b := f j
  let c := f u
  let d := f v
  change a+b=c+d at h
  have hBA : ({a,b,c,d} : Set ℝ) ⊆ A := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> exact hf _
  have hB4 : ({a,b,c,d} : Set ℝ).ncard = 4 := by
    have he : ({a,b,c,d} : Set ℝ) = ↑([a,b,c,d].toFinset) := by ext t; simp
    rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
    · rfl
    · exact hn.map f.injective
  have hsub : ({a,b,c,d} : Set ℝ) - {a,b,c,d} ⊆
      {x | x ∈ [0,a-c,c-a,a-d,d-a,a-b,b-a,c-d,d-c]} := by
    rintro x ⟨t,ht,w,hw,rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht hw
    simp only [Set.mem_setOf_eq,List.mem_cons,List.mem_singleton]
    rcases ht with e|e|e|e <;> rcases hw with g|g|g|g <;> rw [e,g] <;>
      repeat (first | (left; linarith) | right)
    all_goals linarith
  have listBound (l : List ℝ) : ({t | t ∈ l} : Set ℝ).ncard ≤ l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have he : {t | t ∈ a :: l} = insert a {t | t ∈ l} := by ext t; simp
      rw [he]
      exact (Set.ncard_insert_le _ _).trans (by simp; omega)
  have h9 : (({a,b,c,d} : Set ℝ)-{a,b,c,d}).ncard ≤ 9 :=
    (Set.ncard_le_ncard hsub (List.finite_toSet _)).trans (listBound _)
  have h11 := hcond _ hBA hB4
  omega


theorem OMA.solution : OMA.R_Erdos757_erdos_757_variants_lowerBound_R1_H1_R1.H2 := by
  classical
  intro A hcond
  dsimp only
  rintro ⟨f,k0,k1,k2,k3,k4⟩
  simp only [mem_filter, mem_powerset, insert_subset_iff, singleton_subset_iff] at k0 k1 k2 k3 k4
  have hf (i : Fin 7) : f i ∈ A := by fin_cases i <;> simp [*]
  have p := edgeMiddle757 k0.2
  have q := edgeMiddle757 k1.2
  have r := edgeMiddle757 k2.2
  have s := edgeMiddle757 k3.2
  have t := edgeMiddle757 k4.2
  have bad := forbiddenFour757 hcond f hf
  have B (i j u v : Fin 7) (h : [i,j,u,v].Nodup := by decide) (e : f i + f j = f u + f v := by linarith) : False := bad i j u v h e
  have I (i j : Fin 7) (h : i ≠ j := by decide) (e : f i = f j := by linarith) : False := f.injective.ne h e
  rcases p with h|h|h <;> rcases q with h|h|h
  exact B 1 2 3 4
  obtain h|h|h := r
  exact B 1 2 5 6
  obtain h|h|h := s
  obtain h|h|h := t
  exact I 0 1
  exact I 1 4
  exact I 1 6
  exact B 0 4 1 5
  exact B 0 6 1 3
  obtain h|h|h := s
  obtain h|h|h := t
  exact B 0 2 1 3
  exact I 0 3
  exact I 1 3
  exact B 0 4 1 5
  obtain h|h|h := t
  exact I 0 5
  exact B 0 3 4 6
  exact I 1 3
  obtain h|h|h := r
  exact B 1 2 5 6
  obtain h|h|h := s
  obtain h|h|h := t
  exact B 0 1 2 4
  exact I 1 3
  exact I 0 5
  obtain h|h|h := t
  exact I 0 3
  exact I 1 3
  exact B 0 4 3 5
  exact B 0 6 1 3
  obtain h|h|h := s
  exact B 0 1 4 6
  obtain h|h|h := t
  exact I 2 3
  exact I 0 1
  exact I 0 3
  obtain h|h|h := t
  exact I 2 5
  exact I 0 5
  exact I 0 1
  obtain h|h|h := r
  exact B 3 4 5 6
  obtain h|h|h := s
  exact B 0 2 3 5
  obtain h|h|h := t
  exact I 2 3
  exact I 0 3
  exact I 3 6
  exact B 0 6 1 3
  obtain h|h|h := s
  exact B 0 2 3 5
  obtain h|h|h := t
  exact I 0 1
  exact B 0 1 2 6
  exact I 1 3
  obtain h|h|h := t
  exact B 0 1 2 6
  exact I 0 5
  exact I 1 3
  obtain h|h|h := r
  obtain h|h|h := s
  exact B 0 2 3 5
  exact B 0 4 1 5
  obtain h|h|h := t
  exact I 2 5
  exact I 4 5
  exact I 0 5
  obtain h|h|h := s
  exact B 0 2 3 5
  exact B 0 4 1 5
  exact B 0 6 1 3
  obtain h|h|h := s
  exact B 0 2 3 5
  exact B 0 4 1 5
  obtain h|h|h := t
  exact B 0 3 1 6
  exact B 0 1 3 6
  exact I 0 5
  obtain h|h|h := r
  obtain h|h|h := s
  exact B 0 2 3 5
  obtain h|h|h := t
  exact B 0 1 2 4
  exact I 1 3
  exact I 0 3
  obtain h|h|h := t
  exact I 0 1
  exact I 1 3
  exact B 0 1 2 4
  obtain h|h|h := s
  exact B 0 2 3 5
  obtain h|h|h := t
  exact B 0 5 1 4
  exact I 0 3
  exact B 0 1 4 5
  exact B 0 6 1 3
  obtain h|h|h := s
  exact B 0 1 4 6
  obtain h|h|h := t
  exact B 0 3 1 2
  exact I 0 1
  exact I 1 4
  obtain h|h|h := t
  exact B 0 5 1 2
  exact I 1 6
  exact I 0 1
  obtain h|h|h := r
  exact B 3 4 5 6
  obtain h|h|h := s
  obtain h|h|h := t
  exact I 1 3
  exact I 0 1
  exact B 0 2 1 5
  obtain h|h|h := t
  exact I 1 3
  exact B 0 2 1 5
  exact I 0 5
  exact B 0 6 1 3
  obtain h|h|h := s
  obtain h|h|h := t
  exact I 0 3
  exact I 1 4
  exact I 0 1
  exact B 0 3 2 6
  obtain h|h|h := t
  exact I 0 5
  exact I 4 5
  exact I 0 3
  obtain h|h|h := r
  obtain h|h|h := s
  obtain h|h|h := t
  exact I 1 3
  exact B 0 2 1 3
  exact I 0 1
  exact B 0 4 1 5
  obtain h|h|h := t
  exact I 1 3
  exact I 0 3
  exact B 0 2 1 3
  obtain h|h|h := s
  obtain h|h|h := t
  exact I 0 1
  exact B 0 4 1 2
  exact B 0 6 1 2
  exact B 0 4 1 5
  exact B 0 6 1 3
  obtain h|h|h := s
  obtain h|h|h := t
  exact I 0 3
  exact B 0 1 3 4
  exact I 1 4
  exact B 0 4 1 5
  obtain h|h|h := t
  exact I 3 6
  exact B 0 1 4 5
  exact I 0 3
  obtain h|h|h := r
  obtain h|h|h := s
  obtain h|h|h := t
  exact I 0 5
  exact I 0 1
  exact I 1 6
  obtain h|h|h := t
  exact I 0 3
  exact I 0 5
  exact I 3 6
  exact B 0 5 2 4
  obtain h|h|h := s
  obtain h|h|h := t
  exact I 0 5
  exact I 1 6
  exact B 0 3 1 6
  obtain h|h|h := t
  exact I 3 6
  exact I 0 5
  exact B 0 1 3 6
  exact B 0 6 1 3
  obtain h|h|h := s
  exact B 0 1 4 6
  exact B 0 3 2 6
  exact B 0 5 2 4
