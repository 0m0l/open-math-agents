import OMAReductions.R_mo_93972_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_mo_93972_R1_H1_R1.H1 := by
  classical
  intro ℓ I _ _ S sz tr deg
  let e : Fin 8 ≃ Fin 4 × Bool := Fintype.equivOfCardEq (by simp)
  let key (x : Fin ℓ × Fin 8) := (x.1,(e x.2).1)
  let bit (x : Fin ℓ × Fin 8) := (e x.2).2
  let V (i : I) := (S i).image key
  have inj (i : I) : Set.InjOn key (S i) :=
    fun x hx y hy eq => tr i x hx y hy (congrArg (fun u : Fin ℓ × Fin 4 => u.1) eq)
  let col (j : Fin ℓ × Fin 4) (b : Bool) := (j.1,e.symm (j.2,b))
  let B (i : I) (j : Fin ℓ × Fin 4) : ℤ :=
    if j ∈ V i then (if col j true ∈ S i then 1 else -1) else 0
  have supp (i j) : B i j ≠ 0 ↔ j ∈ V i := by
    unfold B
    by_cases h : j ∈ V i <;> by_cases q : col j true ∈ S i <;> simp [h,q]
  have atKey (i) (x) (hx : x ∈ S i) :
      B i (key x) = if bit x then 1 else -1 := by
    have mem : key x ∈ V i := mem_image_of_mem _ hx
    have iff : col (key x) true ∈ S i ↔ bit x = true := by
      constructor
      · intro h
        have eq := tr i _ h _ hx rfl
        calc
          bit x = bit (col (key x) true) := congrArg bit eq.symm
          _ = true := by simp [bit,col]
      intro h
      have eq : col (key x) true = x := by
        rw [← h]
        simp [col,key,bit]
      exact eq.symm ▸ hx
    simp [B,mem,iff]
  refine ⟨B,?_,?_,?_,?_⟩
  · intro i
    simp only [supp,filter_mem_eq_inter,univ_inter,V,card_image_of_injOn (inj i),sz]
  · intro j
    let C (b : Bool) := univ.filter (fun i => col j b ∈ S i)
    have sub : (univ.filter fun i => B i j ≠ 0) ⊆ C true ∪ C false := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ((supp i j).mp (mem_filter.mp hi).2)
      have eq : col (key x) (bit x) = x := by simp [col,key,bit]
      have h : i ∈ C (bit x) := mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hx⟩
      cases hb : bit x <;> rw [hb] at h
      · exact mem_union_right _ h
      exact mem_union_left _ h
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (deg _) (deg _)))
  · intro i j
    unfold B
    split_ifs <;> simp
  intro z
  let A := univ.filter (fun x => bit x = z (key x))
  have ok (x) : x ∈ A ↔ bit x = z (key x) := by simp [A]
  refine ⟨A,?_,?_⟩
  · intro j
    let f (u : Fin 4) := col (j,u) (z (j,u))
    have same : A.filter (fun x => x.1 = j) = univ.image f := by
      ext x
      constructor
      · intro h
        obtain ⟨a,b⟩ := mem_filter.mp h
        apply mem_image.mpr
        refine ⟨(e x.2).1,mem_univ _,?_⟩
        change x.1 = j at b
        subst j
        have h1 := (ok _).mp a
        unfold f col
        change (x.1,e.symm ((e x.2).1,z (key x))) = x
        rw [← h1]
        simp [bit]
      intro h
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      simp [ok,f,col,key,bit]
    have one : Function.Injective f := by
      intro u v h
      simpa [f,col,key] using congrArg key h
    rw [same,card_image_of_injective _ one,card_univ,Fintype.card_fin]
  intro i
  calc
    _ = ∑ j ∈ V i, B i j * (if z j then 1 else -1) := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      simp [B,hj]
    _ = ∑ x ∈ S i, ((if x ∈ A then 1 else 0) - (if x ∉ A then 1 else 0) : ℤ) := by
      unfold V
      rw [sum_image (inj i)]
      apply sum_congr rfl
      intro x hx
      rw [atKey i x hx]
      simp only [ok]
      cases bit x <;> cases z (key x) <;> norm_num
    _ = _ := by
      rw [sum_sub_distrib,sum_boole,sum_boole,filter_mem_eq_inter]
      congr 3
      ext x
      simp
