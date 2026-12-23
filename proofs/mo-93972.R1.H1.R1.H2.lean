import OMAReductions.R_mo_93972_R1_H1_R1

open Finset

private def signAt (b : Bool) : ℤ := if b then 1 else -1

private theorem topTerm {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (U : Finset J) (size : U.card = Fintype.card I) (f : I → J) :
    (∑ z : J → Bool, (∏ j ∈ U, signAt (z j)) * ∏ i, signAt (z (f i))) =
      if univ.image f = U then (Fintype.card (J → Bool) : ℤ) else 0 := by
  classical
  split
  next eq =>
    have inj : Set.InjOn f (↑(univ : Finset I) : Set I) :=
      card_image_iff.mp (by rw [eq,size,card_univ])
    rw [← eq]
    have aux (z : J → Bool) :
        (∏ j ∈ univ.image f, signAt (z j)) * (∏ i, signAt (z (f i))) = 1 := by
      rw [prod_image inj,← prod_mul_distrib]
      apply prod_eq_one
      intro i _
      cases e : z (f i) <;> simp [signAt]
    simp only [aux,sum_const,card_univ,nsmul_eq_mul,mul_one]
  next ne =>
    have no : ¬ U ⊆ univ.image f := fun s =>
      ne (eq_of_subset_of_card_le s (by simpa only [size,card_univ] using
        (card_image_le (s := univ) (f := f)))).symm
    obtain ⟨j,hj,out⟩ := not_subset.mp no
    let flip (z : J → Bool) := fun x => if x = j then !(z x) else z x
    apply sum_involution (fun z _ => flip z)
    · intro z _
      have a : ∏ i, signAt (flip z (f i)) = ∏ i, signAt (z (f i)) := by
        apply prod_congr rfl
        intro i _
        have h : f i ≠ j := fun e => out (mem_image.mpr ⟨i,mem_univ _,e⟩)
        simp [flip,h]
      have b : ∏ x ∈ U, signAt (flip z x) = -(∏ x ∈ U, signAt (z x)) := by
        rw [← prod_erase_mul U _ hj,← prod_erase_mul U (fun x => signAt (z x)) hj]
        have c : ∏ x ∈ U.erase j, signAt (flip z x) = ∏ x ∈ U.erase j, signAt (z x) := by
          apply prod_congr rfl
          intro x hx
          simp [flip,(mem_erase.mp hx).1]
        rw [c]
        cases h : z j <;> simp [flip,h,signAt]
      rw [a,b,neg_mul,add_neg_cancel]
    · intro z _ _ e
      have := congrFun e j
      cases h : z j <;> simp [flip,h] at this
    · exact fun _ _ => mem_univ _
    · intro z _
      funext x
      by_cases h : x = j <;> simp [flip,h]

theorem OMA.solution : OMA.R_mo_93972_R1_H1_R1.H2 := by
  classical
  intro I J _ _ _ _ B U size nz
  by_contra! h
  let L (z : J → Bool) := (∏ j ∈ U, signAt (z j)) *
    ∏ i, ∑ j, B i j * signAt (z j)
  have zero : ∑ z, L z = 0 := by
    apply sum_eq_zero
    intro z _
    obtain ⟨i,hi⟩ := h z
    unfold L
    rw [prod_eq_zero (mem_univ i) (show (∑ j, B i j * signAt (z j)) = 0 from hi),mul_zero]
  have eq : ∑ z, L z = (Fintype.card (J → Bool) : ℤ) *
      ∑ f : I → J, if univ.image f = U then ∏ i, B i (f i) else 0 := by
    unfold L
    simp only [Fintype.prod_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    calc
      _ = (∑ z : J → Bool, (∏ j ∈ U, signAt (z j)) * ∏ i, signAt (z (f i))) *
          ∏ i, B i (f i) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro z _
        rw [prod_mul_distrib]
        ring
      _ = _ := by rw [topTerm U size]; split <;> simp
  rw [eq] at zero
  exact nz ((mul_eq_zero.mp zero).resolve_left (by positivity))
