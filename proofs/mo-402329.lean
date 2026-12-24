import OMAStatements.S_mo_402329

open OMA.S_mo_402329

theorem OMA.solution : type_of% @OMA.S_mo_402329.main := by
  classical
  intro D X _ _ _ _
  constructor
  · rintro ⟨I,fi,A,B,ab,ba,act⟩ g x hx
    by_contra hg
    have col (j : I × D) : ∑ y, A (g • y) j * B j y = 0 := by
      let k : I × D := (j.1,g⁻¹*j.2)
      have ne : j ≠ k := by
        intro e
        have h : j.2 = g⁻¹*j.2 := congrArg Prod.snd e
        have t : g*j.2 = j.2 := by
          calc
            _ = g*(g⁻¹*j.2) := congrArg (g * ·) h
            _ = _ := mul_inv_cancel_left _ _
        exact hg (mul_right_cancel (t.trans (one_mul _).symm))
      calc
        _ = ∑ y, B j y * A y k := by
          apply Finset.sum_congr rfl
          intro y _
          rw [mul_comm]
          have t := act g y j.1 (g⁻¹*j.2)
          rw [mul_inv_cancel_left] at t
          exact congrArg (B j y * ·) t
        _ = 0 := by rw [ba,if_neg ne]
    let f := fun y : X => ∑ j, A (g • y) j * B j y
    have total : ∑ y, f y = 0 := by
      unfold f
      rw [Finset.sum_comm]
      simp [col]
    have le : f x ≤ ∑ y, f y := by
      apply Finset.single_le_sum _ (Finset.mem_univ x)
      intro y _
      unfold f
      rw [ab]
      split <;> decide
    unfold f at le
    rw [hx,ab,if_pos rfl] at le
    unfold f at total
    rw [total] at le
    exact (by decide : ¬ (1 : ℤ) ≤ 0) le
  · intro free
    let orbit := fun x : X => {y : X | ∃ g : D, g • x = y}
    have eq (g : D) (x : X) : orbit (g • x) = orbit x := by
      ext y
      constructor
      · rintro ⟨h,rfl⟩
        exact ⟨h*g,mul_smul _ _ _⟩
      · rintro ⟨h,rfl⟩
        exact ⟨h*g⁻¹,by rw [mul_smul,inv_smul_smul]⟩
    let I := Set.range orbit
    let rep := fun i : I => Classical.choose i.property
    have spec (i : I) : orbit (rep i) = i.val := Classical.choose_spec i.property
    let p := fun j : I × D => j.2 • rep j.1
    have inj : Function.Injective p := by
      rintro ⟨i,g⟩ ⟨j,h⟩ (e : g • rep i = h • rep j)
      have ij : i = j := Subtype.ext (by rw [← spec i,← spec j,← eq g (rep i),e,eq])
      subst j
      have t := free (h⁻¹*g) (rep i) (by rw [mul_smul,e,inv_smul_smul])
      rw [inv_mul_eq_one.mp t]
    have onto : Function.Surjective p := by
      intro x
      let i : I := ⟨orbit x,x,rfl⟩
      have mem : x ∈ orbit (rep i) := by
        rw [spec]
        exact ⟨1,one_smul _ _⟩
      obtain ⟨g,hg⟩ := mem
      exact ⟨(i,g),hg⟩
    let _ : Fintype I := Fintype.ofFinite I
    refine ⟨I,inferInstance,fun x j => if x = p j then 1 else 0,
      fun j x => if p j = x then 1 else 0,?_,?_,?_⟩
    · intro x y
      obtain ⟨i,rfl⟩ := onto x
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ ne
        have h : p i ≠ p j := fun e => ne (inj e).symm
        simp only [if_neg h,zero_mul]
      · simp
    · intro i j
      rw [Finset.sum_eq_single (p i)]
      · simp [inj.eq_iff]
      · intro x _ ne
        simp only [if_neg ne.symm,zero_mul]
      · simp
    · intro g x i h
      simp [p,mul_smul]
