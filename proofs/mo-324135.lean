import OMAStatements.S_mo_324135

open OMA.S_mo_324135

private theorem vector_two (w x y z : ℝ) : (![w,x,y,z] : V) 2 = y := rfl

private theorem vector_three (w x y z : ℝ) : (![w,x,y,z] : V) 3 = z := rfl

theorem OMA.solution : type_of% @OMA.S_mo_324135.main := by
  refine ⟨by norm_num [omega,a,f,vector_two,vector_three],by norm_num [omega,b,g,vector_two,vector_three],?_,?_,
    by norm_num [volume,omega,a,f,b,g,vector_two,vector_three],?_⟩
  · intro x hx hy
    funext i
    fin_cases i
    · exact hy.1.trans hx.1
    · exact hy.2
    · exact hx.1
    · exact hx.2
  · intro x
    refine ⟨x 0-x 2,x 1,x 2,x 3,?_⟩
    funext i
    fin_cases i <;> simp [a,f,b,g]
  · rintro ⟨J,⟨hSquare,hPres,hPos⟩,hA,hB⟩
    have ha : A a := by norm_num [A,a,vector_two,vector_three]
    have hb : B b := by norm_num [B,b,vector_two]
    have ha0 : a ≠ 0 := by
      intro h
      have h0 := congrFun h (0 : Fin 4)
      norm_num [a] at h0
    -- The pairing of a with the second plane vanishes, and J preserves
    -- that pairing and acts invertibly on the second plane.
    have hcross {x : V} (hx : B x) : omega a x = 0 := by
      simpa [omega,a] using hx.2
    have hpre : B (-J b) := by
      refine ⟨?_,?_⟩
      · simpa only [Pi.neg_apply,neg_inj] using (hB b hb).1
      · simpa only [Pi.neg_apply,neg_eq_zero] using (hB b hb).2
    have ht := hPres a (-J b)
    rw [map_neg,hSquare b,neg_neg,hcross hpre] at ht
    have hJa : (J a) 1 = 0 := by
      simpa [omega,b,(hA a ha).2] using ht
    have hz : omega a (J a) = 0 := by
      change (1 : ℝ)*(J a) 1-0*(J a) 0+0*(J a) 3-0*(J a) 2 = 0
      simp [hJa]
    exact (hPos a ha0).ne' hz
