import OMAStatements.S_mo_334424
open OMA.S_mo_334424 Finset MvPolynomial
theorem OMA.solution : type_of% @OMA.S_mo_334424.main := by
  classical
  have ci (X : ℕ) : (interval X).card = 2*X+1 := by rw [interval,Int.card_Icc]; omega
  have cb (d X : ℕ) : (base d X).card = (2*X+1)^d := by
    rw [base,Fintype.card_piFinset_const,ci]
  constructor
  · intro d m X Q R
    have sub : base d X ×ˢ ({0} : Finset ℤ) ⊆ hits (rationalValue Q R) X := by
      rintro ⟨x,t⟩ hp
      obtain ⟨hx,ht⟩ := mem_product.mp hp
      obtain rfl := mem_singleton.mp ht
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨hx,by simp [interval]⟩,0,by simp [rationalValue]⟩
    simpa [card_product,cb] using card_le_card sub
  · intro d
    refine ⟨?_,?_,?_⟩
    · intro c h
      have h0 := congrArg (eval (fun _ : Fin (d+1) => (0:ℤ))) h
      have h1 := congrArg (eval (fun _ : Fin (d+1) => (1:ℤ))) h
      simp [exampleDen] at h0 h1
      omega
    · intro x
      simp only [exampleDen, eval₂_add,eval₂_pow,
        eval₂_X,eval₂_one]
      positivity
    · intro X
      have all : hits (rationalValue (fun _ : Fin 1 => exampleDen d) (fun _ : Fin 1 => exampleDen d)) X =
          base (d+1) X ×ˢ interval X := by
        apply filter_true_of_mem
        rintro ⟨x,t⟩ _
        refine ⟨t,?_⟩
        have hn : ((eval x (exampleDen d) : ℤ) : ℚ) ≠ 0 := by
          exact_mod_cast (show (eval x (exampleDen d) : ℤ) ≠ 0 by
            simp [exampleDen]; positivity)
        simp [rationalValue,Fin.sum_univ_one,hn]
      rw [all,card_product,cb,ci]
      ring
