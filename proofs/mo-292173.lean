import OMAStatements.S_mo_292173

/- References:
David Ben-Zvi, comment on Geometric interpretation of a formula for the induced character, 2018, https://mathoverflow.net/questions/292173
-/

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_292173.main := by
  intro F G X _ _ _ _ _ V _ _ _ g stalk T sectionAction
  have hsingle (x y : X) (h : y = x) (v : V x) :
      Pi.single x v y =
        (cast (congrArg (fun z => V x →ₗ[F] V z) h.symm)
          (LinearMap.id : V x →ₗ[F] V x)) v := by
    subst y
    simp
  have hdecomp (s : ∀ x, V x) : (∑ x : X, Pi.single x (s x)) = s := by
    funext y
    rw [Finset.sum_apply, Finset.sum_eq_single y]
    · exact Pi.single_eq_same y (s y)
    · intro x _ hxy
      exact Pi.single_eq_of_ne hxy.symm (s x)
    · simp
  have hT : T = ∑ x : X, (T.comp (LinearMap.single F V x)).comp (LinearMap.proj x) := by
    apply LinearMap.ext
    intro s
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply]
    change T s = ∑ x : X, T (Pi.single x (s x))
    rw [← map_sum, hdecomp]
  calc
    _ = ∑ x : X, LinearMap.trace F (V x)
          ((LinearMap.proj x).comp (T.comp (LinearMap.single F V x))) := by
      conv_lhs => rw [hT, map_sum]
      exact Finset.sum_congr rfl (fun x _ => LinearMap.trace_comp_comm' _ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : g⁻¹ • x = x
      · rw [dif_pos hx]
        congr 1
        ext v : 1
        change T (Pi.single x v) x = _
        rw [sectionAction, hsingle x _ hx]
        rfl
      · rw [dif_neg hx, ← map_zero (LinearMap.trace F (V x))]
        congr 1
        ext v : 1
        change T (Pi.single x v) x = 0
        rw [sectionAction, Pi.single_eq_of_ne hx, map_zero]
