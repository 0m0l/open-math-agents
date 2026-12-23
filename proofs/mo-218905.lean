import OMAStatements.S_mo_218905

theorem OMA.solution : type_of% @OMA.S_mo_218905.main := by
  intro k _ _ E _ hj hs
  obtain ⟨D, hD, hred, hv⟩ := hs 1
  let ρ := (TrivSqZeroExt.fstHom k k k).toRingHom
  have h46 : D.c₄.fst = E.c₄ ∧ D.c₆.fst = E.c₆ := by
    change ρ D.c₄ = E.c₄ ∧ ρ D.c₆ = E.c₆
    rw [← D.map_c₄ ρ, ← D.map_c₆ ρ, hred]
    simp
  have squareZero (z : DualNumber k) (h : z.fst = 0) : z^2 = 0 := by
    ext <;> simp [pow_two, h, DualNumber.snd_mul]
  have jDelta {A : Type} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic] :
      W.Δ * W.j = W.c₄^3 := by
    rw [WeierstrassCurve.j, ← mul_assoc, ← W.coe_Δ']
    rw [Units.mul_inv, one_mul]
  rcases hj with hz | h1728
  · have hz4 := squareZero D.c₄ (h46.1.trans (E.j_eq_zero_iff.mp hz))
    rw [D.j_eq_zero_iff'.mpr (by rw [pow_succ D.c₄ 2, hz4, zero_mul])] at hv
    exact zero_ne_one hv
  · have hz6 := squareZero D.c₆ (h46.2.trans ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by linear_combination E.c_relation - (jDelta E) + E.Δ * h1728)))
    have hd : D.j = 1728 := D.isUnit_Δ.mul_left_cancel (by linear_combination jDelta D - D.c_relation + hz6)
    rw [hd] at hv
    exact zero_ne_one (show (0 : k) = 1 from hv)
