import OMAStatements.S_mo_253058

open Equiv Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_253058.main := by
  let G := Perm (Fin 5) × Multiplicative (ZMod 30)
  let c : Perm (Fin 5) := finRotate 5
  let t : Perm (Fin 5) := swap 0 (finRotate 5 0)
  let a : G := (t, Multiplicative.ofAdd 1)
  let b : G := (c, Multiplicative.ofAdd 15)
  refine ⟨G, inferInstance, inferInstance, ⟨a, b, ?_⟩, ?_, ?_⟩
  · set H := closure ({a, b} : Set G)
    have ha : a ∈ H := subset_closure (by simp)
    have hb : b ∈ H := subset_closure (by simp)
    have h2 : ((1 : Perm (Fin 5)), Multiplicative.ofAdd (2 : ZMod 30)) ∈ H := by
      have : a ^ 2 = (1, Multiplicative.ofAdd 2) := by
        rw [pow_two]; exact Prod.ext (swap_mul_self _ _) rfl
      exact this ▸ pow_mem ha 2
    have h15 : ((1 : Perm (Fin 5)), Multiplicative.ofAdd (15 : ZMod 30)) ∈ H := by
      have hc : c ^ 5 = 1 := by decide
      have : b ^ 5 = (1, Multiplicative.ofAdd 15) := by rw [show b = (c, Multiplicative.ofAdd 15) from rfl, Prod.pow_mk, hc]; rfl
      exact this ▸ pow_mem hb 5
    have h1 : ((1 : Perm (Fin 5)), Multiplicative.ofAdd (1 : ZMod 30)) ∈ H := by
      have : ((1 : Perm (Fin 5)), Multiplicative.ofAdd (15 : ZMod 30)) *
          (((1 : Perm (Fin 5)), Multiplicative.ofAdd (2 : ZMod 30)) ^ 7)⁻¹ =
          ((1 : Perm (Fin 5)), Multiplicative.ofAdd (1 : ZMod 30)) := rfl
      exact this ▸ mul_mem h15 (inv_mem (pow_mem h2 7))
    have hz (z : Multiplicative (ZMod 30)) : ((1 : Perm (Fin 5)), z) ∈ H := by
      have : ((1 : Perm (Fin 5)), Multiplicative.ofAdd (1 : ZMod 30)) ^ (Multiplicative.toAdd z).val = (1, z) := by
        rw [Prod.pow_mk, one_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
      exact this ▸ pow_mem h1 _
    have hK : closure ({c, t} : Set (Perm (Fin 5))) ≤ H.comap (MonoidHom.inl (Perm (Fin 5)) (Multiplicative (ZMod 30))) := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · change (c, (1 : Multiplicative (ZMod 30))) ∈ H; exact (show b * ((1 : Perm (Fin 5)), Multiplicative.ofAdd (15 : ZMod 30))⁻¹ = (c, 1) from Prod.ext (mul_one _) (mul_inv_cancel _)) ▸ mul_mem hb (inv_mem h15)
      · change (t, (1 : Multiplicative (ZMod 30))) ∈ H; exact (show a * ((1 : Perm (Fin 5)), Multiplicative.ofAdd (1 : ZMod 30))⁻¹ = (t, 1) from Prod.ext (mul_one _) (mul_inv_cancel _)) ▸ mul_mem ha (inv_mem h1)
    rw [Perm.closure_cycle_adjacent_swap isCycle_finRotate support_finRotate 0] at hK
    exact eq_top_iff.2 fun ⟨g, z⟩ _ => by
      simpa using mul_mem (show (g, (1 : Multiplicative (ZMod 30))) ∈ H from hK (mem_top g)) (hz z)
  · exact fun _ => Perm.not_isSolvable_fin_5
      (Group.isSolvable_of_surjective (f := MonoidHom.fst (Perm (Fin 5)) (Multiplicative (ZMod 30))) Prod.fst_surjective)
  · intro p hp hd
    have hcard : Nat.card G = 120 * 30 := by
      rw [Nat.card_prod, Nat.card_perm, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 30))]
      simp [Fintype.card_multiplicative, ZMod.card]; rfl
    have hab : 30 ∣ Nat.card (Abelianization G) := by
      let x := Abelianization.of ((1 : Perm (Fin 5)), Multiplicative.ofAdd (1 : ZMod 30))
      have h1 : orderOf (Abelianization.lift (MonoidHom.snd (Perm (Fin 5)) (Multiplicative (ZMod 30))) x) ∣ orderOf x :=
        orderOf_map_dvd _ _
      change orderOf (Multiplicative.ofAdd (1 : ZMod 30)) ∣ orderOf x at h1
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h1
      exact h1.trans (orderOf_dvd_natCard x)
    rw [hcard] at hd
    refine dvd_trans ?_ hab
    rcases hp.dvd_mul.1 hd with h | h
    · rcases hp.dvd_mul.1 (show p ∣ 30 * 2 ^ 2 from h) with h' | h'
      · exact h'
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h'); subst this; norm_num
    · exact h
