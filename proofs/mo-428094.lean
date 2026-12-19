import OMAStatements.S_mo_428094
import Mathlib

namespace OMA.S_mo_428094

theorem solution_aux : type_of% @OMA.S_mo_428094.main := by
  intro k _ _ n _ q ζ ξ hq hζ hξ
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hq_step : ∀ i : ZMod n, q ^ i.val = q * q ^ (i - 1).val := fun i => by
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := by
        rw [← ZMod.natCast_zmod_val i, hi]; simp
      subst hi0
      have hval : (-1 : ZMod n).val = n - 1 := by
        have h1 : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
          have : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
            rw [show (1 : ZMod n) = ((1 : ℕ) : ZMod n) from Nat.cast_one.symm, ← Nat.cast_add,
              Nat.sub_add_cancel hn_pos, ZMod.natCast_self]
          exact (eq_neg_of_add_eq_zero_left this).symm
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      simp only [zero_sub, hval, ZMod.val_zero, pow_zero]
      rw [← pow_succ', Nat.sub_add_cancel hn_pos, hq.pow_eq_one]
    · have hi_pos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi
      have hval : (i - 1).val = i.val - 1 := by
        have h1 : i - 1 = ((i.val - 1 : ℕ) : ZMod n) := by
          apply add_right_cancel (b := (1 : ZMod n))
          rw [sub_add_cancel, show (1 : ZMod n) = ((1 : ℕ) : ZMod n) from Nat.cast_one.symm,
            ← Nat.cast_add, Nat.sub_add_cancel hi_pos, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt i))]
      rw [hval, ← pow_succ', Nat.sub_add_cancel hi_pos]
  refine ⟨?_, ?_⟩
  · ext v i
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, X, Y,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [hq_step i]
    ring
  · intro W hWX hWY
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hvW, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hex : ∃ i0 : ZMod n, v i0 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hvne (funext hall)
      obtain ⟨i0, hi0⟩ := hex
      let lam : ZMod n → k := fun j => ζ * q ^ j.val
      have hlam_inj : Function.Injective lam := by
        intro a b hab
        have hqeq : q ^ a.val = q ^ b.val := mul_left_cancel₀ hζ hab
        have hval : a.val = b.val :=
          hq.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt a)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt b))) hqeq
        rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hval]
      have hdiag : ∀ (s : Finset (ZMod n)) (u : ZMod n → k), u ∈ W →
          (fun i => (∏ j ∈ s, (lam i - lam j)) * u i) ∈ W := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          intro u hu
          simpa using hu
        | cons a s ha ih =>
          intro u hu
          have h1 : (X (n := n) q ζ u - lam a • u) ∈ W :=
            W.sub_mem (hWX u hu) (W.smul_mem (lam a) hu)
          have h2 := ih _ h1
          have heq : (fun i => (∏ j ∈ Finset.cons a s ha, (lam i - lam j)) * u i) =
              fun i => (∏ j ∈ s, (lam i - lam j)) * (X (n := n) q ζ u - lam a • u) i := by
            funext i
            rw [Finset.prod_cons]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, X, LinearMap.coe_mk,
              AddHom.coe_mk, lam]
            ring
          rwa [heq]
      have hsingle0 : Pi.single i0 (1 : k) ∈ W := by
        let s : Finset (ZMod n) := Finset.univ.erase i0
        have hwW : (fun i => (∏ j ∈ s, (lam i - lam j)) * v i) ∈ W := hdiag s v hvW
        set c : k := (∏ j ∈ s, (lam i0 - lam j)) * v i0
        have hc_ne : c ≠ 0 := by
          refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_) hi0
          have hne : i0 ≠ j := (Finset.ne_of_mem_erase hj).symm
          exact sub_ne_zero.mpr fun heq => hne (hlam_inj heq)
        have heq : c⁻¹ • (fun i => (∏ j ∈ s, (lam i - lam j)) * v i) = Pi.single i0 (1 : k) := by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hi : i = i0
          · subst hi
            rw [if_pos rfl]
            exact inv_mul_cancel₀ hc_ne
          · rw [if_neg hi]
            have him : i ∈ s := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
            have hprod0 : (∏ j ∈ s, (lam i - lam j)) = 0 :=
              Finset.prod_eq_zero him (sub_self _)
            simp [hprod0]
        rw [← heq]
        exact W.smul_mem c⁻¹ hwW
      have hsingle_shift : ∀ m : ℕ, Pi.single (i0 + (m : ZMod n)) (1 : k) ∈ W := by
        intro m
        induction m with
        | zero => simpa using hsingle0
        | succ m ih =>
          have h1 : ξ⁻¹ • Y (n := n) ξ (Pi.single (i0 + (m : ZMod n)) (1 : k)) ∈ W :=
            W.smul_mem ξ⁻¹ (hWY _ ih)
          have heq : ξ⁻¹ • Y (n := n) ξ (Pi.single (i0 + (m : ZMod n)) (1 : k)) =
              Pi.single (i0 + ((m + 1 : ℕ) : ZMod n)) (1 : k) := by
            funext i
            simp only [Pi.smul_apply, smul_eq_mul, Y, LinearMap.coe_mk, AddHom.coe_mk,
              Pi.single_apply]
            have hiff : i - 1 = i0 + (m : ZMod n) ↔ i = i0 + ((m + 1 : ℕ) : ZMod n) := by
              push_cast
              constructor
              · intro h; linear_combination h
              · intro h; linear_combination h
            by_cases hi : i = i0 + ((m + 1 : ℕ) : ZMod n)
            · rw [if_pos hi, if_pos (hiff.mpr hi), mul_one, inv_mul_cancel₀ hξ]
            · rw [if_neg hi, if_neg (mt hiff.mp hi), mul_zero, mul_zero]
          rwa [← heq]
      have hsingle_all : ∀ j : ZMod n, Pi.single j (1 : k) ∈ W := fun j => by
        have hj : i0 + ((j - i0).val : ZMod n) = j := by
          rw [ZMod.natCast_zmod_val, add_sub_cancel]
        rw [← hj]
        exact hsingle_shift (j - i0).val
      rw [eq_top_iff]
      intro u _
      have hu_eq : u = ∑ j : ZMod n, u j • Pi.single j (1 : k) := by
        ext i
        simp [Pi.single_apply]
      rw [hu_eq]
      exact Submodule.sum_mem W fun j _ => W.smul_mem (u j) (hsingle_all j)

end OMA.S_mo_428094

theorem OMA.solution : type_of% @OMA.S_mo_428094.main := OMA.S_mo_428094.solution_aux
