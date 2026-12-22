import OMAStatements.S_mo_231734
import Mathlib

open OMA.S_mo_231734 QuaternionGroup

theorem OMA.solution : type_of% @OMA.S_mo_231734.main := by
  have hrels : ∀ r ∈ rels, FreeGroup.lift ![(xa 0 : QuaternionGroup 3), xa 2] r = 1 := by
    rintro r (rfl | rfl) <;> decide
  let x : B3S2 := PresentedGroup.of 0
  let y : B3S2 := PresentedGroup.of 1
  let c : B3S2 := y * x
  have hb : x * y * x = y * x * y := by
    have h := PresentedGroup.one_of_mem (rels := rels) (Set.mem_insert _ _)
    simp only [map_mul, map_inv] at h; exact mul_inv_eq_one.mp h
  have hs : x * y * y * x = 1 := by
    have h := PresentedGroup.one_of_mem (rels := rels) (Set.mem_insert_of_mem _ rfl)
    simp only [map_mul] at h; exact h
  have hyx : y * x * x * y = 1 := by
    have h1 : y * y * x * x = 1 := by
      calc y * y * x * x = x⁻¹ * (x * y * y * x) * x := by group
        _ = 1 := by rw [hs]; group
    calc y * x * x * y = y * x * x * (y * y * x * x) * (x * x)⁻¹ * y⁻¹ := by group
      _ = 1 := by rw [h1]; group
  have hcxc : c * x * c = x := by
    calc c * x * c = (y * x * x * y) * x := by simp only [c]; group
      _ = x := by rw [hyx, one_mul]
  have hc3 : c ^ 3 = x * x := by
    calc c ^ 3 = y * x * (y * x * y) * x := by simp only [c, pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (y * x * x * y) * (x * x) := by rw [← hb]; simp only [mul_assoc]
      _ = x * x := by rw [hyx, one_mul]
  have hck : ∀ k : ℕ, c ^ k * x * c ^ k = x := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc c ^ (k + 1) * x * c ^ (k + 1) = (c * c ^ k) * x * (c ^ k * c) := by
            rw [← pow_succ', ← pow_succ]
        _ = c * (c ^ k * x * c ^ k) * c := by simp only [mul_assoc]
        _ = x := by rw [ih, hcxc]
  have hx4 : x ^ 4 = 1 := mul_right_cancel (b := x) <| by
    have h := hck 3; rw [hc3] at h
    calc x ^ 4 * x = x * x * x * (x * x) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 * x := by rw [h, one_mul]
  have hc6 : c ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hc3, ← hx4]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hcm : ∀ n : ℕ, c ^ n = c ^ (n : ZMod 6).val := fun n => by
    rw [ZMod.val_natCast]
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, hc6, one_pow, one_mul]
  have hca : ∀ i j : ZMod 6, c ^ i.val * c ^ j.val = c ^ (i + j).val := fun i j => by
    rw [← pow_add, hcm, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hcx : ∀ i : ZMod 6, c ^ i.val * x = x * c ^ (-i).val := fun i =>
    mul_right_cancel (b := c ^ i.val) <| by
      rw [hck, mul_assoc, hca, neg_add_cancel, ZMod.val_zero, pow_zero, mul_one]
  let φ : B3S2 →* QuaternionGroup 3 := PresentedGroup.toGroup hrels
  let ψ : QuaternionGroup 3 →* B3S2 :=
    { toFun := fun q => match q with | a i => c ^ i.val | xa i => x * c ^ i.val
      map_one' := by change c ^ (0 : ZMod 6).val = 1; simp
      map_mul' := by
        rintro (i | i) (j | j)
        · exact (hca i j).symm
        · change x * c ^ (j - i).val = c ^ i.val * (x * c ^ j.val)
          rw [← mul_assoc, hcx, mul_assoc, hca, neg_add_eq_sub]
        · change x * c ^ (i + j).val = x * c ^ i.val * c ^ j.val
          rw [mul_assoc, hca]
        · change c ^ ((3 : ZMod 6) + j - i).val = x * c ^ i.val * (x * c ^ j.val)
          rw [mul_assoc, ← mul_assoc (c ^ i.val), hcx, mul_assoc x, ← mul_assoc x x, ← hc3,
            show c ^ 3 = c ^ (3 : ZMod 6).val from rfl, hca, hca]
          congr 1; ring }
  have hφx : φ x = xa 0 := PresentedGroup.toGroup.of hrels
  have hφy : φ y = xa 2 := PresentedGroup.toGroup.of hrels
  have hφc : φ c = a 1 := by rw [map_mul, hφy, hφx]; decide
  have hψφ : Function.LeftInverse ψ φ := fun g =>
    (show (⊤ : Subgroup B3S2) ≤ (ψ.comp φ).eqLocus (MonoidHom.id _) by
      rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩; fin_cases i
      · change ψ (φ x) = x; rw [hφx]; simp [ψ]
      · change ψ (φ y) = y; rw [hφy]
        change x * c ^ (2 : ZMod 6).val = y
        calc x * c ^ 2 = (x * y * x) * y * x := by simp only [c, pow_succ, pow_zero, one_mul, mul_assoc]
          _ = y * (x * y * y * x) := by rw [hb]; group
          _ = y := by rw [hs, mul_one]) (Subgroup.mem_top g)
  have hφψ : Function.RightInverse ψ φ := by
    rintro (i | i)
    · change φ (c ^ i.val) = a i
      rw [map_pow, hφc, a_one_pow, ZMod.natCast_zmod_val]
    · change φ (x * c ^ i.val) = xa i
      rw [map_mul, map_pow, hφx, hφc, a_one_pow, ZMod.natCast_zmod_val, xa_mul_a, zero_add]
  let e : B3S2 ≃* QuaternionGroup 3 := ⟨⟨φ, ψ, hψφ, hφψ⟩, φ.map_mul⟩
  exact ⟨by rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card], ⟨e⟩⟩
