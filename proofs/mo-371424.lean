import OMAStatements.S_mo_371424

open OMA.S_mo_371424

theorem OMA.solution : type_of% @OMA.S_mo_371424.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A M _ _ e h₁ h₂ ha
    have hl (y : A) : e 0 y = 1 := by
      have h := h₁ 0 0 y
      rw [zero_add] at h
      exact mul_left_cancel (show e 0 y * e 0 y = e 0 y * 1 by rw [mul_one, ← h])
    have hr (x : A) : e x 0 = 1 := by
      have h := h₂ x 0 0
      rw [zero_add] at h
      exact mul_left_cancel (show e x 0 * e x 0 = e x 0 * 1 by rw [mul_one, ← h])
    have hp (x y : A) (n : ℕ) : e (n • x) y = (e x y) ^ n := by
      induction n with
      | zero => simp [hl]
      | succ n ih => rw [succ_nsmul, h₁, ih, pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      have h := ha (x + y)
      rw [h₁, h₂, h₂, ha x, ha y, one_mul, mul_one] at h
      calc
        e x y = (e x y * e y x) * (e y x)⁻¹ := by simp [mul_assoc]
        _ = (e y x)⁻¹ := by rw [h, one_mul]
    · intro x y n
      refine ⟨hp x y n, ?_⟩
      induction n with
      | zero => simp [hr]
      | succ n ih => rw [succ_nsmul, h₂, ih, pow_succ]
    · intro x y n hn
      rw [← hp, hn, hl]
  · intro n m d z w hn hz hw
    rw [hw, ← pow_mul, ← hn, hz]
  · intro n hn ζ e
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have hζ : IsPrimitiveRoot ζ n := by
      dsimp [ζ]
      exact Complex.isPrimitiveRoot_exp n (Nat.ne_of_gt hn)
    let f : ZMod n → ℂ := fun a => ζ ^ a.val
    have hzero : f 0 = 1 := by simp [f]
    have hadd (a b : ZMod n) : f (a + b) = f a * f b := by
      have hval : (a + b).val = (a.val + b.val) % n := by
        nth_rw 1 [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
        rw [← Nat.cast_add,
          ZMod.val_natCast]
      change ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val
      rw [hval, ← pow_add]
      conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) n, pow_add, pow_mul,
        hζ.pow_eq_one, one_pow, mul_one]
    have hinj (a : ZMod n) (h : f a = 1) : a = 0 := by
      have hd : n ∣ a.val := hζ.dvd_of_pow_eq_one a.val h
      have hv : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt a)
      rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q
      change (ζ ^ _) ^ n = 1
      rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · intro p
      change f (p.1 * p.2 - p.2 * p.1) = 1
      rw [mul_comm p.1 p.2, sub_self, hzero]
    · intro p q r
      change f ((p.1 + q.1) * r.2 - (p.2 + q.2) * r.1) =
        f (p.1 * r.2 - p.2 * r.1) * f (q.1 * r.2 - q.2 * r.1)
      rw [← hadd]
      congr 1
      ring
    · intro p hp
      have hfst := hp (0, 1)
      have hsnd := hp (1, 0)
      change f (p.1 * 1 - p.2 * 0) = 1 at hfst
      change f (p.1 * 0 - p.2 * 1) = 1 at hsnd
      simp only [mul_one, mul_zero, sub_zero] at hfst
      simp only [mul_zero, mul_one, zero_sub] at hsnd
      exact Prod.ext (hinj _ hfst) (neg_eq_zero.mp (hinj _ hsnd))
