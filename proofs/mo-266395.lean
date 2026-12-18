import OMAStatements.S_mo_266395

open OMA.S_mo_266395 in
theorem OMA.solution : type_of% @OMA.S_mo_266395.main := by
  have pmod (n : ℕ) : (-1 : Circle) ^ n = (-1 : Circle) ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  let G := Multiplicative (ZMod 4 × ZMod 2)
  let g : G := Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2))
  let c : G → G → Circle := fun x y => (-1 : Circle) ^ (x.toAdd.1.val * y.toAdd.2.val)
  refine ⟨G, inferInstance, inferInstance, g, c, Subgroup.mem_center_iff.2 fun y => mul_comm y g, ?_, ?_, ?_⟩
  · intro x y z
    have hma (u v : G) : (u * v).toAdd = u.toAdd + v.toAdd := rfl
    simp only [c, hma, Prod.fst_add, Prod.snd_add, ← pow_add]
    conv_lhs => rw [pmod]
    conv_rhs => rw [pmod]
    congr 1
    have h4 (n : ℕ) : (n % 4) % 2 = n % 2 := by omega
    have h1 : (y.toAdd.1.val * z.toAdd.2.val + x.toAdd.1.val * (y.toAdd.2 + z.toAdd.2).val) % 2 =
        (y.toAdd.1.val * z.toAdd.2.val + x.toAdd.1.val * (y.toAdd.2.val + z.toAdd.2.val)) % 2 := by
      rw [ZMod.val_add]; simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have h2 : ((x.toAdd.1 + y.toAdd.1).val * z.toAdd.2.val + x.toAdd.1.val * y.toAdd.2.val) % 2 =
        ((x.toAdd.1.val + y.toAdd.1.val) * z.toAdd.2.val + x.toAdd.1.val * y.toAdd.2.val) % 2 := by
      rw [ZMod.val_add]; simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, h4]
    rw [h1, h2]; congr 1; ring
  · intro x
    simp only [slant2, c, g, toAdd_ofAdd, ZMod.val_zero, mul_zero, pow_zero,
      show (2 : ZMod 4).val = 2 by decide, pow_mul, neg_one_sq, one_pow, div_one]
  · intro ω hω ⟨f, hf⟩
    let a : G := Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2))
    let b : G := Multiplicative.ofAdd ((0 : ZMod 4), (1 : ZMod 2))
    have ha2 : a * a = g := rfl
    have hab : a * b = b * a := mul_comm a b
    have hLHS : c a b * (f a * f b / f (a * b)) / (c b a * (f b * f a / f (b * a))) = -1 := by
      have hcab : c a b = -1 := by
        simp [c, a, b, show (1 : ZMod 4).val = 1 by decide, show (1 : ZMod 2).val = 1 by decide]
      have hcba : c b a = 1 := by simp [c, a, b]
      rw [hcab, hcba, one_mul, hab, mul_comm (f a) (f b), mul_div_cancel_right]
    have hRHS : slant3 g ω a b / slant3 g ω b a = 1 := by
      have e1 := hω a a a b; have e2 := hω a a b a; have e3 := hω a b a a; have e4 := hω b a a a
      simp only [ha2, hab] at e1 e2 e3 e4
      have hcancel : ω g a b * ω a b g * ω b g a = ω a g b * ω g b a * ω b a g := by
        refine mul_right_cancel (b := ω a a (b * a) * ω a b a * ω a (b * a) a * ω a a b *
          ω (b * a) a a * ω a a a * ω b a a) ?_
        calc _ = (ω g a b * ω a a (b * a)) * (ω a b a * ω a (b * a) a * ω a a b) *
              (ω (b * a) a a * ω a b g) * (ω a a a * ω b g a * ω b a a) := by ac_rfl
          _ = (ω a a b * ω a g b * ω a a a) * (ω g b a * ω a a (b * a)) *
              (ω b a a * ω a (b * a) a * ω a b a) * (ω (b * a) a a * ω b a g) := by
            rw [← e1, e2, ← e3, e4]
          _ = _ := by ac_rfl
      simp only [slant3]
      rw [div_div_div_eq, div_eq_one, hcancel]
      ac_rfl
    have hcomb : (-1 : Circle) = 1 := by rw [← hLHS, hf a b, hf b a, hRHS]
    have hv := congrArg Subtype.val hcomb; simp at hv; norm_num at hv
