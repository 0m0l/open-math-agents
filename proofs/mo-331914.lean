import OMAStatements.S_mo_331914
import Mathlib
/-- The first coordinate of F is a homomorphism to ℤ killing the 11-torsion, so F(1,0) has first coordinate ±1 by surjectivity; transporting the relation (1,0)(0,1) = (0,3)(1,0) forces 9^{±1} ≡ 3 mod 11, which fails. -/
theorem OMA.solution : type_of% @OMA.S_mo_331914.main := by
  rintro ⟨F, hinj, hsurj, hF⟩
  have hφ : ∀ x y, (F (OMA.S_mo_331914.op 3 x y)).1 = (F x).1 + (F y).1 := fun x y => by
    rw [hF]; rfl
  -- F of the identity
  have hz : F ((0 : ℤ), (0 : Fin 11)) = (0, 0) := by
    have h := hF ((0 : ℤ), (0 : Fin 11)) ((0 : ℤ), (0 : Fin 11))
    have e : OMA.S_mo_331914.op 3 ((0 : ℤ), (0 : Fin 11)) ((0 : ℤ), (0 : Fin 11)) = (0, 0) := by
      decide
    rw [e] at h
    generalize F ((0 : ℤ), (0 : Fin 11)) = u at h ⊢
    obtain ⟨u1, u2⟩ := u
    simp only [OMA.S_mo_331914.op, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hu1 : u1 = 0 := by omega
    subst hu1
    have h3 := congrArg Fin.val h2
    simp at h3
    refine Prod.ext rfl (Fin.ext ?_)
    simp only [Fin.val_zero]
    omega
  -- torsion part
  have hstep : ∀ k : Fin 11, (F ((0 : ℤ), k + 1)).1 = (F ((0 : ℤ), k)).1 + (F ((0 : ℤ), 1)).1 := by
    intro k
    have e : ((0 : ℤ), k + 1) = OMA.S_mo_331914.op 3 ((0 : ℤ), k) ((0 : ℤ), 1) := by
      revert k; decide
    rw [e, hφ]
  have hψ : ∀ a : Fin 11, (F ((0 : ℤ), a)).1 = 0 := by
    have h0 := congrArg Prod.fst hz
    have e0 := hstep 0; have e1 := hstep 1; have e2 := hstep 2; have e3 := hstep 3
    have e4 := hstep 4; have e5 := hstep 5; have e6 := hstep 6; have e7 := hstep 7
    have e8 := hstep 8; have e9 := hstep 9; have e10 := hstep 10
    simp only [Fin.reduceAdd] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    simp only at h0
    intro a
    fin_cases a <;> simp <;> omega
  -- the free part
  have hχ : ∀ n m : ℤ, (F (n + m, (0 : Fin 11))).1 = (F (n, 0)).1 + (F (m, 0)).1 := by
    intro n m
    have e : (n + m, (0 : Fin 11)) = OMA.S_mo_331914.op 3 (n, 0) (m, 0) := by
      refine Prod.ext rfl (Fin.ext ?_)
      simp [OMA.S_mo_331914.op]
    rw [e, hφ]
  let g : ℤ →+ ℤ := AddMonoidHom.mk' (fun n => (F (n, (0 : Fin 11))).1) hχ
  have hg : ∀ n : ℤ, (F (n, (0 : Fin 11))).1 = n * (F ((1 : ℤ), (0 : Fin 11))).1 := by
    intro n
    have := map_zsmul g n 1
    simpa [g] using this
  have hfull : ∀ (n : ℤ) (a : Fin 11), (F (n, a)).1 = n * (F ((1 : ℤ), (0 : Fin 11))).1 := by
    intro n a
    have e : (n, a) = OMA.S_mo_331914.op 3 ((0 : ℤ), a) (n, 0) := by
      refine Prod.ext (by simp [OMA.S_mo_331914.op]) (Fin.ext ?_)
      simp [OMA.S_mo_331914.op, Nat.mod_eq_of_lt a.isLt]
    rw [e, hφ, hψ, hg]; ring
  obtain ⟨x, hx⟩ := hsurj (1, 0)
  have hk : x.1 * (F ((1 : ℤ), (0 : Fin 11))).1 = 1 := by
    rw [← hfull x.1 x.2]; simp [hx]
  have hk' := Int.eq_one_or_neg_one_of_mul_eq_one' hk
  -- the conjugation relation
  have e1 : OMA.S_mo_331914.op 3 ((1 : ℤ), (0 : Fin 11)) ((0 : ℤ), (1 : Fin 11)) =
      OMA.S_mo_331914.op 3 ((0 : ℤ), (3 : Fin 11)) ((1 : ℤ), (0 : Fin 11)) := by decide
  have e3 : ((0 : ℤ), (3 : Fin 11)) = OMA.S_mo_331914.op 3 ((0 : ℤ), (1 : Fin 11))
      (OMA.S_mo_331914.op 3 ((0 : ℤ), (1 : Fin 11)) ((0 : ℤ), (1 : Fin 11))) := by decide
  have key := congrArg F e1
  rw [hF, hF, e3, hF, hF] at key
  have hs1 : (F ((0 : ℤ), (1 : Fin 11))).1 = 0 := hψ 1
  have hc : F ((0 : ℤ), (1 : Fin 11)) ≠ (0, 0) := by
    rw [← hz]; intro h; have := hinj _ _ h; simp at this
  generalize F ((0 : ℤ), (1 : Fin 11)) = S at key hs1 hc
  generalize F ((1 : ℤ), (0 : Fin 11)) = T at key hk'
  obtain ⟨s1, c⟩ := S
  obtain ⟨k, d⟩ := T
  simp only at hs1 hk'
  subst hs1
  have hc' : c.val ≠ 0 := by
    intro h; apply hc; exact Prod.ext rfl (Fin.ext h)
  have key2 := congrArg (fun p => p.2.val) key
  simp only [OMA.S_mo_331914.op] at key2
  have hcl := c.isLt
  have hdl := d.isLt
  rcases hk' with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · norm_num at key2; omega
  · norm_num at key2
    rw [show (9:ℕ) ^ Int.toNat 4 = 6561 from rfl] at key2
    omega
