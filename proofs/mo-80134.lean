import OMAStatements.S_mo_80134

-- Problem: every group with more than two elements has a non-trivial automorphism
-- (MathOverflow 80134)
-- Upstream: formal-conjectures statements/mo-80134.lean (declaration OMA.S_mo_80134.main)
-- Credit: @yhay81
-- Non-abelian: conjugation by a non-central element. Abelian with x⁻¹ ≠ x for some x: inversion.
-- Exponent 2: a vector space over ZMod 2 with a basis of at least two vectors (else it has at
-- most two elements); swapping two basis vectors.

theorem OMA.solution : type_of% @OMA.S_mo_80134.main := by
  classical
  intro G _ ⟨a, b, c, hab, hac, hbc⟩
  by_cases hcomm : ∀ x y : G, x * y = y * x
  · by_cases hinv : ∃ x : G, x⁻¹ ≠ x
    · obtain ⟨x, hx⟩ := hinv
      let φ : G ≃* G :=
        { toFun := fun g => g⁻¹
          invFun := fun g => g⁻¹
          left_inv := inv_inv
          right_inv := inv_inv
          map_mul' := fun p q => by rw [mul_inv_rev, hcomm] }
      exact ⟨φ, fun h => hx (DFunLike.congr_fun h x)⟩
    · push Not at hinv
      letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
      have h2 : ∀ x : Additive G, 2 • x = 0 := by
        intro x
        rw [two_nsmul]
        change Additive.ofMul (Additive.toMul x * Additive.toMul x) = Additive.ofMul 1
        congr 1
        nth_rewrite 2 [← hinv (Additive.toMul x)]
        exact mul_inv_cancel _
      letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule h2
      let B := Module.Basis.ofVectorSpace (ZMod 2) (Additive G)
      have hij : ∃ i j : Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G), i ≠ j := by
        by_contra hne
        push Not at hne
        haveI : Subsingleton (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G)) := ⟨hne⟩
        haveI : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G)) := Fintype.ofFinite _
        let e := B.equivFun
        haveI : Fintype (Additive G) := Fintype.ofEquiv _ e.toEquiv.symm
        have hcard : Fintype.card (Additive G) ≤ 2 := by
          rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card]
          calc 2 ^ Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G)) ≤ 2 ^ 1 :=
                Nat.pow_le_pow_right (n := 2) (by norm_num) (Fintype.card_le_one_iff_subsingleton.2 ‹_›)
            _ = 2 := by norm_num
        have h3 : ({Additive.ofMul a, Additive.ofMul b, Additive.ofMul c} :
            Finset (Additive G)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · exact fun h => hbc (Additive.ofMul.injective h)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hab (Additive.ofMul.injective h),
              fun h => hac (Additive.ofMul.injective h)⟩
        have := Finset.card_le_univ ({Additive.ofMul a, Additive.ofMul b, Additive.ofMul c} :
            Finset (Additive G))
        omega
      obtain ⟨i, j, hij⟩ := hij
      let e : Additive G ≃ₗ[ZMod 2] Additive G := B.equiv B (Equiv.swap i j)
      refine ⟨MulEquiv.toAdditive.symm e.toAddEquiv, fun h => ?_⟩
      have := DFunLike.congr_fun h (Additive.toMul (B i))
      change Additive.toMul (e (B i)) = Additive.toMul (B i) at this
      rw [Module.Basis.equiv_apply, Equiv.swap_apply_left] at this
      exact hij (B.injective (Additive.toMul.injective this)).symm
  · push Not at hcomm
    obtain ⟨x, y, hxy⟩ := hcomm
    refine ⟨MulAut.conj x, fun h => hxy ?_⟩
    have := DFunLike.congr_fun h y
    change x * y * x⁻¹ = y at this
    calc x * y = x * y * x⁻¹ * x := by group
      _ = y * x := by rw [this]
