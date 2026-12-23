import OMAStatements.S_mo_87120

-- `pⁿ` and `qⁿ` are coprime, so `u pⁿ + v qⁿ = 1` kills every `a ⊗ b`. The `p`-adic integers
-- are torsion-free, hence flat over `ℤ`; tensoring the injection `ℤ → ℤ_[q]` with `ℤ_[p]`
-- keeps `1 ⊗ 1 ≠ 0`.

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_87120.main := by
  intro p q hp hq hpq
  refine ⟨fun n => ?_, ?_⟩
  · have hcop : Nat.Coprime (p ^ n) (q ^ n) :=
      Nat.Coprime.pow n n ((Nat.coprime_primes hp.out hq.out).2 hpq)
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * (p ^ n : ℕ) + v * (q ^ n : ℕ) = 1 := by
      obtain ⟨u, v, h⟩ := Nat.isCoprime_iff_coprime.2 hcop
      exact ⟨u, v, h⟩
    refine ⟨fun x y => ?_⟩
    suffices h : ∀ z : TensorProduct ℤ (ZMod (p ^ n)) (ZMod (q ^ n)), z = 0 by
      rw [h x, h y]
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
      have ha : ((p ^ n : ℕ) : ℤ) • a = 0 := by
        rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      have hb : ((q ^ n : ℕ) : ℤ) • b = 0 := by
        rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      calc a ⊗ₜ[ℤ] b = (1 : ℤ) • (a ⊗ₜ[ℤ] b) := (one_smul _ _).symm
        _ = (u * (p ^ n : ℕ) + v * (q ^ n : ℕ) : ℤ) • (a ⊗ₜ[ℤ] b) := by rw [huv]
        _ = u • ((((p ^ n : ℕ) : ℤ) • a) ⊗ₜ[ℤ] b) + v • (a ⊗ₜ[ℤ] (((q ^ n : ℕ) : ℤ) • b)) := by
          rw [add_smul, mul_smul, mul_smul, smul_tmul', tmul_smul]
        _ = 0 := by rw [ha, hb, zero_tmul, tmul_zero, smul_zero, smul_zero, add_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  · have hinj : Function.Injective (Algebra.linearMap ℤ ℤ_[q]) := by
      intro a b h
      simpa using h
    have hl : Function.Injective ((Algebra.linearMap ℤ ℤ_[q]).lTensor ℤ_[p]) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ hinj
    have h1 : ((1 : ℤ_[p]) ⊗ₜ[ℤ] (1 : ℤ)) ≠ 0 := by
      intro h
      have := congrArg (TensorProduct.rid ℤ ℤ_[p]) h
      simp at this
    refine ⟨⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] (1 : ℤ_[q]), 0, ?_⟩⟩
    intro h
    apply h1
    apply hl
    simpa using h
