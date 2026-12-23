import OMAStatements.S_mo_40936

theorem OMA.solution : type_of% @OMA.S_mo_40936.main := by
  dsimp only
  set I3 : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}
  set I2 : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}
  have hle : I3 ≤ I2 := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨Polynomial.X, by ring⟩
  set f : (Polynomial ℤ ⧸ I3) →+* (Polynomial ℤ ⧸ I2) := Ideal.Quotient.factor hle
  let : Algebra (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) := f.toAlgebra
  have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  have heq : Nonempty (TensorProduct (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) (Polynomial ℤ ⧸ I2) ≃+*
      (Polynomial ℤ ⧸ I2)) := by
    let g : TensorProduct (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) (Polynomial ℤ ⧸ I2) →+*
        (Polynomial ℤ ⧸ I2) :=
      (Algebra.TensorProduct.lmul' (Polynomial ℤ ⧸ I3) (S := Polynomial ℤ ⧸ I2)).toRingHom
    let h : (Polynomial ℤ ⧸ I2) →
        TensorProduct (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) (Polynomial ℤ ⧸ I2) :=
      fun s => TensorProduct.tmul (Polynomial ℤ ⧸ I3) s (1 : Polynomial ℤ ⧸ I2)
    have hleft : ∀ t, h (g t) = t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp [h, g]
      | tmul s₁ s₂ =>
        obtain ⟨r, rfl⟩ := hsurj s₂
        have hg : g (TensorProduct.tmul (Polynomial ℤ ⧸ I3) s₁ (f r)) = s₁ * f r := rfl
        rw [hg]
        change TensorProduct.tmul (Polynomial ℤ ⧸ I3) (s₁ * f r) (1 : Polynomial ℤ ⧸ I2) =
          TensorProduct.tmul (Polynomial ℤ ⧸ I3) s₁ (f r)
        have h1 : s₁ * f r = r • s₁ := by
          rw [Algebra.smul_def, mul_comm]
          rfl
        have h2 : f r = r • (1 : Polynomial ℤ ⧸ I2) := by
          rw [Algebra.smul_def, mul_one]
          rfl
        rw [h1, h2]
        exact TensorProduct.smul_tmul r s₁ (1 : Polynomial ℤ ⧸ I2)
      | add t₁ t₂ ih₁ ih₂ =>
        rw [map_add]
        dsimp only [h] at ih₁ ih₂ ⊢
        rw [TensorProduct.add_tmul, ih₁, ih₂]
    have hinj : Function.Injective g := fun t₁ t₂ ht => by
      rw [← hleft t₁, ← hleft t₂, ht]
    have hsurj_g : Function.Surjective g := fun s =>
      ⟨h s, by change s * 1 = s; exact mul_one s⟩
    exact ⟨RingEquiv.ofBijective g ⟨hinj, hsurj_g⟩⟩
  refine ⟨hsurj, heq, ⟨fun e => ?_⟩⟩
  obtain ⟨eS⟩ := heq
  let eSZ : (Polynomial ℤ ⧸ I2) ≃+* ℤ := eS.symm.trans e
  let x : Polynomial ℤ ⧸ I2 := Ideal.Quotient.mk I2 Polynomial.X
  have hx2 : x ^ 2 = 0 := by
    change Ideal.Quotient.mk I2 (Polynomial.X ^ 2) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hxne : x ≠ 0 := by
    intro h0
    have hmem : (Polynomial.X : Polynomial ℤ) ∈ I2 := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hdeg := congrArg Polynomial.natDegree hq
    by_cases hq0 : q = 0
    · simp [hq0] at hq
    · have h1 : (Polynomial.X : Polynomial ℤ).natDegree = 1 := Polynomial.natDegree_X
      have h2 : ((Polynomial.X : Polynomial ℤ) ^ 2 * q).natDegree =
          2 + q.natDegree := by
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hq0,
          Polynomial.natDegree_X_pow]
      omega
  have hez : (eSZ x) ^ 2 = 0 := by
    rw [← map_pow, hx2, map_zero]
  have he0 : eSZ x = 0 := sq_eq_zero_iff.mp hez
  exact hxne (eSZ.injective (he0.trans (map_zero eSZ).symm))
