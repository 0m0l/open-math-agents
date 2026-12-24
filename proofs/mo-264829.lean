import OMAStatements.S_mo_264829

private lemma tmul_one_eq_zero_imp_torsion {M : Type} [AddCommGroup M] (m : M)
    (h : TensorProduct.tmul ℤ m (1 : ℚ) = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ n • m = 0 := by
  let S : Submonoid ℤ := nonZeroDivisors ℤ
  have hmk_zsmul : ∀ (r : ℤ) (y : M) (s : S), r • LocalizedModule.mk y s = LocalizedModule.mk (r • y) s := by
    intro r y s
    let g : M →+ LocalizedModule S M :=
      { toFun := fun z => LocalizedModule.mk z s
        map_zero' := LocalizedModule.zero_mk s
        map_add' := fun z₁ z₂ => by
          rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp [Submonoid.smul_def, smul_add, smul_smul] }
    exact (g.map_zsmul r y).symm
  let e : TensorProduct ℤ M ℚ →ₗ[ℤ] LocalizedModule S M :=
    TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun q =>
              LocalizedModule.mk (q.num • x) ⟨(q.den : ℤ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr q.den_nz)⟩
            map_add' := fun q₁ q₂ => by
              rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
              refine ⟨1, ?_⟩
              simp only [Submonoid.smul_def, Submonoid.coe_one, Submonoid.coe_mul, one_mul,
                smul_smul, ← add_smul]
              congr 1
              have hq : ((q₁ + q₂).num : ℚ) / ((q₁ + q₂).den : ℚ) =
                  (q₁.num : ℚ) / (q₁.den : ℚ) + (q₂.num : ℚ) / (q₂.den : ℚ) := by
                simp [Rat.num_div_den]
              have hnum : (q₁.den : ℤ) * (q₂.den : ℤ) * (q₁ + q₂).num =
                  ((q₁ + q₂).den : ℤ) * ((q₂.den : ℤ) * q₁.num + (q₁.den : ℤ) * q₂.num) := by
                have h1 : ((q₁.den : ℚ) * (q₂.den : ℚ) * ((q₁ + q₂).num : ℚ)) =
                    (((q₁ + q₂).den : ℚ) * ((q₂.den : ℚ) * (q₁.num : ℚ) + (q₁.den : ℚ) * (q₂.num : ℚ))) := by
                  have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
                  have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
                  have hd3 : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_nz
                  field_simp at hq
                  linarith
                exact_mod_cast h1
              linarith
            map_smul' := fun r q => by
              simp only [RingHom.id_apply, zsmul_eq_mul]
              rw [hmk_zsmul, LocalizedModule.mk_eq]
              refine ⟨1, ?_⟩
              simp only [Submonoid.smul_def, Submonoid.coe_one, one_mul, smul_smul]
              congr 1
              have hq : ((r * q).num : ℚ) / ((r * q).den : ℚ) =
                  (r : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
                simp [Rat.num_div_den]
              have hnum : (q.den : ℤ) * (r * q).num = ((r * q).den : ℤ) * (r * q.num) := by
                have h1 : (q.den : ℚ) * ((r * q).num : ℚ) =
                    ((r * q).den : ℚ) * ((r : ℚ) * (q.num : ℚ)) := by
                  have hd1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
                  have hd2 : ((r * q).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r * q).den_nz
                  field_simp at hq
                  linarith
                exact_mod_cast h1
              linarith }
        map_add' := fun x₁ x₂ => by
          ext q
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, smul_add,
            LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [Submonoid.smul_def, Submonoid.coe_one, Submonoid.coe_mul, one_mul,
            smul_smul]
          ring_nf
        map_smul' := fun r x => by
          ext q
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [hmk_zsmul, smul_comm q.num r] }
  have h0 : e (TensorProduct.tmul ℤ m (1 : ℚ)) = 0 := by rw [h, map_zero]
  change LocalizedModule.mk ((1 : ℚ).num • m) ⟨((1 : ℚ).den : ℤ), _⟩ = 0 at h0
  rw [← LocalizedModule.zero_mk (S := S) (M := M) 1, LocalizedModule.mk_eq] at h0
  rcases h0 with ⟨⟨c, hc⟩, hcm⟩
  simp only [Rat.num_one, one_smul, smul_zero, Submonoid.smul_def] at hcm
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  refine ⟨c.natAbs, Int.natAbs_ne_zero.mpr hc0, ?_⟩
  rcases Int.natAbs_eq c with hpos | hneg
  · have : (c.natAbs : ℤ) • m = 0 := by rw [← hpos]; exact hcm
    rwa [natCast_zsmul] at this
  · have : (c.natAbs : ℤ) • m = 0 := by
      have h1 : (-c) • m = 0 := by rw [neg_smul, hcm, neg_zero]
      rwa [show -c = (c.natAbs : ℤ) by linarith] at h1
    rwa [natCast_zsmul] at this

private lemma clear_denom {M : Type} [AddCommGroup M] (x : TensorProduct ℤ M ℚ) :
    ∃ (n : ℕ) (a : M), n ≠ 0 ∧ n • x = TensorProduct.tmul ℤ a (1 : ℚ) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, Nat.one_ne_zero, by simp⟩
  | tmul m q =>
    refine ⟨q.den, q.num • m, q.den_nz, ?_⟩
    have hq : (q.den : ℤ) • q = (q.num : ℤ) • (1 : ℚ) := by
      simp only [zsmul_eq_mul, mul_one, Int.cast_natCast]
      have h1 : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      field_simp at h1
      linarith
    rw [← natCast_zsmul, ← TensorProduct.tmul_smul, hq, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  | add x y hx hy =>
    rcases hx with ⟨n₁, a₁, hn₁, h₁⟩
    rcases hy with ⟨n₂, a₂, hn₂, h₂⟩
    refine ⟨n₁ * n₂, n₂ • a₁ + n₁ • a₂, mul_ne_zero hn₁ hn₂, ?_⟩
    rw [smul_add, mul_comm n₁ n₂, mul_smul, h₁, mul_comm n₂ n₁, mul_smul, h₂,
      TensorProduct.add_tmul, ← natCast_zsmul, ← natCast_zsmul,
      ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', natCast_zsmul, natCast_zsmul]

theorem OMA.solution : type_of% @OMA.S_mo_264829.main := by
  intro A B _ _ f hf
  constructor
  · intro hbij
    constructor
    · intro a _ hfa
      exact hbij.1 (hfa.trans (map_zero f).symm)
    · intro b _
      exact hbij.2 b
  · rintro ⟨hker, hcoker⟩
    constructor
    · intro a₁ a₂ hfa
      have hsub : f (a₁ - a₂) = 0 := by rw [map_sub, hfa, sub_self]
      have ht : LinearMap.rTensor ℚ f (TensorProduct.tmul ℤ (a₁ - a₂) (1 : ℚ)) = 0 := by
        simp [LinearMap.rTensor_tmul, hsub]
      have ht0 : TensorProduct.tmul ℤ (a₁ - a₂) (1 : ℚ) = 0 :=
        hf.1 (ht.trans (map_zero _).symm)
      have h0 : a₁ - a₂ = 0 := hker (a₁ - a₂) (tmul_one_eq_zero_imp_torsion (a₁ - a₂) ht0) hsub
      exact sub_eq_zero.mp h0
    · intro b
      rcases hf.2 (TensorProduct.tmul ℤ b (1 : ℚ)) with ⟨x, hx⟩
      rcases clear_denom x with ⟨n, a, hn, hnx⟩
      have h1 : TensorProduct.tmul ℤ (f a) (1 : ℚ) = TensorProduct.tmul ℤ (n • b) (1 : ℚ) := by
        calc TensorProduct.tmul ℤ (f a) (1 : ℚ)
            = LinearMap.rTensor ℚ f (TensorProduct.tmul ℤ a (1 : ℚ)) := by
                simp [LinearMap.rTensor_tmul]
          _ = LinearMap.rTensor ℚ f (n • x) := by rw [hnx]
          _ = n • LinearMap.rTensor ℚ f x := map_nsmul _ n x
          _ = n • TensorProduct.tmul ℤ b (1 : ℚ) := by rw [hx]
          _ = TensorProduct.tmul ℤ (n • b) (1 : ℚ) := by
                rw [← natCast_zsmul, ← TensorProduct.smul_tmul', natCast_zsmul]
      have hdiff : TensorProduct.tmul ℤ (n • b - f a) (1 : ℚ) = 0 := by
        rw [TensorProduct.sub_tmul, h1, sub_self]
      rcases tmul_one_eq_zero_imp_torsion (n • b - f a) hdiff with ⟨m, hm, hm0⟩
      have hmb : (m * n) • b ∈ Set.range f := by
        refine ⟨m • a, ?_⟩
        rw [map_nsmul, mul_smul]
        rw [smul_sub, sub_eq_zero] at hm0
        exact hm0.symm
      exact hcoker b ⟨m * n, mul_ne_zero hm hn, hmb⟩
