import OMAStatements.S_mo_311436

namespace OMA.P_mo_311436

open OMA.S_mo_311436

/-! ## Helper for DGAHom extensionality and degree-0 DGAs over ℚ -/

lemma dgaHom_ext {k : Type} [CommRing k] {A B : DGA k} {f g : DGAHom A B}
    (h : f.toAlgHom = g.toAlgHom) : f = g := by
  cases f; cases g; congr

abbrev baseDGA : DGA ℚ where
  R := ℚ
  instRing := inferInstance
  instAlg := inferInstance
  proj n := if n = 0 then LinearMap.id else 0
  proj_idem m n x := by
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn, hm]
  degBound _ := 1
  proj_eq_zero_of_le x n hn := by
    have : n ≠ 0 := by omega
    simp [this]
  sum_proj x := by simp
  proj_one n := by split_ifs <;> simp
  proj_mul m n r a b := by split_ifs <;> simp <;> omega
  d := 0
  d_proj_zero _ := rfl
  d_proj_succ _ _ _ := by simp
  d_d _ := rfl
  d_mul _ _ _ _ := by simp

noncomputable abbrev poly1DGA : DGA ℚ where
  R := Polynomial ℚ
  instRing := inferInstance
  instAlg := inferInstance
  proj n := if n = 0 then LinearMap.id else 0
  proj_idem m n x := by
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn, hm]
  degBound _ := 1
  proj_eq_zero_of_le x n hn := by
    have : n ≠ 0 := by omega
    simp [this]
  sum_proj x := by simp
  proj_one n := by split_ifs <;> simp
  proj_mul m n r a b := by split_ifs <;> simp <;> omega
  d := 0
  d_proj_zero _ := rfl
  d_proj_succ _ _ _ := by simp
  d_d _ := rfl
  d_mul _ _ _ _ := by simp

noncomputable abbrev free2DGA : DGA ℚ where
  R := FreeAlgebra ℚ (Fin 2)
  instRing := inferInstance
  instAlg := inferInstance
  proj n := if n = 0 then LinearMap.id else 0
  proj_idem m n x := by
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn, hm]
  degBound _ := 1
  proj_eq_zero_of_le x n hn := by
    have : n ≠ 0 := by omega
    simp [this]
  sum_proj x := by simp
  proj_one n := by split_ifs <;> simp
  proj_mul m n r a b := by split_ifs <;> simp <;> omega
  d := 0
  d_proj_zero _ := rfl
  d_proj_succ _ _ _ := by simp
  d_d _ := rfl
  d_mul _ _ _ _ := by simp

noncomputable def inc : DGAHom baseDGA poly1DGA where
  toAlgHom := Algebra.ofId ℚ (Polynomial ℚ)
  proj_map n x := by
    change Algebra.ofId ℚ (Polynomial ℚ) ((if n = 0 then LinearMap.id else 0) x) =
      (if n = 0 then LinearMap.id else 0) (Algebra.ofId ℚ (Polynomial ℚ) x)
    split_ifs <;> simp
  d_map _ := by simp [baseDGA, poly1DGA]

lemma inc_isCofibration : IsCofibration inc := by
  intro R T p hpq hpf u v hcomm
  let t₀ : T.R := v.toAlgHom Polynomial.X
  have ht0_proj : T.proj 0 t₀ = t₀ := by
    simpa [t₀, poly1DGA] using (v.proj_map 0 Polynomial.X).symm
  have ht0_d : T.d t₀ = 0 := by
    simpa [t₀, poly1DGA] using (v.d_map Polynomial.X).symm
  rcases hpq.1 0 t₀ ht0_proj ht0_d with ⟨r₀, t₁, hr0_proj, hr0_d, ht1_proj, hr0_eq⟩
  rcases hpf 0 t₁ ht1_proj with ⟨r₁, hr1_proj, hr1_eq⟩
  let r : R.R := r₀ + R.d r₁
  have hr_proj : R.proj 0 r = r := by
    change R.proj 0 (r₀ + R.d r₁) = r₀ + R.d r₁
    rw [map_add, hr0_proj]
    have h1 : R.proj 0 (R.d (R.proj 1 r₁)) = R.d (R.proj 1 r₁) := by
      simpa using R.d_proj_succ 0 0 r₁
    rw [hr1_proj] at h1
    rw [h1]
  have hr_d : R.d r = 0 := by
    change R.d (r₀ + R.d r₁) = 0
    rw [map_add, hr0_d, R.d_d, add_zero]
  have hpr : p.toAlgHom r = t₀ := by
    change p.toAlgHom (r₀ + R.d r₁) = t₀
    rw [map_add, p.d_map, hr1_eq, hr0_eq]
  have haeval_proj : ∀ f : Polynomial ℚ, R.proj 0 (Polynomial.aeval r f) = Polynomial.aeval r f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      induction m with
      | zero =>
        simp only [pow_zero, mul_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          map_smul, R.proj_one 0, ite_true]
      | succ m ih =>
        have hpow : Polynomial.C c * Polynomial.X ^ (m + 1) =
            (Polynomial.C c * Polynomial.X ^ m) * Polynomial.X := by ring
        rw [hpow, map_mul, Polynomial.aeval_X]
        have := R.proj_mul 0 0 0 (Polynomial.aeval r (Polynomial.C c * Polynomial.X ^ m)) r
        rwa [if_pos rfl, ih, hr_proj] at this
  refine ⟨⟨Polynomial.aeval r, ?_, ?_⟩, ?_, ?_⟩
  · intro n f
    change Polynomial.aeval r ((if n = 0 then LinearMap.id else 0) f) = R.proj n (Polynomial.aeval r f)
    split_ifs with hn
    · subst hn; exact (haeval_proj f).symm
    · simp only [LinearMap.zero_apply, map_zero]
      have := R.proj_idem n 0 (Polynomial.aeval r f)
      rw [if_neg hn, haeval_proj f] at this
      exact this.symm
  · intro f
    change Polynomial.aeval r (0 : Polynomial ℚ) = R.d (Polynomial.aeval r f)
    rw [map_zero, ← haeval_proj f, R.d_proj_zero]
  · apply dgaHom_ext
    apply AlgHom.ext
    intro c
    change Polynomial.aeval r (algebraMap ℚ (Polynomial ℚ) c) = u.toAlgHom c
    have hc : (algebraMap ℚ baseDGA.R) c = c := rfl
    rw [AlgHom.commutes, ← hc, u.toAlgHom.commutes, hc]
  · apply dgaHom_ext
    apply Polynomial.algHom_ext
    simp [DGAHom.comp, hpr, t₀]

/-! ## Tensor products of degree-0 DGAs -/

lemma tmul_mul_tmul_deg0 (A B : DGA ℚ)
    (hA : ∀ n (a : A.R), A.proj n a = if n = 0 then a else 0)
    (hB : ∀ n (b : B.R), B.proj n b = if n = 0 then b else 0)
    (a₁ a₂ : A.R) (b₁ b₂ : B.R) :
    (⟨a₁ ⊗ₜ[ℚ] b₁⟩ : (tensor A B).R) * ⟨a₂ ⊗ₜ[ℚ] b₂⟩ = ⟨(a₁ * a₂) ⊗ₜ[ℚ] (b₁ * b₂)⟩ := by
  have ha1 : a₁ = A.proj 0 a₁ := by simpa using (hA 0 a₁).symm
  have ha2 : a₂ = A.proj 0 a₂ := by simpa using (hA 0 a₂).symm
  have hb1 : b₁ = B.proj 0 b₁ := by simpa using (hB 0 b₁).symm
  have hb2 : b₂ = B.proj 0 b₂ := by simpa using (hB 0 b₂).symm
  change (⟨mulMap A B (a₁ ⊗ₜ[ℚ] b₁) (a₂ ⊗ₜ[ℚ] b₂)⟩ : GradedTensor ℚ A B) = ⟨(a₁ * a₂) ⊗ₜ[ℚ] (b₁ * b₂)⟩
  congr 1
  conv_lhs => rw [ha1, ha2, hb1, hb2, mulMap_homog]
  rw [← ha1, ← ha2, ← hb1, ← hb2, mul_zero, pow_zero, one_smul]

lemma tensor_proj_deg0 (A B : DGA ℚ)
    (hA : ∀ n (a : A.R), A.proj n a = if n = 0 then a else 0)
    (hB : ∀ n (b : B.R), B.proj n b = if n = 0 then b else 0)
    (n : ℕ) (x : (tensor A B).R) :
    (tensor A B).proj n x = if n = 0 then x else 0 := by
  rcases x with ⟨x⟩
  induction x using TensorProduct.induction_on with
  | zero =>
    let g0 : (tensor A B).R := 0
    change (tensor A B).proj n g0 = if n = 0 then g0 else 0
    rw [map_zero]
    by_cases hn : n = 0 <;> simp [hn, g0]
  | tmul a b =>
    have ha : a = A.proj 0 a := by simpa using (hA 0 a).symm
    have hb : b = B.proj 0 b := by simpa using (hB 0 b).symm
    have hval : ((tensor A B).proj n ⟨a ⊗ₜ[ℚ] b⟩).val =
        if n = 0 then a ⊗ₜ[ℚ] b else 0 := by
      change tProj A B n (a ⊗ₜ[ℚ] b) = if n = 0 then a ⊗ₜ[ℚ] b else 0
      conv_lhs => rw [ha, hb, tProj_tmul_homog]
      simp [← ha, ← hb]
    rcases hres : ((tensor A B).proj n ⟨a ⊗ₜ[ℚ] b⟩) with ⟨v⟩
    rw [hres] at hval
    split_ifs with hn
    · subst hn; exact congrArg GradedTensor.mk (by simpa using hval)
    · have hv0 : v = 0 := by simpa [hn] using hval
      subst hv0
      simp only [hn, ↓reduceIte]
      rfl
  | add x y hx hy =>
    let gx : (tensor A B).R := ⟨x⟩
    let gy : (tensor A B).R := ⟨y⟩
    change (tensor A B).proj n (gx + gy) = if n = 0 then gx + gy else 0
    rw [map_add, hx, hy]
    by_cases hn : n = 0
    · subst hn; simp [gx, gy]
    · simp [hn]

lemma tensor_d_deg0 (A B : DGA ℚ)
    (hA : ∀ n (a : A.R), A.proj n a = if n = 0 then a else 0)
    (hB : ∀ n (b : B.R), B.proj n b = if n = 0 then b else 0)
    (x : (tensor A B).R) :
    (tensor A B).d x = 0 := by
  have hx0 : x = (tensor A B).proj 0 x := by
    rw [tensor_proj_deg0 A B hA hB 0 x, if_pos rfl]
  rw [hx0, (tensor A B).d_proj_zero x]

lemma base_deg0 : ∀ n (x : baseDGA.R), baseDGA.proj n x = if n = 0 then x else 0 := by
  intro n x; split_ifs with h <;> simp [h]

lemma poly1_deg0 : ∀ n (x : poly1DGA.R), poly1DGA.proj n x = if n = 0 then x else 0 := by
  intro n x; split_ifs with h <;> simp [h]

lemma free2_deg0 : ∀ n (x : free2DGA.R), free2DGA.proj n x = if n = 0 then x else 0 := by
  intro n x; split_ifs with h <;> simp [h]

lemma tensor_algHom_ext {A B C : DGA ℚ} (f g : (tensor A B).R →ₐ[ℚ] C.R)
    (h : ∀ (a : A.R) (b : B.R), f ⟨a ⊗ₜ[ℚ] b⟩ = g ⟨a ⊗ₜ[ℚ] b⟩) : f = g := by
  apply AlgHom.ext; intro ⟨x⟩
  induction x using TensorProduct.induction_on with
  | zero =>
    let g0 : (tensor A B).R := 0
    change f g0 = g g0
    rw [map_zero, map_zero]
  | tmul a b => exact h a b
  | add x y hx hy =>
    let gx : (tensor A B).R := ⟨x⟩
    let gy : (tensor A B).R := ⟨y⟩
    change f (gx + gy) = g (gx + gy)
    rw [map_add, map_add, hx, hy]

noncomputable def tensorLiftAlgHom (A B : DGA ℚ) {C : Type} [Ring C] [Algebra ℚ C]
    (hA : ∀ n (a : A.R), A.proj n a = if n = 0 then a else 0)
    (hB : ∀ n (b : B.R), B.proj n b = if n = 0 then b else 0)
    (L : A.R →ₗ[ℚ] B.R →ₗ[ℚ] C)
    (hone : L 1 1 = 1)
    (hmul : ∀ a₁ a₂ b₁ b₂, L (a₁ * a₂) (b₁ * b₂) = L a₁ b₁ * L a₂ b₂) :
    (tensor A B).R →ₐ[ℚ] C where
  toFun x := TensorProduct.lift L x.val
  map_one' := by
    change TensorProduct.lift L ((1 : A.R) ⊗ₜ[ℚ] (1 : B.R)) = 1
    rw [TensorProduct.lift.tmul, hone]
  map_mul' := fun ⟨x⟩ ⟨y⟩ => by
    change TensorProduct.lift L ((⟨x⟩ : (tensor A B).R) * ⟨y⟩).val =
      TensorProduct.lift L x * TensorProduct.lift L y
    induction x using TensorProduct.induction_on with
    | zero =>
      let g0 : (tensor A B).R := 0
      let gy : (tensor A B).R := ⟨y⟩
      change TensorProduct.lift L (g0 * gy).val = TensorProduct.lift L (0 : TensorProduct ℚ A.R B.R) * _
      rw [zero_mul, show (0 : (tensor A B).R).val = 0 from rfl, map_zero, zero_mul]
    | tmul a₁ b₁ =>
      induction y using TensorProduct.induction_on with
      | zero =>
        let g0 : (tensor A B).R := 0
        let gx : (tensor A B).R := ⟨a₁ ⊗ₜ[ℚ] b₁⟩
        change TensorProduct.lift L (gx * g0).val = _ * TensorProduct.lift L (0 : TensorProduct ℚ A.R B.R)
        rw [mul_zero, show (0 : (tensor A B).R).val = 0 from rfl, map_zero, mul_zero]
      | tmul a₂ b₂ =>
        have hm := tmul_mul_tmul_deg0 A B hA hB a₁ a₂ b₁ b₂
        rw [congrArg GradedTensor.val hm, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
          TensorProduct.lift.tmul, hmul]
      | add y₁ y₂ hy₁ hy₂ =>
        let gx : (tensor A B).R := ⟨a₁ ⊗ₜ[ℚ] b₁⟩
        let gy₁ : (tensor A B).R := ⟨y₁⟩
        let gy₂ : (tensor A B).R := ⟨y₂⟩
        have hy₁' : TensorProduct.lift L (gx * gy₁).val =
            TensorProduct.lift L (a₁ ⊗ₜ[ℚ] b₁) * TensorProduct.lift L y₁ := hy₁
        have hy₂' : TensorProduct.lift L (gx * gy₂).val =
            TensorProduct.lift L (a₁ ⊗ₜ[ℚ] b₁) * TensorProduct.lift L y₂ := hy₂
        change TensorProduct.lift L (gx * (gy₁ + gy₂)).val =
          TensorProduct.lift L (a₁ ⊗ₜ[ℚ] b₁) * TensorProduct.lift L (y₁ + y₂)
        rw [mul_add]
        change TensorProduct.lift L ((gx * gy₁).val + (gx * gy₂).val) =
          TensorProduct.lift L (a₁ ⊗ₜ[ℚ] b₁) * TensorProduct.lift L (y₁ + y₂)
        rw [map_add, hy₁', hy₂', map_add, mul_add]
    | add x₁ x₂ hx₁ hx₂ =>
      let gx₁ : (tensor A B).R := ⟨x₁⟩
      let gx₂ : (tensor A B).R := ⟨x₂⟩
      let gy : (tensor A B).R := ⟨y⟩
      have hx₁' : TensorProduct.lift L (gx₁ * gy).val = TensorProduct.lift L x₁ * TensorProduct.lift L y := hx₁
      have hx₂' : TensorProduct.lift L (gx₂ * gy).val = TensorProduct.lift L x₂ * TensorProduct.lift L y := hx₂
      change TensorProduct.lift L ((gx₁ + gx₂) * gy).val =
        TensorProduct.lift L (x₁ + x₂) * TensorProduct.lift L y
      rw [add_mul]
      change TensorProduct.lift L ((gx₁ * gy).val + (gx₂ * gy).val) =
        TensorProduct.lift L (x₁ + x₂) * TensorProduct.lift L y
      rw [map_add, hx₁', hx₂', map_add, add_mul]
  map_zero' := by
    change TensorProduct.lift L (0 : TensorProduct ℚ A.R B.R) = 0
    simp
  map_add' := fun ⟨x⟩ ⟨y⟩ => by
    change TensorProduct.lift L (x + y) = TensorProduct.lift L x + TensorProduct.lift L y
    rw [map_add]
  commutes' := fun c => by
    change TensorProduct.lift L (c • ((1 : A.R) ⊗ₜ[ℚ] (1 : B.R))) = algebraMap ℚ C c
    rw [map_smul, TensorProduct.lift.tmul, hone, Algebra.algebraMap_eq_smul_one]

noncomputable def tensorLiftDGAHom (A B C : DGA ℚ)
    (hA : ∀ n (a : A.R), A.proj n a = if n = 0 then a else 0)
    (hB : ∀ n (b : B.R), B.proj n b = if n = 0 then b else 0)
    (hC : ∀ n (c : C.R), C.proj n c = if n = 0 then c else 0)
    (hdC : ∀ c : C.R, C.d c = 0)
    (L : A.R →ₗ[ℚ] B.R →ₗ[ℚ] C.R)
    (hone : L 1 1 = 1)
    (hmul : ∀ a₁ a₂ b₁ b₂, L (a₁ * a₂) (b₁ * b₂) = L a₁ b₁ * L a₂ b₂) :
    DGAHom (tensor A B) C where
  toAlgHom := tensorLiftAlgHom A B hA hB L hone hmul
  proj_map n x := by
    rw [tensor_proj_deg0 A B hA hB n x, hC n]
    split_ifs <;> simp
  d_map x := by
    rw [tensor_d_deg0 A B hA hB x, hdC, map_zero]

/-! ## Pushout square for inc □ inc -/

noncomputable def inlL : Polynomial ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] FreeAlgebra ℚ (Fin 2) where
  toFun f :=
    { toFun := fun c => c • Polynomial.aeval (FreeAlgebra.ι ℚ (0 : Fin 2)) f
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ _
      map_smul' := fun r c => by simp [mul_smul] }
  map_add' f₁ f₂ := by apply LinearMap.ext; intro c; simp [smul_add]
  map_smul' r f := by apply LinearMap.ext; intro c; simp [smul_comm r c]

noncomputable def inrL : ℚ →ₗ[ℚ] Polynomial ℚ →ₗ[ℚ] FreeAlgebra ℚ (Fin 2) where
  toFun c :=
    { toFun := fun g => c • Polynomial.aeval (FreeAlgebra.ι ℚ (1 : Fin 2)) g
      map_add' := fun g₁ g₂ => by simp [smul_add]
      map_smul' := fun r g => by simp [smul_comm r c] }
  map_add' c₁ c₂ := by apply LinearMap.ext; intro g; simp [add_smul]
  map_smul' r c := by apply LinearMap.ext; intro g; simp [mul_smul]

noncomputable def inl : DGAHom (tensor poly1DGA baseDGA) free2DGA :=
  tensorLiftDGAHom poly1DGA baseDGA free2DGA poly1_deg0 base_deg0 free2_deg0 (fun _ => rfl) inlL
    (by simp [inlL])
    (fun a₁ a₂ b₁ b₂ => by
      have hbc : b₁ * b₂ = b₂ * b₁ := mul_comm b₁ b₂
      simp [inlL, map_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hbc])

noncomputable def inr : DGAHom (tensor baseDGA poly1DGA) free2DGA :=
  tensorLiftDGAHom baseDGA poly1DGA free2DGA base_deg0 poly1_deg0 free2_deg0 (fun _ => rfl) inrL
    (by simp [inrL])
    (fun a₁ a₂ b₁ b₂ => by
      have hac : (a₁ * a₂ : ℚ) = a₂ * a₁ := mul_comm a₁ a₂
      simp [inrL, map_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hac])

noncomputable def mPush : DGAHom free2DGA (tensor poly1DGA poly1DGA) where
  toAlgHom :=
    let x0 : (tensor poly1DGA poly1DGA).R := ⟨Polynomial.X ⊗ₜ[ℚ] (1 : Polynomial ℚ)⟩
    let x1 : (tensor poly1DGA poly1DGA).R := ⟨(1 : Polynomial ℚ) ⊗ₜ[ℚ] Polynomial.X⟩
    FreeAlgebra.lift ℚ ![x0, x1]
  proj_map n x := by
    rw [tensor_proj_deg0 poly1DGA poly1DGA poly1_deg0 poly1_deg0 n]
    change (FreeAlgebra.lift ℚ _) ((if n = 0 then LinearMap.id else 0) x) = _
    split_ifs <;> simp
  d_map x := by
    rw [tensor_d_deg0 poly1DGA poly1DGA poly1_deg0 poly1_deg0]
    change (FreeAlgebra.lift ℚ _) 0 = 0
    simp

lemma pushout_square :
    IsPushout (tensorHom inc (DGAHom.id baseDGA)) (tensorHom (DGAHom.id baseDGA) inc) inl inr := by
  constructor
  · apply dgaHom_ext
    apply tensor_algHom_ext
    intro a b
    simp only [AlgHom.comp_apply, DGAHom.comp]
    change inl.toAlgHom ⟨(algebraMap ℚ (Polynomial ℚ) a) ⊗ₜ[ℚ] b⟩ =
      inr.toAlgHom ⟨a ⊗ₜ[ℚ] (algebraMap ℚ (Polynomial ℚ) b)⟩
    simp [inl, inr, tensorLiftDGAHom, tensorLiftAlgHom, inlL, inrL,
      Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm a b]
  · intro Q u v huv
    let q₀ : Q.R := u.toAlgHom ⟨Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)⟩
    let q₁ : Q.R := v.toAlgHom ⟨(1 : ℚ) ⊗ₜ[ℚ] Polynomial.X⟩
    have hq0_proj : Q.proj 0 q₀ = q₀ := by
      let tx0 : (tensor poly1DGA baseDGA).R := ⟨Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)⟩
      have h := (u.proj_map 0 tx0).symm
      have hp : (tensor poly1DGA baseDGA).proj 0 tx0 = tx0 := by
        rw [tensor_proj_deg0 poly1DGA baseDGA poly1_deg0 base_deg0 0]; simp
      rwa [hp] at h
    have hq1_proj : Q.proj 0 q₁ = q₁ := by
      let tx1 : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] Polynomial.X⟩
      have h := (v.proj_map 0 tx1).symm
      have hp : (tensor baseDGA poly1DGA).proj 0 tx1 = tx1 := by
        rw [tensor_proj_deg0 baseDGA poly1DGA base_deg0 poly1_deg0 0]; simp
      rwa [hp] at h
    have hq0_d : Q.d q₀ = 0 := by
      have h := (u.d_map ⟨Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)⟩).symm
      have hd : (tensor poly1DGA baseDGA).d ⟨Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)⟩ = 0 :=
        tensor_d_deg0 poly1DGA baseDGA poly1_deg0 base_deg0 _
      rwa [hd, map_zero] at h
    have hq1_d : Q.d q₁ = 0 := by
      have h := (v.d_map ⟨(1 : ℚ) ⊗ₜ[ℚ] Polynomial.X⟩).symm
      have hd : (tensor baseDGA poly1DGA).d ⟨(1 : ℚ) ⊗ₜ[ℚ] Polynomial.X⟩ = 0 :=
        tensor_d_deg0 baseDGA poly1DGA base_deg0 poly1_deg0 _
      rwa [hd, map_zero] at h
    let hAlg : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] Q.R := FreeAlgebra.lift ℚ ![q₀, q₁]
    have hproj0 : ∀ x : FreeAlgebra ℚ (Fin 2), Q.proj 0 (hAlg x) = hAlg x := by
      intro x
      induction x using FreeAlgebra.induction with
      | grade0 r =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, Q.proj_one 0, if_pos rfl]
      | grade1 i =>
        fin_cases i
        · simp [hAlg, hq0_proj]
        · simp [hAlg, hq1_proj]
      | mul a b ha hb =>
        rw [map_mul]
        have := Q.proj_mul 0 0 0 (hAlg a) (hAlg b)
        rwa [if_pos rfl, ha, hb] at this
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    have hd0 : ∀ x : FreeAlgebra ℚ (Fin 2), Q.d (hAlg x) = 0 := by
      intro x
      rw [← hproj0 x, Q.d_proj_zero]
    let h : DGAHom free2DGA Q :=
      { toAlgHom := hAlg
        proj_map := fun n x => by
          change hAlg ((if n = 0 then LinearMap.id else 0) x) = Q.proj n (hAlg x)
          split_ifs with hn
          · subst hn; exact (hproj0 x).symm
          · simp only [LinearMap.zero_apply, map_zero]
            have := Q.proj_idem n 0 (hAlg x)
            rw [if_neg hn, hproj0 x] at this
            exact this.symm
        d_map := fun x => by
          change hAlg 0 = Q.d (hAlg x)
          rw [map_zero, hd0 x] }
    refine ⟨h, ⟨?_, ?_⟩, ?_⟩
    · apply dgaHom_ext
      apply tensor_algHom_ext
      intro f c
      let t1 : (tensor poly1DGA baseDGA).R := ⟨f ⊗ₜ[ℚ] (1 : ℚ)⟩
      let tf : (tensor poly1DGA baseDGA).R := ⟨f ⊗ₜ[ℚ] c⟩
      have hfc : tf = c • t1 := by
        apply congrArg GradedTensor.mk; rw [← TensorProduct.tmul_smul]; simp
      change (h.toAlgHom.comp inl.toAlgHom) tf = u.toAlgHom tf
      rw [hfc, map_smul, map_smul]
      congr 1
      clear hfc tf
      change (h.toAlgHom.comp inl.toAlgHom) ⟨f ⊗ₜ[ℚ] (1 : ℚ)⟩ = u.toAlgHom ⟨f ⊗ₜ[ℚ] (1 : ℚ)⟩
      induction f using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        let t₁ : (tensor poly1DGA baseDGA).R := ⟨p₁ ⊗ₜ[ℚ] (1 : ℚ)⟩
        let t₂ : (tensor poly1DGA baseDGA).R := ⟨p₂ ⊗ₜ[ℚ] (1 : ℚ)⟩
        have hp : (⟨(p₁ + p₂) ⊗ₜ[ℚ] (1 : ℚ)⟩ : (tensor poly1DGA baseDGA).R) = t₁ + t₂ := by
          apply congrArg GradedTensor.mk; rw [TensorProduct.add_tmul]
        rw [hp, map_add, map_add]
        exact congrArg₂ (· + ·) hp₁ hp₂
      | monomial deg a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        induction deg with
        | zero =>
          simp only [pow_zero, mul_one, Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
          let o : (tensor poly1DGA baseDGA).R := 1
          have hsm : (⟨(a • (1 : Polynomial ℚ)) ⊗ₜ[ℚ] (1 : ℚ)⟩ : (tensor poly1DGA baseDGA).R) =
              a • o := by
            rw [show a • o = (⟨a • ((1 : Polynomial ℚ) ⊗ₜ[ℚ] (1 : ℚ))⟩ : (tensor poly1DGA baseDGA).R) from rfl,
              TensorProduct.smul_tmul']
          rw [hsm, map_smul, map_smul]
          congr 1
          change (h.toAlgHom.comp inl.toAlgHom) 1 = u.toAlgHom 1
          rw [map_one, map_one]
        | succ deg ih =>
          let ta : (tensor poly1DGA baseDGA).R := ⟨(Polynomial.C a * Polynomial.X ^ deg) ⊗ₜ[ℚ] (1 : ℚ)⟩
          let tx : (tensor poly1DGA baseDGA).R := ⟨Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)⟩
          have hmul : (⟨(Polynomial.C a * Polynomial.X ^ (deg + 1)) ⊗ₜ[ℚ] (1 : ℚ)⟩ :
              (tensor poly1DGA baseDGA).R) = ta * tx := by
            rw [show ta * tx = ⟨((Polynomial.C a * Polynomial.X ^ deg) * Polynomial.X) ⊗ₜ[ℚ] ((1 : ℚ) * 1)⟩ from
              tmul_mul_tmul_deg0 poly1DGA baseDGA poly1_deg0 base_deg0 _ _ _ _,
              mul_one, pow_succ, mul_assoc]
          rw [hmul, map_mul, map_mul, ih]
          congr 1
          change h.toAlgHom (inl.toAlgHom tx) = u.toAlgHom ⟨Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)⟩
          have hinx : inl.toAlgHom tx = FreeAlgebra.ι ℚ 0 := by
            change (TensorProduct.lift inlL) (Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)) = FreeAlgebra.ι ℚ 0
            rw [TensorProduct.lift.tmul]; simp [inlL]
          rw [hinx]
          change (FreeAlgebra.lift ℚ ![q₀, q₁]) (FreeAlgebra.ι ℚ 0) = _
          rw [FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero]
    · apply dgaHom_ext
      apply tensor_algHom_ext
      intro c g
      let t1 : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] g⟩
      let tg : (tensor baseDGA poly1DGA).R := ⟨c ⊗ₜ[ℚ] g⟩
      have hcg : tg = c • t1 := by
        apply congrArg GradedTensor.mk
        calc c ⊗ₜ[ℚ] g = (c • (1 : ℚ)) ⊗ₜ[ℚ] g := by simp
          _ = c • ((1 : ℚ) ⊗ₜ[ℚ] g) := TensorProduct.smul_tmul' c 1 g
      change (h.toAlgHom.comp inr.toAlgHom) tg = v.toAlgHom tg
      rw [hcg, map_smul, map_smul]
      congr 1
      clear hcg tg
      change (h.toAlgHom.comp inr.toAlgHom) ⟨(1 : ℚ) ⊗ₜ[ℚ] g⟩ = v.toAlgHom ⟨(1 : ℚ) ⊗ₜ[ℚ] g⟩
      induction g using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        let t₁ : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] p₁⟩
        let t₂ : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] p₂⟩
        have hp : (⟨(1 : ℚ) ⊗ₜ[ℚ] (p₁ + p₂)⟩ : (tensor baseDGA poly1DGA).R) = t₁ + t₂ := by
          apply congrArg GradedTensor.mk; rw [TensorProduct.tmul_add]
        rw [hp, map_add, map_add]
        exact congrArg₂ (· + ·) hp₁ hp₂
      | monomial deg a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        induction deg with
        | zero =>
          simp only [pow_zero, mul_one, Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
          let o : (tensor baseDGA poly1DGA).R := 1
          have hsm : (⟨(1 : ℚ) ⊗ₜ[ℚ] (a • (1 : Polynomial ℚ))⟩ : (tensor baseDGA poly1DGA).R) =
              a • o := by
            rw [show a • o = (⟨a • ((1 : ℚ) ⊗ₜ[ℚ] (1 : Polynomial ℚ))⟩ : (tensor baseDGA poly1DGA).R) from rfl,
              TensorProduct.tmul_smul]
          rw [hsm, map_smul, map_smul]
          congr 1
          change (h.toAlgHom.comp inr.toAlgHom) 1 = v.toAlgHom 1
          rw [map_one, map_one]
        | succ deg ih =>
          let ta : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] (Polynomial.C a * Polynomial.X ^ deg)⟩
          let tx : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] Polynomial.X⟩
          have hmul : (⟨(1 : ℚ) ⊗ₜ[ℚ] (Polynomial.C a * Polynomial.X ^ (deg + 1))⟩ :
              (tensor baseDGA poly1DGA).R) = ta * tx := by
            rw [show ta * tx = ⟨((1 : ℚ) * 1) ⊗ₜ[ℚ] ((Polynomial.C a * Polynomial.X ^ deg) * Polynomial.X)⟩ from
              tmul_mul_tmul_deg0 baseDGA poly1DGA base_deg0 poly1_deg0 _ _ _ _,
              mul_one, pow_succ, mul_assoc]
          rw [hmul, map_mul, map_mul, ih]
          congr 1
          change h.toAlgHom (inr.toAlgHom tx) = v.toAlgHom ⟨(1 : ℚ) ⊗ₜ[ℚ] Polynomial.X⟩
          have hinx : inr.toAlgHom tx = FreeAlgebra.ι ℚ 1 := by
            change (TensorProduct.lift inrL) ((1 : ℚ) ⊗ₜ[ℚ] Polynomial.X) = FreeAlgebra.ι ℚ 1
            rw [TensorProduct.lift.tmul]; simp [inrL]
          rw [hinx]
          change (FreeAlgebra.lift ℚ ![q₀, q₁]) (FreeAlgebra.ι ℚ 1) = _
          rw [FreeAlgebra.lift_ι_apply]
          rfl
    · intro h' ⟨hu', hv'⟩
      apply dgaHom_ext
      apply FreeAlgebra.hom_ext
      funext i
      fin_cases i <;> dsimp
      · have h0 : FreeAlgebra.ι ℚ (0 : Fin 2) = inl.toAlgHom ⟨Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)⟩ := by
          simp [inl, tensorLiftDGAHom, tensorLiftAlgHom, inlL]
        rw [h0]
        have hu0 := congrArg (fun φ => φ.toAlgHom ⟨Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)⟩) hu'
        have hh0 : h.toAlgHom (inl.toAlgHom ⟨Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)⟩) = q₀ := by
          rw [← h0]; simp [h, hAlg]
        exact hu0.trans hh0.symm
      · have h1 : FreeAlgebra.ι ℚ (1 : Fin 2) = inr.toAlgHom ⟨(1 : ℚ) ⊗ₜ[ℚ] Polynomial.X⟩ := by
          simp [inr, tensorLiftDGAHom, tensorLiftAlgHom, inrL]
        rw [h1]
        have hv1 := congrArg (fun φ => φ.toAlgHom ⟨(1 : ℚ) ⊗ₜ[ℚ] Polynomial.X⟩) hv'
        have hh1 : h.toAlgHom (inr.toAlgHom ⟨(1 : ℚ) ⊗ₜ[ℚ] Polynomial.X⟩) = q₁ := by
          rw [← h1]; simp [h, hAlg]
        exact hv1.trans hh1.symm

lemma mPush_inl : DGAHom.comp mPush inl = tensorHom (DGAHom.id poly1DGA) inc := by
  apply dgaHom_ext
  apply tensor_algHom_ext
  intro f c
  let t1 : (tensor poly1DGA baseDGA).R := ⟨f ⊗ₜ[ℚ] (1 : ℚ)⟩
  let tf : (tensor poly1DGA baseDGA).R := ⟨f ⊗ₜ[ℚ] c⟩
  have hfc : tf = c • t1 := by
    apply congrArg GradedTensor.mk; rw [← TensorProduct.tmul_smul]; simp
  change (mPush.toAlgHom.comp inl.toAlgHom) tf =
    (tensorHom (DGAHom.id poly1DGA) inc).toAlgHom tf
  rw [hfc, map_smul, map_smul]
  congr 1
  clear hfc tf
  change (mPush.toAlgHom.comp inl.toAlgHom) ⟨f ⊗ₜ[ℚ] (1 : ℚ)⟩ =
    (tensorHom (DGAHom.id poly1DGA) inc).toAlgHom ⟨f ⊗ₜ[ℚ] (1 : ℚ)⟩
  induction f using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    let t₁ : (tensor poly1DGA baseDGA).R := ⟨p₁ ⊗ₜ[ℚ] (1 : ℚ)⟩
    let t₂ : (tensor poly1DGA baseDGA).R := ⟨p₂ ⊗ₜ[ℚ] (1 : ℚ)⟩
    have hp : (⟨(p₁ + p₂) ⊗ₜ[ℚ] (1 : ℚ)⟩ : (tensor poly1DGA baseDGA).R) = t₁ + t₂ := by
      apply congrArg GradedTensor.mk; rw [TensorProduct.add_tmul]
    rw [hp, map_add, map_add]
    exact congrArg₂ (· + ·) hp₁ hp₂
  | monomial deg a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    induction deg with
    | zero =>
      simp only [pow_zero, mul_one, Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
      let o : (tensor poly1DGA baseDGA).R := 1
      have hsm : (⟨(a • (1 : Polynomial ℚ)) ⊗ₜ[ℚ] (1 : ℚ)⟩ : (tensor poly1DGA baseDGA).R) =
          a • o := by
        rw [show a • o = (⟨a • ((1 : Polynomial ℚ) ⊗ₜ[ℚ] (1 : ℚ))⟩ : (tensor poly1DGA baseDGA).R) from rfl,
          TensorProduct.smul_tmul']
      rw [hsm, map_smul, map_smul]
      congr 1
      change (mPush.toAlgHom.comp inl.toAlgHom) 1 =
        (tensorHom (DGAHom.id poly1DGA) inc).toAlgHom 1
      rw [map_one, map_one]
    | succ deg ih =>
      let ta : (tensor poly1DGA baseDGA).R := ⟨(Polynomial.C a * Polynomial.X ^ deg) ⊗ₜ[ℚ] (1 : ℚ)⟩
      let tx : (tensor poly1DGA baseDGA).R := ⟨Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)⟩
      have hmul : (⟨(Polynomial.C a * Polynomial.X ^ (deg + 1)) ⊗ₜ[ℚ] (1 : ℚ)⟩ :
          (tensor poly1DGA baseDGA).R) = ta * tx := by
        rw [show ta * tx = ⟨((Polynomial.C a * Polynomial.X ^ deg) * Polynomial.X) ⊗ₜ[ℚ] ((1 : ℚ) * 1)⟩ from
          tmul_mul_tmul_deg0 poly1DGA baseDGA poly1_deg0 base_deg0 _ _ _ _,
          mul_one, pow_succ, mul_assoc]
      rw [hmul, map_mul, map_mul, ih]
      congr 1
      change mPush.toAlgHom (inl.toAlgHom tx) =
        (tensorHom (DGAHom.id poly1DGA) inc).toAlgHom tx
      have hinx : inl.toAlgHom tx = FreeAlgebra.ι ℚ 0 := by
        change (TensorProduct.lift inlL) (Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)) = FreeAlgebra.ι ℚ 0
        rw [TensorProduct.lift.tmul]; simp [inlL]
      have hmx : mPush.toAlgHom (FreeAlgebra.ι ℚ 0) =
          (⟨Polynomial.X ⊗ₜ[ℚ] (1 : Polynomial ℚ)⟩ : (tensor poly1DGA poly1DGA).R) := by
        simp only [mPush, FreeAlgebra.lift_ι_apply]; rfl
      have hrx : (tensorHom (DGAHom.id poly1DGA) inc).toAlgHom tx =
          (⟨Polynomial.X ⊗ₜ[ℚ] (1 : Polynomial ℚ)⟩ : (tensor poly1DGA poly1DGA).R) := by
        apply congrArg GradedTensor.mk
        change TensorProduct.map (DGAHom.id poly1DGA).toAlgHom.toLinearMap inc.toAlgHom.toLinearMap
          (Polynomial.X ⊗ₜ[ℚ] (1 : ℚ)) = Polynomial.X ⊗ₜ[ℚ] (1 : Polynomial ℚ)
        simp [TensorProduct.map_tmul, DGAHom.id]
      rw [hinx, hmx, hrx]

lemma mPush_inr : DGAHom.comp mPush inr = tensorHom inc (DGAHom.id poly1DGA) := by
  apply dgaHom_ext
  apply tensor_algHom_ext
  intro c g
  let t1 : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] g⟩
  let tg : (tensor baseDGA poly1DGA).R := ⟨c ⊗ₜ[ℚ] g⟩
  have hcg : tg = c • t1 := by
    apply congrArg GradedTensor.mk
    calc c ⊗ₜ[ℚ] g = (c • (1 : ℚ)) ⊗ₜ[ℚ] g := by simp
      _ = c • ((1 : ℚ) ⊗ₜ[ℚ] g) := TensorProduct.smul_tmul' c 1 g
  change (mPush.toAlgHom.comp inr.toAlgHom) tg =
    (tensorHom inc (DGAHom.id poly1DGA)).toAlgHom tg
  rw [hcg, map_smul, map_smul]
  congr 1
  clear hcg tg
  change (mPush.toAlgHom.comp inr.toAlgHom) ⟨(1 : ℚ) ⊗ₜ[ℚ] g⟩ =
    (tensorHom inc (DGAHom.id poly1DGA)).toAlgHom ⟨(1 : ℚ) ⊗ₜ[ℚ] g⟩
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    let t₁ : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] p₁⟩
    let t₂ : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] p₂⟩
    have hp : (⟨(1 : ℚ) ⊗ₜ[ℚ] (p₁ + p₂)⟩ : (tensor baseDGA poly1DGA).R) = t₁ + t₂ := by
      apply congrArg GradedTensor.mk; rw [TensorProduct.tmul_add]
    rw [hp, map_add, map_add]
    exact congrArg₂ (· + ·) hp₁ hp₂
  | monomial deg a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    induction deg with
    | zero =>
      simp only [pow_zero, mul_one, Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
      let o : (tensor baseDGA poly1DGA).R := 1
      have hsm : (⟨(1 : ℚ) ⊗ₜ[ℚ] (a • (1 : Polynomial ℚ))⟩ : (tensor baseDGA poly1DGA).R) =
          a • o := by
        rw [show a • o = (⟨a • ((1 : ℚ) ⊗ₜ[ℚ] (1 : Polynomial ℚ))⟩ : (tensor baseDGA poly1DGA).R) from rfl,
          TensorProduct.tmul_smul]
      rw [hsm, map_smul, map_smul]
      congr 1
      change (mPush.toAlgHom.comp inr.toAlgHom) 1 =
        (tensorHom inc (DGAHom.id poly1DGA)).toAlgHom 1
      rw [map_one, map_one]
    | succ deg ih =>
      let ta : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] (Polynomial.C a * Polynomial.X ^ deg)⟩
      let tx : (tensor baseDGA poly1DGA).R := ⟨(1 : ℚ) ⊗ₜ[ℚ] Polynomial.X⟩
      have hmul : (⟨(1 : ℚ) ⊗ₜ[ℚ] (Polynomial.C a * Polynomial.X ^ (deg + 1))⟩ :
          (tensor baseDGA poly1DGA).R) = ta * tx := by
        rw [show ta * tx = ⟨((1 : ℚ) * 1) ⊗ₜ[ℚ] ((Polynomial.C a * Polynomial.X ^ deg) * Polynomial.X)⟩ from
          tmul_mul_tmul_deg0 baseDGA poly1DGA base_deg0 poly1_deg0 _ _ _ _,
          mul_one, pow_succ, mul_assoc]
      rw [hmul, map_mul, map_mul, ih]
      congr 1
      change mPush.toAlgHom (inr.toAlgHom tx) =
        (tensorHom inc (DGAHom.id poly1DGA)).toAlgHom tx
      have hinx : inr.toAlgHom tx = FreeAlgebra.ι ℚ 1 := by
        change (TensorProduct.lift inrL) ((1 : ℚ) ⊗ₜ[ℚ] Polynomial.X) = FreeAlgebra.ι ℚ 1
        rw [TensorProduct.lift.tmul]; simp [inrL]
      have hmx : mPush.toAlgHom (FreeAlgebra.ι ℚ 1) =
          (⟨(1 : Polynomial ℚ) ⊗ₜ[ℚ] Polynomial.X⟩ : (tensor poly1DGA poly1DGA).R) := by
        simp only [mPush, FreeAlgebra.lift_ι_apply]; rfl
      have hrx : (tensorHom inc (DGAHom.id poly1DGA)).toAlgHom tx =
          (⟨(1 : Polynomial ℚ) ⊗ₜ[ℚ] Polynomial.X⟩ : (tensor poly1DGA poly1DGA).R) := by
        apply congrArg GradedTensor.mk
        change TensorProduct.map inc.toAlgHom.toLinearMap (DGAHom.id poly1DGA).toAlgHom.toLinearMap
          ((1 : ℚ) ⊗ₜ[ℚ] Polynomial.X) = (1 : Polynomial ℚ) ⊗ₜ[ℚ] Polynomial.X
        simp [TensorProduct.map_tmul, DGAHom.id]
      rw [hinx, hmx, hrx]

/-! ## Counterexample target DGA: free graded algebra on u, v (deg 0) and t_u, t_v (deg 1) -/

abbrev RexM := MonoidAlgebra ℚ (FreeMonoid (Fin 4))

def rexF (x : RexM) : FreeMonoid (Fin 4) →₀ ℚ :=
  match x with | ⟨f⟩ => f

lemma rexF_add (x y : RexM) : rexF (x + y) = rexF x + rexF y := rfl
lemma rexF_smul (c : ℚ) (x : RexM) : rexF (c • x) = c • rexF x := rfl
lemma rexF_single (w : FreeMonoid (Fin 4)) (c : ℚ) :
    rexF (MonoidAlgebra.single w c) = Finsupp.single w c := rfl

lemma rex_induction {P : RexM → Prop} (h0 : P 0)
    (hadd : ∀ (w : FreeMonoid (Fin 4)) (c : ℚ) (x : RexM), P x → P (MonoidAlgebra.single w c + x))
    (x : RexM) : P x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction with
  | zero => exact h0
  | single_add w c f _ _ hf => exact hadd w c ⟨f⟩ hf

def genDeg (i : Fin 4) : ℕ := if i.1 < 2 then 0 else 1

def listDeg (xs : List (Fin 4)) : ℕ :=
  (xs.filter (fun i : Fin 4 => decide (2 ≤ i.1))).length

lemma listDeg_nil : listDeg [] = 0 := rfl

lemma listDeg_cons (i : Fin 4) (xs : List (Fin 4)) :
    listDeg (i :: xs) = genDeg i + listDeg xs := by
  fin_cases i <;> simp [listDeg, genDeg] <;> omega

lemma listDeg_append (xs ys : List (Fin 4)) :
    listDeg (xs ++ ys) = listDeg xs + listDeg ys := by
  simp [listDeg, List.filter_append, List.length_append]

def wdeg (w : FreeMonoid (Fin 4)) : ℕ := listDeg w.toList

lemma wdeg_one : wdeg 1 = 0 := by
  simp [wdeg, listDeg_nil]

lemma wdeg_mul (w₁ w₂ : FreeMonoid (Fin 4)) : wdeg (w₁ * w₂) = wdeg w₁ + wdeg w₂ := by
  simp [wdeg, FreeMonoid.toList_mul, listDeg_append]

noncomputable def dGen (i : Fin 4) : RexM :=
  if h : 2 ≤ i.1 then MonoidAlgebra.single (FreeMonoid.of ⟨i.1 - 2, by omega⟩) 1 else 0

noncomputable def dList : List (Fin 4) → RexM
  | [] => 0
  | i :: xs =>
    dGen i * MonoidAlgebra.single (FreeMonoid.ofList xs) 1 +
      ((-1 : ℚ) ^ genDeg i) • (MonoidAlgebra.single (FreeMonoid.of i) 1 * dList xs)

lemma dList_append (xs ys : List (Fin 4)) :
    dList (xs ++ ys) =
      dList xs * MonoidAlgebra.single (FreeMonoid.ofList ys) 1 +
        ((-1 : ℚ) ^ listDeg xs) • (MonoidAlgebra.single (FreeMonoid.ofList xs) 1 * dList ys) := by
  induction xs with
  | nil =>
    have h1 : MonoidAlgebra.single (1 : FreeMonoid (Fin 4)) (1 : ℚ) = 1 := rfl
    simp [dList, listDeg_nil, h1]
  | cons i xs ih =>
    simp only [List.cons_append, dList, ih, listDeg_cons, pow_add]
    have hof : FreeMonoid.ofList (xs ++ ys) = FreeMonoid.ofList xs * FreeMonoid.ofList ys := rfl
    have hcons : FreeMonoid.ofList (i :: xs) = FreeMonoid.of i * FreeMonoid.ofList xs := rfl
    have hmul : MonoidAlgebra.single (FreeMonoid.ofList (xs ++ ys)) (1 : ℚ) =
        MonoidAlgebra.single (FreeMonoid.ofList xs) 1 * MonoidAlgebra.single (FreeMonoid.ofList ys) 1 := by
      rw [hof, MonoidAlgebra.single_mul_single, one_mul]
    have hmul2 : MonoidAlgebra.single (FreeMonoid.ofList (i :: xs)) (1 : ℚ) =
        MonoidAlgebra.single (FreeMonoid.of i) 1 * MonoidAlgebra.single (FreeMonoid.ofList xs) 1 := by
      rw [hcons, MonoidAlgebra.single_mul_single, one_mul]
    rw [hmul, hmul2]
    simp only [mul_add, add_mul, mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_add, smul_smul]
    abel

noncomputable def rexProj (n : ℕ) : RexM →ₗ[ℚ] RexM where
  toFun x := (rexF x).sum fun w c => if wdeg w = n then MonoidAlgebra.single w c else 0
  map_add' x y := by
    classical
    rw [rexF_add, Finsupp.sum_add_index]
    · intro w _; split_ifs <;> simp
    · intro w _ c₁ c₂
      split_ifs
      · rw [MonoidAlgebra.single_add]
      · simp
  map_smul' r x := by
    rw [rexF_smul, Finsupp.sum_smul_index', Finsupp.smul_sum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only
      split_ifs
      · rw [MonoidAlgebra.smul_single]; rfl
      · simp
    · intro w; split_ifs <;> simp

lemma rexProj_single (n : ℕ) (w : FreeMonoid (Fin 4)) (c : ℚ) :
    rexProj n (MonoidAlgebra.single w c) =
      if wdeg w = n then MonoidAlgebra.single w c else 0 := by
  change (rexF (MonoidAlgebra.single w c)).sum
      (fun w c => if wdeg w = n then MonoidAlgebra.single w c else 0) = _
  rw [rexF_single, Finsupp.sum_single_index]
  split_ifs <;> simp

noncomputable def rexD : RexM →ₗ[ℚ] RexM where
  toFun x := (rexF x).sum fun w c => c • dList w.toList
  map_add' x y := by
    classical
    rw [rexF_add, Finsupp.sum_add_index]
    · intro w _; simp
    · intro w _ c₁ c₂; rw [add_smul]
  map_smul' r x := by
    rw [rexF_smul, Finsupp.sum_smul_index', Finsupp.smul_sum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only
      rw [smul_eq_mul, mul_smul]; rfl
    · intro w; simp

lemma rexD_single (w : FreeMonoid (Fin 4)) (c : ℚ) :
    rexD (MonoidAlgebra.single w c) = c • dList w.toList := by
  change (rexF (MonoidAlgebra.single w c)).sum (fun w c => c • dList w.toList) = _
  rw [rexF_single, Finsupp.sum_single_index]
  simp

lemma rexD_mul_single_left (xs : List (Fin 4)) (y : RexM) :
    rexD (MonoidAlgebra.single (FreeMonoid.ofList xs) 1 * y) =
      dList xs * y + ((-1 : ℚ) ^ listDeg xs) • (MonoidAlgebra.single (FreeMonoid.ofList xs) 1 * rexD y) := by
  induction y using rex_induction with
  | h0 => simp
  | hadd w c y hy =>
    simp only [mul_add, map_add, smul_add, hy]
    rw [MonoidAlgebra.single_mul_single, one_mul, rexD_single, rexD_single, FreeMonoid.toList_mul,
      FreeMonoid.toList_ofList, dList_append, FreeMonoid.ofList_toList]
    rw [show MonoidAlgebra.single w c = c • MonoidAlgebra.single w 1 by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]]
    simp only [Algebra.mul_smul_comm, smul_add, smul_smul, mul_comm c ((-1 : ℚ) ^ listDeg xs)]
    abel

lemma dList_proj_zero (xs : List (Fin 4)) (h0 : listDeg xs = 0) : dList xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [listDeg_cons] at h0
    have hi : genDeg i = 0 := by omega
    have hxs : listDeg xs = 0 := by omega
    have hdi : dGen i = 0 := by
      fin_cases i <;> simp [genDeg, dGen] at hi ⊢
    simp [dList, hdi, ih hxs]

lemma rexProj_mul_gen (n : ℕ) (i : Fin 4) (z : RexM) :
    rexProj n (MonoidAlgebra.single (FreeMonoid.of i) 1 * z) =
      if i.1 < 2 then MonoidAlgebra.single (FreeMonoid.of i) 1 * rexProj n z
      else if n = 0 then 0 else MonoidAlgebra.single (FreeMonoid.of i) 1 * rexProj (n - 1) z := by
  induction z using rex_induction with
  | h0 => simp
  | hadd w c z hz =>
    rw [mul_add, map_add, hz, MonoidAlgebra.single_mul_single, one_mul, rexProj_single]
    have hw : wdeg (FreeMonoid.of i * w) = genDeg i + wdeg w := by
      rw [wdeg_mul]; simp [wdeg, listDeg_cons, listDeg_nil]
    rw [hw]
    by_cases hi : i.1 < 2
    · have hg : genDeg i = 0 := by simp [genDeg, hi]
      rw [if_pos hi, if_pos hi, map_add, rexProj_single, mul_add, hg, zero_add]
      congr 1
      split_ifs
      · rw [MonoidAlgebra.single_mul_single, one_mul]
      · simp
    · have hg : genDeg i = 1 := by simp [genDeg, hi]
      rw [if_neg hi, if_neg hi, hg]
      rcases n with _ | n'
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, map_add, rexProj_single, mul_add]
        simp_rw [show (1 + wdeg w = n' + 1) ↔ (wdeg w = n') from by omega]
        congr 1
        split_ifs
        · rw [MonoidAlgebra.single_mul_single, one_mul]
        · simp

lemma rexProj_dList (n : ℕ) (xs : List (Fin 4)) :
    rexProj n (dList xs) = if listDeg xs = n + 1 then dList xs else 0 := by
  induction xs generalizing n with
  | nil => simp [dList, listDeg_nil]
  | cons i xs ih =>
    simp only [dList, map_add, map_smul, listDeg_cons]
    by_cases hi : i.1 < 2
    · have hd : dGen i = 0 := by simp [dGen, Nat.not_le.mpr hi]
      have hg : genDeg i = 0 := by simp [genDeg, hi]
      rw [hd, hg, zero_mul, map_zero, zero_add, zero_add, pow_zero, one_smul]
      rw [rexProj_mul_gen, if_pos hi, ih n]
      split_ifs <;> simp
    · have hge : 2 ≤ i.1 := Nat.not_lt.mp hi
      have hd : dGen i = MonoidAlgebra.single (FreeMonoid.of ⟨i.1 - 2, by omega⟩) 1 := by
        simp [dGen, hge]
      have hg : genDeg i = 1 := by simp [genDeg, hi]
      rw [hd, hg, MonoidAlgebra.single_mul_single, one_mul, rexProj_single]
      have hw1 : wdeg (FreeMonoid.of ⟨i.1 - 2, by omega⟩ * FreeMonoid.ofList xs) = listDeg xs := by
        rw [wdeg_mul]; simp [wdeg, listDeg, show ¬ 2 ≤ i.1 - 2 by omega]
      rw [hw1, rexProj_mul_gen, if_neg hi]
      rcases n with _ | n'
      · rw [if_pos rfl, smul_zero, add_zero]
        by_cases h0 : listDeg xs = 0
        · have h0' : 1 + listDeg xs = 0 + 1 := by omega
          simp [h0, h0', dList_proj_zero xs h0]
        · have h0' : 1 + listDeg xs ≠ 0 + 1 := by omega
          simp [h0, h0']
      · rw [if_neg (Nat.succ_ne_zero n'), Nat.add_sub_cancel, ih n']
        have heq : (listDeg xs = n' + 1) ↔ (1 + listDeg xs = (n' + 1) + 1) := by omega
        simp only [heq]
        split_ifs <;> simp

lemma rexD_dList (xs : List (Fin 4)) : rexD (dList xs) = 0 := by
  induction xs with
  | nil => simp [dList]
  | cons i xs ih =>
    simp only [dList]
    by_cases hi : i.1 < 2
    · have hd : dGen i = 0 := by simp [dGen, Nat.not_le.mpr hi]
      have hg : genDeg i = 0 := by simp [genDeg, hi]
      rw [hd, hg, zero_mul, zero_add, pow_zero, one_smul]
      rw [show MonoidAlgebra.single (FreeMonoid.of i) (1 : ℚ) =
        MonoidAlgebra.single (FreeMonoid.ofList [i]) 1 from rfl]
      rw [rexD_mul_single_left [i], ih]
      simp [dList, hd]
    · have hge : 2 ≤ i.1 := Nat.not_lt.mp hi
      let i' : Fin 4 := ⟨i.1 - 2, by omega⟩
      have hd : dGen i = MonoidAlgebra.single (FreeMonoid.ofList [i']) 1 := by
        simp [dGen, hge, i']
      have hg : genDeg i = 1 := by simp [genDeg, hi]
      rw [hd, hg, pow_one, neg_smul, one_smul, map_add, map_neg]
      rw [show MonoidAlgebra.single (FreeMonoid.of i) (1 : ℚ) =
        MonoidAlgebra.single (FreeMonoid.ofList [i]) 1 from rfl]
      rw [rexD_mul_single_left [i'], rexD_mul_single_left [i], ih]
      have hlist1 : listDeg [i'] = 0 := by simp [listDeg, i', show ¬ 2 ≤ i.1 - 2 by omega]
      have hlist2 : listDeg [i] = 1 := by simp [listDeg, hge]
      have hd1 : dList [i'] = 0 := dList_proj_zero [i'] hlist1
      have hd2 : dList [i] = MonoidAlgebra.single (FreeMonoid.ofList [i']) 1 := by
        simp [dList, hd]
      have hr : rexD (MonoidAlgebra.single (FreeMonoid.ofList xs) 1) = dList xs := by
        rw [rexD_single, one_smul]; rfl
      rw [hlist1, hlist2, hd1, hd2, hr]
      simp

noncomputable abbrev rex : DGA ℚ where
  R := RexM
  instRing := inferInstance
  instAlg := inferInstance
  proj := rexProj
  proj_idem m n x := by
    induction x using rex_induction with
    | h0 => simp
    | hadd w c x hx =>
      rw [map_add, map_add, hx, rexProj_single]
      by_cases hn : wdeg w = n <;> by_cases hm : m = n
      · subst hm; simp [hn, rexProj_single]
      · rw [if_pos hn, rexProj_single, if_neg (fun h => hm (hn ▸ h).symm), zero_add,
          if_neg hm, if_neg hm]
      · subst hm; simp [hn]
      · simp [hn, hm]
  degBound x := (rexF x).support.sup wdeg + 1
  proj_eq_zero_of_le x n hn := by
    change (rexF x).sum (fun w c => if wdeg w = n then MonoidAlgebra.single w c else 0) = 0
    refine Finset.sum_eq_zero fun w hw => ?_
    have hlt : wdeg w < (rexF x).support.sup wdeg + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup hw)
    have hne : wdeg w ≠ n := by omega
    simp [hne]
  sum_proj x := by
    classical
    rcases x with ⟨f⟩
    have hge : ∀ (y : FreeMonoid (Fin 4) →₀ ℚ) (N : ℕ), y.support.sup wdeg + 1 ≤ N →
        ∑ n ∈ Finset.range N, rexProj n ⟨y⟩ = ⟨y⟩ := by
      intro y N hN
      induction y using Finsupp.induction generalizing N with
      | zero => simp
      | single_add w c y hw hc hy =>
        have hmem : w ∈ (Finsupp.single w c + y).support := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.notMem_support_iff.mp hw, add_zero]
          exact hc
        have hlt : wdeg w < N := by
          have := Finset.le_sup (f := wdeg) hmem
          omega
        have hy_bound : y.support.sup wdeg + 1 ≤ N := by
          refine Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Finset.sup_le fun u hu => ?_) hN)
          have hne_u : u ≠ w := fun h => hw (h ▸ hu)
          have hu' : u ∈ (Finsupp.single w c + y).support := by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
              if_neg hne_u.symm, zero_add]
            exact Finsupp.mem_support_iff.mp hu
          exact Finset.le_sup (f := wdeg) hu'
        have hadd : (⟨Finsupp.single w c + y⟩ : RexM) = MonoidAlgebra.single w c + ⟨y⟩ := rfl
        rw [hadd]
        simp only [map_add, Finset.sum_add_distrib, hy N hy_bound, rexProj_single]
        congr 1
        rw [Finset.sum_eq_single (wdeg w)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hmem0; exact absurd (Finset.mem_range.mpr hlt) hmem0
    exact hge f _ (le_refl _)
  proj_one n := by
    rw [show (1 : RexM) = MonoidAlgebra.single 1 1 from rfl, rexProj_single, wdeg_one]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, Ne.symm hn]
  proj_mul m n r a b := by
    induction a using rex_induction with
    | h0 => simp
    | hadd w₁ c₁ a ha =>
      simp only [map_add, add_mul]
      rw [ha]
      clear ha
      induction b using rex_induction with
      | h0 => simp
      | hadd w₂ c₂ b hb =>
        have heq : rexProj r (rexProj m (MonoidAlgebra.single w₁ c₁) * rexProj n (MonoidAlgebra.single w₂ c₂)) =
            if r = m + n then rexProj m (MonoidAlgebra.single w₁ c₁) * rexProj n (MonoidAlgebra.single w₂ c₂) else 0 := by
          rw [rexProj_single, rexProj_single]
          by_cases hm : wdeg w₁ = m <;> by_cases hn : wdeg w₂ = n
          · rw [if_pos hm, if_pos hn, MonoidAlgebra.single_mul_single, rexProj_single, wdeg_mul, hm, hn]
            by_cases hr : r = m + n <;> simp [hr, eq_comm]
          · rw [if_neg hn, mul_zero, map_zero]; split_ifs <;> rfl
          · rw [if_neg hm, zero_mul, map_zero]; split_ifs <;> rfl
          · rw [if_neg hm, zero_mul, map_zero]; split_ifs <;> rfl
        simp only [map_add, mul_add]
        by_cases hr : r = m + n
        · simp only [hr, ↓reduceIte] at hb heq ⊢
          have hb' : rexProj (m + n) (rexProj m (MonoidAlgebra.single w₁ c₁) * rexProj n b) =
              rexProj m (MonoidAlgebra.single w₁ c₁) * rexProj n b := add_right_cancel hb
          rw [heq, hb']
        · simp only [hr, ↓reduceIte] at hb heq ⊢
          have hb' : rexProj r (rexProj m (MonoidAlgebra.single w₁ c₁) * rexProj n b) = 0 := by
            simpa using hb
          rw [heq, hb', add_zero, add_zero]
  d := rexD
  d_proj_zero a := by
    induction a using rex_induction with
    | h0 => simp
    | hadd w c a ha =>
      rw [map_add, map_add, ha, add_zero, rexProj_single]
      split_ifs with hw
      · rw [rexD_single, dList_proj_zero _ hw, smul_zero]
      · simp
  d_proj_succ n r a := by
    induction a using rex_induction with
    | h0 => simp
    | hadd w c a ha =>
      rw [map_add, map_add, map_add, ha]
      split_ifs with hrn
      · subst hrn
        rw [rexProj_single]
        split_ifs with hw
        · rw [rexD_single, map_smul, rexProj_dList, show listDeg w.toList = r + 1 from hw, if_pos rfl]
        · simp
      · rw [rexProj_single]
        split_ifs with hw
        · rw [rexD_single, map_smul, rexProj_dList, show listDeg w.toList = n + 1 from hw,
            if_neg (fun h => hrn (by omega)), smul_zero, add_zero]
        · simp
  d_d x := by
    induction x using rex_induction with
    | h0 => simp
    | hadd w c x hx =>
      rw [map_add, map_add, hx, add_zero, rexD_single, map_smul, rexD_dList, smul_zero]
  d_mul m n a b := by
    induction a using rex_induction with
    | h0 => simp
    | hadd w₁ c₁ a ha =>
      simp only [map_add, add_mul, smul_add]
      rw [ha]
      clear ha
      induction b using rex_induction with
      | h0 => simp
      | hadd w₂ c₂ b hb =>
        have heq : rexD (rexProj m (MonoidAlgebra.single w₁ c₁) * rexProj n (MonoidAlgebra.single w₂ c₂)) =
            rexD (rexProj m (MonoidAlgebra.single w₁ c₁)) * rexProj n (MonoidAlgebra.single w₂ c₂) +
              (-1 : ℚ) ^ m • (rexProj m (MonoidAlgebra.single w₁ c₁) * rexD (rexProj n (MonoidAlgebra.single w₂ c₂))) := by
          rw [rexProj_single, rexProj_single]
          by_cases hm : wdeg w₁ = m <;> by_cases hn : wdeg w₂ = n
          · rw [if_pos hm, if_pos hn]
            rw [show MonoidAlgebra.single w₁ c₁ = c₁ • MonoidAlgebra.single (FreeMonoid.ofList w₁.toList) 1 by
              simp [MonoidAlgebra.smul_single]]
            rw [Algebra.smul_mul_assoc, map_smul, map_smul, Algebra.smul_mul_assoc,
              Algebra.smul_mul_assoc, smul_comm ((-1 : ℚ) ^ m) c₁, ← smul_add]
            congr 1
            rw [rexD_mul_single_left, show listDeg w₁.toList = m from hm, FreeMonoid.ofList_toList]
            congr 1
            rw [rexD_single, one_smul]
          · simp only [hm, hn, ↓reduceIte, mul_zero, map_zero, smul_zero, add_zero]
          · simp only [hm, ↓reduceIte, zero_mul, map_zero, smul_zero, zero_add]
          · simp only [hm, ↓reduceIte, zero_mul, map_zero, smul_zero, zero_add]
        simp only [map_add, mul_add, smul_add]
        have hb' : rexD (rexProj m (MonoidAlgebra.single w₁ c₁) * rexProj n b) =
            rexD (rexProj m (MonoidAlgebra.single w₁ c₁)) * rexProj n b +
              (-1 : ℚ) ^ m • (rexProj m (MonoidAlgebra.single w₁ c₁) * rexD (rexProj n b)) := by
          apply add_right_cancel (b := rexD (rexProj m a) * rexProj n b +
            (-1 : ℚ) ^ m • (rexProj m a * rexD (rexProj n b)))
          calc rexD (rexProj m (MonoidAlgebra.single w₁ c₁) * rexProj n b) +
                (rexD (rexProj m a) * rexProj n b +
                  (-1 : ℚ) ^ m • (rexProj m a * rexD (rexProj n b)))
              = rexD (rexProj m (MonoidAlgebra.single w₁ c₁)) * rexProj n b +
                  rexD (rexProj m a) * rexProj n b +
                ((-1 : ℚ) ^ m • (rexProj m (MonoidAlgebra.single w₁ c₁) * rexD (rexProj n b)) +
                  (-1 : ℚ) ^ m • (rexProj m a * rexD (rexProj n b))) := hb
            _ = rexD (rexProj m (MonoidAlgebra.single w₁ c₁)) * rexProj n b +
                  (-1 : ℚ) ^ m • (rexProj m (MonoidAlgebra.single w₁ c₁) * rexD (rexProj n b)) +
                (rexD (rexProj m a) * rexProj n b +
                  (-1 : ℚ) ^ m • (rexProj m a * rexD (rexProj n b))) := by abel
        rw [heq, hb']
        abel

/-! ## Contracting homotopy on rex and acyclic fibration pEx -/

noncomputable def hList : List (Fin 4) → RexM
  | [] => 0
  | i :: xs =>
    if h : i.1 < 2 then MonoidAlgebra.single (FreeMonoid.ofList (⟨i.1 + 2, by omega⟩ :: xs)) 1 else 0

noncomputable def hRex : RexM →ₗ[ℚ] RexM where
  toFun x := (rexF x).sum fun w c => c • hList w.toList
  map_add' x y := by
    classical
    rw [rexF_add, Finsupp.sum_add_index]
    · intro w _; simp
    · intro w _ c₁ c₂; rw [add_smul]
  map_smul' r x := by
    rw [rexF_smul, Finsupp.sum_smul_index', Finsupp.smul_sum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only
      rw [smul_eq_mul, mul_smul]; rfl
    · intro w; simp

lemma hRex_single (w : FreeMonoid (Fin 4)) (c : ℚ) :
    hRex (MonoidAlgebra.single w c) = c • hList w.toList := by
  change (rexF (MonoidAlgebra.single w c)).sum (fun w c => c • hList w.toList) = _
  rw [rexF_single, Finsupp.sum_single_index]
  simp

lemma hRex_mul_single (i : Fin 4) (y : RexM) :
    hRex (MonoidAlgebra.single (FreeMonoid.of i) 1 * y) =
      if h : i.1 < 2 then MonoidAlgebra.single (FreeMonoid.of ⟨i.1 + 2, by omega⟩) 1 * y else 0 := by
  induction y using rex_induction with
  | h0 => simp
  | hadd w c y hy =>
    rw [mul_add, map_add, hy]
    rw [MonoidAlgebra.single_mul_single, one_mul, hRex_single]
    have hto : (FreeMonoid.of i * w).toList = i :: w.toList := by
      simp [FreeMonoid.toList_mul]
    rw [hto, hList]
    split_ifs with hi
    · rw [mul_add]
      congr 1
      rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rfl
    · simp

lemma rexD_hList_add (xs : List (Fin 4)) (hne : xs ≠ []) :
    rexD (hList xs) + hRex (dList xs) = MonoidAlgebra.single (FreeMonoid.ofList xs) 1 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons i ws =>
    by_cases hi : i.1 < 2
    · have hd : dGen i = 0 := by simp [dGen, Nat.not_le.mpr hi]
      have hg : genDeg i = 0 := by simp [genDeg, hi]
      let i' : Fin 4 := ⟨i.1 + 2, by omega⟩
      have hgi' : genDeg i' = 1 := by simp [genDeg, i']
      have hdi' : dGen i' = MonoidAlgebra.single (FreeMonoid.of i) 1 := by
        simp [dGen, i', show 2 ≤ i.1 + 2 by omega]
      rw [hList, dif_pos hi, rexD_single, one_smul, FreeMonoid.toList_ofList, dList, hdi', hgi',
        pow_one, neg_smul, one_smul]
      rw [dList, hd, hg, zero_mul, zero_add, pow_zero, one_smul, hRex_mul_single, dif_pos hi]
      have hof : FreeMonoid.ofList (i :: ws) = FreeMonoid.of i * FreeMonoid.ofList ws := rfl
      rw [hof, MonoidAlgebra.single_mul_single, one_mul]
      abel
    · have hge : 2 ≤ i.1 := Nat.not_lt.mp hi
      let i' : Fin 4 := ⟨i.1 - 2, by omega⟩
      have hi' : i'.1 < 2 := by simp [i']; omega
      have hd : dGen i = MonoidAlgebra.single (FreeMonoid.of i') 1 := by simp [dGen, hge, i']
      have hg : genDeg i = 1 := by simp [genDeg, hi]
      rw [hList, dif_neg hi, map_zero, zero_add, dList, hd, hg, pow_one, neg_smul, one_smul,
        map_add, map_neg, MonoidAlgebra.single_mul_single, one_mul, hRex_single, one_smul,
        hRex_mul_single, dif_neg hi, neg_zero, add_zero]
      have hto : (FreeMonoid.of i' * FreeMonoid.ofList ws).toList = i' :: ws := by
        simp [FreeMonoid.toList_mul]
      rw [hto, hList, dif_pos hi']
      have heq : (⟨i'.1 + 2, by omega⟩ : Fin 4) = i := by ext; simp [i']; omega
      rw [heq]

lemma rexProj_hList (n : ℕ) (xs : List (Fin 4)) (hdeg : listDeg xs = n) :
    rexProj (n + 1) (hList xs) = hList xs := by
  cases xs with
  | nil => simp [hList]
  | cons i ws =>
    rw [hList]
    split_ifs with hi
    · rw [rexProj_single]
      have hw : wdeg (FreeMonoid.ofList (⟨i.1 + 2, by omega⟩ :: ws)) = n + 1 := by
        rw [wdeg, FreeMonoid.toList_ofList, listDeg_cons]
        rw [listDeg_cons] at hdeg
        have h0 : genDeg i = 0 := by simp [genDeg, hi]
        have h1 : genDeg ⟨i.1 + 2, by omega⟩ = 1 := by simp [genDeg]
        omega
      rw [if_pos hw]
    · simp

noncomputable def pExAlg : RexM →ₐ[ℚ] ℚ where
  toFun x := (rexF x) 1
  map_one' := by
    change (rexF (MonoidAlgebra.single 1 1)) 1 = 1
    rw [rexF_single, Finsupp.single_eq_same]
  map_mul' x y := by
    induction x using rex_induction with
    | h0 => rw [zero_mul]; simp [rexF]
    | hadd w₁ c₁ x hx =>
      rw [add_mul, rexF_add, rexF_add, Finsupp.add_apply, Finsupp.add_apply, hx, add_mul]
      congr 1
      clear hx
      induction y using rex_induction with
      | h0 => rw [mul_zero]; simp [rexF]
      | hadd w₂ c₂ y hy =>
        rw [mul_add, rexF_add, rexF_add, Finsupp.add_apply, Finsupp.add_apply, hy]
        simp only [mul_add]
        congr 1
        rw [MonoidAlgebra.single_mul_single, rexF_single, rexF_single, rexF_single]
        by_cases h1 : w₁ = 1 <;> by_cases h2 : w₂ = 1
        · subst h1; subst h2; simp
        · subst h1; simp [Ne.symm h2]
        · subst h2; simp [Ne.symm h1]
        · have h12 : w₁ * w₂ ≠ 1 := by
            intro hmul
            have hl := congrArg (List.length ∘ FreeMonoid.toList) hmul
            simp only [Function.comp_apply, FreeMonoid.toList_mul, List.length_append,
              FreeMonoid.toList_one, List.length_nil] at hl
            have hne1 : w₁.toList ≠ [] := fun h => h1 (by rw [← FreeMonoid.ofList_toList w₁, h]; rfl)
            have hlen1 : 0 < w₁.toList.length := List.length_pos_of_ne_nil hne1
            omega
          simp [Ne.symm h1, Ne.symm h2, Ne.symm h12]
  map_zero' := by simp [rexF]
  map_add' x y := by simp [rexF_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_self, RingHom.id_apply]
    change (rexF (c • (1 : RexM))) 1 = c
    rw [rexF_smul, Finsupp.smul_apply, show (1 : RexM) = MonoidAlgebra.single 1 1 from rfl,
      rexF_single, Finsupp.single_eq_same, smul_eq_mul, mul_one]

lemma pExAlg_single (w : FreeMonoid (Fin 4)) (c : ℚ) :
    pExAlg (MonoidAlgebra.single w c) = by classical exact if w = 1 then c else 0 := by
  classical
  change (rexF (MonoidAlgebra.single w c)) 1 = _
  rw [rexF_single]
  split_ifs with hw
  · subst hw; simp
  · exact Finsupp.single_eq_of_ne (Ne.symm hw)

noncomputable def pEx : DGAHom rex baseDGA where
  toAlgHom := pExAlg
  proj_map n x := by
    induction x using rex_induction with
    | h0 => simp
    | hadd w c x hx =>
      change pExAlg (rexProj n (MonoidAlgebra.single w c + x)) =
        (if n = 0 then LinearMap.id else (0 : ℚ →ₗ[ℚ] ℚ)) (pExAlg (MonoidAlgebra.single w c + x))
      rw [map_add, map_add, map_add, map_add]
      have hx' : pExAlg (rexProj n x) = (if n = 0 then LinearMap.id else (0 : ℚ →ₗ[ℚ] ℚ)) (pExAlg x) := hx
      rw [hx']
      congr 1
      rw [rexProj_single, pExAlg_single]
      by_cases hw1 : w = 1
      · subst hw1
        rw [if_pos rfl, wdeg_one]
        by_cases hn : n = 0
        · subst hn; simp [pExAlg_single]
        · rw [if_neg (Ne.symm hn), if_neg hn, map_zero, LinearMap.zero_apply]
      · rw [if_neg hw1]
        split_ifs with hwn hn0 <;> simp [pExAlg_single, hw1]
  d_map x := by
    change pExAlg (rexD x) = 0
    induction x using rex_induction with
    | h0 => simp
    | hadd w c x hx =>
      rw [map_add, map_add, hx, add_zero, rexD_single, map_smul]
      suffices h : pExAlg (dList w.toList) = 0 by simp [h]
      clear hx
      cases hw : w.toList with
      | nil => simp [dList]
      | cons i ws =>
        by_cases hi : i.1 < 2
        · have hg : dGen i = 0 := by simp [dGen, Nat.not_le.mpr hi]
          have hgg : genDeg i = 0 := by simp [genDeg, hi]
          rw [dList, hg, hgg, zero_mul, zero_add, pow_zero, one_smul, map_mul,
            pExAlg_single, if_neg (FreeMonoid.of_ne_one i), zero_mul]
        · have hge : 2 ≤ i.1 := Nat.not_lt.mp hi
          have hg : dGen i = MonoidAlgebra.single (FreeMonoid.of ⟨i.1 - 2, by omega⟩) 1 := by
            simp [dGen, hge]
          have hgg : genDeg i = 1 := by simp [genDeg, hi]
          rw [dList, hg, hgg, pow_one, neg_smul, one_smul, map_add, map_neg, map_mul, map_mul]
          simp only [pExAlg_single, FreeMonoid.of_ne_one, ↓reduceIte, zero_mul, neg_zero, add_zero]

lemma pEx_isFibration : IsFibration pEx := by
  intro n b hb
  have hb0 : b = 0 := by
    have := hb
    change (if n + 1 = 0 then LinearMap.id else 0) b = b at this
    rw [if_neg (Nat.succ_ne_zero n)] at this
    exact this.symm
  subst hb0
  exact ⟨0, map_zero _, map_zero _⟩

lemma pEx_homotopy (x : RexM) :
    rexD (hRex x) + hRex (rexD x) = x - pEx.toAlgHom x • (1 : RexM) := by
  induction x using rex_induction with
  | h0 => simp
  | hadd w c x hx =>
    rw [map_add, map_add, map_add, map_add]
    have hsum : rexD (hRex (MonoidAlgebra.single w c)) + hRex (rexD (MonoidAlgebra.single w c)) +
        (rexD (hRex x) + hRex (rexD x)) =
        MonoidAlgebra.single w c - pEx.toAlgHom (MonoidAlgebra.single w c) • (1 : RexM) +
          (x - pEx.toAlgHom x • (1 : RexM)) := by
      rw [hx]
      congr 1
      by_cases hw1 : w = 1
      · subst hw1
        have hp1 : pEx.toAlgHom (MonoidAlgebra.single (1 : FreeMonoid (Fin 4)) c) = c := by
          change pExAlg (MonoidAlgebra.single 1 c) = c
          rw [pExAlg_single, if_pos rfl]
        rw [rexD_single, hRex_single]
        simp only [FreeMonoid.toList_one, hList, dList, map_zero, smul_zero, zero_add, hp1]
        rw [show MonoidAlgebra.single (1 : FreeMonoid (Fin 4)) c = c • (1 : RexM) by
          rw [show (1 : RexM) = MonoidAlgebra.single 1 1 from rfl, MonoidAlgebra.smul_single,
            smul_eq_mul, mul_one]]
        simp
      · have hp0 : pEx.toAlgHom (MonoidAlgebra.single w c) = 0 := by
          change pExAlg (MonoidAlgebra.single w c) = 0
          rw [pExAlg_single, if_neg hw1]
        have hwt : w.toList ≠ [] := fun h => hw1 (by rw [← FreeMonoid.ofList_toList w, h]; rfl)
        rw [hRex_single, rexD_single, map_smul, map_smul, ← smul_add, rexD_hList_add w.toList hwt]
        rw [FreeMonoid.ofList_toList, MonoidAlgebra.smul_single, smul_eq_mul, mul_one, hp0, zero_smul,
          sub_zero]
    rw [show rexD (hRex (MonoidAlgebra.single w c)) + rexD (hRex x) +
        (hRex (rexD (MonoidAlgebra.single w c)) + hRex (rexD x)) =
        rexD (hRex (MonoidAlgebra.single w c)) + hRex (rexD (MonoidAlgebra.single w c)) +
          (rexD (hRex x) + hRex (rexD x)) by abel]
    rw [hsum, map_add, add_smul, sub_add_sub_comm]

lemma pEx_isQuasiIso : IsQuasiIso pEx := by
  constructor
  · intro n b hb _
    by_cases hn : n = 0
    · subst hn
      refine ⟨algebraMap ℚ RexM b, 0, ?_, ?_, map_zero _, ?_⟩
      · rw [Algebra.algebraMap_eq_smul_one, map_smul, rex.proj_one 0, if_pos rfl]
      · rw [Algebra.algebraMap_eq_smul_one, map_smul]
        change b • rexD 1 = 0
        rw [show (1 : RexM) = MonoidAlgebra.single 1 1 from rfl, rexD_single, FreeMonoid.toList_one, dList]
        simp
      · change pExAlg (algebraMap ℚ RexM b) + 0 = b
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one, add_zero]
    · have hb0 : b = 0 := by
        change (if n = 0 then LinearMap.id else 0) b = b at hb
        rw [if_neg hn] at hb
        exact hb.symm
      subst hb0
      exact ⟨0, 0, map_zero _, map_zero _, map_zero _, by simp⟩
  · intro n a b' ha hd _ hp
    have hdb' : baseDGA.d b' = 0 := rfl
    rw [hdb'] at hp
    refine ⟨hRex a, ?_, ?_⟩
    · have ha' : ∀ y : RexM, rexProj (n + 1) (hRex (rexProj n y)) = hRex (rexProj n y) := by
        intro y
        induction y using rex_induction with
        | h0 => simp
        | hadd w c y hy =>
          rw [map_add, map_add, map_add, hy]
          congr 1
          rw [rexProj_single]
          split_ifs with hw
          · rw [hRex_single, map_smul, rexProj_hList n w.toList hw]
          · simp
      change rexProj (n + 1) (hRex a) = hRex a
      rw [← ha]
      exact ha' a
    · have hhom := pEx_homotopy a
      change rexD a = 0 at hd
      rw [hd, map_zero, add_zero, hp, zero_smul, sub_zero] at hhom
      exact hhom.symm

noncomputable def fEx : DGAHom free2DGA rex where
  toAlgHom :=
    FreeAlgebra.lift ℚ
      ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
        (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]
  proj_map n x := by
    have h01 : ∀ i : Fin 2, rex.proj 0
        (![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
           (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1] i) =
        ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
          (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1] i := by
      intro i
      fin_cases i <;> dsimp
      · change rexProj 0 (1 + MonoidAlgebra.single (FreeMonoid.of 0) 1) = _
        rw [map_add, rex.proj_one 0, if_pos rfl, rexProj_single, if_pos (by simp [wdeg, listDeg])]
      · change rexProj 0 (1 + MonoidAlgebra.single (FreeMonoid.of 1) 1) = _
        rw [map_add, rex.proj_one 0, if_pos rfl, rexProj_single, if_pos (by simp [wdeg, listDeg])]
    have hlift : ∀ y : FreeAlgebra ℚ (Fin 2), rex.proj 0
        ((FreeAlgebra.lift ℚ
          ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
            (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) y) =
        (FreeAlgebra.lift ℚ
          ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
            (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) y := by
      intro y
      induction y using FreeAlgebra.induction with
      | grade0 r =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, rex.proj_one 0, if_pos rfl]
      | grade1 i => simpa using h01 i
      | mul a b ha hb =>
        rw [map_mul]
        have := rex.proj_mul 0 0 0
          ((FreeAlgebra.lift ℚ
            ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
              (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) a)
          ((FreeAlgebra.lift ℚ
            ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
              (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) b)
        rwa [if_pos rfl, ha, hb] at this
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    change (FreeAlgebra.lift ℚ _) ((if n = 0 then LinearMap.id else 0) x) = rex.proj n _
    split_ifs with hn
    · subst hn; exact (hlift x).symm
    · simp only [LinearMap.zero_apply, map_zero]
      have := rex.proj_idem n 0 ((FreeAlgebra.lift ℚ
        ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
          (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) x)
      rw [if_neg hn, hlift x] at this
      exact this.symm
  d_map x := by
    change (FreeAlgebra.lift ℚ _) 0 = rex.d _
    rw [map_zero]
    have h01 : ∀ i : Fin 2, rex.proj 0
        ((FreeAlgebra.lift ℚ
          ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
            (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) (FreeAlgebra.ι ℚ i)) =
        (FreeAlgebra.lift ℚ
          ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
            (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) (FreeAlgebra.ι ℚ i) := by
      intro i
      fin_cases i <;>
      · simp only [FreeAlgebra.lift_ι_apply]
        dsimp
        change rexProj 0 _ = _
        rw [map_add, rex.proj_one 0, if_pos rfl, rexProj_single, if_pos (by simp [wdeg, listDeg])]
    have hlift : rex.proj 0 ((FreeAlgebra.lift ℚ
        ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
          (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) x) =
        (FreeAlgebra.lift ℚ
          ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
            (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) x := by
      induction x using FreeAlgebra.induction with
      | grade0 r =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, rex.proj_one 0, if_pos rfl]
      | grade1 i => simpa using h01 i
      | mul a b ha hb =>
        rw [map_mul]
        have := rex.proj_mul 0 0 0
          ((FreeAlgebra.lift ℚ
            ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
              (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) a)
          ((FreeAlgebra.lift ℚ
            ![(1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1,
              (1 : RexM) + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1]) b)
        rwa [if_pos rfl, ha, hb] at this
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    rw [← hlift, rex.d_proj_zero]

noncomputable def gExL : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ →ₗ[ℚ] ℚ where
  toFun p :=
    { toFun := fun q => p.eval 1 * q.eval 1
      map_add' := fun q₁ q₂ => by simp [mul_add]
      map_smul' := fun r q => by simp [mul_left_comm] }
  map_add' p₁ p₂ := by ext q; simp [add_mul]
  map_smul' r p := by ext q; simp [mul_assoc]

noncomputable def gEx : DGAHom (tensor poly1DGA poly1DGA) baseDGA :=
  tensorLiftDGAHom poly1DGA poly1DGA baseDGA poly1_deg0 poly1_deg0 base_deg0 (fun _ => rfl) gExL
    (by simp [gExL])
    (fun a₁ a₂ b₁ b₂ => by simp only [gExL, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_mul]; ring)

lemma absurd_pushout (h : PushoutProductAxiom ℚ) : False := by
  classical
  have hm_cofib : IsCofibration mPush :=
    h inc inc inc_isCofibration inc_isCofibration free2DGA inl inr
      pushout_square mPush mPush_inl mPush_inr
  have hsq : DGAHom.comp pEx fEx = DGAHom.comp gEx mPush := by
    apply dgaHom_ext
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · have hf0 : fEx.toAlgHom (FreeAlgebra.ι ℚ 0) =
          1 + MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1 := by
        simp [fEx]
      have hm0 : mPush.toAlgHom (FreeAlgebra.ι ℚ 0) =
          (⟨Polynomial.X ⊗ₜ[ℚ] (1 : Polynomial ℚ)⟩ : (tensor poly1DGA poly1DGA).R) := by
        simp [mPush]; rfl
      change pExAlg (fEx.toAlgHom (FreeAlgebra.ι ℚ 0)) =
        gEx.toAlgHom (mPush.toAlgHom (FreeAlgebra.ι ℚ 0))
      rw [hf0, hm0, map_add, map_one, pExAlg_single, if_neg (FreeMonoid.of_ne_one 0), add_zero]
      simp [gEx, tensorLiftDGAHom, tensorLiftAlgHom, gExL]
    · have hf1 : fEx.toAlgHom (FreeAlgebra.ι ℚ 1) =
          1 + MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1 := by
        simp [fEx]
      have hm1 : mPush.toAlgHom (FreeAlgebra.ι ℚ 1) =
          (⟨(1 : Polynomial ℚ) ⊗ₜ[ℚ] Polynomial.X⟩ : (tensor poly1DGA poly1DGA).R) := by
        simp [mPush]; rfl
      change pExAlg (fEx.toAlgHom (FreeAlgebra.ι ℚ 1)) =
        gEx.toAlgHom (mPush.toAlgHom (FreeAlgebra.ι ℚ 1))
      rw [hf1, hm1, map_add, map_one, pExAlg_single, if_neg (FreeMonoid.of_ne_one 1), add_zero]
      simp [gEx, tensorLiftDGAHom, tensorLiftAlgHom, gExL]
  rcases hm_cofib pEx pEx_isQuasiIso pEx_isFibration fEx gEx hsq with ⟨lift, h1, _⟩
  have heq := congrArg (fun φ => φ.toAlgHom (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1 -
      FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0)) h1
  have hm_comm : mPush.toAlgHom (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1 -
      FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0) = 0 := by
    let x0 : (tensor poly1DGA poly1DGA).R := ⟨Polynomial.X ⊗ₜ[ℚ] (1 : Polynomial ℚ)⟩
    let x1 : (tensor poly1DGA poly1DGA).R := ⟨(1 : Polynomial ℚ) ⊗ₜ[ℚ] Polynomial.X⟩
    have h0 : mPush.toAlgHom (FreeAlgebra.ι ℚ 0) = x0 := by
      simp only [mPush, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero]; rfl
    have h1m : mPush.toAlgHom (FreeAlgebra.ι ℚ 1) = x1 := by
      simp only [mPush, FreeAlgebra.lift_ι_apply, Matrix.cons_val_one]; rfl
    rw [map_sub, map_mul, map_mul, h0, h1m]
    have hmul01 : x0 * x1 = ⟨(Polynomial.X * 1) ⊗ₜ[ℚ] (1 * Polynomial.X)⟩ :=
      tmul_mul_tmul_deg0 poly1DGA poly1DGA poly1_deg0 poly1_deg0 _ _ _ _
    have hmul10 : x1 * x0 = ⟨(1 * Polynomial.X) ⊗ₜ[ℚ] (Polynomial.X * 1)⟩ :=
      tmul_mul_tmul_deg0 poly1DGA poly1DGA poly1_deg0 poly1_deg0 _ _ _ _
    have hcomm01 : x0 * x1 = x1 * x0 := by
      rw [hmul01, hmul10, one_mul, mul_one]
    rw [hcomm01, sub_self]
  have hzero : fEx.toAlgHom (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1 -
      FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0) = 0 := by
    rw [← heq]
    simp only [DGAHom.comp, AlgHom.comp_apply, hm_comm, map_zero]
  let u : RexM := MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1
  let v : RexM := MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1
  have hcomm : (1 + u) * (1 + v) - (1 + v) * (1 + u) = 0 := by
    simpa [fEx, u, v] using hzero
  have hexp : u * v - v * u = 0 := by
    have : (1 + u) * (1 + v) - (1 + v) * (1 + u) = u * v - v * u := by noncomm_ring
    rwa [this] at hcomm
  have hcoeff := congrArg (fun x : RexM => (rexF x) (FreeMonoid.of 0 * FreeMonoid.of 1)) hexp
  have hne : FreeMonoid.of (1 : Fin 4) * FreeMonoid.of (0 : Fin 4) ≠
      FreeMonoid.of (0 : Fin 4) * FreeMonoid.of (1 : Fin 4) := by
    intro heq
    have hl := congrArg FreeMonoid.toList heq
    simp at hl
  have hsubF : ∀ a b : RexM, rexF (a - b) = rexF a - rexF b := fun _ _ => rfl
  have hzeroF : rexF (0 : RexM) = 0 := rfl
  simp only [u, v, MonoidAlgebra.single_mul_single, one_mul, hsubF, hzeroF,
    rexF_single, Finsupp.sub_apply, Finsupp.zero_apply, Finsupp.single_eq_same] at hcoeff
  rw [Finsupp.single_apply, if_neg hne, sub_zero] at hcoeff
  exact one_ne_zero hcoeff

end OMA.P_mo_311436

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311436.main) :=
  fun h => OMA.P_mo_311436.absurd_pushout (h ℚ)
