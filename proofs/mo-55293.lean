import OMAStatements.S_mo_55293
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.S_mo_55293

section X55
open TensorProduct

theorem x55_mul_prim {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A] {x y : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x)
    (hy : Coalgebra.comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) :
    Coalgebra.comul (R := R) (x * y) =
      (x * y) ⊗ₜ[R] 1 + x ⊗ₜ[R] y + y ⊗ₜ[R] x + 1 ⊗ₜ[R] (x * y) := by
  rw [Bialgebra.comul_mul, hx, hy]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  abel

theorem x55_counit_prim {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A] {x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    Coalgebra.counit (R := R) x = 0 := by
  have h := Coalgebra.rTensor_counit_comul (R := R) x
  rw [hx, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Bialgebra.counit_one,
    add_eq_right] at h
  have h2 := congrArg (TensorProduct.lid R A) h
  rw [TensorProduct.lid_tmul, map_zero] at h2
  have h3 := congrArg (Coalgebra.counit (R := R)) h2
  rw [map_smul, Bialgebra.counit_one, map_zero, smul_eq_mul, mul_one] at h3
  exact h3

theorem x55_antipode_prim {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A] {x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    HopfAlgebra.antipode R x = -x := by
  have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) x
  rw [hx, x55_counit_prim hx, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, HopfAlgebra.antipode_one, mul_one,
    one_mul, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem x55_cocomm {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A]
    (h : Algebra.adjoin R {x : A | Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x} = ⊤)
    (a : A) : TensorProduct.comm R A A (Coalgebra.comul (R := R) a) =
      Coalgebra.comul (R := R) a := by
  have := AlgHom.ext_of_adjoin_eq_top h
    (φ₁ := (Algebra.TensorProduct.comm R A A).toAlgHom.comp (Bialgebra.comulAlgHom R A))
    (φ₂ := Bialgebra.comulAlgHom R A) (by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      simp [hx, add_comm])
  have h2 := congrArg (fun f => f a) this
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    Bialgebra.comulAlgHom_apply] at h2
  exact h2

theorem x55_part1 (R A : Type) [CommRing R] [Ring A] [HopfAlgebra R A] :
      let P : Set A := {x : A | Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x}
      (0 : A) ∈ P ∧
      (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧
      (∀ (r : R), ∀ x ∈ P, r • x ∈ P) ∧
      (∀ x ∈ P, ∀ y ∈ P, x * y - y * x ∈ P) ∧
      (∀ x ∈ P, Coalgebra.counit (R := R) x = 0 ∧ HopfAlgebra.antipode R x = -x) ∧
      (Algebra.adjoin R P = ⊤ →
        ∀ a : A, TensorProduct.comm R A A (Coalgebra.comul (R := R) a) =
          Coalgebra.comul (R := R) a) := by
  intro P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Coalgebra.comul (R := R) (0 : A) = _
    simp
  · intro x hx y hy
    show Coalgebra.comul (R := R) (x + y) = _
    rw [map_add, hx, hy, add_tmul, tmul_add]
    abel
  · intro r x hx
    show Coalgebra.comul (R := R) (r • x) = _
    rw [map_smul, hx, smul_add, smul_tmul', smul_tmul', ← smul_tmul]
  · intro x hx y hy
    show Coalgebra.comul (R := R) (x * y - y * x) = _
    rw [map_sub, x55_mul_prim hx hy, x55_mul_prim hy hx, sub_tmul, tmul_sub]
    abel
  · intro x hx
    exact ⟨x55_counit_prim hx, x55_antipode_prim hx⟩
  · exact x55_cocomm

theorem x55_part2 (R A B : Type) [CommRing R] [Ring A] [Ring B] [HopfAlgebra R A]
    [HopfAlgebra R B] (f : A →ₐ[R] B)
    (hf : ∀ a : A, TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := R) a) =
        Coalgebra.comul (R := R) (f a)) :
      let PA : Set A := {x : A | Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x}
      let PB : Set B := {y : B | Coalgebra.comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y}
      (∀ x ∈ PA, f x ∈ PB) ∧
      (Function.Surjective f → Algebra.adjoin R PA = ⊤ → Algebra.adjoin R PB = ⊤) := by
  intro PA PB
  have h1 : ∀ x ∈ PA, f x ∈ PB := by
    intro x hx
    show Coalgebra.comul (R := R) (f x) = _
    rw [← hf, hx, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
    simp
  refine ⟨h1, ?_⟩
  intro hsurj hA
  rw [eq_top_iff]
  intro b _
  obtain ⟨a, rfl⟩ := hsurj b
  have ha : a ∈ Algebra.adjoin R PA := by rw [hA]; trivial
  have hb : f a ∈ Algebra.adjoin R (f '' PA) := by
    rw [Algebra.adjoin_image]; exact ⟨a, ha, rfl⟩
  exact Algebra.adjoin_mono (by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx) hb

theorem x55_L_comm {K A : Type} [Field K] [Ring A] [Algebra K A] (φ : A →ₗ[K] K)
    (u : A ⊗[K] A) :
    LinearMap.mul' K K (TensorProduct.map φ φ (TensorProduct.comm K A A u)) =
      LinearMap.mul' K K (TensorProduct.map φ φ u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem x55_part3a (K : Type) [Field K] (h2 : (2 : K) = 0) (A : Type) [Ring A]
    [HopfAlgebra K A] :
    let P : Set A := {x : A | Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x}
    (∀ x ∈ P, x ^ 2 ∈ P) ∧
    (Algebra.adjoin K P = ⊤ →
      ∀ φ : A →ₗ[K] K, φ 1 = 0 →
        ∀ a : A, LinearMap.mul' K K (TensorProduct.map φ φ (Coalgebra.comul (R := K) a)) = 0) := by
  intro P
  refine ⟨?_, ?_⟩
  · intro x hx
    show Coalgebra.comul (R := K) (x ^ 2) = _
    rw [pow_two, x55_mul_prim hx hx]
    have : x ⊗ₜ[K] x + x ⊗ₜ[K] x = (0 : A ⊗[K] A) := by
      rw [← add_tmul, ← two_smul K x, h2, zero_smul, zero_tmul]
    rw [add_assoc ((x * x) ⊗ₜ[K] (1 : A)), this, add_zero]
  · intro hP φ hφ
    set L : A →ₗ[K] K := LinearMap.mul' K K ∘ₗ TensorProduct.map φ φ ∘ₗ
      Coalgebra.comul (R := K) with hL
    have hLa : ∀ a, L a = LinearMap.mul' K K (TensorProduct.map φ φ
        (Coalgebra.comul (R := K) a)) := fun a => rfl
    have hcc := x55_cocomm hP
    have hprim : ∀ x ∈ P, ∀ c : A, L (x * c) = 0 := by
      intro x hx c
      rw [hLa, Bialgebra.comul_mul, show Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x
        from hx, add_mul]
      have e1 : ((1 : A) ⊗ₜ[K] x) * Coalgebra.comul (R := K) c =
          TensorProduct.comm K A A ((x ⊗ₜ[K] (1 : A)) * Coalgebra.comul (R := K) c) := by
        have := (Algebra.TensorProduct.comm K A A).map_mul (x ⊗ₜ[K] (1 : A))
          (Coalgebra.comul (R := K) c)
        calc ((1 : A) ⊗ₜ[K] x) * Coalgebra.comul (R := K) c
            = (Algebra.TensorProduct.comm K A A) (x ⊗ₜ[K] (1 : A)) *
                (Algebra.TensorProduct.comm K A A) (Coalgebra.comul (R := K) c) := by
              rw [Algebra.TensorProduct.comm_tmul]
              congr 1
              exact (hcc c).symm
          _ = _ := this.symm
      rw [e1, map_add, map_add, x55_L_comm, ← two_mul, h2, zero_mul]
    have key : ∀ a ∈ Algebra.adjoin K P, ∀ c : A, L (a * c) = Coalgebra.counit (R := K) a * L c := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        intro c
        rw [hprim x hx c, x55_counit_prim hx, zero_mul]
      | algebraMap r =>
        intro c
        rw [Bialgebra.counit_algebraMap, ← Algebra.smul_def, map_smul, smul_eq_mul]
      | add x y _ _ hx hy =>
        intro c
        rw [add_mul, map_add, hx, hy, map_add, add_mul]
      | mul x y _ _ hx hy =>
        intro c
        rw [mul_assoc, hx, hy, Bialgebra.counit_mul, mul_assoc]
    intro a
    have ha : a ∈ Algebra.adjoin K P := by rw [hP]; trivial
    have := key a ha 1
    rw [mul_one] at this
    rw [← hLa, this]
    have hL1 : L 1 = 0 := by
      rw [hLa, Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
        LinearMap.mul'_apply, hφ, zero_mul]
    rw [hL1, mul_zero]

theorem x55_part3b (K : Type) [Field K] (h2 : (2 : K) = 0) :
    (∃ (Γ : Type) (_ : CommRing Γ) (_ : HopfAlgebra K Γ),
        (∀ a : Γ, TensorProduct.comm K Γ Γ (Coalgebra.comul (R := K) a) =
          Coalgebra.comul (R := K) a) ∧
        Algebra.adjoin K {x : Γ | Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x} ≠ ⊤) := by
  refine ⟨MonoidAlgebra K (Multiplicative ℤ), inferInstance, inferInstance, ?_, ?_⟩
  · intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | single g b =>
      simp only [MonoidAlgebra.comul_single]
      simp
      rw [show MonoidAlgebra.single g b = b • MonoidAlgebra.single g (1 : K) by
        rw [MonoidAlgebra.smul_single', mul_one], TensorProduct.smul_tmul]
  · intro hP
    set Γ := MonoidAlgebra K (Multiplicative ℤ)
    have := AlgHom.ext_of_adjoin_eq_top hP
      (φ₁ := (Algebra.TensorProduct.lmul' K).comp (Bialgebra.comulAlgHom K Γ))
      (φ₂ := (Algebra.ofId K Γ).comp (Bialgebra.counitAlgHom K Γ)) (by
        intro x hx
        have hx' : Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x := hx
        have hc := x55_counit_prim hx'
        show Algebra.TensorProduct.lmul' K (Coalgebra.comul (R := K) x) =
          algebraMap K Γ (Coalgebra.counit (R := K) x)
        rw [hx', hc, map_add, Algebra.TensorProduct.lmul'_apply_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul, map_zero, ← two_smul K x, h2,
          zero_smul])
    have h3 := congrArg (fun f => f (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : K))) this
    have h4 : Algebra.TensorProduct.lmul' K (Coalgebra.comul (R := K)
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : K) : Γ)) =
        algebraMap K Γ (Coalgebra.counit (R := K)
          (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : K) : Γ)) := h3
    simp [MonoidAlgebra.single_mul_single] at h4
    rw [MonoidAlgebra.one_def, MonoidAlgebra.single_left_inj one_ne_zero] at h4
    have h5 := congrArg Multiplicative.toAdd h4
    simp at h5

end X55

end OMA.S_mo_55293

namespace OMA.S_mo_55293
section X55b
open TensorProduct MvPolynomial

abbrev x55R := MvPolynomial (Fin 2) ℤ

theorem x55_mul_rT (S : x55R →ₐ[ℤ] x55R) (u : x55R ⊗[ℤ] x55R) :
    LinearMap.mul' ℤ x55R (S.toLinearMap.rTensor x55R u) =
      Algebra.TensorProduct.lmul' ℤ (Algebra.TensorProduct.map S (AlgHom.id ℤ x55R) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

theorem x55_mul_lT (S : x55R →ₐ[ℤ] x55R) (u : x55R ⊗[ℤ] x55R) :
    LinearMap.mul' ℤ x55R (S.toLinearMap.lTensor x55R u) =
      Algebra.TensorProduct.lmul' ℤ (Algebra.TensorProduct.map (AlgHom.id ℤ x55R) S u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

noncomputable def x55mkHopf (c : x55R →ₐ[ℤ] x55R ⊗[ℤ] x55R) (e : x55R →ₐ[ℤ] ℤ)
    (S : x55R →ₐ[ℤ] x55R)
    (h_coassoc : (Algebra.TensorProduct.assoc ℤ ℤ ℤ x55R x55R x55R).toAlgHom.comp
      ((Algebra.TensorProduct.map c (.id ℤ x55R)).comp c)
      = (Algebra.TensorProduct.map (.id ℤ x55R) c).comp c)
    (h_rTensor : (Algebra.TensorProduct.map e (.id ℤ x55R)).comp c
      = (Algebra.TensorProduct.lid ℤ x55R).symm)
    (h_lTensor : (Algebra.TensorProduct.map (.id ℤ x55R) e).comp c
      = (Algebra.TensorProduct.rid ℤ ℤ x55R).symm)
    (hr : (Algebra.TensorProduct.lmul' ℤ).comp ((Algebra.TensorProduct.map S (AlgHom.id ℤ x55R)).comp c)
      = (Algebra.ofId ℤ x55R).comp e)
    (hl : (Algebra.TensorProduct.lmul' ℤ).comp ((Algebra.TensorProduct.map (AlgHom.id ℤ x55R) S).comp c)
      = (Algebra.ofId ℤ x55R).comp e) : HopfAlgebra ℤ x55R :=
  { toBialgebra := Bialgebra.ofAlgHom c e h_coassoc h_rTensor h_lTensor
    antipode := S.toLinearMap
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext
      intro a
      have := congrArg (fun f => f a) hr
      simp only [AlgHom.coe_comp, Function.comp_apply] at this
      change LinearMap.mul' ℤ x55R (S.toLinearMap.rTensor x55R (c a)) = algebraMap ℤ x55R (e a)
      rw [x55_mul_rT, this]
      rfl
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext
      intro a
      have := congrArg (fun f => f a) hl
      simp only [AlgHom.coe_comp, Function.comp_apply] at this
      change LinearMap.mul' ℤ x55R (S.toLinearMap.lTensor x55R (c a)) = algebraMap ℤ x55R (e a)
      rw [x55_mul_lT, this]
      rfl }

noncomputable def x55cA : x55R →ₐ[ℤ] x55R ⊗[ℤ] x55R :=
  aeval (fun i => X i ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] X i)

noncomputable def x55cB : x55R →ₐ[ℤ] x55R ⊗[ℤ] x55R :=
  aeval ![X 0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] X 0, X 1 ⊗ₜ[ℤ] 1 + X 0 ⊗ₜ[ℤ] X 0 + 1 ⊗ₜ[ℤ] X 1]

noncomputable def x55e : x55R →ₐ[ℤ] ℤ := aeval (fun _ => (0 : ℤ))

noncomputable def x55SA : x55R →ₐ[ℤ] x55R := aeval (fun i => -X i)

noncomputable def x55SB : x55R →ₐ[ℤ] x55R := aeval ![-X 0, X 0 * X 0 - X 1]

theorem x55_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1

noncomputable def x55HA : HopfAlgebra ℤ x55R :=
  x55mkHopf x55cA x55e x55SA
    (by
      apply MvPolynomial.algHom_ext; intro i
      repeat rw [AlgHom.comp_apply]
      simp [x55cA, tmul_add, add_tmul]
      rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul]
      abel)
    (by
      apply MvPolynomial.algHom_ext; intro i
      repeat rw [AlgHom.comp_apply]
      simp [x55cA, x55e])
    (by
      apply MvPolynomial.algHom_ext; intro i
      repeat rw [AlgHom.comp_apply]
      simp [x55cA, x55e])
    (by
      apply MvPolynomial.algHom_ext; intro i
      repeat rw [AlgHom.comp_apply]
      simp [x55cA, x55e, x55SA])
    (by
      apply MvPolynomial.algHom_ext; intro i
      repeat rw [AlgHom.comp_apply]
      simp [x55cA, x55e, x55SA])

noncomputable def x55HB : HopfAlgebra ℤ x55R :=
  x55mkHopf x55cB x55e x55SB
    (by
      apply MvPolynomial.algHom_ext; refine x55_fin2 ?_ ?_ <;> repeat rw [AlgHom.comp_apply]
      · simp [x55cB, tmul_add, add_tmul]
        rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul]
        abel
      · simp [x55cB, tmul_add, add_tmul]
        rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul]
        abel)
    (by
      apply MvPolynomial.algHom_ext; refine x55_fin2 ?_ ?_ <;> repeat rw [AlgHom.comp_apply]
      · simp [x55cB, x55e]
      · simp [x55cB, x55e])
    (by
      apply MvPolynomial.algHom_ext; refine x55_fin2 ?_ ?_ <;> repeat rw [AlgHom.comp_apply]
      · simp [x55cB, x55e]
      · simp [x55cB, x55e])
    (by
      apply MvPolynomial.algHom_ext; refine x55_fin2 ?_ ?_ <;> repeat rw [AlgHom.comp_apply]
      · simp [x55cB, x55e, x55SB]
      · simp [x55cB, x55e, x55SB]
        ring)
    (by
      apply MvPolynomial.algHom_ext; refine x55_fin2 ?_ ?_ <;> repeat rw [AlgHom.comp_apply]
      · simp [x55cB, x55e, x55SB]
      · simp [x55cB, x55e, x55SB]
        ring)

end X55b
end OMA.S_mo_55293

namespace OMA.S_mo_55293
section X55c
open TensorProduct MvPolynomial

noncomputable def x55ι : x55R →ₐ[ℤ] x55R := aeval ![X 0 + X 0, X 0 * X 0 + X 0 * X 0 + X 1]

noncomputable def x55ιQ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval ![X 0 + X 0, X 0 * X 0 + X 0 * X 0 + X 1]

noncomputable def x55jQ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval ![C (1 / 2) * X 0, X 1 - C (1 / 2) * X 0 * X 0]

theorem x55_ji : x55jQ.comp x55ιQ = AlgHom.id ℚ _ := by
  have hC : (C 2⁻¹ + C 2⁻¹ : MvPolynomial (Fin 2) ℚ) = 1 := by
    rw [← C_add]; norm_num
  apply MvPolynomial.algHom_ext; refine x55_fin2 ?_ ?_ <;> rw [AlgHom.comp_apply]
  · simp [x55ιQ, x55jQ, one_div]
    linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hC
  · simp [x55ιQ, x55jQ, one_div]
    linear_combination (C 2⁻¹ * X 0 * X 0 : MvPolynomial (Fin 2) ℚ) * hC

theorem x55_comm_sq : (MvPolynomial.map (Int.castRingHom ℚ)).comp x55ι.toRingHom =
    x55ιQ.toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [x55ι, x55ιQ]
  · refine x55_fin2 ?_ ?_
    · simp [x55ι, x55ιQ]
    · simp [x55ι, x55ιQ]

theorem x55_inj : Function.Injective x55ι := by
  have key : ∀ p, MvPolynomial.map (Int.castRingHom ℚ) p =
      x55jQ (MvPolynomial.map (Int.castRingHom ℚ) (x55ι p)) := by
    intro p
    have h1 : MvPolynomial.map (Int.castRingHom ℚ) (x55ι p) =
        x55ιQ (MvPolynomial.map (Int.castRingHom ℚ) p) := RingHom.congr_fun x55_comm_sq p
    rw [h1, ← AlgHom.comp_apply, x55_ji, AlgHom.id_apply]
  intro a b h
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [key a, key b, h]

theorem x55_comul_compat (b : x55R) :
    Algebra.TensorProduct.map x55ι x55ι (x55cB b) = x55cA (x55ι b) := by
  have : (Algebra.TensorProduct.map x55ι x55ι).comp x55cB = x55cA.comp x55ι := by
    apply MvPolynomial.algHom_ext; refine x55_fin2 ?_ ?_ <;> rw [AlgHom.comp_apply, AlgHom.comp_apply]
    · simp [x55cA, x55cB, x55ι, tmul_add, add_tmul]
      abel
    · simp [x55cA, x55cB, x55ι, tmul_add, add_tmul, add_mul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul]
      abel
  have h := congrArg (fun f => f b) this
  simpa only [AlgHom.comp_apply] using h

theorem x55_counit_compat (b : x55R) : x55e (x55ι b) = x55e b := by
  have : x55e.comp x55ι = x55e := by
    apply MvPolynomial.algHom_ext; refine x55_fin2 ?_ ?_ <;> rw [AlgHom.comp_apply]
    · simp [x55e, x55ι]
    · simp [x55e, x55ι]
  exact congrArg (fun f => f b) this

theorem x55_rTB : (Algebra.TensorProduct.map x55e (AlgHom.id ℤ x55R)).comp x55cB =
    (Algebra.TensorProduct.lid ℤ x55R).symm := by
  apply MvPolynomial.algHom_ext; refine x55_fin2 ?_ ?_ <;> repeat rw [AlgHom.comp_apply]
  · simp [x55cB, x55e]
  · simp [x55cB, x55e]

theorem x55_counitB {y : x55R} (hy : x55cB y = y ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y) : x55e y = 0 := by
  have h : ((Algebra.TensorProduct.map x55e (AlgHom.id ℤ x55R)).comp x55cB) y =
      (Algebra.TensorProduct.lid ℤ x55R).symm y := by rw [x55_rTB]; rfl
  rw [AlgHom.comp_apply, hy, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul] at h
  simp only [map_one, AlgHom.id_apply] at h
  have h2 : x55e y ⊗ₜ[ℤ] (1 : x55R) = 0 := by
    have h' : (Algebra.TensorProduct.lid ℤ x55R).symm y = (1 : ℤ) ⊗ₜ[ℤ] y := rfl
    rw [h'] at h
    exact add_eq_right.mp h
  have h3 := congrArg (TensorProduct.lid ℤ x55R) h2
  rw [TensorProduct.lid_tmul, map_zero] at h3
  have h4 := congrArg x55e h3
  rw [map_zsmul, map_one, map_zero, smul_eq_mul, mul_one] at h4
  exact h4

theorem x55_genA : Algebra.adjoin ℤ {x : x55R | x55cA x = x ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x} = ⊤ := by
  rw [eq_top_iff, ← MvPolynomial.adjoin_range_X (R := ℤ) (σ := Fin 2)]
  apply Algebra.adjoin_mono
  rintro _ ⟨i, rfl⟩
  show x55cA (X i) = X i ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] X i
  simp [x55cA]

theorem x55_notgenB : Algebra.adjoin ℤ {y : x55R | x55cB y = y ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y} ≠ ⊤ := by
  intro hP
  let eg : x55R →ₐ[ℤ] ZMod 2 := aeval ![1, 0]
  have h22 : ∀ z : ZMod 2, z + z = 0 := by decide
  have hext := AlgHom.ext_of_adjoin_eq_top hP
    (φ₁ := (Algebra.TensorProduct.lmul' ℤ (S := ZMod 2)).comp
      ((Algebra.TensorProduct.map eg eg).comp x55cB))
    (φ₂ := (Algebra.ofId ℤ (ZMod 2)).comp x55e) (by
      intro p hp
      have hp' : x55cB p = p ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] p := hp
      have hc : x55e p = 0 := x55_counitB hp'
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hp', hc]
      simp [h22])
  have h3 : ((Algebra.TensorProduct.lmul' ℤ (S := ZMod 2)).comp
      ((Algebra.TensorProduct.map eg eg).comp x55cB)) (X 1) =
      ((Algebra.ofId ℤ (ZMod 2)).comp x55e) (X 1) := by rw [hext]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply] at h3
  simp [x55cB, x55e, eg] at h3

theorem x55_part4 :
    (∃ (A B : Type) (_ : CommSemiring A) (_ : CommSemiring B)
      (_ : HopfAlgebra ℤ A) (_ : HopfAlgebra ℤ B)
      (ι : B →ₐ[ℤ] A),
      Function.Injective ι ∧
      (∀ b : B, TensorProduct.map ι.toLinearMap ι.toLinearMap (Coalgebra.comul (R := ℤ) b) =
        Coalgebra.comul (R := ℤ) (ι b)) ∧
      (∀ b : B, Coalgebra.counit (R := ℤ) (ι b) = Coalgebra.counit (R := ℤ) b) ∧
      Algebra.adjoin ℤ {x : A | Coalgebra.comul (R := ℤ) x = x ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x} = ⊤ ∧
      Algebra.adjoin ℤ {y : B | Coalgebra.comul (R := ℤ) y = y ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y} ≠ ⊤) := by
  refine ⟨x55R, x55R, inferInstance, inferInstance, x55HA, x55HB, x55ι, x55_inj,
    fun b => x55_comul_compat b, fun b => x55_counit_compat b, ?_, ?_⟩
  · exact x55_genA
  · exact x55_notgenB

end X55c
end OMA.S_mo_55293

namespace OMA.S_mo_55293

theorem x55_all : type_of% @OMA.S_mo_55293.main := by
  refine ⟨fun R A _ _ _ => x55_part1 R A, fun R A B _ _ _ _ _ f hf => x55_part2 R A B f hf,
    fun K _ h2 => ⟨fun A _ _ => x55_part3a K h2 A, x55_part3b K h2⟩, x55_part4⟩

end OMA.S_mo_55293

theorem OMA.solution : type_of% @OMA.S_mo_55293.main := OMA.S_mo_55293.x55_all
