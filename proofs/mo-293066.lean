import OMAStatements.S_mo_293066

open scoped TensorProduct BigOperators

private noncomputable def phiLeft {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] (G → B) :=
  { toFun := fun b _ => b
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

private noncomputable def phiRight {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    B →ₐ[A] (G → B) :=
  { toFun := fun b σ => σ • b
    map_one' := funext fun σ => smul_one σ
    map_mul' := fun x y => funext fun σ => smul_mul' σ x y
    map_zero' := funext fun σ => smul_zero σ
    map_add' := fun x y => funext fun σ => smul_add σ x y
    commutes' := fun a => funext fun σ => by
      change σ • (algebraMap A B a) = algebraMap A B a
      rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one] }

private noncomputable def phiHom {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    (B ⊗[A] B) →ₐ[B] (G → B) :=
  let h0 : (B ⊗[A] B) →ₐ[A] (G → B) :=
    Algebra.TensorProduct.lift phiLeft phiRight (fun _ _ => Commute.all _ _)
  { toFun := h0
    map_one' := h0.map_one
    map_mul' := h0.map_mul
    map_zero' := h0.map_zero
    map_add' := h0.map_add
    commutes' := fun b => by
      change h0 (b ⊗ₜ[A] 1) = fun _ => b
      rw [Algebra.TensorProduct.lift_tmul]
      ext σ
      change phiLeft b σ * phiRight (1 : B) σ = b
      change b * (σ • (1 : B)) = b
      simp }

private lemma phiHom_tmul {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G A B] (b₁ b₂ : B) (σ : G) :
    phiHom (A := A) (G := G) (b₁ ⊗ₜ[A] b₂) σ = b₁ * (σ • b₂) := by
  change Algebra.TensorProduct.lift (phiLeft (A := A) (B := B) (G := G))
    (phiRight (A := A) (B := B) (G := G)) (fun _ _ => Commute.all _ _) (b₁ ⊗ₜ[A] b₂) σ = _
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

private lemma sum_smul_eq_one {B G : Type*} [CommRing B]
    [Group G] [MulSemiringAction G B] {n : ℕ} (x y : Fin n → B)
    (h1 : ∑ i, x i * y i = 1) (σ : G) :
    ∑ i, (σ • x i) * (σ • y i) = 1 := by
  have h_act := congrArg (fun b : B => σ • b) h1
  rw [Finset.smul_sum, smul_one] at h_act
  rw [← h_act]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul']

private lemma sum_smul_eq_zero {B G : Type*} [CommRing B]
    [Group G] [MulSemiringAction G B] {n : ℕ} (x y : Fin n → B)
    (h0 : ∀ σ : G, σ ≠ 1 → ∑ i, x i * (σ • y i) = 0)
    {τ σ : G} (hne : τ ≠ σ) :
    ∑ i, (τ • x i) * (σ • y i) = 0 := by
  have hne' : τ⁻¹ * σ ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
  have h_act := congrArg (fun b : B => τ • b) (h0 _ hne')
  rw [Finset.smul_sum, smul_zero] at h_act
  rw [← h_act]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul', ← mul_smul, mul_inv_cancel_left]

private lemma sum_smul_left_eq_zero {B G : Type*} [CommRing B]
    [Group G] [MulSemiringAction G B] {n : ℕ} (x y : Fin n → B)
    (h0 : ∀ σ : G, σ ≠ 1 → ∑ i, x i * (σ • y i) = 0)
    {τ : G} (hne : τ ≠ 1) :
    ∑ i, (τ • x i) * y i = 0 := by
  simpa using sum_smul_eq_zero x y h0 hne

private lemma fin_choice {A : Type*} {n : ℕ} {P : Fin n → A → Prop}
    (h : ∀ i, ∃ a, P i a) : ∃ f : Fin n → A, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨a₀, ha₀⟩ := h 0
    obtain ⟨f, hf⟩ := ih (fun i => h i.succ)
    exact ⟨Fin.cons a₀ f, Fin.cases ha₀ hf⟩

theorem OMA.solution : type_of% @OMA.S_mo_293066.main := by
  intro A B G _ _ _ _ _ _ _ hfix hxy
  rcases hxy with ⟨n, x, y, h1, h0⟩
  let Φ : (B ⊗[A] B) →ₐ[B] (G → B) := phiHom
  let Ψ : (G → B) → (B ⊗[A] B) :=
    fun f => ∑ τ : G, ∑ i : Fin n, (f τ * (τ • x i)) ⊗ₜ[A] y i
  have h_right : Function.RightInverse Ψ Φ := by
    intro f
    ext σ
    change Φ (∑ τ : G, ∑ i : Fin n, (f τ * (τ • x i)) ⊗ₜ[A] y i) σ = f σ
    simp only [map_sum]
    have h_term : ∀ τ : G, ∀ i : Fin n,
        Φ ((f τ * (τ • x i)) ⊗ₜ[A] y i) σ = f τ * ((τ • x i) * (σ • y i)) := by
      intro τ i
      change phiHom (A := A) (G := G) ((f τ * (τ • x i)) ⊗ₜ[A] y i) σ = _
      rw [phiHom_tmul, mul_assoc]
    simp only [Finset.sum_apply]
    simp_rw [h_term, ← Finset.mul_sum]
    rw [Finset.sum_eq_single σ]
    · rw [sum_smul_eq_one x y h1 σ, mul_one]
    · intro τ _ hne
      rw [sum_smul_eq_zero x y h0 hne, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ σ))
  have h_left : Function.LeftInverse Ψ Φ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      simp [Ψ]
    | tmul b₁ b₂ =>
      have h_phi : ∀ τ : G, Φ (b₁ ⊗ₜ[A] b₂) τ = b₁ * (τ • b₂) := by
        intro τ
        exact phiHom_tmul b₁ b₂ τ
      have h_psi : Ψ (Φ (b₁ ⊗ₜ[A] b₂)) =
          (b₁ ⊗ₜ[A] (1 : B)) * ∑ i : Fin n, (∑ τ : G, τ • (b₂ * x i)) ⊗ₜ[A] y i := by
        dsimp [Ψ]
        simp_rw [h_phi]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.sum_tmul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_assoc, smul_mul']
      have h_inv_pt : ∀ i : Fin n, ∃ a : A, algebraMap A B a = ∑ τ : G, τ • (b₂ * x i) := by
        intro i
        apply hfix
        intro σ
        rw [Finset.smul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
        dsimp
        rw [← mul_smul]
      obtain ⟨a, ha⟩ := fin_choice h_inv_pt
      have h_sum_eq : (∑ i : Fin n, (∑ τ : G, τ • (b₂ * x i)) ⊗ₜ[A] y i) = (1 : B) ⊗ₜ[A] b₂ := by
        have h1' : (∑ i : Fin n, (∑ τ : G, τ • (b₂ * x i)) ⊗ₜ[A] y i) =
            (1 : B) ⊗ₜ[A] (∑ i : Fin n, a i • y i) := by
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ha i, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        rw [h1']
        congr 1
        have h_val : (∑ i : Fin n, a i • y i) = b₂ := by
          have h_smul : ∀ i : Fin n, a i • y i = (∑ τ : G, τ • (b₂ * x i)) * y i := by
            intro i
            rw [Algebra.smul_def, ha i]
          simp_rw [h_smul, Finset.sum_mul]
          rw [Finset.sum_comm]
          have h_eq : ∀ τ : G, (∑ i : Fin n, τ • (b₂ * x i) * y i) =
              (τ • b₂) * ∑ i : Fin n, (τ • x i) * y i := by
            intro τ
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_mul', mul_assoc]
          simp_rw [h_eq]
          rw [Finset.sum_eq_single (1 : G)]
          · simp [h1]
          · intro τ _ hne
            rw [sum_smul_left_eq_zero x y h0 hne, mul_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ 1))
        exact h_val
      rw [h_psi, h_sum_eq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x₁ x₂ hx₁ hx₂ =>
      have h_psi_add : ∀ f g : G → B, Ψ (f + g) = Ψ f + Ψ g := by
        intro f g
        dsimp [Ψ]
        simp [add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
      rw [map_add, h_psi_add, hx₁, hx₂]
  let e : (B ⊗[A] B) ≃ₐ[B] (G → B) :=
    { toFun := Φ
      invFun := Ψ
      left_inv := h_left
      right_inv := h_right
      map_mul' := Φ.map_mul
      map_add' := Φ.map_add
      commutes' := Φ.commutes }
  refine ⟨⟨e⟩, ⟨(Units.mapEquiv e.toRingEquiv.toMulEquiv).trans ?_⟩⟩
  exact
    { toFun := fun u g => ⟨u.1 g, u.2 g, congrFun u.3 g, congrFun u.4 g⟩
      invFun := fun f => ⟨fun g => (f g).1, fun g => (f g).2, funext fun g => (f g).3, funext fun g => (f g).4⟩
      left_inv := fun u => by ext; rfl
      right_inv := fun f => by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
