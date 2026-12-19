import OMAStatements.S_mo_156569

open OMA.S_mo_156569
open scoped TensorProduct

namespace OMA.P_mo_156569

abbrev W := FreeMonoid Bool
abbrev F := MonoidAlgebra ℂ W
abbrev EF := F ⊗[ℂ] Fᵐᵒᵖ
abbrev s0 : Fin 2 → Fin 1 := fun _ => 0
abbrev t0 : Fin 2 → Fin 1 := fun _ => 0
abbrev P0 := Preproj ℂ s0 t0
abbrev E0 := Env ℂ s0 t0

noncomputable def mkP : FreeAlgebra ℂ (Gen 1 2) →ₐ[ℂ] P0 :=
  RingQuot.mkAlgHom ℂ (preprojRel ℂ s0 t0)

noncomputable def a0 : P0 := mkP (FreeAlgebra.ι ℂ (Sum.inr (Sum.inl 0)))
noncomputable def a1 : P0 := mkP (FreeAlgebra.ι ℂ (Sum.inr (Sum.inl 1)))
noncomputable def b0 : P0 := mkP (FreeAlgebra.ι ℂ (Sum.inr (Sum.inr 0)))
noncomputable def b1 : P0 := mkP (FreeAlgebra.ι ℂ (Sum.inr (Sum.inr 1)))
noncomputable def ev : P0 := mkP (FreeAlgebra.ι ℂ (Sum.inl 0))

lemma ev_eq_one : ev = 1 := by
  have h := RingQuot.mkAlgHom_rel ℂ
    (show preprojRel ℂ s0 t0 (∑ i, vert ℂ i) 1 from Or.inr (Or.inl ⟨rfl, rfl⟩))
  simpa [ev, mkP, vert] using h

noncomputable def πFree : FreeAlgebra ℂ (Gen 1 2) →ₐ[ℂ] F :=
  FreeAlgebra.lift ℂ fun g =>
    match g with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl i) =>
      if i = 0 then MonoidAlgebra.single (FreeMonoid.of true) 1
      else MonoidAlgebra.single (FreeMonoid.of false) 1
    | Sum.inr (Sum.inr _) => 0

noncomputable def π : P0 →ₐ[ℂ] F :=
  RingQuot.liftAlgHom ℂ ⟨πFree, by
    intro x y h
    rcases h with ⟨i, j, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases i; fin_cases j; simp [πFree, vert]
    · simp [πFree, vert]
    · simp [πFree, vert, arr]
    · simp [πFree, vert, arrStar]
    · simp [πFree, arr, arrStar]⟩

@[simp] lemma π_a0 : π a0 = MonoidAlgebra.single (FreeMonoid.of true) 1 := by
  simp [π, a0, mkP, πFree]

@[simp] lemma π_a1 : π a1 = MonoidAlgebra.single (FreeMonoid.of false) 1 := by
  simp [π, a1, mkP, πFree]

@[simp] lemma π_b0 : π b0 = 0 := by
  simp [π, b0, mkP, πFree]

@[simp] lemma π_b1 : π b1 = 0 := by
  simp [π, b1, mkP, πFree]

noncomputable def σ : F →ₐ[ℂ] P0 :=
  MonoidAlgebra.lift ℂ P0 W (FreeMonoid.lift fun b => if b then a0 else a1)

lemma π_comp_σ_eq_id : π.comp σ = AlgHom.id ℂ F := by
  apply MonoidAlgebra.algHom_ext'
  · apply FreeMonoid.hom_eq
    intro b
    cases b <;> simp [σ]
  · ext

@[simp] lemma π_σ (u : F) : π (σ u) = u :=
  AlgHom.congr_fun π_comp_σ_eq_id u

noncomputable def φ : E0 →ₐ[ℂ] EF := Algebra.TensorProduct.map π π.op
noncomputable def σE : EF →ₐ[ℂ] E0 := Algebra.TensorProduct.map σ σ.op

lemma φ_σE (z : EF) : φ (σE z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    induction v using MulOpposite.rec' with | h v =>
    simp [φ, σE]
  | add x y hx hy => simp [hx, hy]

noncomputable def μF : EF →ₗ[ℂ] F :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun (u : F) (v : Fᵐᵒᵖ) => u * v.unop)
      (fun u1 u2 v => add_mul u1 u2 v.unop)
      (fun c u v => smul_mul_assoc c u v.unop)
      (fun u v1 v2 => mul_add u v1.unop v2.unop)
      (fun c u v => mul_smul_comm c u v.unop))

@[simp] lemma μF_tmul (u : F) (v : Fᵐᵒᵖ) : μF (u ⊗ₜ[ℂ] v) = u * v.unop := rfl

lemma μF_tmul_mul (u : F) (v : Fᵐᵒᵖ) (z : EF) :
    μF ((u ⊗ₜ[ℂ] v) * z) = u * μF z * v.unop := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u' v' =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add x y hx hy =>
    simp [mul_add, hx, hy, mul_add, add_mul]

lemma μF_mul_eq_zero {z : EF} (hz : μF z = 0) (e : EF) : μF (e * z) = 0 := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [μF_tmul_mul, hz]
  | add x y hx hy => simp [add_mul, hx, hy]

noncomputable def μ0 : E0 →ₗ[ℂ] F := μF.comp φ.toLinearMap

@[simp] lemma μ0_tmul (p : P0) (q : P0ᵐᵒᵖ) : μ0 (p ⊗ₜ[ℂ] q) = π p * π q.unop := by
  simp [μ0, φ]

lemma μ0_mul_eq_zero {e' : E0} (h : μ0 e' = 0) (e : E0) : μ0 (e * e') = 0 := by
  change μF (φ (e * e')) = 0
  rw [map_mul]
  exact μF_mul_eq_zero h (φ e)

noncomputable def genL : Fin 6 → E0
  | 0 => a0 ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] MulOpposite.op a0
  | 1 => a1 ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] MulOpposite.op a1
  | 2 => b0 ⊗ₜ[ℂ] 1
  | 3 => 1 ⊗ₜ[ℂ] MulOpposite.op b0
  | 4 => b1 ⊗ₜ[ℂ] 1
  | 5 => 1 ⊗ₜ[ℂ] MulOpposite.op b1

noncomputable def L : Submodule E0 E0 := Submodule.span E0 (Set.range genL)

lemma genL_mem_L (i : Fin 6) : genL i ∈ L :=
  Submodule.subset_span ⟨i, rfl⟩

lemma μ0_genL (i : Fin 6) : μ0 (genL i) = 0 := by
  fin_cases i <;> simp [genL]

lemma mem_L_imp_μ0_eq_zero {e : E0} (he : e ∈ L) : μ0 e = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ he
  · rintro _ ⟨i, rfl⟩
    exact μ0_genL i
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro r x _ hx
    exact μ0_mul_eq_zero hx r

lemma E0_neg_add_cancel (x : E0) : -x + x = 0 :=
  @neg_add_cancel E0 TensorProduct.addCommGroup.toAddGroup x

lemma E0_add_neg_cancel (x : E0) : x + -x = 0 :=
  @add_neg_cancel E0 TensorProduct.addCommGroup.toAddGroup x

lemma E0_sub_eq_add_neg (x y : E0) : x - y = x + -y :=
  @sub_eq_add_neg E0 TensorProduct.addCommGroup.toSubNegMonoid x y

lemma E0_neg_unique {x y : E0} (h : x + y = 0) : x = -y := by
  have := congr_arg (· + -y) h
  simpa [add_assoc, E0_add_neg_cancel] using this

lemma E0_neg_mul (x y : E0) : (-x) * y = -(x * y) :=
  E0_neg_unique (by rw [← add_mul, E0_neg_add_cancel, zero_mul])

lemma E0_mul_neg (x y : E0) : x * (-y) = -(x * y) :=
  E0_neg_unique (by rw [← mul_add, E0_neg_add_cancel, mul_zero])

lemma E0_mul_sub (x y z : E0) : x * (y - z) = x * y - x * z := by
  rw [E0_sub_eq_add_neg, mul_add, E0_mul_neg, ← E0_sub_eq_add_neg]

lemma E0_neg_one_mul (x : E0) : (-1 : E0) * x = -x := by
  rw [E0_neg_mul, one_mul]

lemma E0_sub_zero (x : E0) : x - 0 = x := by
  rw [E0_sub_eq_add_neg, show -(0 : E0) = 0 from E0_neg_unique (add_zero 0), add_zero]

lemma E0_neg_sub (x y : E0) : -(x - y) = y - x := by
  symm
  apply E0_neg_unique
  rw [E0_sub_eq_add_neg, E0_sub_eq_add_neg]
  calc y + -x + (x + -y) = (y + -y) + (-x + x) := by ac_rfl
    _ = 0 := by rw [E0_add_neg_cancel, E0_neg_add_cancel, add_zero]

lemma E0_sub_sub_cancel (x y : E0) : x - (x - y) = y := by
  rw [E0_sub_eq_add_neg, E0_neg_sub, E0_sub_eq_add_neg]
  calc x + (y + -x) = (x + -x) + y := by ac_rfl
    _ = y := by rw [E0_add_neg_cancel, zero_add]

lemma E0_sum_neg {ι : Type*} (s : Finset ι) (f : ι → E0) :
    ∑ i ∈ s, -f i = -(∑ i ∈ s, f i) :=
  E0_neg_unique (by rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun i _ => E0_neg_add_cancel _)

lemma mul_mem_L (r : E0) {x : E0} (hx : x ∈ L) : r * x ∈ L :=
  L.smul_mem r hx

lemma neg_mem_L {x : E0} (hx : x ∈ L) : -x ∈ L := by
  have h := mul_mem_L (-1) hx
  rwa [E0_neg_one_mul] at h

lemma sub_mem_L {x y : E0} (hx : x ∈ L) (hy : y ∈ L) : x - y ∈ L := by
  rw [E0_sub_eq_add_neg]
  exact L.add_mem hx (neg_mem_L hy)

lemma tmul_op_sub_mul_tmul_one_mem_L (p q : P0) :
    p ⊗ₜ[ℂ] MulOpposite.op q - (p * q) ⊗ₜ[ℂ] 1 ∈ L := by
  rcases RingQuot.mkAlgHom_surjective ℂ (preprojRel ℂ s0 t0) q with ⟨x, rfl⟩
  change p ⊗ₜ[ℂ] MulOpposite.op (mkP x) - (p * mkP x) ⊗ₜ[ℂ] 1 ∈ L
  revert p
  induction x using FreeAlgebra.induction with
    | grade0 c =>
      intro p
      have h1 : mkP (algebraMap ℂ _ c) = algebraMap ℂ P0 c := AlgHom.commutes mkP c
      rw [h1]
      have h2 : p ⊗ₜ[ℂ] MulOpposite.op (algebraMap ℂ P0 c) =
          (p * algebraMap ℂ P0 c) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) := by
        rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_smul_comm, mul_one]
      rw [h2, sub_self]
      exact L.zero_mem
    | grade1 g =>
      intro p
      rcases g with u | (i | i)
      · fin_cases u
        change p ⊗ₜ[ℂ] MulOpposite.op ev - (p * ev) ⊗ₜ[ℂ] 1 ∈ L
        rw [ev_eq_one, MulOpposite.op_one, mul_one, sub_self]
        exact L.zero_mem
      · fin_cases i
        · change p ⊗ₜ[ℂ] MulOpposite.op a0 - (p * a0) ⊗ₜ[ℂ] 1 ∈ L
          have h := mul_mem_L (-(p ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ))) (genL_mem_L 0)
          rw [genL, E0_neg_mul, E0_mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, E0_neg_sub] at h
          exact h
        · change p ⊗ₜ[ℂ] MulOpposite.op a1 - (p * a1) ⊗ₜ[ℂ] 1 ∈ L
          have h := mul_mem_L (-(p ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ))) (genL_mem_L 1)
          rw [genL, E0_neg_mul, E0_mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, E0_neg_sub] at h
          exact h
      · fin_cases i
        · change p ⊗ₜ[ℂ] MulOpposite.op b0 - (p * b0) ⊗ₜ[ℂ] 1 ∈ L
          have h1 : p ⊗ₜ[ℂ] MulOpposite.op b0 ∈ L := by
            have := mul_mem_L (p ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) (genL_mem_L 3)
            simpa [genL, Algebra.TensorProduct.tmul_mul_tmul] using this
          have h2 : (p * b0) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) ∈ L := by
            have := mul_mem_L (p ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) (genL_mem_L 2)
            simpa [genL, Algebra.TensorProduct.tmul_mul_tmul] using this
          exact sub_mem_L h1 h2
        · change p ⊗ₜ[ℂ] MulOpposite.op b1 - (p * b1) ⊗ₜ[ℂ] 1 ∈ L
          have h1 : p ⊗ₜ[ℂ] MulOpposite.op b1 ∈ L := by
            have := mul_mem_L (p ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) (genL_mem_L 5)
            simpa [genL, Algebra.TensorProduct.tmul_mul_tmul] using this
          have h2 : (p * b1) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) ∈ L := by
            have := mul_mem_L (p ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) (genL_mem_L 4)
            simpa [genL, Algebra.TensorProduct.tmul_mul_tmul] using this
          exact sub_mem_L h1 h2
    | mul x y hx hy =>
      intro p
      rw [map_mul, MulOpposite.op_mul, ← mul_assoc]
      have h1 : p ⊗ₜ[ℂ] (MulOpposite.op (mkP y) * MulOpposite.op (mkP x)) -
          (p * mkP x) ⊗ₜ[ℂ] MulOpposite.op (mkP y) ∈ L := by
        have h := mul_mem_L ((1 : P0) ⊗ₜ[ℂ] MulOpposite.op (mkP y)) (hx p)
        rw [E0_mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, one_mul, mul_one] at h
        exact h
      have h2 := hy (p * mkP x)
      have h3 := L.add_mem h1 h2
      simpa [sub_add_sub_cancel] using h3
    | add x y hx hy =>
      intro p
      rw [map_add, MulOpposite.op_add, TensorProduct.tmul_add, mul_add, TensorProduct.add_tmul]
      have h := L.add_mem (hx p) (hy p)
      convert h using 1
      abel

lemma sub_σ_π_tmul_one_mem_L (p : P0) :
    (p - σ (π p)) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) ∈ L := by
  rcases RingQuot.mkAlgHom_surjective ℂ (preprojRel ℂ s0 t0) p with ⟨x, rfl⟩
  change (mkP x - σ (π (mkP x))) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) ∈ L
  induction x using FreeAlgebra.induction with
    | grade0 c =>
      have h1 : mkP (algebraMap ℂ _ c) = algebraMap ℂ P0 c := AlgHom.commutes mkP c
      rw [h1, AlgHom.commutes, AlgHom.commutes, sub_self, TensorProduct.zero_tmul]
      exact L.zero_mem
    | grade1 g =>
      rcases g with u | (i | i)
      · fin_cases u
        change (ev - σ (π ev)) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) ∈ L
        rw [ev_eq_one, map_one, map_one, sub_self, TensorProduct.zero_tmul]
        exact L.zero_mem
      · fin_cases i
        · change (a0 - σ (π a0)) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) ∈ L
          simp [σ]
        · change (a1 - σ (π a1)) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) ∈ L
          simp [σ]
      · fin_cases i
        · change (b0 - σ (π b0)) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) ∈ L
          simpa [genL] using genL_mem_L 2
        · change (b1 - σ (π b1)) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) ∈ L
          simpa [genL] using genL_mem_L 4
    | mul x y hx hy =>
      rw [map_mul, map_mul, map_mul]
      set px := mkP x
      set py := mkP y
      have hsplit : px * py - σ (π px) * σ (π py) =
          (px - σ (π px)) * py + σ (π px) * (py - σ (π py)) := by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]
      rw [hsplit, TensorProduct.add_tmul]
      apply L.add_mem
      · have h1 : (px - σ (π px)) ⊗ₜ[ℂ] MulOpposite.op py ∈ L := by
          have := mul_mem_L ((1 : P0) ⊗ₜ[ℂ] MulOpposite.op py) hx
          simpa [Algebra.TensorProduct.tmul_mul_tmul] using this
        have h2 := tmul_op_sub_mul_tmul_one_mem_L (px - σ (π px)) py
        have h3 := sub_mem_L h1 h2
        rwa [E0_sub_sub_cancel] at h3
      · have := mul_mem_L (σ (π px) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) hy
        simpa [Algebra.TensorProduct.tmul_mul_tmul] using this
    | add x y hx hy =>
      rw [map_add, map_add, map_add]
      have hsplit : mkP x + mkP y - (σ (π (mkP x)) + σ (π (mkP y))) =
          (mkP x - σ (π (mkP x))) + (mkP y - σ (π (mkP y))) := by abel
      rw [hsplit, TensorProduct.add_tmul]
      exact L.add_mem hx hy

lemma sub_σ_μ0_mem_L (e : E0) : e - σ (μ0 e) ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ) ∈ L := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    induction q using MulOpposite.rec' with | h q =>
    simp only [μ0_tmul, MulOpposite.unop_op]
    have h1 := tmul_op_sub_mul_tmul_one_mem_L p q
    have h2 := sub_σ_π_tmul_one_mem_L (p * q)
    rw [map_mul] at h2
    have h3 := L.add_mem h1 h2
    simpa [TensorProduct.sub_tmul, sub_add_sub_cancel] using h3
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.add_tmul]
    have h := L.add_mem hx hy
    convert h using 1
    abel

lemma μ0_eq_zero_imp_mem_L {e : E0} (he : μ0 e = 0) : e ∈ L := by
  have h := sub_σ_μ0_mem_L e
  rw [he, map_zero, TensorProduct.zero_tmul, E0_sub_zero] at h
  exact h

noncomputable def w0 : W := FreeMonoid.of true * FreeMonoid.of true
noncomputable def a0sq : P0 := a0 * a0

lemma π_a0sq : π a0sq = MonoidAlgebra.single w0 1 := by
  simp [a0sq, w0, MonoidAlgebra.single_mul_single]

noncomputable def ψ : EF →ₗ[ℂ] F :=
  μF.comp (LinearMap.mulRight ℂ (MonoidAlgebra.single w0 1 ⊗ₜ[ℂ] (1 : Fᵐᵒᵖ)))

lemma ψ_apply (z : EF) : ψ z = μF (z * (MonoidAlgebra.single w0 1 ⊗ₜ[ℂ] (1 : Fᵐᵒᵖ))) := rfl

lemma ψ_tmul (u : F) (v : Fᵐᵒᵖ) :
    ψ (u ⊗ₜ[ℂ] v) = u * MonoidAlgebra.single w0 1 * v.unop := by
  simp [ψ_apply, Algebra.TensorProduct.tmul_mul_tmul]

lemma ψ_φ (e : E0) : ψ (φ e) = μ0 (e * (a0sq ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ))) := by
  change μF (φ e * (MonoidAlgebra.single w0 1 ⊗ₜ[ℂ] 1)) = μF (φ (e * (a0sq ⊗ₜ[ℂ] 1)))
  rw [map_mul φ]
  congr 2
  simp [φ, π_a0sq]

noncomputable def fMap : (Fin 7 → E0) →ₗ[E0] (Fin 1 → E0) where
  toFun v _ := v 0 * (a0sq ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) + ∑ i : Fin 6, v i.succ * genL i
  map_add' v w := by
    ext _
    simp [add_mul, Finset.sum_add_distrib]
    abel
  map_smul' r v := by
    ext _
    simp [smul_eq_mul, mul_add, mul_assoc, Finset.mul_sum]

lemma ker_fMap_proj_mem {v : Fin 7 → E0} (hv : v ∈ LinearMap.ker fMap) :
    ψ (φ (v 0)) = 0 := by
  have h0 : v 0 * (a0sq ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) + ∑ i : Fin 6, v i.succ * genL i = 0 :=
    congr_fun hv 0
  have hmem : v 0 * (a0sq ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) ∈ L := by
    have hsum : ∑ i : Fin 6, v i.succ * genL i ∈ L :=
      L.sum_mem fun i _ => mul_mem_L (v i.succ) (genL_mem_L i)
    have hneg := neg_mem_L hsum
    have heq : -(∑ i : Fin 6, v i.succ * genL i) = v 0 * (a0sq ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) :=
      (E0_neg_unique h0).symm
    rwa [heq] at hneg
  rw [ψ_φ]
  exact mem_L_imp_μ0_eq_zero hmem

lemma ker_ψ_lift {z : EF} (hz : ψ z = 0) :
    ∃ v ∈ LinearMap.ker fMap, φ (v 0) = z := by
  have hμ : μ0 (σE z * (a0sq ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ))) = 0 := by
    rw [← ψ_φ, φ_σE, hz]
  have hmem : σE z * (a0sq ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) ∈ L := μ0_eq_zero_imp_mem_L hμ
  rw [L, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨Fin.cons (σE z) (fun i => -c i), ?_, ?_⟩
  · ext _
    change σE z * (a0sq ⊗ₜ[ℂ] (1 : P0ᵐᵒᵖ)) + ∑ i : Fin 6, (-c i) * genL i = 0
    have hneg : ∑ i : Fin 6, (-c i) * genL i = -(∑ i : Fin 6, c i * genL i) := by
      rw [show (∑ i : Fin 6, (-c i) * genL i) = ∑ i : Fin 6, -(c i * genL i) from
        Finset.sum_congr rfl fun i _ => E0_neg_mul _ _]
      exact E0_sum_neg _ _
    rw [hneg, ← hc]
    simp only [smul_eq_mul]
    exact E0_add_neg_cancel _
  · simp [φ_σE]

noncomputable def coeff (a b : W) : EF →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun (u : F) (v : Fᵐᵒᵖ) => u.coeff a * v.unop.coeff b)
      (fun u1 u2 v => by simp [add_mul])
      (fun c u v => by simp [mul_assoc])
      (fun u v1 v2 => by simp [mul_add])
      (fun c u v => by simp [mul_left_comm]))

@[simp] lemma coeff_tmul (a b : W) (u : F) (v : Fᵐᵒᵖ) :
    coeff a b (u ⊗ₜ[ℂ] v) = u.coeff a * v.unop.coeff b := rfl

lemma exists_deg_bound (z : EF) :
    ∃ D : ℕ, ∀ a b : W, coeff a b z ≠ 0 →
      (FreeMonoid.toList a).length ≤ D ∧ (FreeMonoid.toList b).length ≤ D := by
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, fun _ _ h => by simp at h⟩
  | tmul u v =>
    refine ⟨max (u.coeff.support.sup fun w => (FreeMonoid.toList w).length)
        (v.unop.coeff.support.sup fun w => (FreeMonoid.toList w).length), ?_⟩
    intro a b h
    simp only [coeff_tmul, ne_eq, mul_eq_zero, not_or] at h
    have ha : a ∈ u.coeff.support := Finsupp.mem_support_iff.mpr h.1
    have hb : b ∈ v.unop.coeff.support := Finsupp.mem_support_iff.mpr h.2
    exact ⟨le_trans (Finset.le_sup (f := fun w => (FreeMonoid.toList w).length) ha) (le_max_left _ _),
      le_trans (Finset.le_sup (f := fun w => (FreeMonoid.toList w).length) hb) (le_max_right _ _)⟩
  | add x y hx hy =>
    obtain ⟨Dx, hDx⟩ := hx
    obtain ⟨Dy, hDy⟩ := hy
    refine ⟨max Dx Dy, fun a b h => ?_⟩
    rw [map_add] at h
    by_cases hx0 : coeff a b x = 0
    · rw [hx0, zero_add] at h
      have := hDy a b h
      exact ⟨le_trans this.1 (le_max_right _ _), le_trans this.2 (le_max_right _ _)⟩
    · have := hDx a b hx0
      exact ⟨le_trans this.1 (le_max_left _ _), le_trans this.2 (le_max_left _ _)⟩

lemma mul_eq_one_iff_W (a b : W) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have hl : FreeMonoid.toList a ++ FreeMonoid.toList b = [] := by
      simpa using congr_arg FreeMonoid.toList h
    rw [List.append_eq_nil_iff] at hl
    exact ⟨FreeMonoid.toList.injective hl.1, FreeMonoid.toList.injective hl.2⟩
  · rintro ⟨rfl, rfl⟩
    simp

lemma mul_left_cancel_W (u c c' : W) : u * c = u * c' ↔ c = c' := by
  constructor
  · intro h
    have hl : FreeMonoid.toList u ++ FreeMonoid.toList c =
        FreeMonoid.toList u ++ FreeMonoid.toList c' := by
      simpa using congr_arg FreeMonoid.toList h
    exact FreeMonoid.toList.injective (List.append_cancel_left hl)
  · rintro rfl; rfl

lemma coeff_single_mul_of_ne_one (a u v : W) (hv : v ≠ 1) (g : EF) :
    coeff a 1 ((MonoidAlgebra.single u 1 ⊗ₜ[ℂ] MulOpposite.op (MonoidAlgebra.single v 1)) * g) = 0 := by
  induction g using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    induction q using MulOpposite.rec' with | h q =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, coeff_tmul, MulOpposite.unop_op]
    suffices h : (q * MonoidAlgebra.single v 1).coeff 1 = 0 by simp [h]
    rw [← q.sum_coeff_single, Finsupp.sum, Finset.sum_mul, MonoidAlgebra.coeff_sum,
      Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro d _
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
    have hne : d * v ≠ 1 := fun h => hv ((mul_eq_one_iff_W d v).mp h).2
    simp [hne]
  | add x y hx hy => simp [mul_add, hx, hy]

lemma coeff_single_mul_one_of_eq (u c : W) (g : EF) :
    coeff (u * c) 1 ((MonoidAlgebra.single u 1 ⊗ₜ[ℂ] (1 : Fᵐᵒᵖ)) * g) = coeff c 1 g := by
  induction g using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    induction q using MulOpposite.rec' with | h q =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, coeff_tmul, coeff_tmul, MulOpposite.unop_op]
    congr 1
    conv_lhs => rw [← p.sum_coeff_single, Finsupp.sum, Finset.mul_sum, MonoidAlgebra.coeff_sum,
      Finsupp.finset_sum_apply]
    rw [Finset.sum_eq_single c]
    · simp [MonoidAlgebra.single_mul_single]
    · intro b _ hbc
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
      have hne : u * b ≠ u * c := fun h => hbc ((mul_left_cancel_W u b c).mp h)
      simp [hne]
    · intro hc
      have hc0 : p.coeff c = 0 := Finsupp.notMem_support_iff.mp hc
      simp [hc0]
  | add x y hx hy => simp [mul_add, hx, hy]

lemma coeff_single_mul_one_of_not_prefix (a u : W) (hnot : ∀ c : W, u * c ≠ a) (g : EF) :
    coeff a 1 ((MonoidAlgebra.single u 1 ⊗ₜ[ℂ] (1 : Fᵐᵒᵖ)) * g) = 0 := by
  induction g using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    induction q using MulOpposite.rec' with | h q =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, coeff_tmul, MulOpposite.unop_op]
    suffices h : (MonoidAlgebra.single u 1 * p).coeff a = 0 by simp [h]
    rw [← p.sum_coeff_single, Finsupp.sum, Finset.mul_sum, MonoidAlgebra.coeff_sum,
      Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro c _
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
    simp [hnot c]
  | add x y hx hy => simp [mul_add, hx, hy]

lemma unique_w0_occurrence {c a b : W} (hc : ∀ x ∈ FreeMonoid.toList c, x = false)
    (h : a * w0 * b = c * w0) : a = c ∧ b = 1 := by
  have hl : FreeMonoid.toList a ++ [true, true] ++ FreeMonoid.toList b =
      FreeMonoid.toList c ++ [true, true] := by
    simpa [w0, List.append_assoc] using congr_arg FreeMonoid.toList h
  have hlen : (FreeMonoid.toList a).length + 2 + (FreeMonoid.toList b).length =
      (FreeMonoid.toList c).length + 2 := by
    have := congr_arg List.length hl
    simp at this
    omega
  have hge : (FreeMonoid.toList c).length ≤ (FreeMonoid.toList a).length := by
    by_contra hlt
    push_neg at hlt
    have hget1 : (FreeMonoid.toList a ++ [true, true] ++ FreeMonoid.toList b)[(FreeMonoid.toList a).length]? = some true := by
      rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
      simp
    have hget2 : (FreeMonoid.toList c ++ [true, true])[(FreeMonoid.toList a).length]? =
        (FreeMonoid.toList c)[(FreeMonoid.toList a).length]? := by
      rw [List.getElem?_append_left hlt]
    rw [hl] at hget1
    rw [hget2] at hget1
    have hmem : true ∈ FreeMonoid.toList c := List.mem_of_getElem? hget1
    have hfalse := hc true hmem
    cases hfalse
  have hb0 : (FreeMonoid.toList b).length = 0 := by omega
  have hbnil : FreeMonoid.toList b = [] := List.eq_nil_of_length_eq_zero hb0
  have hb1 : b = 1 := FreeMonoid.toList.injective hbnil
  rw [hbnil, List.append_nil] at hl
  have ha : a = c := FreeMonoid.toList.injective (List.append_cancel_right hl)
  exact ⟨ha, hb1⟩

lemma ψ_coeff_eq_coeff (c : W) (hc : ∀ x ∈ FreeMonoid.toList c, x = false) (g : EF) :
    (ψ g).coeff (c * w0) = coeff c 1 g := by
  induction g using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    induction q using MulOpposite.rec' with | h q =>
    rw [ψ_tmul, coeff_tmul, MulOpposite.unop_op]
    conv_lhs => rw [← p.sum_coeff_single, ← q.sum_coeff_single, Finsupp.sum, Finsupp.sum]
    simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
      MonoidAlgebra.single_mul_single]
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro a _ hac
        rw [MonoidAlgebra.coeff_single]
        have hne : a * w0 ≠ c * w0 := fun h => hac (mul_right_cancel h)
        simp [hne]
      · intro hc_not
        have hc0 : p.coeff c = 0 := Finsupp.notMem_support_iff.mp hc_not
        simp [hc0]
    · intro b _ hb1
      apply Finset.sum_eq_zero
      intro a _
      rw [MonoidAlgebra.coeff_single]
      have hne : a * w0 * b ≠ c * w0 := fun h => hb1 (unique_w0_occurrence hc h).2
      simp [hne]
    · intro h1
      have h10 : q.coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1
      simp [h10]
  | add x y hx hy => simp [hx, hy]

lemma suffix_replicate_false {D : ℕ} {u c : W}
    (h : u * c = w0 * FreeMonoid.ofList (List.replicate (D + 1) false))
    (hlen : (FreeMonoid.toList c).length ≤ D) :
    ∀ x ∈ FreeMonoid.toList c, x = false := by
  have hl : FreeMonoid.toList u ++ FreeMonoid.toList c =
      [true, true] ++ List.replicate (D + 1) false := by
    simpa [w0] using congr_arg FreeMonoid.toList h
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hlen_eq : (FreeMonoid.toList u).length + (FreeMonoid.toList c).length = D + 3 := by
    have := congr_arg List.length hl
    simp at this
    omega
  have hu_ge : 2 ≤ (FreeMonoid.toList u).length := by omega
  have hidx : (FreeMonoid.toList u).length + k < ([true, true] ++ List.replicate (D + 1) false).length := by
    simp
    omega
  have hget : (FreeMonoid.toList u ++ FreeMonoid.toList c)[(FreeMonoid.toList u).length + k]'(by simp; omega) =
      ([true, true] ++ List.replicate (D + 1) false)[(FreeMonoid.toList u).length + k]'hidx := by
    simp [hl]
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at hget
  simp only [Nat.add_sub_cancel_left] at hget
  rw [List.getElem_append_right (by simp; omega)] at hget
  simpa using hget

lemma coeff_mul_ker_eq_zero {D : ℕ} {g : EF} (hg : ψ g = 0)
    (hdeg : ∀ a b : W, coeff a b g ≠ 0 →
      (FreeMonoid.toList a).length ≤ D ∧ (FreeMonoid.toList b).length ≤ D)
    (e : EF) :
    coeff (w0 * FreeMonoid.ofList (List.replicate (D + 1) false)) 1 (e * g) = 0 := by
  set target := w0 * FreeMonoid.ofList (List.replicate (D + 1) false)
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    induction q using MulOpposite.rec' with | h q =>
    have hq_sum : MulOpposite.op q = ∑ v ∈ q.coeff.support, MulOpposite.op (MonoidAlgebra.single v (q.coeff v)) := by
      conv_lhs => rw [← q.sum_coeff_single]
      rw [Finsupp.sum]
      exact map_sum MulOpposite.opAddEquiv _ _
    rw [← p.sum_coeff_single, Finsupp.sum, hq_sum]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    intro u _
    have hsmul : (MonoidAlgebra.single u (p.coeff u) ⊗ₜ[ℂ]
        MulOpposite.op (MonoidAlgebra.single v (q.coeff v))) * g =
        (p.coeff u * q.coeff v) •
          ((MonoidAlgebra.single u 1 ⊗ₜ[ℂ] MulOpposite.op (MonoidAlgebra.single v 1)) * g) := by
      have hp : MonoidAlgebra.single u (p.coeff u) = p.coeff u • MonoidAlgebra.single u 1 := by
        simp [MonoidAlgebra.smul_single]
      have hq : MonoidAlgebra.single v (q.coeff v) = q.coeff v • MonoidAlgebra.single v 1 := by
        simp [MonoidAlgebra.smul_single]
      rw [hp, hq, MulOpposite.op_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        smul_smul, smul_mul_assoc, mul_comm (q.coeff v)]
    rw [hsmul, map_smul]
    suffices h0 : coeff target 1
        ((MonoidAlgebra.single u 1 ⊗ₜ[ℂ] MulOpposite.op (MonoidAlgebra.single v 1)) * g) = 0 by
      simp [h0]
    by_cases hv : v = 1
    · subst hv
      have hop1 : MulOpposite.op (MonoidAlgebra.single (1 : W) (1 : ℂ)) = 1 := rfl
      rw [hop1]
      by_cases hpref : ∃ c : W, u * c = target
      · obtain ⟨c, hc⟩ := hpref
        rw [← hc, coeff_single_mul_one_of_eq]
        by_contra hne
        have hlen := (hdeg c 1 hne).1
        have hfalse := suffix_replicate_false hc hlen
        have hψ := ψ_coeff_eq_coeff c hfalse g
        rw [hg] at hψ
        exact hne (by simpa using hψ.symm)
      · push_neg at hpref
        exact coeff_single_mul_one_of_not_prefix target u hpref g
    · exact coeff_single_mul_of_ne_one target u v hv g
  | add x y hx hy => simp [add_mul, hx, hy]

lemma not_fg_ker_fMap : ¬ (LinearMap.ker fMap).FG := by
  rintro ⟨s, hs⟩
  have hbound : ∀ v ∈ s, ∃ D : ℕ, ∀ a b : W, coeff a b (φ (v 0)) ≠ 0 →
      (FreeMonoid.toList a).length ≤ D ∧ (FreeMonoid.toList b).length ≤ D :=
    fun v _ => exists_deg_bound (φ (v 0))
  choose Dfun hDfun using hbound
  let D : ℕ := s.attach.sup fun v => Dfun v.1 v.2
  let yn : W := FreeMonoid.ofList (List.replicate (D + 1) false)
  let zn : EF := MonoidAlgebra.single (w0 * yn) 1 ⊗ₜ[ℂ] (1 : Fᵐᵒᵖ) -
    (1 : F) ⊗ₜ[ℂ] MulOpposite.op (MonoidAlgebra.single (yn * w0) 1)
  have hψzn : ψ zn = 0 := by
    simp [zn, ψ_tmul, MonoidAlgebra.single_mul_single, mul_assoc]
  obtain ⟨v, hv_ker, hv0⟩ := ker_ψ_lift hψzn
  have hv_span : v ∈ Submodule.span E0 (s : Set (Fin 7 → E0)) := by
    rw [hs]
    exact hv_ker
  rw [Submodule.mem_span_finset] at hv_span
  obtain ⟨r, hr⟩ := hv_span
  have hzn_eq : zn = ∑ u ∈ s, φ (r u) * φ (u 0) := by
    rw [← hv0, ← hr.2]
    simp [Finset.sum_apply, smul_eq_mul, map_sum, map_mul]
  have hcoeff_zero : coeff (w0 * yn) 1 zn = 0 := by
    rw [hzn_eq, map_sum]
    apply Finset.sum_eq_zero
    intro u hu
    have hu_ker : u ∈ LinearMap.ker fMap := by
      rw [← hs]
      exact Submodule.subset_span hu
    have hψu : ψ (φ (u 0)) = 0 := ker_fMap_proj_mem hu_ker
    have hdegu : ∀ a b : W, coeff a b (φ (u 0)) ≠ 0 →
        (FreeMonoid.toList a).length ≤ D ∧ (FreeMonoid.toList b).length ≤ D := by
      intro a b hab
      have h1 := hDfun u hu a b hab
      have hle : Dfun u hu ≤ D :=
        Finset.le_sup (f := fun x : {x // x ∈ s} => Dfun x.1 x.2) (Finset.mem_attach s ⟨u, hu⟩)
      exact ⟨le_trans h1.1 hle, le_trans h1.2 hle⟩
    exact coeff_mul_ker_eq_zero hψu hdegu (φ (r u))
  have hcoeff_one : coeff (w0 * yn) 1 zn = 1 := by
    have hne : (1 : W) ≠ w0 * yn := by
      intro h
      have := congr_arg (fun w => (FreeMonoid.toList w).length) h
      simp [w0, yn] at this
    simp [zn, MonoidAlgebra.one_def, hne]
  rw [hcoeff_one] at hcoeff_zero
  exact one_ne_zero hcoeff_zero

end OMA.P_mo_156569

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156569.main) := by
  intro hmain
  have hconn : IsConnectedQuiver OMA.P_mo_156569.s0 OMA.P_mo_156569.t0 :=
    ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  have hnonDynkin : IsNonDynkin OMA.P_mo_156569.s0 OMA.P_mo_156569.t0 := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congr_fun h 0
      norm_num at this
    · simp
  have hfg := hmain ℂ 1 2 OMA.P_mo_156569.s0 OMA.P_mo_156569.t0
    hconn hnonDynkin 7 1 OMA.P_mo_156569.fMap
  exact OMA.P_mo_156569.not_fg_ker_fMap hfg
