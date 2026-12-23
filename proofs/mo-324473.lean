import OMAStatements.S_mo_324473
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.X223w2A
open OMA.S_mo_324473

section P1
variable {R Γ M : Type} [CommRing R] [Ring Γ] [Algebra R Γ] [AddCommGroup M] [Module R M]

def rhoD (χ : Γ →ₗ[R] Γ) (ρ : M →ₗ[R] Γ ⊗[R] M) (k : ℕ) (e : Fin k → M)
    (φ : Fin k → (M →ₗ[R] R)) : (M →ₗ[R] R) →ₗ[R] Γ ⊗[R] (M →ₗ[R] R) where
  toFun f := ∑ i : Fin k, TensorProduct.map χ (f.smulRight (φ i)) (ρ (e i))
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (f + g).smulRight (φ i) = f.smulRight (φ i) + g.smulRight (φ i) := by
      ext x y; simp [add_smul]
    rw [this, TensorProduct.map_add_right, LinearMap.add_apply]
  map_smul' r f := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (r • f).smulRight (φ i) = r • f.smulRight (φ i) := by
      ext x y; simp [smul_smul]
    rw [this, TensorProduct.map_smul_right, LinearMap.smul_apply]
    rfl

lemma counit_aux (ε : Γ →ₐ[R] R) (χ : Γ →ₗ[R] Γ) (hε : ∀ γ : Γ, ε (χ γ) = ε γ)
    (f : M →ₗ[R] R) (ψ : M →ₗ[R] R) (t : Γ ⊗[R] M) :
    (TensorProduct.lid R (M →ₗ[R] R)) ((LinearMap.rTensor (M →ₗ[R] R) ε.toLinearMap)
      (TensorProduct.map χ (f.smulRight ψ) t)) =
      (f ((TensorProduct.lid R M) ((LinearMap.rTensor M ε.toLinearMap) t))) • ψ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul γ m => simp [hε, smul_smul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]

def Kmap (χ : Γ →ₗ[R] Γ) (f : M →ₗ[R] R) : Γ ⊗[R] M →ₗ[R] Γ :=
  (TensorProduct.rid R Γ).toLinearMap.comp (TensorProduct.map χ f)

lemma Kmap_tmul (χ : Γ →ₗ[R] Γ) (f : M →ₗ[R] R) (γ : Γ) (m : M) :
    Kmap χ f (γ ⊗ₜ m) = f m • χ γ := by simp [Kmap]

def Qmap (ψ : M →ₗ[R] R) : Γ ⊗[R] M →ₗ[R] Γ :=
  (TensorProduct.rid R Γ).toLinearMap.comp (LinearMap.lTensor Γ ψ)

lemma Qmap_tmul (ψ : M →ₗ[R] R) (γ : Γ) (m : M) : Qmap ψ (γ ⊗ₜ m) = ψ m • γ := by
  simp [Qmap]

lemma pair_aux (χ : Γ →ₗ[R] Γ) (f ψ : M →ₗ[R] R) (s t : Γ ⊗[R] M) :
    evalPairΓ R Γ M (TensorProduct.map χ (f.smulRight ψ) t) s = Qmap ψ s * Kmap χ f t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  | tmul γ m =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_mul]
    | tmul a m' =>
      rw [TensorProduct.map_tmul, Qmap_tmul, Kmap_tmul]
      simp only [evalPairΓ, evalPairAt, TensorProduct.lift.tmul, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

lemma sum_aux (χ : Γ →ₗ[R] Γ) (f : M →ₗ[R] R) (ρ : M →ₗ[R] Γ ⊗[R] M) (k : ℕ) (e : Fin k → M)
    (φ : Fin k → (M →ₗ[R] R)) (hb : IsDualBasis R M k e φ) (s : Γ ⊗[R] M) :
    ∑ i : Fin k, Qmap (φ i) s * Kmap χ f (ρ (e i)) =
      LinearMap.mul' R Γ (LinearMap.lTensor Γ ((Kmap χ f).comp ρ) s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, Finset.sum_add_distrib, hx, hy]
  | tmul a m' =>
    simp only [Qmap_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, LinearMap.comp_apply]
    conv_rhs => rw [← hb m']
    simp only [map_sum, map_smul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

lemma anti_aux (ε : Γ →ₐ[R] R) (Δ : Γ →ₗ[R] Γ ⊗[R] Γ) (χ : Γ →ₗ[R] Γ)
    (hA : ∀ γ : Γ, (mulLin R Γ) ((LinearMap.lTensor Γ χ) (Δ γ)) = (ε γ) • (1 : Γ))
    (f : M →ₗ[R] R) (t : Γ ⊗[R] M) :
    LinearMap.mul' R Γ (LinearMap.lTensor Γ (Kmap χ f)
      ((TensorProduct.assoc R Γ Γ M) (LinearMap.rTensor M Δ t))) =
      (f ((TensorProduct.lid R M) ((LinearMap.rTensor M ε.toLinearMap) t))) • (1 : Γ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]
  | tmul γ m =>
    have key : ∀ u : Γ ⊗[R] Γ, LinearMap.mul' R Γ (LinearMap.lTensor Γ (Kmap χ f)
        ((TensorProduct.assoc R Γ Γ M) (u ⊗ₜ m))) = f m • mulLin R Γ (LinearMap.lTensor Γ χ u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]
      | tmul a b =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, Kmap_tmul,
          LinearMap.mul'_apply, mulLin, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
          mul_smul_comm]
        simp
    rw [LinearMap.rTensor_tmul, key, hA]
    simp [smul_smul, mul_comm]

end P1

section P2
variable {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

def toDual (ev : B ⊗[R] A →ₗ[R] R) : B →ₗ[R] (A →ₗ[R] R) := (TensorProduct.mk R B A).compr₂ ev

def toB (coev : R →ₗ[R] A ⊗[R] B) (g : A →ₗ[R] R) : B :=
  TensorProduct.lid R B (LinearMap.rTensor B g (coev 1))

lemma l1 (ev : B ⊗[R] A →ₗ[R] R) (b : B) (t : A ⊗[R] B) :
    TensorProduct.lid R B (LinearMap.rTensor B ev ((TensorProduct.assoc R B A B).symm (b ⊗ₜ t)))
      = TensorProduct.lid R B (LinearMap.rTensor B (toDual ev b) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul a b' => simp [toDual]

lemma l2 (ev : B ⊗[R] A →ₗ[R] R) (g : A →ₗ[R] R) (a : A) (t : A ⊗[R] B) :
    g (TensorProduct.rid R A (LinearMap.lTensor A ev ((TensorProduct.assoc R A B A) (t ⊗ₜ a))))
      = ev (TensorProduct.lid R B (LinearMap.rTensor B g t) ⊗ₜ a) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul a' b =>
    simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.rid_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
    rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul, mul_comm]

lemma dual_equiv (ev : B ⊗[R] A →ₗ[R] R) (coev : R →ₗ[R] A ⊗[R] B)
    (h : IsDualPair R A B ev coev) : Nonempty (B ≃ₗ[R] (A →ₗ[R] R)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨LinearEquiv.ofBijective (toDual ev) ⟨?_, ?_⟩⟩
  · have hl : ∀ b, toB coev (toDual ev b) = b := by
      intro b
      have := LinearMap.congr_fun h1 b
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
        LinearMap.lTensor_tmul, LinearMap.id_apply] at this
      rw [l1] at this
      exact this
    exact Function.LeftInverse.injective hl
  · intro g
    refine ⟨toB coev g, ?_⟩
    ext a
    have := LinearMap.congr_fun h2 a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
      LinearMap.rTensor_tmul, LinearMap.id_apply] at this
    have h3 := l2 ev g a (coev 1)
    rw [this] at h3
    rw [h3]
    rfl

end P2

theorem result : type_of% @OMA.S_mo_324473.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R Γ M _ _ _ _ _ ε Δ χ ρ k e φ hA hc hco hb
    refine ⟨rhoD χ ρ k e φ, ?_, ?_, ?_, ?_⟩
    · intro f
      ext x
      simp only [rhoD, LinearMap.coe_mk, AddHom.coe_mk, map_sum, counit_aux ε χ hA.2,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      conv_rhs => rw [← hb x]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc, mul_comm]
    · intro f x
      simp only [rhoD, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.sum_apply, pair_aux]
      rw [sum_aux χ f ρ k e φ hb, LinearMap.lTensor_comp, LinearMap.comp_apply, ← hco x]
      erw [anti_aux ε Δ χ hA.1, hc]
    · ext f x
      simp [leftTriangle, coevLin, evalLin, TensorProduct.tmul_sum, map_sum]
      conv_rhs => rw [← hb x]
      simp [map_sum, mul_comm]
    · ext x
      simp [rightTriangle, coevLin, evalLin, TensorProduct.sum_tmul, map_sum, hb x]
  · intro R A B₁ B₂ _ _ _ _ _ _ _ ev₁ coev₁ ev₂ coev₂ h1 h2
    obtain ⟨u⟩ := dual_equiv ev₁ coev₁ h1
    obtain ⟨v⟩ := dual_equiv ev₂ coev₂ h2
    exact ⟨u.trans v.symm⟩
  · intro M _ p hp hM f
    ext x
    have h := map_zsmul f (p : ℤ) x
    rw [hM x, map_zero, smul_eq_mul] at h
    have : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    simpa using (mul_eq_zero.mp h.symm).resolve_left this
  · intro p hp
    refine ⟨LinearMap.id, fun h hh => ?_⟩
    have h1 := LinearMap.congr_fun hh 1
    simp only [LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    have : (p : ℤ) ∣ 1 := ⟨_, h1⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    omega

end OMA.X223w2A

theorem OMA.solution : type_of% @OMA.S_mo_324473.main := OMA.X223w2A.result
