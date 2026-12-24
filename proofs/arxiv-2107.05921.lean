import OMAStatements.S_arxiv_2107_05921
import Mathlib

open scoped TensorProduct
open OMA.S_arxiv_2107_05921

namespace OMA_H_S

variable {K G P₁ P₂ : Type} [Field K] [Group G]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]

lemma inv_app {ρ₁ : G →* Module.End K P₁} {ρ₂ : G →* Module.End K P₂}
    {ℓ : (P₁ ⊗[K] P₂) →ₗ[K] K} (h : IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) ℓ)
    (g : G) (a : P₁) (b : P₂) : ℓ (ρ₁ g a ⊗ₜ[K] ρ₂ g b) = ℓ (a ⊗ₜ[K] b) :=
  LinearMap.congr_fun (h g) (a ⊗ₜ[K] b)

lemma cancel (ρ : G →* Module.End K P₁) (g : G) (a : P₁) : ρ g (ρ g⁻¹ a) = a := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

lemma nondeg (ρ₁ : G →* Module.End K P₁) (ρ₂ : G →* Module.End K P₂)
    (ℓ : (P₁ ⊗[K] P₂) →ₗ[K] K) (h1 : IsIrrep ρ₁) (h2 : IsIrrep ρ₂) (h0 : ℓ ≠ 0)
    (h : IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) ℓ) : IsNondegTensor ℓ := by
  constructor
  · intro p hp
    let W : Submodule K P₁ := LinearMap.ker (TensorProduct.curry ℓ)
    have hW : ∀ x, x ∈ W ↔ ∀ b, ℓ (x ⊗ₜ[K] b) = 0 := fun x =>
      ⟨fun hx b => LinearMap.congr_fun (LinearMap.mem_ker.1 hx) b,
       fun hx => LinearMap.mem_ker.2 (LinearMap.ext hx)⟩
    rcases h1.2 W (fun g w hw => (hW _).2 fun b => by
      rw [← cancel ρ₂ g b, inv_app h]; exact (hW _).1 hw _) with e | e
    · have := (hW p).2 hp
      rw [e] at this
      simpa using this
    · exfalso
      apply h0
      apply TensorProduct.ext'
      intro a b
      have : a ∈ W := e ▸ Submodule.mem_top
      simpa using (hW a).1 this b
  · intro p hp
    let W : Submodule K P₂ := LinearMap.ker (TensorProduct.curry ℓ).flip
    have hW : ∀ x, x ∈ W ↔ ∀ a, ℓ (a ⊗ₜ[K] x) = 0 := fun x =>
      ⟨fun hx b => LinearMap.congr_fun (LinearMap.mem_ker.1 hx) b,
       fun hx => LinearMap.mem_ker.2 (LinearMap.ext hx)⟩
    rcases h2.2 W (fun g w hw => (hW _).2 fun a => by
      rw [← cancel ρ₁ g a, inv_app h]; exact (hW _).1 hw _) with e | e
    · have := (hW p).2 hp
      rw [e] at this
      simpa using this
    · exfalso
      apply h0
      apply TensorProduct.ext'
      intro a b
      have : b ∈ W := e ▸ Submodule.mem_top
      simpa using (hW b).1 this a

lemma schur [IsAlgClosed K] [FiniteDimensional K P₁] (ρ : G →* Module.End K P₁) (h : IsIrrep ρ)
    (T : Module.End K P₁) (hT : ∀ g a, T (ρ g a) = ρ g (T a)) : ∃ c : K, ∀ a, T a = c • a := by
  have := h.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  refine ⟨c, fun a => ?_⟩
  rcases h.2 (Module.End.eigenspace T c) (fun g w hw => by
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    rw [hT, hw, map_smul]) with e | e
  · exact absurd e hc
  · have : a ∈ Module.End.eigenspace T c := e ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.1 this

lemma endo [IsAlgClosed K] [FiniteDimensional K P₁] [FiniteDimensional K P₂]
    (ρ₁ : G →* Module.End K P₁) (ρ₂ : G →* Module.End K P₂) (h1 : IsIrrep ρ₁) (h2 : IsIrrep ρ₂)
    (f : (P₁ ⊗[K] P₂) →ₗ[K] (P₁ ⊗[K] P₂))
    (hf : IsEquiv (extAction ρ₁ ρ₂) (extAction ρ₁ ρ₂) f) : ∃ c : K, f = c • LinearMap.id := by
  have := h1.1
  have hf' : ∀ g h a b, f (ρ₁ g a ⊗ₜ[K] ρ₂ h b) =
      TensorProduct.map (ρ₁ g) (ρ₂ h) (f (a ⊗ₜ[K] b)) := fun g h a b =>
    LinearMap.congr_fun (hf (g, h)) (a ⊗ₜ[K] b)
  let e := Module.finBasis K P₂
  let π : Fin (Module.finrank K P₂) → (P₁ ⊗[K] P₂) →ₗ[K] P₁ := fun j =>
    (TensorProduct.rid K P₁).toLinearMap.comp (LinearMap.lTensor P₁ (e.coord j))
  have hπt : ∀ j a b, π j (a ⊗ₜ[K] b) = e.coord j b • a := fun j a b => by simp [π]
  have dec : ∀ x : P₁ ⊗[K] P₂, x = ∑ j, π j x ⊗ₜ[K] e j := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [hπt, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, Module.Basis.coord_apply,
        Module.Basis.sum_repr]
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ← hx, ← hy]
  have comm : ∀ j g x, π j (TensorProduct.map (ρ₁ g) LinearMap.id x) = ρ₁ g (π j x) := by
    intro j g x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hπt]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hc : ∀ j b, ∃ c : K, ∀ a, π j (f (a ⊗ₜ[K] b)) = c • a := by
    intro j b
    refine schur ρ₁ h1 ((π j).comp (f.comp ((TensorProduct.mk K P₁ P₂).flip b))) (fun g a => ?_)
    have := hf' g 1 a b
    rw [map_one] at this
    change π j (f (ρ₁ g a ⊗ₜ[K] b)) = ρ₁ g (π j (f (a ⊗ₜ[K] b)))
    rw [show (ρ₁ g a ⊗ₜ[K] b) = (ρ₁ g a ⊗ₜ[K] (1 : Module.End K P₂) b) from rfl, this]
    exact comm j g _
  choose c hc using hc
  obtain ⟨a0, ha0⟩ := exists_ne (0 : P₁)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero K ha0
  let h : Module.End K P₂ := (ψ a0)⁻¹ • ((TensorProduct.lid K P₂).toLinearMap.comp
    ((LinearMap.rTensor P₂ ψ).comp (f.comp (TensorProduct.mk K P₁ P₂ a0))))
  have hh : ∀ b, h b = ∑ j, c j b • e j := by
    intro b
    change (ψ a0)⁻¹ • (TensorProduct.lid K P₂) (LinearMap.rTensor P₂ ψ (f (a0 ⊗ₜ[K] b))) = _
    conv_lhs => rw [dec (f (a0 ⊗ₜ[K] b))]
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hc, map_smul, smul_eq_mul,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    field_simp
  have key : ∀ a b, f (a ⊗ₜ[K] b) = a ⊗ₜ[K] h b := by
    intro a b
    rw [dec (f (a ⊗ₜ[K] b)), hh, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc, TensorProduct.smul_tmul]
  obtain ⟨d, hd⟩ := schur ρ₂ h2 h (fun g b => by
    change (ψ a0)⁻¹ • (TensorProduct.lid K P₂) (LinearMap.rTensor P₂ ψ (f (a0 ⊗ₜ[K] ρ₂ g b)))
      = ρ₂ g (h b)
    have := hf' 1 g a0 b
    rw [map_one] at this
    rw [show (a0 ⊗ₜ[K] ρ₂ g b) = ((1 : Module.End K P₁) a0 ⊗ₜ[K] ρ₂ g b) from rfl, this, key]
    change (ψ a0)⁻¹ • (TensorProduct.lid K P₂) (ψ a0 ⊗ₜ[K] ρ₂ g (h b)) = _
    rw [TensorProduct.lid_tmul, smul_smul, inv_mul_cancel₀ hψ, one_smul])
  refine ⟨d, TensorProduct.ext' fun a b => ?_⟩
  rw [key, hd, TensorProduct.tmul_smul]
  rfl

lemma func [IsAlgClosed K] [FiniteDimensional K P₁] [FiniteDimensional K P₂]
    (ρ₁ : G →* Module.End K P₁) (ρ₂ : G →* Module.End K P₂) (h1 : IsIrrep ρ₁)
    (ℓ μ : (P₁ ⊗[K] P₂) →ₗ[K] K) (nd : IsNondegTensor ℓ)
    (hℓ : IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) ℓ)
    (hμ : IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) μ) : ∃ c : K, μ = c • ℓ := by
  let B : P₁ →ₗ[K] Module.Dual K P₂ := TensorProduct.curry ℓ
  have Bi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    exact nd.1 m fun b => LinearMap.congr_fun hm b
  have Ci : Function.Injective (TensorProduct.curry ℓ).flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    exact nd.2 m fun a => LinearMap.congr_fun hm a
  have d1 := LinearMap.finrank_le_finrank_of_injective Bi
  have d2 := LinearMap.finrank_le_finrank_of_injective Ci
  rw [Subspace.dual_finrank_eq] at d1 d2
  have de : Module.finrank K P₁ = Module.finrank K (Module.Dual K P₂) := by
    rw [Subspace.dual_finrank_eq]; omega
  let E := LinearEquiv.ofInjectiveOfFinrankEq B Bi de
  let T : Module.End K P₁ := E.symm.toLinearMap.comp (TensorProduct.curry μ)
  have hT : ∀ a b, ℓ (T a ⊗ₜ[K] b) = μ (a ⊗ₜ[K] b) := by
    intro a b
    have : E (T a) = TensorProduct.curry μ a := E.apply_symm_apply _
    exact LinearMap.congr_fun this b
  obtain ⟨c, hc⟩ := schur ρ₁ h1 T (fun g a => by
    apply Bi
    apply LinearMap.ext
    intro b
    change ℓ (T (ρ₁ g a) ⊗ₜ[K] b) = ℓ (ρ₁ g (T a) ⊗ₜ[K] b)
    rw [hT, ← cancel ρ₂ g b, inv_app hμ, inv_app hℓ, hT])
  refine ⟨c, TensorProduct.ext' fun a b => ?_⟩
  rw [← hT, hc, ← TensorProduct.smul_tmul', map_smul]
  rfl

lemma bij {V₁ V₂ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (ρ₁ : G →* Module.End K P₁) (ρ₂ : G →* Module.End K P₂)
    (ℓ : (P₁ ⊗[K] P₂) →ₗ[K] K) (h0 : ℓ ≠ 0)
    (hℓ : IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) ℓ)
    (hE : ∀ f : (P₁ ⊗[K] P₂) →ₗ[K] (P₁ ⊗[K] P₂),
        IsEquiv (extAction ρ₁ ρ₂) (extAction ρ₁ ρ₂) f → ∃ c : K, f = c • LinearMap.id)
    (hF : ∀ μ : (P₁ ⊗[K] P₂) →ₗ[K] K,
        IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) μ → ∃ c : K, μ = c • ℓ) :
    Function.Bijective
        (fun p : equivHom (extAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂))
            (extAction ρ₁ ρ₂) =>
          (⟨ℓ.comp p.val, fun g => by
            apply LinearMap.ext; intro x
            have hp := LinearMap.congr_fun (p.property (g, g)) x
            have hℓ' := LinearMap.congr_fun (hℓ g) (p.val x)
            exact (congrArg ℓ hp).trans hℓ'⟩ :
            equivHom (diagAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂)) (trivRep K G))) := by
  let m : V₁ → V₂ → (P₁ ⊗[K] P₂) →ₗ[K] ((V₁ ⊗[K] P₁) ⊗[K] (V₂ ⊗[K] P₂)) := fun v w =>
    TensorProduct.map (TensorProduct.mk K V₁ P₁ v) (TensorProduct.mk K V₂ P₂ w)
  have ext0 : ∀ {M : Type} [AddCommGroup M] [Module K M]
      (F F' : ((V₁ ⊗[K] P₁) ⊗[K] (V₂ ⊗[K] P₂)) →ₗ[K] M),
      (∀ v w, F.comp (m v w) = F'.comp (m v w)) → F = F' := by
    intro M _ _ F F' h
    apply TensorProduct.ext'
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul v a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | tmul w b => exact LinearMap.congr_fun (h v w) (a ⊗ₜ[K] b)
  have me : ∀ v w (g h : G), (m v w).comp (extAction ρ₁ ρ₂ (g, h)) =
      (extAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂) (g, h)).comp (m v w) := by
    intro v w g h
    apply TensorProduct.ext'
    intro a b
    rfl
  constructor
  · intro p p' hpp
    have h1 : ℓ.comp p.val = ℓ.comp p'.val := congrArg Subtype.val hpp
    apply Subtype.ext
    apply ext0
    intro v w
    have hq : IsEquiv (extAction ρ₁ ρ₂) (extAction ρ₁ ρ₂) ((p.val - p'.val).comp (m v w)) := by
      intro g
      have hs := (p - p').property g
      change ((p.val - p'.val).comp (m v w)).comp (extAction ρ₁ ρ₂ (g.1, g.2)) = _
      rw [LinearMap.comp_assoc, me, ← LinearMap.comp_assoc]
      erw [hs]
      rfl
    obtain ⟨c, hc⟩ := hE _ hq
    have : c • ℓ = 0 := by
      have e : ℓ.comp ((p.val - p'.val).comp (m v w)) = 0 := by
        rw [← LinearMap.comp_assoc, LinearMap.comp_sub, h1, sub_self, LinearMap.zero_comp]
      rw [hc, LinearMap.comp_smul, LinearMap.comp_id] at e
      exact e
    have c0 : c = 0 := (smul_eq_zero.1 this).resolve_right h0
    rw [c0, zero_smul, LinearMap.sub_comp, sub_eq_zero] at hc
    exact hc
  · intro μ
    obtain ⟨z, hz⟩ : ∃ z, ℓ z = 1 := by
      obtain ⟨y, hy⟩ : ∃ y, ℓ y ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (LinearMap.ext h)
      exact ⟨(ℓ y)⁻¹ • y, by simp [hy]⟩
    have hc : ∀ v w, ∃ c : K, μ.val.comp (m v w) = c • ℓ := by
      intro v w
      apply hF
      intro g
      change (μ.val.comp (m v w)).comp (extAction ρ₁ ρ₂ (g, g)) = _
      rw [LinearMap.comp_assoc, me, ← LinearMap.comp_assoc]
      have := μ.property g
      erw [this]
      rfl
    have a1 : ∀ v v' w x, m (v + v') w x = m v w x + m v' w x := by
      intro v v' w x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [m, TensorProduct.add_tmul]
      | add x y hx hy => simp only [map_add, hx, hy]; abel
    have a2 : ∀ v w w' x, m v (w + w') x = m v w x + m v w' x := by
      intro v w w' x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [m, TensorProduct.add_tmul, TensorProduct.tmul_add]
      | add x y hx hy => simp only [map_add, hx, hy]; abel
    have s1 : ∀ (r : K) v w x, m (r • v) w x = r • m v w x := by
      intro r v w x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [m, ← TensorProduct.smul_tmul']
      | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    have s2 : ∀ (r : K) v w x, m v (r • w) x = r • m v w x := by
      intro r v w x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [m, ← TensorProduct.smul_tmul']
      | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    let C : V₁ →ₗ[K] V₂ →ₗ[K] K := LinearMap.mk₂ K (fun v w => μ.val (m v w z))
      (fun v v' w => by rw [a1, map_add]) (fun r v w => by rw [s1, map_smul])
      (fun v w w' => by rw [a2, map_add]) (fun r v w => by rw [s2, map_smul])
    have hC : ∀ v w, μ.val.comp (m v w) = C v w • ℓ := by
      intro v w
      obtain ⟨c, h⟩ := hc v w
      have : C v w = c := by
        change μ.val (m v w z) = c
        have := LinearMap.congr_fun h z
        simpa [hz] using this
      rw [this, h]
    let p : ((V₁ ⊗[K] P₁) ⊗[K] (V₂ ⊗[K] P₂)) →ₗ[K] (P₁ ⊗[K] P₂) :=
      (TensorProduct.lid K (P₁ ⊗[K] P₂)).toLinearMap.comp
        ((TensorProduct.map (TensorProduct.lift C) LinearMap.id).comp
          (TensorProduct.tensorTensorTensorComm K V₁ P₁ V₂ P₂).toLinearMap)
    have hp : ∀ v w, p.comp (m v w) = C v w • LinearMap.id := by
      intro v w
      apply TensorProduct.ext'
      intro a b
      simp [p, m]
    have pe : p ∈ equivHom (extAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂))
        (extAction ρ₁ ρ₂) := by
      intro g
      apply ext0
      intro v w
      change (p.comp (extAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂) (g.1, g.2))).comp
        (m v w) = _
      rw [LinearMap.comp_assoc, ← me, ← LinearMap.comp_assoc, hp, LinearMap.comp_assoc, hp,
        LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]
    refine ⟨⟨p, pe⟩, Subtype.ext ?_⟩
    apply ext0
    intro v w
    change (ℓ.comp p).comp (m v w) = _
    rw [LinearMap.comp_assoc, hp, hC, LinearMap.comp_smul, LinearMap.comp_id]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_05921.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ G _ P₁ _ _ _ P₂ _ _ _ ρ₁ ρ₂ ℓ h1 h2 h0 hℓ
    have nd := OMA_H_S.nondeg ρ₁ ρ₂ ℓ h1 h2 h0 hℓ
    exact ⟨nd, fun f hf => OMA_H_S.endo ρ₁ ρ₂ h1 h2 f hf,
      fun μ hμ => OMA_H_S.func ρ₁ ρ₂ h1 ℓ μ nd hℓ hμ⟩
  · intro K _ G _ V₁ _ _ V₂ _ _ P₁ _ _ P₂ _ _ ρ₁ ρ₂ ℓ h0 hℓ hE hF
    exact OMA_H_S.bij ρ₁ ρ₂ ℓ h0 hℓ hE hF
  · intro K _ G _ H V₁ _ _ V₂ _ _ P₁ _ _ P₂ _ _ S₁ _ _ S₂ _ _ ρ₁ ρ₂ ρS₁ ρS₂ ℓ h0 hℓ hE hF q hq μ
    have B := OMA_H_S.bij (V₁ := V₁) (V₂ := V₂) ρ₁ ρ₂ ℓ h0 hℓ hE hF
    obtain ⟨p, hp⟩ := B.2 μ
    have hp' : ℓ.comp p.val = μ.val := congrArg Subtype.val hp
    refine ⟨⟨p, hp', fun p' h' => B.1 (Subtype.ext (h'.trans hp'.symm))⟩, fun ev hev => ?_⟩
    refine ⟨p, hp', fun h => ?_⟩
    apply LinearMap.ext
    intro φ
    have e := LinearMap.congr_fun (hev h) ((p.val.comp q).dualMap φ)
    refine Eq.trans (congrArg ev ?_) e
    apply LinearMap.ext
    intro x
    let g : G × G := (H.subtype.prodMap H.subtype) h⁻¹
    have a := LinearMap.congr_fun (hq g) x
    have b := LinearMap.congr_fun (p.property g) (q x)
    exact congrArg φ ((b.symm.trans (congrArg p.val a.symm)))
  · intro K _ G _ S _ _ P _ _ ρS ρP
    have mem : ∀ s, s ∈ isotypicKernel ρS ρP ↔ ∀ f : equivHom ρS ρP, f.val s = 0 := by
      intro s
      simp only [isotypicKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    refine ⟨fun g s hs => (mem _).2 fun f => ?_, ?_⟩
    · have := LinearMap.congr_fun (f.property g) s
      change f.val (ρS g s) = ρP g (f.val s) at this
      rw [this, (mem s).1 hs f, map_zero]
    · intro ρQ
      constructor
      · intro f f' h
        have h' := congrArg Subtype.val h
        apply Subtype.ext
        apply Submodule.linearMap_qext
        exact h'
      · intro f
        have hk : isotypicKernel ρS ρP ≤ LinearMap.ker f.val := fun s hs =>
          LinearMap.mem_ker.2 ((mem s).1 hs f)
        refine ⟨⟨(isotypicKernel ρS ρP).liftQ f.val hk, fun g => ?_⟩, Subtype.ext ?_⟩
        · apply Submodule.linearMap_qext
          apply LinearMap.ext
          intro s
          exact LinearMap.congr_fun (f.property g) s
        · exact Submodule.liftQ_mkQ _ _ _
  · intro Pstd ρstd ℓstd
    have irr : IsIrrep ρstd := by
      have mk : ∀ v : Fin 3 → ℂ, v 0 + v 1 + v 2 = 0 → v ∈ Pstd := fun v h => h
      refine ⟨⟨⟨⟨![1, -1, 0], mk _ (by simp)⟩, 0, fun h => ?_⟩⟩, fun W hW => ?_⟩
      · have := congrFun (congrArg Subtype.val h) 0
        simp at this
      · by_cases hb : W = ⊥
        · exact Or.inl hb
        right
        obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hb
        have hne : ∃ i j : Fin 3, w.val i ≠ w.val j := by
          by_contra h
          push Not at h
          apply hw0
          have s : w.val 0 + w.val 1 + w.val 2 = 0 := w.property
          rw [h 1 0, h 2 0] at s
          have z : w.val 0 = 0 := by linear_combination (1/3 : ℂ) * s
          apply Subtype.ext
          funext i
          rw [h i 0, z]; rfl
        obtain ⟨i, j, hij⟩ := hne
        have nij : i ≠ j := fun h => hij (by rw [h])
        let d : Fin 3 → Fin 3 → Fin 3 → ℂ := fun a b k => (if k = a then 1 else 0) - (if k = b then 1 else 0)
        have dm : ∀ a b, d a b 0 + d a b 1 + d a b 2 = 0 := by
          intro a b
          fin_cases a <;> fin_cases b <;> simp [d]
        have base : (⟨d i j, mk _ (dm i j)⟩ : Pstd) ∈ W := by
          have h1 := W.sub_mem hw (hW (Equiv.swap i j) w hw)
          have h2 := W.smul_mem (w.val i - w.val j)⁻¹ h1
          convert h2 using 1
          apply Subtype.ext
          funext k
          change d i j k = (w.val i - w.val j)⁻¹ * (w.val k - w.val ((Equiv.swap i j)⁻¹ k))
          have ne : w.val i - w.val j ≠ 0 := sub_ne_zero.2 hij
          rw [Equiv.swap_inv]
          rcases eq_or_ne k i with rfl | ki
          · simp [d, nij, ne]
          rcases eq_or_ne k j with rfl | kj
          · rw [Equiv.swap_apply_right]
            simp only [d, if_neg ki, if_true]
            field_simp
            ring
          · simp [d, ki, kj, Equiv.swap_apply_of_ne_of_ne ki kj]
        have all : ∀ a b : Fin 3, a ≠ b → (⟨d a b, mk _ (dm a b)⟩ : Pstd) ∈ W := by
          intro a b hab
          have : ∀ i j a b : Fin 3, i ≠ j → a ≠ b →
              ∃ σ : Equiv.Perm (Fin 3), σ i = a ∧ σ j = b := by decide
          obtain ⟨σ, s1, s2⟩ := this i j a b nij hab
          have h := hW σ _ base
          convert h using 1
          apply Subtype.ext
          funext k
          change d a b k = d i j (σ⁻¹ k)
          have e : ∀ x, (σ⁻¹ k = x) = (k = σ x) := fun x => by
            apply propext
            exact Equiv.symm_apply_eq σ
          simp only [d, e, s1, s2]
        rw [eq_top_iff]
        intro v _
        have s : v.val 0 + v.val 1 + v.val 2 = 0 := v.property
        have ev : v = v.val 0 • (⟨d 0 2, mk _ (dm 0 2)⟩ : Pstd) +
            v.val 1 • (⟨d 1 2, mk _ (dm 1 2)⟩ : Pstd) := by
          apply Subtype.ext
          funext k
          change v.val k = v.val 0 * d 0 2 k + v.val 1 * d 1 2 k
          fin_cases k <;> simp [d]
          linear_combination s
        rw [ev]
        exact W.add_mem (W.smul_mem _ (all 0 2 (by decide))) (W.smul_mem _ (all 1 2 (by decide)))
    have nz : ℓstd ≠ 0 := by
      intro h
      let u : Pstd := ⟨![1, -1, 0], show (1 : ℂ) + -1 + 0 = 0 by ring⟩
      have := LinearMap.congr_fun h (u ⊗ₜ[ℂ] u)
      change ∑ i : Fin 3, u.val i * u.val i = 0 at this
      simp [u, Fin.sum_univ_three] at this
    have inv : IsEquiv (diagAction ρstd ρstd) (trivRep ℂ _) ℓstd := by
      intro g
      apply TensorProduct.ext'
      intro a b
      change ∑ i : Fin 3, a.val (g⁻¹ i) * b.val (g⁻¹ i) = ∑ i : Fin 3, a.val i * b.val i
      exact Equiv.sum_comp g⁻¹ (fun i => a.val i * b.val i)
    exact ⟨irr, nz, inv, OMA_H_S.nondeg ρstd ρstd ℓstd irr irr nz inv⟩
