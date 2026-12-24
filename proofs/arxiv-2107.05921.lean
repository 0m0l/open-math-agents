import OMAStatements.S_arxiv_2107_05921
import Mathlib

section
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

lemma ceq {Q : Type} [AddCommGroup Q] [Module K Q] {ρ : G →* Module.End K P₁}
    {σ : G →* Module.End K P₂} {τ : G →* Module.End K Q} {f : P₁ →ₗ[K] P₂} {g : P₂ →ₗ[K] Q}
    (hg : IsEquiv σ τ g) (hf : IsEquiv ρ σ f) : IsEquiv ρ τ (g.comp f) := fun x => by
  rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc]

lemma half (ρ₁ : G →* Module.End K P₁) (ρ₂ : G →* Module.End K P₂) (B : P₁ →ₗ[K] P₂ →ₗ[K] K)
    (h1 : IsIrrep ρ₁) (h0 : B ≠ 0) (h : ∀ g a b, B (ρ₁ g a) (ρ₂ g b) = B a b) :
    ∀ p, (∀ b, B p b = 0) → p = 0 := fun p hp =>
  LinearMap.ker_eq_bot'.1 ((h1.2 (LinearMap.ker B) fun g w hw => LinearMap.mem_ker.2
    (LinearMap.ext fun b => by
      rw [← cancel ρ₂ g b, h]; exact LinearMap.congr_fun (LinearMap.mem_ker.1 hw) _)).resolve_right
    fun e => h0 (LinearMap.ker_eq_top.1 e)) p (LinearMap.ext hp)

lemma nondeg {ρ₁ : G →* Module.End K P₁} {ρ₂ : G →* Module.End K P₂}
    {ℓ : (P₁ ⊗[K] P₂) →ₗ[K] K} (h1 : IsIrrep ρ₁) (h2 : IsIrrep ρ₂) (h0 : ℓ ≠ 0)
    (h : IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) ℓ) : IsNondegTensor ℓ :=
  ⟨half ρ₁ ρ₂ (TensorProduct.curry ℓ) h1
      (fun e => h0 (TensorProduct.ext' fun a b => LinearMap.congr_fun₂ e a b)) (inv_app h),
    half ρ₂ ρ₁ (TensorProduct.curry ℓ).flip h2
      (fun e => h0 (TensorProduct.ext' fun a b => LinearMap.congr_fun₂ e b a))
      fun g a b => inv_app h g b a⟩

lemma schur [IsAlgClosed K] [FiniteDimensional K P₁] {ρ : G →* Module.End K P₁} (h : IsIrrep ρ)
    (T : Module.End K P₁) (hT : ∀ g a, T (ρ g a) = ρ g (T a)) : ∃ c : K, ∀ a, T a = c • a := by
  have := h.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  exact ⟨c, fun a => Module.End.mem_eigenspace_iff.1 (Submodule.eq_top_iff'.1
    ((h.2 (Module.End.eigenspace T c) fun g w hw => Module.End.mem_eigenspace_iff.2
      (by rw [hT, Module.End.mem_eigenspace_iff.1 hw, map_smul])).resolve_left hc) a)⟩

lemma endo [IsAlgClosed K] [FiniteDimensional K P₁] [FiniteDimensional K P₂]
    {ρ₁ : G →* Module.End K P₁} {ρ₂ : G →* Module.End K P₂} (h1 : IsIrrep ρ₁) (h2 : IsIrrep ρ₂)
    (f : (P₁ ⊗[K] P₂) →ₗ[K] (P₁ ⊗[K] P₂))
    (hf : IsEquiv (extAction ρ₁ ρ₂) (extAction ρ₁ ρ₂) f) : ∃ c : K, f = c • LinearMap.id := by
  have := h1.1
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
  have comm : ∀ j g, (π j).comp (TensorProduct.map (ρ₁ g) 1) = (ρ₁ g).comp (π j) := fun j g =>
    TensorProduct.ext' fun a b => by simp [hπt]
  have hf1 : ∀ g, f.comp (TensorProduct.map (ρ₁ g) 1) = (TensorProduct.map (ρ₁ g) 1).comp f :=
    fun g => by rw [← map_one ρ₂]; exact hf (g, 1)
  have hc : ∀ j b, ∃ c : K, ∀ a, π j (f (a ⊗ₜ[K] b)) = c • a := fun j b =>
    schur h1 ((π j).comp (f.comp ((TensorProduct.mk K P₁ P₂).flip b))) fun g a =>
      (congrArg (π j) (LinearMap.congr_fun (hf1 g) (a ⊗ₜ b))).trans
        (LinearMap.congr_fun (comm j g) (f (a ⊗ₜ b)))
  choose c hc using hc
  obtain ⟨a0, ha0⟩ := exists_ne (0 : P₁)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K ha0
  let h := (TensorProduct.lid K P₂).toLinearMap.comp
    ((LinearMap.rTensor P₂ ψ).comp (f.comp (TensorProduct.mk K P₁ P₂ a0)))
  have key : ∀ a b, f (a ⊗ₜ[K] b) = a ⊗ₜ[K] h b := fun a b => by
    rw [dec (f (a ⊗ₜ[K] b))]
    change _ = a ⊗ₜ (TensorProduct.lid K P₂) (LinearMap.rTensor P₂ ψ (f (a0 ⊗ₜ[K] b)))
    rw [dec (f (a0 ⊗ₜ[K] b))]
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hc, hψ, one_smul,
      TensorProduct.tmul_sum, TensorProduct.smul_tmul]
  have hf2 : ∀ g, f.comp (TensorProduct.map 1 (ρ₂ g)) = (TensorProduct.map 1 (ρ₂ g)).comp f :=
    fun g => by rw [← map_one ρ₁]; exact hf (1, g)
  obtain ⟨d, hd⟩ := schur h2 h fun g b => by
    simpa [key, hψ] using congrArg (fun x => TensorProduct.lid K P₂ (LinearMap.rTensor P₂ ψ x))
      (LinearMap.congr_fun (hf2 g) (a0 ⊗ₜ b))
  exact ⟨d, TensorProduct.ext' fun a b => by simp [key, hd]⟩

lemma func [IsAlgClosed K] [FiniteDimensional K P₁] [FiniteDimensional K P₂]
    {ρ₁ : G →* Module.End K P₁} {ρ₂ : G →* Module.End K P₂} {ℓ : (P₁ ⊗[K] P₂) →ₗ[K] K}
    (h1 : IsIrrep ρ₁) (nd : IsNondegTensor ℓ) (hℓ : IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) ℓ)
    (μ : (P₁ ⊗[K] P₂) →ₗ[K] K)
    (hμ : IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) μ) : ∃ c : K, μ = c • ℓ := by
  have Bi : Function.Injective (TensorProduct.curry ℓ) :=
    (injective_iff_map_eq_zero _).2 fun m hm => nd.1 m (LinearMap.congr_fun hm)
  have := LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero
    (TensorProduct.curry ℓ).flip).2 fun m hm => nd.2 m (LinearMap.congr_fun hm))
  let E := LinearEquiv.ofInjectiveOfFinrankEq _ Bi
    ((LinearMap.finrank_le_finrank_of_injective Bi).antisymm (by simpa using this))
  let T := E.symm.toLinearMap.comp (TensorProduct.curry μ)
  have hT : ∀ a b, ℓ (T a ⊗ₜ[K] b) = μ (a ⊗ₜ[K] b) := fun a b =>
    LinearMap.congr_fun (E.apply_symm_apply (TensorProduct.curry μ a)) b
  obtain ⟨c, hc⟩ := schur h1 T fun g a => Bi (LinearMap.ext fun b => by
    simp only [TensorProduct.curry_apply]
    rw [hT, ← cancel ρ₂ g b, inv_app hμ, inv_app hℓ, hT])
  refine ⟨c, TensorProduct.ext' fun a b => ?_⟩
  rw [← hT, hc, ← TensorProduct.smul_tmul', map_smul]
  rfl

lemma bij {V₁ V₂ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : G →* Module.End K P₁} {ρ₂ : G →* Module.End K P₂}
    {ℓ : (P₁ ⊗[K] P₂) →ₗ[K] K} (h0 : ℓ ≠ 0)
    (hℓ : IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) ℓ)
    (hE : ∀ f : (P₁ ⊗[K] P₂) →ₗ[K] (P₁ ⊗[K] P₂),
        IsEquiv (extAction ρ₁ ρ₂) (extAction ρ₁ ρ₂) f → ∃ c : K, f = c • LinearMap.id)
    (hF : ∀ μ : (P₁ ⊗[K] P₂) →ₗ[K] K,
        IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) μ → ∃ c : K, μ = c • ℓ) :
    Function.Bijective
        (fun p : equivHom (extAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂))
            (extAction ρ₁ ρ₂) =>
          (⟨ℓ.comp p.val, ceq hℓ fun g => p.property (g, g)⟩ :
            equivHom (diagAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂)) (trivRep K G))) := by
  let m : V₁ → V₂ → (P₁ ⊗[K] P₂) →ₗ[K] ((V₁ ⊗[K] P₁) ⊗[K] (V₂ ⊗[K] P₂)) := fun v w =>
    TensorProduct.map (TensorProduct.mk K V₁ P₁ v) (TensorProduct.mk K V₂ P₂ w)
  have ext0 : ∀ {M : Type} [AddCommGroup M] [Module K M]
      (F F' : ((V₁ ⊗[K] P₁) ⊗[K] (V₂ ⊗[K] P₂)) →ₗ[K] M),
      (∀ v w, F.comp (m v w) = F'.comp (m v w)) → F = F' := fun F F' h =>
    TensorProduct.ext_fourfold' fun v a w b => LinearMap.congr_fun (h v w) (a ⊗ₜ b)
  have me : ∀ v w, IsEquiv (extAction ρ₁ ρ₂)
      (extAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂)) (m v w) :=
    fun v w g => TensorProduct.ext' fun a b => rfl
  constructor
  · intro p p' hpp
    have h1 : ℓ.comp p.val = ℓ.comp p'.val := congrArg Subtype.val hpp
    refine Subtype.ext (ext0 _ _ fun v w => ?_)
    obtain ⟨c, hc⟩ := hE _ (ceq (p - p').property (me v w))
    have e : ℓ.comp ((p - p').val.comp (m v w)) = 0 := by
      rw [← LinearMap.comp_assoc, Submodule.coe_sub, LinearMap.comp_sub, h1, sub_self,
        LinearMap.zero_comp]
    rw [hc, LinearMap.comp_smul, LinearMap.comp_id] at e
    rwa [(smul_eq_zero.1 e).resolve_right h0, zero_smul, Submodule.coe_sub, LinearMap.sub_comp,
      sub_eq_zero] at hc
  · intro μ
    obtain ⟨z, hz⟩ := LinearMap.surjective h0 1
    let C := μ.val.comp ((TensorProduct.map₂ (TensorProduct.mk K V₁ P₁)
      (TensorProduct.mk K V₂ P₂)).flip z)
    have hC : ∀ v w, μ.val.comp (m v w) = C (v ⊗ₜ w) • ℓ := fun v w => by
      obtain ⟨c, h⟩ := hF _ (ceq μ.property fun g => me v w (g, g))
      have : μ.val (m v w z) = c := by simpa [hz] using LinearMap.congr_fun h z
      exact h.trans (congrArg (· • ℓ) this.symm)
    let p := (TensorProduct.lid K (P₁ ⊗[K] P₂)).toLinearMap.comp
        ((TensorProduct.map C LinearMap.id).comp
          (TensorProduct.tensorTensorTensorComm K V₁ P₁ V₂ P₂).toLinearMap)
    have hp : ∀ v w, p.comp (m v w) = C (v ⊗ₜ w) • LinearMap.id := fun v w =>
      TensorProduct.ext' fun a b => by simp [p, m]
    refine ⟨⟨p, fun g => ext0 _ _ fun v w => ?_⟩, Subtype.ext (ext0 _ _ fun v w => ?_)⟩
    · rw [LinearMap.comp_assoc, ← me, ← LinearMap.comp_assoc, hp, LinearMap.comp_assoc, hp,
        LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]
    · change (ℓ.comp p).comp (m v w) = _
      rw [LinearMap.comp_assoc, hp, hC, LinearMap.comp_smul, LinearMap.comp_id]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_05921.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ G _ P₁ _ _ _ P₂ _ _ _ ρ₁ ρ₂ ℓ h1 h2 h0 hℓ
    have nd := OMA_H_S.nondeg h1 h2 h0 hℓ
    exact ⟨nd, OMA_H_S.endo h1 h2, OMA_H_S.func h1 nd hℓ⟩
  · intros
    apply OMA_H_S.bij <;> assumption
  · intro K _ G _ H V₁ _ _ V₂ _ _ P₁ _ _ P₂ _ _ S₁ _ _ S₂ _ _ ρ₁ ρ₂ ρS₁ ρS₂ ℓ h0 hℓ hE hF q hq μ
    have B := OMA_H_S.bij (V₁ := V₁) (V₂ := V₂) h0 hℓ hE hF
    obtain ⟨p, hp⟩ := B.2 μ
    have hp' : ℓ.comp p.val = μ.val := congrArg Subtype.val hp
    exact ⟨⟨p, hp', fun p' h' => B.1 (Subtype.ext (h'.trans hp'.symm))⟩, fun ev hev => ⟨p, hp',
      OMA_H_S.ceq hev fun h => LinearMap.ext fun φ => LinearMap.ext fun x =>
        congrArg φ (LinearMap.congr_fun (OMA_H_S.ceq p.property hq _) x).symm⟩⟩
  · intro K _ G _ S _ _ P _ _ ρS ρP
    refine ⟨fun g s hs => (Submodule.mem_iInf _).2 fun f => ?_, fun f f' h =>
      Subtype.ext (Submodule.linearMap_qext _ (congrArg Subtype.val h)), fun f =>
      ⟨⟨(isotypicKernel ρS ρP).liftQ f.val (iInf_le _ f), fun g => Submodule.linearMap_qext _
        (LinearMap.ext (LinearMap.congr_fun (f.property g)))⟩, Subtype.ext (Submodule.liftQ_mkQ _ _ _)⟩⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, f.property g, LinearMap.comp_apply,
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hs f), map_zero]
  · intro Pstd ρstd ℓstd
    have mk : ∀ v : Fin 3 → ℂ, v 0 + v 1 + v 2 = 0 → v ∈ Pstd := fun v h => h
    let u : Pstd := ⟨![1, -1, 0], mk _ (by simp)⟩
    have nz : ℓstd ≠ 0 := fun h => by
      have := LinearMap.congr_fun h (u ⊗ₜ[ℂ] u)
      change ∑ i : Fin 3, u.val i * u.val i = 0 at this
      simp [u, Fin.sum_univ_three] at this
    have irr : IsIrrep ρstd := by
      refine ⟨⟨⟨u, 0, fun h => by simpa [u] using congrFun (congrArg Subtype.val h) 0⟩⟩,
        fun W hW => or_iff_not_imp_left.2 fun hb => ?_⟩
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hb
      obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, w.val i ≠ w.val j := by
        by_contra! h
        have s : w.val 0 + w.val 1 + w.val 2 = 0 := w.property
        rw [h 1 0, h 2 0] at s
        exact hw0 (Subtype.ext (funext fun i => by
          rw [h i 0]; change w.val 0 = 0; linear_combination s / 3))
      have nij : i ≠ j := fun h => hij (by rw [h])
      let d : Fin 3 → Fin 3 → Fin 3 → ℂ := fun a b k => (if k = a then 1 else 0) - (if k = b then 1 else 0)
      have dm : ∀ a b, d a b 0 + d a b 1 + d a b 2 = 0 := by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [d]
      have base : (⟨d i j, mk _ (dm i j)⟩ : Pstd) ∈ W := by
        convert W.smul_mem (w.val i - w.val j)⁻¹ (W.sub_mem hw (hW (Equiv.swap i j) w hw)) using 1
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
        convert hW σ _ base using 1
        apply Subtype.ext
        funext k
        change d a b k = d i j (σ⁻¹ k)
        have e : ∀ x, (σ⁻¹ k = x) = (k = σ x) := fun x => propext (Equiv.symm_apply_eq σ)
        simp only [d, e, s1, s2]
      refine eq_top_iff.2 fun v _ => ?_
      have s : v.val 0 + v.val 1 + v.val 2 = 0 := v.property
      convert W.add_mem (W.smul_mem (v.val 0) (all 0 2 (by decide)))
        (W.smul_mem (v.val 1) (all 1 2 (by decide))) using 1
      apply Subtype.ext
      funext k
      change v.val k = v.val 0 * d 0 2 k + v.val 1 * d 1 2 k
      fin_cases k <;> simp [d]
      linear_combination s
    have inv : IsEquiv (diagAction ρstd ρstd) (trivRep ℂ _) ℓstd := fun g =>
      TensorProduct.ext' fun a b => by
        change ∑ i : Fin 3, a.val (g⁻¹ i) * b.val (g⁻¹ i) = ∑ i : Fin 3, a.val i * b.val i
        exact Equiv.sum_comp g⁻¹ (fun i => a.val i * b.val i)
    exact ⟨irr, nz, inv, OMA_H_S.nondeg irr irr nz inv⟩

end
