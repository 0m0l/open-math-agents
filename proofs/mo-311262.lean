import OMAStatements.S_mo_311262
import Mathlib
-- Credit: @pankajarm
open scoped TensorProduct

namespace OMA.X210w5G
open OMA.S_mo_311262

section
variable {k R V : Type} [Field k] [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
  (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p] (F_V : V →ₛₗ[frobenius k p] V)

theorem mem_alphaP (r : R) : r ∈ alphaP k R p ↔ r ^ p = 0 := Iff.rfl

theorem frobT_tmul (v : V) (r : R) :
    frobTensor (R := R) p F_V (v ⊗ₜ[k] r) = F_V v ⊗ₜ[k] (r ^ p) := by
  simp [frobTensor]

theorem frobT_K (x : LinearMap.ker F_V ⊗[k] R) :
    frobTensor (R := R) p F_V ((LinearMap.ker F_V).subtype.rTensor R x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a r =>
    rw [LinearMap.rTensor_tmul, frobT_tmul]
    have : F_V (a : V) = 0 := LinearMap.mem_ker.mp a.2
    simp [this]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem frobT_W (W : Submodule k V) (y : W ⊗[k] alphaP k R p) :
    frobTensor (R := R) p F_V (W.subtype.rTensor R ((alphaP k R p).subtype.lTensor W y)) = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a r =>
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, frobT_tmul]
    have : ((alphaP k R p).subtype r) ^ p = 0 := r.2
    rw [this, TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]

theorem bc_val (x : LinearMap.ker F_V ⊗[k] R) :
    ((baseChangeMap (R := R) p F_V x : LinearMap.ker (frobTensor (R := R) p F_V)) : V ⊗[k] R) =
      (LinearMap.ker F_V).subtype.rTensor R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a r => simp [baseChangeMap]
  | add x y hx hy => rw [map_add, Submodule.coe_add, hx, hy, map_add]

theorem bc_inj : Function.Injective (baseChangeMap (R := R) p F_V) := by
  intro x y h
  have h2 := congrArg Subtype.val h
  rw [bc_val, bc_val] at h2
  exact Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _) h2

theorem lin_indep_F (hk : Function.Surjective (frobenius k p)) (W : Submodule k V)
    (hW : IsCompl (LinearMap.ker F_V) W) {ι : Type} (b : Module.Basis ι k W) :
    LinearIndependent k (fun i => F_V (b i : V)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  choose c hc using fun j => hk (g j)
  have hsum : F_V (∑ j ∈ s, c j • (b j : V)) = 0 := by
    rw [map_sum]
    rw [← hg]
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearMap.map_smulₛₗ, hc j]
  have hK : ∑ j ∈ s, c j • (b j : V) ∈ LinearMap.ker F_V := hsum
  have hWm : ∑ j ∈ s, c j • (b j : V) ∈ W :=
    W.sum_mem fun j _ => W.smul_mem _ (b j).2
  have h0 : ∑ j ∈ s, c j • (b j : V) = 0 := by
    have := hW.disjoint
    rw [Submodule.disjoint_def] at this
    exact this _ hK hWm
  have h0' : ∑ j ∈ s, c j • b j = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa using h0
  have := linearIndependent_iff'.mp b.linearIndependent s c h0' i hi
  rw [← hc i, this, map_zero]

theorem W_lemma (hk : Function.Surjective (frobenius k p)) (W : Submodule k V)
    (hW : IsCompl (LinearMap.ker F_V) W) (y : W ⊗[k] R)
    (hy : frobTensor (R := R) p F_V (W.subtype.rTensor R y) = 0) :
    ∃ y' : W ⊗[k] alphaP k R p, (alphaP k R p).subtype.lTensor W y' = y := by
  classical
  set ι := Module.Basis.ofVectorSpaceIndex k W
  set b : Module.Basis ι k W := Module.Basis.ofVectorSpace k W
  set E : W ⊗[k] R ≃ₗ[k] (ι →₀ R) :=
    (LinearEquiv.rTensor R b.repr).trans (TensorProduct.finsuppScalarLeft k R ι)
  set s := E y
  have hEsymm : ∀ i (r : R), E.symm (Finsupp.single i r) = b i ⊗ₜ[k] r := by
    intro i r
    simp [E, LinearEquiv.rTensor, Module.Basis.repr_symm_single]
  have hyrep : y = ∑ i ∈ s.support, b i ⊗ₜ[k] s i := by
    have : y = E.symm s := by simp [s]
    rw [this]
    conv_lhs => rw [← Finsupp.sum_single s]
    rw [Finsupp.sum, map_sum]
    simp only [hEsymm]
  have hu := lin_indep_F p F_V hk W hW b
  set u := fun i => F_V (b i : V)
  have hpow : ∀ i, s i ^ p = 0 := by
    set t : (ι →₀ k) ⊗[k] R := ∑ i ∈ s.support, Finsupp.single i (1 : k) ⊗ₜ[k] (s i ^ p)
    have hT : (Finsupp.linearCombination k u).rTensor R t = 0 := by
      rw [← hy, hyrep]
      simp only [t, map_sum, LinearMap.rTensor_tmul, Finsupp.linearCombination_single, one_smul,
        frobT_tmul]
      rfl
    have ht : t = 0 :=
      Module.Flat.rTensor_preserves_injective_linearMap _ hu (by rw [hT, map_zero])
    intro j
    by_cases hj : j ∈ s.support
    · have := congrArg (fun z => TensorProduct.finsuppScalarLeft k R ι z j) ht
      simp only [t, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        TensorProduct.finsuppScalarLeft_apply_tmul_apply, Finsupp.single_apply, ite_smul,
        one_smul, zero_smul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      rw [Finset.sum_ite_eq'] at this
      simpa [hj] using this
    · rw [Finsupp.notMem_support_iff.mp hj]
      exact zero_pow (Fact.out : p.Prime).ne_zero
  refine ⟨∑ i ∈ s.support, b i ⊗ₜ[k] (⟨s i, hpow i⟩ : alphaP k R p), ?_⟩
  rw [map_sum, hyrep]
  simp

theorem decomp (hk : Function.Surjective (frobenius k p)) (W : Submodule k V)
    (hW : IsCompl (LinearMap.ker F_V) W) (z : V ⊗[k] R)
    (hz : frobTensor (R := R) p F_V z = 0) :
    ∃ (x : LinearMap.ker F_V ⊗[k] R) (y' : W ⊗[k] alphaP k R p),
      z = (LinearMap.ker F_V).subtype.rTensor R x +
        W.subtype.rTensor R ((alphaP k R p).subtype.lTensor W y') := by
  set K := LinearMap.ker F_V
  set x := (K.projectionOnto W hW).rTensor R z
  set y := (W.projectionOnto K hW.symm).rTensor R z
  have hzxy : z = K.subtype.rTensor R x + W.subtype.rTensor R y := by
    simp only [x, y, ← LinearMap.rTensor_comp_apply, ← LinearMap.add_apply,
      ← LinearMap.rTensor_add]
    have : K.subtype ∘ₗ K.projectionOnto W hW + W.subtype ∘ₗ W.projectionOnto K hW.symm =
        LinearMap.id := Submodule.projection_add_projection_eq_id hW
    rw [this, LinearMap.rTensor_id, LinearMap.id_apply]
  have hy : frobTensor (R := R) p F_V (W.subtype.rTensor R y) = 0 := by
    have := hz
    rw [hzxy, map_add, frobT_K, zero_add] at this
    exact this
  obtain ⟨y', hy'⟩ := W_lemma p F_V hk W hW y hy
  exact ⟨x, y', by rw [hy']; exact hzxy⟩

theorem part1 (hk : Function.Surjective (frobenius k p)) (W : Submodule k V)
    (hW : IsCompl (LinearMap.ker F_V) W) :
    Nonempty (LinearMap.ker (frobTensor (R := R) p F_V) ≃ₗ[k]
          ((LinearMap.ker F_V) ⊗[k] R) × (W ⊗[k] alphaP k R p)) := by
  set Φ : ((LinearMap.ker F_V ⊗[k] R) × (W ⊗[k] alphaP k R p)) →ₗ[k] V ⊗[k] R :=
    ((LinearMap.ker F_V).subtype.rTensor R).coprod (W.subtype.rTensor R ∘ₗ (alphaP k R p).subtype.lTensor W)
  have hmem : ∀ c, Φ c ∈ LinearMap.ker (frobTensor (R := R) p F_V) := by
    intro c
    show frobTensor (R := R) p F_V (Φ c) = 0
    simp only [Φ, LinearMap.coprod_apply, LinearMap.comp_apply, map_add, frobT_K, frobT_W,
      add_zero]
  set Φ' := Φ.codRestrict _ hmem
  have hπK : ((LinearMap.ker F_V).projectionOnto W hW).rTensor R ∘ₗ (LinearMap.ker F_V).subtype.rTensor R = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, Submodule.projectionOnto_comp_subtype, LinearMap.rTensor_id]
  have hπK0 : ((LinearMap.ker F_V).projectionOnto W hW).rTensor R ∘ₗ W.subtype.rTensor R = 0 := by
    rw [← LinearMap.rTensor_comp]
    have : (LinearMap.ker F_V).projectionOnto W hW ∘ₗ W.subtype = 0 := by
      ext w; simp
    rw [this, LinearMap.rTensor_zero]
  have hπW : (W.projectionOnto (LinearMap.ker F_V) hW.symm).rTensor R ∘ₗ W.subtype.rTensor R = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, Submodule.projectionOnto_comp_subtype, LinearMap.rTensor_id]
  have hπW0 : (W.projectionOnto (LinearMap.ker F_V) hW.symm).rTensor R ∘ₗ (LinearMap.ker F_V).subtype.rTensor R = 0 := by
    rw [← LinearMap.rTensor_comp]
    have : W.projectionOnto (LinearMap.ker F_V) hW.symm ∘ₗ (LinearMap.ker F_V).subtype = 0 := by
      ext w; simp
    rw [this, LinearMap.rTensor_zero]
  have hinj : Function.Injective Φ' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    have h' : Φ (x, y) = 0 := congrArg Subtype.val h
    simp only [Φ, LinearMap.coprod_apply, LinearMap.comp_apply] at h'
    have hx := congrArg (((LinearMap.ker F_V).projectionOnto W hW).rTensor R) h'
    rw [map_add, map_zero, ← LinearMap.comp_apply _ ((LinearMap.ker F_V).subtype.rTensor R), hπK,
      ← LinearMap.comp_apply _ (W.subtype.rTensor R), hπK0, LinearMap.id_apply,
      LinearMap.zero_apply, add_zero] at hx
    have hy := congrArg ((W.projectionOnto (LinearMap.ker F_V) hW.symm).rTensor R) h'
    rw [map_add, map_zero, ← LinearMap.comp_apply _ ((LinearMap.ker F_V).subtype.rTensor R), hπW0,
      ← LinearMap.comp_apply _ (W.subtype.rTensor R), hπW, LinearMap.id_apply,
      LinearMap.zero_apply, zero_add] at hy
    have hy' : y = 0 := Module.Flat.lTensor_preserves_injective_linearMap _
      (Submodule.injective_subtype _) (by rw [hy, map_zero])
    rw [hx, hy']; rfl
  have hsurj : Function.Surjective Φ' := by
    rintro ⟨z, hz⟩
    obtain ⟨x, y', h⟩ := decomp p F_V hk W hW z hz
    exact ⟨(x, y'), Subtype.ext (by show Φ (x, y') = z; rw [h]; rfl)⟩
  exact ⟨(LinearEquiv.ofBijective Φ' ⟨hinj, hsurj⟩).symm⟩

theorem tensor_bot (ha : alphaP k R p = ⊥) (W : Submodule k V) (y' : W ⊗[k] alphaP k R p) :
    y' = 0 := by
  induction y' using TensorProduct.induction_on with
  | zero => rfl
  | tmul a r =>
    have : r = 0 := by
      have hr : (r : R) ∈ (⊥ : Submodule k R) := ha ▸ r.2
      exact Subtype.ext ((Submodule.mem_bot k).mp hr)
    rw [this, TensorProduct.tmul_zero]
  | add a b ha' hb' => rw [ha', hb', add_zero]

theorem part2 (hk : Function.Surjective (frobenius k p)) :
    Function.Bijective (baseChangeMap (R := R) p F_V) ↔ F_V = 0 ∨ alphaP k R p = ⊥ := by
  set K := LinearMap.ker F_V
  constructor
  · intro hb
    by_contra hcon
    push Not at hcon
    obtain ⟨hF, ha⟩ := hcon
    obtain ⟨w, hw⟩ : ∃ w, F_V w ≠ 0 := by
      by_contra h; push Not at h; exact hF (LinearMap.ext h)
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
    have hz : w ⊗ₜ[k] r ∈ LinearMap.ker (frobTensor (R := R) p F_V) := by
      show frobTensor (R := R) p F_V (w ⊗ₜ[k] r) = 0
      rw [frobT_tmul, (mem_alphaP p r).mp hr, TensorProduct.tmul_zero]
    obtain ⟨x, hx⟩ := hb.2 ⟨_, hz⟩
    have hx' := congrArg Subtype.val hx
    rw [bc_val] at hx'
    -- functional vanishing on K
    have hwK : Submodule.Quotient.mk (p := K) w ≠ 0 := by
      rw [Ne, Submodule.Quotient.mk_eq_zero]; exact hw
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k hwK
    set φ := ψ ∘ₗ K.mkQ
    have hφK : φ ∘ₗ K.subtype = 0 := by
      ext a
      simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.subtype_apply,
        LinearMap.zero_apply]
      rw [(Submodule.Quotient.mk_eq_zero K).mpr a.2, map_zero]
    have e1 := congrArg (fun t => TensorProduct.lid k R (φ.rTensor R t)) hx'
    simp only at e1
    rw [← LinearMap.comp_apply (φ.rTensor R), ← LinearMap.rTensor_comp, hφK,
      LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul] at e1
    have hφw : φ w ≠ 0 := hψ
    apply hr0
    have := congrArg (fun t => (φ w)⁻¹ • t) e1
    simp only [smul_zero, inv_smul_smul₀ hφw] at this
    exact this.symm
  · intro h
    refine ⟨bc_inj p F_V, ?_⟩
    rintro ⟨z, hz⟩
    rcases h with hF | ha
    · have hKtop : K = ⊤ := by
        ext v; simp [K, hF]
      have hsurjK : Function.Surjective K.subtype := by
        intro v; exact ⟨⟨v, by rw [hKtop]; trivial⟩, rfl⟩
      obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective R hsurjK z
      exact ⟨x, Subtype.ext (by rw [bc_val, hx])⟩
    · obtain ⟨W, hW⟩ := Submodule.exists_isCompl K
      obtain ⟨x, y', h⟩ := decomp p F_V hk W hW z hz
      have hy0 : y' = 0 := tensor_bot p ha W y'
      refine ⟨x, Subtype.ext ?_⟩
      show (baseChangeMap (R := R) p F_V x : V ⊗[k] R) = z
      rw [bc_val, h, hy0, map_zero, map_zero, add_zero]

theorem frob_inj_iff : Function.Injective (frobenius R p) ↔ alphaP k R p = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro r hr
    rw [Submodule.mem_bot]
    apply h
    rw [map_zero, frobenius_def]
    exact hr
  · intro h
    rw [injective_iff_map_eq_zero]
    intro r hr
    rw [frobenius_def] at hr
    have : r ∈ alphaP k R p := hr
    rw [h] at this
    exact (Submodule.mem_bot k).mp this

end

instance dualCharP {k : Type} [Field k] (p : ℕ) [CharP k p] : CharP (DualNumber k) p :=
  charP_of_injective_algebraMap (algebraMap k (DualNumber k)).injective p

theorem part4 {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
      (∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : CharP R p),
        alphaP k R p = ⊥ ∧ ¬ Function.Surjective (frobenius R p)) ∧
      (∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : CharP R p),
        alphaP k R p ≠ ⊥ ∧
        ¬ Function.Bijective (baseChangeMap (k := k) (R := R) (V := k) p
          { toFun := frobenius k p
            map_add' := map_add (frobenius k p)
            map_smul' := fun c x => by
              change frobenius k p (c * x) = frobenius k p c * frobenius k p x
              exact map_mul (frobenius k p) c x })) := by
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  refine ⟨⟨Polynomial k, inferInstance, inferInstance, inferInstance, ?_, ?_⟩,
    ⟨DualNumber k, inferInstance, inferInstance, inferInstance, ?_, ?_⟩⟩
  · rw [eq_bot_iff]
    intro r hr
    rw [Submodule.mem_bot]
    exact pow_eq_zero_iff hp.ne_zero |>.mp hr
  · intro hs
    obtain ⟨f, hf⟩ := hs Polynomial.X
    rw [frobenius_def] at hf
    have := congrArg Polynomial.natDegree hf
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at this
    have : p ∣ 1 := ⟨_, this.symm⟩
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · intro h
    have hmem : (DualNumber.eps : DualNumber k) ∈ alphaP k (DualNumber k) p := by
      show DualNumber.eps ^ p = 0
      obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
      rw [hm, pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]
    rw [h, Submodule.mem_bot] at hmem
    have := congrArg TrivSqZeroExt.snd hmem
    simp at this
  · intro hb
    set F : k →ₛₗ[frobenius k p] k :=
      { toFun := frobenius k p
        map_add' := map_add (frobenius k p)
        map_smul' := fun c x => by
          change frobenius k p (c * x) = frobenius k p c * frobenius k p x
          exact map_mul (frobenius k p) c x } with hF
    have hz : (1 : k) ⊗ₜ[k] (DualNumber.eps : DualNumber k) ∈
        LinearMap.ker (frobTensor (R := DualNumber k) p F) := by
      show frobTensor (R := DualNumber k) p F ((1 : k) ⊗ₜ[k] DualNumber.eps) = 0
      have he : (DualNumber.eps : DualNumber k) ^ p = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
        rw [hm, pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]
      rw [frobT_tmul, he, TensorProduct.tmul_zero]
    have hker : ∀ a ∈ LinearMap.ker F, a = 0 := by
      intro a ha
      have : frobenius k p a = 0 := ha
      rw [frobenius_def] at this
      exact pow_eq_zero_iff hp.ne_zero |>.mp this
    have hsrc : ∀ x : LinearMap.ker F ⊗[k] DualNumber k, x = 0 := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul a r =>
        have : a = 0 := Subtype.ext (hker a a.2)
        rw [this, TensorProduct.zero_tmul]
      | add a b ha hb => rw [ha, hb, add_zero]
    obtain ⟨x, hx⟩ := hb.2 ⟨_, hz⟩
    rw [hsrc x, map_zero] at hx
    have h1 := congrArg (fun t : LinearMap.ker (frobTensor (R := DualNumber k) p F) =>
      TensorProduct.lid k (DualNumber k) (t : k ⊗[k] DualNumber k)) hx
    simp only [ZeroMemClass.coe_zero, map_zero, TensorProduct.lid_tmul, one_smul] at h1
    have := congrArg TrivSqZeroExt.snd h1
    simp at this

theorem sol : type_of% @OMA.S_mo_311262.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k R V _ _ _ _ _ p _ _ _ F_V hk
    exact ⟨bc_inj p F_V, fun W hW => part1 p F_V hk W hW⟩
  · intro k R V _ _ _ _ _ p _ _ _ F_V hk
    exact part2 p F_V hk
  · intro k R V _ _ _ _ _ p _ _ _ F_V hk
    rw [part2 p F_V hk, Function.Bijective, frob_inj_iff (k := k) p]
    tauto
  · intro k _ p _ _
    exact part4 p

end OMA.X210w5G

theorem OMA.solution : type_of% @OMA.S_mo_311262.main := OMA.X210w5G.sol
