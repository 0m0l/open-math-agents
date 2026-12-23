import OMAStatements.S_mo_211694

/-!
# Disproof of MathOverflow 211694

Source: https://mathoverflow.net/questions/211694
Credit: @Andyi955

Over any field k (in particular k = ℚ), consider the infinite-dimensional k-vector space
V = ℤ →₀ k with basis {e_n : n ∈ ℤ} and the shift braiding
  Ψ(e_m ⊗ e_n) = e_{n+1} ⊗ e_{m+1},
i.e., Ψ(v ⊗ w) = T(w) ⊗ T(v) where T is the right-shift automorphism on V.
1. Ψ is an invertible Yang-Baxter operator (braiding) on V.
2. Ψ is biinvertible: the flat map V^* ⊗ V ≃ V ⊗ V^* sending f ⊗ v ↦ T(v) ⊗ (f ∘ T)
   is a k-linear isomorphism matching flatEval Ψ.
3. Ψ cannot be realized via a left-left Yetter-Drinfeld structure over any Hopf algebra H
   (even without invertibility of the antipode): the slice subspace
     U = { (f ⊗ id)(δ(e_0)) : f ∈ H^* } ⊆ V
   is finite-dimensional, contains e_0 (via the counit ε), and by coassociativity of δ
   is closed under T (since T(u) = (ψ ⊗ id)(δ(u)) for ψ(h) = e_1^*(h · e_0)).
   Hence e_n = T^n(e_0) ∈ U for all n ∈ ℕ, contradicting finite-dimensionality of U.
-/

namespace MO211694Proof

open scoped TensorProduct

abbrev ShiftSpace (k : Type) [Field k] := ℤ →₀ k

noncomputable def shiftEquiv (k : Type) [Field k] : ShiftSpace k ≃ₗ[k] ShiftSpace k :=
  Finsupp.domLCongr (Equiv.addRight (1 : ℤ))

lemma shiftEquiv_single (k : Type) [Field k] (n : ℤ) (c : k) :
    shiftEquiv k (Finsupp.single n c) = Finsupp.single (n + 1) c := by
  simp [shiftEquiv]

noncomputable def shiftPsiEquiv (k : Type) [Field k] :
    (ShiftSpace k ⊗[k] ShiftSpace k) ≃ₗ[k] (ShiftSpace k ⊗[k] ShiftSpace k) :=
  (TensorProduct.comm k (ShiftSpace k) (ShiftSpace k)).trans
    (TensorProduct.congr (shiftEquiv k) (shiftEquiv k))

lemma shiftPsiEquiv_tmul (k : Type) [Field k] (v w : ShiftSpace k) :
    shiftPsiEquiv k (v ⊗ₜ[k] w) = shiftEquiv k w ⊗ₜ[k] shiftEquiv k v := rfl

noncomputable def shiftBraiding (k : Type) [Field k] :
    OMA.S_mo_211694.Braiding k (ShiftSpace k) where
  toEquiv := shiftPsiEquiv k
  braid_eq := by
    apply TensorProduct.ext'
    intro uv w
    induction uv using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        simp [shiftPsiEquiv_tmul]
    | add x y hx hy =>
        simp [TensorProduct.add_tmul, map_add, hx, hy]

noncomputable def shiftDualEquiv (k : Type) [Field k] :
    Module.Dual k (ShiftSpace k) ≃ₗ[k] Module.Dual k (ShiftSpace k) where
  toFun f := f ∘ₗ (shiftEquiv k).toLinearMap
  invFun g := g ∘ₗ (shiftEquiv k).symm.toLinearMap
  map_add' f₁ f₂ := by ext w; simp
  map_smul' c f := by ext w; simp
  left_inv f := by ext w; simp
  right_inv g := by ext w; simp

lemma shiftBraiding_biinvertible (k : Type) [Field k] :
    OMA.S_mo_211694.IsBiinvertible k (ShiftSpace k) (shiftBraiding k) := by
  refine ⟨(TensorProduct.comm k (Module.Dual k (ShiftSpace k)) (ShiftSpace k)).trans
    (TensorProduct.congr (shiftEquiv k) (shiftDualEquiv k)), ?_⟩
  apply TensorProduct.ext'
  intro f v
  ext w
  simp [OMA.S_mo_211694.dualTensorToEnd, OMA.S_mo_211694.flatEval, shiftBraiding,
    shiftPsiEquiv_tmul, shiftDualEquiv]

noncomputable def sliceMap (k H V : Type) [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V]
    (yd : OMA.S_mo_211694.LeftYetterDrinfeld k H V) (v₀ : V) :
    Module.Dual k H →ₗ[k] V where
  toFun f := TensorProduct.lid k V (f.rTensor V (yd.coaction v₀))
  map_add' f₁ f₂ := by simp [LinearMap.rTensor_add]
  map_smul' c f := by simp [LinearMap.rTensor_smul]

lemma mem_range_sliceMap_self (k H V : Type) [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V]
    (yd : OMA.S_mo_211694.LeftYetterDrinfeld k H V) (v₀ : V) :
    v₀ ∈ LinearMap.range (sliceMap k H V yd v₀) := by
  refine ⟨Coalgebra.counit (R := k) (A := H), ?_⟩
  simpa [sliceMap] using LinearMap.congr_fun yd.counit_coaction v₀

lemma finite_range_sliceMap (k H V : Type) [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V]
    (yd : OMA.S_mo_211694.LeftYetterDrinfeld k H V) (v₀ : V) :
    Module.Finite k (LinearMap.range (sliceMap k H V yd v₀)) := by
  rcases TensorProduct.exists_finset (R := k) (yd.coaction v₀) with ⟨s, hs⟩
  let W : Submodule k V := Submodule.span k (Prod.snd '' (s : Set (H × V)))
  have hle : LinearMap.range (sliceMap k H V yd v₀) ≤ W := by
    rintro _ ⟨f, rfl⟩
    change TensorProduct.lid k V (f.rTensor V (yd.coaction v₀)) ∈ W
    rw [hs, map_sum, map_sum]
    refine Submodule.sum_mem W fun p hp => ?_
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    exact Submodule.smul_mem W (f p.1) (Submodule.subset_span ⟨p, hp, rfl⟩)
  have hW : Module.Finite k W :=
    Module.Finite.span_of_finite k ((Finset.finite_toSet s).image Prod.snd)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

noncomputable def dualMul (k H : Type) [Field k] [Ring H] [Algebra k H]
    (f ψ : Module.Dual k H) : (H ⊗[k] H) →ₗ[k] k :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun h₁ h₂ => f h₁ * ψ h₂)
      (fun h₁ h₁' h₂ => by simp [add_mul])
      (fun c h₁ h₂ => by simp [mul_assoc])
      (fun h₁ h₂ h₂' => by simp [mul_add])
      (fun c h₁ h₂ => by simp [mul_left_comm]))

noncomputable def dualConv (k H : Type) [Field k] [Ring H] [HopfAlgebra k H]
    (f ψ : Module.Dual k H) : Module.Dual k H :=
  dualMul k H f ψ ∘ₗ Coalgebra.comul (R := k) (A := H)

lemma coaction_lid_rTensor (k H V : Type) [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V]
    (yd : OMA.S_mo_211694.LeftYetterDrinfeld k H V) (f : Module.Dual k H)
    (z : H ⊗[k] V) :
    yd.coaction (TensorProduct.lid k V (f.rTensor V z)) =
      TensorProduct.lid k (H ⊗[k] V) (f.rTensor (H ⊗[k] V) (yd.coaction.lTensor H z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul h v => simp
  | add x y hx hy => simp [map_add, hx, hy]

lemma lid_rTensor_lid_rTensor_assoc (k H V : Type) [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module k V] (f ψ : Module.Dual k H) (w : (H ⊗[k] H) ⊗[k] V) :
    TensorProduct.lid k V
      (ψ.rTensor V
        (TensorProduct.lid k (H ⊗[k] V)
          (f.rTensor (H ⊗[k] V) (TensorProduct.assoc k H H V w)))) =
      TensorProduct.lid k V ((dualMul k H f ψ).rTensor V w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul hh v =>
      induction hh using TensorProduct.induction_on with
      | zero => simp
      | tmul h₁ h₂ =>
          simp [dualMul, mul_smul]
      | add a b ha hb =>
          simp [TensorProduct.add_tmul, map_add, ha, hb]
  | add x y hx hy => simp [map_add, hx, hy]

lemma sliceMap_coaction_eq (k H V : Type) [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V]
    (yd : OMA.S_mo_211694.LeftYetterDrinfeld k H V)
    (f ψ : Module.Dual k H) (v₀ : V) :
    TensorProduct.lid k V (ψ.rTensor V (yd.coaction (sliceMap k H V yd v₀ f))) =
      sliceMap k H V yd v₀ (dualConv k H f ψ) := by
  change TensorProduct.lid k V
      (ψ.rTensor V (yd.coaction (TensorProduct.lid k V (f.rTensor V (yd.coaction v₀))))) =
    TensorProduct.lid k V ((dualMul k H f ψ ∘ₗ Coalgebra.comul (R := k) (A := H)).rTensor V (yd.coaction v₀))
  rw [coaction_lid_rTensor]
  have hco : yd.coaction.lTensor H (yd.coaction v₀) =
      TensorProduct.assoc k H H V ((Coalgebra.comul (R := k) (A := H)).rTensor V (yd.coaction v₀)) := by
    simpa [LinearMap.comp_apply] using (LinearMap.congr_fun yd.coassoc v₀).symm
  rw [hco, lid_rTensor_lid_rTensor_assoc, LinearMap.rTensor_comp]
  rfl

lemma lid_rTensor_ydActSwap (k H V : Type) [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module k V]
    (action : H →ₐ[k] Module.End k V) (φ : Module.Dual k V) (w₀ : V) (z : H ⊗[k] V) :
    TensorProduct.lid k V
      (φ.rTensor V (OMA.S_mo_211694.ydActSwap k H V action z w₀)) =
      TensorProduct.lid k V
        ((φ ∘ₗ action.toLinearMap.flip w₀).rTensor V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul h v =>
      simp [OMA.S_mo_211694.ydActSwap]
  | add x y hx hy =>
      simp [map_add, hx, hy]

lemma shiftBraiding_not_realizable (k : Type) [Field k] :
    ¬ OMA.S_mo_211694.IsRealizableViaYD k (ShiftSpace k) (shiftBraiding k) := by
  rintro ⟨H, hRing, hHopf, _, yd, hbraid⟩
  let v₀ : ShiftSpace k := Finsupp.single (0 : ℤ) (1 : k)
  let U : Submodule k (ShiftSpace k) := LinearMap.range (sliceMap k H (ShiftSpace k) yd v₀)
  have hv₀ : v₀ ∈ U := mem_range_sliceMap_self k H (ShiftSpace k) yd v₀
  have hfinU : Module.Finite k U := finite_range_sliceMap k H (ShiftSpace k) yd v₀
  let φ : Module.Dual k (ShiftSpace k) := Finsupp.lapply (1 : ℤ)
  let ψ : Module.Dual k H := φ ∘ₗ yd.action.toLinearMap.flip v₀
  have hshift_eq : ∀ u : ShiftSpace k,
      shiftEquiv k u = TensorProduct.lid k (ShiftSpace k) (ψ.rTensor (ShiftSpace k) (yd.coaction u)) := by
    intro u
    have hb := LinearMap.congr_fun hbraid (u ⊗ₜ[k] v₀)
    have hact : OMA.S_mo_211694.ydActSwap k H (ShiftSpace k) yd.action (yd.coaction u) v₀ =
        shiftEquiv k v₀ ⊗ₜ[k] shiftEquiv k u := by
      simpa [OMA.S_mo_211694.ydBraiding, shiftBraiding, shiftPsiEquiv_tmul] using hb
    have h1 := congrArg (fun t => TensorProduct.lid k (ShiftSpace k) (φ.rTensor (ShiftSpace k) t)) hact
    rw [lid_rTensor_ydActSwap] at h1
    have hφ : φ (shiftEquiv k v₀) = 1 := by
      simp [φ, v₀, shiftEquiv_single]
    simpa [ψ, hφ] using h1.symm
  have hclosed : ∀ u ∈ U, shiftEquiv k u ∈ U := by
    rintro _ ⟨f, rfl⟩
    rw [hshift_eq, sliceMap_coaction_eq]
    exact ⟨dualConv k H f ψ, rfl⟩
  have he_mem : ∀ n : ℕ, Finsupp.single (n : ℤ) (1 : k) ∈ U := by
    intro n
    induction n with
    | zero => simpa [v₀] using hv₀
    | succ n ih =>
        have hstep := hclosed _ ih
        simpa [shiftEquiv_single, Nat.cast_succ] using hstep
  let embed : (ℕ →₀ k) →ₗ[k] U :=
    Finsupp.lsum k (fun n => LinearMap.toSpanSingleton k U ⟨Finsupp.single (n : ℤ) (1 : k), he_mem n⟩)
  have hinj : Function.Injective embed := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext n
    have hval : (embed x : ShiftSpace k) = 0 := congrArg Subtype.val hx
    have hsum : (embed x : ShiftSpace k) = x.sum (fun m c => c • Finsupp.single (m : ℤ) (1 : k)) := by
      simp [embed, Finsupp.lsum_apply, Finsupp.sum]
    have heval := congrArg (fun g : ShiftSpace k => g (n : ℤ)) (hsum.symm.trans hval)
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at heval
    have hsingle : (∑ m ∈ x.support, if (m : ℤ) = (n : ℤ) then x m else 0) = x n := by
      by_cases hn : n ∈ x.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro m _ hmn
          simp [hmn]
        · intro hnot
          exact absurd hn hnot
      · rw [Finsupp.notMem_support_iff.mp hn]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmn : m ≠ n := fun h => hn (h ▸ hm)
        simp [hmn]
    rw [← hsingle]
    simpa [Finsupp.sum] using heval
  have : Module.Finite k U := hfinU
  have : IsNoetherian k U := isNoetherian_of_isNoetherianRing_of_finite k U
  have hfinNatSpace : Module.Finite k (ℕ →₀ k) := Module.Finite.of_injective embed hinj
  rcases hfinNatSpace.fg_top with ⟨t, ht⟩
  let N : ℕ := (t.biUnion Finsupp.support).sup id + 1
  have hzero : ∀ y ∈ Submodule.span k (t : Set (ℕ →₀ k)), y N = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
        have hx' : x ∈ t := hx
        by_contra hne
        have hNmem : N ∈ t.biUnion Finsupp.support :=
          Finset.mem_biUnion.mpr ⟨x, hx', Finsupp.mem_support_iff.mpr hne⟩
        have hle : N ≤ (t.biUnion Finsupp.support).sup id := Finset.le_sup (f := id) hNmem
        omega
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have hmemN : Finsupp.single N (1 : k) ∈ Submodule.span k (t : Set (ℕ →₀ k)) := by
    rw [ht]
    trivial
  have h10 : (1 : k) = 0 := by
    simpa using hzero (Finsupp.single N (1 : k)) hmemN
  exact one_ne_zero h10

end MO211694Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211694.main) := by
  intro hmain
  have hiff := hmain ℚ (MO211694Proof.ShiftSpace ℚ) (MO211694Proof.shiftBraiding ℚ)
  exact MO211694Proof.shiftBraiding_not_realizable ℚ
    (hiff.mpr (MO211694Proof.shiftBraiding_biinvertible ℚ))
