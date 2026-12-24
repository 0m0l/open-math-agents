import OMAStatements.S_mo_428159

open CategoryTheory

namespace OMA_mo_428159_Proof

noncomputable section

def evalHom {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] :
    TensorProduct k (Module.Dual k W) V →ₗ[k] Module.Dual k (V →ₗ[k] W) :=
  TensorProduct.lift
    { toFun := fun ϕ =>
        { toFun := fun v =>
            { toFun := fun f => ϕ (f v)
              map_add' := fun f g => by simp
              map_smul' := fun c f => by simp }
          map_add' := fun v₁ v₂ => by ext f; simp
          map_smul' := fun c v => by ext f; simp }
      map_add' := fun ϕ₁ ϕ₂ => by ext v f; simp
      map_smul' := fun c ϕ => by ext v f; simp }

lemma evalHom_tmul {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ϕ : Module.Dual k W) (v : V) (f : V →ₗ[k] W) :
    evalHom (TensorProduct.tmul k ϕ v) f = ϕ (f v) := rfl

lemma evalHom_injective {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] :
    Function.Injective (evalHom (k := k) (V := V) (W := W)) := by
  intro t₁ t₂ h
  suffices h0 : t₁ - t₂ = 0 from sub_eq_zero.mp h0
  set t := t₁ - t₂
  have ht : evalHom t = 0 := by rw [map_sub, h, sub_self]
  let b := Module.finBasis k V
  have ht' : ∀ i : Fin (Module.finrank k V), ∀ w : W,
      evalHom t (b.constr k (fun j => if j = i then w else 0)) = 0 := by
    intro i w
    rw [ht]
    rfl
  have hrep : ∃ c : Fin (Module.finrank k V) → Module.Dual k W,
      t = ∑ i, TensorProduct.tmul k (c i) (b i) := by
    refine ⟨fun i => (TensorProduct.rid k (Module.Dual k W))
      ((TensorProduct.map LinearMap.id (b.coord i)) t), ?_⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul ϕ v =>
      have hv : v = ∑ i, b.coord i v • b i := (b.sum_repr v).symm
      conv_lhs => rw [hv]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [TensorProduct.smul_tmul']
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [TensorProduct.add_tmul]
  rcases hrep with ⟨c, hc⟩
  rw [hc]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hci : c i = 0 := by
    ext w
    have h0 := ht' i w
    rw [hc, map_sum, LinearMap.sum_apply] at h0
    simp only [evalHom_tmul, Module.Basis.constr_basis, apply_ite, map_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  rw [hci, TensorProduct.zero_tmul]

def evAll (k : Type) [Field k] {J : Type} [Fintype J]
    (F G : J → Type)
    [∀ j, AddCommGroup (F j)] [∀ j, Module k (F j)]
    [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)] :
    (∀ j : J, TensorProduct k (Module.Dual k (G j)) (F j)) →ₗ[k]
      Module.Dual k (∀ i : J, F i →ₗ[k] G i) :=
  ∑ j : J, ((LinearMap.dualMap (LinearMap.proj j)).comp evalHom).comp (LinearMap.proj j)

lemma evAll_sub (k : Type) [Field k] {J : Type} [Fintype J]
    (F G : J → Type)
    [∀ j, AddCommGroup (F j)] [∀ j, Module k (F j)]
    [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)]
    (a b : ∀ j : J, TensorProduct k (Module.Dual k (G j)) (F j)) :
    evAll k F G (a - b) = evAll k F G a - evAll k F G b := by
  have h : evAll k F G (a - b) + evAll k F G b = evAll k F G a := by
    rw [← map_add]
    congr 1
    ext j
    exact sub_add_cancel (a j) (b j)
  exact eq_sub_of_add_eq h

lemma evAll_single (k : Type) [Field k] {J : Type} [DecidableEq J] [Fintype J]
    (F G : J → Type)
    [∀ j, AddCommGroup (F j)] [∀ j, Module k (F j)]
    [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)]
    (j : J) (ϕ : Module.Dual k (G j)) (x : F j) (η : ∀ i : J, F i →ₗ[k] G i) :
    evAll k F G (Pi.single j (TensorProduct.tmul k ϕ x)) η = ϕ (η j x) := by
  rw [evAll, LinearMap.sum_apply, LinearMap.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [evalHom_tmul]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma evAll_injective (k : Type) [Field k] {J : Type} [DecidableEq J] [Fintype J]
    (F G : J → Type)
    [∀ j, AddCommGroup (F j)] [∀ j, Module k (F j)]
    [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)]
    [∀ j, FiniteDimensional k (F j)] :
    Function.Injective (evAll k F G) := by
  intro v₁ v₂ h
  ext j
  have hv : evAll k F G (v₁ - v₂) = 0 := by rw [evAll_sub, h, sub_self]
  suffices h0 : (v₁ - v₂) j = 0 from sub_eq_zero.mp h0
  apply evalHom_injective (k := k) (V := F j) (W := G j)
  ext f
  have h1 : evAll k F G (v₁ - v₂) (Pi.single j f) = 0 := by rw [hv]; rfl
  have h2 : evAll k F G (v₁ - v₂) (Pi.single j f) = evalHom ((v₁ - v₂) j) f := by
    rw [evAll, LinearMap.sum_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [← h2, h1]
  simp

lemma evalHom_surjective {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] :
    Function.Surjective (evalHom (k := k) (V := V) (W := W)) := by
  intro ψ
  let bV := Module.finBasis k V
  let bW := Module.finBasis k W
  let E : Fin (Module.finrank k V) → Fin (Module.finrank k W) → (V →ₗ[k] W) :=
    fun i j => bV.constr k (fun i' => if i' = i then bW j else 0)
  refine ⟨∑ i, ∑ j, ψ (E i j) • TensorProduct.tmul k (bW.coord j) (bV i), ?_⟩
  apply LinearMap.ext
  intro f
  have hf : f = ∑ i, ∑ j, bW.coord j (f (bV i)) • E i j := by
    apply bV.ext
    intro i₀
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, E, Module.Basis.constr_basis]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte]
      exact (bW.sum_repr (f (bV i₀))).symm
    · intro i _ hi
      simp [hi.symm]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  conv_rhs => rw [hf, map_sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, evalHom_tmul,
    smul_eq_mul, mul_comm]

lemma evAll_bijective (k : Type) [Field k] {J : Type} [DecidableEq J] [Fintype J]
    (F G : J → Type)
    [∀ j, AddCommGroup (F j)] [∀ j, Module k (F j)]
    [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)]
    [∀ j, FiniteDimensional k (F j)]
    [∀ j, FiniteDimensional k (G j)] :
    Function.Bijective (evAll k F G) := by
  refine ⟨evAll_injective k F G, fun ψ => ?_⟩
  have hpre : ∀ j : J, ∃ t : TensorProduct k (Module.Dual k (G j)) (F j),
      evalHom t = ψ.comp (LinearMap.single k (fun i : J => F i →ₗ[k] G i) j) :=
    fun j => evalHom_surjective _
  choose v hv using hpre
  refine ⟨v, ?_⟩
  apply LinearMap.ext
  intro η
  have hη : η = ∑ j : J, LinearMap.single k (fun i : J => F i →ₗ[k] G i) j (η j) := by
    ext j
    simp [Finset.sum_apply, LinearMap.single_apply]
  conv_rhs => rw [hη, map_sum]
  rw [evAll, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := congr_arg (fun L : Module.Dual k (F j →ₗ[k] G j) => L (η j)) (hv j)
  simpa using hj

lemma eq_zero_of_forall_dual_eq_zero {k M : Type} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (y : M) (hy : ∀ ϕ : Module.Dual k M, ϕ y = 0) : y = 0 := by
  let b := Module.finBasis k M
  rw [← b.sum_repr y]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : b.repr y i = 0 := by
    have := hy (b.coord i)
    simpa [Module.Basis.coord_apply] using this
  simp [h0]

lemma dualAnnihilator_dualCoannihilator_eq_self {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (W : Submodule k (Module.Dual k V)) :
    Submodule.dualAnnihilator (Submodule.dualCoannihilator W) = W := by
  have hle : W ≤ Submodule.dualAnnihilator (Submodule.dualCoannihilator W) := by
    intro w hw
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    rw [Submodule.mem_dualCoannihilator] at hv
    exact hv w hw
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  -- 1. finrank W.dualCoannihilator + finrank W = finrank V
  let ev : V →ₗ[k] Module.Dual k W :=
    W.subtype.dualMap.comp (Module.evalEquiv k V).toLinearMap
  have hker1 : LinearMap.ker ev = Submodule.dualCoannihilator W := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_dualCoannihilator, ev, LinearMap.comp_apply,
      Module.evalEquiv_toLinearMap]
    constructor
    · intro h w hw
      have := congr_arg (fun ψ : Module.Dual k W => ψ ⟨w, hw⟩) h
      simpa using this
    · intro h
      ext ⟨w, hw⟩
      simpa using h w hw
  have hsurj1 : Function.Surjective ev := by
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let g := W.projectionOnto W' hW'
    intro ψ
    refine ⟨(Module.evalEquiv k V).symm (ψ.comp g), ?_⟩
    ext ⟨w, hw⟩
    simp only [ev, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    change ψ ((W.projectionOnto W' hW') (⟨w, hw⟩ : W)) = ψ ⟨w, hw⟩
    exact congr_arg ψ (Submodule.projectionOnto_apply_left hW' ⟨w, hw⟩)
  have h1 : Module.finrank k (Submodule.dualCoannihilator W) + Module.finrank k W =
      Module.finrank k V := by
    have hr := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hsurj1, finrank_top,
      Subspace.dual_finrank_eq (K := k) (V := W), hker1] at hr
    omega
  -- 2. finrank U.dualAnnihilator + finrank U = finrank V for U = W.dualCoannihilator
  let U := Submodule.dualCoannihilator W
  let resU : Module.Dual k V →ₗ[k] Module.Dual k U := U.subtype.dualMap
  have hker2 : LinearMap.ker resU = Submodule.dualAnnihilator U := by
    ext ϕ
    simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, resU]
    constructor
    · intro h v hv
      have := congr_arg (fun ψ : Module.Dual k U => ψ ⟨v, hv⟩) h
      simpa using this
    · intro h
      ext ⟨v, hv⟩
      simpa using h v hv
  have hsurj2 : Function.Surjective resU := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective U.subtype (Submodule.ker_subtype U)
    intro ψ
    refine ⟨ψ.comp g, ?_⟩
    ext ⟨v, hv⟩
    change ψ (g (U.subtype ⟨v, hv⟩)) = ψ ⟨v, hv⟩
    have hgv : g (U.subtype ⟨v, hv⟩) = ⟨v, hv⟩ :=
      congr_arg (fun L : U →ₗ[k] U => L ⟨v, hv⟩) hg
    rw [hgv]
  have h2 : Module.finrank k (Submodule.dualAnnihilator U) + Module.finrank k U =
      Module.finrank k V := by
    have hr := LinearMap.finrank_range_add_finrank_ker resU
    rw [LinearMap.range_eq_top.mpr hsurj2, finrank_top,
      Subspace.dual_finrank_eq (K := k) (V := U),
      Subspace.dual_finrank_eq (K := k) (V := V), hker2] at hr
    omega
  change Module.finrank k U + Module.finrank k W = Module.finrank k V at h1
  change Module.finrank k W = Module.finrank k U.dualAnnihilator
  omega

end

end OMA_mo_428159_Proof

open OMA_mo_428159_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_428159.main := by
  intro k _ J _ _ _ F G _ _ _ _ _ _ Fmap Gmap
  let : Fintype J := Fintype.ofFinite J
  let res : Module.Dual k (∀ i : J, F i →ₗ[k] G i) →ₗ[k]
      Module.Dual k (OMA.S_mo_428159.NatSpace Fmap Gmap) :=
    LinearMap.dualMap (OMA.S_mo_428159.NatSpace Fmap Gmap).subtype
  let f : (∀ j : J, TensorProduct k (Module.Dual k (G j)) (F j)) →ₗ[k]
      Module.Dual k (OMA.S_mo_428159.NatSpace Fmap Gmap) :=
    res.comp (evAll k F G)
  have hf_surj : Function.Surjective f := by
    have hres : Function.Surjective res := by
      obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
        (OMA.S_mo_428159.NatSpace Fmap Gmap).subtype (Submodule.ker_subtype _)
      intro ψ
      refine ⟨ψ.comp g, ?_⟩
      ext η
      change ψ (g ((OMA.S_mo_428159.NatSpace Fmap Gmap).subtype η)) = ψ η
      have hη : g ((OMA.S_mo_428159.NatSpace Fmap Gmap).subtype η) = η :=
        congr_arg (fun L : _ →ₗ[k] _ => L η) hg
      rw [hη]
    exact hres.comp (evAll_bijective k F G).2
  have hf_ker : LinearMap.ker f = OMA.S_mo_428159.CoendRel Fmap Gmap := by
    apply le_antisymm
    · intro v hv
      let W : Submodule k (Module.Dual k (∀ i : J, F i →ₗ[k] G i)) :=
        Submodule.map (evAll k F G) (OMA.S_mo_428159.CoendRel Fmap Gmap)
      have hNat : OMA.S_mo_428159.NatSpace Fmap Gmap = Submodule.dualCoannihilator W := by
        ext η
        simp only [Submodule.mem_dualCoannihilator, W, Submodule.mem_map]
        constructor
        · intro hη _ ⟨w, hw, hweq⟩
          rw [← hweq]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨j, j', u, ϕ, x, rfl⟩
            rw [evAll_sub, LinearMap.sub_apply, evAll_single, evAll_single]
            simp [hη u x]
          · simp
          · intro x y _ _ hx hy; simp [hx, hy]
          · intro c x _ hx; simp [hx]
        · intro hη j j' u x
          rw [← sub_eq_zero]
          refine eq_zero_of_forall_dual_eq_zero (k := k) (M := G j') _ fun ϕ => ?_
          have hmem :
              Pi.single j (TensorProduct.tmul k (ϕ.comp (Gmap u)) x) -
              Pi.single j' (TensorProduct.tmul k ϕ (Fmap u x)) ∈
              OMA.S_mo_428159.CoendRel Fmap Gmap :=
            Submodule.subset_span ⟨j, j', u, ϕ, x, rfl⟩
          have h0 := hη _ ⟨_, hmem, rfl⟩
          rw [evAll_sub, LinearMap.sub_apply, evAll_single, evAll_single] at h0
          simpa [map_sub] using h0
      have hv' : evAll k F G v ∈ Submodule.dualAnnihilator (OMA.S_mo_428159.NatSpace Fmap Gmap) := by
        rw [Submodule.mem_dualAnnihilator]
        intro η hη
        have := LinearMap.mem_ker.mp hv
        have := congr_arg (fun ψ => ψ ⟨η, hη⟩) this
        simpa [f, res] using this
      rw [hNat, dualAnnihilator_dualCoannihilator_eq_self] at hv'
      rcases hv' with ⟨w, hw, heq⟩
      exact (evAll_injective k F G heq) ▸ hw
    · unfold OMA.S_mo_428159.CoendRel
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, j', u, ϕ, x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext η
      change evAll k F G (Pi.single j (TensorProduct.tmul k (ϕ.comp (Gmap u)) x) -
        Pi.single j' (TensorProduct.tmul k ϕ (Fmap u x))) η.1 = 0
      rw [evAll_sub, LinearMap.sub_apply, evAll_single, evAll_single]
      simp [η.2 u x]
  refine ⟨f, hf_surj, hf_ker, ?_⟩
  intro j ϕ x η
  simp [f, res, evAll_single]
