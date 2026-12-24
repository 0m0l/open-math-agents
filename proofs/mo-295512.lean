import OMAStatements.S_mo_295512

/-!
# Solution to MathOverflow 295512

We prove that over any field `K` of characteristic `0`, every conilpotent cocommutative
non-counital differential graded coalgebra `C` belongs to the smallest full subcategory of
`ConilDGCoalg K` containing all trivial co-square-zero extensions `E(X)` and closed under
quasi-isomorphisms, homotopy pushouts, and small filtered colimits.

## Proof outline

1. **Coradical filtration.** For each `m : ℕ`, define `F_{m+1}(C) = ker(Δ^[m+1])`. Using the
   chain-map property of `Δ^[m+1]`, graded cocommutativity, and exactness of tensor products over
   the field `K`, each `F_{m+1}(C)` is a conilpotent dg-subcoalgebra of `C` and `Δ` maps
   `F_{m+2}(C)` into `F_{m+1}(C) ⊗ F_{m+1}(C)`.
2. **Inductive attachment via a primitive mapping-fiber coalgebra.** The base stage `F_1(C)` has
   zero comultiplication, so `F_1(C) = E(F_1(C))`. For `ι : D = F_{m+1}(C) ↪ E = F_{m+2}(C)` with
   quotient chain complex `Q = E / D` and lifted comultiplication `μ : E → D ⊗ D`, equip the
   mapping-fiber complex `D̃_n = E_n × Q_{n+1}`, `d(e, q) = (d_E e, π(e) - d_Q q)`, with the
   comultiplication `Δ(e, q) = (j ⊗ j)(μ(e))` where `j : D ↪ D̃` is `y ↦ (ι(y), 0)`. Then `D̃` is
   a conilpotent cocommutative non-counital dg-coalgebra, `j : D → D̃` is a quasi-isomorphism,
   `ψ : E(Q[-1]) → D̃` (`q ↦ (0, q)`) is a cofibration with primitive image, and the categorical
   pushout of `E(0) ← E(Q[-1]) → D̃` in `ConilDGCoalg K` is `E`.
3. **Filtered colimit exhaustion.** By conilpotency, `C` is the sequential (hence small filtered)
   colimit `colim_m F_{m+1}(C)` in `ConilDGCoalg K`.
-/

section Mo295512Proof

open CategoryTheory CategoryTheory.Limits OMA.S_mo_295512

universe u

/-! ### Extensionality, identity quasi-isomorphisms, and graded tensor functoriality -/

private lemma chainHom_ext {K : Type u} [Field K] {X Y : ChainCx.{u} K}
    {φ ψ : ChainHom X Y} (h : ∀ (n : ℤ) (x : X.V n), φ.f n x = ψ.f n x) : φ = ψ := by
  cases φ
  cases ψ
  congr
  funext n
  exact LinearMap.ext (h n)

private lemma coalgHom_ext {K : Type u} [Field K] {C D : ConilDGCoalg.{u} K}
    {φ ψ : C ⟶ D}
    (h : ∀ (n : ℤ) (x : C.X.V n),
      (CoalgHom.toChainHom (C := C) (D := D) φ).f n x =
        (CoalgHom.toChainHom (C := C) (D := D) ψ).f n x) :
    φ = ψ :=
  match φ, ψ with
  | ⟨f₁, _⟩, ⟨f₂, _⟩ => by
      have hf : f₁ = f₂ := chainHom_ext h
      subst hf
      rfl

private lemma isQuasiIso_id {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) :
    IsQuasiIso (𝟙 C) := by
  intro n
  have heq : (CoalgHom.toChainHom (C := C) (D := C) (𝟙 C)).homologyMap n = LinearMap.id := by
    ext ⟨_, _⟩
    rfl
  rw [heq]
  exact Function.bijective_id

private lemma tensorMap_coeff {K : Type u} [Field K] {U U' W W' : GradedVec.{u} K}
    (φ : ∀ k : ℤ, U.V k →ₗ[K] U'.V k) (ψ : ∀ k : ℤ, W.V k →ₗ[K] W'.V k) (n : ℤ)
    (z : (GradedTensor U W).V n) (pq : TensorIdx n) :
    (tensorMap φ ψ n z) pq = TensorProduct.map (φ pq.1.1) (ψ pq.1.2) (z pq) := by
  let lhs : (GradedTensor U W).V n →+ TensorProduct K (U'.V pq.1.1) (W'.V pq.1.2) :=
    (DirectSum.component K (TensorIdx n)
      (fun ij => TensorProduct K (U'.V ij.1.1) (W'.V ij.1.2)) pq).toAddMonoidHom.comp
      (tensorMap φ ψ n).toAddMonoidHom
  let rhs : (GradedTensor U W).V n →+ TensorProduct K (U'.V pq.1.1) (W'.V pq.1.2) :=
    (TensorProduct.map (φ pq.1.1) (ψ pq.1.2)).toAddMonoidHom.comp
      (DirectSum.component K (TensorIdx n)
        (fun ij => TensorProduct K (U.V ij.1.1) (W.V ij.1.2)) pq).toAddMonoidHom
  have hExt :
      (DirectSum.component K (TensorIdx n)
          (fun ij => TensorProduct K (U'.V ij.1.1) (W'.V ij.1.2)) pq).comp (tensorMap φ ψ n) =
        (TensorProduct.map (φ pq.1.1) (ψ pq.1.2)).comp
          (DirectSum.component K (TensorIdx n)
            (fun ij => TensorProduct K (U.V ij.1.1) (W.V ij.1.2)) pq) := by
    apply DirectSum.linearMap_ext
    intro ij
    apply LinearMap.ext
    intro t
    simp only [LinearMap.comp_apply, tensorMap, DirectSum.toModule_lof, tensorIncl]
    by_cases hij : ij = pq
    · subst hij
      simp only [DirectSum.component.lof_self]
    · rw [DirectSum.component.of, DirectSum.component.of, dif_neg hij, dif_neg hij, map_zero]
  exact DFunLike.congr_fun hExt z

private lemma tensorMap_id {K : Type u} [Field K] (U W : GradedVec.{u} K) (n : ℤ) :
    tensorMap (U := U) (W := W) (fun _ => LinearMap.id) (fun _ => LinearMap.id) n =
      LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro pq
  apply TensorProduct.ext'
  intro x y
  exact (DirectSum.toModule_lof K (φ := fun ij : TensorIdx n =>
    (tensorIncl U W ij.2).comp (TensorProduct.map LinearMap.id LinearMap.id)) pq (x ⊗ₜ[K] y)).trans
    rfl

private lemma tensorMap_comp {K : Type u} [Field K] {U₁ U₂ U₃ W₁ W₂ W₃ : GradedVec.{u} K}
    (φ₂ : ∀ k : ℤ, U₂.V k →ₗ[K] U₃.V k) (φ₁ : ∀ k : ℤ, U₁.V k →ₗ[K] U₂.V k)
    (ψ₂ : ∀ k : ℤ, W₂.V k →ₗ[K] W₃.V k) (ψ₁ : ∀ k : ℤ, W₁.V k →ₗ[K] W₂.V k) (n : ℤ) :
    tensorMap (fun k => (φ₂ k).comp (φ₁ k)) (fun k => (ψ₂ k).comp (ψ₁ k)) n =
      (tensorMap φ₂ ψ₂ n).comp (tensorMap φ₁ ψ₁ n) := by
  apply DirectSum.linearMap_ext
  intro pq
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, tensorMap, DirectSum.toModule_lof, tensorIncl,
    TensorProduct.map_tmul]

private lemma tensorMap_zero_right {K : Type u} [Field K] {U U' W W' : GradedVec.{u} K}
    (φ : ∀ k : ℤ, U.V k →ₗ[K] U'.V k) (n : ℤ) (z : (GradedTensor U W).V n) :
    tensorMap φ (fun k => (0 : W.V k →ₗ[K] W'.V k)) n z = 0 := by
  have h : tensorMap φ (fun k => (0 : W.V k →ₗ[K] W'.V k)) n = 0 := by
    apply DirectSum.linearMap_ext
    intro pq
    apply TensorProduct.ext'
    intro x y
    simp [tensorMap, tensorIncl]
  exact DFunLike.congr_fun h z

private lemma tensorDiff_comm {K : Type u} [Field K] {X X' Y Y' : ChainCx.{u} K}
    (φ : ChainHom X X') (ψ : ChainHom Y Y') {a b : ℤ} (h : a = b + 1)
    (z : (GradedTensor X.toGradedVec Y.toGradedVec).V a) :
    tensorDiff X' Y' h (tensorMap φ.f ψ.f a z) = tensorMap φ.f ψ.f b (tensorDiff X Y h z) := by
  have hExt :
      (tensorDiff X' Y' h).comp (tensorMap φ.f ψ.f a) =
        (tensorMap φ.f ψ.f b).comp (tensorDiff X Y h) := by
    apply DirectSum.linearMap_ext
    intro pq
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, tensorMap, tensorDiff, tensorIncl, DirectSum.toModule_lof,
      TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.id_apply,
      map_add, map_smul, φ.comm (sub_add_cancel pq.1.1 1).symm x,
      ψ.comm (sub_add_cancel pq.1.2 1).symm y]
  exact DFunLike.congr_fun hExt z

private lemma tensorBraid_natural {K : Type u} [Field K] {U U' W W' : GradedVec.{u} K}
    (φ : ∀ k : ℤ, U.V k →ₗ[K] U'.V k) (ψ : ∀ k : ℤ, W.V k →ₗ[K] W'.V k) (n : ℤ)
    (z : (GradedTensor U W).V n) :
    tensorBraid U' W' n (tensorMap φ ψ n z) = tensorMap ψ φ n (tensorBraid U W n z) := by
  have hExt :
      (tensorBraid U' W' n).comp (tensorMap φ ψ n) =
        (tensorMap ψ φ n).comp (tensorBraid U W n) := by
    apply DirectSum.linearMap_ext
    intro pq
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, tensorMap, tensorBraid, tensorIncl, DirectSum.toModule_lof,
      TensorProduct.map_tmul, LinearMap.smul_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      map_smul]
  exact DFunLike.congr_fun hExt z

private lemma tensorAssoc_natural {K : Type u} [Field K] {U U' V V' W W' : GradedVec.{u} K}
    (φ : ∀ k : ℤ, U.V k →ₗ[K] U'.V k) (ψ : ∀ k : ℤ, V.V k →ₗ[K] V'.V k)
    (χ : ∀ k : ℤ, W.V k →ₗ[K] W'.V k) (n : ℤ)
    (t : (GradedTensor (GradedTensor U V) W).V n) :
    tensorAssoc U' V' W' n (tensorMap (tensorMap φ ψ) χ n t) =
      tensorMap φ (tensorMap ψ χ) n (tensorAssoc U V W n t) := by
  have hExt :
      (tensorAssoc U' V' W' n).comp (tensorMap (tensorMap φ ψ) χ n) =
        (tensorMap φ (tensorMap ψ χ) n).comp (tensorAssoc U V W n) := by
    apply DirectSum.linearMap_ext
    intro uv
    apply TensorProduct.ext'
    intro xy z
    let lhsM : (GradedTensor U V).V uv.1.1 →ₗ[K] (GradedTensor U' (GradedTensor V' W')).V n :=
      (tensorAssoc U' V' W' n).comp
        ((tensorMap (tensorMap φ ψ) χ n).comp
          ((tensorIncl (GradedTensor U V) W uv.2).comp
            ((TensorProduct.mk K ((GradedTensor U V).V uv.1.1) (W.V uv.1.2)).flip z)))
    let rhsM : (GradedTensor U V).V uv.1.1 →ₗ[K] (GradedTensor U' (GradedTensor V' W')).V n :=
      (tensorMap φ (tensorMap ψ χ) n).comp
        ((tensorAssoc U V W n).comp
          ((tensorIncl (GradedTensor U V) W uv.2).comp
            ((TensorProduct.mk K ((GradedTensor U V).V uv.1.1) (W.V uv.1.2)).flip z)))
    suffices hM : lhsM = rhsM from DFunLike.congr_fun hM xy
    apply DirectSum.linearMap_ext
    intro pq
    apply TensorProduct.ext'
    intro x y
    simp only [lhsM, rhsM, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      tensorIncl, tensorMap, tensorAssoc, DirectSum.toModule_lof, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compr₂_apply]
  exact DFunLike.congr_fun hExt t

/-! ### Linear algebra of kernels and tensor intersections over a field -/

private noncomputable def projOfSub {K : Type u} [Field K] {V : Type u} [AddCommGroup V]
    [Module K V] (M : Submodule K V) : V →ₗ[K] M :=
  M.projectionOnto _ (Classical.choose_spec (Submodule.exists_isCompl M))

private lemma projOfSub_apply_coe {K : Type u} [Field K] {V : Type u} [AddCommGroup V]
    [Module K V] (M : Submodule K V) (y : M) : projOfSub M (y : V) = y :=
  Submodule.projectionOnto_apply_left
    (Classical.choose_spec (Submodule.exists_isCompl M)) y

private lemma projOfSub_comp_subtype {K : Type u} [Field K] {V : Type u} [AddCommGroup V]
    [Module K V] (M : Submodule K V) : (projOfSub M).comp M.subtype = LinearMap.id :=
  LinearMap.ext (projOfSub_apply_coe M)

private lemma exists_factor_of_ker_le {K : Type u} [Field K] {U V W : Type u}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (g : U →ₗ[K] V) (e : U →ₗ[K] W)
    (hle : LinearMap.ker g ≤ LinearMap.ker e) :
    ∃ h : V →ₗ[K] W, h.comp g = e := by
  let liftE : (U ⧸ LinearMap.ker g) →ₗ[K] W := (LinearMap.ker g).liftQ e hle
  let eqv : (U ⧸ LinearMap.ker g) ≃ₗ[K] LinearMap.range g := g.quotKerEquivRange
  let pr : V →ₗ[K] LinearMap.range g := projOfSub (LinearMap.range g)
  refine ⟨liftE.comp (eqv.symm.toLinearMap.comp pr), LinearMap.ext fun u => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [show pr (g u) = ⟨g u, LinearMap.mem_range_self g u⟩ from
    projOfSub_apply_coe (LinearMap.range g) ⟨g u, LinearMap.mem_range_self g u⟩]
  have heqv : eqv.symm.toLinearMap ⟨g u, LinearMap.mem_range_self g u⟩ =
      (LinearMap.ker g).mkQ u :=
    eqv.injective (LinearEquiv.apply_symm_apply eqv _)
  rw [heqv]
  rfl

private lemma tensor_subtype_proj_eq {K : Type u} [Field K] {U₁ V₁ U₂ V₂ : Type u}
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup U₂] [Module K U₂] [AddCommGroup V₂] [Module K V₂]
    (g₁ : U₁ →ₗ[K] V₁) (g₂ : U₂ →ₗ[K] V₂) (t : TensorProduct K U₁ U₂)
    (hR : TensorProduct.map LinearMap.id g₂ t = 0)
    (hL : TensorProduct.map g₁ LinearMap.id t = 0) :
    TensorProduct.map (LinearMap.ker g₁).subtype (LinearMap.ker g₂).subtype
      (TensorProduct.map (projOfSub (LinearMap.ker g₁)) (projOfSub (LinearMap.ker g₂)) t) = t := by
  let M₁ := LinearMap.ker g₁
  let M₂ := LinearMap.ker g₂
  let π₁ : U₁ →ₗ[K] U₁ := M₁.subtype.comp (projOfSub M₁)
  let π₂ : U₂ →ₗ[K] U₂ := M₂.subtype.comp (projOfSub M₂)
  have hker₂ : LinearMap.ker g₂ ≤ LinearMap.ker (LinearMap.id - π₂) := by
    intro u hu
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      π₂]
    rw [show projOfSub M₂ u = ⟨u, hu⟩ from projOfSub_apply_coe M₂ ⟨u, hu⟩]
    exact sub_self u
  have hker₁ : LinearMap.ker g₁ ≤ LinearMap.ker (LinearMap.id - π₁) := by
    intro u hu
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      π₁]
    rw [show projOfSub M₁ u = ⟨u, hu⟩ from projOfSub_apply_coe M₁ ⟨u, hu⟩]
    exact sub_self u
  obtain ⟨h₂, hh₂⟩ := exists_factor_of_ker_le g₂ (LinearMap.id - π₂) hker₂
  obtain ⟨h₁, hh₁⟩ := exists_factor_of_ker_le g₁ (LinearMap.id - π₁) hker₁
  have hfix₂ : TensorProduct.map LinearMap.id π₂ t = t := by
    have h0 : TensorProduct.map (LinearMap.id : U₁ →ₗ[K] U₁) (LinearMap.id - π₂) t = 0 := by
      rw [← hh₂]
      change (TensorProduct.map (LinearMap.id.comp LinearMap.id) (h₂.comp g₂)) t = 0
      rw [TensorProduct.map_comp, LinearMap.comp_apply, hR, map_zero]
    have hsub : TensorProduct.map (LinearMap.id : U₁ →ₗ[K] U₁) (LinearMap.id - π₂) =
        LinearMap.id - TensorProduct.map LinearMap.id π₂ :=
      TensorProduct.ext' fun a b => TensorProduct.tmul_sub a b (π₂ b)
    rw [hsub, LinearMap.sub_apply, LinearMap.id_apply] at h0
    exact (sub_eq_zero.mp h0).symm
  have hfix₁ : TensorProduct.map π₁ LinearMap.id t = t := by
    have h0 : TensorProduct.map (LinearMap.id - π₁) (LinearMap.id : U₂ →ₗ[K] U₂) t = 0 := by
      rw [← hh₁]
      change (TensorProduct.map (h₁.comp g₁) (LinearMap.id.comp LinearMap.id)) t = 0
      rw [TensorProduct.map_comp, LinearMap.comp_apply, hL, map_zero]
    have hsub : TensorProduct.map (LinearMap.id - π₁) (LinearMap.id : U₂ →ₗ[K] U₂) =
        LinearMap.id - TensorProduct.map π₁ LinearMap.id :=
      TensorProduct.ext' fun a b => TensorProduct.sub_tmul a (π₁ a) b
    rw [hsub, LinearMap.sub_apply, LinearMap.id_apply] at h0
    exact (sub_eq_zero.mp h0).symm
  calc
    TensorProduct.map M₁.subtype M₂.subtype
        (TensorProduct.map (projOfSub M₁) (projOfSub M₂) t)
      = TensorProduct.map π₁ π₂ t := by
          rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    _ = TensorProduct.map π₁ LinearMap.id (TensorProduct.map LinearMap.id π₂ t) := by
          rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
            LinearMap.id_comp]
    _ = t := by rw [hfix₂, hfix₁]

private lemma tensorMap_leftInverse {K : Type u} [Field K] {M₁ U₁ M₂ U₂ : GradedVec.{u} K}
    (ι₁ : ∀ k : ℤ, M₁.V k →ₗ[K] U₁.V k) (ι₂ : ∀ k : ℤ, M₂.V k →ₗ[K] U₂.V k)
    (ρ₁ : ∀ k : ℤ, U₁.V k →ₗ[K] M₁.V k) (ρ₂ : ∀ k : ℤ, U₂.V k →ₗ[K] M₂.V k)
    (h₁ : ∀ k : ℤ, (ρ₁ k).comp (ι₁ k) = LinearMap.id)
    (h₂ : ∀ k : ℤ, (ρ₂ k).comp (ι₂ k) = LinearMap.id) (n : ℤ) :
    (tensorMap ρ₁ ρ₂ n).comp (tensorMap ι₁ ι₂ n) = LinearMap.id := by
  rw [← tensorMap_comp]
  simp only [h₁, h₂]
  exact tensorMap_id M₁ M₂ n

private lemma tensorMap_injective {K : Type u} [Field K] {M₁ U₁ M₂ U₂ : GradedVec.{u} K}
    (ι₁ : ∀ k : ℤ, M₁.V k →ₗ[K] U₁.V k) (ι₂ : ∀ k : ℤ, M₂.V k →ₗ[K] U₂.V k)
    (ρ₁ : ∀ k : ℤ, U₁.V k →ₗ[K] M₁.V k) (ρ₂ : ∀ k : ℤ, U₂.V k →ₗ[K] M₂.V k)
    (h₁ : ∀ k : ℤ, (ρ₁ k).comp (ι₁ k) = LinearMap.id)
    (h₂ : ∀ k : ℤ, (ρ₂ k).comp (ι₂ k) = LinearMap.id) (n : ℤ) :
    Function.Injective (tensorMap ι₁ ι₂ n) := by
  have hinv := tensorMap_leftInverse ι₁ ι₂ ρ₁ ρ₂ h₁ h₂ n
  intro a b hab
  have := congrArg (tensorMap ρ₁ ρ₂ n) hab
  simpa only [← LinearMap.comp_apply, hinv, LinearMap.id_apply] using this

private lemma tensorMap3_injective {K : Type u} [Field K] {M U : GradedVec.{u} K}
    (ι : ∀ k : ℤ, M.V k →ₗ[K] U.V k) (ρ : ∀ k : ℤ, U.V k →ₗ[K] M.V k)
    (hρ : ∀ k : ℤ, (ρ k).comp (ι k) = LinearMap.id) (n : ℤ) :
    Function.Injective (tensorMap ι (tensorMap ι ι) n) :=
  tensorMap_injective ι (tensorMap ι ι) ρ (tensorMap ρ ρ) hρ
    (tensorMap_leftInverse ι ι ρ ρ hρ hρ) n

/-! ### Iterated comultiplication and the coradical filtration -/

private noncomputable def tensorPowMap {K : Type u} [Field K] {U W : GradedVec.{u} K}
    (φ : ∀ m : ℤ, U.V m →ₗ[K] W.V m) :
    ∀ (k : ℕ) (n : ℤ), (TensorPow U k).V n →ₗ[K] (TensorPow W k).V n
  | 0, n => φ n
  | k + 1, n => tensorMap φ (tensorPowMap φ k) n

private lemma tensorPowMap_leftInverse {K : Type u} [Field K] {M U : GradedVec.{u} K}
    (ι : ∀ m : ℤ, M.V m →ₗ[K] U.V m) (ρ : ∀ m : ℤ, U.V m →ₗ[K] M.V m)
    (hρ : ∀ m : ℤ, (ρ m).comp (ι m) = LinearMap.id) :
    ∀ (k : ℕ) (n : ℤ), (tensorPowMap ρ k n).comp (tensorPowMap ι k n) = LinearMap.id
  | 0, n => hρ n
  | k + 1, n => tensorMap_leftInverse ι (tensorPowMap ι k) ρ (tensorPowMap ρ k)
      hρ (tensorPowMap_leftInverse ι ρ hρ k) n

private lemma iterComul_intertwine {K : Type u} [Field K] {U W : GradedVec.{u} K}
    (ΔU : ∀ n : ℤ, U.V n →ₗ[K] (GradedTensor U U).V n)
    (ΔW : ∀ n : ℤ, W.V n →ₗ[K] (GradedTensor W W).V n)
    (φ : ∀ n : ℤ, U.V n →ₗ[K] W.V n)
    (hφ : ∀ (n : ℤ) (x : U.V n), tensorMap φ φ n (ΔU n x) = ΔW n (φ n x)) :
    ∀ (k : ℕ) (n : ℤ) (x : U.V n),
      tensorPowMap φ k n (iterComul U ΔU k n x) = iterComul W ΔW k n (φ n x)
  | 0, _, _ => rfl
  | k + 1, n, x => by
      have ih : ∀ m : ℤ, (tensorPowMap φ k m).comp (iterComul U ΔU k m) =
          (iterComul W ΔW k m).comp (φ m) :=
        fun m => LinearMap.ext (iterComul_intertwine ΔU ΔW φ hφ k m)
      change (tensorMap φ (tensorPowMap φ k) n).comp
          (tensorMap (fun _ => LinearMap.id) (iterComul U ΔU k) n) (ΔU n x) =
        tensorMap (fun _ => LinearMap.id) (iterComul W ΔW k) n (ΔW n (φ n x))
      rw [← tensorMap_comp]
      simp only [LinearMap.comp_id, ih]
      have hrewrite :
          tensorMap (U := U) (W := U) (fun m => (LinearMap.id : W.V m →ₗ[K] W.V m).comp (φ m))
            (fun m => (iterComul W ΔW k m).comp (φ m)) n =
          (tensorMap (fun _ => LinearMap.id) (iterComul W ΔW k) n).comp (tensorMap φ φ n) :=
        tensorMap_comp _ _ _ _ n
      change tensorMap (U := U) (W := U)
          (fun m => (LinearMap.id : W.V m →ₗ[K] W.V m).comp (φ m))
          (fun m => (iterComul W ΔW k m).comp (φ m)) n (ΔU n x) = _
      rw [hrewrite, LinearMap.comp_apply, hφ n x]

private lemma iterComul_one {K : Type u} [Field K] (U : GradedVec.{u} K)
    (Δ : ∀ n : ℤ, U.V n →ₗ[K] (GradedTensor U U).V n) (n : ℤ) :
    iterComul U Δ 1 n = Δ n := by
  change (tensorMap (fun _ => LinearMap.id) (fun _ => LinearMap.id) n).comp (Δ n) = Δ n
  rw [tensorMap_id, LinearMap.id_comp]

private noncomputable def tensorPowDiff {K : Type u} [Field K] (X : ChainCx.{u} K) :
    ∀ (k : ℕ) {a b : ℤ}, a = b + 1 →
      (TensorPow X.toGradedVec k).V a →ₗ[K] (TensorPow X.toGradedVec k).V b
  | 0, _, _, h => X.d h
  | k + 1, a, b, h =>
      DirectSum.toModule K (TensorIdx a) ((TensorPow X.toGradedVec (k + 1)).V b) fun pq =>
        TensorProduct.lift
          (LinearMap.compl₁₂
              (LinearMap.compr₂
                (TensorProduct.mk K (X.V (pq.1.1 - 1)) ((TensorPow X.toGradedVec k).V pq.1.2))
                (tensorIncl X.toGradedVec (TensorPow X.toGradedVec k)
                  (add_right_cancel (b := (1 : ℤ))
                    ((add_right_comm (pq.1.1 - 1) pq.1.2 1).trans
                      ((congrArg (· + pq.1.2) (sub_add_cancel pq.1.1 1)).trans (pq.2.trans h))))))
              (X.d (sub_add_cancel pq.1.1 1).symm) LinearMap.id +
            koszulSign K pq.1.1 •
              LinearMap.compl₁₂
                (LinearMap.compr₂
                  (TensorProduct.mk K (X.V pq.1.1) ((TensorPow X.toGradedVec k).V (pq.1.2 - 1)))
                  (tensorIncl X.toGradedVec (TensorPow X.toGradedVec k)
                    (add_right_cancel (b := (1 : ℤ))
                      ((add_assoc pq.1.1 (pq.1.2 - 1) 1).trans
                        ((congrArg (pq.1.1 + ·) (sub_add_cancel pq.1.2 1)).trans (pq.2.trans h))))))
                LinearMap.id (tensorPowDiff X k (sub_add_cancel pq.1.2 1).symm))

private lemma iterComul_comm_d {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) :
    ∀ (k : ℕ) {a b : ℤ} (h : a = b + 1) (x : C.X.V a),
      tensorPowDiff C.X k h (iterComul C.X.toGradedVec C.comul k a x) =
        iterComul C.X.toGradedVec C.comul k b (C.X.d h x)
  | 0, _, _, _, _ => rfl
  | k + 1, a, b, h, x => by
      have ih : ∀ {p q : ℤ} (hp : p = q + 1) (y : C.X.V p),
          tensorPowDiff C.X k hp (iterComul C.X.toGradedVec C.comul k p y) =
            iterComul C.X.toGradedVec C.comul k q (C.X.d hp y) :=
        fun hp y => iterComul_comm_d C k hp y
      have hStep :
          (tensorPowDiff C.X (k + 1) h).comp
            (tensorMap (fun _ => LinearMap.id) (iterComul C.X.toGradedVec C.comul k) a) =
          (tensorMap (fun _ => LinearMap.id) (iterComul C.X.toGradedVec C.comul k) b).comp
            (tensorDiff C.X C.X h) := by
        apply DirectSum.linearMap_ext
        intro pq
        apply TensorProduct.ext'
        intro u v
        let ψ := iterComul C.X.toGradedVec C.comul k
        let h1 : pq.1.1 - 1 + pq.1.2 = b := by have := pq.2; omega
        let h2 : pq.1.1 + (pq.1.2 - 1) = b := by have := pq.2; omega
        let P := TensorPow C.X.toGradedVec k
        let du := C.X.d (sub_add_cancel pq.1.1 1).symm u
        let dv := C.X.d (sub_add_cancel pq.1.2 1).symm v
        have eL1 : tensorMap (fun _ => LinearMap.id) ψ a
            (tensorIncl C.X.toGradedVec C.X.toGradedVec pq.2 (u ⊗ₜ[K] v)) =
            tensorIncl C.X.toGradedVec P pq.2 (u ⊗ₜ[K] ψ pq.1.2 v) :=
          (DirectSum.toModule_lof K (φ := fun ij : TensorIdx a =>
            (tensorIncl C.X.toGradedVec P ij.2).comp
              (TensorProduct.map LinearMap.id (ψ ij.1.2))) pq (u ⊗ₜ[K] v)).trans
            (congrArg (tensorIncl C.X.toGradedVec P pq.2)
              (TensorProduct.map_tmul LinearMap.id (ψ pq.1.2) u v))
        have eL2 : tensorPowDiff C.X (k + 1) h
            (tensorIncl C.X.toGradedVec P pq.2 (u ⊗ₜ[K] ψ pq.1.2 v)) =
            tensorIncl C.X.toGradedVec P h1 (du ⊗ₜ[K] ψ pq.1.2 v) +
            koszulSign K pq.1.1 •
              tensorIncl C.X.toGradedVec P h2
                (u ⊗ₜ[K] tensorPowDiff C.X k (sub_add_cancel pq.1.2 1).symm (ψ pq.1.2 v)) := by
          rw [tensorPowDiff]
          exact DirectSum.toModule_lof K (M := fun ij : TensorIdx a =>
            TensorProduct K (C.X.V ij.1.1) (P.V ij.1.2)) pq (u ⊗ₜ[K] ψ pq.1.2 v)
        have eR1 : tensorDiff C.X C.X h
            (tensorIncl C.X.toGradedVec C.X.toGradedVec pq.2 (u ⊗ₜ[K] v)) =
            tensorIncl C.X.toGradedVec C.X.toGradedVec h1 (du ⊗ₜ[K] v) +
            koszulSign K pq.1.1 •
              tensorIncl C.X.toGradedVec C.X.toGradedVec h2 (u ⊗ₜ[K] dv) :=
          DirectSum.toModule_lof K (M := fun ij : TensorIdx a =>
            TensorProduct K (C.X.V ij.1.1) (C.X.V ij.1.2)) pq (u ⊗ₜ[K] v)
        have eR2 : tensorMap (fun _ => LinearMap.id) ψ b
            (tensorIncl C.X.toGradedVec C.X.toGradedVec h1 (du ⊗ₜ[K] v)) =
            tensorIncl C.X.toGradedVec P h1 (du ⊗ₜ[K] ψ pq.1.2 v) :=
          (DirectSum.toModule_lof K (φ := fun ij : TensorIdx b =>
            (tensorIncl C.X.toGradedVec P ij.2).comp
              (TensorProduct.map LinearMap.id (ψ ij.1.2))) ⟨(pq.1.1 - 1, pq.1.2), h1⟩
              (du ⊗ₜ[K] v)).trans
            (congrArg (tensorIncl C.X.toGradedVec P h1)
              (TensorProduct.map_tmul LinearMap.id (ψ pq.1.2) du v))
        have eR3 : tensorMap (fun _ => LinearMap.id) ψ b
            (tensorIncl C.X.toGradedVec C.X.toGradedVec h2 (u ⊗ₜ[K] dv)) =
            tensorIncl C.X.toGradedVec P h2 (u ⊗ₜ[K] ψ (pq.1.2 - 1) dv) :=
          (DirectSum.toModule_lof K (φ := fun ij : TensorIdx b =>
            (tensorIncl C.X.toGradedVec P ij.2).comp
              (TensorProduct.map LinearMap.id (ψ ij.1.2))) ⟨(pq.1.1, pq.1.2 - 1), h2⟩
              (u ⊗ₜ[K] dv)).trans
            (congrArg (tensorIncl C.X.toGradedVec P h2)
              (TensorProduct.map_tmul LinearMap.id (ψ (pq.1.2 - 1)) u dv))
        change tensorPowDiff C.X (k + 1) h
            (tensorMap (fun _ => LinearMap.id) ψ a
              (tensorIncl C.X.toGradedVec C.X.toGradedVec pq.2 (u ⊗ₜ[K] v))) =
          tensorMap (fun _ => LinearMap.id) ψ b
            (tensorDiff C.X C.X h
              (tensorIncl C.X.toGradedVec C.X.toGradedVec pq.2 (u ⊗ₜ[K] v)))
        rw [eL1, eL2, ih (sub_add_cancel pq.1.2 1).symm v, eR1, map_add, map_smul, eR2, eR3]
      exact (DFunLike.congr_fun hStep (C.comul a x)).trans
        (congrArg (tensorMap (fun _ => LinearMap.id) (iterComul C.X.toGradedVec C.comul k) b)
          (C.comul_d h x))

private noncomputable def iterComulNextMap {K : Type u} [Field K] (U : GradedVec.{u} K)
    (Δ : ∀ n : ℤ, U.V n →ₗ[K] (GradedTensor U U).V n) :
    ∀ (k : ℕ) (n : ℤ), (TensorPow U (k + 1)).V n →ₗ[K] (TensorPow U (k + 2)).V n
  | 0, n => tensorMap (fun _ => LinearMap.id) (iterComul U Δ 1) n
  | k + 1, n => tensorMap (fun _ => LinearMap.id) (iterComulNextMap U Δ k) n

private lemma iterComul_succ_eq {K : Type u} [Field K] (U : GradedVec.{u} K)
    (Δ : ∀ n : ℤ, U.V n →ₗ[K] (GradedTensor U U).V n) :
    ∀ (k : ℕ) (n : ℤ),
      iterComul U Δ (k + 2) n = (iterComulNextMap U Δ k n).comp (iterComul U Δ (k + 1) n)
  | 0, n => by
      change (tensorMap (fun _ => LinearMap.id) (iterComul U Δ 1) n).comp (Δ n) =
        (tensorMap (fun _ => LinearMap.id) (iterComul U Δ 1) n).comp (iterComul U Δ 1 n)
      rw [iterComul_one]
  | k + 1, n => by
      have ih : ∀ m : ℤ, iterComul U Δ (k + 2) m =
          (iterComulNextMap U Δ k m).comp (iterComul U Δ (k + 1) m) :=
        iterComul_succ_eq U Δ k
      change (tensorMap (fun _ => LinearMap.id) (iterComul U Δ (k + 2)) n).comp (Δ n) =
        ((tensorMap (fun _ => LinearMap.id) (iterComulNextMap U Δ k) n).comp
          (tensorMap (fun _ => LinearMap.id) (iterComul U Δ (k + 1)) n)).comp (Δ n)
      rw [← tensorMap_comp, show iterComul U Δ (k + 2) =
        fun m => (iterComulNextMap U Δ k m).comp (iterComul U Δ (k + 1) m) from funext ih]
      rfl

private lemma iterComul_zero_mono {K : Type u} [Field K] (U : GradedVec.{u} K)
    (Δ : ∀ k : ℤ, U.V k →ₗ[K] (GradedTensor U U).V k) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    {n : ℤ} {x : U.V n} (hx : iterComul U Δ (m₁ + 1) n x = 0) :
    iterComul U Δ (m₂ + 1) n x = 0 := by
  induction h with
  | refl => exact hx
  | @step k _ ih =>
      rw [iterComul_succ_eq U Δ k n, LinearMap.comp_apply, ih, map_zero]

private noncomputable def coradSub {K : Type u} [Field K] (C : ConilDGCoalg.{u} K)
    (m : ℕ) (n : ℤ) : Submodule K (C.X.V n) :=
  LinearMap.ker (iterComul C.X.toGradedVec C.comul (m + 1) n)

private lemma coradSub_d_mem {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) (m : ℕ)
    {a b : ℤ} (h : a = b + 1) {x : C.X.V a} (hx : x ∈ coradSub C m a) :
    C.X.d h x ∈ coradSub C m b := by
  change iterComul C.X.toGradedVec C.comul (m + 1) b (C.X.d h x) = 0
  rw [← iterComul_comm_d C (m + 1) h x,
    show iterComul C.X.toGradedVec C.comul (m + 1) a x = 0 from hx, map_zero]

private noncomputable def coradCx {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) (m : ℕ) :
    ChainCx.{u} K where
  V n := coradSub C m n
  d h :=
    { toFun := fun x => ⟨C.X.d h x.1, coradSub_d_mem C m h x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (C.X.d h) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (C.X.d h) r x.1) }
  d_sq h1 h2 x := Subtype.ext (C.X.d_sq h1 h2 x.1)

private noncomputable def coradInclCx {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) (m : ℕ) :
    ChainHom (coradCx C m) C.X where
  f n := (coradSub C m n).subtype
  comm _ _ := rfl

private noncomputable def coradStepCx {K : Type u} [Field K] (C : ConilDGCoalg.{u} K)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : ChainHom (coradCx C m₁) (coradCx C m₂) where
  f _ := Submodule.inclusion fun _ hx => iterComul_zero_mono C.X.toGradedVec C.comul h hx
  comm _ _ := rfl

private noncomputable def coradRetr {K : Type u} [Field K] (C : ConilDGCoalg.{u} K)
    (m : ℕ) (n : ℤ) : C.X.V n →ₗ[K] (coradCx C m).V n :=
  projOfSub (coradSub C m n)

private lemma coradRetr_comp_incl {K : Type u} [Field K] (C : ConilDGCoalg.{u} K)
    (m : ℕ) (n : ℤ) : (coradRetr C m n).comp ((coradInclCx C m).f n) = LinearMap.id :=
  projOfSub_comp_subtype (coradSub C m n)

private noncomputable def coradLiftMap {K : Type u} [Field K] (C : ConilDGCoalg.{u} K)
    (m : ℕ) (n : ℤ) :
    (coradCx C (m + 1)).V n →ₗ[K]
      (GradedTensor (coradCx C m).toGradedVec (coradCx C m).toGradedVec).V n :=
  (tensorMap (coradRetr C m) (coradRetr C m) n).comp
    ((C.comul n).comp ((coradInclCx C (m + 1)).f n))

private lemma coradLiftMap_spec {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) (m : ℕ)
    (n : ℤ) (x : (coradCx C (m + 1)).V n) :
    tensorMap (coradInclCx C m).f (coradInclCx C m).f n (coradLiftMap C m n x) =
      C.comul n x.1 := by
  let φ := iterComul C.X.toGradedVec C.comul (m + 1)
  have hRight : tensorMap (fun _ => LinearMap.id) φ n (C.comul n x.1) = 0 := x.2
  have hLeft : tensorMap φ (fun _ => LinearMap.id) n (C.comul n x.1) = 0 := by
    rw [← C.cocomm n x.1, ← tensorBraid_natural (fun _ => LinearMap.id) φ n (C.comul n x.1),
      hRight, map_zero]
  apply DirectSum.ext
  intro pq
  rw [tensorMap_coeff, coradLiftMap, LinearMap.comp_apply, LinearMap.comp_apply, tensorMap_coeff]
  have hRpq : TensorProduct.map LinearMap.id (φ pq.1.2) ((C.comul n x.1) pq) = 0 := by
    have := congrArg
      (fun w : (GradedTensor C.X.toGradedVec (TensorPow C.X.toGradedVec (m + 1))).V n => w pq)
      hRight
    rwa [tensorMap_coeff] at this
  have hLpq : TensorProduct.map (φ pq.1.1) LinearMap.id ((C.comul n x.1) pq) = 0 := by
    have := congrArg
      (fun w : (GradedTensor (TensorPow C.X.toGradedVec (m + 1)) C.X.toGradedVec).V n => w pq)
      hLeft
    rwa [tensorMap_coeff] at this
  exact tensor_subtype_proj_eq (φ pq.1.1) (φ pq.1.2) ((C.comul n x.1) pq) hRpq hLpq

private lemma coradLiftMap_d {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) (m : ℕ)
    {a b : ℤ} (h : a = b + 1) (x : (coradCx C (m + 1)).V a) :
    tensorDiff (coradCx C m) (coradCx C m) h (coradLiftMap C m a x) =
      coradLiftMap C m b ((coradCx C (m + 1)).d h x) := by
  apply tensorMap_injective (coradInclCx C m).f (coradInclCx C m).f
    (coradRetr C m) (coradRetr C m) (coradRetr_comp_incl C m) (coradRetr_comp_incl C m) b
  rw [← tensorDiff_comm (coradInclCx C m) (coradInclCx C m) h, coradLiftMap_spec,
    coradLiftMap_spec]
  exact C.comul_d h x.1

private noncomputable def coradComul {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) :
    ∀ (m : ℕ) (n : ℤ),
      (coradCx C m).V n →ₗ[K]
        (GradedTensor (coradCx C m).toGradedVec (coradCx C m).toGradedVec).V n
  | 0, _ => 0
  | m + 1, n =>
      (tensorMap (coradStepCx C (Nat.le_succ m)).f (coradStepCx C (Nat.le_succ m)).f n).comp
        (coradLiftMap C m n)

private lemma coradComul_intertwine {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) :
    ∀ (m : ℕ) (n : ℤ) (x : (coradCx C m).V n),
      tensorMap (coradInclCx C m).f (coradInclCx C m).f n (coradComul C m n x) =
        C.comul n x.1
  | 0, n, x => by
      have hx : iterComul C.X.toGradedVec C.comul 1 n x.1 = 0 := x.2
      rw [iterComul_one] at hx
      exact ((tensorMap (coradInclCx C 0).f (coradInclCx C 0).f n).map_zero).trans hx.symm
  | m + 1, n, x => by
      change (tensorMap (coradInclCx C (m + 1)).f (coradInclCx C (m + 1)).f n).comp
          (tensorMap (coradStepCx C (Nat.le_succ m)).f (coradStepCx C (Nat.le_succ m)).f n)
          (coradLiftMap C m n x) = C.comul n x.1
      rw [← tensorMap_comp]
      exact coradLiftMap_spec C m n x

private lemma coradComul_iter_zero {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) (m : ℕ)
    (n : ℤ) (x : (coradCx C m).V n) :
    iterComul (coradCx C m).toGradedVec (coradComul C m) (m + 1) n x = 0 := by
  have hinv := tensorPowMap_leftInverse (coradInclCx C m).f (coradRetr C m)
    (coradRetr_comp_incl C m) (m + 1) n
  have hint := iterComul_intertwine (coradComul C m) C.comul (coradInclCx C m).f
    (coradComul_intertwine C m) (m + 1) n x
  have h0 : tensorPowMap (coradInclCx C m).f (m + 1) n
      (iterComul (coradCx C m).toGradedVec (coradComul C m) (m + 1) n x) = 0 := hint.trans x.2
  have h1 := congrArg (tensorPowMap (coradRetr C m) (m + 1) n) h0
  have h2 := DFunLike.congr_fun hinv
    (iterComul (coradCx C m).toGradedVec (coradComul C m) (m + 1) n x)
  exact h2.symm.trans (h1.trans (map_zero _))

private noncomputable def coradical {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) (m : ℕ) :
    ConilDGCoalg.{u} K where
  X := coradCx C m
  comul := coradComul C m
  comul_d {a b} h x := by
    apply tensorMap_injective (coradInclCx C m).f (coradInclCx C m).f
      (coradRetr C m) (coradRetr C m) (coradRetr_comp_incl C m) (coradRetr_comp_incl C m) b
    rw [← tensorDiff_comm (coradInclCx C m) (coradInclCx C m) h, coradComul_intertwine,
      coradComul_intertwine]
    exact C.comul_d h x.1
  coassoc n x := by
    let ι := (coradInclCx C m).f
    let Δ := coradComul C m
    have hint : ∀ k : ℤ, (tensorMap ι ι k).comp (Δ k) = (C.comul k).comp (ι k) :=
      fun k => LinearMap.ext (coradComul_intertwine C m k)
    apply tensorMap3_injective ι (coradRetr C m) (coradRetr_comp_incl C m) n
    have h1 : (tensorMap (tensorMap ι ι) ι n).comp (tensorMap Δ (fun _ => LinearMap.id) n) =
        (tensorMap C.comul (fun _ => LinearMap.id) n).comp (tensorMap ι ι n) := by
      rw [← tensorMap_comp, ← tensorMap_comp]
      simp only [hint, LinearMap.comp_id, LinearMap.id_comp]
    have h2 : (tensorMap ι (tensorMap ι ι) n).comp (tensorMap (fun _ => LinearMap.id) Δ n) =
        (tensorMap (fun _ => LinearMap.id) C.comul n).comp (tensorMap ι ι n) := by
      rw [← tensorMap_comp, ← tensorMap_comp]
      simp only [hint, LinearMap.comp_id, LinearMap.id_comp]
    rw [← tensorAssoc_natural, ← LinearMap.comp_apply (tensorMap (tensorMap ι ι) ι n), h1,
      LinearMap.comp_apply, coradComul_intertwine, C.coassoc,
      ← LinearMap.comp_apply (tensorMap ι (tensorMap ι ι) n), h2, LinearMap.comp_apply,
      coradComul_intertwine]
  cocomm n x := by
    let ι := (coradInclCx C m).f
    apply tensorMap_injective ι ι (coradRetr C m) (coradRetr C m)
      (coradRetr_comp_incl C m) (coradRetr_comp_incl C m) n
    rw [← tensorBraid_natural, coradComul_intertwine, C.cocomm]
  conilpotent n x := ⟨m, coradComul_iter_zero C m n x⟩

private noncomputable def coradIncl {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) (m : ℕ) :
    coradical C m ⟶ C where
  toChainHom := coradInclCx C m
  map_comul := coradComul_intertwine C m

private noncomputable def coradStep {K : Type u} [Field K] (C : ConilDGCoalg.{u} K)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : coradical C m₁ ⟶ coradical C m₂ where
  toChainHom := coradStepCx C h
  map_comul n x := by
    apply tensorMap_injective (coradInclCx C m₂).f (coradInclCx C m₂).f
      (coradRetr C m₂) (coradRetr C m₂) (coradRetr_comp_incl C m₂) (coradRetr_comp_incl C m₂) n
    change ((tensorMap (coradInclCx C m₂).f (coradInclCx C m₂).f n).comp
        (tensorMap (coradStepCx C h).f (coradStepCx C h).f n)) (coradComul C m₁ n x) = _
    rw [← tensorMap_comp]
    change tensorMap (coradInclCx C m₁).f (coradInclCx C m₁).f n (coradComul C m₁ n x) =
      tensorMap (coradInclCx C m₂).f (coradInclCx C m₂).f n
        (coradComul C m₂ n ((coradStepCx C h).f n x))
    exact (coradComul_intertwine C m₁ n x).trans
      (coradComul_intertwine C m₂ n ((coradStepCx C h).f n x)).symm

/-! ### Primitive mapping-fiber coalgebra and homotopy pushout step -/

private noncomputable def zeroCx (K : Type u) [Field K] : ChainCx.{u} K where
  V _ := PUnit.{u + 1}
  d _ := 0
  d_sq _ _ _ := rfl

private noncomputable def quotCx {K : Type u} [Field K] {D E : ChainCx.{u} K}
    (ι : ChainHom D E) : ChainCx.{u} K where
  V n := E.V n ⧸ LinearMap.range (ι.f n)
  d {a b} h :=
    Submodule.mapQ (LinearMap.range (ι.f a)) (LinearMap.range (ι.f b)) (E.d h)
      (by
        rintro _ ⟨y, rfl⟩
        exact ⟨D.d h y, (ι.comm h y).symm⟩)
  d_sq h1 h2 q := by
    obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (E.d h2 (E.d h1 e)) = 0
    rw [E.d_sq h1 h2 e, Submodule.Quotient.mk_zero]

private noncomputable def quotProj {K : Type u} [Field K] {D E : ChainCx.{u} K}
    (ι : ChainHom D E) : ChainHom E (quotCx ι) where
  f n := (LinearMap.range (ι.f n)).mkQ
  comm _ _ := rfl

private noncomputable def shiftDownCx {K : Type u} [Field K] (Q : ChainCx.{u} K) :
    ChainCx.{u} K where
  V n := Q.V (n + 1)
  d h := -Q.d (congrArg (· + 1) h)
  d_sq h1 h2 q := by
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    exact Q.d_sq (congrArg (· + 1) h1) (congrArg (· + 1) h2) q

private noncomputable def castLinear {K : Type u} [Field K] (X : ChainCx.{u} K)
    {a b : ℤ} (h : a = b) : X.V a →ₗ[K] X.V b :=
  h ▸ LinearMap.id

private noncomputable def fiberCx {K : Type u} [Field K] {D E : ChainCx.{u} K}
    (ι : ChainHom D E) : ChainCx.{u} K where
  V n := E.V n × (quotCx ι).V (n + 1)
  d {a b} h :=
    { toFun := fun p =>
        (E.d h p.1,
          (quotProj ι).f (b + 1) (castLinear E h p.1) -
            (quotCx ι).d (congrArg (· + 1) h) p.2)
      map_add' := fun p₁ p₂ => by
        subst h
        ext <;> simp [castLinear, sub_add_sub_comm]
      map_smul' := fun r p => by
        subst h
        ext <;> simp [castLinear, smul_sub] }
  d_sq {l a b} h1 h2 p := by
    subst h2
    subst h1
    apply Prod.ext
    · exact E.d_sq rfl rfl p.1
    · change (quotProj ι).f (b + 1) (E.d rfl p.1) -
          (quotCx ι).d rfl ((quotProj ι).f (b + 1 + 1) p.1 - (quotCx ι).d rfl p.2) = 0
      rw [map_sub, (quotProj ι).comm rfl p.1, (quotCx ι).d_sq rfl rfl p.2, sub_zero, sub_self]

private noncomputable def fiberInclCx {K : Type u} [Field K] {D E : ChainCx.{u} K}
    (ι : ChainHom D E) : ChainHom D (fiberCx ι) where
  f n := LinearMap.inl K (E.V n) ((quotCx ι).V (n + 1)) ∘ₗ ι.f n
  comm {a b} h y := by
    subst h
    apply Prod.ext
    · exact ι.comm rfl y
    · change (quotProj ι).f (b + 1) (ι.f (b + 1) y) - (quotCx ι).d rfl 0 = 0
      rw [show (quotProj ι).f (b + 1) (ι.f (b + 1) y) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩, map_zero, sub_zero]

private noncomputable def fiberPrCx {K : Type u} [Field K] {D E : ChainCx.{u} K}
    (ι : ChainHom D E) : ChainHom (fiberCx ι) E where
  f n := LinearMap.fst K (E.V n) ((quotCx ι).V (n + 1))
  comm _ _ := rfl

private noncomputable def fiberPsiCx {K : Type u} [Field K] {D E : ChainCx.{u} K}
    (ι : ChainHom D E) : ChainHom (shiftDownCx (quotCx ι)) (fiberCx ι) where
  f n := LinearMap.inr K (E.V n) ((quotCx ι).V (n + 1))
  comm {a b} h q := by
    subst h
    apply Prod.ext
    · exact map_zero _
    · change (quotProj ι).f (b + 1) 0 - (quotCx ι).d rfl q = -(quotCx ι).d rfl q
      rw [map_zero, zero_sub]

private lemma fiber_snd_zero_iff {K : Type u} [Field K] {D E : ChainCx.{u} K}
    (ι : ChainHom D E) {a b : ℤ} (h : a = b + 1) (e : E.V a) (q : (quotCx ι).V (a + 1))
    (hsnd : ((fiberCx ι).d h (e, q)).2 = 0) :
    (quotProj ι).f a e = (quotCx ι).d rfl q := by
  subst h
  exact sub_eq_zero.mp hsnd

private lemma fiberInclCx_isQuasiIso {K : Type u} [Field K] {D E : ChainCx.{u} K}
    (ι : ChainHom D E) (hinj : ∀ n : ℤ, Function.Injective (ι.f n)) :
    (fiberInclCx ι).IsQuasiIso := by
  intro n
  let Q := quotCx ι
  let π := quotProj ι
  have hsub : n = n - 1 + 1 := (sub_add_cancel n 1).symm
  constructor
  · intro u₁ u₂ hu
    rw [← sub_eq_zero, ← map_sub] at hu
    rw [← sub_eq_zero]
    obtain ⟨z, hz_eq⟩ := Submodule.Quotient.mk_surjective _ (u₁ - u₂)
    rw [← hz_eq] at hu ⊢
    rename' hu => hz
    obtain ⟨⟨e', q'⟩, heq'⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    have he1 : E.d rfl e' = ι.f n z.1 := congrArg Prod.fst heq'
    have he2 : π.f (n + 1) e' - Q.d rfl q' = 0 := congrArg Prod.snd heq'
    obtain ⟨e'', hq'⟩ := Submodule.Quotient.mk_surjective _ q'
    have hker : π.f (n + 1) (e' - E.d rfl e'') = 0 := by
      rw [map_sub, ← π.comm rfl e'']
      change π.f (n + 1) e' - Q.d rfl (Submodule.Quotient.mk e'') = 0
      rwa [hq']
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hker
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨y, hinj n ?_⟩
    rw [← ι.comm rfl y, hy, map_sub, E.d_sq rfl rfl e'', sub_zero, he1]
    rfl
  · intro v
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rcases w with ⟨⟨e, q⟩, hw⟩
    have hde : E.d hsub e = 0 := congrArg Prod.fst hw
    have hpe : π.f n e = Q.d rfl q := fiber_snd_zero_iff ι hsub e q (congrArg Prod.snd hw)
    obtain ⟨e', hq⟩ := Submodule.Quotient.mk_surjective _ q
    have hker : π.f n (e - E.d rfl e') = 0 := by
      rw [map_sub, ← π.comm rfl e', hpe]
      change Q.d rfl q - Q.d rfl (Submodule.Quotient.mk e') = 0
      rw [hq, sub_self]
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hker
    have hdx : x ∈ D.cycles n := by
      change D.d hsub x = 0
      apply hinj (n - 1)
      rw [map_zero, ← ι.comm hsub x, hx, map_sub, hde, E.d_sq rfl hsub e', sub_zero]
    refine ⟨Submodule.Quotient.mk ⟨x, hdx⟩, ?_⟩
    apply Eq.symm
    rw [← sub_eq_zero]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨(e', 0), Prod.ext ?_ ?_⟩
    · change E.d rfl e' = e - ι.f n x
      rw [hx, sub_sub_cancel]
    · change π.f (n + 1) e' - Q.d rfl 0 = q - 0
      rw [map_zero, sub_zero, sub_zero]
      exact hq

private lemma built_coradical_step {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) (m : ℕ)
    (ih : BuiltFromCoSquareZero (coradical C m)) :
    BuiltFromCoSquareZero (coradical C (m + 1)) := by
  let ιCx := coradStepCx C (Nat.le_succ m)
  let μ := coradLiftMap C m
  let ιC := (coradInclCx C m).f
  have hι_inj : ∀ n : ℤ, Function.Injective (ιCx.f n) :=
    fun _ => Submodule.inclusion_injective fun _ hx =>
      iterComul_zero_mono C.X.toGradedVec C.comul (Nat.le_succ m) hx
  have hμ_D : ∀ (n : ℤ) (y : (coradCx C m).V n), μ n (ιCx.f n y) = (coradComul C m) n y := by
    intro n y
    apply tensorMap_injective ιC ιC (coradRetr C m) (coradRetr C m)
      (coradRetr_comp_incl C m) (coradRetr_comp_incl C m) n
    exact (coradLiftMap_spec C m n (ιCx.f n y)).trans
      (coradComul_intertwine C m n y).symm
  have hμ_cocomm : ∀ (n : ℤ) (e : (coradCx C (m + 1)).V n),
      tensorBraid (coradCx C m).toGradedVec (coradCx C m).toGradedVec n (μ n e) = μ n e := by
    intro n e
    apply tensorMap_injective ιC ιC (coradRetr C m) (coradRetr C m)
      (coradRetr_comp_incl C m) (coradRetr_comp_incl C m) n
    rw [← tensorBraid_natural ιC ιC n (μ n e), coradLiftMap_spec, C.cocomm]
  have hμ_coassoc : ∀ (n : ℤ) (e : (coradCx C (m + 1)).V n),
      tensorAssoc (coradCx C m).toGradedVec (coradCx C m).toGradedVec (coradCx C m).toGradedVec n
        (tensorMap (coradComul C m) (fun _ => LinearMap.id) n (μ n e)) =
        tensorMap (fun _ => LinearMap.id) (coradComul C m) n (μ n e) := by
    intro n e
    have hintD : ∀ k : ℤ, (tensorMap ιC ιC k).comp ((coradComul C m) k) = (C.comul k).comp (ιC k) :=
      fun k => LinearMap.ext (coradComul_intertwine C m k)
    apply tensorMap3_injective ιC (coradRetr C m) (coradRetr_comp_incl C m) n
    have h1 : (tensorMap (tensorMap ιC ιC) ιC n).comp
        (tensorMap (coradComul C m) (fun _ => LinearMap.id) n) =
        (tensorMap C.comul (fun _ => LinearMap.id) n).comp (tensorMap ιC ιC n) := by
      rw [← tensorMap_comp, ← tensorMap_comp]
      simp only [hintD, LinearMap.comp_id, LinearMap.id_comp]
    have h2 : (tensorMap ιC (tensorMap ιC ιC) n).comp
        (tensorMap (fun _ => LinearMap.id) (coradComul C m) n) =
        (tensorMap (fun _ => LinearMap.id) C.comul n).comp (tensorMap ιC ιC n) := by
      rw [← tensorMap_comp, ← tensorMap_comp]
      simp only [hintD, LinearMap.comp_id, LinearMap.id_comp]
    rw [← tensorAssoc_natural, ← LinearMap.comp_apply (tensorMap (tensorMap ιC ιC) ιC n), h1,
      LinearMap.comp_apply, coradLiftMap_spec, C.coassoc,
      ← LinearMap.comp_apply (tensorMap ιC (tensorMap ιC ιC) n), h2, LinearMap.comp_apply,
      coradLiftMap_spec]
  let FX := fiberCx ιCx
  let jCx := fiberInclCx ιCx
  let prCx := fiberPrCx ιCx
  let ΔF : ∀ n : ℤ, FX.V n →ₗ[K] (GradedTensor FX.toGradedVec FX.toGradedVec).V n :=
    fun n => (tensorMap jCx.f jCx.f n).comp ((μ n).comp (prCx.f n))
  have hj_comul : ∀ (n : ℤ) (y : (coradCx C m).V n),
      tensorMap jCx.f jCx.f n ((coradComul C m) n y) = ΔF n (jCx.f n y) := by
    intro n y
    change tensorMap jCx.f jCx.f n ((coradComul C m) n y) =
      tensorMap jCx.f jCx.f n (μ n (ιCx.f n y))
    rw [hμ_D]
  let Dtilde : ConilDGCoalg.{u} K :=
    { X := FX
      comul := ΔF
      comul_d := fun {a b} h p => by
        change tensorDiff FX FX h (tensorMap jCx.f jCx.f a (μ a p.1)) =
          tensorMap jCx.f jCx.f b (μ b ((coradCx C (m + 1)).d h p.1))
        exact (tensorDiff_comm jCx jCx h (μ a p.1)).trans
          (congrArg (tensorMap jCx.f jCx.f b) (coradLiftMap_d C m h p.1))
      coassoc := fun n p => by
        have hj' : ∀ k : ℤ,
            (ΔF k).comp (jCx.f k) = (tensorMap jCx.f jCx.f k).comp (coradComul C m k) :=
          fun k => LinearMap.ext fun y => (hj_comul k y).symm
        have h1 : (tensorMap ΔF (fun _ => LinearMap.id) n).comp (tensorMap jCx.f jCx.f n) =
            (tensorMap (tensorMap jCx.f jCx.f) jCx.f n).comp
              (tensorMap (coradComul C m) (fun _ => LinearMap.id) n) := by
          rw [← tensorMap_comp, ← tensorMap_comp]
          simp only [hj', LinearMap.id_comp, LinearMap.comp_id]
        have h2 : (tensorMap (fun _ => LinearMap.id) ΔF n).comp (tensorMap jCx.f jCx.f n) =
            (tensorMap jCx.f (tensorMap jCx.f jCx.f) n).comp
              (tensorMap (fun _ => LinearMap.id) (coradComul C m) n) := by
          rw [← tensorMap_comp, ← tensorMap_comp]
          simp only [hj', LinearMap.id_comp, LinearMap.comp_id]
        change tensorAssoc FX.toGradedVec FX.toGradedVec FX.toGradedVec n
            (((tensorMap ΔF (fun _ => LinearMap.id) n).comp (tensorMap jCx.f jCx.f n))
              (μ n p.1)) =
          ((tensorMap (fun _ => LinearMap.id) ΔF n).comp (tensorMap jCx.f jCx.f n)) (μ n p.1)
        rw [h1, h2]
        exact (tensorAssoc_natural jCx.f jCx.f jCx.f n _).trans
          (congrArg (tensorMap jCx.f (tensorMap jCx.f jCx.f) n) (hμ_coassoc n p.1))
      cocomm := fun n p => by
        change tensorBraid FX.toGradedVec FX.toGradedVec n (tensorMap jCx.f jCx.f n (μ n p.1)) =
          tensorMap jCx.f jCx.f n (μ n p.1)
        exact (tensorBraid_natural jCx.f jCx.f n (μ n p.1)).trans
          (congrArg (tensorMap jCx.f jCx.f n) (hμ_cocomm n p.1))
      conilpotent := fun n p => by
        refine ⟨m + 1, ?_⟩
        have hcomp :
            ∀ k : ℤ, (iterComul FX.toGradedVec ΔF (m + 1) k).comp (jCx.f k) = 0 := by
          intro k
          ext y
          change iterComul FX.toGradedVec ΔF (m + 1) k (jCx.f k y) = 0
          rw [← iterComul_intertwine (coradComul C m) ΔF jCx.f hj_comul (m + 1) k y,
            coradComul_iter_zero C m k y, map_zero]
        change ((tensorMap (fun _ => LinearMap.id) (iterComul FX.toGradedVec ΔF (m + 1)) n).comp
            (tensorMap jCx.f jCx.f n)) (μ n p.1) = 0
        rw [← tensorMap_comp]
        simp only [LinearMap.id_comp, hcomp]
        exact tensorMap_zero_right jCx.f n (μ n p.1) }
  let jHom : coradical C m ⟶ Dtilde := ⟨jCx, hj_comul⟩
  have hBuiltDtilde : BuiltFromCoSquareZero Dtilde :=
    BuiltFromCoSquareZero.ofQuasiIsoRight jHom (fiberInclCx_isQuasiIso ιCx hι_inj) ih
  let A : ConilDGCoalg.{u} K := coSquareZero (shiftDownCx (quotCx ιCx))
  let Z : ConilDGCoalg.{u} K := coSquareZero (zeroCx K)
  let ψ : A ⟶ Dtilde :=
    { toChainHom := fiberPsiCx ιCx
      map_comul := fun n _ => by
        exact ((tensorMap (fiberPsiCx ιCx).f (fiberPsiCx ιCx).f n).map_zero).trans
          (((tensorMap jCx.f jCx.f n).map_zero).symm.trans
            (congrArg (tensorMap jCx.f jCx.f n) (μ n).map_zero.symm)) }
  let g0 : A ⟶ Z :=
    { toChainHom := { f := fun _ => 0, comm := fun _ _ => map_zero _ }
      map_comul := fun _ _ => map_zero _ }
  let prHom : Dtilde ⟶ coradical C (m + 1) :=
    { toChainHom := prCx
      map_comul := fun n p => by
        change ((tensorMap prCx.f prCx.f n).comp (tensorMap jCx.f jCx.f n)) (μ n p.1) =
          (coradComul C (m + 1)) n p.1
        rw [← tensorMap_comp]
        rfl }
  let i0 : Z ⟶ coradical C (m + 1) :=
    { toChainHom := { f := fun _ => 0, comm := fun _ _ => map_zero _ }
      map_comul := fun _ _ => (map_zero _).trans (map_zero _).symm }
  have hcomm : ψ ≫ prHom = g0 ≫ i0 := coalgHom_ext fun _ _ => rfl
  have hψ_cof : IsCofibration ψ := fun _ _ _ h => congrArg Prod.snd h
  have hpush : IsPushout ψ g0 prHom i0 := by
    refine IsPushout.of_isColimit (c := PushoutCocone.mk prHom i0 hcomm) ?_
    refine PushoutCocone.IsColimit.mk hcomm (fun s => ?_) (fun s => ?_) (fun s => ?_)
      (fun s _ ht1 _ => ?_)
    · have hkill : ∀ (n : ℤ) (q : (quotCx ιCx).V (n + 1)),
          s.inl.toChainHom.f n (0, q) = 0 := by
        intro n q
        have hsc := congrArg (fun w : A ⟶ s.pt => w.toChainHom.f n q) s.condition
        change s.inl.toChainHom.f n (0, q) = s.inr.toChainHom.f n 0 at hsc
        exact hsc.trans (map_zero _)
      let descCx : ChainHom (coradCx C (m + 1)) s.pt.X :=
        { f := fun n =>
            s.inl.toChainHom.f n ∘ₗ
              LinearMap.inl K ((coradCx C (m + 1)).V n) ((quotCx ιCx).V (n + 1))
          comm := fun {a b} h e => by
            subst h
            change s.pt.X.d rfl (s.inl.toChainHom.f (b + 1) (e, 0)) =
              s.inl.toChainHom.f b ((coradCx C (m + 1)).d rfl e, 0)
            rw [s.inl.toChainHom.comm rfl (e, 0)]
            have hsplit : FX.d (rfl : b + 1 = b + 1) (e, 0) =
                ((coradCx C (m + 1)).d rfl e, 0) + (0, (quotProj ιCx).f (b + 1) e) := by
              apply Prod.ext
              · exact (add_zero _).symm
              · change (quotProj ιCx).f (b + 1) e - (quotCx ιCx).d rfl 0 =
                  0 + (quotProj ιCx).f (b + 1) e
                rw [map_zero, sub_zero, zero_add]
            exact (congrArg (s.inl.toChainHom.f b) hsplit).trans
              (((s.inl.toChainHom.f b).map_add _ _).trans
                ((congrArg (s.inl.toChainHom.f b ((coradCx C (m + 1)).d rfl e, 0) + ·)
                    (hkill b _)).trans (add_zero _))) }
      have hdesc_j : ∀ k : ℤ, (descCx.f k).comp (ιCx.f k) =
          (s.inl.toChainHom.f k).comp (jCx.f k) := fun _ => rfl
      refine ⟨descCx, fun n e => ?_⟩
      have hcomp1 : (tensorMap descCx.f descCx.f n).comp (tensorMap ιCx.f ιCx.f n) =
          (tensorMap s.inl.toChainHom.f s.inl.toChainHom.f n).comp (tensorMap jCx.f jCx.f n) := by
        rw [← tensorMap_comp, ← tensorMap_comp]
        rfl
      exact (DFunLike.congr_fun hcomp1 (μ n e)).trans (s.inl.map_comul n (e, 0))
    · apply coalgHom_ext
      intro n p
      rcases p with ⟨e, q⟩
      have hsc := congrArg (fun w : A ⟶ s.pt => w.toChainHom.f n q) s.condition
      change s.inl.toChainHom.f n (0, q) = s.inr.toChainHom.f n 0 at hsc
      have hkill : s.inl.toChainHom.f n (0, q) = 0 := hsc.trans (map_zero _)
      change s.inl.toChainHom.f n (e, 0) = s.inl.toChainHom.f n (e, q)
      have hsp : ((e, q) : FX.V n) = (e, 0) + (0, q) :=
        Prod.ext (add_zero e).symm (zero_add q).symm
      have hadd := ((congrArg (s.inl.toChainHom.f n) hsp).trans
        ((s.inl.toChainHom.f n).map_add (e, 0) (0, q))).trans
        ((congrArg (s.inl.toChainHom.f n (e, 0) + ·) hkill).trans (add_zero _))
      exact hadd.symm
    · apply coalgHom_ext
      intro n (u : PUnit.{u + 1})
      have hu : u = (0 : PUnit.{u + 1}) := Subsingleton.elim u 0
      rw [hu]
      exact (map_zero _).trans (s.inr.toChainHom.f n).map_zero.symm
    · apply coalgHom_ext
      intro n e
      exact congrArg (fun w : Dtilde ⟶ s.pt => w.toChainHom.f n (e, 0)) ht1
  have hhp : IsHomotopyPushout ψ g0 prHom i0 :=
    ⟨hcomm, A, Dtilde, Z, coradical C (m + 1), ψ, g0, prHom, i0,
      𝟙 A, 𝟙 Dtilde, 𝟙 Z, 𝟙 (coradical C (m + 1)),
      Or.inl hψ_cof, hpush, isQuasiIso_id A, isQuasiIso_id Dtilde, isQuasiIso_id Z,
      isQuasiIso_id (coradical C (m + 1)),
      (Category.comp_id ψ).trans (Category.id_comp ψ).symm,
      (Category.comp_id g0).trans (Category.id_comp g0).symm,
      (Category.comp_id prHom).trans (Category.id_comp prHom).symm,
      (Category.comp_id i0).trans (Category.id_comp i0).symm⟩
  exact BuiltFromCoSquareZero.ofHomotopyPushout ψ g0 prHom i0 hhp
    (BuiltFromCoSquareZero.coSquareZero _) hBuiltDtilde (BuiltFromCoSquareZero.coSquareZero _)

private lemma built_coradical {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) :
    ∀ m : ℕ, BuiltFromCoSquareZero (coradical C m)
  | 0 => BuiltFromCoSquareZero.coSquareZero (coradCx C 0)
  | m + 1 => built_coradical_step C m (built_coradical C m)

/-! ### Sequential filtered colimit exhaustion of a conilpotent dg-coalgebra -/

private instance instPreorderULiftNat : Preorder (ULift.{u} ℕ) where
  le a b := a.down ≤ b.down
  lt a b := a.down < b.down
  le_refl a := Nat.le_refl a.down
  le_trans _ _ _ h1 h2 := Nat.le_trans h1 h2
  lt_iff_le_not_ge _ _ := _root_.lt_iff_le_not_ge

private instance instIsFilteredULiftNat : IsFiltered (ULift.{u} ℕ) where
  cocone_objs a b :=
    ⟨⟨max a.down b.down⟩, homOfLE (Nat.le_max_left a.down b.down),
      homOfLE (Nat.le_max_right a.down b.down), trivial⟩
  cocone_maps {_ b} _ _ := ⟨b, 𝟙 b, Subsingleton.elim _ _⟩
  nonempty := ⟨⟨0⟩⟩

private noncomputable def coradDiagram {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) :
    ULift.{u} ℕ ⥤ ConilDGCoalg.{u} K where
  obj j := coradical C j.down
  map h := coradStep C (leOfHom (X := ULift.{u} ℕ) h)
  map_id _ := coalgHom_ext fun _ _ => rfl
  map_comp _ _ := coalgHom_ext fun _ _ => rfl

private noncomputable abbrev coradCocone {K : Type u} [Field K] (C : ConilDGCoalg.{u} K) :
    Cocone (coradDiagram C) where
  pt := C
  ι :=
    { app := fun j => coradIncl C j.down
      naturality := fun _ _ _ => (coalgHom_ext fun _ _ => rfl).trans (Category.comp_id _).symm }

private noncomputable def coradCoconeIsColimit {K : Type u} [Field K]
    (C : ConilDGCoalg.{u} K) : IsColimit (coradCocone C) where
  desc s :=
    let evalAt (n : ℤ) (x : C.X.V n) (m : ℕ) (hx : x ∈ coradSub C m n) : s.pt.X.V n :=
      (s.ι.app ⟨m⟩).toChainHom.f n ⟨x, hx⟩
    have hcompat : ∀ (n : ℤ) (x : C.X.V n) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
        (hx₁ : x ∈ coradSub C m₁ n) (hx₂ : x ∈ coradSub C m₂ n),
        evalAt n x m₁ hx₁ = evalAt n x m₂ hx₂ := by
      intro n x m₁ m₂ h hx₁ _
      have hw := s.w (homOfLE h : (⟨m₁⟩ : ULift.{u} ℕ) ⟶ ⟨m₂⟩)
      exact (congrArg (fun w : coradical C m₁ ⟶ s.pt => w.toChainHom.f n ⟨x, hx₁⟩) hw).symm
    have hindep : ∀ (n : ℤ) (x : C.X.V n) (m₁ m₂ : ℕ)
        (hx₁ : x ∈ coradSub C m₁ n) (hx₂ : x ∈ coradSub C m₂ n),
        evalAt n x m₁ hx₁ = evalAt n x m₂ hx₂ := by
      intro n x m₁ m₂ hx₁ hx₂
      let M := max m₁ m₂
      have hM : x ∈ coradSub C M n :=
        iterComul_zero_mono C.X.toGradedVec C.comul (Nat.le_max_left m₁ m₂) hx₁
      exact (hcompat n x (Nat.le_max_left m₁ m₂) hx₁ hM).trans
        (hcompat n x (Nat.le_max_right m₁ m₂) hx₂ hM).symm
    let descFun (n : ℤ) (x : C.X.V n) : s.pt.X.V n :=
      evalAt n x (Classical.choose (C.conilpotent n x))
        (Classical.choose_spec (C.conilpotent n x))
    have hdesc_eq : ∀ (n : ℤ) (x : C.X.V n) (m : ℕ) (hx : x ∈ coradSub C m n),
        descFun n x = (s.ι.app ⟨m⟩).toChainHom.f n ⟨x, hx⟩ :=
      fun n x m hx => hindep n x _ m _ hx
    let descCx : ChainHom C.X s.pt.X :=
      { f := fun n =>
          { toFun := descFun n
            map_add' := fun x y => by
              obtain ⟨m₁, hx⟩ := C.conilpotent n x
              obtain ⟨m₂, hy⟩ := C.conilpotent n y
              let M := max m₁ m₂
              have hxM : x ∈ coradSub C M n :=
                iterComul_zero_mono C.X.toGradedVec C.comul (Nat.le_max_left m₁ m₂) hx
              have hyM : y ∈ coradSub C M n :=
                iterComul_zero_mono C.X.toGradedVec C.comul (Nat.le_max_right m₁ m₂) hy
              have hxyM : x + y ∈ coradSub C M n := (coradSub C M n).add_mem hxM hyM
              rw [hdesc_eq n (x + y) M hxyM, hdesc_eq n x M hxM, hdesc_eq n y M hyM]
              exact map_add ((s.ι.app ⟨M⟩).toChainHom.f n) ⟨x, hxM⟩ ⟨y, hyM⟩
            map_smul' := fun r x => by
              obtain ⟨m, hx⟩ := C.conilpotent n x
              have hrx : r • x ∈ coradSub C m n := (coradSub C m n).smul_mem r hx
              rw [hdesc_eq n (r • x) m hrx, hdesc_eq n x m hx]
              exact map_smul ((s.ι.app ⟨m⟩).toChainHom.f n) r ⟨x, hx⟩ }
        comm := fun {a b} h x => by
          obtain ⟨m, hx⟩ := C.conilpotent a x
          have hdx : C.X.d h x ∈ coradSub C m b := coradSub_d_mem C m h hx
          change s.pt.X.d h (descFun a x) = descFun b (C.X.d h x)
          rw [hdesc_eq a x m hx, hdesc_eq b (C.X.d h x) m hdx]
          exact (s.ι.app ⟨m⟩).toChainHom.comm h ⟨x, hx⟩ }
    { toChainHom := descCx
      map_comul := fun n x => by
        obtain ⟨m, hx⟩ := C.conilpotent n x
        have hfac : ∀ k : ℤ, (descCx.f k).comp ((coradInclCx C m).f k) =
            (s.ι.app ⟨m⟩).toChainHom.f k :=
          fun k => LinearMap.ext fun y => hdesc_eq k y.1 m y.2
        have hcx : C.comul n x =
            tensorMap (coradInclCx C m).f (coradInclCx C m).f n (coradComul C m n ⟨x, hx⟩) :=
          (coradComul_intertwine C m n ⟨x, hx⟩).symm
        rw [hcx, ← LinearMap.comp_apply (tensorMap descCx.f descCx.f n), ← tensorMap_comp]
        simp only [hfac]
        exact ((s.ι.app ⟨m⟩).map_comul n ⟨x, hx⟩).trans
          (congrArg (s.pt.comul n) (hdesc_eq n x m hx).symm) }
  fac s j := coalgHom_ext fun n y => by
    let m₁ := Classical.choose (C.conilpotent n y.1)
    have hm₁ : y.1 ∈ coradSub C m₁ n := Classical.choose_spec (C.conilpotent n y.1)
    let M := max m₁ j.down
    have hw₁ := congrArg (fun w : coradical C m₁ ⟶ s.pt => w.toChainHom.f n ⟨y.1, hm₁⟩)
      (s.w (homOfLE (Nat.le_max_left m₁ j.down) : (⟨m₁⟩ : ULift.{u} ℕ) ⟶ ⟨M⟩))
    have hw₂ := congrArg (fun w : coradical C j.down ⟶ s.pt => w.toChainHom.f n y)
      (s.w (homOfLE (Nat.le_max_right m₁ j.down) : j ⟶ ⟨M⟩))
    exact hw₁.symm.trans hw₂
  uniq s _ ht := coalgHom_ext fun n x => by
    let m := Classical.choose (C.conilpotent n x)
    have hm : x ∈ coradSub C m n := Classical.choose_spec (C.conilpotent n x)
    exact congrArg (fun w : coradical C m ⟶ s.pt => w.toChainHom.f n ⟨x, hm⟩) (ht ⟨m⟩)

private theorem built_all (K : Type u) [Field K] (C : ConilDGCoalg.{u} K) :
    BuiltFromCoSquareZero C :=
  BuiltFromCoSquareZero.ofFilteredColimit (ULift.{u} ℕ) (coradDiagram C) (coradCocone C)
    (coradCoconeIsColimit C) (fun j => built_coradical C j.down)

end Mo295512Proof

universe u in
theorem OMA.solution : type_of% @OMA.S_mo_295512.main :=
  fun K _ _ C => built_all K C
