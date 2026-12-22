import Mathlib

/-!
# Generalized de Rham cohomology on product bundle giving specified cohomology

Source: https://mathoverflow.net/questions/339762
Credit: @TeranUpchurch

Question (MathOverflow 339762, posed by user126256):
Given a compact, smooth manifold `M` and a real vector bundle `E -> M` (in general not flat)
with standard fiber `V`, can one equip the space `Gamma(Lambda^bullet T* M tensor E)` of
smooth `E`-valued differential forms with a differential
`d : Gamma(Lambda^bullet T* M tensor E) -> Gamma(Lambda^{bullet+1} T* M tensor E)`
which is a differential operator of order 1 and gives cohomology
`H^k(Gamma(Lambda^bullet T* M tensor E), d) ≅ H^k_dR(M) tensor_R V` for all `k`?

Definitions and conventions (all built directly from Mathlib):
* `M` is a compact, Hausdorff, second-countable `C^∞` smooth manifold of dimension `m` modeled
  on `Fin m -> ℝ` without boundary (`IsManifold 𝓘(ℝ, Fin m -> ℝ) ∞ M`).
* `E -> M` is a smooth real vector bundle (`ContMDiffVectorBundle ∞ V E 𝓘(ℝ, Fin m -> ℝ)`)
  with finite-dimensional real standard fiber `V` and topological vector space fibers `E x`.
* Smooth `E`-valued `k`-forms `EValuedForm m M V E k` are sections
  `x ↦ η x : (TangentSpace 𝓘(ℝ, Fin m -> ℝ) x) [⋀^Fin k]→L[ℝ] E x` whose local coordinate
  representation `localEForm x₀ η` in `chartAt (Fin m -> ℝ) x₀` and `trivializationAt V E x₀`
  is `C^∞` at `chartAt (Fin m -> ℝ) x₀ x₀` for every `x₀ : M`.
* Scalar smooth `k`-forms `SmoothForm m M k` are defined analogously; the exterior derivative
  `extDerivAt α x` is computed via Mathlib's `extDeriv` on the chart pullback at `x`, giving
  `ClosedForm`, `ExactForm`, and `DeRhamCohomology m M k := ClosedForm / ExactForm`.
* A linear map `D : EValuedForm m M V E k →ₗ[ℝ] EValuedForm m M V E (k + 1)` is a differential
  operator of order at most 1 (`IsDiffOpOrderOne D`) in Grothendieck's coordinate-free sense:
  `[[D, f], g] = 0` for all smooth functions `f, g : M → ℝ`.
* The MathOverflow thread has 0 answers and 0 comments; the question is formalized as the
  universal existence assertion over all compact smooth manifolds `M` and smooth real vector
  bundles `E -> M`.
-/

namespace OMA.S_mo_339762

open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff TensorProduct

/-- Smooth real-valued functions on a smooth manifold `M` modeled on `Fin m → ℝ`. -/
abbrev SmoothFun (m : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M] :=
  { f : M → ℝ // ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℝ) ∞ f }

/-- Pointwise product of two smooth real-valued functions on `M`. -/
noncomputable def mulFun {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (f g : SmoothFun m M) : SmoothFun m M :=
  ⟨fun x => f.1 x * g.1 x, f.2.mul g.2⟩

/-- Local representation of an `E`-valued `k`-form `form` in the preferred chart and bundle
trivialization centered at `x₀ : M`. -/
noncomputable def localEForm
    {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : M → Type} [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace V E)]
    [FiberBundle V E] [VectorBundle ℝ V E]
    {k : ℕ} (x₀ : M)
    (form : ∀ x : M, (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) [⋀^Fin k]→L[ℝ] E x)
    (z : Fin m → ℝ) : (Fin m → ℝ) [⋀^Fin k]→L[ℝ] V :=
  let e := chartAt (Fin m → ℝ) x₀
  let tr := trivializationAt V E x₀
  let y := e.symm z
  (tr.continuousLinearMapAt ℝ y).compContinuousAlternatingMap
    ((form y).compContinuousLinearMap (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) e.symm z))

/-- The real vector space `Γ(Λ^k T* M ⊗ E)` of smooth `E`-valued `k`-forms on `M`. -/
structure EValuedForm
    (m : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : M → Type) [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
    (k : ℕ) where
  toFun : ∀ x : M, (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) [⋀^Fin k]→L[ℝ] E x
  smooth : ∀ x₀ : M, ContDiffAt ℝ ∞ (localEForm V x₀ toFun) (chartAt (Fin m → ℝ) x₀ x₀)

section EValuedFormInstances

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : M → Type} [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
  {k : ℕ}

noncomputable instance : Zero (EValuedForm m M V E k) where
  zero := ⟨0, fun x₀ => by
    have h : localEForm V x₀ (0 : ∀ x : M, (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) [⋀^Fin k]→L[ℝ] E x) = 0 := by
      ext z v; exact map_zero ((trivializationAt V E x₀).continuousLinearMapAt ℝ _)
    rw [h]; exact contDiffAt_const⟩

noncomputable instance : Add (EValuedForm m M V E k) where
  add η₁ η₂ := ⟨η₁.toFun + η₂.toFun, fun x₀ => by
    have h : localEForm V x₀ (η₁.toFun + η₂.toFun) = localEForm V x₀ η₁.toFun + localEForm V x₀ η₂.toFun := by
      ext z v; exact map_add ((trivializationAt V E x₀).continuousLinearMapAt ℝ _) _ _
    rw [h]; exact (η₁.smooth x₀).add (η₂.smooth x₀)⟩

noncomputable instance : Neg (EValuedForm m M V E k) where
  neg η := ⟨-η.toFun, fun x₀ => by
    have h : localEForm V x₀ (-η.toFun) = -localEForm V x₀ η.toFun := by
      ext z v; exact map_neg ((trivializationAt V E x₀).continuousLinearMapAt ℝ _) _
    rw [h]; exact (η.smooth x₀).neg⟩

noncomputable instance : Sub (EValuedForm m M V E k) where
  sub η₁ η₂ := ⟨η₁.toFun - η₂.toFun, fun x₀ => by
    have h : localEForm V x₀ (η₁.toFun - η₂.toFun) = localEForm V x₀ η₁.toFun - localEForm V x₀ η₂.toFun := by
      ext z v; exact map_sub ((trivializationAt V E x₀).continuousLinearMapAt ℝ _) _ _
    rw [h]; exact (η₁.smooth x₀).sub (η₂.smooth x₀)⟩

noncomputable instance : SMul ℕ (EValuedForm m M V E k) where
  smul n η := ⟨n • η.toFun, fun x₀ => by
    have h : localEForm V x₀ (n • η.toFun) = (n : ℝ) • localEForm V x₀ η.toFun := by
      ext z v
      change (trivializationAt V E x₀).continuousLinearMapAt ℝ _ ((n • η.toFun _) _) =
        (n : ℝ) • (trivializationAt V E x₀).continuousLinearMapAt ℝ _ ((η.toFun _) _)
      rw [ContinuousAlternatingMap.smul_apply, map_nsmul, Nat.cast_smul_eq_nsmul]
    rw [h]; exact (η.smooth x₀).const_smul (n : ℝ)⟩

noncomputable instance : SMul ℤ (EValuedForm m M V E k) where
  smul n η := ⟨n • η.toFun, fun x₀ => by
    have h : localEForm V x₀ (n • η.toFun) = (n : ℝ) • localEForm V x₀ η.toFun := by
      ext z v
      change (trivializationAt V E x₀).continuousLinearMapAt ℝ _ ((n • η.toFun _) _) =
        (n : ℝ) • (trivializationAt V E x₀).continuousLinearMapAt ℝ _ ((η.toFun _) _)
      rw [ContinuousAlternatingMap.smul_apply, map_zsmul, Int.cast_smul_eq_zsmul]
    rw [h]; exact (η.smooth x₀).const_smul (n : ℝ)⟩

noncomputable instance : SMul ℝ (EValuedForm m M V E k) where
  smul c η := ⟨c • η.toFun, fun x₀ => by
    have h : localEForm V x₀ (c • η.toFun) = c • localEForm V x₀ η.toFun := by
      ext z v; exact map_smul ((trivializationAt V E x₀).continuousLinearMapAt ℝ _) c _
    rw [h]; exact (η.smooth x₀).const_smul c⟩

noncomputable instance : AddCommGroup (EValuedForm m M V E k) :=
  Function.Injective.addCommGroup EValuedForm.toFun
    (fun a b h => by cases a; cases b; congr)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

noncomputable instance : Module ℝ (EValuedForm m M V E k) :=
  Function.Injective.module ℝ
    { toFun := EValuedForm.toFun, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun a b h => by cases a; cases b; congr)
    (fun _ _ => rfl)

end EValuedFormInstances

/-- Pointwise multiplication of a smooth `E`-valued `k`-form by a smooth function `f : M → ℝ`. -/
noncomputable def smulFun
    {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : M → Type} [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
    {k : ℕ} (f : SmoothFun m M) (η : EValuedForm m M V E k) : EValuedForm m M V E k :=
  ⟨fun x => f.1 x • η.toFun x, fun x₀ => by
    have h : localEForm V x₀ (fun x => f.1 x • η.toFun x) =
        fun z => f.1 ((chartAt (Fin m → ℝ) x₀).symm z) • localEForm V x₀ η.toFun z := by
      ext z v
      exact map_smul ((trivializationAt V E x₀).continuousLinearMapAt ℝ _) (f.1 _) _
    rw [h]
    have hf : ContDiffAt ℝ ∞ (fun z => f.1 ((chartAt (Fin m → ℝ) x₀).symm z))
        (chartAt (Fin m → ℝ) x₀ x₀) := by
      have h1 := (contMDiffAt_iff.mp (f.2.contMDiffAt (x := x₀))).2
      simpa [extChartAt, contDiffWithinAt_univ, chartAt_self_eq, Function.comp_def] using h1
    exact hf.smul (η.smooth x₀)⟩

/-- Grothendieck's coordinate-free characterization of a linear differential operator of
order at most 1: `[[D, f], g] = 0` for all smooth functions `f, g : M → ℝ`. -/
def IsDiffOpOrderOne
    {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : M → Type} [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
    {k : ℕ}
    (D : EValuedForm m M V E k →ₗ[ℝ] EValuedForm m M V E (k + 1)) : Prop :=
  ∀ (f g : SmoothFun m M) (η : EValuedForm m M V E k),
    D (smulFun (mulFun f g) η) - smulFun f (D (smulFun g η)) -
      smulFun g (D (smulFun f η)) + smulFun (mulFun f g) (D η) = 0

/-- Local representation of a scalar `k`-form `α` in the preferred chart centered at `x₀ : M`. -/
noncomputable def localScalarForm
    {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    {k : ℕ} (x₀ : M)
    (α : ∀ x : M, (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) [⋀^Fin k]→L[ℝ] ℝ)
    (z : Fin m → ℝ) : (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  let e := chartAt (Fin m → ℝ) x₀
  let y := e.symm z
  (α y).compContinuousLinearMap (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) e.symm z)

/-- The real vector space `Ω^k(M)` of smooth real-valued `k`-forms on `M`. -/
structure SmoothForm
    (m : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M] (k : ℕ) where
  toFun : ∀ x : M, (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) [⋀^Fin k]→L[ℝ] ℝ
  smooth : ∀ x₀ : M, ContDiffAt ℝ ∞ (localScalarForm x₀ toFun) (chartAt (Fin m → ℝ) x₀ x₀)

section SmoothFormInstances

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M] {k : ℕ}

noncomputable instance : Zero (SmoothForm m M k) where
  zero := ⟨0, fun x₀ => by
    have h : localScalarForm x₀ (0 : ∀ x : M, (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
      ext z v; rfl
    rw [h]; exact contDiffAt_const⟩

noncomputable instance : Add (SmoothForm m M k) where
  add α₁ α₂ := ⟨α₁.toFun + α₂.toFun, fun x₀ => by
    have h : localScalarForm x₀ (α₁.toFun + α₂.toFun) = localScalarForm x₀ α₁.toFun + localScalarForm x₀ α₂.toFun := by
      ext z v; rfl
    rw [h]; exact (α₁.smooth x₀).add (α₂.smooth x₀)⟩

noncomputable instance : Neg (SmoothForm m M k) where
  neg α := ⟨-α.toFun, fun x₀ => by
    have h : localScalarForm x₀ (-α.toFun) = -localScalarForm x₀ α.toFun := by
      ext z v; rfl
    rw [h]; exact (α.smooth x₀).neg⟩

noncomputable instance : Sub (SmoothForm m M k) where
  sub α₁ α₂ := ⟨α₁.toFun - α₂.toFun, fun x₀ => by
    have h : localScalarForm x₀ (α₁.toFun - α₂.toFun) = localScalarForm x₀ α₁.toFun - localScalarForm x₀ α₂.toFun := by
      ext z v; rfl
    rw [h]; exact (α₁.smooth x₀).sub (α₂.smooth x₀)⟩

noncomputable instance : SMul ℕ (SmoothForm m M k) where
  smul n α := ⟨n • α.toFun, fun x₀ => by
    have h : localScalarForm x₀ (n • α.toFun) = (n : ℝ) • localScalarForm x₀ α.toFun := by
      ext z v
      exact nsmul_eq_mul n _
    rw [h]; exact (α.smooth x₀).const_smul (n : ℝ)⟩

noncomputable instance : SMul ℤ (SmoothForm m M k) where
  smul n α := ⟨n • α.toFun, fun x₀ => by
    have h : localScalarForm x₀ (n • α.toFun) = (n : ℝ) • localScalarForm x₀ α.toFun := by
      ext z v
      exact (Int.cast_smul_eq_zsmul ℝ n _).symm
    rw [h]; exact (α.smooth x₀).const_smul (n : ℝ)⟩

noncomputable instance : SMul ℝ (SmoothForm m M k) where
  smul c α := ⟨c • α.toFun, fun x₀ => by
    have h : localScalarForm x₀ (c • α.toFun) = c • localScalarForm x₀ α.toFun := by
      ext z v; rfl
    rw [h]; exact (α.smooth x₀).const_smul c⟩

noncomputable instance : AddCommGroup (SmoothForm m M k) :=
  Function.Injective.addCommGroup SmoothForm.toFun
    (fun a b h => by cases a; cases b; congr)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

noncomputable instance : Module ℝ (SmoothForm m M k) :=
  Function.Injective.module ℝ
    { toFun := SmoothForm.toFun, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun a b h => by cases a; cases b; congr)
    (fun _ _ => rfl)

end SmoothFormInstances

/-- The exterior derivative `(dα)_x` of a smooth scalar `k`-form `α` at `x : M`,
computed via `extDeriv` on the chart pullback at `x`. -/
noncomputable def extDerivAt
    {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    {k : ℕ} (α : SmoothForm m M k) (x : M) :
    (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  extDeriv (localScalarForm x α.toFun) (chartAt (Fin m → ℝ) x x)

/-- The subspace of closed smooth scalar `k`-forms on `M`. -/
noncomputable def ClosedForm
    (m : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    (k : ℕ) : Submodule ℝ (SmoothForm m M k) where
  carrier := { α | ∀ x : M, extDerivAt α x = 0 }
  zero_mem' := fun x => by
    have h : localScalarForm x (0 : ∀ y : M, (TangentSpace 𝓘(ℝ, Fin m → ℝ) y) [⋀^Fin k]→L[ℝ] ℝ) =
        fun _ => 0 := by
      ext z v; rfl
    change extDeriv (localScalarForm x 0) (chartAt (Fin m → ℝ) x x) = 0
    rw [h]
    ext v
    simp [extDeriv, alternatizeUncurryFin_apply]
  add_mem' := fun {α₁ α₂} h₁ h₂ x => by
    have h : localScalarForm x (α₁.toFun + α₂.toFun) =
        localScalarForm x α₁.toFun + localScalarForm x α₂.toFun := by
      ext z v; rfl
    have hd₁ : DifferentiableAt ℝ (localScalarForm x α₁.toFun) (chartAt (Fin m → ℝ) x x) :=
      (α₁.smooth x).differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ (localScalarForm x α₂.toFun) (chartAt (Fin m → ℝ) x x) :=
      (α₂.smooth x).differentiableAt (by simp)
    change extDeriv (localScalarForm x (α₁.toFun + α₂.toFun)) (chartAt (Fin m → ℝ) x x) = 0
    rw [h, extDeriv_add hd₁ hd₂]
    have ha₁ : extDeriv (localScalarForm x α₁.toFun) (chartAt (Fin m → ℝ) x x) = 0 := h₁ x
    have ha₂ : extDeriv (localScalarForm x α₂.toFun) (chartAt (Fin m → ℝ) x x) = 0 := h₂ x
    rw [ha₁, ha₂, add_zero]
  smul_mem' := fun c {α} hα x => by
    have h : localScalarForm x (c • α.toFun) = c • localScalarForm x α.toFun := by
      ext z v; rfl
    have hd : DifferentiableAt ℝ (localScalarForm x α.toFun) (chartAt (Fin m → ℝ) x x) :=
      (α.smooth x).differentiableAt (by simp)
    have hsmul : extDeriv (c • localScalarForm x α.toFun) (chartAt (Fin m → ℝ) x x) =
        c • extDeriv (localScalarForm x α.toFun) (chartAt (Fin m → ℝ) x x) := by
      ext v
      simp [extDeriv, fderiv_const_smul hd, alternatizeUncurryFin_apply, Finset.mul_sum]
    have h0 : extDeriv (localScalarForm x α.toFun) (chartAt (Fin m → ℝ) x x) = 0 := hα x
    change extDeriv (localScalarForm x (c • α.toFun)) (chartAt (Fin m → ℝ) x x) = 0
    rw [h, hsmul, h0, smul_zero]

/-- The subspace of exact smooth scalar `k`-forms on `M`. -/
noncomputable def ExactForm
    (m : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M] :
    (k : ℕ) → Submodule ℝ (SmoothForm m M k)
  | 0 => ⊥
  | k + 1 =>
    { carrier := { β | ∃ α : SmoothForm m M k, ∀ x : M, extDerivAt α x = β.toFun x }
      zero_mem' := ⟨0, fun x => by
        have h : localScalarForm x (0 : ∀ y : M, (TangentSpace 𝓘(ℝ, Fin m → ℝ) y) [⋀^Fin k]→L[ℝ] ℝ) =
            fun _ => 0 := by
          ext z v; rfl
        change extDeriv (localScalarForm x 0) (chartAt (Fin m → ℝ) x x) = 0
        rw [h]
        ext v
        simp [extDeriv, alternatizeUncurryFin_apply]⟩
      add_mem' := fun {β₁ β₂} ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ => ⟨α₁ + α₂, fun x => by
        have h : localScalarForm x (α₁.toFun + α₂.toFun) =
            localScalarForm x α₁.toFun + localScalarForm x α₂.toFun := by
          ext z v; rfl
        have hd₁ : DifferentiableAt ℝ (localScalarForm x α₁.toFun) (chartAt (Fin m → ℝ) x x) :=
          (α₁.smooth x).differentiableAt (by simp)
        have hd₂ : DifferentiableAt ℝ (localScalarForm x α₂.toFun) (chartAt (Fin m → ℝ) x x) :=
          (α₂.smooth x).differentiableAt (by simp)
        change extDeriv (localScalarForm x (α₁.toFun + α₂.toFun)) (chartAt (Fin m → ℝ) x x) =
          β₁.toFun x + β₂.toFun x
        rw [h, extDeriv_add hd₁ hd₂]
        exact congrArg₂ (· + ·) (h₁ x) (h₂ x)⟩
      smul_mem' := fun c {β} ⟨α, hα⟩ => ⟨c • α, fun x => by
        have h : localScalarForm x (c • α.toFun) = c • localScalarForm x α.toFun := by
          ext z v; rfl
        have hd : DifferentiableAt ℝ (localScalarForm x α.toFun) (chartAt (Fin m → ℝ) x x) :=
          (α.smooth x).differentiableAt (by simp)
        have hsmul : extDeriv (c • localScalarForm x α.toFun) (chartAt (Fin m → ℝ) x x) =
            c • extDeriv (localScalarForm x α.toFun) (chartAt (Fin m → ℝ) x x) := by
          ext v
          simp [extDeriv, fderiv_const_smul hd, alternatizeUncurryFin_apply, Finset.mul_sum]
        have h0 : extDeriv (localScalarForm x α.toFun) (chartAt (Fin m → ℝ) x x) = β.toFun x := hα x
        change extDeriv (localScalarForm x (c • α.toFun)) (chartAt (Fin m → ℝ) x x) = c • β.toFun x
        rw [h, hsmul, h0]
        rfl⟩ }

/-- The `k`-th de Rham cohomology `H^k_dR(M)` of `M`. -/
noncomputable abbrev DeRhamCohomology
    (m : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M] (k : ℕ) :=
  (ClosedForm m M k) ⧸ Submodule.comap (ClosedForm m M k).subtype (ExactForm m M k)

/-- The `k`-th cohomology `H^k(Γ(Λ^• T* M ⊗ E), d)` of a cochain differential `d`
on smooth `E`-valued differential forms. -/
noncomputable abbrev ComplexCohomology
    {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : M → Type} [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
    (d : ∀ k : ℕ, EValuedForm m M V E k →ₗ[ℝ] EValuedForm m M V E (k + 1)) (k : ℕ) :=
  (LinearMap.ker (d k)) ⧸
    Submodule.comap (LinearMap.ker (d k)).subtype
      (match k with
      | 0 => ⊥
      | k + 1 => LinearMap.range (d k))

/-- MathOverflow 339762: For every compact smooth manifold `M` and smooth real vector bundle
`E → M` with finite-dimensional standard fiber `V`, does there exist a degree-1 cochain
differential `d` on `Γ(Λ^• T* M ⊗ E)` which is a differential operator of order at most 1
and whose `k`-th cohomology is isomorphic to `H^k_dR(M) ⊗_ℝ V` for all `k`? -/
theorem main :
    ∀ (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (Fin m → ℝ) M] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M]
      (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (E : M → Type) [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
      [∀ x, Module ℝ (E x)] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
      [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
      [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, Fin m → ℝ)],
      ∃ (d : ∀ k : ℕ, EValuedForm m M V E k →ₗ[ℝ] EValuedForm m M V E (k + 1)),
        (∀ k : ℕ, IsDiffOpOrderOne (d k)) ∧
        (∀ (k : ℕ) (η : EValuedForm m M V E k), d (k + 1) (d k η) = 0) ∧
        (∀ k : ℕ, Nonempty (ComplexCohomology d k ≃ₗ[ℝ] (DeRhamCohomology m M k ⊗[ℝ] V))) := by
  sorry

end OMA.S_mo_339762
