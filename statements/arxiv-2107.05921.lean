import Mathlib

/-!
# Equivariant Hom-Tensor Isomorphism for Isotypic Quotients and Local Periods

Source: https://arxiv.org/abs/2107.05921 (Section 3, unlabelled Lemma in `main.tex`,
together with the immediately following construction of `p_ℓ` and `P_{π,ℓ}`, and Section 3's
maximal `π`-isotypic quotient `S_π := S / ⋂_{f ∈ Hom_G(S,π)} ker f`).

Statement: Let `K` be a field and `G` a group. For `G`-representations `(P₁, ρ₁)` and `(P₂, ρ₂)`
over `K` (representing `π` and `π̄`) and multiplicity `K`-vector spaces `V₁, V₂` with trivial
`G`-action (representing `V(π)` and `V(π̄)`), equip tensor products with the external
`G × G`-action `(g₁, g₂) • (x ⊗ y) = (g₁ • x) ⊗ (g₂ • y)` and its diagonal `G`-restriction.
Given a `G`-invariant linear functional `ℓ : P₁ ⊗[K] P₂ →ₗ[K] K`, define the linear map
`Ψ(p) := ℓ ∘ p` from
`Hom_{G×G}((V₁ ⊗[K] P₁) ⊗[K] (V₂ ⊗[K] P₂), P₁ ⊗[K] P₂)`
to
`Hom_G((V₁ ⊗[K] P₁) ⊗[K] (V₂ ⊗[K] P₂), K)`.

We prove:
1. (Schur's lemma consequences in finite dimensions) If `K` is algebraically closed and
   `(P₁, ρ₁)`, `(P₂, ρ₂)` are finite-dimensional irreducible `G`-representations over `K`, then
   every nonzero `G`-invariant functional `ℓ : P₁ ⊗[K] P₂ →ₗ[K] K` is non-degenerate in both
   slots, `End_{G×G}(P₁ ⊗[K] P₂) = K · id`, and `Hom_G(P₁ ⊗[K] P₂, K) = K · ℓ`.
2. (Section 3 Lemma, general case including infinite-dimensional `P₁, P₂, V₁, V₂`)
   Whenever `ℓ ≠ 0`, `End_{G×G}(P₁ ⊗[K] P₂) = K · id`, and `Hom_G(P₁ ⊗[K] P₂, K) = K · ℓ`,
   the map `Ψ : p ↦ ℓ ∘ p` is a `K`-linear bijection.
   In particular, this holds unconditionally for finite-dimensional irreducible `P₁, P₂` over any
   algebraically closed field `K` and arbitrary `V₁, V₂`.
3. (Existence/uniqueness of `p_ℓ` and bi-`H`-invariance of `P_{π,ℓ}`)
   For any `ℓbar ∈ Hom_G((V₁ ⊗ P₁) ⊗ (V₂ ⊗ P₂), K)`, there is a unique `G × G`-equivariant `p_ℓ`
   with `ℓ ∘ p_ℓ = ℓbar`. When `ℓ` is non-degenerate and `P₁, P₂` are finite-dimensional, for any
   `G × G`-equivariant map `q : S₁ ⊗[K] S₂ →ₗ[K] (V₁ ⊗[K] P₁) ⊗[K] (V₂ ⊗[K] P₂)`, subgroup
   `H ≤ G`, and `H × H`-invariant functional `ev` on `Dual K (S₁ ⊗[K] S₂)`, pulling back `ev`
   along the dual of `p_ℓ ∘ q` and the canonical isomorphism `P₁ ⊗[K] P₂ ≃ Dual K (P₁ ⊗[K] P₂)`
   induced by `ℓ` (or directly `p_ℓ ∘ q`'s dual) produces an `H × H`-invariant functional on
   `Dual K (P₁ ⊗[K] P₂)` (and on `P₁ ⊗[K] P₂` via the flip-dual pairing induced by `ℓ`).
4. (Maximal `π`-isotypic quotient universal property) For any `G`-representations `ρS, ρP`,
   `isotypicKernel ρS ρP := ⨅ f ∈ Hom_G(S, P), ker f` is `G`-stable and precomposition with the
   quotient map gives a `K`-linear bijection `Hom_G(S / N_π, P) ≃ Hom_G(S, P)`.
5. (Non-vacuity) The standard 2-dimensional representation of `S₃ = Equiv.Perm (Fin 3)` over `ℂ`
   is irreducible and admits the nonzero `S₃`-invariant symmetric bilinear pairing
   `ℓ(u ⊗ v) = ∑ i, u i * v i`, so Parts 1 and 2 apply non-vacuously.

Conventions mapped to Mathlib:
- Representations are group homomorphisms `G →* Module.End K M`.
- `TensorProduct` is Mathlib's `M ⊗[K] N` (`open scoped TensorProduct`).
- Not stated: `p`-adic topology, smooth/Schwartz function spaces `S(Y(F))`, Gelfand-Kostyuchenko
  Plancherel decomposition, and Theorem 3.1 of Prasad [Pra18] (the isotypic factorization
  `S(Y(F))_π ≅ V(π) ⊗ π` is taken as input to Part 2).

Credit: @yhay81
-/

open scoped TensorProduct

namespace OMA.S_arxiv_2107_05921

/-- Equivariance of a `K`-linear map between `G`-representations. -/
def IsEquiv {K G M N : Type} [Field K] [Group G]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (ρ : G →* Module.End K M) (σ : G →* Module.End K N) (f : M →ₗ[K] N) : Prop :=
  ∀ g : G, f.comp (ρ g) = (σ g).comp f

/-- The `K`-submodule of `G`-equivariant linear maps `M →ₗ[K] N`. -/
def equivHom {K G M N : Type} [Field K] [Group G]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (ρ : G →* Module.End K M) (σ : G →* Module.End K N) : Submodule K (M →ₗ[K] N) where
  carrier := {f | IsEquiv ρ σ f}
  add_mem' := fun {f₁ f₂} h₁ h₂ g => by
    apply LinearMap.ext; intro x
    change f₁ (ρ g x) + f₂ (ρ g x) = σ g (f₁ x + f₂ x)
    rw [map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun (h₁ g) x) (LinearMap.congr_fun (h₂ g) x)
  zero_mem' := fun _ => by apply LinearMap.ext; intro _; simp
  smul_mem' := fun c {f} hf g => by
    apply LinearMap.ext; intro x
    change c • f (ρ g x) = σ g (c • f x)
    rw [map_smul]
    exact congrArg (c • ·) (LinearMap.congr_fun (hf g) x)

/-- Trivial `G`-representation on `K`. -/
def trivRep (K G : Type) [Field K] [Group G] : G →* Module.End K K where
  toFun _ := LinearMap.id
  map_one' := rfl
  map_mul' _ _ := rfl

/-- External tensor product `G × G`-action on `M₁ ⊗[K] M₂`. -/
def extAction {K G M₁ M₂ : Type} [Field K] [Group G]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (ρ₁ : G →* Module.End K M₁) (ρ₂ : G →* Module.End K M₂) :
    (G × G) →* Module.End K (M₁ ⊗[K] M₂) where
  toFun p := TensorProduct.map (ρ₁ p.1) (ρ₂ p.2)
  map_one' := by
    change TensorProduct.map (ρ₁ 1) (ρ₂ 1) = LinearMap.id
    rw [map_one, map_one]
    exact TensorProduct.map_id
  map_mul' p q := by
    change TensorProduct.map (ρ₁ (p.1 * q.1)) (ρ₂ (p.2 * q.2)) =
      (TensorProduct.map (ρ₁ p.1) (ρ₂ p.2)).comp (TensorProduct.map (ρ₁ q.1) (ρ₂ q.2))
    apply TensorProduct.ext'; intro a b
    simp [map_mul]

/-- Diagonal `G`-action on `M₁ ⊗[K] M₂`. -/
def diagAction {K G M₁ M₂ : Type} [Field K] [Group G]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (ρ₁ : G →* Module.End K M₁) (ρ₂ : G →* Module.End K M₂) :
    G →* Module.End K (M₁ ⊗[K] M₂) where
  toFun g := TensorProduct.map (ρ₁ g) (ρ₂ g)
  map_one' := by
    change TensorProduct.map (ρ₁ 1) (ρ₂ 1) = LinearMap.id
    rw [map_one, map_one]
    exact TensorProduct.map_id
  map_mul' g h := by
    change TensorProduct.map (ρ₁ (g * h)) (ρ₂ (g * h)) =
      (TensorProduct.map (ρ₁ g) (ρ₂ g)).comp (TensorProduct.map (ρ₁ h) (ρ₂ h))
    apply TensorProduct.ext'; intro a b
    simp [map_mul]

/-- `G`-action on `V ⊗[K] M` trivial on the multiplicity space `V`. -/
def trivExt {K G V M : Type} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
    (ρ : G →* Module.End K M) : G →* Module.End K (V ⊗[K] M) where
  toFun g := TensorProduct.map LinearMap.id (ρ g)
  map_one' := by
    change TensorProduct.map LinearMap.id (ρ 1) = LinearMap.id
    rw [map_one]
    exact TensorProduct.map_id
  map_mul' g h := by
    change TensorProduct.map LinearMap.id (ρ (g * h)) =
      (TensorProduct.map LinearMap.id (ρ g)).comp (TensorProduct.map LinearMap.id (ρ h))
    apply TensorProduct.ext'; intro a b
    simp [map_mul]

/-- Contragredient `G`-action `(g • φ)(x) = φ(g⁻¹ • x)` on `Module.Dual K M`. -/
def dualAction {K G M : Type} [Field K] [Group G]
    [AddCommGroup M] [Module K M]
    (ρ : G →* Module.End K M) : G →* Module.End K (Module.Dual K M) where
  toFun g :=
    { toFun := fun φ => φ.comp (ρ g⁻¹)
      map_add' := fun φ ψ => LinearMap.add_comp _ _ _
      map_smul' := fun c φ => LinearMap.smul_comp _ _ _ }
  map_one' := by
    apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
    change φ (ρ 1⁻¹ x) = φ x
    simp
  map_mul' g h := by
    apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
    change φ (ρ (g * h)⁻¹ x) = φ (ρ h⁻¹ (ρ g⁻¹ x))
    rw [mul_inv_rev, map_mul]
    rfl

/-- Irreducibility of a `G`-representation over `K`. -/
def IsIrrep {K G M : Type} [Field K] [Group G]
    [AddCommGroup M] [Module K M] (ρ : G →* Module.End K M) : Prop :=
  Nontrivial M ∧
    ∀ W : Submodule K M, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- Non-degeneracy of a linear functional on `P₁ ⊗[K] P₂`. -/
def IsNondegTensor {K P₁ P₂ : Type} [Field K]
    [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
    (ℓ : (P₁ ⊗[K] P₂) →ₗ[K] K) : Prop :=
  (∀ p₁ : P₁, (∀ p₂ : P₂, ℓ (p₁ ⊗ₜ[K] p₂) = 0) → p₁ = 0) ∧
  (∀ p₂ : P₂, (∀ p₁ : P₁, ℓ (p₁ ⊗ₜ[K] p₂) = 0) → p₂ = 0)

/-- Intersection of kernels of all `G`-equivariant maps `S →ₗ[K] P`. -/
def isotypicKernel {K G S P : Type} [Field K] [Group G]
    [AddCommGroup S] [Module K S] [AddCommGroup P] [Module K P]
    (ρS : G →* Module.End K S) (ρP : G →* Module.End K P) : Submodule K S :=
  ⨅ f : equivHom ρS ρP, LinearMap.ker f.val

/-- Main theorem formalizing the Section 3 equivariant Hom-tensor lemma, its finite-dimensional
Schur justification, the `p_ℓ` / `P_{π,ℓ}` construction, the maximal isotypic quotient universal
property, and a non-vacuous `S₃` realization over `ℂ`. -/
theorem main :
    -- (1) Finite-dimensional Schur consequences over an algebraically closed field K
    (∀ (K : Type) [Field K] [IsAlgClosed K] (G : Type) [Group G]
      (P₁ : Type) [AddCommGroup P₁] [Module K P₁] [FiniteDimensional K P₁]
      (P₂ : Type) [AddCommGroup P₂] [Module K P₂] [FiniteDimensional K P₂]
      (ρ₁ : G →* Module.End K P₁) (ρ₂ : G →* Module.End K P₂)
      (ℓ : (P₁ ⊗[K] P₂) →ₗ[K] K),
      IsIrrep ρ₁ → IsIrrep ρ₂ →
      ℓ ≠ 0 → IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) ℓ →
      IsNondegTensor ℓ ∧
      (∀ f : (P₁ ⊗[K] P₂) →ₗ[K] (P₁ ⊗[K] P₂),
        IsEquiv (extAction ρ₁ ρ₂) (extAction ρ₁ ρ₂) f → ∃ c : K, f = c • LinearMap.id) ∧
      (∀ μ : (P₁ ⊗[K] P₂) →ₗ[K] K,
        IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) μ → ∃ c : K, μ = c • ℓ)) ∧
    -- (2) Section 3 Lemma: p ↦ ℓ ∘ p is a K-linear bijection (arbitrary P₁, P₂, V₁, V₂)
    (∀ (K : Type) [Field K] (G : Type) [Group G]
      (V₁ : Type) [AddCommGroup V₁] [Module K V₁]
      (V₂ : Type) [AddCommGroup V₂] [Module K V₂]
      (P₁ : Type) [AddCommGroup P₁] [Module K P₁]
      (P₂ : Type) [AddCommGroup P₂] [Module K P₂]
      (ρ₁ : G →* Module.End K P₁) (ρ₂ : G →* Module.End K P₂)
      (ℓ : (P₁ ⊗[K] P₂) →ₗ[K] K),
      ℓ ≠ 0 →
      ∀ (hℓeq : IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) ℓ),
      (∀ f : (P₁ ⊗[K] P₂) →ₗ[K] (P₁ ⊗[K] P₂),
        IsEquiv (extAction ρ₁ ρ₂) (extAction ρ₁ ρ₂) f → ∃ c : K, f = c • LinearMap.id) →
      (∀ μ : (P₁ ⊗[K] P₂) →ₗ[K] K,
        IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) μ → ∃ c : K, μ = c • ℓ) →
      Function.Bijective
        (fun p : equivHom (extAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂))
            (extAction ρ₁ ρ₂) =>
          (⟨ℓ.comp p.val, fun g => by
            apply LinearMap.ext; intro x
            have hp := LinearMap.congr_fun (p.property (g, g)) x
            have hℓ := LinearMap.congr_fun (hℓeq g) (p.val x)
            exact (congrArg ℓ hp).trans hℓ⟩ :
            equivHom (diagAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂)) (trivRep K G)))) ∧
    -- (3) Construction of unique p_ℓ and bi-H-invariant local period functional P_{π,ℓ}
    (∀ (K : Type) [Field K] (G : Type) [Group G] (H : Subgroup G)
      (V₁ : Type) [AddCommGroup V₁] [Module K V₁]
      (V₂ : Type) [AddCommGroup V₂] [Module K V₂]
      (P₁ : Type) [AddCommGroup P₁] [Module K P₁]
      (P₂ : Type) [AddCommGroup P₂] [Module K P₂]
      (S₁ : Type) [AddCommGroup S₁] [Module K S₁]
      (S₂ : Type) [AddCommGroup S₂] [Module K S₂]
      (ρ₁ : G →* Module.End K P₁) (ρ₂ : G →* Module.End K P₂)
      (ρS₁ : G →* Module.End K S₁) (ρS₂ : G →* Module.End K S₂)
      (ℓ : (P₁ ⊗[K] P₂) →ₗ[K] K),
      ℓ ≠ 0 →
      IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) ℓ →
      (∀ f : (P₁ ⊗[K] P₂) →ₗ[K] (P₁ ⊗[K] P₂),
        IsEquiv (extAction ρ₁ ρ₂) (extAction ρ₁ ρ₂) f → ∃ c : K, f = c • LinearMap.id) →
      (∀ μ : (P₁ ⊗[K] P₂) →ₗ[K] K,
        IsEquiv (diagAction ρ₁ ρ₂) (trivRep K G) μ → ∃ c : K, μ = c • ℓ) →
      ∀ (q : (S₁ ⊗[K] S₂) →ₗ[K] ((V₁ ⊗[K] P₁) ⊗[K] (V₂ ⊗[K] P₂))),
      IsEquiv (extAction ρS₁ ρS₂)
        (extAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂)) q →
      ∀ (ℓbar : equivHom (diagAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂)) (trivRep K G)),
      (∃! p : equivHom (extAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂))
          (extAction ρ₁ ρ₂), ℓ.comp p.val = ℓbar.val) ∧
      ∀ (ev : Module.Dual K (S₁ ⊗[K] S₂) →ₗ[K] K),
        IsEquiv ((dualAction (extAction ρS₁ ρS₂)).comp (H.subtype.prodMap H.subtype))
          (trivRep K (H × H)) ev →
        ∃ (p : equivHom (extAction (trivExt (V := V₁) ρ₁) (trivExt (V := V₂) ρ₂))
            (extAction ρ₁ ρ₂)),
          ℓ.comp p.val = ℓbar.val ∧
          IsEquiv ((dualAction (extAction ρ₁ ρ₂)).comp (H.subtype.prodMap H.subtype))
            (trivRep K (H × H)) (ev.comp (p.val.comp q).dualMap)) ∧
    -- (4) Universal property of the maximal π-isotypic quotient S_π = S / N_π
    (∀ (K : Type) [Field K] (G : Type) [Group G]
      (S : Type) [AddCommGroup S] [Module K S]
      (P : Type) [AddCommGroup P] [Module K P]
      (ρS : G →* Module.End K S) (ρP : G →* Module.End K P),
      ∃ hstab : ∀ g : G, ∀ s ∈ isotypicKernel ρS ρP, ρS g s ∈ isotypicKernel ρS ρP,
        let ρQ : G →* Module.End K (S ⧸ isotypicKernel ρS ρP) :=
          { toFun := fun g => Submodule.mapQ (isotypicKernel ρS ρP) (isotypicKernel ρS ρP)
              (ρS g) (hstab g)
            map_one' := by
              apply LinearMap.ext; intro x
              refine Quotient.inductionOn x fun s => ?_
              change Submodule.Quotient.mk (ρS 1 s) = Submodule.Quotient.mk s
              rw [map_one]; rfl
            map_mul' := fun g h => by
              apply LinearMap.ext; intro x
              refine Quotient.inductionOn x fun s => ?_
              change Submodule.Quotient.mk (ρS (g * h) s) =
                Submodule.Quotient.mk (ρS g (ρS h s))
              rw [map_mul]; rfl }
        Function.Bijective
          (fun f : equivHom ρQ ρP =>
            (⟨f.val.comp (isotypicKernel ρS ρP).mkQ, fun g => by
              apply LinearMap.ext; intro s
              exact LinearMap.congr_fun (f.property g) (Submodule.Quotient.mk s)⟩ :
              equivHom ρS ρP))) ∧
    -- (5) Non-vacuous concrete realization: 2-dim standard irrep of S₃ over ℂ
    (let Pstd : Submodule ℂ (Fin 3 → ℂ) :=
        { carrier := {v | v 0 + v 1 + v 2 = 0}
          add_mem' := fun {u v} hu hv => by
            have hu' : u 0 + u 1 + u 2 = 0 := hu
            have hv' : v 0 + v 1 + v 2 = 0 := hv
            change (u 0 + v 0) + (u 1 + v 1) + (u 2 + v 2) = 0
            linear_combination hu' + hv'
          zero_mem' := by change (0 : ℂ) + 0 + 0 = 0; ring
          smul_mem' := fun c {u} hu => by
            have hu' : u 0 + u 1 + u 2 = 0 := hu
            change c * u 0 + c * u 1 + c * u 2 = 0
            linear_combination c * hu' }
     let ρstd : Equiv.Perm (Fin 3) →* Module.End ℂ Pstd :=
        { toFun := fun σ =>
            { toFun := fun v => ⟨fun i => v.val (σ⁻¹ i), by
                have hv := v.property
                have hsum : ∑ i : Fin 3, v.val (σ⁻¹ i) = ∑ i : Fin 3, v.val i :=
                  Equiv.sum_comp σ⁻¹ v.val
                rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
                exact hsum.trans hv⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          map_one' := by apply LinearMap.ext; intro v; apply Subtype.ext; funext i; rfl
          map_mul' := fun σ τ => by
            apply LinearMap.ext; intro v; apply Subtype.ext; funext i
            change v.val ((σ * τ)⁻¹ i) = v.val (τ⁻¹ (σ⁻¹ i))
            rw [mul_inv_rev]; rfl }
     let ℓstd : (Pstd ⊗[ℂ] Pstd) →ₗ[ℂ] ℂ :=
        TensorProduct.lift
          { toFun := fun u =>
              { toFun := fun v => ∑ i : Fin 3, u.val i * v.val i
                map_add' := fun v₁ v₂ => by
                  simp [Finset.sum_add_distrib, mul_add]
                map_smul' := fun c v => by
                  simp [Finset.mul_sum]; congr 1; ext i; ring }
            map_add' := fun u₁ u₂ => by
              apply LinearMap.ext; intro v
              simp [Finset.sum_add_distrib, add_mul]
            map_smul' := fun c u => by
              apply LinearMap.ext; intro v
              simp [Finset.mul_sum]; congr 1; ext i; ring }
     IsIrrep ρstd ∧ ℓstd ≠ 0 ∧ IsEquiv (diagAction ρstd ρstd) (trivRep ℂ _) ℓstd ∧
       IsNondegTensor ℓstd) := by
  sorry

end OMA.S_arxiv_2107_05921
