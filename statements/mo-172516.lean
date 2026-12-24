import Mathlib

/-!
# Contragredient via an involution?

Source: https://mathoverflow.net/questions/172516

For `G = GL_n(F)` over a non-Archimedean local field `F`, the smooth contragredient `π̃` of every
irreducible smooth complex representation `π` of `G` is isomorphic to `g ↦ π((gᵀ)⁻¹)`. The
question asks whether, for every finite-dimensional central division algebra `D` over a
non-Archimedean local field `F` and `n ≥ 1`, the contragredient of every irreducible smooth
complex representation of `GL_n(D)` can similarly be obtained (up to isomorphism) by
precomposition with a continuous involutive group automorphism of `GL_n(D)`.
-/

namespace OMA.S_mo_172516

/-- A normed field `F` is a non-Archimedean local field if its metric is ultrametric and its
topology is locally compact and non-discrete (equivalently, `F` is a finite extension of `ℚ_p`
or `𝔽_p((t))` with its non-Archimedean absolute value). -/
def IsLocalNonarchimedeanField (F : Type) [NormedField F] : Prop :=
  IsUltrametricDist F ∧ LocallyCompactSpace F ∧ ¬ DiscreteTopology F

/-- The general linear group `GL_n(D) = M_n(D)ˣ` over a division ring `D`, equipped with its
canonical topological group structure induced from `M_n(D) × M_n(D)`. -/
abbrev GeneralLinear (D : Type) [DivisionRing D] (n : ℕ) : Type :=
  (Matrix (Fin n) (Fin n) D)ˣ

/-- A complex representation `π` of a topological group `G` on `V` is smooth if every vector in `V`
is fixed by an open neighborhood of the identity (equivalently, has open stabilizer in `G`). -/
def IsSmoothRep {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) : Prop :=
  ∀ v : V, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ u ∈ U, π u v = v

/-- A complex representation `π` of `G` on `V` is irreducible if `V` is nontrivial and has no
proper nonzero `G`-invariant `ℂ`-subspaces. -/
def IsIrreducibleRep {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ g : G, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- The algebraic dual representation `(g · λ)(v) = λ(π(g⁻¹) v)` of `G` on `Module.Dual ℂ V`. -/
def dualRep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) : Representation ℂ G (Module.Dual ℂ V) where
  toFun g := LinearMap.lcomp ℂ ℂ (π g⁻¹)
  map_one' := LinearMap.ext fun f => LinearMap.ext fun v =>
    congr_arg f (Eq.trans (congr_arg (fun h : G => π h v) inv_one)
      (LinearMap.congr_fun π.map_one v))
  map_mul' g₁ g₂ := LinearMap.ext fun f => LinearMap.ext fun v =>
    congr_arg f (Eq.trans (congr_arg (fun h : G => π h v) (mul_inv_rev g₁ g₂))
      (LinearMap.congr_fun (π.map_mul g₂⁻¹ g₁⁻¹) v))

/-- The `G`-invariant subspace of smooth linear functionals in `Module.Dual ℂ V`. -/
def smoothDualSubrep {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) :
    Submodule ℂ (Module.Dual ℂ V) where
  carrier := {f | ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ u ∈ U, dualRep π u f = f}
  zero_mem' := ⟨Set.univ, isOpen_univ, Set.mem_univ 1, fun u _ => (dualRep π u).map_zero⟩
  add_mem' := fun {f₁ f₂} ⟨U₁, hU₁, h1₁, hf₁⟩ ⟨U₂, hU₂, h1₂, hf₂⟩ =>
    ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨h1₁, h1₂⟩, fun u ⟨hu₁, hu₂⟩ =>
      Eq.trans ((dualRep π u).map_add f₁ f₂) (congr_arg₂ (· + ·) (hf₁ u hu₁) (hf₂ u hu₂))⟩
  smul_mem' := fun c {f} ⟨U, hU, h1, hf⟩ =>
    ⟨U, hU, h1, fun u hu =>
      Eq.trans ((dualRep π u).map_smul c f) (congr_arg (c • ·) (hf u hu))⟩

/-- The smooth contragredient representation `π̃` of `G` on `smoothDualSubrep π`. -/
def contragredient {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) :
    Representation ℂ G (smoothDualSubrep π) :=
  Representation.subrepresentation (dualRep π) (smoothDualSubrep π) fun g {f} hf =>
    Exists.elim hf fun U ⟨hU, h1, hfix⟩ =>
      ⟨(fun h : G => g⁻¹ * h * g) ⁻¹' U,
        hU.preimage ((continuous_const.mul continuous_id).mul continuous_const),
        show g⁻¹ * 1 * g ∈ U from
          (Eq.trans (congr_arg (· * g) (mul_one g⁻¹)) (inv_mul_cancel g)).symm ▸ h1,
        fun h hh =>
          have hmul : h * g = g * (g⁻¹ * h * g) :=
            Eq.trans (congr_arg (· * g) (mul_inv_cancel_left g h).symm) (mul_assoc g (g⁻¹ * h) g)
          Eq.trans (LinearMap.congr_fun ((dualRep π).map_mul h g) f).symm
            (Eq.trans (congr_arg (fun k : G => dualRep π k f) hmul)
              (Eq.trans (LinearMap.congr_fun ((dualRep π).map_mul g (g⁻¹ * h * g)) f)
                (congr_arg (dualRep π g) (hfix (g⁻¹ * h * g) hh))))⟩

/-- Two complex representations `π₁` and `π₂` of `G` are isomorphic if there is a `G`-equivariant
`ℂ`-linear equivalence between their underlying spaces. -/
def IsEquivRep {G V₁ V₂ : Type} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ G V₁) (π₂ : Representation ℂ G V₂) : Prop :=
  ∃ e : V₁ ≃ₗ[ℂ] V₂, ∀ (g : G) (v : V₁), e (π₁ g v) = π₂ g (e v)

/-- For every finite-dimensional central division algebra `D` over a non-Archimedean local field
`F` and every `n ≥ 1`, does `GL_n(D)` admit a continuous involutive group automorphism `θ` such
that `π̃ ≅ π ∘ θ` for every irreducible smooth complex representation `π` of `GL_n(D)`? -/
theorem main :
    ∀ (F : Type) [NormedField F], IsLocalNonarchimedeanField F →
      ∀ (D : Type) [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
        [Algebra.IsCentral F D] [TopologicalSpace D] [IsTopologicalRing D]
        [ContinuousSMul F D] [T2Space D] (n : ℕ), 1 ≤ n →
        ∃ θ : GeneralLinear D n →* GeneralLinear D n,
          Continuous θ ∧ Function.Involutive θ ∧
          ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
            (π : Representation ℂ (GeneralLinear D n) V),
            IsSmoothRep π → IsIrreducibleRep π →
              IsEquivRep (π.comp θ) (contragredient π) := by
  sorry

end OMA.S_mo_172516
