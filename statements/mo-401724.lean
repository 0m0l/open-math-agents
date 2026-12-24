import Mathlib

open scoped Manifold ContDiff

/-!
# Cartan geometry: jet space perspective on the tractor bundle

Source: https://mathoverflow.net/questions/401724

Let `G` be a Lie group, `H` a Lie subgroup (via a smooth injective homomorphism `ιH : H →* G`),
`P → M` a smooth right principal `H`-bundle with a Cartan connection `conn`, and `(V, ρ)` a smooth
linear representation of `G`.

1. Construction 1 forms the extended right principal `G`-bundle `Q = P ×_H G`, the tractor bundle
   `Q ×_G V ≃ P ×_H V`, the extended principal `G`-connection `omegaQ`, and the tractor covariant
   derivative `∇¹` on `H`-equivariant sections `f : P → V`.
2. Construction 2 forms the 1-jet left principal `G`-bundle `J = (P × G) / H` (quotient by the
   diagonal right `H`-action), isomorphic to `Q` via inversion `[p, g] ↦ [p, g⁻¹]`.

Directly from `J`, the tractor bundle is constructed as:
- the diagonal left `G`-quotient `G \ (J × V)`, canonically isomorphic over `M` to `Q ×_G V`
  and `P ×_H V`, with fiber over `m : M` linearly isomorphic to the space of left `G`-equivariant
  maps `J_m → V` (and hence to `V`);
- sections as left `G`-equivariant maps `F : J → V`, linearly isomorphic to `H`-equivariant
  maps `f : P → V`;
- the 1-jet connection 1-form `etaJ (p, g) (u, w) = Ad(g)(conn_p(u)) - thetaR(g)(w)` on `P × G`,
  which is the pullback of `omegaQ` under inversion, is `H`-basic for the diagonal right action
  (so it descends to `J`), is left `G`-equivariant, reproduces `-Y` on left fundamental vertical
  vectors, and induces the tractor covariant derivative `∇² F = dF + dρ(etaJ)(F)` agreeing
  identically with `∇¹`.

Finally, the suggested alternative of left `G`-equivariant maps `G / H → V` is canonically
linearly isomorphic to the `H`-invariant subspace `V^H`, so it recovers the full fiber `V` if and
only if `H` acts trivially on `V`.
-/

namespace OMA.S_mo_401724

/-- A smooth right principal `H`-bundle `P → M`. -/
structure PrincipalHBundle
    (E_P E_H : Type) [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
    [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
    (M P H : Type) [TopologicalSpace P] [ChartedSpace E_P P]
    [TopologicalSpace H] [ChartedSpace E_H H] [Group H] where
  proj : P → M
  act : P → H → P
  proj_surj : Function.Surjective proj
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p h₁ h₂, act (act p h₁) h₂ = act p (h₁ * h₂)
  proj_act : ∀ p h, proj (act p h) = proj p
  act_free : ∀ p h₁ h₂, act p h₁ = act p h₂ → h₁ = h₂
  act_trans : ∀ p₁ p₂, proj p₁ = proj p₂ → ∃ h : H, act p₁ h = p₂
  contMDiff_act :
    ContMDiff (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_H)) 𝓘(ℝ, E_P) ∞ (fun x : P × H => act x.1 x.2)

/-- A smooth linear representation of a Lie group `G` on a real normed space `V`. -/
structure SmoothRep
    (E_G : Type) [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    (G : Type) [TopologicalSpace G] [ChartedSpace E_G G] [Group G]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  toFun : G → (V →L[ℝ] V)
  map_one' : toFun 1 = ContinuousLinearMap.id ℝ V
  map_mul' : ∀ g₁ g₂, toFun (g₁ * g₂) = (toFun g₁).comp (toFun g₂)
  contMDiff_toFun : ContMDiff 𝓘(ℝ, E_G) 𝓘(ℝ, V →L[ℝ] V) ∞ toFun

/-- The adjoint action `Ad(g) : T_1 G → T_1 G` of a Lie group `G`. -/
noncomputable def Ad
    (E_G : Type) [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {G : Type} [TopologicalSpace G] [ChartedSpace E_G G] [Group G]
    (g : G) : TangentSpace 𝓘(ℝ, E_G) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, E_G) (1 : G) :=
  mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => g * x * g⁻¹) 1

/-- The left Maurer-Cartan form `θ_L(g) : T_g G → T_1 G`. -/
noncomputable def thetaL
    (E_G : Type) [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {G : Type} [TopologicalSpace G] [ChartedSpace E_G G] [Group G]
    (g : G) : TangentSpace 𝓘(ℝ, E_G) g →L[ℝ] TangentSpace 𝓘(ℝ, E_G) (1 : G) :=
  mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => g⁻¹ * x) g

/-- The right Maurer-Cartan form `θ_R(g) : T_g G → T_1 G`. -/
noncomputable def thetaR
    (E_G : Type) [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {G : Type} [TopologicalSpace G] [ChartedSpace E_G G] [Group G]
    (g : G) : TangentSpace 𝓘(ℝ, E_G) g →L[ℝ] TangentSpace 𝓘(ℝ, E_G) (1 : G) :=
  mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x * g⁻¹) g

/-- A Cartan connection on a right principal `H`-bundle `P` modelled on `(G, H)`. -/
structure CartanConnection
    {E_P E_G E_H : Type} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
    [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
    {M P G H : Type} [TopologicalSpace P] [ChartedSpace E_P P]
    [TopologicalSpace G] [ChartedSpace E_G G] [Group G]
    [TopologicalSpace H] [ChartedSpace E_H H] [Group H]
    (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) where
  form : ∀ p : P, TangentSpace 𝓘(ℝ, E_P) p →L[ℝ] TangentSpace 𝓘(ℝ, E_G) (1 : G)
  equivariant : ∀ (p : P) (h : H) (u : TangentSpace 𝓘(ℝ, E_P) p),
    form (PB.act p h) (mfderiv 𝓘(ℝ, E_P) 𝓘(ℝ, E_P) (fun p' => PB.act p' h) p u) =
      Ad E_G (ιH h)⁻¹ (form p u)
  reproduces : ∀ (p : P) (X : TangentSpace 𝓘(ℝ, E_H) (1 : H)),
    form p (mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_P) (fun h => PB.act p h) 1 X) =
      mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_G) ιH 1 X
  bijective : ∀ p : P, Function.Bijective (form p)

section Bundles

variable {E_P E_G E_H V : Type}
  [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
  [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M P G H : Type}
  [TopologicalSpace P] [ChartedSpace E_P P]
  [TopologicalSpace G] [ChartedSpace E_G G] [Group G]
  [TopologicalSpace H] [ChartedSpace E_H H] [Group H]

/-- Equivalence relation defining Construction 1's extended bundle `P ×_H G`. -/
def extSetoid (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) : Setoid (P × G) where
  r a b := ∃ h : H, b.1 = PB.act a.1 h ∧ b.2 = (ιH h)⁻¹ * a.2
  iseqv :=
    { refl := fun a => ⟨1, by simp [PB.act_one], by simp⟩
      symm := by
        rintro a b ⟨h, h1, h2⟩
        refine ⟨h⁻¹, ?_, ?_⟩
        · rw [h1, PB.act_mul, mul_inv_cancel, PB.act_one]
        · rw [h2, map_inv, inv_inv, mul_inv_cancel_left]
      trans := by
        rintro a b c ⟨h₁, h₁1, h₁2⟩ ⟨h₂, h₂1, h₂2⟩
        refine ⟨h₁ * h₂, ?_, ?_⟩
        · rw [h₂1, h₁1, PB.act_mul]
        · rw [h₂2, h₁2, map_mul, mul_inv_rev, mul_assoc] }

/-- Construction 1: the extended right principal `G`-bundle `Q = P ×_H G`. -/
def ExtBundle (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) : Type :=
  Quotient (extSetoid PB ιH)

/-- Quotient map `P × G → P ×_H G`. -/
def extMk (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (p : P) (g : G) :
    ExtBundle PB ιH :=
  Quotient.mk (extSetoid PB ιH) (p, g)

/-- Right `G`-action on `P ×_H G`. -/
def extAct {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G}
    (q : ExtBundle PB ιH) (g' : G) : ExtBundle PB ιH :=
  Quotient.liftOn q (fun x => extMk PB ιH x.1 (x.2 * g')) (by
    rintro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨h, h1, h2⟩
    apply Quotient.sound
    refine ⟨h, h1, ?_⟩
    dsimp at h2 ⊢
    rw [h2, mul_assoc])

/-- Projection `P ×_H G → M`. -/
def extProj {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} (q : ExtBundle PB ιH) : M :=
  Quotient.liftOn q (fun x => PB.proj x.1) (by
    rintro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨h, h1, _⟩
    dsimp at h1 ⊢
    rw [h1, PB.proj_act])

/-- Equivalence relation defining Construction 2's 1-jet bundle `(P × G) / H`. -/
def jetSetoid (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) : Setoid (P × G) where
  r a b := ∃ h : H, b.1 = PB.act a.1 h ∧ b.2 = a.2 * ιH h
  iseqv :=
    { refl := fun a => ⟨1, by simp [PB.act_one], by simp⟩
      symm := by
        rintro a b ⟨h, h1, h2⟩
        refine ⟨h⁻¹, ?_, ?_⟩
        · rw [h1, PB.act_mul, mul_inv_cancel, PB.act_one]
        · rw [h2, map_inv, mul_inv_cancel_right]
      trans := by
        rintro a b c ⟨h₁, h₁1, h₁2⟩ ⟨h₂, h₂1, h₂2⟩
        refine ⟨h₁ * h₂, ?_, ?_⟩
        · rw [h₂1, h₁1, PB.act_mul]
        · rw [h₂2, h₁2, map_mul, mul_assoc] }

/-- Construction 2: the 1-jet left principal `G`-bundle `J = (P × G) / H`. -/
def JetBundle (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) : Type :=
  Quotient (jetSetoid PB ιH)

/-- Quotient map `P × G → (P × G) / H`. -/
def jetMk (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (p : P) (g : G) :
    JetBundle PB ιH :=
  Quotient.mk (jetSetoid PB ιH) (p, g)

/-- Left `G`-action on `J = (P × G) / H`. -/
def jetAct {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G}
    (g' : G) (j : JetBundle PB ιH) : JetBundle PB ιH :=
  Quotient.liftOn j (fun x => jetMk PB ιH x.1 (g' * x.2)) (by
    rintro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨h, h1, h2⟩
    apply Quotient.sound
    refine ⟨h, h1, ?_⟩
    dsimp at h2 ⊢
    rw [h2, mul_assoc])

/-- Projection `J → M`. -/
def jetProjM {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} (j : JetBundle PB ιH) : M :=
  Quotient.liftOn j (fun x => PB.proj x.1) (by
    rintro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨h, h1, _⟩
    dsimp at h1 ⊢
    rw [h1, PB.proj_act])

/-- Projection `J → G / H`. -/
def jetProjCoset {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G}
    (j : JetBundle PB ιH) : G ⧸ ιH.range :=
  Quotient.liftOn j (fun x => (x.2 : G ⧸ ιH.range)) (by
    rintro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨h, _, h2⟩
    dsimp at h2 ⊢
    rw [h2]
    exact (QuotientGroup.mk_mul_of_mem g₁ (MonoidHom.mem_range.mpr ⟨h, rfl⟩)).symm)

/-- The inversion isomorphism `J ≃ Q` sending `[p, g]_J ↦ [p, g⁻¹]_Q`. -/
def invIso (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) :
    JetBundle PB ιH ≃ ExtBundle PB ιH where
  toFun j := Quotient.liftOn j (fun x => extMk PB ιH x.1 x.2⁻¹) (by
    rintro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨h, h1, h2⟩
    apply Quotient.sound
    refine ⟨h, h1, ?_⟩
    dsimp at h2 ⊢
    rw [h2, mul_inv_rev])
  invFun q := Quotient.liftOn q (fun x => jetMk PB ιH x.1 x.2⁻¹) (by
    rintro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨h, h1, h2⟩
    apply Quotient.sound
    refine ⟨h, h1, ?_⟩
    dsimp at h2 ⊢
    rw [h2, mul_inv_rev, inv_inv])
  left_inv j := by
    induction j using Quotient.inductionOn with
    | h x =>
      change jetMk PB ιH x.1 x.2⁻¹⁻¹ = jetMk PB ιH x.1 x.2
      rw [inv_inv]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change extMk PB ιH x.1 x.2⁻¹⁻¹ = extMk PB ιH x.1 x.2
      rw [inv_inv]

/-- Equivalence relation defining the tractor bundle `P ×_H V`. -/
def tractorPHSetoid (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    Setoid (P × V) where
  r a b := ∃ h : H, b.1 = PB.act a.1 h ∧ b.2 = ρ.toFun (ιH h)⁻¹ a.2
  iseqv :=
    { refl := fun a => ⟨1, by simp [PB.act_one], by simp [ρ.map_one']⟩
      symm := by
        rintro a b ⟨h, h1, h2⟩
        refine ⟨h⁻¹, ?_, ?_⟩
        · rw [h1, PB.act_mul, mul_inv_cancel, PB.act_one]
        · rw [h2, map_inv, inv_inv]
          have hmul := congrArg (fun f : V →L[ℝ] V => f a.2) (ρ.map_mul' (ιH h) (ιH h)⁻¹)
          simpa [ρ.map_one'] using hmul
      trans := by
        rintro a b c ⟨h₁, h₁1, h₁2⟩ ⟨h₂, h₂1, h₂2⟩
        refine ⟨h₁ * h₂, ?_, ?_⟩
        · rw [h₂1, h₁1, PB.act_mul]
        · rw [h₂2, h₁2, map_mul, mul_inv_rev, ρ.map_mul']
          rfl }

/-- Construction 1 tractor bundle `P ×_H V`. -/
def TractorPH (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) : Type :=
  Quotient (tractorPHSetoid PB ιH ρ)

/-- Quotient map `P × V → P ×_H V`. -/
def tractorPHMk (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V)
    (p : P) (v : V) : TractorPH PB ιH ρ :=
  Quotient.mk (tractorPHSetoid PB ιH ρ) (p, v)

/-- Projection `P ×_H V → M`. -/
def tractorPHProj {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {ρ : SmoothRep E_G G V}
    (t : TractorPH PB ιH ρ) : M :=
  Quotient.liftOn t (fun x => PB.proj x.1) (by
    rintro ⟨p₁, v₁⟩ ⟨p₂, v₂⟩ ⟨h, h1, _⟩
    dsimp at h1 ⊢
    rw [h1, PB.proj_act])

/-- Equivalence relation defining Construction 1's extended tractor bundle `Q ×_G V`. -/
def tractorQGSetoid (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    Setoid (ExtBundle PB ιH × V) where
  r a b := ∃ g : G, b.1 = extAct a.1 g ∧ b.2 = ρ.toFun g⁻¹ a.2
  iseqv :=
    { refl := fun a =>
        ⟨1, by
          cases a with
          | mk q v =>
            induction q using Quotient.inductionOn with
            | h x => change extMk PB ιH x.1 x.2 = extMk PB ιH x.1 (x.2 * 1); rw [mul_one],
          by simp [ρ.map_one']⟩
      symm := by
        rintro ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ ⟨g, h1, h2⟩
        dsimp at h1 h2
        refine ⟨g⁻¹, ?_, ?_⟩
        · dsimp
          rw [h1]
          induction q₁ using Quotient.inductionOn with
          | h x =>
            change extMk PB ιH x.1 x.2 = extMk PB ιH x.1 (x.2 * g * g⁻¹)
            rw [mul_inv_cancel_right]
        · dsimp
          rw [h2, inv_inv]
          have hmul := congrArg (fun f : V →L[ℝ] V => f v₁) (ρ.map_mul' g g⁻¹)
          simpa [ρ.map_one'] using hmul
      trans := by
        rintro ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ ⟨q₃, v₃⟩ ⟨g₁, h₁1, h₁2⟩ ⟨g₂, h₂1, h₂2⟩
        dsimp at h₁1 h₁2 h₂1 h₂2
        refine ⟨g₁ * g₂, ?_, ?_⟩
        · dsimp
          rw [h₂1, h₁1]
          induction q₁ using Quotient.inductionOn with
          | h x =>
            change extMk PB ιH x.1 (x.2 * g₁ * g₂) = extMk PB ιH x.1 (x.2 * (g₁ * g₂))
            rw [mul_assoc]
        · dsimp
          rw [h₂2, h₁2, mul_inv_rev, ρ.map_mul']
          rfl }

/-- Construction 1 extended tractor bundle `Q ×_G V = (P ×_H G) ×_G V`. -/
def TractorQG (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) : Type :=
  Quotient (tractorQGSetoid PB ιH ρ)

/-- Quotient map `Q × V → Q ×_G V`. -/
def tractorQGMk (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V)
    (q : ExtBundle PB ιH) (v : V) : TractorQG PB ιH ρ :=
  Quotient.mk (tractorQGSetoid PB ιH ρ) (q, v)

/-- Projection `Q ×_G V → M`. -/
def tractorQGProj {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {ρ : SmoothRep E_G G V}
    (t : TractorQG PB ιH ρ) : M :=
  Quotient.liftOn t (fun x => extProj x.1) (by
    rintro ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ ⟨g, h1, _⟩
    dsimp at h1 ⊢
    rw [h1]
    induction q₁ using Quotient.inductionOn with
    | h x => rfl)

/-- Equivalence relation defining Construction 2's direct 1-jet tractor bundle `G \ (J × V)`. -/
def tractorJetSetoid (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    Setoid (JetBundle PB ιH × V) where
  r a b := ∃ g : G, b.1 = jetAct g a.1 ∧ b.2 = ρ.toFun g a.2
  iseqv :=
    { refl := fun a =>
        ⟨1, by
          cases a with
          | mk j v =>
            induction j using Quotient.inductionOn with
            | h x => change jetMk PB ιH x.1 x.2 = jetMk PB ιH x.1 (1 * x.2); rw [one_mul],
          by simp [ρ.map_one']⟩
      symm := by
        rintro ⟨j₁, v₁⟩ ⟨j₂, v₂⟩ ⟨g, h1, h2⟩
        dsimp at h1 h2
        refine ⟨g⁻¹, ?_, ?_⟩
        · dsimp
          rw [h1]
          induction j₁ using Quotient.inductionOn with
          | h x =>
            change jetMk PB ιH x.1 x.2 = jetMk PB ιH x.1 (g⁻¹ * (g * x.2))
            rw [inv_mul_cancel_left]
        · dsimp
          rw [h2]
          have hmul := congrArg (fun f : V →L[ℝ] V => f v₁) (ρ.map_mul' g⁻¹ g)
          simpa [ρ.map_one'] using hmul
      trans := by
        rintro ⟨j₁, v₁⟩ ⟨j₂, v₂⟩ ⟨j₃, v₃⟩ ⟨g₁, h₁1, h₁2⟩ ⟨g₂, h₂1, h₂2⟩
        dsimp at h₁1 h₁2 h₂1 h₂2
        refine ⟨g₂ * g₁, ?_, ?_⟩
        · dsimp
          rw [h₂1, h₁1]
          induction j₁ using Quotient.inductionOn with
          | h x =>
            change jetMk PB ιH x.1 (g₂ * (g₁ * x.2)) = jetMk PB ιH x.1 (g₂ * g₁ * x.2)
            rw [mul_assoc]
        · dsimp
          rw [h₂2, h₁2, ρ.map_mul']
          rfl }

/-- Construction 2 direct 1-jet tractor bundle `G \ (J × V)`. -/
def TractorJet (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) : Type :=
  Quotient (tractorJetSetoid PB ιH ρ)

/-- Quotient map `J × V → G \ (J × V)`. -/
def tractorJetMk (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V)
    (j : JetBundle PB ιH) (v : V) : TractorJet PB ιH ρ :=
  Quotient.mk (tractorJetSetoid PB ιH ρ) (j, v)

/-- Projection `G \ (J × V) → M`. -/
def tractorJetProj {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {ρ : SmoothRep E_G G V}
    (t : TractorJet PB ιH ρ) : M :=
  Quotient.liftOn t (fun x => jetProjM x.1) (by
    rintro ⟨j₁, v₁⟩ ⟨j₂, v₂⟩ ⟨g, h1, _⟩
    dsimp at h1 ⊢
    rw [h1]
    induction j₁ using Quotient.inductionOn with
    | h x => rfl)

/-- The fiber of the 1-jet bundle `J` over `m : M`. -/
def JetFiber (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (m : M) : Type :=
  { j : JetBundle PB ιH // jetProjM j = m }

/-- Left `G`-action on the 1-jet fiber `J_m`. -/
def jetFiberAct {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    (g : G) (j : JetFiber PB ιH m) : JetFiber PB ιH m :=
  ⟨jetAct g j.1, by
    rcases j with ⟨j, hj⟩
    induction j using Quotient.inductionOn with
    | h x => exact hj⟩

/-- The real vector space of left `G`-equivariant maps `J_m → V` on the 1-jet fiber over `m`. -/
def JetEquivFiber (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V)
    (m : M) : Submodule ℝ (JetFiber PB ιH m → V) where
  carrier := { φ | ∀ (g : G) (j : JetFiber PB ιH m), φ (jetFiberAct g j) = ρ.toFun g (φ j) }
  add_mem' ha hb g j := by simp [ha g j, hb g j]
  zero_mem' g j := by simp
  smul_mem' c f hf g j := by simp [hf g j]

/-- The real vector space of `H`-equivariant maps `P → V` (sections of `P ×_H V`). -/
def HEquivSec (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    Submodule ℝ (P → V) where
  carrier := { f | ∀ (p : P) (h : H), f (PB.act p h) = ρ.toFun (ιH h)⁻¹ (f p) }
  add_mem' ha hb p h := by simp [ha p h, hb p h]
  zero_mem' p h := by simp
  smul_mem' c f hf p h := by simp [hf p h]

/-- The real vector space of left `G`-equivariant maps `J → V` (sections on the 1-jet bundle). -/
def GEquivJetSec (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    Submodule ℝ (JetBundle PB ιH → V) where
  carrier := { F | ∀ (g : G) (j : JetBundle PB ιH), F (jetAct g j) = ρ.toFun g (F j) }
  add_mem' ha hb g j := by simp [ha g j, hb g j]
  zero_mem' g j := by simp
  smul_mem' c F hF g j := by simp [hF g j]

/-- The real vector space of left `G`-equivariant maps `G / H → V` (the asker's suggested idea). -/
def CosetEquivMaps (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    Submodule ℝ (G ⧸ ιH.range → V) where
  carrier := { ψ | ∀ (g : G) (x : G ⧸ ιH.range), ψ (g • x) = ρ.toFun g (ψ x) }
  add_mem' ha hb g x := by simp [ha g x, hb g x]
  zero_mem' g x := by simp
  smul_mem' c ψ hψ g x := by simp [hψ g x]

/-- The `H`-invariant subspace `V^H` of `V`. -/
def HInvariants (ιH : H →* G) (ρ : SmoothRep E_G G V) : Submodule ℝ V where
  carrier := { v | ∀ h : H, ρ.toFun (ιH h) v = v }
  add_mem' ha hb h := by simp [ha h, hb h]
  zero_mem' h := by simp
  smul_mem' c v hv h := by simp [hv h]

end Bundles

section Connections

variable {E_P E_G E_H V : Type}
  [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
  [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M P G H : Type}
  [TopologicalSpace P] [ChartedSpace E_P P]
  [TopologicalSpace G] [ChartedSpace E_G G] [Group G]
  [TopologicalSpace H] [ChartedSpace E_H H] [Group H]

/-- Construction 1's extended principal `G`-connection 1-form on `P × G` (representing `Q = P ×_H G`). -/
noncomputable def omegaQ {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G}
    (conn : CartanConnection (E_G := E_G) PB ιH) (x : P × G)
    (v : TangentSpace (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) x) : TangentSpace 𝓘(ℝ, E_G) (1 : G) :=
  Ad E_G x.2⁻¹ (conn.form x.1 v.1) + thetaL E_G x.2 v.2

/-- Construction 2's 1-jet left principal `G`-connection 1-form on `P × G` (representing `J = (P × G) / H`). -/
noncomputable def etaJ {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G}
    (conn : CartanConnection (E_G := E_G) PB ιH) (x : P × G)
    (v : TangentSpace (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) x) : TangentSpace 𝓘(ℝ, E_G) (1 : G) :=
  Ad E_G x.2 (conn.form x.1 v.1) - thetaR E_G x.2 v.2

/-- Differential of the representation `ρ` at the identity `1 : G`. -/
noncomputable def dRep (ρ : SmoothRep E_G G V) :
    TangentSpace 𝓘(ℝ, E_G) (1 : G) →L[ℝ] (V →L[ℝ] V) :=
  mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V →L[ℝ] V) ρ.toFun 1

/-- Construction 1 tractor covariant derivative `∇¹ f` on `P`. -/
noncomputable def tractorDeriv1 {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G}
    (conn : CartanConnection (E_G := E_G) PB ιH) (ρ : SmoothRep E_G G V) (f : P → V)
    (p : P) (u : TangentSpace 𝓘(ℝ, E_P) p) : V :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p) (mfderiv 𝓘(ℝ, E_P) 𝓘(ℝ, V) f p u) +
    dRep ρ (conn.form p u) (f p)

/-- Construction 2 tractor covariant derivative `∇² F` on `P × G` (pulled back from `J`). -/
noncomputable def tractorDeriv2 {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G}
    (conn : CartanConnection (E_G := E_G) PB ιH) (ρ : SmoothRep E_G G V) (F : P × G → V)
    (x : P × G) (v : TangentSpace (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) x) : V :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) (F x)
    (mfderiv (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, V) F x v) +
    dRep ρ (etaJ conn x v) (F x)

end Connections

theorem main :
    ∀ {E_P E_G E_H V : Type}
      [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
      [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
      [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      {M P G H : Type}
      [TopologicalSpace P] [ChartedSpace E_P P] [IsManifold 𝓘(ℝ, E_P) ∞ P]
      [TopologicalSpace G] [ChartedSpace E_G G] [Group G] [LieGroup 𝓘(ℝ, E_G) ∞ G]
      [TopologicalSpace H] [ChartedSpace E_H H] [Group H] [LieGroup 𝓘(ℝ, E_H) ∞ H]
      (PB : PrincipalHBundle E_P E_H M P H)
      (ιH : H →* G),
      Function.Injective ιH →
      ContMDiff 𝓘(ℝ, E_H) 𝓘(ℝ, E_G) ∞ ιH →
      ∀ (conn : CartanConnection (E_G := E_G) PB ιH) (ρ : SmoothRep E_G G V),
        ((∀ j : JetBundle PB ιH, extProj (invIso PB ιH j) = jetProjM j) ∧
         (∀ (g : G) (j : JetBundle PB ιH),
           invIso PB ιH (jetAct g j) = extAct (invIso PB ιH j) g⁻¹)) ∧
        (∃ (eJQ : TractorJet PB ιH ρ ≃ TractorQG PB ιH ρ)
           (eQP : TractorQG PB ιH ρ ≃ TractorPH PB ιH ρ),
          (∀ j v, eJQ (tractorJetMk PB ιH ρ j v) = tractorQGMk PB ιH ρ (invIso PB ιH j) v) ∧
          (∀ p g v, eQP (tractorQGMk PB ιH ρ (extMk PB ιH p g) v) =
            tractorPHMk PB ιH ρ p (ρ.toFun g v)) ∧
          (∀ t, tractorQGProj (eJQ t) = tractorJetProj t) ∧
          (∀ t, tractorPHProj (eQP t) = tractorQGProj t) ∧
          (∀ m : M,
            ∃ (eF : { t : TractorJet PB ιH ρ // tractorJetProj t = m } ≃
                    JetEquivFiber PB ιH ρ m),
              (∀ p g v (hm : PB.proj p = m),
                (eF ⟨tractorJetMk PB ιH ρ (jetMk PB ιH p g) v, hm⟩).1
                  ⟨jetMk PB ιH p g, hm⟩ = v) ∧
              (∀ j₀ : JetFiber PB ιH m,
                ∃ eV : JetEquivFiber PB ιH ρ m ≃ₗ[ℝ] V,
                  ∀ φ, eV φ = φ.1 j₀))) ∧
        (∃ eSec : HEquivSec PB ιH ρ ≃ₗ[ℝ] GEquivJetSec PB ιH ρ,
          (∀ f p g, (eSec f).1 (jetMk PB ιH p g) = ρ.toFun g (f.1 p)) ∧
          (∀ F p, (eSec.symm F).1 p = F.1 (jetMk PB ιH p 1))) ∧
        ((∀ (p : P) (g : G) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
            omegaQ conn (p, g⁻¹) (u, mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) Inv.inv g w) =
              etaJ conn (p, g) (u, w)) ∧
         (∀ (p : P) (g : G) (X : TangentSpace 𝓘(ℝ, E_H) (1 : H)),
            etaJ conn (p, g)
              (mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_P) (fun h => PB.act p h) 1 X,
               mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_G) (fun h => g * ιH h) 1 X) = 0) ∧
         (∀ (p : P) (g : G) (h : H) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
            etaJ conn (PB.act p h, g * ιH h)
              (mfderiv 𝓘(ℝ, E_P) 𝓘(ℝ, E_P) (fun p' => PB.act p' h) p u,
               mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun g' => g' * ιH h) g w) =
              etaJ conn (p, g) (u, w)) ∧
         (∀ (p : P) (g g' : G) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
            etaJ conn (p, g' * g)
              (u, mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x => g' * x) g w) =
              Ad E_G g' (etaJ conn (p, g) (u, w))) ∧
         (∀ (p : P) (g : G) (Y : TangentSpace 𝓘(ℝ, E_G) (1 : G)),
            etaJ conn (p, g)
              (0, mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x => x * g) 1 Y) = -Y)) ∧
        (∀ (f : P → V), ContMDiff 𝓘(ℝ, E_P) 𝓘(ℝ, V) ∞ f →
          ∀ (p : P) (g : G) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
            tractorDeriv2 conn ρ (fun x : P × G => ρ.toFun x.2 (f x.1)) (p, g) (u, w) =
              ρ.toFun g (tractorDeriv1 conn ρ f p u)) ∧
        ((∃ eCoset : CosetEquivMaps ιH ρ ≃ₗ[ℝ] HInvariants ιH ρ,
            ∀ ψ, (eCoset ψ).1 = ψ.1 (QuotientGroup.mk (1 : G))) ∧
         (Function.Surjective (fun ψ : CosetEquivMaps ιH ρ => ψ.1 (QuotientGroup.mk (1 : G))) ↔
            ∀ (h : H) (v : V), ρ.toFun (ιH h) v = v)) := by
  sorry

end OMA.S_mo_401724
