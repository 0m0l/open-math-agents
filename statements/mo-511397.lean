import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.LinearMap.Defs

namespace OMA.S_mo_511397

/-- A linear representation of a group `G` on an `F`-vector space `V`. -/
structure GroupRep (F G V : Type*) [Field F] [Group G] [AddCommGroup V] [Module F V] where
  act : G → V →ₗ[F] V
  act_one : ∀ v : V, act 1 v = v
  act_mul : ∀ (g h : G) (v : V), act (g * h) v = act g (act h v)

/-- The matrix coefficient `g ↦ ℓ(π(g) v)` associated to `v ∈ V` and `ℓ ∈ V*`. -/
def matrixCoeff {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F) (g : G) : F :=
  ℓ (π.act g v)

/-- Compactly induced representation `c-Ind_K^G(σ)`: `K`-equivariant functions `G → W`
supported on finitely many right cosets of `K`. -/
structure CInd {F G W : Type*} [Field F] [Group G] [AddCommGroup W] [Module F W]
    (K : Subgroup G) (σ : GroupRep F K W) where
  toFun : G → W
  equivariant : ∀ (k : K) (g : G), toFun ((k : G) * g) = σ.act k (toFun g)
  finSuppModK : ∃ S : List G, ∀ g : G, toFun g ≠ 0 → ∃ s ∈ S, g * s⁻¹ ∈ K

/-- Right-regular action of `G` on `c-Ind_K^G(σ)`. -/
def cIndAct {F G W : Type*} [Field F] [Group G] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {σ : GroupRep F K W} (g : G) (f : CInd K σ) : CInd K σ where
  toFun := fun x => f.toFun (x * g)
  equivariant := fun k x => by
    rw [mul_assoc]
    exact f.equivariant k (x * g)
  finSuppModK := by
    rcases f.finSuppModK with ⟨S, hS⟩
    refine ⟨S.map (fun s => s * g⁻¹), fun x hx => ?_⟩
    rcases hS (x * g) hx with ⟨s, hs, hmem⟩
    refine ⟨s * g⁻¹, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    rw [mul_inv_rev, inv_inv, ← mul_assoc]
    exact hmem

/-- Pointwise `F`-linearity of a functional `Λ : c-Ind_K^G(σ) → F`. -/
def IsLinearOnCInd {F G W : Type*} [Field F] [Group G] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {σ : GroupRep F K W} (Λ : CInd K σ → F) : Prop :=
  (∀ f1 f2 f3 : CInd K σ, (∀ g : G, f3.toFun g = f1.toFun g + f2.toFun g) →
      Λ f3 = Λ f1 + Λ f2) ∧
  (∀ (c : F) (f1 f2 : CInd K σ), (∀ g : G, f2.toFun g = c • f1.toFun g) →
      Λ f2 = c * Λ f1)

/-- Finite linear combination `∑ (c, g) ∈ l, c • π(g) v` of group translates of `v`. -/
def linCombVec {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (π : GroupRep F G V) (v : V) : List (F × G) → V
  | [] => 0
  | (c, g) :: rest => c • π.act g v + linCombVec π v rest

/-- Finite linear combination `∑ (d, h) ∈ l, d • (ℓ ∘ π(h))` of group translates of `ℓ`. -/
def linCombDual {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (π : GroupRep F G V) (ℓ : V →ₗ[F] F) : List (F × G) → (V →ₗ[F] F)
  | [] => 0
  | (d, h) :: rest => d • (ℓ.comp (π.act h)) + linCombDual π ℓ rest

/--
Matrix coefficient support theorem for compactly induced representations `c-Ind_K^G(σ)`
and general group representations `π`:

1. **Existence of a `K`-supported matrix coefficient for `c-Ind_K^G(σ)`**:
   For any `w ∈ W` and `λ ∈ W*`, there exist `f ∈ c-Ind_K^G(σ)` and an `F`-linear functional
   `Λ : c-Ind_K^G(σ) → F` whose matrix coefficient `g ↦ Λ(π(g) f)` is supported inside `K`,
   agrees on `K` with `k ↦ λ(σ(k) w)`, is nonzero at `1` whenever `λ(w) ≠ 0`, and vanishes
   on all `k₁ g k₂` with `k₁, k₂ ∈ K` and `g ∉ K`.
2. **Finite-coset support of all evaluation matrix coefficients of `c-Ind_K^G(σ)`**:
   For every `f ∈ c-Ind_K^G(σ)`, `t ∈ G`, and `λ ∈ W*`, the matrix coefficient
   `g ↦ λ((cIndAct g f).toFun t)` is supported on finitely many right cosets of `K`.
3. **Propagation of `K`-support to translates and linear combinations**:
   If a matrix coefficient `matrixCoeff π v ℓ` is supported in `K`, then every double translate
   is supported in `g₁⁻¹ K g₂⁻¹`, and every pairing of finite linear combinations of translates
   of `v` and `ℓ` is supported in the finite union `⋃_{i, j} h_j⁻¹ K g_i⁻¹`.
4. **Converse / stabilizer and orbit-map characterization**:
   If `matrixCoeff π v ℓ` is supported in `K` with `ℓ(v) ≠ 0`, then no element outside `K`
   fixes `v` (stabilizer of `v` lies in `K`), and the `G`-equivariant orbit functional map
   `u ↦ (x ↦ ℓ(π(x) u))` sends `v` to a nonzero `K`-supported function.
-/
theorem main :
    (∀ (F G W : Type) [Field F] [Group G] [AddCommGroup W] [Module F W]
        (K : Subgroup G) [DecidablePred (· ∈ K)] (σ : GroupRep F K W)
        (w : W) (lam : W →ₗ[F] F),
      ∃ (f : CInd K σ) (Λ : CInd K σ → F),
        IsLinearOnCInd Λ ∧
        (∀ g : G, g ∉ K → Λ (cIndAct g f) = 0) ∧
        (∀ k : K, Λ (cIndAct (k : G) f) = lam (σ.act k w)) ∧
        (lam w ≠ 0 → Λ (cIndAct 1 f) ≠ 0) ∧
        (∀ (k1 k2 : K) (g : G), g ∉ K →
          Λ (cIndAct ((k1 : G) * g * (k2 : G)) f) = 0)) ∧
    (∀ (F G W : Type) [Field F] [Group G] [AddCommGroup W] [Module F W]
        (K : Subgroup G) (σ : GroupRep F K W) (f : CInd K σ)
        (t : G) (lam : W →ₗ[F] F),
      ∃ S : List G, ∀ g : G,
        lam ((cIndAct g f).toFun t) ≠ 0 → ∃ s ∈ S, t * g * s⁻¹ ∈ K) ∧
    (∀ (F G V : Type) [Field F] [Group G] [AddCommGroup V] [Module F V]
        (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F),
      (∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0) →
        (∀ g1 g2 g : G, g1 * g * g2 ∉ K →
          matrixCoeff π (π.act g2 v) (ℓ.comp (π.act g1)) g = 0) ∧
        (∀ (vComb lComb : List (F × G)) (g : G),
          (∀ p ∈ lComb, ∀ q ∈ vComb, p.2 * g * q.2 ∉ K) →
          matrixCoeff π (linCombVec π v vComb) (linCombDual π ℓ lComb) g = 0)) ∧
    (∀ (F G V : Type) [Field F] [Group G] [AddCommGroup V] [Module F V]
        (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F),
      (∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0) →
      ℓ v ≠ 0 →
        (∀ g : G, g ∉ K → π.act g v ≠ v) ∧
        (∃ Φ : V → G → F,
          (∀ (g x : G) (u : V), Φ (π.act g u) x = Φ u (x * g)) ∧
          (∀ x : G, x ∉ K → Φ v x = 0) ∧
          Φ v 1 ≠ 0)) := by
  sorry

end OMA.S_mo_511397
