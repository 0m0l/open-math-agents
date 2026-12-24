import Mathlib

/-!
# Fujita Invariant, Monotonicity of `b(F, X, L)`, and Minimal Supported Faces

Source: https://arxiv.org/abs/1805.10580
Brian Lehmann, Akash Kumar Sengupta, and Sho Tanimoto, *Geometric consistency of Manin's Conjecture*
(`balancedVI.tex`), Section 3 (`a`-invariant, `lemm: genfinite`, `b`-invariant proposition,
and `lemm:alternativedescription`).

What is stated:
1. (Fujita invariant `a(X, L)` and Lemma `lemm: genfinite`.) Given a real topological vector
   space `V`, a closed convex cone `C : Set V`, `K : V`, and `L ∈ C` admitting a supporting
   functional `φ : V →ₗ[ℝ] ℝ` with `∀ x ∈ C, 0 ≤ φ x` and `0 < φ L` such that
   `∃ t > 0, K + t • L ∈ C`, define `fujita K L C := sInf {t : ℝ | K + t • L ∈ C}`.
   Then the infimum is attained (`K + fujita K L C • L ∈ C` and `∀ t < fujita K L C, K + t • L ∉ C`),
   and `K ∉ C → 0 < fujita K L C`. Moreover, for any linear map `f : V →ₗ[ℝ] W` sending `C`
   into a closed convex cone `C_W ⊆ W`, any `R ∈ C_W`, and any `ψ : W →ₗ[ℝ] ℝ` nonneg on `C_W`
   with `0 < ψ (f L)`, we have `fujita (f K + R) (f L) C_W ≤ fujita K L C` (Lemma `lemm: genfinite`,
   where `K_Y = f^* K_X + R` with effective ramification `R ≥ 0`).
2. (Monotonicity of `b(F, X, L)` under field extensions, Section 3.2 proposition.) For a
   finite-dimensional real vector space `U` (representing `N_1(X̄)`), a group `G` acting linearly
   on `U` (representing `Gal(F̄/F)`), a subgroup `H : Subgroup G` (representing `Gal(F̄/F')`),
   and a linear functional `ℓ : U →ₗ[ℝ] ℝ` (representing `K_X + a(X, L) L`),
   `Module.finrank ℝ (fixedSub G U ⊓ LinearMap.ker ℓ) ≤ Module.finrank ℝ (fixedSub H U ⊓ LinearMap.ker ℓ)`.
3. (Minimal supported face, Lemma `lemm:alternativedescription` (1).) Let `C : Set V` be a
   convex cone in a real topological vector space `V` globally contained in the nonnegative
   half-spaces of finitely many linear functionals `φ : Fin r → (V →ₗ[ℝ] ℝ)` and locally cut
   out by them on a neighborhood `U ∈ nhds x` of a point `x ∈ C` (so `y ∈ U → (y ∈ C ↔ ∀ i, 0 ≤ φ i y)`).
   Let `I := {i : Fin r | φ i x = 0}` and `Φ := ∑ i ∈ I, φ i`. Then
   `F := {y ∈ C | Φ y = 0}` is a supported face of `C` containing `x`, coincides with
   `{y ∈ C | ∀ i ∈ I, φ i y = 0}`, and is contained in every face `G` of `C` containing `x`
   (i.e. `F` is the unique minimal face of `C` containing `x`).

Not stated:
- Smooth projective varieties, Néron-Severi spaces, pseudo-effective and nef cones,
  ramification divisors, Galois actions on `N_1(X̄)`, the Cone Theorem (`lemm:conetheorem`),
  BCHM effectiveness, part (2) of `lemm:alternativedescription`, and the main finiteness /
  thinness theorems of Manin's Conjecture.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1805_10580

def IsConvexCone {V : Type} [AddCommGroup V] [Module ℝ V] (C : Set V) : Prop :=
  (0 : V) ∈ C ∧
  (∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) ∧
  (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)

def IsFace {V : Type} [AddCommGroup V] [Module ℝ V] (C F : Set V) : Prop :=
  F ⊆ C ∧
  IsConvexCone F ∧
  (∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 < t → t < 1 → t • x + (1 - t) • y ∈ F → x ∈ F ∧ y ∈ F)

noncomputable def fujita {V : Type} [AddCommGroup V] [Module ℝ V]
    (K L : V) (C : Set V) : ℝ :=
  sInf {t : ℝ | K + t • L ∈ C}

def fixedSub (G : Type) {U : Type} [Group G] [AddCommGroup U] [Module ℝ U]
    [DistribMulAction G U] [SMulCommClass G ℝ U] : Submodule ℝ U where
  carrier := {u | ∀ g : G, g • u = u}
  add_mem' := fun hu hv g => by simp [smul_add, hu g, hv g]
  zero_mem' := fun g => smul_zero g
  smul_mem' := fun c u hu g => by rw [smul_comm, hu g]

def MainClaim : Prop :=
  (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousSMul ℝ V] (C : Set V) (K L : V) (φ : V →ₗ[ℝ] ℝ),
    IsConvexCone C → IsClosed C → L ∈ C →
    (∀ x ∈ C, 0 ≤ φ x) → 0 < φ L →
    (∃ t : ℝ, K + t • L ∈ C) →
    K + fujita K L C • L ∈ C ∧
    (∀ t : ℝ, t < fujita K L C → K + t • L ∉ C) ∧
    (K ∉ C → 0 < fujita K L C) ∧
    (∀ (W : Type) [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
      [ContinuousSMul ℝ W] (C_W : Set W) (f : V →ₗ[ℝ] W) (R : W) (ψ : W →ₗ[ℝ] ℝ),
      IsConvexCone C_W → IsClosed C_W →
      (∀ x ∈ C, f x ∈ C_W) → R ∈ C_W →
      (∀ y ∈ C_W, 0 ≤ ψ y) → 0 < ψ (f L) →
      fujita (f K + R) (f L) C_W ≤ fujita K L C)) ∧
  (∀ (G U : Type) [Group G] [AddCommGroup U] [Module ℝ U] [Module.Finite ℝ U]
    [DistribMulAction G U] [SMulCommClass G ℝ U]
    (H : Subgroup G) (ℓ : U →ₗ[ℝ] ℝ),
    Module.finrank ℝ ↥((fixedSub G (U := U) : Submodule ℝ U) ⊓ LinearMap.ker ℓ) ≤
    Module.finrank ℝ ↥((fixedSub H (U := U) : Submodule ℝ U) ⊓ LinearMap.ker ℓ)) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousSMul ℝ V] (r : ℕ) (C : Set V) (φ : Fin r → (V →ₗ[ℝ] ℝ))
    (x : V) (U : Set V),
    IsConvexCone C → x ∈ C →
    (∀ y ∈ C, ∀ i : Fin r, 0 ≤ φ i y) →
    U ∈ nhds x →
    (∀ y ∈ U, y ∈ C ↔ ∀ i : Fin r, 0 ≤ φ i y) →
    let I : Finset (Fin r) := Finset.univ.filter (fun i => φ i x = 0)
    let Φ : V →ₗ[ℝ] ℝ := ∑ i ∈ I, φ i
    let F : Set V := {y ∈ C | Φ y = 0}
    x ∈ F ∧
    F = {y ∈ C | ∀ i ∈ I, φ i y = 0} ∧
    (∀ y ∈ C, 0 ≤ Φ y) ∧
    IsFace C F ∧
    (∀ G : Set V, IsFace C G → x ∈ G → F ⊆ G))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_1805_10580
