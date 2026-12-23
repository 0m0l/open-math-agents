import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_459436

/-- First differential `α : V⁻¹ → V⁰ × W⁻¹`, `v ↦ (dX v, f⁻¹ v)` of the
mapping fiber (relative tangent complex `T_x(X/Y)`) of a morphism of 2-term
tangent complexes `f : [V⁻¹ → V⁰] → [W⁻¹ → W⁰]`. -/
def fiberMap1 {R V1 V0 W1 : Type*} [Ring R]
    [AddCommGroup V1] [Module R V1]
    [AddCommGroup V0] [Module R V0]
    [AddCommGroup W1] [Module R W1]
    (dX : V1 →ₗ[R] V0) (f1 : V1 →ₗ[R] W1) : V1 →ₗ[R] V0 × W1 where
  toFun v := (dX v, f1 v)
  map_add' v₁ v₂ := Prod.ext (dX.map_add v₁ v₂) (f1.map_add v₁ v₂)
  map_smul' r v := Prod.ext (dX.map_smul r v) (f1.map_smul r v)

/-- Second differential `β : V⁰ × W⁻¹ → W⁰`, `(u, w) ↦ f⁰ u - dY w` of the
mapping fiber (relative tangent complex `T_x(X/Y)`). -/
def fiberMap0 {R V0 W1 W0 : Type*} [Ring R]
    [AddCommGroup V0] [Module R V0]
    [AddCommGroup W1] [Module R W1]
    [AddCommGroup W0] [Module R W0]
    (dY : W1 →ₗ[R] W0) (f0 : V0 →ₗ[R] W0) : V0 × W1 →ₗ[R] W0 where
  toFun p := f0 p.1 - dY p.2
  map_add' p₁ p₂ := by
    change f0 (p₁.1 + p₂.1) - dY (p₁.2 + p₂.2) = (f0 p₁.1 - dY p₁.2) + (f0 p₂.1 - dY p₂.2)
    rw [f0.map_add, dY.map_add, sub_add_sub_comm]
  map_smul' r p := by
    change f0 (r • p.1) - dY (r • p.2) = r • (f0 p.1 - dY p.2)
    rw [f0.map_smul, dY.map_smul, smul_sub]

/-- Induced map `H⁻¹(f) : ker(dX) → ker(dY)` on degree-`-1` tangent cohomology
(infinitesimal automorphisms). -/
def hNeg1Map {R V1 V0 W1 W0 : Type*} [Ring R]
    [AddCommGroup V1] [Module R V1]
    [AddCommGroup V0] [Module R V0]
    [AddCommGroup W1] [Module R W1]
    [AddCommGroup W0] [Module R W0]
    (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0)
    (f1 : V1 →ₗ[R] W1) (f0 : V0 →ₗ[R] W0)
    (hcomm : f0.comp dX = dY.comp f1) :
    LinearMap.ker dX →ₗ[R] LinearMap.ker dY where
  toFun v :=
    ⟨f1 v.1, by
      change dY (f1 v.1) = 0
      have h := LinearMap.congr_fun hcomm v.1
      change f0 (dX v.1) = dY (f1 v.1) at h
      rw [← h, v.2, f0.map_zero]⟩
  map_add' v₁ v₂ := Subtype.ext (f1.map_add v₁.1 v₂.1)
  map_smul' r v := Subtype.ext (f1.map_smul r v.1)

/-- Induced map `H⁰(f) : V⁰ / range(dX) → W⁰ / range(dY)` on degree-`0`
tangent cohomology (infinitesimal deformations). -/
def hZeroMap {R V1 V0 W1 W0 : Type*} [Ring R]
    [AddCommGroup V1] [Module R V1]
    [AddCommGroup V0] [Module R V0]
    [AddCommGroup W1] [Module R W1]
    [AddCommGroup W0] [Module R W0]
    (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0)
    (f1 : V1 →ₗ[R] W1) (f0 : V0 →ₗ[R] W0)
    (hcomm : f0.comp dX = dY.comp f1) :
    (V0 ⧸ LinearMap.range dX) →ₗ[R] (W0 ⧸ LinearMap.range dY) :=
  Submodule.mapQ (LinearMap.range dX) (LinearMap.range dY) f0 <| by
    rintro _ ⟨v, rfl⟩
    refine ⟨f1 v, ?_⟩
    have h := LinearMap.congr_fun hcomm v
    exact h.symm

/--
Infinitesimal criteria for unramified morphisms of Artin stacks (`mo-459436`):

For a morphism of 2-term tangent complexes `f = (f⁻¹, f⁰) : [V⁻¹ → V⁰] → [W⁻¹ → W⁰]`
with relative tangent complex (mapping fiber)
`T_x(X/Y) = [V⁻¹ --α--> V⁰ × W⁻¹ --β--> W⁰]`:

1. **Exact cohomological criteria**:
   - `β ∘ α = 0`,
   - `H⁻¹(T_x(X/Y)) = 0` iff `H⁻¹(f)` is injective,
   - `H⁰(T_x(X/Y)) = 0` iff `H⁻¹(f)` is surjective and `H⁰(f)` is injective,
   - **Unramifiedness** (`H⁻¹(T_x(X/Y)) = 0 ∧ H⁰(T_x(X/Y)) = 0`) holds iff
     `H⁻¹(f)` is **bijective** (an isomorphism) and `H⁰(f)` is **injective**
     (confirming that the Behrend condition on `Bun_P → Bun_G` is both
     sufficient and necessary, not stronger than necessary),
   - **Étaleness / quasi-isomorphism** (`H⁻¹ = H⁰ = H¹ = 0`) holds iff both
     `H⁻¹(f)` and `H⁰(f)` are bijective.
2. **Necessity of surjectivity on `H⁻¹` (model `Spec k → BG_m`)**:
   Over any nontrivial ring `R`, `H⁻¹(f)` injective and `H⁰(f)` injective
   do not imply `H⁰(T_x(X/Y)) = 0`.
3. **Necessity of injectivity on `H⁻¹` (model `BG_m → Spec k`)**:
   Over any nontrivial ring `R`, `H⁻¹(f)` surjective and `H⁰(f)` injective
   do not imply `H⁻¹(T_x(X/Y)) = 0`.
4. **Necessity of injectivity on `H⁰` (model `A¹ → Spec k`)**:
   Over any nontrivial ring `R`, `H⁻¹(f)` bijective does not imply
   `H⁰(T_x(X/Y)) = 0`.
-/
theorem main :
    (∀ {R V1 V0 W1 W0 : Type*} [Ring R]
        [AddCommGroup V1] [Module R V1]
        [AddCommGroup V0] [Module R V0]
        [AddCommGroup W1] [Module R W1]
        [AddCommGroup W0] [Module R W0]
        (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0)
        (f1 : V1 →ₗ[R] W1) (f0 : V0 →ₗ[R] W0)
        (hcomm : f0.comp dX = dY.comp f1),
        (fiberMap0 dY f0).comp (fiberMap1 dX f1) = 0 ∧
        (LinearMap.ker (fiberMap1 dX f1) = ⊥ ↔
          Function.Injective (hNeg1Map dX dY f1 f0 hcomm)) ∧
        (LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1) ↔
          (Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) ∧
            Function.Injective (hZeroMap dX dY f1 f0 hcomm))) ∧
        ((LinearMap.ker (fiberMap1 dX f1) = ⊥ ∧
            LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1)) ↔
          (Function.Bijective (hNeg1Map dX dY f1 f0 hcomm) ∧
            Function.Injective (hZeroMap dX dY f1 f0 hcomm))) ∧
        ((LinearMap.ker (fiberMap1 dX f1) = ⊥ ∧
            LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1) ∧
            LinearMap.range (fiberMap0 dY f0) = ⊤) ↔
          (Function.Bijective (hNeg1Map dX dY f1 f0 hcomm) ∧
            Function.Bijective (hZeroMap dX dY f1 f0 hcomm)))) ∧
    (∀ (R : Type*) [Ring R] [Nontrivial R],
      let dX : PUnit →ₗ[R] PUnit := 0
      let dY : R →ₗ[R] PUnit := 0
      let f1 : PUnit →ₗ[R] R := 0
      let f0 : PUnit →ₗ[R] PUnit := 0
      let hcomm : f0.comp dX = dY.comp f1 := rfl
      Function.Injective (hNeg1Map dX dY f1 f0 hcomm) ∧
        Function.Injective (hZeroMap dX dY f1 f0 hcomm) ∧
        ¬ Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) ∧
        LinearMap.ker (fiberMap0 dY f0) ≠ LinearMap.range (fiberMap1 dX f1)) ∧
    (∀ (R : Type*) [Ring R] [Nontrivial R],
      let dX : R →ₗ[R] PUnit := 0
      let dY : PUnit →ₗ[R] PUnit := 0
      let f1 : R →ₗ[R] PUnit := 0
      let f0 : PUnit →ₗ[R] PUnit := 0
      let hcomm : f0.comp dX = dY.comp f1 := rfl
      Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) ∧
        Function.Injective (hZeroMap dX dY f1 f0 hcomm) ∧
        ¬ Function.Injective (hNeg1Map dX dY f1 f0 hcomm) ∧
        LinearMap.ker (fiberMap1 dX f1) ≠ ⊥) ∧
    (∀ (R : Type*) [Ring R] [Nontrivial R],
      let dX : PUnit →ₗ[R] R := 0
      let dY : PUnit →ₗ[R] PUnit := 0
      let f1 : PUnit →ₗ[R] PUnit := 0
      let f0 : R →ₗ[R] PUnit := 0
      let hcomm : f0.comp dX = dY.comp f1 := rfl
      Function.Bijective (hNeg1Map dX dY f1 f0 hcomm) ∧
        ¬ Function.Injective (hZeroMap dX dY f1 f0 hcomm) ∧
        LinearMap.ker (fiberMap0 dY f0) ≠ LinearMap.range (fiberMap1 dX f1)) := by
  sorry

end OMA.S_mo_459436
