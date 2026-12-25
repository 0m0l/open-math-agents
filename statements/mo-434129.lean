import Mathlib

/-!
# Derived Completeness and Classical Adic Completeness (MO 434129)

Source: https://mathoverflow.net/q/434129
Claim location: Question body and comment [1] (comparing derived `I`-complete modules/complexes
with classically `I`-adically complete modules, and the strict containment between them).

For any commutative ring `R` and element `f : R`, define the shift-difference operator
`δ_M : (ℕ → M) →ₗ[R] (ℕ → M)` by `(δ_M x) n = x n - f • x (n + 1)` on any `R`-module `M`.
An `R`-module `M` is derived `f`-complete iff `δ_M` is bijective (equivalently
`Ext⁰_R(R[f⁻¹], M) = 0` and `Ext¹_R(R[f⁻¹], M) = 0` via the canonical free resolution of
`R[f⁻¹]`). This formalizes:
1. **Free resolution of `R[f⁻¹]`:** For every `R` and `f : R`, the sequence
   `0 → (ℕ →₀ R) → (ℕ →₀ R) → Localization.Away f → 0`, where `d(e_n) = e_n - f • e_{n+1}`
   and `ε(e_n) = 1 / f^n`, is exact.
2. **`Hom` / `lim¹` equivalence:** `Function.Injective δ_M` iff every `R`-linear map
   `Localization.Away f →ₗ[R] M` is zero; `Function.Bijective δ_M` characterizes derived
   `f`-completeness.
3. **Classically `f`-adically complete implies derived `f`-complete:** For every `R`-module
   `M` with `IsAdicComplete (Ideal.span {f}) M`, `Function.Bijective δ_M`.
4. **Closure properties (weak Serre subcategory + products):**
   - For any exact sequence `0 → M₁ → M₂ → M₃ → 0` (i.e. `i` injective, `p` surjective,
     `range i = ker p`), derived `f`-completeness satisfies the 2-out-of-3 property.
   - For any `R`-linear map `g : M →ₗ[R] N` between derived `f`-complete modules, both
     `LinearMap.ker g` and `N ⧸ LinearMap.range g` are derived `f`-complete.
   - Any indexed product `∀ i, M i` of derived `f`-complete modules is derived `f`-complete.
5. **Strict hierarchy over `ℤ` at `f = 2`:**
   - `ℚ` is not derived `2`-complete (witnessed by `n ↦ (2⁻¹ : ℚ) ^ n ∈ ker δ_ℚ`).
   - There exists a `ℤ`-module `M` (the Stacks Project Tag 091R quotient of `c₀(ℕ, ℤ₂)` by
     the image of `e_{n+1} ↦ e₀ - 2^(n+1) • e_{n+1}`) that is derived `2`-complete yet NOT
     `2`-adically Hausdorff (hence `¬ IsAdicComplete (Ideal.span {(2 : ℤ)}) M`).

Note: This formalizes the derived `f`-completeness theory in the abelian category of
`R`-modules together with the exact strictness witnesses; it does not construct the condensed
category of solid `ℤ[T]`-modules or derived tensor products of connective solid complexes.

Credit: @yhay81
-/

universe v u

namespace OMA.S_mo_434129

theorem main : (∀ (R : Type u) [CommRing R] (f : R), ∃ (d : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R)) (ε : (ℕ →₀ R) →ₗ[R] Localization.Away f), (∀ n : ℕ, d (Finsupp.single n 1) = Finsupp.single n 1 - f • Finsupp.single (n + 1) 1) ∧ (∀ n : ℕ, ε (Finsupp.single n 1) = (Localization.mk 1 (⟨f ^ n, n, rfl⟩ : Submonoid.powers f))) ∧ Function.Injective d ∧ Function.Surjective ε ∧ LinearMap.range d = LinearMap.ker ε) ∧ (∀ (R : Type u) [CommRing R] (f : R) (M : Type v) [AddCommGroup M] [Module R M], let δM : (ℕ → M) →ₗ[R] (ℕ → M) := { toFun := fun x n => x n - f • x (n + 1), map_add' := fun x y => by funext n; simp [smul_add]; abel, map_smul' := fun r x => by funext n; simp [smul_sub, smul_comm r f] }; (Function.Injective δM ↔ Subsingleton (Localization.Away f →ₗ[R] M)) ∧ (IsAdicComplete (Ideal.span {f}) M → Function.Bijective δM)) ∧ (∀ (R : Type u) [CommRing R] (f : R), (∀ {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] (i : M₁ →ₗ[R] M₂) (p : M₂ →ₗ[R] M₃), Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p → let isDC := fun (N : Type v) [AddCommGroup N] [Module R N] => Function.Bijective (fun x : ℕ → N => fun n => x n - f • x (n + 1)); (isDC M₁ ∧ isDC M₃ → isDC M₂) ∧ (isDC M₁ ∧ isDC M₂ → isDC M₃) ∧ (isDC M₂ ∧ isDC M₃ → isDC M₁)) ∧ (∀ {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M →ₗ[R] N), let isDC := fun (K : Type v) [AddCommGroup K] [Module R K] => Function.Bijective (fun x : ℕ → K => fun n => x n - f • x (n + 1)); isDC M → isDC N → isDC (LinearMap.ker g) ∧ isDC (N ⧸ LinearMap.range g)) ∧ (∀ {ι : Type v} (M : ι → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)], (∀ i, Function.Bijective (fun x : ℕ → M i => fun n => x n - f • x (n + 1))) → Function.Bijective (fun x : ℕ → ∀ i, M i => fun n i => x n i - f • x (n + 1) i))) ∧ ¬ Function.Bijective (fun x : ℕ → ℚ => fun n => x n - (2 : ℤ) • x (n + 1)) ∧ (∃ (M : Type) (_ : AddCommGroup M), Function.Bijective (fun x : ℕ → M => fun n => x n - (2 : ℤ) • x (n + 1)) ∧ ¬ IsAdicComplete (Ideal.span {(2 : ℤ)}) M) := by sorry

end OMA.S_mo_434129
