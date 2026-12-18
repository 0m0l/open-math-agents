import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Cohomology groups on small fppf site and small etale site are not the same

Source: https://mathoverflow.net/questions/319429
-/

namespace OMA.S_mo_319429

open scoped TensorProduct

/-- Recursive construction of the `n`-th term `B^{⊗ n} ⊗[A] M` of the Amitsur complex
for an `A`-module `M` along an `A`-algebra `B`, together with its `A`-module structure. -/
noncomputable def amitsurMod (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    ℕ → Σ (T : Type 0), Σ (_ : AddCommGroup T), Module A T
  | 0 => ⟨M, inferInstance, inferInstance⟩
  | n + 1 =>
    let ⟨T, _, _⟩ := amitsurMod A B M n
    ⟨B ⊗[A] T, inferInstance, inferInstance⟩

/-- Underlying type `B^{⊗ n} ⊗[A] M` of the `n`-th Amitsur cochain group. -/
abbrev amitsurObj (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (n : ℕ) : Type 0 :=
  (amitsurMod A B M n).1

/-- Additive group structure on the `n`-th Amitsur cochain group `B^{⊗ n} ⊗[A] M`. -/
noncomputable instance amitsurAddCommGroup (A B M : Type 0) [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] (n : ℕ) :
    AddCommGroup (amitsurObj A B M n) :=
  (amitsurMod A B M n).2.1

/-- `A`-module structure on the `n`-th Amitsur cochain group `B^{⊗ n} ⊗[A] M`. -/
noncomputable instance amitsurModule (A B M : Type 0) [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] (n : ℕ) :
    Module A (amitsurObj A B M n) :=
  (amitsurMod A B M n).2.2

/-- The `n`-th Amitsur coboundary `d^n : B^{⊗ n} ⊗[A] M →ₗ[A] B^{⊗ (n + 1)} ⊗[A] M`,
defined recursively by `d^0(m) = 1 ⊗ m` and `d^{n+1}(b ⊗ w) = 1 ⊗ (b ⊗ w) - b ⊗ d^n(w)`. -/
noncomputable def amitsurDiff (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    ∀ n : ℕ, amitsurObj A B M n →ₗ[A] amitsurObj A B M (n + 1)
  | 0 => TensorProduct.mk A B M 1
  | n + 1 =>
    let f : amitsurObj A B M (n + 1) →ₗ[A] amitsurObj A B M (n + 2) :=
      TensorProduct.mk A B (amitsurObj A B M (n + 1)) 1
    let g : amitsurObj A B M (n + 1) →ₗ[A] amitsurObj A B M (n + 2) :=
      LinearMap.lTensor B (amitsurDiff A B M n)
    f - g

/-- Faithfully flat descent and comparison of fppf and etale cohomology for quasi-coherent
sheaves (no counterexample exists):
1. For every faithfully flat ring extension `A → B` and every `A`-module `M`, the infinite
   Amitsur complex `0 → M → B ⊗[A] M → B ⊗[A] B ⊗[A] M → ...` is exact in every degree `n : ℕ`.
2. Consequently, `H^0(A → B, M̃) ≃ₗ[A] M` and `ker(d^{n+2}) = range(d^{n+1})` for all `n : ℕ`
   (vanishing of all higher Čech/Amitsur cohomology `H^{n+1}(A → B, M̃) = 0`).
3. In particular, for any two faithfully flat covers `A → B₁` and `A → B₂` (such as an etale
   cover and an fppf cover of `Spec A`), the cohomology groups of `M̃` with respect to `B₁` and
   `B₂` are isomorphic as `A`-modules in every degree `n : ℕ`. -/
theorem main :
    (∀ (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
      [AddCommGroup M] [Module A M],
      Function.Injective (amitsurDiff A B M 0) ∧
      ∀ n : ℕ, Function.Exact (amitsurDiff A B M n) (amitsurDiff A B M (n + 1))) ∧
    (∀ (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
      [AddCommGroup M] [Module A M],
      Nonempty (LinearMap.ker (amitsurDiff A B M 1) ≃ₗ[A] M) ∧
      ∀ n : ℕ, LinearMap.ker (amitsurDiff A B M (n + 2)) =
        LinearMap.range (amitsurDiff A B M (n + 1))) ∧
    (∀ (A B₁ B₂ M : Type 0) [CommRing A] [CommRing B₁] [CommRing B₂]
      [Algebra A B₁] [Algebra A B₂] [Module.FaithfullyFlat A B₁] [Module.FaithfullyFlat A B₂]
      [AddCommGroup M] [Module A M],
      Nonempty (LinearMap.ker (amitsurDiff A B₁ M 1) ≃ₗ[A]
        LinearMap.ker (amitsurDiff A B₂ M 1)) ∧
      ∀ n : ℕ,
        Nonempty
          ((LinearMap.ker (amitsurDiff A B₁ M (n + 2)) ⧸
              (LinearMap.range (amitsurDiff A B₁ M (n + 1))).comap
                (LinearMap.ker (amitsurDiff A B₁ M (n + 2))).subtype) ≃ₗ[A]
           (LinearMap.ker (amitsurDiff A B₂ M (n + 2)) ⧸
              (LinearMap.range (amitsurDiff A B₂ M (n + 1))).comap
                (LinearMap.ker (amitsurDiff A B₂ M (n + 2))).subtype))) := by
  sorry

end OMA.S_mo_319429
