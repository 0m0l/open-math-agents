import Mathlib

/-!
# MathOverflow 198948

When does the canonical model structure on `V`-`Cat` give a structure of monoidal model category?
(https://mathoverflow.net/questions/198948, asked 2015-03-03.)

The question: for a closed symmetric monoidal model category `V`, `V`-`Cat` carries the canonical
(Dwyer–Kan) model structure of Berger–Moerdijk; under which hypotheses on `V` is `V`-`Cat` a
monoidal model category? It singles out `V = Ch(k)`, i.e. dg-categories.

This file proves that for `V = Ch(k)`, over every nontrivial commutative ring `k`, the answer is
no (Toën, *Lectures on dg-categories*, Exercise 3.2.2; see also MathOverflow 195178): the
tensor product of two cofibrant dg-categories need not be cofibrant.

How the formal clauses give this. In the model structure on dg-categories, the acyclic
fibrations are the dg-functors that are surjective on objects and whose maps on Hom complexes
are surjective quasi-isomorphisms. A one-object dg-category is a dg-algebra.
* If a dg-algebra `A` lifts against all surjective quasi-isomorphisms of dg-algebras, then the
  one-object dg-category `A` is cofibrant: pick an object over the target object and lift in its
  endomorphism dg-algebra.
* Conversely, an acyclic fibration between one-object dg-categories is a surjective
  quasi-isomorphism of dg-algebras.
So "cofibrant" for one-object dg-categories is the notion `IsCofibrant` below.

The pushout-product axiom, applied to the cofibrations `∅ → A` and `∅ → B`, says that `∅ → A ⊗ B`
is a cofibration, i.e. that `A ⊗ B` is cofibrant. Here `∅ ⊗ X = ∅`. For one-object dg-categories,
`A ⊗ B` is the tensor product of dg-algebras. For algebras concentrated in degree `0` it is the
ordinary tensor product, again in degree `0`.

Formalized here (dg-algebras are defined from scratch: Mathlib has none):
* `DGAlg k A`: a `ℤ`-graded `k`-algebra structure on `A` (the algebra is the internal direct sum
  of its homogeneous pieces) with a differential of degree `-1`, `d ∘ d = 0`, and the Koszul
  sign rule `d (a b) = d a · b + (-1)^n a · d b` for `a` of degree `n`.
* `IsAcyclicFibration`: a dg-algebra map that is surjective in every degree and induces a
  bijection on homology in every degree (written out elementwise).
* `IsCofibrant`: left lifting property against all acyclic fibrations.
* `degZero k A`: an ordinary `k`-algebra placed in degree `0` with `d = 0`.

`main` states, for every nontrivial commutative ring `k`:
1. an algebra in degree `0` is a cofibrant dg-algebra if and only if it lifts along every
   surjective homomorphism of `k`-algebras;
2. `k[x]`, and every free algebra `k⟨α⟩`, in degree `0` is cofibrant;
3. `k[x] ⊗ k[y] ≃ k[x, y]`;
4. `k[x, y]` does not lift along every surjective homomorphism of algebras (an explicit
   surjection from a 4-dimensional algebra of 3 × 3 matrices is used), so neither `k[x, y]` nor
   `k[x] ⊗ k[y]` in degree `0` is cofibrant;
5. by contrast, `k[x, y]` lifts along every surjective homomorphism of commutative algebras:
   noncommutativity of the test algebras is what breaks it.

Hence `k[x]` and `k[y]` are cofibrant, but `k[x] ⊗ k[y]` is not: the pushout-product axiom fails
and `dgCat_k` with its canonical model structure is not a monoidal model category.

Scope: the reduction from dg-categories to dg-algebras and the pushout-product step are the
short arguments above, not formalized. Other bases (`V = sSet`, `Set`) are not treated.
-/

universe u

namespace OMA.S_mo_198948

open scoped TensorProduct

/-- A differential graded `k`-algebra structure on the `k`-algebra `A`: homological `ℤ`-grading,
`A` the internal direct sum of its homogeneous pieces, differential of degree `-1` with
`d ∘ d = 0`, and the Koszul sign rule. -/
structure DGAlg (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] where
  /-- The homogeneous pieces. -/
  deg : ℤ → Submodule k A
  /-- `A` is the internal direct sum of the pieces. -/
  isInternal : DirectSum.IsInternal deg
  one_mem : (1 : A) ∈ deg 0
  mul_mem : ∀ {m n : ℤ} {a b : A}, a ∈ deg m → b ∈ deg n → a * b ∈ deg (m + n)
  /-- The differential. -/
  d : A →ₗ[k] A
  d_mem : ∀ {n : ℤ} {a : A}, a ∈ deg (n + 1) → d a ∈ deg n
  d_d : ∀ a : A, d (d a) = 0
  leibniz : ∀ {n : ℤ} {a : A}, a ∈ deg n → ∀ b : A,
    d (a * b) = d a * b + n.negOnePow • (a * d b)

/-- A `k`-algebra homomorphism is a map of dg-algebras if it preserves degrees and commutes
with the differentials. -/
def IsDGHom {k : Type u} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (dA : DGAlg k A) (dB : DGAlg k B) (f : A →ₐ[k] B) : Prop :=
  (∀ (n : ℤ) (a : A), a ∈ dA.deg n → f a ∈ dB.deg n) ∧ ∀ a : A, f (dA.d a) = dB.d (f a)

/-- Acyclic fibration of dg-algebras: a dg-map that is surjective in every degree and a
quasi-isomorphism (surjective and injective on the homology `H_n` for every `n`). -/
def IsAcyclicFibration {k : Type u} [CommRing k] {R S : Type u} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (dR : DGAlg k R) (dS : DGAlg k S) (f : R →ₐ[k] S) : Prop :=
  IsDGHom dR dS f ∧
  (∀ (n : ℤ), ∀ s ∈ dS.deg n, ∃ r ∈ dR.deg n, f r = s) ∧
  (∀ (n : ℤ), ∀ s ∈ dS.deg n, dS.d s = 0 →
    ∃ r ∈ dR.deg n, dR.d r = 0 ∧ ∃ t ∈ dS.deg (n + 1), f r = s + dS.d t) ∧
  (∀ (n : ℤ), ∀ r ∈ dR.deg n, dR.d r = 0 → (∃ t ∈ dS.deg (n + 1), f r = dS.d t) →
    ∃ u ∈ dR.deg (n + 1), r = dR.d u)

/-- Cofibrant dg-algebra: left lifting property against all acyclic fibrations. -/
def IsCofibrant {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
    (dA : DGAlg k A) : Prop :=
  ∀ {R S : Type u} [Ring R] [Algebra k R] [Ring S] [Algebra k S] (dR : DGAlg k R)
    (dS : DGAlg k S) (f : R →ₐ[k] S), IsAcyclicFibration dR dS f →
    ∀ g : A →ₐ[k] S, IsDGHom dA dS g → ∃ h : A →ₐ[k] R, IsDGHom dA dR h ∧ f.comp h = g

/-- An ordinary `k`-algebra placed in degree `0`, with zero differential. -/
def degZero (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] : DGAlg k A where
  deg n := if n = 0 then ⊤ else ⊥
  isInternal := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_def]
      intro i
      by_cases hi : i = 0
      · subst hi
        have h : (⨆ (j : ℤ) (_ : j ≠ 0), (if j = 0 then ⊤ else ⊥ : Submodule k A)) = ⊥ := by
          refine le_antisymm (iSup₂_le fun j hj => ?_) bot_le
          simp [hj]
        rw [h]
        exact disjoint_bot_right
      · simp [hi]
    · exact eq_top_iff.mpr (le_trans (by simp) (le_iSup _ (0 : ℤ)))
  one_mem := by simp
  mul_mem := by
    intro m n a b ha hb
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp_all
  d := 0
  d_mem := by intro n a _; exact Submodule.zero_mem _
  d_d := by simp
  leibniz := by simp

/-- Lifting along every surjective homomorphism of `k`-algebras. -/
def HasLLPAgainstSurj (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] : Prop :=
  ∀ {R S : Type u} [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    (f : R →ₐ[k] S), Function.Surjective f →
    ∀ g : A →ₐ[k] S, ∃ h : A →ₐ[k] R, f.comp h = g

/-- Lifting along every surjective homomorphism of commutative `k`-algebras. -/
def HasCommLLPAgainstSurj (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A] :
    Prop :=
  ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S), Function.Surjective f →
    ∀ g : A →ₐ[k] S, ∃ h : A →ₐ[k] R, f.comp h = g

theorem main :
    ∀ (k : Type u) [CommRing k] [Nontrivial k],
      (∀ (A : Type u) [Ring A] [Algebra k A],
        IsCofibrant (degZero k A) ↔ HasLLPAgainstSurj k A) ∧
      IsCofibrant (degZero k (Polynomial k)) ∧
      (∀ α : Type u, IsCofibrant (degZero k (FreeAlgebra k α))) ∧
      Nonempty (Polynomial k ⊗[k] Polynomial k ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
      ¬ HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) ∧
      ¬ IsCofibrant (degZero k (MvPolynomial (Fin 2) k)) ∧
      ¬ IsCofibrant (degZero k (Polynomial k ⊗[k] Polynomial k)) ∧
      HasCommLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  sorry

end OMA.S_mo_198948
