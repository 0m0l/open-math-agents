import Mathlib

/-!
# Exactness of the Amitsur complex for faithfully flat algebras

Source: https://mathoverflow.net/questions/391927 (question body, opening paragraph).
The question states that for a commutative ring `R` and a commutative faithfully flat
`R`-algebra `S`, the Amitsur complex `R → S → S ⊗_R S → S ⊗_R S ⊗_R S → ⋯` is exact
and determines a faithfully flat resolution of `R`, and that applying the multiplicative
group functor `G_m` gives the fppf Čech complex `S^{⊗ (bullet + 1), ×}`.

Conventions and definitions (mapped directly to Mathlib):
- `tensorPow R S n` defines the iterated tensor power recursively via `tensorPowAux`,
  so `tensorPow R S 0 = R` and `tensorPow R S (n + 1) = S ⊗[R] tensorPow R S n`
  definitionally, carrying canonical `CommRing` and `Algebra R` instances.
- `coface R S n i : tensorPow R S n →ₐ[R] tensorPow R S (n + 1)` (`i : Fin (n + 1)`)
  inserts `1 : S` at the `i`-th tensor slot (`coface n 0 = includeRight`,
  `coface (n + 1) (Fin.succ i) = Algebra.TensorProduct.map (AlgHom.id R S) (coface n i)`).
- `amitsurDiff R S n : tensorPow R S n →ₗ[R] tensorPow R S (n + 1)` is the alternating
  sum `∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • (coface R S n i).toLinearMap`.
  In degree `0` this is `r ↦ 1 ⊗ₜ r` (matching `R → S` under `S ⊗[R] R ≃ₐ[R] S`);
  in degree `1` it sends `s ⊗ₜ r ↦ 1 ⊗ₜ (s ⊗ₜ r) - s ⊗ₜ (1 ⊗ₜ r)` (`s ↦ 1 ⊗ s - s ⊗ 1`).
- `amitsurUnitsDiff R S n : (tensorPow R S n)ˣ →* (tensorPow R S (n + 1))ˣ` is the
  corresponding alternating product on unit groups (the Čech differential for `G_m`).

What is stated in `main`:
1. Both `amitsurDiff` and `amitsurUnitsDiff` are cochain complexes (`d ∘ d = 0` and
   `d (d u) = 1` in all degrees `n : ℕ`).
2. When `S` is a faithfully flat `R`-algebra (`Module.FaithfullyFlat R S`), every term
   `tensorPow R S n` is faithfully flat (hence flat) over `R`, `amitsurDiff R S 0` is
   injective, and `Function.Exact (amitsurDiff R S n) (amitsurDiff R S (n + 1))` holds
   for every `n : ℕ`.
3. Under `Module.FaithfullyFlat R S`, the degree-0 unit sequence
   `1 → Rˣ → (tensorPow R S 1)ˣ → (tensorPow R S 2)ˣ` is exact (`Units.map (coface 0 0)`
   is injective and its range equals `MonoidHom.ker (amitsurUnitsDiff R S 1)`).
4. For any `R`-algebra `S` admitting an `R`-algebra retraction `S →ₐ[R] R` (without
   assuming faithful flatness), `amitsurDiff R S 0` is injective and
   `Function.Exact (amitsurDiff R S n) (amitsurDiff R S (n + 1))` holds for every `n : ℕ`.

Not formalized here: the comparison spectral sequence between fppf Čech cohomology and
derived-functor fppf cohomology, or Grothendieck's comparison of étale and fppf
cohomology of smooth group schemes (the later questions in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_391927

universe u

open scoped TensorProduct BigOperators

/-- Bundled iterated tensor power data `(S^{⊗_R n}, CommRing, Algebra R)`. -/
noncomputable def tensorPowAux (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    ℕ → Σ (T : Type u) (_ : CommRing T), Algebra R T
  | 0 => ⟨R, inferInstance, inferInstance⟩
  | n + 1 =>
    let p := tensorPowAux R S n
    letI : CommRing p.1 := p.2.1
    letI : Algebra R p.1 := p.2.2
    ⟨S ⊗[R] p.1, inferInstance, inferInstance⟩

/-- The `n`-th iterated tensor power `S^{⊗_R n}` over `R`. -/
abbrev tensorPow (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) : Type u :=
  (tensorPowAux R S n).1

noncomputable instance instCommRingTensorPow
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    CommRing (tensorPow R S n) :=
  (tensorPowAux R S n).2.1

noncomputable instance instAlgebraTensorPow
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    Algebra R (tensorPow R S n) :=
  (tensorPowAux R S n).2.2

/-- The `i`-th cosimplicial coface `R`-algebra map `S^{⊗_R n} →ₐ[R] S^{⊗_R (n + 1)}`,
inserting `1 : S` in position `i`. -/
noncomputable def coface (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    ∀ (n : ℕ), Fin (n + 1) → tensorPow R S n →ₐ[R] tensorPow R S (n + 1)
  | 0, _ => Algebra.TensorProduct.includeRight
  | n + 1, i =>
    Fin.cases
      Algebra.TensorProduct.includeRight
      (fun j => Algebra.TensorProduct.map (AlgHom.id R S) (coface R S n j))
      i

/-- The `n`-th additive Amitsur differential `S^{⊗_R n} →ₗ[R] S^{⊗_R (n + 1)}`. -/
noncomputable def amitsurDiff (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    tensorPow R S n →ₗ[R] tensorPow R S (n + 1) :=
  ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • (coface R S n i).toLinearMap

/-- The `n`-th multiplicative (`G_m` Čech) Amitsur differential on unit groups. -/
noncomputable def amitsurUnitsDiff (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    (tensorPow R S n)ˣ →* (tensorPow R S (n + 1))ˣ :=
  { toFun := fun u =>
      ∏ i : Fin (n + 1), (Units.map (coface R S n i).toRingHom.toMonoidHom u) ^ ((-1 : ℤ) ^ (i : ℕ))
    map_one' := by
      simp
    map_mul' := fun a b => by
      simp only [map_mul, mul_zpow, Finset.prod_mul_distrib] }

theorem main :
    ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S],
      (∀ n : ℕ, (amitsurDiff R S (n + 1)).comp (amitsurDiff R S n) = 0) ∧
      (∀ (n : ℕ) (u : (tensorPow R S n)ˣ),
        amitsurUnitsDiff R S (n + 1) (amitsurUnitsDiff R S n u) = 1) ∧
      (Module.FaithfullyFlat R S →
        (∀ n : ℕ, Module.FaithfullyFlat R (tensorPow R S n)) ∧
        Function.Injective (amitsurDiff R S 0) ∧
        (∀ n : ℕ, Function.Exact (amitsurDiff R S n) (amitsurDiff R S (n + 1))) ∧
        Function.Injective (Units.map (coface R S 0 0).toRingHom.toMonoidHom) ∧
        (Units.map (coface R S 0 0).toRingHom.toMonoidHom).range =
          (amitsurUnitsDiff R S 1).ker) ∧
      (Nonempty (S →ₐ[R] R) →
        Function.Injective (amitsurDiff R S 0) ∧
        (∀ n : ℕ, Function.Exact (amitsurDiff R S n) (amitsurDiff R S (n + 1)))) := by
  sorry

end OMA.S_mo_391927
