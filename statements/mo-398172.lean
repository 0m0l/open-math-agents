import Mathlib

/-!
# Eichler Orders in Split Quaternion Algebras: Local vs. Global Conjugacy (`mo-398172`)

Formalization of the conjugacy theory for level-`N` Eichler orders in split quaternion algebras
`M₂(K)` over the fraction field `K` of a Dedekind domain `R` (covering rings of integers `𝒪_K`
of number fields, including the `[K : ℚ] = 1` base case `K = ℚ`, `D = M₂(ℚ)`).

We establish:
1. **Order and lattice-intersection structure**: For any Dedekind domain `R` with fraction field `K`,
   any nonzero fractional ideal `I`, and any nonzero `N ∈ R`, the level-`N` Eichler order
   `eichlerOrderSet N I = { (a, b; c, d) | a, d ∈ R, b ∈ I⁻¹, c ∈ N · I }` is a subring of `M₂(K)`
   and equals the intersection of endomorphism rings `End_R(R ⊕ I) ∩ End_R(R ⊕ N·I)`.
2. **PID / `K = ℚ` global conjugacy and non-uniqueness inside a maximal order**:
   - Over any PID `R`, `eichlerOrderSet N 1` and `eichlerOrderSet N I` are globally conjugate in
     `GL₂(K)`.
   - Over `R = ℤ`, `K = ℚ`, for every `N ≥ 1` and every full rank-2 lattice `L₁` with cyclic
     sublattice `L₂ ≤ L₁` (`L₁ / L₂ ≃+ ZMod N`), the Eichler order `End_ℤ(L₁) ∩ End_ℤ(L₂)` is
     conjugate in `GL₂(ℚ)` to the standard level-`N` Eichler order `eichlerOrderSet (N : ℤ) 1`.
   - Inside the fixed maximal order `M₂(ℤ)`, level-`p` Eichler orders (for prime `p`) are not
     unique: there are `p + 1` pairwise distinct ones, all conjugate in `GL₂(ℚ)`.
3. **Local conjugacy vs. global class-group obstruction over Dedekind domains**:
   - At every height-1 prime `v` of `R`, the `v`-adic local Eichler orders of level `N` associated
     to `1` and `I` are conjugate in `GL₂(K)`.
   - For maximal orders (`N = 1`), `eichlerOrderSet 1 1` and `eichlerOrderSet 1 I` are globally
     conjugate in `GL₂(K)` if and only if `[I]` is a square in the ideal class group (`I = c · J²`).
   - For general level `N ≠ 0`, global conjugacy by `g ∈ GL₂(K)` forces
     `v(I) ≡ v(det g) (mod 2)` at every height-1 prime `v` with even `v(N)`. In particular,
     whenever `v(N)` is even for all `v` and `[I]` is not a square in the class group, the two
     Eichler orders are locally conjugate at every prime yet not globally conjugate in `GL₂(K)`.
-/

namespace OMA.S_mo_398172

open scoped nonZeroDivisors

/-- The set of matrices in `M₂(K)` forming the level-`N` Eichler order associated to a
fractional ideal `I` of `R`: diagonal entries in `R`, upper-right in `I⁻¹`, lower-left in `N · I`. -/
def eichlerOrderSet {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (N : R) (I : FractionalIdeal R⁰ K) : Set (Matrix (Fin 2) (Fin 2) K) :=
  { M | M 0 0 ∈ (1 : FractionalIdeal R⁰ K) ∧
        M 0 1 ∈ I⁻¹ ∧
        M 1 0 ∈ FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I ∧
        M 1 1 ∈ (1 : FractionalIdeal R⁰ K) }

/-- Two subsets of `M₂(K)` are globally conjugate if there exists `g ∈ GL₂(K)` conjugating
the first onto the second. -/
def IsConjugateOrder {K : Type*} [Field K]
    (O₁ O₂ : Set (Matrix (Fin 2) (Fin 2) K)) : Prop :=
  ∃ g : GL (Fin 2) K, ∀ M : Matrix (Fin 2) (Fin 2) K,
    M ∈ O₁ ↔ (g : Matrix (Fin 2) (Fin 2) K) * M * ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ∈ O₂

/-- The `R`-lattice `R ⊕ I ⊆ K²` associated to a fractional ideal `I`. -/
def idealLattice (R K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (I : FractionalIdeal R⁰ K) : Submodule R (Fin 2 → K) where
  carrier := { v | v 0 ∈ (1 : FractionalIdeal R⁰ K) ∧ v 1 ∈ I }
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  smul_mem' r _ hv := ⟨Submodule.smul_mem _ r hv.1, Submodule.smul_mem _ r hv.2⟩

/-- The endomorphism ring (as a subset of `M₂(K)`) of an `R`-lattice `L ⊆ K²`. -/
def latticeEndSet {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (L : Submodule R (Fin 2 → K)) : Set (Matrix (Fin 2) (Fin 2) K) :=
  { M | ∀ v ∈ L, M.mulVec v ∈ L }

/-- The `v`-adic local level-`N` Eichler order in `M₂(K)` at a height-1 prime `v` of a Dedekind
domain `R`, defined directly via the `v`-adic valuation on `K`. -/
noncomputable def eichlerOrderLocal {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (N : R) (I : FractionalIdeal R⁰ K) :
    Set (Matrix (Fin 2) (Fin 2) K) :=
  { M | v.valuation K (M 0 0) ≤ 1 ∧
        v.valuation K (M 0 1) ≤ WithZero.exp (FractionalIdeal.count K v I) ∧
        v.valuation K (M 1 0) ≤ v.valuation K (algebraMap R K N) *
          WithZero.exp (-FractionalIdeal.count K v I) ∧
        v.valuation K (M 1 1) ≤ 1 }

/-- Main theorem on conjugacy of Eichler orders of level `N` in `M₂(K)` over Dedekind domains. -/
theorem main :
    -- Part 1: Order (subring) and lattice-intersection characterization
    (∀ {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
      [Algebra R K] [IsFractionRing R K]
      (N : R) (I : FractionalIdeal R⁰ K), N ≠ 0 → I ≠ 0 →
      (∃ S : Subring (Matrix (Fin 2) (Fin 2) K),
        (S : Set (Matrix (Fin 2) (Fin 2) K)) = eichlerOrderSet N I) ∧
      eichlerOrderSet N I =
        latticeEndSet (idealLattice R K I) ∩
        latticeEndSet (idealLattice R K
          (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I))) ∧
    -- Part 2a: Over any PID (including R = ℤ, K = ℚ), all eichlerOrderSet N I are globally conjugate
    (∀ {R K : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K]
      [Algebra R K] [IsFractionRing R K]
      (N : R) (I : FractionalIdeal R⁰ K), I ≠ 0 →
      IsConjugateOrder (eichlerOrderSet N (1 : FractionalIdeal R⁰ K)) (eichlerOrderSet N I)) ∧
    -- Part 2b: Over ℤ/ℚ, every cyclic rank-2 lattice pair L₂ ≤ L₁ with L₁/L₂ ≃+ ZMod N
    -- yields a level-N Eichler order conjugate in GL₂(ℚ) to the standard one
    (∀ (N : ℕ) (_ : 0 < N) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ))
      (L₂ : Submodule ℤ (Fin 2 → ℚ))
      (hsub : L₂ ≤ Submodule.span ℤ (Set.range b))
      (φ : Submodule.span ℤ (Set.range b) →+ ZMod N),
      Function.Surjective φ →
      (∀ x : Submodule.span ℤ (Set.range b), φ x = 0 ↔ (x : Fin 2 → ℚ) ∈ L₂) →
      IsConjugateOrder
        (eichlerOrderSet (N : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ))
        (latticeEndSet (Submodule.span ℤ (Set.range b)) ∩ latticeEndSet L₂)) ∧
    -- Part 2c: Non-uniqueness inside a fixed maximal order M₂(ℤ) at prime level p
    (∀ (p : ℕ), Nat.Prime p →
      ∃ O : Fin (p + 1) → Set (Matrix (Fin 2) (Fin 2) ℚ),
        Function.Injective O ∧
        (∀ i, O i ⊆ eichlerOrderSet (1 : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ)) ∧
        (∀ i, IsConjugateOrder (eichlerOrderSet (p : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ)) (O i))) ∧
    -- Part 3a: Local conjugacy at every height-1 prime v of any Dedekind domain
    (∀ {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
      [Algebra R K] [IsFractionRing R K]
      (v : IsDedekindDomain.HeightOneSpectrum R) (N : R) (I : FractionalIdeal R⁰ K),
      IsConjugateOrder (eichlerOrderLocal v N (1 : FractionalIdeal R⁰ K))
        (eichlerOrderLocal v N I)) ∧
    -- Part 3b: Exact maximal-order (N = 1) global conjugacy criterion: [I] ∈ Cl(R)²
    (∀ {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
      [Algebra R K] [IsFractionRing R K]
      (I : FractionalIdeal R⁰ K), I ≠ 0 →
      (IsConjugateOrder (eichlerOrderSet (1 : R) (1 : FractionalIdeal R⁰ K))
        (eichlerOrderSet (1 : R) I) ↔
        ∃ (J : FractionalIdeal R⁰ K) (c : Kˣ),
          J ≠ 0 ∧ I = FractionalIdeal.spanSingleton R⁰ (c : K) * J ^ 2)) ∧
    -- Part 3c: Level-N global conjugacy valuation obstruction at every prime with even v(N)
    (∀ {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
      [Algebra R K] [IsFractionRing R K]
      (N : R) (I : FractionalIdeal R⁰ K) (g : GL (Fin 2) K),
      N ≠ 0 → I ≠ 0 →
      (∀ M : Matrix (Fin 2) (Fin 2) K,
        M ∈ eichlerOrderSet N (1 : FractionalIdeal R⁰ K) ↔
        (g : Matrix (Fin 2) (Fin 2) K) * M * ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ∈
          eichlerOrderSet N I) →
      ∀ v : IsDedekindDomain.HeightOneSpectrum R,
        Even (FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N))) →
        Even (FractionalIdeal.count K v I -
          FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (g.det : K)))) := by
  sorry

end OMA.S_mo_398172
