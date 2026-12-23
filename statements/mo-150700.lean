import Mathlib

/-!
# Eichler-Shimura over Totally Real Fields

Source: https://mathoverflow.net/questions/150700
Credit: @chenyangsu

Conjecture (as stated in the source). Let `K` be a totally real field. Let `f` be a Hilbert
eigenform with rational eigenvalues, of parallel weight `2`, that is new at level `𝔑`. Then there
is an elliptic curve `E_f` over `K` of conductor `𝔑` such that `L(E_f, s) = L(f, s)`.

The source notes, citing Zhang's 2001 paper, that the conjecture holds if `[K : ℚ]` is odd or if
`v_𝔓(𝔑) = 1` for some prime `𝔓`; it asks for the state of the art (0 answers).
The general case is open.

## Conventions

* `K` is a number field with `IsTotallyReal K`; its real embeddings are `σ : K →+* ℝ`, and
  `ℍ^n` is modelled as the open set `upperHalfSpace K` of `z : (K →+* ℝ) → ℂ` with all
  `Im (z σ) > 0`. `GL₂⁺(K)` (totally positive determinant) acts on it coordinatewise by Möbius
  transformations through the real embeddings.
* Level `𝔑` means the usual open compact subgroup
  `K₀(𝔑) = {k ∈ GL₂(𝒪̂) : k₁₀ ∈ 𝔑 𝒪̂}` of `GL₂(𝔸_f)`, with trivial central character (the
  standard meaning of a Hilbert newform of level `𝔑`, as in Zhang's paper; an elliptic curve has
  cyclotomic determinant, so a nontrivial central character can never match).
* Hilbert cusp forms of parallel weight `2` and level `𝔑` are taken in their adelic form
  (Shimura, Hida), which handles every narrow class number at once: functions
  `F : GL₂(𝔸_f) → ℍ^n → ℂ` that are holomorphic on `ℍ^n` in the second variable, satisfy
  `F (γ g) (γ z) = ∏_σ (σ c z_σ + σ d)^2 / σ (det γ) * F g z` for `γ ∈ GL₂⁺(K)`, are right
  `K₀(𝔑)`-invariant and invariant under the centre `𝔸_f^×`, and are cuspidal. Cuspidality is
  expressed by the classical criterion that `(∏_σ Im z_σ) |F g z|` is bounded (Koecher's
  principle gives holomorphy at the cusps when `n > 1`; for `n = 1` the bound gives both).
  The decomposition `GL₂(𝔸_f) = ⊔ GL₂⁺(K) tᵢ K₀(𝔑)` over the narrow class group identifies this
  space with Shimura's `⊕ᵢ S₂(Γ₀(𝔠ᵢ, 𝔑))`.
* The Hecke operator at a prime `𝔭` is the double coset operator of
  `K₀(𝔑) diag(ϖ_𝔭, 1) K₀(𝔑)`, i.e. `F ↦ (g ↦ ∑ᵣ F (g r))` over left coset representatives `r`.
  It is `T_𝔭` for `𝔭 ∤ 𝔑` and `U_𝔭` for `𝔭 ∣ 𝔑`. With the weight-2 automorphy factor above,
  its eigenvalue on the newform of an elliptic curve is `a_𝔭 = N𝔭 + 1 - #Ẽ(k_𝔭)`
  (resp. `±1`, `0` at bad primes). A newform is an eigenvector of all of them, and its
  eigenvalues at `𝔭 ∣ 𝔑` lie in `{0, 1, -1}`, so asking for rational eigenvalues at all primes is
  the same as asking for them at the primes not dividing `𝔑`.
* New at level `𝔑`: `f` is a nonzero cuspidal eigenform of level `𝔑`, and its eigenvalue system
  away from `𝔑` occurs in no space of level `𝔐` with `𝔐 ∣ 𝔑`, `𝔐 ≠ 𝔑`. By strong multiplicity
  one and Casselman's theory of newforms this is equivalent to `f` lying in the
  Petersson-orthogonal complement of the oldforms (the usual definition).
* `L(f, s)` is the Euler product of `(1 - a_𝔭 N𝔭^{-s} + N𝔭^{1 - 2s})^{-1}` over `𝔭 ∤ 𝔑` and
  `(1 - a_𝔭 N𝔭^{-s})^{-1}` over `𝔭 ∣ 𝔑`, written as a formal Dirichlet series exactly as
  Mathlib's `WeierstrassCurve.LFunction` (used for `L(E, s)`). Equality of the two
  `L`-functions is equality of these Dirichlet series, coefficient by coefficient.
* The conductor of `E` is `∏_v 𝔭_v ^ f_v` with `f_v = 0` (good reduction), `1` (multiplicative)
  or `2 + δ_v` (additive), where the Swan conductor
  `δ_v = ∑_{i ≥ 1} (|G_i| / |G_0|) codim E[ℓ]^{G_i}` is computed from the lower ramification
  groups of `K_v(E[ℓ]) / K_v` with `ℓ = 3` if the residue characteristic is `2` and `ℓ = 2`
  otherwise.
-/

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace OMA.S_mo_150700

section Conductor

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- Auxiliary prime `ℓ` different from the residue characteristic of `v`: `ℓ = 3` if the
residue characteristic is `2` (that is, `2 ∈ v`), and `ℓ = 2` otherwise. -/
noncomputable def auxPrime (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  if (2 : 𝓞 K) ∈ v.asIdeal then 3 else 2

open scoped Classical in
/-- The finite Galois extension `L = K_v(E[ℓ])` inside an algebraic closure of `K_v`, generated
by the affine coordinates of all `ℓ`-torsion points of `E`. -/
noncomputable def torsionField (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    IntermediateField (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) :=
  let Ω := AlgebraicClosure (v.adicCompletion K)
  let E_Ω := (E.baseChange (v.adicCompletion K)).baseChange Ω
  let T := AddSubgroup.torsionBy E_Ω.toAffine.Point (auxPrime v : ℤ)
  IntermediateField.adjoin (v.adicCompletion K)
    {z : Ω | ∃ (x y : Ω) (h : E_Ω.toAffine.Nonsingular x y),
      WeierstrassCurve.Affine.Point.some x y h ∈ T ∧ (z = x ∨ z = y)}

/-- The `i`-th lower ramification group `G_i` (Serre's numbering: `G_0` is inertia) of
`L = K_v(E[ℓ])` over `K_v`: automorphisms `σ` with `σ x - x ∈ m_L ^ (i + 1)` for all `x` in the
ring of integers `O_L` of `L`, where `m_L` is the maximal ideal of the local ring `O_L`. -/
noncomputable def lowerRamificationSet (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K))
    (i : ℕ) : Set (torsionField E v ≃ₐ[v.adicCompletion K] torsionField E v) :=
  let L := torsionField E v
  letI : Algebra (v.adicCompletionIntegers K) L :=
    ((algebraMap (v.adicCompletion K) L).comp
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))).toAlgebra
  let O_L := integralClosure (v.adicCompletionIntegers K) L
  let m_L : Ideal O_L := Ideal.jacobson ⊥
  {σ | ∀ x : O_L, ∃ y : O_L, y ∈ m_L ^ (i + 1) ∧ (y : L) = σ (x : L) - (x : L)}

open scoped Classical in
/-- The `ℓ`-torsion points of `E` over `L = K_v(E[ℓ])` fixed by `G_i`. -/
noncomputable def fixedTorsion (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (i : ℕ) :
    Set (AddSubgroup.torsionBy
      (((E.baseChange (v.adicCompletion K)).toAffine).baseChange (torsionField E v)).Point
      (auxPrime v : ℤ)) :=
  {P | ∀ σ ∈ lowerRamificationSet E v i,
    WeierstrassCurve.Affine.Point.map (W' := (E.baseChange (v.adicCompletion K)).toAffine)
      σ.toAlgHom P.val = P.val}

/-- The Swan conductor
`δ_v(E) = ∑_{i ≥ 1} (|G_i| / |G_0|) * dim_{𝔽_ℓ} (E[ℓ] / E[ℓ]^{G_i})` of `E` at `v`. -/
noncomputable def swanConductor (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  let g0 : ℚ := Nat.card (lowerRamificationSet E v 0)
  let δ : ℚ := ∑ᶠ i : ℕ,
    ((Nat.card (lowerRamificationSet E v (i + 1)) : ℚ) / g0) *
      ((2 - Nat.log (auxPrime v) (Nat.card (fixedTorsion E v (i + 1))) : ℕ) : ℚ)
  ⌊δ⌋₊

open Classical in
/-- The exponent `f_v(E)` of the conductor of `E` at `v`: `0` for good reduction, `1` for
multiplicative reduction and `2 + δ_v(E)` for additive reduction (computed on a minimal model
over the completion `K_v`). -/
noncomputable def localConductorExponent (E : WeierstrassCurve K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  let W := (E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)
  if W.HasGoodReduction (v.adicCompletionIntegers K) then 0
  else if W.HasMultiplicativeReduction (v.adicCompletionIntegers K) then 1
  else 2 + swanConductor E v

/-- The conductor `∏_v 𝔭_v ^ f_v(E)` of `E`, an ideal of `𝓞 K`. -/
noncomputable def conductor (E : WeierstrassCurve K) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ localConductorExponent E v

end Conductor

section Hilbert

variable (K : Type*) [Field K] [NumberField K]

/-- The group `GL₂(𝔸_f)` over the finite adeles of `K`. -/
abbrev GL2f : Type _ := GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)

/-- A finite adele `x` lies in `𝔑 𝒪̂`: at every finite place `v`, `v(x_v) ≥ v(n)` for some
`n ∈ 𝔑` (equivalently `v(x_v) ≥ v_𝔭(𝔑)`). For `𝔑 = ⊤` this says `x ∈ 𝒪̂`. -/
def AdeleMemIdeal (𝔑 : Ideal (𝓞 K)) (x : FiniteAdeleRing (𝓞 K) K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), ∃ n ∈ 𝔑,
    Valued.v (x v) ≤ Valued.v (algebraMap K (FiniteAdeleRing (𝓞 K) K) (n : K) v)

/-- The open compact subgroup `K₀(𝔑) = {k ∈ GL₂(𝒪̂) : k₁₀ ∈ 𝔑 𝒪̂}` of `GL₂(𝔸_f)`. -/
def K0 (𝔑 : Ideal (𝓞 K)) : Set (GL2f K) :=
  {k | (∀ i j, AdeleMemIdeal K ⊤ ((k : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) i j)) ∧
    (∀ i j, AdeleMemIdeal K ⊤
      (((k⁻¹ : GL2f K) : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) i j)) ∧
    AdeleMemIdeal K 𝔑 ((k : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) 1 0)}

/-- The Hecke double coset `K₀(𝔑) diag(ϖ_𝔭, 1) K₀(𝔑)`, where `ϖ_𝔭` is a finite adele equal
to a uniformizer `π ∈ 𝔭 \ 𝔭²` at `𝔭` and to `1` at every other place. -/
def heckeDoubleCoset (𝔑 : Ideal (𝓞 K)) (𝔭 : HeightOneSpectrum (𝓞 K)) : Set (GL2f K) :=
  {x | ∃ k₁ ∈ K0 K 𝔑, ∃ k₂ ∈ K0 K 𝔑, ∃ (ϖ : FiniteAdeleRing (𝓞 K) K) (π : 𝓞 K),
    π ∈ 𝔭.asIdeal ∧ π ∉ 𝔭.asIdeal ^ 2 ∧
    ϖ 𝔭 = algebraMap K (FiniteAdeleRing (𝓞 K) K) (π : K) 𝔭 ∧ (∀ w, w ≠ 𝔭 → ϖ w = 1) ∧
    (x : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) =
      (k₁ : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) * !![ϖ, 0; 0, 1] *
        (k₂ : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K))}

/-- `R` is a (finite) system of representatives of the left cosets `r K₀(𝔑)` contained in the
Hecke double coset at `𝔭`. -/
def IsHeckeRepSet (𝔑 : Ideal (𝓞 K)) (𝔭 : HeightOneSpectrum (𝓞 K)) (R : Finset (GL2f K)) :
    Prop :=
  (∀ r ∈ R, r ∈ heckeDoubleCoset K 𝔑 𝔭) ∧
    ∀ x ∈ heckeDoubleCoset K 𝔑 𝔭, ∃! r, r ∈ R ∧ r⁻¹ * x ∈ K0 K 𝔑

/-- The complex number `σ x` for a real embedding `σ`. -/
noncomputable def emb (σ : K →+* ℝ) (x : K) : ℂ := ((σ x : ℝ) : ℂ)

/-- The product `ℍ^n` of upper half-planes, indexed by the real embeddings of `K`. -/
def upperHalfSpace : Set ((K →+* ℝ) → ℂ) := {z | ∀ σ, 0 < (z σ).im}

/-- `x` is totally positive. -/
def IsTotallyPositive (x : K) : Prop := ∀ σ : K →+* ℝ, 0 < σ x

/-- The action of `γ ∈ GL₂⁺(K)` on `ℍ^n`: `(γ z)_σ = (σ a z_σ + σ b) / (σ c z_σ + σ d)`. -/
noncomputable def moebius (γ : GL (Fin 2) K) (z : (K →+* ℝ) → ℂ) : (K →+* ℝ) → ℂ :=
  fun σ =>
    (emb K σ ((γ : Matrix (Fin 2) (Fin 2) K) 0 0) * z σ +
        emb K σ ((γ : Matrix (Fin 2) (Fin 2) K) 0 1)) /
      (emb K σ ((γ : Matrix (Fin 2) (Fin 2) K) 1 0) * z σ +
        emb K σ ((γ : Matrix (Fin 2) (Fin 2) K) 1 1))

/-- The parallel weight `2` automorphy factor `∏_σ (σ c z_σ + σ d)^2 / σ (det γ)`. -/
noncomputable def automFactor (γ : GL (Fin 2) K) (z : (K →+* ℝ) → ℂ) : ℂ :=
  ∏ σ : K →+* ℝ,
    (emb K σ ((γ : Matrix (Fin 2) (Fin 2) K) 1 0) * z σ +
        emb K σ ((γ : Matrix (Fin 2) (Fin 2) K) 1 1)) ^ 2 /
      emb K σ (γ : Matrix (Fin 2) (Fin 2) K).det

/-- `F : GL₂(𝔸_f) → ℍ^n → ℂ` is an (adelic) Hilbert cusp form of parallel weight `2`, level
`𝔑` and trivial central character. Only the values on `ℍ^n` matter. -/
def IsCuspForm (𝔑 : Ideal (𝓞 K)) (F : GL2f K → ((K →+* ℝ) → ℂ) → ℂ) : Prop :=
  (∀ g, DifferentiableOn ℂ (F g) (upperHalfSpace K)) ∧
  (∀ γ : GL (Fin 2) K, IsTotallyPositive K (γ : Matrix (Fin 2) (Fin 2) K).det →
    ∀ g, ∀ z ∈ upperHalfSpace K,
      F (Matrix.GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)) γ * g)
        (moebius K γ z) = automFactor K γ z * F g z) ∧
  (∀ g, ∀ k ∈ K0 K 𝔑, ∀ z ∈ upperHalfSpace K, F (g * k) z = F g z) ∧
  (∀ g (ζ : GL2f K), (∃ c : FiniteAdeleRing (𝓞 K) K,
      (ζ : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)) = Matrix.diagonal (fun _ => c)) →
    ∀ z ∈ upperHalfSpace K, F (g * ζ) z = F g z) ∧
  (∃ C : ℝ, ∀ g, ∀ z ∈ upperHalfSpace K, (∏ σ : K →+* ℝ, (z σ).im) * ‖F g z‖ ≤ C)

/-- `F` is an eigenvector, with eigenvalue `a`, of the level-`𝔑` Hecke operator at `𝔭`
(`T_𝔭` if `𝔭 ∤ 𝔑`, `U_𝔭` if `𝔭 ∣ 𝔑`). -/
def IsHeckeEigen (𝔑 : Ideal (𝓞 K)) (𝔭 : HeightOneSpectrum (𝓞 K))
    (F : GL2f K → ((K →+* ℝ) → ℂ) → ℂ) (a : ℂ) : Prop :=
  ∀ R : Finset (GL2f K), IsHeckeRepSet K 𝔑 𝔭 R →
    ∀ g, ∀ z ∈ upperHalfSpace K, ∑ r ∈ R, F (g * r) z = a * F g z

/-- `F` is a Hilbert newform of parallel weight `2` and level `𝔑` (trivial central character)
whose Hecke eigenvalue at every prime `𝔭` is the rational number `a 𝔭`. -/
def IsRationalNewform (𝔑 : Ideal (𝓞 K)) (F : GL2f K → ((K →+* ℝ) → ℂ) → ℂ)
    (a : HeightOneSpectrum (𝓞 K) → ℚ) : Prop :=
  IsCuspForm K 𝔑 F ∧ (∃ g, ∃ z ∈ upperHalfSpace K, F g z ≠ 0) ∧
  (∀ 𝔭, IsHeckeEigen K 𝔑 𝔭 F (a 𝔭)) ∧
  ¬ ∃ 𝔐 : Ideal (𝓞 K), 𝔐 ∣ 𝔑 ∧ 𝔐 ≠ 𝔑 ∧
    ∃ G : GL2f K → ((K →+* ℝ) → ℂ) → ℂ, IsCuspForm K 𝔐 G ∧
      (∃ g, ∃ z ∈ upperHalfSpace K, G g z ≠ 0) ∧
      ∀ 𝔭 : HeightOneSpectrum (𝓞 K), ¬ 𝔭.asIdeal ∣ 𝔑 → IsHeckeEigen K 𝔐 𝔭 G (a 𝔭)

open Classical Polynomial in
/-- The `L`-function `L(f, s)` of a newform of level `𝔑` with Hecke eigenvalues `a 𝔭`, as a
formal Dirichlet series: the Euler product of `1 / (1 - a_𝔭 T + N𝔭 T²)` (`𝔭 ∤ 𝔑`) and
`1 / (1 - a_𝔭 T)` (`𝔭 ∣ 𝔑`) at `T = N𝔭^{-s}`. -/
noncomputable def newformLFunction (𝔑 : Ideal (𝓞 K)) (a : HeightOneSpectrum (𝓞 K) → ℚ) :
    ArithmeticFunction ℚ :=
  ArithmeticFunction.eulerProduct fun 𝔭 : HeightOneSpectrum (𝓞 K) =>
    ArithmeticFunction.ofPowerSeries (Ideal.absNorm 𝔭.asIdeal)
      (PowerSeries.invOfUnit
        ((1 - C (a 𝔭) * X +
          C (if 𝔭.asIdeal ∣ 𝔑 then 0 else (Ideal.absNorm 𝔭.asIdeal : ℚ)) * X ^ 2 : ℚ[X]) :
            PowerSeries ℚ) 1)

end Hilbert

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (𝔑 : Ideal (𝓞 K)), 𝔑 ≠ ⊥ →
      ∀ (F : GL2f K → ((K →+* ℝ) → ℂ) → ℂ) (a : HeightOneSpectrum (𝓞 K) → ℚ),
        IsRationalNewform K 𝔑 F a →
        ∃ E : WeierstrassCurve K, E.IsElliptic ∧ conductor E = 𝔑 ∧
          ∀ n : ℕ, ((E.LFunction n : ℤ) : ℚ) = newformLFunction K 𝔑 a n := by
  sorry

end OMA.S_mo_150700
