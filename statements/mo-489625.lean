import Mathlib

/-!
# Admissible variation of mixed Hodge structure and canonical extension

Source: https://mathoverflow.net/questions/489625
Author: Alexander Betts

Let `Δ` be the open unit disc in `ℂ` and `Δ* = Δ \ {0}` the punctured unit disc. For a
graded-polarisable variation of rational mixed Hodge structure `𝕍` over `Δ*` with associated
holomorphic vector bundle and flat connection `(𝒱, ∇)`, Deligne's canonical extension `𝒱̂_τ` over
`Δ` (Deligne, *Equations differentielles a points singuliers reguliers*, II.5.5(i)) depends on a
choice of set-theoretic splitting `τ` of the quotient map `ℂ → ℂ/ℤ` and is characterised as the
holomorphic vector bundle extension of `𝒱` with logarithmic connection at `0` whose residue
eigenvalues at `0` lie in the image of `τ`. Following Steenbrink and Zucker (*Variation of mixed
Hodge structure. I*, Def. 3.13) and Kashiwara, admissibility over `Δ*` requires quasi-unipotent
monodromy, existence of the relative monodromy weight filtration `M(N, W)`, and extension of the
Hodge filtration `F` on `𝒱` to a finite decreasing filtration `F̂` of `𝒱̂_τ` by holomorphic
subbundles such that every bigraded piece `Gr^p_{F̂} Gr^W_k 𝒱̂_τ` is locally free over `𝒪_Δ`.

The post asks two questions:
1. Does the property of being admissible depend on the choice of set-theoretic splitting `τ` of
   `ℂ → ℂ/ℤ` (i.e. is `τ`-admissibility independent of `τ`)?
2. More generally, for an admissible graded-polarisable variation `𝕍` over `Δ*` (with respect to
   the standard upper canonical extension `Re(τ) ∈ (-1, 0]`) and any extension of `(𝒱, ∇)` to a
   holomorphic vector bundle `𝒲` with logarithmic connection over `Δ`, does the Hodge filtration
   on `𝒱` always extend to such a nice filtration on `𝒲`?

`main` states the disjunction `AdmissibilityIndependentOfSplitting ∨ ExtendsToEveryLogExtension`,
so that a disproof simultaneously establishes that `τ`-admissibility depends on the choice of
splitting `τ` and that the Hodge filtration on an admissible `𝕍` need not extend nicely to an
arbitrary logarithmic extension `𝒲`.
-/

namespace OMA.S_mo_489625

/-- The open unit disc `Δ = {z ∈ ℂ | ‖z‖ < 1}`. -/
def unitDisc : Set ℂ := Metric.ball (0 : ℂ) 1

/-- The punctured open unit disc `Δ* = Δ \ {0}`. -/
def punctDisc : Set ℂ := unitDisc \ {(0 : ℂ)}

/-- The upper half-plane `ℍ = {u ∈ ℂ | 0 < u.im}`, universal cover of `Δ*`. -/
def upperHalfPlane : Set ℂ := {u : ℂ | 0 < u.im}

/-- The universal covering projection `u ↦ exp(2π i u)` from `ℍ` onto `Δ*`. -/
noncomputable def covMap (u : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * u)

/-- The quotient `ℂ/ℤ` of the additive group `ℂ` by `ℤ · 1`. -/
abbrev CModZ : Type 0 := ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)

/-- A map `τ : ℂ/ℤ → ℂ` is a set-theoretic splitting of the quotient map `ℂ → ℂ/ℤ`. -/
def IsSplitting (τ : CModZ → ℂ) : Prop :=
  ∀ c : CModZ, QuotientAddGroup.mk (τ c) = c

/-- The standard upper canonical-extension splitting `τ : ℂ/ℤ → ℂ` with `Re(τ) ∈ (-1, 0]`. -/
def IsUpperSplitting (τ : CModZ → ℂ) : Prop :=
  IsSplitting τ ∧ ∀ c : CModZ, (-1 : ℝ) < (τ c).re ∧ (τ c).re ≤ 0

/-- Standard `d`-dimensional `ℚ`-vector space, fiber of a rank-`d` `ℚ`-local system on `Δ*`. -/
abbrev RatVec (d : ℕ) : Type 0 := Fin d → ℚ

/-- Complexified fiber `ℂ^d = ℂ ⊗_ℚ ℚ^d` with its standard `ℂ`-normed structure. -/
abbrev CpxVec (d : ℕ) : Type 0 := Fin d → ℂ

/-- Coordinatewise inclusion `ℚ^d → ℂ^d`. -/
noncomputable def ratToCpx {d : ℕ} (v : RatVec d) : CpxVec d :=
  fun i => (v i : ℂ)

/-- Complex conjugation on `ℂ^d` fixing the rational structure `ℚ^d`. -/
noncomputable def conjVec {d : ℕ} (v : CpxVec d) : CpxVec d :=
  fun i => star (v i)

/-- Complexification `S ⊗_ℚ ℂ ≤ ℂ^d` of a `ℚ`-subspace `S ≤ ℚ^d`. -/
noncomputable def complexifySub {d : ℕ} (S : Submodule ℚ (RatVec d)) : Submodule ℂ (CpxVec d) :=
  Submodule.span ℂ (ratToCpx '' (S : Set (RatVec d)))

/-- Complexification `L_ℂ : ℂ^d →ₗ[ℂ] ℂ^d` of a `ℚ`-linear endomorphism `L : ℚ^d →ₗ[ℚ] ℚ^d`. -/
noncomputable def complexifyMap {d : ℕ} (L : RatVec d →ₗ[ℚ] RatVec d) :
    CpxVec d →ₗ[ℂ] CpxVec d where
  toFun v i := ∑ j : Fin d, (L (Pi.single j 1) i : ℂ) * v j
  map_add' u v := funext fun i =>
    (Finset.sum_congr rfl fun j _ => mul_add ((L (Pi.single j 1) i : ℂ)) (u j) (v j)).trans
      Finset.sum_add_distrib
  map_smul' c v := funext fun i =>
    (Finset.sum_congr rfl fun j _ =>
      mul_left_comm ((L (Pi.single j 1) i : ℂ)) c (v j)).trans
      (Finset.mul_sum Finset.univ (fun j : Fin d => (L (Pi.single j 1) i : ℂ) * v j) c).symm

/-- Complex evaluation of a `ℚ`-bilinear form `B : ℚ^d →ₗ[ℚ] ℚ^d →ₗ[ℚ] ℚ` on `ℂ^d`. -/
noncomputable def evalBilinC {d : ℕ} (B : RatVec d →ₗ[ℚ] RatVec d →ₗ[ℚ] ℚ)
    (x y : CpxVec d) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, (B (Pi.single i 1) (Pi.single j 1) : ℂ) * x i * y j

/-- A finite increasing filtration by `ℚ`-subspaces. -/
def IsFiniteIncFiltration {d : ℕ} (W : ℤ → Submodule ℚ (RatVec d)) : Prop :=
  Monotone W ∧
    (∃ a : ℤ, ∀ k ≤ a, W k = ⊥) ∧
    (∃ b : ℤ, ∀ k ≥ b, W k = ⊤)

/-- Complex weight-graded piece `Gr^W_k(ℂ^d) = W_{k,ℂ} / W_{k-1,ℂ}`. -/
noncomputable abbrev GrWC {d : ℕ} (W : ℤ → Submodule ℚ (RatVec d)) (k : ℤ) : Type 0 :=
  ↥(complexifySub (W k)) ⧸ (complexifySub (W (k - 1))).comap (complexifySub (W k)).subtype

/-- Induced Hodge subspace `F^p Gr^W_k(ℂ^d)` on the `k`-th weight-graded piece. -/
noncomputable def grHodgeSub {d : ℕ} (W : ℤ → Submodule ℚ (RatVec d))
    (Fu : ℤ → Submodule ℂ (CpxVec d)) (k p : ℤ) : Set (GrWC W k) :=
  Submodule.mkQ ((complexifySub (W (k - 1))).comap (complexifySub (W k)).subtype) ''
    {x : ↥(complexifySub (W k)) | x.val ∈ Fu p}

/-- Conjugate induced Hodge subspace `conj(F^q) Gr^W_k(ℂ^d)` on `Gr^W_k(ℂ^d)`. -/
noncomputable def grConjHodgeSub {d : ℕ} (W : ℤ → Submodule ℚ (RatVec d))
    (Fu : ℤ → Submodule ℂ (CpxVec d)) (k q : ℤ) : Set (GrWC W k) :=
  Submodule.mkQ ((complexifySub (W (k - 1))).comap (complexifySub (W k)).subtype) ''
    {x : ↥(complexifySub (W k)) | conjVec x.val ∈ Fu q}

/-- `(Fu, W)` induces a pure weight-`k` Hodge structure on `Gr^W_k(ℂ^d)`: for every `p ∈ ℤ`,
`Gr^W_k(ℂ^d) = F^p Gr^W_k ⊕ conj(F^{k+1-p}) Gr^W_k`. -/
def IsPureWeightGraded {d : ℕ} (W : ℤ → Submodule ℚ (RatVec d))
    (Fu : ℤ → Submodule ℂ (CpxVec d)) (k : ℤ) : Prop :=
  ∀ p : ℤ,
    (∀ x ∈ grHodgeSub W Fu k p, x ∈ grConjHodgeSub W Fu k (k + 1 - p) → x = 0) ∧
    (∀ z : GrWC W k, ∃ x ∈ grHodgeSub W Fu k p, ∃ y ∈ grConjHodgeSub W Fu k (k + 1 - p),
      z = x + y)

/-- `B` induces a `T`-invariant weight-`k` polarisation on `Gr^W_k` for the variation `(W, F)`. -/
def IsGradedPolarization {d : ℕ} (T : RatVec d ≃ₗ[ℚ] RatVec d)
    (W : ℤ → Submodule ℚ (RatVec d)) (F : ℂ → ℤ → Submodule ℂ (CpxVec d))
    (k : ℤ) (B : RatVec d →ₗ[ℚ] RatVec d →ₗ[ℚ] ℚ) : Prop :=
  (∀ x ∈ W (k - 1), ∀ y ∈ W k, B x y = 0) ∧
  (∀ x ∈ W k, ∀ y ∈ W (k - 1), B x y = 0) ∧
  (∀ x ∈ W k, ∀ y ∈ W k, B y x = (-1 : ℚ) ^ k * B x y) ∧
  (∀ x ∈ W k, ∀ y ∈ W k, B (T x) (T y) = B x y) ∧
  (∀ u ∈ upperHalfPlane, ∀ p : ℤ, ∀ x y : CpxVec d,
    x ∈ F u p → x ∈ complexifySub (W k) →
    y ∈ F u (k + 1 - p) → y ∈ complexifySub (W k) →
    evalBilinC B x y = 0) ∧
  (∀ u ∈ upperHalfPlane, ∀ p q : ℤ, p + q = k →
    ∀ x : ↥(complexifySub (W k)),
      let π := Submodule.mkQ ((complexifySub (W (k - 1))).comap (complexifySub (W k)).subtype)
      π x ∈ grHodgeSub W (F u) k p →
      π x ∈ grConjHodgeSub W (F u) k q →
      π x ≠ 0 →
      (Complex.I ^ (p - q) * evalBilinC B x.val (conjVec x.val)).im = 0 ∧
        0 < (Complex.I ^ (p - q) * evalBilinC B x.val (conjVec x.val)).re)

/-- A graded-polarisable variation of `ℚ`-mixed Hodge structure of rank `d` over `Δ*`, presented
on the universal cover `ℍ` with monodromy automorphism `T` for the deck shift `u ↦ u + 1`. -/
structure GradedPolarizableVMHS (d : ℕ) where
  monodromy : RatVec d ≃ₗ[ℚ] RatVec d
  weight : ℤ → Submodule ℚ (RatVec d)
  hodge : ℂ → ℤ → Submodule ℂ (CpxVec d)
  weight_filt : IsFiniteIncFiltration weight
  weight_inv : ∀ k : ℤ, (weight k).map monodromy.toLinearMap = weight k
  hodge_antitone : ∀ u ∈ upperHalfPlane, Antitone (hodge u)
  hodge_low : ∃ a : ℤ, ∀ u ∈ upperHalfPlane, ∀ p ≤ a, hodge u p = ⊤
  hodge_high : ∃ b : ℤ, ∀ u ∈ upperHalfPlane, ∀ p ≥ b, hodge u p = ⊥
  hodge_equivariant : ∀ u ∈ upperHalfPlane, ∀ p : ℤ, ∀ v : CpxVec d,
    v ∈ hodge (u + 1) p ↔ complexifyMap monodromy.toLinearMap v ∈ hodge u p
  hodge_holomorphic : ∀ p : ℤ, ∀ u₀ ∈ upperHalfPlane,
    ∃ (U : Set ℂ) (r : ℕ) (hr : r ≤ d) (e : Fin d → ℂ → CpxVec d),
      IsOpen U ∧ U ⊆ upperHalfPlane ∧ u₀ ∈ U ∧
      (∀ i : Fin d, DifferentiableOn ℂ (e i) U) ∧
      (∀ u ∈ U, LinearIndependent ℂ (fun i : Fin d => e i u)) ∧
      (∀ u ∈ U, hodge u p = Submodule.span ℂ (Set.range fun j : Fin r => e (Fin.castLE hr j) u))
  griffiths : ∀ (U : Set ℂ) (p : ℤ) (s : ℂ → CpxVec d),
    IsOpen U → U ⊆ upperHalfPlane → DifferentiableOn ℂ s U →
    (∀ u ∈ U, s u ∈ hodge u p) → ∀ u ∈ U, deriv s u ∈ hodge u (p - 1)
  pure_graded : ∀ u ∈ upperHalfPlane, ∀ k : ℤ, IsPureWeightGraded weight (hodge u) k
  graded_polarizable : ∀ k : ℤ, ∃ B : RatVec d →ₗ[ℚ] RatVec d →ₗ[ℚ] ℚ,
    IsGradedPolarization monodromy weight hodge k B

/-- Logarithm `N = (1/e) log(T^e) = log(T_u)` of the unipotent part of a quasi-unipotent
monodromy operator `T` satisfying `(T^e - I)^m = 0`. -/
noncomputable def monodromyLog {d : ℕ} (T : RatVec d ≃ₗ[ℚ] RatVec d) (e m : ℕ) :
    RatVec d →ₗ[ℚ] RatVec d :=
  ((e : ℚ)⁻¹) • ∑ j ∈ Finset.Icc 1 m,
    ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) • (T.toLinearMap ^ e - LinearMap.id) ^ j

/-- `M` is the relative monodromy weight filtration of `N` with respect to `W` (Deligne,
Steenbrink-Zucker (2.1)): `N(M_j) ⊆ M_{j-2}` and `N^r : Gr^M_{k+r} Gr^W_k → Gr^M_{k-r} Gr^W_k` is
an isomorphism for all `k ∈ ℤ` and `r : ℕ`. -/
def IsRelativeWeightFiltration {d : ℕ} (N : RatVec d →ₗ[ℚ] RatVec d)
    (W M : ℤ → Submodule ℚ (RatVec d)) : Prop :=
  IsFiniteIncFiltration M ∧
    (∀ j : ℤ, (M j).map N ≤ M (j - 2)) ∧
    (∀ (k : ℤ) (r : ℕ),
      (∀ y ∈ M (k - (r : ℤ)) ⊓ W k, ∃ x ∈ M (k + (r : ℤ)) ⊓ W k,
        (N ^ r) x - y ∈ (M (k - (r : ℤ) - 1) ⊓ W k) ⊔ W (k - 1)) ∧
      (∀ x ∈ M (k + (r : ℤ)) ⊓ W k,
        (N ^ r) x ∈ (M (k - (r : ℤ) - 1) ⊓ W k) ⊔ W (k - 1) →
        x ∈ (M (k + (r : ℤ) - 1) ⊓ W k) ⊔ W (k - 1)))

/-- A holomorphic section of `𝒱 = 𝒪_{Δ*} ⊗ 𝕍` over an open subset `U ⊆ Δ*`, represented as a
monodromy-equivariant holomorphic map on `covMap ⁻¹' U ⊆ ℍ`. -/
def IsVSec {d : ℕ} (vmhs : GradedPolarizableVMHS d) (U : Set ℂ) (s : ℂ → CpxVec d) : Prop :=
  DifferentiableOn ℂ s (covMap ⁻¹' U) ∧
    ∀ u : ℂ, covMap u ∈ U → complexifyMap vmhs.monodromy.toLinearMap (s (u + 1)) = s u

/-- Covariant derivative `∇_{z ∂/∂z} s = (2π i)⁻¹ ∂s/∂u` along the logarithmic derivation
`z ∂/∂z` on `Δ`. -/
noncomputable def logDeriv {d : ℕ} (s : ℂ → CpxVec d) (u : ℂ) : CpxVec d :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) • deriv s u

/-- `b` is a local holomorphic `𝒪_Δ`-frame of `sec` of rank `r` over an open set `U ⊆ Δ`. -/
def IsLocalBasis {d : ℕ} (vmhs : GradedPolarizableVMHS d)
    (sec : Set ℂ → Set (ℂ → CpxVec d)) (U : Set ℂ) (r : ℕ)
    (b : Fin r → ℂ → CpxVec d) : Prop :=
  (∀ j : Fin r, b j ∈ sec U) ∧
  (∀ U' : Set ℂ, IsOpen U' → U' ⊆ U → ∀ s : ℂ → CpxVec d,
    s ∈ sec U' ↔
      IsVSec vmhs (U' \ {(0 : ℂ)}) s ∧
        ∃ f : Fin r → ℂ → ℂ, (∀ j : Fin r, DifferentiableOn ℂ (f j) U') ∧
          ∀ u : ℂ, covMap u ∈ U' \ {(0 : ℂ)} →
            s u = ∑ j : Fin r, f j (covMap u) • b j u) ∧
  (∀ U' : Set ℂ, IsOpen U' → U' ⊆ U → ∀ f g : Fin r → ℂ → ℂ,
    (∀ j : Fin r, DifferentiableOn ℂ (f j) U') →
    (∀ j : Fin r, DifferentiableOn ℂ (g j) U') →
    (∀ u : ℂ, covMap u ∈ U' \ {(0 : ℂ)} →
      ∑ j : Fin r, f j (covMap u) • b j u = ∑ j : Fin r, g j (covMap u) • b j u) →
    ∀ j : Fin r, ∀ z ∈ U', f j z = g j z)

/-- An extension of `(𝒱, ∇)` from `Δ*` to a holomorphic vector bundle `𝒲` over `Δ` with
logarithmic connection at `0` (i.e. locally free over `𝒪_Δ` and stable under `∇_{z ∂/∂z}`). -/
structure LogExtension {d : ℕ} (vmhs : GradedPolarizableVMHS d) where
  sec : Set ℂ → Set (ℂ → CpxVec d)
  restrict : ∀ U V : Set ℂ, IsOpen U → IsOpen V → V ⊆ U → U ⊆ unitDisc → sec U ⊆ sec V
  on_punctured : ∀ U : Set ℂ, IsOpen U → U ⊆ punctDisc → sec U = {s | IsVSec vmhs U s}
  locally_free : ∀ z₀ ∈ unitDisc, ∃ (U : Set ℂ) (r : ℕ) (b : Fin r → ℂ → CpxVec d),
    IsOpen U ∧ U ⊆ unitDisc ∧ z₀ ∈ U ∧ IsLocalBasis vmhs sec U r b
  log_conn : ∀ U : Set ℂ, IsOpen U → U ⊆ unitDisc → ∀ s ∈ sec U, logDeriv s ∈ sec U

/-- `Wext` is Deligne's `τ`-canonical extension `𝒱̂_τ` of `(𝒱, ∇)` over `Δ` (Deligne II.5.4 and
II.5.5(i)): a logarithmic vector bundle extension whose connection residue at `0` has all complex
eigenvalues in `Set.range τ`. -/
def IsCanonicalExtension {d : ℕ} (τ : CModZ → ℂ) (vmhs : GradedPolarizableVMHS d)
    (Wext : LogExtension vmhs) : Prop :=
  ∃ (U : Set ℂ) (r : ℕ) (b : Fin r → ℂ → CpxVec d) (A : Fin r → Fin r → ℂ → ℂ),
    IsOpen U ∧ U ⊆ unitDisc ∧ (0 : ℂ) ∈ U ∧
    IsLocalBasis vmhs Wext.sec U r b ∧
    (∀ i j : Fin r, DifferentiableOn ℂ (A i j) U) ∧
    (∀ j : Fin r, ∀ u : ℂ, covMap u ∈ U \ {(0 : ℂ)} →
      logDeriv (b j) u = ∑ i : Fin r, A i j (covMap u) • b i u) ∧
    ∀ μ : ℂ,
      (∃ v : Fin r → ℂ, v ≠ 0 ∧ Matrix.mulVec (fun i j => A i j 0) v = μ • v) →
      μ ∈ Set.range τ

/-- Sections of the extended weight subsheaf `W_k 𝒲 = j_*(W_k 𝒱) ∩ 𝒲` over `U ⊆ Δ`. -/
def weightSec {d : ℕ} (vmhs : GradedPolarizableVMHS d) (Wext : LogExtension vmhs)
    (k : ℤ) (U : Set ℂ) : Set (ℂ → CpxVec d) :=
  {s ∈ Wext.sec U | ∀ u : ℂ, covMap u ∈ U \ {(0 : ℂ)} → s u ∈ complexifySub (vmhs.weight k)}

/-- Numerator sections `(F̂^p ∩ W_k 𝒲)(U)` representing `F̂^p Gr^W_k 𝒲`. -/
def grNumSec {d : ℕ} (vmhs : GradedPolarizableVMHS d) (Wext : LogExtension vmhs)
    (Fhat : ℤ → Set ℂ → Set (ℂ → CpxVec d)) (k p : ℤ) (U : Set ℂ) : Set (ℂ → CpxVec d) :=
  Fhat p U ∩ weightSec vmhs Wext k U

/-- Denominator sections `(F̂^{p+1} ∩ W_k 𝒲 + W_{k-1} 𝒲)(U)` defining `Gr^p_{F̂} Gr^W_k 𝒲`. -/
def grDenSec {d : ℕ} (vmhs : GradedPolarizableVMHS d) (Wext : LogExtension vmhs)
    (Fhat : ℤ → Set ℂ → Set (ℂ → CpxVec d)) (k p : ℤ) (U : Set ℂ) : Set (ℂ → CpxVec d) :=
  {s ∈ Wext.sec U |
    ∃ s₁ ∈ grNumSec vmhs Wext Fhat k (p + 1) U,
    ∃ s₂ ∈ weightSec vmhs Wext (k - 1) U,
      ∀ u : ℂ, covMap u ∈ U \ {(0 : ℂ)} → s u = s₁ u + s₂ u}

/-- The first `r'` elements of a local frame `b` of `𝒲` span `sub` as a holomorphic subbundle. -/
def IsAdaptedSubbundle {d : ℕ} (vmhs : GradedPolarizableVMHS d)
    (sub : Set ℂ → Set (ℂ → CpxVec d)) (U : Set ℂ) {r r' : ℕ} (hr : r' ≤ r)
    (b : Fin r → ℂ → CpxVec d) : Prop :=
  ∀ U' : Set ℂ, IsOpen U' → U' ⊆ U → ∀ s : ℂ → CpxVec d,
    s ∈ sub U' ↔
      IsVSec vmhs (U' \ {(0 : ℂ)}) s ∧
        ∃ f : Fin r' → ℂ → ℂ, (∀ j : Fin r', DifferentiableOn ℂ (f j) U') ∧
          ∀ u : ℂ, covMap u ∈ U' \ {(0 : ℂ)} →
            s u = ∑ j : Fin r', f j (covMap u) • b (Fin.castLE hr j) u

/-- `g` is a local holomorphic `𝒪_Δ`-basis of `Gr^p_{F̂} Gr^W_k 𝒲` of rank `m` over `U ⊆ Δ`. -/
def IsLocalGrBasis {d : ℕ} (vmhs : GradedPolarizableVMHS d) (Wext : LogExtension vmhs)
    (Fhat : ℤ → Set ℂ → Set (ℂ → CpxVec d)) (k p : ℤ) (U : Set ℂ) (m : ℕ)
    (g : Fin m → ℂ → CpxVec d) : Prop :=
  (∀ j : Fin m, g j ∈ grNumSec vmhs Wext Fhat k p U) ∧
  (∀ U' : Set ℂ, IsOpen U' → U' ⊆ U → ∀ s ∈ grNumSec vmhs Wext Fhat k p U',
    ∃ c : Fin m → ℂ → ℂ, (∀ j : Fin m, DifferentiableOn ℂ (c j) U') ∧
      (fun u => s u - ∑ j : Fin m, c j (covMap u) • g j u) ∈
        grDenSec vmhs Wext Fhat k p U') ∧
  (∀ U' : Set ℂ, IsOpen U' → U' ⊆ U → ∀ c₁ c₂ : Fin m → ℂ → ℂ,
    (∀ j : Fin m, DifferentiableOn ℂ (c₁ j) U') →
    (∀ j : Fin m, DifferentiableOn ℂ (c₂ j) U') →
    (fun u => ∑ j : Fin m, (c₁ j (covMap u) - c₂ j (covMap u)) • g j u) ∈
      grDenSec vmhs Wext Fhat k p U' →
    ∀ j : Fin m, ∀ z ∈ U', c₁ j z = c₂ j z)

/-- The Hodge filtration `F` on `𝒱` extends to a finite decreasing filtration `F̂` of `𝒲` by
holomorphic subbundles over `Δ` such that `Gr^p_{F̂} Gr^W_k 𝒲` is locally free over `𝒪_Δ` for all
`k, p ∈ ℤ` (Steenbrink-Zucker Def. 3.13, Kashiwara 1.8). -/
def HasNiceHodgeExtension {d : ℕ} (vmhs : GradedPolarizableVMHS d)
    (Wext : LogExtension vmhs) : Prop :=
  ∃ Fhat : ℤ → Set ℂ → Set (ℂ → CpxVec d),
    (∀ (p : ℤ) (U : Set ℂ), IsOpen U → U ⊆ unitDisc → Fhat p U ⊆ Wext.sec U) ∧
    (∀ p q : ℤ, p ≤ q → ∀ U : Set ℂ, IsOpen U → U ⊆ unitDisc → Fhat q U ⊆ Fhat p U) ∧
    (∃ a : ℤ, ∀ p ≤ a, ∀ U : Set ℂ, IsOpen U → U ⊆ unitDisc → Fhat p U = Wext.sec U) ∧
    (∃ b : ℤ, ∀ p ≥ b, ∀ U : Set ℂ, IsOpen U → U ⊆ unitDisc →
      Fhat p U = {s ∈ Wext.sec U | ∀ u : ℂ, covMap u ∈ U \ {(0 : ℂ)} → s u = 0}) ∧
    (∀ (p : ℤ) (U : Set ℂ), IsOpen U → U ⊆ punctDisc →
      Fhat p U = {s ∈ Wext.sec U | ∀ u : ℂ, covMap u ∈ U → s u ∈ vmhs.hodge u p}) ∧
    (∀ p : ℤ, ∀ z₀ ∈ unitDisc,
      ∃ (U : Set ℂ) (r r' : ℕ) (hr : r' ≤ r) (b : Fin r → ℂ → CpxVec d),
        IsOpen U ∧ U ⊆ unitDisc ∧ z₀ ∈ U ∧
        IsLocalBasis vmhs Wext.sec U r b ∧ IsAdaptedSubbundle vmhs (Fhat p) U hr b) ∧
    (∀ k p : ℤ, ∀ z₀ ∈ unitDisc,
      ∃ (U : Set ℂ) (m : ℕ) (g : Fin m → ℂ → CpxVec d),
        IsOpen U ∧ U ⊆ unitDisc ∧ z₀ ∈ U ∧ IsLocalGrBasis vmhs Wext Fhat k p U m g)

/-- Admissibility of `vmhs` over `Δ*` formulated using Deligne's `τ`-canonical extension `𝒱̂_τ`:
quasi-unipotent monodromy, existence of the relative monodromy weight filtration `M(N, W)`, and
nice extension of the Hodge filtration to `𝒱̂_τ`. -/
def IsTauAdmissible {d : ℕ} (τ : CModZ → ℂ) (vmhs : GradedPolarizableVMHS d) : Prop :=
  (∃ e : ℕ, 0 < e ∧ ∃ m : ℕ,
    (vmhs.monodromy.toLinearMap ^ e - LinearMap.id) ^ m = 0 ∧
    ∃ M : ℤ → Submodule ℚ (RatVec d),
      IsRelativeWeightFiltration (monodromyLog vmhs.monodromy e m) vmhs.weight M) ∧
  ∃ Vhat : LogExtension vmhs,
    IsCanonicalExtension τ vmhs Vhat ∧ HasNiceHodgeExtension vmhs Vhat

/-- Question 1 (invariance form): `τ`-admissibility of a graded-polarisable variation of mixed
Hodge structure over `Δ*` does not depend on the choice of splitting `τ` of `ℂ → ℂ/ℤ`. -/
def AdmissibilityIndependentOfSplitting : Prop :=
  ∀ (d : ℕ) (vmhs : GradedPolarizableVMHS d) (τ₁ τ₂ : CModZ → ℂ),
    IsSplitting τ₁ → IsSplitting τ₂ →
    (IsTauAdmissible τ₁ vmhs ↔ IsTauAdmissible τ₂ vmhs)

/-- Question 2: for every admissible graded-polarisable variation of mixed Hodge structure over
`Δ*` and every extension of `(𝒱, ∇)` to a holomorphic vector bundle `𝒲` with logarithmic
connection over `Δ`, the Hodge filtration extends nicely to `𝒲`. -/
def ExtendsToEveryLogExtension : Prop :=
  ∀ (d : ℕ) (vmhs : GradedPolarizableVMHS d) (Wext : LogExtension vmhs),
    (∀ τ : CModZ → ℂ, IsUpperSplitting τ → IsTauAdmissible τ vmhs) →
    HasNiceHodgeExtension vmhs Wext

theorem main : AdmissibilityIndependentOfSplitting ∨ ExtendsToEveryLogExtension := by
  sorry

end OMA.S_mo_489625
