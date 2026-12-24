import Mathlib

/-!
# Comparison Weil height and size

Source: https://mathoverflow.net/questions/489081

Let `K / F_q(T)` be a finite extension and `α ∈ K`. Let `Ω` be the completion of an algebraic
closure of `F_q((1/T))` for the topology induced by the valuation `-deg` of `F_q((1/T))`, and
continue denoting by `deg` the continuation. Define the size `s(α)` of `α` by
`s(α) = max(deg(α'), deg(δ))`, where `α'` runs over the conjugates of `α` in `Ω` and `δ` is
the monic polynomial in `F_q[T]` of least degree such that `δ * α` belongs to the integral
closure of `F_q[T]` in `K`.

Denoting by `h(α)` the logarithmic Weil height of `α`, the question asks whether there exist
positive constants `c₁` and `c₂` such that for all `α ∈ \overline{F_q(T)}`,
`c₁ * s(α) ≤ h(α) ≤ c₂ * s(α)`.
-/

namespace OMA.S_mo_489081

open scoped Polynomial NNReal WithZero RatFunc

noncomputable section

/-- Classical decidable equality on `F(T)`, scoped to this namespace for `RatFunc.CompletionAtInfty`. -/
scoped instance instDecidableEqRatFunc (F : Type*) [Field F] : DecidableEq (RatFunc F) :=
  Classical.decEq _

/-- Exponential embedding `ℤᵐ⁰ →*₀ ℝ≥0` sending `exp k` to `2 ^ k`, turning the additive
valuation `-deg` at infinity into a rank-one multiplicative norm with `logb 2 ‖x‖ = deg(x)`. -/
def zpow2Hom : ℤᵐ⁰ →*₀ ℝ≥0 where
  toFun
    | 0 => 0
    | (x : Multiplicative ℤ) => (2 : ℝ≥0) ^ (Multiplicative.toAdd x)
  map_zero' := rfl
  map_one' := by
    change (2 : ℝ≥0) ^ (0 : ℤ) = 1
    simp
  map_mul' a b := by
    cases a with
    | zero => simp
    | coe a =>
      cases b with
      | zero => simp
      | coe b =>
        change (2 : ℝ≥0) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) =
          (2 : ℝ≥0) ^ (Multiplicative.toAdd a) * (2 : ℝ≥0) ^ (Multiplicative.toAdd b)
        exact zpow_add₀ (by norm_num) _ _

/-- The local field `F((1/T))`, the completion of `F(T)` at the valuation at infinity `-deg`. -/
abbrev InftyField (F : Type*) [Field F] :=
  RatFunc.CompletionAtInfty F

/-- The valuation at infinity on `F((1/T))` has rank one, normalized so that `‖x‖ = 2 ^ deg(x)`. -/
scoped instance instRankOneInftyField (F : Type*) [Field F] :
    Valuation.RankOne (Valued.v : Valuation (InftyField F) ℤᵐ⁰) where
  hom' := zpow2Hom.comp MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := by
    intro a b hab
    have hlt : MonoidWithZeroHom.ValueGroup₀.embedding a <
        MonoidWithZeroHom.ValueGroup₀.embedding b :=
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono hab
    show zpow2Hom (MonoidWithZeroHom.ValueGroup₀.embedding a) <
      zpow2Hom (MonoidWithZeroHom.ValueGroup₀.embedding b)
    generalize MonoidWithZeroHom.ValueGroup₀.embedding a = x at hlt ⊢
    generalize MonoidWithZeroHom.ValueGroup₀.embedding b = y at hlt ⊢
    cases x with
    | zero =>
      cases y with
      | zero => exact (lt_irrefl _ hlt).elim
      | coe y =>
        show (0 : ℝ≥0) < (2 : ℝ≥0) ^ (Multiplicative.toAdd y)
        exact zpow_pos (by norm_num) _
    | coe x =>
      cases y with
      | zero => exact (not_lt_of_ge zero_le hlt).elim
      | coe y =>
        show (2 : ℝ≥0) ^ (Multiplicative.toAdd x) < (2 : ℝ≥0) ^ (Multiplicative.toAdd y)
        have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y :=
          WithZero.coe_lt_coe.mp hlt
        exact zpow_right_strictMono₀ (by norm_num : (1 : ℝ≥0) < 2) hxy
  exists_val_nontrivial := by
    refine ⟨algebraMap (RatFunc F) (InftyField F) RatFunc.X, ?_, ?_⟩
    · rw [RatFunc.valuedCompletionAtInfty.def]
      change (RatFunc.inftyValued F).extensionValuation
        (@UniformSpace.Completion.coe' (RatFunc F) (RatFunc.inftyValued F).toUniformSpace
          RatFunc.X) ≠ 0
      rw [@Valued.extensionValuation_apply_coe (RatFunc F) _ ℤᵐ⁰ _ (RatFunc.inftyValued F),
        RatFunc.inftyValued.def, ← RatFunc.inftyValuation_apply, RatFunc.inftyValuation.X]
      exact WithZero.coe_ne_zero
    · rw [RatFunc.valuedCompletionAtInfty.def]
      change (RatFunc.inftyValued F).extensionValuation
        (@UniformSpace.Completion.coe' (RatFunc F) (RatFunc.inftyValued F).toUniformSpace
          RatFunc.X) ≠ 1
      rw [@Valued.extensionValuation_apply_coe (RatFunc F) _ ℤᵐ⁰ _ (RatFunc.inftyValued F),
        RatFunc.inftyValued.def, ← RatFunc.inftyValuation_apply, RatFunc.inftyValuation.X]
      intro h
      have h1 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp h)
      omega

/-- Non-archimedean nontrivially normed field structure on `F((1/T))`. -/
scoped instance instNontriviallyNormedFieldInftyField (F : Type*) [Field F] :
    NontriviallyNormedField (InftyField F) :=
  Valued.toNontriviallyNormedField (InftyField F) ℤᵐ⁰

/-- Ultrametric distance on `F((1/T))`. -/
scoped instance instIsUltrametricDistInftyField (F : Type*) [Field F] :
    IsUltrametricDist (InftyField F) :=
  ⟨fun x y z => by
    refine (Valuation.norm_add_le
      (Valued.v : Valuation (InftyField F) ℤᵐ⁰) (x - y) (y - z)).trans_eq' ?_
    simp only [sub_add_sub_cancel]
    rfl⟩

/-- `F((1/T))` is complete with respect to the valuation at infinity. -/
scoped instance instCompleteSpaceInftyField (F : Type*) [Field F] :
    CompleteSpace (InftyField F) :=
  @UniformSpace.Completion.completeSpace (RatFunc F) (RatFunc.inftyValued F).toUniformSpace

/-- Algebraic closure of `F((1/T))`, endowed with the unique spectral norm extending `-deg`. -/
abbrev AlgClInfty (F : Type*) [Field F] :=
  AlgebraicClosure (InftyField F)

scoped instance instNormedFieldAlgClInfty (F : Type*) [Field F] :
    NormedField (AlgClInfty F) :=
  spectralNorm.normedField (InftyField F) (AlgClInfty F)

scoped instance instIsUltrametricDistAlgClInfty (F : Type*) [Field F] :
    IsUltrametricDist (AlgClInfty F) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := InftyField F) (L := AlgClInfty F))

scoped instance instValuedAlgClInfty (F : Type*) [Field F] :
    Valued (AlgClInfty F) ℝ≥0 :=
  NormedField.toValued

/-- `Ω`: the completion of an algebraic closure of `F((1/T))` with respect to the topology
induced by the unique continuation of the valuation `-deg`. -/
abbrev Omega (F : Type*) [Field F] :=
  UniformSpace.Completion (AlgClInfty F)

/-- The canonical algebra structure of `Ω` over `F(T)` via `F(T) → F((1/T)) → AlgClInfty → Ω`. -/
scoped instance instAlgebraRatFuncOmega (F : Type*) [Field F] :
    Algebra (RatFunc F) (Omega F) :=
  ((UniformSpace.Completion.coeRingHom : AlgClInfty F →+* Omega F).comp
    ((algebraMap (InftyField F) (AlgClInfty F)).comp
      (algebraMap (RatFunc F) (InftyField F)))).toAlgebra

/-- The continuation of `deg` to `Ω` (for nonzero elements), given by `log₂ ‖x‖`. -/
def degOmega {F : Type*} [Field F] (x : Omega F) : ℝ :=
  Real.logb 2 ‖x‖

/-- The least degree of a monic polynomial `δ ∈ F[T]` such that `δ * α` is integral over `F[T]`
(equivalently, belongs to the integral closure of `F[T]` in any finite extension `K / F(T)`
containing `α`). -/
def denomDeg {F : Type*} [Field F] (α : AlgebraicClosure (RatFunc F)) : ℕ :=
  sInf {n : ℕ | ∃ δ : F[X], δ.Monic ∧ δ.natDegree = n ∧
    IsIntegral F[X] (algebraMap F[X] (AlgebraicClosure (RatFunc F)) δ * α)}

/-- The size `s(α) = max(sup_{α'} deg(α'), deg(δ))`, where `α'` runs over the conjugates of `α`
in `Ω` (the roots of the minimal polynomial of `α` over `F(T)` in `Ω`, with `deg(0) = -∞`
contributing nothing above `deg(δ) ≥ 0`). -/
def size {F : Type*} [Field F] (α : AlgebraicClosure (RatFunc F)) : ℝ :=
  sSup ({r : ℝ | ∃ β : Omega F, β ≠ 0 ∧
      Polynomial.aeval β (minpoly (RatFunc F) α) = 0 ∧ r = degOmega β} ∪
    {(denomDeg α : ℝ)})

/-- The absolute logarithmic Weil height `h(α)` on `\overline{F(T)}`. By the non-archimedean
Gauss lemma over `F(T)`, if `Q(X) = ∑_{j=0}^d a_j X^j ∈ F[T][X]` is a primitive irreducible
polynomial vanishing at `α`, then
`h(α) = (1 / d) * max_{0 ≤ j ≤ d} deg(a_j) = (1 / d) * (deg(a_d) + ∑_i max(0, deg(α_i)))`. -/
def weilHeight {F : Type*} [Field F] (α : AlgebraicClosure (RatFunc F)) : ℝ :=
  sInf {h : ℝ | ∃ Q : (F[X])[X], Q.IsPrimitive ∧ Irreducible Q ∧
    Polynomial.aeval α (Q.map (algebraMap F[X] (RatFunc F))) = 0 ∧
    h = (((Finset.range (Q.natDegree + 1)).sup (fun j => (Q.coeff j).natDegree) : ℕ) : ℝ) /
      (Q.natDegree : ℝ)}

/-- **MathOverflow #489081**: For every finite field `F_q`, do there exist positive constants
`c₁` and `c₂` such that `c₁ * s(α) ≤ h(α) ≤ c₂ * s(α)` for all `α ∈ \overline{F_q(T)}`? -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F],
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ α : AlgebraicClosure (RatFunc F),
          c₁ * size α ≤ weilHeight α ∧ weilHeight α ≤ c₂ * size α := by
  sorry

end

end OMA.S_mo_489081
