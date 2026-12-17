import Mathlib

/-!
# Relationship between canonical commutation relations and projective unitary representations

Source: https://mathoverflow.net/questions/357575

Let `V` be a real vector space and `H` a nontrivial complex Hilbert space. We define the
projective unitary group `PU(H) = U(H) / S^1` equipped with the quotient of the strong
operator topology (SOT) on `U(H)`.

We formalize and resolve both regimes asked in MO 357575:
1. **Without continuity (negative)**: There exist a real vector space `V = ℝ × ℝ`, a nontrivial
   complex Hilbert space `H = ℓ²(ℝ × ℝ)`, and a projective unitary representation
   `φ : Multiplicative V →* PU(H)` that does not lift to any family `W : V → U(H)` satisfying
   `W(f) W(g) = exp(i ω(f, g)) W(g) W(f)` for any `ℝ`-bilinear alternating form `ω` on `V`.
2. **With ray-wise SOT continuity (positive, general `V`)**: For every real vector space `V`,
   every nontrivial complex Hilbert space `H`, and every projective unitary representation
   `φ : Multiplicative V →* PU(H)` continuous along every real line `t ↦ φ(t • f)`, there exists
   a *unique* alternating `ℝ`-bilinear form `ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` admitting a Weyl CCR lift
   `W : V → U(H)` of `φ`, i.e., satisfying `puProj H (W f) = φ (ofAdd f)`, `W(-f) = star (W f)`,
   `W(f) W(g) = exp(i ω(f, g) / 2) W(f + g)`, `W(f) W(g) = exp(i ω(f, g)) W(g) W(f)`, and
   ray-wise SOT continuity `t ↦ W(t • f) ξ` for all `f ∈ V, ξ ∈ H`.
3. **Finite-dimensional continuity**: If moreover `V` is finite-dimensional (with its standard
   topology), the Weyl CCR lift `W` is globally SOT-continuous (`f ↦ W(f) ξ` continuous for all
   `ξ ∈ H`).
-/

namespace OMA.S_mo_357575

noncomputable section

/-- Central embedding of the unit circle `S^1` as scalar unitary operators on `H`. -/
def centralCircleHom (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Circle →* unitary (H →L[ℂ] H) where
  toFun z :=
    ⟨(z : ℂ) • ContinuousLinearMap.id ℂ H, by
      have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
      have hz2 : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
        simp
      have hz1 : starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := by rwa [mul_comm]
      have hadj_id : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ H) =
          ContinuousLinearMap.id ℂ H := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact star_one (H →L[ℂ] H)
      constructor <;> ext ξ
      · simp [ContinuousLinearMap.star_eq_adjoint, hadj_id, smul_smul, hz2]
      · simp [ContinuousLinearMap.star_eq_adjoint, hadj_id, smul_smul, hz1]⟩
  map_one' := by ext ξ; simp
  map_mul' z w := by
    ext ξ
    change ((z : ℂ) * (w : ℂ)) • ξ = (z : ℂ) • (w : ℂ) • ξ
    exact mul_smul (z : ℂ) (w : ℂ) ξ

/-- The central subgroup `S^1 · Id ⊆ U(H)`. -/
def centralCircle (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Subgroup (unitary (H →L[ℂ] H)) :=
  (centralCircleHom H).range

instance centralCircle_normal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : (centralCircle H).Normal where
  conj_mem := by
    rintro _ ⟨z, rfl⟩ u
    refine ⟨z, ?_⟩
    symm
    ext ξ
    have hu : (u : H →L[ℂ] H) * ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 1 := by
      exact_mod_cast mul_inv_cancel u
    calc ((u * centralCircleHom H z * u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ
        = (u : H →L[ℂ] H) ((z : ℂ) • ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ) := rfl
      _ = (z : ℂ) • (((u : H →L[ℂ] H) * ((u⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) ξ) := by
          rw [map_smul]; rfl
      _ = (z : ℂ) • ξ := by rw [hu]; rfl

/-- The projective unitary group `PU(H) = U(H) / S^1`. -/
abbrev PU (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  unitary (H →L[ℂ] H) ⧸ centralCircle H

/-- Canonical quotient homomorphism `U(H) →* PU(H)`. -/
def puProj (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    unitary (H →L[ℂ] H) →* PU H :=
  QuotientGroup.mk' (centralCircle H)

/-- Strong operator topology (pointwise norm convergence) on `U(H)`. -/
def unitarySOT (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    TopologicalSpace (unitary (H →L[ℂ] H)) :=
  TopologicalSpace.induced (fun u (ξ : H) => (u : H →L[ℂ] H) ξ) Pi.topologicalSpace

/-- Quotient of the strong operator topology on `PU(H) = U(H) / S^1`. -/
def puSOT (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    TopologicalSpace (PU H) :=
  @TopologicalSpace.coinduced _ _ (puProj H) (unitarySOT H)

/-- A projective unitary representation `φ : V → PU(H)` is ray-wise SOT-continuous if
`t ↦ φ(t • f)` is continuous in `puSOT H` for every `f ∈ V`. -/
def IsRaySOTContinuous {V : Type*} [AddCommGroup V] [Module ℝ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : Multiplicative V →* PU H) : Prop :=
  letI := puSOT H
  ∀ f : V, Continuous (fun t : ℝ => φ (Multiplicative.ofAdd (t • f)))

/-- Predicate that an `ℝ`-bilinear form `ω` on `V` is alternating (`ω(f, f) = 0`, hence
antisymmetric `ω(g, f) = -ω(f, g)`). -/
def IsAlternating {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : V, ω f f = 0

/-- A unitary family `W : V → U(H)` satisfies the Weyl CCR relations for `(V, ω)` and lifts `φ`. -/
def IsWeylLift {V : Type*} [AddCommGroup V] [Module ℝ V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : Multiplicative V →* PU H) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (W : V → unitary (H →L[ℂ] H)) : Prop :=
  (∀ f, puProj H (W f) = φ (Multiplicative.ofAdd f)) ∧
  (∀ f, W (-f) = star (W f)) ∧
  (∀ f g, ((W f * W g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
    Complex.exp (Complex.I * ((ω f g / 2 : ℝ) : ℂ)) • (W (f + g) : H →L[ℂ] H)) ∧
  (∀ f g, ((W f * W g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
    Complex.exp (Complex.I * (ω f g : ℂ)) • ((W g * W f : unitary (H →L[ℂ] H)) : H →L[ℂ] H))

end

universe u v

/-- Complete resolution of MO 357575 across discontinuous, ray-wise SOT-continuous, and
finite-dimensional regimes. -/
theorem main :
    -- (1) Without continuity, not every projective unitary representation arises from CCR(V, ω).
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
       (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
       (_ : Nontrivial H) (φ : Multiplicative V →* PU H),
       ∀ (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (W : V → unitary (H →L[ℂ] H)),
         IsAlternating ω →
         (∀ f, puProj H (W f) = φ (Multiplicative.ofAdd f)) →
         ¬ ∀ f g, ((W f * W g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
             Complex.exp (Complex.I * (ω f g : ℂ)) •
               ((W g * W f : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) ∧
    -- (2) Under ray-wise SOT continuity, every projective unitary representation on any real
    -- vector space V and nontrivial Hilbert space H arises from CCR(V, ω) for a unique
    -- alternating ℝ-bilinear form ω, with a ray-wise SOT-continuous (regular) Weyl lift W.
    (∀ (V : Type u) [AddCommGroup V] [Module ℝ V]
       (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
       (φ : Multiplicative V →* PU H),
       IsRaySOTContinuous φ →
       ∃! ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
         IsAlternating ω ∧
         ∃ W : V → unitary (H →L[ℂ] H),
           IsWeylLift φ ω W ∧
           ∀ (f : V) (ξ : H), Continuous (fun t : ℝ => (W (t • f) : H →L[ℂ] H) ξ)) ∧
    -- (3) When V is finite-dimensional (with its canonical Euclidean topology), W is moreover
    -- globally SOT-continuous on V.
    (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
       (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
       (φ : Multiplicative V →* PU H),
       IsRaySOTContinuous φ →
       ∃! ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
         IsAlternating ω ∧
         ∃ W : V → unitary (H →L[ℂ] H),
           IsWeylLift φ ω W ∧
           ∀ ξ : H, Continuous (fun f : V => (W f : H →L[ℂ] H) ξ)) := by
  sorry

end OMA.S_mo_357575
