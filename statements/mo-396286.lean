import Mathlib

/-!
MathOverflow 396286
Source: https://mathoverflow.net/questions/396286/evolution-pde-in-dual-space-generalization-of-a-result-of-gelfand
Credit: @asieke

Let `Φ` be a complex Fréchet space, `A t : Φ → Φ` (`0 ≤ t ≤ T`) continuous linear operators,
strongly continuous in `t`, and `P = ∑ pⱼ xʲ` a nonconstant complex polynomial of degree `k`.

* Primal problem: `P(∂ₜ) v = A t v` on `[0,T]`, with the `k` Cauchy data `v⁽ʲ⁾(t₀)`, `j < k`.
* Dual problem: `P(-∂ₜ) u = (A t)* u` on `[0,T]`, with the `k` Cauchy data `u⁽ⁱ⁾(0)`, `i < k`,
  in `Φ'` with the weak topology.  For `P = X` this is `∂ₜ u = -(A t)* u`, `u(0) = u₀`.

The question is whether the first-order result (well-posedness passes from the primal to the dual
problem, and the dual solution operator is the adjoint of the primal one) generalises to all `P`, and
to all `P = X ^ k`, under similar assumptions and with adequate boundary conditions.

**Answer.** Yes, with one additional assumption, which is necessary as well as sufficient: for fixed
Cauchy data prescribed at time `s`, the state at time `0` of the primal solution stays bounded while
`s` runs through `[0,T]` (`BoundedInInitialTime`).  The original assumptions alone do not suffice,
already for `P = X ^ 2`.

**Sign and coefficients.** Each time derivative moved across the pairing `⟨u, v⟩` costs a minus sign,
so the transpose of `P(∂ₜ) - A t` is `P(-∂ₜ) - (A t)*`, and `pⱼ` is replaced by `(-1)ʲ pⱼ`.  The
pairing is bilinear, so the coefficients are not conjugated.

**Derivation.** For `u` with values in `Φ'` and `v` with values in `Φ` put
`B(u,v)(t) = ∑_{i,m<k} (-1)ⁱ p_{i+m+1} ⟨u⁽ⁱ⁾(t), v⁽ᵐ⁾(t)⟩`, where `pⱼ = 0` for `j > k`.
The sum telescopes: `∂ₜ B(u,v) = ⟨u, P(∂ₜ) v⟩ - ⟨P(-∂ₜ) u, v⟩`.  So `B(u,v)` is constant if `v` solves
the primal and `u` the dual equation.

* Formula and uniqueness.  Let `v` have the data `(0, ..., 0, φ)` at time `t`.  At time `t` only the
  term `i = 0`, `m = k - 1` is left, so `p_k ⟨u(t), φ⟩ = ∑ (-1)ⁱ p_{i+m+1} ⟨u⁽ⁱ⁾(0), v⁽ᵐ⁾(0)⟩`.
* Necessity.  Let `v_s` have the data `y` at time `s`.  Then `B(u,v_s)(0) = B(u,v_s)(s)` is a continuous
  function of `s ∈ [0,T]`, hence bounded.  The matrix `(p_{i+m+1})` is triangular with `p_k ≠ 0` on the
  antidiagonal, so a suitable choice of `u⁽ⁱ⁾(0)` turns `B(u,v_s)(0)` into any `f(v_s⁽ʲ⁾(0))`.
* Sufficiency.  Given data `x`, let `ℓ_s(y) = ∑ (-1)ⁱ p_{i+m+1} ⟨xᵢ, v_s⁽ᵐ⁾(0)⟩`.  If the additional
  assumption holds, the functionals `ℓ_s` on `Φᵏ` are pointwise bounded, hence equicontinuous
  (Banach-Steinhaus).  With `ℓ_r(v_s(r), ..., v_s⁽ᵏ⁻¹⁾(r)) = ℓ_s(y)` this shows that `s ↦ ℓ_s(y)` is
  continuously differentiable, and `⟨u(t), φ⟩ = p_k⁻¹ ℓ_t(0, ..., 0, φ)` solves the dual problem.
-/

open Filter Topology Set Polynomial

namespace OMA.S_mo_396286

universe u

section Generic

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- `f` has derivative `f'` at `t` relative to `[0,T]` (one-sided at the end points): the
difference quotients converge to `f'` in the topology of `F`. -/
def HasDerivOn (T : ℝ) (f : ℝ → F) (f' : F) (t : ℝ) : Prop :=
  Tendsto (fun s : ℝ => (((s - t)⁻¹ : ℝ) : ℂ) • (f s - f t)) (𝓝[Icc 0 T \ {t}] t) (𝓝 f')

/-- `d 0` is of class `C^k` on `[0,T]`, with successive derivatives `d 1, ..., d k`. -/
structure IsCkJet (T : ℝ) (k : ℕ) (d : ℕ → ℝ → F) : Prop where
  deriv : ∀ j < k, ∀ t ∈ Icc 0 T, HasDerivOn T (d j) (d (j + 1) t) t
  cont : ∀ j ≤ k, ContinuousOn (d j) (Icc 0 T)

/-- `d` lists a `C^k` function `d 0` and its derivatives up to order `k`; the function solves
`∑_{j ≤ k} c j • ∂ₜʲ u = A t u` on `[0,T]` with Cauchy data `∂ₜʲ u (t₀) = x j`, `j < k`. -/
structure IsSolutionJet (T : ℝ) (k : ℕ) (c : ℕ → ℂ) (A : ℝ → F → F) (t₀ : ℝ) (x : Fin k → F)
    (d : ℕ → ℝ → F) : Prop where
  jet : IsCkJet T k d
  eqn : ∀ t ∈ Icc 0 T, ∑ j ∈ Finset.range (k + 1), c j • d j t = A t (d 0 t)
  data : ∀ j : Fin k, d j t₀ = x j

/-- `u` is a `C^k` solution on `[0,T]` of the Cauchy problem described above. -/
def IsSolution (T : ℝ) (k : ℕ) (c : ℕ → ℂ) (A : ℝ → F → F) (t₀ : ℝ) (x : Fin k → F)
    (u : ℝ → F) : Prop :=
  ∃ d : ℕ → ℝ → F, d 0 = u ∧ IsSolutionJet T k c A t₀ x d

/-- Existence, uniqueness on `[0,T]`, and, for each fixed `t`, continuous dependence of `u(t)`
on the Cauchy data at `t₀`. -/
def WellPosedAt (T : ℝ) (k : ℕ) (c : ℕ → ℂ) (A : ℝ → F → F) (t₀ : ℝ) : Prop :=
  ∃ S : (Fin k → F) → ℝ → F,
    (∀ x, IsSolution T k c A t₀ x (S x)) ∧
    (∀ x u, IsSolution T k c A t₀ x u → EqOn u (S x) (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, Continuous fun x => S x t

/-- Pure powers, written out: `d` lists a `C^k` function `d 0` and its derivatives up to order `k`;
the function solves `∂ₜᵏ u = B t u` on `[0,T]` with Cauchy data `∂ₜʲ u (t₀) = x j`, `j < k`. -/
structure IsPowerJet (T : ℝ) (k : ℕ) (B : ℝ → F → F) (t₀ : ℝ) (x : Fin k → F)
    (d : ℕ → ℝ → F) : Prop where
  jet : IsCkJet T k d
  eqn : ∀ t ∈ Icc 0 T, d k t = B t (d 0 t)
  data : ∀ j : Fin k, d j t₀ = x j

/-- Well-posedness of `∂ₜᵏ u = B t u` with Cauchy data at `t₀`: existence, uniqueness on `[0,T]`, and
continuous dependence of `u(t)` on the data for each fixed `t`. -/
def PowerWellPosedAt (T : ℝ) (k : ℕ) (B : ℝ → F → F) (t₀ : ℝ) : Prop :=
  ∃ S : (Fin k → F) → ℝ → F,
    (∀ x, ∃ d, d 0 = S x ∧ IsPowerJet T k B t₀ x d) ∧
    (∀ x d, IsPowerJet T k B t₀ x d → EqOn (d 0) (S x) (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, Continuous fun x => S x t

/-- The Cauchy data `(0, ..., 0, φ)`: all derivatives of order `< k - 1` vanish and the derivative of
order `k - 1` is `φ`. -/
def lastData (k : ℕ) (φ : F) : Fin k → F := fun j => if (j : ℕ) + 1 = k then φ else 0

end Generic

section Dual

variable {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]

/-- The adjoint `B* : Φ' → Φ'`, `⟨B* f, φ⟩ = ⟨f, B φ⟩`. -/
noncomputable def adjointOp (B : Φ →L[ℂ] Φ) (f : WeakDual ℂ Φ) : WeakDual ℂ Φ :=
  StrongDual.toWeakDual ((WeakDual.toStrongDual f).comp B)

/-- Well-posedness of `P(∂ₜ) v = A t v` in `Φ` with Cauchy data at `t₀`. -/
def PrimalWellPosedAt (P : ℂ[X]) (T : ℝ) (A : ℝ → Φ →L[ℂ] Φ) (t₀ : ℝ) : Prop :=
  WellPosedAt T P.natDegree P.coeff (fun t φ => A t φ) t₀

/-- `u` solves `P(-∂ₜ) u = (A t)* u` in the weak dual, with Cauchy data `x` at time `0`. -/
def IsDualSolution (P : ℂ[X]) (T : ℝ) (A : ℝ → Φ →L[ℂ] Φ)
    (x : Fin P.natDegree → WeakDual ℂ Φ) (u : ℝ → WeakDual ℂ Φ) : Prop :=
  IsSolution T P.natDegree (fun j => (-1) ^ j * P.coeff j) (fun t => adjointOp (A t)) 0 x u

/-- Well-posedness of the dual problem with Cauchy data at time `0`. -/
def DualWellPosed (P : ℂ[X]) (T : ℝ) (A : ℝ → Φ →L[ℂ] Φ) : Prop :=
  WellPosedAt T P.natDegree (fun j => (-1) ^ j * P.coeff j) (fun t => adjointOp (A t)) 0

/-- **The additional assumption.** For fixed Cauchy data `y`, the states at time `0` of the primal
solutions having data `y` at time `s` stay (scalarly) bounded when the initial time `s` runs through
`[0,T]`. This is a condition on the primal problem only. -/
def BoundedInInitialTime (P : ℂ[X]) (T : ℝ) (A : ℝ → Φ →L[ℂ] Φ) : Prop :=
  ∀ (y : Fin P.natDegree → Φ) (f : Φ →L[ℂ] ℂ) (j : Fin P.natDegree), ∃ C : ℝ,
    ∀ s ∈ Icc 0 T, ∀ d : ℕ → ℝ → Φ,
      IsSolutionJet T P.natDegree P.coeff (fun t φ => A t φ) s y d → ‖f (d j 0)‖ ≤ C

/-- `R t m φ = v⁽ᵐ⁾(0)`, `m < k`, where `v` is the solution of `P(∂ₜ) v = A t v` with Cauchy data
`(0, ..., 0, φ)` at time `t`. For `P = X` this is the map `Q_t^0` of the source. -/
def IsBackwardPropagator (P : ℂ[X]) (T : ℝ) (A : ℝ → Φ →L[ℂ] Φ)
    (R : ℝ → Fin P.natDegree → Φ →L[ℂ] Φ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ φ, ∃ d : ℕ → ℝ → Φ,
    IsSolutionJet T P.natDegree P.coeff (fun t φ => A t φ) t (lastData P.natDegree φ) d ∧
      ∀ m, R t m φ = d m 0

end Dual

/-- The transfer statement with only the hypotheses listed in the question: for all Fréchet
spaces and all strongly continuous families `A`, if the primal problem is well posed for each
initial time `t₀ ∈ [0,T]`, then the dual problem is well posed. -/
def LiteralTransfer (P : ℂ[X]) : Prop :=
  ∀ (Φ : Type) [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
    [ContinuousSMul ℂ Φ] [T2Space Φ] [CompleteSpace Φ]
    (p : ℕ → Seminorm ℂ Φ) (_ : WithSeminorms p)
    (T : ℝ) (_ : 0 < T) (A : ℝ → Φ →L[ℂ] Φ)
    (_ : ∀ φ, ContinuousOn (fun t => A t φ) (Icc 0 T))
    (_ : ∀ t₀ ∈ Icc 0 T, PrimalWellPosedAt P T A t₀),
    DualWellPosed P T A

/-- **The generalisation of the first-order result.** `Φ` is a Fréchet space, `A` is strongly
continuous on `[0,T]`, and the primal problem is well posed for every initial time `t₀ ∈ [0,T]`.

1. *All nonconstant `P`.* The dual problem `P(-∂ₜ) u = (A t)* u`, `u⁽ⁱ⁾(0) = x i` (`i < k`), is well
   posed in the weak dual if and only if the primal states at time `0` are bounded in the initial
   time. Its solution is `u(t) = p_k⁻¹ ∑_{i,m<k} (-1)ⁱ p_{i+m+1} (R t m)* (x i)`.
2. *All pure powers `X ^ k`, `k ≥ 1`.* The primal problem is `∂ₜᵏ v = A t v`, the dual problem is
   `∂ₜᵏ u = (-1)ᵏ (A t)* u`, the criterion is the same, and the solution is
   `u(t) = ∑_{i<k} (-1)ⁱ (R t (k-1-i))* (x i)`. For `k = 1` this is `u(t) = (Q_t^0)* u₀`.
3. *The additional assumption cannot be dropped.* With the original assumptions only, the transfer
   is false for `P = X ^ 2`. -/
theorem main :
    (∀ P : ℂ[X], 0 < P.natDegree →
      ∀ (Φ : Type u) [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
        [ContinuousSMul ℂ Φ] [T2Space Φ] [CompleteSpace Φ]
        (p : ℕ → Seminorm ℂ Φ) (_ : WithSeminorms p)
        (T : ℝ) (_ : 0 < T) (A : ℝ → Φ →L[ℂ] Φ)
        (_ : ∀ φ, ContinuousOn (fun t => A t φ) (Icc 0 T))
        (_ : ∀ t₀ ∈ Icc 0 T, PrimalWellPosedAt P T A t₀),
        (DualWellPosed P T A ↔ BoundedInInitialTime P T A) ∧
        ∃ R : ℝ → Fin P.natDegree → Φ →L[ℂ] Φ, IsBackwardPropagator P T A R ∧
          ∀ x u, IsDualSolution P T A x u → ∀ t ∈ Icc 0 T,
            u t = P.leadingCoeff⁻¹ • ∑ i : Fin P.natDegree, ∑ m : Fin P.natDegree,
              ((-1 : ℂ) ^ (i : ℕ) * P.coeff (i + m + 1)) • adjointOp (R t m) (x i)) ∧
    (∀ k : ℕ, 0 < k →
      ∀ (Φ : Type u) [AddCommGroup Φ] [Module ℂ Φ] [UniformSpace Φ] [IsUniformAddGroup Φ]
        [ContinuousSMul ℂ Φ] [T2Space Φ] [CompleteSpace Φ]
        (p : ℕ → Seminorm ℂ Φ) (_ : WithSeminorms p)
        (T : ℝ) (_ : 0 < T) (A : ℝ → Φ →L[ℂ] Φ)
        (_ : ∀ φ, ContinuousOn (fun t => A t φ) (Icc 0 T))
        (_ : ∀ t₀ ∈ Icc 0 T, PowerWellPosedAt T k (fun t φ => A t φ) t₀),
        (PowerWellPosedAt T k (fun t f => (-1 : ℂ) ^ k • adjointOp (A t) f) 0 ↔
          ∀ (y : Fin k → Φ) (f : Φ →L[ℂ] ℂ) (j : Fin k), ∃ C : ℝ, ∀ s ∈ Icc 0 T,
            ∀ d : ℕ → ℝ → Φ, IsPowerJet T k (fun t φ => A t φ) s y d → ‖f (d j 0)‖ ≤ C) ∧
        ∃ R : ℝ → Fin k → Φ →L[ℂ] Φ,
          (∀ t ∈ Icc 0 T, ∀ φ, ∃ d : ℕ → ℝ → Φ,
            IsPowerJet T k (fun t φ => A t φ) t (lastData k φ) d ∧ ∀ m, R t m φ = d m 0) ∧
          ∀ (x : Fin k → WeakDual ℂ Φ) (d : ℕ → ℝ → WeakDual ℂ Φ),
            IsPowerJet T k (fun t f => (-1 : ℂ) ^ k • adjointOp (A t) f) 0 x d →
            ∀ t ∈ Icc 0 T,
              d 0 t = ∑ i : Fin k, (-1 : ℂ) ^ (i : ℕ) • adjointOp (R t i.rev) (x i)) ∧
    ¬ LiteralTransfer (X ^ 2) := by
  sorry

end OMA.S_mo_396286
