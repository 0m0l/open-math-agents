import Mathlib

/-!
# Characterization of the Schwartz-Harish-Chandra algebra and S' = S in cuspidal corank 1

Source: https://arxiv.org/abs/1804.00336 (Section 3, Corollary `1` part (2) and the following
Lemma `S' = S` in `main.tex`).

Statement: In the cuspidal corank 1 setting, let `V` be a finite-dimensional `ℂ`-vector space
(representing the `K`-fixed subspace `V^K`), let `W ≤ V` be a proper nonzero subspace
(representing `W_c ⊂ V_c`), and let `c : ℝ` satisfy `1 < c` (so `c ≠ 0, 1, -1`, `c⁻¹ ≠ c`,
`c⁻¹ ≠ 1`, `|c⁻¹| < 1`). Let `Φ : Matrix (Fin n) (Fin n) (RatFunc ℂ)` represent the normalized
intertwining operator `Φ̃(z) : V_z → V_{z⁻¹}` satisfying the functional equation
`Φ(z⁻¹) * Φ(z) = 1`, regular on `ℂˣ \ {c}`, having at most a simple pole at `z = c` with
`ker (res_{z=c} Φ) = W`, and such that `Φ(z⁻¹) = Φ(z)⁻¹` is regular at `z = c` with
`im (Φ(c⁻¹)) = W` (note: in the paper `Φ(z) = ((1 - z)/(1 - c z⁻¹)) I(z)` turns `I(c)` into
the residue of `Φ` at `c`, and `Φ(z⁻¹) Φ(z) = 1` implies `im (res_{z=c} Φ) ⊆ ker (Φ(c⁻¹))`).

Define the algebra `J_σ` as the set of rational matrix-valued functions
`h : Matrix (Fin n) (Fin n) (RatFunc ℂ)` such that:
- `h` is regular at every `z ∈ ℂˣ \ {c}`,
- `h(z⁻¹) = Φ(z) h(z) Φ(z)⁻¹` (equivalently `h(z) = Φ(z⁻¹) h(z⁻¹) Φ(z)`),
- `(z - c) h(z)` is regular at `z = c`, and
- the residue `R = ((z - c) h(z))(c)` maps `V → W` and vanishes on `W` (i.e. `R ∈ Hom(V/W, W)`).

We prove:
1. (Corollary 1(2), necessity & algebra structure) `J_σ` is a `ℂ`-subalgebra of `M_n(ℂ(z))`
   containing the identity, and EVERY `h ∈ M_n(ℂ(z))` regular on `ℂˣ \ {c}` (in fact even
   just regular on `{z ∈ ℂˣ | ‖z‖ ≤ 1}`!) satisfying `h(z⁻¹) = Φ(z) h(z) Φ(z)⁻¹` automatically:
   - is regular on all of `ℂˣ \ {c}`,
   - has `(z - c) h(z)` regular at `z = c`, and
   - has residue `((z - c) h(z))(c)` satisfying `im ⊆ W` and `W ⊆ ker` (i.e. lies in `Hom(V/W, W)`).
2. (Lemma `S' = S` core — correcting the minor `r(z)` vs `r(z⁻¹)` typo in `main.tex`)
   For EVERY linear map `E ∈ Hom(V/W, W)` (`∀ v, E v ∈ W` and `∀ w ∈ W, E w = 0`), choosing
   `r(z) = ((z - c⁻¹)^2 / (z - c)) • E` and setting `h(z) = r(z) + Φ(z⁻¹) r(z⁻¹) Φ(z)` yields
   an element `h ∈ J_σ` with exact residue `((z - c) h(z))(c) = (c - c⁻¹)^2 • E`.
   Consequently, if `S_c` denotes the module of vector-valued rational functions regular on `ℂˣ`,
   and `S'` denotes those regular on `ℂˣ \ {c}` with `(z - c) f(z)` regular at `c` and
   `((z - c) f(z))(c) ∈ W`, then `S' = S_c + J_σ · S_c` (in fact `J_σ · S_c = S'` since `1 ∈ J_σ`)!
3. (Non-vacuity instance) For `n = 2`, `c > 1`, `W = span {e₂}`, the explicit operator
   `Φ(z) = diag((1 - c z)/(z - c), 1)` satisfies all hypotheses of Parts 1 and 2, with a
   concrete `h ∈ J_σ` having a genuine nonzero pole at `z = c`.

Conventions mapped to Mathlib:
- `RatFunc ℂ` is the field of rational functions `ℂ(z)`.
- `IsRegAt f a` means `∃ p q : Polynomial ℂ, q.eval a ≠ 0 ∧ f = algebraMap _ _ p / algebraMap _ _ q`.
- `evalAt f a` is the well-defined value `p.eval a / q.eval a` when `IsRegAt f a` (and `0` otherwise).
- `invZ : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ` is the involution `z ↦ z⁻¹` (`RatFunc.X ↦ RatFunc.X⁻¹`).
- Not stated: the `p`-adic group `G`, smooth representation theory, Bernstein decomposition,
  and Harish-Chandra's proof of Claim `S2` (taken as hypotheses on `Φ`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_1804_00336

/-- Regularity of a rational function `f ∈ ℂ(z)` at `a ∈ ℂ`. -/
def IsRegAt (f : RatFunc ℂ) (a : ℂ) : Prop :=
  ∃ p q : Polynomial ℂ, q.eval a ≠ 0 ∧ f = algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
    algebraMap (Polynomial ℂ) (RatFunc ℂ) q

/-- Value of a rational function `f ∈ ℂ(z)` at `a ∈ ℂ` (meaningful when `IsRegAt f a`). -/
noncomputable def evalAt (f : RatFunc ℂ) (a : ℂ) : ℂ :=
  by classical
     exact if h : IsRegAt f a then
       (Classical.choose h).eval a / (Classical.choose (Classical.choose_spec h)).eval a
     else 0

/-- Matrix regularity at `a ∈ ℂ`. -/
def MatRegAt {n : ℕ} (A : Matrix (Fin n) (Fin n) (RatFunc ℂ)) (a : ℂ) : Prop :=
  ∀ i j : Fin n, IsRegAt (A i j) a

/-- Matrix evaluation at `a ∈ ℂ`. -/
noncomputable def matEvalAt {n : ℕ} (A : Matrix (Fin n) (Fin n) (RatFunc ℂ)) (a : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => evalAt (A i j) a

/-- Vector regularity at `a ∈ ℂ`. -/
def VecRegAt {n : ℕ} (v : Fin n → RatFunc ℂ) (a : ℂ) : Prop :=
  ∀ i : Fin n, IsRegAt (v i) a

/-- Vector evaluation at `a ∈ ℂ`. -/
noncomputable def vecEvalAt {n : ℕ} (v : Fin n → RatFunc ℂ) (a : ℂ) : Fin n → ℂ :=
  fun i => evalAt (v i) a

/-- Rational substitution `z ↦ z⁻¹` on `ℂ(z)` via `p(z) / q(z) ↦ p(z⁻¹) / q(z⁻¹)`. -/
noncomputable def invZPoly : Polynomial ℂ →ₐ[ℂ] RatFunc ℂ :=
  Polynomial.aeval (RatFunc.X⁻¹ : RatFunc ℂ)

/-- The `ℂ`-algebra endomorphism `z ↦ z⁻¹` of `ℂ(z)`. -/
noncomputable def invZ : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ :=
  RatFunc.liftAlgHom invZPoly (by
    intro q hq
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro hzero
    let _inst : Invertible (RatFunc.X⁻¹ : RatFunc ℂ) := invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
    have hinv : (⅟(RatFunc.X⁻¹ : RatFunc ℂ)) = RatFunc.X := by
      simp [invOf_eq_inv]
    have hrev := Polynomial.eval₂_reverse_mul_pow (algebraMap ℂ (RatFunc ℂ)) (RatFunc.X⁻¹ : RatFunc ℂ) q
    rw [hinv] at hrev
    have hzero' : Polynomial.eval₂ (algebraMap ℂ (RatFunc ℂ)) (RatFunc.X⁻¹ : RatFunc ℂ) q = 0 := hzero
    rw [hzero', mul_eq_zero] at hrev
    rcases hrev with h1 | h2
    · have hmap : ∀ r : Polynomial ℂ,
          Polynomial.eval₂ (algebraMap ℂ (RatFunc ℂ)) (RatFunc.X : RatFunc ℂ) r =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) r := fun r => by
        induction r using Polynomial.induction_on' with
        | add a b ha hb => rw [Polynomial.eval₂_add, map_add, ha, hb]
        | monomial k c =>
          rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            RatFunc.algebraMap_C, RatFunc.algebraMap_X]
          rfl
      have h1' : algebraMap (Polynomial ℂ) (RatFunc ℂ) q.reverse = 0 := (hmap q.reverse).symm.trans h1
      have hrev0 : q.reverse = 0 :=
        (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)) (by simpa using h1')
      exact hq0 (Polynomial.reverse_eq_zero.mp hrev0)
    · exact pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero) h2)

/-- Entrywise substitution `z ↦ z⁻¹` on rational matrices. -/
noncomputable def matInvZ {n : ℕ} (A : Matrix (Fin n) (Fin n) (RatFunc ℂ)) :
    Matrix (Fin n) (Fin n) (RatFunc ℂ) :=
  fun i j => invZ (A i j)

/-- The linear factor `z - a` in `ℂ(z)`. -/
noncomputable def linFac (a : ℂ) : RatFunc ℂ :=
  RatFunc.X - algebraMap ℂ (RatFunc ℂ) a

/-- Main theorem: Corollary 1(2), Lemma `S' = S`, and explicit non-vacuous `2 × 2` realization
from arXiv:1804.00336. -/
theorem main :
    (∀ (n : ℕ) (W : Submodule ℂ (Fin n → ℂ)) (c : ℝ), 1 < c →
      ∀ (Φ : Matrix (Fin n) (Fin n) (RatFunc ℂ)),
        matInvZ Φ * Φ = 1 →
        Φ * matInvZ Φ = 1 →
        (∀ z : ℂ, z ≠ 0 → z ≠ (c : ℂ) → MatRegAt Φ z) →
        MatRegAt (linFac (c : ℂ) • Φ) (c : ℂ) →
        MatRegAt (matInvZ Φ) (c : ℂ) →
        (∀ v : Fin n → ℂ, Matrix.mulVec (matEvalAt (matInvZ Φ) (c : ℂ)) v ∈ W) →
        (∀ w ∈ W, Matrix.mulVec (matEvalAt (linFac (c : ℂ) • Φ) (c : ℂ)) w = 0) →
        let Jσ : Set (Matrix (Fin n) (Fin n) (RatFunc ℂ)) :=
          {h | (∀ z : ℂ, z ≠ 0 → z ≠ (c : ℂ) → MatRegAt h z) ∧
               matInvZ h = Φ * h * matInvZ Φ ∧
               MatRegAt (linFac (c : ℂ) • h) (c : ℂ) ∧
               (∀ v : Fin n → ℂ, Matrix.mulVec (matEvalAt (linFac (c : ℂ) • h) (c : ℂ)) v ∈ W) ∧
               (∀ w ∈ W, Matrix.mulVec (matEvalAt (linFac (c : ℂ) • h) (c : ℂ)) w = 0)}
        let Sc : Set (Fin n → RatFunc ℂ) :=
          {f | ∀ z : ℂ, z ≠ 0 → VecRegAt f z}
        let S' : Set (Fin n → RatFunc ℂ) :=
          {f | (∀ z : ℂ, z ≠ 0 → z ≠ (c : ℂ) → VecRegAt f z) ∧
               VecRegAt (linFac (c : ℂ) • f) (c : ℂ) ∧
               vecEvalAt (linFac (c : ℂ) • f) (c : ℂ) ∈ W}
        -- (1) Any h regular on 0 < ‖z‖ ≤ 1 satisfying h(z⁻¹) = Φ(z) h(z) Φ(z)⁻¹ belongs to J_σ.
        (∀ h : Matrix (Fin n) (Fin n) (RatFunc ℂ),
          (∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → MatRegAt h z) →
          matInvZ h = Φ * h * matInvZ Φ →
          h ∈ Jσ) ∧
        -- (2) J_σ is a ℂ-subalgebra of M_n(ℂ(z)) containing 1.
        (1 ∈ Jσ ∧
          (∀ h₁ ∈ Jσ, ∀ h₂ ∈ Jσ, h₁ + h₂ ∈ Jσ) ∧
          (∀ (a : ℂ), ∀ h ∈ Jσ, a • h ∈ Jσ) ∧
          (∀ h₁ ∈ Jσ, ∀ h₂ ∈ Jσ, h₁ * h₂ ∈ Jσ)) ∧
        -- (3) Exact residue surjectivity: every E ∈ Hom(V/W, W) is realized as res_c(h) for h ∈ J_σ
        --     via h(z) = r(z) + Φ(z⁻¹) r(z⁻¹) Φ(z), r(z) = ((z - c⁻¹)^2 / (z - c)) E.
        (∀ E : Matrix (Fin n) (Fin n) ℂ,
          (∀ v : Fin n → ℂ, Matrix.mulVec E v ∈ W) →
          (∀ w ∈ W, Matrix.mulVec E w = 0) →
          ∃ h ∈ Jσ, matEvalAt (linFac (c : ℂ) • h) (c : ℂ) =
            (((c : ℂ) - (c : ℂ)⁻¹) ^ 2) • E) ∧
        -- (4) Lemma S' = S: when W ≠ ⊤, S' = {∑ h_k f_k | h_k ∈ J_σ, f_k ∈ S_c} (even 1-step J_σ · S_c = S').
        (W ≠ ⊤ →
          (∀ h ∈ Jσ, ∀ f ∈ Sc, Matrix.mulVec h f ∈ S') ∧
          (∀ f ∈ S', ∃ g ∈ Sc, ∃ h ∈ Jσ, ∃ f₀ ∈ Sc,
            f = g + Matrix.mulVec h f₀))) ∧
    -- (5) Explicit non-vacuous realization for n = 2 and any c > 1.
    (∀ c : ℝ, 1 < c →
      let W : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {Pi.single (1 : Fin 2) (1 : ℂ)}
      let Φ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
        Matrix.diagonal ![(1 - algebraMap ℂ (RatFunc ℂ) (c : ℂ) * RatFunc.X) / linFac (c : ℂ), 1]
      W ≠ ⊤ ∧
      matInvZ Φ * Φ = 1 ∧
      Φ * matInvZ Φ = 1 ∧
      (∀ z : ℂ, z ≠ 0 → z ≠ (c : ℂ) → MatRegAt Φ z) ∧
      MatRegAt (linFac (c : ℂ) • Φ) (c : ℂ) ∧
      MatRegAt (matInvZ Φ) (c : ℂ) ∧
      (∀ v : Fin 2 → ℂ, Matrix.mulVec (matEvalAt (matInvZ Φ) (c : ℂ)) v ∈ W) ∧
      (∀ w ∈ W, Matrix.mulVec (matEvalAt (linFac (c : ℂ) • Φ) (c : ℂ)) w = 0) ∧
      (∃ h : Matrix (Fin 2) (Fin 2) (RatFunc ℂ),
        (∀ z : ℂ, z ≠ 0 → z ≠ (c : ℂ) → MatRegAt h z) ∧
        matInvZ h = Φ * h * matInvZ Φ ∧
        MatRegAt (linFac (c : ℂ) • h) (c : ℂ) ∧
        matEvalAt (linFac (c : ℂ) • h) (c : ℂ) ≠ 0)) := by
  sorry

end OMA.S_arxiv_1804_00336
