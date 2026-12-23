import Mathlib

/-!
# Frank-Sabin / Strichartz duality principle for α = 1 (Lemma 2.1)

Source: https://arxiv.org/abs/2308.15929 (Section 2, `\begin{lemma}[Duality principle]\label{DP}`,
`main.tex` lines 762-802, following Frank-Sabin 2017 Lemma 3)
Credit: @yhay81

Claim: Let `p, q, α ∈ [1, ∞]` and let `A(t)` be a bounded family of operators on `L²_x` over an
interval `I`, with `(A∘ u₀)(t, x) = (A(t) u₀)(x)` and `(A* f)(x) = ∫_I (A(τ)* f(τ, ·))(x) dτ`.
The following are equivalent with `√C = C' = C''`:
1. `‖ρ(A(t) γ A(t)*)‖_{L^p_t L^q_x} ≤ C ‖γ‖_{𝔖^α}` for all `γ ∈ 𝔖^α`,
2. `‖f A∘‖_{𝔖^{2α'}_{x → (t,x)}} ≤ C' ‖f‖_{L^{2p'}_t L^{2q'}_x}` for all `f ∈ L^{2p'}_t L^{2q'}_x`,
3. `‖A* f‖_{𝔖^{2α'}_{(t,x) → x}} ≤ C'' ‖f‖_{L^{2p'}_t L^{2q'}_x}` for all `f ∈ L^{2p'}_t L^{2q'}_x`.

Conventions:
- We formalize the trace-class case `α = 1` (so `α' = ∞`, `2α' = ∞`, and `𝔖^{2α'}` is the
  operator norm `‖·‖_{op}`) for finite time/space/Hilbert index types `Fin m`, `Fin n`, `Fin d`
  and all finite Hölder exponents `1 < p, q < ∞` with conjugates `p' = p/(p-1)`, `q' = q/(q-1)`.
- `mixedNorm p q g = (∑ t : Fin m, ((∑ x : Fin n, ‖g t x‖ ^ q) ^ (1 / q)) ^ p) ^ (1 / p)` is the
  discrete `L^p_t L^q_x` norm.
- `A : Fin m → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin n)` maps the Hilbert space
  `ℂ^d` to `L²_x = ℂ^n` at each time `t ∈ Fin m`.
- `nucNorm γ` is the nuclear (projective tensor / Schatten-1) norm of a finite-rank operator
  `γ : ℂ^d →L[ℂ] ℂ^d`, given as the infimum of `∑ l, ‖u l‖ * ‖v l‖` over finite rank-1
  decompositions `γ = ∑ l, |u l⟩⟨v l|`.
- The density is `density A γ t x = (A t) (γ ((A t).adjoint (e_x))) x`, which for `γ = |u⟩⟨v|`
  simplifies to `(A t u) x * star ((A t v) x)`.
- `opMulL A f` is the operator `f A∘ : ℂ^d →L[ℂ] L²(Fin m × Fin n)` sending `u` to
  `(t, x) ↦ f t x * (A t u) x`, and `opMulR A f` is `A* f : L²(Fin m × Fin n) →L[ℂ] ℂ^d`
  sending `g` to `∑ t, (A t).adjoint (fun x => f t x * g (t, x))`.
- The theorem proves that for every `C ≥ 0`, condition (1) with constant `C`, condition (2) with
  constant `√C`, and condition (3) with constant `√C` are pairwise equivalent (equivalently, the
  optimal constants satisfy `√C_opt = C'_opt = C''_opt`).

Not stated here: general `α ∈ (1, ∞]` Schatten-class duality, infinite-dimensional `L²(ℝ³)`, and
the Strichartz/asymptotic stability theorems in Sections 3-5.
-/

namespace OMA.S_arxiv_2308_15929

open scoped BigOperators

/-- Hilbert space `ℂ^d` with its standard Euclidean `L²` norm. -/
abbrev HSpace (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- Product `L²` space over `Fin m × Fin n` with its standard Euclidean norm. -/
abbrev L2TX (m n : ℕ) : Type := EuclideanSpace ℂ (Fin m × Fin n)

/-- Discrete mixed `L^p_t L^q_x` norm of a function `g : Fin m → Fin n → ℂ`. -/
noncomputable def mixedNorm {m n : ℕ} (p q : ℝ) (g : Fin m → Fin n → ℂ) : ℝ :=
  (∑ t : Fin m, ((∑ x : Fin n, ‖g t x‖ ^ q) ^ (1 / q)) ^ p) ^ (1 / p)

/-- Rank-1 operator `u ⊗ v* : x ↦ ⟪v, x⟫ u` on `ℂ^d`. -/
noncomputable def rankOne {d : ℕ} (u v : HSpace d) : HSpace d →L[ℂ] HSpace d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (inner ℂ v x) • u
      map_add' := fun x y => by rw [inner_add_right, add_smul]
      map_smul' := fun c x => by simp [mul_smul] }

/-- Nuclear (Schatten-1) norm of `γ : ℂ^d →L[ℂ] ℂ^d`. -/
noncomputable def nucNorm {d : ℕ} (γ : HSpace d →L[ℂ] HSpace d) : ℝ :=
  sInf {r : ℝ | ∃ (k : ℕ) (u v : Fin k → HSpace d),
    γ = ∑ l : Fin k, rankOne (u l) (v l) ∧ r = ∑ l : Fin k, ‖u l‖ * ‖v l‖}

/-- Diagonal density `ρ(A(t) γ A(t)*)(x)` at time `t` and point `x`. -/
noncomputable def density {m n d : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n)
    (γ : HSpace d →L[ℂ] HSpace d) (t : Fin m) (x : Fin n) : ℂ :=
  A t (γ ((A t).adjoint (EuclideanSpace.single x 1))) x

/-- The operator `f A∘ : ℂ^d →L[ℂ] L²(Fin m × Fin n)`. -/
noncomputable def opMulL {m n d : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n)
    (f : Fin m → Fin n → ℂ) : HSpace d →L[ℂ] L2TX m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun tx : Fin m × Fin n => f tx.1 tx.2 * A tx.1 u tx.2
      map_add' := fun u v => by
        ext tx; simp [map_add, mul_add]
      map_smul' := fun c u => by
        ext tx; simp [map_smul]; ring }

/-- The operator `A* f : L²(Fin m × Fin n) →L[ℂ] ℂ^d`. -/
noncomputable def opMulR {m n d : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n)
    (f : Fin m → Fin n → ℂ) : L2TX m n →L[ℂ] HSpace d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => ∑ t : Fin m,
        (A t).adjoint (WithLp.toLp 2 fun x : Fin n => f t x * g (t, x))
      map_add' := fun g h => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← map_add]
        congr 1; ext x; simp [mul_add]
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← map_smul]
        congr 1; ext x; simp; ring }

theorem main :
    ∀ (m n d : ℕ) (p q : ℝ) (_ : 1 < p) (_ : 1 < q)
      (A : Fin m → HSpace d →L[ℂ] HSpace n) (C : ℝ) (_ : 0 ≤ C),
      let p' := p / (p - 1)
      let q' := q / (q - 1)
      let cond1 := ∀ γ : HSpace d →L[ℂ] HSpace d,
        mixedNorm p q (density A γ) ≤ C * nucNorm γ
      let cond2 := ∀ f : Fin m → Fin n → ℂ,
        ‖opMulL A f‖ ≤ Real.sqrt C * mixedNorm (2 * p') (2 * q') f
      let cond3 := ∀ f : Fin m → Fin n → ℂ,
        ‖opMulR A f‖ ≤ Real.sqrt C * mixedNorm (2 * p') (2 * q') f
      (cond1 ↔ cond2) ∧ (cond2 ↔ cond3) := by
  sorry

end OMA.S_arxiv_2308_15929
