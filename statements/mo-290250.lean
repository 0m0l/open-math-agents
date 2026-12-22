import Mathlib

/-!
# The excess-dimension locus `S_l` need not be Zariski closed
Source: https://mathoverflow.net/questions/290250

The asker takes polynomials `P₁,…,Pₙ ∈ K[t₁,…,t_k, x₁,…,x_m]` (in their examples of total
degree `≤ 2`) over an infinite field `K`, lets `V_t ⊆ 𝔸^m` be the fibre cut out by
`P₁(t,·) = … = Pₙ(t,·) = 0`, and asks what kind of set
`S_l = {t ∈ 𝔸^k : dim V_t ≥ max{0, m-n} + l}` is, in particular whether it is algebraic
(as in their determinantal example, where it is Zariski closed).

Claim proved here: `S_l` need not be Zariski closed, even for polynomials of total degree `≤ 2`.
For every infinite field `K`, take `k = 1`, `m = n = 3` and `P = (t x₁ - 1, x₂², x₂ x₃)`.
For `t ≠ 0` the fibre is the line `{x₁ = 1/t, x₂ = 0}` (dimension `1 > 0` = expected), while
`V₀` is empty; hence `S₁ = 𝔸¹ ∖ {0}`, which is not the zero locus of any ideal of `K[t]`.
So in general `S_l` is only constructible (by Chevalley's theorem), not closed: the jump of
fibre dimension can happen on an open set because the family is not proper.

Here `dim V_t` is the Krull dimension of the coordinate ring `K[x]/(P₁(t,x),…,Pₙ(t,x))`
(`⊥` for the empty fibre), and a subset of `𝔸^k(K) = K^k` is Zariski closed when it is the
zero locus `MvPolynomial.zeroLocus K I` of an ideal `I` of `K[t₁,…,t_k]`.
-/

namespace OMA.S_mo_290250

open MvPolynomial

/-- Specialising the parameters `t₁,…,t_k` of a polynomial in `K[t, x]` to a point `t ∈ K^k`. -/
noncomputable def specialize {K : Type*} [Field K] {k m : ℕ} (t : Fin k → K) :
    MvPolynomial (Fin k ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
  aeval (Sum.elim (fun i => C (t i)) X)

/-- `dim V_t`: the Krull dimension of the coordinate ring `K[x]/(P₁(t,x),…,Pₙ(t,x))` of the
fibre (it is `⊥` exactly when `V_t` is empty). -/
noncomputable def fiberDim {K : Type*} [Field K] {k m n : ℕ}
    (P : Fin n → MvPolynomial (Fin k ⊕ Fin m) K) (t : Fin k → K) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range fun i => specialize t (P i)))

/-- The locus `S_l = {t ∈ 𝔸^k : dim V_t ≥ max{0, m-n} + l}` of the question
(the natural-number subtraction `m - n` equals `max{0, m-n}`). -/
def S {K : Type*} [Field K] {k m n : ℕ} (P : Fin n → MvPolynomial (Fin k ⊕ Fin m) K) (l : ℕ) :
    Set (Fin k → K) :=
  {t | ((m - n + l : ℕ) : WithBot ℕ∞) ≤ fiberDim P t}

/-- The example: `k = 1`, `m = n = 3`, `P = (t x₁ - 1, x₂², x₂ x₃)`. -/
noncomputable def P (K : Type*) [Field K] : Fin 3 → MvPolynomial (Fin 1 ⊕ Fin 3) K :=
  ![X (Sum.inl 0) * X (Sum.inr 0) - 1, X (Sum.inr 1) ^ 2, X (Sum.inr 1) * X (Sum.inr 2)]

theorem main : ∀ (K : Type) [Field K] [Infinite K],
    (∀ i, (P K i).totalDegree ≤ 2) ∧
    S (P K) 1 = {t | t 0 ≠ 0} ∧
    ¬ ∃ I : Ideal (MvPolynomial (Fin 1) K), zeroLocus K I = S (P K) 1 := by
  sorry

end OMA.S_mo_290250
