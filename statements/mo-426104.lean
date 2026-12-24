import Mathlib

/-!
# The generators of twisted homogeneous coordinate rings

Source: https://mathoverflow.net/questions/426104
Credit: @pankajarm

What is stated: the answer to the question (is the twisted homogeneous coordinate ring
`B(X, σ, L)` of Artin and Van den Bergh generated in degree 1 when `L` is `σ`-ample?) is no.
For every algebraically closed field `k` of characteristic 0, every elliptic curve `E` over `k`
(a Weierstrass curve `W` with nonzero discriminant, with point at infinity `O`), and every
automorphism `σ` of `E` fixing `O` (this includes `σ = id`), take `L = O_E(d O)` with `d = 1` or `d = 2`;
it has positive degree and is `σ`-ample. Then `B(E, σ, L)` is not generated in degree 1, for `d = 1` and
for `d = 2`: it is not true that for every `n` the degree `n` component `B_n` is spanned over `k` by the
products of `n` elements of `B_1`.
Reading choices: `E` minus `O` is the affine curve with coordinate ring `R = k[x, y]/(W)`, and the
automorphisms of `E` fixing `O` are the `k`-algebra automorphisms `σ` of `R` (acting on functions by
pull-back). Since `σ` fixes `O`, the sheaf `L ⊗ L^σ ⊗ ... ⊗ L^(σ^(n-1))` is `O_E(d n O)`, so
`B_n = H^0(E, O_E(d n O))`, the space of rational functions regular away from `O` with a pole of order at
most `d n` at `O`. These are the elements `f` of `R` whose pole order at `O` is at most `d n`, and the
pole order of `f` at `O` equals the degree of the norm of `f` down to `k[x]` (as `x` has a double pole
at `O` and the norm of `f` is `f` times its conjugate, which has the same pole order); this is how
`sect` is defined. The product of Artin and Van den Bergh is `a * b = a · (σ^m b)` for `a` in `B_m`, so
a product of `b_1, ..., b_n` in `B_1` is `b_1 · σ(b_2 · σ(b_3 ⋯))`, which is `twProd`. Generation in
degree 1 over `B_0 = k` means `B_n = (B_1)^n` for all `n`, which is `GeneratedInDegreeOne`.
Asks left out: none (the question is the single yes/no question; the positive results for
`L` of degree at least 3 or after passing to a Veronese subring are not part of it).
-/

namespace OMA.S_mo_426104

open Polynomial

/-- `H^0(E, O_E(n O))` inside the affine coordinate ring: the regular functions on `E` minus `O`
whose pole order at `O`, computed as the degree of the norm down to `k[x]`, is at most `n`. -/
def sect (k : Type) [Field k] (W : WeierstrassCurve.Affine k) (n : ℕ) : Set W.CoordinateRing :=
  {f | (Algebra.norm k[X] f).degree ≤ (n : WithBot ℕ)}

/-- The twisted product `b_1 · σ(b_2) · σ^2(b_3) ⋯` of a list of elements of `B_1`. -/
noncomputable def twProd {k : Type} [Field k] (W : WeierstrassCurve.Affine k)
    (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) : List W.CoordinateRing → W.CoordinateRing
  | [] => 1
  | b :: l => b * σ (twProd W σ l)

/-- `B(E, σ, O_E(d O))` is generated in degree 1: every `B_n = H^0(E, O_E(d n O))` is spanned by the
twisted products of `n` elements of `B_1 = H^0(E, O_E(d O))`. -/
def GeneratedInDegreeOne (k : Type) [Field k] (W : WeierstrassCurve.Affine k)
    (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) (d : ℕ) : Prop :=
  ∀ n : ℕ, ∀ f ∈ sect k W (d * n),
    f ∈ Submodule.span k {g : W.CoordinateRing | ∃ l : List W.CoordinateRing,
      l.length = n ∧ (∀ b ∈ l, b ∈ sect k W d) ∧ g = twProd W σ l}

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic]
    (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing),
    ¬ GeneratedInDegreeOne k W σ 1 ∧ ¬ GeneratedInDegreeOne k W σ 2 := by sorry

end OMA.S_mo_426104
