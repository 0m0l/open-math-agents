import Mathlib

/-!
# Projective Normality of Residual Pencils on a Genus 4 Curve (s = 2 Counterexample)

Source: https://mathoverflow.net/questions/266011
Claims formalized from Jason Starr's comments [0] refuting projective normality for `s = 2`
(genus `g = 2s = 4`) and establishing quadratic normality (`m = 2`):
On a smooth non-hyperelliptic genus-4 curve `C = V(F) ⊂ P^1 × P^1` defined by a bihomogeneous
polynomial `F = x_0^3 f_0(y) + x_0^2 x_1 f_1(y) + x_0 x_1^2 f_2(y) + x_1^3 f_3(y)` of bidegree
`(3, 3)` (with `f_0 ≠ 0` and `f_3 ≠ 0`, so `C` contains neither ruling `{x_0 = 0}` nor
`{x_1 = 0}`), let `L_2 = O_C(0, 1)` be the residual pencil of degree `3s - 3 = 3` to
`L_1 = O_C(1, 0)`. Representing global sections of `O_C(0, m)` by pairs `(P / x_0^{d_0}, Q / x_1^{d_1})`
with `P` of bidegree `(d_0, m)`, `Q` of bidegree `(d_1, m)`, and
`(x_0 x_1)^N (x_1^{d_1} P - x_0^{d_0} Q) ∈ (F)` for some `N`):
1. For every field `k`, every `f_0, f_1, f_2, f_3 ∈ k[y_0, y_1]_3` with `f_0 ≠ 0` and `f_3 ≠ 0`,
   and every `m ≤ 2` (in particular `m = 2`, quadratic normality): the restriction map from
   `H^0(P^1 × P^1, O(0, m)) = Bihom k 0 m` to `H^0(C, O_C(0, m))` is both injective and surjective
   (corresponding to `H^0(O(-3, m-3)) = H^1(O(-3, m-3)) = 0`), and every element of `Bihom k 0 m`
   is a `k`-linear combination of products of `m` elements of `Bihom k 0 1`, so
   `Sym^m H^0(O_C(L_2)) → H^0(O_C(m L_2))` is surjective for `m ≤ 2`.
2. For every `m ≥ 3`, there exists a glued global section `(P / x_0^2, Q / x_1)` of `O_C(0, m)`
   (explicitly `P = y_0^{m-3} (x_0 x_1 f_2 + x_1^2 f_3)` and `Q = -y_0^{m-3} (x_0 f_0 + x_1 f_1)`,
   satisfying `x_1 P - x_0^2 Q = y_0^{m-3} F ∈ (F)`) which does not lie in the image of
   `Bihom k 0 m`, so the multiplication map `Sym^m H^0(O_C(L_2)) → H^0(O_C(m L_2))` fails to be
   surjective for all `m ≥ 3`.
3. Dimension check: `dim_k Bihom k 0 m = m + 1`, while `3m - 3 > m + 1` for all `m ≥ 3` (and
   `3m - 3 = m + 1` for `m = 2`).

What is not formalized:
- We do not formalize scheme-theoretic sheaf cohomology, canonical embeddings of general curves,
  or the `s = 3` (genus 6) case; we prove the exact algebraic Cech-gluing surjectivity for `m ≤ 2`
  and non-surjectivity for all `m ≥ 3` for every `(3, 3)` curve on `P^1 × P^1` with `f_0 ≠ 0` and
  `f_3 ≠ 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_266011

theorem main : ∀ (k : Type) [Field k] (f₀ f₁ f₂ f₃ : MvPolynomial (Fin 4) k), (∀ d ∈ f₀.support, d 0 = 0 ∧ d 1 = 0 ∧ d 2 + d 3 = 3) → (∀ d ∈ f₁.support, d 0 = 0 ∧ d 1 = 0 ∧ d 2 + d 3 = 3) → (∀ d ∈ f₂.support, d 0 = 0 ∧ d 1 = 0 ∧ d 2 + d 3 = 3) → (∀ d ∈ f₃.support, d 0 = 0 ∧ d 1 = 0 ∧ d 2 + d 3 = 3) → f₀ ≠ 0 → f₃ ≠ 0 → (let F : MvPolynomial (Fin 4) k := MvPolynomial.X 0 ^ 3 * f₀ + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * f₁ + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * f₂ + MvPolynomial.X 1 ^ 3 * f₃; let bihom (a b : ℕ) (p : MvPolynomial (Fin 4) k) : Prop := ∀ d ∈ p.support, d 0 + d 1 = a ∧ d 2 + d 3 = b; let I : Ideal (MvPolynomial (Fin 4) k) := Ideal.span ({F} : Set (MvPolynomial (Fin 4) k)); (∀ m : ℕ, m ≤ 2 → ∀ (d₀ d₁ : ℕ) (P Q : MvPolynomial (Fin 4) k), bihom d₀ m P → bihom d₁ m Q → (∃ N : ℕ, (MvPolynomial.X 0 * MvPolynomial.X 1) ^ N * (MvPolynomial.X 1 ^ d₁ * P - MvPolynomial.X 0 ^ d₀ * Q) ∈ I) → ∃ r : MvPolynomial (Fin 4) k, bihom 0 m r ∧ (∃ N : ℕ, MvPolynomial.X 0 ^ N * (P - MvPolynomial.X 0 ^ d₀ * r) ∈ I ∧ MvPolynomial.X 1 ^ N * (Q - MvPolynomial.X 1 ^ d₁ * r) ∈ I)) ∧ (∀ m : ℕ, ∀ r₁ r₂ : MvPolynomial (Fin 4) k, bihom 0 m r₁ → bihom 0 m r₂ → (∃ N : ℕ, MvPolynomial.X 0 ^ N * (r₁ - r₂) ∈ I) → r₁ = r₂) ∧ (∀ m : ℕ, 3 ≤ m → ∃ (d₀ d₁ : ℕ) (P Q : MvPolynomial (Fin 4) k), bihom d₀ m P ∧ bihom d₁ m Q ∧ (MvPolynomial.X 1 ^ d₁ * P - MvPolynomial.X 0 ^ d₀ * Q ∈ I) ∧ ¬ ∃ r : MvPolynomial (Fin 4) k, bihom 0 m r ∧ ∃ N : ℕ, MvPolynomial.X 0 ^ N * (P - MvPolynomial.X 0 ^ d₀ * r) ∈ I) ∧ (∀ m : ℕ, 3 ≤ m → m + 1 < 3 * m - 3)) := by sorry

end OMA.S_mo_266011
