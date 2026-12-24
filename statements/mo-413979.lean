import Mathlib

/-!
# Weil pairing obstruction to trivial Galois action on p-torsion

Source: https://mathoverflow.net/questions/413979
Claim location: Comment [1] (and question body description of A[p] = (Z/p)^d + mu_p^d).

Comment [1] observes that if "full level-p structure" on an abelian variety A over Q means
trivial Galois action on A[p], then this can only happen when p = 2, as seen from the Weil
pairing (even for elliptic curves). In addition, for the clarified module (Z/p)^d + mu_p^d,
the G_Q-action is trivial for p = 2 (where (Z/2)^* is trivial) and nontrivial for every odd
prime p (since Q contains no nontrivial p-th roots of unity).

Conventions mapped to Mathlib:
- `Qbar` is `AlgebraicClosure ℚ` and `GQ` is `AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ`.
- A `GQ`-equivariant pairing into `Qbarˣ` satisfies `e (act σ x) (act σ y) = σ (e x y)`.
- `levelModule p d χ` models `(Z/p)^d ⊕ μ_p^d` with trivial action on the first factor and
  character `χ : Γ →* (ZMod p)ˣ` on the second factor.

What is formalized:
1. Over `ℚ`, for every prime `p`, `(∃ ζ : ℚ, ζ ≠ 1 ∧ ζ ^ p = 1) ↔ p = 2` (and if `ζ^p = 1` with
   `ζ ≠ 1` in `ℚ`, then `p = 2` and `ζ = -1`).
2. General Weil pairing obstruction: for any group `Γ` acting on a field `K` by ring automorphisms
   whose fixed elements lie in `algebraMap ℚ K`, any prime `p`, any `Γ`-set `T`, and any
   `Γ`-equivariant pairing `e : T → T → Kˣ` whose image contains a nontrivial `p`-th root of unity
   `ζ ≠ 1` (`ζ ^ p = 1`): if `Γ` acts trivially on `T`, then `p = 2`.
3. Specialization to `Qbar = AlgebraicClosure ℚ` and `GQ = (Qbar ≃ₐ[ℚ] Qbar)`: using the Galois
   fixed-field property of `ℚ ⊆ Qbar`, any `GQ`-equivariant pairing `e : T → T → Qbarˣ` attaining
   a nontrivial `p`-th root of unity forces `p = 2` whenever `GQ` acts trivially on `T`.
4. Explicit `p = 2` witness: on `ZMod 2 × ZMod 2`, the alternating `GQ`-equivariant Weil-type
   pairing `e (a, b) (c, d) = (-1 : Qbarˣ) ^ (a.val * d.val + b.val * c.val)` is nondegenerate,
   alternating (`e x x = 1`), attains `-1 ≠ 1` (a nontrivial 2nd root of unity), and is invariant
   under the trivial `GQ`-action.
5. For `A[p] = (Z/p)^d ⊕ μ_p^d` (`d ≥ 1`):
   - When `p = 2`, `(ZMod 2)ˣ` is subsingleton, so every `Γ`-action via `χ : Γ →* (ZMod 2)ˣ`
     on `Fin d → ZMod 2` × `Fin d → ZMod 2` is trivial.
   - For every prime `p ≥ 3`, there exists `σ : GQ` moving a primitive `p`-th root of unity in
     `Qbar` (so `μ_p(Qbar)` does not have trivial `GQ`-action), and any nontrivial character
     `χ : Γ →* (ZMod p)ˣ` yields a nontrivial action on `(ZMod p)^d ⊕ (ZMod p)^d` for every
     `d ≥ 1`.
   - The determinant of the diagonal block action `diag(1_d, χ(σ) · 1_d)` on `(ZMod p)^{2d}` is
     `χ(σ)^d`.

Not formalized: existence or non-existence of GL_2-type abelian varieties over `ℚ` with full
level-`p` structure for `p ≥ 7` (the open/Mazur-Emerton question in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_413979

/-- Algebraic closure of `ℚ`. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-- Absolute Galois group `Gal(ℚ̄/ℚ)`. -/
abbrev GQ : Type := Qbar ≃ₐ[ℚ] Qbar

/-- Alternating pairing on `ZMod 2 × ZMod 2` valued in `μ_2(ℚ̄)`. -/
noncomputable def weilTwo (x y : ZMod 2 × ZMod 2) : Qbarˣ :=
  (-1 : Qbarˣ) ^ (x.1.val * y.2.val + x.2.val * y.1.val)

/-- Diagonal action on `(Z/p)^d ⊕ μ_p^d` with trivial action on the first factor and `χ` on the second. -/
def levelMat (p d : ℕ) (u : (ZMod p)ˣ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (ZMod p) :=
  Matrix.diagonal fun i => match i with
    | Sum.inl _ => (1 : ZMod p)
    | Sum.inr _ => (u : ZMod p)

theorem main : (∀ p : ℕ, Nat.Prime p → ((∃ ζ : ℚ, ζ ≠ 1 ∧ ζ ^ p = 1) ↔ p = 2)) ∧ (∀ (Γ K T : Type) [Group Γ] [Field K] [CharZero K] (actK : Γ →* (K ≃+* K)) (actT : Γ → T → T) (hfix : ∀ x : K, (∀ σ : Γ, actK σ x = x) → ∃ q : ℚ, x = q) (p : ℕ), Nat.Prime p → ∀ (e : T → T → Kˣ), (∀ σ x y, e (actT σ x) (actT σ y) = Units.map (actK σ).toRingHom.toMonoidHom (e x y)) → (∃ x y : T, (e x y : K) ≠ 1 ∧ (e x y : K) ^ p = 1) → (∀ σ x, actT σ x = x) → p = 2) ∧ (∀ (T : Type) (actT : GQ → T → T) (p : ℕ), Nat.Prime p → ∀ (e : T → T → Qbarˣ), (∀ σ x y, e (actT σ x) (actT σ y) = Units.map σ.toRingHom.toMonoidHom (e x y)) → (∃ x y : T, (e x y : Qbar) ≠ 1 ∧ (e x y : Qbar) ^ p = 1) → (∀ σ x, actT σ x = x) → p = 2) ∧ ((∀ x : ZMod 2 × ZMod 2, weilTwo x x = 1) ∧ (∀ x y : ZMod 2 × ZMod 2, weilTwo x y = weilTwo y x) ∧ (∀ x : ZMod 2 × ZMod 2, (∀ y, weilTwo x y = 1) → x = 0) ∧ (∀ (σ : GQ) (x y : ZMod 2 × ZMod 2), weilTwo x y = Units.map σ.toRingHom.toMonoidHom (weilTwo x y)) ∧ (weilTwo (1, 0) (0, 1) : Qbar) ≠ 1) ∧ (∀ (p d : ℕ), Nat.Prime p → 1 ≤ d → (∀ u : (ZMod p)ˣ, (levelMat p d u).det = (u : ZMod p) ^ d) ∧ (p = 2 → ∀ u : (ZMod p)ˣ, levelMat p d u = 1) ∧ (p ≠ 2 → ∃ ζ : Qbar, ζ ^ p = 1 ∧ ζ ≠ 1 ∧ ∃ σ : GQ, σ ζ ≠ ζ)) := by sorry

end OMA.S_mo_413979
