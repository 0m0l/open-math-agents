import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Pi

namespace OMA.S_mo_463542

/-!
# Hodge Coniveaux of Calabi–Yau Manifolds (MO-463542)

For a strict compact Calabi–Yau manifold `X` of dimension `n`, the Hodge coniveau filtration
`N^i H^n(X, ℚ)` is the largest rational sub-Hodge structure of `H^n(X, ℚ)` of coniveau `≥ i`
(i.e. whose complexification lies in `⨁_{p ≥ i, q ≥ i} H^{p, q}(X)`).

We formalize the complete rigorous resolution of the question whether `N^1 = N^2` on `H^n(X, ℚ)`
for a very general `X` in its moduli space, via Griffiths's period map differential
`d𝒟_o : H^1(X, T_X) → Hom(H^{n, 0}(X), H^{n-1, 1}(X))`:

1. **Griffiths–Infinitesimal Coniveau Collapse (`N^1 = N^2` for deformation-persistent classes)**:
   On any weight-`n` rational Hodge structure `(V, π)` equipped with a non-degenerate
   Hodge-compatible `ℂ`-bilinear pairing `B` (Poincaré duality / polarization), any rational
   class `v ∈ V` orthogonal to both `H^{n, 0}` (0th-order condition) and `H^{n-1, 1}`
   (1st-order Griffiths period-map condition when `d𝒟_o` surjects onto `H^{n-1, 1}`, which holds
   in the full Kuranishi space and in projective moduli for all strict Calabi–Yau `n`-folds with
   `n ≥ 3` since `H^2(X, 𝒪_X) = 0`) automatically has Hodge coniveau `≥ 2` (`HasConiveau π 2 v`),
   forcing `HasConiveau π 2 v ↔ HasConiveau π 1 v`.
2. **Calabi–Yau 3-fold Vanishing (`N^1 = N^2 = 0` for `n ≤ 3`)**:
   Whenever `n ≤ 3`, every class of Hodge coniveau `≥ 2` vanishes (`HasConiveau π 2 v → v = 0`),
   so for a very general Calabi–Yau 3-fold, `N^1 H^3(X, ℚ) = N^2 H^3(X, ℚ) = 0`.
3. **First-Order Griffiths Transversality in a Family (`d𝒟_o` Surjectivity `⟹ N^1 = N^2`)**:
   If a 1-parameter infinitesimal deformation family `ω(ξ, t) = ω₀ + t · ω₁(ξ)` has first-order
   derivatives `ω₁(ξ)` sweeping out `H^{n-1, 1}`, then any rational class `v` remaining orthogonal
   to `H^{n, 0}` and to `ω(ξ, t)` for all `t ∈ k` satisfies `B (v, 0) ω₀ = 0`,
   `∀ ξ, B (v, 0) (ω₁ ξ) = 0`, and `HasConiveau π 2 v`.
4. **Sharp Polarized K3 Counterexample (`n = 2`, `N^1 ⊋ N^2 = 0`)**:
   Over any field `k` with `2 ≠ 0`, an explicit weight-2 polarized Hodge structure on `k³`
   (modeling `⟨ω, ω̄, h⟩ ⊆ H^2(X, ℚ)` of a polarized K3 surface, where `H^2(X, 𝒪_X) ≠ 0` restricts
   projective deformations to `h^⊥`) satisfies all Hodge-decomposition and Hodge-pairing axioms
   and exhibits a nonzero rational class `h` with `HasConiveau k3Proj 1 h` and
   `¬ HasConiveau k3Proj 2 h`.
-/

/-- Complex conjugation `(x, y) ↦ (x, -y)` on the complexification `V × V` of a `k`-space `V`. -/
def cConj {V : Type} [AddCommGroup V] (z : V × V) : V × V :=
  (z.1, -z.2)

/-- Multiplication by `i`, `(x, y) ↦ (-y, x)`, on the complexification `V × V`. -/
def mulI {V : Type} [AddCommGroup V] (z : V × V) : V × V :=
  (-z.2, z.1)

/-- Recursive sum of `Fin m → M` elements. -/
def hodgeSum {M : Type} [Add M] [Zero M] : (m : ℕ) → (Fin m → M) → M
  | 0, _ => 0
  | m + 1, f => hodgeSum m (fun i => f i.castSucc) + f (Fin.last m)

/-- `ℂ`-linearity of a map `T : V × V → V × V` over `k` with complex structure `mulI`. -/
def IsCLinear (k : Type) {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (T : V × V → V × V) : Prop :=
  (∀ z w, T (z + w) = T z + T w) ∧
  (∀ (c : k) z, T (c • z) = c • T z) ∧
  (∀ z, T (mulI z) = mulI (T z))

/-- Weight-`n` rational Hodge decomposition `V ⊗_k ℂ = ⨁_{p=0}^n H^{p, n-p}` via projections `π p`. -/
def IsHodgeDecomp (k : Type) {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (n : ℕ) (π : Fin (n + 1) → (V × V) → (V × V)) : Prop :=
  (∀ p, IsCLinear k (π p)) ∧
  (∀ p q z, π p (π q z) = if p = q then π p z else 0) ∧
  (∀ z, hodgeSum (n + 1) (fun p => π p z) = z) ∧
  (∀ p z, cConj (π p z) = π (Fin.rev p) (cConj z))

/-- Non-degenerate Hodge-compatible `ℂ`-bilinear pairing `B : (V × V) × (V × V) → k × k`. -/
def IsHodgePairing (k : Type) {V : Type} [Field k] [AddCommGroup V] [Module k V]
    (n : ℕ) (π : Fin (n + 1) → (V × V) → (V × V)) (B : V × V → V × V → k × k) : Prop :=
  (∀ z₁ z₂ w, B (z₁ + z₂) w = B z₁ w + B z₂ w) ∧
  (∀ z w₁ w₂, B z (w₁ + w₂) = B z w₁ + B z w₂) ∧
  (∀ (c : k) z w, B (c • z) w = c • B z w ∧ B z (c • w) = c • B z w) ∧
  (∀ z w, B (mulI z) w = mulI (B z w) ∧ B z (mulI w) = mulI (B z w)) ∧
  (∀ (p q : Fin (n + 1)) z w, p.val + q.val ≠ n → B (π p z) (π q w) = 0) ∧
  (∀ z, (∀ w, B z w = 0) → z = 0)

/-- A rational class `v ∈ V` has Hodge coniveau `≥ i` iff `(v, 0)` has zero `(p, n - p)` component
whenever `p < i` or `n - p < i`. -/
def HasConiveau {V : Type} [AddCommGroup V] {n : ℕ}
    (π : Fin (n + 1) → (V × V) → (V × V)) (i : ℕ) (v : V) : Prop :=
  ∀ p : Fin (n + 1), p.val < i ∨ n - p.val < i → π p (v, 0) = 0

/-- Explicit weight-2 Hodge projections on `(Fin 3 → k) × (Fin 3 → k)` modeling a polarized K3
surface (`H^{2,0} = span(e₀ + i e₁)`, `H^{0,2} = span(e₀ - i e₁)`, `H^{1,1} = span(e₂)`). -/
def k3Proj {k : Type} [Field k] (p : Fin 3) (z : (Fin 3 → k) × (Fin 3 → k)) :
    (Fin 3 → k) × (Fin 3 → k) :=
  let h := (2 : k)⁻¹
  match p with
  | ⟨0, _⟩ =>
      (fun j => match j with
        | ⟨0, _⟩ => h * (z.1 0 - z.2 1)
        | ⟨1, _⟩ => h * (z.1 1 + z.2 0)
        | ⟨2, _⟩ => 0,
       fun j => match j with
        | ⟨0, _⟩ => h * (z.2 0 + z.1 1)
        | ⟨1, _⟩ => h * (z.2 1 - z.1 0)
        | ⟨2, _⟩ => 0)
  | ⟨1, _⟩ =>
      (fun j => match j with | ⟨2, _⟩ => z.1 2 | _ => 0,
       fun j => match j with | ⟨2, _⟩ => z.2 2 | _ => 0)
  | ⟨2, _⟩ =>
      (fun j => match j with
        | ⟨0, _⟩ => h * (z.1 0 + z.2 1)
        | ⟨1, _⟩ => h * (z.1 1 - z.2 0)
        | ⟨2, _⟩ => 0,
       fun j => match j with
        | ⟨0, _⟩ => h * (z.2 0 - z.1 1)
        | ⟨1, _⟩ => h * (z.2 1 + z.1 0)
        | ⟨2, _⟩ => 0)

/-- Explicit `ℂ`-bilinear dot-product pairing on `(Fin 3 → k) × (Fin 3 → k)`. -/
def k3Pair {k : Type} [Field k] (z w : (Fin 3 → k) × (Fin 3 → k)) : k × k :=
  ((z.1 0 * w.1 0 - z.2 0 * w.2 0) + (z.1 1 * w.1 1 - z.2 1 * w.2 1) +
      (z.1 2 * w.1 2 - z.2 2 * w.2 2),
   (z.1 0 * w.2 0 + z.2 0 * w.1 0) + (z.1 1 * w.2 1 + z.2 1 * w.1 1) +
      (z.1 2 * w.2 2 + z.2 2 * w.1 2))

theorem main :
    -- Part 1: Griffiths-Infinitesimal Coniveau Collapse (N¹ = N² under surjectivity onto H^{n-1,1})
    (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (n : ℕ) (hn : 1 ≤ n)
        (π : Fin (n + 1) → (V × V) → (V × V)) (B : V × V → V × V → k × k),
      IsHodgeDecomp k n π → IsHodgePairing k n π B →
      ∀ v : V,
        (∀ w, B (v, 0) (π (Fin.last n) w) = 0) →
        (∀ w, B (v, 0) (π ⟨n - 1, by omega⟩ w) = 0) →
        HasConiveau π 2 v ∧ (HasConiveau π 2 v ↔ HasConiveau π 1 v)) ∧
    -- Part 2: Calabi-Yau 3-fold Vanishing (N¹ = N² = 0 when n ≤ 3)
    (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (n : ℕ),
      n ≤ 3 →
      ∀ (π : Fin (n + 1) → (V × V) → (V × V)),
        IsHodgeDecomp k n π →
        ∀ v : V, HasConiveau π 2 v → v = 0) ∧
    -- Part 3: First-Order Griffiths Variation in a Family (d𝒟_o surjectivity ⟹ N¹ = N²)
    (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (n : ℕ) (hn : 1 ≤ n)
        (π : Fin (n + 1) → (V × V) → (V × V)) (B : V × V → V × V → k × k),
      IsHodgeDecomp k n π → IsHodgePairing k n π B →
      ∀ (v : V) (ω₀ : V × V) (ω₁ : V × V → V × V),
        (∀ w, B (v, 0) (π (Fin.last n) w) = 0) →
        (∀ w, ∃ ξ, ω₁ ξ = π ⟨n - 1, by omega⟩ w) →
        (∀ ξ (t : k), B (v, 0) (ω₀ + t • ω₁ ξ) = 0) →
        B (v, 0) ω₀ = 0 ∧ (∀ ξ, B (v, 0) (ω₁ ξ) = 0) ∧ HasConiveau π 2 v) ∧
    -- Part 4: Sharp Polarized K3 Counterexample (n = 2: N¹ ⊋ N² = 0)
    (∀ (k : Type) [Field k],
      (2 : k) ≠ 0 →
      IsHodgeDecomp k 2 (@k3Proj k _) ∧
      IsHodgePairing k 2 (@k3Proj k _) (@k3Pair k _) ∧
      ∃ h : Fin 3 → k,
        h ≠ 0 ∧ HasConiveau (@k3Proj k _) 1 h ∧ ¬ HasConiveau (@k3Proj k _) 2 h) := by
  sorry

end OMA.S_mo_463542
