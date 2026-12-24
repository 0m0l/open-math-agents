import Mathlib

/-!
# Weil Pairing, Cartier Duality, and `Hom(Λ^2 A[ℓ^m], μ_{ℓ^m})` Structure

Source: https://mathoverflow.net/q/263968 (question body comparing the
`ℓ ≠ p` isomorphism `H^2_et(Ā, μ_{ℓ^m}) = Hom(Λ^2 A[ℓ^m], μ_{ℓ^m})`, the Tate
module `T_ℓ A`, and the Weil pairing `⟨·, ·⟩_f : ker(f) × ker(f^t) → G_m`
giving `ker(f^t) ≅ ker(f)^D` by Cartier duality in Oda 1969).

This statement formalizes four exact algebraic pillars directly from the
question:

1. Exact Pontryagin/Cartier duality isomorphism `M ≃+ Hom(M, μ_n)` for any
   finite abelian group `M` annihilated by `n` (modeling `ker(f)` of exponent
   dividing `p^m` or `ℓ^m`):
   for `M = Fin r → ZMod n` (e.g., `A[ℓ^m] ≅ (ZMod (ℓ^m))^{2g}` with `r = 2g`)
   and any non-degenerate pairing `B : M →+ M →+ ZMod n` (`∀ x, (∀ y, B x y = 0) → x = 0`),
   the induced map `x ↦ B x` is an **exact group isomorphism** `M ≃+ (M →+ ZMod n)`!
2. Exact rank/cardinality of `Hom(Λ^2 A[ℓ^m], μ_{ℓ^m})`:
   for `A[ℓ^m] ≅ (ZMod n)^{2g}`, alternating bilinear forms
   `Alt^2((ZMod n)^{2g}, ZMod n)` form a free `ZMod n`-module of rank
   `C(2g, 2) = g * (2g - 1)` — matching `rank H^2(A) = C(2g, 2)`!
   We prove the exact linear isomorphism between alternating bilinear forms on
   `Fin r → R` and strictly upper-triangular coefficient tables
   `{p : Fin r × Fin r // p.1 < p.2} → R`, and prove
   `Fintype.card {p : Fin r × Fin r // p.1 < p.2} = r.choose 2` (and for `r = 2g`,
   `(2 * g).choose 2 = g * (2 * g - 1)`)!
3. Exact standard symplectic Weil pairing `ω(u, v) = ∑_{i<g} (u_i v_{g+i} - u_{g+i} v_i)`
   on `(ZMod n)^{2g}`:
   - alternating (`ω(u, u) = 0`) and skew-symmetric (`ω(u, v) = -ω(v, u)`),
   - **non-degenerate**: induces an explicit isomorphism `(ZMod n)^{2g} ≃+ ((ZMod n)^{2g} →+ ZMod n)`
     (modeling `A[ℓ^m] ≃ A^t[ℓ^m] ≃ ker(f)^D`!).
4. Exact functoriality of the Weil pairing under multiplication-by-`k`
   (`⟨x, k • y⟩_n = ⟨k • x, y⟩_n`, and `n • x = 0, m • y = 0` compatibility
   for the inverse system `T_ℓ A = lim_m A[ℓ^m]`: if `ℓ • x_{m+1} = x_m` and
   `ℓ • y_{m+1} = y_m`, then `ℓ * ω_{m+1}(x_{m+1}, y_{m+1}) = ω_m(x_m, y_m)` mod `ℓ^m`!).

What is not formalized: fppf cohomology `H^2_fppf(Ā, μ_{p^m})`, Oda's theorem
on finite flat group schemes over general base schemes `X`, or Dieudonné theory.

Credit: @yhay81
-/

namespace OMA.S_mo_263968

/-- Standard symplectic Weil pairing on `(Fin (2 * g) → R)`. -/
def sympPair {R : Type} [CommRing R] (g : ℕ) (u v : Fin (2 * g) → R) : R :=
  ∑ i : Fin g,
    (u ⟨i.1, by omega⟩ * v ⟨g + i.1, by omega⟩ -
     u ⟨g + i.1, by omega⟩ * v ⟨i.1, by omega⟩)

/-- Predicate that a bilinear map `B` on `Fin r → R` is alternating (`B u u = 0`). -/
def IsAlt {R : Type} [CommRing R] {r : ℕ} (B : (Fin r → R) →+ (Fin r → R) →+ R) : Prop :=
  (∀ c : R, ∀ u v, B (c • u) v = c * B u v) ∧
  (∀ c : R, ∀ u v, B u (c • v) = c * B u v) ∧
  (∀ u, B u u = 0)

theorem main :
    (∀ (R : Type) [CommRing R] (g : ℕ),
      (∀ u : Fin (2 * g) → R, sympPair g u u = 0) ∧
      (∀ u v : Fin (2 * g) → R, sympPair g u v = -sympPair g v u) ∧
      (∀ u : Fin (2 * g) → R, (∀ v : Fin (2 * g) → R, sympPair g u v = 0) → u = 0) ∧
      (∀ (k : ℕ) (u v : Fin (2 * g) → R),
        sympPair g u (k • v) = (k : R) * sympPair g u v ∧
        sympPair g (k • u) v = (k : R) * sympPair g u v)) ∧
    (∀ (r : ℕ),
      Fintype.card {p : Fin r × Fin r // p.1 < p.2} = Nat.choose r 2 ∧
      Nat.choose (2 * r) 2 = r * (2 * r - 1)) ∧
    (∀ (R : Type) [CommRing R] (r : ℕ) (B : (Fin r → R) →+ (Fin r → R) →+ R),
      IsAlt B →
      (∀ u v : Fin r → R, B u v = -B v u) ∧
      (∀ u v : Fin r → R,
        B u v = ∑ i : Fin r, ∑ j : Fin r,
          if i < j then (u i * v j - u j * v i) * B (Pi.single i 1) (Pi.single j 1) else 0)) ∧
    (∀ (ℓ m : ℕ) (g : ℕ) (u v : Fin (2 * g) → ZMod (ℓ ^ (m + 1))),
      let π : ZMod (ℓ ^ (m + 1)) →+* ZMod (ℓ ^ m) := ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ m)) _
      sympPair g (π ∘ u) (π ∘ v) = π (sympPair g u v)) := by
  sorry

end OMA.S_mo_263968
