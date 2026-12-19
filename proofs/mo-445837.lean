import OMAStatements.S_mo_445837
import Mathlib.Tactic.Ring

/-!
# Proof of `mo-445837`: Extending a Theorem of Washington Beyond Abelian Cubics

Purely constructive proof (zero `Classical.choice`, single proof-only tactic import
`Mathlib.Tactic.Ring`) of all five parts of the non-Galois generalization of Washington's
Theorem 2 for arbitrary monic cubics `f(x) = x³ + a₂ x² + a₁ x + a₀`:

1. **Universal Discriminant Identity (`4096 = 64²`)**: Direct algebraic reduction via
   `depressedQuarticDisc (-2 b) (-8 e) (b² - 4 c) = 4096 * cubicDisc b c (e²)` and translation
   invariance of `cubicDisc`.
2. **Universal Ferrari Cubic Resolvent**: Direct polynomial identity
   `R_{-2b, -8e, b² - 4c}(-4 x - 2 b) = -64 * f(x + d)`.
3. **Explicit Splitting and Vandermonde Identity**: Eliminating `θᵢ = d - uᵢ²` reduces the
   point equation, quartic factorization, and Vandermonde product to exact ring identities.
4. **2-Descent Homomorphism**: Eliminating `a₂, a₁, a₀` via the collinear intersection relations
   yields `(d₁ - θ)(d₂ - θ)(d₃ - θ) = (l θ + μ)²` from `f(θ) = 0`.
5. **Doubling `2 E_f(k)`**: Eliminating `a₁` from the tangent slope equation
   `2 y₀ m = 3 x₀² + 2 a₂ x₀ + a₁` and `a₀` from `y₀² = f(x₀)` reduces `e² = f(d)`,
   `q_{d, e}(m) = 0`, and `(d - θ)(θ - x₀)² = (m (θ - x₀) + y₀)²` to exact ring identities.
-/

namespace OMA.P_mo_445837

open OMA.S_mo_445837

private lemma depressedQuarticDisc_washington {R : Type*} [CommRing R] (b c e : R) :
    depressedQuarticDisc (-2 * b) (-8 * e) (b ^ 2 - 4 * c) = 4096 * cubicDisc b c (e ^ 2) := by
  simp only [depressedQuarticDisc, cubicDisc]
  ring

private lemma ferrariResolvent_washington {R : Type*} [CommRing R] (b c e x : R) :
    ferrariResolvent (-2 * b) (-8 * e) (b ^ 2 - 4 * c) (-4 * x - 2 * b) =
      -64 * (x ^ 3 + b * x ^ 2 + c * x + e ^ 2) := by
  simp only [ferrariResolvent]
  ring

end OMA.P_mo_445837

theorem OMA.solution : type_of% @OMA.S_mo_445837.main := by
  open OMA.S_mo_445837 OMA.P_mo_445837 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a2 a1 a0 d e he b c
    have hshift : ∀ x : R, monicCubic a2 a1 a0 (x + d) = x ^ 3 + b * x ^ 2 + c * x + e ^ 2 := by
      intro x
      simp only [monicCubic, b, c] at he ⊢
      rw [he]
      ring
    have hdisc : cubicDisc b c (e ^ 2) = cubicDisc a2 a1 a0 := by
      simp only [cubicDisc, monicCubic, b, c] at he ⊢
      rw [he]
      ring
    refine ⟨hshift, hdisc, ?_⟩
    rw [depressedQuarticDisc_washington, hdisc]
  · intro R _ a2 a1 a0 d e he b c x
    rw [ferrariResolvent_washington, he]
    simp only [monicCubic, b, c]
    ring
  · intro S _ θ1 θ2 θ3 d u1 u2 u3 hu1 hu2 hu3 a2 a1 a0 b c e r1 r2 r3 r4
    have hθ1 : θ1 = d - u1 ^ 2 := by rw [hu1]; ring
    have hθ2 : θ2 = d - u2 ^ 2 := by rw [hu2]; ring
    have hθ3 : θ3 = d - u3 ^ 2 := by rw [hu3]; ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [monicCubic, a2, a1, a0, e]
      rw [hθ1, hθ2, hθ3]
      ring
    · intro x
      simp only [washingtonQuartic, b, c, e, a2, a1, r1, r2, r3, r4]
      rw [hθ1, hθ2, hθ3]
      ring
    · simp only [r1, r2, r3, r4]
      rw [hθ1, hθ2, hθ3]
      ring
  · intro S _ a2 a1 a0 d1 d2 d3 l μ θ h2 h1 h0 hθ
    have ha2 : a2 = l ^ 2 - (d1 + d2 + d3) := by
      calc a2 = (a2 - l ^ 2) + l ^ 2 := by ring
        _ = -(d1 + d2 + d3) + l ^ 2 := by rw [h2]
        _ = l ^ 2 - (d1 + d2 + d3) := by ring
    have ha1 : a1 = 2 * l * μ + (d1 * d2 + d2 * d3 + d3 * d1) := by
      calc a1 = (a1 - 2 * l * μ) + 2 * l * μ := by ring
        _ = (d1 * d2 + d2 * d3 + d3 * d1) + 2 * l * μ := by rw [h1]
        _ = 2 * l * μ + (d1 * d2 + d2 * d3 + d3 * d1) := by ring
    have ha0 : a0 = μ ^ 2 - d1 * d2 * d3 := by
      calc a0 = (a0 - μ ^ 2) + μ ^ 2 := by ring
        _ = -(d1 * d2 * d3) + μ ^ 2 := by rw [h0]
        _ = μ ^ 2 - d1 * d2 * d3 := by ring
    simp only [monicCubic] at hθ
    rw [ha2, ha1, ha0] at hθ
    calc (d1 - θ) * (d2 - θ) * (d3 - θ)
        = (l * θ + μ) ^ 2 -
            (θ ^ 3 + (l ^ 2 - (d1 + d2 + d3)) * θ ^ 2 +
              (2 * l * μ + (d1 * d2 + d2 * d3 + d3 * d1)) * θ +
              (μ ^ 2 - d1 * d2 * d3)) := by ring
      _ = (l * θ + μ) ^ 2 - 0 := by rw [hθ]
      _ = (l * θ + μ) ^ 2 := by ring
  · intro k _ h2 a2 a1 a0 x0 y0 hy hy0 m d e b c
    have h2y : (2 : k) * y0 ≠ 0 := mul_ne_zero h2 hy0
    have hm : 2 * y0 * m = 3 * x0 ^ 2 + 2 * a2 * x0 + a1 := by
      simp only [m]
      exact mul_div_cancel₀ _ h2y
    have ha1 : a1 = 2 * y0 * m - 3 * x0 ^ 2 - 2 * a2 * x0 := by
      calc a1 = (3 * x0 ^ 2 + 2 * a2 * x0 + a1) - 3 * x0 ^ 2 - 2 * a2 * x0 := by ring
        _ = 2 * y0 * m - 3 * x0 ^ 2 - 2 * a2 * x0 := by rw [← hm]
    have ha0 : a0 = y0 ^ 2 - x0 ^ 3 - a2 * x0 ^ 2 - a1 * x0 := by
      simp only [monicCubic] at hy
      calc a0 = (x0 ^ 3 + a2 * x0 ^ 2 + a1 * x0 + a0) - x0 ^ 3 - a2 * x0 ^ 2 - a1 * x0 := by ring
        _ = y0 ^ 2 - x0 ^ 3 - a2 * x0 ^ 2 - a1 * x0 := by rw [← hy]
    refine ⟨?_, ?_, ?_⟩
    · simp only [monicCubic, d, e]
      rw [ha0, ha1]
      ring
    · simp only [washingtonQuartic, b, c, d, e]
      rw [ha1]
      ring
    · intro θ hθ hne
      have hsub : θ - x0 ≠ 0 := sub_ne_zero.mpr hne
      have hsq : (d - θ) * (θ - x0) ^ 2 = (m * (θ - x0) + y0) ^ 2 := by
        simp only [monicCubic] at hθ
        rw [ha0, ha1] at hθ
        calc (d - θ) * (θ - x0) ^ 2
            = (m * (θ - x0) + y0) ^ 2 -
                (θ ^ 3 + a2 * θ ^ 2 + (2 * y0 * m - 3 * x0 ^ 2 - 2 * a2 * x0) * θ +
                  (y0 ^ 2 - x0 ^ 3 - a2 * x0 ^ 2 -
                    (2 * y0 * m - 3 * x0 ^ 2 - 2 * a2 * x0) * x0)) := by
                simp only [d]
                ring
          _ = (m * (θ - x0) + y0) ^ 2 - 0 := by rw [hθ]
          _ = (m * (θ - x0) + y0) ^ 2 := by ring
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hsub)]
      exact hsq
