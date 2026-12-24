import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the constant part of the two-descent over `K = ℚ(T)` for `y² = x³ + A x + B`.
Let `g = X³ + A X + B`, `L = K[θ]/(g)` and let the constants be the elements of `L` that are
integral over `ℚ` (a finite product of number fields).  An `N`-unit is a constant `c₀` with an
inverse `c₁` such that `N^k c₀` and `N^k c₁` are integral over `ℤ` for some `k`
(an `S`-unit for the primes that divide `N`).
H1 (ramification bound): for a fixed coset `s`, there is one `N` such that every constant `c`
with `x - θ = s c w²` for an affine point with `y ≠ 0` is an `N`-unit times a square.
(The class of `c` is unramified outside the primes of bad reduction of a good specialization.)
H2 (finiteness of `S`-units modulo squares): the `N`-units of the constants lie in finitely
many classes modulo squares (Dirichlet `S`-unit theorem for the constant number fields).
The file proves that the two parts give the constant part: one point is chosen in each class,
and `x - θ` is a unit of `L` because `(x - θ)(x² + x θ + θ² + A) = y²`.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Ramification bound: for each coset `s`, the constants `c` of the points in the coset are
`N`-units times squares, for one `N` that does not depend on the point. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ s : AdjoinRoot g, ∃ N : ℕ, 0 < N ∧
      ∀ (x y : RatFunc ℚ), (genericCurve P).Nonsingular x y → y ≠ 0 →
        ∀ c w : AdjoinRoot g, IsIntegral ℚ c →
          AdjoinRoot.of g x - AdjoinRoot.root g = s * c * w ^ 2 →
          ∃ c₀ c₁ u : AdjoinRoot g, IsIntegral ℚ c₀ ∧ c₀ * c₁ = 1 ∧
            (∃ k : ℕ, IsIntegral ℤ ((N : AdjoinRoot g) ^ k * c₀) ∧
              IsIntegral ℤ ((N : AdjoinRoot g) ^ k * c₁)) ∧
            c = c₀ * u ^ 2

/-- Finiteness of `S`-units modulo squares: the `N`-units of the constants of `L` lie in
finitely many classes modulo squares. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ N : ℕ, 0 < N → ∃ D : Finset (AdjoinRoot g),
      ∀ c₀ c₁ : AdjoinRoot g, IsIntegral ℚ c₀ → c₀ * c₁ = 1 → ∀ k : ℕ,
        IsIntegral ℤ ((N : AdjoinRoot g) ^ k * c₀) →
        IsIntegral ℤ ((N : AdjoinRoot g) ^ k * c₁) →
        ∃ d ∈ D, ∃ u : AdjoinRoot g, c₀ = d * u ^ 2

/-- `x - θ` is a unit of `L` for an affine point with `y ≠ 0`. -/
theorem sub_root_unit (P : Model) (x y : RatFunc ℚ) (h : (genericCurve P).Nonsingular x y)
    (hy : y ≠ 0) :
    ∃ e : AdjoinRoot (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ :
        (RatFunc ℚ)[X]),
      (AdjoinRoot.of _ x - AdjoinRoot.root _) * e = 1 := by
  set g : (RatFunc ℚ)[X] := X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    with hg
  have he := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have ha1 : (genericCurve P).a₁ = 0 := rfl
  have ha2 : (genericCurve P).a₂ = 0 := rfl
  have ha3 : (genericCurve P).a₃ = 0 := rfl
  rw [ha1, ha2, ha3] at he
  have he' : y ^ 2 = x ^ 3 + (genericCurve P).a₄ * x + (genericCurve P).a₆ := by
    linear_combination he
  have hθ : (AdjoinRoot.root g) ^ 3 + AdjoinRoot.of g (genericCurve P).a₄ * AdjoinRoot.root g +
      AdjoinRoot.of g (genericCurve P).a₆ = 0 := by
    have := AdjoinRoot.eval₂_root g
    rw [hg] at this
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at this
    exact this
  have hey : AdjoinRoot.of g y ^ 2 = AdjoinRoot.of g x ^ 3 +
      AdjoinRoot.of g (genericCurve P).a₄ * AdjoinRoot.of g x +
      AdjoinRoot.of g (genericCurve P).a₆ := by
    have := congrArg (AdjoinRoot.of g) he'
    simpa only [map_add, map_mul, map_pow] using this
  have hy1 : AdjoinRoot.of g y * AdjoinRoot.of g y⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hy, map_one]
  refine ⟨(AdjoinRoot.of g x ^ 2 + AdjoinRoot.of g x * AdjoinRoot.root g +
    AdjoinRoot.root g ^ 2 + AdjoinRoot.of g (genericCurve P).a₄) * AdjoinRoot.of g y⁻¹ ^ 2, ?_⟩
  linear_combination (-(AdjoinRoot.of g y⁻¹ ^ 2)) * hey - (AdjoinRoot.of g y⁻¹ ^ 2) * hθ +
    (AdjoinRoot.of g y * AdjoinRoot.of g y⁻¹ + 1) * hy1

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  dsimp only at h1' h2' ⊢
  classical
  intro s
  obtain ⟨N, hN, hS⟩ := h1' s
  obtain ⟨D, hD⟩ := h2' N hN
  let R : AdjoinRoot (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]) → RatFunc ℚ × RatFunc ℚ → Prop := fun d z =>
    z.2 ≠ 0 ∧ (genericCurve P).Nonsingular z.1 z.2 ∧
      ∃ v : AdjoinRoot (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]), AdjoinRoot.of (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]) z.1 - AdjoinRoot.root (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]) = s * d * v ^ 2
  let pick : AdjoinRoot (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]) → RatFunc ℚ × RatFunc ℚ := fun d =>
    if h : ∃ z, R d z then Classical.choose h else (0, 0)
  have hpick : ∀ d, (∃ z, R d z) → R d (pick d) := by
    intro d hd
    simp only [pick, dif_pos hd]
    exact Classical.choose_spec hd
  refine ⟨(D.filter (fun d => ∃ z, R d z)).image pick, ?_, ?_⟩
  · intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    have hd' := (Finset.mem_filter.mp hd).2
    obtain ⟨h2z, hnz, -⟩ := hpick d hd'
    exact ⟨h2z, hnz⟩
  · intro x y hxy hy c w hc hw
    obtain ⟨c₀, c₁, u, hc₀, hc01, ⟨k, hk0, hk1⟩, hcu⟩ := hS x y hxy hy c w hc hw
    obtain ⟨d, hdD, u', hu'⟩ := hD c₀ c₁ hc₀ hc01 k hk0 hk1
    have hR : R d (x, y) := by
      refine ⟨hy, hxy, u' * u * w, ?_⟩
      show AdjoinRoot.of (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]) x - AdjoinRoot.root (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]) = s * d * (u' * u * w) ^ 2
      rw [hw, hcu, hu']
      ring
    have hex : ∃ z, R d z := ⟨(x, y), hR⟩
    obtain ⟨h2z, hnz, v, hv⟩ := hpick d hex
    obtain ⟨e, he⟩ := sub_root_unit P (pick d).1 (pick d).2 hnz h2z
    refine ⟨pick d, Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hdD, hex⟩, rfl⟩,
      u' * u * w * e * s * d * v, ?_⟩
    have hx : AdjoinRoot.of (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]) x - AdjoinRoot.root (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]) = s * d * (u' * u * w) ^ 2 := by
      rw [hw, hcu, hu']
      ring
    set z1 := AdjoinRoot.of (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]) (pick d).1 - AdjoinRoot.root (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]) with hz1
    set v' := u' * u * w with hv'
    linear_combination hx + v' ^ 2 * e ^ 2 * s * d * z1 * hv -
      v' ^ 2 * s * d * (z1 * e + 1) * he

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1
