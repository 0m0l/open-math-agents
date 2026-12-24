-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2306_08612

namespace OMA.Work

open Polynomial
open OMA.S_arxiv_2306_08612

private theorem shape_expand {K : Type} [Field K]
    (μ a b c d : K) :
    shapeAt μ (C a * X + C b) (C c * X + C d) =
      C (a ^ 2 - μ * c ^ 2) * X ^ 2 +
      C (2 * (a * b - μ * c * d)) * X +
      C (b ^ 2 - μ * d ^ 2) := by
  simp only [shapeAt, map_sub, map_mul, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 800000 in
private theorem position_expand {K : Type} [Field K]
    (q : Standard K) (a c s : K) :
    positionAt q
        (C a * X + C (q.μ * c * s))
        (C c * X + C (a * s)) =
      C (q.h * cubeFirst q.μ a c + q.k * cubeSecond q.μ a c) *
          X ^ 3 +
      C (3 * (s *
          (q.μ * q.h * cubeSecond q.μ a c +
            q.k * cubeFirst q.μ a c))) * X ^ 2 +
      C (3 * (q.μ * s ^ 2) *
          (q.h * cubeFirst q.μ a c +
            q.k * cubeSecond q.μ a c)) * X +
      C ((q.μ * s ^ 2) * (s *
          (q.μ * q.h * cubeSecond q.μ a c +
            q.k * cubeFirst q.μ a c))) := by
  simp only [positionAt, cubeFirst, cubeSecond,
    map_add, map_mul, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 800000 in
theorem criterion
    (K : Type) [Field K] (h2 : (2 : K) ≠ 0)
    (p q : Standard K) (hp : Cubic p) (_hq : Cubic q) :
    AffineEquivalent p q ↔
      ∃ s a c : K, p.μ = q.μ * s ^ 2 ∧
        OMA.S_arxiv_2306_08612.norm q.μ a c ≠ 0 ∧
        OMA.S_arxiv_2306_08612.norm q.μ a c * p.h =
          q.h * cubeFirst q.μ a c + q.k * cubeSecond q.μ a c ∧
        OMA.S_arxiv_2306_08612.norm q.μ a c * p.k =
          s * (q.μ * q.h * cubeSecond q.μ a c +
            q.k * cubeFirst q.μ a c) := by
  constructor
  · rintro ⟨a, b, c, d, l, _hdet, hl, hshape, hpos⟩
    rw [shape_expand] at hshape
    have hn : a ^ 2 - q.μ * c ^ 2 = l := by
      have h := congrArg (fun f : K[X] => f.coeff 2) hshape
      simp only [shape, coeff_add, coeff_sub, coeff_C_mul, coeff_C] at h
      simpa [coeff_X] using h
    have ho2 : (2 : K) * (a * b - q.μ * c * d) = 0 := by
      have h := congrArg (fun f : K[X] => f.coeff 1) hshape
      simp only [shape, coeff_add, coeff_sub, coeff_C_mul, coeff_C] at h
      simpa using h
    have ho : a * b - q.μ * c * d = 0 :=
      (mul_eq_zero.mp ho2).resolve_left h2
    have hc : b ^ 2 - q.μ * d ^ 2 = -(l * p.μ) := by
      have h := congrArg (fun f : K[X] => f.coeff 0) hshape
      simp only [shape, coeff_add, coeff_sub, coeff_C_mul, coeff_C] at h
      simpa using h

    let s : K := (a * d - b * c) / l
    have hsl : s * l = a * d - b * c := by
      dsimp [s]
      exact div_mul_cancel₀ _ hl
    have hb : b = q.μ * c * s := by
      apply mul_right_cancel₀ hl
      linear_combination -(q.μ * c) * hsl - b * hn + a * ho
    have hd : d = a * s := by
      apply mul_right_cancel₀ hl
      linear_combination -a * hsl - d * hn + c * ho
    have hμ : p.μ = q.μ * s ^ 2 := by
      apply mul_left_cancel₀ hl
      rw [hb, hd] at hc
      linear_combination hc + (q.μ * s ^ 2) * hn

    rw [hb, hd, position_expand] at hpos
    have hh :
        l * p.h =
          q.h * cubeFirst q.μ a c + q.k * cubeSecond q.μ a c := by
      have h := (congrArg (fun f : K[X] => f.coeff 3) hpos).symm
      simp only [position, coeff_add, coeff_C_mul, coeff_C] at h
      simpa [coeff_X] using h
    have hk0 :
        (q.μ * s ^ 2) *
            (s * (q.μ * q.h * cubeSecond q.μ a c +
              q.k * cubeFirst q.μ a c)) =
          l * (p.μ * p.k) := by
      have h := congrArg (fun f : K[X] => f.coeff 0) hpos
      simp only [position, coeff_add, coeff_C_mul, coeff_C] at h
      simpa using h
    have hk :
        l * p.k =
          s * (q.μ * q.h * cubeSecond q.μ a c +
            q.k * cubeFirst q.μ a c) := by
      apply mul_left_cancel₀ hp.1
      rw [← hμ] at hk0
      linear_combination -hk0

    have hnorm : OMA.S_arxiv_2306_08612.norm q.μ a c = l := hn
    refine ⟨s, a, c, hμ, ?_, ?_, ?_⟩
    · simpa only [hnorm] using hl
    · simpa only [hnorm] using hh
    · simpa only [hnorm] using hk

  · rintro ⟨s, a, c, hμ, hn, hh, hk⟩
    have hs : s ≠ 0 := by
      intro hs
      apply hp.1
      simpa [hs] using hμ
    have hdet :
        a * (a * s) - (q.μ * c * s) * c =
          OMA.S_arxiv_2306_08612.norm q.μ a c * s := by
      dsimp only [OMA.S_arxiv_2306_08612.norm]
      ring

    refine ⟨a, q.μ * c * s, c, a * s,
      OMA.S_arxiv_2306_08612.norm q.μ a c, ?_, hn, ?_, ?_⟩
    · rw [hdet]
      exact mul_ne_zero hn hs
    · simp only [shapeAt, shape, OMA.S_arxiv_2306_08612.norm,
        hμ, map_sub, map_mul, map_pow]
      ring
    · rw [position_expand]
      simp only [← hh, ← hk, ← hμ, position, map_mul]
      ring

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_08612.main := by
  intro K inst h2 p q hp hq
  exact OMA.Work.criterion K h2 p q hp hq
