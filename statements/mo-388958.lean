import Mathlib

/-!
# Not every Levi subgroup is the Levi factor of a canonical parabolic
Source: https://mathoverflow.net/questions/388958

The asker asks whether every Levi subgroup of a reductive group G (char 0) arises as the
Levi factor `g_0` of the canonical parabolic of some Jacobson-Morozov sl_2-triple, i.e. as the
centralizer of the semisimple element `h` of an sl_2-triple `(e, h, f)`.

The answer is NO, already for G = GL_3 (and likewise SL_3): the Levi subgroup of type GL_2 x GL_1,
whose Lie algebra is the centralizer of `diag(1,1,0)`, is not conjugate to the centralizer of the
`h` of any sl_2-triple (including the trivial triple e = f = h = 0).

Precisely: for every triple of 3x3 complex matrices with `[e,f] = h`, `[h,e] = 2e`, `[h,f] = -2f`
(this is `g_0 = ker (ad h)` for the grading by `ad h`), and every invertible `P` with inverse `Q`,
the centralizer of `h` is never equal to the centralizer of `P diag(1,1,0) Q`.
-/

namespace OMA.S_mo_388958

theorem main : ∀ (e f h P Q : Matrix (Fin 3) (Fin 3) ℂ),
    h = e * f - f * e → h * e - e * h = (2 : ℂ) • e → h * f - f * h = (-2 : ℂ) • f →
    P * Q = 1 → Q * P = 1 →
    ¬ (∀ x : Matrix (Fin 3) (Fin 3) ℂ,
        x * h = h * x ↔
          x * (P * Matrix.diagonal ![(1 : ℂ), 1, 0] * Q) = (P * Matrix.diagonal ![(1 : ℂ), 1, 0] * Q) * x) := by
  sorry

end OMA.S_mo_388958
