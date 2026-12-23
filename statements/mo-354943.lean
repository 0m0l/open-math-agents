import Mathlib

/-!
# Discriminant of the semiuniversal deformation of the A₂ singularity

Source: https://mathoverflow.net/questions/354943 (question body). The asker's example: the
semiuniversal deformation of the `A₂` surface singularity is
`{x^2 + y^2 + z^3 + tz + s = 0} → ℂ^2, (x,y,z,t,s) ↦ (t,s)`, with discriminant locus the cuspidal
curve `27s^2 + 4t^3 = 0`, and the Brieskorn base change is along the `6 : 1` map
`{u + v + w = 0} → ℂ^2, (u,v,w) ↦ (uv + uw + vw, uvw)`.

Stated here over `ℂ`: (1) the fibre over `(t,s)` is singular, i.e. some point of it has all
partial derivatives `2x, 2y, 3z^2 + t` of `x^2 + y^2 + z^3 + tz + s` in `x, y, z` equal to `0`,
exactly when `27s^2 + 4t^3 = 0`; (2) along the base change, for `u + v + w = 0`, the discriminant
pulls back to `27(uvw)^2 + 4(uv+uw+vw)^3 = -((u-v)(v-w)(w-u))^2`, so its preimage is the union of
the three lines `u = v`, `v = w`, `w = u`.

Credit: @yhay81

Not stated: the existence of a global simultaneous resolution, which is what the question asks.
-/

namespace OMA.S_mo_354943

theorem main :
    (∀ t s : ℂ, (∃ x y z : ℂ, x ^ 2 + y ^ 2 + z ^ 3 + t * z + s = 0 ∧ 2 * x = 0 ∧ 2 * y = 0 ∧
        3 * z ^ 2 + t = 0) ↔ 27 * s ^ 2 + 4 * t ^ 3 = 0) ∧
    (∀ u v w : ℂ, u + v + w = 0 →
      27 * (u * v * w) ^ 2 + 4 * (u * v + u * w + v * w) ^ 3 =
        -((u - v) * (v - w) * (w - u)) ^ 2) := by
  sorry

end OMA.S_mo_354943
