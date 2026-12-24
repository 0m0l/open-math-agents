import Mathlib

/-!
# Reduction of the hyperbolic resolvent kernel `G_s(z, w)` at `s = 1` (MathOverflow 282469)

Source: https://mathoverflow.net/questions/282469 (question body, display for `G_s(z, w)`
and the sentence immediately following:
"$G_s(z,w):=-\frac{\Gamma(s)^2}{4\pi\cdot\Gamma(2s)}\cdot(1-\tanh^2 \frac{r}{2}))^s\cdot {}_{2}F_1\left(s,s,2s;1-\tanh^2 \frac{r}{2}\right)$,
where $r:=d_{hyp}(z,w)$, $z=x+iy,w\in\mathfrak{h}$, and $d_{hyp}$ is the hyperbolic distance. ...
In particular, if we set $s=1$ in $G_s(z,w)$, then we obtain the classical hyperbolic Green function
on $\mathfrak{h}$ which reduces in this case to $-\frac{1}{2\pi}\cdot\log |\frac{z-w}{z-\overline{w}}|$.").

Conventions mapped to Mathlib:
- `z, w : UpperHalfPlane` with `z ≠ w`.
- The hyperbolic distance is `r := Real.arcosh (1 + ‖(z : ℂ) - w‖ ^ 2 / (2 * z.im * w.im))`.
- The argument is `u := 1 - Real.tanh (r / 2) ^ 2`.
- The rising Pochhammer symbol `(a)_n` is `∏ j ∈ Finset.range n, (a + (j : ℝ))`, and
  `2F1(a, b, c; u) = ∑' n : ℕ, ((a)_n * (b)_n) / ((c)_n * n!) * u ^ n`.
- We assert:
  1. `0 < u ∧ u < 1`.
  2. `u = 4 * z.im * w.im / ‖(z : ℂ) - star (w : ℂ)‖ ^ 2` and
     `1 - u = ‖((z : ℂ) - w) / ((z : ℂ) - star (w : ℂ))‖ ^ 2`.
  3. The hypergeometric series for `2F1(1, 1, 2; u)` is summable.
  4. `-(Real.Gamma 1 ^ 2 / (4 * Real.pi * Real.Gamma 2)) * u * 2F1(1, 1, 2; u) = (1 / (2 * Real.pi)) * Real.log ‖((z : ℂ) - w) / ((z : ℂ) - star (w : ℂ))‖`.

Sign note: the source sentence writes `-\frac{1}{2\pi}\log|\frac{z-w}{z-\overline{w}}|`, which is
strictly positive since `|z - w| < |z - \overline{w}|` on `ℍ`, whereas the displayed formula for
`G_s(z, w)` has a negative prefactor and evaluates at `s = 1` to
`+\frac{1}{2\pi}\log|\frac{z-w}{z-\overline{w}}| < 0` (the negative of the positive classical
Green function for `\Delta_{hyp} = -y^2(\partial_x^2 + \partial_y^2)`). We formalize the exact
signed identity for the displayed `G_1(z, w)`.

What is not formalized: the resolvent/ODE property of `G_s` for general `s`, the heat-kernel
representation, or the product-of-upper-half-planes Green function asymptotics asked in the
question.

Credit: @yhay81
-/

namespace OMA.S_mo_282469

theorem main :
    ∀ (z w : UpperHalfPlane), z ≠ w →
      let r : ℝ := Real.arcosh (1 + ‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (2 * z.im * w.im))
      let u : ℝ := 1 - Real.tanh (r / 2) ^ 2
      let poch : ℝ → ℕ → ℝ := fun a n ↦ ∏ j ∈ Finset.range n, (a + (j : ℝ))
      let term : ℕ → ℝ := fun n ↦
        (poch 1 n * poch 1 n) / (poch 2 n * (n.factorial : ℝ)) * u ^ n
      0 < u ∧ u < 1 ∧
      u = 4 * z.im * w.im / ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 ∧
      1 - u = ‖((z : ℂ) - (w : ℂ)) / ((z : ℂ) - star (w : ℂ))‖ ^ 2 ∧
      Summable term ∧
      -(Real.Gamma 1 ^ 2 / (4 * Real.pi * Real.Gamma 2)) * u * (∑' n : ℕ, term n) =
        (1 / (2 * Real.pi)) * Real.log ‖((z : ℂ) - (w : ℂ)) / ((z : ℂ) - star (w : ℂ))‖ := by
  sorry

end OMA.S_mo_282469
