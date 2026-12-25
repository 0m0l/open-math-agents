import Mathlib

namespace OMA.S_mo_72125

/-!
# Hans Lewy operator on the CR quadric Q^2 and Hill-Penrose-Sparling line-bundle twist

Source: https://mathoverflow.net/q/72125 (question body discusses the Lewy operator on the CR
quadric Q^2 defined by v = (1/2) z conj(z), the PDE X(f) = g, and the twisted CR structure
X + g * lam * d/d lam on a complex line bundle).

Formalized here are the exact Cauchy-Riemann, Levi-bracket, and line-bundle trivialization
identities for the Lewy operator L = d/dzbar - (i/2) z d/dt on R^3 = C_z x R_t (where w = t +
(i/2) z conj(z) parametrizes the quadric Im(w) = (1/2) |z|^2):
(1) CR annihilation: L kills both holomorphic coordinates z = x + i y and w = t + (i/2)(x^2 + y^2)
    pointwise everywhere on R^3 (using the Wirtinger operators d_zbar = (1/2)(d_x + i d_y) and
    d_z = (1/2)(d_x - i d_y));
(2) Levi bracket (strict pseudoconvexity / non-integrability): for any C^2 function f(x, y, t)
    with symmetric mixed partial derivatives, the commutator [L, Lbar](f) = L(Lbar f) - Lbar(L f)
    equals i * d_t f identically (nonzero Levi form);
(3) Hill-Penrose-Sparling vertical twist: for any smooth function f and g, the twisted operator
    L_tilde(s) = L(s) + g * s annihilates the nowhere-vanishing section s = exp(-f) if and only
    if f solves the Lewy PDE L(f) = g (exact equivalence between trivializing the twisted CR line
    bundle and solving X(f) = g).

Not formalized: Hans Lewy's construction of a smooth g for which X(f) = g has no local solutions,
or sheaf-theoretic cohomology classes H^1_{CR} of non-realizable 5D CR manifolds.

Credit: @yhay81
-/

noncomputable def lewyOp (x y : ℝ) (fx fy ft : ℂ) : ℂ := (1 / 2 : ℂ) * (fx + Complex.I * fy) - (Complex.I / 2 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) * ft

noncomputable def lewyOpBar (x y : ℝ) (fx fy ft : ℂ) : ℂ := (1 / 2 : ℂ) * (fx - Complex.I * fy) + (Complex.I / 2 : ℂ) * ((x : ℂ) - Complex.I * (y : ℂ)) * ft

theorem main : (∀ x y t : ℝ, let fx_z : ℂ := 1; let fy_z : ℂ := Complex.I; let ft_z : ℂ := 0; lewyOp x y fx_z fy_z ft_z = 0 ∧ let fx_w : ℂ := Complex.I * (x : ℂ); let fy_w : ℂ := Complex.I * (y : ℂ); let ft_w : ℂ := 1; lewyOp x y fx_w fy_w ft_w = 0 ∧ (((t : ℂ) + (Complex.I / 2 : ℂ) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)).im = (1 / 2 : ℝ) * Complex.normSq ((x : ℂ) + Complex.I * (y : ℂ)))) ∧ (∀ (x y : ℝ) (ft fxx fxy fyy fxt fyt : ℂ), let Lbar_x := (1 / 2 : ℂ) * (fxx - Complex.I * fxy) + (Complex.I / 2 : ℂ) * ft + (Complex.I / 2 : ℂ) * ((x : ℂ) - Complex.I * (y : ℂ)) * fxt; let Lbar_y := (1 / 2 : ℂ) * (fxy - Complex.I * fyy) + (1 / 2 : ℂ) * ft + (Complex.I / 2 : ℂ) * ((x : ℂ) - Complex.I * (y : ℂ)) * fyt; let Lbar_t := (1 / 2 : ℂ) * (fxt - Complex.I * fyt); let L_x := (1 / 2 : ℂ) * (fxx + Complex.I * fxy) - (Complex.I / 2 : ℂ) * ft - (Complex.I / 2 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) * fxt; let L_y := (1 / 2 : ℂ) * (fxy + Complex.I * fyy) + (1 / 2 : ℂ) * ft - (Complex.I / 2 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) * fyt; let L_t := (1 / 2 : ℂ) * (fxt + Complex.I * fyt); lewyOp x y Lbar_x Lbar_y Lbar_t - lewyOpBar x y L_x L_y L_t = Complex.I * ft) ∧ (∀ (x y : ℝ) (f fx fy ft g : ℂ), let sx := -fx * Complex.exp (-f); let sy := -fy * Complex.exp (-f); let st := -ft * Complex.exp (-f); lewyOp x y sx sy st + g * Complex.exp (-f) = 0 ↔ lewyOp x y fx fy ft = g) := by sorry

end OMA.S_mo_72125
