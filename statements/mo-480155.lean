import Mathlib

/-!
# Spectral projection kernel on the diagonal versus the integrated density of states
Source: https://mathoverflow.net/questions/480155

The asker writes the Schwartz kernel of the spectral projection `chi_(-inf,E](Delta)` of the Dirichlet
Laplacian as `S(x,y) = sum_{lambda <= E} g_lambda(x) conj(g_lambda(y))` and the integrated density of
states as `N(E) = #{lambda <= E} / |U|`, and sees that `int_U S(x,x) dx = N(E) |U|`.
The relation of the diagonal values `S(x,x)` themselves to `N(E)` is the local (pointwise) version.

Setting made explicit here: `U = (0,L)^d`, a cube, where the Dirichlet eigenfunctions are known:
`g_n(x) = prod_i sqrt(2/L) sin(pi n_i x_i / L)` with eigenvalue `(pi/L)^2 sum_i n_i^2`, `n_i >= 1`.
(`modes d L E` is the finite set of `n` with eigenvalue `<= E`; the box `Icc 1 ceil(L sqrt E)` is only a
finite container for it.)

Claim (a local Weyl law on the diagonal): for every interior point `x` of the cube and every `d >= 1`,
`S_E(x,x) / N(E) -> 1` as `E -> infinity`, i.e. the pointwise value of the spectral projection kernel
on the diagonal is asymptotically the integrated density of states, in every dimension `d`.
-/

namespace OMA.S_mo_480155

open Filter Topology

/-- the finite set of multi-indices `n` (all `n i >= 1`) whose Dirichlet eigenvalue on `(0,L)^d`
is at most `E` -/
noncomputable def modes (d : ℕ) (L E : ℝ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc 1 ⌈L * Real.sqrt E⌉₊).filter
    (fun n => (Real.pi / L) ^ 2 * ∑ i, ((n i : ℝ)) ^ 2 ≤ E)

/-- the normalized Dirichlet eigenfunction `g_n` of the cube `(0,L)^d` -/
noncomputable def eigfun (d : ℕ) (L : ℝ) (n : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, (Real.sqrt (2 / L) * Real.sin (Real.pi * (n i : ℝ) * x i / L))

/-- the kernel `S_E(x,y) = sum_{lambda <= E} g_lambda(x) g_lambda(y)` of the spectral projection -/
noncomputable def specKernel (d : ℕ) (L E : ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∑ n ∈ modes d L E, eigfun d L n x * eigfun d L n y

/-- the integrated density of states `N(E) = #{lambda <= E} / |U|` -/
noncomputable def ids (d : ℕ) (L E : ℝ) : ℝ := ((modes d L E).card : ℝ) / L ^ d

theorem main : ∀ (d : ℕ), 0 < d → ∀ (L : ℝ), 0 < L → ∀ x : Fin d → ℝ, (∀ i, 0 < x i ∧ x i < L) →
    Tendsto (fun E : ℝ => specKernel d L E x x / ids d L E) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_480155
