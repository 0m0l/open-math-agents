import Mathlib

/-!
# The vertical curvature of Mok's Kähler metrics on the universal abelian variety
Source: https://mathoverflow.net/questions/375801

On `𝓗_g × ℂ^g` (Siegel upper half space times the fibre `ℂ^g`, local model of the universal
abelian variety) N. Mok (Aspects of Kähler geometry on arithmetic varieties, p. 378) considers the
one-parameter family of Kähler forms `ν_t = i ∂∂̄ φ_t` with potential
`φ_t(Z, w) = 2 t² (Im w)ᵀ (Im Z)⁻¹ (Im w) + log det (Im Z)⁻¹`,
and states without proof that on vertical vectors `v` the curvature is
`T^t_{v v̄ v v̄} = t⁴ |h(v,v)|²`, `h` the normalised Hermitian metric on the vertical tangent bundle.
The asker asks why this is true.

We prove it for every genus `g`, every `t`, every point `(Z, w)` with `Z` in the Siegel space and
every nonzero vertical vector `v`:
* `ν_t(v, v̄) = t² h(v,v)` with `h(v,v) = v* (Im Z)⁻¹ v` (so `h` is the normalised vertical metric);
* `R(v, v̄, v, v̄) = t⁴ h(v,v)²`.

Everything is computed from the potential with honest derivatives.  `dd X f p` is the real
directional derivative of `f` at `p` along `X`; `del X`, `delbar X` are the Wirtinger derivatives
`∂_X = (D_X - i D_{iX})/2`, `∂̄_X = (D_X + i D_{iX})/2`.  The Kähler metric is
`g(X, Ȳ) = ∂_X ∂̄_Y φ_t` (`kmet`).  The curvature of a Kähler metric is
`R_{i j̄ k l̄} = -∂_k ∂_l̄ g_{i j̄} + g^{p q̄} (∂_k g_{i q̄}) (∂_l̄ g_{p j̄})`; contracted with
`v^i v̄^j v^k v̄^l` this is `-∂_X ∂̄_X g(X, X̄) + |∂_X g(X, ·)|²`, where the last term is the squared
dual norm (for the metric `g`) of the form `Ȳ ↦ ∂_X g(X, Ȳ)`, i.e. the supremum of
`|∂_X g(X, Ȳ)|² / g(Y, Ȳ)` over nonzero tangent vectors `Y = (H, u)` (`H` symmetric) (`curv`).
-/

namespace OMA.S_mo_375801

open Complex Matrix

/-- Points (and tangent vectors) of `𝓗_g × ℂ^g`: a matrix `Z` and a fibre vector `w`. -/
abbrev Pt (g : ℕ) := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

/-- Mok's potential `φ_t(Z, w) = 2 t² (Im w)ᵀ (Im Z)⁻¹ (Im w) + log det (Im Z)⁻¹`. -/
noncomputable def pot (g : ℕ) (t : ℝ) (p : Pt g) : ℂ :=
  ((2 * t ^ 2 * ((fun i => (p.2 i).im) ⬝ᵥ ((p.1.map Complex.im)⁻¹ *ᵥ fun i => (p.2 i).im))
      + Real.log ((p.1.map Complex.im)⁻¹).det : ℝ) : ℂ)

/-- Real directional derivative of `f` at `p` along `X`. -/
noncomputable def dd {g : ℕ} (X : Pt g) (f : Pt g → ℂ) (p : Pt g) : ℂ :=
  deriv (fun s : ℝ => f (p + (s : ℂ) • X)) 0

/-- Wirtinger derivative `∂_X f = (D_X f - i D_{iX} f) / 2`. -/
noncomputable def del {g : ℕ} (X : Pt g) (f : Pt g → ℂ) : Pt g → ℂ :=
  fun p => (dd X f p - I * dd (I • X) f p) / 2

/-- Wirtinger derivative `∂̄_X f = (D_X f + i D_{iX} f) / 2`. -/
noncomputable def delbar {g : ℕ} (X : Pt g) (f : Pt g → ℂ) : Pt g → ℂ :=
  fun p => (dd X f p + I * dd (I • X) f p) / 2

/-- The Kähler metric `g(X, Ȳ) = ∂_X ∂̄_Y φ_t` of `ν_t = i ∂∂̄ φ_t`. -/
noncomputable def kmet (g : ℕ) (t : ℝ) (X Y : Pt g) : Pt g → ℂ :=
  del X (delbar Y (pot g t))

/-- The curvature `R(X, X̄, X, X̄) = -∂_X ∂̄_X g(X, X̄) + |∂_X g(X, ·)|²` at `p`, the last term being
the squared dual norm `sup_Y |∂_X g(X, Ȳ)|² / g(Y, Ȳ)` over nonzero tangent vectors `Y`. -/
noncomputable def curv (g : ℕ) (t : ℝ) (X : Pt g) (p : Pt g) : ℂ :=
  -del X (delbar X (kmet g t X X)) p +
    ((sSup {r : ℝ | ∃ Y : Pt g, Y.1ᵀ = Y.1 ∧ Y ≠ 0 ∧
      r = Complex.normSq (del X (kmet g t X Y) p) / (kmet g t Y Y p).re} : ℝ) : ℂ)

/-- The normalised vertical Hermitian metric `h(v, v) = v* (Im Z)⁻¹ v`. -/
noncomputable def hv {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) : ℂ :=
  star v ⬝ᵥ (((Z.map Complex.im)⁻¹).map ((↑) : ℝ → ℂ) *ᵥ v)

theorem main : ∀ (g : ℕ) (t : ℝ) (Z : Matrix (Fin g) (Fin g) ℂ) (w v : Fin g → ℂ),
    Zᵀ = Z → (Z.map Complex.im).PosDef → v ≠ 0 →
    kmet g t (0, v) (0, v) (Z, w) = t ^ 2 * hv Z v ∧
    curv g t (0, v) (Z, w) = t ^ 4 * hv Z v ^ 2 := by
  sorry

end OMA.S_mo_375801
