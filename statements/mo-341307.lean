import Mathlib

/-!
# Finite generation of certain graded sequences of ideals

Source: https://mathoverflow.net/questions/341307
Credit: @chenyangsu (blueprint: @Cameron-Lyons, desk note #2723728)

Question (MathOverflow 341307). Let `U ⊆ ℂ^n` be an open set containing the origin `o` and
`Y ⊆ U` a complex analytic subvariety of pure codimension `c` with ideal sheaf `I_Y`. Let
`a_m := I_Y^{<cm>}`, the `cm`-th symbolic power of `I_Y`. If the log canonical threshold
`LCT_o(a_•) = 1` at `o`, is there an open neighbourhood `V ⊂⊂ U` of `o` such that the Rees
algebra `⊕_{m ≥ 0} a_m` is a finitely generated `O_U`-algebra on `V`?

The only answer (not accepted) points to Blum-Xu, arXiv:1812.03538, section 2.2.5, for the
algebraic case (via BCHM); the asker replied that the analytic local case is the real question.

Conventions (all notions are built from Mathlib, nothing is left abstract).
* `ℂ^n` is `Fin n → ℂ`, with Lebesgue measure `volume` (product of the measure on `ℂ`).
  Holomorphic on an open set `W` means `AnalyticOnNhd ℂ f W`.
* `IsAnalyticSubset U Y`: `Y ⊆ U` and every point of `U` has an open neighbourhood `W ⊆ U`
  on which `Y ∩ W` is the common zero set of finitely many holomorphic functions on `W`
  (so `Y` is closed in `U`).
* `IsPureCodim U Y c`: the regular points of codimension `c` (points `y ∈ Y` near which
  `Y` is cut out by `c` holomorphic functions whose differential at `y` is surjective, i.e.
  has rank `c`) are dense in `Y`. For an analytic set this says exactly that every
  irreducible component of `Y` has codimension `c`.
* Sections over `W` of the symbolic power `I_Y^{<p>}`: holomorphic `f` on `W` vanishing to
  order at least `p` at every point of `Y ∩ W`, i.e. `iteratedFDeriv ℂ k f y = 0` for all
  `k < p`. This is the analytic symbolic power in the angle-bracket notation of the
  question (germs vanishing to order `≥ p` along `Y`; by semicontinuity of the order,
  order `≥ p` at the regular points is the same as order `≥ p` at all points of `Y`).
* `lctAtOrigin U Y p` is the analytic log canonical threshold at `0` of `I_Y^{<p>}`:
  the supremum of `t ≥ 0` such that `(∑ |f_j|^2)^(-t)` is integrable on some neighbourhood
  of `0` for some finite family `f_j` of sections of `I_Y^{<p>}` near `0`. Families that
  generate a smaller ideal only give smaller exponents, and local generators exist by
  coherence, so this is the usual `sup {t : |I|^(-2t) is locally integrable at 0}`. The
  integrand is valued in `ℝ≥0∞`, so `0 ^ (-t) = ∞` for `t > 0`.
* `asymptoticLCT U Y c = sup_{m ≥ 1} m * lct_0(a_m)` with `a_m = I_Y^{<cm>}`. For a graded
  sequence this supremum equals `lim_m m * lct_0(a_m)` (Mustata, Jonsson-Mustata), which
  is `LCT_o(a_•)`.
* `ReesAlgebraFGOn Y c V`: there are finitely many homogeneous sections `g_i ∈ a_{d_i}(V)`,
  `d_i ≥ 1`, that generate the Rees algebra `⊕_{m ≥ 0} a_m` as a sheaf of `O`-algebras on
  `V`: every germ at a point `x ∈ V` of a section of `a_m` equals, near `x`, a sum
  `∑ h_α ∏ g_i ^ α_i` over multi-indices `α` with `∑ α_i d_i = m` and holomorphic `h_α`.
  (Since the property is local at `o` and `V` may be shrunk, this is the same as the Rees
  algebra being locally finitely generated near `o`.)
* `V ⊂⊂ U` means `closure V` is compact and contained in `U`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_341307

/-- `Y` is a complex analytic subset of the open set `U ⊆ ℂ^n`: `Y ⊆ U` and every point of
`U` has an open neighbourhood `W ⊆ U` on which `Y ∩ W` is the common zero set of finitely
many holomorphic functions on `W`. -/
def IsAnalyticSubset {n : ℕ} (U Y : Set (Fin n → ℂ)) : Prop :=
  Y ⊆ U ∧ ∀ x ∈ U, ∃ W : Set (Fin n → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
    ∃ (k : ℕ) (f : Fin k → (Fin n → ℂ) → ℂ), (∀ j, AnalyticOnNhd ℂ (f j) W) ∧
      Y ∩ W = {z ∈ W | ∀ j, f j z = 0}

/-- Regular points of `Y` of codimension `c`: points `y ∈ Y` with an open neighbourhood
`W ⊆ U` on which `Y ∩ W` is the zero set of a holomorphic map `g : W → ℂ^c` whose
differential at `y` is surjective (Jacobian of rank `c`). -/
def RegularPointsOfCodim {n : ℕ} (U Y : Set (Fin n → ℂ)) (c : ℕ) : Set (Fin n → ℂ) :=
  {y ∈ Y | ∃ W : Set (Fin n → ℂ), IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧
    ∃ g : (Fin n → ℂ) → (Fin c → ℂ), AnalyticOnNhd ℂ g W ∧
      Y ∩ W = {z ∈ W | g z = 0} ∧ Function.Surjective (fderiv ℂ g y)}

/-- `Y` has pure codimension `c`: its regular points of codimension `c` are dense in `Y`. -/
def IsPureCodim {n : ℕ} (U Y : Set (Fin n → ℂ)) (c : ℕ) : Prop :=
  Y ⊆ closure (RegularPointsOfCodim U Y c)

/-- `f` is a section over `W` of the symbolic power `I_Y^{<p>}`: `f` is holomorphic on `W`
and vanishes to order at least `p` at every point of `Y ∩ W`. -/
def IsSymbolicPowerSection {n : ℕ} (Y : Set (Fin n → ℂ)) (p : ℕ) (W : Set (Fin n → ℂ))
    (f : (Fin n → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ f W ∧ ∀ y ∈ Y ∩ W, ∀ k < p, iteratedFDeriv ℂ k f y = 0

/-- The analytic log canonical threshold at the origin of the ideal sheaf `I_Y^{<p>}` on `U`:
the supremum of the `t ≥ 0` for which `(∑ j |f_j|^2)^(-t)` is integrable on an open
neighbourhood `W ⊆ U` of `0`, for some finite family of sections `f_j` of `I_Y^{<p>}`
over `W`. -/
noncomputable def lctAtOrigin {n : ℕ} (U Y : Set (Fin n → ℂ)) (p : ℕ) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (_ : ∃ W : Set (Fin n → ℂ), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
      ∃ (k : ℕ) (f : Fin k → (Fin n → ℂ) → ℂ), (∀ j, IsSymbolicPowerSection Y p W (f j)) ∧
        ∫⁻ z in W, (∑ j, (‖f j z‖₊ : ℝ≥0∞) ^ 2) ^ (-(t : ℝ)) < ∞), (t : ℝ≥0∞)

/-- The log canonical threshold at the origin of the graded sequence `a_m = I_Y^{<cm>}`:
`LCT_o(a_•) = sup_{m ≥ 1} m * lct_o(a_m)`. -/
noncomputable def asymptoticLCT {n : ℕ} (U Y : Set (Fin n → ℂ)) (c : ℕ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (_ : 1 ≤ m), (m : ℝ≥0∞) * lctAtOrigin U Y (c * m)

/-- The Rees algebra `⊕_{m ≥ 0} I_Y^{<cm>}` is a finitely generated sheaf of algebras on `V`:
finitely many homogeneous sections `g_i` of degree `d_i ≥ 1` over `V` generate it at every
point of `V`. -/
def ReesAlgebraFGOn {n : ℕ} (Y : Set (Fin n → ℂ)) (c : ℕ) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ (r : ℕ) (d : Fin r → ℕ) (g : Fin r → (Fin n → ℂ) → ℂ),
    (∀ i, 1 ≤ d i ∧ IsSymbolicPowerSection Y (c * d i) V (g i)) ∧
    ∀ x ∈ V, ∀ (m : ℕ) (W : Set (Fin n → ℂ)), IsOpen W → x ∈ W → W ⊆ V →
      ∀ f : (Fin n → ℂ) → ℂ, IsSymbolicPowerSection Y (c * m) W f →
        ∃ W' : Set (Fin n → ℂ), IsOpen W' ∧ x ∈ W' ∧ W' ⊆ W ∧
          ∃ (s : Finset (Fin r → ℕ)) (h : (Fin r → ℕ) → (Fin n → ℂ) → ℂ),
            (∀ α ∈ s, ∑ i, α i * d i = m ∧ AnalyticOnNhd ℂ (h α) W') ∧
            ∀ z ∈ W', f z = ∑ α ∈ s, h α z * ∏ i, g i z ^ α i

/-- MathOverflow 341307: if `Y ⊆ U` is an analytic subvariety of pure codimension `c` and the
graded sequence `a_m = I_Y^{<cm>}` has `LCT_o(a_•) = 1`, then on some open neighbourhood
`V ⊂⊂ U` of the origin the Rees algebra `⊕_{m ≥ 0} a_m` is a finitely generated
`O_U`-algebra. -/
theorem main :
    ∀ (n c : ℕ) (U Y : Set (Fin n → ℂ)), IsOpen U → (0 : Fin n → ℂ) ∈ U →
      IsAnalyticSubset U Y → IsPureCodim U Y c → asymptoticLCT U Y c = 1 →
      ∃ V : Set (Fin n → ℂ), IsOpen V ∧ (0 : Fin n → ℂ) ∈ V ∧ IsCompact (closure V) ∧
        closure V ⊆ U ∧ ReesAlgebraFGOn Y c V := by
  sorry

end OMA.S_mo_341307
