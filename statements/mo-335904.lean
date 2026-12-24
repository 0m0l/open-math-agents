import Mathlib

/-!
# Second order non-instantaneous impulsive evolution equations

Source: https://mathoverflow.net/questions/335904
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The source states the first order linear non-instantaneous impulsive evolution
equations in full: `u'(t) = A u(t)` for `t` in `[s_i, t_{i+1}]`, `i` in
`{0, 1, 2, ...}`; `u(t_i^+) = (E + B_i) u(t_i^-)` for `i` in `{1, 2, ...}`;
`u(t) = (E + B_i) u(t_i^-)` for `t` in `(t_i, s_i]`; and `u(s_i^+) = u(s_i^-)`.
Here `A : D(A) ⊆ X → X` is the generator of a `C_0`-semigroup on a Banach space
`X`, each `B_i` is a bounded linear operator, `t_i < s_i < t_{i+1}` for `i ≥ 1`,
`t_0 = s_0 = 0`, and `E` is the identity. The question asked is whether any such
second order non-instantaneous impulsive evolution equation exists in the
literature.

Reading choices:

* The question is converted to the corresponding existence assertion for the
  direct second order analogue of the stated system: for second order linear
  data as below there is a mild solution on every evolution interval. The second
  order equation is `u''(t) = A u(t)` on `[s_i, t_{i+1}]`, with the same impulse
  times, the same bounded linear impulse operators `B_i`, and the same constant
  impulse values `(E + B_i) u(t_i^-)` on `(t_i, s_i]` as in the first order
  template. There is no forcing term, matching the homogeneous template stated
  in the source. Initial data are `u(0) = x0` and `u'(0) = v0`, the two data a
  second order equation needs.
* For a second order equation the standard operator family in the literature is
  a strongly continuous cosine family, in place of the `C_0`-semigroup of the
  first order template: `u'' = A u` with `A` the generator of a strongly
  continuous cosine family `C(t)` (see e.g. the system (1.1) in Arora, Singh,
  Mohan and Dabas, arXiv:2112.15377, and the autonomous second order
  non-instantaneous impulsive equations studied with cosine families since
  Muslim and coauthors). Accordingly `A` is carried here as a linear map on a
  domain submodule `D`, tied to the cosine family by the generator identity
  `A x = (d^2/dt^2) C(t) x` at `t = 0` for `x` in `D`, and solutions are mild
  solutions in the cosine/sine sense of that literature: on the first interval
  `u(t) = C(t) x0 + S(t) v0` with `S(t) x` the integral of the cosine orbit, and
  on later evolution intervals `u(t) = C(t - s_i) w_i`, where `w_i` is the impulse
  value `(E + B_i) u(t_i^-)`. The sine term is absent on restart intervals
  because the impulse function in the source template is constant in `t`, so its
  derivative, the velocity at `s_i`, is zero; in the general literature form the
  impulse functions `rho_i(t, u(t_i^-))` and their derivatives `rho_i'` play
  these two roles, and the constant linear case above is the specialization
  stated in the source. Continuity at `s_i` is the agreement of the impulse
  formula at `s_i` with the restart formula, since `C(0)` is the identity.
* `u(t_i)` in the formulas denotes the left hand value `u(t_i^-)`, the standard
  piecewise continuous convention; the jump is then the value prescribed on
  `(t_i, s_i]`. The scalar field is read as the reals (a real Banach space and
  real time derivatives), the standard reading for evolution equations of this
  form; the source does not specify the scalar field.
* The impulse sequences are kept infinite (`i` ranging over all naturals, as in
  the source), with `t_0 = s_0 = 0`, `t_i < s_i` for `i ≥ 1`, and `s_i < t_{i+1}`
  for all `i`. No finiteness or accumulation hypothesis is added.
* Research behind this reading: the MathOverflow question has no answers and no
  comments. The first order theory was initiated by Hernandez and O'Regan
  (Proc. Amer. Math. Soc. 141, 2013) for non-instantaneous impulsive abstract
  differential equations, and second order variants with cosine families and
  impulse functions `rho_i, rho_i'` on `(t_i, s_i]` are studied in the papers
  cited above. Mathlib has no `C_0`-semigroup generator theory and no cosine
  operator families or mild solutions (checked by searching the Mathlib sources
  at the pinned version), so the cosine family, its functional equation, strong
  continuity and generator identity are carried as explicit data fields. This
  file is the Lean statement only, as required for a formalize task; the body of
  `main` stays `sorry` by design. A proof would have to construct the mild
  solution by gluing the cosine/sine formulas over countably many evolution and
  impulse intervals (the impulse times are not assumed to have a finite horizon
  or to stay away from an accumulation point), which is exactly the missing
  infrastructure in Mathlib.
-/

namespace OMA.S_mo_335904

open intervalIntegral

/-- Data of the direct second order analogue of the system in the source: a real
Banach space `X`, a domain `D` carrying the operator `A`, a strongly continuous
cosine family `cos` with generator `A`, impulse times `tseq i = t_i` and
`sseq i = s_i`, bounded linear impulse operators `B i`, and initial data
`x0 = u(0)`, `v0 = u'(0)`. -/
structure SecondOrderImpulsiveData (X : Type) [NormedAddCommGroup X]
    [NormedSpace ℝ X] where
  /-- The domain `D(A)`, as a submodule. -/
  D : Submodule ℝ X
  /-- The operator `A`, as a linear map from its domain. -/
  Aop : D →ₗ[ℝ] X
  /-- The strongly continuous cosine family generated by `A`. -/
  cos : ℝ → X →L[ℝ] X
  /-- `C(0)` is the identity. -/
  cos_zero : cos 0 = 1
  /-- The cosine functional equation `C(s+t) + C(s-t) = 2 C(s) C(t)`. -/
  cos_functional : ∀ s t : ℝ, cos (s + t) + cos (s - t) = (2 : ℝ) • ((cos s).comp (cos t))
  /-- Strong continuity of the cosine family. -/
  cos_strong_continuous : ∀ x : X, Continuous fun t => cos t x
  /-- Generator identity: `A x` is the second derivative at `0` of the cosine
  orbit through `x`, for `x` in the domain. -/
  gen_eq : ∀ x (hx : x ∈ D), Aop ⟨x, hx⟩ = iteratedDeriv 2 (fun t => cos t x) 0
  /-- The impulse starting times `t_i`. -/
  tseq : ℕ → ℝ
  /-- The impulse ending times `s_i`. -/
  sseq : ℕ → ℝ
  /-- `t_0 = 0`. -/
  t_zero : tseq 0 = 0
  /-- `s_0 = 0`. -/
  s_zero : sseq 0 = 0
  /-- `t_i < s_i` for `i ≥ 1`. -/
  impulse_lt : ∀ i : ℕ, 0 < i → tseq i < sseq i
  /-- `s_i < t_{i+1}` for all `i`. -/
  next_lt : ∀ i : ℕ, sseq i < tseq (i + 1)
  /-- The bounded linear impulse operators `B_i` (`B 0` is unused). -/
  B : ℕ → X →L[ℝ] X
  /-- Initial position `x0 = u(0)`. -/
  x0 : X
  /-- Initial velocity `v0 = u'(0)`. -/
  v0 : X

/-- The sine family of the cosine family in the data: `S(t) x` is the integral
from `0` to `t` of the cosine orbit through `x`. -/
noncomputable def sine {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : SecondOrderImpulsiveData X) (t : ℝ) (x : X) : X :=
  ∫ τ in (0)..t, D.cos τ x

/-- A mild solution of the second order non-instantaneous impulsive system in
the data: the cosine/sine formula on the first interval, the constant impulse
value `(E + B_i) u(t_i^-)` on each impulse interval `(t_i, s_i]`, and the cosine
restart from that impulse value on each later evolution interval
`[s_i, t_{i+1}]`. Here `u(t_i)` is the left hand value. -/
def IsMildSolution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : SecondOrderImpulsiveData X) (u : ℝ → X) : Prop :=
  (∀ t ∈ Set.Icc (D.sseq 0) (D.tseq 1),
      u t = D.cos (t - D.sseq 0) D.x0 + sine D (t - D.sseq 0) D.v0) ∧
  (∀ (i : ℕ), 0 < i → ∀ t ∈ Set.Ioc (D.tseq i) (D.sseq i),
      u t = ((1 : X →L[ℝ] X) + D.B i) (u (D.tseq i))) ∧
  (∀ (i : ℕ), 0 < i → ∀ t ∈ Set.Icc (D.sseq i) (D.tseq (i + 1)),
      u t = D.cos (t - D.sseq i) (((1 : X →L[ℝ] X) + D.B i) (u (D.tseq i))))

/-- Existence of a mild solution of the second order non-instantaneous impulsive
system for every choice of the linear data. -/
theorem main :
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (D : SecondOrderImpulsiveData X), ∃ u : ℝ → X, IsMildSolution D u := by
  sorry

end OMA.S_mo_335904
