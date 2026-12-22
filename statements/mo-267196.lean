import Mathlib

/-!
# Chain homotopic dg algebra maps need not be homotopic (even for minimal algebras)
Source: https://mathoverflow.net/questions/267196

The asker works over a field of characteristic 0 with positively graded commutative dg algebras
(cdga) `A`, `B`.  Two cdga maps `f, g : A -> B` are called chain homotopic if `f - g = d h + h d`
for some linear `h` of degree `-1`; they are called homotopic if there is a cdga map
`H : A -> B (x) Lambda(t)` (`Lambda(t)` = polynomial forms on the interval) with `H(., 0) = f`,
`H(., 1) = g`.  Questions 1 and 2 ask for the obstruction to upgrading a chain homotopy to a
homotopy `H`, and whether it vanishes when `A` is cofibrant or `A`, `B` are minimal algebras.

We answer by an explicit counterexample over `Q` in which both algebras are minimal (Sullivan)
algebras: `A = Lambda(u, v)`, `|u| = 2`, `|v| = 3`, `d v = u^2` (the minimal model of `S^2`) and
`B = Lambda(y)`, `|y| = 3`, `d = 0` (the minimal model of `S^3`).  For every `c : Q` there is a cdga
map `f_c : A -> B` with `u -> 0`, `v -> c y`.  All `f_c` are chain homotopic to each other (indeed
`f_c - f_c' = d h + h d` for an explicit linear map `h` of degree `-1`; here `d_B = 0`), but
`f_c` and `f_c'` are homotopic in the sense of the question only if `c = c'`.
So the obstruction is genuinely present even for minimal (cofibrant) `A` and `B`: chain homotopy
only sees cohomology, while homotopy sees (Whitehead products / `pi_3(S^2)`).

Encoding (all explicit, no hidden hypotheses):
* `A = Q[u][v]/(v^2)` is `DualNumber Q[X]` (`u = X`, `v = eps`); it is commutative, and the generator
  `v` is odd with `v^2 = 0`, so this is the free graded commutative algebra `Lambda(u, v)`.
  Grading: `|u^i| = 2 i`, `|u^i v| = 2 i + 3`.  Differential `d (p + q v) = q u^2`
  (the derivation with `d u = 0`, `d v = u^2`).
* `B = DualNumber Q` (`y = eps`, `|y| = 3`), differential `0`.
* `B (x) Lambda(t)` is `E[X]` where `E` is the exterior algebra on two generators `y` (degree 3, the
  generator of `B`) and `s = dt` (degree 1), and `X = t` has degree 0 and is central.  Its
  differential is `d r = s * dr/dt` (the odd derivation with `d t = s`, `d y = d s = 0`; this is
  the Koszul-signed tensor differential since `B` has `d = 0`).  Evaluation at `t = tau` is
  `E[X] -> B`, `y -> eps`, `s -> 0`, `X -> tau`.
-/

namespace OMA.S_mo_267196

open Polynomial

/-- `A = Lambda(u, v)` with `u = X`, `v = eps`. -/
abbrev A := DualNumber ℚ[X]
/-- `B = Lambda(y)` with `y = eps`. -/
abbrev B := DualNumber ℚ
/-- The exterior algebra on the two odd generators `y`, `s = dt`. -/
abbrev E := ExteriorAlgebra ℚ (Fin 2 → ℚ)
/-- `B (x) Lambda(t)`: polynomials in the central even variable `t = X` with coefficients in `E`. -/
abbrev PF := E[X]

/-- The odd generator `y` of `B` (degree 3). -/
noncomputable def yE : E := ExteriorAlgebra.ι ℚ (Pi.single 0 1)
/-- The odd generator `s = dt` (degree 1). -/
noncomputable def sE : E := ExteriorAlgebra.ι ℚ (Pi.single 1 1)

/-- Degree `n` part of `A`: spanned by `u^i` (degree `2 i`) and `u^i v` (degree `2 i + 3`). -/
noncomputable def gA (n : ℤ) : Submodule ℚ A :=
  Submodule.span ℚ {a | ∃ i : ℕ, (n = 2 * i ∧ a = TrivSqZeroExt.inl (X ^ i)) ∨
    (n = 2 * i + 3 ∧ a = TrivSqZeroExt.inr (X ^ i))}

/-- Degree `n` part of `B`: `1` in degree `0`, `y` in degree `3`. -/
noncomputable def gB (n : ℤ) : Submodule ℚ B :=
  Submodule.span ℚ {b | (n = 0 ∧ b = 1) ∨ (n = 3 ∧ b = TrivSqZeroExt.inr 1)}

/-- Degree `n` part of `B (x) Lambda(t)`: `t^k` (degree 0), `t^k s` (1), `t^k y` (3), `t^k s y` (4). -/
noncomputable def gR (n : ℤ) : Submodule ℚ PF :=
  Submodule.span ℚ {r | ∃ k : ℕ, (n = 0 ∧ r = X ^ k) ∨ (n = 1 ∧ r = X ^ k * C sE) ∨
    (n = 3 ∧ r = X ^ k * C yE) ∨ (n = 4 ∧ r = X ^ k * C (sE * yE))}

/-- The differential of `A`: `d (p + q v) = q u^2`, i.e. `d u = 0`, `d v = u^2`. -/
noncomputable def dA : A →ₗ[ℚ] A where
  toFun a := TrivSqZeroExt.inl (a.snd * X ^ 2)
  map_add' a b := by simp [add_mul]
  map_smul' c a := by simp

/-- The differential of `B (x) Lambda(t)`: `d r = s * (dr/dt)`. -/
noncomputable def dR : PF →ₗ[ℚ] PF where
  toFun r := C sE * derivative r
  map_add' a b := by simp [mul_add]
  map_smul' c a := by simp

/-- The algebra map `E -> B`, `y -> eps`, `s -> 0`. -/
noncomputable def phiE : E →ₐ[ℚ] B :=
  ExteriorAlgebra.lift ℚ ⟨(LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight
    (DualNumber.eps : B), by
      intro m
      simp⟩

/-- Evaluation `B (x) Lambda(t) -> B` at `t = tau`. -/
noncomputable def evR (tau : ℚ) (r : PF) : B :=
  r.eval₂ phiE.toRingHom (algebraMap ℚ B tau)

/-- The cdga map `f_c : A -> B`, `u -> 0`, `v -> c y`. -/
noncomputable def fc (c : ℚ) : A →ₐ[ℚ] B where
  toFun a := TrivSqZeroExt.inl (a.fst.eval 0) + TrivSqZeroExt.inr (c * a.snd.eval 0)
  map_one' := by simp
  map_mul' a b := by
    ext
    · simp
    · simp; ring
  map_zero' := by simp
  map_add' a b := by
    ext
    · simp
    · simp; ring
  commutes' r := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem main : ∀ c c' : ℚ,
    -- `f_c` preserves degrees and commutes with the differentials (`d_B = 0`)
    ((∀ n : ℤ, ∀ a ∈ gA n, fc c a ∈ gB n) ∧ (∀ a, fc c (dA a) = 0)) ∧
    -- `f_c` and `f_c'` are chain homotopic: `d_B h + h d_A = f_c - f_c'` with `h` of degree `-1`
    (∃ h : A →ₗ[ℚ] B, (∀ n : ℤ, ∀ a ∈ gA n, h a ∈ gB (n - 1)) ∧
      ∀ a, h (dA a) = fc c a - fc c' a) ∧
    -- but a homotopy `H : A -> B (x) Lambda(t)` from `f_c` to `f_c'` exists only if `c = c'`
    ((∃ H : A →ₐ[ℚ] PF, (∀ n : ℤ, ∀ a ∈ gA n, H a ∈ gR n) ∧ (∀ a, H (dA a) = dR (H a)) ∧
        (∀ a, evR 0 (H a) = fc c a) ∧ (∀ a, evR 1 (H a) = fc c' a)) → c = c') := by
  sorry

end OMA.S_mo_267196
