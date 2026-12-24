import Mathlib

/-!
# Special Kähler cubic tensor symmetry and punctured-disk logarithmic/conical models

Source: https://mathoverflow.net/q/490440 (question body: special Kähler
structures `(M^{2n}, I, ω, ∇)` with real flat torsionfree symplectic connection
`∇` satisfying `d_∇ I = 0`, i.e., `(∇_X I)(Y) = (∇_Y I)(X)`, Zhiqin Lu's result
that Ricci curvature is non-negative and complete SKS must be flat, and the
classification of punctured-disk special Kähler metrics into logarithmic and
conical types).

Formalized results:
1. Freed's algebraic cubic-form symmetry: on `V = ℝ^{2n}` with standard complex
   structure `I` and symplectic form `ω`, any bilinear tensor `T(X, Y) = (∇_X I) Y`
   satisfying `d_∇ I = 0` (`T X Y = T Y X`), `∇(I^2) = 0`
   (`I (T X Y) + T X (I Y) = 0`), and `∇ ω = 0` compatibility
   (`ω(T X Y, Z) + ω(Y, T X Z) = 0`) defines a totally symmetric cubic tensor
   `C(X, Y, Z) = ω(T X Y, Z)` obeying `C(X, I Y, Z) = C(X, Y, I Z)`. Moreover
   the flat trivial connection `T = 0` satisfies all axioms.
2. Punctured-disk logarithmic special Kähler model `h_log(r) = -c log r`
   (`c > 0`, `0 < r < 1`): positivity, radial harmonicity
   `(r h_log'(r))' = 0`, strictly positive Gaussian curvature
   `K_log(r) = 1 / (2 c r^2 (-log r)^3) > 0`, and radial incompleteness at the
   puncture `∫_ε^1 √(h_log(r)) dr ≤ 2 √c` for all `ε ∈ (0, 1)`.
3. Punctured-disk conical special Kähler model `h_con(r) = c r^{2α}`
   (`c > 0`, `α > -1`, `0 < r < 1`): positivity, Gaussian flatness away from `0`
   (`(r (h_con'/h_con))' = 0`), and radial incompleteness at the puncture
   `∫_ε^1 √(h_con(r)) dr = √c (1 - ε^{α+1}) / (α + 1) < √c / (α + 1)`.
4. Complex-dimension-1 non-negative Ricci identity (Zhiqin Lu): for any positive
   harmonic conformal factor `h > 0` (`h_xx + h_yy = 0`), the Gaussian curvature
   `K = (h_x^2 + h_y^2 - h (h_xx + h_yy)) / (2 h^3)` satisfies `K ≥ 0`, with
   `K = 0` iff `h_x = 0 ∧ h_y = 0`.

Not formalized: existence/classification of global special Kähler structures on
punctured `ℙ^1` or hyperKähler structure on `T^*M`.

Credit: @yhay81
-/

namespace OMA.S_mo_490440

/-- Standard complex structure `I(u, v) = (-v, u)` on `ℝ^{2n}`. -/
noncomputable def stdI {n : ℕ} (u : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (-u.2, u.1)

/-- Standard symplectic form `ω((u₁,u₂), (v₁,v₂)) = ∑ (u₁ v₂ - u₂ v₁)` on `ℝ^{2n}`. -/
noncomputable def stdOmega {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∑ i : Fin n, u.1 i * v.2 i) - (∑ i : Fin n, u.2 i * v.1 i)

/-- Logarithmic punctured-disk special Kähler metric factor `h(r) = -c log r`. -/
noncomputable def hLog (c r : ℝ) : ℝ :=
  -c * Real.log r

/-- Conical punctured-disk special Kähler metric factor `h(r) = c r^{2α}`. -/
noncomputable def hCon (c α r : ℝ) : ℝ :=
  c * r ^ (2 * α)

/-- Special Kähler cubic tensor symmetry, logarithmic and conical punctured-disk models (positivity, curvature, incompleteness), and 1D harmonic non-negative Ricci curvature. -/
theorem main : (∀ (n : ℕ) (T : ((Fin n → ℝ) × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin n → ℝ))), (∀ X Y, T X Y = T Y X) → (∀ X Y, stdI (T X Y) + T X (stdI Y) = 0) → (∀ X Y Z, stdOmega (T X Y) Z + stdOmega Y (T X Z) = 0) → let C := fun X Y Z => stdOmega (T X Y) Z; ∀ X Y Z, C X Y Z = C Y X Z ∧ C X Y Z = C X Z Y ∧ C X Y Z = C Y Z X ∧ C X Y Z = C Z Y X ∧ C X (stdI Y) Z = C X Y (stdI Z)) ∧ (∀ (n : ℕ) (X Y Z : (Fin n → ℝ) × (Fin n → ℝ)), let T0 := fun (_ _ : (Fin n → ℝ) × (Fin n → ℝ)) => ((0 : Fin n → ℝ), (0 : Fin n → ℝ)); T0 X Y = T0 Y X ∧ stdI (T0 X Y) + T0 X (stdI Y) = 0 ∧ stdOmega (T0 X Y) Z + stdOmega Y (T0 X Z) = 0) ∧ (∀ (c r : ℝ), 0 < c → 0 < r → r < 1 → 0 < hLog c r ∧ HasDerivAt (fun s : ℝ => s * deriv (hLog c) s) 0 r ∧ HasDerivAt (fun s : ℝ => s * (deriv (hLog c) s / hLog c s)) (-1 / (r * Real.log r ^ 2)) r ∧ -(1 / (2 * hLog c r * r)) * (-1 / (r * Real.log r ^ 2)) = 1 / (2 * c * r ^ 2 * (-Real.log r) ^ 3) ∧ 0 < 1 / (2 * c * r ^ 2 * (-Real.log r) ^ 3)) ∧ (∀ (c ε : ℝ), 0 < c → 0 < ε → ε < 1 → (∫ r in ε..(1 : ℝ), Real.sqrt (hLog c r)) ≤ 2 * Real.sqrt c) ∧ (∀ (c α ε : ℝ), 0 < c → -1 < α → 0 < ε → ε < 1 → 0 < hCon c α ε ∧ HasDerivAt (fun s : ℝ => s * (deriv (hCon c α) s / hCon c α s)) 0 ε ∧ (∫ r in ε..(1 : ℝ), Real.sqrt (hCon c α r)) = Real.sqrt c * (1 - ε ^ (α + 1)) / (α + 1) ∧ Real.sqrt c * (1 - ε ^ (α + 1)) / (α + 1) < Real.sqrt c / (α + 1)) ∧ (∀ (h hx hy hxx hyy : ℝ), 0 < h → hxx + hyy = 0 → let K := (hx ^ 2 + hy ^ 2 - h * (hxx + hyy)) / (2 * h ^ 3); 0 ≤ K ∧ (K = 0 ↔ hx = 0 ∧ hy = 0)) := by sorry

end OMA.S_mo_490440
