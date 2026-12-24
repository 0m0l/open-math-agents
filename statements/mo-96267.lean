import Mathlib

/-!
# A transport-update diagnosis for image registration

Question and linked Matlab implementation: https://mathoverflow.net/questions/96267.
Haker, Zhu, Tannenbaum and Angenent (2004), equations (3) and (28).
Formalization by @thomasharvey94.

The question asks for debugging help. The mathematical diagnosis below treats
the published flow and the posted interior stencil. The Fourier calculation
freezes one positive velocity component, with dimensionless Courant number
λ = dt*v/h. It makes no assumption about the particular pair of images.
-/
namespace OMA.S_mo_96267

abbrev Point := ℝ × ℝ

def jacobianApply (a b c d : ℝ) (v : Point) : Point :=
  (a*v.1 + b*v.2, c*v.1 + d*v.2)

def determinantApply (a b c d : ℝ) (v : Point) : Point :=
  ((a*d-b*c)*v.1, (a*d-b*c)*v.2)

/-- The real plus imaginary amplitude squared after applying
I + λ(-3I + 4T - T²)/2, where T shifts by one pixel and its Fourier mode
has cosine c and sine s. -/
noncomputable def gainSquared (courant c s : ℝ) : ℝ :=
  (1 + courant / 2 * (-3 + 4*c - (2*c^2-1)))^2 + (courant*(2-c))^2*s^2

/-- One component of the first-order sign-selected two-dimensional update.
x and y already denote the respective upwind neighbours. -/
def firstOrder (a b center x y : ℝ) : ℝ := (1-a-b)*center + a*x + b*y

/-- Sum the squared displacement over both coordinates of all pixels. Weight
each coordinate by its pixel's source mass. The direction q is held fixed
for this explicit step. -/
def energyAlong {n : ℕ} (w e q : Fin n → ℝ) (h : ℝ) : ℝ :=
  ∑ i, w i*(e i+h*q i)^2

theorem main :
    (∀ (u : Point → Point) (J : Point →L[ℝ] Point) (p v : Point),
      HasFDerivAt u J p → HasLineDerivAt ℝ u (J v) p v) ∧
    (∀ a b c d : ℝ, (∀ v, jacobianApply a b c d v = determinantApply a b c d v) ↔
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1)) ∧
    (∀ courant c s : ℝ, c^2 + s^2 = 1 →
      gainSquared courant c s - 1 =
        courant*(1-c)*(courant*(2+3*(1-c))-2*(1-c))) ∧
    (∀ courant c s : ℝ, 0 < courant → c < 1 → c^2+s^2 = 1 →
      (gainSquared courant c s ≤ 1 ↔ courant ≤ 2*(1-c)/(2+3*(1-c)))) ∧
    (∀ courant η : ℝ, 0 < courant → 0 < η → ∃ c s : ℝ, c^2+s^2 = 1 ∧
      0 < 1-c ∧ 1-c < η ∧ 1 < gainSquared courant c s) ∧
    (∀ a b center x y lo hi : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 1 →
      lo ≤ center → center ≤ hi → lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi →
      lo ≤ firstOrder a b center x y ∧ firstOrder a b center x y ≤ hi) ∧
    (∀ (n : ℕ) (w e q : Fin n → ℝ) (h : ℝ),
      let A := ∑ i, w i*e i*q i
      let B := ∑ i, w i*(q i)^2
      energyAlong w e q h - energyAlong w e q 0 = h*(2*A+h*B) ∧
      (0 < h → 0 < B →
        (energyAlong w e q h < energyAlong w e q 0 ↔ h < -2*A/B))) := by
  sorry

end OMA.S_mo_96267
