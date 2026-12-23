import Mathlib
namespace OMA.S_mo_401739

open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Gas

abbrev Space (n : ℕ) := Fin (n+1) → ℝ
variable {n : ℕ}

def D (i : Fin (n+1)) (f : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def metric (c : ℝ) (j : Fin (n+1)) : ℝ := if j = 0 then c^2 else -1

def U (v : Fin n → Space n → ℝ) (i : Fin (n+1)) : Space n → ℝ :=
  Fin.cases (fun _ => 1) v i

def gap (c : ℝ) (v : Fin n → Space n → ℝ) (x : Space n) : ℝ :=
  c^2 - ∑ i, v i x ^ 2

/-- Column zero has energy density and its spatial flux. Column j+1 has
momentum density in direction j and its flux including the pressure diagonal. -/
def flux (c a : ℝ) (ρ : Space n → ℝ) (v : Fin n → Space n → ℝ)
    (j i : Fin (n+1)) (x : Space n) : ℝ :=
  (ρ x * c^2 + a^2 * ρ x) / gap c v x * U v i x * U v j x -
    (if i = j then a^2 * ρ x / metric c j else 0)

def Euler (c a : ℝ) (ρ : Space n → ℝ) (v : Fin n → Space n → ℝ) : Prop :=
  ∀ j x, ∑ i, D i (flux c a ρ v j i) x = 0

/-- Material coordinates. Displace coordinate j by t φ, so the Jacobian
is 1 + t ∂ⱼφ and the tangent U becomes U + t w eⱼ with w = U·dφ.
The second base is the ratio of new to old squared Minkowski lengths.
Particle density thus scales by sqrt(ratio)/Jacobian. With energy
proportional to particle density to power 1 + a²/c² this gives the
following change of action, subtracting the undeformed density locally. -/
def action (c a : ℝ) (ρ : Space n → ℝ) (v : Fin n → Space n → ℝ)
    (j : Fin (n+1)) (φ : Space n → ℝ) (t : ℝ) : ℝ :=
  ∫ x, let w := ∑ i, U v i x * D i φ x
       ρ x * c^2 * ((1 + t * D j φ x) ^ (-(a^2/c^2)) *
         (1 + metric c j * (2 * U v j x * (t*w) + (t*w)^2) / gap c v x) ^
           ((1 + a^2/c^2)/2) - 1)

end Gas
open Gas

/-- Multiplier-free stationarity under each independent coordinate variation. -/
theorem main : ∀ (n : ℕ) (c a : ℝ), 0 < c → 0 < a →
    ∀ (ρ : Space n → ℝ) (v : Fin n → Space n → ℝ),
    ContDiff ℝ 1 ρ → (∀ i, ContDiff ℝ 1 (v i)) →
    (∀ x, 0 < ρ x) → (∀ x, 0 < gap c v x) →
    ((∀ j (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      HasDerivAt (action c a ρ v j φ) 0 0) ↔ Euler c a ρ v) := by sorry

end
end OMA.S_mo_401739
