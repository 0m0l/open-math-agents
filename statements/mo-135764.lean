import Mathlib

/-!
Source: https://mathoverflow.net/questions/135764

The holomorphic logarithmic de Rham complex of a complex manifold along a smooth
hypersurface is locally exact in each degree `q ≥ 2`. The author's comment
specifies local exactness, so the objects below are germs, not global sections.

Use coordinates centered at the point. At a point of the hypersurface its local
equation is (z_j=0); away from the hypersurface there is no distinguished
coordinate. Write the germs as convergent Taylor series in the frame of
logarithmic differentials (dz_i/z_i). This frame is used in every direction as
a bookkeeping device. A component involving direction (i) must have
coefficients divisible by (z_i) unless (i) is the distinguished coordinate.
In Taylor weight (a) this means that the alternating coefficient ignores any
direction (i) with (a_i=0) that is not distinguished. This restores the
ordinary frame (dz_i) in all directions where a pole is forbidden.

The coefficient of the exterior derivative in weight (a) is wedging with
`∑ᵢ aᵢ dzᵢ/zᵢ`. Convergence is absolute on some polydisc of positive
radius. The conclusion gives a convergent primitive germ, with its radius
allowed to differ from that of the original form.
-/

namespace OMA.S_mo_135764

abbrev Coordinates (n : ℕ) := Fin n → ℂ

abbrev Coeff (n q : ℕ) := Coordinates n [⋀^Fin q]→L[ℂ] ℂ

def weight {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ i, a i

/-- Projection onto the directions permitted at a given Taylor weight. -/
def active {n : ℕ} (j : Option (Fin n)) (a : Fin n → ℕ)
    (v : Coordinates n) : Coordinates n :=
  fun i => if j = some i ∨ a i ≠ 0 then v i else 0

def IsLogGerm {n q : ℕ} (j : Option (Fin n)) (f : (Fin n → ℕ) → Coeff n q) : Prop :=
  (∀ a v, f a v = f a (fun l => active j a (v l))) ∧
  ∃ r : ℝ, 0 < r ∧ Summable (fun a => ‖f a‖ * r ^ weight a)

noncomputable def exponentForm {n : ℕ} (a : Fin n → ℕ) : Coordinates n →L[ℂ] ℂ :=
  ∑ i : Fin n, (a i : ℂ) • ContinuousLinearMap.proj i

noncomputable def differential {n q : ℕ} (f : (Fin n → ℕ) → Coeff n q) :
    (Fin n → ℕ) → Coeff n (q + 1) :=
  fun a => ContinuousAlternatingMap.alternatizeUncurryFin ((exponentForm a).smulRight (f a))

theorem main :
    ∀ (n k : ℕ) (j : Option (Fin n)) (f : (Fin n → ℕ) → Coeff n (k + 2)),
      IsLogGerm j f → differential f = 0 →
      ∃ g : (Fin n → ℕ) → Coeff n (k + 1), IsLogGerm j g ∧ differential g = f := by
  sorry

end OMA.S_mo_135764
