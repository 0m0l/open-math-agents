import Mathlib

namespace OMA.S_mo_471978

open MeasureTheory Matrix
open scoped ContDiff
noncomputable section

abbrev E (n : ℕ) := Fin n → ℝ
abbrev Idx (n k : ℕ) := Fin k → Fin n
variable {n k : ℕ}

def Test (U : Set (E n)) (φ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

def partialAt (i : Fin n) (φ : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ φ x (Pi.single i 1)

def Weak (U : Set (E n)) (i : Fin n) (f h : E n → ℝ) : Prop :=
  ∀ ψ, Test U ψ → (∫ x in U, h x * ψ x) = -(∫ x in U, f x * partialAt i ψ x)

def Lloc (U : Set (E n)) (p : ℝ) (f : E n → ℝ) : Prop :=
  ∀ K ⊆ U, IsCompact K → MemLp f (ENNReal.ofReal p) (volume.restrict K)

def Wloc (U : Set (E n)) (p : ℝ) : ℕ → (E n → ℝ) → Prop
  | 0, f => Lloc U p f
  | m + 1, f => Lloc U p f ∧ ∀ i, ∃ h, Weak U i f h ∧ Wloc U p m h

abbrev MetricField (n : ℕ) := E n → Matrix (Fin n) (Fin n) ℝ
abbrev Form (n k : ℕ) := E n → AlternatingMap ℝ (E n) ℝ (Fin k)

def coeff (a : Form n k) (J : Idx n k) (x : E n) : ℝ :=
  a x (fun r => Pi.single (J r) 1)

-- Densitized raised components of d(φ dxᴵ).
def flux (g : MetricField n) (I : Idx n k) (φ : E n → ℝ)
    (J : Idx n (k + 1)) (x : E n) : ℝ :=
  Real.sqrt (g x).det * ∑ j : Fin n,
    ((g x)⁻¹.submatrix J (vecCons j I)).det * partialAt j φ x

def Equations (U : Set (E n)) (g : MetricField n) (a : Form n (k + 1)) : Prop :=
  ∀ φ, Test U φ →
    (∀ I : Idx n k, (∑ J : Idx n (k + 1), ∫ x in U, coeff a J x * flux g I φ J x) = 0) ∧
    (∀ I : Idx n (k + 1), ∃ b : Fin n → Idx n (k + 1) → E n → ℝ,
      (∀ i J, MemLp (b i J) 2 (volume.restrict U) ∧
        Weak U i (flux g I φ (vecCons i J)) (b i J)) ∧
      (∑ i, ∑ J, ∫ x in U, coeff a J x * b i J x) = 0)

theorem main : ∀ (n k : ℕ), 3 ≤ n → k + 1 ≤ n →
    ∀ (U : Set (E n)), IsOpen U → ∀ (g : MetricField n) (a : Form n (k + 1)),
    (∀ i j, Wloc U ((n : ℝ) / 2) 2 (fun x => g x i j)) →
    (∃ Λ : ℝ, 1 < Λ ∧ ∀ᵐ x ∂volume.restrict U, (g x).IsSymm ∧ ∀ v : E n,
      Λ⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((g x) *ᵥ v) ∧ v ⬝ᵥ ((g x) *ᵥ v) ≤ Λ * (v ⬝ᵥ v)) →
    (∀ J, Lloc U 2 (coeff a J)) → Equations U g a →
    ∀ J, (∀ p : ℝ, 1 ≤ p → Wloc U p 1 (coeff a J)) ∧
      (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / 2 → Wloc U q 3 (coeff a J)) := by sorry

end
end OMA.S_mo_471978
