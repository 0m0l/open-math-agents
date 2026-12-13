import Mathlib

namespace OMA.S_mo_342371

def IsKnotPartition (m : ℕ) (t : Fin (m + 1) → ℝ) : Prop :=
  0 < m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1

def HasMeshSize {m : ℕ} (t : Fin (m + 1) → ℝ) (h : ℝ) : Prop :=
  ∀ j : Fin m, t j.succ - t j.castSucc ≤ h

def IsSpline (k : ℕ) {m : ℕ} (t : Fin (m + 1) → ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) g (Set.Icc (0 : ℝ) 1) ∧
  ∀ j : Fin m, ∃ p : Polynomial ℝ, p.natDegree < k ∧
    ∀ x ∈ Set.Icc (t j.castSucc) (t j.succ), g x = p.eval x

def IsL2SplineProj (k : ℕ) {m : ℕ} (t : Fin (m + 1) → ℝ) (f g : ℝ → ℝ) : Prop :=
  IsSpline k t g ∧
  ∀ s : ℝ → ℝ, IsSpline k t s → ∫ x in (0 : ℝ)..1, (f x - g x) * s x = 0

def HasUniformDerivBound (k r : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), IsKnotPartition m t →
    ∀ (f g : ℝ → ℝ), ContDiff ℝ ⊤ f → IsL2SplineProj k t f g →
    ∀ (B : ℝ), 0 ≤ B → (∀ y ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv r f y| ≤ B) →
    ∀ (j : Fin m) (x : ℝ), x ∈ Set.Ioo (t j.castSucc) (t j.succ) →
      |iteratedDeriv r g x| ≤ C * B

def HasMeshDerivRate (k r : ℕ) : Prop :=
  ∃ (ω : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
    ∀ (h : ℝ), 0 < h → h ≤ δ →
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), IsKnotPartition m t → HasMeshSize t h →
    ∀ (f g : ℝ → ℝ), ContDiff ℝ ⊤ f → IsL2SplineProj k t f g →
    ∀ (B : ℝ), 0 ≤ B → (∀ y ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv k f y| ≤ B) →
    ∀ (j : Fin m) (x : ℝ), x ∈ Set.Ioo (t j.castSucc) (t j.succ) →
      |iteratedDeriv r (fun z => f z - g z) x| ≤ ω h * B

theorem main :
    ∃ k r : ℕ, 2 ≤ k ∧ 1 ≤ r ∧ r ≤ k - 1 ∧
      (HasUniformDerivBound k r ∨ HasMeshDerivRate k r) := by
  sorry

end OMA.S_mo_342371
