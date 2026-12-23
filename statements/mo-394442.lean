import Mathlib

namespace OMA.S_mo_394442

open scoped Manifold ContDiff
open ChartedSpace ComplexConjugate

abbrev E (n : ℕ) := Fin n → ℂ
abbrev D (k : ℕ) := Fin k → ℝ

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]

abbrev Form (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E n) X] (k : ℕ) :=
  atlas (E n) X → E n → ContinuousAlternatingMap ℝ (E n) ℂ (Fin k)

def ClosedForm (w : Form n X k) : Prop :=
  ∀ c, ContDiffOn ℝ ∞ (w c) c.val.target ∧ ∀ x ∈ c.val.target,
    extDeriv (w c) x = 0 ∧ ∀ d : atlas (E n) X, c.val.symm x ∈ d.val.source →
      ∀ v, w c x v = w d (d.val (c.val.symm x)) (fderiv ℝ (d.val ∘ c.val.symm) x ∘ v)

structure Cube (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E n) X] (k : ℕ) where
  c : atlas (E n) X
  f : D k → E n
  smooth : ContDiff ℝ ∞ f
  inside : Set.MapsTo f (Set.Icc 0 1) c.val.target

noncomputable def face (a : Cube n X k) (i : Fin k) (b : ℝ) (u : Set.Icc (0 : D k) 1) : X :=
  let t := u.val
  a.c.val.symm (a.f fun j => if j = i then b else if j < i then t j
    else t ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)

def Cycle (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E n) X] (k : ℕ) :=
  {z : Cube n X k →₀ ℤ // ∀ h : (Set.Icc (0 : D k) 1 → X) → ℤ,
    z.sum (fun a m => m * ∑ i : Fin k, (-1 : ℤ) ^ i.val *
      (h (face a i 1) - h (face a i 0))) = 0}

noncomputable def period (w : Form n X k) (z : Cycle n X k) : ℂ :=
  z.val.sum fun a m => (m : ℂ) * ∫ t in Set.Icc (0 : D k) 1,
    w a.c (a.f t) (fun i => fderiv ℝ a.f t (Pi.single i 1))

def Kahler (w : Form n X 2) : Prop :=
  ClosedForm w ∧ ∀ c x, x ∈ c.val.target →
    (∀ v, (w c x v).im = 0 ∧ w c x (Complex.I • v) = w c x v) ∧
    ∀ v : E n, v ≠ 0 → 0 < (w c x ![v, Complex.I • v]).re

def PureForm (w : Form n X k) (p : Fin (k + 1)) : Prop :=
  ClosedForm w ∧ ∀ c x, x ∈ c.val.target → ∀ (u : ℂ), ‖u‖ = 1 → ∀ v,
    w c x (u • v) = u ^ p.val * conj u ^ (k - p.val) * w c x v

-- A rational bilinear pairing in period coordinates. Direct sums of
-- polarized Hodge structures carry the orthogonal sum polarization.
def Polarizable (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E n) X] (k : ℕ) : Prop :=
  ∃ (r : ℕ) (z : Fin r → Cycle n X k) (A : Fin r → Fin r → ℚ),
    (∀ i j, A i j = (-1 : ℚ) ^ k * A j i) ∧
    let B := fun (w v : Form n X k) =>
      ∑ i, ∑ j, (A i j : ℂ) * period w (z i) * conj (period v (z j))
    ∀ p w, PureForm w p →
      (∀ q v, PureForm v q → p ≠ q → B w v = 0) ∧
      ((∃ t, period w t ≠ 0) →
        0 < (Complex.I ^ p.val * (-Complex.I) ^ (k - p.val) * B w w).re)

-- By Kodaira, projectivity is equivalent to a Kähler form with rational periods.
theorem main : ∃ (n : ℕ) (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
    (_ : CompactSpace X) (_ : ChartedSpace (E n) X) (_ : IsManifold 𝓘(ℂ, E n) ∞ X),
    (∃ w : Form n X 2, Kahler w) ∧
    (∀ w : Form n X 2, Kahler w → ∃ z, ∀ a : ℚ, period w z ≠ (a : ℂ)) ∧
    ∃ k : ℕ, Polarizable n X k := by sorry

end OMA.S_mo_394442
