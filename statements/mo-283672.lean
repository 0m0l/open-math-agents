import Mathlib

namespace OMA.S_mo_283672
noncomputable section
open scoped BoundedContinuousFunction Distributions ContDiff RealInnerProductSpace
namespace Silva

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Test (n : ℕ) := 𝓓((⊤ : TopologicalSpace.Opens (E n)), ℂ)
variable {n : ℕ}

structure Body (O : Set (E n)) where
  carrier : Set (E n)
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  sub : carrier ⊆ O

variable {O : Set (E n)}
instance (K : Body O) : CompactSpace K.carrier := isCompact_iff_compactSpace.mp K.compact

/-- Full Taylor data through order m, with the maximum of operator norms. -/
abbrev Jet (n m : ℕ) := (i : Fin (m+1)) → (E n) [×i.val]→L[ℝ] ℂ

/-- The exponential pairing on the primal and dual Euclidean spaces.
Taking the supremum over y in K gives precisely the support-function weight. -/
def liftJet (m : ℕ) (f : E n → ℂ) (x y : E n) : Jet n m :=
  fun i => Real.exp ⟪x, y⟫ • iteratedFDeriv ℝ i.val f x

def Bound (K : Body O) (m : ℕ) (f : E n → ℂ) (B : ℝ) :=
  ∀ x : E n, ∀ y : K.carrier, ‖liftJet m f x y‖ ≤ B

def H (O : Set (E n)) : Submodule ℂ (E n → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∀ (K : Body O) (m : ℕ), ∃ B : ℝ, Bound K m f B}
  zero_mem' := by
    refine ⟨contDiff_zero_fun, fun K m => ⟨0, fun x y => ?_⟩⟩
    have h : liftJet m (0 : E n → ℂ) x y = 0 := by
      funext i
      simp [liftJet, iteratedFDeriv_zero]
    rw [h, norm_zero]
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, fun K m => ?_⟩
    obtain ⟨a, ha⟩ := hf.2 K m
    obtain ⟨b, hb⟩ := hg.2 K m
    refine ⟨a+b, fun x y => ?_⟩
    have he : liftJet m (f + g) x y = liftJet m f x y + liftJet m g x y := by
      funext i
      simp only [liftJet, Pi.add_apply, iteratedFDeriv_add_apply
        (contDiff_infty.mp hf.1 i.val).contDiffAt (contDiff_infty.mp hg.1 i.val).contDiffAt,
        smul_add]
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (ha x y) (hb x y))
  smul_mem' := by
    intro c f hf
    refine ⟨hf.1.const_smul c, fun K m => ?_⟩
    obtain ⟨a, ha⟩ := hf.2 K m
    refine ⟨‖c‖ * a, fun x y => ?_⟩
    have he : liftJet m (c • f) x y = c • liftJet m f x y := by
      funext i
      simp only [liftJet, Pi.smul_apply, iteratedFDeriv_const_smul_apply
        (contDiff_infty.mp hf.1 i.val).contDiffAt, smul_comm (Real.exp _) c]
    rw [he, norm_smul]
    exact mul_le_mul_of_nonneg_left (ha x y) (norm_nonneg _)

/-- Continuity for the projective limit in its seminorm criterion.
Finite collections of bounds combine by taking the compact convex hull of the
union inside convex O and the largest order. Empty K gives the zero seminorm. -/
def IsSilva (O : Set (E n)) (T : Test n →L[ℂ] ℂ) : Prop :=
  ∃ F : H O →ₗ[ℂ] ℂ, (∀ f : Test n, ∃ h : (⇑f) ∈ H O, F ⟨f,h⟩ = T f) ∧
    ∃ (K : Body O) (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ f : H O, ∀ B : ℝ, 0 ≤ B → Bound K m f B → ‖F f‖ ≤ C * B

/-- An order-zero functional on continuous sections over Sⁿ × K, with
restriction along the exponential jet lift, extended by zero
at the north pole of the one-point compactification. -/
def SphereExtension (O : Set (E n)) (T : Test n →L[ℂ] ℂ) : Prop :=
  ∃ (K : Body O) (m : ℕ)
    (L : ((OnePoint (E n) × K.carrier) →ᵇ Jet n m) →L[ℂ] ℂ),
    ∀ f : Test n, ∃ s : ((OnePoint (E n) × K.carrier) →ᵇ Jet n m),
      (∀ y, s (OnePoint.infty, y) = 0) ∧ (∀ x : E n, ∀ y : K.carrier, s (x, y) = liftJet m f x y) ∧
      L s = T f

end Silva
open Silva

theorem main : ∀ (n : ℕ) (O : Set (E n)), IsOpen O → Convex ℝ O →
    ∀ T : Test n →L[ℂ] ℂ, IsSilva O T ↔ SphereExtension O T := by sorry

end
end OMA.S_mo_283672
