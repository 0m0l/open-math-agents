import Mathlib

/-!
# Tensoring an operator on the real line with the identity on BMO

Liding Yao asks whether acting in the second variable preserves ordinary
bounded mean oscillation on the plane, and asks about one-dimensional BMO
and essential-supremum bounds as additional hypotheses.

Source: https://mathoverflow.net/questions/488320
-/

namespace OMA.S_mo_488320

open Filter MeasureTheory Set

/-- The local Lᵖ space, represented by measurable functions up to a.e. equality. -/
def LocalP (p : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, MemLp f (ENNReal.ofReal p) (volume.restrict (Icc a b))

/-- Local integrability to power p on every compact coordinate rectangle. -/
def PlaneP (p : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b c d : ℝ, MemLp (fun z : ℝ × ℝ => F z.1 z.2) (ENNReal.ofReal p)
    ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)))

/-- Acting in the second variable on each slice. -/
def tensor (T : (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  T (F x) y

/-- A locally Lᵖ-continuous linear map into C₀, written on representatives.
The last bound is the usual continuous-seminorm estimate for the Fréchet
topology on local Lᵖ. The single compact interval may depend on the map. -/
def LocalOperator (p : ℝ) (T : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  (∀ f g, LocalP p f → LocalP p g → T (f+g) = T f + T g) ∧
  (∀ (c : ℝ) f, LocalP p f → T (c • f) = c • T f) ∧
  (∀ f g, LocalP p f → LocalP p g → f =ᵐ[volume] g → T f = T g) ∧
  (∀ f, LocalP p f → Continuous (T f) ∧ Tendsto (T f) (cocompact ℝ) (nhds 0)) ∧
  ∃ a b C : ℝ, 0 ≤ C ∧ ∀ f, LocalP p f → ∀ y, |T f y| ≤
    C * (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc a b))).toReal

/-- Square mean-oscillation bound with arbitrary centers. For locally integrable
functions the conventional centers given by the square averages change the
bound by at most a factor of two. -/
def squareOsc (F : ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ a b l : ℝ, 0 < l → ∃ c : ℝ,
    (∫ x in a..a+l, ∫ y in b..b+l, |F x y-c|) ≤ C*l^2

/-- Yao's principal question, in its affirmative form. For a finite local Lᵖ
exponent, does every bounded linear map to C₀ yield a bounded operator on
ordinary BMO of the plane when applied in the second coordinate?

The one-dimensional BMO and L∞ hypotheses and the strong-BMO question are
examined separately in the accompanying proof. -/
theorem main :
    ∀ p : ℝ, 1 ≤ p → ∀ T, LocalOperator p T →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : ℝ → ℝ → ℝ) (C : ℝ),
        PlaneP p F → 0 ≤ C → squareOsc F C →
        PlaneP p (tensor T F) ∧ squareOsc (tensor T F) (K*C) := by sorry

end OMA.S_mo_488320
