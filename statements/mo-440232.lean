import Mathlib

open Function
open scoped ContDiff

/-!
# A smooth Fréchet operator for which EP is elliptic but P is not pseudodifferential

Source: https://mathoverflow.net/questions/440232

Scope: the main question under its basic smooth Fréchet hypothesis. We use the
closed circle R/(2π Z), with E = A = d/dx and Pf = f + f(0). The counterexample
is expressed using the standard complete toroidal symbol estimates of type
(1,0), equivalent to the ordinary pseudodifferential class on the circle.
See Ruzhansky–Turunen, arXiv:0805.2892, Section 4 and Remark 4.1.
The optional additional all-Sobolev hypothesis is outside this counterexample.
-/

namespace OMA.S_mo_440232

noncomputable section

/-- Exponential Fourier mode on the circle of period 2π. -/
def wave (n : ℤ) (x : ℝ) : ℂ := Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))

/-- Forward difference of an integer-frequency symbol. -/
def dFreq (a : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) := a (n+1) x - a n x

/-- An equivalent weight to the usual Japanese bracket. -/
def weight (n : ℤ) : ℝ := 1 + |(n:ℝ)|

/-- Smooth complex functions on R/(2π Z), represented by their periodic lifts. -/
def smoothCircle : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Periodic f (2 * Real.pi) ∧ ContDiff ℝ ∞ f}
  zero_mem' := ⟨fun _ => rfl, contDiff_const⟩
  add_mem' := by
    intro f g hf hg
    change Periodic (f + g) _ ∧ ContDiff ℝ ∞ (f + g)
    exact ⟨fun x => by simp only [Pi.add_apply, hf.1 x, hg.1 x], hf.2.add hg.2⟩
  smul_mem' := by
    intro a f hf
    exact ⟨hf.1.smul a, hf.2.const_smul a⟩

abbrev Smooth := ↥smoothCircle
abbrev Operator := Smooth →ₗ[ℂ] Smooth

/-- Uniform bound on the increasing family of derivative seminorms of a lift. -/
def BoundedJet (f : Smooth) (r : ℕ) (B : ℝ) : Prop :=
  ∀ j ≤ r, ∀ x : ℝ, ‖iteratedDeriv j (f : ℝ → ℂ) x‖ ≤ B

/-- Continuity for the usual smooth Fréchet topology, in seminorm form. -/
def FrechetContinuous (P : Operator) : Prop :=
  ∀ r : ℕ, ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (f : Smooth) (B : ℝ), 0 ≤ B → BoundedJet f N B → BoundedJet (P f) r (C * B)

/-- The Fourier mode as an element of the space of smooth periodic functions. -/
def mode (n : ℤ) : Smooth := by
  refine ⟨wave n, ?_, ?_⟩
  · intro x
    unfold wave
    rw [show Complex.I * (n : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (n : ℂ) * (x : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast
          ring]
    simp [Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
  · unfold wave
    have h : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    exact (contDiff_const.mul h).cexp

/-- The exact full toroidal symbol, recovered by applying P to each mode. -/
def symbol (P : Operator) (n : ℤ) (x : ℝ) : ℂ := wave (-n) x * (P (mode n) : ℝ → ℂ) x

/-- The usual order-m toroidal class S^m_{1,0}, including all mixed estimates. -/
def HasOrder (P : Operator) (m : ℝ) : Prop :=
  ∀ r j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (x : ℝ),
    ‖iteratedDeriv j (((dFreq^[r]) (symbol P)) n) x‖ ≤ C * weight n ^ (m - (r : ℝ))

def IsElliptic (P : Operator) (m : ℝ) : Prop :=
  HasOrder P m ∧ ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ (n : ℤ) (x : ℝ),
    R ≤ |(n : ℝ)| → c * weight n ^ m ≤ ‖symbol P n x‖

def Target : Prop :=
  ∃ P E A : Operator,
    FrechetContinuous P ∧ Surjective P ∧
    FrechetContinuous E ∧ FrechetContinuous A ∧ IsElliptic E 1 ∧ HasOrder A 1 ∧
    E.comp P = A ∧ ¬ ∃ m : ℝ, HasOrder P m

/-- The requested implication fails even for a surjective P and A = E. -/
theorem main : Target := by
  sorry

end

end OMA.S_mo_440232
