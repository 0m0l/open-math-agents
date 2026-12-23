import Mathlib

noncomputable section
namespace OMA.S_mo_181603
open MeasureTheory Set
open scoped ContDiff

-- Time has coordinate none, spatial coordinates are indexed by some i.
abbrev E (n : ℕ) := EuclideanSpace ℝ (Option (Fin n))
abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def D (j : Option (Fin n)) (f : E n → ℂ) (x : E n) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

def L (B : Fin n → E n → ℂ) (φ : E n → ℂ) (x : E n) : ℂ :=
  D none φ x + ∑ i : Fin n, (D (some i) (D (some i) φ) x - B i x * D (some i) φ x)

def ClassicalFP (B : Fin n → E n → ℂ) (g : E n → ℂ) (x : E n) : Prop :=
  D none g x = ∑ i : Fin n, (D (some i) (D (some i) g) x +
    D (some i) (fun y => g y * B i y) x)

def space (x : E n) : X n := WithLp.toLp 2 (fun i => x (some i))
def initial (y : X n) : E n := WithLp.toLp 2 (fun i => Option.elim i 0 y)
def drift (Ψ : X n → ℝ) (i : Fin n) : E n → ℂ :=
  D (some i) (fun x => ↑(Ψ (space x)))

def posTime (n : ℕ) : Set (E n) := {x | 0 < x none}

-- Complex test functions combine the two real identities for their real and imaginary parts.
def WeakFP (Ψ : X n → ℝ) (ρ : E n → ℝ) (ρ₀ : X n → ℝ) : Prop :=
  ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun y => φ (initial y) * (ρ₀ y : ℂ)) ∧
    (∫ x in posTime n, (ρ x : ℂ) * L (drift Ψ) φ x) +
      (∫ y, φ (initial y) * (ρ₀ y : ℂ)) = 0

open scoped FourierTransform
open FourierTransform

-- With the negative Fourier phase, -P is the symbol of ∂t - Δ.
def q (x : ℝ) : ℂ := -2 * Real.pi * Complex.I * x
def P (w : E n) : ℂ := q (w none) + ∑ i : Fin n, q (w (some i)) ^ 2
def R (w : E n) : ℝ := Real.sqrt (1 + ‖P w‖)
def crossFP (B : Fin n → E n → ℂ) (a : E n → ℂ) (i : Fin n) (x : E n) :=
  2 * D (some i) a x - B i x * a x
def locF (r a : E n → ℂ) := 𝓕 (fun x => r x * a x)
def weight (m : ℕ) (F : E n → ℂ) (w : E n) := R w ^ m * ‖F w‖
def energy (m : ℕ) (F : E n → ℂ) :=
  MemLp (weight m F) 2 volume

def loss (n : ℕ) := (volume : Measure (E n)).integrablePower

-- Heat volume potential and its negative spatial derivative, in frequency
-- variables. Only homogeneous estimates are used at low frequency.
def heat (F : E n → ℂ) (w : E n) := -F w / P w
def flux (i : Fin n) (F : E n → ℂ) (w : E n) := q (w (some i)) * heat F w

-- Parabolic order two for the scalar potential and one for the flux.
def Gains (m : ℕ) (F : E n → ℂ) : Prop :=
  eLpNorm (fun w => ‖P w‖ * weight m (heat F) w) 2 volume ≤
    eLpNorm (weight m F) 2 volume ∧
  ∀ i : Fin n, eLpNorm (fun w => Real.sqrt ‖P w‖ * weight m (flux i F) w) 2 volume ≤
    eLpNorm (weight m F) 2 volume

-- Physical L² estimates for ∂t(Γ*f) and ∂j(−∂iΓ*f), specified
-- by the Fourier symbols of the differentiated potentials.
def L2Output (f Dhat : E n → ℂ) : Prop :=
  ∃ v : Lp ℂ 2 (volume : Measure (E n)), (⇑(𝓕 v : Lp ℂ 2 (volume : Measure (E n)))) =ᵐ[volume] Dhat ∧
    ‖v‖ₑ ≤ eLpNorm f 2 volume

def VolumeEstimates (f : E n → ℂ) : Prop :=
  L2Output f (fun w => -q (w none) * heat (𝓕 f) w) ∧
  ∀ i j : Fin n, L2Output f (fun w => -q (w (some j)) * flux i (𝓕 f) w)

def Stage (r : E n → ℂ) (B : Fin n → E n → ℂ) (K : Set (E n)) (m : ℕ) : Prop :=
  ∀ a : E n → ℂ, ContDiff ℝ ∞ a → tsupport a ⊆ K →
    -- IV §3 (3.2) has zero data here, even before imposing a trace norm.
    ((∀ y, a (initial y) = 0) ∧
      ∀ (φ : X n → ℝ) (H : E n → X n → ℂ),
        (fun x => ∫ y, H x y * (a (initial y) * (φ y : ℂ))) = 0) ∧
    (∀ w, P w ≠ 0 → locF r a w = heat (locF r (L B a)) w +
      ∑ i, flux i (locF r (crossFP B a i)) w) ∧
    (∀ b : E n → ℂ, b = L B a ∨ (∃ i, b = crossFP B a i) →
      Integrable (fun x => r x * b x) ∧ MemLp (fun x => r x * b x) 2 volume ∧
      energy m (locF r b) ∧ Gains m (locF r b) ∧ VolumeEstimates (fun x => r x * b x)) ∧
    energy (m+1) (locF r a)

def BootstrapAt (ρ : E n → ℝ) (B : Fin n → E n → ℂ) (z : E n) : Prop :=
  ∃ s : ℕ → ℝ, StrictAnti s ∧ (∀ m, 0 < s m) ∧
    Metric.closedBall z (s 0) ⊆ posTime n ∧
    (∀ m, Stage (fun x => ↑(ρ x)) B (Metric.closedBall z (s (m+1))) m) ∧
    ∀ k : ℕ, ∃ a : E n → ℂ, ContDiff ℝ ∞ a ∧
      tsupport a ⊆ Metric.closedBall z (s (2*(k + loss n)+1)) ∧
      EqOn a (fun _ => 1) (Metric.ball z (s (2*(k + loss n)+2))) ∧
      let F := locF (fun x => ↑(ρ x)) a
      Integrable (fun w => ‖w‖ ^ k * ‖F w‖) ∧
      (∀ p : ENNReal, MemLp (iteratedFDeriv ℝ k (𝓕⁻ F)) p
        (volume.restrict (Metric.closedBall z (s (2*(k + loss n)+2))))) ∧
      (∀ x, ‖iteratedFDeriv ℝ k (𝓕⁻ F) x‖ ≤ (2 * Real.pi) ^ k *
        ∫ w, ‖w‖ ^ k * ‖F w‖) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball z (s (2*(k + loss n)+2))), (ρ x : ℂ) = 𝓕⁻ F x)

-- Smooth representative on positive time, with all derivatives locally in every Lᵖ.
theorem main : ∀ (n : ℕ) (Ψ : X n → ℝ) (ρ : E n → ℝ) (ρ₀ : X n → ℝ),
    ContDiff ℝ ∞ Ψ →
    (∀ T : ℝ, 0 < T → IntegrableOn ρ {x | 0 < x none ∧ x none < T}) →
    WeakFP Ψ ρ ρ₀ →
    (∀ z ∈ posTime n, BootstrapAt ρ (drift Ψ) z) ∧
    ∃ g : E n → ℂ, (∀ᵐ x ∂volume.restrict (posTime n), (ρ x : ℂ) = g x) ∧
      ContDiffOn ℝ ∞ g (posTime n) ∧
      (∀ x ∈ posTime n, g x = ↑(g x).re ∧ ClassicalFP (drift Ψ) g x) ∧
      ∀ (k : ℕ) (p : ENNReal) (K : Set (E n)), IsCompact K → K ⊆ posTime n →
        MemLp (iteratedFDeriv ℝ k g) p (volume.restrict K) := by sorry

end OMA.S_mo_181603
