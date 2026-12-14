import Mathlib

/-!
# Rotation measurements for multicomponent time-dependent Schrödinger systems
Source: https://mathoverflow.net/questions/451516
Credit: @dzako

For a Hermitian matrix evolution the lifted angle of the complex volume of
an evolving frame is the negative integral of the trace. All norm growth
rates vanish. Finite trigonometric traces give an explicit rotation rate.

A quasiperiodic trial column times a carrier phase is tested by its equation
residual. For a finite Fourier trial the coefficient sum below is computable
from the mode amplitudes and the Hamiltonian coefficients. It bounds the
finite-time error uniformly in the initial phases absorbed in the coefficients.

An explicitly driven traceless two-level system starts in the first component.
At least half the population can be transferred to the second component
exactly in the detuning band bounded by the coupling amplitude. This is a
specific resonance observable. It avoids assuming a universal criterion
for breakdown of invariant tori in all quasiperiodic systems.
-/

noncomputable section
namespace OMA.S_mo_451516
open MeasureTheory Filter Matrix
open scoped Topology BigOperators
variable {n k m : ℕ}

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

def field (H : Matrix (Fin n) (Fin n) ℂ) (x : Space n) : Space n :=
  (-Complex.I) • H.toEuclideanLin x

def angle (h : ℝ → ℝ) (t : ℝ) := -(∫ s in 0..t, h s)

def trigTrace {k : ℕ} (a : ℝ) (b w φ : Fin k → ℝ) (t : ℝ) :=
  a + ∑ j, b j * Real.cos (w j*t+φ j)

def primitive {k : ℕ} (a : ℝ) (b w φ : Fin k → ℝ) (t : ℝ) :=
  a*t + ∑ j, b j / w j * (Real.sin (w j*t+φ j)-Real.sin (φ j))

def carrier (w t : ℝ) : ℂ := Complex.exp (Complex.I * (w:ℂ) * (t:ℂ))

def rfreq (δ g : ℝ) := Real.sqrt (δ^2+g^2)

def firstAmp (δ g t : ℝ) : ℂ :=
  (Real.cos (rfreq δ g*t):ℂ) - Complex.I*(δ / rfreq δ g : ℝ)*(Real.sin (rfreq δ g*t):ℂ)

def secondAmp (δ g t : ℝ) : ℂ :=
  -Complex.I*(g / rfreq δ g : ℝ)*(Real.sin (rfreq δ g*t):ℂ)

def labA (δ g ω t : ℝ) := carrier (-ω/2) t * firstAmp δ g t

def labB (δ g ω t : ℝ) := carrier (ω/2) t * secondAmp δ g t

def trial {n : ℕ} (freq : ℝ) (q : ℝ → Space n) (t : ℝ) := carrier (-freq) t • q t

def defect {n : ℕ} (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (freq : ℝ)
    (q q' : ℝ → Space n) (t : ℝ) :=
  q' t + ((-Complex.I) * (freq:ℂ)) • q t - field (H t) (q t)

def modeSum (w : Fin k → ℝ) (v : Fin k → Space n) (t : ℝ) : Space n :=
  ∑ j, carrier (w j) t • v j

def harmonicResidual (freq : ℝ) (w : Fin k → ℝ) (v : Fin k → Space n) (ω : Fin m → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (z : ℝ) : Space n := by
  classical
  exact (∑ j, if z = w j then (Complex.I*((w j:ℂ)-(freq:ℂ))) • v j else 0) +
    ∑ i, ∑ j, if z = ω i+w j then Complex.I • (A i).toEuclideanLin (v j) else 0

def DeterminantAngle : Prop :=
  ∀ {n : ℕ} (H U : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ t i j, HasDerivAt (fun s => U s i j) (((-Complex.I) • H t * U t) i j) t)
    (hH : ∀ t, (H t).IsHermitian) (hc : Continuous (fun t => (H t).trace.re))
    (h0 : U 0 = 1) (t : ℝ),
    (U t).det = Complex.exp (Complex.I * (angle (fun s => (H s).trace.re) t : ℂ))

def MeanRotationError : Prop :=
  ∀ {k : ℕ} (a : ℝ) (b w φ : Fin k → ℝ) (hw : ∀ j, w j ≠ 0)
    (t : ℝ) (ht : 0 < t),
    |angle (trigTrace a b w φ) t / t + a| ≤ (2*∑ j, |b j/w j|)/t

def DrivenEvolution : Prop :=
  ∀ (δ g ω t : ℝ) (hg : g ≠ 0),
    HasDerivAt (labA δ g ω)
      (-Complex.I*(((δ+ω/2:ℝ):ℂ)*labA δ g ω t + g*carrier (-ω) t*labB δ g ω t)) t ∧
    HasDerivAt (labB δ g ω)
      (-Complex.I*(g*carrier ω t*labA δ g ω t - ((δ+ω/2:ℝ):ℂ)*labB δ g ω t)) t

def DrivenInitial : Prop :=
  ∀ (δ g ω : ℝ),
    labA δ g ω 0 = 1 ∧ labB δ g ω 0 = 0

def DrivenResonance : Prop :=
  ∀ (δ g ω : ℝ) (hg : g≠0),
    (∃ t : ℝ, 0 ≤ t ∧ 1/2 ≤ ‖labB δ g ω t‖^2) ↔ |δ|≤|g|

def DistancePreservation : Prop :=
  ∀ {n : ℕ} (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ t, (H t).IsHermitian)
    (u v : ℝ → Space n) (hu : ∀ t, HasDerivAt u (field (H t) (u t)) t)
    (hv : ∀ t, HasDerivAt v (field (H t) (v t)) t) (t : ℝ),
    ‖v t-u t‖=‖v 0-u 0‖

def VanishingGrowth : Prop :=
  ∀ {n : ℕ} (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ t, (H t).IsHermitian)
    (u : ℝ → Space n) (hu : ∀ t, HasDerivAt u (field (H t) (u t)) t) (h0 : u 0 ≠ 0),
    Tendsto (fun t => Real.log (‖u t‖/‖u 0‖)/t) atTop (𝓝 0)

def TrajectoryCertificate : Prop :=
  ∀ {n : ℕ} (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ t, (H t).IsHermitian)
    (u q q' : ℝ → Space n) (freq : ℝ) (hu : ∀ t, HasDerivAt u (field (H t) (u t)) t)
    (hq : ∀ t, HasDerivAt q (q' t) t) {ε T : ℝ} (hT : 0 ≤ T)
    (hr : ∀ s ∈ Set.Icc 0 T, ‖defect H freq q q' s‖ ≤ ε),
    ‖trial freq q T-u T‖ ≤ ‖q 0-u 0‖ + T*ε

def MeanRotation : Prop :=
  ∀ {k : ℕ} (a : ℝ) (b w φ : Fin k → ℝ) (hw : ∀ j, w j ≠ 0),
    Tendsto (fun t => angle (trigTrace a b w φ) t/t) atTop (𝓝 (-a))

def FourierCertificate : Prop :=
  ∀ {m : ℕ} {k : ℕ} {n : ℕ} (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (herm : ∀ s, (H s).IsHermitian)
    (u : ℝ → Space n) (hu : ∀ s, HasDerivAt u (field (H s) (u s)) s)
    (freq : ℝ) (w : Fin k → ℝ) (v : Fin k → Space n) (ω : Fin m → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (K : Finset ℝ)
    (hH : ∀ s x, (H s).toEuclideanLin x = ∑ i, carrier (ω i) s • (A i).toEuclideanLin x)
    (hw : ∀ j, w j ∈ K) (hp : ∀ i j, ω i+w j ∈ K) (T : ℝ) (hT : 0 ≤ T),
    ‖trial freq (modeSum w v) T-u T‖ ≤ ‖modeSum w v 0-u 0‖ +
      T * ∑ z ∈ K, ‖harmonicResidual freq w v ω A z‖

theorem main :
    DeterminantAngle ∧
    MeanRotationError ∧
    DrivenEvolution ∧
    DrivenInitial ∧
    DrivenResonance ∧
    DistancePreservation ∧
    VanishingGrowth ∧
    TrajectoryCertificate ∧
    MeanRotation ∧
    FourierCertificate := by
  sorry

end OMA.S_mo_451516
end
