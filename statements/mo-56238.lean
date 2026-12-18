import Mathlib

/-!
For the damped or undamped driven Mathieu equation, expand in the
amplitude of the periodic coefficient, keeping the unperturbed
oscillator propagation exact. Each correction is one quadrature.
The truncation bound controls both displacement and velocity for
arbitrary continuous forcing. A residual bound also certifies trial
solutions obtained by other means, including the ansatz in the source.

Source: https://mathoverflow.net/questions/56238
Credit: @dzako.
-/

namespace OMA.S_mo_56238

noncomputable section

abbrev State := ℝ×ℝ
abbrev Op := State →L[ℝ] State

def base (β a Ω : ℝ) : Op :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-(a*Ω^2/4)) • ContinuousLinearMap.fst ℝ ℝ ℝ+(-β) • ContinuousLinearMap.snd ℝ ℝ ℝ)

def pulse (q Ω t : ℝ) : Op :=
  (0 : State →L[ℝ] ℝ).prod ((q*Ω^2/2*Real.cos (Ω*t)) • ContinuousLinearMap.fst ℝ ℝ ℝ)

def prop (A : Op) (t : ℝ) : Op := NormedSpace.exp (t • A)

def interaction (A : Op) (q Ω t : ℝ) : Op := prop A (-t) * pulse q Ω t * prop A t

def term (A : Op) (q Ω : ℝ) (f : ℝ → ℝ) (z : State) : ℕ → ℝ → State
  | 0, t => z + ∫ s in 0..t, prop A (-s) (0,f s)
  | n+1, t => ∫ s in 0..t, interaction A q Ω s (term A q Ω f z n s)

def solution (A : Op) (q Ω : ℝ) (f : ℝ → ℝ) (z : State) (t : ℝ) : State :=
  prop A t (∑' n, term A q Ω f z n t)

def rhs (β a q Ω : ℝ) (f : ℝ → ℝ) (t : ℝ) (z : State) : State :=
  (z.2, f t-β*z.2-(a-2*q*Real.cos (Ω*t))*Ω^2/4*z.1)

/- First-order elementary response to a constant force. The velocity is the
derivative of its displacement. The scalar denominator is the squared
modulus of the damped oscillator response at the drive frequency. -/
def harmonic (q Ω c U S : ℝ) (t : ℝ) : State :=
  (c+q*(U*Real.cos (Ω*t)+S*Real.sin (Ω*t)),
   q*Ω*(-U*Real.sin (Ω*t)+S*Real.cos (Ω*t)))

theorem main : ∀ (β a q Ω : ℝ) (f : ℝ → ℝ) (z : State), Continuous f →
    let A := base β a Ω
    let V := solution A q Ω f z
    V 0 = z ∧ (∀ t, Summable (fun n ↦ term A q Ω f z n t)) ∧
    (∀ t, HasDerivAt V (rhs β a q Ω f t (V t)) t) ∧
    (∀ T H : ℝ, 0 ≤ T → 0 ≤ H → (∀ s, |s| ≤ T → |f s| ≤ H) →
      let E := Real.exp (T*‖A‖)
      let K := E^2*(|q| *Ω^2/2)
      let C := ‖z‖+T*E*H
      ∀ N : ℕ, ∀ t : ℝ, |t| ≤ T →
        ‖V t-prop A t (∑ n ∈ Finset.range N, term A q Ω f z n t)‖ ≤
          E*C*(Real.exp (K*|t|)-∑ n ∈ Finset.range N, (K*|t|)^n/(n.factorial:ℝ))) ∧
    (∀ (T δ ε : ℝ) (Z Z' : ℝ → State), 0 ≤ T → ‖Z 0-z‖ ≤ δ →
      (∀ s ∈ Set.Icc 0 T, HasDerivAt Z (Z' s) s ∧ ‖Z' s-rhs β a q Ω f s (Z s)‖ ≤ ε) →
      ∀ t ∈ Set.Icc 0 T, ‖Z t-V t‖ ≤ gronwallBound δ (‖A‖+|q| *Ω^2/2) ε t) ∧
    (∀ ω t : ℝ, let m := fun s ↦ 1-q/2*Real.cos (Ω*s)
      let u := fun s ↦ Real.cos (ω*s)*m s
      let v := fun s ↦ Real.sin (ω*s)*m s
      u t*deriv v t-deriv u t*v t = ω*(m t)^2) ∧
    (∀ F t : ℝ, let κ := a*Ω^2/4
      let d := κ-Ω^2
      let b := β*Ω
      let D := d^2+b^2
      let c := F/κ
      let U := (Ω^2*c/2)*d/D
      let S := (Ω^2*c/2)*b/D
      let Z := harmonic q Ω c U S
      κ ≠ 0 → D ≠ 0 → 0 ≤ t →
        ‖Z t-solution A q Ω (fun _ ↦ F) (Z 0) t‖ ≤
          gronwallBound 0 (‖A‖+|q| *Ω^2/2) (q^2*Ω^2/2*(|U|+|S|)) t) := by
  sorry

end

end OMA.S_mo_56238
