import OMAReductions.R_Erdos462_erdos_462_R1
import Mathlib.Tactic.Linarith

-- Reduction Erdos462.erdos_462.R1.H1.R1 of step Erdos462.erdos_462.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos462_erdos_462_R1_H1_R1

def H1 : Prop :=
  ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → riemannZeta z ≠ 0

def H2 : Prop :=
  ∀ z : ℂ, 1 ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0

def H3 : Prop :=
  ∀ z : ℂ, z.re < 1 / 2 →
    (∀ n : ℕ, z ≠ -2 * ((n : ℂ) + 1)) →
    riemannZeta z = 0 → (1 - z ≠ 1 ∧ riemannZeta (1 - z) = 0)

theorem main : H1 → H2 → H3 → OMA.R_Erdos462_erdos_462_R1.H1 := by
  intro hStrip hOuter hReflect
  have noZerosRight (w : ℂ) (hw : 1 / 2 < w.re) (hwPole : w ≠ 1) :
      riemannZeta w ≠ 0 := by
    rcases lt_or_ge w.re 1 with hInside | hOutside
    · exact hStrip w hw hInside
    · exact hOuter w hOutside hwPole
  change RiemannHypothesis
  unfold RiemannHypothesis
  intro z
  intros
  have hz : riemannZeta z = 0 := by assumption
  have hzPole : z ≠ 1 := by assumption
  rcases lt_trichotomy z.re (1 / 2) with hLeft | hLine | hRight
  · have hNontrivial : ∀ n : ℕ, z ≠ -2 * ((n : ℂ) + 1) := by
      first
      | assumption
      | intro n hn
        have h : ¬ ∃ m : ℕ, z = -2 * ((m : ℂ) + 1) := by assumption
        exact h ⟨n, hn⟩
    obtain ⟨hReflectedPole, hReflectedZero⟩ := hReflect z hLeft hNontrivial hz
    have hReflectedRe : (1 - z).re = 1 - z.re := by
      simp only [Complex.sub_re, Complex.one_re]
    have hReflectedRight : 1 / 2 < (1 - z).re := by
      linarith only [hReflectedRe, hLeft]
    exact (noZerosRight (1 - z) hReflectedRight hReflectedPole hReflectedZero).elim
  · exact hLine
  · exact (noZerosRight z hRight hzPole hz).elim

end OMA.R_Erdos462_erdos_462_R1_H1_R1
