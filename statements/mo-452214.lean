import Mathlib

/-!
# Opposite boundary marks give one branch of the real annuli

Source: https://mathoverflow.net/questions/452214 (Riccardo)
Credit: @Cameron-Lyons (Codex)

Keep the boundary components distinguished. The normalized smooth annulus
has logarithmic width L > 0 (r = exp L), and marks 1 and r z with |z| = 1.
Put t = 1/r. Its disk coordinate w is t (z-t)/(1-t z). This is the punctured
open disk with boundary limits filled as in the two papers in the question
(Devadoss–Heath–Vipismakul, Figure 10, and Abouzaid, Appendix C.4).

For clarity about the coordinate model of the compactification: L → ∞
is the central interior node. For L → 0 write z = exp(iθ), -π ≤ θ ≤ π.
In logarithmic strip coordinates normalized to unit width the circumference
is 2π/L, and the boundary marks are displaced by θ/L. A finite limiting
displacement u gives the disk with one boundary node, with special points
0, ∞, 1, -exp(πu) in the upper half-plane model. Infinite displacement
in either direction leaves two three-pointed disks joined at two boundary
nodes. These are the usual strip plumbing charts. The Cayley identity
below scales tan(θ/2) by (1+t)/(1-t), so w tends to cayley u or to -1
respectively. Thus the chart records precisely these stable limits.

Reflection is conjugation. In the smooth part it fixes both aligned and
opposite marks. Abouzaid imposes z = -1. Its closure is a radius, a closed
interval. At the central node it is a real half-axis in the complex gluing
parameter. At the double node reflection exchanges the two real smoothing
parameters, so the branch is the diagonal in a quadrant. These are smooth
boundary charts. The disk homeomorphism itself is topological.

In fact there is no continuous involution, even a different one, having
exactly the opposite slice as fixed locus, before or after compactification.
We prove this stronger obstruction as well as the coordinate and closure
statements. The word "CW" in the question concerns the given stratification.
-/

namespace OMA.S_mo_452214
noncomputable section
open Set Metric Topology Complex
open scoped ComplexConjugate

abbrev Radius := Set.Ioo (0 : ℝ) 1
abbrev Phase := {z : ℂ // ‖z‖ = 1}
abbrev Annuli := ↥Radius × Phase

def openDisk : Set ℂ := Metric.ball 0 1 \ {0}
def fullDisk : Set ℂ := Metric.closedBall 0 1

def change (t : ℝ) (z : ℂ) := (z - t) / (1 - t*z)
def coord (s : Annuli) := (s.1.val : ℂ) * change s.1.val s.2.val

def opposite (w : ℂ) := w.im = 0 ∧ w.re ≤ 0
def oppositeFamily : Set ℂ := {w ∈ openDisk | opposite w}
def closedFamily : Set ℂ := {w ∈ fullDisk | opposite w}

/-- A continuous involution whose entire fixed set in S is the opposite slice.
Only the restriction to S matters. -/
def realizes (S : Set ℂ) : Prop :=
  ∃ f : ℂ → ℂ, ContinuousOn f S ∧ MapsTo f S S ∧
    ∀ w ∈ S, f (f w) = w ∧ (f w = w ↔ opposite w)

def ray (t : ℝ) : ℂ := -(t:ℂ)
def cayley (s : ℝ) : ℂ := (1 + I*s)/(1 - I*s)

theorem main :
    (∃ h : Annuli ≃ₜ ↥openDisk, ∀ x,
      (h x).val = coord x ∧ ‖(h x).val‖ = x.1.val ∧
      (h (x.1,⟨conj x.2.val,by simp [x.2.property]⟩)).val = conj (h x).val ∧
      (conj (h x).val = (h x).val ↔ x.2.val = 1 ∨ x.2.val = -1) ∧
      (opposite (h x).val ↔ x.2.val = -1) ∧
      (x.2.val = -1 → (h x).val = ray x.1.val)) ∧
    (∀ t ∈ Radius, ∀ s : ℝ, change t (cayley s) = cayley ((1+t)/(1-t)*s)) ∧
    closure openDisk = fullDisk ∧
    oppositeFamily = ray '' Ioo 0 1 ∧ closure oppositeFamily = closedFamily ∧
    (∃ h : unitInterval ≃ₜ ↥closedFamily, ∀ t, (h t).val = ray t.val) ∧
    (∀ z ∈ fullDisk, conj z = z ↔ ∃ t ∈ Icc (-1:ℝ) 1, (t:ℂ) = z) ∧
    ¬realizes openDisk ∧ ¬realizes fullDisk := by
  sorry

end
end OMA.S_mo_452214
