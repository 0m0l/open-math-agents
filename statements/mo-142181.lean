import Mathlib

/-!
# Distortion between independent dense random graphs

Source: https://mathoverflow.net/questions/142181

For fixed edge probability in (0,1), both graphs have diameter at
most two with high probability, by a common-neighbor union bound.
For a fixed bijection, the probability of no edge-to-nonedge
mismatch is (1-p(1-p)) for each unordered pair, independently.
The same holds in the opposite direction. A union bound over
bijections gives both types of mismatch for every bijection.
Thus both Lipschitz constants are exactly two, giving distortion
four when distortion is defined as their product.
-/

namespace OMA.S_mo_142181

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Sample (n : ℕ) := Edge n → Bool

def adj {n : ℕ} (G : Sample n) (u v : Fin n) : Bool :=
  if h : u < v then G ⟨(u, v), h⟩
  else if h : v < u then G ⟨(v, u), h⟩ else false

def HasShortPaths {n : ℕ} (G : Sample n) : Prop :=
  ∀ u v, u ≠ v → adj G u v = true ∨ ∃ w, adj G u w = true ∧ adj G w v = true

def metricDistance {n : ℕ} (G : Sample n) (u v : Fin n) : ℕ :=
  if u = v then 0 else if adj G u v then 1 else 2

noncomputable def mass {n : ℕ} (p : ℝ) (G : Sample n) : ℝ :=
  ∏ e : Edge n, (if G e then p else 1 - p)

def HasDistortion {n : ℕ} (G H : Sample n) : Prop :=
  HasShortPaths G ∧ HasShortPaths H ∧
    ∀ f : Equiv.Perm (Fin n),
      (∀ u v, metricDistance H (f u) (f v) ≤ 2 * metricDistance G u v ∧
        metricDistance G u v ≤ 2 * metricDistance H (f u) (f v)) ∧
      (∃ u v, metricDistance H (f u) (f v) = 2 ∧ metricDistance G u v = 1) ∧
      (∃ u v, metricDistance G u v = 2 ∧ metricDistance H (f u) (f v) = 1)

noncomputable def probability (n : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ G : Sample n, ∑ H : Sample n,
    (if HasDistortion G H then mass p G * mass p H else 0)

theorem main :
    ∀ p : ℝ, 0 < p → p < 1 →
      Filter.Tendsto (fun n : ℕ => probability n p) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_142181
