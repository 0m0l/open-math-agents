import Mathlib
/-! # Which quasi-symplectic groupoids are symplectic groupoids?
https://mathoverflow.net/questions/398196

Counterexample on the pair Lie groupoid of the real line.  The arrow (x,y)
goes from y to x. Composable pairs are parametrized by (x,y,z), with
product (x,z). The algebroid at x consists of vectors (a,0) at (x,x),
and its anchor takes (a,0) to a. -/
namespace OMA.S_mo_398196
open scoped ContDiff
abbrev G := ℝ × ℝ
abbrev C := ℝ × ℝ × ℝ
abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) := E → ContinuousAlternatingMap ℝ E ℝ (Fin k)
noncomputable def pull {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (f : E → F) (w : Form F k) : Form E k := fun x => (w (f x)).compContinuousLinearMap (fderiv ℝ f x)
def rad (w : Form G 2) (g v : G) := ∀ u : G, w g ![v,u] = 0

theorem main : ∃ (w : Form G 2) (b : Form ℝ 3),
    b = 0 ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ b ∧ extDeriv b = 0 ∧
    extDeriv w = pull Prod.fst b - pull Prod.snd b ∧
    pull (fun p : C => (p.1,p.2.2)) w = pull (fun p : C => (p.1,p.2.1)) w + pull (fun p : C => p.2) w ∧
    (∀ g v : G, rad w g v → v.1 = 0 → v.2 = 0 → v = (0,0)) ∧
    (¬ ∀ g v : G, rad w g v → v = (0,0)) := by sorry
end OMA.S_mo_398196
