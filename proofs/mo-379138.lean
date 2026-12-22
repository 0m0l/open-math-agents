import OMAStatements.S_mo_379138
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

/-! Wang Ming's question and the supporting-line/minimax discussion by katago,
Denis Serre, and Jason Gaitonde: https://mathoverflow.net/questions/379138.
The merged proof by @lucasfreund2-cmd uses convex separation. Here the open lower quadrant can
be separated directly from the closed upper quadrants above the value pairs.
The coordinate rays determine the signs of both separating coefficients.
Source: https://github.com/lefttosolve2/open-math-agents/blob/786dcd5883a8b33fd3a3e17c2a1ce335da79119a/proofs/mo-379138.lean
-/

open Set

theorem OMA.solution : type_of% @OMA.S_mo_379138.main := by
  intro f g ε hf hg he major
  let T : Set (ℝ × ℝ) := {p | ∃ x ∈ Icc (0 : ℝ) 1, f x ≤ p.1 ∧ g x ≤ p.2}
  have convex : Convex ℝ T := by
    rintro p ⟨x, hx, hfx, hgx⟩ q ⟨y, hy, hfy, hgy⟩ a b ha hb hab
    refine ⟨_, hf.1 hx hy ha hb hab, (hf.2 hx hy ha hb hab).trans ?_,
      (hg.2 hx hy ha hb hab).trans ?_⟩ <;>
      change _ ≤ a * _ + b * _ <;> simp only [smul_eq_mul] <;> gcongr
  have disjoint : Disjoint (Iio ε ×ˢ Iio ε) T := by
    rw [Set.disjoint_left]
    rintro p ⟨hp, hq⟩ ⟨x, hx, hfx, hgx⟩
    exact (major x hx).not_ge (max_le (hfx.trans hp.le) (hgx.trans hq.le))
  obtain ⟨φ, c, low, high⟩ := geometric_hahn_banach_open
    ((convex_Iio ε).prod (convex_Iio ε)) (isOpen_Iio.prod isOpen_Iio) convex disjoint
  let a := φ (1, 0)
  let b := φ (0, 1)
  have coords (u v : ℝ) : φ (u, v) = u * a + v * b := by
    rw [show (u, v) = u • (1, 0) + v • (0, 1) by ext <;> simp, map_add, map_smul, map_smul]
    rfl
  have hc : 0 < c := by simpa using low (0 : ℝ × ℝ) ⟨he, he⟩
  have sign (s : ℝ) (h : ∀ t < ε, t * s < c) : 0 ≤ s := by
    by_contra! hs
    have := h (c / s) ((div_neg_of_pos_of_neg hc hs).trans he)
    simp [hs.ne] at this
  have ha := sign a fun t ht => by simpa [coords] using low (t, 0) ⟨ht, he⟩
  have hb := sign b fun t ht => by simpa [coords] using low (0, t) ⟨he, ht⟩
  have pos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < f x * a + g x * b := by
    rw [← coords]
    exact hc.trans_le (high _ ⟨x, hx, le_rfl, le_rfl⟩)
  have hab : 0 < a + b := by
    by_contra! h
    have := pos 0 ⟨le_rfl, zero_le_one⟩
    simp [show a = 0 by linarith, show b = 0 by linarith] at this
  refine ⟨a / (a + b), ⟨div_nonneg ha hab.le, (div_le_one hab).2 (by linarith)⟩, fun x hx => ?_⟩
  rw [show 1 - a / (a + b) = b / (a + b) by field_simp; ring,
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  exact div_pos (by linarith [pos x hx]) hab
