import OMAStatements.S_mo_379138
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set

theorem OMA.solution : type_of% @OMA.S_mo_379138.main := fun f g ε hf hg hε hmax => by
  have ws {a b u v U V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : u < U) (hv : v < V) :
      a * u + b * v < a * U + b * V := by
    rcases lt_or_eq_of_le ha with ha | rfl
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha) (mul_le_mul_of_nonneg_left hv.le hb)
    · simpa [show b = 1 by linarith] using hv
  have sn {a c : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 0 < c + t * a) : 0 ≤ a := by
    by_contra ha; have ha' : a < 0 := lt_of_not_ge ha
    have hc : 0 < c := by simpa using h 0 le_rfl
    have hz := h (-c / a) (div_nonneg_of_nonpos (by linarith) ha'.le)
    rw [div_mul_cancel₀ _ ha'.ne] at hz; linarith
  let C : Set (ℝ × ℝ) := {p | ∃ x ∈ Icc (0 : ℝ) 1, f x - ε < p.1 ∧ g x - ε < p.2}
  have hCo : IsOpen C := by
    rw [show C = ⋃ x ∈ Icc (0 : ℝ) 1, {p : ℝ × ℝ | f x - ε < p.1 ∧ g x - ε < p.2} by ext p; simp [C, and_assoc, and_left_comm]]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hCc : Convex ℝ C := by
    rintro p ⟨x, hx, hpx, hpy⟩ q ⟨y, hy, hqx, hqy⟩ a b ha hb hab
    refine ⟨a * x + b * y, by simpa only [smul_eq_mul] using hf.1 hx hy ha hb hab, ?_, ?_⟩
    · change f (a * x + b * y) - ε < a * p.1 + b * q.1
      have := show f (a * x + b * y) ≤ a * f x + b * f y by simpa only [smul_eq_mul] using hf.2 hx hy ha hb hab
      have := ws ha hb hab hpx hqx; have := congrArg (fun t : ℝ => t * ε) hab; nlinarith
    · change g (a * x + b * y) - ε < a * p.2 + b * q.2
      have := show g (a * x + b * y) ≤ a * g x + b * g y by simpa only [smul_eq_mul] using hg.2 hx hy ha hb hab
      have := ws ha hb hab hpy hqy; have := congrArg (fun t : ℝ => t * ε) hab; nlinarith
  have h0 : (0 : ℝ × ℝ) ∉ C := fun ⟨x, hx, hfx, hgx⟩ =>
    (not_lt_of_ge (max_le (by simpa using hfx : f x < ε).le (by simpa using hgx : g x < ε).le)) (hmax x hx)
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hCc hCo h0
  let a := φ (1, 0); let b := φ (0, 1)
  have hc (u v : ℝ) : φ (u, v) = u * a + v * b := by
    rw [show (u, v) = u • (1, 0) + v • (0, 1) by ext <;> simp, map_add, map_smul, map_smul]; rfl
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ha : 0 ≤ a := sn (c := f 0 * a + g 0 * b) fun t ht => by
    have := hφ (f 0 + t, g 0) ⟨0, h00, by linarith, by linarith⟩
    rw [map_zero, hc] at this; nlinarith
  have hb : 0 ≤ b := sn (c := f 0 * a + g 0 * b) fun t ht => by
    have := hφ (f 0, g 0 + t) ⟨0, h00, by linarith, by linarith⟩
    rw [map_zero, hc] at this; nlinarith
  have hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a * f x + b * g x := fun x hx => by
    have := hφ (f x, g x) ⟨x, hx, by linarith, by linarith⟩
    rw [map_zero, hc] at this; nlinarith
  have hab : 0 < a + b := by
    by_contra h
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have := hp 0 h00; simp [ha0, hb0] at this
  exact ⟨a / (a + b), ⟨div_nonneg ha hab.le, (div_le_one hab).mpr (by linarith)⟩, fun x hx => by
    rw [show a / (a + b) * f x + (1 - a / (a + b)) * g x = (a * f x + b * g x) / (a + b) by field_simp; ring]
    exact div_pos (hp x hx) hab⟩
