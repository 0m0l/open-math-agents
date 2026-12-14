import OMAStatements.S_oeis_a351243
import Mathlib

namespace A351243
open OMA.S_oeis_a351243

private lemma S_pos {x : ℕ} (h : S x) : 1 ≤ x := by
  induction h with | one => exact le_rfl | minus _ _ _ => omega | plus _ _ _ => omega

private def inS : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m => if m = 1 then true else if m % 3 = 1 then inS f ((m - 1) / 3)
    else if m % 3 = 2 then inS f ((m + 1) / 3) else false

private lemma inS_S {m : ℕ} (h : S m) : ∀ f, m ≤ f → inS f m = true := by
  induction h with
  | one =>
    intro f hf; cases f with | zero => omega | succ f => rw [inS, if_pos rfl]
  | minus x hx ih =>
    intro f hf; have := S_pos hx; cases f with
    | zero => omega
    | succ f =>
      by_cases h1 : 3 * x - 1 = 1
      · rw [inS, if_pos h1]
      · rw [inS, if_neg h1, if_neg (by omega), if_pos (by omega), show (3 * x - 1 + 1) / 3 = x by omega]
        exact ih f (by omega)
  | plus x hx ih =>
    intro f hf; have := S_pos hx; cases f with
    | zero => omega
    | succ f =>
      rw [inS, if_neg (by omega), if_pos (by omega), show (3 * x + 1 - 1) / 3 = x by omega]
      exact ih f (by omega)

private def R : List ℤ :=
  [-116, -110, -104, -102, -98, -82, -68, -66, -62, -60, -50, -48, -46, -44, 0,
    44, 46, 48, 50, 60, 62, 66, 68, 82, 98, 102, 104, 110, 116]

private lemma R_bd : ∀ c ∈ R, -116 ≤ c ∧ c ≤ 116 := by decide
set_option maxRecDepth 100000 in
private lemma R_cl : ∀ c ∈ R, ∀ t ∈ [c + 247 - 1, c + 247 + 1, c - 247 - 1, c - 247 + 1], t % 3 = 0 → t / 3 ∈ R := by decide
set_option maxRecDepth 100000 in
private lemma R_bb : ∀ c ∈ R, inS (247 + c).toNat (247 + c).toNat = false := by decide

theorem dis : ¬ (type_of% @OMA.S_oeis_a351243.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hab⟩ := h 247 (by norm_num) (by decide)
  have ml : ∀ {a}, S a → ∀ c ∈ R, ∀ y : ℕ, (y : ℤ) = 247 * a + c → ¬ S y := fun {a} ha => by
    induction ha with
    | one =>
      intro c hc y hy hS
      have h1 := inS_S hS y le_rfl; have h2 := R_bb c hc
      rw [show (247 + c).toNat = y by omega, h1] at h2; exact Bool.noConfusion h2
    | minus x hx ih =>
      intro c hc y hy hSy
      have := S_pos hx; have := R_bd c hc
      rcases hSy with _ | ⟨z, hz⟩ | ⟨z, hz⟩
      · omega
      · have := S_pos hz; exact ih _ (R_cl c hc (c - 247 + 1) (by simp) (by omega)) z (by omega) hz
      · have := S_pos hz; exact ih _ (R_cl c hc (c - 247 - 1) (by simp) (by omega)) z (by omega) hz
    | plus x hx ih =>
      intro c hc y hy hSy
      have := S_pos hx; have := R_bd c hc
      rcases hSy with _ | ⟨z, hz⟩ | ⟨z, hz⟩
      · omega
      · have := S_pos hz; exact ih _ (R_cl c hc (c + 247 + 1) (by simp) (by omega)) z (by omega) hz
      · have := S_pos hz; exact ih _ (R_cl c hc (c + 247 - 1) (by simp) (by omega)) z (by omega) hz
  exact ml ha 0 (by decide) b (by subst hab; push_cast; ring) hb

end A351243

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351243.main) := A351243.dis
