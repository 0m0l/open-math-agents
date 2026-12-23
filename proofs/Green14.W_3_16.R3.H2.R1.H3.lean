import OMAReductions.R_Green14_W_3_16_R3_H2_R1
import Mathlib

/-! A nine-term progression with no paired blue point gives a red triple. -/
-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H3

open Set OMA.R_Green14_W_3_16_R3_H2_R1

private abbrev Point := Icc (1 : ℕ) 238

private def reflect (x : Point) : Point :=
  ⟨239 - x.val, by have := x.property; simp only [mem_Icc] at *; omega⟩

private def cell (a d : Fin 9) (i : Fin 3) : Fin 9 :=
  ⟨(a.val + i.val * d.val) % 9, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem nine :
    ∀ f : Fin 9 → Fin 2, ∃ a d : Fin 9,
      0 < d.val ∧ a.val + 2 * d.val < 9 ∧
      ∀ i : Fin 3, f (cell a d i) = f a := by
  decide +kernel

private theorem colour_zero {b : Fin 2} (h : b ≠ 1) : b = 0 := by
  fin_cases b <;> simp_all

private theorem paired_cover : OMA.R_Green14_W_3_16_R3_H2_R1.H3 := by
  classical
  intro c hcover
  change ¬ (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 8 * d ≤ 238 →
    ∃ x : Point, (∃ i < 9, x.val = a + i * d) ∧ c x = 1 ∧ c (reflect x) = 1) at hcover
  push Not at hcover
  obtain ⟨a, d, ha, hd, hab, havoid⟩ := hcover
  let ptr (i : Fin 9) : Point :=
    ⟨a + i.val * d, ⟨by omega,
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a) hab⟩⟩
  obtain ⟨j, e, he, hje, hmono⟩ := nine (fun i => c (ptr i))
  let start := a + j.val * d
  let step := e.val * d
  have hstart : 1 ≤ start := by dsimp [start]; omega
  have hstep : 0 < step := Nat.mul_pos he hd
  have hend : start + 2 * step ≤ 238 := by
    calc
      start + 2 * step = a + (j.val + 2 * e.val) * d := by
        dsimp [start, step]
        ring
      _ ≤ a + 8 * d := Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a
      _ ≤ 238 := hab
  have hpoint (x : Point) (i : ℕ) (hi : i < 3) (hx : x.val = start + i * step) :
      x = ptr (cell j e ⟨i, hi⟩) := by
    apply Subtype.ext
    have hmul := Nat.mul_le_mul_right e.val (show i ≤ 2 by omega)
    have hlt : j.val + i * e.val < 9 := by omega
    change x.val = a + ((j.val + i * e.val) % 9) * d
    rw [Nat.mod_eq_of_lt hlt, hx]
    dsimp [start, step]
    ring
  by_cases hred : c (ptr j) = 0
  · refine ⟨start, step, hstart, hstep, hend, ?_⟩
    rintro x ⟨i, hi, hx⟩
    rw [hpoint x i hi hx]
    exact (hmono ⟨i, hi⟩).trans hred
  · have hblue : c (ptr j) = 1 := by
      have hb := (c (ptr j)).isLt
      have hn : (c (ptr j)).val ≠ 0 := fun hz => hred (Fin.ext hz)
      exact Fin.ext (by change (c (ptr j)).val = 1; omega)
    apply mono_reflect (c := c)
    refine ⟨start, step, hstart, hstep, hend, ?_⟩
    rintro x ⟨i, hi, hx⟩
    rw [hpoint x i hi hx]
    let t := cell j e ⟨i, hi⟩
    have hblue' : c (ptr t) = 1 := (hmono ⟨i, hi⟩).trans hblue
    apply colour_zero
    intro hblueMirror
    exact havoid (ptr t) ⟨t.val, t.isLt, rfl⟩ hblue' hblueMirror

end OMA.P_Green14_W_3_16_R3_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H3.paired_cover
