import OMAReductions.R_Erdos208_erdos_208_parts_ii_R2
import Mathlib

namespace Erdos208Part2R2H1

open Filter Asymptotics

private theorem solve_H1 : OMA.R_Erdos208_erdos_208_parts_ii_R2.H1 := by
  intro hcore
  choose T hT using hcore
  let U : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (T 0) (fun k prev => max prev (T (k + 1)) + 1)
  have hU_mono : StrictMono U := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    dsimp only [U]
    omega
  have hU_ge_T : ∀ k, T k ≤ U k := by
    intro k
    cases k with
    | zero => exact le_refl _
    | succ k =>
      dsimp only [U]
      exact le_trans (le_max_right _ _) (Nat.le_succ _)
  have hU_ge_id : ∀ k, k ≤ U k := hU_mono.id_le
  have hex : ∀ n : ℕ, ∃ k : ℕ, n < U k := fun n =>
    ⟨n + 1, by have := hU_ge_id (n + 1); omega⟩
  let K : ℕ → ℕ := fun n => @Nat.find (fun k => n < U k) (fun k => Nat.decLt n (U k)) (hex n) - 1
  let c : ℕ → ℝ := fun n => 1 / ((K n : ℝ) + 1)
  refine ⟨c, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    rw [eventually_atTop]
    refine ⟨U m, fun n hn => ?_⟩
    have h1norm : ‖(1 : ℕ → ℝ) n‖ = 1 := by simp
    rw [h1norm, mul_one, Real.norm_eq_abs]
    have hc_pos : 0 < c n := by dsimp only [c]; positivity
    rw [abs_of_pos hc_pos]
    have hm_lt : m < @Nat.find (fun k => n < U k) (fun k => Nat.decLt n (U k)) (hex n) := by
      by_contra hle
      have hspec : n < U (@Nat.find (fun k => n < U k) (fun k => Nat.decLt n (U k)) (hex n)) :=
        @Nat.find_spec (fun k => n < U k) (fun k => Nat.decLt n (U k)) (hex n)
      have hU_le : U (@Nat.find (fun k => n < U k) (fun k => Nat.decLt n (U k)) (hex n)) ≤ U m :=
        hU_mono.monotone (by omega)
      omega
    have hm_le : m ≤ K n := by dsimp only [K]; omega
    have hle : c n ≤ 1 / ((m : ℝ) + 1) := by
      dsimp only [c]
      gcongr
    linarith
  · rw [eventually_atTop]
    refine ⟨U 0, fun n hn => ?_⟩
    have hfind_pos : 0 < @Nat.find (fun k => n < U k) (fun k => Nat.decLt n (U k)) (hex n) := by
      by_contra h0
      have hspec : n < U (@Nat.find (fun k => n < U k) (fun k => Nat.decLt n (U k)) (hex n)) :=
        @Nat.find_spec (fun k => n < U k) (fun k => Nat.decLt n (U k)) (hex n)
      have heq : @Nat.find (fun k => n < U k) (fun k => Nat.decLt n (U k)) (hex n) = 0 := by omega
      rw [heq] at hspec
      omega
    have hUK_le : U (K n) ≤ n := by
      have hnot : ¬ (n < U (K n)) :=
        @Nat.find_min (fun k => n < U k) (fun k => Nat.decLt n (U k)) (hex n) (K n) (by dsimp only [K]; omega)
      omega
    have hTk : T (K n) ≤ n := le_trans (hU_ge_T (K n)) hUK_le
    exact hT (K n) n hTk

end Erdos208Part2R2H1

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_ii_R2.H1 :=
  Erdos208Part2R2H1.solve_H1
