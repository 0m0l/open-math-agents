import OMAReductions.R_oeis_a362527_R2_H1_R1

-- Step oeis-a362527.R2.H1.R1.H1: shorter gap-compressed replacement of the proof on main
-- Credit: @jeonbik
-- Credit: @thread3d; gap-compressed H1 certificate

open Nat OMA.S_oeis_a362527

namespace OMA.R_oeis_a362527_R2_H1_R1

/-- The largest prime not exceeding `m`, as a computable function. -/
private def nextPrime (m : ℕ) : ℕ :=
  Nat.findGreatest (fun p => p.Prime) m

private lemma sSup_prime_eq_findGreatest (m : ℕ) (hm : 2 ≤ m) :
    sSup {p : ℕ | p.Prime ∧ p ≤ m} = nextPrime m := by
  let g := nextPrime m
  have hg_mem : g.Prime ∧ g ≤ m :=
    ⟨Nat.findGreatest_spec (P := fun p => p.Prime) (n := m) (m := 2) hm Nat.prime_two,
      Nat.findGreatest_le (P := fun p => p.Prime) m⟩
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨2, Nat.prime_two, hm⟩
    · intro p hp
      unfold nextPrime
      exact Nat.le_findGreatest hp.2 hp.1
  · apply le_csSup
    · exact ⟨m, fun p hp => hp.2⟩
    · exact hg_mem

private theorem cutoff (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = sSup {p : ℕ | p.Prime ∧ p ≤ a n + n} := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 t]
  rfl

private theorem a_succ (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = nextPrime (a n + n) := by
  rw [cutoff n hn]
  apply sSup_prime_eq_findGreatest
  exact le_trans (OMA.R_oeis_a362527_R2.prime_at hn).two_le (Nat.le_add_right _ _)

/-- The computed values `a 1, ..., a 513`. -/
private def gaps : List ℕ := [
  1, 2, 2, 4, 2, 6, 4, 8, 6, 10, 6, 8, 12, 10, 14, 16,
  14, 12, 18, 16, 20, 18, 22, 24, 24, 26, 24, 28, 24, 26, 30, 28,
  32, 24, 34, 36, 26, 34, 38, 36, 34, 36, 42, 44, 36, 34, 44, 42,
  48, 42, 42, 52, 36, 48, 54, 48, 50, 52, 56, 60, 42, 54, 60, 64,
  60, 66, 66, 60, 62, 60, 66, 70, 66, 54, 74, 70, 72, 74, 76, 74,
  54, 78, 72, 82, 68, 76, 86, 84, 76, 84, 90, 86, 90, 84, 84, 90,
  96, 94, 92, 100, 96, 80, 102, 96, 102, 94, 84, 96, 108, 90, 110, 108,
  112, 92, 114, 106, 114, 110, 94, 116, 112, 122, 120, 118, 114, 116, 124, 128,
  126, 130, 120, 132, 122, 126, 130, 134, 132, 136, 122, 138, 132, 136, 134, 138,
  142, 140, 138, 142, 146, 144, 150, 148, 150, 144, 150, 156, 152, 150, 138, 148,
  156, 158, 156, 162, 162, 160, 162, 164, 154, 170, 168, 172, 156, 164, 172, 170,
  174, 172, 168, 180, 180, 182, 174, 184, 182, 180, 184, 188, 186, 190, 182, 192,
  192, 180, 186, 184, 194, 190, 186, 198, 182, 198, 202, 194, 202, 204, 206, 204,
  196, 194, 210, 208, 212, 208, 210, 216, 206, 216, 208, 210, 210, 212, 210, 210,
  222, 222, 220, 228, 216, 224, 210, 232, 230, 228, 232, 234, 236, 228, 238, 222,
  240, 240, 198, 234, 240, 246, 242, 246, 246, 244, 242, 234, 246, 244, 254, 250,
  252, 258, 252, 254, 240, 258, 250, 252, 234, 264, 260, 268, 264, 260, 264, 264,
  268, 258, 260, 274, 270, 276, 272, 280, 258, 282, 272, 276, 282, 282, 280, 288,
  284, 280, 276, 284, 288, 268, 294, 296, 294, 294, 292, 300, 294, 300, 294, 300,
  302, 274, 306, 308, 292, 290, 310, 312, 306, 314, 298, 312, 306, 314, 318, 300,
  312, 318, 322, 306, 324, 312, 318, 326, 316, 330, 330, 318, 326, 334, 332, 328,
  330, 320, 330, 336, 334, 338, 334, 336, 324, 344, 346, 344, 294, 336, 346, 350,
  346, 330, 350, 342, 352, 350, 340, 360, 356, 358, 362, 358, 336, 360, 366, 368,
  354, 370, 366, 372, 348, 372, 374, 346, 372, 378, 350, 378, 372, 378, 372, 364,
  378, 368, 384, 378, 388, 384, 384, 392, 378, 384, 390, 396, 376, 390, 368, 390,
  376, 392, 394, 390, 390, 396, 404, 396, 402, 408, 408, 394, 410, 412, 414, 414,
  416, 412, 414, 416, 384, 420, 418, 416, 402, 418, 420, 426, 420, 416, 418, 426,
  414, 434, 432, 430, 428, 432, 426, 438, 432, 442, 438, 444, 444, 434, 438, 424,
  420, 444, 446, 450, 444, 442, 450, 450, 440, 442, 446, 460, 440, 462, 462, 462,
  448, 462, 464, 456, 468, 456, 466, 458, 468, 460, 444, 456, 474, 450, 468, 476,
  462, 480, 478, 482, 478, 482, 484, 488, 462, 454, 476, 486, 480, 492, 492, 486,
  462, 498, 462, 498, 490, 492, 498, 494, 468, 492, 504, 492, 504, 504, 472, 504
]

private def buildVals (start : ℕ) : List ℕ → List ℕ
  | [] => [start]
  | g :: gs => start :: buildVals (start + g) gs

private def vals : List ℕ := buildVals 2 gaps

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem vals_ok : ∀ j : ℕ, j < 512 →
    nextPrime (vals.getD j 0 + (1 + j)) = vals.getD (j + 1) 0 ∧
      vals.getD j 0 < vals.getD (j + 1) 0 := by
  intro j hj
  interval_cases j <;>
    simp only [vals, buildVals, gaps, List.getD_cons_zero, List.getD_cons_succ]
  all_goals constructor
  all_goals first
    | (unfold nextPrime
       rw [Nat.findGreatest_eq_iff]
       refine ⟨by norm_num, fun _ => by norm_num, ?_⟩
       intro n h1 h2
       first | omega | (interval_cases n <;> norm_num))
    | norm_num

set_option maxRecDepth 1000000 in
private theorem vals_zero : vals.getD 0 0 = 2 := by
  simp only [vals, buildVals, gaps, List.getD_cons_zero]

set_option maxRecDepth 1000000 in
private theorem vals_last : vals.getD 512 0 = 127493 := by
  simp only [vals, buildVals, gaps, List.getD_cons_zero, List.getD_cons_succ]

end OMA.R_oeis_a362527_R2_H1_R1


theorem OMA.solution : OMA.R_oeis_a362527_R2_H1_R1.H1 := by
  unfold OMA.R_oeis_a362527_R2_H1_R1.H1
  open OMA.R_oeis_a362527_R2_H1_R1 in
  have hvals : ∀ j ≤ 512, OMA.S_oeis_a362527.a (1 + j) =
      OMA.R_oeis_a362527_R2_H1_R1.vals.getD j 0 := by
    intro j hj
    induction j with
    | zero =>
        rw [show 1 + 0 = 1 by omega, vals_zero]
        rfl
    | succ j ih =>
        have hprev := ih (by omega)
        have hstep := (OMA.R_oeis_a362527_R2_H1_R1.vals_ok j (by omega)).1
        rw [show 1 + (j + 1) = (1 + j) + 1 by omega]
        rw [OMA.R_oeis_a362527_R2_H1_R1.a_succ (1 + j) (by omega)]
        rw [hprev, hstep]
  constructor
  · have h := hvals 512 (le_refl 512)
    rw [show 1 + 512 = 513 by omega] at h
    rw [h, OMA.R_oeis_a362527_R2_H1_R1.vals_last]
  · intro i hi1 hi2
    let j := i - 1
    have hj : j < 512 := by omega
    have hi : i = 1 + j := by omega
    have hi' : i + 1 = 1 + (j + 1) := by omega
    rw [hi, hvals j (by omega)]
    have hnext : OMA.S_oeis_a362527.a (1 + j + 1) =
        OMA.R_oeis_a362527_R2_H1_R1.vals.getD (j + 1) 0 := by
      rw [show 1 + j + 1 = 1 + (j + 1) by omega, hvals (j + 1) (by omega)]
    rw [hnext]
    exact (OMA.R_oeis_a362527_R2_H1_R1.vals_ok j hj).2
