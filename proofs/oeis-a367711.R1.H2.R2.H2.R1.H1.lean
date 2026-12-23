import OMAReductions.R_oeis_a367711_R1_H2_R2_H2_R1

namespace OMA.F1A367711B

open OMA.S_oeis_a367711

/-- `next l = v` from membership of `v` and the failure of every smaller candidate. -/
theorem next_eq (l : List ℕ) (s v : ℕ) (hs : sopfr (l.headD 0) = s)
    (hv : 0 < v ∧ v ∉ l ∧ 1 < Nat.gcd v s)
    (hmin : ∀ m < v, ¬ (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m s)) : next l = v := by
  unfold next
  rw [hs]
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro m hm
  by_contra h
  exact hmin m (by omega) hm

theorem t0 : terms 0 = [2] := rfl

theorem t1 : terms 1 = [4, 2] := by
  rw [show terms 1 = next (terms 0) :: terms 0 from rfl, t0,
    next_eq [2] 2 4 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t2 : terms 2 = [6, 4, 2] := by
  rw [show terms 2 = next (terms 1) :: terms 1 from rfl, t1,
    next_eq [4, 2] 4 6 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t3 : terms 3 = [5, 6, 4, 2] := by
  rw [show terms 3 = next (terms 2) :: terms 2 from rfl, t2,
    next_eq [6, 4, 2] 5 5 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t4 : terms 4 = [10, 5, 6, 4, 2] := by
  rw [show terms 4 = next (terms 3) :: terms 3 from rfl, t3,
    next_eq [5, 6, 4, 2] 5 10 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t5 : terms 5 = [7, 10, 5, 6, 4, 2] := by
  rw [show terms 5 = next (terms 4) :: terms 4 from rfl, t4,
    next_eq [10, 5, 6, 4, 2] 7 7 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t6 : terms 6 = [14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 6 = next (terms 5) :: terms 5 from rfl, t5,
    next_eq [7, 10, 5, 6, 4, 2] 7 14 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t7 : terms 7 = [3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 7 = next (terms 6) :: terms 6 from rfl, t6,
    next_eq [14, 7, 10, 5, 6, 4, 2] 9 3 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t8 : terms 8 = [9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 8 = next (terms 7) :: terms 7 from rfl, t7,
    next_eq [3, 14, 7, 10, 5, 6, 4, 2] 3 9 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t9 : terms 9 = [8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 9 = next (terms 8) :: terms 8 from rfl, t8,
    next_eq [9, 3, 14, 7, 10, 5, 6, 4, 2] 6 8 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t10 : terms 10 = [12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 10 = next (terms 9) :: terms 9 from rfl, t9,
    next_eq [8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 6 12 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t11 : terms 11 = [21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 11 = next (terms 10) :: terms 10 from rfl, t10,
    next_eq [12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 7 21 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t12 : terms 12 = [15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 12 = next (terms 11) :: terms 11 from rfl, t11,
    next_eq [21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 10 15 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t13 : terms 13 = [16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 13 = next (terms 12) :: terms 12 from rfl, t12,
    next_eq [15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 8 16 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t14 : terms 14 = [18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 14 = next (terms 13) :: terms 13 from rfl, t13,
    next_eq [16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 8 18 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t15 : terms 15 = [20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 15 = next (terms 14) :: terms 14 from rfl, t14,
    next_eq [18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 8 20 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t16 : terms 16 = [24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 16 = next (terms 15) :: terms 15 from rfl, t15,
    next_eq [20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 9 24 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t17 : terms 17 = [27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 17 = next (terms 16) :: terms 16 from rfl, t16,
    next_eq [24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 9 27 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t18 : terms 18 = [30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 18 = next (terms 17) :: terms 17 from rfl, t17,
    next_eq [27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 9 30 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t19 : terms 19 = [22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 19 = next (terms 18) :: terms 18 from rfl, t18,
    next_eq [30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 10 22 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t20 : terms 20 = [13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 20 = next (terms 19) :: terms 19 from rfl, t19,
    next_eq [22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 13 13 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t21 : terms 21 = [26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 21 = next (terms 20) :: terms 20 from rfl, t20,
    next_eq [13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 13 26 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t22 : terms 22 = [25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 22 = next (terms 21) :: terms 21 from rfl, t21,
    next_eq [26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 15 25 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t23 : terms 23 = [28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 23 = next (terms 22) :: terms 22 from rfl, t22,
    next_eq [25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 10 28 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t24 : terms 24 = [11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 24 = next (terms 23) :: terms 23 from rfl, t23,
    next_eq [28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 11 11 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t25 : terms 25 = [33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 25 = next (terms 24) :: terms 24 from rfl, t24,
    next_eq [11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 11 33 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t26 : terms 26 = [32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 26 = next (terms 25) :: terms 25 from rfl, t25,
    next_eq [33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 14 32 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t27 : terms 27 = [34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 27 = next (terms 26) :: terms 26 from rfl, t26,
    next_eq [32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 10 34 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t28 : terms 28 = [19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 28 = next (terms 27) :: terms 27 from rfl, t27,
    next_eq [34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 19 19 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t29 : terms 29 = [38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 29 = next (terms 28) :: terms 28 from rfl, t28,
    next_eq [19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 19 38 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t30 : terms 30 = [35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 30 = next (terms 29) :: terms 29 from rfl, t29,
    next_eq [38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 21 35 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t31 : terms 31 = [36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 31 = next (terms 30) :: terms 30 from rfl, t30,
    next_eq [35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 12 36 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t32 : terms 32 = [40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 32 = next (terms 31) :: terms 31 from rfl, t31,
    next_eq [36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 10 40 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t33 : terms 33 = [44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 33 = next (terms 32) :: terms 32 from rfl, t32,
    next_eq [40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 11 44 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t34 : terms 34 = [39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 34 = next (terms 33) :: terms 33 from rfl, t33,
    next_eq [44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 15 39 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t35 : terms 35 = [42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 35 = next (terms 34) :: terms 34 from rfl, t34,
    next_eq [39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 16 42 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t36 : terms 36 = [45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 36 = next (terms 35) :: terms 35 from rfl, t35,
    next_eq [42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 12 45 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t37 : terms 37 = [55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 37 = next (terms 36) :: terms 36 from rfl, t36,
    next_eq [45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 11 55 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t38 : terms 38 = [46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 38 = next (terms 37) :: terms 37 from rfl, t37,
    next_eq [55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 16 46 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t39 : terms 39 = [50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 39 = next (terms 38) :: terms 38 from rfl, t38,
    next_eq [46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 25 50 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t40 : terms 40 = [48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 40 = next (terms 39) :: terms 39 from rfl, t39,
    next_eq [50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 12 48 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t41 : terms 41 = [66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 41 = next (terms 40) :: terms 40 from rfl, t40,
    next_eq [48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 11 66 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t42 : terms 42 = [52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 42 = next (terms 41) :: terms 41 from rfl, t41,
    next_eq [66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 16 52 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t43 : terms 43 = [17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 43 = next (terms 42) :: terms 42 from rfl, t42,
    next_eq [52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 17 17 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t44 : terms 44 = [51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 44 = next (terms 43) :: terms 43 from rfl, t43,
    next_eq [17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 17 51 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t45 : terms 45 = [54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 45 = next (terms 44) :: terms 44 from rfl, t44,
    next_eq [51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 20 54 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t46 : terms 46 = [77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 46 = next (terms 45) :: terms 45 from rfl, t45,
    next_eq [54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 11 77 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t47 : terms 47 = [56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 47 = next (terms 46) :: terms 46 from rfl, t46,
    next_eq [77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 18 56 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t48 : terms 48 = [65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 48 = next (terms 47) :: terms 47 from rfl, t47,
    next_eq [56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 13 65 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t49 : terms 49 = [57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 49 = next (terms 48) :: terms 48 from rfl, t48,
    next_eq [65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 18 57 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t50 : terms 50 = [58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 50 = next (terms 49) :: terms 49 from rfl, t49,
    next_eq [57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 22 58 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t51 : terms 51 = [31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 51 = next (terms 50) :: terms 50 from rfl, t50,
    next_eq [58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 31 31 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t52 : terms 52 = [62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 52 = next (terms 51) :: terms 51 from rfl, t51,
    next_eq [31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 31 62 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t53 : terms 53 = [60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 53 = next (terms 52) :: terms 52 from rfl, t52,
    next_eq [62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 33 60 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t54 : terms 54 = [63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 54 = next (terms 53) :: terms 53 from rfl, t53,
    next_eq [60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 12 63 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t55 : terms 55 = [78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 55 = next (terms 54) :: terms 54 from rfl, t54,
    next_eq [63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 13 78 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t56 : terms 56 = [64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 56 = next (terms 55) :: terms 55 from rfl, t55,
    next_eq [78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 18 64 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t57 : terms 57 = [68, 64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 57 = next (terms 56) :: terms 56 from rfl, t56,
    next_eq [64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 12 68 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t58 : terms 58 = [49, 68, 64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 58 = next (terms 57) :: terms 57 from rfl, t57,
    next_eq [68, 64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 21 49 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem t59 : terms 59 = [70, 49, 68, 64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 59 = next (terms 58) :: terms 58 from rfl, t58,
    next_eq [49, 68, 64, 78, 63, 60, 62, 31, 58, 57, 65, 56, 77, 54, 51, 17, 52, 66, 48, 50, 46, 55, 45, 42, 39, 44, 40, 36, 35, 38, 19, 34, 32, 33, 11, 28, 25, 26, 13, 22, 30, 27, 24, 20, 18, 16, 15, 21, 12, 8, 9, 3, 14, 7, 10, 5, 6, 4, 2] 14 70 (by simp [sopfr]) (by decide +kernel) (by decide +kernel)]

theorem a1 : a 1 = 2 := by
  rw [a, if_neg (by norm_num), t1]
  decide +kernel

theorem a2 : a 2 = 4 := by
  rw [a, if_neg (by norm_num), t2]
  decide +kernel

theorem a3 : a 3 = 6 := by
  rw [a, if_neg (by norm_num), t3]
  decide +kernel

theorem a4 : a 4 = 5 := by
  rw [a, if_neg (by norm_num), t4]
  decide +kernel

theorem a5 : a 5 = 10 := by
  rw [a, if_neg (by norm_num), t5]
  decide +kernel

theorem a6 : a 6 = 7 := by
  rw [a, if_neg (by norm_num), t6]
  decide +kernel

theorem a7 : a 7 = 14 := by
  rw [a, if_neg (by norm_num), t7]
  decide +kernel

theorem a8 : a 8 = 3 := by
  rw [a, if_neg (by norm_num), t8]
  decide +kernel

theorem a9 : a 9 = 9 := by
  rw [a, if_neg (by norm_num), t9]
  decide +kernel

theorem a10 : a 10 = 8 := by
  rw [a, if_neg (by norm_num), t10]
  decide +kernel

theorem a11 : a 11 = 12 := by
  rw [a, if_neg (by norm_num), t11]
  decide +kernel

theorem a12 : a 12 = 21 := by
  rw [a, if_neg (by norm_num), t12]
  decide +kernel

theorem a13 : a 13 = 15 := by
  rw [a, if_neg (by norm_num), t13]
  decide +kernel

theorem a14 : a 14 = 16 := by
  rw [a, if_neg (by norm_num), t14]
  decide +kernel

theorem a15 : a 15 = 18 := by
  rw [a, if_neg (by norm_num), t15]
  decide +kernel

theorem a16 : a 16 = 20 := by
  rw [a, if_neg (by norm_num), t16]
  decide +kernel

theorem a17 : a 17 = 24 := by
  rw [a, if_neg (by norm_num), t17]
  decide +kernel

theorem a18 : a 18 = 27 := by
  rw [a, if_neg (by norm_num), t18]
  decide +kernel

theorem a19 : a 19 = 30 := by
  rw [a, if_neg (by norm_num), t19]
  decide +kernel

theorem a20 : a 20 = 22 := by
  rw [a, if_neg (by norm_num), t20]
  decide +kernel

theorem a21 : a 21 = 13 := by
  rw [a, if_neg (by norm_num), t21]
  decide +kernel

theorem a22 : a 22 = 26 := by
  rw [a, if_neg (by norm_num), t22]
  decide +kernel

theorem a23 : a 23 = 25 := by
  rw [a, if_neg (by norm_num), t23]
  decide +kernel

theorem a24 : a 24 = 28 := by
  rw [a, if_neg (by norm_num), t24]
  decide +kernel

theorem a25 : a 25 = 11 := by
  rw [a, if_neg (by norm_num), t25]
  decide +kernel

theorem a26 : a 26 = 33 := by
  rw [a, if_neg (by norm_num), t26]
  decide +kernel

theorem a27 : a 27 = 32 := by
  rw [a, if_neg (by norm_num), t27]
  decide +kernel

theorem a28 : a 28 = 34 := by
  rw [a, if_neg (by norm_num), t28]
  decide +kernel

theorem a29 : a 29 = 19 := by
  rw [a, if_neg (by norm_num), t29]
  decide +kernel

theorem a30 : a 30 = 38 := by
  rw [a, if_neg (by norm_num), t30]
  decide +kernel

theorem a31 : a 31 = 35 := by
  rw [a, if_neg (by norm_num), t31]
  decide +kernel

theorem a32 : a 32 = 36 := by
  rw [a, if_neg (by norm_num), t32]
  decide +kernel

theorem a33 : a 33 = 40 := by
  rw [a, if_neg (by norm_num), t33]
  decide +kernel

theorem a34 : a 34 = 44 := by
  rw [a, if_neg (by norm_num), t34]
  decide +kernel

theorem a35 : a 35 = 39 := by
  rw [a, if_neg (by norm_num), t35]
  decide +kernel

theorem a36 : a 36 = 42 := by
  rw [a, if_neg (by norm_num), t36]
  decide +kernel

theorem a37 : a 37 = 45 := by
  rw [a, if_neg (by norm_num), t37]
  decide +kernel

theorem a38 : a 38 = 55 := by
  rw [a, if_neg (by norm_num), t38]
  decide +kernel

theorem a39 : a 39 = 46 := by
  rw [a, if_neg (by norm_num), t39]
  decide +kernel

theorem a40 : a 40 = 50 := by
  rw [a, if_neg (by norm_num), t40]
  decide +kernel

theorem a41 : a 41 = 48 := by
  rw [a, if_neg (by norm_num), t41]
  decide +kernel

theorem a42 : a 42 = 66 := by
  rw [a, if_neg (by norm_num), t42]
  decide +kernel

theorem a43 : a 43 = 52 := by
  rw [a, if_neg (by norm_num), t43]
  decide +kernel

theorem a44 : a 44 = 17 := by
  rw [a, if_neg (by norm_num), t44]
  decide +kernel

theorem a45 : a 45 = 51 := by
  rw [a, if_neg (by norm_num), t45]
  decide +kernel

theorem a46 : a 46 = 54 := by
  rw [a, if_neg (by norm_num), t46]
  decide +kernel

theorem a47 : a 47 = 77 := by
  rw [a, if_neg (by norm_num), t47]
  decide +kernel

theorem a48 : a 48 = 56 := by
  rw [a, if_neg (by norm_num), t48]
  decide +kernel

theorem a49 : a 49 = 65 := by
  rw [a, if_neg (by norm_num), t49]
  decide +kernel

theorem a50 : a 50 = 57 := by
  rw [a, if_neg (by norm_num), t50]
  decide +kernel

theorem a51 : a 51 = 58 := by
  rw [a, if_neg (by norm_num), t51]
  decide +kernel

theorem a52 : a 52 = 31 := by
  rw [a, if_neg (by norm_num), t52]
  decide +kernel

theorem a53 : a 53 = 62 := by
  rw [a, if_neg (by norm_num), t53]
  decide +kernel

theorem a54 : a 54 = 60 := by
  rw [a, if_neg (by norm_num), t54]
  decide +kernel

theorem a55 : a 55 = 63 := by
  rw [a, if_neg (by norm_num), t55]
  decide +kernel

theorem a56 : a 56 = 78 := by
  rw [a, if_neg (by norm_num), t56]
  decide +kernel

theorem a57 : a 57 = 64 := by
  rw [a, if_neg (by norm_num), t57]
  decide +kernel

theorem a58 : a 58 = 68 := by
  rw [a, if_neg (by norm_num), t58]
  decide +kernel

theorem a59 : a 59 = 49 := by
  rw [a, if_neg (by norm_num), t59]
  decide +kernel

/-- The first 59 terms, computed one `next` at a time: the composite terms at or below their
index are `a 9 = 9`, `a 10 = 8` and `a 59 = 49`. -/
theorem H1_holds : OMA.R_oeis_a367711_R1_H2_R2_H2_R1.H1 := by
  intro n hn1 hn60 hnp hle
  interval_cases n <;> simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59] at hnp hle ⊢
  all_goals first | omega | (norm_num at hnp; done) | (simp; done)


end OMA.F1A367711B

theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R2_H2_R1.H1 := OMA.F1A367711B.H1_holds
