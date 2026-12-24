import OMAReductions.R_oeis_a387043_R1_H2_R1
import Mathlib

open OMA.S_oeis_a387043

private theorem primeRankStep {a b i : ℕ} (h : Nat.count Nat.Prime a = i)
    (hgap : Nat.count (fun t => Nat.Prime (a + t)) b = 1) :
    Nat.count Nat.Prime (a + b) = i + 1 := by
  rw [Nat.count_add Nat.Prime, h, hgap]

private theorem primeAtRank {i p : ℕ} (h : Nat.count Nat.Prime p = i - 1)
    (hp : p.Prime) : prime i = p := by
  unfold prime
  rw [← h]
  exact Nat.nth_count (p := Nat.Prime) hp

private theorem primeRank1 : Nat.count Nat.Prime 2 = 0 :=
  by decide +kernel

private theorem primeAt1 : prime 1 = 2 :=
  primeAtRank (i := 1) primeRank1 (by decide +kernel)

private theorem primeRank2 : Nat.count Nat.Prime 3 = 1 :=
  primeRankStep (b := 1) primeRank1 (by decide +kernel)

private theorem primeAt2 : prime 2 = 3 :=
  primeAtRank (i := 2) primeRank2 (by decide +kernel)

private theorem primeRank3 : Nat.count Nat.Prime 5 = 2 :=
  primeRankStep (b := 2) primeRank2 (by decide +kernel)

private theorem primeAt3 : prime 3 = 5 :=
  primeAtRank (i := 3) primeRank3 (by decide +kernel)

private theorem primeRank4 : Nat.count Nat.Prime 7 = 3 :=
  primeRankStep (b := 2) primeRank3 (by decide +kernel)

private theorem primeAt4 : prime 4 = 7 :=
  primeAtRank (i := 4) primeRank4 (by decide +kernel)

private theorem primeRank5 : Nat.count Nat.Prime 11 = 4 :=
  primeRankStep (b := 4) primeRank4 (by decide +kernel)

private theorem primeAt5 : prime 5 = 11 :=
  primeAtRank (i := 5) primeRank5 (by decide +kernel)

private theorem primeRank6 : Nat.count Nat.Prime 13 = 5 :=
  primeRankStep (b := 2) primeRank5 (by decide +kernel)

private theorem primeAt6 : prime 6 = 13 :=
  primeAtRank (i := 6) primeRank6 (by decide +kernel)

private theorem primeRank7 : Nat.count Nat.Prime 17 = 6 :=
  primeRankStep (b := 4) primeRank6 (by decide +kernel)

private theorem primeAt7 : prime 7 = 17 :=
  primeAtRank (i := 7) primeRank7 (by decide +kernel)

private theorem primeRank8 : Nat.count Nat.Prime 19 = 7 :=
  primeRankStep (b := 2) primeRank7 (by decide +kernel)

private theorem primeAt8 : prime 8 = 19 :=
  primeAtRank (i := 8) primeRank8 (by decide +kernel)

private theorem primeRank9 : Nat.count Nat.Prime 23 = 8 :=
  primeRankStep (b := 4) primeRank8 (by decide +kernel)

private theorem primeAt9 : prime 9 = 23 :=
  primeAtRank (i := 9) primeRank9 (by decide +kernel)

private theorem primeRank10 : Nat.count Nat.Prime 29 = 9 :=
  primeRankStep (b := 6) primeRank9 (by decide +kernel)

private theorem primeAt10 : prime 10 = 29 :=
  primeAtRank (i := 10) primeRank10 (by decide +kernel)

private theorem primeRank11 : Nat.count Nat.Prime 31 = 10 :=
  primeRankStep (b := 2) primeRank10 (by decide +kernel)

private theorem primeAt11 : prime 11 = 31 :=
  primeAtRank (i := 11) primeRank11 (by decide +kernel)

private theorem primeRank12 : Nat.count Nat.Prime 37 = 11 :=
  primeRankStep (b := 6) primeRank11 (by decide +kernel)

private theorem primeAt12 : prime 12 = 37 :=
  primeAtRank (i := 12) primeRank12 (by decide +kernel)

private theorem primeRank13 : Nat.count Nat.Prime 41 = 12 :=
  primeRankStep (b := 4) primeRank12 (by decide +kernel)

private theorem primeAt13 : prime 13 = 41 :=
  primeAtRank (i := 13) primeRank13 (by decide +kernel)

private theorem primeRank14 : Nat.count Nat.Prime 43 = 13 :=
  primeRankStep (b := 2) primeRank13 (by decide +kernel)

private theorem primeAt14 : prime 14 = 43 :=
  primeAtRank (i := 14) primeRank14 (by decide +kernel)

private theorem primeRank15 : Nat.count Nat.Prime 47 = 14 :=
  primeRankStep (b := 4) primeRank14 (by decide +kernel)

private theorem primeAt15 : prime 15 = 47 :=
  primeAtRank (i := 15) primeRank15 (by decide +kernel)

private theorem primeRank16 : Nat.count Nat.Prime 53 = 15 :=
  primeRankStep (b := 6) primeRank15 (by decide +kernel)

private theorem primeAt16 : prime 16 = 53 :=
  primeAtRank (i := 16) primeRank16 (by decide +kernel)

private theorem primeRank17 : Nat.count Nat.Prime 59 = 16 :=
  primeRankStep (b := 6) primeRank16 (by decide +kernel)

private theorem primeAt17 : prime 17 = 59 :=
  primeAtRank (i := 17) primeRank17 (by decide +kernel)

private theorem primeRank18 : Nat.count Nat.Prime 61 = 17 :=
  primeRankStep (b := 2) primeRank17 (by decide +kernel)

private theorem primeAt18 : prime 18 = 61 :=
  primeAtRank (i := 18) primeRank18 (by decide +kernel)

private theorem primeRank19 : Nat.count Nat.Prime 67 = 18 :=
  primeRankStep (b := 6) primeRank18 (by decide +kernel)

private theorem primeAt19 : prime 19 = 67 :=
  primeAtRank (i := 19) primeRank19 (by decide +kernel)

private theorem primeRank20 : Nat.count Nat.Prime 71 = 19 :=
  primeRankStep (b := 4) primeRank19 (by decide +kernel)

private theorem primeAt20 : prime 20 = 71 :=
  primeAtRank (i := 20) primeRank20 (by decide +kernel)

private theorem primeRank21 : Nat.count Nat.Prime 73 = 20 :=
  primeRankStep (b := 2) primeRank20 (by decide +kernel)

private theorem primeAt21 : prime 21 = 73 :=
  primeAtRank (i := 21) primeRank21 (by decide +kernel)

private theorem primeRank22 : Nat.count Nat.Prime 79 = 21 :=
  primeRankStep (b := 6) primeRank21 (by decide +kernel)

private theorem primeAt22 : prime 22 = 79 :=
  primeAtRank (i := 22) primeRank22 (by decide +kernel)

private theorem primeRank23 : Nat.count Nat.Prime 83 = 22 :=
  primeRankStep (b := 4) primeRank22 (by decide +kernel)

private theorem primeAt23 : prime 23 = 83 :=
  primeAtRank (i := 23) primeRank23 (by decide +kernel)

private theorem primeRank24 : Nat.count Nat.Prime 89 = 23 :=
  primeRankStep (b := 6) primeRank23 (by decide +kernel)

private theorem primeAt24 : prime 24 = 89 :=
  primeAtRank (i := 24) primeRank24 (by decide +kernel)

private theorem primeRank25 : Nat.count Nat.Prime 97 = 24 :=
  primeRankStep (b := 8) primeRank24 (by decide +kernel)

private theorem primeAt25 : prime 25 = 97 :=
  primeAtRank (i := 25) primeRank25 (by decide +kernel)

private theorem primeRank26 : Nat.count Nat.Prime 101 = 25 :=
  primeRankStep (b := 4) primeRank25 (by decide +kernel)

private theorem primeAt26 : prime 26 = 101 :=
  primeAtRank (i := 26) primeRank26 (by decide +kernel)

private theorem primeRank27 : Nat.count Nat.Prime 103 = 26 :=
  primeRankStep (b := 2) primeRank26 (by decide +kernel)

private theorem primeAt27 : prime 27 = 103 :=
  primeAtRank (i := 27) primeRank27 (by decide +kernel)

private theorem primeRank28 : Nat.count Nat.Prime 107 = 27 :=
  primeRankStep (b := 4) primeRank27 (by decide +kernel)

private theorem primeAt28 : prime 28 = 107 :=
  primeAtRank (i := 28) primeRank28 (by decide +kernel)

private theorem primeRank29 : Nat.count Nat.Prime 109 = 28 :=
  primeRankStep (b := 2) primeRank28 (by decide +kernel)

private theorem primeAt29 : prime 29 = 109 :=
  primeAtRank (i := 29) primeRank29 (by decide +kernel)

private theorem primeRank30 : Nat.count Nat.Prime 113 = 29 :=
  primeRankStep (b := 4) primeRank29 (by decide +kernel)

private theorem primeAt30 : prime 30 = 113 :=
  primeAtRank (i := 30) primeRank30 (by decide +kernel)

private theorem primeRank31 : Nat.count Nat.Prime 127 = 30 :=
  primeRankStep (b := 14) primeRank30 (by decide +kernel)

private theorem primeAt31 : prime 31 = 127 :=
  primeAtRank (i := 31) primeRank31 (by decide +kernel)

private theorem primeRank32 : Nat.count Nat.Prime 131 = 31 :=
  primeRankStep (b := 4) primeRank31 (by decide +kernel)

private theorem primeAt32 : prime 32 = 131 :=
  primeAtRank (i := 32) primeRank32 (by decide +kernel)

private theorem primeRank33 : Nat.count Nat.Prime 137 = 32 :=
  primeRankStep (b := 6) primeRank32 (by decide +kernel)

private theorem primeAt33 : prime 33 = 137 :=
  primeAtRank (i := 33) primeRank33 (by decide +kernel)

private theorem primeRank34 : Nat.count Nat.Prime 139 = 33 :=
  primeRankStep (b := 2) primeRank33 (by decide +kernel)

private theorem primeAt34 : prime 34 = 139 :=
  primeAtRank (i := 34) primeRank34 (by decide +kernel)

private theorem primeRank35 : Nat.count Nat.Prime 149 = 34 :=
  primeRankStep (b := 10) primeRank34 (by decide +kernel)

private theorem primeAt35 : prime 35 = 149 :=
  primeAtRank (i := 35) primeRank35 (by decide +kernel)

private theorem primeRank36 : Nat.count Nat.Prime 151 = 35 :=
  primeRankStep (b := 2) primeRank35 (by decide +kernel)

private theorem primeAt36 : prime 36 = 151 :=
  primeAtRank (i := 36) primeRank36 (by decide +kernel)

private theorem primeRank37 : Nat.count Nat.Prime 157 = 36 :=
  primeRankStep (b := 6) primeRank36 (by decide +kernel)

private theorem primeAt37 : prime 37 = 157 :=
  primeAtRank (i := 37) primeRank37 (by decide +kernel)

private theorem primeRank38 : Nat.count Nat.Prime 163 = 37 :=
  primeRankStep (b := 6) primeRank37 (by decide +kernel)

private theorem primeAt38 : prime 38 = 163 :=
  primeAtRank (i := 38) primeRank38 (by decide +kernel)

private theorem primeRank39 : Nat.count Nat.Prime 167 = 38 :=
  primeRankStep (b := 4) primeRank38 (by decide +kernel)

private theorem primeAt39 : prime 39 = 167 :=
  primeAtRank (i := 39) primeRank39 (by decide +kernel)

private theorem primeRank40 : Nat.count Nat.Prime 173 = 39 :=
  primeRankStep (b := 6) primeRank39 (by decide +kernel)

private theorem primeAt40 : prime 40 = 173 :=
  primeAtRank (i := 40) primeRank40 (by decide +kernel)

private theorem primeRank41 : Nat.count Nat.Prime 179 = 40 :=
  primeRankStep (b := 6) primeRank40 (by decide +kernel)

private theorem primeAt41 : prime 41 = 179 :=
  primeAtRank (i := 41) primeRank41 (by decide +kernel)

private theorem primeRank42 : Nat.count Nat.Prime 181 = 41 :=
  primeRankStep (b := 2) primeRank41 (by decide +kernel)

private theorem primeAt42 : prime 42 = 181 :=
  primeAtRank (i := 42) primeRank42 (by decide +kernel)

private theorem primeRank43 : Nat.count Nat.Prime 191 = 42 :=
  primeRankStep (b := 10) primeRank42 (by decide +kernel)

private theorem primeAt43 : prime 43 = 191 :=
  primeAtRank (i := 43) primeRank43 (by decide +kernel)

private theorem primeRank44 : Nat.count Nat.Prime 193 = 43 :=
  primeRankStep (b := 2) primeRank43 (by decide +kernel)

private theorem primeAt44 : prime 44 = 193 :=
  primeAtRank (i := 44) primeRank44 (by decide +kernel)

private theorem primeRank45 : Nat.count Nat.Prime 197 = 44 :=
  primeRankStep (b := 4) primeRank44 (by decide +kernel)

private theorem primeAt45 : prime 45 = 197 :=
  primeAtRank (i := 45) primeRank45 (by decide +kernel)

private theorem primeRank46 : Nat.count Nat.Prime 199 = 45 :=
  primeRankStep (b := 2) primeRank45 (by decide +kernel)

private theorem primeAt46 : prime 46 = 199 :=
  primeAtRank (i := 46) primeRank46 (by decide +kernel)

private theorem primeRank47 : Nat.count Nat.Prime 211 = 46 :=
  primeRankStep (b := 12) primeRank46 (by decide +kernel)

private theorem primeAt47 : prime 47 = 211 :=
  primeAtRank (i := 47) primeRank47 (by decide +kernel)

private theorem primeRank48 : Nat.count Nat.Prime 223 = 47 :=
  primeRankStep (b := 12) primeRank47 (by decide +kernel)

private theorem primeAt48 : prime 48 = 223 :=
  primeAtRank (i := 48) primeRank48 (by decide +kernel)

private theorem primeRank49 : Nat.count Nat.Prime 227 = 48 :=
  primeRankStep (b := 4) primeRank48 (by decide +kernel)

private theorem primeAt49 : prime 49 = 227 :=
  primeAtRank (i := 49) primeRank49 (by decide +kernel)

private theorem primeRank50 : Nat.count Nat.Prime 229 = 49 :=
  primeRankStep (b := 2) primeRank49 (by decide +kernel)

private theorem primeAt50 : prime 50 = 229 :=
  primeAtRank (i := 50) primeRank50 (by decide +kernel)

private theorem primeRank51 : Nat.count Nat.Prime 233 = 50 :=
  primeRankStep (b := 4) primeRank50 (by decide +kernel)

private theorem primeAt51 : prime 51 = 233 :=
  primeAtRank (i := 51) primeRank51 (by decide +kernel)

private def triple (k : ℕ) : ℕ :=
  (#[0, 10, 15, 23, 31, 41, 49, 59, 71, 83, 97, 109, 121, 131, 143, 159, 173, 187, 199, 211, 223, 235, 251, 269, 287, 301, 311, 319, 329, 349, 371, 395, 407, 425, 439, 457, 471, 487, 503, 519, 533, 551, 565, 581, 589, 607, 633, 661, 679, 689]).getD k 0

private theorem triple_spec {k : ℕ} (hlo : 1 ≤ k) (hhi : k ≤ 49) :
    prime k + prime (k + 1) + prime (k + 2) = triple k := by
  interval_cases k
  · change prime 1 + prime 2 + prime 3 = triple 1
    rw [primeAt1, primeAt2, primeAt3] <;> decide +kernel
  · change prime 2 + prime 3 + prime 4 = triple 2
    rw [primeAt2, primeAt3, primeAt4] <;> decide +kernel
  · change prime 3 + prime 4 + prime 5 = triple 3
    rw [primeAt3, primeAt4, primeAt5] <;> decide +kernel
  · change prime 4 + prime 5 + prime 6 = triple 4
    rw [primeAt4, primeAt5, primeAt6] <;> decide +kernel
  · change prime 5 + prime 6 + prime 7 = triple 5
    rw [primeAt5, primeAt6, primeAt7] <;> decide +kernel
  · change prime 6 + prime 7 + prime 8 = triple 6
    rw [primeAt6, primeAt7, primeAt8] <;> decide +kernel
  · change prime 7 + prime 8 + prime 9 = triple 7
    rw [primeAt7, primeAt8, primeAt9] <;> decide +kernel
  · change prime 8 + prime 9 + prime 10 = triple 8
    rw [primeAt8, primeAt9, primeAt10] <;> decide +kernel
  · change prime 9 + prime 10 + prime 11 = triple 9
    rw [primeAt9, primeAt10, primeAt11] <;> decide +kernel
  · change prime 10 + prime 11 + prime 12 = triple 10
    rw [primeAt10, primeAt11, primeAt12] <;> decide +kernel
  · change prime 11 + prime 12 + prime 13 = triple 11
    rw [primeAt11, primeAt12, primeAt13] <;> decide +kernel
  · change prime 12 + prime 13 + prime 14 = triple 12
    rw [primeAt12, primeAt13, primeAt14] <;> decide +kernel
  · change prime 13 + prime 14 + prime 15 = triple 13
    rw [primeAt13, primeAt14, primeAt15] <;> decide +kernel
  · change prime 14 + prime 15 + prime 16 = triple 14
    rw [primeAt14, primeAt15, primeAt16] <;> decide +kernel
  · change prime 15 + prime 16 + prime 17 = triple 15
    rw [primeAt15, primeAt16, primeAt17] <;> decide +kernel
  · change prime 16 + prime 17 + prime 18 = triple 16
    rw [primeAt16, primeAt17, primeAt18] <;> decide +kernel
  · change prime 17 + prime 18 + prime 19 = triple 17
    rw [primeAt17, primeAt18, primeAt19] <;> decide +kernel
  · change prime 18 + prime 19 + prime 20 = triple 18
    rw [primeAt18, primeAt19, primeAt20] <;> decide +kernel
  · change prime 19 + prime 20 + prime 21 = triple 19
    rw [primeAt19, primeAt20, primeAt21] <;> decide +kernel
  · change prime 20 + prime 21 + prime 22 = triple 20
    rw [primeAt20, primeAt21, primeAt22] <;> decide +kernel
  · change prime 21 + prime 22 + prime 23 = triple 21
    rw [primeAt21, primeAt22, primeAt23] <;> decide +kernel
  · change prime 22 + prime 23 + prime 24 = triple 22
    rw [primeAt22, primeAt23, primeAt24] <;> decide +kernel
  · change prime 23 + prime 24 + prime 25 = triple 23
    rw [primeAt23, primeAt24, primeAt25] <;> decide +kernel
  · change prime 24 + prime 25 + prime 26 = triple 24
    rw [primeAt24, primeAt25, primeAt26] <;> decide +kernel
  · change prime 25 + prime 26 + prime 27 = triple 25
    rw [primeAt25, primeAt26, primeAt27] <;> decide +kernel
  · change prime 26 + prime 27 + prime 28 = triple 26
    rw [primeAt26, primeAt27, primeAt28] <;> decide +kernel
  · change prime 27 + prime 28 + prime 29 = triple 27
    rw [primeAt27, primeAt28, primeAt29] <;> decide +kernel
  · change prime 28 + prime 29 + prime 30 = triple 28
    rw [primeAt28, primeAt29, primeAt30] <;> decide +kernel
  · change prime 29 + prime 30 + prime 31 = triple 29
    rw [primeAt29, primeAt30, primeAt31] <;> decide +kernel
  · change prime 30 + prime 31 + prime 32 = triple 30
    rw [primeAt30, primeAt31, primeAt32] <;> decide +kernel
  · change prime 31 + prime 32 + prime 33 = triple 31
    rw [primeAt31, primeAt32, primeAt33] <;> decide +kernel
  · change prime 32 + prime 33 + prime 34 = triple 32
    rw [primeAt32, primeAt33, primeAt34] <;> decide +kernel
  · change prime 33 + prime 34 + prime 35 = triple 33
    rw [primeAt33, primeAt34, primeAt35] <;> decide +kernel
  · change prime 34 + prime 35 + prime 36 = triple 34
    rw [primeAt34, primeAt35, primeAt36] <;> decide +kernel
  · change prime 35 + prime 36 + prime 37 = triple 35
    rw [primeAt35, primeAt36, primeAt37] <;> decide +kernel
  · change prime 36 + prime 37 + prime 38 = triple 36
    rw [primeAt36, primeAt37, primeAt38] <;> decide +kernel
  · change prime 37 + prime 38 + prime 39 = triple 37
    rw [primeAt37, primeAt38, primeAt39] <;> decide +kernel
  · change prime 38 + prime 39 + prime 40 = triple 38
    rw [primeAt38, primeAt39, primeAt40] <;> decide +kernel
  · change prime 39 + prime 40 + prime 41 = triple 39
    rw [primeAt39, primeAt40, primeAt41] <;> decide +kernel
  · change prime 40 + prime 41 + prime 42 = triple 40
    rw [primeAt40, primeAt41, primeAt42] <;> decide +kernel
  · change prime 41 + prime 42 + prime 43 = triple 41
    rw [primeAt41, primeAt42, primeAt43] <;> decide +kernel
  · change prime 42 + prime 43 + prime 44 = triple 42
    rw [primeAt42, primeAt43, primeAt44] <;> decide +kernel
  · change prime 43 + prime 44 + prime 45 = triple 43
    rw [primeAt43, primeAt44, primeAt45] <;> decide +kernel
  · change prime 44 + prime 45 + prime 46 = triple 44
    rw [primeAt44, primeAt45, primeAt46] <;> decide +kernel
  · change prime 45 + prime 46 + prime 47 = triple 45
    rw [primeAt45, primeAt46, primeAt47] <;> decide +kernel
  · change prime 46 + prime 47 + prime 48 = triple 46
    rw [primeAt46, primeAt47, primeAt48] <;> decide +kernel
  · change prime 47 + prime 48 + prime 49 = triple 47
    rw [primeAt47, primeAt48, primeAt49] <;> decide +kernel
  · change prime 48 + prime 49 + prime 50 = triple 48
    rw [primeAt48, primeAt49, primeAt50] <;> decide +kernel
  · change prime 49 + prime 50 + prime 51 = triple 49
    rw [primeAt49, primeAt50, primeAt51] <;> decide +kernel

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ ∀ d : Fin (n.sqrt + 1), d.val < 2 ∨ n % d.val ≠ 0)

private theorem trialPrime_sound {n : ℕ} (h : trialPrime n = true) : n.Prime := by
  have checked : 2 ≤ n ∧ ∀ d : Fin (n.sqrt + 1), d.val < 2 ∨ n % d.val ≠ 0 :=
    of_decide_eq_true h
  refine Nat.prime_def_le_sqrt.mpr ⟨checked.1, ?_⟩
  intro d hlo hhi hdvd
  rcases checked.2 ⟨d, Nat.lt_succ_of_le hhi⟩ with small | remainder
  · exact (Nat.not_lt_of_ge hlo) small
  · exact remainder (Nat.mod_eq_zero_of_dvd hdvd)

private def certificate (n : ℕ) (w : ℕ × ℕ) : Bool :=
  decide (trialPrime w.1 = true ∧ 1 ≤ w.2 ∧ w.2 ≤ 49 ∧
    2 * n + 1 = 2 * w.1 + triple w.2)

private theorem certificate_sound (n : ℕ) (w : ℕ × ℕ)
    (h : certificate n w = true) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      2 * n + 1 = 2 * p + prime k + prime (k + 1) + prime (k + 2) := by
  have hw : trialPrime w.1 = true ∧ 1 ≤ w.2 ∧ w.2 ≤ 49 ∧ 2 * n + 1 = 2 * w.1 + triple w.2 :=
    of_decide_eq_true h
  obtain ⟨hp, hlo, hhi, heq⟩ := hw
  have hs := triple_spec hlo hhi
  exact ⟨w.1, w.2, trialPrime_sound hp, hlo, by omega⟩

private theorem solveBlock (n start len : ℕ) (rows : Array (ℕ × ℕ))
    (hlo : start ≤ n) (hhi : n < start + len)
    (hrows : ∀ i : Fin len, certificate (start + i.val) (rows.getD i.val (0, 0)) = true) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      2 * n + 1 = 2 * p + prime k + prime (k + 1) + prime (k + 2) := by
  let i : Fin len := ⟨n - start, by omega⟩
  have hn : start + i.val = n := by
    change start + (n - start) = n
    omega
  exact certificate_sound n (rows.getD i.val (0, 0)) (by simpa only [hn] using hrows i)

private def rows136 : Array (ℕ × ℕ) := #[
  (107, 7), (113, 6), (131, 2), (79, 12), (61, 15), (7, 23), (131, 3), (89, 11),
  (137, 2), (97, 10), (139, 2), (127, 5), (137, 3), (101, 10), (139, 3), (131, 5),
  (137, 4), (67, 16), (139, 4), (131, 6), (149, 2), (137, 5), (151, 2), (139, 5),
  (149, 3), (137, 6), (151, 3), (139, 6), (157, 2), (79, 16), (151, 4), (113, 11),
  (157, 3), (149, 5), (163, 2), (151, 5), (157, 4), (149, 6), (167, 2), (151, 6),
  (97, 15), (157, 5), (167, 3), (131, 10), (173, 2), (157, 6), (167, 4), (163, 5),
  (173, 3), (137, 10)]

private theorem certificate136 : ∀ i : Fin 50,
    certificate (136 + i.val) (rows136.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows186 : Array (ℕ × ℕ) := #[
  (179, 2), (167, 5), (181, 2), (103, 16), (179, 3), (167, 6), (181, 3), (173, 5),
  (179, 4), (109, 16), (181, 4), (173, 6), (191, 2), (179, 5), (193, 2), (181, 5),
  (191, 3), (179, 6), (197, 2), (181, 6), (199, 2), (73, 23), (197, 3), (149, 12),
  (199, 3), (191, 5), (197, 4), (193, 5), (199, 4), (191, 6), (181, 8), (197, 5),
  (211, 2), (199, 5), (191, 7), (197, 6), (211, 3), (199, 6), (131, 17), (139, 16),
  (211, 4), (179, 10), (199, 7), (181, 10), (223, 2), (211, 5), (197, 8), (179, 11),
  (227, 2), (211, 6)]

private theorem certificate186 : ∀ i : Fin 50,
    certificate (186 + i.val) (rows186.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows236 : Array (ℕ × ℕ) := #[
  (229, 2), (151, 16), (227, 3), (191, 10), (233, 2), (193, 10), (227, 4), (223, 5),
  (233, 3), (197, 10), (239, 2), (227, 5), (241, 2), (229, 5), (239, 3), (227, 6),
  (241, 3), (233, 5), (239, 4), (43, 33), (241, 4), (233, 6), (251, 2), (239, 5),
  (181, 15), (241, 5), (251, 3), (239, 6), (257, 2), (241, 6), (251, 4), (181, 16),
  (257, 3), (41, 35), (263, 2), (251, 5), (257, 4), (139, 23), (263, 3), (251, 6),
  (269, 2), (257, 5), (271, 2), (193, 16), (269, 3), (257, 6), (271, 3), (263, 5),
  (277, 2), (199, 16)]

private theorem certificate236 : ∀ i : Fin 50,
    certificate (236 + i.val) (rows236.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows286 : Array (ℕ × ℕ) := #[
  (271, 4), (263, 6), (281, 2), (269, 5), (283, 2), (271, 5), (281, 3), (269, 6),
  (283, 3), (271, 6), (281, 4), (277, 5), (283, 4), (251, 10), (293, 2), (281, 5),
  (223, 15), (283, 5), (293, 3), (281, 6), (277, 7), (283, 6), (293, 4), (223, 16),
  (281, 7), (263, 10), (283, 7), (293, 5), (307, 2), (229, 16), (281, 8), (293, 6),
  (311, 2), (271, 10), (313, 2), (157, 28), (311, 3), (269, 11), (317, 2), (277, 10),
  (311, 4), (307, 5), (317, 3), (281, 10), (251, 15), (311, 5), (317, 4), (313, 5),
  (293, 9), (311, 6)]

private theorem certificate286 : ∀ i : Fin 50,
    certificate (286 + i.val) (rows286.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows336 : Array (ℕ × ℕ) := #[
  (307, 7), (317, 5), (331, 2), (127, 33), (311, 7), (317, 6), (331, 3), (283, 12),
  (337, 2), (211, 23), (331, 4), (293, 11), (337, 3), (263, 16), (271, 15), (331, 5),
  (337, 4), (293, 12), (347, 2), (331, 6), (349, 2), (337, 5), (347, 3), (311, 10),
  (353, 2), (337, 6), (347, 4), (277, 16), (353, 3), (317, 10), (359, 2), (347, 5),
  (353, 4), (349, 5), (359, 3), (347, 6), (337, 8), (353, 5), (367, 2), (241, 23),
  (347, 7), (353, 6), (367, 3), (359, 5), (373, 2), (37, 49), (367, 4), (359, 6),
  (373, 3), (337, 10)]

private theorem certificate336 : ∀ i : Fin 50,
    certificate (336 + i.val) (rows336.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows386 : Array (ℕ × ℕ) := #[
  (379, 2), (367, 5), (373, 4), (239, 25), (383, 2), (367, 6), (313, 15), (373, 5),
  (383, 3), (347, 10), (389, 2), (373, 6), (383, 4), (379, 5), (389, 3), (353, 10),
  (373, 7), (383, 5), (397, 2), (271, 23), (313, 17), (383, 6), (401, 2), (389, 5),
  (331, 15), (277, 23), (401, 3), (389, 6), (379, 8), (367, 10), (409, 2), (397, 5),
  (389, 7), (359, 12), (409, 3), (401, 5), (317, 19), (337, 16), (409, 4), (401, 6),
  (419, 2), (379, 10), (421, 2), (409, 5), (419, 3), (383, 10), (421, 3), (409, 6),
  (419, 4), (349, 16)]

private theorem certificate386 : ∀ i : Fin 50,
    certificate (386 + i.val) (rows386.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows436 : Array (ℕ × ℕ) := #[
  (421, 4), (389, 10), (431, 2), (419, 5), (433, 2), (421, 5), (431, 3), (419, 6),
  (433, 3), (421, 6), (439, 2), (313, 23), (433, 4), (401, 10), (443, 2), (431, 5),
  (373, 15), (433, 5), (443, 3), (431, 6), (449, 2), (433, 6), (443, 4), (439, 5),
  (449, 3), (401, 12), (433, 7), (443, 5), (457, 2), (379, 16), (431, 8), (443, 6),
  (461, 2), (449, 5), (463, 2), (337, 23), (461, 3), (449, 6), (467, 2), (421, 11),
  (461, 4), (457, 5), (467, 3), (431, 10), (439, 9), (461, 5), (467, 4), (463, 5),
  (449, 8), (461, 6)]

private theorem certificate436 : ∀ i : Fin 50,
    certificate (436 + i.val) (rows436.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows486 : Array (ℕ × ℕ) := #[
  (479, 2), (467, 5), (409, 15), (277, 33), (479, 3), (467, 6), (463, 7), (439, 11),
  (487, 2), (409, 16), (467, 7), (449, 10), (491, 2), (479, 5), (421, 15), (367, 23),
  (491, 3), (479, 6), (463, 9), (457, 10), (499, 2), (487, 5), (479, 7), (461, 10),
  (503, 2), (491, 5), (433, 15), (379, 23), (503, 3), (491, 6), (509, 2), (463, 11),
  (503, 4), (499, 5), (509, 3), (467, 11), (487, 8), (503, 5), (509, 4), (439, 16),
  (491, 8), (503, 6), (521, 2), (509, 5), (523, 2), (397, 23), (521, 3), (509, 6),
  (523, 3), (487, 10)]

private theorem certificate486 : ∀ i : Fin 50,
    certificate (486 + i.val) (rows486.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows536 : Array (ℕ × ℕ) := #[
  (521, 4), (373, 28), (523, 4), (491, 10), (499, 9), (521, 5), (463, 15), (523, 5),
  (509, 8), (521, 6), (467, 15), (523, 6), (541, 2), (463, 16), (521, 7), (503, 10),
  (541, 3), (499, 11), (547, 2), (421, 23), (541, 4), (509, 10), (547, 3), (499, 12),
  (467, 17), (541, 5), (547, 4), (509, 11), (557, 2), (541, 6), (487, 15), (547, 5),
  (557, 3), (521, 10), (563, 2), (547, 6), (557, 4), (487, 16), (563, 3), (521, 11),
  (569, 2), (557, 5), (571, 2), (367, 33), (569, 3), (557, 6), (571, 3), (563, 5),
  (577, 2), (499, 16)]

private theorem certificate536 : ∀ i : Fin 50,
    certificate (536 + i.val) (rows536.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows586 : Array (ℕ × ℕ) := #[
  (571, 4), (563, 6), (577, 3), (569, 5), (491, 18), (571, 5), (577, 4), (569, 6),
  (587, 2), (571, 6), (503, 17), (577, 5), (587, 3), (449, 25), (593, 2), (577, 6),
  (587, 4), (439, 28), (593, 3), (557, 10), (599, 2), (587, 5), (601, 2), (523, 16),
  (599, 3), (587, 6), (601, 3), (593, 5), (607, 2), (349, 40), (601, 4), (593, 6),
  (607, 3), (599, 5), (613, 2), (601, 5), (607, 4), (599, 6), (617, 2), (601, 6),
  (619, 2), (607, 5), (617, 3), (569, 12), (619, 3), (607, 6), (617, 4), (613, 5),
  (619, 4), (587, 10)]

private theorem certificate586 : ∀ i : Fin 50,
    certificate (586 + i.val) (rows586.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows636 : Array (ℕ × ℕ) := #[
  (607, 7), (617, 5), (631, 2), (619, 5), (599, 9), (617, 6), (631, 3), (619, 6),
  (409, 36), (433, 33), (631, 4), (599, 10), (641, 2), (601, 10), (643, 2), (631, 5),
  (641, 3), (599, 11), (647, 2), (631, 6), (641, 4), (571, 16), (647, 3), (599, 12),
  (653, 2), (641, 5), (647, 4), (643, 5), (653, 3), (641, 6), (659, 2), (647, 5),
  (661, 2), (457, 33), (659, 3), (647, 6), (661, 3), (653, 5), (659, 4), (541, 23),
  (661, 4), (653, 6), (643, 8), (659, 5), (673, 2), (661, 5), (653, 7), (659, 6),
  (677, 2), (661, 6)]

private theorem certificate636 : ∀ i : Fin 50,
    certificate (636 + i.val) (rows636.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows686 : Array (ℕ × ℕ) := #[
  (607, 15), (601, 16), (677, 3), (641, 10), (683, 2), (643, 10), (677, 4), (673, 5),
  (683, 3), (647, 10), (661, 8), (677, 5), (691, 2), (613, 16), (659, 9), (677, 6),
  (691, 3), (683, 5), (599, 19), (619, 16), (691, 4), (683, 6), (701, 2), (661, 10),
  (631, 15), (691, 5), (701, 3), (659, 11), (673, 9), (691, 6), (709, 2), (631, 16),
  (683, 8), (659, 12), (709, 3), (701, 5), (643, 15), (457, 40), (709, 4), (701, 6),
  (719, 2), (673, 11), (617, 20), (709, 5), (719, 3), (683, 10), (691, 9), (709, 6),
  (727, 2), (601, 23)]

private theorem certificate686 : ∀ i : Fin 50,
    certificate (686 + i.val) (rows686.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows736 : Array (ℕ × ℕ) := #[
  (701, 8), (683, 11), (727, 3), (719, 5), (733, 2), (607, 23), (727, 4), (719, 6),
  (733, 3), (691, 11), (739, 2), (727, 5), (733, 4), (701, 10), (743, 2), (727, 6),
  (673, 15), (733, 5), (743, 3), (701, 11), (727, 7), (733, 6), (751, 2), (739, 5),
  (719, 9), (701, 12), (751, 3), (743, 5), (757, 2), (631, 23), (751, 4), (743, 6),
  (761, 2), (709, 12), (691, 15), (751, 5), (761, 3), (719, 11), (739, 8), (751, 6),
  (769, 2), (757, 5), (743, 8), (719, 12), (773, 2), (761, 5), (683, 18), (619, 28),
  (773, 3), (761, 6)]

private theorem certificate736 : ∀ i : Fin 50,
    certificate (736 + i.val) (rows736.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows786 : Array (ℕ × ℕ) := #[
  (757, 7), (739, 10), (773, 4), (769, 5), (761, 7), (743, 10), (757, 8), (773, 5),
  (787, 2), (709, 16), (761, 8), (773, 6), (787, 3), (751, 10), (701, 18), (457, 49),
  (787, 4), (743, 12), (797, 2), (757, 10), (727, 15), (787, 5), (797, 3), (761, 10),
  (769, 9), (787, 6), (797, 4), (727, 16), (773, 9), (761, 11), (809, 2), (797, 5),
  (811, 2), (733, 16), (809, 3), (797, 6), (811, 3), (769, 11), (809, 4), (739, 16),
  (811, 4), (773, 11), (821, 2), (809, 5), (823, 2), (811, 5), (821, 3), (809, 6),
  (827, 2), (811, 6)]

private theorem certificate786 : ∀ i : Fin 50,
    certificate (786 + i.val) (rows786.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows836 : Array (ℕ × ℕ) := #[
  (829, 2), (751, 16), (827, 3), (557, 42), (829, 3), (821, 5), (827, 4), (823, 5),
  (829, 4), (821, 6), (839, 2), (827, 5), (769, 15), (829, 5), (839, 3), (827, 6),
  (823, 7), (829, 6), (839, 4), (769, 16), (827, 7), (809, 10), (829, 7), (839, 5),
  (853, 2), (727, 23), (827, 8), (839, 6), (857, 2), (811, 11), (859, 2), (733, 23),
  (857, 3), (821, 10), (863, 2), (823, 10), (857, 4), (853, 5), (863, 3), (827, 10),
  (811, 13), (857, 5), (863, 4), (859, 5), (839, 9), (857, 6), (853, 7), (863, 5),
  (877, 2), (751, 23)]

private theorem certificate836 : ∀ i : Fin 50,
    certificate (836 + i.val) (rows836.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows886 : Array (ℕ × ℕ) := #[
  (857, 7), (863, 6), (881, 2), (829, 12), (883, 2), (757, 23), (881, 3), (839, 11),
  (887, 2), (809, 16), (881, 4), (877, 5), (887, 3), (839, 12), (859, 9), (881, 5),
  (887, 4), (883, 5), (863, 9), (881, 6), (877, 7), (887, 5), (829, 15), (823, 16),
  (881, 7), (887, 6), (883, 7), (859, 11), (907, 2), (829, 16), (887, 7), (863, 11),
  (911, 2), (859, 12), (827, 17), (787, 23), (911, 3), (863, 12), (883, 9), (877, 10),
  (919, 2), (907, 5), (887, 9), (881, 10), (919, 3), (911, 5), (853, 15), (769, 28),
  (919, 4), (911, 6)]

private theorem certificate886 : ∀ i : Fin 50,
    certificate (886 + i.val) (rows886.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows936 : Array (ℕ × ℕ) := #[
  (929, 2), (883, 11), (859, 15), (919, 5), (929, 3), (887, 11), (907, 8), (919, 6),
  (937, 2), (859, 16), (911, 8), (887, 12), (941, 2), (929, 5), (857, 17), (787, 28),
  (941, 3), (929, 6), (947, 2), (907, 10), (941, 4), (937, 5), (947, 3), (911, 10),
  (953, 2), (941, 5), (947, 4), (877, 16), (953, 3), (941, 6), (937, 7), (947, 5),
  (953, 4), (883, 16), (941, 7), (947, 6), (937, 8), (953, 5), (967, 2), (811, 28),
  (947, 7), (953, 6), (971, 2), (919, 12), (887, 17), (769, 33), (971, 3), (929, 11),
  (977, 2), (937, 10)]

private theorem certificate936 : ∀ i : Fin 50,
    certificate (936 + i.val) (rows936.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows986 : Array (ℕ × ℕ) := #[
  (971, 4), (967, 5), (977, 3), (941, 10), (983, 2), (971, 5), (977, 4), (907, 16),
  (983, 3), (971, 6), (967, 7), (977, 5), (991, 2), (787, 33), (971, 7), (977, 6),
  (991, 3), (983, 5), (997, 2), (919, 16), (991, 4), (983, 6), (997, 3), (859, 25),
  (911, 18), (991, 5), (997, 4), (953, 12), (859, 26), (991, 6), (1009, 2), (997, 5),
  (983, 8), (971, 10), (1013, 2), (997, 6), (929, 17), (937, 16), (1013, 3), (977, 10),
  (1019, 2), (967, 12), (1021, 2), (1009, 5), (1019, 3), (983, 10), (1021, 3), (1013, 5),
  (1019, 4), (823, 33)]

private theorem certificate986 : ∀ i : Fin 50,
    certificate (986 + i.val) (rows986.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1036 : Array (ℕ × ℕ) := #[
  (1021, 4), (1013, 6), (1031, 2), (1019, 5), (1033, 2), (1021, 5), (1031, 3), (1019, 6),
  (1033, 3), (1021, 6), (1039, 2), (883, 28), (1033, 4), (821, 35), (1039, 3), (1031, 5),
  (953, 18), (1033, 5), (1039, 4), (1031, 6), (1049, 2), (1033, 6), (1051, 2), (1039, 5),
  (1049, 3), (1013, 10), (1051, 3), (1039, 6), (1049, 4), (853, 33), (1051, 4), (1019, 10),
  (1061, 2), (1049, 5), (1063, 2), (1051, 5), (1061, 3), (1049, 6), (1063, 3), (1051, 6),
  (1069, 2), (991, 16), (1063, 4), (1031, 10), (1069, 3), (1061, 5), (983, 18), (1063, 5),
  (1069, 4), (1061, 6)]

private theorem certificate1036 : ∀ i : Fin 50,
    certificate (1036 + i.val) (rows1036.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1086 : Array (ℕ × ℕ) := #[
  (1051, 8), (1063, 6), (1009, 15), (1069, 5), (1061, 7), (1031, 12), (1063, 7), (1069, 6),
  (1087, 2), (1009, 16), (1061, 8), (1049, 10), (1091, 2), (1051, 10), (1093, 2), (967, 23),
  (1091, 3), (1049, 11), (1097, 2), (1051, 11), (1091, 4), (1087, 5), (1097, 3), (1061, 10),
  (1103, 2), (1091, 5), (1097, 4), (1093, 5), (1103, 3), (1091, 6), (1109, 2), (1097, 5),
  (1103, 4), (1033, 16), (1109, 3), (1097, 6), (1093, 7), (1103, 5), (1117, 2), (1039, 16),
  (1097, 7), (1103, 6), (1117, 3), (1109, 5), (1123, 2), (997, 23), (1117, 4), (1109, 6),
  (1123, 3), (1087, 10)]

private theorem certificate1086 : ∀ i : Fin 50,
    certificate (1086 + i.val) (rows1086.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1136 : Array (ℕ × ℕ) := #[
  (1129, 2), (1117, 5), (1123, 4), (1091, 10), (1129, 3), (1117, 6), (1063, 15), (1123, 5),
  (1129, 4), (1097, 10), (1117, 7), (1123, 6), (1069, 15), (1129, 5), (1109, 9), (1103, 10),
  (1123, 7), (1129, 6), (1061, 17), (1069, 16), (1091, 13), (1109, 10), (1151, 2), (1009, 25),
  (1153, 2), (997, 28), (1151, 3), (1109, 11), (1153, 3), (1117, 10), (1151, 4), (1033, 23),
  (1153, 4), (1109, 12), (1163, 2), (1151, 5), (1093, 15), (1153, 5), (1163, 3), (1151, 6),
  (1097, 15), (1153, 6), (1171, 2), (1093, 16), (1151, 7), (1031, 25), (1171, 3), (1163, 5),
  (1091, 17), (1051, 23)]

private theorem certificate1136 : ∀ i : Fin 50,
    certificate (1136 + i.val) (rows1136.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1186 : Array (ℕ × ℕ) := #[
  (1171, 4), (1163, 6), (1181, 2), (1129, 12), (1097, 17), (1171, 5), (1181, 3), (1019, 29),
  (1187, 2), (1171, 6), (1181, 4), (1063, 23), (1187, 3), (1151, 10), (1193, 2), (1181, 5),
  (1187, 4), (1117, 16), (1193, 3), (1181, 6), (1171, 8), (1187, 5), (1201, 2), (1123, 16),
  (1181, 7), (1187, 6), (1201, 3), (1193, 5), (1109, 19), (1129, 16), (1201, 4), (1193, 6),
  (1153, 13), (1171, 10), (1213, 2), (1201, 5), (1193, 7), (1163, 12), (1217, 2), (1201, 6),
  (1109, 21), (1093, 23), (1217, 3), (1181, 10), (1223, 2), (1171, 12), (1217, 4), (1213, 5),
  (1223, 3), (1187, 10)]

private theorem certificate1186 : ∀ i : Fin 50,
    certificate (1186 + i.val) (rows1186.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1236 : Array (ℕ × ℕ) := #[
  (1229, 2), (1217, 5), (1231, 2), (1153, 16), (1229, 3), (1217, 6), (1231, 3), (1223, 5),
  (1237, 2), (1033, 33), (1231, 4), (1223, 6), (1237, 3), (1229, 5), (1171, 15), (1231, 5),
  (1237, 4), (1229, 6), (1213, 9), (1231, 6), (1249, 2), (1237, 5), (1229, 7), (1109, 25),
  (1249, 3), (1237, 6), (1163, 18), (1129, 23), (1249, 4), (1217, 10), (1259, 2), (1213, 11),
  (1163, 19), (1249, 5), (1259, 3), (1223, 10), (1237, 8), (1249, 6), (1259, 4), (1063, 33),
  (1171, 19), (1229, 10), (1249, 7), (1259, 5), (1201, 15), (1117, 28), (1217, 13), (1259, 6),
  (1277, 2), (1237, 10)]

private theorem certificate1236 : ∀ i : Fin 50,
    certificate (1236 + i.val) (rows1236.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1286 : Array (ℕ × ℕ) := #[
  (1279, 2), (1201, 16), (1277, 3), (1229, 12), (1283, 2), (1237, 11), (1277, 4), (1129, 28),
  (1283, 3), (1013, 42), (1289, 2), (1277, 5), (1291, 2), (1279, 5), (1289, 3), (1277, 6),
  (1291, 3), (1283, 5), (1297, 2), (1171, 23), (1291, 4), (1283, 6), (1301, 2), (1289, 5),
  (1303, 2), (1291, 5), (1301, 3), (1289, 6), (1307, 2), (1291, 6), (1301, 4), (1297, 5),
  (1307, 3), (1259, 12), (1291, 7), (1301, 5), (1307, 4), (1303, 5), (1289, 8), (1301, 6),
  (1319, 2), (1307, 5), (1321, 2), (1117, 33), (1319, 3), (1307, 6), (1321, 3), (1279, 11),
  (1327, 2), (1249, 16)]

private theorem certificate1286 : ∀ i : Fin 50,
    certificate (1286 + i.val) (rows1286.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1336 : Array (ℕ × ℕ) := #[
  (1321, 4), (1289, 10), (1327, 3), (1319, 5), (1229, 20), (1321, 5), (1327, 4), (1319, 6),
  (1303, 9), (1321, 6), (1229, 21), (1327, 5), (1319, 7), (1301, 10), (1321, 7), (1327, 6),
  (1259, 17), (1087, 40), (1319, 8), (1307, 10), (1327, 7), (1303, 11), (1279, 15), (1093, 40),
  (1319, 9), (1307, 11), (1327, 8), (1303, 12), (1259, 19), (1279, 16), (1301, 13), (1319, 10),
  (1361, 2), (1321, 10), (1291, 15), (1237, 23), (1361, 3), (1319, 11), (1367, 2), (1327, 10),
  (1361, 4), (1291, 16), (1367, 3), (1319, 12), (1373, 2), (1361, 5), (1367, 4), (1297, 16),
  (1373, 3), (1361, 6)]

private theorem certificate1336 : ∀ i : Fin 50,
    certificate (1336 + i.val) (rows1336.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1386 : Array (ℕ × ℕ) := #[
  (1321, 13), (1367, 5), (1381, 2), (1303, 16), (1361, 7), (1367, 6), (1381, 3), (1373, 5),
  (1301, 17), (1231, 28), (1381, 4), (1373, 6), (1327, 14), (1249, 25), (1321, 15), (1381, 5),
  (1373, 7), (1229, 29), (1279, 22), (1381, 6), (1399, 2), (1321, 16), (1373, 8), (1361, 10),
  (1399, 3), (1277, 23), (1319, 17), (1327, 16), (1399, 4), (1367, 10), (1409, 2), (1283, 23),
  (1319, 18), (1399, 5), (1409, 3), (1373, 10), (1381, 9), (1399, 6), (1409, 4), (1291, 23),
  (1361, 13), (1373, 11), (1399, 7), (1409, 5), (1423, 2), (1297, 23), (1367, 13), (1409, 6),
  (1427, 2), (1381, 11)]

private theorem certificate1386 : ∀ i : Fin 50,
    certificate (1386 + i.val) (rows1386.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1436 : Array (ℕ × ℕ) := #[
  (1429, 2), (1303, 23), (1427, 3), (1289, 25), (1433, 2), (1381, 12), (1427, 4), (1423, 5),
  (1433, 3), (1217, 35), (1439, 2), (1427, 5), (1433, 4), (1429, 5), (1439, 3), (1427, 6),
  (1423, 7), (1433, 5), (1447, 2), (1321, 23), (1427, 7), (1433, 6), (1451, 2), (1439, 5),
  (1453, 2), (1327, 23), (1451, 3), (1439, 6), (1453, 3), (1301, 28), (1459, 2), (1447, 5),
  (1453, 4), (1409, 12), (1459, 3), (1451, 5), (1373, 18), (1453, 5), (1459, 4), (1451, 6),
  (1447, 7), (1453, 6), (1471, 2), (1459, 5), (1451, 7), (1433, 10), (1471, 3), (1459, 6),
  (1373, 20), (1399, 16)]

private theorem certificate1436 : ∀ i : Fin 50,
    certificate (1436 + i.val) (rows1436.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1486 : Array (ℕ × ℕ) := #[
  (1471, 4), (1439, 10), (1481, 2), (1429, 12), (1483, 2), (1471, 5), (1481, 3), (1439, 11),
  (1487, 2), (1471, 6), (1489, 2), (1231, 40), (1487, 3), (1451, 10), (1493, 2), (1481, 5),
  (1487, 4), (1483, 5), (1493, 3), (1481, 6), (1499, 2), (1487, 5), (1493, 4), (1489, 5),
  (1499, 3), (1487, 6), (1483, 7), (1493, 5), (1499, 4), (1429, 16), (1487, 7), (1493, 6),
  (1511, 2), (1499, 5), (1427, 17), (1231, 43), (1511, 3), (1499, 6), (1489, 8), (1471, 11),
  (1511, 4), (1237, 43), (1499, 7), (1481, 10), (1523, 2), (1511, 5), (1453, 15), (1447, 16),
  (1523, 3), (1511, 6)]

private theorem certificate1486 : ∀ i : Fin 50,
    certificate (1486 + i.val) (rows1486.getD i.val (0, 0)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a387043_R1_H2_R1.H1 := by
  intro n hn hN
  rcases lt_or_ge n 186 with hcut186 | hcut186
  · exact solveBlock n 136 50 rows136 (by omega) hcut186 certificate136
  rcases lt_or_ge n 236 with hcut236 | hcut236
  · exact solveBlock n 186 50 rows186 (by omega) hcut236 certificate186
  rcases lt_or_ge n 286 with hcut286 | hcut286
  · exact solveBlock n 236 50 rows236 (by omega) hcut286 certificate236
  rcases lt_or_ge n 336 with hcut336 | hcut336
  · exact solveBlock n 286 50 rows286 (by omega) hcut336 certificate286
  rcases lt_or_ge n 386 with hcut386 | hcut386
  · exact solveBlock n 336 50 rows336 (by omega) hcut386 certificate336
  rcases lt_or_ge n 436 with hcut436 | hcut436
  · exact solveBlock n 386 50 rows386 (by omega) hcut436 certificate386
  rcases lt_or_ge n 486 with hcut486 | hcut486
  · exact solveBlock n 436 50 rows436 (by omega) hcut486 certificate436
  rcases lt_or_ge n 536 with hcut536 | hcut536
  · exact solveBlock n 486 50 rows486 (by omega) hcut536 certificate486
  rcases lt_or_ge n 586 with hcut586 | hcut586
  · exact solveBlock n 536 50 rows536 (by omega) hcut586 certificate536
  rcases lt_or_ge n 636 with hcut636 | hcut636
  · exact solveBlock n 586 50 rows586 (by omega) hcut636 certificate586
  rcases lt_or_ge n 686 with hcut686 | hcut686
  · exact solveBlock n 636 50 rows636 (by omega) hcut686 certificate636
  rcases lt_or_ge n 736 with hcut736 | hcut736
  · exact solveBlock n 686 50 rows686 (by omega) hcut736 certificate686
  rcases lt_or_ge n 786 with hcut786 | hcut786
  · exact solveBlock n 736 50 rows736 (by omega) hcut786 certificate736
  rcases lt_or_ge n 836 with hcut836 | hcut836
  · exact solveBlock n 786 50 rows786 (by omega) hcut836 certificate786
  rcases lt_or_ge n 886 with hcut886 | hcut886
  · exact solveBlock n 836 50 rows836 (by omega) hcut886 certificate836
  rcases lt_or_ge n 936 with hcut936 | hcut936
  · exact solveBlock n 886 50 rows886 (by omega) hcut936 certificate886
  rcases lt_or_ge n 986 with hcut986 | hcut986
  · exact solveBlock n 936 50 rows936 (by omega) hcut986 certificate936
  rcases lt_or_ge n 1036 with hcut1036 | hcut1036
  · exact solveBlock n 986 50 rows986 (by omega) hcut1036 certificate986
  rcases lt_or_ge n 1086 with hcut1086 | hcut1086
  · exact solveBlock n 1036 50 rows1036 (by omega) hcut1086 certificate1036
  rcases lt_or_ge n 1136 with hcut1136 | hcut1136
  · exact solveBlock n 1086 50 rows1086 (by omega) hcut1136 certificate1086
  rcases lt_or_ge n 1186 with hcut1186 | hcut1186
  · exact solveBlock n 1136 50 rows1136 (by omega) hcut1186 certificate1136
  rcases lt_or_ge n 1236 with hcut1236 | hcut1236
  · exact solveBlock n 1186 50 rows1186 (by omega) hcut1236 certificate1186
  rcases lt_or_ge n 1286 with hcut1286 | hcut1286
  · exact solveBlock n 1236 50 rows1236 (by omega) hcut1286 certificate1236
  rcases lt_or_ge n 1336 with hcut1336 | hcut1336
  · exact solveBlock n 1286 50 rows1286 (by omega) hcut1336 certificate1286
  rcases lt_or_ge n 1386 with hcut1386 | hcut1386
  · exact solveBlock n 1336 50 rows1336 (by omega) hcut1386 certificate1336
  rcases lt_or_ge n 1436 with hcut1436 | hcut1436
  · exact solveBlock n 1386 50 rows1386 (by omega) hcut1436 certificate1386
  rcases lt_or_ge n 1486 with hcut1486 | hcut1486
  · exact solveBlock n 1436 50 rows1436 (by omega) hcut1486 certificate1436
  exact solveBlock n 1486 50 rows1486 (by omega) (by omega) certificate1486
