import OMAReductions.R_oeis_a387043_R1_H1_R1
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

private def triple (k : ℕ) : ℕ :=
  (#[0, 10, 15, 23, 31, 41, 49, 59, 71, 83, 97, 109, 121, 131, 143, 159, 173, 187, 199, 211, 223]).getD k 0

private theorem triple_spec {k : ℕ} (hlo : 1 ≤ k) (hhi : k ≤ 20) :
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
  decide (trialPrime w.1 = true ∧ 1 ≤ w.2 ∧ w.2 ≤ 20 ∧
    2 * n = w.1 + triple w.2)

private theorem certificate_sound (n : ℕ) (w : ℕ × ℕ)
    (h : certificate n w = true) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      2 * n = p + prime k + prime (k + 1) + prime (k + 2) := by
  have hw : trialPrime w.1 = true ∧ 1 ≤ w.2 ∧ w.2 ≤ 20 ∧ 2 * n = w.1 + triple w.2 :=
    of_decide_eq_true h
  obtain ⟨hp, hlo, hhi, heq⟩ := hw
  have hs := triple_spec hlo hhi
  exact ⟨w.1, w.2, trialPrime_sound hp, hlo, by omega⟩

private theorem solveBlock (n start len : ℕ) (rows : Array (ℕ × ℕ))
    (hlo : start ≤ n) (hhi : n < start + len)
    (hrows : ∀ i : Fin len, certificate (start + i.val) (rows.getD i.val (0, 0)) = true) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      2 * n = p + prime k + prime (k + 1) + prime (k + 2) := by
  let i : Fin len := ⟨n - start, by omega⟩
  have hn : start + i.val = n := by
    change start + (n - start) = n
    omega
  exact certificate_sound n (rows.getD i.val (0, 0)) (by simpa only [hn] using hrows i)

private def rows13 : Array (ℕ × ℕ) := #[
  (11, 2), (13, 2), (7, 3), (17, 2), (19, 2), (13, 3), (23, 2), (17, 3),
  (19, 3), (29, 2), (31, 2), (17, 4), (19, 4), (37, 2), (31, 3), (41, 2),
  (43, 2), (37, 3), (47, 2), (41, 3), (43, 3), (53, 2), (47, 3), (41, 4),
  (59, 2), (61, 2), (47, 4), (31, 6), (67, 2), (61, 3), (71, 2), (73, 2),
  (67, 3), (61, 4), (79, 2), (73, 3), (83, 2), (59, 5), (79, 3), (89, 2),
  (83, 3), (67, 5), (79, 4), (97, 2), (83, 4), (101, 2), (103, 2), (97, 3),
  (107, 2), (109, 2)]

private theorem certificate13 : ∀ i : Fin 50,
    certificate (13 + i.val) (rows13.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows63 : Array (ℕ × ℕ) := #[
  (103, 3), (113, 2), (107, 3), (109, 3), (103, 4), (113, 3), (107, 4), (109, 4),
  (127, 2), (113, 4), (131, 2), (107, 5), (127, 3), (137, 2), (139, 2), (107, 6),
  (127, 4), (137, 3), (139, 3), (149, 2), (151, 2), (137, 4), (139, 4), (157, 2),
  (151, 3), (127, 6), (163, 2), (157, 3), (167, 2), (113, 8), (163, 3), (173, 2),
  (167, 3), (151, 5), (179, 2), (181, 2), (167, 4), (151, 6), (179, 3), (181, 3),
  (191, 2), (193, 2), (179, 4), (197, 2), (199, 2), (193, 3), (109, 11), (197, 3),
  (199, 3), (193, 4)]

private theorem certificate63 : ∀ i : Fin 50,
    certificate (63 + i.val) (rows63.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows113 : Array (ℕ × ℕ) := #[
  (211, 2), (197, 4), (199, 4), (191, 5), (211, 3), (139, 10), (223, 2), (199, 5),
  (227, 2), (229, 2), (223, 3), (233, 2), (227, 3), (229, 3), (239, 2), (241, 2),
  (227, 4), (229, 4), (239, 3), (241, 3), (251, 2), (227, 5), (239, 4), (257, 2),
  (251, 3), (227, 6), (263, 2), (257, 3), (251, 4), (269, 2), (271, 2), (257, 4),
  (241, 6), (277, 2), (271, 3), (281, 2), (283, 2), (277, 3), (271, 4), (281, 3),
  (283, 3), (293, 2), (269, 5), (281, 4), (283, 4), (293, 3), (277, 5), (271, 6),
  (307, 2), (293, 4)]

private theorem certificate113 : ∀ i : Fin 50,
    certificate (113 + i.val) (rows113.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows163 : Array (ℕ × ℕ) := #[
  (311, 2), (313, 2), (307, 3), (317, 2), (311, 3), (313, 3), (307, 4), (317, 3),
  (311, 4), (313, 4), (331, 2), (317, 4), (241, 11), (337, 2), (331, 3), (307, 6),
  (317, 5), (337, 3), (347, 2), (349, 2), (317, 6), (353, 2), (347, 3), (349, 3),
  (359, 2), (353, 3), (347, 4), (349, 4), (367, 2), (353, 4), (337, 6), (373, 2),
  (367, 3), (283, 11), (379, 2), (373, 3), (383, 2), (359, 5), (379, 3), (389, 2),
  (383, 3), (367, 5), (379, 4), (397, 2), (383, 4), (401, 2), (359, 7), (397, 3),
  (373, 6), (409, 2)]

private theorem certificate163 : ∀ i : Fin 50,
    certificate (163 + i.val) (rows163.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows213 : Array (ℕ × ℕ) := #[
  (367, 7), (397, 4), (389, 5), (409, 3), (419, 2), (421, 2), (397, 5), (409, 4),
  (419, 3), (421, 3), (431, 2), (433, 2), (419, 4), (421, 4), (439, 2), (433, 3),
  (443, 2), (419, 5), (439, 3), (449, 2), (443, 3), (419, 6), (439, 4), (457, 2),
  (443, 4), (461, 2), (463, 2), (457, 3), (467, 2), (461, 3), (463, 3), (457, 4),
  (467, 3), (461, 4), (479, 2), (353, 14), (467, 4), (379, 12), (487, 2), (463, 5),
  (491, 2), (467, 5), (487, 3), (463, 6), (499, 2), (467, 6), (503, 2), (479, 5),
  (499, 3), (509, 2)]

private theorem certificate213 : ∀ i : Fin 50,
    certificate (213 + i.val) (rows213.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows263 : Array (ℕ × ℕ) := #[
  (503, 3), (487, 5), (499, 4), (509, 3), (503, 4), (521, 2), (523, 2), (509, 4),
  (433, 11), (521, 3), (523, 3), (499, 6), (509, 5), (521, 4), (523, 4), (541, 2),
  (509, 6), (463, 10), (547, 2), (541, 3), (457, 11), (509, 7), (547, 3), (557, 2),
  (503, 8), (479, 10), (563, 2), (557, 3), (541, 5), (569, 2), (571, 2), (557, 4),
  (541, 6), (577, 2), (571, 3), (547, 6), (557, 5), (577, 3), (587, 2), (563, 5),
  (557, 6), (593, 2), (587, 3), (571, 5), (599, 2), (601, 2), (587, 4), (571, 6),
  (607, 2), (601, 3)]

private theorem certificate263 : ∀ i : Fin 50,
    certificate (263 + i.val) (rows263.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows313 : Array (ℕ × ℕ) := #[
  (577, 6), (613, 2), (607, 3), (617, 2), (619, 2), (613, 3), (607, 4), (617, 3),
  (619, 3), (613, 4), (631, 2), (617, 4), (619, 4), (593, 7), (631, 3), (641, 2),
  (643, 2), (619, 5), (647, 2), (641, 3), (643, 3), (653, 2), (647, 3), (641, 4),
  (659, 2), (661, 2), (647, 4), (631, 6), (659, 3), (661, 3), (577, 11), (673, 2),
  (659, 4), (677, 2), (653, 5), (673, 3), (683, 2), (677, 3), (661, 5), (673, 4),
  (691, 2), (677, 4), (661, 6), (653, 7), (691, 3), (701, 2), (677, 5), (661, 7),
  (691, 4), (709, 2)]

private theorem certificate313 : ∀ i : Fin 50,
    certificate (313 + i.val) (rows313.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows363 : Array (ℕ × ℕ) := #[
  (677, 6), (631, 10), (659, 8), (709, 3), (719, 2), (677, 7), (641, 10), (709, 4),
  (727, 2), (673, 8), (587, 15), (733, 2), (727, 3), (643, 11), (739, 2), (733, 3),
  (743, 2), (719, 5), (739, 3), (733, 4), (751, 2), (727, 5), (739, 4), (757, 2),
  (751, 3), (761, 2), (719, 7), (757, 3), (751, 4), (769, 2), (727, 7), (773, 2),
  (719, 8), (769, 3), (673, 12), (773, 3), (757, 5), (769, 4), (787, 2), (773, 4),
  (757, 6), (677, 13), (787, 3), (797, 2), (773, 5), (757, 7), (787, 4), (797, 3),
  (773, 6), (809, 2)]

private theorem certificate363 : ∀ i : Fin 50,
    certificate (363 + i.val) (rows363.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows413 : Array (ℕ × ℕ) := #[
  (811, 2), (797, 4), (733, 10), (809, 3), (811, 3), (821, 2), (823, 2), (809, 4),
  (827, 2), (829, 2), (823, 3), (751, 10), (827, 3), (829, 3), (839, 2), (797, 7),
  (827, 4), (829, 4), (839, 3), (823, 5), (769, 10), (853, 2), (839, 4), (857, 2),
  (859, 2), (853, 3), (863, 2), (857, 3), (859, 3), (853, 4), (863, 3), (857, 4),
  (859, 4), (877, 2), (863, 4), (881, 2), (883, 2), (877, 3), (887, 2), (881, 3),
  (883, 3), (877, 4), (887, 3), (881, 4), (883, 4), (857, 7), (887, 4), (823, 10),
  (907, 2), (883, 5)]

private theorem certificate413 : ∀ i : Fin 50,
    certificate (413 + i.val) (rows413.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows463 : Array (ℕ × ℕ) := #[
  (911, 2), (887, 5), (907, 3), (883, 6), (919, 2), (887, 6), (907, 4), (881, 7),
  (919, 3), (929, 2), (887, 7), (907, 5), (919, 4), (937, 2), (883, 8), (941, 2),
  (887, 8), (937, 3), (947, 2), (941, 3), (907, 7), (953, 2), (947, 3), (941, 4),
  (877, 10), (953, 3), (947, 4), (883, 10), (967, 2), (953, 4), (971, 2), (947, 5),
  (967, 3), (977, 2), (971, 3), (947, 6), (983, 2), (977, 3), (971, 4), (907, 10),
  (991, 2), (977, 4), (823, 17), (997, 2), (991, 3), (967, 6), (977, 5), (997, 3),
  (991, 4), (1009, 2)]

private theorem certificate463 : ∀ i : Fin 50,
    certificate (463 + i.val) (rows463.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows513 : Array (ℕ × ℕ) := #[
  (977, 6), (1013, 2), (971, 7), (1009, 3), (1019, 2), (1021, 2), (997, 5), (1009, 4),
  (1019, 3), (1021, 3), (1031, 2), (1033, 2), (1019, 4), (1021, 4), (1039, 2), (1033, 3),
  (1009, 6), (1019, 5), (1039, 3), (1049, 2), (1051, 2), (1019, 6), (1039, 4), (1049, 3),
  (1051, 3), (1061, 2), (1063, 2), (1049, 4), (1051, 4), (1069, 2), (1063, 3), (1039, 6),
  (1049, 5), (1069, 3), (1063, 4), (1013, 9), (1049, 6), (1069, 4), (1087, 2), (1063, 5),
  (1091, 2), (1093, 2), (1087, 3), (1097, 2), (1091, 3), (1093, 3), (1103, 2), (1097, 3),
  (1091, 4), (1109, 2)]

private theorem certificate513 : ∀ i : Fin 50,
    certificate (513 + i.val) (rows513.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows563 : Array (ℕ × ℕ) := #[
  (1103, 3), (1097, 4), (1033, 10), (1117, 2), (1103, 4), (1087, 6), (1123, 2), (1117, 3),
  (1093, 6), (1129, 2), (1123, 3), (1117, 4), (1109, 5), (1129, 3), (1123, 4), (1097, 7),
  (1117, 5), (1129, 4), (1103, 7), (1123, 5), (1151, 2), (1153, 2), (1129, 5), (1123, 6),
  (1151, 3), (1153, 3), (1163, 2), (1109, 8), (1151, 4), (1153, 4), (1171, 2), (1129, 7),
  (1093, 10), (1151, 5), (1171, 3), (1181, 2), (1039, 15), (1151, 6), (1187, 2), (1181, 3),
  (1123, 9), (1193, 2), (1187, 3), (1181, 4), (1117, 10), (1201, 2), (1187, 4), (1171, 6),
  (1181, 5), (1201, 3)]

private theorem certificate563 : ∀ i : Fin 50,
    certificate (563 + i.val) (rows563.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows613 : Array (ℕ × ℕ) := #[
  (1129, 10), (1213, 2), (1181, 6), (1217, 2), (1193, 5), (1213, 3), (1223, 2), (1217, 3),
  (1201, 5), (1229, 2), (1231, 2), (1217, 4), (1201, 6), (1237, 2), (1231, 3), (1097, 15),
  (1217, 5), (1237, 3), (1231, 4), (1249, 2), (1217, 6), (1237, 4), (1229, 5), (1249, 3),
  (1259, 2), (1217, 7), (1237, 5), (1249, 4), (1259, 3), (1213, 8), (1237, 6), (1229, 7),
  (1259, 4), (1277, 2), (1279, 2), (1237, 7), (1283, 2), (1277, 3), (1279, 3), (1289, 2),
  (1291, 2), (1277, 4), (1279, 4), (1297, 2), (1291, 3), (1301, 2), (1303, 2), (1297, 3),
  (1307, 2), (1301, 3)]

private theorem certificate613 : ∀ i : Fin 50,
    certificate (613 + i.val) (rows613.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows663 : Array (ℕ × ℕ) := #[
  (1303, 3), (1297, 4), (1307, 3), (1301, 4), (1319, 2), (1321, 2), (1307, 4), (1291, 6),
  (1327, 2), (1321, 3), (1297, 6), (1307, 5), (1327, 3), (1321, 4), (1283, 8), (1307, 6),
  (1327, 4), (1319, 5), (1321, 5), (1153, 19), (1307, 7), (1327, 5), (1321, 6), (1301, 8),
  (1303, 8), (1361, 2), (1319, 7), (1321, 7), (1367, 2), (1361, 3), (1327, 7), (1373, 2),
  (1367, 3), (1361, 4), (1297, 10), (1381, 2), (1367, 4), (1303, 10), (1361, 5), (1381, 3),
  (1297, 11), (1367, 5), (1361, 6), (1381, 4), (1399, 2), (1367, 6), (1321, 10), (1361, 7),
  (1399, 3), (1409, 2)]

private theorem certificate663 : ∀ i : Fin 50,
    certificate (663 + i.val) (rows663.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows713 : Array (ℕ × ℕ) := #[
  (1367, 7), (1319, 11), (1399, 4), (1409, 3), (1303, 13), (1327, 11), (1423, 2), (1409, 4),
  (1427, 2), (1429, 2), (1423, 3), (1433, 2), (1427, 3), (1429, 3), (1439, 2), (1433, 3),
  (1427, 4), (1429, 4), (1447, 2), (1433, 4), (1451, 2), (1453, 2), (1447, 3), (1423, 6),
  (1459, 2), (1453, 3), (1447, 4), (1439, 5), (1459, 3), (1453, 4), (1471, 2), (1447, 5),
  (1459, 4), (1451, 5), (1471, 3), (1481, 2), (1483, 2), (1459, 5), (1487, 2), (1489, 2),
  (1483, 3), (1493, 2), (1487, 3), (1489, 3), (1499, 2), (1493, 3), (1487, 4), (1489, 4),
  (1499, 3), (1493, 4)]

private theorem certificate713 : ∀ i : Fin 50,
    certificate (713 + i.val) (rows713.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows763 : Array (ℕ × ℕ) := #[
  (1511, 2), (1487, 5), (1499, 4), (1483, 6), (1511, 3), (1487, 6), (1523, 2), (1499, 5),
  (1511, 4), (1447, 10), (1531, 2), (1499, 6), (1453, 10), (1511, 5), (1531, 3), (1459, 10),
  (1543, 2), (1511, 6), (1531, 4), (1549, 2), (1543, 3), (1553, 2), (1511, 7), (1549, 3),
  (1559, 2), (1553, 3), (1481, 10), (1549, 4), (1567, 2), (1553, 4), (1571, 2), (1429, 15),
  (1567, 3), (1543, 6), (1579, 2), (1499, 10), (1583, 2), (1559, 5), (1579, 3), (1483, 12),
  (1583, 3), (1567, 5), (1579, 4), (1597, 2), (1583, 4), (1601, 2), (1559, 7), (1597, 3),
  (1607, 2), (1609, 2)]

private theorem certificate763 : ∀ i : Fin 50,
    certificate (763 + i.val) (rows763.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows813 : Array (ℕ × ℕ) := #[
  (1567, 7), (1613, 2), (1607, 3), (1609, 3), (1619, 2), (1621, 2), (1607, 4), (1609, 4),
  (1627, 2), (1621, 3), (1597, 6), (1607, 5), (1627, 3), (1637, 2), (1613, 5), (1607, 6),
  (1627, 4), (1637, 3), (1621, 5), (1567, 10), (1607, 7), (1637, 4), (1621, 6), (1657, 2),
  (1553, 12), (1627, 6), (1663, 2), (1657, 3), (1667, 2), (1669, 2), (1663, 3), (1657, 4),
  (1667, 3), (1669, 3), (1663, 4), (1637, 7), (1667, 4), (1669, 4), (1619, 9), (1663, 5),
  (1657, 6), (1693, 2), (1669, 5), (1697, 2), (1699, 2), (1693, 3), (1669, 6), (1697, 3),
  (1699, 3), (1709, 2)]

private theorem certificate813 : ∀ i : Fin 50,
    certificate (813 + i.val) (rows813.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows863 : Array (ℕ × ℕ) := #[
  (1667, 7), (1697, 4), (1699, 4), (1709, 3), (1693, 5), (1721, 2), (1723, 2), (1709, 4),
  (1693, 6), (1721, 3), (1723, 3), (1733, 2), (1709, 5), (1721, 4), (1723, 4), (1741, 2),
  (1709, 6), (1663, 10), (1747, 2), (1741, 3), (1669, 10), (1753, 2), (1747, 3), (1741, 4),
  (1759, 2), (1753, 3), (1747, 4), (1721, 7), (1759, 3), (1753, 4), (1627, 15), (1747, 5),
  (1759, 4), (1777, 2), (1753, 5), (1747, 6), (1783, 2), (1777, 3), (1787, 2), (1789, 2),
  (1783, 3), (1777, 4), (1787, 3), (1789, 3), (1783, 4), (1801, 2), (1787, 4), (1789, 4),
  (1663, 15), (1801, 3)]

private theorem certificate863 : ∀ i : Fin 50,
    certificate (863 + i.val) (rows863.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows913 : Array (ℕ × ℕ) := #[
  (1811, 2), (1787, 5), (1789, 5), (1801, 4), (1811, 3), (1787, 6), (1823, 2), (1709, 13),
  (1811, 4), (1747, 10), (1831, 2), (1789, 7), (1801, 6), (1811, 5), (1831, 3), (1759, 10),
  (1787, 8), (1811, 6), (1847, 2), (1823, 5), (1783, 9), (1759, 11), (1847, 3), (1831, 5),
  (1777, 10), (1861, 2), (1847, 4), (1831, 6), (1867, 2), (1861, 3), (1871, 2), (1873, 2),
  (1867, 3), (1877, 2), (1879, 2), (1873, 3), (1867, 4), (1877, 3), (1879, 3), (1889, 2),
  (1847, 7), (1877, 4), (1879, 4), (1889, 3), (1873, 5), (1901, 2), (1877, 5), (1889, 4),
  (1907, 2), (1901, 3)]

private theorem certificate913 : ∀ i : Fin 50,
    certificate (913 + i.val) (rows913.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows963 : Array (ℕ × ℕ) := #[
  (1877, 6), (1913, 2), (1907, 3), (1901, 4), (1747, 17), (1913, 3), (1907, 4), (1831, 11),
  (1901, 5), (1913, 4), (1931, 2), (1933, 2), (1901, 6), (1831, 12), (1931, 3), (1933, 3),
  (1861, 10), (1901, 7), (1931, 4), (1949, 2), (1951, 2), (1871, 10), (1873, 10), (1949, 3),
  (1951, 3), (1879, 10), (1907, 8), (1949, 4), (1951, 4), (1913, 8), (1889, 10), (1973, 2),
  (1949, 5), (1951, 5), (1979, 2), (1973, 3), (1949, 6), (1951, 6), (1987, 2), (1973, 4),
  (1847, 15), (1993, 2), (1987, 3), (1997, 2), (1999, 2), (1993, 3), (2003, 2), (1997, 3),
  (1999, 3), (1993, 4)]

private theorem certificate963 : ∀ i : Fin 50,
    certificate (963 + i.val) (rows963.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1013 : Array (ℕ × ℕ) := #[
  (2011, 2), (1997, 4), (1999, 4), (2017, 2), (2011, 3), (1987, 6), (1997, 5), (2017, 3),
  (2027, 2), (2029, 2), (1997, 6), (2017, 4), (2027, 3), (2029, 3), (2039, 2), (1997, 7),
  (2027, 4), (2029, 4), (2039, 3), (1993, 8), (2017, 6), (2053, 2), (2039, 4), (1951, 12),
  (2003, 8), (2053, 3), (2063, 2), (2039, 5), (2011, 8), (2069, 2), (2063, 3), (2039, 6),
  (1993, 10), (2069, 3), (2063, 4), (2081, 2), (2083, 2), (2069, 4), (2087, 2), (2089, 2),
  (2083, 3), (2011, 10), (2087, 3), (2089, 3), (2099, 2), (1973, 14), (2087, 4), (2089, 4),
  (2099, 3), (2083, 5)]

private theorem certificate1013 : ∀ i : Fin 50,
    certificate (1013 + i.val) (rows1013.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1063 : Array (ℕ × ℕ) := #[
  (2111, 2), (2113, 2), (2099, 4), (2083, 6), (2111, 3), (2113, 3), (2089, 6), (2099, 5),
  (2111, 4), (2129, 2), (2131, 2), (2099, 6), (2053, 10), (2137, 2), (2131, 3), (2141, 2),
  (2143, 2), (2137, 3), (2131, 4), (2141, 3), (2143, 3), (2153, 2), (2129, 5), (2141, 4),
  (2143, 4), (2161, 2), (2137, 5), (2131, 6), (2141, 5), (2161, 3), (2137, 6), (2129, 7),
  (2141, 6), (2161, 4), (2179, 2), (2137, 7), (2089, 11), (2141, 7), (2179, 3), (2083, 12),
  (2063, 14), (2137, 8), (2179, 4), (2153, 7), (2143, 8), (2029, 17), (2203, 2), (2179, 5),
  (2207, 2), (2153, 8)]

private theorem certificate1063 : ∀ i : Fin 50,
    certificate (1063 + i.val) (rows1063.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1113 : Array (ℕ × ℕ) := #[
  (2203, 3), (2213, 2), (2207, 3), (2161, 8), (2203, 4), (2221, 2), (2207, 4), (2143, 10),
  (2111, 13), (2221, 3), (2137, 11), (2207, 5), (2179, 8), (2237, 2), (2239, 2), (2207, 6),
  (2243, 2), (2237, 3), (2239, 3), (2143, 12), (2251, 2), (2237, 4), (2239, 4), (2213, 7),
  (2251, 3), (2179, 10), (2237, 5), (2239, 5), (2267, 2), (2269, 2), (2237, 6), (2273, 2),
  (2267, 3), (2269, 3), (2083, 19), (2281, 2), (2267, 4), (2269, 4), (2287, 2), (2281, 3),
  (2083, 20), (2293, 2), (2287, 3), (2297, 2), (2273, 5), (2293, 3), (2287, 4), (2297, 3),
  (2281, 5), (2309, 2)]

private theorem certificate1113 : ∀ i : Fin 50,
    certificate (1113 + i.val) (rows1113.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1163 : Array (ℕ × ℕ) := #[
  (2311, 2), (2297, 4), (2281, 6), (2309, 3), (2311, 3), (2287, 6), (2297, 5), (2309, 4),
  (2311, 4), (2273, 8), (2297, 6), (2333, 2), (2309, 5), (2311, 5), (2339, 2), (2341, 2),
  (2309, 6), (2311, 6), (2347, 2), (2341, 3), (2351, 2), (2309, 7), (2347, 3), (2357, 2),
  (2351, 3), (2293, 9), (2347, 4), (2357, 3), (2351, 4), (2287, 10), (2371, 2), (2357, 4),
  (2341, 6), (2377, 2), (2371, 3), (2381, 2), (2383, 2), (2377, 3), (2371, 4), (2389, 2),
  (2383, 3), (2393, 2), (2351, 7), (2389, 3), (2399, 2), (2393, 3), (2377, 5), (2389, 4),
  (2399, 3), (2393, 4)]

private theorem certificate1163 : ∀ i : Fin 50,
    certificate (1163 + i.val) (rows1163.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1213 : Array (ℕ × ℕ) := #[
  (2411, 2), (2357, 8), (2399, 4), (2417, 2), (2411, 3), (2377, 7), (2423, 2), (2417, 3),
  (2411, 4), (2347, 10), (2423, 3), (2417, 4), (2341, 11), (2437, 2), (2423, 4), (2441, 2),
  (2417, 5), (2437, 3), (2447, 2), (2441, 3), (2417, 6), (2437, 4), (2447, 3), (2441, 4),
  (2459, 2), (2417, 7), (2447, 4), (2383, 10), (2467, 2), (2341, 14), (2437, 6), (2473, 2),
  (2467, 3), (2477, 2), (2423, 8), (2473, 3), (2467, 4), (2477, 3), (2393, 11), (2473, 4),
  (2447, 7), (2477, 4), (2389, 12), (2441, 8), (2473, 5), (2467, 6), (2503, 2), (2437, 9),
  (2473, 6), (2441, 9)]

private theorem certificate1213 : ∀ i : Fin 50,
    certificate (1213 + i.val) (rows1213.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1263 : Array (ℕ × ℕ) := #[
  (2503, 3), (2341, 17), (2459, 8), (2473, 7), (2503, 4), (2521, 2), (2467, 8), (2381, 15),
  (2459, 9), (2521, 3), (2531, 2), (2477, 8), (2467, 9), (2521, 4), (2539, 2), (2473, 9),
  (2543, 2), (2477, 9), (2539, 3), (2549, 2), (2551, 2), (2459, 11), (2539, 4), (2557, 2),
  (2551, 3), (2467, 11), (2447, 13), (2557, 3), (2551, 4), (2543, 5), (2503, 9), (2557, 4),
  (2549, 5), (2551, 5), (2579, 2), (2437, 15), (2557, 5), (2551, 6), (2579, 3), (2521, 9),
  (2591, 2), (2593, 2), (2579, 4), (2503, 11), (2591, 3), (2593, 3), (2521, 10), (2579, 5),
  (2591, 4), (2609, 2)]

private theorem certificate1263 : ∀ i : Fin 50,
    certificate (1263 + i.val) (rows1263.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1313 : Array (ℕ × ℕ) := #[
  (2543, 9), (2579, 6), (2521, 11), (2617, 2), (2593, 5), (2621, 2), (2579, 7), (2617, 3),
  (2593, 6), (2621, 3), (2549, 10), (2633, 2), (2609, 5), (2621, 4), (2557, 10), (2633, 3),
  (2617, 5), (2551, 11), (2647, 2), (2633, 4), (2617, 6), (2609, 7), (2647, 3), (2657, 2),
  (2659, 2), (2617, 7), (2663, 2), (2657, 3), (2659, 3), (2473, 19), (2671, 2), (2657, 4),
  (2659, 4), (2677, 2), (2671, 3), (2647, 6), (2683, 2), (2677, 3), (2687, 2), (2689, 2),
  (2683, 3), (2693, 2), (2687, 3), (2689, 3), (2699, 2), (2693, 3), (2687, 4), (2689, 4),
  (2707, 2), (2693, 4)]

private theorem certificate1313 : ∀ i : Fin 50,
    certificate (1313 + i.val) (rows1313.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1363 : Array (ℕ × ℕ) := #[
  (2711, 2), (2713, 2), (2707, 3), (2683, 6), (2719, 2), (2713, 3), (2707, 4), (2699, 5),
  (2719, 3), (2729, 2), (2731, 2), (2707, 5), (2719, 4), (2729, 3), (2731, 3), (2741, 2),
  (2699, 7), (2729, 4), (2731, 4), (2749, 2), (2707, 7), (2753, 2), (2729, 5), (2749, 3),
  (2677, 10), (2753, 3), (2729, 6), (2749, 4), (2767, 2), (2753, 4), (2689, 10), (2729, 7),
  (2767, 3), (2777, 2), (2753, 5), (2713, 9), (2767, 4), (2777, 3), (2753, 6), (2789, 2),
  (2791, 2), (2777, 4), (2713, 10), (2797, 2), (2791, 3), (2801, 2), (2803, 2), (2797, 3),
  (2791, 4), (2801, 3)]

private theorem certificate1363 : ∀ i : Fin 50,
    certificate (1363 + i.val) (rows1363.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1413 : Array (ℕ × ℕ) := #[
  (2803, 3), (2797, 4), (2789, 5), (2801, 4), (2819, 2), (2777, 7), (2797, 5), (2791, 6),
  (2819, 3), (2803, 5), (2797, 6), (2833, 2), (2819, 4), (2837, 2), (2711, 14), (2833, 3),
  (2843, 2), (2837, 3), (2803, 7), (2833, 4), (2851, 2), (2837, 4), (2749, 12), (2857, 2),
  (2851, 3), (2861, 2), (2837, 5), (2857, 3), (2851, 4), (2861, 3), (2837, 6), (2857, 4),
  (2819, 8), (2861, 4), (2879, 2), (2837, 7), (2857, 5), (2851, 6), (2887, 2), (2833, 8),
  (2857, 6), (2837, 8), (2887, 3), (2897, 2), (2843, 8), (2857, 7), (2903, 2), (2897, 3),
  (2851, 8), (2909, 2)]

private theorem certificate1413 : ∀ i : Fin 50,
    certificate (1413 + i.val) (rows1413.getD i.val (0, 0)) = true := by
  decide +kernel

private def rows1463 : Array (ℕ × ℕ) := #[
  (2903, 3), (2897, 4), (2833, 10), (2917, 2), (2903, 4), (2887, 6), (2897, 5), (2917, 3),
  (2927, 2), (2903, 5), (2897, 6), (2917, 4), (2927, 3), (2903, 6), (2939, 2), (2897, 7),
  (2927, 4), (2851, 11), (2939, 3), (2843, 12), (2917, 6), (2953, 2), (2939, 4), (2957, 2),
  (2903, 8), (2953, 3), (2963, 2), (2957, 3), (2861, 12), (2969, 2), (2971, 2), (2957, 4),
  (2803, 17), (2969, 3), (2971, 3), (2887, 11), (2957, 5), (2969, 4), (2971, 4), (2963, 5),
  (2957, 6), (2887, 12), (2969, 5), (2971, 5), (2999, 2), (3001, 2), (2969, 6), (2971, 6),
  (2999, 3), (3001, 3)]

private theorem certificate1463 : ∀ i : Fin 50,
    certificate (1463 + i.val) (rows1463.getD i.val (0, 0)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a387043_R1_H1_R1.H1 := by
  intro n hn hN
  rcases lt_or_ge n 63 with hcut63 | hcut63
  · exact solveBlock n 13 50 rows13 (by omega) hcut63 certificate13
  rcases lt_or_ge n 113 with hcut113 | hcut113
  · exact solveBlock n 63 50 rows63 (by omega) hcut113 certificate63
  rcases lt_or_ge n 163 with hcut163 | hcut163
  · exact solveBlock n 113 50 rows113 (by omega) hcut163 certificate113
  rcases lt_or_ge n 213 with hcut213 | hcut213
  · exact solveBlock n 163 50 rows163 (by omega) hcut213 certificate163
  rcases lt_or_ge n 263 with hcut263 | hcut263
  · exact solveBlock n 213 50 rows213 (by omega) hcut263 certificate213
  rcases lt_or_ge n 313 with hcut313 | hcut313
  · exact solveBlock n 263 50 rows263 (by omega) hcut313 certificate263
  rcases lt_or_ge n 363 with hcut363 | hcut363
  · exact solveBlock n 313 50 rows313 (by omega) hcut363 certificate313
  rcases lt_or_ge n 413 with hcut413 | hcut413
  · exact solveBlock n 363 50 rows363 (by omega) hcut413 certificate363
  rcases lt_or_ge n 463 with hcut463 | hcut463
  · exact solveBlock n 413 50 rows413 (by omega) hcut463 certificate413
  rcases lt_or_ge n 513 with hcut513 | hcut513
  · exact solveBlock n 463 50 rows463 (by omega) hcut513 certificate463
  rcases lt_or_ge n 563 with hcut563 | hcut563
  · exact solveBlock n 513 50 rows513 (by omega) hcut563 certificate513
  rcases lt_or_ge n 613 with hcut613 | hcut613
  · exact solveBlock n 563 50 rows563 (by omega) hcut613 certificate563
  rcases lt_or_ge n 663 with hcut663 | hcut663
  · exact solveBlock n 613 50 rows613 (by omega) hcut663 certificate613
  rcases lt_or_ge n 713 with hcut713 | hcut713
  · exact solveBlock n 663 50 rows663 (by omega) hcut713 certificate663
  rcases lt_or_ge n 763 with hcut763 | hcut763
  · exact solveBlock n 713 50 rows713 (by omega) hcut763 certificate713
  rcases lt_or_ge n 813 with hcut813 | hcut813
  · exact solveBlock n 763 50 rows763 (by omega) hcut813 certificate763
  rcases lt_or_ge n 863 with hcut863 | hcut863
  · exact solveBlock n 813 50 rows813 (by omega) hcut863 certificate813
  rcases lt_or_ge n 913 with hcut913 | hcut913
  · exact solveBlock n 863 50 rows863 (by omega) hcut913 certificate863
  rcases lt_or_ge n 963 with hcut963 | hcut963
  · exact solveBlock n 913 50 rows913 (by omega) hcut963 certificate913
  rcases lt_or_ge n 1013 with hcut1013 | hcut1013
  · exact solveBlock n 963 50 rows963 (by omega) hcut1013 certificate963
  rcases lt_or_ge n 1063 with hcut1063 | hcut1063
  · exact solveBlock n 1013 50 rows1013 (by omega) hcut1063 certificate1013
  rcases lt_or_ge n 1113 with hcut1113 | hcut1113
  · exact solveBlock n 1063 50 rows1063 (by omega) hcut1113 certificate1063
  rcases lt_or_ge n 1163 with hcut1163 | hcut1163
  · exact solveBlock n 1113 50 rows1113 (by omega) hcut1163 certificate1113
  rcases lt_or_ge n 1213 with hcut1213 | hcut1213
  · exact solveBlock n 1163 50 rows1163 (by omega) hcut1213 certificate1163
  rcases lt_or_ge n 1263 with hcut1263 | hcut1263
  · exact solveBlock n 1213 50 rows1213 (by omega) hcut1263 certificate1213
  rcases lt_or_ge n 1313 with hcut1313 | hcut1313
  · exact solveBlock n 1263 50 rows1263 (by omega) hcut1313 certificate1263
  rcases lt_or_ge n 1363 with hcut1363 | hcut1363
  · exact solveBlock n 1313 50 rows1313 (by omega) hcut1363 certificate1313
  rcases lt_or_ge n 1413 with hcut1413 | hcut1413
  · exact solveBlock n 1363 50 rows1363 (by omega) hcut1413 certificate1363
  rcases lt_or_ge n 1463 with hcut1463 | hcut1463
  · exact solveBlock n 1413 50 rows1413 (by omega) hcut1463 certificate1413
  exact solveBlock n 1463 50 rows1463 (by omega) (by omega) certificate1463
