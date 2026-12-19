import OMAReductions.R_oeis_a133154_R1

-- Step oeis-a133154.R1.H1: hypothesis H1 of reduction oeis-a133154.R1
-- Credit: @mkahugu
-- Chunking with `def _ : PLift (_) := ⟨by decide +kernel⟩` blocks is @Genbox's trick from
-- proofs/OeisA111291.colton_conjecture.R1.H1.lean.
-- H1 := ∀ p : ℕ, p ≤ 2000 → p.Prime → 7 ≤ p →     ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧       ∀ j : ℕ, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j

namespace OMA.A133154H1

/-- `go p m k j x`, with `x = m ^ j % p`, checks the exponents `j + 1, …, j + k`, updating the
power residue by one multiplication per step. -/
def go (p m : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, j, x =>
    (Nat.beq (j + 1) (p - 1) || !(Nat.beq ((x * m % p + (j + 1)) % p) 0)) && go p m k (j + 1) (x * m % p)

theorem go_sound (p m : Nat) : ∀ k j, go p m k j (m ^ j % p) = true →
    ∀ i, j < i → i ≤ j + k → i ≠ p - 1 → (m ^ i % p + i) % p ≠ 0 := by
  intro k
  induction k with
  | zero => intro j _ i h1 h2; omega
  | succ k ih =>
    intro j h i h1 h2 h3
    have hy : m ^ j % p * m % p = m ^ (j + 1) % p := by rw [Nat.pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    simp only [go, hy, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    obtain ⟨ha, hb⟩ := h
    by_cases hi : i = j + 1
    · subst hi
      rcases ha with ha | ha
      · exact absurd ha h3
      · intro hc; rw [hc] at ha; exact absurd ha (by decide)
    · exact ih (j + 1) hb i (by omega) (by omega) h3

/-- The base `m` is admissible for `p`. -/
def cond (p m : Nat) : Bool := Nat.ble 1 m && Nat.ble (m + 1) p && go p m (2 * p) 0 (1 % p)

theorem cond_sound (p m : Nat) (h : cond p m = true) :
    1 ≤ m ∧ m ≤ p - 1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ p ∣ m ^ j + j := by
  simp only [cond, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, by omega, fun j hj1 hj2 hj3 hd => ?_⟩
  have h0 : m ^ 0 % p = 1 % p := by rw [Nat.pow_zero]
  rw [← h0] at h3
  exact go_sound p m (2 * p) 0 h3 j (by omega) (by omega) hj3 (by rw [Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd hd)

/-- A divisor `2 ≤ d ≤ 44` below `n`; every composite `n ≤ 2000` has one. -/
def hasDiv (n : Nat) : Bool := (List.range' 2 43).any (fun d => Nat.blt d n && Nat.beq (n % d) 0)

theorem hasDiv_sound (n : Nat) (h : hasDiv n = true) : ¬ n.Prime := by
  intro hp
  simp only [hasDiv, List.any_eq_true, List.mem_range', Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨d, ⟨i, hi, rfl⟩, hlt, hmod⟩ := h
  rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

/-- Walk `k` numbers from `n`, pairing each listed prime with its base and requiring a small divisor of the others. -/
def walk : Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _ => true
  | k + 1, n, [] => hasDiv n && walk k (n + 1) []
  | k + 1, n, (q, m) :: t => if Nat.beq n q then cond n m && walk k (n + 1) t else hasDiv n && walk k (n + 1) ((q, m) :: t)

theorem walk_sound : ∀ k n L, walk k n L = true → ∀ i, n ≤ i → i < n + k → hasDiv i = true ∨ ∃ m, cond i m = true := by
  intro k
  induction k with
  | zero => intro n L _ i h1 h2; omega
  | succ k ih =>
    intro n L h i h1 h2
    rcases L with _ | ⟨⟨q, m⟩, t⟩
    · simp only [walk, Bool.and_eq_true] at h
      by_cases hi : i = n
      · subst hi; exact Or.inl h.1
      · exact ih (n + 1) [] h.2 i (by omega) (by omega)
    · simp only [walk] at h
      split at h
      · rw [Bool.and_eq_true] at h
        by_cases hi : i = n
        · subst hi; exact Or.inr ⟨m, h.1⟩
        · exact ih (n + 1) t h.2 i (by omega) (by omega)
      · rw [Bool.and_eq_true] at h
        by_cases hi : i = n
        · subst hi; exact Or.inl h.1
        · exact ih (n + 1) _ h.2 i (by omega) (by omega)

set_option maxHeartbeats 0 in
/-- Numbers `7 ≤ n < 131`. -/
def chunk0 : PLift (walk 124 7
  [(7, 2), (11, 7), (13, 11), (17, 2), (19, 5), (23, 3), (29, 8), (31, 5), (37, 26), (41, 2), (43, 2), (47, 9), (53, 16), (59, 6), (61, 14), (67, 9), (71, 9), (73, 3), (79, 10), (83, 3), (89, 10),
    (97, 4), (101, 2), (103, 5), (107, 2), (109, 13), (113, 2), (127, 3)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `131 ≤ n < 256`. -/
def chunk1 : PLift (walk 125 131
  [(131, 2), (137, 3), (139, 21), (149, 8), (151, 22), (157, 2), (163, 3), (167, 2), (173, 5), (179, 5), (181, 2), (191, 3), (193, 2), (197, 4), (199, 2), (211, 2), (223, 7), (227, 44), (229, 7),
    (233, 16), (239, 3), (241, 4), (251, 3)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `256 ≤ n < 380`. -/
def chunk2 : PLift (walk 124 256
  [(257, 2), (263, 19), (269, 22), (271, 3), (277, 3), (281, 26), (283, 7), (293, 16), (307, 12), (311, 2), (313, 9), (317, 6), (331, 2), (337, 14), (347, 3), (349, 4), (353, 9), (359, 6), (367, 4),
    (373, 19), (379, 15)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `380 ≤ n < 505`. -/
def chunk3 : PLift (walk 125 380
  [(383, 6), (389, 4), (397, 6), (401, 16), (409, 5), (419, 11), (421, 9), (431, 5), (433, 4), (439, 2), (443, 3), (449, 18), (457, 3), (461, 7), (463, 9), (467, 18), (479, 16), (487, 3), (491, 8),
    (499, 6), (503, 10)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `505 ≤ n < 630`. -/
def chunk4 : PLift (walk 125 505
  [(509, 3), (521, 4), (523, 2), (541, 3), (547, 11), (557, 17), (563, 2), (569, 2), (571, 3), (577, 8), (587, 4), (593, 16), (599, 5), (601, 4), (607, 15), (613, 16), (617, 9), (619, 6)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `630 ≤ n < 754`. -/
def chunk5 : PLift (walk 124 630
  [(631, 5), (641, 11), (643, 14), (647, 62), (653, 4), (659, 2), (661, 7), (673, 5), (677, 4), (683, 30), (691, 11), (701, 9), (709, 9), (719, 5), (727, 3), (733, 16), (739, 17), (743, 13),
    (751, 11)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `754 ≤ n < 879`. -/
def chunk6 : PLift (walk 125 754
  [(757, 34), (761, 7), (769, 14), (773, 11), (787, 2), (797, 4), (809, 9), (811, 7), (821, 7), (823, 9), (827, 3), (829, 4), (839, 6), (853, 3), (857, 3), (859, 31), (863, 14), (877, 14)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `879 ≤ n < 1004`. -/
def chunk7 : PLift (walk 125 879
  [(881, 6), (883, 4), (887, 3), (907, 23), (911, 4), (919, 9), (929, 6), (937, 6), (941, 2), (947, 3), (953, 4), (967, 14), (971, 15), (977, 2), (983, 5), (991, 7), (997, 3)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `1004 ≤ n < 1128`. -/
def chunk8 : PLift (walk 124 1004
  [(1009, 3), (1013, 15), (1019, 3), (1021, 14), (1031, 6), (1033, 8), (1039, 5), (1049, 3), (1051, 9), (1061, 14), (1063, 3), (1069, 4), (1087, 11), (1091, 2), (1093, 5), (1097, 2), (1103, 5),
    (1109, 3), (1117, 12), (1123, 4)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `1128 ≤ n < 1253`. -/
def chunk9 : PLift (walk 125 1128
  [(1129, 7), (1151, 6), (1153, 10), (1163, 3), (1171, 5), (1181, 3), (1187, 6), (1193, 6), (1201, 6), (1213, 5), (1217, 6), (1223, 3), (1229, 13), (1231, 18), (1237, 2), (1249, 4)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `1253 ≤ n < 1377`. -/
def chunk10 : PLift (walk 124 1253
  [(1259, 12), (1277, 2), (1279, 2), (1283, 10), (1289, 6), (1291, 2), (1297, 2), (1301, 10), (1303, 12), (1307, 6), (1319, 17), (1321, 5), (1327, 6), (1361, 6), (1367, 14), (1373, 2)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `1377 ≤ n < 1502`. -/
def chunk11 : PLift (walk 125 1377
  [(1381, 2), (1399, 2), (1409, 12), (1423, 2), (1427, 6), (1429, 3), (1433, 4), (1439, 5), (1447, 5), (1451, 5), (1453, 6), (1459, 11), (1471, 6), (1481, 8), (1483, 2), (1487, 10), (1489, 2),
    (1493, 5), (1499, 44)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `1502 ≤ n < 1627`. -/
def chunk12 : PLift (walk 125 1502
  [(1511, 6), (1523, 7), (1531, 7), (1543, 4), (1549, 11), (1553, 6), (1559, 9), (1567, 2), (1571, 8), (1579, 4), (1583, 10), (1597, 2), (1601, 2), (1607, 6), (1609, 16), (1613, 8), (1619, 4),
    (1621, 9)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `1627 ≤ n < 1751`. -/
def chunk13 : PLift (walk 124 1627
  [(1627, 2), (1637, 4), (1657, 6), (1663, 4), (1667, 10), (1669, 13), (1693, 2), (1697, 2), (1699, 3), (1709, 14), (1721, 4), (1723, 11), (1733, 9), (1741, 2), (1747, 3)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `1751 ≤ n < 1876`. -/
def chunk14 : PLift (walk 125 1751
  [(1753, 3), (1759, 5), (1777, 2), (1783, 8), (1787, 11), (1789, 23), (1801, 4), (1811, 10), (1823, 7), (1831, 12), (1847, 2), (1861, 3), (1867, 10), (1871, 17), (1873, 7)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- Numbers `1876 ≤ n < 2001`. -/
def chunk15 : PLift (walk 125 1876
  [(1877, 5), (1879, 4), (1889, 2), (1901, 4), (1907, 18), (1913, 9), (1931, 5), (1933, 4), (1949, 11), (1951, 23), (1973, 39), (1979, 8), (1987, 16), (1993, 2), (1997, 13), (1999, 3)] = true) := ⟨by decide +kernel⟩

theorem all_cover (p : Nat) (h7 : 7 ≤ p) (h2 : p ≤ 2000) : hasDiv p = true ∨ ∃ m, cond p m = true := by
  by_cases h0 : p < 131
  · exact walk_sound _ _ _ chunk0.down p (by omega) (by omega)
  by_cases h1 : p < 256
  · exact walk_sound _ _ _ chunk1.down p (by omega) (by omega)
  by_cases h2 : p < 380
  · exact walk_sound _ _ _ chunk2.down p (by omega) (by omega)
  by_cases h3 : p < 505
  · exact walk_sound _ _ _ chunk3.down p (by omega) (by omega)
  by_cases h4 : p < 630
  · exact walk_sound _ _ _ chunk4.down p (by omega) (by omega)
  by_cases h5 : p < 754
  · exact walk_sound _ _ _ chunk5.down p (by omega) (by omega)
  by_cases h6 : p < 879
  · exact walk_sound _ _ _ chunk6.down p (by omega) (by omega)
  by_cases h7 : p < 1004
  · exact walk_sound _ _ _ chunk7.down p (by omega) (by omega)
  by_cases h8 : p < 1128
  · exact walk_sound _ _ _ chunk8.down p (by omega) (by omega)
  by_cases h9 : p < 1253
  · exact walk_sound _ _ _ chunk9.down p (by omega) (by omega)
  by_cases h10 : p < 1377
  · exact walk_sound _ _ _ chunk10.down p (by omega) (by omega)
  by_cases h11 : p < 1502
  · exact walk_sound _ _ _ chunk11.down p (by omega) (by omega)
  by_cases h12 : p < 1627
  · exact walk_sound _ _ _ chunk12.down p (by omega) (by omega)
  by_cases h13 : p < 1751
  · exact walk_sound _ _ _ chunk13.down p (by omega) (by omega)
  by_cases h14 : p < 1876
  · exact walk_sound _ _ _ chunk14.down p (by omega) (by omega)
  by_cases h15 : p < 2001
  · exact walk_sound _ _ _ chunk15.down p (by omega) (by omega)
  omega

end OMA.A133154H1

theorem OMA.solution : OMA.R_oeis_a133154_R1.H1 := by
  intro p hp hpr h7
  rcases OMA.A133154H1.all_cover p h7 hp with h | ⟨m, hm⟩
  · exact absurd hpr (OMA.A133154H1.hasDiv_sound p h)
  · exact ⟨m, OMA.A133154H1.cond_sound p m hm⟩
