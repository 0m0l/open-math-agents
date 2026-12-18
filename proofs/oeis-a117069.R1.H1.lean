import OMAReductions.R_oeis_a117069_R1

-- Step oeis-a117069.R1.H1: hypothesis H1 of reduction oeis-a117069.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 300 →     ((Finset.Icc 1 n).filter (fun j => 1 < OMA.S_oeis_a117069.a j ∧         ¬ (OMA.S_oeis_a117069.a j).Prime)).card <       ((Finset.Icc 1 n).filter (fun j => (OMA.S_oeis_a117069.a j).Prime)).card
-- Method: the first 301 primes (up to 1993) are pinned via `Nat.nth_count`. Each table entry is
-- checked prime by trial division, and the prime counts are obtained incrementally: the half-open
-- interval from one table entry to the next contains exactly one prime (the entry itself), so
-- `count (P[i+1]) = count (P[i]) + 1`. Then `D k j` is shown to equal entry `j` of the `k`-fold
-- iterated absolute-difference list of the squared table whenever `j + k < 301`, the leading
-- entries of the iterates `0, ..., 300` are evaluated once with `decide +kernel` (all at most 669),
-- and the counting claim for every `n ≤ 300` is checked with `decide +kernel`, primality of the
-- leading terms again decided by trial division.
-- The trial-division primality test, the prime-count helpers and the iterated-difference setup
-- are adapted from @mkahugu's earlier proofs.

namespace OMA.A117069H1

/-- Trial division: `td n fuel d` is `true` when no `k` with `d ≤ k < d + fuel` and `k * k ≤ n` divides `n`. -/
def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

/-- Primality by trial division up to the square root. -/
def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_sound (n : ℕ) : ∀ fuel d, td n fuel d = true →
    ∀ k, d ≤ k → k * k ≤ n → k < d + fuel → n % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d _ k _ _ h3; omega
  | succ f ih =>
    intro d h k hk hkk hkf
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd (le_trans (Nat.mul_le_mul hk hk) hkk) (by omega)
    · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 k hlt hkk (by omega)

/-- Soundness of trial division, via `Nat.minFac_sq_le_self`. -/
theorem isPr_sound {n : ℕ} (h : isPr n = true) : n.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hkk : n.minFac * n.minFac ≤ n := by nlinarith [hsq]
  exact td_sound n n 2 ht n.minFac hm hkk (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

theorem td_complete {n : ℕ} (hp : n.Prime) : ∀ fuel d, 2 ≤ d → td n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨fun h0 => ?_, ih (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · subst h; nlinarith

theorem isPr_iff (n : ℕ) : isPr n = true ↔ n.Prime :=
  ⟨isPr_sound, fun hp => by simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]⟩

/-- `seg a len` counts the `j < len` with `isPr (a + j)`. -/
def seg (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => seg a l + if isPr (a + l) then 1 else 0

theorem seg_eq (a : ℕ) : ∀ l, seg a l = Nat.count (fun k => (a + k).Prime) l
  | 0 => by simp [seg]
  | l + 1 => by
    rw [Nat.count_succ, seg, seg_eq a l]
    by_cases h : (a + l).Prime <;> simp [h, isPr_iff]

/-- The prime count below `b`, computed by trial division. -/
theorem count_eq_seg (b : ℕ) : Nat.count Nat.Prime b = seg 0 b := by
  rw [seg_eq]; simp

/-- The first 301 primes: `P.getD i 0 = Nat.nth Nat.Prime i` for `i < 301`. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
  103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
  433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
  563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
  673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937,
  941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
  1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
  1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
  1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
  1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
  1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
  1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
  1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993]

/-- Table lookup for the primes. -/
def g (j : ℕ) : ℕ := P.getD j 0

theorem prime_ok : ∀ i < 301, isPr (g i) = true := by decide +kernel

theorem gap_ok : ∀ i < 300, g i < g (i + 1) ∧ seg (g i) (g (i + 1) - g i) = 1 := by decide +kernel

theorem count_g : ∀ i, i < 301 → Nat.count Nat.Prime (g i) = i
  | 0, _ => by rw [count_eq_seg]; decide +kernel
  | i + 1, h => by
    obtain ⟨hlt, hs⟩ := gap_ok i (by omega)
    have he : g (i + 1) = g i + (g (i + 1) - g i) := by omega
    rw [he, Nat.count_add, count_g i (by omega), ← seg_eq, hs]

theorem nth_eq (i : ℕ) (hi : i < 301) : Nat.nth Nat.Prime i = g i := by
  rw [← Nat.nth_count (isPr_sound (prime_ok i hi)), count_g i hi]

/-- Absolute difference of two naturals. -/
def ad (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

/-- Absolute differences of consecutive entries of a list. -/
def diffs : List ℕ → List ℕ
  | a :: b :: t => ad a b :: diffs (b :: t)
  | _ => []

/-- `iter k L` is the `k`-fold iterate of `diffs` on `L`. -/
def iter : ℕ → List ℕ → List ℕ
  | 0, L => L
  | k + 1, L => diffs (iter k L)

theorem diffs_length : ∀ M : List ℕ, (diffs M).length = M.length - 1
  | a :: b :: t => by simp [diffs, diffs_length (b :: t)]
  | [a] => rfl
  | [] => rfl

theorem diffs_getD : ∀ (M : List ℕ) (j : ℕ), j + 1 < M.length →
    (diffs M).getD j 0 = ad (M.getD j 0) (M.getD (j + 1) 0)
  | a :: b :: t, 0, _ => rfl
  | a :: b :: t, j + 1, h => by
    have := diffs_getD (b :: t) j (by simp at h ⊢; omega)
    simpa [diffs] using this
  | [a], _, h => by simp at h
  | [], _, h => by simp at h

/-- Row 0 of the table: the squares of the first 301 primes. -/
def Q : List ℕ := P.map (· ^ 2)

theorem Q_getD : ∀ j < 301, Q.getD j 0 = g j ^ 2 := by decide +kernel

theorem iter_length : ∀ k, (iter k Q).length = 301 - k
  | 0 => by show Q.length = 301 - 0; decide +kernel
  | k + 1 => by rw [iter, diffs_length, iter_length k]; omega

theorem D_eq : ∀ k j, j + k < 301 → OMA.S_oeis_a117069.D k j = (iter k Q).getD j 0
  | 0, j, h => by
    show (Nat.nth Nat.Prime j) ^ 2 = Q.getD j 0
    rw [nth_eq j (by omega), Q_getD j (by omega)]
  | k + 1, j, h => by
    have h1 := D_eq k (j + 1) (by omega)
    have h0 := D_eq k j (by omega)
    have hd : OMA.S_oeis_a117069.D (k + 1) j =
        Nat.dist (OMA.S_oeis_a117069.D k (j + 1)) (OMA.S_oeis_a117069.D k j) := rfl
    rw [hd, h1, h0, iter, diffs_getD _ _ (by rw [iter_length]; omega), ad, Nat.dist]
    split_ifs <;> omega

theorem iter_succ' : ∀ k (L : List ℕ), iter (k + 1) L = iter k (diffs L)
  | 0, _ => rfl
  | k + 1, L => by rw [iter, iter_succ' k L, iter]

/-- `heads m L` lists the leading entries of the iterates `0, ..., m - 1` of `diffs` on `L`. -/
def heads : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | m + 1, L => L.headD 0 :: heads m (diffs L)

theorem heads_getD : ∀ m (L : List ℕ) j, j < m → (heads m L).getD j 0 = (iter j L).getD 0 0
  | m + 1, L, 0, _ => by cases L <;> rfl
  | m + 1, L, j + 1, h => by
    rw [iter_succ']
    exact heads_getD m (diffs L) j (by omega)

/-- The leading terms `a 0, ..., a 300`. -/
def LD : List ℕ := [4, 5, 11, 3, 37, 21, 13, 5, 3, 13, 5, 3, 5, 11, 3, 5, 11, 5, 11, 5, 3, 5, 107, 91, 59, 43, 27, 11,
  5, 11, 669, 11, 621, 13, 499, 13, 451, 13, 355, 13, 331, 11, 213, 13, 163, 11, 69, 13, 19, 13, 5,
  11, 3, 5, 3, 5, 3, 5, 3, 5, 11, 5, 195, 19, 157, 19, 61, 19, 61, 19, 3, 5, 3, 13, 5, 3, 5, 11, 93,
  11, 45, 13, 27, 11, 3, 5, 3, 13, 5, 3, 13, 5, 11, 3, 13, 3, 5, 3, 5, 11, 5, 3, 13, 3, 5, 11, 5,
  11, 5, 11, 5, 11, 3, 5, 11, 5, 11, 3, 5, 3, 5, 3, 5, 3, 5, 11, 3, 13, 3, 13, 3, 13, 5, 11, 5, 3,
  5, 11, 3, 5, 11, 5, 3, 13, 3, 5, 3, 5, 3, 5, 3, 13, 3, 13, 3, 13, 3, 13, 3, 5, 11, 3, 13, 3, 5,
  11, 3, 13, 5, 3, 13, 3, 5, 11, 5, 11, 5, 11, 3, 13, 3, 5, 3, 13, 5, 11, 5, 11, 3, 13, 5, 11, 5,
  11, 5, 11, 5, 11, 5, 3, 5, 3, 13, 3, 13, 5, 11, 5, 3, 5, 3, 13, 5, 3, 5, 3, 13, 5, 11, 3, 13, 3,
  13, 3, 13, 3, 13, 3, 13, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3, 13, 3, 365, 349, 5, 11, 309,
  293, 3, 5, 35, 27, 11, 5, 11, 5, 11, 3, 13, 5, 11, 5, 11, 3, 5, 11, 5, 3, 5, 3, 5, 11, 3, 13, 3,
  5, 3, 13, 3, 13, 5, 11, 3, 13, 5, 11, 3, 5, 11, 5, 3, 5, 11, 3, 5, 3, 13, 3]

theorem heads_ok : heads 301 Q = LD := by decide +kernel

theorem a_eq (j : ℕ) (hj : j ≤ 300) : OMA.S_oeis_a117069.a j = LD.getD j 0 := by
  rw [OMA.S_oeis_a117069.a, D_eq j 0 (by omega), ← heads_ok, heads_getD 301 Q j (by omega)]

theorem count_ok : ∀ n < 301, 0 < n →
    ((Finset.Icc 1 n).filter (fun j => 1 < LD.getD j 0 ∧ isPr (LD.getD j 0) = false)).card <
      ((Finset.Icc 1 n).filter (fun j => isPr (LD.getD j 0) = true)).card := by
  decide +kernel

end OMA.A117069H1

theorem OMA.solution : OMA.R_oeis_a117069_R1.H1 := by
  intro n hn hle
  have hc := OMA.A117069H1.count_ok n (by omega) hn
  have e1 : (Finset.Icc 1 n).filter (fun j => 1 < OMA.S_oeis_a117069.a j ∧
      ¬ (OMA.S_oeis_a117069.a j).Prime) = (Finset.Icc 1 n).filter
      (fun j => 1 < OMA.A117069H1.LD.getD j 0 ∧ OMA.A117069H1.isPr (OMA.A117069H1.LD.getD j 0) = false) := by
    refine Finset.filter_congr fun j hj => ?_
    rw [OMA.A117069H1.a_eq j (by simp at hj; omega), ← OMA.A117069H1.isPr_iff]
    simp
  have e2 : (Finset.Icc 1 n).filter (fun j => (OMA.S_oeis_a117069.a j).Prime) = (Finset.Icc 1 n).filter
      (fun j => OMA.A117069H1.isPr (OMA.A117069H1.LD.getD j 0) = true) := by
    refine Finset.filter_congr fun j hj => ?_
    rw [OMA.A117069H1.a_eq j (by simp at hj; omega), OMA.A117069H1.isPr_iff]
  rw [e1, e2]
  exact hc
