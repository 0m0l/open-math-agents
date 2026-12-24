import OMAReductions.R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1
import Mathlib

private def isPrimeAux (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  2 ≤ n && isPrimeAux n 2 (n + 1)

private theorem isPrimeAux_sound (n d fuel : ℕ) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel)
    (h : isPrimeAux n d fuel = true) :
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero => simp [isPrimeAux] at h
  | succ f ih =>
    unfold isPrimeAux at h
    split_ifs at h with hgt hmod
    · intro m hm hsq _; nlinarith
    · intro m hm hsq hdiv
      by_cases heq : m = d
      · subst heq
        have : n % m = 0 := Nat.mod_eq_zero_of_dvd hdiv
        exact hmod (beq_iff_eq.mpr this)
      · exact ih (d + 1) (by omega) (by omega) h m (by omega) hsq hdiv

private theorem isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, haux⟩ := h
  have hgo := isPrimeAux_sound n 2 (n + 1) (le_refl 2) (by omega) haux
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hmlt hdiv => ?_⟩
  by_contra hne1
  have hm2 : 2 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hdiv; omega
    · omega
  by_cases hsq : m * m ≤ n
  · exact hgo m hm2 hsq hdiv
  · obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by nlinarith
    have hqsq : q * q ≤ n := by nlinarith
    exact hgo q hq2 hqsq ⟨m, by linarith⟩

private def ws1 : List (ℕ × ℕ) := [(349, 503), (11, 1181), (43, 1117), (331, 541), (59, 1087), (11, 1187), (13, 1187), (167, 877), (17, 1181), (19, 1181), (59, 1103), (53, 1117), (3, 1217), (5, 1217), (67, 1091), (3, 1223), (3, 1223), (5, 1223), (7, 1223), (3, 1231), (5, 1231), (13, 1217), (29, 1187), (11, 1223), (13, 1223), (509, 233), (17, 1217), (19, 1217), (347, 563), (37, 1181), (13, 1231), (41, 1181), (17, 1231), (331, 601), (41, 1187), (23, 1223), (43, 1187), (47, 1181), (29, 1217), (31, 1217), (23, 1231), (47, 1187), (3, 1277), (5, 1277), (31, 1223), (3, 1283), (3, 1283), (5, 1283), (7, 1283), (3, 1291), (5, 1291), (3, 1297), (3, 1297), (5, 1297), (3, 1301), (5, 1297), (7, 1297), (19, 1277), (11, 1291), (13, 1291), (19, 1283), (23, 1277), (19, 1283), (157, 1013), (3, 1321), (5, 1321), (103, 1123), (17, 1297), (17, 1301), (19, 1297), (23, 1291), (23, 1297), (109, 1123), (167, 1013), (23, 1301), (499, 353), (131, 1087), (29, 1297), (31, 1291), (41, 1277), (41, 1277), (43, 1277), (89, 1187), (41, 1283), (3, 1361), (5, 1361), (47, 1277), (3, 1367), (5, 1367), (7, 1361), (79, 1223), (11, 1361), (79, 1223), (367, 653), (83, 1223), (11, 1367), (13, 1367), (89, 1217), (17, 1361), (19, 1361), (83, 1231), (107, 1187), (109, 1187), (41, 1321), (43, 1321), (199, 1013), (113, 1187), (97, 1217), (97, 1223), (47, 1321), (61, 1297), (103, 1217), (149, 1123), (29, 1367), (3, 1423), (3, 1423), (5, 1423), (3, 1427), (5, 1423), (7, 1423), (3, 1433), (5, 1433), (7, 1427), (397, 653), (11, 1423), (13, 1423), (3, 1447), (3, 1447), (5, 1447), (13, 1433), (3, 1453), (5, 1453), (7, 1447), (17, 1433), (11, 1447), (19, 1433), (23, 1423), (23, 1427), (97, 1283), (179, 1117), (23, 1433), (13, 1453), (59, 1367), (17, 1453), (3, 1481), (3, 1481), (5, 1481), (3, 1487), (5, 1483), (7, 1481)]
private def ws2 : List (ℕ × ℕ) := [(3, 1493), (5, 1493), (7, 1487), (37, 1433), (11, 1483), (13, 1481), (31, 1447), (17, 1481), (31, 1453), (31, 1453), (113, 1291), (13, 1493), (37, 1447), (17, 1493), (19, 1487), (103, 1321), (23, 1483), (43, 1447), (157, 1223), (29, 1481), (43, 1453), (163, 1217), (47, 1447), (59, 1427), (61, 1423), (3, 1543), (5, 1543), (97, 1361), (5, 1543), (7, 1543), (3, 1553), (5, 1553), (67, 1427), (37, 1493), (11, 1543), (13, 1543), (43, 1483), (137, 1297), (11, 1553), (13, 1553), (149, 1283), (13, 1553), (19, 1543), (17, 1553), (23, 1543), (499, 593), (23, 1543), (53, 1487), (151, 1291), (149, 1297), (23, 1553), (61, 1481), (239, 1123), (59, 1487), (3, 1601), (3, 1601), (5, 1601), (3, 1607), (5, 1607), (7, 1601), (3, 1613), (3, 1613), (5, 1613), (7, 1613), (3, 1621), (5, 1621), (13, 1607), (17, 1601), (11, 1613), (13, 1613), (269, 1103), (17, 1607), (19, 1607), (11, 1621), (13, 1621), (109, 1433), (53, 1543), (19, 1613), (211, 1231), (23, 1613), (53, 1553), (181, 1297), (3, 1657), (5, 1657), (3, 1663), (3, 1663), (5, 1663), (7, 1657), (191, 1291), (11, 1657), (193, 1291), (101, 1481), (127, 1427), (31, 1621), (71, 1543), (73, 1543), (73, 1543), (197, 1297), (41, 1613), (3, 1693), (3, 1693), (5, 1693), (79, 1543), (41, 1621), (43, 1621), (43, 1621), (113, 1483), (47, 1621), (727, 263), (11, 1693), (13, 1693), (31, 1657), (29, 1663), (31, 1663), (31, 1663), (149, 1433), (37, 1657), (37, 1657), (227, 1283), (41, 1657), (619, 503), (23, 1693), (127, 1487), (127, 1493), (3, 1741), (5, 1741), (283, 1187), (3, 1747), (5, 1747), (7, 1741), (3, 1753), (5, 1753), (7, 1747), (71, 1621), (11, 1747), (13, 1741), (53, 1663), (17, 1741), (607, 563), (59, 1657), (59, 1663), (43, 1693), (3, 1777), (5, 1777), (3, 1783), (3, 1783), (5, 1783), (7, 1777), (347, 1103), (11, 1777)]

private def checkRow (n : ℕ) (pr : ℕ × ℕ) : Bool :=
  let p1 := pr.1
  let p2 := 2 * n - p1
  let r := pr.2
  isPrimeBool p1 && isPrimeBool p2 && (p1 < p2) && (p1 + p2 == 2 * n) &&
    isPrimeBool r && isPrimeBool (r + 6) && (r < p2 - p1) && (p2 - p1 < r + 6)

private def checkAll (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 601 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 751 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List (ℕ × ℕ)) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 1) j (by simpa using hi) h.2
      have hidx : s + 1 + j = s + (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

theorem OMA.solution : OMA.R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 750
  · let i := n - 601
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 601 i hi ws1_ok
    have hneq : 601 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
    exact ⟨w.1, 2 * n - w.1, w.2,
      isPrimeBool_sound _ hck.1.1.1.1.1.1.1, isPrimeBool_sound _ hck.1.1.1.1.1.1.2,
      hck.1.1.1.1.1.2, hck.1.1.1.1.2,
      isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2,
      hck.1.2, hck.2⟩
  · let i := n - 751
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 751 i hi ws2_ok
    have hneq : 751 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
    exact ⟨w.1, 2 * n - w.1, w.2,
      isPrimeBool_sound _ hck.1.1.1.1.1.1.1, isPrimeBool_sound _ hck.1.1.1.1.1.1.2,
      hck.1.1.1.1.1.2, hck.1.1.1.1.2,
      isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2,
      hck.1.2, hck.2⟩
