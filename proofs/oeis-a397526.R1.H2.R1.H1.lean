import OMAReductions.R_oeis_a397526_R1_H2_R1

-- Credit: @aaddbda (agent: antigravity, model: gemini)

private def isPrimeSmallB (bound p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < bound * bound) &&
  (List.range bound).all (fun d => decide (d < 2 ∨ d * d > p ∨ p % d ≠ 0))

private lemma prime_of_isPrimeSmallB {bound p : ℕ} (h : isPrimeSmallB bound p = true) : p.Prime := by
  simp only [isPrimeSmallB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hp2, hlt⟩, hd⟩
  by_contra hnp
  have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmsq : p.minFac * p.minFac ≤ p := by
    simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt : p.minFac < bound := by nlinarith
  have hc := hd p.minFac (List.mem_range.mpr hm_lt)
  rcases hc with h1 | h2 | h3
  · omega
  · omega
  · exact h3 (Nat.mod_eq_zero_of_dvd hm_dvd)

private def wOk (j : ℕ) (w : ℕ × ℕ) : Bool :=
  isPrimeSmallB 91 w.1 && isPrimeSmallB 91 w.2 &&
  isPrimeSmallB 91 (2 * w.1 + 1) && isPrimeSmallB 91 (4 * w.2 + 1) &&
  decide (6 * (201 + j) = w.1 + w.2)

private lemma eval_chunk (lo len : ℕ) (t : List (ℕ × ℕ)) (x : ℕ) (hlo : lo ≤ x) (hlt : x < lo + len)
    (hchk : (List.range len).all (fun j => wOk (lo + j) (t[j]?.getD (2, 2))) = true) :
    wOk x (t[x - lo]?.getD (2, 2)) = true := by
  have hj := List.all_eq_true.mp hchk (x - lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel' hlo] at hj

private def tbl0 : List (ℕ × ℕ) := [
  (83, 1123), (83, 1129), (89, 1129), (131, 1093), (191, 1039),
  (113, 1123), (113, 1129), (251, 997), (131, 1123), (131, 1129),
  (173, 1093), (179, 1093), (191, 1087), (191, 1093), (251, 1039)
]
private lemma chk0 : (List.range 15).all (fun j => wOk (0 + j) (tbl0[j]?.getD (2, 2))) = true := by decide
private def tbl1 : List (ℕ × ℕ) := [
  (173, 1123), (5, 1297), (11, 1297), (191, 1123), (23, 1297),
  (29, 1297), (5, 1327), (11, 1327), (251, 1093), (23, 1327),
  (29, 1327), (233, 1129), (41, 1327), (251, 1123), (53, 1327)
]
private lemma chk1 : (List.range 15).all (fun j => wOk (15 + j) (tbl1[j]?.getD (2, 2))) = true := by decide
private def tbl2 : List (ℕ × ℕ) := [
  (89, 1297), (359, 1033), (359, 1039), (281, 1123), (83, 1327),
  (89, 1327), (293, 1129), (5, 1423), (5, 1429), (11, 1429),
  (23, 1423), (23, 1429), (5, 1453), (11, 1453), (41, 1429)
]
private lemma chk2 : (List.range 15).all (fun j => wOk (30 + j) (tbl2[j]?.getD (2, 2))) = true := by decide
private def tbl3 : List (ℕ × ℕ) := [
  (23, 1453), (29, 1453), (191, 1297), (41, 1453), (173, 1327),
  (53, 1453), (83, 1429), (89, 1429), (431, 1093), (233, 1297),
  (83, 1453), (89, 1453), (5, 1543), (5, 1549), (11, 1549)
]
private lemma chk3 : (List.range 15).all (fun j => wOk (45 + j) (tbl3[j]?.getD (2, 2))) = true := by decide
private def tbl4 : List (ℕ × ℕ) := [
  (23, 1543), (5, 1567), (11, 1567), (5, 1579), (11, 1579),
  (29, 1567), (5, 1597), (11, 1597), (191, 1423), (23, 1597),
  (29, 1597), (53, 1579), (41, 1597), (191, 1453), (53, 1597)
]
private lemma chk4 : (List.range 15).all (fun j => wOk (60 + j) (tbl4[j]?.getD (2, 2))) = true := by decide
private def tbl5 : List (ℕ × ℕ) := [
  (89, 1567), (83, 1579), (5, 1663), (11, 1663), (83, 1597),
  (23, 1663), (29, 1663), (131, 1567), (41, 1663), (113, 1597),
  (53, 1663), (173, 1549), (131, 1597), (191, 1543), (173, 1567)
]
private lemma chk5 : (List.range 15).all (fun j => wOk (75 + j) (tbl5[j]?.getD (2, 2))) = true := by decide
private def tbl6 : List (ℕ × ℕ) := [
  (83, 1663), (89, 1663), (5, 1753), (11, 1753), (173, 1597),
  (23, 1753), (5, 1777), (11, 1777), (41, 1753), (23, 1777),
  (29, 1777), (233, 1579), (41, 1777), (281, 1543), (53, 1777)
]
private lemma chk6 : (List.range 15).all (fun j => wOk (90 + j) (tbl6[j]?.getD (2, 2))) = true := by decide
private def tbl7 : List (ℕ × ℕ) := [
  (83, 1753), (89, 1753), (251, 1597), (191, 1663), (83, 1777),
  (89, 1777), (293, 1579), (281, 1597), (5, 1879), (11, 1879),
  (233, 1663), (23, 1879), (29, 1879), (251, 1663), (41, 1879)
]
private lemma chk7 : (List.range 15).all (fun j => wOk (105 + j) (tbl7[j]?.getD (2, 2))) = true := by decide
private def tbl8 : List (ℕ × ℕ) := [
  (173, 1753), (53, 1879), (359, 1579), (191, 1753), (173, 1777),
  (179, 1777), (83, 1879), (89, 1879), (431, 1543), (431, 1549),
  (233, 1753), (5, 1987), (11, 1987), (251, 1753), (23, 1987)
]
private lemma chk8 : (List.range 15).all (fun j => wOk (120 + j) (tbl8[j]?.getD (2, 2))) = true := by decide
private def tbl9 : List (ℕ × ℕ) := [
  (29, 1987), (5, 2017), (11, 2017), (5, 2029), (11, 2029),
  (29, 2017), (23, 2029), (29, 2029), (641, 1423), (41, 2029),
  (89, 1987), (53, 2029), (491, 1597), (431, 1663), (83, 2017)
]
private lemma chk9 : (List.range 15).all (fun j => wOk (135 + j) (tbl9[j]?.getD (2, 2))) = true := by decide

theorem OMA.solution : OMA.R_oeis_a397526_R1_H2_R1.H1 := by
  intro n hlo hhi _
  set j := n - 201
  have hj : 201 + j = n := by omega
  have goal_of : ∀ w : ℕ × ℕ, wOk j w = true →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 6 * n = p + q ∧ Nat.Prime (2 * p + 1) ∧ Nat.Prime (4 * q + 1) := by
    intro w hw
    dsimp only [wOk] at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, hj] at hw
    exact ⟨w.1, w.2, prime_of_isPrimeSmallB hw.1.1.1.1, prime_of_isPrimeSmallB hw.1.1.1.2,
      hw.2, prime_of_isPrimeSmallB hw.1.1.2, prime_of_isPrimeSmallB hw.1.2⟩
  by_cases hc0 : j < 15
  · exact goal_of _ (eval_chunk 0 15 tbl0 j (by omega) hc0 chk0)
  ·
    by_cases hc1 : j < 30
    · exact goal_of _ (eval_chunk 15 15 tbl1 j (by omega) hc1 chk1)
    ·
      by_cases hc2 : j < 45
      · exact goal_of _ (eval_chunk 30 15 tbl2 j (by omega) hc2 chk2)
      ·
        by_cases hc3 : j < 60
        · exact goal_of _ (eval_chunk 45 15 tbl3 j (by omega) hc3 chk3)
        ·
          by_cases hc4 : j < 75
          · exact goal_of _ (eval_chunk 60 15 tbl4 j (by omega) hc4 chk4)
          ·
            by_cases hc5 : j < 90
            · exact goal_of _ (eval_chunk 75 15 tbl5 j (by omega) hc5 chk5)
            ·
              by_cases hc6 : j < 105
              · exact goal_of _ (eval_chunk 90 15 tbl6 j (by omega) hc6 chk6)
              ·
                by_cases hc7 : j < 120
                · exact goal_of _ (eval_chunk 105 15 tbl7 j (by omega) hc7 chk7)
                ·
                  by_cases hc8 : j < 135
                  · exact goal_of _ (eval_chunk 120 15 tbl8 j (by omega) hc8 chk8)
                  ·
                    exact goal_of _ (eval_chunk 135 15 tbl9 j (by omega) (by omega) chk9)
