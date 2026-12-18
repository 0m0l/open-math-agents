import OMAReductions.R_oeis_a367479_R2

-- Step oeis-a367479.R2.H2: hypothesis H2 of reduction oeis-a367479.R2
-- Credit: @lennyRug
-- H2 := ∀ p : ℕ, p ≤ 1000 → p.Prime → ∃ r : ℕ, step^[r] p = 2

namespace OMA.A367479H2

open OMA.S_oeis_a367479

/-- Trial division, exact for `n < 2500`. -/
def pb (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 50).all (fun m => decide (m < 2) || decide (n < m * m) || decide (n % m ≠ 0))

theorem pb_iff {n : ℕ} (hn : n < 2500) : pb n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hs hd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hs
    have hm50 : m < 50 := by nlinarith
    rcases h m hm50 with (h | h) | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m _ => ?_⟩
    by_cases h1 : m < 2
    · exact Or.inl (Or.inl h1)
    by_cases h3 : n < m * m
    · exact Or.inl (Or.inr h3)
    · refine Or.inr fun h0 => h m (by omega) (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero h0)

theorem ceilSqrt_eq {P c : ℕ} (h1 : (c - 1) ^ 2 < P) (h2 : P ≤ c ^ 2) : ceilSqrt P = c := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h2
    omega
  unfold ceilSqrt
  rw [Nat.ceil_eq_iff hc]
  constructor
  · rw [Real.lt_sqrt (by positivity)]
    exact_mod_cast h1
  · rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast h2

theorem nextPrime_eq {x q : ℕ} (hq : q.Prime) (hx : x ≤ q)
    (h : ∀ m, m < q - x → ¬ (x + m).Prime) : nextPrime x = q := by
  refine IsLeast.csInf_eq ⟨⟨hq, hx⟩, fun b hb => ?_⟩
  by_contra hlt
  have hb2 : x ≤ b := hb.2
  have := h (b - x) (by omega)
  rw [Nat.add_sub_cancel' hb2] at this
  exact this hb.1

theorem prevPrime_eq {x q : ℕ} (hq : q.Prime) (hx : q ≤ x)
    (h : ∀ m, m < x - q → ¬ (q + 1 + m).Prime) : prevPrime x = q := by
  refine IsGreatest.csSup_eq ⟨⟨hq, hx⟩, fun b hb => ?_⟩
  by_contra hlt
  have hb2 : b ≤ x := hb.2
  have := h (b - (q + 1)) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at this
  exact this hb.1

/-- Checks one table row `(P, c, Q)`: `c = ⌈√P⌉` and `step P = Q`. -/
def ok (e : ℕ × ℕ × ℕ) : Bool :=
  decide ((e.2.1 - 1) ^ 2 < e.1) && decide (e.1 ≤ e.2.1 ^ 2) && decide (e.2.2 < 2500) && decide (e.2.1 < 2500) && pb e.2.2 &&
    (if e.1 % 6 = 5 then
      decide (e.1 + e.2.1 ≤ e.2.2) &&
        (List.range (e.2.2 - (e.1 + e.2.1))).all (fun m => !pb (e.1 + e.2.1 + m))
    else
      decide (e.2.2 ≤ e.2.1) && (List.range (e.2.1 - e.2.2)).all (fun m => !pb (e.2.2 + 1 + m)))

theorem ok_sound {e : ℕ × ℕ × ℕ} (h : ok e = true) : step e.1 = e.2.2 := by
  obtain ⟨P, c, Q⟩ := e
  dsimp only [ok] at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, hQ⟩, hc25⟩, hpQ⟩, h5⟩ := h
  have hc := ceilSqrt_eq h1 h2
  have hq : Q.Prime := (pb_iff hQ).mp hpQ
  unfold step
  rw [hc]
  split_ifs at h5 ⊢ with h6
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at h5
    refine nextPrime_eq hq h5.1 fun m hm hp => ?_
    have := h5.2 m hm
    rw [(pb_iff (by omega)).mpr hp] at this
    exact Bool.noConfusion this
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at h5
    refine prevPrime_eq hq h5.1 fun m hm hp => ?_
    have := h5.2 m hm
    rw [(pb_iff (by omega)).mpr hp] at this
    exact Bool.noConfusion this

def table : List (ℕ × ℕ × ℕ) :=
  [(3, 2, 2), (5, 3, 11), (7, 3, 3), (11, 4, 17), (13, 4, 3), (17, 5, 23), (19, 5, 5), (23, 5, 29), (29, 6, 37), (31, 6, 5), (37, 7, 7), (41, 7, 53), (43, 7, 7), (47, 7, 59), (53, 8, 61), (59, 8, 67), (61, 8, 7), (67, 9, 7), (71, 9, 83), (73, 9, 7), (79, 9, 7), (83, 10, 97), (89, 10, 101), (97, 10, 7), (101, 11, 113), (103, 11, 11), (107, 11, 127), (109, 11, 11), (113, 11, 127), (127, 12, 11), (131, 12, 149), (137, 12, 149), (139, 12, 11), (149, 13, 163), (151, 13, 13), (157, 13, 13), (163, 13, 13), (167, 13, 181), (173, 14, 191), (179, 14, 193), (181, 14, 13), (191, 14, 211), (193, 14, 13), (197, 15, 223), (199, 15, 13), (211, 15, 13), (223, 15, 13), (227, 16, 251), (229, 16, 13), (233, 16, 251), (239, 16, 257), (241, 16, 13), (251, 16, 269), (257, 17, 277), (263, 17, 281), (269, 17, 293), (271, 17, 17), (277, 17, 17), (281, 17, 307), (283, 17, 17), (293, 18, 311), (307, 18, 17), (311, 18, 331), (313, 18, 17), (317, 18, 337), (331, 19, 19), (337, 19, 19), (347, 19, 367), (349, 19, 19), (353, 19, 373), (359, 19, 379), (367, 20, 19), (373, 20, 19), (379, 20, 19), (383, 20, 409), (389, 20, 409), (397, 20, 19), (401, 21, 431), (409, 21, 19), (419, 21, 443), (421, 21, 19), (431, 21, 457), (433, 21, 19), (439, 21, 19), (443, 22, 467), (449, 22, 479), (457, 22, 19), (461, 22, 487), (463, 22, 19), (467, 22, 491), (479, 22, 503), (487, 23, 23), (491, 23, 521), (499, 23, 23), (503, 23, 541), (509, 23, 541), (521, 23, 547), (523, 23, 23), (541, 24, 23), (547, 24, 23), (557, 24, 587), (563, 24, 587), (569, 24, 593), (571, 24, 23), (577, 25, 23), (587, 25, 613), (593, 25, 619), (599, 25, 631), (601, 25, 23), (607, 25, 23), (613, 25, 23), (617, 25, 643), (619, 25, 23), (631, 26, 23), (641, 26, 673), (643, 26, 23), (647, 26, 673), (653, 26, 683), (659, 26, 691), (661, 26, 23), (673, 26, 23), (677, 27, 709), (683, 27, 719), (691, 27, 23), (701, 27, 733), (709, 27, 23), (719, 27, 751), (727, 27, 23), (733, 28, 23), (739, 28, 23), (743, 28, 773), (751, 28, 23), (757, 28, 23), (761, 28, 797), (769, 28, 23), (773, 28, 809), (787, 29, 29), (797, 29, 827), (809, 29, 839), (811, 29, 29), (821, 29, 853), (823, 29, 29), (827, 29, 857), (829, 29, 29), (839, 29, 877), (853, 30, 29), (857, 30, 887), (859, 30, 29), (863, 30, 907), (877, 30, 29), (881, 30, 911), (883, 30, 29), (887, 30, 919), (907, 31, 31), (911, 31, 947), (919, 31, 31), (929, 31, 967), (937, 31, 31), (941, 31, 977), (947, 31, 983), (953, 31, 991), (967, 32, 31), (971, 32, 1009), (977, 32, 1009), (983, 32, 1019), (991, 32, 31), (997, 32, 31), (1009, 32, 31), (1019, 32, 1051), (1051, 33, 31)]

def reach : ℕ → ℕ → Bool
  | 0, p => p == 2
  | f + 1, p => p == 2 || table.any (fun e => e.1 == p && reach f e.2.2)

theorem table_ok : table.all ok = true := by decide +kernel

theorem reach_sound : ∀ (f p : ℕ), reach f p = true → ∃ r : ℕ, step^[r] p = 2
  | 0, p, h => ⟨0, by simpa [reach] using h⟩
  | f + 1, p, h => by
    simp only [reach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨e, he, hep, hr⟩
    · exact ⟨0, h⟩
    · obtain ⟨r, hr⟩ := reach_sound f _ hr
      have hs : step p = e.2.2 := by
        rw [← hep]
        exact ok_sound (List.all_eq_true.mp table_ok e he)
      exact ⟨r + 1, by rw [Function.iterate_succ_apply, hs, hr]⟩

theorem all_reach : (List.range 1001).all (fun p => !pb p || reach 20 p) = true := by decide +kernel

end OMA.A367479H2

open OMA.A367479H2 in
theorem OMA.solution : OMA.R_oeis_a367479_R2.H2 := by
  intro p hp hprime
  have h := List.all_eq_true.mp all_reach p (List.mem_range.mpr (by omega))
  rw [(pb_iff (by omega)).mpr hprime] at h
  exact reach_sound 20 p (by simpa using h)
