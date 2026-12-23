import OMAReductions.R_oeis_a229607_R1

open OMA.S_oeis_a229607

private theorem stepMono : Monotone step := fun _ _ h ↦
  Nat.findGreatest_mono_right Nat.Prime (by omega)

-- At these indices the rows starting at 2, 11 and 17 have all passed 29.
private def cutoff (s : ℕ) : ℕ := if s = 2 then 6 else if s = 11 then 2 else 1

private def missing (ss : List ℕ) (p : ℕ) : Bool :=
  ss.all fun s ↦ (List.range (cutoff s)).all fun k ↦ decide (p ≠ step^[k] s)

private theorem nextStart (ss : List ℕ) (q : ℕ) (hq : q.Prime)
    (miss : missing ss q = true)
    (passed : ∀ s ∈ ss, s ≤ step s ∧ q < step^[cutoff s] s)
    (least : ∀ p : Fin q, ¬ (p.val.Prime ∧ missing ss p.val = true)) :
    sInf {p : ℕ | p.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, p ≠ step^[k] s} = q := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨hq, ?_⟩
    intro s hs k
    by_cases hk : k < cutoff s
    · exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp miss s hs) k
        (List.mem_range.mpr hk))
    · obtain ⟨hinc, hgt⟩ := passed s hs
      exact (hgt.trans_le (stepMono.monotone_iterate_of_le_map hinc (by omega))).ne
  · intro p hp
    by_contra! hlt
    apply least ⟨p, hlt⟩
    exact ⟨hp.1, List.all_eq_true.mpr fun s hs ↦ List.all_eq_true.mpr fun k _ ↦
      decide_eq_true (hp.2 s hs k)⟩

private theorem startsOne : starts 1 = [2] := by
  rw [starts, starts, nextStart [] 2 (by decide) (by decide) (by decide) (by decide)]
  rfl

private theorem startsTwo : starts 2 = [2, 11] := by
  rw [starts, startsOne, nextStart [2] 11 (by decide) (by decide) (by decide) (by decide)]
  rfl

private theorem startsThree : starts 3 = [2, 11, 17] := by
  rw [starts, startsTwo, nextStart [2, 11] 17 (by decide) (by decide) (by decide) (by decide)]
  rfl

private theorem startsFour : starts 4 = [2, 11, 17, 29] := by
  rw [starts, startsThree, nextStart [2, 11, 17] 29 (by decide) (by decide) (by decide) (by decide)]
  rfl

-- Trial divisors for the composite integers in the gaps used below.
private def divisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   103, 107, 109, 113, 127, 137, 151, 167, 173, 179, 181, 191, 223, 229, 241, 251, 263, 307, 313,
   331, 359, 367, 401, 499, 569, 571, 769, 907, 1013, 1021, 1061, 1093, 1109, 1171, 1307, 1319,
   1409, 1489, 1571, 1627, 1933, 1999, 2887, 4049, 4273, 5987, 7537, 12109, 13831]

private def composite (n : ℕ) : Bool :=
  divisors.any fun d ↦ decide (2 ≤ d ∧ d < n ∧ n % d = 0)

private theorem composite_sound {n : ℕ} (h : composite n = true) : ¬ n.Prime := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  obtain ⟨hlo, hhi, hmod⟩ := of_decide_eq_true hd
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) hlo hhi

-- Checking the open gap above q suffices to certify an upper bound on step p.
private def gap (p q : ℕ) : Bool :=
  (List.range (2 * p - 1 - q)).all fun j ↦ composite (q + 1 + j)

private theorem gap_sound {p q : ℕ} (h : gap p q = true) : step p ≤ q := by
  by_contra! hlt
  have hu : step p ≤ 2 * p - 1 := Nat.findGreatest_le _
  have hp : (step p).Prime := Nat.findGreatest_of_ne_zero
    (P := Nat.Prime) (n := 2 * p - 1) rfl (by omega)
  have hm : step p - q - 1 ∈ List.range (2 * p - 1 - q) := List.mem_range.mpr (by omega)
  have hc : composite (q + 1 + (step p - q - 1)) = true := List.all_eq_true.mp h _ hm
  rw [show q + 1 + (step p - q - 1) = step p by omega] at hc
  exact composite_sound hc hp

private def pathOK (p b : ℕ) : List ℕ → Bool
  | [] => decide (p ≤ b)
  | q :: qs => gap p q && pathOK q b qs

private theorem path_bound {p b : ℕ} (qs : List ℕ) (h : pathOK p b qs = true) :
    step^[qs.length] p ≤ b := by
  induction qs generalizing p with
  | nil => exact of_decide_eq_true h
  | cons q qs ih =>
    obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ((stepMono.iterate _) (gap_sound hg)).trans (ih ht)

private def row0 : List ℕ :=
  [3, 5, 7, 13, 23, 43, 83, 163, 317, 631, 1259, 2503, 5003, 9973, 19937, 39869, 79699, 159389,
   318751, 637499, 1274989, 2549951, 5099893, 10199767]

private theorem bound0 : step^[24] 2 ≤ 10199767 :=
  path_bound row0 (by decide)

private def row1 : List ℕ :=
  [19, 37, 73, 139, 277, 547, 1093, 2179, 4357, 8713, 17419, 34819, 69623, 139241, 278479, 556957,
   1113899, 2227789, 4455569, 8911103, 17822183, 35644363, 71288717, 142577423, 285154817]

private theorem bound1 : step^[25] 11 ≤ 285154817 :=
  path_bound row1 (by decide)

private def row2 : List ℕ :=
  [31, 61, 113, 223, 443, 883, 1759, 3517, 7027, 14051, 28099, 56197, 112363, 224717, 449419,
   898823, 1797641, 3595271, 7190537, 14381041, 28762081, 57524111, 115048217, 230096423]

private theorem bound2 : step^[24] 17 ≤ 230096423 :=
  path_bound row2 (by decide)

private def row3 : List ℕ :=
  [53, 103, 199, 397, 787, 1571, 3137, 6271, 12541, 25073, 50131, 100237, 200467, 400931, 801859,
   1603711, 3207397, 6414787, 12829573, 25659107, 51318209, 102636403, 205272803, 410545549]

private theorem bound3 : step^[24] 29 ≤ 410545549 :=
  path_bound row3 (by decide)

private theorem ratio_bound {r k b : ℕ} (hk : k ≤ 36) (h : T r k ≤ b) :
    (T r 36 : ℝ) / 2 ^ 37 ≤ (b : ℝ) / 2 ^ (k + 1) :=
  (OMA.R_oeis_a229607_R1.ratio_antitone r hk).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

theorem OMA.solution : OMA.R_oeis_a229607_R1.H2 := by
  intro i
  fin_cases i
  · have hs : start 0 = 2 := by
      change (starts 1).getD 0 0 = _
      rw [startsOne]
      rfl
    have h : T 0 24 ≤ 10199767 := by simpa only [T, hs] using bound0
    exact (ratio_bound (by decide) h).trans_lt (by norm_num)
  · have hs : start 1 = 11 := by
      change (starts 2).getD 1 0 = _
      rw [startsTwo]
      rfl
    have h : T 1 25 ≤ 285154817 := by simpa only [T, hs] using bound1
    exact (ratio_bound (by decide) h).trans_lt (by norm_num)
  · have hs : start 2 = 17 := by
      change (starts 3).getD 2 0 = _
      rw [startsThree]
      rfl
    have h : T 2 24 ≤ 230096423 := by simpa only [T, hs] using bound2
    exact (ratio_bound (by decide) h).trans_lt (by norm_num)
  · have hs : start 3 = 29 := by
      change (starts 4).getD 3 0 = _
      rw [startsFour]
      rfl
    have h : T 3 24 ≤ 410545549 := by simpa only [T, hs] using bound3
    exact (ratio_bound (by decide) h).trans_lt (by norm_num)
