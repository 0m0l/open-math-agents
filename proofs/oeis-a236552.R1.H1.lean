import OMAReductions.R_oeis_a236552_R1

-- Step oeis-a236552.R1.H1: hypothesis H1 of reduction oeis-a236552.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 3 < n → n ≤ 3000 → ∃ k : ℕ, 0 < k ∧ k < n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (6 * k + 5).Prime ∧ (Nat.nth Nat.Prime (n - k - 1) + 6).Prime
-- Method: prove trial division `isPr` sound and complete, certify 77 indices `k` with
-- `6k - 1, 6k + 1, 6k + 5` prime, pin 150 pairs `(i, P)` with `P = Nat.nth Nat.Prime i` and
-- `P + 6` prime via an incremental prime-count chain (`Nat.nth_count`) up to 9043, and verify via
-- bitmask shifts that every `n` in `[4, 3000]` equals `k + i + 1` for some certified `k` and `i`.
-- The `def x : PLift (P) := ⟨by decide +kernel⟩` chunking of kernel checks is @Genbox's trick
-- (proofs/OeisA111291.colton_conjecture.R1.H1.lean).

namespace OMA.A236552H1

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

/-- `cntFrom lo len` counts the `j` with `lo ≤ j < lo + len` and `isPr j = true`. -/
def cntFrom : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, len + 1 => (if isPr lo then 1 else 0) + cntFrom (lo + 1) len

theorem count_add (lo len : ℕ) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + cntFrom lo len := by
  induction len generalizing lo with
  | zero => simp [cntFrom]
  | succ len ih =>
    rw [show lo + (len + 1) = (lo + 1) + len by omega, ih (lo + 1), Nat.count_succ, cntFrom]
    by_cases h : lo.Prime <;> simp [h, isPr_iff, Nat.add_assoc]

/-- Verifies a sorted chain of `(i, P)` pairs from `(curP, curC)` to `(endP, endC)`, checking
`Nat.count Nat.Prime P = i`, `P.Prime`, and `(P + 6).Prime` at every entry. -/
def checkChain : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | curP, curC, endP, endC, [] => curP == endP && curC == endC
  | curP, curC, endP, endC, (i, P) :: rest =>
    curP ≤ P && curC + cntFrom curP (P - curP) == i &&
    isPr P && isPr (P + 6) && checkChain P i endP endC rest

theorem checkChain_sound : ∀ cs curP curC endP endC,
    Nat.count Nat.Prime curP = curC →
    checkChain curP curC endP endC cs = true →
    Nat.count Nat.Prime endP = endC ∧
      ∀ p ∈ cs, Nat.nth Nat.Prime p.1 = p.2 ∧ (p.2 + 6).Prime
  | [], curP, curC, endP, endC, hcur, h => by
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1 ▸ h.2 ▸ hcur, fun _ hp => by cases hp⟩
  | (i, P) :: rest, curP, curC, endP, endC, hcur, h => by
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hle, hci⟩, hP⟩, hP6⟩, hrest⟩ := h
    have hcountP : Nat.count Nat.Prime P = i := by
      have h1 := count_add curP (P - curP)
      rw [show curP + (P - curP) = P by omega, hcur, hci] at h1
      exact h1
    have ⟨hend, hmem⟩ := checkChain_sound rest P i endP endC hcountP hrest
    refine ⟨hend, ?_⟩
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hpr
    · exact ⟨hcountP ▸ Nat.nth_count (isPr_sound hP), isPr_sound hP6⟩
    · exact hmem p hpr

/-- Checks `0 < k` and primality of `6k - 1`, `6k + 1`, `6k + 5`. -/
def kOK (k : ℕ) : Bool :=
  0 < k && isPr (6 * k - 1) && isPr (6 * k + 1) && isPr (6 * k + 5)

theorem kOK_sound {k : ℕ} (h : kOK k = true) :
    0 < k ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (6 * k + 5).Prime := by
  simp only [kOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, isPr_sound h.1.1.2, isPr_sound h.1.2, isPr_sound h.2⟩

/-- Encodes a list of natural numbers as a bitmask. -/
def toMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| toMask xs

theorem testBit_toMask (xs : List ℕ) (m : ℕ) : (toMask xs).testBit m = true → m ∈ xs := by
  induction xs with
  | nil => simp [toMask]
  | cons x xs ih =>
    intro h
    rw [toMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
      exact List.mem_cons.2 (Or.inl (by omega))
    · exact List.mem_cons.2 (Or.inr (ih h2))

/-- Bitwise union of `sm <<< (i + 1)` over all `(i, P)` in `ts`. -/
def coverMask (sm : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest => (sm <<< (p.1 + 1)) ||| coverMask sm rest

theorem testBit_coverMask (sm : ℕ) (ts : List (ℕ × ℕ)) (n : ℕ) :
    (coverMask sm ts).testBit n = true →
    ∃ p ∈ ts, p.1 + 1 ≤ n ∧ sm.testBit (n - (p.1 + 1)) = true := by
  induction ts with
  | nil => simp [coverMask]
  | cons p rest ih =>
    intro h
    rw [coverMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨p, List.mem_cons.2 (Or.inl rfl), h1⟩
    · obtain ⟨q, hq, hle, hb⟩ := ih h2
      exact ⟨q, List.mem_cons.2 (Or.inr hq), hle, hb⟩

/-- Checks that every bit `n` with `4 ≤ n ≤ 3000` is set in `coverMask sm ts`. -/
def allCovered (sm : ℕ) (ts : List (ℕ × ℕ)) : Bool :=
  let ones := (1 <<< 2997) - 1
  ((coverMask sm ts >>> 4) &&& ones) == ones

theorem allCovered_sound {sm : ℕ} {ts : List (ℕ × ℕ)} (h : allCovered sm ts = true)
    {n : ℕ} (h3 : 3 < n) (hn : n ≤ 3000) :
    (coverMask sm ts).testBit n = true := by
  simp only [allCovered, beq_iff_eq] at h
  have hlt : n - 4 < 2997 := by omega
  have hones : ((1 <<< 2997) - 1 : ℕ).testBit (n - 4) = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  have hb := congrArg (fun x => x.testBit (n - 4)) h
  rw [Nat.testBit_and, Nat.testBit_shiftRight, hones, Bool.and_true] at hb
  simpa [show 4 + (n - 4) = n by omega] using hb

/-- All 77 values of `k < 3000` for which `6k - 1`, `6k + 1`, `6k + 5` are all prime. -/
def ks : List ℕ := [
  1, 2, 3, 7, 17, 18, 32, 38, 52, 58, 77, 107, 137, 143, 147,
  182, 213, 217, 238, 247, 248, 268, 312, 333, 347, 373, 378, 443, 448, 542,
  577, 588, 612, 653, 667, 688, 753, 773, 798, 822, 828, 872, 913, 917, 942,
  1033, 1138, 1313, 1348, 1372, 1382, 1423, 1477, 1572, 1577, 1722, 1738, 1743, 1862, 1963,
  2018, 2153, 2167, 2282, 2293, 2313, 2317, 2347, 2387, 2438, 2607, 2622, 2677, 2678, 2698,
  2838, 2898]

/-- Chunk 0 of certified `(i, P)` pairs (`P ≤ 2281`). -/
def t0 : List (ℕ × ℕ) := [
  (2, 5), (3, 7), (4, 11), (5, 13), (8, 23), (10, 31), (12, 41), (14, 47),
  (15, 53), (17, 61), (24, 97), (25, 101), (31, 131), (38, 167), (42, 191), (47, 223),
  (48, 227), (53, 251), (55, 263), (57, 271), (63, 311), (66, 331), (68, 347), (70, 353),
  (72, 367), (75, 383), (83, 433), (85, 443), (95, 503), (99, 541), (101, 557), (102, 563),
  (104, 571), (110, 607), (111, 613), (122, 677), (132, 751), (141, 821), (142, 823), (147, 857),
  (151, 881), (160, 947), (164, 977), (183, 1097), (184, 1103), (193, 1181), (194, 1187), (201, 1231),
  (207, 1283), (210, 1297), (211, 1301), (217, 1361), (218, 1367), (226, 1433), (228, 1447), (230, 1453),
  (237, 1493), (254, 1613), (270, 1741), (271, 1747), (274, 1777), (286, 1873), (291, 1907), (300, 1993),
  (304, 2011), (310, 2063), (313, 2083), (321, 2137), (328, 2207), (335, 2267), (338, 2281)]

/-- Chunk 1 of certified `(i, P)` pairs (`2333 ≤ P ≤ 4597`). -/
def t1 : List (ℕ × ℕ) := [
  (344, 2333), (348, 2351), (350, 2371), (357, 2411), (364, 2467), (373, 2551), (386, 2671), (388, 2683),
  (393, 2707), (405, 2791), (406, 2797), (419, 2903), (440, 3083), (463, 3301), (464, 3307), (465, 3313),
  (489, 3511), (505, 3617), (511, 3671), (514, 3691), (520, 3733), (522, 3761), (532, 3847), (543, 3923),
  (558, 4051), (560, 4073), (563, 4093), (566, 4127), (568, 4133), (575, 4211), (582, 4253), (604, 4451),
  (605, 4457), (611, 4513), (612, 4517), (621, 4597)]

/-- Chunk 2 of certified `(i, P)` pairs (`4637 ≤ P ≤ 6673`). -/
def t2 : List (ℕ × ℕ) := [
  (624, 4637), (628, 4651), (629, 4657), (631, 4673), (636, 4723), (641, 4783), (644, 4793), (654, 4903),
  (657, 4931), (663, 4967), (681, 5101), (694, 5231), (702, 5303), (712, 5407), (716, 5431), (740, 5641),
  (766, 5843), (770, 5861), (791, 6073), (822, 6323), (844, 6547), (859, 6673)]

/-- Chunk 3 of certified `(i, P)` pairs (`6827 ≤ P ≤ 9043`). -/
def t3 : List (ℕ × ℕ) := [
  (877, 6827), (895, 6971), (911, 7121), (926, 7247), (946, 7481), (973, 7681), (992, 7867), (1019, 8111),
  (1033, 8237), (1035, 8263), (1046, 8363), (1061, 8521), (1063, 8537), (1077, 8663), (1085, 8713), (1090, 8747),
  (1099, 8831), (1103, 8861), (1113, 8963), (1118, 9007), (1123, 9043)]

/-- Combined list of all 150 certified `(i, P)` pairs. -/
def tAll : List (ℕ × ℕ) := t0 ++ t1 ++ t2 ++ t3

private def allKs : PLift (ks.all kOK = true) := ⟨by decide +kernel⟩
private def c0 : PLift (checkChain 0 0 2281 338 t0 = true) := ⟨by decide +kernel⟩
private def c1 : PLift (checkChain 2281 338 4597 621 t1 = true) := ⟨by decide +kernel⟩
private def c2 : PLift (checkChain 4597 621 6673 859 t2 = true) := ⟨by decide +kernel⟩
private def c3 : PLift (checkChain 6673 859 9043 1123 t3 = true) := ⟨by decide +kernel⟩
private def covered : PLift (allCovered (toMask ks) tAll = true) := ⟨by decide +kernel⟩

theorem tAll_sound : ∀ p ∈ tAll, Nat.nth Nat.Prime p.1 = p.2 ∧ (p.2 + 6).Prime := by
  have h0 := checkChain_sound t0 0 0 2281 338 (by simp) c0.down
  have h1 := checkChain_sound t1 2281 338 4597 621 h0.1 c1.down
  have h2 := checkChain_sound t2 4597 621 6673 859 h1.1 c2.down
  have h3 := checkChain_sound t3 6673 859 9043 1123 h2.1 c3.down
  intro p hp
  simp only [tAll, List.mem_append] at hp
  rcases hp with ((hp | hp) | hp) | hp
  · exact h0.2 p hp
  · exact h1.2 p hp
  · exact h2.2 p hp
  · exact h3.2 p hp

theorem main : OMA.R_oeis_a236552_R1.H1 := by
  intro n h3 hn
  have hcov := allCovered_sound covered.down h3 hn
  obtain ⟨⟨i, P⟩, hmem, hle, hbit⟩ := testBit_coverMask _ _ _ hcov
  have hkmem := testBit_toMask _ _ hbit
  have ⟨hk0, hp1, hp2, hp3⟩ := kOK_sound (List.all_eq_true.1 allKs.down _ hkmem)
  have ⟨hnth, hp6⟩ := tAll_sound (i, P) hmem
  refine ⟨n - (i + 1), hk0, by omega, hp1, hp2, hp3, ?_⟩
  rw [show n - (n - (i + 1)) - 1 = i by omega, hnth]
  exact hp6

end OMA.A236552H1

theorem OMA.solution : OMA.R_oeis_a236552_R1.H1 := by
  exact OMA.A236552H1.main
