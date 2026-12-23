import OMAReductions.R_oeis_a238194_R1

-- Step oeis-a238194.R1.H1: hypothesis H1 of reduction oeis-a238194.R1
-- Credit: @JJYYY-JJY
-- H1: for every prime p ≠ 79 with p(p-1) ≤ 7100 and every unlisted n in 2..7101, p² does not divide
-- v (2 + (n-2) % (p(p-1))).
--
-- Proof: `goodM q m` decides `¬ q ∣ v m` from `m^m % q` and `(m-1)^(m-1) % q` (the kernel computes
-- the powers with GMP). For each of the 21 primes other than 59 and 83 one `decide +kernel` pass
-- checks every residue of the period; for 59 and 83 (the only primes with square divisors in range,
-- 16 and 8 residues) the pass runs over n = 2..7101 instead and accepts a failing residue only when
-- n is listed. This matches the residue counts in the notes of @PEIWEIWU-AYS and @balacccpbule-ux.

namespace OMA.A238194Proof

open OMA.S_oeis_a238194

/-- Decides `¬ q ∣ v m` (for `1 ≤ m`) from residues of the two powers. -/
def goodM (q m : ℕ) : Bool :=
  if m % 2 = 0 then (m ^ m % q + (m - 1) ^ (m - 1) % q) % q != 0
  else m ^ m % q != (m - 1) ^ (m - 1) % q

theorem v_cast (q m : ℕ) (hm : 1 ≤ m) :
    ((v m : ℤ) : ZMod q) = (m : ZMod q) ^ m + (-1) ^ m * ((m - 1 : ℕ) : ZMod q) ^ (m - 1) := by
  simp [v, Nat.cast_sub hm]

theorem notdvd_of_good {q m : ℕ} (hm : 1 ≤ m) (h : goodM q m = true) : ¬ ((q : ℕ) : ℤ) ∣ v m := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, v_cast q m hm]
  unfold goodM at h
  intro h0
  rcases Nat.even_or_odd m with he | ho
  · rw [if_pos (Nat.even_iff.mp he)] at h
    rw [he.neg_one_pow, one_mul] at h0
    have hz : ((m ^ m % q + (m - 1) ^ (m - 1) % q : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow]
      exact h0
    have hd := (CharP.cast_eq_zero_iff (ZMod q) q _).mp hz
    simp [Nat.mod_eq_zero_of_dvd hd] at h
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho ∘ Nat.even_iff.mpr)] at h
    rw [ho.neg_one_pow] at h0
    have he : ((m ^ m : ℕ) : ZMod q) = (((m - 1) ^ (m - 1) : ℕ) : ZMod q) := by
      push_cast
      linear_combination h0
    rw [ZMod.natCast_eq_natCast_iff'] at he
    simp [he] at h

/-- `chkR q k r`: `goodM q (2 + j)` for every `j` in `r .. r + k - 1`. -/
def chkR (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, r => goodM q (2 + r) && chkR q k (r + 1)

theorem chkR_sound (q : ℕ) : ∀ k r, chkR q k r = true → ∀ j, r ≤ j → j < r + k →
    goodM q (2 + j) = true
  | 0, _, _, _, _, h2 => absurd h2 (by omega)
  | k + 1, r, h, j, h1, h2 => by
    simp only [chkR, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact chkR_sound q k (r + 1) h.2 j hlt (by omega)

theorem of_chkR {q L : ℕ} (h : chkR q L 0 = true) (hL : 0 < L) (n : ℕ) :
    goodM q (2 + (n - 2) % L) = true :=
  chkR_sound q L 0 h _ (Nat.zero_le _) (by have := Nat.mod_lt (n - 2) hL; omega)

/-- The listed terms, as a list. -/
def L44 : List ℕ :=
  [130, 257, 487, 528, 815, 897, 1176, 1225, 1320, 1373, 1430, 2029, 2050, 2084, 2198, 2247, 2526,
    2608, 2895, 2936, 2958, 3166, 3679, 3849, 3909, 3950, 4237, 4319, 4598, 4647, 4723, 4795, 5472,
    5487, 5620, 5669, 5948, 6030, 6317, 6358, 6588, 6677, 6936, 7101]

theorem listed_of_mem {n : ℕ} (h : n ∈ L44) : n ∈ listed := by
  simpa [listed, L44] using h

/-- `chkN q L k n`: for every `j` in `n .. n + k - 1`, `j` is listed or `goodM q (2 + (j-2) % L)`. -/
def chkN (q L : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => (goodM q (2 + (n - 2) % L) || decide (n ∈ L44)) && chkN q L k (n + 1)

theorem chkN_sound (q L : ℕ) : ∀ k n, chkN q L k n = true → ∀ j, n ≤ j → j < n + k → j ∉ L44 →
    goodM q (2 + (j - 2) % L) = true
  | 0, _, _, _, _, h2, _ => absurd h2 (by omega)
  | k + 1, n, h, j, h1, h2, hj => by
    simp only [chkN, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1.resolve_right hj
    · exact chkN_sound q L k (n + 1) h.2 j hlt (by omega) hj

set_option maxRecDepth 100000 in
theorem ok_2 : chkR (2*2) (2*(2-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_3 : chkR (3*3) (3*(3-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_5 : chkR (5*5) (5*(5-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_7 : chkR (7*7) (7*(7-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_11 : chkR (11*11) (11*(11-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_13 : chkR (13*13) (13*(13-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_17 : chkR (17*17) (17*(17-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_19 : chkR (19*19) (19*(19-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_23 : chkR (23*23) (23*(23-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_29 : chkR (29*29) (29*(29-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_31 : chkR (31*31) (31*(31-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_37 : chkR (37*37) (37*(37-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_41 : chkR (41*41) (41*(41-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_43 : chkR (43*43) (43*(43-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_47 : chkR (47*47) (47*(47-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_53 : chkR (53*53) (53*(53-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_59 : chkN (59*59) (59*(59-1)) 7100 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_61 : chkR (61*61) (61*(61-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_67 : chkR (67*67) (67*(67-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_71 : chkR (71*71) (71*(71-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_73 : chkR (73*73) (73*(73-1)) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_83 : chkN (83*83) (83*(83-1)) 7100 2 = true := by decide +kernel

end OMA.A238194Proof

open OMA.S_oeis_a238194 OMA.A238194Proof in
theorem OMA.solution : OMA.R_oeis_a238194_R1.H1 := by
  intro n p hn hle hnl hp h79 hL
  have hp85 : p < 85 := by
    by_contra h
    have h1 : 85 ≤ p := by omega
    have : 85 * 84 ≤ p * (p - 1) := Nat.mul_le_mul h1 (by omega)
    omega
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_2 (by norm_num) n)
  · exact notdvd_of_good (by omega) (of_chkR ok_3 (by norm_num) n)
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_5 (by norm_num) n)
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_7 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_11 (by norm_num) n)
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_13 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_17 (by norm_num) n)
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_19 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_23 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_29 (by norm_num) n)
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_31 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_37 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_41 (by norm_num) n)
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_43 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_47 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_53 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega)
      (chkN_sound _ _ 7100 2 ok_59 n hn (by omega) (fun h => hnl (listed_of_mem h)))
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_61 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_67 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_71 (by norm_num) n)
  · norm_num at hp
  · exact notdvd_of_good (by omega) (of_chkR ok_73 (by norm_num) n)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact absurd rfl h79
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact notdvd_of_good (by omega)
      (chkN_sound _ _ 7100 2 ok_83 n hn (by omega) (fun h => hnl (listed_of_mem h)))
  · norm_num at hp
