import OMAReductions.R_oeis_a231557_R1_H2_R1_H2_R1

-- Lucas checker adapted from @vavo, proofs/oeis-a224030.R1.H2.R1.H2.R1.H1.lean.
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let x := mpow n a k (e/2)
    (if e%2 = 0 then x*x else x*x*a) % n

private lemma mpow_eq (n a k e : ℕ) (h : e < 2^k) :
    (mpow n a k e : ZMod n) = (a : ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at h
    rw [show e = 0 by omega, mpow, pow_zero, Nat.cast_one]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [mpow, ZMod.natCast_mod]
    split <;> simp only [Nat.cast_mul, ih _ (by omega : e/2 < 2^k), ← pow_add]
    · congr 1; omega
    · rw [← pow_succ]; congr 1; omega

private def small (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 16384) &&
    (List.range 126).all fun i => decide (i+2 < n → ¬ i+2 ∣ n)

private lemma small_ok (n : ℕ) (h : small n = true) : n.Prime := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1.1, fun d hd hs => ?_⟩
  have hlt := Nat.sqrt_lt_self h.1.1
  have hmax : Nat.sqrt n < 128 := Nat.sqrt_lt.mpr (by omega)
  simpa only [Nat.sub_add_cancel hd] using h.2 (d - 2) (by omega) (by omega)

private inductive Cert where
  | s
  | c (a : ℕ) (fs : List (ℕ × ℕ × Cert))

open Cert

private def checkP : ℕ → ℕ → Cert → Bool
  | 0, _, _ => false
  | _+1, n, s => small n
  | k+1, n, c a fs =>
    decide (1 < n ∧ n < 2^96) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 96 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 96 ((n-1)/f.1) % n ≠ 1)

private theorem check_ok (k n : ℕ) (t : Cert) (h : checkP k n t = true) : n.Prime := by
  induction k generalizing n t with
  | zero => simp [checkP] at h
  | succ k ih =>
    cases t with
    | s => exact small_ok n h
    | c a fs =>
      simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hn, bound⟩, prod⟩, full⟩, sub⟩ := h
      apply lucas_primality n (a : ZMod n)
      · rw [← mpow_eq n a 96 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 96 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he


private abbrev Row (i : ℕ) : Prop :=
  let m := i
  m % 2 = 1 → ¬ m.Prime → ¬ (m + 10).Prime → ∃ j : ℕ, 2 ≤ j ∧ 2 * j + 4 < m ∧ (m + 2 * (2 * 4 ^ j - (j + 2))).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases165 (i : ℕ) (lo : 165 ≤ i) (hi : i ≤ 176) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨28, by decide, by decide, check_ok 16 288230376151711849 (c 13 [(2, 3, s), (3, 1, s), (25703, 1, (c 5 [(2, 1, s), (71, 1, s), (181, 1, s)])), (467245030009, 1, (c 11 [(2, 3, s), (3, 1, s), (347, 1, s), (56105311, 1, (c 3 [(2, 1, s), (3, 1, s), (5, 1, s), (47, 1, s), (39791, 1, (c 11 [(2, 1, s), (5, 1, s), (23, 1, s), (173, 1, s)]))]))]))]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 421 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases177 (i : ℕ) (lo : 177 ≤ i) (hi : i ≤ 188) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 233 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 241 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases189 (i : ℕ) (lo : 189 ≤ i) (hi : i ≤ 200) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 251 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 212) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 449 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1217 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 263 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨20, by decide, by decide, check_ok 16 4398046511269 (c 2 [(2, 2, s), (3, 1, s), (19, 1, s), (2089, 1, s), (9233929, 1, (c 7 [(2, 3, s), (3, 2, s), (11, 1, s), (89, 1, s), (131, 1, s)]))]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases213 (i : ℕ) (lo : 213 ≤ i) (hi : i ≤ 224) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 271 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 277 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases225 (i : ℕ) (lo : 225 ≤ i) (hi : i ≤ 236) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 281 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨6, by decide, by decide, check_ok 16 16603 (c 2 [(2, 1, s), (3, 1, s), (2767, 1, s)]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases237 (i : ℕ) (lo : 237 ≤ i) (hi : i ≤ 248) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 293 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨7, by decide, by decide, check_ok 16 65761 (c 7 [(2, 5, s), (3, 1, s), (5, 1, s), (137, 1, s)]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 491 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases249 (i : ℕ) (lo : 249 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨28, by decide, by decide, check_ok 16 288230376151711933 (c 5 [(2, 2, s), (3, 1, s), (24019198012642661, 1, (c 3 [(2, 2, s), (5, 1, s), (23, 1, s), (59, 1, s), (5647, 1, s), (156722327, 1, (c 5 [(2, 1, s), (78361163, 1, (c 2 [(2, 1, s), (11, 1, s), (233, 1, s), (15287, 1, s)]))]))]))]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 311 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 272) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1277 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases273 (i : ℕ) (lo : 273 ≤ i) (hi : i ≤ 284) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 331 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1291 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases285 (i : ℕ) (lo : 285 ≤ i) (hi : i ≤ 296) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1297 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨8, by decide, by decide, check_ok 16 262411 (c 7 [(2, 1, s), (3, 1, s), (5, 1, s), (8747, 1, s)]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1301 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 347 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 541 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases297 (i : ℕ) (lo : 297 ≤ i) (hi : i ≤ 308) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨14, by decide, by decide, check_ok 16 1073742091 (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (35791403, 1, (c 2 [(2, 1, s), (19, 1, s), (941879, 1, (c 7 [(2, 1, s), (7, 3, s), (1373, 1, s)]))]))]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨6, by decide, by decide, check_ok 16 16673 (c 3 [(2, 5, s), (521, 1, s)]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases309 (i : ℕ) (lo : 309 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1321 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1327 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨7, by decide, by decide, check_ok 16 65837 (c 2 [(2, 2, s), (109, 1, s), (151, 1, s)]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 332) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 379 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 571 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨35, by decide, by decide, check_ok 16 4722366482869645213951 (c 6 [(2, 1, s), (3, 1, s), (5, 2, s), (17, 1, s), (43, 1, s), (59, 1, s), (283, 1, s), (2579363824799, 1, (c 11 [(2, 1, s), (1289681912399, 1, (c 11 [(2, 1, s), (11, 1, s), (23, 1, s), (2548778483, 1, (c 2 [(2, 1, s), (17, 1, s), (257, 1, s), (291689, 1, (c 3 [(2, 3, s), (19, 2, s), (101, 1, s)]))]))]))]))]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases333 (i : ℕ) (lo : 333 ≤ i) (hi : i ≤ 344) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 389 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨6, by decide, by decide, check_ok 16 16703 (c 5 [(2, 1, s), (7, 1, s), (1193, 1, s)]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 397 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases345 (i : ℕ) (lo : 345 ≤ i) (hi : i ≤ 356) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 401 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨46, by decide, by decide, check_ok 16 19807040628566084398385987839 (c 3 [(2, 1, s), (3, 4, s), (155581, 1, (c 6 [(2, 2, s), (3, 1, s), (5, 1, s), (2593, 1, s)])), (785865130654663725179, 1, (c 2 [(2, 1, s), (1483, 1, s), (264957899748706583, 1, (c 5 [(2, 1, s), (11, 1, s), (17, 1, s), (19, 1, s), (47, 1, s), (127, 1, s), (6246691963, 1, (c 7 [(2, 1, s), (3, 1, s), (7, 1, s), (148730761, 1, (c 31 [(2, 3, s), (3, 2, s), (5, 1, s), (413141, 1, (c 3 [(2, 2, s), (5, 1, s), (7, 1, s), (13, 1, s), (227, 1, s)]))]))]))]))]))]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 601 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases357 (i : ℕ) (lo : 357 ≤ i) (hi : i ≤ 368) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 607 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 421 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases369 (i : ℕ) (lo : 369 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 617 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 431 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 433 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 392) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨5, by decide, by decide, check_ok 16 4463 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 631 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases393 (i : ℕ) (lo : 393 ≤ i) (hi : i ≤ 404) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 449 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 641 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨7, by decide, by decide, check_ok 16 65921 (c 3 [(2, 7, s), (5, 1, s), (103, 1, s)]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases405 (i : ℕ) (lo : 405 ≤ i) (hi : i ≤ 416) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 461 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 463 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 659 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 661 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases417 (i : ℕ) (lo : 417 ≤ i) (hi : i ≤ 428) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1429 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨5, by decide, by decide, check_ok 16 4507 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 673 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases429 (i : ℕ) (lo : 429 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 491 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 683 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 452) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1453 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 691 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases453 (i : ℕ) (lo : 453 ≤ i) (hi : i ≤ 464) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 701 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1471 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases465 (i : ℕ) (lo : 465 ≤ i) (hi : i ≤ 476) : Row i := by
  interval_cases i
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 521 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1483 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 719 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨4, by decide, by decide, check_ok 16 1487 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases477 (i : ℕ) (lo : 477 ≤ i) (hi : i ≤ 488) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨16, by decide, by decide, check_ok 16 17179869631 (c 13 [(2, 1, s), (3, 1, s), (5, 1, s), (7, 1, s), (11, 1, s), (277, 1, s), (26849, 1, (c 3 [(2, 5, s), (839, 1, s)]))]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨2, by decide, by decide, check_ok 16 541 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases489 (i : ℕ) (lo : 489 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨44, by decide, by decide, check_ok 16 1237940039285380274899124627 (c 2 [(2, 1, s), (31, 2, s), (644089510554308155514633, 1, (c 3 [(2, 3, s), (7, 1, s), (13, 1, s), (884738338673500213619, 1, (c 2 [(2, 1, s), (17, 2, s), (71, 1, s), (90939571, 1, (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (3031319, 1, (c 7 [(2, 1, s), (307, 1, s), (4937, 1, s)]))])), (237069541, 1, (c 13 [(2, 2, s), (3, 2, s), (5, 1, s), (593, 1, s), (2221, 1, s)]))]))]))]) (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ _ _ => ⟨3, by decide, by decide, check_ok 16 743 s (by decide +kernel)⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by decide)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 165 ≤ i) (hi : i ≤ 500) : Row i := by
  by_cases hb165 : i ≤ 176
  · exact cases165 i (by omega) hb165
  by_cases hb177 : i ≤ 188
  · exact cases177 i (by omega) hb177
  by_cases hb189 : i ≤ 200
  · exact cases189 i (by omega) hb189
  by_cases hb201 : i ≤ 212
  · exact cases201 i (by omega) hb201
  by_cases hb213 : i ≤ 224
  · exact cases213 i (by omega) hb213
  by_cases hb225 : i ≤ 236
  · exact cases225 i (by omega) hb225
  by_cases hb237 : i ≤ 248
  · exact cases237 i (by omega) hb237
  by_cases hb249 : i ≤ 260
  · exact cases249 i (by omega) hb249
  by_cases hb261 : i ≤ 272
  · exact cases261 i (by omega) hb261
  by_cases hb273 : i ≤ 284
  · exact cases273 i (by omega) hb273
  by_cases hb285 : i ≤ 296
  · exact cases285 i (by omega) hb285
  by_cases hb297 : i ≤ 308
  · exact cases297 i (by omega) hb297
  by_cases hb309 : i ≤ 320
  · exact cases309 i (by omega) hb309
  by_cases hb321 : i ≤ 332
  · exact cases321 i (by omega) hb321
  by_cases hb333 : i ≤ 344
  · exact cases333 i (by omega) hb333
  by_cases hb345 : i ≤ 356
  · exact cases345 i (by omega) hb345
  by_cases hb357 : i ≤ 368
  · exact cases357 i (by omega) hb357
  by_cases hb369 : i ≤ 380
  · exact cases369 i (by omega) hb369
  by_cases hb381 : i ≤ 392
  · exact cases381 i (by omega) hb381
  by_cases hb393 : i ≤ 404
  · exact cases393 i (by omega) hb393
  by_cases hb405 : i ≤ 416
  · exact cases405 i (by omega) hb405
  by_cases hb417 : i ≤ 428
  · exact cases417 i (by omega) hb417
  by_cases hb429 : i ≤ 440
  · exact cases429 i (by omega) hb429
  by_cases hb441 : i ≤ 452
  · exact cases441 i (by omega) hb441
  by_cases hb453 : i ≤ 464
  · exact cases453 i (by omega) hb453
  by_cases hb465 : i ≤ 476
  · exact cases465 i (by omega) hb465
  by_cases hb477 : i ≤ 488
  · exact cases477 i (by omega) hb477
  exact cases489 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a231557_R1_H2_R1_H2_R1.H1 := by
  intro m hl hu
  exact allCases m hl hu
