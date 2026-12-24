import OMAReductions.R_OeisA242775_conjecture_R1_H2_R1_H2_R1

-- Prepending at most eight threes is enough throughout the interval.
-- Lucas checker adapted from @vavo, proofs/oeis-a224030.R1.H2.R1.H2.R1.H1.lean.
open OeisA242775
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
    decide (1 < n ∧ n < 2^40) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 40 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 40 ((n-1)/f.1) % n ≠ 1)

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
      · rw [← mpow_eq n a 40 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 40 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he


private theorem witness (k x q : ℕ) (he : concatThrees k x = q) (hp : q.Prime) :
    (concatThrees k x).Prime := he.symm ▸ hp

private abbrev Row (i : ℕ) : Prop :=
  i.Prime → (∀ k : ℕ, 0 < k → ¬ (concatThrees k i).Prime) → False

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases127 (i : ℕ) (lo : 127 ≤ i) (hi : i ≤ 140) : Row i := by
  interval_cases i
  · exact fun _ h => (h 7 (by decide) (witness 7 127 3333333127 (by decide +kernel) (check_ok 16 3333333127 (c 3 [(2, 1, s), (3, 1, s), (555555521, 1, (c 3 [(2, 6, s), (5, 1, s), (13, 1, s), (83, 1, s), (1609, 1, s)]))]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 3 (by decide) (witness 3 131 333131 (by decide +kernel) (check_ok 16 333131 (c 2 [(2, 1, s), (5, 1, s), (7, 1, s), (4759, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 137 3137 (by decide +kernel) (check_ok 16 3137 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 3 (by decide) (witness 3 139 333139 (by decide +kernel) (check_ok 16 333139 (c 3 [(2, 1, s), (3, 1, s), (13, 1, s), (4271, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases141 (i : ℕ) (lo : 141 ≤ i) (hi : i ≤ 154) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 2 (by decide) (witness 2 149 33149 (by decide +kernel) (check_ok 16 33149 (c 2 [(2, 2, s), (8287, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 2 (by decide) (witness 2 151 33151 (by decide +kernel) (check_ok 16 33151 (c 3 [(2, 1, s), (3, 1, s), (5, 2, s), (13, 1, s), (17, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases155 (i : ℕ) (lo : 155 ≤ i) (hi : i ≤ 168) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 8 (by decide) (witness 8 157 33333333157 (by decide +kernel) (check_ok 16 33333333157 (c 5 [(2, 2, s), (3, 2, s), (503, 1, s), (653, 1, s), (2819, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 163 3163 (by decide +kernel) (check_ok 16 3163 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 167 3167 (by decide +kernel) (check_ok 16 3167 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases169 (i : ℕ) (lo : 169 ≤ i) (hi : i ≤ 182) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 7 (by decide) (witness 7 173 3333333173 (by decide +kernel) (check_ok 16 3333333173 (c 2 [(2, 2, s), (13, 1, s), (19, 1, s), (877, 1, s), (3847, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 2 (by decide) (witness 2 179 33179 (by decide +kernel) (check_ok 16 33179 (c 2 [(2, 1, s), (53, 1, s), (313, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 181 3181 (by decide +kernel) (check_ok 16 3181 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases183 (i : ℕ) (lo : 183 ≤ i) (hi : i ≤ 196) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 191 3191 (by decide +kernel) (check_ok 16 3191 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 5 (by decide) (witness 5 193 33333193 (by decide +kernel) (check_ok 16 33333193 (c 5 [(2, 3, s), (3, 2, s), (17, 1, s), (113, 1, s), (241, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases197 (i : ℕ) (lo : 197 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact fun _ h => (h 3 (by decide) (witness 3 197 333197 (by decide +kernel) (check_ok 16 333197 (c 2 [(2, 2, s), (83299, 1, (c 2 [(2, 1, s), (3, 1, s), (13883, 1, s)]))]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 2 (by decide) (witness 2 199 33199 (by decide +kernel) (check_ok 16 33199 (c 3 [(2, 1, s), (3, 1, s), (11, 1, s), (503, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 224) : Row i := by
  interval_cases i
  · exact fun _ h => (h 2 (by decide) (witness 2 211 33211 (by decide +kernel) (check_ok 16 33211 (c 2 [(2, 1, s), (3, 4, s), (5, 1, s), (41, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 2 (by decide) (witness 2 223 33223 (by decide +kernel) (check_ok 16 33223 (c 10 [(2, 1, s), (3, 1, s), (7, 2, s), (113, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases225 (i : ℕ) (lo : 225 ≤ i) (hi : i ≤ 238) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 3 (by decide) (witness 3 227 333227 (by decide +kernel) (check_ok 16 333227 (c 2 [(2, 1, s), (166613, 1, (c 2 [(2, 2, s), (23, 1, s), (1811, 1, s)]))]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 229 3229 (by decide +kernel) (check_ok 16 3229 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 3 (by decide) (witness 3 233 333233 (by decide +kernel) (check_ok 16 333233 (c 3 [(2, 4, s), (59, 1, s), (353, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases239 (i : ℕ) (lo : 239 ≤ i) (hi : i ≤ 252) : Row i := by
  interval_cases i
  · exact fun _ h => (h 8 (by decide) (witness 8 239 33333333239 (by decide +kernel) (check_ok 16 33333333239 (c 13 [(2, 1, s), (16666666619, 1, (c 6 [(2, 1, s), (7, 1, s), (17, 1, s), (29, 1, s), (571, 1, s), (4229, 1, s)]))]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 5 (by decide) (witness 5 241 33333241 (by decide +kernel) (check_ok 16 33333241 (c 11 [(2, 3, s), (3, 1, s), (5, 1, s), (229, 1, s), (1213, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 251 3251 (by decide +kernel) (check_ok 16 3251 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases253 (i : ℕ) (lo : 253 ≤ i) (hi : i ≤ 266) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 257 3257 (by decide +kernel) (check_ok 16 3257 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 4 (by decide) (witness 4 263 3333263 (by decide +kernel) (check_ok 16 3333263 (c 5 [(2, 1, s), (263, 1, s), (6337, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases267 (i : ℕ) (lo : 267 ≤ i) (hi : i ≤ 280) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 3 (by decide) (witness 3 269 333269 (by decide +kernel) (check_ok 16 333269 (c 2 [(2, 2, s), (13, 2, s), (17, 1, s), (29, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 271 3271 (by decide +kernel) (check_ok 16 3271 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 4 (by decide) (witness 4 277 3333277 (by decide +kernel) (check_ok 16 3333277 (c 2 [(2, 2, s), (3, 2, s), (53, 1, s), (1747, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases281 (i : ℕ) (lo : 281 ≤ i) (hi : i ≤ 294) : Row i := by
  interval_cases i
  · exact fun _ h => (h 5 (by decide) (witness 5 281 33333281 (by decide +kernel) (check_ok 16 33333281 (c 3 [(2, 5, s), (5, 1, s), (208333, 1, (c 2 [(2, 2, s), (3, 4, s), (643, 1, s)]))]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 3 (by decide) (witness 3 283 333283 (by decide +kernel) (check_ok 16 333283 (c 11 [(2, 1, s), (3, 1, s), (55547, 1, (c 2 [(2, 1, s), (27773, 1, (c 2 [(2, 2, s), (53, 1, s), (131, 1, s)]))]))]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 6 (by decide) (witness 6 293 333333293 (by decide +kernel) (check_ok 16 333333293 (c 2 [(2, 2, s), (2053, 1, s), (40591, 1, (c 13 [(2, 1, s), (3, 2, s), (5, 1, s), (11, 1, s), (41, 1, s)]))]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases295 (i : ℕ) (lo : 295 ≤ i) (hi : i ≤ 308) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 307 3307 (by decide +kernel) (check_ok 16 3307 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases309 (i : ℕ) (lo : 309 ≤ i) (hi : i ≤ 322) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 2 (by decide) (witness 2 311 33311 (by decide +kernel) (check_ok 16 33311 (c 11 [(2, 1, s), (5, 1, s), (3331, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 313 3313 (by decide +kernel) (check_ok 16 3313 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 2 (by decide) (witness 2 317 33317 (by decide +kernel) (check_ok 16 33317 (c 2 [(2, 2, s), (8329, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases323 (i : ℕ) (lo : 323 ≤ i) (hi : i ≤ 336) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 331 3331 (by decide +kernel) (check_ok 16 3331 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases337 (i : ℕ) (lo : 337 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact fun _ h => (h 3 (by decide) (witness 3 337 333337 (by decide +kernel) (check_ok 16 333337 (c 5 [(2, 3, s), (3, 1, s), (17, 1, s), (19, 1, s), (43, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 347 3347 (by decide +kernel) (check_ok 16 3347 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 2 (by decide) (witness 2 349 33349 (by decide +kernel) (check_ok 16 33349 (c 2 [(2, 2, s), (3, 1, s), (7, 1, s), (397, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 364) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 2 (by decide) (witness 2 353 33353 (by decide +kernel) (check_ok 16 33353 (c 3 [(2, 3, s), (11, 1, s), (379, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 359 3359 (by decide +kernel) (check_ok 16 3359 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases365 (i : ℕ) (lo : 365 ≤ i) (hi : i ≤ 378) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 3 (by decide) (witness 3 367 333367 (by decide +kernel) (check_ok 16 333367 (c 3 [(2, 1, s), (3, 1, s), (11, 1, s), (5051, 1, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 373 3373 (by decide +kernel) (check_ok 16 3373 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases379 (i : ℕ) (lo : 379 ≤ i) (hi : i ≤ 392) : Row i := by
  interval_cases i
  · exact fun _ h => (h 6 (by decide) (witness 6 379 333333379 (by decide +kernel) (check_ok 16 333333379 (c 3 [(2, 1, s), (3, 2, s), (7, 2, s), (19, 1, s), (19891, 1, (c 2 [(2, 1, s), (3, 2, s), (5, 1, s), (13, 1, s), (17, 1, s)]))]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 3 (by decide) (witness 3 383 333383 (by decide +kernel) (check_ok 16 333383 (c 5 [(2, 1, s), (7, 1, s), (23813, 1, (c 2 [(2, 2, s), (5953, 1, s)]))]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 1 (by decide) (witness 1 389 3389 (by decide +kernel) (check_ok 16 3389 s (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases393 (i : ℕ) (lo : 393 ≤ i) (hi : i ≤ 400) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h 3 (by decide) (witness 3 397 333397 (by decide +kernel) (check_ok 16 333397 (c 2 [(2, 2, s), (3, 5, s), (7, 3, s)]) (by decide +kernel)))).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 127 ≤ i) (hi : i ≤ 400) : Row i := by
  by_cases hb127 : i ≤ 140
  · exact cases127 i (by omega) hb127
  by_cases hb141 : i ≤ 154
  · exact cases141 i (by omega) hb141
  by_cases hb155 : i ≤ 168
  · exact cases155 i (by omega) hb155
  by_cases hb169 : i ≤ 182
  · exact cases169 i (by omega) hb169
  by_cases hb183 : i ≤ 196
  · exact cases183 i (by omega) hb183
  by_cases hb197 : i ≤ 210
  · exact cases197 i (by omega) hb197
  by_cases hb211 : i ≤ 224
  · exact cases211 i (by omega) hb211
  by_cases hb225 : i ≤ 238
  · exact cases225 i (by omega) hb225
  by_cases hb239 : i ≤ 252
  · exact cases239 i (by omega) hb239
  by_cases hb253 : i ≤ 266
  · exact cases253 i (by omega) hb253
  by_cases hb267 : i ≤ 280
  · exact cases267 i (by omega) hb267
  by_cases hb281 : i ≤ 294
  · exact cases281 i (by omega) hb281
  by_cases hb295 : i ≤ 308
  · exact cases295 i (by omega) hb295
  by_cases hb309 : i ≤ 322
  · exact cases309 i (by omega) hb309
  by_cases hb323 : i ≤ 336
  · exact cases323 i (by omega) hb323
  by_cases hb337 : i ≤ 350
  · exact cases337 i (by omega) hb337
  by_cases hb351 : i ≤ 364
  · exact cases351 i (by omega) hb351
  by_cases hb365 : i ≤ 378
  · exact cases365 i (by omega) hb365
  by_cases hb379 : i ≤ 392
  · exact cases379 i (by omega) hb379
  exact cases393 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro p hp hl hu h
  exact (allCases p hl hu hp h).elim
