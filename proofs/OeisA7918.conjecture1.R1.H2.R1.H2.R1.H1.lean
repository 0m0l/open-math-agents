import OMAReductions.R_OeisA7918_conjecture1_R1_H2_R1_H2_R1

-- Common differences from https://oeis.org/A088430, terms 4 through 6.
-- Lucas checker adapted from @vavo, proofs/oeis-a224030.R1.H2.R1.H2.R1.H1.lean.
open OeisA7918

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
    decide (1 < n ∧ n < 2^48) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 48 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 48 ((n-1)/f.1) % n ≠ 1)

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
      · rw [← mpow_eq n a 48 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 48 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he


private theorem least_prime (n p : ℕ) (hp : p.Prime) (hn : n ≤ p)
    (h : ∀ j : Fin p, n ≤ j.val → ¬ j.val.Prime) : a n = p := by
  have hl : IsLeast {x : ℕ | x.Prime ∧ n ≤ x} p := by
    refine ⟨⟨hp,hn⟩, ?_⟩
    intro j hj
    by_contra! ht
    exact h ⟨j,ht⟩ hj.2 hj.1
  exact hl.csInf_eq

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem progression7 (k : ℕ) (hk : k < 7) :
    (7 + k * (30 * 5)).Prime := by
  interval_cases k
  · exact check_ok 16 7 s (by decide +kernel)
  · exact check_ok 16 157 s (by decide +kernel)
  · exact check_ok 16 307 s (by decide +kernel)
  · exact check_ok 16 457 s (by decide +kernel)
  · exact check_ok 16 607 s (by decide +kernel)
  · exact check_ok 16 757 s (by decide +kernel)
  · exact check_ok 16 907 s (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem progression11 (k : ℕ) (hk : k < 11) :
    (11 + k * (30 * 51205336)).Prime := by
  interval_cases k
  · exact check_ok 16 11 s (by decide +kernel)
  · exact check_ok 16 1536160091 (c 2 [(2, 1, s), (5, 1, s), (443, 1, s), (346763, 1, (c 2 [(2, 1, s), (13, 1, s), (13337, 1, s)]))]) (by decide +kernel)
  · exact check_ok 16 3072320171 (c 2 [(2, 1, s), (5, 1, s), (163, 1, s), (911, 1, s), (2069, 1, s)]) (by decide +kernel)
  · exact check_ok 16 4608480251 (c 2 [(2, 1, s), (5, 3, s), (11, 1, s), (967, 1, s), (1733, 1, s)]) (by decide +kernel)
  · exact check_ok 16 6144640331 (c 2 [(2, 1, s), (5, 1, s), (53, 1, s), (71, 1, s), (283, 1, s), (577, 1, s)]) (by decide +kernel)
  · exact check_ok 16 7680800411 (c 2 [(2, 1, s), (5, 1, s), (8069, 1, s), (95189, 1, (c 2 [(2, 2, s), (53, 1, s), (449, 1, s)]))]) (by decide +kernel)
  · exact check_ok 16 9216960491 (c 2 [(2, 1, s), (5, 1, s), (921696049, 1, (c 11 [(2, 4, s), (3, 2, s), (7, 1, s), (13, 1, s), (37, 1, s), (1901, 1, s)]))]) (by decide +kernel)
  · exact check_ok 16 10753120571 (c 2 [(2, 1, s), (5, 1, s), (263, 1, s), (4088639, 1, (c 7 [(2, 1, s), (127, 1, s), (16097, 1, s)]))]) (by decide +kernel)
  · exact check_ok 16 12289280651 (c 6 [(2, 1, s), (5, 2, s), (23, 1, s), (1327, 1, s), (8053, 1, s)]) (by decide +kernel)
  · exact check_ok 16 13825440731 (c 6 [(2, 1, s), (5, 1, s), (1382544073, 1, (c 5 [(2, 3, s), (3, 3, s), (7, 1, s), (13, 1, s), (37, 1, s), (1901, 1, s)]))]) (by decide +kernel)
  · exact check_ok 16 15361600811 (c 2 [(2, 1, s), (5, 1, s), (31, 1, s), (113, 1, s), (438527, 1, (c 5 [(2, 1, s), (11, 1, s), (31, 1, s), (643, 1, s)]))]) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem progression13 (k : ℕ) (hk : k < 12) :
    (13 + k * (30 * 330627373153)).Prime := by
  interval_cases k
  · exact check_ok 16 13 s (by decide +kernel)
  · exact check_ok 16 9918821194603 (c 3 [(2, 1, s), (3, 1, s), (1653136865767, 1, (c 3 [(2, 1, s), (3, 2, s), (19087, 1, (c 19 [(2, 1, s), (3, 1, s), (3181, 1, s)])), (4811701, 1, (c 2 [(2, 2, s), (3, 1, s), (5, 2, s), (43, 1, s), (373, 1, s)]))]))]) (by decide +kernel)
  · exact check_ok 16 19837642389193 (c 5 [(2, 3, s), (3, 3, s), (19087, 1, (c 19 [(2, 1, s), (3, 1, s), (3181, 1, s)])), (4811701, 1, (c 2 [(2, 2, s), (3, 1, s), (5, 2, s), (43, 1, s), (373, 1, s)]))]) (by decide +kernel)
  · exact check_ok 16 29756463583783 (c 5 [(2, 1, s), (3, 1, s), (13, 1, s), (67, 1, s), (211, 1, s), (331, 1, s), (81527, 1, (c 5 [(2, 1, s), (40763, 1, (c 2 [(2, 1, s), (89, 1, s), (229, 1, s)]))]))]) (by decide +kernel)
  · exact check_ok 16 39675284778373 (c 2 [(2, 2, s), (3, 1, s), (653, 1, s), (5063206327, 1, (c 3 [(2, 1, s), (3, 1, s), (5701, 1, s), (148021, 1, (c 6 [(2, 2, s), (3, 1, s), (5, 1, s), (2467, 1, s)]))]))]) (by decide +kernel)
  · exact check_ok 16 49594105972963 (c 14 [(2, 1, s), (3, 2, s), (3299, 1, s), (835170691, 1, (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (31, 1, s), (898033, 1, (c 5 [(2, 4, s), (3, 1, s), (53, 1, s), (353, 1, s)]))]))]) (by decide +kernel)
  · exact check_ok 16 59512927167553 (c 5 [(2, 6, s), (3, 1, s), (19, 1, s), (439, 1, s), (37161391, 1, (c 3 [(2, 1, s), (3, 1, s), (5, 1, s), (7, 1, s), (311, 1, s), (569, 1, s)]))]) (by decide +kernel)
  · exact check_ok 16 69431748362143 (c 5 [(2, 1, s), (3, 1, s), (107, 1, s), (108149140751, 1, (c 11 [(2, 1, s), (5, 3, s), (7, 1, s), (37, 1, s), (631, 1, s), (2647, 1, s)]))]) (by decide +kernel)
  · exact check_ok 16 79350569556733 (c 5 [(2, 2, s), (3, 2, s), (101, 1, s), (163, 1, s), (133887049, 1, (c 11 [(2, 3, s), (3, 1, s), (23, 1, s), (59, 1, s), (4111, 1, s)]))]) (by decide +kernel)
  · exact check_ok 16 89269390751323 (c 2 [(2, 1, s), (3, 1, s), (43, 1, s), (967, 1, s), (357813227, 1, (c 2 [(2, 1, s), (719, 1, s), (248827, 1, (c 2 [(2, 1, s), (3, 1, s), (113, 1, s), (367, 1, s)]))]))]) (by decide +kernel)
  · exact check_ok 16 99188211945913 (c 5 [(2, 3, s), (3, 1, s), (4132842164413, 1, (c 2 [(2, 2, s), (3, 1, s), (13, 1, s), (37, 1, s), (61, 1, s), (257, 1, s), (45673, 1, (c 5 [(2, 3, s), (3, 1, s), (11, 1, s), (173, 1, s)]))]))]) (by decide +kernel)
  · exact check_ok 16 109107033140503 (c 3 [(2, 1, s), (3, 4, s), (691, 1, s), (974674681, 1, (c 22 [(2, 3, s), (3, 1, s), (5, 1, s), (7, 2, s), (23, 1, s), (7207, 1, s)]))]) (by decide +kernel)

theorem OMA.solution : OMA.R_OeisA7918_conjecture1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  interval_cases n
  · refine ⟨5, by decide, ?_⟩
    rw [least_prime 6 7 (by norm_num) (by decide) (by decide +kernel)]
    exact fun k hk => progression7 k (by omega)
  · refine ⟨5, by decide, ?_⟩
    rw [least_prime 7 7 (by norm_num) (by decide) (by decide +kernel)]
    exact fun k hk => progression7 k (by omega)
  · refine ⟨51205336, by decide, ?_⟩
    rw [least_prime 8 11 (by norm_num) (by decide) (by decide +kernel)]
    exact fun k hk => progression11 k (by omega)
  · refine ⟨51205336, by decide, ?_⟩
    rw [least_prime 9 11 (by norm_num) (by decide) (by decide +kernel)]
    exact fun k hk => progression11 k (by omega)
  · refine ⟨51205336, by decide, ?_⟩
    rw [least_prime 10 11 (by norm_num) (by decide) (by decide +kernel)]
    exact fun k hk => progression11 k (by omega)
  · refine ⟨51205336, by decide, ?_⟩
    rw [least_prime 11 11 (by norm_num) (by decide) (by decide +kernel)]
    exact fun k hk => progression11 k (by omega)
  · refine ⟨330627373153, by decide, ?_⟩
    rw [least_prime 12 13 (by norm_num) (by decide) (by decide +kernel)]
    exact fun k hk => progression13 k (by omega)

