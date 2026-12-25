import OMAReductions.R_oeis_a356109_R1_H2_R1

-- Lucas certificate checker adapted from vavo's proof of
-- oeis-a224030.R1.H2.R1.H2.R1.H1 in the same repository.
-- Here the exponent bound is 33 bits and small leaves use Nat.minFac.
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

private def small (n : ℕ) : Bool := decide (2 ≤ n ∧ n.minFac = n)

private lemma small_ok (n : ℕ) (h : small n = true) : n.Prime :=
  Nat.prime_def_minFac.mpr (of_decide_eq_true h)

private inductive Cert where
  | s
  | c (a : ℕ) (fs : List (ℕ × ℕ × Cert))

open Cert

private def checkP : ℕ → ℕ → Cert → Bool
  | 0, _, _ => false
  | _+1, n, s => small n
  | k+1, n, c a fs =>
    decide (1 < n ∧ n < 2^33) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 33 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 33 ((n-1)/f.1) % n ≠ 1)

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
      · rw [← mpow_eq n a 33 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 33 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he



set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_oeis_a356109_R1_H2_R1.H1 := by
  intro M _ hu
  refine ⟨5996, by omega, ?_⟩
  exact ⟨check_ok 16 35952017 (c 3 [(2, 4, s), (1499, 2, s)]) (by decide +kernel),
    check_ok 16 35952019 (c 2 [(2, 1, s), (3, 1, s), (5992003, 1, (c 2 [(2, 1, s), (3, 3, s), (37, 1, s), (2999, 1, s)]))]) (by decide +kernel),
    check_ok 16 35952023 (c 5 [(2, 1, s), (17976011, 1, (c 7 [(2, 1, s), (5, 1, s), (13, 1, s), (53, 1, s), (2609, 1, s)]))]) (by decide +kernel),
    check_ok 16 35952029 (c 3 [(2, 2, s), (7, 1, s), (19, 1, s), (67579, 1, (c 7 [(2, 1, s), (3, 1, s), (7, 1, s), (1609, 1, s)]))]) (by decide +kernel)⟩
