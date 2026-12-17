import OMAStatements.S_oeis_a128277
import Mathlib

/-!
The sixth value in the source, 1581262341, is below the cutoff in the first conjunct.
Its four distinct odd prime factors are 3, 79, 2003 and 3331. Each of the sixteen
factor-pair sums of twice this value is prime.
-/

namespace OMA.P_oeis_a128277

open OMA.S_oeis_a128277

/- Binary modular exponentiation and the Lucas certificate proof follow the verifier
   in the A402459 reduction in this repository. -/

private def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e = 0 then 1 % m
    else ((residue m a k (e / 2)) ^ 2 * (if e % 2 = 1 then a else 1)) % m

private lemma cast_residue (m a : ℕ) : ∀ k e, e < 2 ^ k →
    (residue m a k e : ZMod m) = (a : ZMod m) ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have hz : e = 0 := by simpa using he
    simp [residue, hz, ZMod.natCast_mod]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    have hd : e / 2 < 2 ^ k := by omega
    by_cases hz : e = 0
    · simp [residue, hz, ZMod.natCast_mod]
    rw [residue, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hd, ← pow_mul]
    by_cases h : e % 2 = 1
    · rw [if_pos h, ← pow_succ, show e / 2 * 2 + 1 = e by omega]
    · rw [if_neg h, Nat.cast_one, mul_one, show e / 2 * 2 = e by omega]

private lemma certify (p a : ℕ) (fs : List ℕ) (hfs : ∀ q ∈ fs, q.Prime)
    (h : fs.prod = p - 1 ∧ p - 1 < 2 ^ 32 ∧ residue p a 32 (p - 1) = 1 ∧
      fs.all (fun q => decide (residue p a 32 ((p - 1) / q) % p ≠ 1 % p)) = true) :
    p.Prime := by
  rcases h with ⟨hprod, hbound, hfull, hparts⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_residue _ _ _ _ hbound, hfull, Nat.cast_one]
  · intro q hq hd
    rw [← hprod] at hd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hfs r hr)).mp hqr
    subst r
    have hn := of_decide_eq_true ((List.all_eq_true.mp hparts) q hr)
    intro one
    apply hn
    apply (ZMod.natCast_eq_natCast_iff' _ 1 p).mp
    rw [cast_residue _ _ _ _ ((Nat.div_le_self _ q).trans_lt hbound), one, Nat.cast_one]

-- The certificate witnesses and complete factorizations of p - 1.

private lemma prime_178223 : Nat.Prime 178223 :=
  certify 178223 5 [2, 11, 8101]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_275167 : Nat.Prime 275167 :=
  certify 275167 5 [2, 3, 3, 15287]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_326467 : Nat.Prime 326467 :=
  certify 326467 2 [2, 3, 3, 7, 2591]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_481373 : Nat.Prime 481373 :=
  certify 481373 3 [2, 2, 17, 7079]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_266153 : Nat.Prime 266153 :=
  certify 266153 3 [2, 2, 2, 17, 19, 103]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_532307 : Nat.Prime 532307 :=
  certify 532307 2 [2, 266153]
    (by intro q hq; fin_cases hq <;> first
      | exact prime_266153
      | norm_num)
    (by decide)

private lemma prime_793453 : Nat.Prime 793453 :=
  certify 793453 2 [2, 2, 3, 11, 6011]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_952753 : Nat.Prime 952753 :=
  certify 952753 5 [2, 2, 2, 2, 3, 23, 863]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_1580897 : Nat.Prime 1580897 :=
  certify 1580897 5 [2, 2, 2, 2, 2, 127, 389]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_6672467 : Nat.Prime 6672467 :=
  certify 6672467 2 [2, 17, 443, 443]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_2224037 : Nat.Prime 2224037 :=
  certify 2224037 2 [2, 2, 109, 5101]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_13344223 : Nat.Prime 13344223 :=
  certify 13344223 3 [2, 3, 2224037]
    (by intro q hq; fin_cases hq <;> first
      | exact prime_2224037
      | norm_num)
    (by decide)

private lemma prime_357431 : Nat.Prime 357431 :=
  certify 357431 7 [2, 5, 31, 1153]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_20016137 : Nat.Prime 20016137 :=
  certify 20016137 5 [2, 2, 2, 7, 357431]
    (by intro q hq; fin_cases hq <;> first
      | exact prime_357431
      | norm_num)
    (by decide)

private lemma prime_40032037 : Nat.Prime 40032037 :=
  certify 40032037 2 [2, 2, 3, 3, 3, 11, 31, 1087]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_131771863 : Nat.Prime 131771863 :=
  certify 131771863 3 [2, 3, 3, 17, 17, 73, 347]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_527087453 : Nat.Prime 527087453 :=
  certify 527087453 2 [2, 2, 131771863]
    (by intro q hq; fin_cases hq <;> first
      | exact prime_131771863
      | norm_num)
    (by decide)

private lemma prime_1054174897 : Nat.Prime 1054174897 :=
  certify 1054174897 5 [2, 2, 2, 2, 3, 3, 17, 17, 73, 347]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_598963 : Nat.Prime 598963 :=
  certify 598963 7 [2, 3, 7, 13, 1097]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

private lemma prime_71875561 : Nat.Prime 71875561 :=
  certify 71875561 11 [2, 2, 2, 3, 5, 598963]
    (by intro q hq; fin_cases hq <;> first
      | exact prime_598963
      | norm_num)
    (by decide)

private lemma prime_1581262343 : Nat.Prime 1581262343 :=
  certify 1581262343 5 [2, 11, 71875561]
    (by intro q hq; fin_cases hq <;> first
      | exact prime_71875561
      | norm_num)
    (by decide)

set_option maxRecDepth 4096 in
private lemma prime_3162524683 : Nat.Prime 3162524683 :=
  certify 3162524683 2 [2, 3, 79, 2003, 3331]
    (by intro q hq; fin_cases hq <;> norm_num)
    (by decide)

/-- Products obtained by choosing a sublist of the given factors. -/
private def divisorCandidates : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => (divisorCandidates ps).flatMap fun d => [d, p * d]

private lemma mem_divisorCandidates {ps : List ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) {d : ℕ} (hd : d ∣ ps.prod) :
    d ∈ divisorCandidates ps := by
  induction ps generalizing d with
  | nil =>
    simpa only [divisorCandidates, List.mem_singleton] using Nat.dvd_one.mp hd
  | cons p ps ih =>
    rw [List.prod_cons] at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul.mp hd
    have hb' := ih (fun q hq => hp q (List.mem_cons_of_mem p hq)) hb
    rw [divisorCandidates, List.mem_flatMap]
    refine ⟨b, hb', ?_⟩
    rcases (Nat.dvd_prime (hp p List.mem_cons_self)).mp ha with rfl | rfl
    · simp
    · simp

/-- The distinct sums of complementary divisors of twice the witness. -/
private def pairSums : List ℕ :=
  [178223, 275167, 326467, 481373, 532307, 793453, 952753,
   1580897, 6672467, 13344223, 20016137, 40032037, 527087453, 1054174897, 1581262343, 3162524683]

private lemma prime_of_mem_pairSums {n : ℕ} (hn : n ∈ pairSums) : n.Prime := by
  unfold pairSums at hn
  fin_cases hn <;> first
  | exact prime_178223
  | exact prime_275167
  | exact prime_326467
  | exact prime_481373
  | exact prime_532307
  | exact prime_793453
  | exact prime_952753
  | exact prime_1580897
  | exact prime_6672467
  | exact prime_13344223
  | exact prime_20016137
  | exact prime_40032037
  | exact prime_527087453
  | exact prime_1054174897
  | exact prime_1581262343
  | exact prime_3162524683

private lemma witness_isTerm : IsTerm 1581262341 := by
  refine ⟨by decide, ?_, ?_⟩
  · have h := Nat.primeFactorsList_unique (l := [3, 79, 2003, 3331])
      (by decide : ([3, 79, 2003, 3331] : List ℕ).prod = 1581262341)
      (by intro q hq; fin_cases hq <;> norm_num)
    exact h.length_eq.symm
  · intro d hd
    have hprimes : ∀ p ∈ ([2, 3, 79, 2003, 3331] : List ℕ), Nat.Prime p := by
      intro p hp
      fin_cases hp <;> norm_num
    have hd' : d ∈ divisorCandidates [2, 3, 79, 2003, 3331] :=
      mem_divisorCandidates hprimes hd
    have hcheck : (divisorCandidates [2, 3, 79, 2003, 3331]).all
        (fun e => decide (e + 2 * 1581262341 / e ∈ pairSums)) = true := by decide
    exact prime_of_mem_pairSums (of_decide_eq_true (List.all_eq_true.mp hcheck d hd'))

end OMA.P_oeis_a128277

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a128277.main) := by
  intro h
  have hm : 1581262341 ∈ {m : ℕ | OMA.S_oeis_a128277.IsTerm m ∧ m ≤ 2 * 10 ^ 9} :=
    ⟨OMA.P_oeis_a128277.witness_isTerm, by decide⟩
  rw [h.1] at hm
  norm_num at hm
