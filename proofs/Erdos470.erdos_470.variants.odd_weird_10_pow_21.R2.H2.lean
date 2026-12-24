import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2

/-!
# Proof of Step H2 for `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R2`

We prove that every odd abundant integer `n ≤ 10000` is pseudoperfect via:
1. Pure structural trial-division primality certificate `isPrimeLt10k` (avoiding `WellFounded.fix`
   kernel unfolding via `101 ^ 2 > 10000`) + structural `geomFast` divisor-sum evaluator
   `sigmaFact`, certifying `factSigma ≤ 2 * n` for every odd `n ≤ 10000` not divisible by any of
   the `18` primitive odd abundant numbers `≤ 10000`.
2. Explicit excess-complement subset witnesses for all `18` primitive odd abundant numbers
   `945, 1575, ..., 9765`, extended to all positive multiples via `pp_of_dvd`.
-/

namespace OMA.Erdos470R2H2

def primesTo97 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def isPrimeLt10k (p : ℕ) : Bool :=
  (2 ≤ p) && (p < 10201) && primesTo97.all (fun q => (p ≤ q) || (p % q != 0))

private lemma prime_of_isPrimeLt10k {p : ℕ} (h : isPrimeLt10k p = true) : p.Prime := by
  have hsmall : ((List.range 101).all (fun q => !decide q.Prime || decide (q ∈ primesTo97))) = true := by
    decide +kernel
  simp only [isPrimeLt10k, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hp2, hplt⟩, hall⟩
  by_contra hnp
  let q := p.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ p := Nat.minFac_dvd p
  have hq_ne_p : q ≠ p := fun heq => hnp (heq ▸ hqp)
  have hq_le_p : q ≤ p := Nat.le_of_dvd (by omega) hqdvd
  have hq_sq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt101 : q < 101 := by
    by_contra! hge
    have h101 : 10201 ≤ q ^ 2 := by
      calc 10201 = 101 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  have hq_row := (List.all_eq_true.mp hsmall) q (List.mem_range.mpr hq_lt101)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hq_row
  have hq_mem : q ∈ primesTo97 := hq_row.resolve_left (not_not.mpr hqp)
  rcases hall q hq_mem with hle | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hqdvd)

def factValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ e * factValue t

def geomFast (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomFast p e + p ^ (e + 1)

private lemma geomFast_eq_sum (p e : ℕ) :
    geomFast p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geomFast]
  | succ k ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [geomFast, ih]

def factSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => geomFast p e * factSigma t

def factValid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: t => isPrimeLt10k p && (Nat.gcd p (factValue t) == 1) && factValid t

private lemma sigmaFact (fs : List (ℕ × ℕ)) (h : factValid fs = true) :
    ∑ d ∈ (factValue fs).divisors, d = factSigma fs := by
  induction fs with
  | nil => simp [factValue, factSigma]
  | cons pe t ih =>
    obtain ⟨p, e⟩ := pe
    simp only [factValid, Bool.and_eq_true, beq_iff_eq] at h
    have hp : p.Prime := prime_of_isPrimeLt10k h.1.1
    have hcop_base : p.Coprime (factValue t) := h.1.2
    have hcop : (p ^ e).Coprime (factValue t) := hcop_base.pow_left e
    rw [factValue, factSigma, Nat.Coprime.sum_divisors_mul hcop, ih h.2]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp [geomFast_eq_sum]

def peelPow (fuel p n acc : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => (acc, n)
  | fuel' + 1 =>
    if n % p == 0 then peelPow fuel' p (n / p) (acc + 1)
    else (acc, n)

def factorOddAux (fuel p n : ℕ) : List (ℕ × ℕ) :=
  match fuel with
  | 0 => if 1 < n then [(n, 1)] else []
  | fuel' + 1 =>
    if n ≤ 1 then []
    else if n < p * p then [(n, 1)]
    else if n % p == 0 then
      let (e, rem) := peelPow 10 p n 0
      (p, e) :: factorOddAux fuel' (p + 2) rem
    else factorOddAux fuel' (p + 2) n

def factorOdd (n : ℕ) : List (ℕ × ℕ) :=
  factorOddAux 50 3 n

def primWitnesses : List (ℕ × List ℕ) :=
  [ (945, [3, 27]),
    (1575, [1, 3, 7, 63]),
    (2205, [1, 35]),
    (3465, [63, 495]),
    (4095, [91, 455]),
    (5355, [3, 9, 153, 357]),
    (5775, [1, 3, 75, 275]),
    (5985, [1, 5, 105, 399]),
    (6435, [39, 195]),
    (6825, [1, 3, 39, 195]),
    (7245, [3, 483]),
    (7425, [3, 27]),
    (8085, [1, 245]),
    (8415, [1, 17]),
    (8925, [1, 5]),
    (9135, [15, 435]),
    (9555, [3, 39]),
    (9765, [3, 15, 105, 315]) ]

def checkPrimEntry (m : ℕ) (ws : List ℕ) : Bool :=
  let fs := factorOdd m
  (0 < m) &&
  factValid fs &&
  (factValue fs == m) &&
  ws.Nodup &&
  ws.all (fun d => (m % d == 0) && (0 < d) && (d < m)) &&
  (factSigma fs == 2 * m + ws.sum)

private lemma list_toFinset_sum_of_nodup {ws : List ℕ} (hnd : ws.Nodup) :
    ∑ d ∈ ws.toFinset, d = ws.sum := by
  induction ws with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd_t⟩
    have hnot : a ∉ t.toFinset := by simpa using ha
    rw [List.toFinset_cons, Finset.sum_insert hnot, List.sum_cons, ih hnd_t]

private lemma pseudoperfect_of_checkPrimEntry {m : ℕ} {ws : List ℕ}
    (h : checkPrimEntry m ws = true) : m.Pseudoperfect := by
  simp only [checkPrimEntry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hm_pos, hvalid⟩, hval⟩, hnd⟩, hdivs⟩, hsig_eq⟩
  have hsum_div : ∑ d ∈ m.divisors, d = factSigma (factorOdd m) := by
    conv_lhs => rw [← hval]
    exact sigmaFact _ hvalid
  have hsub : ws.toFinset ⊆ m.properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    obtain ⟨⟨hmod, _⟩, hdlt⟩ := hdivs d hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hdlt⟩
  have hws_sum : ∑ d ∈ ws.toFinset, d = ws.sum := list_toFinset_sum_of_nodup hnd
  refine ⟨hm_pos, m.properDivisors \ ws.toFinset, Finset.sdiff_subset, ?_⟩
  have hcomp : (∑ d ∈ m.properDivisors \ ws.toFinset, d) + (∑ d ∈ ws.toFinset, d) =
      ∑ d ∈ m.properDivisors, d := Finset.sum_sdiff hsub
  have hsplit : (∑ d ∈ m.properDivisors, d) + m = ∑ d ∈ m.divisors, d :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self.symm
  omega

private lemma pp_of_dvd {d n : ℕ} (hdn : d ∣ n) (hn : 0 < n) (hd : d.Pseudoperfect) :
    n.Pseudoperfect := by
  obtain ⟨k, rfl⟩ := hdn
  obtain ⟨_, s, hs, hsum⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  refine ⟨hn, s.image (fun i => i * k), ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' := hs hi
    rw [Nat.mem_properDivisors] at hi' ⊢
    exact ⟨Nat.mul_dvd_mul_right hi'.1 k, Nat.mul_lt_mul_of_pos_right hi'.2 hk⟩
  · rw [Finset.sum_image]
    · rw [← Finset.sum_mul, hsum]
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hk hab

def checkOddStep (k : ℕ) : Bool :=
  let n := 2 * k + 1
  if primWitnesses.any (fun pw => n % pw.1 == 0) then true
  else
    let fs := factorOdd n
    factValid fs && (factValue fs == n) && (factSigma fs ≤ 2 * n)

private lemma all_prim_valid :
    primWitnesses.all (fun pw => checkPrimEntry pw.1 pw.2) = true := by
  decide +kernel

private lemma all_odd_5000 :
    (List.range 5000).all checkOddStep = true := by
  decide +kernel

end OMA.Erdos470R2H2

open OMA.Erdos470R2H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2.H2 := by
  intro n hn_le hodd hab _
  obtain ⟨k, rfl⟩ := hodd
  have hk_lt : k < 5000 := by omega
  have hk_mem : k ∈ List.range 5000 := List.mem_range.mpr hk_lt
  have hstep : checkOddStep k = true := (List.all_eq_true.mp all_odd_5000) k hk_mem
  unfold checkOddStep at hstep
  dsimp only at hstep
  cases hhit : primWitnesses.any (fun pw => (2 * k + 1) % pw.1 == 0)
  · rw [hhit] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨hval, hfeq⟩, hle2⟩
    have hsig : ∑ d ∈ (2 * k + 1).divisors, d = factSigma (factorOdd (2 * k + 1)) := by
      conv_lhs => rw [← hfeq]
      exact sigmaFact _ hval
    rw [Nat.abundant_iff_sum_divisors] at hab
    omega
  · obtain ⟨pw, hpw_mem, hmod_b⟩ := List.any_eq_true.mp hhit
    rw [beq_iff_eq] at hmod_b
    have hdvd : pw.1 ∣ 2 * k + 1 := Nat.dvd_of_mod_eq_zero hmod_b
    have hpw_ok : checkPrimEntry pw.1 pw.2 = true :=
      (List.all_eq_true.mp all_prim_valid) pw hpw_mem
    exact pp_of_dvd hdvd (by omega) (pseudoperfect_of_checkPrimEntry hpw_ok)
