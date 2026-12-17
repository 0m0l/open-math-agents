import OMAStatements.S_oeis_a376399

namespace OMA.S_oeis_a376399

open Finset

private theorem q0 {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    factorialLog (x * y) = factorialLog x + factorialLog y := by
  unfold factorialLog
  rw [Nat.factorization_mul hx hy]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ e f => Nat.add_mul e f _)

private theorem q1 {p e : ℕ} (hp : p.Prime) :
    factorialLog (p ^ e) = e * p.primeCounting.factorial := by
  unfold factorialLog
  rw [hp.factorization_pow, Finsupp.sum_single_index]
  simp

private theorem q2 {p : ℕ} (hp : p.Prime) :
    factorialLog p = p.primeCounting.factorial := by
  simpa only [pow_one, one_mul] using q1 (e := 1) hp

private theorem q3 (j e : ℕ) :
    factorialLog (Nat.nth Nat.Prime j ^ e) = e * (j + 1).factorial := by
  rw [q1 (Nat.prime_nth_prime j)]
  have hrank : (Nat.nth Nat.Prime j).primeCounting = j + 1 := by
    calc
      _ = (Nat.nth Nat.Prime j).primeCounting' + 1 := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
        simp [Nat.prime_nth_prime j]
      _ = _ := by rw [Nat.primeCounting'_nth_eq]
  rw [hrank]

private theorem q4 (e : ℕ → ℕ) (m : ℕ) :
    0 < ∏ j ∈ range m, Nat.nth Nat.Prime j ^ e j :=
  Finset.prod_pos fun j _ => pow_pos (Nat.prime_nth_prime j).pos _

private theorem q5 (e : ℕ → ℕ) (m : ℕ) :
    factorialLog (∏ j ∈ range m, Nat.nth Nat.Prime j ^ e j) =
    ∑ j ∈ range m, e j * (j + 1).factorial := by
  induction m with
  | zero => simp [factorialLog]
  | succ m ih =>
    rw [prod_range_succ, sum_range_succ,
      q0 (q4 e m).ne' (pow_ne_zero _ (Nat.prime_nth_prime m).ne_zero),
      ih, q3]

private theorem q6 (n m : ℕ) :
    (∑ j ∈ range m, (n / (j + 1).factorial % (j + 2)) * (j + 1).factorial) +
      (n / (m + 1).factorial) * (m + 1).factorial = n := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (∑ j ∈ range m, (n / (j + 1).factorial % (j + 2)) * (j + 1).factorial) +
          ((n / (m + 1).factorial) % (m + 2) +
            (m + 2) * (n / (m + 1).factorial / (m + 2))) * (m + 1).factorial := by
        rw [sum_range_succ, Nat.factorial_succ (m + 1),
          mul_comm (m + 2) ((m + 1).factorial), ← Nat.div_div_eq_div_mul]
        ring
      _ = n := by rw [Nat.mod_add_div]; exact ih

private theorem q7 (n : ℕ) : 0 < factorialExp n := q4 _ _

private theorem q8 (n : ℕ) : factorialLog (factorialExp n) = n := by
  rw [factorialExp, q5]
  have hlt : n < (n + 1).factorial := (Nat.lt_succ_self n).trans_le (Nat.self_le_factorial _)
  simpa only [Nat.div_eq_of_lt hlt, zero_mul, add_zero] using q6 n n

private theorem q9 (s : ℕ) :
    0 < leastRepresentative s ∧ factorialLog (leastRepresentative s) = s := by
  have h : ∃ k, 0 < k ∧ factorialLog k = s := ⟨factorialExp s, q7 s, q8 s⟩
  rw [leastRepresentative, dif_pos h]
  exact Nat.find_spec h

private theorem q10 {s k : ℕ} (hk : 0 < k) (hs : factorialLog k = s) :
    leastRepresentative s ≤ k := by
  have h : ∃ k, 0 < k ∧ factorialLog k = s := ⟨k, hk, hs⟩
  rw [leastRepresentative, dif_pos h]
  exact Nat.find_min' h ⟨hk, hs⟩

private theorem q11 (i : ℕ) : 0 < a i := by
  cases i with
  | zero => simp [a]
  | succ i => exact (q9 _).1

private theorem q12 (i : ℕ) : factorialLog (a (i + 1)) = a i + factorialLog (a i) :=
  (q9 _).2

private theorem q13 (i : ℕ) :
    factorialLog (a i * factorialExp (a i)) = a i + factorialLog (a i) := by
  rw [q0 (q11 i).ne' (q7 (a i)).ne', q8, add_comm]

private theorem q14 {i j : ℕ} (h : j ≤ i) : productVariant i j = a j := by
  cases j with
  | zero => rfl
  | succ j => simp [productVariant, show j < i by omega]

private theorem q15 (i : ℕ) : productVariant i (i + 1) = a i * factorialExp (a i) := by
  simp [productVariant]

private theorem q16 (i j : ℕ) : 0 < productVariant i j := by
  cases j with
  | zero => simp [productVariant]
  | succ j =>
    by_cases hpre : j < i
    · simpa [productVariant, hpre] using q11 (j + 1)
    · by_cases heq : j = i
      · simp [productVariant, heq, Nat.mul_pos (q11 i) (q7 (a i))]
      · rw [productVariant, if_neg hpre, if_neg heq]
        exact (q9 _).1

private theorem q17 (i j : ℕ) :
    factorialLog (productVariant i (j + 1)) =
      productVariant i j + factorialLog (productVariant i j) := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [q14 (show j + 1 ≤ i by omega), q14 h.le, q12]
  · rw [q15, q14 (le_refl _), q13]
  · rw [productVariant, if_neg (by omega), if_neg (by omega)]
    exact (q9 _).2

private theorem q18 (i j : ℕ) :
    factorialLog (productVariant i j) = ∑ k ∈ range j, productVariant i k := by
  induction j with
  | zero => simp [productVariant, factorialLog]
  | succ j ih => rw [q17, sum_range_succ, ← ih, add_comm]

private theorem q19 {i : ℕ}
    (h : productVariant i (i + 1) ≠ a (i + 1)) : IsVariant (productVariant i) := by
  refine ⟨rfl, fun j => ⟨q16 i j, q18 i j⟩, i + 1, ?_, ?_⟩
  · intro j hj
    exact q14 (by omega)
  · apply lt_of_le_of_ne _ (Ne.symm h)
    change leastRepresentative (a i + factorialLog (a i)) ≤ productVariant i (i + 1)
    rw [q15]
    exact q10 (Nat.mul_pos (q11 i) (q7 (a i))) (q13 i)

/-- Replacing an entire prime power by a smaller representative rules it out
as a divisor of any least representative. -/
private theorem q20 {s p e q : ℕ} (hp : p.Prime)
    (hq : 0 < q) (hsmall : q < p ^ e) (hlog : factorialLog q = factorialLog (p ^ e)) :
    (leastRepresentative s).factorization p < e := by
  by_contra! hexp
  have hpos := (q9 s).1
  obtain ⟨m, hm⟩ := (hp.pow_dvd_iff_le_factorization hpos.ne').2 hexp
  have hmpos : 0 < m := by
    by_contra! hz
    have : m = 0 := by omega
    simp [this] at hm
    exact hpos.ne' hm
  have hsame : factorialLog (q * m) = s := by
    rw [q0 hq.ne' hmpos.ne', hlog,
      ← q0 (pow_ne_zero _ hp.ne_zero) hmpos.ne', ← hm]
    exact (q9 s).2
  have hle := q10 (Nat.mul_pos hq hmpos) hsame
  have hlt := Nat.mul_lt_mul_of_pos_right hsmall hmpos
  omega

private theorem q21 (i : ℕ) :
    (a i).factorization 2 < 2 ∧ (a i).factorization 3 < 3 ∧ (a i).factorization 5 < 4 := by
  cases i with
  | zero => simp [a]
  | succ i =>
    change (leastRepresentative _).factorization 2 < 2 ∧
      (leastRepresentative _).factorization 3 < 3 ∧
      (leastRepresentative _).factorization 5 < 4
    refine ⟨q20 (p := 2) (e := 2) (q := 3) (by decide) (by decide)
        (by decide) ?_,
      q20 (p := 3) (e := 3) (q := 5) (by decide) (by decide)
        (by decide) ?_,
      q20 (p := 5) (e := 4) (q := 7) (by decide) (by decide)
        (by decide) ?_⟩
    · rw [q2 Nat.prime_three, q1 Nat.prime_two]
      decide
    · rw [q2 Nat.prime_five, q1 Nat.prime_three]
      decide
    · rw [q2 (by decide : Nat.Prime 7), q1 Nat.prime_five]
      decide

/-- In the logarithm modulo 4!, contributions from rank 4 onward vanish. -/
private theorem q22 (n : ℕ) :
    (factorialLog n : ZMod 24) =
    (n.factorization 2 : ZMod 24) + 2 * (n.factorization 3 : ZMod 24) +
      6 * (n.factorization 5 : ZMod 24) := by
  let small : Finset ℕ := {2, 3, 5}
  let supp := n.factorization.support
  let term (p : ℕ) : ZMod 24 :=
    (n.factorization p : ZMod 24) * (p.primeCounting.factorial : ZMod 24)
  have hs : ∑ p ∈ supp, term p = ∑ p ∈ supp ∪ small, term p := by
    apply sum_subset subset_union_left
    intro p _ hp
    have hz := Finsupp.notMem_support_iff.mp hp
    simp [term, hz]
  have ht : ∑ p ∈ small, term p = ∑ p ∈ supp ∪ small, term p := by
    apply sum_subset subset_union_right
    intro p hp hn
    have hps : p ∈ supp := (mem_union.mp hp).resolve_right hn
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hps).1
    have h7 : 7 ≤ p := by
      by_contra! hlt
      have hsmall : ∀ q : Fin 7, q.val.Prime → q.val ∈ small := by decide
      exact hn (hsmall ⟨p, hlt⟩ hprime)
    have hrank : 4 ≤ p.primeCounting :=
      (show 4 ≤ Nat.primeCounting 7 by decide).trans (Nat.monotone_primeCounting h7)
    have hz : (p.primeCounting.factorial : ZMod 24) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.factorial_dvd_factorial hrank)
    simp [term, hz]
  have hcast : (factorialLog n : ZMod 24) = ∑ p ∈ supp, term p := by
    simp [factorialLog, Finsupp.sum, supp, term, Nat.cast_sum]
  rw [hcast, hs, ← ht]
  have h2 : Nat.primeCounting 2 = 1 := by decide
  have h3 : Nat.primeCounting 3 = 2 := by decide
  have h5 : Nat.primeCounting 5 = 3 := by decide
  simp [small, term, h2, h3, h5, Nat.factorial_succ, mul_comm, add_assoc]

private theorem q23 (N : ℕ) :
    ∃ i ≥ N, productVariant i (i + 1) ≠ a (i + 1) := by
  classical
  by_contra! h
  have hle (i p : ℕ) (hi : N ≤ i) :
      (a i).factorization p ≤ (a (i + 1)).factorization p := by
    rw [← h i hi, q15]
    exact Nat.factorization_le_factorization_mul_left (q7 (a i)).ne' p
  let score (i : ℕ) :=
    (a i).factorization 2 + (a i).factorization 3 + (a i).factorization 5
  have hbound (i : ℕ) : score i ≤ 6 := by
    obtain ⟨h2, h3, h5⟩ := q21 i
    dsimp [score]
    omega
  let Attained (s : ℕ) := ∃ i ≥ N, score i = s
  have hmax := Nat.findGreatest_spec (P := Attained) (hbound N) ⟨N, le_rfl, rfl⟩
  obtain ⟨i, hi, hscore⟩ := hmax
  have hscore' : score (i + 1) ≤ score i := by
    rw [hscore]
    exact Nat.le_findGreatest (P := Attained) (hbound (i + 1)) ⟨i + 1, by omega, rfl⟩
  have h2 := hle i 2 hi
  have h3 := hle i 3 hi
  have h5 := hle i 5 hi
  dsimp [score] at hscore'
  have e2 : (a (i + 1)).factorization 2 = (a i).factorization 2 := by omega
  have e3 : (a (i + 1)).factorization 3 = (a i).factorization 3 := by omega
  have e5 : (a (i + 1)).factorization 5 = (a i).factorization 5 := by omega
  have hlogs : (factorialLog (a (i + 1)) : ZMod 24) = (factorialLog (a i) : ZMod 24) := by
    rw [q22, q22, e2, e3, e5]
  rw [q12, Nat.cast_add, add_eq_right] at hlogs
  have hdvd : 24 ∣ a i := (ZMod.natCast_eq_zero_iff _ _).1 hlogs
  have h4 : 2 ^ 2 ∣ a i := dvd_trans (by decide : 2 ^ 2 ∣ 24) hdvd
  have hexp := (Nat.prime_two.pow_dvd_iff_le_factorization (q11 i).ne').1 h4
  exact (q21 i).1.not_ge hexp

private theorem q24 :
    {b : ℕ → ℕ | IsVariant b ∧ ∃ i ≥ 4, b = productVariant i}.Infinite := by
  let good : Set ℕ := {i | 4 ≤ i ∧ productVariant i (i + 1) ≠ a (i + 1)}
  have hinf : good.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨N, hN⟩
    obtain ⟨i, hi, hd⟩ := q23 (max 4 (N + 1))
    have hg : i ∈ good := ⟨(le_max_left _ _).trans hi, hd⟩
    have hle := hN hg
    have hge := (le_max_right 4 (N + 1)).trans hi
    change i ≤ N at hle
    omega
  have hordered {i j : ℕ} (hi : i ∈ good) (hij : i < j) :
      productVariant i ≠ productVariant j := by
    intro hseq
    exact hi.2 ((congrFun hseq (i + 1)).trans (q14 (by omega)))
  have hinj : Set.InjOn productVariant good := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hordered hi hij heq).elim
    · exact hij
    · exact (hordered hj hij heq.symm).elim
  apply (hinf.image hinj).mono
  rintro b ⟨i, hi, rfl⟩
  exact ⟨q19 hi.2, i, hi.1, rfl⟩

end OMA.S_oeis_a376399

theorem OMA.solution : type_of% @OMA.S_oeis_a376399.main := by
  refine ⟨OMA.S_oeis_a376399.q24.mono ?_, ?_⟩
  · intro b hb
    exact hb.1
  · intro i _ h
    exact OMA.S_oeis_a376399.q19 h
