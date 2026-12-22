import OMAReductions.R_oeis_a067603_R1

-- Credit: @sturdy4days
-- The largest witness is the consecutive prime pair 17519, 17539.
namespace A067603Finite

open OMA.S_oeis_a067603

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a269043.R1.H1.lean#L62-L89 (via LTS Wiki)
private theorem primeTable_nth_filter_range (n i : ℕ)
    (hi : i < ((List.range n).filter (fun p => decide p.Prime)).length) :
    ((List.range n).filter (fun p => decide p.Prime))[i] = Nat.nth Nat.Prime i := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    by_cases hp : n.Prime
    · have he : (List.range (n + 1)).filter (fun p => decide p.Prime) =
          (List.range n).filter (fun p => decide p.Prime) ++ [n] := by
        rw [List.range_succ, List.filter_append]
        simp [hp]
      rw [List.getElem_of_eq he]
      by_cases hj : i < ((List.range n).filter (fun p => decide p.Prime)).length
      · rw [List.getElem_append_left hj, ih hj]
      · have hi' : i = ((List.range n).filter (fun p => decide p.Prime)).length := by
          rw [he, List.length_append] at hi
          simp only [List.length_singleton] at hi
          omega
        subst i
        rw [List.getElem_append_right (Nat.le_refl _)]
        simpa only [Nat.sub_self, List.getElem_cons_zero, ← List.countP_eq_length_filter, Nat.count]
          using (Nat.nth_count hp).symm
    · have he : (List.range (n + 1)).filter (fun p => decide p.Prime) =
          (List.range n).filter (fun p => decide p.Prime) := by
        rw [List.range_succ, List.filter_append]
        simp [hp]
      rw [List.getElem_of_eq he]
      exact ih _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a269043.R1.H1.lean#L7-L10 (via LTS Wiki)
private def primeTableSmallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
    151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a269043.R1.H1.lean#L12-L17 (via LTS Wiki)
set_option maxRecDepth 2048 in
private theorem primeTableSmallPrimes_spec (p : ℕ) :
    p ∈ primeTableSmallPrimes ↔ p < 224 ∧ p.Prime := by
  have h : primeTableSmallPrimes = (List.range 224).filter (fun n => decide n.Prime) := by
    decide +kernel
  simp [h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a269043.R1.H1.lean#L20-L21 (via LTS Wiki)
private def primeTableSmallPrimeProduct : ℕ :=
  367009731827331916465034565550136732339800312955331782619462457039988073311157667212930

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a269043.R1.H1.lean#L23-L25 (via LTS Wiki)
private theorem primeTableSmallPrimeProduct_eq :
    primeTableSmallPrimeProduct = primeTableSmallPrimes.prod := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a269043.R1.H1.lean#L27-L28 (via LTS Wiki)
private def primeTableTest (n : ℕ) : Bool :=
  if n < 224 then primeTableSmallPrimes.contains n else n.gcd primeTableSmallPrimeProduct == 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/proofs/oeis-a269043.R1.H1.lean#L30-L48 (via LTS Wiki)
private theorem primeTableTest_spec (n : ℕ) (hn : n < 50000) : primeTableTest n = true ↔ n.Prime := by
  by_cases hsmall : n < 224
  · simp [primeTableTest, hsmall, primeTableSmallPrimes_spec]
  · rw [primeTableTest, if_neg hsmall, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
    refine ⟨fun h => Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, fun hp => ?_⟩
    · intro m hm hms hmn
      have hp := Nat.minFac_prime (n := m) (by omega)
      have hpd : m.minFac ∣ n := (Nat.minFac_dvd m).trans hmn
      have hps : m.minFac ≤ n.sqrt := (Nat.minFac_le (by omega)).trans hms
      have hs : n.sqrt < 224 := Nat.sqrt_lt.mpr (by omega)
      have hmprod : m.minFac ∣ primeTableSmallPrimeProduct := by
        rw [primeTableSmallPrimeProduct_eq]
        exact List.dvd_prod ((primeTableSmallPrimes_spec _).mpr ⟨hps.trans_lt hs, hp⟩)
      exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpd hmprod)
    · rw [hp.coprime_iff_not_dvd, primeTableSmallPrimeProduct_eq]
      intro h
      have hmem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
        (fun p hp' => Nat.prime_iff.mp ((primeTableSmallPrimes_spec p).mp hp').2) h
      exact hsmall ((primeTableSmallPrimes_spec n).mp hmem).1

private def primes : List ℕ := (List.range' 0 17540).filter primeTableTest

-- Adapted from LTS Wiki declaration 2098109 to the cutoff for these ten cases.
private theorem primes_eq : primes = (List.range 17540).filter (fun p => decide p.Prime) := by
  unfold primes
  rw [← List.range_eq_range']
  refine List.filter_congr (l := List.range 17540) fun p hp => ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact primeTableTest_spec p ((List.mem_range.mp hp).trans (by decide))

private theorem primes_nth (i : ℕ) (hi : i < primes.length) : primes[i] = Nat.nth Nat.Prime i := by
  rw [List.getElem_of_eq primes_eq]
  exact primeTable_nth_filter_range _ _ _

private def pairs : List (ℕ × ℕ) := primes.zip primes.tail

private theorem pair_at (i : ℕ) (hi : i < pairs.length) :
    pairs[i] = (nthPrime (i+1), nthPrime (i+2)) := by
  unfold pairs at hi ⊢
  rw [List.getElem_zip, List.getElem_tail]
  unfold nthPrime
  simp only [Nat.add_sub_cancel, show i + 2 - 1 = i + 1 by omega]
  exact Prod.ext (primes_nth i _) (primes_nth (i+1) _)

private def matched (n : ℕ) (x : ℕ × ℕ) : Bool :=
  (x.1 + 1).gcd (x.2 + 1) == 2 * n

private def certificate (n : ℕ) : Prop :=
  let i := pairs.findIdx (matched n)
  let x := pairs[i]!
  i < pairs.length ∧ x.2 - x.1 = 2 * n ∧ 2 * n ∣ x.1 + 1

private instance (n : ℕ) : Decidable (certificate n) := by unfold certificate; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem computed (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 10) : certificate n := by
  interval_cases n <;> decide +kernel

end A067603Finite

open OMA.S_oeis_a067603 A067603Finite in
theorem OMA.solution : OMA.R_oeis_a067603_R1.H1 := by
  intro n hn hn'
  let i := pairs.findIdx (matched n)
  obtain ⟨hi, hgap, hdvd⟩ := computed n hn hn'
  change i < pairs.length at hi
  have hpairs : pairs[i]! = (nthPrime (i+1), nthPrime (i+2)) := by
    rw [getElem!_pos pairs i hi, pair_at]
  change pairs[i]!.2 - pairs[i]!.1 = 2 * n at hgap
  change 2 * n ∣ pairs[i]!.1 + 1 at hdvd
  rw [hpairs] at hgap hdvd
  refine ⟨i+1, ⟨by omega, ?_, ?_⟩, hgap, hdvd⟩
  · have h : matched n pairs[i] = true := List.findIdx_getElem (w := hi)
    simpa [matched, pair_at] using h
  · intro j hj hji
    have hj' : j-1 < pairs.findIdx (matched n) := by change j-1 < i; omega
    have h := List.not_of_lt_findIdx hj'
    rw [pair_at] at h
    simpa [matched, Nat.sub_add_cancel hj, show j - 1 + 2 = j + 1 by omega] using h
