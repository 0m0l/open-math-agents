import OMAReductions.R_oeis_a047802_R1

/-! Finite certificate for the small starting primes in A047802. The
admissible upper bounds use the values listed in the OEIS A047802 b-file
(OEIS Foundation, CC BY-SA 4.0), without assuming their minimality.
Contiguous support and decreasing exponents are from the merged reduction
by @marbin2050. The search enumerates extra exponents after removing one
copy of each prime in the support. -/

namespace OMA.P_oeis_a047802_R1_H1

open OMA.S_oeis_a047802 OMA.R_oeis_a047802_R1

private def primeBlock0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
private theorem primeBlock0_eq : primeBlock0 = (List.range' 0 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock1 : List ℕ := [37, 41, 43, 47, 53, 59, 61]
private theorem primeBlock1_eq : primeBlock1 = (List.range' 32 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock2 : List ℕ := [67, 71, 73, 79, 83, 89]
private theorem primeBlock2_eq : primeBlock2 = (List.range' 64 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock3 : List ℕ := [97, 101, 103, 107, 109, 113, 127]
private theorem primeBlock3_eq : primeBlock3 = (List.range' 96 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock4 : List ℕ := [131, 137, 139, 149, 151, 157]
private theorem primeBlock4_eq : primeBlock4 = (List.range' 128 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock5 : List ℕ := [163, 167, 173, 179, 181, 191]
private theorem primeBlock5_eq : primeBlock5 = (List.range' 160 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock6 : List ℕ := [193, 197, 199, 211, 223]
private theorem primeBlock6_eq : primeBlock6 = (List.range' 192 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock7 : List ℕ := [227, 229, 233, 239, 241, 251]
private theorem primeBlock7_eq : primeBlock7 = (List.range' 224 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock8 : List ℕ := [257, 263, 269, 271, 277, 281, 283]
private theorem primeBlock8_eq : primeBlock8 = (List.range' 256 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock9 : List ℕ := [293, 307, 311, 313, 317]
private theorem primeBlock9_eq : primeBlock9 = (List.range' 288 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock10 : List ℕ := [331, 337, 347, 349]
private theorem primeBlock10_eq : primeBlock10 = (List.range' 320 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock11 : List ℕ := [353, 359, 367, 373, 379, 383]
private theorem primeBlock11_eq : primeBlock11 = (List.range' 352 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock12 : List ℕ := [389, 397, 401, 409]
private theorem primeBlock12_eq : primeBlock12 = (List.range' 384 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock13 : List ℕ := [419, 421, 431, 433, 439, 443]
private theorem primeBlock13_eq : primeBlock13 = (List.range' 416 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock14 : List ℕ := [449, 457, 461, 463, 467, 479]
private theorem primeBlock14_eq : primeBlock14 = (List.range' 448 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock15 : List ℕ := [487, 491, 499, 503, 509]
private theorem primeBlock15_eq : primeBlock15 = (List.range' 480 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock16 : List ℕ := [521, 523, 541]
private theorem primeBlock16_eq : primeBlock16 = (List.range' 512 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock17 : List ℕ := [547, 557, 563, 569, 571]
private theorem primeBlock17_eq : primeBlock17 = (List.range' 544 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock18 : List ℕ := [577, 587, 593, 599, 601, 607]
private theorem primeBlock18_eq : primeBlock18 = (List.range' 576 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock19 : List ℕ := [613, 617, 619, 631]
private theorem primeBlock19_eq : primeBlock19 = (List.range' 608 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock20 : List ℕ := [641, 643, 647, 653, 659, 661]
private theorem primeBlock20_eq : primeBlock20 = (List.range' 640 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock21 : List ℕ := [673, 677, 683, 691, 701]
private theorem primeBlock21_eq : primeBlock21 = (List.range' 672 32).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeBlock22 : List ℕ := [709, 719, 727, 733]
private theorem primeBlock22_eq : primeBlock22 = (List.range' 704 30).filter (fun p => decide p.Prime) := by
  decide +kernel

private def primeTable : List ℕ :=
  primeBlock0 ++ primeBlock1 ++ primeBlock2 ++ primeBlock3 ++ primeBlock4 ++ primeBlock5 ++ primeBlock6 ++ primeBlock7 ++ primeBlock8 ++ primeBlock9 ++ primeBlock10 ++ primeBlock11 ++ primeBlock12 ++ primeBlock13 ++ primeBlock14 ++ primeBlock15 ++ primeBlock16 ++ primeBlock17 ++ primeBlock18 ++ primeBlock19 ++ primeBlock20 ++ primeBlock21 ++ primeBlock22

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem primeTable_eq : primeTable = (List.range 734).filter (fun p => decide p.Prime) := by
  unfold primeTable
  rw [primeBlock0_eq, primeBlock1_eq, primeBlock2_eq, primeBlock3_eq, primeBlock4_eq, primeBlock5_eq, primeBlock6_eq, primeBlock7_eq, primeBlock8_eq, primeBlock9_eq, primeBlock10_eq, primeBlock11_eq, primeBlock12_eq, primeBlock13_eq, primeBlock14_eq, primeBlock15_eq, primeBlock16_eq, primeBlock17_eq, primeBlock18_eq, primeBlock19_eq, primeBlock20_eq, primeBlock21_eq, primeBlock22_eq]
  simp only [← List.filter_append, List.range_eq_range']
  apply congrArg (List.filter (fun p : ℕ => decide p.Prime))
  decide +kernel

private def primes (y z : ℕ) : List ℕ :=
  if z < 734 then primeTable.filter (fun p => decide (y ≤ p ∧ p ≤ z))
  else (List.range' y (z + 1 - y)).filter (fun p => decide p.Prime)

private lemma mem_primes {y z p : ℕ} : p ∈ primes y z ↔ y ≤ p ∧ p ≤ z ∧ p.Prime := by
  unfold primes
  split
  · rename_i hz
    rw [primeTable_eq]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, hp⟩, h⟩
      exact ⟨h.1, h.2, hp⟩
    · rintro ⟨h₁, h₂, hp⟩
      exact ⟨⟨h₂.trans_lt hz, hp⟩, h₁, h₂⟩
  · simp only [List.mem_filter, List.mem_range', decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hp⟩
      simp only [one_mul] at hp ⊢
      exact ⟨by omega, by omega, hp⟩
    · rintro ⟨hy, hz, hp⟩
      exact ⟨⟨p - y, by omega, by omega⟩, hp⟩

private lemma primes_sorted (y z : ℕ) : (primes y z).Pairwise (· < ·) := by
  unfold primes
  split
  · rw [primeTable_eq]
    exact (List.Pairwise.filter _ List.pairwise_lt_range).filter _
  · exact List.Pairwise.filter _ (List.pairwise_lt_range')

private lemma primes_nodup (y z : ℕ) : (primes y z).Nodup :=
  (primes_sorted y z).imp fun h => ne_of_lt h

private def number (L : List ℕ) (e : ℕ → ℕ) : ℕ := (L.map fun p => p ^ e p).prod

private def powerSum (p k : ℕ) : ℕ := ((List.range (k + 1)).map fun j => p ^ j).sum

private def weight (L : List ℕ) (e : ℕ → ℕ) : ℕ := (L.map fun p => powerSum p (e p)).prod

private lemma prime_dvd_number {L : List ℕ} (hL : ∀ p ∈ L, p.Prime)
    {e : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (hd : p ∣ number L e) : p ∈ L := by
  induction L with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons q L ih =>
    change p ∣ q ^ e q * number L e at hd
    rcases hp.dvd_mul.mp hd with h | h
    · have hq := hL q (by simp)
      have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
      exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hL r (by simp [hr])) h))

private lemma number_pos {L : List ℕ} (hL : ∀ p ∈ L, p.Prime) (e : ℕ → ℕ) :
    0 < number L e := by
  induction L with
  | nil => simp [number]
  | cons p L ih =>
    change 0 < p ^ e p * number L e
    exact Nat.mul_pos (pow_pos (hL p (by simp)).pos _) (ih (fun q hq => hL q (by simp [hq])))

private lemma sigma_number {L : List ℕ} (hd : L.Nodup) (hL : ∀ p ∈ L, p.Prime)
    (e : ℕ → ℕ) : ArithmeticFunction.sigma 1 (number L e) = weight L e := by
  induction L with
  | nil => simp [number, weight]
  | cons p L ih =>
    obtain ⟨hpL, hnd⟩ := List.nodup_cons.mp hd
    have hp := hL p (by simp)
    have hp' : ∀ q ∈ L, q.Prime := fun q hq => hL q (by simp [hq])
    have hc : p.Coprime (number L e) := hp.coprime_iff_not_dvd.mpr
      (fun h => hpL (prime_dvd_number hp' hp h))
    change ArithmeticFunction.sigma 1 (p ^ e p * number L e) = powerSum p (e p) * weight L e
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
      ih hnd hp', ArithmeticFunction.sigma_one_apply_prime_pow hp]
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    rfl

private lemma number_congr {L : List ℕ} {e f : ℕ → ℕ} (h : ∀ p ∈ L, e p = f p) :
    number L e = number L f := by
  unfold number
  congr 1
  exact List.map_congr_left fun p hp => congrArg (p ^ ·) (h p hp)

private lemma number_succ (L : List ℕ) (e : ℕ → ℕ) :
    number L (fun p => e p + 1) = number L (fun _ => 1) * number L e := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change p ^ (e p + 1) * number L (fun p => e p + 1) = (p ^ 1 * number L (fun _ => 1)) * (p ^ e p * number L e)
    rw [ih, pow_succ, pow_one]
    ring

private lemma prime_pow_le_number {p : ℕ} {L : List ℕ} (hp : p ∈ L)
    (hL : ∀ q ∈ L, q.Prime) (e : ℕ → ℕ) : p ^ e p ≤ number L e := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    change p ^ e p ≤ q ^ e q * number L e
    have hp' : ∀ r ∈ L, r.Prime := fun r hr => hL r (by simp [hr])
    rcases List.mem_cons.mp hp with rfl | hm
    · simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p ^ e p) (number_pos hp' e)
    · exact (ih hm hp').trans (Nat.le_mul_of_pos_left _ (pow_pos (hL q (by simp)).pos _))

/-- Pairs of the extra-factor product and the full divisor sum. The budget
shrinks by the extra factor, and the next exponent is at most the last. -/
private def search (y : ℕ) : List ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => [(1, 1)]
  | L@(_ :: _), _, 0 => if y ∈ L then [] else [(1, weight L (fun _ => 1))]
  | p :: ps, budget, top + 1 => (List.range (top + 2)).flatMap fun e =>
      if p ^ e ≤ budget ∧ (p = y → 2 ≤ e) then
        (search y ps (budget / p ^ e) e).map fun t => (p ^ e * t.1, powerSum p (e + 1) * t.2)
      else []

private lemma search_complete (y : ℕ) (L : List ℕ) (e : ℕ → ℕ) (budget top : ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hb : number L e ≤ budget)
    (hm : ∀ p ∈ L, e p ≤ top)
    (ho : L.Pairwise fun p q => e q ≤ e p)
    (hy : ∀ p ∈ L, p = y → 2 ≤ e p) :
    (number L e, weight L (fun p => e p + 1)) ∈ search y L budget top := by
  induction L generalizing budget top with
  | nil => simp [number, weight, search]
  | cons p ps ih =>
    cases top with
    | zero =>
      have hn : y ∉ p :: ps := by
        intro h
        have := hy y h rfl
        have := hm y h
        omega
      have he : ∀ q ∈ p :: ps, e q = 0 := fun q hq => Nat.eq_zero_of_le_zero (hm q hq)
      have hn1 : number (p :: ps) e = 1 := by
        rw [number_congr (f := fun _ => 0) he]
        simp [number]
      have hs : weight (p :: ps) (fun q => e q + 1) = weight (p :: ps) (fun _ => 1) := by
        unfold weight
        congr 1
        exact List.map_congr_left fun q hq => by simp only [he q hq, Nat.zero_add]
      simp [search, hn, hn1, hs]
    | succ top =>
      change (p ^ e p * number ps e, powerSum p (e p + 1) * weight ps (fun q => e q + 1)) ∈
        (List.range (top + 2)).flatMap _
      apply List.mem_flatMap.mpr
      refine ⟨e p, List.mem_range.mpr (by have := hm p (by simp); omega), ?_⟩
      have hpb := prime_pow_le_number (List.mem_cons_self (a := p) (l := ps)) hL e |>.trans hb
      have hsp : p.Prime := hL p (by simp)
      have hpp : 0 < p ^ e p := pow_pos hsp.pos _
      rw [if_pos ⟨hpb, hy p (by simp)⟩]
      apply List.mem_map.mpr
      refine ⟨(number ps e, weight ps (fun q => e q + 1)), ?_, rfl⟩
      exact ih _ _ (fun q hq => hL q (by simp [hq])) (Nat.le_div_iff_mul_le hpp |>.mpr
        (by simpa only [number, List.map_cons, List.prod_cons, Nat.mul_comm] using hb))
        (List.pairwise_cons.mp ho).1 (List.pairwise_cons.mp ho).2 (fun q hq => hy q (by simp [hq]))

private def start (i : ℕ) : ℕ := [2,3,5,7,11,13,17,19,23].getD i 0
private def low (i : ℕ) : ℕ := [2,0,22,60,126,198,336,478,676].getD i 0
private def high (i : ℕ) : ℕ := [5,0,31,73,149,233,367,521,733].getD i 0
private def boundEnd (i : ℕ) : ℕ := [3,0,29,67,137,227,349,499,709].getD i 0
private def squaredEnd (i : ℕ) : ℕ := [2,0,5,11,13,17,23,29,31].getD i 0
private def profile (i p : ℕ) : ℕ := if p ≤ squaredEnd i then 2 else 1
private def bound (i : ℕ) : ℕ := number (primes (start i) (boundEnd i)) (profile i)
private def cap (i z : ℕ) : ℕ := bound i / number (primes (start i) z) (fun _ => 1)

private def eulerTop (y z : ℕ) : Prop :=
  number (primes y z) (fun _ => 1) ≤ 2 * ((primes y z).map (fun p => p - 1)).prod

private def squarefreeBottom (y z : ℕ) : Prop :=
  2 * number (primes y z) (fun _ => 1) < ((primes y z).map (fun p => p + 1)).prod

private def cert (i : ℕ) : Prop :=
  2 * bound i < weight (primes (start i) (boundEnd i)) (profile i) ∧
  eulerTop (start i) (low i) ∧ squarefreeBottom (start i) (high i) ∧
  (primes (low i + 1) (high i)).all (fun z =>
    let L := primes (start i) z
    let B := number L (fun _ => 1)
    let budget := bound i / B
    (search (start i) L budget (Nat.log 2 budget)).all (fun t => decide (t.2 ≤ 2 * (B * t.1)))) = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certificates (i : Fin 9) (hne : i.val ≠ 1) : cert i.val := by
  fin_cases i <;> first | exact (hne rfl).elim | (unfold cert eulerTop squarefreeBottom; decide +kernel)

private lemma nth_eq_start (i : Fin 9) : Nat.nth Nat.Prime i.val = start i.val := by
  have p : (start i.val).Prime := by fin_cases i <;> decide +kernel
  have h : Nat.count Nat.Prime (start i.val) = i.val := by fin_cases i <;> decide +kernel
  simpa only [h] using Nat.nth_count p

private lemma nth_9 : Nat.nth Nat.Prime 9 = 29 := by
  have h : Nat.count Nat.Prime 29 = 9 := by decide +kernel
  simpa only [h] using Nat.nth_count (by decide : Nat.Prime 29)

private lemma primes_toFinset (y z : ℕ) :
    (primes y z).toFinset = (Finset.Icc y z).filter Nat.Prime := by
  ext p
  simp only [List.mem_toFinset, mem_primes, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma eulerTop_sound {y z : ℕ} (h : eulerTop y z) :
    (∏ p ∈ ((Finset.Icc y z).filter Nat.Prime), (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 := by
  let P := (Finset.Icc y z).filter Nat.Prime
  have pprime (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  have hpos : (0 : ℚ) < ∏ p ∈ P, ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (pprime p hp).two_le
    exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  change (∏ p ∈ P, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2
  rw [Finset.prod_div_distrib]
  apply (div_le_iff₀ hpos).mpr
  have hn : (∏ p ∈ P, p) ≤ 2 * ∏ p ∈ P, (p - 1) := by
    dsimp only [P]
    rw [← primes_toFinset, List.prod_toFinset _ (primes_nodup _ _), List.prod_toFinset _ (primes_nodup _ _)]
    simpa [eulerTop, number] using h
  have hd : (∏ p ∈ P, (↑(p - 1) : ℚ)) = ∏ p ∈ P, ((p : ℚ) - 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    exact_mod_cast (Nat.cast_sub (R := ℚ) (pprime p hp).one_le : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1)
  have hc : (↑(∏ p ∈ P, p) : ℚ) ≤ (↑(2 * ∏ p ∈ P, (p - 1)) : ℚ) := by exact_mod_cast hn
  push_cast at hc
  rw [hd] at hc
  exact hc

private lemma squarefreeBottom_sound {y z : ℕ} (h : squarefreeBottom y z) :
    2 < (∏ p ∈ ((Finset.Icc y z).filter Nat.Prime), (1 + 1 / (p : ℚ))) := by
  let P := (Finset.Icc y z).filter Nat.Prime
  have pprime (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  have hp0 (p : ℕ) (hp : p ∈ P) : (0 : ℚ) < p := by exact_mod_cast (pprime p hp).pos
  change 2 < (∏ p ∈ P, (1 + 1 / (p : ℚ)))
  have he : (∏ p ∈ P, (1 + 1 / (p : ℚ))) = ∏ p ∈ P, ((p : ℚ) + 1) / p := by
    apply Finset.prod_congr rfl
    intro p hp
    field_simp [ne_of_gt (hp0 p hp)]
  rw [he, Finset.prod_div_distrib]
  apply (lt_div_iff₀ (Finset.prod_pos hp0)).mpr
  have hn : 2 * (∏ p ∈ P, p) < ∏ p ∈ P, (p + 1) := by
    dsimp only [P]
    rw [← primes_toFinset, List.prod_toFinset _ (primes_nodup _ _), List.prod_toFinset _ (primes_nodup _ _)]
    simpa [squarefreeBottom, number] using h
  have hc : (↑(2 * (∏ p ∈ P, p)) : ℚ) < (↑(∏ p ∈ P, (p + 1)) : ℚ) := by exact_mod_cast hn
  push_cast at hc
  exact hc

private theorem small_cases (n : ℕ) (hne : n ≠ 1) (hlt : Nat.nth Nat.Prime n < 29)
    (p : ℕ) (hp : p.Prime) (hcube : p ^ 3 ∣ a n) : False := by
  have hn : n < 9 := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (nth_9.symm ▸ hlt)
  let i : Fin 9 := ⟨n, hn⟩
  have hs : Nat.nth Nat.Prime n = start n := nth_eq_start i
  have hdata := certificates i hne
  change cert n at hdata
  obtain ⟨hbw, hlo, hhi, hcert⟩ := hdata
  have hwPrime : ∀ q ∈ primes (start n) (boundEnd n), q.Prime := fun _ h => (mem_primes.mp h).2.2
  have hwpos : 0 < bound n := number_pos hwPrime _
  rw [← sigma_number (primes_nodup _ _) hwPrime] at hbw
  have hN := a_isMinimal n
  rw [hs] at hN
  have hNB : a n ≤ bound n := hN.2.2.2 _ hwpos ((abundant_iff hwpos).mp hbw)
    (fun q hq hqd => (mem_primes.mp (prime_dvd_number hwPrime hq hqd)).1)
  obtain ⟨hpos, hab, havoid⟩ := a_spec n
  have hycube := first_allowed_prime_cube n (a n) hpos hab havoid (a_minimal n) hp hcube
  rw [hs] at hycube
  obtain ⟨Z, hZ, hZd, hmax⟩ := exists_largest_prime hN
  have hZlo : low n < Z := lower_support_of_F_le_two hN hmax (eulerTop_sound hlo)
  have hZhi : Z ≤ high n := upper_support_of_H_gt_two hN (squarefreeBottom_sound hhi) Z hZ hZd
  let L := primes (start n) Z
  have hL : ∀ q ∈ L, q.Prime := fun _ h => (mem_primes.mp h).2.2
  have hset : L.toFinset = (a n).primeFactors := by
    ext q
    rw [List.mem_toFinset, mem_primes]
    constructor
    · rintro ⟨hqlo, hqhi, hq⟩
      exact hq.mem_primeFactors (support_segment hN hq hZ hZd hqlo hqhi) hpos.ne'
    · intro hq
      have hqP := Nat.prime_of_mem_primeFactors hq
      have hqD := Nat.dvd_of_mem_primeFactors hq
      exact ⟨hN.2.2.1 _ hqP hqD, hmax _ hqP hqD, hqP⟩
  have hfac : number L (a n).factorization = a n := by
    unfold number
    rw [← List.prod_toFinset _ (primes_nodup _ _ : L.Nodup), hset,
      ← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hpos.ne']
  let e (q : ℕ) := (a n).factorization q - 1
  have hfull (q : ℕ) (hq : q ∈ L) : e q + 1 = (a n).factorization q := by
    have hqm : q ∈ (a n).primeFactors := hset ▸ List.mem_toFinset.mpr hq
    have hqd := Nat.dvd_of_mem_primeFactors hqm
    exact Nat.sub_add_cancel (((hL q hq).dvd_iff_one_le_factorization hpos.ne').mp hqd)
  have hrep : number L (fun q => e q + 1) = a n := (number_congr hfull).trans hfac
  have hproduct : number L (fun _ => 1) * number L e = a n := (number_succ L e).symm.trans hrep
  have hbudget : number L e ≤ cap n Z := by
    apply (Nat.le_div_iff_mul_le (number_pos hL _)).mpr
    rw [Nat.mul_comm, hproduct]
    exact hNB
  have htop : ∀ q ∈ L, e q ≤ Nat.log 2 (cap n Z) := by
    intro q hq
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    exact (Nat.pow_le_pow_left (hL q hq).two_le _).trans ((prime_pow_le_number hq hL e).trans hbudget)
  have ford : L.Pairwise fun r s => e s ≤ e r := by
    apply List.Pairwise.imp_of_mem (l := L) _ (primes_sorted _ _)
    intro r s hr hs' hlt'
    exact Nat.sub_le_sub_right (ordered hN (hL r hr) (hL s hs') hlt' (mem_primes.mp hr).1) 1
  have hy : ∀ q ∈ L, q = start n → 2 ≤ e q := by
    intro q hq heq
    have hf := ((hL q hq).pow_dvd_iff_le_factorization (n := a n) hpos.ne').mp (heq.symm ▸ hycube)
    dsimp [e]
    omega
  have hmem := search_complete (start n) L e (cap n Z) (Nat.log 2 (cap n Z)) hL hbudget htop ford hy
  have hzRange : Z ∈ primes (low n + 1) (high n) := mem_primes.mpr ⟨hZlo, hZhi, hZ⟩
  have hgood := List.all_eq_true.mp hcert Z hzRange
  have hchecked := (List.all_eq_true.mp hgood) _ hmem
  have hnr := of_decide_eq_true hchecked
  change weight L (fun q => e q + 1) ≤ 2 * (number L (fun _ => 1) * number L e) at hnr
  rw [← sigma_number (primes_nodup _ _) hL, hrep, hproduct] at hnr
  exact (not_lt_of_ge hnr) hab

end OMA.P_oeis_a047802_R1_H1

theorem OMA.solution : OMA.R_oeis_a047802_R1.H1 := by
  intro n hn hy p hp bad
  exact OMA.P_oeis_a047802_R1_H1.small_cases n hn hy p hp bad
