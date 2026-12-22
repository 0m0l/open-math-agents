import OMAReductions.R_oeis_a335226_R1

/-!
Proof of `OMA.R_oeis_a335226_R1.H1`: `22564 ∈ {m : ℕ | 1 ≤ m ∧ 2 * G (2 * m) < G (4 * m)}`,
certified via bounded trial division over primes `< 301` and kernel-checked Goldbach pair counts
`G 45128 = 293` and `G 90256 = 588`.
-/

open OMA.S_oeis_a335226

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by
  decide +kernel

private lemma smallPrimes_complete : ∀ p ∈ Finset.range 301, Nat.Prime p → p ∈ smallPrimes := by
  decide +kernel

private def isPrimeBool (n : ℕ) : Bool :=
  1 < n && smallPrimes.all (fun p => n < p * p || n % p != 0)

private lemma isPrimeBool_iff (n : ℕ) (hn : n ≤ 90256) :
    isPrimeBool n = true ↔ Nat.Prime n := by
  constructor
  · intro hb
    simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at hb
    rcases hb with ⟨hn1, hall⟩
    by_contra hnp
    let p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hdvd : p ∣ n := Nat.minFac_dvd n
    have hsq : p * p ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hp301 : p < 301 := by nlinarith
    have hmem : p ∈ smallPrimes := smallPrimes_complete p (Finset.mem_range.mpr hp301) hp
    rcases hall p hmem with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp.one_lt, fun p hmem => ?_⟩
    by_cases hlt : n < p * p
    · exact Or.inl hlt
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hp_p : Nat.Prime p := smallPrimes_prime p hmem
      rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | rfl
      · exact hp_p.ne_one rfl
      · have := hp.two_le
        nlinarith

private def countSpan (n base : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc =>
      let p := 2 * (base + d) + 3
      let acc' := if isPrimeBool p && isPrimeBool (n - p) then acc + 1 else acc
      countSpan n base d acc'

private lemma countSpan_acc (n base d acc : ℕ) :
    countSpan n base d acc = acc + countSpan n base d 0 := by
  induction d generalizing acc with
  | zero => simp [countSpan]
  | succ d ih =>
      simp only [countSpan]
      rw [ih, ih (acc := if isPrimeBool (2 * (base + d) + 3) &&
          isPrimeBool (n - (2 * (base + d) + 3)) then 1 else 0)]
      split_ifs <;> omega

private lemma countSpan_eq_filter (n base d : ℕ) :
    countSpan n base d 0 =
      ((Finset.range d).filter (fun j =>
        isPrimeBool (2 * (base + j) + 3) && isPrimeBool (n - (2 * (base + j) + 3)))).card := by
  induction d with
  | zero => simp [countSpan]
  | succ d ih =>
      rw [countSpan, countSpan_acc, ih, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), add_comm]
      · simp

private lemma countSpan_split (n base a b acc : ℕ) :
    countSpan n base (a + b) acc = countSpan n base a (countSpan n (base + a) b acc) := by
  induction b generalizing acc with
  | zero => simp [countSpan]
  | succ b ih =>
      rw [← add_assoc, countSpan, countSpan]
      simp only [Nat.add_assoc]
      exact ih _

private lemma G_eq_countSpan (q : ℕ) (hq1 : 1 ≤ q) (hq : 4 * q ≤ 90256) :
    G (4 * q) = countSpan (4 * q) 0 (q - 1) 0 := by
  rw [G, countSpan_eq_filter]
  refine Finset.card_bij (fun p _ => (p - 3) / 2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    rcases hp with ⟨hp_lt, hp_prime, hp_ne2, hq_prime, hq_ne2, hp_le⟩
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hqp2 : 2 ≤ 4 * q - p := hq_prime.two_le
    have hp_mod : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp_ne2
    have hp_ge3 : 3 ≤ p := by omega
    have hj_lt : (p - 3) / 2 < q - 1 := by omega
    have hp_eq : 2 * (0 + (p - 3) / 2) + 3 = p := by omega
    refine ⟨hj_lt, ?_⟩
    rw [hp_eq, Bool.and_eq_true, isPrimeBool_iff p (by omega), isPrimeBool_iff (4 * q - p) (by omega)]
    exact ⟨hp_prime, hq_prime⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter] at hp1 hp2
    have h1p := hp1.2.1.two_le
    have h2p := hp2.2.1.two_le
    have h1m : p1 % 2 = 1 := hp1.2.1.eq_two_or_odd.resolve_left hp1.2.2.1
    have h2m : p2 % 2 = 1 := hp2.2.1.eq_two_or_odd.resolve_left hp2.2.2.1
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true] at hj
    rcases hj with ⟨hj_lt, hp_bool, hq_bool⟩
    have hp_prime : Nat.Prime (2 * (0 + j) + 3) :=
      (isPrimeBool_iff (2 * (0 + j) + 3) (by omega)).mp hp_bool
    have hq_prime : Nat.Prime (4 * q - (2 * (0 + j) + 3)) :=
      (isPrimeBool_iff (4 * q - (2 * (0 + j) + 3)) (by omega)).mp hq_bool
    refine ⟨2 * (0 + j) + 3, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp_prime, by omega, hq_prime, by omega, by omega⟩

private lemma c45_0 : countSpan 45128 9281 2000 0 = 46 := by decide +kernel
private lemma c45_1 : countSpan 45128 7281 2000 46 = 100 := by decide +kernel
private lemma c45_2 : countSpan 45128 5281 2000 100 = 151 := by decide +kernel
private lemma c45_3 : countSpan 45128 3281 2000 151 = 204 := by decide +kernel
private lemma c45_4 : countSpan 45128 1281 2000 204 = 258 := by decide +kernel
private lemma c45_5 : countSpan 45128 0 1281 258 = 293 := by decide +kernel

private lemma count45_eq : countSpan 45128 0 11281 0 = 293 := by
  have h1 : countSpan 45128 0 11281 0 =
      countSpan 45128 0 9281 (countSpan 45128 9281 2000 0) :=
    countSpan_split 45128 0 9281 2000 0
  have h2 : countSpan 45128 0 9281 46 =
      countSpan 45128 0 7281 (countSpan 45128 7281 2000 46) :=
    countSpan_split 45128 0 7281 2000 46
  have h3 : countSpan 45128 0 7281 100 =
      countSpan 45128 0 5281 (countSpan 45128 5281 2000 100) :=
    countSpan_split 45128 0 5281 2000 100
  have h4 : countSpan 45128 0 5281 151 =
      countSpan 45128 0 3281 (countSpan 45128 3281 2000 151) :=
    countSpan_split 45128 0 3281 2000 151
  have h5 : countSpan 45128 0 3281 204 =
      countSpan 45128 0 1281 (countSpan 45128 1281 2000 204) :=
    countSpan_split 45128 0 1281 2000 204
  rw [h1, c45_0, h2, c45_1, h3, c45_2, h4, c45_3, h5, c45_4, c45_5]

private lemma c90_0 : countSpan 90256 20563 2000 0 = 53 := by decide +kernel
private lemma c90_1 : countSpan 90256 18563 2000 53 = 95 := by decide +kernel
private lemma c90_2 : countSpan 90256 16563 2000 95 = 144 := by decide +kernel
private lemma c90_3 : countSpan 90256 14563 2000 144 = 193 := by decide +kernel
private lemma c90_4 : countSpan 90256 12563 2000 193 = 243 := by decide +kernel
private lemma c90_5 : countSpan 90256 10563 2000 243 = 294 := by decide +kernel
private lemma c90_6 : countSpan 90256 8563 2000 294 = 335 := by decide +kernel
private lemma c90_7 : countSpan 90256 6563 2000 335 = 392 := by decide +kernel
private lemma c90_8 : countSpan 90256 4563 2000 392 = 453 := by decide +kernel
private lemma c90_9 : countSpan 90256 2563 2000 453 = 509 := by decide +kernel
private lemma c90_10 : countSpan 90256 563 2000 509 = 558 := by decide +kernel
private lemma c90_11 : countSpan 90256 0 563 558 = 588 := by decide +kernel

private lemma count90_eq : countSpan 90256 0 22563 0 = 588 := by
  have h1 := countSpan_split 90256 0 20563 2000 0
  have h2 := countSpan_split 90256 0 18563 2000 53
  have h3 := countSpan_split 90256 0 16563 2000 95
  have h4 := countSpan_split 90256 0 14563 2000 144
  have h5 := countSpan_split 90256 0 12563 2000 193
  have h6 := countSpan_split 90256 0 10563 2000 243
  have h7 := countSpan_split 90256 0 8563 2000 294
  have h8 := countSpan_split 90256 0 6563 2000 335
  have h9 := countSpan_split 90256 0 4563 2000 392
  have h10 := countSpan_split 90256 0 2563 2000 453
  have h11 := countSpan_split 90256 0 563 2000 509
  rw [h1, c90_0, h2, c90_1, h3, c90_2, h4, c90_3, h5, c90_4, h6, c90_5,
    h7, c90_6, h8, c90_7, h9, c90_8, h10, c90_9, h11, c90_10, c90_11]

theorem OMA.solution : OMA.R_oeis_a335226_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  have hg1 : G (2 * 22564) = 293 := by
    have hq := G_eq_countSpan 11282 (by norm_num) (by norm_num)
    simpa [count45_eq] using hq
  have hg2 : G (4 * 22564) = 588 := by
    have hq := G_eq_countSpan 22564 (by norm_num) (by norm_num)
    simpa [count90_eq] using hq
  rw [hg1, hg2]
  norm_num
