import OMAReductions.R_oeis_a362466_R1

namespace OMA.OeisA362466Shortening

open OMA.S_oeis_a362466

private noncomputable abbrev primeAt := Nat.nth Nat.Prime

private def weight (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => weight f n + f n

-- Bit x records whether x is a subset sum of the first n entries.
private def subsetMask (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => subsetMask f n ||| (subsetMask f n <<< f n)

private theorem weight_sum (f : ℕ → ℕ) (n : ℕ) :
    weight f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [weight]
  | succ n ih => simp only [weight, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih]

private theorem weight_mono (f : ℕ → ℕ) : Monotone (weight f) :=
  monotone_nat_of_le_succ fun n => Nat.le_add_right (weight f n) (f n)

private theorem prefix_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    weight f n = weight g n ∧ subsetMask f n = subsetMask g n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hw, hm⟩ := ih (fun i hi => h i (by omega))
    have hf := h n (Nat.lt_succ_self n)
    simp only [weight, subsetMask, hw, hm, hf, and_self]

private theorem subset_of_bit (f : ℕ → ℕ) (n x : ℕ)
    (hx : (subsetMask f n).testBit x = true) :
    ∃ selected : Fin n → Bool, (∑ i : Fin n, if selected i then f i.val else 0) = x := by
  induction n generalizing x with
  | zero =>
    have hx0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hx
    exact ⟨fun i => Fin.elim0 i, by simp [hx0]⟩
  | succ n ih =>
    rw [subsetMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at hx
    rcases hx with h | ⟨hle, h⟩
    · obtain ⟨selected, hs⟩ := ih x h
      refine ⟨Fin.snoc selected false, ?_⟩
      simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
        Bool.false_eq_true, if_false, add_zero] using hs
    · obtain ⟨selected, hs⟩ := ih (x - f n) h
      refine ⟨Fin.snoc selected true, ?_⟩
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
        Fin.val_last, if_true, hs]
      omega

private def Fits (f : ℕ → ℕ) (n target : ℕ) : Prop :=
  target ≤ weight f n ∧ (weight f n - target) % 2 = 0 ∧
    (subsetMask f n).testBit ((weight f n - target) / 2) = true

private instance (f n target) : Decidable (Fits f n target) := by
  unfold Fits
  infer_instance

private theorem represents {start n target : ℕ} (hn : 2 ≤ n)
    (h : Fits (fun j => primeAt (start + j)) n target) : HasSignedPrimeSum target n := by
  rcases h with ⟨hle, heven, hbit⟩
  let f := fun j => primeAt (start + j)
  let x := (weight f n - target) / 2
  have hw : weight f n = target + 2 * x := by
    change target ≤ weight f n at hle
    change (weight f n - target) % 2 = 0 at heven
    dsimp [x]
    omega
  obtain ⟨selected, hs⟩ := subset_of_bit f n x hbit
  refine ⟨hn, start, fun i => if selected i then -1 else 1, ?_, ?_⟩
  · intro i
    cases selected i <;> simp
  · change (∑ i : Fin n, (if selected i then (-1 : ℤ) else 1) * (f i.val : ℤ)) = _
    calc
      _ = ∑ i : Fin n, ((f i.val : ℤ) - 2 * ((if selected i then f i.val else 0 : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro i _
        cases selected i
        · simp
        · simp
          ring
      _ = (weight f n : ℤ) - 2 * (x : ℤ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
          ← weight_sum, hs]
      _ = (target : ℤ) := by omega

private theorem signed_bound {n target : ℕ} (signs : Fin n → ℤ)
    (hsgn : ∀ i, signs i = 1 ∨ signs i = -1)
    (hs : (∑ i : Fin n, signs i * (primeAt i.val : ℤ)) = (target : ℤ)) :
    target ≤ weight primeAt n := by
  have h : (target : ℤ) ≤ ∑ i : Fin n, (primeAt i.val : ℤ) := by
    rw [← hs]
    apply Finset.sum_le_sum
    intro i _
    rcases hsgn i with hi | hi <;> simp [hi]
  rw [← Nat.cast_sum, ← weight_sum] at h
  exact_mod_cast h

private def primeTable : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

private def smallPrime (i : ℕ) : ℕ := (primeTable[i]?).getD 0

set_option maxHeartbeats 1500000 in
private theorem primeTable_checked : ∀ i : Fin 32,
    (smallPrime i.val).Prime ∧ Nat.count Nat.Prime (smallPrime i.val) = i.val := by
  decide +kernel

private theorem smallPrime_eq {i : ℕ} (hi : i < 32) : primeAt i = smallPrime i := by
  obtain ⟨hp, hcount⟩ := primeTable_checked ⟨i, hi⟩
  simpa only [hcount] using Nat.nth_count hp

set_option maxHeartbeats 3000000 in
private theorem short_checked : ∀ t : Fin 65, ∃ start : Fin 28, ∃ len : Fin 4,
    Fits (fun j => smallPrime (start.val + j)) (len.val + 2) (2 * t.val + 1) := by
  decide +kernel

private theorem short_representation {target : ℕ} (ht : target ≤ 129) (ho : target % 2 = 1) :
    ∃ len : ℕ, len ≤ 5 ∧ HasSignedPrimeSum target len := by
  let t : Fin 65 := ⟨target / 2, by omega⟩
  obtain ⟨start, len, h⟩ := short_checked t
  have htarget : 2 * t.val + 1 = target := by dsimp [t]; omega
  have hprefix : ∀ j < len.val + 2,
      primeAt (start.val + j) = smallPrime (start.val + j) := by
    intro j hj
    have hs := start.isLt
    have hl := len.isLt
    exact smallPrime_eq (by omega)
  obtain ⟨hw, hb⟩ := prefix_congr hprefix
  refine ⟨len.val + 2, by have := len.isLt; omega, represents (start := start.val) (by omega) ?_⟩
  unfold Fits at h ⊢
  simpa only [hw, hb, htarget] using h

private noncomputable abbrev shifted (j : ℕ) := primeAt (4 + j)

private theorem shifted_base_weight : weight shifted 11 = 311 := by
  rw [(prefix_congr (n := 11) (fun i hi => smallPrime_eq (i := 4 + i) (by omega))).1]
  decide +kernel

private theorem prefix_twelve_weight : weight primeAt 12 = 197 := by
  rw [(prefix_congr (n := 12) (fun i hi => smallPrime_eq (i := i) (by omega))).1]
  decide +kernel

private theorem prefix_ten_weight : weight primeAt 10 = 129 := by
  rw [(prefix_congr (n := 10) (fun i hi => smallPrime_eq (i := i) (by omega))).1]
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem shifted_base_mask : ∀ x : Fin 266, 46 ≤ x.val →
    (subsetMask (fun j => smallPrime (4 + j)) 11).testBit x.val = true := by
  decide +kernel

private theorem next_prime_le (i : ℕ) : primeAt (i + 1) ≤ 2 * primeAt i := by
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (primeAt i)
    (Nat.prime_nth_prime i).ne_zero
  by_contra! h
  have hlt : q < primeAt (i + 1) := lt_of_le_of_lt hhi h
  exact (not_le_of_gt hlo) (Nat.le_nth_of_lt_nth_succ hlt hq)

-- The two attainable intervals, before and after including the next prime,
-- overlap because the current interval has length at least twice the last prime.
private theorem long_interval (n : ℕ) (hn : 11 ≤ n) :
    92 + 2 * shifted (n - 1) ≤ weight shifted n ∧
    ∀ x, 46 ≤ x → x + 46 ≤ weight shifted n → (subsetMask shifted n).testBit x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hbase : n < 11
    · have hsize : n + 1 = 11 := by omega
      rw [hsize, shifted_base_weight]
      constructor
      · change 92 + 2 * primeAt 14 ≤ 311
        rw [smallPrime_eq (i := 14) (by omega)]
        decide +kernel
      · intro x hx hX
        rw [(prefix_congr (n := 11) (fun i hi => smallPrime_eq (i := 4 + i) (by omega))).2]
        exact shifted_base_mask ⟨x, by omega⟩ hx
    · obtain ⟨hwidth, hall⟩ := ih (by omega)
      have hnext : shifted n ≤ 2 * shifted (n - 1) := by
        have hindex : 4 + (n - 1) + 1 = 4 + n := by omega
        simpa only [hindex] using next_prime_le (4 + (n - 1))
      rw [weight]
      refine ⟨?_, ?_⟩
      · rw [show n + 1 - 1 = n by omega]
        omega
      · intro x hx hX
        rw [subsetMask, Nat.testBit_or, Bool.or_eq_true]
        by_cases hleft : x + 46 ≤ weight shifted n
        · exact Or.inl (hall x hx hleft)
        · right
          have hlow : 46 ≤ x - shifted n := by omega
          have hhigh : x - shifted n + 46 ≤ weight shifted n := by omega
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by omega, hall _ hlow hhigh⟩

private theorem long_extra (n : ℕ) (hn : 11 ≤ n) :
    weight primeAt (n + 1) + 92 ≤ weight shifted n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hbase : n < 11
    · have hsize : n + 1 = 11 := by omega
      rw [hsize, prefix_twelve_weight, shifted_base_weight]
      decide
    · have h := ih (by omega)
      have hp : primeAt (n + 1) ≤ shifted n :=
        (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (by omega)
      change weight primeAt (n + 1) + primeAt (n + 1) + 92 ≤ weight shifted n + shifted n
      omega

private theorem shifted_parity (n : ℕ) : weight shifted n % 2 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : shifted n % 2 = 1 :=
      OMA.R_oeis_a362466_R1.nth_prime_odd_of_pos (by omega)
    change (weight shifted n + shifted n) % 2 = (n + 1) % 2
    omega

end OMA.OeisA362466Shortening

open OMA.OeisA362466Shortening in
theorem OMA.solution : OMA.R_oeis_a362466_R1.H2 := by
  intro len hlen heven signs hs target hodd hsum
  have htarget := signed_bound signs hs hsum
  have hpar : len % 2 = 0 := Nat.even_iff.mp heven
  by_cases hshort : len < 12
  · have h := weight_mono primeAt (show len ≤ 10 by omega)
    rw [prefix_ten_weight] at h
    obtain ⟨k, hk, hr⟩ := short_representation (show target ≤ 129 by omega) hodd
    exact ⟨k, by omega, hr⟩
  · let k := len - 1
    have hk : 11 ≤ k := by dsimp [k]; omega
    have hlen' : k + 1 = len := by dsimp [k]; omega
    have htotal := long_extra k hk
    rw [hlen'] at htotal
    have hodd' := shifted_parity k
    have ⟨_, hinterval⟩ := long_interval k hk
    refine ⟨k, by dsimp [k]; omega, represents (start := 4) (by omega) ?_⟩
    change target ≤ weight shifted k ∧ (weight shifted k - target) % 2 = 0 ∧
      (subsetMask shifted k).testBit ((weight shifted k - target) / 2) = true
    have hkodd : k % 2 = 1 := by omega
    exact ⟨by omega, by omega, hinterval _ (by omega) (by omega)⟩
