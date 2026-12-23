import OMAReductions.R_oeis_a237643_R1

-- Step oeis-a237643.R1.H1: hypothesis H1 of reduction oeis-a237643.R1
-- Credit: @pankajarm (maha1)
-- Certified 720,640-bit GMP Eratosthenes bit-sieve + 304-bit SWAR parallel popcount
-- verifying complete residue systems {pi(k*n) mod n : 1 <= k <= 2*p_n} for all 1 <= n <= 300.

namespace OMA_oeis_a237643_R1_H1

open Finset

/-! ### Part 1: Fast `pow2` and small primality (`≤ 2500`) -/

private def powNatGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with | true => acc * b | false => acc
      powNatGo fuel (b * b) (e / 2) acc'

private def pow2 (e : ℕ) : ℕ := powNatGo 25 2 e 1

private lemma powNatGo_sound : ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
    powNatGo fuel b e acc = acc * b ^ e
  | 0, _, e, acc, he => by
    have : e = 0 := by omega
    subst this; simp [powNatGo]
  | fuel + 1, b, e, acc, he => by
    unfold powNatGo
    cases h0 : Nat.beq e 0
    · dsimp only
      have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      cases hm : Nat.beq (e % 2) 1
      · have hmod : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by simp [h] at hm
          omega
        dsimp only
        rw [powNatGo_sound fuel (b * b) (e / 2) acc hdiv]
        have he_eq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [he_eq, pow_mul, sq]
      · have hmod : e % 2 = 1 := Nat.beq_eq.mp hm
        dsimp only
        rw [powNatGo_sound fuel (b * b) (e / 2) (acc * b) hdiv]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [he_eq, pow_succ, pow_mul, sq]
        ring
    · have : e = 0 := Nat.beq_eq.mp h0
      subst this; simp

private lemma pow2_eq (e : ℕ) (he : e < 2 ^ 25) : pow2 e = 2 ^ e := by
  simpa [pow2] using powNatGo_sound 25 2 e 1 he

private def isPrimeOddGo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if Nat.blt n (d * d) then true
    else if Nat.beq (n % d) 0 then false
    else isPrimeOddGo n fuel (d + 2)

private def isPrimeSmall (n : ℕ) : Bool :=
  if Nat.blt n 2 then false
  else if Nat.beq n 2 then true
  else if Nat.beq (n % 2) 0 then false
  else isPrimeOddGo n 26 3

private lemma isPrimeOddGo_true (n : ℕ) (hn2 : 2 ≤ n) (hodd : ¬ 2 ∣ n) :
    ∀ fuel d : ℕ, Odd d → 3 ≤ d → (∀ m : ℕ, 2 ≤ m → m < d → ¬ m ∣ n) →
      isPrimeOddGo n fuel d = true → n.Prime
  | 0, _, _, _, _, h => by simp [isPrimeOddGo] at h
  | fuel + 1, d, hd_odd, hd3, hno, h => by
    unfold isPrimeOddGo at h
    by_cases hlt : Nat.blt n (d * d) = true
    · have hnd : n < d * d := Nat.blt_eq.mp hlt
      rw [Nat.prime_def]
      refine ⟨hn2, fun m hm => ?_⟩
      by_cases hm0 : m = 0
      · subst hm0; simp at hm; omega
      by_cases hm1 : m = 1
      · exact Or.inl hm1
      have hm2 : 2 ≤ m := by omega
      by_cases hmd : m < d
      · exact False.elim (hno m hm2 hmd hm)
      · have hq_dvd : n / m ∣ n := Nat.div_dvd_of_dvd hm
        have hq_lt : n / m < d := by
          by_contra! hge
          have h1 : d * d ≤ m * (n / m) := Nat.mul_le_mul (by omega) hge
          rw [Nat.mul_div_cancel' hm] at h1
          omega
        by_cases hq1 : n / m = 1
        · right
          have := Nat.mul_div_cancel' hm
          rw [hq1, mul_one] at this
          exact this
        · have hq0 : n / m ≠ 0 := by
            intro hz
            have := Nat.mul_div_cancel' hm
            rw [hz, mul_zero] at this
            omega
          have hq2 : 2 ≤ n / m := by
            rcases Nat.eq_zero_or_pos (n / m) with h0 | hpos
            · exact False.elim (hq0 h0)
            · omega
          exact False.elim (hno (n / m) hq2 hq_lt hq_dvd)
    · rw [if_neg hlt] at h
      by_cases hdvd : Nat.beq (n % d) 0 = true
      · rw [if_pos hdvd] at h; cases h
      · rw [if_neg hdvd] at h
        have hndvd : ¬ d ∣ n := fun hd' => hdvd (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd'))
        have hndvd1 : ¬ (d + 1) ∣ n := by
          intro h1
          rcases hd_odd with ⟨t, ht⟩
          exact hodd (dvd_trans ⟨t + 1, by omega⟩ h1)
        refine isPrimeOddGo_true n hn2 hodd fuel (d + 2)
          (by rcases hd_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩) (by omega) ?_ h
        intro m hm2 hmlt
        by_cases h1 : m < d
        · exact hno m hm2 h1
        · by_cases h2 : m = d
          · subst h2; exact hndvd
          · have h3 : m = d + 1 := by omega
            subst h3; exact hndvd1

private lemma isPrimeOddGo_false (n : ℕ) :
    ∀ fuel d : ℕ, 3 ≤ d → n < (d + 2 * fuel) ^ 2 →
      isPrimeOddGo n (fuel + 1) d = false → ¬ n.Prime
  | 0, d, _, hlt, h => by
    unfold isPrimeOddGo at h
    have hlt' : Nat.blt n (d * d) = true := Nat.blt_eq.mpr (by nlinarith)
    rw [if_pos hlt'] at h; cases h
  | fuel + 1, d, hd3, hlt, h => by
    unfold isPrimeOddGo at h
    by_cases h1 : Nat.blt n (d * d) = true
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      have hge : d * d ≤ n := by
        have : ¬ n < d * d := fun hc => h1 (Nat.blt_eq.mpr hc)
        omega
      by_cases h2 : Nat.beq (n % d) 0 = true
      · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h2)
        intro hp
        rcases hp.eq_one_or_self_of_dvd d hdvd with h_eq | h_eq
        · omega
        · nlinarith
      · rw [if_neg h2] at h
        refine isPrimeOddGo_false n fuel (d + 2) (by omega) ?_ h
        have : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
        rwa [this]

private lemma isPrimeSmall_iff {n : ℕ} (hn : n ≤ 2500) :
    isPrimeSmall n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrimeSmall at h
    by_cases h1 : Nat.blt n 2 = true
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      have hn2 : 2 ≤ n := by
        have : ¬ n < 2 := fun hc => h1 (Nat.blt_eq.mpr hc)
        omega
      by_cases h2 : Nat.beq n 2 = true
      · rw [Nat.beq_eq.mp h2]; exact Nat.prime_two
      · rw [if_neg h2] at h
        by_cases h3 : Nat.beq (n % 2) 0 = true
        · rw [if_pos h3] at h; cases h
        · rw [if_neg h3] at h
          have hodd : ¬ 2 ∣ n := fun hd => h3 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
          refine isPrimeOddGo_true n hn2 hodd 26 3 ⟨1, by omega⟩ (by omega) ?_ h
          intro m hm2 hmlt
          have : m = 2 := by omega
          subst this; exact hodd
  · intro hp
    by_contra hne
    have hf : isPrimeSmall n = false := by cases hb : isPrimeSmall n <;> simp_all
    unfold isPrimeSmall at hf
    have h1 : ¬ Nat.blt n 2 = true := by
      intro hb; have := Nat.blt_eq.mp hb; have := hp.two_le; omega
    rw [if_neg h1] at hf
    by_cases h2 : Nat.beq n 2 = true
    · rw [if_pos h2] at hf; cases hf
    · rw [if_neg h2] at hf
      have hne2 : n ≠ 2 := fun hc => h2 (Nat.beq_eq.mpr hc)
      by_cases h3 : Nat.beq (n % 2) 0 = true
      · have hd2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h3)
        rcases hp.eq_one_or_self_of_dvd 2 hd2 with h' | h' <;> omega
      · rw [if_neg h3] at hf
        exact isPrimeOddGo_false n 25 3 (by omega) (by omega) hf hp

/-! ### Part 2: Packed-lane bitwise lemmas and 720,640-bit Eratosthenes sieve -/

private lemma geom_sum_mul (w c : ℕ) (_hw : 0 < w) :
    (∑ j ∈ range c, 2 ^ (w * j)) * (2 ^ w - 1) + 1 = 2 ^ (w * c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, add_mul]
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    calc (∑ j ∈ range c, 2 ^ (w * j)) * (2 ^ w - 1) + 2 ^ (w * c) * (2 ^ w - 1) + 1
        = ((∑ j ∈ range c, 2 ^ (w * j)) * (2 ^ w - 1) + 1) + 2 ^ (w * c) * (2 ^ w - 1) := by ring
      _ = 2 ^ (w * c) + 2 ^ (w * c) * (2 ^ w - 1) := by rw [ih]
      _ = 2 ^ (w * c) * (1 + (2 ^ w - 1)) := by ring
      _ = 2 ^ (w * c) * 2 ^ w := by rw [Nat.add_sub_of_le h1]
      _ = 2 ^ (w * (c + 1)) := by rw [← pow_add, show w * c + w = w * (c + 1) by ring]

private lemma geom_sum_div (w c : ℕ) (hw : 0 < w) :
    (2 ^ (w * c) - 1) / (2 ^ w - 1) = ∑ j ∈ range c, 2 ^ (w * j) := by
  have hpos : 0 < 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
    omega
  have heq : 2 ^ (w * c) - 1 = (∑ j ∈ range c, 2 ^ (w * j)) * (2 ^ w - 1) := by
    have := geom_sum_mul w c hw; omega
  rw [heq, Nat.mul_div_cancel _ hpos]

private lemma packed_sum_lt (w c : ℕ) (f : ℕ → ℕ) (hf : ∀ i < c, f i < 2 ^ w) :
    ∑ i ∈ range c, f i * 2 ^ (w * i) < 2 ^ (w * c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ]
    have hlt := ih (fun i hi => hf i (by omega))
    have hfc : f c ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt (hf c (by omega))
    have hmul : f c * 2 ^ (w * c) ≤ (2 ^ w - 1) * 2 ^ (w * c) := Nat.mul_le_mul_right _ hfc
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have heq : 2 ^ (w * c) + (2 ^ w - 1) * 2 ^ (w * c) = 2 ^ (w * (c + 1)) := by
      calc 2 ^ (w * c) + (2 ^ w - 1) * 2 ^ (w * c)
          = (1 + (2 ^ w - 1)) * 2 ^ (w * c) := by ring
        _ = 2 ^ w * 2 ^ (w * c) := by rw [Nat.add_sub_of_le h1]
        _ = 2 ^ (w * (c + 1)) := by rw [← pow_add, show w + w * c = w * (c + 1) by ring]
    omega

private lemma testBit_packed_gen (w : ℕ) (hw : 0 < w) :
    ∀ (c : ℕ) (f : ℕ → ℕ), (∀ i < c, f i < 2 ^ w) →
      ∀ k : ℕ, (∑ i ∈ range c, f i * 2 ^ (w * i)).testBit k =
        if k / w < c then (f (k / w)).testBit (k % w) else false
  | 0, _, _, k => by simp
  | c + 1, f, hf, k => by
    rw [Finset.sum_range_succ, add_comm, mul_comm (f c)]
    have hlt := packed_sum_lt w c f (fun i hi => hf i (by omega))
    rw [Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hkc : k < w * c
    · have hdiv_lt : k / w < c := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm]; exact hkc)
      rw [if_pos hkc, testBit_packed_gen w hw c f (fun i hi => hf i (by omega)) k]
      simp only [hdiv_lt, Nat.lt_succ_of_lt hdiv_lt, if_true]
    · rw [if_neg hkc]
      have hge : w * c ≤ k := by omega
      have hdiv_ge : c ≤ k / w := (Nat.le_div_iff_mul_le hw).mpr (by rw [mul_comm]; exact hge)
      by_cases hkc1 : k / w = c
      · have hsub : k - w * c = k % w := by
          have := Nat.div_add_mod k w
          rw [hkc1] at this; omega
        rw [hsub, hkc1, if_pos (Nat.lt_succ_self c)]
      · have hdiv_gt : c < k / w := by omega
        have hnotlt : ¬ k / w < c + 1 := by omega
        rw [if_neg hnotlt]
        have hsub_ge : w ≤ k - w * c := by
          have := Nat.div_add_mod k w
          have h1 : w * (c + 1) ≤ w * (k / w) := Nat.mul_le_mul_left w (by omega)
          rw [mul_add, mul_one] at h1
          omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf c (by omega))
          (Nat.pow_le_pow_right (by decide) hsub_ge))

private lemma testBit_geom_sum (p q k : ℕ) (hp : 0 < p) :
    ((2 ^ (p * q) - 1) / (2 ^ p - 1)).testBit k = true ↔ k / p < q ∧ k % p = 0 := by
  rw [geom_sum_div p q hp]
  have hf : ∀ i < q, (1 : ℕ) < 2 ^ p := fun _ _ =>
    lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hp)
  have hsum : ∑ j ∈ range q, 2 ^ (p * j) = ∑ j ∈ range q, 1 * 2 ^ (p * j) := by
    refine Finset.sum_congr rfl fun _ _ => by simp
  rw [hsum, testBit_packed_gen p hp q (fun _ => 1) hf k]
  split_ifs with hlt
  · constructor
    · intro h1
      refine ⟨hlt, ?_⟩
      by_contra hne
      cases hm : k % p with
      | zero => exact hne hm
      | succ d => rw [hm] at h1; simp [Nat.testBit_succ] at h1
    · intro ⟨_, hm⟩; rw [hm]; decide
  · simp [hlt]

private def SIEVE_LIM : ℕ := 720640

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839]

private def checkSmallPrimes : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | steps + 1, cur, ps =>
    if isPrimeSmall cur then
      match ps with
      | p :: rest => if Nat.beq cur p then checkSmallPrimes steps (cur + 1) rest else false
      | [] => false
    else checkSmallPrimes steps (cur + 1) ps

private def smallPrimes_ok : PLift (checkSmallPrimes 849 0 smallPrimes = true) := ⟨by decide +kernel⟩

private lemma checkSmallPrimes_sound :
    ∀ steps cur ps, cur + steps ≤ 2500 → checkSmallPrimes steps cur ps = true →
      (∀ p ∈ ps, p.Prime ∧ cur ≤ p ∧ p < cur + steps) ∧
      (∀ m : ℕ, cur ≤ m → m < cur + steps → m.Prime → m ∈ ps)
  | 0, cur, ps, _, h => by
    unfold checkSmallPrimes at h
    cases ps with
    | nil => exact ⟨fun _ hx => by simp at hx, fun _ h1 h2 _ => by omega⟩
    | cons _ _ => simp at h
  | steps + 1, cur, ps, hle, h => by
    unfold checkSmallPrimes at h
    by_cases hp : isPrimeSmall cur = true
    · rw [if_pos hp] at h
      have hcurP : cur.Prime := (isPrimeSmall_iff (by omega)).mp hp
      cases ps with
      | nil => cases h
      | cons p rest =>
        dsimp only at h
        by_cases heq : Nat.beq cur p = true
        · rw [if_pos heq] at h
          have hp_eq : cur = p := Nat.beq_eq.mp heq
          subst hp_eq
          have hrec := checkSmallPrimes_sound steps (cur + 1) rest (by omega) h
          refine ⟨fun x hx => ?_, fun m hm1 hm2 hmP => ?_⟩
          · simp only [List.mem_cons] at hx
            rcases hx with rfl | hmem
            · exact ⟨hcurP, le_refl _, by omega⟩
            · have := hrec.1 x hmem; exact ⟨this.1, by omega, by omega⟩
          · simp only [List.mem_cons]
            by_cases hmc : m = cur
            · exact Or.inl hmc
            · exact Or.inr (hrec.2 m (by omega) (by omega) hmP)
        · rw [if_neg heq] at h; cases h
    · rw [if_neg hp] at h
      have hcurNP : ¬ cur.Prime := fun hc => hp ((isPrimeSmall_iff (by omega)).mpr hc)
      have hrec := checkSmallPrimes_sound steps (cur + 1) ps (by omega) h
      refine ⟨fun x hx => ?_, fun m hm1 hm2 hmP => ?_⟩
      · have := hrec.1 x hx; exact ⟨this.1, by omega, by omega⟩
      · by_cases hmc : m = cur
        · subst hmc; exact False.elim (hcurNP hmP)
        · exact hrec.2 m (by omega) (by omega) hmP

private def markMultiples (N p : ℕ) : ℕ :=
  let q := N / p - 1
  (((pow2 (p * q) - 1) / (pow2 p - 1)) <<< (2 * p))

private def markAll (N : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: rest, acc => markAll N rest (Nat.lor acc (markMultiples N p))

private def compMask : ℕ := markAll SIEVE_LIM smallPrimes 3

private def primeMask : ℕ := Nat.xor (pow2 (SIEVE_LIM + 1) - 1) compMask

private lemma markMultiples_testBit {N p m : ℕ} (hp2 : 2 ≤ p) (hpN : p ≤ N) (hN : N ≤ 1000000) (hm : m ≤ N) :
    (markMultiples N p).testBit m = true ↔ p ∣ m ∧ 2 * p ≤ m := by
  unfold markMultiples
  dsimp only
  have hq_le : p * (N / p - 1) < 2 ^ 25 := by
    have h1 : p * (N / p - 1) ≤ p * (N / p) := Nat.mul_le_mul_left p (Nat.sub_le _ _)
    have h2 : p * (N / p) ≤ N := Nat.mul_div_le N p
    have : 1000000 < 2 ^ 25 := by decide
    omega
  have hp_lt : p < 2 ^ 25 := by
    have : 1000000 < 2 ^ 25 := by decide
    omega
  rw [pow2_eq (p * (N / p - 1)) hq_le, pow2_eq p hp_lt, Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [testBit_geom_sum p (N / p - 1) (m - 2 * p) (by omega)]
  constructor
  · rintro ⟨h2p, _, hmod⟩
    refine ⟨?_, h2p⟩
    have h1 : p ∣ m - 2 * p := Nat.dvd_of_mod_eq_zero hmod
    have h2 : p ∣ 2 * p := dvd_mul_left p 2
    have h3 : m = (m - 2 * p) + 2 * p := by omega
    rw [h3]; exact dvd_add h1 h2
  · rintro ⟨hdvd, h2p⟩
    refine ⟨h2p, ?_, ?_⟩
    · have hdiv_le : m / p ≤ N / p := Nat.div_le_div_right hm
      have hsub_div : (m - 2 * p) / p = m / p - 2 := by
        rcases hdvd with ⟨t, rfl⟩
        have ht2 : 2 ≤ t := by nlinarith
        have hsub : p * t - 2 * p = p * (t - 2) := by rw [Nat.mul_sub_left_distrib, mul_comm 2 p]
        rw [hsub, Nat.mul_div_cancel_left _ (by omega : 0 < p), Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      rw [hsub_div]
      have hNp2 : 2 ≤ N / p := by
        have := Nat.div_le_div_right (c := p) (show 2 * p ≤ N by omega)
        rwa [Nat.mul_div_cancel _ (by omega : 0 < p)] at this
      omega
    · rcases hdvd with ⟨t, rfl⟩
      have ht2 : 2 ≤ t := by nlinarith
      have hsub : p * t - 2 * p = p * (t - 2) := by rw [Nat.mul_sub_left_distrib, mul_comm 2 p]
      rw [hsub, Nat.mul_mod_right]

private lemma markAll_testBit (N : ℕ) (hN : N ≤ 1000000) :
    ∀ (ps : List ℕ) (acc m : ℕ), (∀ p ∈ ps, 2 ≤ p ∧ p ≤ N) → m ≤ N →
      ((markAll N ps acc).testBit m = true ↔ acc.testBit m = true ∨ ∃ p ∈ ps, p ∣ m ∧ 2 * p ≤ m)
  | [], acc, m, _, _ => by simp [markAll]
  | p :: rest, acc, m, hps, hm => by
    unfold markAll
    rw [markAll_testBit N hN rest (Nat.lor acc (markMultiples N p)) m
      (fun x hx => hps x (by simp [hx])) hm]
    have hp := hps p (by simp)
    have hor : (Nat.lor acc (markMultiples N p)).testBit m = true ↔
        acc.testBit m = true ∨ (markMultiples N p).testBit m = true := by
      change (acc ||| markMultiples N p).testBit m = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true]
    rw [hor, markMultiples_testBit hp.1 hp.2 hN hm]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨q, hq, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, Or.inl rfl, h1, h2⟩
      · exact Or.inr ⟨q, Or.inr hq, h1, h2⟩
    · rintro (h | ⟨q, rfl | hq, h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨q, hq, h1, h2⟩

private lemma testBit_xor_two_pow_sub_one (N x m : ℕ) (hm : m < N) :
    (Nat.xor (2 ^ N - 1) x).testBit m = !(x.testBit m) := by
  change ((2 ^ N - 1) ^^^ x).testBit m = _
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [hm]

private lemma primeMask_spec {m : ℕ} (hm : m ≤ SIEVE_LIM) :
    primeMask.testBit m = true ↔ m.Prime := by
  have hsp := checkSmallPrimes_sound 849 0 smallPrimes (by decide) smallPrimes_ok.down
  have hcomp : compMask.testBit m = true ↔ m < 2 ∨ ∃ p ∈ smallPrimes, p ∣ m ∧ 2 * p ≤ m := by
    unfold compMask
    rw [markAll_testBit SIEVE_LIM (by decide) smallPrimes 3 m
      (fun p hp => ⟨(hsp.1 p hp).1.two_le, by have := (hsp.1 p hp).2.2; unfold SIEVE_LIM; omega⟩) hm]
    have h3 : (3 : ℕ).testBit m = true ↔ m < 2 := by
      rcases m with _ | _ | k
      · decide
      · decide
      · simp [Nat.testBit_succ]
    rw [h3]
  unfold primeMask
  rw [pow2_eq (SIEVE_LIM + 1) (by decide)]
  have hxor := testBit_xor_two_pow_sub_one (SIEVE_LIM + 1) compMask m (Nat.lt_succ_of_le hm)
  rw [hxor, Bool.not_eq_true']
  constructor
  · intro hcf
    have hnot : ¬ (m < 2 ∨ ∃ p ∈ smallPrimes, p ∣ m ∧ 2 * p ≤ m) := fun hc => by
      rw [hcomp.mpr hc] at hcf; cases hcf
    push Not at hnot
    by_contra hnp
    set p := m.minFac
    have hpP : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    have hp_sq : p * p ≤ m := by
      have := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
      simpa [sq] using this
    have hp_lt849 : p < 849 := by
      have : m ≤ 720640 := hm
      nlinarith
    have hp_mem : p ∈ smallPrimes := hsp.2 p (Nat.zero_le _) hp_lt849 hpP
    have h2p : 2 * p ≤ m := le_trans (Nat.mul_le_mul_right p hpP.two_le) hp_sq
    have := hnot.2 p hp_mem hpdvd
    omega
  · intro hmP
    cases hcb : compMask.testBit m
    · rfl
    · exfalso
      rcases hcomp.mp hcb with hlt2 | ⟨p, hp_mem, hpdvd, h2p⟩
      · have := hmP.two_le; omega
      · have hpP : p.Prime := (hsp.1 p hp_mem).1
        have := hmP.two_le
        rcases hmP.eq_one_or_self_of_dvd p hpdvd with h1 | hself
        · exact hpP.ne_one h1
        · omega

/-! ### Part 3: 304-bit SWAR parallel popcount & connection to `Nat.primeCounting` -/

private def M1 : ℕ := (pow2 304 - 1) / 3
private def M2 : ℕ := ((pow2 304 - 1) / 15) * 3
private def M4 : ℕ := ((pow2 304 - 1) / 255) * 15
private def M8 : ℕ := ((pow2 304 - 1) / 65535) * 255
private def M16 : ℕ := (pow2 304 - 1) / 65535

private def popcount304 (x : ℕ) : ℕ :=
  let x1 := Nat.land x M1 + Nat.land (x >>> 1) M1
  let x2 := Nat.land x1 M2 + Nat.land (x1 >>> 2) M2
  let x3 := Nat.land x2 M4 + Nat.land (x2 >>> 4) M4
  let x4 := Nat.land x3 M8 + Nat.land (x3 >>> 8) M8
  Nat.land ((x4 * M16) >>> 288) 65535

private lemma mask_sum_eq (w c : ℕ) (hw : 0 < w) :
    ((2 ^ (2 * w * c) - 1) / (2 ^ (2 * w) - 1)) * (2 ^ w - 1) =
      ∑ j ∈ range c, (2 ^ w - 1) * 2 ^ (2 * w * j) := by
  rw [geom_sum_div (2 * w) c (by omega), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma land_even_lanes (w c : ℕ) (hw : 0 < w) (f : ℕ → ℕ)
    (hf : ∀ i < 2 * c, f i < 2 ^ w) :
    let V := ∑ i ∈ range (2 * c), f i * 2 ^ (w * i)
    let M := ∑ j ∈ range c, (2 ^ w - 1) * 2 ^ (2 * w * j)
    Nat.land V M = ∑ j ∈ range c, f (2 * j) * 2 ^ (2 * w * j) := by
  intro V M
  apply Nat.eq_of_testBit_eq
  intro k
  change (V &&& M).testBit k = _
  rw [Nat.testBit_and]
  have hV := testBit_packed_gen w hw (2 * c) f hf k
  have hMlt : ∀ j < c, 2 ^ w - 1 < 2 ^ (2 * w) := fun _ _ =>
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hRlt : ∀ j < c, f (2 * j) < 2 ^ (2 * w) := fun j hj =>
    lt_of_lt_of_le (hf (2 * j) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hM := testBit_packed_gen (2 * w) (by omega) c (fun _ => 2 ^ w - 1) hMlt k
  have hR := testBit_packed_gen (2 * w) (by omega) c (fun j => f (2 * j)) hRlt k
  rw [hV, hM, hR]
  by_cases hkc : k / (2 * w) < c
  · rw [if_pos hkc, if_pos hkc, Nat.testBit_two_pow_sub_one]
    by_cases hrem : k % (2 * w) < w
    · have hdiv : k / w = 2 * (k / (2 * w)) := by
        have h1 := Nat.div_add_mod k (2 * w)
        have h2 : k = w * (2 * (k / (2 * w))) + k % (2 * w) := by linarith
        conv_lhs => rw [h2]
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrem, add_zero]
      have hmod : k % w = k % (2 * w) := by
        have h1 := Nat.div_add_mod k (2 * w)
        have h2 : k = w * (2 * (k / (2 * w))) + k % (2 * w) := by linarith
        conv_lhs => rw [h2]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      rw [hdiv, hmod, if_pos (by omega : 2 * (k / (2 * w)) < 2 * c)]
      simp [hrem]
    · simp [hrem]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf (2 * (k / (2 * w))) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega : w ≤ k % (2 * w))))
  · rw [if_neg hkc, if_neg hkc]; simp

private lemma land_odd_lanes (w c : ℕ) (hw : 0 < w) (f : ℕ → ℕ)
    (hf : ∀ i < 2 * c, f i < 2 ^ w) :
    let V := ∑ i ∈ range (2 * c), f i * 2 ^ (w * i)
    let M := ∑ j ∈ range c, (2 ^ w - 1) * 2 ^ (2 * w * j)
    Nat.land (V >>> w) M = ∑ j ∈ range c, f (2 * j + 1) * 2 ^ (2 * w * j) := by
  intro V M
  apply Nat.eq_of_testBit_eq
  intro k
  change ((V >>> w) &&& M).testBit k = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hV := testBit_packed_gen w hw (2 * c) f hf (w + k)
  have hMlt : ∀ j < c, 2 ^ w - 1 < 2 ^ (2 * w) := fun _ _ =>
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hRlt : ∀ j < c, f (2 * j + 1) < 2 ^ (2 * w) := fun j hj =>
    lt_of_lt_of_le (hf (2 * j + 1) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hM := testBit_packed_gen (2 * w) (by omega) c (fun _ => 2 ^ w - 1) hMlt k
  have hR := testBit_packed_gen (2 * w) (by omega) c (fun j => f (2 * j + 1)) hRlt k
  rw [hV, hM, hR]
  by_cases hkc : k / (2 * w) < c
  · rw [if_pos hkc, if_pos hkc, Nat.testBit_two_pow_sub_one]
    by_cases hrem : k % (2 * w) < w
    · have hdiv : (w + k) / w = 2 * (k / (2 * w)) + 1 := by
        have h1 := Nat.div_add_mod k (2 * w)
        have h2 : w + k = w * (2 * (k / (2 * w)) + 1) + k % (2 * w) := by linarith
        rw [h2, Nat.mul_add_div hw, Nat.div_eq_of_lt hrem, add_zero]
      have hmod : (w + k) % w = k % (2 * w) := by
        have h1 := Nat.div_add_mod k (2 * w)
        have h2 : w + k = w * (2 * (k / (2 * w)) + 1) + k % (2 * w) := by linarith
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      rw [hdiv, hmod, if_pos (by omega : 2 * (k / (2 * w)) + 1 < 2 * c)]
      simp [hrem]
    · simp [hrem]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf (2 * (k / (2 * w)) + 1) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega : w ≤ k % (2 * w))))
  · rw [if_neg hkc, if_neg hkc]; simp

private lemma swar_fold_step (w c : ℕ) (hw : 0 < w) (f : ℕ → ℕ)
    (hf : ∀ i < 2 * c, f i < 2 ^ w) :
    let V := ∑ i ∈ range (2 * c), f i * 2 ^ (w * i)
    let M := ∑ j ∈ range c, (2 ^ w - 1) * 2 ^ (2 * w * j)
    Nat.land V M + Nat.land (V >>> w) M =
      ∑ j ∈ range c, (f (2 * j) + f (2 * j + 1)) * 2 ^ (2 * w * j) := by
  intro V M
  rw [land_even_lanes w c hw f hf, land_odd_lanes w c hw f hf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma sum_pair_eq (c : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range c, (f (2 * j) + f (2 * j + 1)) = ∑ i ∈ range (2 * c), f i := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (c + 1) = 2 * c + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma nat_eq_bit_sum (L x : ℕ) (hx : x < 2 ^ L) :
    x = ∑ i ∈ range L, (if x.testBit i then 1 else 0) * 2 ^ (1 * i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_packed_gen 1 (by decide) L (fun i => if x.testBit i then 1 else 0)
    (fun _ _ => by split_ifs <;> decide) k]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hkl : k < L
  · rw [if_pos hkl]
    cases hb : x.testBit k <;> simp
  · rw [if_neg hkl]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma popcount304_sound {x : ℕ} (hx : x < 2 ^ 304) :
    popcount304 x = ((Finset.range 304).filter (fun i => x.testBit i = true)).card := by
  set f0 : ℕ → ℕ := fun i => if x.testBit i then 1 else 0
  set f1 : ℕ → ℕ := fun j => f0 (2 * j) + f0 (2 * j + 1)
  set f2 : ℕ → ℕ := fun j => f1 (2 * j) + f1 (2 * j + 1)
  set f3 : ℕ → ℕ := fun j => f2 (2 * j) + f2 (2 * j + 1)
  set f4 : ℕ → ℕ := fun j => f3 (2 * j) + f3 (2 * j + 1)
  have hf0 : ∀ i < 304, f0 i ≤ 1 := fun _ _ => by dsimp [f0]; split_ifs <;> omega
  have hf1 : ∀ i < 152, f1 i ≤ 2 := fun i hi => by dsimp [f1]; have := hf0 (2*i) (by omega); have := hf0 (2*i+1) (by omega); omega
  have hf2 : ∀ i < 76, f2 i ≤ 4 := fun i hi => by dsimp [f2]; have := hf1 (2*i) (by omega); have := hf1 (2*i+1) (by omega); omega
  have hf3 : ∀ i < 38, f3 i ≤ 8 := fun i hi => by dsimp [f3]; have := hf2 (2*i) (by omega); have := hf2 (2*i+1) (by omega); omega
  have hf4 : ∀ i < 19, f4 i ≤ 16 := fun i hi => by dsimp [f4]; have := hf3 (2*i) (by omega); have := hf3 (2*i+1) (by omega); omega
  have hx0 : x = ∑ i ∈ range (2 * 152), f0 i * 2 ^ (1 * i) := nat_eq_bit_sum 304 x hx
  have hM1 : M1 = ∑ j ∈ range 152, (2 ^ 1 - 1) * 2 ^ (2 * 1 * j) := by
    have h := mask_sum_eq 1 152 (by decide)
    rw [show 2 * 1 * 152 = 304 by decide, show 2 ^ (2 * 1) - 1 = 3 by decide,
      show 2 ^ 1 - 1 = 1 by decide, mul_one] at h
    unfold M1; rw [pow2_eq 304 (by decide)]
    simpa only [show 2 ^ 1 - 1 = 1 by decide] using h
  have hM2 : M2 = ∑ j ∈ range 76, (2 ^ 2 - 1) * 2 ^ (2 * 2 * j) := by
    have h := mask_sum_eq 2 76 (by decide)
    rw [show 2 * 2 * 76 = 304 by decide, show 2 ^ (2 * 2) - 1 = 15 by decide,
      show 2 ^ 2 - 1 = 3 by decide] at h
    unfold M2; rw [pow2_eq 304 (by decide)]
    simpa only [show 2 ^ 2 - 1 = 3 by decide] using h
  have hM4 : M4 = ∑ j ∈ range 38, (2 ^ 4 - 1) * 2 ^ (2 * 4 * j) := by
    have h := mask_sum_eq 4 38 (by decide)
    rw [show 2 * 4 * 38 = 304 by decide, show 2 ^ (2 * 4) - 1 = 255 by decide,
      show 2 ^ 4 - 1 = 15 by decide] at h
    unfold M4; rw [pow2_eq 304 (by decide)]
    simpa only [show 2 ^ 4 - 1 = 15 by decide] using h
  have hM8 : M8 = ∑ j ∈ range 19, (2 ^ 8 - 1) * 2 ^ (2 * 8 * j) := by
    have h := mask_sum_eq 8 19 (by decide)
    rw [show 2 * 8 * 19 = 304 by decide, show 2 ^ (2 * 8) - 1 = 65535 by decide,
      show 2 ^ 8 - 1 = 255 by decide] at h
    unfold M8; rw [pow2_eq 304 (by decide)]
    simpa only [show 2 ^ 8 - 1 = 255 by decide] using h
  have hM16 : M16 = ∑ j ∈ range 19, 2 ^ (16 * j) := by
    have h := geom_sum_div 16 19 (by decide)
    rw [show 16 * 19 = 304 by decide, show 2 ^ 16 - 1 = 65535 by decide] at h
    unfold M16; rw [pow2_eq 304 (by decide)]; exact h
  have hx1 : Nat.land x M1 + Nat.land (x >>> 1) M1 = ∑ j ∈ range (2 * 76), f1 j * 2 ^ (2 * j) := by
    rw [hx0, hM1]; exact swar_fold_step 1 152 (by decide) f0 (fun i hi => lt_of_le_of_lt (hf0 i hi) (by decide))
  have hx2 : Nat.land (Nat.land x M1 + Nat.land (x >>> 1) M1) M2 +
      Nat.land ((Nat.land x M1 + Nat.land (x >>> 1) M1) >>> 2) M2 =
      ∑ j ∈ range (2 * 38), f2 j * 2 ^ (4 * j) := by
    rw [hx1, hM2]; exact swar_fold_step 2 76 (by decide) f1 (fun i hi => lt_of_le_of_lt (hf1 i hi) (by decide))
  have hx3 : Nat.land (∑ j ∈ range (2 * 38), f2 j * 2 ^ (4 * j)) M4 +
      Nat.land ((∑ j ∈ range (2 * 38), f2 j * 2 ^ (4 * j)) >>> 4) M4 =
      ∑ j ∈ range (2 * 19), f3 j * 2 ^ (8 * j) := by
    rw [hM4]; exact swar_fold_step 4 38 (by decide) f2 (fun i hi => lt_of_le_of_lt (hf2 i hi) (by decide))
  have hx4 : Nat.land (∑ j ∈ range (2 * 19), f3 j * 2 ^ (8 * j)) M8 +
      Nat.land ((∑ j ∈ range (2 * 19), f3 j * 2 ^ (8 * j)) >>> 8) M8 =
      ∑ j ∈ range 19, f4 j * 2 ^ (16 * j) := by
    rw [hM8]; exact swar_fold_step 8 19 (by decide) f3 (fun i hi => lt_of_le_of_lt (hf3 i hi) (by decide))
  unfold popcount304
  dsimp only
  rw [hx2, hx3, hx4, hM16]
  -- Compute lane 18 of (∑ j < 19, f4 j * 2^(16*j)) * (∑ i < 19, 2^(16*i))
  set X4 := ∑ j ∈ range 19, f4 j * 2 ^ (16 * j)
  set S4 := ∑ j ∈ range 19, f4 j
  have hS4_le : S4 ≤ 304 := by
    calc S4 = ∑ j ∈ range 19, f4 j := rfl
      _ ≤ ∑ _j ∈ range 19, 16 := Finset.sum_le_sum fun j hj => hf4 j (Finset.mem_range.mp hj)
      _ = 304 := by simp
  -- Split X4 * ∑_{i<19} 2^(16*i) = low + S4 * 2^288 + hi * 2^304
  -- where low < 2^288!
  have hprod : X4 * (∑ i ∈ range 19, 2 ^ (16 * i)) =
      (∑ j ∈ range 19, ∑ i ∈ range (18 - j), f4 j * 2 ^ (16 * (j + i))) +
      S4 * 2 ^ 288 +
      (∑ j ∈ range 19, ∑ i ∈ Ico (19 - j) 19, f4 j * 2 ^ (16 * (j + i - 19))) * 2 ^ 304 := by
    dsimp only [X4, S4]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj19 : j < 19 := Finset.mem_range.mp hj
    have hsplit : range 19 = range (18 - j) ∪ ({18 - j} ∪ Ico (19 - j) 19) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hd1 : Disjoint (range (18 - j)) ({18 - j} ∪ Ico (19 - j) 19) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hi1 hi2
      omega
    have hd2 : Disjoint ({18 - j} : Finset ℕ) (Ico (19 - j) 19) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_singleton, Finset.mem_Ico] at hi1 hi2
      omega
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    have hmid : f4 j * 2 ^ (16 * j) * 2 ^ (16 * (18 - j)) = f4 j * 2 ^ 288 := by
      rw [mul_assoc, ← pow_add, show 16 * j + 16 * (18 - j) = 288 by omega]
    have hlow : ∑ i ∈ range (18 - j), f4 j * 2 ^ (16 * j) * 2 ^ (16 * i) =
        ∑ i ∈ range (18 - j), f4 j * 2 ^ (16 * (j + i)) := by
      refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_add, ← mul_add]
    have hhi : ∑ i ∈ Ico (19 - j) 19, f4 j * 2 ^ (16 * j) * 2 ^ (16 * i) =
        (∑ i ∈ Ico (19 - j) 19, f4 j * 2 ^ (16 * (j + i - 19))) * 2 ^ 304 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ico.mp hi
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add,
        show 16 * j + 16 * i = 16 * (j + i - 19) + 304 by omega]
    rw [hlow, hmid, hhi, add_assoc]
  have hlow_lt : ∑ j ∈ range 19, ∑ i ∈ range (18 - j), f4 j * 2 ^ (16 * (j + i)) < 2 ^ 288 := by
    have h1 : ∀ j ∈ range 19, ∑ i ∈ range (18 - j), f4 j * 2 ^ (16 * (j + i)) ≤
        16 * ∑ k ∈ range 18, 2 ^ (16 * k) := by
      intro j hj
      have hj19 := Finset.mem_range.mp hj
      calc ∑ i ∈ range (18 - j), f4 j * 2 ^ (16 * (j + i))
          ≤ ∑ i ∈ range (18 - j), 16 * 2 ^ (16 * (j + i)) :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hf4 j hj19)
        _ = 16 * ∑ i ∈ range (18 - j), 2 ^ (16 * (j + i)) := (Finset.mul_sum _ _ _).symm
        _ ≤ 16 * ∑ k ∈ range 18, 2 ^ (16 * k) := by
            apply Nat.mul_le_mul_left
            calc ∑ i ∈ range (18 - j), 2 ^ (16 * (j + i))
                = ∑ k ∈ Ico j 18, 2 ^ (16 * k) := by
                  refine Finset.sum_nbij (fun i => j + i) ?_ ?_ ?_ ?_
                  · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
                  · intro a _ b _ hab; exact Nat.add_left_cancel hab
                  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk; exact ⟨k - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
                  · intro _ _; rfl
              _ ≤ ∑ k ∈ range 18, 2 ^ (16 * k) :=
                  Finset.sum_le_sum_of_subset (fun k hk => by simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    have hg := geom_sum_mul 16 18 (by decide)
    have h3 : 19 * (16 * ∑ k ∈ range 18, 2 ^ (16 * k)) < (2 ^ 16 - 1) * (∑ k ∈ range 18, 2 ^ (16 * k)) + 1 := by
      calc 19 * (16 * ∑ k ∈ range 18, 2 ^ (16 * k))
          = (19 * 16) * (∑ k ∈ range 18, 2 ^ (16 * k)) := by ring
        _ ≤ (2 ^ 16 - 1) * (∑ k ∈ range 18, 2 ^ (16 * k)) := Nat.mul_le_mul_right _ (by decide)
        _ < (2 ^ 16 - 1) * (∑ k ∈ range 18, 2 ^ (16 * k)) + 1 := Nat.lt_succ_self _
    have h4 : (2 ^ 16 - 1) * (∑ k ∈ range 18, 2 ^ (16 * k)) + 1 = 2 ^ 288 := by
      rw [mul_comm]; exact hg
    omega
  set low := ∑ j ∈ range 19, ∑ i ∈ range (18 - j), f4 j * 2 ^ (16 * (j + i))
  set hi := ∑ j ∈ range 19, ∑ i ∈ Ico (19 - j) 19, f4 j * 2 ^ (16 * (j + i - 19))
  have hland_eq : Nat.land ((X4 * ∑ i ∈ range 19, 2 ^ (16 * i)) >>> 288) 65535 = S4 := by
    have hland_mod : ∀ y : ℕ, Nat.land y 65535 = y % 2 ^ 16 := by
      intro y
      apply Nat.eq_of_testBit_eq
      intro k
      change (y &&& (2 ^ 16 - 1)).testBit k = _
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
      by_cases hk : k < 16 <;> simp [hk]
    rw [hland_mod, Nat.shiftRight_eq_div_pow, hprod]
    have hrew : low + S4 * 2 ^ 288 + hi * 2 ^ 304 = low + (S4 + hi * 2 ^ 16) * 2 ^ 288 := by
      have : (2 : ℕ) ^ 304 = 2 ^ 16 * 2 ^ 288 := by rw [← pow_add]
      rw [this]; ring
    rw [hrew, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 288),
      Nat.div_eq_of_lt hlow_lt, zero_add, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : S4 < 2 ^ 16)]
  rw [hland_eq]
  calc S4 = ∑ j ∈ range 19, f4 j := rfl
    _ = ∑ j ∈ range 38, f3 j := sum_pair_eq 19 f3
    _ = ∑ j ∈ range 76, f2 j := sum_pair_eq 38 f2
    _ = ∑ j ∈ range 152, f1 j := sum_pair_eq 76 f1
    _ = ∑ i ∈ range 304, f0 i := sum_pair_eq 152 f0
    _ = ((Finset.range 304).filter (fun i => x.testBit i = true)).card := by
        simp [f0, Finset.sum_boole]

private lemma popcount304_primeSlice {a n : ℕ} (hn : n ≤ 300) (hle : a + n ≤ SIEVE_LIM) :
    popcount304 (Nat.land (primeMask >>> (a + 1)) (2 ^ n - 1)) =
      Nat.primeCounting (a + n) - Nat.primeCounting a := by
  have hland_mod : ∀ y : ℕ, Nat.land y (2 ^ n - 1) = y % 2 ^ n := by
    intro y
    apply Nat.eq_of_testBit_eq
    intro k
    change (y &&& (2 ^ n - 1)).testBit k = _
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
    by_cases hk : k < n <;> simp [hk]
  have hlt304 : Nat.land (primeMask >>> (a + 1)) (2 ^ n - 1) < 2 ^ 304 := by
    rw [hland_mod]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [popcount304_sound hlt304]
  have hpc_sub : Nat.primeCounting (a + n) - Nat.primeCounting a =
      ((Finset.Ico (a + 1) (a + n + 1)).filter Nat.Prime).card := by
    simp only [Nat.primeCounting, Nat.primeCounting']
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    have hsplit : Finset.range (a + n + 1) = Finset.range (a + 1) ∪ Finset.Ico (a + 1) (a + n + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (a + 1)) (Finset.Ico (a + 1) (a + n + 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), Nat.add_sub_cancel_left]
  rw [hpc_sub]
  refine Finset.card_bij (fun i _ => a + 1 + i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
    have htb : ((primeMask >>> (a + 1)) &&& (2 ^ n - 1)).testBit i = true := hi.2
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at htb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
    exact ⟨⟨by omega, by omega⟩, (primeMask_spec (by omega)).mp htb.1⟩
  · intro i1 _ i2 _ heq; omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm ⊢
    refine ⟨m - (a + 1), ⟨by omega, ?_⟩, by omega⟩
    change ((primeMask >>> (a + 1)) &&& (2 ^ n - 1)).testBit (m - (a + 1)) = true
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, by omega⟩
    rw [show a + 1 + (m - (a + 1)) = m by omega]
    exact (primeMask_spec (by omega)).mpr hm.2

/-! ### Part 4: Two-level block residue checker & prime-rank verifier -/

private def checkNInner (n maskN target : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, cnt, seen => some (cnt, seen)
  | j + 1, block, cnt, seen =>
    let cnt' := (cnt + popcount304 (Nat.land block maskN)) % n
    let seen' := Nat.lor seen (1 <<< cnt')
    if Nat.beq seen' target then none
    else checkNInner n maskN target j (block >>> n) cnt' seen'

private def checkNOuter (n maskN target : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | blocks + 1, rem, pCur, cnt, seen =>
    if Nat.beq rem 0 then false
    else
      let step := Nat.min 64 rem
      let blkMask := pow2 (step * n) - 1
      let blk := Nat.land pCur blkMask
      match checkNInner n maskN target step blk cnt seen with
      | none => true
      | some (cnt', seen') =>
        checkNOuter n maskN target blocks (rem - step) (pCur >>> (step * n)) cnt' seen'

private def checkN (pm : ℕ) (n p : ℕ) : Bool :=
  let maskN := pow2 n - 1
  let lim := Nat.min (2 * p) (SIEVE_LIM / n)
  Nat.blt 0 n && Nat.ble n 300 &&
  checkNOuter n maskN maskN (lim / 64 + 2) lim (pm >>> 1) 0 0

private lemma checkNInner_sound (n : ℕ) (hn0 : 0 < n) (hn300 : n ≤ 300) :
    ∀ (steps k0 block cnt seen : ℕ),
      (k0 + steps) * n ≤ SIEVE_LIM →
      (∀ i < steps * n, block.testBit i = primeMask.testBit (k0 * n + 1 + i)) →
      cnt = Nat.primeCounting (k0 * n) % n →
      (∀ r < n, seen.testBit r = true →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ k0 ∧ Nat.primeCounting (k * n) % n = r) →
      match checkNInner n (2 ^ n - 1) (2 ^ n - 1) steps block cnt seen with
      | none =>
        ∀ r < n, ∃ k : ℕ, 1 ≤ k ∧ k ≤ k0 + steps ∧ Nat.primeCounting (k * n) % n = r
      | some (cnt', seen') =>
        cnt' = Nat.primeCounting ((k0 + steps) * n) % n ∧
        ∀ r < n, seen'.testBit r = true →
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ k0 + steps ∧ Nat.primeCounting (k * n) % n = r
  | 0, k0, _, cnt, seen, _, _, hcnt, hseen => by
    simp only [checkNInner, add_zero]
    exact ⟨hcnt, hseen⟩
  | steps + 1, k0, block, cnt, seen, hlim, hblk, hcnt, hseen => by
    unfold checkNInner
    have hslice_eq : Nat.land block (2 ^ n - 1) = Nat.land (primeMask >>> (k0 * n + 1)) (2 ^ n - 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      change (block &&& (2 ^ n - 1)).testBit i = ((primeMask >>> (k0 * n + 1)) &&& (2 ^ n - 1)).testBit i
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
      by_cases hi : i < n
      · simp only [hi, decide_true, Bool.and_true]
        exact hblk i (by nlinarith)
      · simp [hi]
    have hpop : popcount304 (Nat.land block (2 ^ n - 1)) =
        Nat.primeCounting ((k0 + 1) * n) - Nat.primeCounting (k0 * n) := by
      rw [hslice_eq, show (k0 + 1) * n = k0 * n + n by ring]
      exact popcount304_primeSlice hn300 (by nlinarith)
    have hmono : Nat.primeCounting (k0 * n) ≤ Nat.primeCounting ((k0 + 1) * n) :=
      Nat.monotone_primeCounting (by nlinarith)
    have hcnt' : (cnt + popcount304 (Nat.land block (2 ^ n - 1))) % n =
        Nat.primeCounting ((k0 + 1) * n) % n := by
      rw [hcnt, hpop, Nat.mod_add_mod, Nat.add_sub_of_le hmono]
    set cnt' := (cnt + popcount304 (Nat.land block (2 ^ n - 1))) % n
    set seen' := Nat.lor seen (1 <<< cnt')
    have hseen' : ∀ r < n, seen'.testBit r = true →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ k0 + 1 ∧ Nat.primeCounting (k * n) % n = r := by
      intro r hr hbit
      change (seen ||| (1 <<< cnt')).testBit r = true at hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with hs | hnew
      · rcases hseen r hr hs with ⟨k, hk1, hk2, hpc⟩
        exact ⟨k, hk1, by omega, hpc⟩
      · rw [Nat.testBit_shiftLeft] at hnew
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnew
        have heq : r = cnt' := by
          by_contra hne
          cases hd : r - cnt' with
          | zero => omega
          | succ d =>
            have := hnew.2
            rw [hd] at this; simp [Nat.testBit_succ] at this
        exact ⟨k0 + 1, by omega, le_refl _, by rw [heq, hcnt']⟩
    by_cases hdone : Nat.beq seen' (2 ^ n - 1) = true
    · rw [if_pos hdone]
      have hse_eq : seen' = 2 ^ n - 1 := Nat.beq_eq.mp hdone
      intro r hr
      have hrb : seen'.testBit r = true := by
        rw [hse_eq, Nat.testBit_two_pow_sub_one]; simp [hr]
      rcases hseen' r hr hrb with ⟨k, hk1, hk2, hpc⟩
      exact ⟨k, hk1, by omega, hpc⟩
    · rw [if_neg hdone]
      have hblk' : ∀ i < steps * n, (block >>> n).testBit i =
          primeMask.testBit ((k0 + 1) * n + 1 + i) := by
        intro i hi
        rw [Nat.testBit_shiftRight]
        have := hblk (n + i) (by nlinarith)
        rwa [show k0 * n + 1 + (n + i) = (k0 + 1) * n + 1 + i by ring] at this
      have hrec := checkNInner_sound n hn0 hn300 steps (k0 + 1) (block >>> n) cnt' seen'
        (by nlinarith) hblk' hcnt' hseen'
      rwa [show k0 + 1 + steps = k0 + (steps + 1) by omega] at hrec

private lemma checkNOuter_sound (n : ℕ) (hn0 : 0 < n) (hn300 : n ≤ 300) :
    ∀ (blocks rem k0 cnt seen : ℕ),
      (k0 + rem) * n ≤ SIEVE_LIM →
      cnt = Nat.primeCounting (k0 * n) % n →
      (∀ r < n, seen.testBit r = true →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ k0 ∧ Nat.primeCounting (k * n) % n = r) →
      checkNOuter n (2 ^ n - 1) (2 ^ n - 1) blocks rem (primeMask >>> (k0 * n + 1)) cnt seen = true →
      ∀ r < n, ∃ k : ℕ, 1 ≤ k ∧ k ≤ k0 + rem ∧ Nat.primeCounting (k * n) % n = r
  | 0, _, _, _, _, _, _, _, h => by simp [checkNOuter] at h
  | blocks + 1, rem, k0, cnt, seen, hlim, hcnt, hseen, h => by
    unfold checkNOuter at h
    by_cases hrem0 : Nat.beq rem 0 = true
    · rw [if_pos hrem0] at h; cases h
    · rw [if_neg hrem0] at h
      dsimp only at h
      set step := Nat.min 64 rem
      have hstep_le : step ≤ rem := Nat.min_le_right 64 rem
      have hstep_64 : step ≤ 64 := Nat.min_le_left 64 rem
      have hstepn_lt : step * n < 2 ^ 25 := by
        have : 64 * 300 < 2 ^ 25 := by decide
        nlinarith
      rw [pow2_eq (step * n) hstepn_lt] at h
      set blk := Nat.land (primeMask >>> (k0 * n + 1)) (2 ^ (step * n) - 1)
      have hblk : ∀ i < step * n, blk.testBit i = primeMask.testBit (k0 * n + 1 + i) := by
        intro i hi
        change ((primeMask >>> (k0 * n + 1)) &&& (2 ^ (step * n) - 1)).testBit i = _
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
        simp [hi]
      have hinner := checkNInner_sound n hn0 hn300 step k0 blk cnt seen
        (by nlinarith) hblk hcnt hseen
      cases hres : checkNInner n (2 ^ n - 1) (2 ^ n - 1) step blk cnt seen with
      | none =>
        rw [hres] at hinner
        intro r hr
        rcases hinner r hr with ⟨k, hk1, hk2, hpc⟩
        exact ⟨k, hk1, by omega, hpc⟩
      | some cs =>
        rcases cs with ⟨cnt', seen'⟩
        rw [hres] at h hinner
        dsimp only at h
        have hshr : (primeMask >>> (k0 * n + 1)) >>> (step * n) =
            primeMask >>> ((k0 + step) * n + 1) := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← pow_add,
            show k0 * n + 1 + step * n = (k0 + step) * n + 1 by ring]
        rw [hshr] at h
        have hlim' : (k0 + step + (rem - step)) * n ≤ SIEVE_LIM := by
          rw [show k0 + step + (rem - step) = k0 + rem by omega]; exact hlim
        have hrec := checkNOuter_sound n hn0 hn300 blocks (rem - step) (k0 + step) cnt' seen'
          hlim' hinner.1 hinner.2 h
        rwa [show k0 + step + (rem - step) = k0 + rem by omega] at hrec

private lemma checkN_sound {n p : ℕ} (h : checkN primeMask n p = true) :
    ∀ r < n, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * p ∧ Nat.primeCounting (k * n) % n = r := by
  unfold checkN at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨hn0, hn300⟩, houter⟩
  have hn_lt : n < 2 ^ 25 := lt_of_le_of_lt hn300 (by decide)
  rw [pow2_eq n hn_lt] at houter
  set lim := Nat.min (2 * p) (SIEVE_LIM / n)
  have hlim_le : lim ≤ 2 * p := Nat.min_le_left _ _
  have hlim_sieve : (0 + lim) * n ≤ SIEVE_LIM := by
    rw [zero_add]
    exact le_trans (Nat.mul_le_mul_right n (Nat.min_le_right _ _)) (Nat.div_mul_le_self SIEVE_LIM n)
  have hpc0 : (0 : ℕ) = Nat.primeCounting (0 * n) % n := by simp
  have hseen0 : ∀ r < n, (0 : ℕ).testBit r = true →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 0 ∧ Nat.primeCounting (k * n) % n = r := fun _ _ hb => by simp at hb
  have hres := checkNOuter_sound n hn0 hn300 (lim / 64 + 2) lim 0 0 0
    hlim_sieve hpc0 hseen0 (by simpa using houter)
  intro r hr
  rcases hres r hr with ⟨k, hk1, hk2, hpc⟩
  exact ⟨k, hk1, by omega, hpc⟩

private def checkChunk (pm : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (n, p) :: rest => if checkN pm n p then checkChunk pm rest else false

private lemma checkChunk_sound :
    ∀ (xs : List (ℕ × ℕ)), checkChunk primeMask xs = true →
      ∀ n p, (n, p) ∈ xs →
        ∀ r < n, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * p ∧ Nat.primeCounting (k * n) % n = r
  | [], _, _, _, hm => by simp at hm
  | (n0, p0) :: rest, h, n, p, hm => by
    unfold checkChunk at h
    by_cases hc : checkN primeMask n0 p0 = true
    · rw [if_pos hc] at h
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hmem
      · exact checkN_sound hc
      · exact checkChunk_sound rest h n p hmem
    · rw [if_neg hc] at h; cases h

/-! ### Part 5: Certifying the first 300 primes `Nat.nth Nat.Prime (n - 1)` -/

private def checkPrimes300 : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, xs => xs.isEmpty
  | steps + 1, cur, rank, xs =>
    if isPrimeSmall cur then
      let rank' := rank + 1
      match xs with
      | (n, p) :: rest =>
        if Nat.beq rank' n && Nat.beq cur p then checkPrimes300 steps (cur + 1) rank' rest
        else false
      | [] => false
    else checkPrimes300 steps (cur + 1) rank xs

private lemma checkPrimes300_sound :
    ∀ steps cur rank xs,
      cur + steps ≤ 2500 →
      Nat.count Nat.Prime cur = rank →
      checkPrimes300 steps cur rank xs = true →
      ∀ k : ℕ, rank < k → k ≤ Nat.count Nat.Prime (cur + steps) →
        (k, Nat.nth Nat.Prime (k - 1)) ∈ xs
  | 0, cur, rank, xs, _, hcnt, _, k, h1, h2 => by
    simp [hcnt] at h2; omega
  | steps + 1, cur, rank, xs, hle, hcnt, h, k, h1, h2 => by
    unfold checkPrimes300 at h
    by_cases hp : isPrimeSmall cur = true
    · rw [if_pos hp] at h
      have hcurP : cur.Prime := (isPrimeSmall_iff (by omega)).mp hp
      have hcnt' : Nat.count Nat.Prime (cur + 1) = rank + 1 := by
        rw [Nat.count_succ, if_pos hcurP, hcnt]
      cases xs with
      | nil => cases h
      | cons hd tl =>
        rcases hd with ⟨n0, p0⟩
        dsimp only at h
        by_cases hok : (Nat.beq (rank + 1) n0 && Nat.beq cur p0) = true
        · rw [if_pos hok] at h
          simp only [Bool.and_eq_true, Nat.beq_eq] at hok
          rcases hok with ⟨hn_eq, hp_eq⟩
          subst hn_eq; subst hp_eq
          simp only [List.mem_cons]
          by_cases hk : k = rank + 1
          · left
            subst hk
            congr 1
            simp only [Nat.add_sub_cancel]
            rw [← hcnt]
            exact Nat.nth_count hcurP
          · right
            have h2' : k ≤ Nat.count Nat.Prime (cur + 1 + steps) := by
              rwa [show cur + 1 + steps = cur + (steps + 1) by omega]
            exact checkPrimes300_sound steps (cur + 1) (rank + 1) tl (by omega) hcnt' h k (by omega) h2'
        · rw [if_neg hok] at h; cases h
    · rw [if_neg hp] at h
      have hcurNP : ¬ cur.Prime := fun hc => hp ((isPrimeSmall_iff (by omega)).mpr hc)
      have hcnt' : Nat.count Nat.Prime (cur + 1) = rank := by
        rw [Nat.count_succ, if_neg hcurNP, hcnt, add_zero]
      have h2' : k ≤ Nat.count Nat.Prime (cur + 1 + steps) := by
        rwa [show cur + 1 + steps = cur + (steps + 1) by omega]
      exact checkPrimes300_sound steps (cur + 1) rank xs (by omega) hcnt' h k h1 h2'

/-! ### Part 6: Certified 15 chunks (`n = 1..300`) -/

private def chunk0 : List (ℕ × ℕ) := [(1, 2), (2, 3), (3, 5), (4, 7), (5, 11), (6, 13), (7, 17), (8, 19), (9, 23), (10, 29), (11, 31), (12, 37), (13, 41), (14, 43), (15, 47), (16, 53), (17, 59), (18, 61), (19, 67), (20, 71)]

private def chunk0_ok : PLift (checkChunk primeMask chunk0 = true) := ⟨by decide +kernel⟩

private def chunk1 : List (ℕ × ℕ) := [(21, 73), (22, 79), (23, 83), (24, 89), (25, 97), (26, 101), (27, 103), (28, 107), (29, 109), (30, 113), (31, 127), (32, 131), (33, 137), (34, 139), (35, 149), (36, 151), (37, 157), (38, 163), (39, 167), (40, 173)]

private def chunk1_ok : PLift (checkChunk primeMask chunk1 = true) := ⟨by decide +kernel⟩

private def chunk2 : List (ℕ × ℕ) := [(41, 179), (42, 181), (43, 191), (44, 193), (45, 197), (46, 199), (47, 211), (48, 223), (49, 227), (50, 229), (51, 233), (52, 239), (53, 241), (54, 251), (55, 257), (56, 263), (57, 269), (58, 271), (59, 277), (60, 281)]

private def chunk2_ok : PLift (checkChunk primeMask chunk2 = true) := ⟨by decide +kernel⟩

private def chunk3 : List (ℕ × ℕ) := [(61, 283), (62, 293), (63, 307), (64, 311), (65, 313), (66, 317), (67, 331), (68, 337), (69, 347), (70, 349), (71, 353), (72, 359), (73, 367), (74, 373), (75, 379), (76, 383), (77, 389), (78, 397), (79, 401), (80, 409)]

private def chunk3_ok : PLift (checkChunk primeMask chunk3 = true) := ⟨by decide +kernel⟩

private def chunk4 : List (ℕ × ℕ) := [(81, 419), (82, 421), (83, 431), (84, 433), (85, 439), (86, 443), (87, 449), (88, 457), (89, 461), (90, 463), (91, 467), (92, 479), (93, 487), (94, 491), (95, 499), (96, 503), (97, 509), (98, 521), (99, 523), (100, 541)]

private def chunk4_ok : PLift (checkChunk primeMask chunk4 = true) := ⟨by decide +kernel⟩

private def chunk5 : List (ℕ × ℕ) := [(101, 547), (102, 557), (103, 563), (104, 569), (105, 571), (106, 577), (107, 587), (108, 593), (109, 599), (110, 601), (111, 607), (112, 613), (113, 617), (114, 619), (115, 631), (116, 641), (117, 643), (118, 647), (119, 653), (120, 659)]

private def chunk5_ok : PLift (checkChunk primeMask chunk5 = true) := ⟨by decide +kernel⟩

private def chunk6 : List (ℕ × ℕ) := [(121, 661), (122, 673), (123, 677), (124, 683), (125, 691), (126, 701), (127, 709), (128, 719), (129, 727), (130, 733), (131, 739), (132, 743), (133, 751), (134, 757), (135, 761), (136, 769), (137, 773), (138, 787), (139, 797), (140, 809)]

private def chunk6_ok : PLift (checkChunk primeMask chunk6 = true) := ⟨by decide +kernel⟩

private def chunk7 : List (ℕ × ℕ) := [(141, 811), (142, 821), (143, 823), (144, 827), (145, 829), (146, 839), (147, 853), (148, 857), (149, 859), (150, 863), (151, 877), (152, 881), (153, 883), (154, 887), (155, 907), (156, 911), (157, 919), (158, 929), (159, 937), (160, 941)]

private def chunk7_ok : PLift (checkChunk primeMask chunk7 = true) := ⟨by decide +kernel⟩

private def chunk8 : List (ℕ × ℕ) := [(161, 947), (162, 953), (163, 967), (164, 971), (165, 977), (166, 983), (167, 991), (168, 997), (169, 1009), (170, 1013), (171, 1019), (172, 1021), (173, 1031), (174, 1033), (175, 1039), (176, 1049), (177, 1051), (178, 1061), (179, 1063), (180, 1069)]

private def chunk8_ok : PLift (checkChunk primeMask chunk8 = true) := ⟨by decide +kernel⟩

private def chunk9 : List (ℕ × ℕ) := [(181, 1087), (182, 1091), (183, 1093), (184, 1097), (185, 1103), (186, 1109), (187, 1117), (188, 1123), (189, 1129), (190, 1151), (191, 1153), (192, 1163), (193, 1171), (194, 1181), (195, 1187), (196, 1193), (197, 1201), (198, 1213), (199, 1217), (200, 1223)]

private def chunk9_ok : PLift (checkChunk primeMask chunk9 = true) := ⟨by decide +kernel⟩

private def chunk10 : List (ℕ × ℕ) := [(201, 1229), (202, 1231), (203, 1237), (204, 1249), (205, 1259), (206, 1277), (207, 1279), (208, 1283), (209, 1289), (210, 1291), (211, 1297), (212, 1301), (213, 1303), (214, 1307), (215, 1319), (216, 1321), (217, 1327), (218, 1361), (219, 1367), (220, 1373)]

private def chunk10_ok : PLift (checkChunk primeMask chunk10 = true) := ⟨by decide +kernel⟩

private def chunk11 : List (ℕ × ℕ) := [(221, 1381), (222, 1399), (223, 1409), (224, 1423), (225, 1427), (226, 1429), (227, 1433), (228, 1439), (229, 1447), (230, 1451), (231, 1453), (232, 1459), (233, 1471), (234, 1481), (235, 1483), (236, 1487), (237, 1489), (238, 1493), (239, 1499), (240, 1511)]

private def chunk11_ok : PLift (checkChunk primeMask chunk11 = true) := ⟨by decide +kernel⟩

private def chunk12 : List (ℕ × ℕ) := [(241, 1523), (242, 1531), (243, 1543), (244, 1549), (245, 1553), (246, 1559), (247, 1567), (248, 1571), (249, 1579), (250, 1583), (251, 1597), (252, 1601), (253, 1607), (254, 1609), (255, 1613), (256, 1619), (257, 1621), (258, 1627), (259, 1637), (260, 1657)]

private def chunk12_ok : PLift (checkChunk primeMask chunk12 = true) := ⟨by decide +kernel⟩

private def chunk13 : List (ℕ × ℕ) := [(261, 1663), (262, 1667), (263, 1669), (264, 1693), (265, 1697), (266, 1699), (267, 1709), (268, 1721), (269, 1723), (270, 1733), (271, 1741), (272, 1747), (273, 1753), (274, 1759), (275, 1777), (276, 1783), (277, 1787), (278, 1789), (279, 1801), (280, 1811)]

private def chunk13_ok : PLift (checkChunk primeMask chunk13 = true) := ⟨by decide +kernel⟩

private def chunk14 : List (ℕ × ℕ) := [(281, 1823), (282, 1831), (283, 1847), (284, 1861), (285, 1867), (286, 1871), (287, 1873), (288, 1877), (289, 1879), (290, 1889), (291, 1901), (292, 1907), (293, 1913), (294, 1931), (295, 1933), (296, 1949), (297, 1951), (298, 1973), (299, 1979), (300, 1987)]

private def chunk14_ok : PLift (checkChunk primeMask chunk14 = true) := ⟨by decide +kernel⟩

private def allChunks : List (ℕ × ℕ) :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++
  chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++
  chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14

private def primes300_ok : PLift (checkPrimes300 1988 0 0 allChunks = true) := ⟨by decide +kernel⟩

private lemma checkPrimes300_count :
    ∀ steps cur rank xs,
      cur + steps ≤ 2500 →
      Nat.count Nat.Prime cur = rank →
      checkPrimes300 steps cur rank xs = true →
      Nat.count Nat.Prime (cur + steps) = rank + xs.length
  | 0, cur, rank, xs, _, hcnt, h => by
    unfold checkPrimes300 at h
    cases xs with
    | nil => simpa using hcnt
    | cons _ _ => simp at h
  | steps + 1, cur, rank, xs, hle, hcnt, h => by
    unfold checkPrimes300 at h
    by_cases hp : isPrimeSmall cur = true
    · rw [if_pos hp] at h
      have hcurP : cur.Prime := (isPrimeSmall_iff (by omega)).mp hp
      have hcnt' : Nat.count Nat.Prime (cur + 1) = rank + 1 := by
        rw [Nat.count_succ, if_pos hcurP, hcnt]
      cases xs with
      | nil => cases h
      | cons hd tl =>
        rcases hd with ⟨n0, p0⟩
        dsimp only at h
        by_cases hok : (Nat.beq (rank + 1) n0 && Nat.beq cur p0) = true
        · rw [if_pos hok] at h
          have hrec := checkPrimes300_count steps (cur + 1) (rank + 1) tl (by omega) hcnt' h
          rw [show cur + 1 + steps = cur + (steps + 1) by omega] at hrec
          simp only [List.length_cons]
          omega
        · rw [if_neg hok] at h; cases h
    · rw [if_neg hp] at h
      have hcurNP : ¬ cur.Prime := fun hc => hp ((isPrimeSmall_iff (by omega)).mpr hc)
      have hcnt' : Nat.count Nat.Prime (cur + 1) = rank := by
        rw [Nat.count_succ, if_neg hcurNP, hcnt, add_zero]
      have hrec := checkPrimes300_count steps (cur + 1) rank xs (by omega) hcnt' h
      rwa [show cur + 1 + steps = cur + (steps + 1) by omega] at hrec

private lemma allChunks_len : allChunks.length = 300 := by
  unfold allChunks
  simp only [List.length_append,
    show chunk0.length = 20 by decide, show chunk1.length = 20 by decide,
    show chunk2.length = 20 by decide, show chunk3.length = 20 by decide,
    show chunk4.length = 20 by decide, show chunk5.length = 20 by decide,
    show chunk6.length = 20 by decide, show chunk7.length = 20 by decide,
    show chunk8.length = 20 by decide, show chunk9.length = 20 by decide,
    show chunk10.length = 20 by decide, show chunk11.length = 20 by decide,
    show chunk12.length = 20 by decide, show chunk13.length = 20 by decide,
    show chunk14.length = 20 by decide]

private lemma allChunks_sound :
    ∀ n p, (n, p) ∈ allChunks →
      ∀ r < n, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * p ∧ Nat.primeCounting (k * n) % n = r := by
  intro n p hmem
  unfold allChunks at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h
  · exact checkChunk_sound chunk0 chunk0_ok.down n p h
  · exact checkChunk_sound chunk1 chunk1_ok.down n p h
  · exact checkChunk_sound chunk2 chunk2_ok.down n p h
  · exact checkChunk_sound chunk3 chunk3_ok.down n p h
  · exact checkChunk_sound chunk4 chunk4_ok.down n p h
  · exact checkChunk_sound chunk5 chunk5_ok.down n p h
  · exact checkChunk_sound chunk6 chunk6_ok.down n p h
  · exact checkChunk_sound chunk7 chunk7_ok.down n p h
  · exact checkChunk_sound chunk8 chunk8_ok.down n p h
  · exact checkChunk_sound chunk9 chunk9_ok.down n p h
  · exact checkChunk_sound chunk10 chunk10_ok.down n p h
  · exact checkChunk_sound chunk11 chunk11_ok.down n p h
  · exact checkChunk_sound chunk12 chunk12_ok.down n p h
  · exact checkChunk_sound chunk13 chunk13_ok.down n p h
  · exact checkChunk_sound chunk14 chunk14_ok.down n p h

end OMA_oeis_a237643_R1_H1

open OMA_oeis_a237643_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a237643_R1.H1 := by
  intro n hn0 hn300 r hr
  have hcnt := checkPrimes300_count 1988 0 0 allChunks (by decide) (Nat.count_zero Nat.Prime) primes300_ok.down
  rw [allChunks_len, Nat.zero_add, Nat.zero_add] at hcnt
  have hmem := checkPrimes300_sound 1988 0 0 allChunks (by decide) (Nat.count_zero Nat.Prime) primes300_ok.down n hn0
    (by rw [Nat.zero_add, hcnt]; exact hn300)
  exact allChunks_sound n (Nat.nth Nat.Prime (n - 1)) hmem r hr
