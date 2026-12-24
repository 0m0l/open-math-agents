import OMAReductions.R_OeisA238568_conjecture_1_R1_H2_R2

-- Credit: @josephabickel
-- Proves OeisA238568.conjecture_1.R1.H2.R2.H2: upper bound on the von Mangoldt
-- contribution of proper prime powers in [n^2 - π(n^2), n^2] for all n > 60.

namespace OMA.OeisA238568H2

open Finset ArithmeticFunction

/- ### Elementary Chebyshev bounds on `Nat.primeCounting` -/

private lemma primeCounting_le_div_three_add (y : ℕ) :
    Nat.primeCounting y ≤ y / 3 + 3 := by
  by_cases hy : y < 6
  · interval_cases y <;> decide
  · have h6 : 6 ≤ y := by omega
    have hadd := Nat.primeCounting_add_le (a := 6) (k := 6) (by decide) (le_refl 6) (y - 6)
    rw [Nat.add_sub_cancel' h6] at hadd
    have hp6 : Nat.primeCounting 6 = 3 := by decide
    have ht6 : Nat.totient 6 = 2 := by decide
    rw [hp6, ht6] at hadd
    omega

private lemma pow_primeCounting_sub_le (y x : ℕ) (hyx : y ≤ x) :
    y ^ (Nat.primeCounting x - Nat.primeCounting y) ≤ 4 ^ x := by
  have hsub : Nat.primesLE y ⊆ Nat.primesLE x := by
    intro p hp
    simp only [Nat.primesLE, Nat.primesBelow, mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hcard : (Nat.primesLE x \ Nat.primesLE y).card =
      Nat.primeCounting x - Nat.primeCounting y := by
    rw [card_sdiff, inter_eq_left.mpr hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  calc
    y ^ (Nat.primeCounting x - Nat.primeCounting y)
        = ∏ _p ∈ Nat.primesLE x \ Nat.primesLE y, y := by
          rw [prod_const, hcard]
    _ ≤ ∏ p ∈ Nat.primesLE x \ Nat.primesLE y, p := by
          apply prod_le_prod'
          intro p hp
          rw [mem_sdiff] at hp
          simp only [Nat.primesLE, Nat.primesBelow, mem_filter, mem_range] at hp
          have hnotlt : ¬ p < y + 1 := fun h => hp.2 ⟨h, hp.1.2⟩
          omega
    _ ≤ ∏ p ∈ (range (x + 1)).filter Nat.Prime, p := by
          apply prod_le_prod_of_subset_of_one_le'
          · intro p hp
            have hp' := (mem_sdiff.mp hp).1
            simp only [Nat.primesLE, Nat.primesBelow, mem_filter, mem_range] at hp' ⊢
            exact hp'
          · intro p hp _
            exact (mem_filter.mp hp).2.one_le
    _ = primorial x := rfl
    _ ≤ 4 ^ x := primorial_le_four_pow x

private lemma primeCounting_le_nat_bound {y x e : ℕ} (he : 1 ≤ e) (h2e : 2 ^ e ≤ y) (hyx : y ≤ x) :
    Nat.primeCounting x ≤ y / 3 + 3 + (2 * x) / e := by
  have hpow : 2 ^ (e * (Nat.primeCounting x - Nat.primeCounting y)) ≤ 2 ^ (2 * x) := by
    calc
      2 ^ (e * (Nat.primeCounting x - Nat.primeCounting y))
          = (2 ^ e) ^ (Nat.primeCounting x - Nat.primeCounting y) := pow_mul 2 e _
      _ ≤ y ^ (Nat.primeCounting x - Nat.primeCounting y) :=
          Nat.pow_le_pow_left h2e _
      _ ≤ 4 ^ x := pow_primeCounting_sub_le y x hyx
      _ = 2 ^ (2 * x) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hmul : e * (Nat.primeCounting x - Nat.primeCounting y) ≤ 2 * x :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hsub : Nat.primeCounting x - Nat.primeCounting y ≤ (2 * x) / e :=
    (Nat.le_div_iff_mul_le (by omega : 0 < e)).mpr (by rw [mul_comm]; exact hmul)
  have hy := primeCounting_le_div_three_add y
  omega

private lemma primeCounting_sub_mul_log_le {y x : ℕ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    ((Nat.primeCounting x - Nat.primeCounting y : ℕ) : ℝ) * Real.log (y : ℝ) ≤
      (x : ℝ) * (2 * Real.log 2) := by
  have hpow : ((y : ℝ) ^ (Nat.primeCounting x - Nat.primeCounting y)) ≤ (4 : ℝ) ^ x := by
    exact_mod_cast pow_primeCounting_sub_le y x hyx
  have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hlog := Real.log_le_log (pow_pos hypos _) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [hlog4] at hlog
  linarith

/- ### Prime-power helpers -/

private lemma minFac_pow_eq {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).minFac = p := by
  have hpos : p ^ k ≠ 1 := by
    have := hp.one_lt
    exact ne_of_gt (one_lt_pow₀ this (by omega))
  have hm : (p ^ k).minFac.Prime := Nat.minFac_prime hpos
  have hdvd : (p ^ k).minFac ∣ p := hm.dvd_of_dvd_pow (Nat.minFac_dvd _)
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hm.ne_one

private lemma isPrimePow_not_prime_decomp {m : ℕ} (hnp : ¬ m.Prime) (hpp : IsPrimePow m) :
    ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = m ∧ m.minFac = p ∧ m.factorization p = k := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, hk, hpk⟩ := hpp
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have hk1 : k = 1 := by omega
    subst hk1
    rw [pow_one] at hpk
    exact hnp (hpk ▸ hp)
  refine ⟨p, k, hp, hk2, hpk, ?_, ?_⟩
  · rw [← hpk]; exact minFac_pow_eq hp (by omega)
  · rw [← hpk, hp.factorization_pow]; simp

private lemma vonMangoldt_eq_log_minFac {m : ℕ} (hpp : IsPrimePow m) :
    vonMangoldt m = Real.log (m.minFac : ℝ) := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, hk, hpk⟩ := hpp
  rw [← hpk, minFac_pow_eq hp hk, vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]

private lemma sum_filter_not_prime_eq_primePow (a b : ℕ) :
    (∑ m ∈ (Icc a b).filter (fun m => ¬ m.Prime), vonMangoldt m) =
      ∑ m ∈ (Icc a b).filter (fun m => ¬ m.Prime ∧ IsPrimePow m), Real.log (m.minFac : ℝ) := by
  have h1 :
      (∑ m ∈ (Icc a b).filter (fun m => ¬ m.Prime), vonMangoldt m) =
        ∑ m ∈ (Icc a b).filter (fun m => ¬ m.Prime ∧ IsPrimePow m), vonMangoldt m := by
    symm
    apply sum_subset
    · intro m hm
      simp only [mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.1⟩
    · intro m hm hnot
      simp only [mem_filter] at hm hnot
      have hnotpp : ¬ IsPrimePow m := fun hpp => hnot ⟨hm.1, hm.2, hpp⟩
      exact vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [h1]
  apply sum_congr rfl
  intro m hm
  exact vonMangoldt_eq_log_minFac (mem_filter.mp hm).2.2

/- ### Finite range `61 ≤ n ≤ 1599` via 35 covering blocks -/

private def isPrime1600 (m : ℕ) : Bool :=
  if m < 2 then false
  else if m == 2 || m == 3 || m == 5 || m == 7 || m == 11 || m == 13 ||
          m == 17 || m == 19 || m == 23 || m == 29 || m == 31 || m == 37 then true
  else m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0 &&
       m % 11 != 0 && m % 13 != 0 && m % 17 != 0 && m % 19 != 0 &&
       m % 23 != 0 && m % 29 != 0 && m % 31 != 0 && m % 37 != 0

private lemma isPrime1600_of_prime {p : ℕ} (hp : p.Prime) : isPrime1600 p = true := by
  have h2 : 2 ≤ p := hp.two_le
  unfold isPrime1600
  rw [if_neg (by omega)]
  by_cases hsmall :
      (p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
       p == 17 || p == 19 || p == 23 || p == 29 || p == 31 || p == 37) = true
  · rw [if_pos hsmall]
  · rw [if_neg hsmall]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hsmall
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2n, h3n⟩, h5n⟩, h7n⟩, h11n⟩, h13n⟩, h17n⟩, h19n⟩, h23n⟩, h29n⟩, h31n⟩, h37n⟩ := hsmall
    have hnd : ∀ q : ℕ, q.Prime → p ≠ q → p % q ≠ 0 := by
      intro q hq hne hmod
      have hd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd q hd with h1 | hself
      · exact hq.ne_one h1
      · exact hne hself.symm
    have h2' : p % 2 ≠ 0 := hnd 2 (by decide) h2n
    have h3' : p % 3 ≠ 0 := hnd 3 (by decide) h3n
    have h5' : p % 5 ≠ 0 := hnd 5 (by decide) h5n
    have h7' : p % 7 ≠ 0 := hnd 7 (by decide) h7n
    have h11' : p % 11 ≠ 0 := hnd 11 (by decide) h11n
    have h13' : p % 13 ≠ 0 := hnd 13 (by decide) h13n
    have h17' : p % 17 ≠ 0 := hnd 17 (by decide) h17n
    have h19' : p % 19 ≠ 0 := hnd 19 (by decide) h19n
    have h23' : p % 23 ≠ 0 := hnd 23 (by decide) h23n
    have h29' : p % 29 ≠ 0 := hnd 29 (by decide) h29n
    have h31' : p % 31 ≠ 0 := hnd 31 (by decide) h31n
    have h37' : p % 37 ≠ 0 := hnd 37 (by decide) h37n
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2', h3'⟩, h5'⟩, h7'⟩, h11'⟩, h13'⟩, h17'⟩, h19'⟩, h23'⟩, h29'⟩, h31'⟩, h37'⟩

private def primes1600 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
   307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
   547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
   797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
   929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033,
   1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
   1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
   1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367,
   1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
   1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579,
   1583, 1597]

private theorem primes1600_eq :
    primes1600 = (List.range 1600).filter isPrime1600 := by decide +kernel

private theorem primes1600_nodup : primes1600.Nodup := by decide +kernel

private theorem primes1600_ge_two : ∀ p ∈ primes1600, 2 ≤ p := by decide +kernel

private lemma mem_primes1600 {p : ℕ} (hp : p.Prime) (hle : p ≤ 1599) :
    p ∈ primes1600 := by
  rw [primes1600_eq, List.mem_filter]
  exact ⟨List.mem_range.mpr (by omega), isPrime1600_of_prime hp⟩

private def powMulAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => acc
  | fuel + 1, p, pk, lo, hi, acc =>
    if hi < pk then acc
    else powMulAux fuel p (pk * p) lo hi (if lo ≤ pk then acc * p else acc)

private def listBlockProd (L : List ℕ) (lo hi : ℕ) : ℕ :=
  L.foldl (fun acc p => powMulAux 22 p (p * p) lo hi acc) 1

private def blockProd (lo hi : ℕ) : ℕ :=
  listBlockProd primes1600 lo hi

private lemma powMulAux_eq_mul_prod (fuel p k₀ lo hi acc : ℕ) (hp : 2 ≤ p) :
    powMulAux fuel p (p ^ k₀) lo hi acc =
      acc * ∏ _k ∈ (Ico k₀ (k₀ + fuel)).filter (fun k => lo ≤ p ^ k ∧ p ^ k ≤ hi), p := by
  induction fuel generalizing k₀ acc with
  | zero => simp [powMulAux]
  | succ fuel ih =>
    simp only [powMulAux]
    by_cases hgt : hi < p ^ k₀
    · rw [if_pos hgt]
      have hemp : (Ico k₀ (k₀ + (fuel + 1))).filter (fun k => lo ≤ p ^ k ∧ p ^ k ≤ hi) = ∅ := by
        rw [filter_eq_empty_iff]
        intro k hk
        have hk0 : k₀ ≤ k := (mem_Ico.mp hk).1
        have hle : p ^ k₀ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk0
        omega
      rw [hemp, prod_empty, mul_one]
    · rw [if_neg hgt]
      have hpow : p ^ k₀ * p = p ^ (k₀ + 1) := (pow_succ p k₀).symm
      rw [hpow, ih (k₀ + 1)]
      have hIco : Ico k₀ (k₀ + (fuel + 1)) = insert k₀ (Ico (k₀ + 1) (k₀ + 1 + fuel)) := by
        ext k
        simp only [mem_Ico, mem_insert]
        omega
      have hnotmem : k₀ ∉ Ico (k₀ + 1) (k₀ + 1 + fuel) := by simp
      rw [hIco, filter_insert]
      by_cases hlo : lo ≤ p ^ k₀
      · have hcond : lo ≤ p ^ k₀ ∧ p ^ k₀ ≤ hi := ⟨hlo, by omega⟩
        rw [if_pos hlo, if_pos hcond, prod_insert (fun h => hnotmem (mem_filter.mp h).1)]
        ring
      · have hcond : ¬ (lo ≤ p ^ k₀ ∧ p ^ k₀ ≤ hi) := fun h => hlo h.1
        rw [if_neg hlo, if_neg hcond]

private lemma foldl_powMulAux_eq (L : List ℕ) (hnd : L.Nodup) (h2 : ∀ p ∈ L, 2 ≤ p)
    (lo hi acc : ℕ) :
    L.foldl (fun a p => powMulAux 22 p (p * p) lo hi a) acc =
      acc * ∏ p ∈ L.toFinset, ∏ _k ∈ (Ico 2 24).filter (fun k => lo ≤ p ^ k ∧ p ^ k ≤ hi), p := by
  induction L generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp2 : 2 ≤ p := h2 p (List.mem_cons_self ..)
    have hps2 : ∀ q ∈ ps, 2 ≤ q := fun q hq => h2 q (List.mem_cons_of_mem p hq)
    simp only [List.foldl_cons, List.toFinset_cons]
    have hsq : p * p = p ^ 2 := (sq p).symm
    rw [hsq, powMulAux_eq_mul_prod 22 p 2 lo hi acc hp2, ih hnd.2 hps2]
    rw [prod_insert (by simpa using hnd.1)]
    ring

private lemma listBlockProd_eq_prod (L : List ℕ) (hnd : L.Nodup) (h2 : ∀ p ∈ L, 2 ≤ p)
    (lo hi : ℕ) :
    listBlockProd L lo hi =
      ∏ x ∈ (L.toFinset ×ˢ Ico 2 24).filter (fun x => lo ≤ x.1 ^ x.2 ∧ x.1 ^ x.2 ≤ hi),
        x.1 := by
  unfold listBlockProd
  rw [foldl_powMulAux_eq L hnd h2 lo hi 1, one_mul]
  rw [prod_filter, prod_product]
  apply prod_congr rfl
  intro p _
  rw [prod_filter]

private lemma listBlockProd_pos (L : List ℕ) (hnd : L.Nodup) (h2 : ∀ p ∈ L, 2 ≤ p)
    (lo hi : ℕ) : 0 < listBlockProd L lo hi := by
  rw [listBlockProd_eq_prod L hnd h2]
  apply prod_pos
  intro x hx
  have hp : x.1 ∈ L := List.mem_toFinset.mp (mem_product.mp (mem_filter.mp hx).1).1
  have := h2 x.1 hp
  omega

private lemma blockProd_pos (lo hi : ℕ) : 0 < blockProd lo hi :=
  listBlockProd_pos primes1600 primes1600_nodup primes1600_ge_two lo hi

private lemma sum_le_log_listBlockProd (L : List ℕ) (hnd : L.Nodup) (h2 : ∀ p ∈ L, 2 ≤ p)
    (hmemL : ∀ p : ℕ, p.Prime → p ≤ 1599 → p ∈ L) {lo hi : ℕ} (hhi : hi ≤ 1599 ^ 2) :
    (∑ m ∈ (Icc lo hi).filter (fun m => ¬ m.Prime), vonMangoldt m) ≤
      Real.log (listBlockProd L lo hi : ℝ) := by
  rw [sum_filter_not_prime_eq_primePow]
  let S := (Icc lo hi).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
  let T := (L.toFinset ×ˢ Ico 2 24).filter (fun x => lo ≤ x.1 ^ x.2 ∧ x.1 ^ x.2 ≤ hi)
  have hlogT : Real.log (listBlockProd L lo hi : ℝ) = ∑ x ∈ T, Real.log (x.1 : ℝ) := by
    rw [listBlockProd_eq_prod L hnd h2, Nat.cast_prod, Real.log_prod]
    intro x hx
    have hp : x.1 ∈ L := List.mem_toFinset.mp (mem_product.mp (mem_filter.mp hx).1).1
    have := h2 x.1 hp
    exact_mod_cast (by omega : x.1 ≠ 0)
  rw [hlogT]
  let f : ℕ → ℕ × ℕ := fun m => (m.minFac, m.factorization m.minFac)
  have hmap : ∀ m ∈ S, f m ∈ T := by
    intro m hm
    simp only [S, mem_filter, mem_Icc] at hm
    obtain ⟨⟨hlo, hhi_m⟩, hnp, hpp⟩ := hm
    obtain ⟨p, k, hp, hk2, hpk, hmin, hfac⟩ := isPrimePow_not_prime_decomp hnp hpp
    have hp_le : p ≤ 1599 := by
      have hp2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      nlinarith
    have hk_lt : k < 24 := by
      by_contra! hge
      have h2k : 2 ^ 24 ≤ p ^ k :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hge).trans (Nat.pow_le_pow_left hp.two_le k)
      omega
    simp only [T, f, hmin, hfac, mem_filter, mem_product, List.mem_toFinset, mem_Ico]
    exact ⟨⟨hmemL p hp hp_le, hk2, hk_lt⟩, hpk.symm ▸ hlo, hpk.symm ▸ hhi_m⟩
  have hinj : Set.InjOn f S := by
    intro m₁ hm₁ m₂ hm₂ heq
    obtain ⟨_, hnp₁, hpp₁⟩ := mem_filter.mp hm₁
    obtain ⟨_, hnp₂, hpp₂⟩ := mem_filter.mp hm₂
    obtain ⟨p₁, k₁, _, _, hpk₁, hmin₁, hfac₁⟩ := isPrimePow_not_prime_decomp hnp₁ hpp₁
    obtain ⟨p₂, k₂, _, _, hpk₂, hmin₂, hfac₂⟩ := isPrimePow_not_prime_decomp hnp₂ hpp₂
    have hp_eq : p₁ = p₂ := by
      have := congrArg Prod.fst heq
      simpa [f, hmin₁, hmin₂] using this
    have hk_eq : k₁ = k₂ := by
      have := congrArg Prod.snd heq
      simpa [f, hmin₁, hmin₂, hfac₁, hfac₂] using this
    rw [← hpk₁, ← hpk₂, hp_eq, hk_eq]
  calc
    (∑ m ∈ S, Real.log (m.minFac : ℝ))
        = ∑ m ∈ S, Real.log ((f m).1 : ℝ) := rfl
    _ = ∑ x ∈ S.image f, Real.log (x.1 : ℝ) :=
        (sum_image (f := fun x : ℕ × ℕ => Real.log (x.1 : ℝ)) hinj).symm
    _ ≤ ∑ x ∈ T, Real.log (x.1 : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
          exact hmap m hm
        · intro x hx _
          have hp : x.1 ∈ L := List.mem_toFinset.mp (mem_product.mp (mem_filter.mp hx).1).1
          have := h2 x.1 hp
          exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x.1))

private lemma sum_le_log_blockProd {lo hi : ℕ} (hhi : hi ≤ 1599 ^ 2) :
    (∑ m ∈ (Icc lo hi).filter (fun m => ¬ m.Prime), vonMangoldt m) ≤
      Real.log (blockProd lo hi : ℝ) :=
  sum_le_log_listBlockProd primes1600 primes1600_nodup primes1600_ge_two
    (fun _ hp hle => mem_primes1600 hp hle) hhi

private def blockTable : List (ℕ × ℕ × ℕ) :=
  [(61, 66, 9), (67, 70, 9), (71, 72, 9), (73, 78, 9), (79, 82, 9), (83, 86, 9),
   (87, 96, 10), (97, 105, 10), (106, 110, 10), (111, 113, 10), (114, 120, 10), (121, 130, 10),
   (131, 148, 11), (149, 162, 11), (163, 178, 11), (179, 192, 11), (193, 210, 11), (211, 238, 12),
   (239, 262, 12), (263, 282, 12), (283, 310, 12), (311, 348, 13), (349, 385, 13), (386, 430, 13),
   (431, 478, 13), (479, 540, 14), (541, 609, 14), (610, 676, 14), (677, 756, 14), (757, 858, 15),
   (859, 982, 15), (983, 1108, 15), (1109, 1248, 16), (1249, 1446, 16), (1447, 1599, 16)]

private def blockValid (t : ℕ × ℕ × ℕ) : Bool :=
  let a := t.1
  let b := t.2.1
  let e := t.2.2
  let L := (2 ^ e) / 3 + 3 + (2 * b * b) / e
  let P := blockProd (a * a - L) (b * b)
  let P2 := P * P
  decide (61 ≤ a ∧ a ≤ b ∧ b ≤ 1599 ∧ 1 ≤ e ∧ 2 ^ e ≤ a * a ∧ 10 ^ a * (P2 * P2) ≤ 27 ^ a)

private theorem blockTable_valid : blockTable.all blockValid = true := by decide +kernel

private def coversRange : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], lo, hi => decide (hi < lo)
  | (a, b, _) :: rest, lo, hi => decide (a ≤ lo ∧ lo ≤ b) && coversRange rest (b + 1) hi

private theorem blockTable_covers : coversRange blockTable 61 1599 = true := by decide +kernel

private lemma exists_block_of_covers (L : List (ℕ × ℕ × ℕ)) (lo hi n : ℕ)
    (hc : coversRange L lo hi = true) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    ∃ t ∈ L, t.1 ≤ n ∧ n ≤ t.2.1 := by
  induction L generalizing lo with
  | nil =>
    simp only [coversRange, decide_eq_true_eq] at hc
    omega
  | cons t rest ih =>
    rcases t with ⟨a, b, e⟩
    simp only [coversRange, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hnb : n ≤ b
    · exact ⟨(a, b, e), List.mem_cons_self .., by omega, hnb⟩
    · obtain ⟨t', ht', h1, h2⟩ := ih (b + 1) hc.2 (by omega)
      exact ⟨t', List.mem_cons_of_mem _ ht', h1, h2⟩

lemma small_range_bound {n : ℕ} (h61 : 61 ≤ n) (h1599 : n ≤ 1599) :
    (∑ m ∈ (Icc (n ^ 2 - Nat.primeCounting (n ^ 2)) (n ^ 2)).filter (fun m => ¬ m.Prime),
      vonMangoldt m) ≤ (n : ℝ) / 4 := by
  obtain ⟨⟨a, b, e⟩, hmem, han, hnb⟩ := exists_block_of_covers blockTable 61 1599 n blockTable_covers h61 h1599
  have hval := of_decide_eq_true (List.all_eq_true.mp blockTable_valid (a, b, e) hmem)
  dsimp only [blockValid] at hval
  obtain ⟨_, hab, hb1599, he1, h2e, hpow⟩ := hval
  set L := (2 ^ e) / 3 + 3 + (2 * b * b) / e
  have hpi : Nat.primeCounting (n ^ 2) ≤ L := by
    have h2e_n : 2 ^ e ≤ n ^ 2 := h2e.trans (by nlinarith)
    have h1 := primeCounting_le_nat_bound he1 (le_refl (2 ^ e)) h2e_n
    have hdiv : (2 * n ^ 2) / e ≤ (2 * b * b) / e := Nat.div_le_div_right (by nlinarith)
    omega
  have hsub :
      Icc (n ^ 2 - Nat.primeCounting (n ^ 2)) (n ^ 2) ⊆ Icc (a * a - L) (b * b) := by
    intro m hm
    rw [mem_Icc] at hm ⊢
    have h1 : a * a ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ b * b := by nlinarith
    exact ⟨by omega, by omega⟩
  have hsum_le :
      (∑ m ∈ (Icc (n ^ 2 - Nat.primeCounting (n ^ 2)) (n ^ 2)).filter (fun m => ¬ m.Prime),
        vonMangoldt m) ≤ Real.log (blockProd (a * a - L) (b * b) : ℝ) := by
    calc
      _ ≤ ∑ m ∈ (Icc (a * a - L) (b * b)).filter (fun m => ¬ m.Prime), vonMangoldt m :=
          sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub) (fun _ _ _ => vonMangoldt_nonneg)
      _ ≤ Real.log (blockProd (a * a - L) (b * b) : ℝ) :=
          sum_le_log_blockProd (by nlinarith)
  set P := blockProd (a * a - L) (b * b)
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast blockProd_pos (a * a - L) (b * b)
  have hP4 : (P : ℝ) ^ 4 ≤ ((27 : ℝ) / 10) ^ a := by
    have hreal : (10 : ℝ) ^ a * ((P : ℝ) ^ 4) ≤ (27 : ℝ) ^ a := by
      have : 10 ^ a * P ^ 4 ≤ 27 ^ a := by
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hpow
      exact_mod_cast this
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have hexp : ((27 : ℝ) / 10) ^ a ≤ Real.exp (a : ℝ) := by
    rw [show (a : ℝ) = (a : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact pow_le_pow_left₀ (by norm_num) h27 a
  have hlogP : 4 * Real.log (P : ℝ) ≤ (a : ℝ) := by
    have h1 := Real.log_le_log (pow_pos hPpos 4) (hP4.trans hexp)
    rw [Real.log_pow, Real.log_exp] at h1
    simpa using h1
  have hanR : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
  linarith

/- ### Analytic tail `1600 ≤ n` -/

private lemma log_gt_seven {n : ℕ} (hn : 1600 ≤ n) : (7 : ℝ) < Real.log (n : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < n))]
  have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow : (Real.exp 1) ^ 7 < (272 / 100 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by decide)
  have hnum : (272 / 100 : ℝ) ^ 7 < 1600 := by norm_num
  have hnR : (1600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma log_le_div_200 {n : ℕ} (hn : 1600 ≤ n) : Real.log (n : ℝ) ≤ (n : ℝ) / 200 := by
  have hnR : (1600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1600 : Real.log (1600 : ℝ) < 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : (27 / 10 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    have hnum : (1600 : ℝ) < (27 / 10 : ℝ) ^ 8 := by norm_num
    linarith
  have hsplit : Real.log (n : ℝ) = Real.log 1600 + Real.log ((n : ℝ) / 1600) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 1600 by positivity)
  linarith

private lemma log_four_lt : Real.log (4 : ℝ) < 1387 / 1000 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  linarith [Real.log_two_lt_d9]

private lemma primeCounting_sq_mul_log_le {n : ℕ} (hn : 1600 ≤ n) :
    (Nat.primeCounting (n ^ 2) : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
  set s := Nat.sqrt n
  have hs40 : 40 ≤ s := by
    rw [Nat.le_sqrt]
    omega
  have hs_le : s * s ≤ n := Nat.sqrt_le n
  have hs_gt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hs_lin : 40 * s ≤ n := by nlinarith
  have h10s : 9 * n ≤ 10 * (s * s) := by nlinarith
  set y := n * s
  have hy2 : 2 ≤ y := by dsimp only [y]; nlinarith
  have hy_le : y ≤ n ^ 2 := by dsimp only [y]; nlinarith
  have hlogn : (7 : ℝ) < Real.log (n : ℝ) := log_gt_seven hn
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  -- Lower bound `Real.log y >= (94 / 63) * Real.log n`
  have hlogy : (94 / 63 : ℝ) * Real.log (n : ℝ) ≤ Real.log (y : ℝ) := by
    have hy2_ge : (9 / 10 : ℝ) * (n : ℝ) ^ 3 ≤ (y : ℝ) ^ 2 := by
      have : (9 : ℝ) * (n : ℝ) ^ 3 ≤ 10 * ((y : ℝ) ^ 2) := by
        have hnat : 9 * n ^ 3 ≤ 10 * y ^ 2 := by
          dsimp only [y]; nlinarith
        exact_mod_cast hnat
      linarith
    have hlog_y2 : Real.log ((9 / 10 : ℝ) * (n : ℝ) ^ 3) ≤ Real.log ((y : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hy2_ge
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog_y2
    have hlog910 : -(1 / 9 : ℝ) ≤ Real.log (9 / 10 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (10 / 9 : ℝ) by norm_num)
      rw [show (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    push_cast at hlog_y2
    linarith
  have hlogy_pos : (0 : ℝ) < Real.log (y : ℝ) := by nlinarith
  -- Chebyshev bound on `pi(n^2) - pi(y)`
  have hcheb := primeCounting_sub_mul_log_le hy2 hy_le
  have hsub_bound :
      ((Nat.primeCounting (n ^ 2) - Nat.primeCounting y : ℕ) : ℝ) * Real.log (n : ℝ) ≤
        (9303 / 10000 : ℝ) * (n : ℝ) ^ 2 := by
    have h1 :
        ((Nat.primeCounting (n ^ 2) - Nat.primeCounting y : ℕ) : ℝ) * ((94 / 63 : ℝ) * Real.log (n : ℝ)) ≤
          (n ^ 2 : ℕ) * (2 * Real.log 2) := by
      calc
        _ ≤ ((Nat.primeCounting (n ^ 2) - Nat.primeCounting y : ℕ) : ℝ) * Real.log (y : ℝ) :=
            mul_le_mul_of_nonneg_left hlogy (Nat.cast_nonneg _)
        _ ≤ _ := hcheb
    have h2 : (2 : ℝ) * Real.log 2 < 1387 / 1000 := by linarith [Real.log_two_lt_d9]
    have hn2_pos : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    push_cast at h1
    nlinarith
  -- Bound `pi(y) * log n`
  have hpiy : (Nat.primeCounting y : ℝ) ≤ (y : ℝ) / 3 + 3 := by
    have hnat := primeCounting_le_div_three_add y
    have hdiv : ((y / 3 : ℕ) : ℝ) ≤ (y : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self y 3
    have hcast : (Nat.primeCounting y : ℝ) ≤ ((y / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
    linarith
  -- Bound `Real.log n <= 2 * (3 + (s + 1) / 41)`
  have hlogn_s : Real.log (n : ℝ) ≤ 2 * (3 + ((s : ℝ) + 1) / 41) := by
    have hns : (n : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
      have : n ≤ (s + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    have h1 : Real.log (n : ℝ) ≤ 2 * Real.log ((s : ℝ) + 1) := by
      have := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hns
      rw [Real.log_pow] at this
      push_cast at this
      exact this
    have hlog41 : Real.log (41 : ℝ) < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (27 / 10 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by decide)
      have hnum : (41 : ℝ) < (27 / 10 : ℝ) ^ 4 := by norm_num
      linarith
    have hsplit : Real.log ((s : ℝ) + 1) = Real.log 41 + Real.log (((s : ℝ) + 1) / 41) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((s : ℝ) + 1) / 41 by positivity)
    linarith
  have hsR : (40 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_lin
  have hs2R : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le
  have hy_term : ((y : ℝ) / 3) * Real.log (n : ℝ) ≤ (1 / 15 : ℝ) * (n : ℝ) ^ 2 := by
    have hyR : (y : ℝ) = (n : ℝ) * (s : ℝ) := by dsimp only [y]; push_cast; rfl
    rw [hyR]
    have hmul : ((n : ℝ) * (s : ℝ) / 3) * Real.log (n : ℝ) ≤
        ((n : ℝ) * (s : ℝ) / 3) * (2 * (3 + ((s : ℝ) + 1) / 41)) :=
      mul_le_mul_of_nonneg_left hlogn_s (by positivity)
    nlinarith
  have h3_term : (3 : ℝ) * Real.log (n : ℝ) ≤ (3 / 200 : ℝ) * (n : ℝ) := by
    linarith [log_le_div_200 hn]
  have hnR : (1600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi_split : (Nat.primeCounting (n ^ 2) : ℝ) =
      ((Nat.primeCounting (n ^ 2) - Nat.primeCounting y : ℕ) : ℝ) + (Nat.primeCounting y : ℝ) := by
    have hle : Nat.primeCounting y ≤ Nat.primeCounting (n ^ 2) := Nat.monotone_primeCounting hy_le
    exact_mod_cast (Nat.sub_add_cancel hle).symm
  rw [hpi_split, add_mul]
  have hpiy_mul : (Nat.primeCounting y : ℝ) * Real.log (n : ℝ) ≤
      ((y : ℝ) / 3 + 3) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hpiy hlogn_pos.le
  nlinarith

private lemma sum_S2_bound {n L : ℕ} (hn : 1600 ≤ n) (hL5 : 5 * L ≤ n ^ 2)
    (hLlog : (L : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2) :
    let S := (Icc (n ^ 2 - L) (n ^ 2)).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
    (∑ m ∈ S.filter (fun m => m = m.minFac ^ 2), Real.log (m.minFac : ℝ)) ≤
      (80 / 567 + 31 / 750 : ℝ) * (n : ℝ) := by
  intro S
  set S2 := S.filter (fun m => m = m.minFac ^ 2)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith [log_gt_seven hn]
  have hlogn_ub : Real.log (n : ℝ) ≤ (n : ℝ) / 200 := log_le_div_200 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hne : S2.Nonempty
  · have hcard2 : (S2.card : ℝ) ≤ (80 / 567 : ℝ) * ((L : ℝ) / (n : ℝ)) + 124 / 15 := by
      let P2 := S2.image Nat.minFac
      have hinj : Set.InjOn Nat.minFac S2 := by
        intro m₁ hm₁ m₂ hm₂ heq
        have h1 : m₁ = m₁.minFac ^ 2 := (mem_filter.mp hm₁).2
        have h2 : m₂ = m₂.minFac ^ 2 := (mem_filter.mp hm₂).2
        rw [h1, h2, heq]
      have hP2_card : P2.card = S2.card := card_image_of_injOn hinj
      have hP2_ne : P2.Nonempty := hne.image Nat.minFac
      set a := P2.min' hP2_ne
      obtain ⟨ma, hma, hamin⟩ := mem_image.mp (min'_mem P2 hP2_ne)
      have hmaS : ma ∈ S := (mem_filter.mp hma).1
      have hma_sq : ma = a ^ 2 := by dsimp only [a]; rw [← hamin]; exact (mem_filter.mp hma).2
      have hma_Icc : n ^ 2 - L ≤ ma ∧ ma ≤ n ^ 2 := mem_Icc.mp (mem_filter.mp hmaS).1
      have ha_sq_lo : n ^ 2 - L ≤ a ^ 2 := hma_sq ▸ hma_Icc.1
      have ha_sq_hi : a ^ 2 ≤ n ^ 2 := hma_sq ▸ hma_Icc.2
      have ha_le_n : a ≤ n := by nlinarith
      have ha_lb : 89 * n ≤ 100 * a := by
        have h45 : 4 * n ^ 2 ≤ 5 * a ^ 2 := by omega
        nlinarith
      have h30a : 30 < a := by omega
      have hP2_sub : P2 ⊆ (Ico a (a + (n - a + 1))).filter (Nat.Coprime 30) := by
        intro p hp
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
        have hmS : m ∈ S := (mem_filter.mp hm).1
        have hm_sq : m = m.minFac ^ 2 := (mem_filter.mp hm).2
        have hm_hi : m.minFac ^ 2 ≤ n ^ 2 := hm_sq ▸ (mem_Icc.mp (mem_filter.mp hmS).1).2
        obtain ⟨q, _, hq, _, _, hqmin, _⟩ :=
          isPrimePow_not_prime_decomp (mem_filter.mp hmS).2.1 (mem_filter.mp hmS).2.2
        have hp_prime : m.minFac.Prime := hqmin ▸ hq
        have ha_le_p : a ≤ m.minFac := min'_le P2 m.minFac hp
        have hp_le_n : m.minFac ≤ n := by nlinarith
        rw [mem_filter, mem_Ico]
        refine ⟨⟨ha_le_p, by omega⟩, ?_⟩
        rw [Nat.coprime_comm]
        exact Nat.coprime_of_lt_prime (by decide) (by omega) hp_prime
      have hcop := Nat.Ico_filter_coprime_le (a := 30) a (n - a + 1) (by decide)
      have ht30 : Nat.totient 30 = 8 := by decide
      rw [ht30] at hcop
      have hle_card : S2.card ≤ 8 * ((n - a + 1) / 30 + 1) := by
        rw [← hP2_card]
        exact (card_le_card hP2_sub).trans hcop
      have hdiff_nat : (n - a) * (189 * n) ≤ 100 * L := by
        have hsq_diff : n ^ 2 - a ^ 2 ≤ L := by omega
        have hfact : (n - a) * (n + a) = n ^ 2 - a ^ 2 := by
          zify [ha_le_n, ha_sq_hi]; ring
        nlinarith
      have hdiff_real : ((n - a : ℕ) : ℝ) ≤ (100 / 189 : ℝ) * ((L : ℝ) / (n : ℝ)) := by
        have h1 : ((n - a : ℕ) : ℝ) * (189 * (n : ℝ)) ≤ 100 * (L : ℝ) := by exact_mod_cast hdiff_nat
        rw [mul_div_assoc', le_div_iff₀ hn_pos]
        linarith
      have hdiv30 : (((n - a + 1) / 30 : ℕ) : ℝ) ≤ (((n - a : ℕ) : ℝ) + 1) / 30 := by
        rw [le_div_iff₀ (by norm_num)]
        have : ((n - a + 1) / 30) * 30 ≤ n - a + 1 := Nat.div_mul_le_self _ 30
        exact_mod_cast this
      have hcast : (S2.card : ℝ) ≤ 8 * ((((n - a + 1) / 30 : ℕ) : ℝ) + 1) := by exact_mod_cast hle_card
      linarith
    have hterm2 : ∀ m ∈ S2, Real.log (m.minFac : ℝ) ≤ Real.log (n : ℝ) := by
      intro m hm
      have hmS : m ∈ S := (mem_filter.mp hm).1
      have hm_sq : m = m.minFac ^ 2 := (mem_filter.mp hm).2
      have hm_hi : m.minFac ^ 2 ≤ n ^ 2 := hm_sq ▸ (mem_Icc.mp (mem_filter.mp hmS).1).2
      obtain ⟨q, _, hq, _, _, hqmin, _⟩ :=
        isPrimePow_not_prime_decomp (mem_filter.mp hmS).2.1 (mem_filter.mp hmS).2.2
      have hpos : 0 < m.minFac := hqmin ▸ hq.pos
      have hle : m.minFac ≤ n := by nlinarith
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    have hsum2 : (∑ m ∈ S2, Real.log (m.minFac : ℝ)) ≤ (S2.card : ℝ) * Real.log (n : ℝ) := by
      simpa [nsmul_eq_mul] using sum_le_card_nsmul S2 _ (Real.log (n : ℝ)) hterm2
    have hLn_log : ((L : ℝ) / (n : ℝ)) * Real.log (n : ℝ) ≤ (n : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      nlinarith
    have hmul2 := mul_le_mul_of_nonneg_right hcard2 hlogn_pos.le
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    positivity

private lemma sum_S3_bound {n L : ℕ} (hn : 1600 ≤ n) (hL5 : 5 * L ≤ n ^ 2)
    (hLlog : (L : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2) :
    let S := (Icc (n ^ 2 - L) (n ^ 2)).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
    (∑ m ∈ S.filter (fun m => m = m.minFac ^ 3), Real.log (m.minFac : ℝ)) ≤
      (3 / 100 : ℝ) * (n : ℝ) := by
  intro S
  set S3 := S.filter (fun m => m = m.minFac ^ 3)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith [log_gt_seven hn]
  have hlogn_ub : Real.log (n : ℝ) ≤ (n : ℝ) / 200 := log_le_div_200 hn
  have hnR : (1600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hne : S3.Nonempty
  · let P3 := S3.image Nat.minFac
    have hinj : Set.InjOn Nat.minFac S3 := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁ = m₁.minFac ^ 3 := (mem_filter.mp hm₁).2
      have h2 : m₂ = m₂.minFac ^ 3 := (mem_filter.mp hm₂).2
      rw [h1, h2, heq]
    have hP3_card : P3.card = S3.card := card_image_of_injOn hinj
    have hP3_ne : P3.Nonempty := hne.image Nat.minFac
    set a := P3.min' hP3_ne
    set b := P3.max' hP3_ne
    have hab : a ≤ b := min'_le P3 b (max'_mem P3 hP3_ne)
    have hP3_sub : P3 ⊆ Icc a b := fun p hp => mem_Icc.mpr ⟨min'_le P3 p hp, le_max' P3 p hp⟩
    have hcard3 : S3.card ≤ (b - a) + 1 := by
      rw [← hP3_card]
      have := (card_le_card hP3_sub).trans_eq (Nat.card_Icc a b)
      omega
    obtain ⟨ma, hma, hamin⟩ := mem_image.mp (min'_mem P3 hP3_ne)
    obtain ⟨mb, hmb, hbmin⟩ := mem_image.mp (max'_mem P3 hP3_ne)
    have hma_cube : ma = a ^ 3 := by dsimp only [a]; rw [← hamin]; exact (mem_filter.mp hma).2
    have hmb_cube : mb = b ^ 3 := by dsimp only [b]; rw [← hbmin]; exact (mem_filter.mp hmb).2
    have ha3_lo : n ^ 2 - L ≤ a ^ 3 := hma_cube ▸ (mem_Icc.mp (mem_filter.mp (mem_filter.mp hma).1).1).1
    have hb3_hi : b ^ 3 ≤ n ^ 2 := hmb_cube ▸ (mem_Icc.mp (mem_filter.mp (mem_filter.mp hmb).1).1).2
    have ha3_lb : 4 * n ^ 2 ≤ 5 * a ^ 3 := by omega
    have hcube_diff : (b - a) * (3 * a ^ 2) ≤ L := by
      have h1 : b ^ 3 - a ^ 3 ≤ L := by omega
      have h2 : (b - a) * (b ^ 2 + b * a + a ^ 2) = b ^ 3 - a ^ 3 := by
        zify [hab, Nat.pow_le_pow_left hab 3]
        ring
      have h3 : 3 * a ^ 2 ≤ b ^ 2 + b * a + a ^ 2 := by nlinarith
      exact (Nat.mul_le_mul_left (b - a) h3).trans (h2.le.trans h1)
    have hba_log : ((b - a : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (1 / 25 : ℝ) * (n : ℝ) := by
      have hcubeR : (((b - a : ℕ) : ℝ) * (3 * (a : ℝ) ^ 2)) ≤ (L : ℝ) := by
        exact_mod_cast hcube_diff
      have ha3R : (4 / 5 : ℝ) * (n : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 := by
        have : (4 : ℝ) * (n : ℝ) ^ 2 ≤ 5 * (a : ℝ) ^ 3 := by exact_mod_cast ha3_lb
        linarith
      have hpow3 : (((b - a : ℕ) : ℝ) * (3 * (a : ℝ) ^ 2)) ^ 3 ≤ (L : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hcubeR 3
      have ha6R : ((4 / 5 : ℝ) * (n : ℝ) ^ 2) ^ 2 ≤ ((a : ℝ) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ha3R 2
      have hlhs : ((b - a : ℕ) : ℝ) ^ 3 * (27 * ((4 / 5 : ℝ) * (n : ℝ) ^ 2) ^ 2) ≤ (L : ℝ) ^ 3 := by
        calc
          ((b - a : ℕ) : ℝ) ^ 3 * (27 * ((4 / 5 : ℝ) * (n : ℝ) ^ 2) ^ 2)
              ≤ ((b - a : ℕ) : ℝ) ^ 3 * (27 * ((a : ℝ) ^ 3) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha6R (by norm_num)) (by positivity)
          _ = (((b - a : ℕ) : ℝ) * (3 * (a : ℝ) ^ 2)) ^ 3 := by ring
          _ ≤ (L : ℝ) ^ 3 := hpow3
      have hL3 : (L : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ 6 := by
        calc
          (L : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 3 = ((L : ℝ) * Real.log (n : ℝ)) ^ 3 := by ring
          _ ≤ ((n : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hLlog 3
          _ = (n : ℝ) ^ 6 := by ring
      have hmul_log := mul_le_mul_of_nonneg_right hlhs (pow_nonneg hlogn_pos.le 3)
      have hcomb : (((b - a : ℕ) : ℝ) * Real.log (n : ℝ)) ^ 3 * ((432 / 25 : ℝ) * (n : ℝ) ^ 4) ≤
          (n : ℝ) ^ 6 := by
        have : (((b - a : ℕ) : ℝ) * Real.log (n : ℝ)) ^ 3 * ((432 / 25 : ℝ) * (n : ℝ) ^ 4) =
            ((b - a : ℕ) : ℝ) ^ 3 * (27 * ((4 / 5 : ℝ) * (n : ℝ) ^ 2) ^ 2) * (Real.log (n : ℝ)) ^ 3 := by
          ring
        rw [this]
        exact hmul_log.trans hL3
      have hrhs : (n : ℝ) ^ 6 ≤ ((1 / 25 : ℝ) * (n : ℝ)) ^ 3 * ((432 / 25 : ℝ) * (n : ℝ) ^ 4) := by
        have : ((1 / 25 : ℝ) * (n : ℝ)) ^ 3 * ((432 / 25 : ℝ) * (n : ℝ) ^ 4) =
            (432 / 390625 : ℝ) * (n : ℝ) * (n : ℝ) ^ 6 := by ring
        rw [this]
        have h1 : (1 : ℝ) ≤ (432 / 390625 : ℝ) * (n : ℝ) := by linarith
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity) 6]
      have hcube_ineq : (((b - a : ℕ) : ℝ) * Real.log (n : ℝ)) ^ 3 ≤ ((1 / 25 : ℝ) * (n : ℝ)) ^ 3 :=
        le_of_mul_le_mul_right (hcomb.trans hrhs) (by positivity)
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hcube_ineq
    have hterm3 : ∀ m ∈ S3, Real.log (m.minFac : ℝ) ≤ (2 / 3 : ℝ) * Real.log (n : ℝ) := by
      intro m hm
      have hmS : m ∈ S := (mem_filter.mp hm).1
      have hm_cube : m = m.minFac ^ 3 := (mem_filter.mp hm).2
      have hm_hi : m.minFac ^ 3 ≤ n ^ 2 := hm_cube ▸ (mem_Icc.mp (mem_filter.mp hmS).1).2
      obtain ⟨q, _, hq, _, _, hqmin, _⟩ :=
        isPrimePow_not_prime_decomp (mem_filter.mp hmS).2.1 (mem_filter.mp hmS).2.2
      have hpos : (0 : ℝ) < (m.minFac : ℝ) := by exact_mod_cast (hqmin ▸ hq.pos)
      have hle : ((m.minFac : ℝ) ^ 3) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm_hi
      have hlog := Real.log_le_log (pow_pos hpos 3) hle
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hsum3 : (∑ m ∈ S3, Real.log (m.minFac : ℝ)) ≤
        (S3.card : ℝ) * ((2 / 3 : ℝ) * Real.log (n : ℝ)) := by
      simpa [nsmul_eq_mul] using sum_le_card_nsmul S3 _ ((2 / 3 : ℝ) * Real.log (n : ℝ)) hterm3
    have hcard3R : (S3.card : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1 := by exact_mod_cast hcard3
    have hmul3 := mul_le_mul_of_nonneg_right hcard3R (show (0 : ℝ) ≤ (2 / 3 : ℝ) * Real.log (n : ℝ) by positivity)
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    positivity

private lemma sum_S4_bound {n L : ℕ} (hn : 1600 ≤ n) (hL5 : 5 * L ≤ n ^ 2) :
    let S := (Icc (n ^ 2 - L) (n ^ 2)).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
    (∑ m ∈ S.filter (fun m => m ≠ m.minFac ^ 2 ∧ m ≠ m.minFac ^ 3), Real.log (m.minFac : ℝ)) ≤
      (1387 / 40000 : ℝ) * (n : ℝ) := by
  intro S
  set S4 := S.filter (fun m => m ≠ m.minFac ^ 2 ∧ m ≠ m.minFac ^ 3)
  set s := Nat.sqrt n
  have hs40 : 40 ≤ s := by rw [Nat.le_sqrt]; omega
  have hs_le : s * s ≤ n := Nat.sqrt_le n
  have hs_lin : 40 * s ≤ n := by nlinarith
  have hinj4 : Set.InjOn Nat.minFac S4 := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁S : m₁ ∈ S := (mem_filter.mp hm₁).1
    have hm₂S : m₂ ∈ S := (mem_filter.mp hm₂).1
    have hI₁ : n ^ 2 - L ≤ m₁ ∧ m₁ ≤ n ^ 2 := mem_Icc.mp (mem_filter.mp hm₁S).1
    have hI₂ : n ^ 2 - L ≤ m₂ ∧ m₂ ≤ n ^ 2 := mem_Icc.mp (mem_filter.mp hm₂S).1
    obtain ⟨p₁, k₁, hp₁, _, hpk₁, hmin₁, _⟩ :=
      isPrimePow_not_prime_decomp (mem_filter.mp hm₁S).2.1 (mem_filter.mp hm₁S).2.2
    obtain ⟨p₂, k₂, hp₂, _, hpk₂, hmin₂, _⟩ :=
      isPrimePow_not_prime_decomp (mem_filter.mp hm₂S).2.1 (mem_filter.mp hm₂S).2.2
    have hpeq : p₁ = p₂ := by rw [← hmin₁, ← hmin₂, heq]
    subst hpeq
    have hn2_pos : 0 < n ^ 2 := by nlinarith
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2m : 2 * m₁ ≤ m₂ := by
          rw [← hpk₁, ← hpk₂]
          have hpow : p₁ ^ (k₁ + 1) ≤ p₁ ^ k₂ := Nat.pow_le_pow_right hp₁.pos (by omega)
          rw [pow_succ'] at hpow
          have h2p : 2 ≤ p₁ := hp₁.two_le
          nlinarith
        omega
      · have h2m : 2 * m₂ ≤ m₁ := by
          rw [← hpk₁, ← hpk₂]
          have hpow : p₁ ^ (k₂ + 1) ≤ p₁ ^ k₁ := Nat.pow_le_pow_right hp₁.pos (by omega)
          rw [pow_succ'] at hpow
          have h2p : 2 ≤ p₁ := hp₁.two_le
          nlinarith
        omega
    rw [← hpk₁, ← hpk₂, hk_eq]
  have hsub4 : S4.image Nat.minFac ⊆ (range (s + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
    have hmS : m ∈ S := (mem_filter.mp hm).1
    have hne23 := (mem_filter.mp hm).2
    have hm_hi : m ≤ n ^ 2 := (mem_Icc.mp (mem_filter.mp hmS).1).2
    obtain ⟨q, k, hq, hk2, hpk, hmin, _⟩ :=
      isPrimePow_not_prime_decomp (mem_filter.mp hmS).2.1 (mem_filter.mp hmS).2.2
    have hk4 : 4 ≤ k := by
      by_contra! hlt
      have : k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl
      · exact hne23.1 (by rw [hmin, hpk])
      · exact hne23.2 (by rw [hmin, hpk])
    have hq4 : q ^ 4 ≤ n ^ 2 := (Nat.pow_le_pow_right hq.pos hk4).trans (hpk.le.trans hm_hi)
    have hq2 : q ^ 2 ≤ n := by nlinarith
    have hqs : q ≤ s := Nat.le_sqrt.mpr (by nlinarith)
    rw [hmin, mem_filter, mem_range]
    exact ⟨by omega, hq⟩
  have hprim_log :
      (∑ p ∈ (range (s + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤ (s : ℝ) * Real.log 4 := by
    rw [← Real.log_prod (fun p hp => by exact_mod_cast (mem_filter.mp hp).2.ne_zero)]
    rw [← Nat.cast_prod]
    have hle : ((primorial s : ℕ) : ℝ) ≤ (4 : ℝ) ^ s := by exact_mod_cast primorial_le_four_pow s
    have hpos : (0 : ℝ) < (primorial s : ℝ) := by exact_mod_cast primorial_pos s
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_pow] at hlog
    exact hlog
  have hsum4 :
      (∑ m ∈ S4, Real.log (m.minFac : ℝ)) ≤ ∑ p ∈ (range (s + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
    have himg : (∑ p ∈ S4.image Nat.minFac, Real.log (p : ℝ)) = ∑ m ∈ S4, Real.log (m.minFac : ℝ) :=
      sum_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj4
    rw [← himg]
    apply sum_le_sum_of_subset_of_nonneg hsub4
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  have hsR : (40 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_lin
  have hlog4 := log_four_lt
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  nlinarith

lemma large_range_bound {n : ℕ} (hn : 1600 ≤ n) :
    (∑ m ∈ (Icc (n ^ 2 - Nat.primeCounting (n ^ 2)) (n ^ 2)).filter (fun m => ¬ m.Prime),
      vonMangoldt m) ≤ (n : ℝ) / 4 := by
  set L := Nat.primeCounting (n ^ 2)
  have hlogn : (7 : ℝ) < Real.log (n : ℝ) := log_gt_seven hn
  have hLlog : (L : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := primeCounting_sq_mul_log_le hn
  have hL5 : 5 * L ≤ n ^ 2 := by
    have : (5 : ℝ) * (L : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact_mod_cast this
  rw [sum_filter_not_prime_eq_primePow]
  set S := (Icc (n ^ 2 - L) (n ^ 2)).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
  let S2 := S.filter (fun m => m = m.minFac ^ 2)
  let S3 := S.filter (fun m => m = m.minFac ^ 3)
  let S4 := S.filter (fun m => m ≠ m.minFac ^ 2 ∧ m ≠ m.minFac ^ 3)
  have hS_eq : S = S2 ∪ (S3 ∪ S4) := by
    ext m
    simp only [S2, S3, S4, mem_union, mem_filter]
    constructor
    · intro hm
      by_cases h2 : m = m.minFac ^ 2
      · exact Or.inl ⟨hm, h2⟩
      · by_cases h3 : m = m.minFac ^ 3
        · exact Or.inr (Or.inl ⟨hm, h3⟩)
        · exact Or.inr (Or.inr ⟨hm, h2, h3⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj34 : Disjoint S3 S4 := by
    rw [disjoint_left]
    intro m hm3 hm4
    exact (mem_filter.mp hm4).2.2 (mem_filter.mp hm3).2
  have hdisj234 : Disjoint S2 (S3 ∪ S4) := by
    rw [disjoint_left]
    intro m hm2 hm34
    have h2 : m = m.minFac ^ 2 := (mem_filter.mp hm2).2
    rw [mem_union] at hm34
    rcases hm34 with hm3 | hm4
    · have h3 : m = m.minFac ^ 3 := (mem_filter.mp hm3).2
      have hmS := (mem_filter.mp hm2).1
      obtain ⟨p, _, hp, _, _, hmin, _⟩ :=
        isPrimePow_not_prime_decomp (mem_filter.mp hmS).2.1 (mem_filter.mp hmS).2.2
      have hp2 : 2 ≤ m.minFac := hmin ▸ hp.two_le
      nlinarith
    · exact (mem_filter.mp hm4).2.1 h2
  have hsplit : (∑ m ∈ S, Real.log (m.minFac : ℝ)) =
      (∑ m ∈ S2, Real.log (m.minFac : ℝ)) +
      (∑ m ∈ S3, Real.log (m.minFac : ℝ)) +
      (∑ m ∈ S4, Real.log (m.minFac : ℝ)) := by
    rw [hS_eq, sum_union hdisj234, sum_union hdisj34, add_assoc]
  have h2 := sum_S2_bound hn hL5 hLlog
  have h3 := sum_S3_bound hn hL5 hLlog
  have h4 := sum_S4_bound hn hL5
  linarith

end OMA.OeisA238568H2

theorem OMA.solution : OMA.R_OeisA238568_conjecture_1_R1_H2_R2.H2 := by
  intro n hn
  by_cases hsmall : n ≤ 1599
  · exact OMA.OeisA238568H2.small_range_bound (by omega) hsmall
  · exact OMA.OeisA238568H2.large_range_bound (by omega)
