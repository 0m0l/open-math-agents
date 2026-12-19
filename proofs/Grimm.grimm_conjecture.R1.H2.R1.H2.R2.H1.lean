import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

/-!
# Finite verification of Hall's condition for Grimm runs of length 14 through 29

Adapts the smooth-member / small-power reduction of @rickmanelius (`R1.H2.R1`),
the trial-division primality certificate of @linche89 (`R1.H2.R1.H1`), and the
smoothness-power constant and divisor-exponent decomposition of @2894638479
(`R1.H2.R1.H2.R1.H1`).

For any failing `k`-smooth set `T` in a composite run `n, ..., n + k - 1` with
`14 ≤ k ≤ 29`:
* If `n ≤ 4409`, a certified chain of primes from `1` to `4409` traps the run
  inside a prime gap of length at least `14`, and every such gap has an injective
  assignment of distinct primes below `29` to all its `23`-smooth members.
* If `4409 < n`, the maximizer argument yields `m ∈ T` such that
  `d = n + m` divides `lcm(1, ..., 28) = 80313433200`. Every divisor `d > 4409`
  of `80313433200` already admits an injective assignment of distinct primes
  below `29` to all `23`-smooth integers in `[d - 28, d + 28]`.
-/

namespace OMA.Proof_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H1

open OMA.R_Grimm_grimm_conjecture_R1_H2_R1

private def noDivUpTo (q : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 1 =>
    (if (d + 1) * (d + 1) ≤ q then q % (d + 1) != 0 else true) && noDivUpTo q d

private lemma not_dvd_of_noDivUpTo {q m d : ℕ} (h : noDivUpTo q m = true)
    (hd2 : 2 ≤ d) (hdm : d ≤ m) (hsq : d * d ≤ q) : ¬ d ∣ q := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      unfold noDivUpTo at h
      simp only [Bool.and_eq_true] at h
      by_cases hEq : d = m' + 2
      · subst hEq
        have h1 := h.1
        rw [if_pos hsq] at h1
        simp only [bne_iff_ne, ne_eq] at h1
        intro hdvd
        exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h.2 (by omega)

private def isPrime67 (q : ℕ) : Bool :=
  decide (2 ≤ q) && decide (q < 68 * 68) && noDivUpTo q 67

private lemma prime_and_lt_of_isPrime67 {q : ℕ} (h : isPrime67 q = true) :
    q.Prime ∧ q < 68 * 68 := by
  unfold isPrime67 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq2, hqhi⟩, hnd⟩ := h
  refine ⟨?_, hqhi⟩
  rw [Nat.prime_def_lt']
  refine ⟨hq2, fun d hd2 hdlt hdvd => ?_⟩
  by_cases hle : d * d ≤ q
  · have hd67 : d ≤ 67 := by nlinarith
    exact not_dvd_of_noDivUpTo hnd hd2 hd67 hle hdvd
  · have hqdiv : q / d ∣ q := Nat.div_dvd_of_dvd hdvd
    have hq2' : 2 ≤ q / d := by
      obtain ⟨c, hc⟩ := hdvd
      have hc2 : 2 ≤ c := by
        by_contra hlt
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> omega
      rw [hc, Nat.mul_div_cancel_left c (by omega)]
      exact hc2
    have hprod : (q / d) * d = q := Nat.div_mul_cancel hdvd
    have hlt2 : q / d < d := by nlinarith
    have hsq' : (q / d) * (q / d) ≤ q := by nlinarith
    have hq67 : q / d ≤ 67 := by nlinarith
    exact not_dvd_of_noDivUpTo hnd hq2' hq67 hsq' hqdiv

/-- `2^36 * 3^22 * 5^15 * 7^12 * 11^10 * 13^9 * 17^8 * 19^8 * 23^8`, divisible by every
`23`-smooth positive integer strictly below `80313433229`. -/
private def smoothM : ℕ :=
  2324523184188018520426945907757935801898483846092204072296881833957566609096704000000000000000

private def smoothExp : ℕ → ℕ
  | 2 => 36
  | 3 => 22
  | 5 => 15
  | 7 => 12
  | 11 => 10
  | 13 => 9
  | 17 => 8
  | 19 => 8
  | _ => 8

private lemma small_prime_bound :
    ∀ p : Fin 29, (p : ℕ).Prime →
      80313433229 ≤ (p : ℕ) ^ (smoothExp (p : ℕ) + 1) ∧
        smoothM % (p : ℕ) ^ smoothExp (p : ℕ) = 0 := by
  decide +kernel

private lemma mod_smoothM_eq_zero_of_smooth {x : ℕ} (hx0 : x ≠ 0) (hxU : x < 80313433229)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 29) : smoothM % x = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  have hM0 : smoothM ≠ 0 := by decide
  rw [← Nat.factorization_le_iff_dvd hx0 hM0, Finsupp.le_def]
  intro p
  by_cases hp : p ∈ x.primeFactors
  · obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    have hp29 : p < 29 := hs p hprime hdiv
    have hbound : 80313433229 ≤ p ^ (smoothExp p + 1) ∧ smoothM % p ^ smoothExp p = 0 :=
      small_prime_bound ⟨p, hp29⟩ hprime
    obtain ⟨hhi, hmod⟩ := hbound
    have hpow : p ^ x.factorization p ≤ x :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) (Nat.ordProj_dvd x p)
    have hexp : x.factorization p ≤ smoothExp p := by
      by_contra! hlt
      have hge : p ^ (smoothExp p + 1) ≤ p ^ x.factorization p :=
        Nat.pow_le_pow_right hprime.pos (Nat.succ_le_of_lt hlt)
      omega
    have hdvd : p ^ smoothExp p ∣ smoothM := Nat.dvd_of_mod_eq_zero hmod
    exact hexp.trans ((hprime.pow_dvd_iff_le_factorization hM0).mp hdvd)
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    rw [hp]
    exact Nat.zero_le _

private def collectSmooth (lo : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | n + 1, acc =>
    match smoothM % (lo + n) == 0 with
    | true => collectSmooth lo n ((lo + n) :: acc)
    | false => collectSmooth lo n acc

private lemma collectSmooth_spec (lo n : ℕ) (acc : List ℕ)
    (hge : ∀ y ∈ acc, lo + n ≤ y) (hnd : acc.Nodup) :
    (collectSmooth lo n acc).Nodup ∧
      ∀ y : ℕ, (y ∈ acc ∨ (lo ≤ y ∧ y < lo + n ∧ smoothM % y = 0)) →
        y ∈ collectSmooth lo n acc := by
  induction n generalizing acc with
  | zero =>
    simp only [collectSmooth]
    refine ⟨hnd, fun y hy => ?_⟩
    rcases hy with hacc | ⟨h1, h2, _⟩
    · exact hacc
    · omega
  | succ m ih =>
    simp only [collectSmooth]
    cases hmod : (smoothM % (lo + m) == 0) with
    | false =>
      dsimp only
      have hge' : ∀ y ∈ acc, lo + m ≤ y := fun y hy => by have := hge y hy; omega
      obtain ⟨ih_nd, ih_mem⟩ := ih acc hge' hnd
      refine ⟨ih_nd, fun y hy => ih_mem y ?_⟩
      rcases hy with hacc | ⟨h1, h2, h3⟩
      · exact Or.inl hacc
      · by_cases hyx : y = lo + m
        · subst hyx
          have ht := beq_iff_eq.mpr h3
          rw [hmod] at ht
          exact absurd ht (by decide)
        · exact Or.inr ⟨h1, by omega, h3⟩
    | true =>
      dsimp only
      have hge' : ∀ y ∈ (lo + m) :: acc, lo + m ≤ y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := hge y hy'
          omega
      have hnd' : ((lo + m) :: acc).Nodup := by
        rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, hnd⟩
        have := hge (lo + m) hmem
        omega
      obtain ⟨ih_nd, ih_mem⟩ := ih ((lo + m) :: acc) hge' hnd'
      refine ⟨ih_nd, fun y hy => ih_mem y ?_⟩
      rcases hy with hacc | ⟨h1, h2, h3⟩
      · exact Or.inl (List.mem_cons_of_mem (lo + m) hacc)
      · by_cases hyx : y = lo + m
        · subst hyx
          exact Or.inl List.mem_cons_self
        · exact Or.inr ⟨h1, by omega, h3⟩

private def removePrime (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | q :: qs =>
    match q == p with
    | true => removePrime p qs
    | false => q :: removePrime p qs

private lemma mem_removePrime {p q : ℕ} {l : List ℕ} (h : q ∈ removePrime p l) :
    q ∈ l ∧ q ≠ p := by
  induction l with
  | nil => simp [removePrime] at h
  | cons r rs ih =>
    simp only [removePrime] at h
    cases hr : (r == p) with
    | false =>
      simp only [hr] at h
      rcases List.mem_cons.mp h with rfl | hm
      · refine ⟨List.mem_cons_self, fun heq => ?_⟩
        have ht := beq_iff_eq.mpr heq
        rw [hr] at ht
        exact absurd ht (by decide)
      · obtain ⟨hm', hne⟩ := ih hm
        exact ⟨List.mem_cons_of_mem r hm', hne⟩
    | true =>
      simp only [hr] at h
      obtain ⟨hm, hne⟩ := ih h
      exact ⟨List.mem_cons_of_mem r hm, hne⟩

private def tryPrimes (matchRest : List ℕ → Bool) (x : ℕ) (avail : List ℕ) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    match x % p == 0 with
    | true => matchRest (removePrime p avail) || tryPrimes matchRest x avail rest
    | false => tryPrimes matchRest x avail rest

private lemma tryPrimes_sound (P : List ℕ → Bool) (x : ℕ) (avail cs : List ℕ)
    (hsub : ∀ p ∈ cs, p ∈ avail) (h : tryPrimes P x avail cs = true) :
    ∃ p ∈ avail, p ∣ x ∧ P (removePrime p avail) = true := by
  induction cs with
  | nil => simp [tryPrimes] at h
  | cons p rest ih =>
    simp only [tryPrimes] at h
    cases hmod : (x % p == 0) with
    | false =>
      simp only [hmod] at h
      exact ih (fun q hq => hsub q (List.mem_cons_of_mem p hq)) h
    | true =>
      simp only [hmod] at h
      rw [Bool.or_eq_true] at h
      rcases h with hleft | hright
      · exact ⟨p, hsub p List.mem_cons_self, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod), hleft⟩
      · exact ih (fun q hq => hsub q (List.mem_cons_of_mem p hq)) hright

private def matchList : List ℕ → List ℕ → Bool
  | [], _ => true
  | x :: xs, avail => tryPrimes (matchList xs) x avail avail

private lemma matchList_sound (xs avail : List ℕ) (hnd : xs.Nodup)
    (h : matchList xs avail = true) :
    ∃ f : ℕ → ℕ, (∀ x ∈ xs, f x ∈ avail ∧ f x ∣ x) ∧
      ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → f x ≠ f y := by
  induction xs generalizing avail with
  | nil =>
    exact ⟨fun _ => 0, fun _ hx => absurd hx List.not_mem_nil,
      fun _ hx => absurd hx List.not_mem_nil⟩
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [matchList] at h
    obtain ⟨p, hp_mem, hp_dvd, hrest⟩ :=
      tryPrimes_sound (matchList rest) x avail avail (fun _ hm => hm) h
    obtain ⟨g, hg_mem, hg_inj⟩ := ih (removePrime p avail) hnd.2 hrest
    refine ⟨fun z => if z = x then p else g z, ?_, ?_⟩
    · intro z hz
      dsimp only
      rcases List.mem_cons.mp hz with rfl | hz'
      · rw [if_pos rfl]
        exact ⟨hp_mem, hp_dvd⟩
      · have hne : z ≠ x := fun heq => hnd.1 (heq ▸ hz')
        rw [if_neg hne]
        obtain ⟨hgm, hgd⟩ := hg_mem z hz'
        exact ⟨(mem_removePrime hgm).1, hgd⟩
    · intro a ha b hb hab
      dsimp only
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · rw [if_pos rfl, if_neg hab.symm]
        exact ((mem_removePrime (hg_mem b hb').1).2).symm
      · rw [if_neg hab, if_pos rfl]
        exact (mem_removePrime (hg_mem a ha').1).2
      · have hna : a ≠ x := fun heq => hnd.1 (heq ▸ ha')
        have hnb : b ≠ x := fun heq => hnd.1 (heq ▸ hb')
        rw [if_neg hna, if_neg hnb]
        exact hg_inj a ha' b hb' hab

private def smallPrimes : List ℕ := [23, 19, 17, 13, 11, 7, 5, 3, 2]

private lemma prime_of_mem_smallPrimes {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  unfold smallPrimes at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def checkWindow (lo len : ℕ) : Bool :=
  matchList (collectSmooth lo len []) smallPrimes

private lemma hall_of_checkWindow {lo hi n k : ℕ}
    (hle : lo ≤ hi) (hhi : hi < 80313433229) (hk29 : k ≤ 29)
    (hwin : checkWindow lo (hi + 1 - lo) = true)
    (hn0 : ∀ i : Fin k, n + (i : ℕ) ≠ 0)
    (T : Finset (Fin k))
    (hT : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < k)
    (hbounds : ∀ i ∈ T, lo ≤ n + (i : ℕ) ∧ n + (i : ℕ) ≤ hi) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  unfold checkWindow at hwin
  set xs := collectSmooth lo (hi + 1 - lo) []
  have hspec := collectSmooth_spec lo (hi + 1 - lo) []
    (fun _ h => absurd h List.not_mem_nil) List.nodup_nil
  obtain ⟨hnd, hmem_xs⟩ := hspec
  obtain ⟨f, hf_mem, hf_inj⟩ := matchList_sound xs smallPrimes hnd hwin
  have hmemT : ∀ i ∈ T, n + (i : ℕ) ∈ xs := by
    intro i hiT
    have hb := hbounds i hiT
    have hmod : smoothM % (n + (i : ℕ)) = 0 :=
      mod_smoothM_eq_zero_of_smooth (hn0 i) (by omega)
        (fun p hp hd => lt_of_lt_of_le (hT i hiT p hp hd) hk29)
    exact hmem_xs (n + (i : ℕ)) (Or.inr ⟨hb.1, by omega, hmod⟩)
  let g : Fin k → ℕ := fun i => f (n + (i : ℕ))
  have hg_mem : ∀ i ∈ T, g i ∈ T.biUnion (fun j => (n + (j : ℕ)).primeFactors) := by
    intro i hiT
    obtain ⟨hfp, hfd⟩ := hf_mem (n + (i : ℕ)) (hmemT i hiT)
    exact Finset.mem_biUnion.mpr ⟨i, hiT,
      Nat.mem_primeFactors.mpr ⟨prime_of_mem_smallPrimes hfp, hfd, hn0 i⟩⟩
  have hg_inj : Set.InjOn g ↑T := by
    intro i hiT j hjT heq
    by_contra hne
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
    have hadd : n + (i : ℕ) ≠ n + (j : ℕ) := by omega
    exact hf_inj (n + (i : ℕ)) (hmemT i hiT) (n + (j : ℕ)) (hmemT j hjT) hadd heq
  exact Finset.card_le_card_of_injOn g hg_mem hg_inj

private def checkChain (target : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (target ≤ a)
  | a, b :: rest =>
    decide (a < b) &&
    isPrime67 b &&
    (decide (b - a ≤ 14) || checkWindow (a + 1) (b - a - 1)) &&
    checkChain target b rest

private lemma checkChain_sound {target n k : ℕ} (hk14 : 14 ≤ k) (hk29 : k ≤ 29)
    (hcomp : ∀ i : Fin k, (n + (i : ℕ)).Composite)
    (T : Finset (Fin k))
    (hT : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < k)
    (hn_le : n ≤ target) :
    ∀ (a : ℕ) (rest : List ℕ), checkChain target a rest = true → a < n →
      T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  intro a rest
  induction rest generalizing a with
  | nil =>
    intro hchain han
    simp only [checkChain, decide_eq_true_eq] at hchain
    omega
  | cons b tl ih =>
    intro hchain han
    simp only [checkChain, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchain
    obtain ⟨⟨⟨hab, hb_cert⟩, hstep⟩, htl⟩ := hchain
    obtain ⟨hb_prime, hb_lt⟩ := prime_and_lt_of_isPrime67 hb_cert
    by_cases hbn : b < n
    · exact ih b htl hbn
    · have hnk_le_b : n + k ≤ b := by
        by_contra hlt
        have hidx : b - n < k := by omega
        have hc := hcomp ⟨b - n, hidx⟩
        have heq : n + (b - n) = b := by omega
        change (n + (b - n)).Composite at hc
        rw [heq] at hc
        exact hc.2 hb_prime
      rcases hstep with hshort | hwin
      · omega
      · have hn0 : ∀ i : Fin k, n + (i : ℕ) ≠ 0 := fun i => by have := (hcomp i).1; omega
        have hlo_le_hi : a + 1 ≤ b - 1 := by omega
        have hlen_eq : b - a - 1 = (b - 1) + 1 - (a + 1) := by omega
        rw [hlen_eq] at hwin
        exact hall_of_checkWindow hlo_le_hi (by omega) hk29 hwin hn0 T hT
          (fun i _ => ⟨by omega, by have := i.isLt; omega⟩)

private def chain_0 : List ℕ := [
  13, 23, 37, 47, 61, 73, 83, 97, 109, 113, 127, 139, 151, 163, 173,
  181, 193, 199, 211, 223, 233, 241, 251, 263, 277, 283, 293, 307, 317, 331,
  337, 349, 359, 373, 383, 397, 409, 421, 433, 443, 457, 467, 479, 491, 503,
  509, 523, 541, 547, 557, 571, 577, 587, 601, 613, 619, 631, 643, 653, 661,
  673, 683, 691, 701, 709, 719, 733, 743, 757, 769, 773, 787, 797, 811, 823,
  829, 839, 853, 863, 877, 887, 907, 919, 929, 941, 953, 967, 977, 991, 997,
  1009
]

private def chain_1 : List ℕ := [
  1021, 1033, 1039, 1051, 1063, 1069, 1087, 1097, 1109, 1123, 1129, 1151, 1163, 1171, 1181,
  1193, 1201, 1213, 1223, 1237, 1249, 1259, 1277, 1291, 1303, 1307, 1321, 1327, 1361, 1373,
  1381, 1399, 1409, 1423, 1433, 1447, 1459, 1471, 1483, 1493, 1499, 1511, 1523, 1531, 1543,
  1553, 1567, 1579, 1583, 1597, 1609, 1621, 1627, 1637, 1657, 1669, 1693, 1699, 1709, 1723,
  1733, 1747, 1759, 1777, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1873, 1879, 1889, 1901,
  1913, 1931, 1933, 1949, 1951, 1973, 1987, 1999, 2011, 2017, 2029, 2039, 2053, 2063, 2069,
  2083, 2089
]

private def chain_2 : List ℕ := [
  2099, 2113, 2129, 2143, 2153, 2161, 2179, 2203, 2213, 2221, 2237, 2251, 2267, 2281, 2293,
  2297, 2311, 2333, 2347, 2357, 2371, 2383, 2393, 2399, 2411, 2423, 2437, 2447, 2459, 2473,
  2477, 2503, 2521, 2531, 2543, 2557, 2579, 2593, 2609, 2621, 2633, 2647, 2659, 2671, 2683,
  2693, 2707, 2719, 2731, 2741, 2753, 2767, 2777, 2791, 2803, 2819, 2833, 2843, 2857, 2861,
  2879, 2887, 2897, 2909, 2917, 2927, 2939, 2953, 2963, 2971, 2999, 3011, 3023, 3037, 3049,
  3061, 3067, 3079, 3089, 3109, 3121, 3137, 3163, 3169, 3181, 3191, 3203, 3217, 3229, 3251,
  3259, 3271
]

private def chain_3 : List ℕ := [
  3299, 3313, 3323, 3331, 3343, 3347, 3361, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3463,
  3469, 3491, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583, 3593, 3607, 3617, 3631,
  3643, 3659, 3673, 3677, 3691, 3701, 3709, 3719, 3733, 3739, 3761, 3769, 3779, 3793, 3803,
  3821, 3833, 3847, 3853, 3863, 3877, 3889, 3907, 3919, 3931, 3943, 3947, 3967, 3989, 4003,
  4013, 4027, 4049, 4057, 4073, 4079, 4093, 4099, 4111, 4127, 4139, 4153, 4159, 4177, 4201,
  4211, 4219, 4231, 4243, 4253, 4261, 4273, 4283, 4297, 4327, 4339, 4349, 4363, 4373, 4391,
  4397, 4409
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma chain_0_ok : checkChain 1009 1 chain_0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma chain_1_ok : checkChain 2089 1009 chain_1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma chain_2_ok : checkChain 3271 2089 chain_2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma chain_3_ok : checkChain 4409 3271 chain_3 = true := by decide +kernel

private def checkOne (d : ℕ) : Bool :=
  if d ≤ 4409 then true else checkWindow (d - 28) 57

private lemma checkWindow_of_checkOne {d : ℕ} (h : checkOne d = true) (hgt : 4409 < d) :
    checkWindow (d - 28) 57 = true := by
  unfold checkOne at h
  rw [if_neg (by omega)] at h
  exact h

private def check2 (f : ℕ → Bool) (p : ℕ) (d : ℕ) : Bool :=
  f d && f (d * p)

private lemma check2_sound {f : ℕ → Bool} {p d : ℕ} (h : check2 f p d = true) :
    ∀ e : Fin 2, f (d * p ^ (e : ℕ)) = true := by
  unfold check2 at h
  rw [Bool.and_eq_true] at h
  intro e
  fin_cases e
  · simpa using h.1
  · simpa using h.2

private def check32 (base : ℕ) : Bool :=
  check2 (check2 (check2 (check2 (check2 checkOne 23) 19) 17) 13) 11 base

private lemma check32_sound {base : ℕ} (h : check32 base = true)
    (e f g h' i : Fin 2) :
    checkOne (base * 11 ^ (e : ℕ) * 13 ^ (f : ℕ) * 17 ^ (g : ℕ) *
      19 ^ (h' : ℕ) * 23 ^ (i : ℕ)) = true := by
  unfold check32 at h
  exact check2_sound (check2_sound (check2_sound (check2_sound (check2_sound h e) f) g) h') i

set_option maxHeartbeats 0 in
private lemma chk_0_0_0_0 : check32 (2 ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_0_0_1 : check32 (2 ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_0_1_0 : check32 (2 ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_0_1_1 : check32 (2 ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_0_2_0 : check32 (2 ^ 0 * 3 ^ 0 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_0_2_1 : check32 (2 ^ 0 * 3 ^ 0 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_1_0_0 : check32 (2 ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_1_0_1 : check32 (2 ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_1_1_0 : check32 (2 ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_1_1_1 : check32 (2 ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_1_2_0 : check32 (2 ^ 0 * 3 ^ 1 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_1_2_1 : check32 (2 ^ 0 * 3 ^ 1 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_2_0_0 : check32 (2 ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_2_0_1 : check32 (2 ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_2_1_0 : check32 (2 ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_2_1_1 : check32 (2 ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_2_2_0 : check32 (2 ^ 0 * 3 ^ 2 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_2_2_1 : check32 (2 ^ 0 * 3 ^ 2 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_3_0_0 : check32 (2 ^ 0 * 3 ^ 3 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_3_0_1 : check32 (2 ^ 0 * 3 ^ 3 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_3_1_0 : check32 (2 ^ 0 * 3 ^ 3 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_3_1_1 : check32 (2 ^ 0 * 3 ^ 3 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_3_2_0 : check32 (2 ^ 0 * 3 ^ 3 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_0_3_2_1 : check32 (2 ^ 0 * 3 ^ 3 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_0_0_0 : check32 (2 ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_0_0_1 : check32 (2 ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_0_1_0 : check32 (2 ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_0_1_1 : check32 (2 ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_0_2_0 : check32 (2 ^ 1 * 3 ^ 0 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_0_2_1 : check32 (2 ^ 1 * 3 ^ 0 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_1_0_0 : check32 (2 ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_1_0_1 : check32 (2 ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_1_1_0 : check32 (2 ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_1_1_1 : check32 (2 ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_1_2_0 : check32 (2 ^ 1 * 3 ^ 1 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_1_2_1 : check32 (2 ^ 1 * 3 ^ 1 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_2_0_0 : check32 (2 ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_2_0_1 : check32 (2 ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_2_1_0 : check32 (2 ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_2_1_1 : check32 (2 ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_2_2_0 : check32 (2 ^ 1 * 3 ^ 2 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_2_2_1 : check32 (2 ^ 1 * 3 ^ 2 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_3_0_0 : check32 (2 ^ 1 * 3 ^ 3 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_3_0_1 : check32 (2 ^ 1 * 3 ^ 3 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_3_1_0 : check32 (2 ^ 1 * 3 ^ 3 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_3_1_1 : check32 (2 ^ 1 * 3 ^ 3 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_3_2_0 : check32 (2 ^ 1 * 3 ^ 3 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_1_3_2_1 : check32 (2 ^ 1 * 3 ^ 3 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_0_0_0 : check32 (2 ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_0_0_1 : check32 (2 ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_0_1_0 : check32 (2 ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_0_1_1 : check32 (2 ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_0_2_0 : check32 (2 ^ 2 * 3 ^ 0 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_0_2_1 : check32 (2 ^ 2 * 3 ^ 0 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_1_0_0 : check32 (2 ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_1_0_1 : check32 (2 ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_1_1_0 : check32 (2 ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_1_1_1 : check32 (2 ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_1_2_0 : check32 (2 ^ 2 * 3 ^ 1 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_1_2_1 : check32 (2 ^ 2 * 3 ^ 1 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_2_0_0 : check32 (2 ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_2_0_1 : check32 (2 ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_2_1_0 : check32 (2 ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_2_1_1 : check32 (2 ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_2_2_0 : check32 (2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_2_2_1 : check32 (2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_3_0_0 : check32 (2 ^ 2 * 3 ^ 3 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_3_0_1 : check32 (2 ^ 2 * 3 ^ 3 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_3_1_0 : check32 (2 ^ 2 * 3 ^ 3 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_3_1_1 : check32 (2 ^ 2 * 3 ^ 3 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_3_2_0 : check32 (2 ^ 2 * 3 ^ 3 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_2_3_2_1 : check32 (2 ^ 2 * 3 ^ 3 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_0_0_0 : check32 (2 ^ 3 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_0_0_1 : check32 (2 ^ 3 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_0_1_0 : check32 (2 ^ 3 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_0_1_1 : check32 (2 ^ 3 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_0_2_0 : check32 (2 ^ 3 * 3 ^ 0 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_0_2_1 : check32 (2 ^ 3 * 3 ^ 0 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_1_0_0 : check32 (2 ^ 3 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_1_0_1 : check32 (2 ^ 3 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_1_1_0 : check32 (2 ^ 3 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_1_1_1 : check32 (2 ^ 3 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_1_2_0 : check32 (2 ^ 3 * 3 ^ 1 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_1_2_1 : check32 (2 ^ 3 * 3 ^ 1 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_2_0_0 : check32 (2 ^ 3 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_2_0_1 : check32 (2 ^ 3 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_2_1_0 : check32 (2 ^ 3 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_2_1_1 : check32 (2 ^ 3 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_2_2_0 : check32 (2 ^ 3 * 3 ^ 2 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_2_2_1 : check32 (2 ^ 3 * 3 ^ 2 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_3_0_0 : check32 (2 ^ 3 * 3 ^ 3 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_3_0_1 : check32 (2 ^ 3 * 3 ^ 3 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_3_1_0 : check32 (2 ^ 3 * 3 ^ 3 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_3_1_1 : check32 (2 ^ 3 * 3 ^ 3 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_3_2_0 : check32 (2 ^ 3 * 3 ^ 3 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_3_3_2_1 : check32 (2 ^ 3 * 3 ^ 3 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_0_0_0 : check32 (2 ^ 4 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_0_0_1 : check32 (2 ^ 4 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_0_1_0 : check32 (2 ^ 4 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_0_1_1 : check32 (2 ^ 4 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_0_2_0 : check32 (2 ^ 4 * 3 ^ 0 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_0_2_1 : check32 (2 ^ 4 * 3 ^ 0 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_1_0_0 : check32 (2 ^ 4 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_1_0_1 : check32 (2 ^ 4 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_1_1_0 : check32 (2 ^ 4 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_1_1_1 : check32 (2 ^ 4 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_1_2_0 : check32 (2 ^ 4 * 3 ^ 1 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_1_2_1 : check32 (2 ^ 4 * 3 ^ 1 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_2_0_0 : check32 (2 ^ 4 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_2_0_1 : check32 (2 ^ 4 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_2_1_0 : check32 (2 ^ 4 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_2_1_1 : check32 (2 ^ 4 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_2_2_0 : check32 (2 ^ 4 * 3 ^ 2 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_2_2_1 : check32 (2 ^ 4 * 3 ^ 2 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_3_0_0 : check32 (2 ^ 4 * 3 ^ 3 * 5 ^ 0 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_3_0_1 : check32 (2 ^ 4 * 3 ^ 3 * 5 ^ 0 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_3_1_0 : check32 (2 ^ 4 * 3 ^ 3 * 5 ^ 1 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_3_1_1 : check32 (2 ^ 4 * 3 ^ 3 * 5 ^ 1 * 7 ^ 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_3_2_0 : check32 (2 ^ 4 * 3 ^ 3 * 5 ^ 2 * 7 ^ 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
private lemma chk_4_3_2_1 : check32 (2 ^ 4 * 3 ^ 3 * 5 ^ 2 * 7 ^ 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma checkOne_all_divisors
    (a : Fin 5) (b : Fin 4) (c : Fin 3) (d₀ : Fin 2)
    (e f g h' i : Fin 2) :
    checkOne (2 ^ (a : ℕ) * 3 ^ (b : ℕ) * 5 ^ (c : ℕ) * 7 ^ (d₀ : ℕ) *
      11 ^ (e : ℕ) * 13 ^ (f : ℕ) * 17 ^ (g : ℕ) * 19 ^ (h' : ℕ) * 23 ^ (i : ℕ)) = true := by
  have hbase : check32 (2 ^ (a : ℕ) * 3 ^ (b : ℕ) * 5 ^ (c : ℕ) * 7 ^ (d₀ : ℕ)) = true := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d₀
    · exact chk_0_0_0_0
    · exact chk_0_0_0_1
    · exact chk_0_0_1_0
    · exact chk_0_0_1_1
    · exact chk_0_0_2_0
    · exact chk_0_0_2_1
    · exact chk_0_1_0_0
    · exact chk_0_1_0_1
    · exact chk_0_1_1_0
    · exact chk_0_1_1_1
    · exact chk_0_1_2_0
    · exact chk_0_1_2_1
    · exact chk_0_2_0_0
    · exact chk_0_2_0_1
    · exact chk_0_2_1_0
    · exact chk_0_2_1_1
    · exact chk_0_2_2_0
    · exact chk_0_2_2_1
    · exact chk_0_3_0_0
    · exact chk_0_3_0_1
    · exact chk_0_3_1_0
    · exact chk_0_3_1_1
    · exact chk_0_3_2_0
    · exact chk_0_3_2_1
    · exact chk_1_0_0_0
    · exact chk_1_0_0_1
    · exact chk_1_0_1_0
    · exact chk_1_0_1_1
    · exact chk_1_0_2_0
    · exact chk_1_0_2_1
    · exact chk_1_1_0_0
    · exact chk_1_1_0_1
    · exact chk_1_1_1_0
    · exact chk_1_1_1_1
    · exact chk_1_1_2_0
    · exact chk_1_1_2_1
    · exact chk_1_2_0_0
    · exact chk_1_2_0_1
    · exact chk_1_2_1_0
    · exact chk_1_2_1_1
    · exact chk_1_2_2_0
    · exact chk_1_2_2_1
    · exact chk_1_3_0_0
    · exact chk_1_3_0_1
    · exact chk_1_3_1_0
    · exact chk_1_3_1_1
    · exact chk_1_3_2_0
    · exact chk_1_3_2_1
    · exact chk_2_0_0_0
    · exact chk_2_0_0_1
    · exact chk_2_0_1_0
    · exact chk_2_0_1_1
    · exact chk_2_0_2_0
    · exact chk_2_0_2_1
    · exact chk_2_1_0_0
    · exact chk_2_1_0_1
    · exact chk_2_1_1_0
    · exact chk_2_1_1_1
    · exact chk_2_1_2_0
    · exact chk_2_1_2_1
    · exact chk_2_2_0_0
    · exact chk_2_2_0_1
    · exact chk_2_2_1_0
    · exact chk_2_2_1_1
    · exact chk_2_2_2_0
    · exact chk_2_2_2_1
    · exact chk_2_3_0_0
    · exact chk_2_3_0_1
    · exact chk_2_3_1_0
    · exact chk_2_3_1_1
    · exact chk_2_3_2_0
    · exact chk_2_3_2_1
    · exact chk_3_0_0_0
    · exact chk_3_0_0_1
    · exact chk_3_0_1_0
    · exact chk_3_0_1_1
    · exact chk_3_0_2_0
    · exact chk_3_0_2_1
    · exact chk_3_1_0_0
    · exact chk_3_1_0_1
    · exact chk_3_1_1_0
    · exact chk_3_1_1_1
    · exact chk_3_1_2_0
    · exact chk_3_1_2_1
    · exact chk_3_2_0_0
    · exact chk_3_2_0_1
    · exact chk_3_2_1_0
    · exact chk_3_2_1_1
    · exact chk_3_2_2_0
    · exact chk_3_2_2_1
    · exact chk_3_3_0_0
    · exact chk_3_3_0_1
    · exact chk_3_3_1_0
    · exact chk_3_3_1_1
    · exact chk_3_3_2_0
    · exact chk_3_3_2_1
    · exact chk_4_0_0_0
    · exact chk_4_0_0_1
    · exact chk_4_0_1_0
    · exact chk_4_0_1_1
    · exact chk_4_0_2_0
    · exact chk_4_0_2_1
    · exact chk_4_1_0_0
    · exact chk_4_1_0_1
    · exact chk_4_1_1_0
    · exact chk_4_1_1_1
    · exact chk_4_1_2_0
    · exact chk_4_1_2_1
    · exact chk_4_2_0_0
    · exact chk_4_2_0_1
    · exact chk_4_2_1_0
    · exact chk_4_2_1_1
    · exact chk_4_2_2_0
    · exact chk_4_2_2_1
    · exact chk_4_3_0_0
    · exact chk_4_3_0_1
    · exact chk_4_3_1_0
    · exact chk_4_3_1_1
    · exact chk_4_3_2_0
    · exact chk_4_3_2_1
  exact check32_sound hbase e f g h' i

private lemma divisor_digits {d : ℕ} (hd : d ∣ 80313433200) :
    ∃ (a : Fin 5) (b : Fin 4) (c : Fin 3) (d₀ : Fin 2)
      (e : Fin 2) (f : Fin 2) (g : Fin 2) (h' : Fin 2) (i : Fin 2),
      d = 2 ^ (a : ℕ) * 3 ^ (b : ℕ) * 5 ^ (c : ℕ) * 7 ^ (d₀ : ℕ) *
        11 ^ (e : ℕ) * 13 ^ (f : ℕ) * 17 ^ (g : ℕ) * 19 ^ (h' : ℕ) * 23 ^ (i : ℕ) := by
  have heq0 : (80313433200 : ℕ) = 2 ^ 4 * (3 ^ 3 * (5 ^ 2 * (7 ^ 1 *
      (11 ^ 1 * (13 ^ 1 * (17 ^ 1 * (19 ^ 1 * 23 ^ 1))))))) := by decide
  have h0 : d ∣ 2 ^ 4 * (3 ^ 3 * (5 ^ 2 * (7 ^ 1 *
      (11 ^ 1 * (13 ^ 1 * (17 ^ 1 * (19 ^ 1 * 23 ^ 1))))))) := heq0 ▸ hd
  obtain ⟨z0, tail1, hz0, h1, rfl⟩ := Nat.dvd_mul.mp h0
  obtain ⟨z1, tail2, hz1, h2, rfl⟩ := Nat.dvd_mul.mp h1
  obtain ⟨z2, tail3, hz2, h3, rfl⟩ := Nat.dvd_mul.mp h2
  obtain ⟨z3, tail4, hz3, h4, rfl⟩ := Nat.dvd_mul.mp h3
  obtain ⟨z4, tail5, hz4, h5, rfl⟩ := Nat.dvd_mul.mp h4
  obtain ⟨z5, tail6, hz5, h6, rfl⟩ := Nat.dvd_mul.mp h5
  obtain ⟨z6, tail7, hz6, h7, rfl⟩ := Nat.dvd_mul.mp h6
  obtain ⟨z7, z8, hz7, h8, rfl⟩ := Nat.dvd_mul.mp h7
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hz0
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hz1
  obtain ⟨c, hc, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hz2
  obtain ⟨d₀, hd₀, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hz3
  obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hz4
  obtain ⟨f, hf, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp hz5
  obtain ⟨g, hg, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp hz6
  obtain ⟨h', hh', rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 19)).mp hz7
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 23)).mp h8
  exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d₀, by omega⟩,
    ⟨e, by omega⟩, ⟨f, by omega⟩, ⟨g, by omega⟩, ⟨h', by omega⟩, ⟨i, by omega⟩,
    by simp only [mul_assoc]⟩

private lemma checkOne_of_dvd {d : ℕ} (hd : d ∣ 80313433200) : checkOne d = true := by
  obtain ⟨a, b, c, d₀, e, f, g, h', i, heq⟩ := divisor_digits hd
  rw [heq]
  exact checkOne_all_divisors a b c d₀ e f g h' i

private theorem solve_H1 : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H1 := by
  intro n k _hn hk14 hk29 _hL hcomp T hT _hpow
  have hn1 : 1 < n := by
    have h0 := (hcomp ⟨0, by omega⟩).1
    simpa using h0
  by_cases h1 : n ≤ 1009
  · exact checkChain_sound hk14 hk29 hcomp T hT h1 1 chain_0 chain_0_ok hn1
  by_cases h2 : n ≤ 2089
  · exact checkChain_sound hk14 hk29 hcomp T hT h2 1009 chain_1 chain_1_ok (by omega)
  by_cases h3 : n ≤ 3271
  · exact checkChain_sound hk14 hk29 hcomp T hT h3 2089 chain_2 chain_2_ok (by omega)
  by_cases h4 : n ≤ 4409
  · exact checkChain_sound hk14 hk29 hcomp T hT h4 3271 chain_3 chain_3_ok (by omega)
  by_contra hlt
  rw [not_le] at hlt
  have hn0 : ∀ i : Fin k, n + (i : ℕ) ≠ 0 := fun i => by have := (hcomp i).1; omega
  obtain ⟨m, hmT, hsmall⟩ := exists_member_small_powers hn0 T hlt
  set d : ℕ := n + (m : ℕ) with hd_def
  have hd_dvd_lcm : d ∣ (Finset.Ico 1 29).lcm id :=
    dvd_lcm_of_small_powers (hn0 m) (fun p hp => (hsmall p hp).trans_le hk29)
  have hlcm : (Finset.Ico 1 29).lcm id = 80313433200 := by decide
  rw [hlcm] at hd_dvd_lcm
  have hd_le : d ≤ 80313433200 := Nat.le_of_dvd (by decide) hd_dvd_lcm
  have hd_gt : 4409 < d := by omega
  have hchk : checkOne d = true := checkOne_of_dvd hd_dvd_lcm
  have hwin : checkWindow (d - 28) 57 = true := checkWindow_of_checkOne hchk hd_gt
  have hlo_le_hi : d - 28 ≤ d + 28 := by omega
  have hlen_eq : (57 : ℕ) = (d + 28) + 1 - (d - 28) := by omega
  rw [hlen_eq] at hwin
  have hhall := hall_of_checkWindow hlo_le_hi (by omega) hk29 hwin hn0 T hT
    (fun i _ => ⟨by have := m.isLt; omega, by have := i.isLt; omega⟩)
  omega

end OMA.Proof_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H1 :=
  OMA.Proof_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H1.solve_H1
