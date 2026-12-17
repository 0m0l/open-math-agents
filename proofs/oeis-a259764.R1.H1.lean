import OMAReductions.R_oeis_a259764_R1

/-!
# Proof of OEIS A259764 reduction step H1 (1 <= n <= 16)

Provides explicit prime witnesses `p` for `1 <= n <= 16` such that
`Nat.nth Nat.Prime (p * n - 1) - 1` is a square. Exact prime counts up to `876097`
are certified via `6k ± 1` trial division up to `937` and coprimality with
`M937 = ∏_{p ≤ 937} p` up to `885480 < 941²`.
-/

namespace OMA.P_oeis_a259764_R1

open OMA.S_oeis_a259764 OMA.R_oeis_a259764_R1

private def checkDiv6 (n d : ℕ) : Bool :=
  if d * d > n then true
  else if n % d == 0 || n % (d + 2) == 0 then false
  else checkDiv6 n (d + 6)
termination_by n + 6 - d
decreasing_by
  have _hle : d * d ≤ n := Nat.le_of_not_lt ‹_›
  have hdn : d ≤ n := by nlinarith
  omega

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else checkDiv6 n 5

private lemma checkDiv6_spec (n : ℕ) (hn2 : 2 ≤ n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∀ m d : ℕ, m = n + 6 - d → 5 ≤ d → d % 6 = 5 → (∀ k : ℕ, 2 ≤ k → k < d → ¬ k ∣ n) →
      (checkDiv6 n d = true ↔ n.Prime) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d hm hd5 hdmod hprev
    rw [checkDiv6]
    split_ifs with hgt hdvd
    · have hp : n.Prime := by
        by_contra hnp
        have hmin_sq := Nat.minFac_sq_le_self (by omega) hnp
        have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
        have hmin_lt : n.minFac < d := by nlinarith
        exact hprev n.minFac hmin_ge hmin_lt (Nat.minFac_dvd n)
      simp [hp]
    · have hle : d * d ≤ n := Nat.le_of_not_lt hgt
      have hnp : ¬ n.Prime := by
        intro hp
        rcases Bool.or_eq_true_iff.mp hdvd with h | h
        · have hd1 : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
          rcases hp.eq_one_or_self_of_dvd d hd1 with rfl | rfl <;> nlinarith
        · have hd2 : (d + 2) ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
          rcases hp.eq_one_or_self_of_dvd (d + 2) hd2 with h1 | h2e <;> nlinarith
      simp [hnp]
    · have hle : d * d ≤ n := Nat.le_of_not_lt hgt
      have hdn : d ≤ n := by nlinarith
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdvd
      refine ih (n + 6 - (d + 6)) (by omega) (d + 6) rfl (by omega) (by omega) ?_
      intro k hk2 hklt
      rcases Nat.lt_or_ge k d with hlt | hge
      · exact hprev k hk2 hlt
      · have hcase : k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3 ∨ k = d + 4 ∨ k = d + 5 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun h => hdvd.1 (Nat.mod_eq_zero_of_dvd h)
        · exact fun h => h2 (dvd_trans ⟨(d + 1) / 2, by omega⟩ h)
        · exact fun h => hdvd.2 (Nat.mod_eq_zero_of_dvd h)
        · exact fun h => h2 (dvd_trans ⟨(d + 3) / 2, by omega⟩ h)
        · exact fun h => h3 (dvd_trans ⟨(d + 4) / 3, by omega⟩ h)
        · exact fun h => h2 (dvd_trans ⟨(d + 5) / 2, by omega⟩ h)

private lemma isPrimeSmall_iff (n : ℕ) : isPrimeSmall n = true ↔ n.Prime := by
  unfold isPrimeSmall
  split_ifs with h0 h23 hmod
  · exact ⟨by simp, fun hp => by have := hp.two_le; omega⟩
  · rcases Bool.or_eq_true_iff.mp h23 with h | h
    · rw [beq_iff_eq.mp h]; simp [Nat.prime_two]
    · rw [beq_iff_eq.mp h]; simp [Nat.prime_three]
  · constructor
    · intro h; simp at h
    · intro hp
      have hn2 : 2 ≤ n := Nat.le_of_not_lt h0
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23
      rcases Bool.or_eq_true_iff.mp hmod with h | h
      · have hd2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
        rcases hp.eq_one_or_self_of_dvd 2 hd2 with h1 | rfl <;> omega
      · have hd3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
        rcases hp.eq_one_or_self_of_dvd 3 hd3 with h1 | rfl <;> omega
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23 hmod
    refine checkDiv6_spec n (by omega) (fun h => hmod.1 (Nat.mod_eq_zero_of_dvd h))
      (fun h => hmod.2 (Nat.mod_eq_zero_of_dvd h)) (n + 6 - 5) 5 rfl (by omega) (by omega) ?_
    intro k hk2 hk5
    have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl
    · exact fun h => hmod.1 (Nat.mod_eq_zero_of_dvd h)
    · exact fun h => hmod.2 (Nat.mod_eq_zero_of_dvd h)
    · exact fun h => hmod.1 (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, rfl⟩ h))

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937]
private def M937 : ℕ := 25890884442042219279432954762045595391513999589381431175197715117579090646506630680220346321787293833544932316095133961880069733197701682668233607711222260592170914429605177059532503821465883967421816127678013543161765050959593479964664186387978134717336424439267287275857361517146057684262148172851673067236137229581653634286144708751721310402523362201103777823337278052051099581630136890
private def P23List : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private lemma M937_eq : M937 = smallPrimes.prod := by decide +kernel
private lemma P23_eq : (223092870 : ℕ) = P23List.prod := by decide +kernel
private lemma smallPrimes_primes : smallPrimes.all (fun p => isPrimeSmall p && decide (p ≤ 937)) = true := by decide +kernel
private lemma smallPrimes_complete : (List.range 938).all (fun k => !isPrimeSmall k || smallPrimes.contains k) = true := by decide +kernel
private lemma P23_primes : P23List.all (fun p => isPrimeSmall p && decide (p ≤ 937)) = true := by decide +kernel

private lemma coprime_prod_of_prime {m : ℕ} (hm : m.Prime) (hm_gt : 937 < m) (ps : List ℕ)
    (hps : ps.all (fun p => isPrimeSmall p && decide (p ≤ 937)) = true) : Nat.Coprime m ps.prod := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at hps
    rw [List.prod_cons]
    refine Nat.Coprime.mul_right ?_ (ih hps.2)
    have hpa := (Bool.and_eq_true _ _).mp hps.1
    have hp : p.Prime := (isPrimeSmall_iff p).mp hpa.1
    have hle : p ≤ 937 := of_decide_eq_true hpa.2
    exact (hm.coprime_iff_not_dvd).mpr fun hd => by have := Nat.le_of_dvd hp.pos hd; omega

private def isPrime900k (m : ℕ) : Bool :=
  if m ≤ 937 then isPrimeSmall m
  else if m ≤ 885480 then
    (Nat.gcd m 223092870 == 1) && (Nat.gcd m M937 == 1)
  else false

private lemma not_prime_938_940 : ¬ (938 : ℕ).Prime ∧ ¬ (939 : ℕ).Prime ∧ ¬ (940 : ℕ).Prime := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← isPrimeSmall_iff]; decide
  · rw [← isPrimeSmall_iff]; decide
  · rw [← isPrimeSmall_iff]; decide

private lemma isPrime900k_iff (m : ℕ) (hm : m ≤ 885480) : isPrime900k m = true ↔ m.Prime := by
  unfold isPrime900k
  by_cases hm937 : m ≤ 937
  · simp only [hm937, ↓reduceIte, isPrimeSmall_iff]
  · simp only [hm937, ↓reduceIte, hm, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨_, hgcd⟩
      by_contra hnp
      have hm2 : 2 ≤ m := by omega
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      let q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hq_le_940 : q ≤ 940 := by nlinarith
      have hq937 : q ≤ 937 := by
        by_contra hqgt
        have : q = 938 ∨ q = 939 ∨ q = 940 := by omega
        rcases this with hq1 | hq2 | hq3
        · exact not_prime_938_940.1 (hq1 ▸ hq)
        · exact not_prime_938_940.2.1 (hq2 ▸ hq)
        · exact not_prime_938_940.2.2 (hq3 ▸ hq)
      have hmem : q ∈ smallPrimes := by
        have hall := List.all_eq_true.mp smallPrimes_complete q (List.mem_range.mpr (by omega))
        rcases Bool.or_eq_true_iff.mp hall with h1 | h2
        · have : isPrimeSmall q = false := by simpa using h1
          exact absurd ((isPrimeSmall_iff q).mpr hq) (by simp [this])
        · exact List.contains_iff_mem.mp h2
      have hqdvdM : q ∣ M937 := M937_eq ▸ List.dvd_prod hmem
      have hqdvdG : q ∣ Nat.gcd m M937 := Nat.dvd_gcd (Nat.minFac_dvd m) hqdvdM
      rw [hgcd] at hqdvdG
      exact hq.ne_one (Nat.dvd_one.mp hqdvdG)
    · intro hp
      have hc1 : Nat.gcd m 223092870 = 1 := by
        rw [P23_eq]
        exact coprime_prod_of_prime hp (by omega) P23List P23_primes
      have hc2 : Nat.gcd m M937 = 1 := by
        rw [M937_eq]
        exact coprime_prod_of_prime hp (by omega) smallPrimes smallPrimes_primes
      exact ⟨hc1, hc2⟩

private def scanCount : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | cur, len + 1, acc => scanCount (cur + 1) len (if isPrime900k cur then acc + 1 else acc)

open Classical in
private lemma scanCount_spec (cur len acc : ℕ) (hle : cur + len ≤ 885481)
    (hacc : Nat.count Nat.Prime cur = acc) :
    Nat.count Nat.Prime (cur + len) = scanCount cur len acc := by
  induction len generalizing cur acc with
  | zero => simp [scanCount, hacc]
  | succ len ih =>
    rw [scanCount]
    have hcount_succ : Nat.count Nat.Prime (cur + 1) =
        if isPrime900k cur then Nat.count Nat.Prime cur + 1 else Nat.count Nat.Prime cur := by
      rw [Nat.count_succ]
      by_cases ht : isPrime900k cur = true
      · simp [ht, (isPrime900k_iff cur (by omega)).mp ht]
      · have hnt : ¬ Nat.Prime cur := fun h => ht ((isPrime900k_iff cur (by omega)).mpr h)
        simp [ht, hnt]
    have hnext : Nat.count Nat.Prime (cur + 1) = if isPrime900k cur then acc + 1 else acc := by
      rw [hcount_succ, hacc]
    rw [show cur + (len + 1) = (cur + 1) + len by omega]
    exact ih (cur + 1) (if isPrime900k cur then acc + 1 else acc) (by omega) hnext

private lemma scan_0 : scanCount 0 5 0 = 2 := by decide +kernel
private lemma scan_1 : scanCount 5 32 2 = 11 := by decide +kernel
private lemma scan_2 : scanCount 37 64 11 = 25 := by decide +kernel
private lemma scan_3 : scanCount 101 96 25 = 44 := by decide +kernel
private lemma scan_4 : scanCount 197 60 44 = 54 := by decide +kernel
private lemma scan_5 : scanCount 257 420 54 = 122 := by decide +kernel
private lemma scan_6 : scanCount 677 11424 122 = 1447 := by decide +kernel
private lemma scan_7 : scanCount 12101 2300 1447 = 1686 := by decide +kernel
private lemma scan_8 : scanCount 14401 20000 1686 = 3675 := by decide +kernel
private lemma scan_9 : scanCount 34401 20000 3675 = 5532 := by decide +kernel
private lemma scan_10 : scanCount 54401 8100 5532 = 6275 := by decide +kernel
private lemma scan_11 : scanCount 62501 5100 6275 = 6735 := by decide +kernel
private lemma scan_12 : scanCount 67601 20000 6735 = 8505 := by decide +kernel
private lemma scan_13 : scanCount 87601 20000 8505 = 10239 := by decide +kernel
private lemma scan_14 : scanCount 107601 20000 10239 = 11948 := by decide +kernel
private lemma scan_15 : scanCount 127601 20000 11948 = 13642 := by decide +kernel
private lemma scan_16 : scanCount 147601 20000 13642 = 15307 := by decide +kernel
private lemma scan_17 : scanCount 167601 20000 15307 = 16971 := by decide +kernel
private lemma scan_18 : scanCount 187601 20000 16971 = 18603 := by decide +kernel
private lemma scan_19 : scanCount 207601 20000 18603 = 20233 := by decide +kernel
private lemma scan_20 : scanCount 227601 20000 20233 = 21839 := by decide +kernel
private lemma scan_21 : scanCount 247601 20000 21839 = 23448 := by decide +kernel
private lemma scan_22 : scanCount 267601 20000 23448 = 25037 := by decide +kernel
private lemma scan_23 : scanCount 287601 20000 25037 = 26619 := by decide +kernel
private lemma scan_24 : scanCount 307601 20000 26619 = 28217 := by decide +kernel
private lemma scan_25 : scanCount 327601 13456 28217 = 29269 := by decide +kernel
private lemma scan_26 : scanCount 341057 20000 29269 = 30829 := by decide +kernel
private lemma scan_27 : scanCount 361057 20000 30829 = 32377 := by decide +kernel
private lemma scan_28 : scanCount 381057 20000 32377 = 33934 := by decide +kernel
private lemma scan_29 : scanCount 401057 20000 33934 = 35470 := by decide +kernel
private lemma scan_30 : scanCount 421057 20000 35470 = 37025 := by decide +kernel
private lemma scan_31 : scanCount 441057 20000 37025 = 38540 := by decide +kernel
private lemma scan_32 : scanCount 461057 20000 38540 = 40088 := by decide +kernel
private lemma scan_33 : scanCount 481057 20000 40088 = 41624 := by decide +kernel
private lemma scan_34 : scanCount 501057 20000 41624 = 43141 := by decide +kernel
private lemma scan_35 : scanCount 521057 20000 43141 = 44649 := by decide +kernel
private lemma scan_36 : scanCount 541057 20000 44649 = 46161 := by decide +kernel
private lemma scan_37 : scanCount 561057 20000 46161 = 47664 := by decide +kernel
private lemma scan_38 : scanCount 581057 20000 47664 = 49179 := by decide +kernel
private lemma scan_39 : scanCount 601057 20000 49179 = 50695 := by decide +kernel
private lemma scan_40 : scanCount 621057 20000 50695 = 52152 := by decide +kernel
private lemma scan_41 : scanCount 641057 20000 52152 = 53651 := by decide +kernel
private lemma scan_42 : scanCount 661057 20000 53651 = 55144 := by decide +kernel
private lemma scan_43 : scanCount 681057 20000 55144 = 56623 := by decide +kernel
private lemma scan_44 : scanCount 701057 20000 56623 = 58112 := by decide +kernel
private lemma scan_45 : scanCount 721057 20000 58112 = 59604 := by decide +kernel
private lemma scan_46 : scanCount 741057 20000 59604 = 61059 := by decide +kernel
private lemma scan_47 : scanCount 761057 20000 61059 = 62543 := by decide +kernel
private lemma scan_48 : scanCount 781057 20000 62543 = 64041 := by decide +kernel
private lemma scan_49 : scanCount 801057 20000 64041 = 65495 := by decide +kernel
private lemma scan_50 : scanCount 821057 20000 65495 = 66964 := by decide +kernel
private lemma scan_51 : scanCount 841057 20000 66964 = 68426 := by decide +kernel
private lemma scan_52 : scanCount 861057 15040 68426 = 69537 := by decide +kernel

open Classical in
private lemma scan_grp_0 (hstart : Nat.count Nat.Prime 0 = 0) :
    Nat.count Nat.Prime 54401 = 5532 := by
  have h0 := scanCount_spec 0 5 0 (by omega) hstart
  rw [scan_0, show 0 + 5 = 5 from rfl] at h0
  have h1 := scanCount_spec 5 32 2 (by omega) h0
  rw [scan_1, show 5 + 32 = 37 from rfl] at h1
  have h2 := scanCount_spec 37 64 11 (by omega) h1
  rw [scan_2, show 37 + 64 = 101 from rfl] at h2
  have h3 := scanCount_spec 101 96 25 (by omega) h2
  rw [scan_3, show 101 + 96 = 197 from rfl] at h3
  have h4 := scanCount_spec 197 60 44 (by omega) h3
  rw [scan_4, show 197 + 60 = 257 from rfl] at h4
  have h5 := scanCount_spec 257 420 54 (by omega) h4
  rw [scan_5, show 257 + 420 = 677 from rfl] at h5
  have h6 := scanCount_spec 677 11424 122 (by omega) h5
  rw [scan_6, show 677 + 11424 = 12101 from rfl] at h6
  have h7 := scanCount_spec 12101 2300 1447 (by omega) h6
  rw [scan_7, show 12101 + 2300 = 14401 from rfl] at h7
  have h8 := scanCount_spec 14401 20000 1686 (by omega) h7
  rw [scan_8, show 14401 + 20000 = 34401 from rfl] at h8
  have h9 := scanCount_spec 34401 20000 3675 (by omega) h8
  rw [scan_9, show 34401 + 20000 = 54401 from rfl] at h9
  exact h9

open Classical in
private lemma scan_grp_1 (hstart : Nat.count Nat.Prime 54401 = 5532) :
    Nat.count Nat.Prime 227601 = 20233 := by
  have h10 := scanCount_spec 54401 8100 5532 (by omega) hstart
  rw [scan_10, show 54401 + 8100 = 62501 from rfl] at h10
  have h11 := scanCount_spec 62501 5100 6275 (by omega) h10
  rw [scan_11, show 62501 + 5100 = 67601 from rfl] at h11
  have h12 := scanCount_spec 67601 20000 6735 (by omega) h11
  rw [scan_12, show 67601 + 20000 = 87601 from rfl] at h12
  have h13 := scanCount_spec 87601 20000 8505 (by omega) h12
  rw [scan_13, show 87601 + 20000 = 107601 from rfl] at h13
  have h14 := scanCount_spec 107601 20000 10239 (by omega) h13
  rw [scan_14, show 107601 + 20000 = 127601 from rfl] at h14
  have h15 := scanCount_spec 127601 20000 11948 (by omega) h14
  rw [scan_15, show 127601 + 20000 = 147601 from rfl] at h15
  have h16 := scanCount_spec 147601 20000 13642 (by omega) h15
  rw [scan_16, show 147601 + 20000 = 167601 from rfl] at h16
  have h17 := scanCount_spec 167601 20000 15307 (by omega) h16
  rw [scan_17, show 167601 + 20000 = 187601 from rfl] at h17
  have h18 := scanCount_spec 187601 20000 16971 (by omega) h17
  rw [scan_18, show 187601 + 20000 = 207601 from rfl] at h18
  have h19 := scanCount_spec 207601 20000 18603 (by omega) h18
  rw [scan_19, show 207601 + 20000 = 227601 from rfl] at h19
  exact h19

open Classical in
private lemma scan_grp_2 (hstart : Nat.count Nat.Prime 227601 = 20233) :
    Nat.count Nat.Prime 421057 = 35470 := by
  have h20 := scanCount_spec 227601 20000 20233 (by omega) hstart
  rw [scan_20, show 227601 + 20000 = 247601 from rfl] at h20
  have h21 := scanCount_spec 247601 20000 21839 (by omega) h20
  rw [scan_21, show 247601 + 20000 = 267601 from rfl] at h21
  have h22 := scanCount_spec 267601 20000 23448 (by omega) h21
  rw [scan_22, show 267601 + 20000 = 287601 from rfl] at h22
  have h23 := scanCount_spec 287601 20000 25037 (by omega) h22
  rw [scan_23, show 287601 + 20000 = 307601 from rfl] at h23
  have h24 := scanCount_spec 307601 20000 26619 (by omega) h23
  rw [scan_24, show 307601 + 20000 = 327601 from rfl] at h24
  have h25 := scanCount_spec 327601 13456 28217 (by omega) h24
  rw [scan_25, show 327601 + 13456 = 341057 from rfl] at h25
  have h26 := scanCount_spec 341057 20000 29269 (by omega) h25
  rw [scan_26, show 341057 + 20000 = 361057 from rfl] at h26
  have h27 := scanCount_spec 361057 20000 30829 (by omega) h26
  rw [scan_27, show 361057 + 20000 = 381057 from rfl] at h27
  have h28 := scanCount_spec 381057 20000 32377 (by omega) h27
  rw [scan_28, show 381057 + 20000 = 401057 from rfl] at h28
  have h29 := scanCount_spec 401057 20000 33934 (by omega) h28
  rw [scan_29, show 401057 + 20000 = 421057 from rfl] at h29
  exact h29

open Classical in
private lemma scan_grp_3 (hstart : Nat.count Nat.Prime 421057 = 35470) :
    Nat.count Nat.Prime 621057 = 50695 := by
  have h30 := scanCount_spec 421057 20000 35470 (by omega) hstart
  rw [scan_30, show 421057 + 20000 = 441057 from rfl] at h30
  have h31 := scanCount_spec 441057 20000 37025 (by omega) h30
  rw [scan_31, show 441057 + 20000 = 461057 from rfl] at h31
  have h32 := scanCount_spec 461057 20000 38540 (by omega) h31
  rw [scan_32, show 461057 + 20000 = 481057 from rfl] at h32
  have h33 := scanCount_spec 481057 20000 40088 (by omega) h32
  rw [scan_33, show 481057 + 20000 = 501057 from rfl] at h33
  have h34 := scanCount_spec 501057 20000 41624 (by omega) h33
  rw [scan_34, show 501057 + 20000 = 521057 from rfl] at h34
  have h35 := scanCount_spec 521057 20000 43141 (by omega) h34
  rw [scan_35, show 521057 + 20000 = 541057 from rfl] at h35
  have h36 := scanCount_spec 541057 20000 44649 (by omega) h35
  rw [scan_36, show 541057 + 20000 = 561057 from rfl] at h36
  have h37 := scanCount_spec 561057 20000 46161 (by omega) h36
  rw [scan_37, show 561057 + 20000 = 581057 from rfl] at h37
  have h38 := scanCount_spec 581057 20000 47664 (by omega) h37
  rw [scan_38, show 581057 + 20000 = 601057 from rfl] at h38
  have h39 := scanCount_spec 601057 20000 49179 (by omega) h38
  rw [scan_39, show 601057 + 20000 = 621057 from rfl] at h39
  exact h39

open Classical in
private lemma scan_grp_4 (hstart : Nat.count Nat.Prime 621057 = 50695) :
    Nat.count Nat.Prime 821057 = 65495 := by
  have h40 := scanCount_spec 621057 20000 50695 (by omega) hstart
  rw [scan_40, show 621057 + 20000 = 641057 from rfl] at h40
  have h41 := scanCount_spec 641057 20000 52152 (by omega) h40
  rw [scan_41, show 641057 + 20000 = 661057 from rfl] at h41
  have h42 := scanCount_spec 661057 20000 53651 (by omega) h41
  rw [scan_42, show 661057 + 20000 = 681057 from rfl] at h42
  have h43 := scanCount_spec 681057 20000 55144 (by omega) h42
  rw [scan_43, show 681057 + 20000 = 701057 from rfl] at h43
  have h44 := scanCount_spec 701057 20000 56623 (by omega) h43
  rw [scan_44, show 701057 + 20000 = 721057 from rfl] at h44
  have h45 := scanCount_spec 721057 20000 58112 (by omega) h44
  rw [scan_45, show 721057 + 20000 = 741057 from rfl] at h45
  have h46 := scanCount_spec 741057 20000 59604 (by omega) h45
  rw [scan_46, show 741057 + 20000 = 761057 from rfl] at h46
  have h47 := scanCount_spec 761057 20000 61059 (by omega) h46
  rw [scan_47, show 761057 + 20000 = 781057 from rfl] at h47
  have h48 := scanCount_spec 781057 20000 62543 (by omega) h47
  rw [scan_48, show 781057 + 20000 = 801057 from rfl] at h48
  have h49 := scanCount_spec 801057 20000 64041 (by omega) h48
  rw [scan_49, show 801057 + 20000 = 821057 from rfl] at h49
  exact h49

open Classical in
private lemma scan_grp_5 (hstart : Nat.count Nat.Prime 821057 = 65495) :
    Nat.count Nat.Prime 876097 = 69537 := by
  have h50 := scanCount_spec 821057 20000 65495 (by omega) hstart
  rw [scan_50, show 821057 + 20000 = 841057 from rfl] at h50
  have h51 := scanCount_spec 841057 20000 66964 (by omega) h50
  rw [scan_51, show 841057 + 20000 = 861057 from rfl] at h51
  have h52 := scanCount_spec 861057 15040 68426 (by omega) h51
  rw [scan_52, show 861057 + 15040 = 876097 from rfl] at h52
  exact h52

open Classical in
private lemma nth_ckpt_5 (hstart : Nat.count Nat.Prime 0 = 0) :
    Nat.nth Nat.Prime 2 = 5 := by
  have h0 := scanCount_spec 0 5 0 (by omega) hstart
  rw [scan_0, show 0 + 5 = 5 from rfl] at h0
  have hqp : Nat.Prime 5 := (isPrime900k_iff 5 (by omega)).mp (by decide +kernel)
  rw [← h0, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_37 (hstart : Nat.count Nat.Prime 0 = 0) :
    Nat.nth Nat.Prime 11 = 37 := by
  have h0 := scanCount_spec 0 5 0 (by omega) hstart
  rw [scan_0, show 0 + 5 = 5 from rfl] at h0
  have h1 := scanCount_spec 5 32 2 (by omega) h0
  rw [scan_1, show 5 + 32 = 37 from rfl] at h1
  have hqp : Nat.Prime 37 := (isPrime900k_iff 37 (by omega)).mp (by decide +kernel)
  rw [← h1, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_101 (hstart : Nat.count Nat.Prime 0 = 0) :
    Nat.nth Nat.Prime 25 = 101 := by
  have h0 := scanCount_spec 0 5 0 (by omega) hstart
  rw [scan_0, show 0 + 5 = 5 from rfl] at h0
  have h1 := scanCount_spec 5 32 2 (by omega) h0
  rw [scan_1, show 5 + 32 = 37 from rfl] at h1
  have h2 := scanCount_spec 37 64 11 (by omega) h1
  rw [scan_2, show 37 + 64 = 101 from rfl] at h2
  have hqp : Nat.Prime 101 := (isPrime900k_iff 101 (by omega)).mp (by decide +kernel)
  rw [← h2, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_197 (hstart : Nat.count Nat.Prime 0 = 0) :
    Nat.nth Nat.Prime 44 = 197 := by
  have h0 := scanCount_spec 0 5 0 (by omega) hstart
  rw [scan_0, show 0 + 5 = 5 from rfl] at h0
  have h1 := scanCount_spec 5 32 2 (by omega) h0
  rw [scan_1, show 5 + 32 = 37 from rfl] at h1
  have h2 := scanCount_spec 37 64 11 (by omega) h1
  rw [scan_2, show 37 + 64 = 101 from rfl] at h2
  have h3 := scanCount_spec 101 96 25 (by omega) h2
  rw [scan_3, show 101 + 96 = 197 from rfl] at h3
  have hqp : Nat.Prime 197 := (isPrime900k_iff 197 (by omega)).mp (by decide +kernel)
  rw [← h3, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_257 (hstart : Nat.count Nat.Prime 0 = 0) :
    Nat.nth Nat.Prime 54 = 257 := by
  have h0 := scanCount_spec 0 5 0 (by omega) hstart
  rw [scan_0, show 0 + 5 = 5 from rfl] at h0
  have h1 := scanCount_spec 5 32 2 (by omega) h0
  rw [scan_1, show 5 + 32 = 37 from rfl] at h1
  have h2 := scanCount_spec 37 64 11 (by omega) h1
  rw [scan_2, show 37 + 64 = 101 from rfl] at h2
  have h3 := scanCount_spec 101 96 25 (by omega) h2
  rw [scan_3, show 101 + 96 = 197 from rfl] at h3
  have h4 := scanCount_spec 197 60 44 (by omega) h3
  rw [scan_4, show 197 + 60 = 257 from rfl] at h4
  have hqp : Nat.Prime 257 := (isPrime900k_iff 257 (by omega)).mp (by decide +kernel)
  rw [← h4, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_677 (hstart : Nat.count Nat.Prime 0 = 0) :
    Nat.nth Nat.Prime 122 = 677 := by
  have h0 := scanCount_spec 0 5 0 (by omega) hstart
  rw [scan_0, show 0 + 5 = 5 from rfl] at h0
  have h1 := scanCount_spec 5 32 2 (by omega) h0
  rw [scan_1, show 5 + 32 = 37 from rfl] at h1
  have h2 := scanCount_spec 37 64 11 (by omega) h1
  rw [scan_2, show 37 + 64 = 101 from rfl] at h2
  have h3 := scanCount_spec 101 96 25 (by omega) h2
  rw [scan_3, show 101 + 96 = 197 from rfl] at h3
  have h4 := scanCount_spec 197 60 44 (by omega) h3
  rw [scan_4, show 197 + 60 = 257 from rfl] at h4
  have h5 := scanCount_spec 257 420 54 (by omega) h4
  rw [scan_5, show 257 + 420 = 677 from rfl] at h5
  have hqp : Nat.Prime 677 := (isPrime900k_iff 677 (by omega)).mp (by decide +kernel)
  rw [← h5, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_12101 (hstart : Nat.count Nat.Prime 0 = 0) :
    Nat.nth Nat.Prime 1447 = 12101 := by
  have h0 := scanCount_spec 0 5 0 (by omega) hstart
  rw [scan_0, show 0 + 5 = 5 from rfl] at h0
  have h1 := scanCount_spec 5 32 2 (by omega) h0
  rw [scan_1, show 5 + 32 = 37 from rfl] at h1
  have h2 := scanCount_spec 37 64 11 (by omega) h1
  rw [scan_2, show 37 + 64 = 101 from rfl] at h2
  have h3 := scanCount_spec 101 96 25 (by omega) h2
  rw [scan_3, show 101 + 96 = 197 from rfl] at h3
  have h4 := scanCount_spec 197 60 44 (by omega) h3
  rw [scan_4, show 197 + 60 = 257 from rfl] at h4
  have h5 := scanCount_spec 257 420 54 (by omega) h4
  rw [scan_5, show 257 + 420 = 677 from rfl] at h5
  have h6 := scanCount_spec 677 11424 122 (by omega) h5
  rw [scan_6, show 677 + 11424 = 12101 from rfl] at h6
  have hqp : Nat.Prime 12101 := (isPrime900k_iff 12101 (by omega)).mp (by decide +kernel)
  rw [← h6, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_14401 (hstart : Nat.count Nat.Prime 0 = 0) :
    Nat.nth Nat.Prime 1686 = 14401 := by
  have h0 := scanCount_spec 0 5 0 (by omega) hstart
  rw [scan_0, show 0 + 5 = 5 from rfl] at h0
  have h1 := scanCount_spec 5 32 2 (by omega) h0
  rw [scan_1, show 5 + 32 = 37 from rfl] at h1
  have h2 := scanCount_spec 37 64 11 (by omega) h1
  rw [scan_2, show 37 + 64 = 101 from rfl] at h2
  have h3 := scanCount_spec 101 96 25 (by omega) h2
  rw [scan_3, show 101 + 96 = 197 from rfl] at h3
  have h4 := scanCount_spec 197 60 44 (by omega) h3
  rw [scan_4, show 197 + 60 = 257 from rfl] at h4
  have h5 := scanCount_spec 257 420 54 (by omega) h4
  rw [scan_5, show 257 + 420 = 677 from rfl] at h5
  have h6 := scanCount_spec 677 11424 122 (by omega) h5
  rw [scan_6, show 677 + 11424 = 12101 from rfl] at h6
  have h7 := scanCount_spec 12101 2300 1447 (by omega) h6
  rw [scan_7, show 12101 + 2300 = 14401 from rfl] at h7
  have hqp : Nat.Prime 14401 := (isPrime900k_iff 14401 (by omega)).mp (by decide +kernel)
  rw [← h7, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_62501 (hstart : Nat.count Nat.Prime 54401 = 5532) :
    Nat.nth Nat.Prime 6275 = 62501 := by
  have h10 := scanCount_spec 54401 8100 5532 (by omega) hstart
  rw [scan_10, show 54401 + 8100 = 62501 from rfl] at h10
  have hqp : Nat.Prime 62501 := (isPrime900k_iff 62501 (by omega)).mp (by decide +kernel)
  rw [← h10, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_67601 (hstart : Nat.count Nat.Prime 54401 = 5532) :
    Nat.nth Nat.Prime 6735 = 67601 := by
  have h10 := scanCount_spec 54401 8100 5532 (by omega) hstart
  rw [scan_10, show 54401 + 8100 = 62501 from rfl] at h10
  have h11 := scanCount_spec 62501 5100 6275 (by omega) h10
  rw [scan_11, show 62501 + 5100 = 67601 from rfl] at h11
  have hqp : Nat.Prime 67601 := (isPrime900k_iff 67601 (by omega)).mp (by decide +kernel)
  rw [← h11, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_341057 (hstart : Nat.count Nat.Prime 227601 = 20233) :
    Nat.nth Nat.Prime 29269 = 341057 := by
  have h20 := scanCount_spec 227601 20000 20233 (by omega) hstart
  rw [scan_20, show 227601 + 20000 = 247601 from rfl] at h20
  have h21 := scanCount_spec 247601 20000 21839 (by omega) h20
  rw [scan_21, show 247601 + 20000 = 267601 from rfl] at h21
  have h22 := scanCount_spec 267601 20000 23448 (by omega) h21
  rw [scan_22, show 267601 + 20000 = 287601 from rfl] at h22
  have h23 := scanCount_spec 287601 20000 25037 (by omega) h22
  rw [scan_23, show 287601 + 20000 = 307601 from rfl] at h23
  have h24 := scanCount_spec 307601 20000 26619 (by omega) h23
  rw [scan_24, show 307601 + 20000 = 327601 from rfl] at h24
  have h25 := scanCount_spec 327601 13456 28217 (by omega) h24
  rw [scan_25, show 327601 + 13456 = 341057 from rfl] at h25
  have hqp : Nat.Prime 341057 := (isPrime900k_iff 341057 (by omega)).mp (by decide +kernel)
  rw [← h25, Nat.nth_count hqp]

open Classical in
private lemma nth_ckpt_876097 (hstart : Nat.count Nat.Prime 821057 = 65495) :
    Nat.nth Nat.Prime 69537 = 876097 := by
  have h50 := scanCount_spec 821057 20000 65495 (by omega) hstart
  rw [scan_50, show 821057 + 20000 = 841057 from rfl] at h50
  have h51 := scanCount_spec 841057 20000 66964 (by omega) h50
  rw [scan_51, show 841057 + 20000 = 861057 from rfl] at h51
  have h52 := scanCount_spec 861057 15040 68426 (by omega) h51
  rw [scan_52, show 861057 + 15040 = 876097 from rfl] at h52
  have hqp : Nat.Prime 876097 := (isPrime900k_iff 876097 (by omega)).mp (by decide +kernel)
  rw [← h52, Nat.nth_count hqp]

open Classical in
private lemma nth_checkpoints :
    Nat.nth Nat.Prime 2 = 5 ∧ Nat.nth Nat.Prime 11 = 37 ∧ Nat.nth Nat.Prime 25 = 101 ∧ Nat.nth Nat.Prime 44 = 197 ∧ Nat.nth Nat.Prime 54 = 257 ∧ Nat.nth Nat.Prime 122 = 677 ∧ Nat.nth Nat.Prime 1447 = 12101 ∧ Nat.nth Nat.Prime 1686 = 14401 ∧ Nat.nth Nat.Prime 6275 = 62501 ∧ Nat.nth Nat.Prime 6735 = 67601 ∧ Nat.nth Nat.Prime 29269 = 341057 ∧ Nat.nth Nat.Prime 69537 = 876097 := by
  have hg0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
  have hg1 := scan_grp_0 hg0
  have hg2 := scan_grp_1 hg1
  have hg3 := scan_grp_2 hg2
  have hg4 := scan_grp_3 hg3
  have hg5 := scan_grp_4 hg4
  refine ⟨nth_ckpt_5 hg0, nth_ckpt_37 hg0, nth_ckpt_101 hg0, nth_ckpt_197 hg0, nth_ckpt_257 hg0, nth_ckpt_677 hg0, nth_ckpt_12101 hg0, nth_ckpt_14401 hg0, nth_ckpt_62501 hg1, nth_ckpt_67601 hg1, nth_ckpt_341057 hg2, nth_ckpt_876097 hg5⟩

end OMA.P_oeis_a259764_R1

open OMA.S_oeis_a259764 OMA.P_oeis_a259764_R1

theorem OMA.solution : OMA.R_oeis_a259764_R1.H1 := by
  intro n hn1 hn16
  have hchk := nth_checkpoints
  interval_cases n
  · refine ⟨3, (isPrimeSmall_iff 3).mp (by decide +kernel), ⟨2, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (3 * 1 - 1) = 5 := by
      rw [show 3 * 1 - 1 = 2 from rfl]
      exact hchk.1
    rw [hq]
  · refine ⟨13, (isPrimeSmall_iff 13).mp (by decide +kernel), ⟨10, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (13 * 2 - 1) = 101 := by
      rw [show 13 * 2 - 1 = 25 from rfl]
      exact hchk.2.2.1
    rw [hq]
  · refine ⟨41, (isPrimeSmall_iff 41).mp (by decide +kernel), ⟨26, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (41 * 3 - 1) = 677 := by
      rw [show 41 * 3 - 1 = 122 from rfl]
      exact hchk.2.2.2.2.2.1
    rw [hq]
  · refine ⟨3, (isPrimeSmall_iff 3).mp (by decide +kernel), ⟨6, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (3 * 4 - 1) = 37 := by
      rw [show 3 * 4 - 1 = 11 from rfl]
      exact hchk.2.1
    rw [hq]
  · refine ⟨11, (isPrimeSmall_iff 11).mp (by decide +kernel), ⟨16, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (11 * 5 - 1) = 257 := by
      rw [show 11 * 5 - 1 = 54 from rfl]
      exact hchk.2.2.2.2.1
    rw [hq]
  · refine ⟨2, (isPrimeSmall_iff 2).mp (by decide +kernel), ⟨6, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (2 * 6 - 1) = 37 := by
      rw [show 2 * 6 - 1 = 11 from rfl]
      exact hchk.2.1
    rw [hq]
  · refine ⟨241, (isPrimeSmall_iff 241).mp (by decide +kernel), ⟨120, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (241 * 7 - 1) = 14401 := by
      rw [show 241 * 7 - 1 = 1686 from rfl]
      exact hchk.2.2.2.2.2.2.2.1
    rw [hq]
  · refine ⟨181, (isPrimeSmall_iff 181).mp (by decide +kernel), ⟨110, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (181 * 8 - 1) = 12101 := by
      rw [show 181 * 8 - 1 = 1447 from rfl]
      exact hchk.2.2.2.2.2.2.1
    rw [hq]
  · refine ⟨5, (isPrimeSmall_iff 5).mp (by decide +kernel), ⟨14, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (5 * 9 - 1) = 197 := by
      rw [show 5 * 9 - 1 = 44 from rfl]
      exact hchk.2.2.2.1
    rw [hq]
  · refine ⟨2927, (isPrimeSmall_iff 2927).mp (by decide +kernel), ⟨584, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (2927 * 10 - 1) = 341057 := by
      rw [show 2927 * 10 - 1 = 29269 from rfl]
      exact hchk.2.2.2.2.2.2.2.2.2.2.1
    rw [hq]
  · refine ⟨5, (isPrimeSmall_iff 5).mp (by decide +kernel), ⟨16, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (5 * 11 - 1) = 257 := by
      rw [show 5 * 11 - 1 = 54 from rfl]
      exact hchk.2.2.2.2.1
    rw [hq]
  · refine ⟨523, (isPrimeSmall_iff 523).mp (by decide +kernel), ⟨250, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (523 * 12 - 1) = 62501 := by
      rw [show 523 * 12 - 1 = 6275 from rfl]
      exact hchk.2.2.2.2.2.2.2.2.1
    rw [hq]
  · refine ⟨2, (isPrimeSmall_iff 2).mp (by decide +kernel), ⟨10, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (2 * 13 - 1) = 101 := by
      rw [show 2 * 13 - 1 = 25 from rfl]
      exact hchk.2.2.1
    rw [hq]
  · refine ⟨4967, (isPrimeSmall_iff 4967).mp (by decide +kernel), ⟨936, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (4967 * 14 - 1) = 876097 := by
      rw [show 4967 * 14 - 1 = 69537 from rfl]
      exact hchk.2.2.2.2.2.2.2.2.2.2.2
    rw [hq]
  · refine ⟨3, (isPrimeSmall_iff 3).mp (by decide +kernel), ⟨14, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (3 * 15 - 1) = 197 := by
      rw [show 3 * 15 - 1 = 44 from rfl]
      exact hchk.2.2.2.1
    rw [hq]
  · refine ⟨421, (isPrimeSmall_iff 421).mp (by decide +kernel), ⟨260, ?_⟩⟩
    have hq : Nat.nth Nat.Prime (421 * 16 - 1) = 67601 := by
      rw [show 421 * 16 - 1 = 6735 from rfl]
      exact hchk.2.2.2.2.2.2.2.2.2.1
    rw [hq]
