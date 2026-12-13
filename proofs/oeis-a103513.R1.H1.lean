import OMAReductions.R_oeis_a103513_R1

namespace OMA.P_oeis_a103513_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]
private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11]

private def isPrimeSmall (v : ℕ) : Bool :=
  decide (2 ≤ v) && tinyPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma mem_tiny_prime {p : ℕ} (hp : p ∈ tinyPrimes) : p.Prime := by
  simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrimeSmall_of_prime {d : ℕ} (hd : d.Prime) : isPrimeSmall d = true := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hd.two_le, fun p hp => ?_⟩
  by_cases hmod : d % p = 0
  · left
    rcases hd.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · have := (mem_tiny_prime hp).two_le; omega
    · exact hself
  · right; exact hmod

private def checkSmallPrimes : Bool :=
  (List.range 150).all fun d => !isPrimeSmall d || smallPrimes.contains d

set_option maxRecDepth 4000 in
private lemma checkSmallPrimes_eq : checkSmallPrimes = true := by rfl

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 149) : d ∈ smallPrimes := by
  have hchk := checkSmallPrimes_eq
  unfold checkSmallPrimes at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hf | hmem
  · rw [isPrimeSmall_of_prime hd] at hf; exact absurd hf (by decide)
  · exact hmem

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma isPrimeB_sound {v : ℕ} (hv : v ≤ 22000) (h : isPrimeB v = true) : v.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 149 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def evalProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * evalProd rest

private def validFact : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    decide (p ≤ 22000) && isPrimeB p && decide (1 ≤ e) && validFact rest

private lemma prime_dvd_evalProd_mem {q : ℕ} (hq : q.Prime) :
    ∀ L : List (ℕ × ℕ), validFact L = true → q ∣ evalProd L → ∃ e, (q, e) ∈ L
  | [], _, hdvd => by
    simp only [evalProd] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    have := hq.two_le; omega
  | (p, e) :: rest, hval, hdvd => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    simp only [evalProd] at hdvd
    have hp : p.Prime := isPrimeB_sound hval.1.1.1 hval.1.1.2
    rcases hq.dvd_mul.mp hdvd with hdp | hdrest
    · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdp)
      exact ⟨e, by simp [hqp]⟩
    · obtain ⟨e', he'⟩ := prime_dvd_evalProd_mem hq rest hval.2 hdrest
      exact ⟨e', List.mem_cons_of_mem _ he'⟩

private def powModAux (m b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      powModAux m ((b * b) % m) fuel (e / 2) acc'

private def powMod (m b e : ℕ) : ℕ :=
  powModAux m (b % m) 40 e (1 % m)

private lemma powModAux_eq (m : ℕ) :
    ∀ fuel b e acc, e < 2 ^ fuel →
      ((powModAux m b fuel e acc : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e
  | 0, _, e, acc, hlt => by simp at hlt; simp [powModAux, hlt]
  | fuel + 1, b, e, acc, hlt => by
    unfold powModAux
    by_cases he : e = 0
    · simp [he]
    · rw [if_neg he]
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModAux_eq m fuel ((b * b) % m) (e / 2) _ hdiv_lt]
      have hmod : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
        rw [ZMod.natCast_mod, Nat.cast_mul]
      rw [hmod]
      have hsq : ((b : ZMod m) * (b : ZMod m)) ^ (e / 2) = (b : ZMod m) ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · rw [if_pos hodd, ZMod.natCast_mod, Nat.cast_mul]
        have heq : 1 + 2 * (e / 2) = e := by omega
        calc (acc : ZMod m) * (b : ZMod m) * (b : ZMod m) ^ (2 * (e / 2))
            = (acc : ZMod m) * ((b : ZMod m) ^ 1 * (b : ZMod m) ^ (2 * (e / 2))) := by ring
          _ = (acc : ZMod m) * (b : ZMod m) ^ (1 + 2 * (e / 2)) := by rw [pow_add]
          _ = (acc : ZMod m) * (b : ZMod m) ^ e := by rw [heq]
      · rw [if_neg hodd]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

private lemma powMod_eq {m b e : ℕ} (he : e < 2 ^ 40) :
    ((powMod m b e : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  unfold powMod
  rw [powModAux_eq m 40 (b % m) e (1 % m) he, ZMod.natCast_mod, ZMod.natCast_mod]
  simp

private lemma powMod_lt {m b e : ℕ} (hm : 0 < m) : powMod m b e < m := by
  have haux : ∀ fuel b e acc, acc < m → powModAux m b fuel e acc < m := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ hacc; exact hacc
    | succ fuel ih =>
      intro b e acc hacc
      unfold powModAux
      split_ifs with he hodd
      · exact hacc
      · exact ih _ _ _ (Nat.mod_lt _ hm)
      · exact ih _ _ _ hacc
  exact haux 40 _ _ _ (Nat.mod_lt _ hm)

private lemma prime_of_lucas_cert {v a : ℕ} {L : List (ℕ × ℕ)}
    (hv1 : 1 < v) (hlt : v - 1 < 2 ^ 40) (hval : validFact L = true)
    (heq : evalProd L = v - 1) (hpow1 : powMod v a (v - 1) = 1)
    (hqs : L.all (fun pe => decide (powMod v a ((v - 1) / pe.1) ≠ 1)) = true) :
    v.Prime := by
  refine lucas_primality v (a : ZMod v) ?_ ?_
  · rw [← powMod_eq hlt, hpow1]; simp
  · intro q hq hdvd
    rw [← heq] at hdvd
    obtain ⟨e, hmem⟩ := prime_dvd_evalProd_mem hq L hval hdvd
    rw [List.all_eq_true] at hqs
    have hne := decide_eq_true_eq.mp (hqs (q, e) hmem)
    have hdiv_lt : (v - 1) / q < 2 ^ 40 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    rw [← powMod_eq hdiv_lt]
    intro heq1
    haveI : NeZero v := ⟨by omega⟩
    haveI : Fact (1 < v) := ⟨hv1⟩
    have hval' := congrArg ZMod.val heq1
    rw [ZMod.val_natCast_of_lt (powMod_lt (by omega)), ZMod.val_one] at hval'
    exact hne hval'

private lemma nth_1 : Nat.nth Nat.Prime 1 = 3 := by
  rw [show (1 : ℕ) = Nat.count Nat.Prime 3 by decide, Nat.nth_count (by decide)]
private lemma nth_2 : Nat.nth Nat.Prime 2 = 5 := by
  rw [show (2 : ℕ) = Nat.count Nat.Prime 5 by decide, Nat.nth_count (by decide)]
private lemma nth_3 : Nat.nth Nat.Prime 3 = 7 := by
  rw [show (3 : ℕ) = Nat.count Nat.Prime 7 by decide, Nat.nth_count (by decide)]
private lemma nth_4 : Nat.nth Nat.Prime 4 = 11 := by
  rw [show (4 : ℕ) = Nat.count Nat.Prime 11 by decide, Nat.nth_count (by decide)]
private lemma nth_5 : Nat.nth Nat.Prime 5 = 13 := by
  rw [show (5 : ℕ) = Nat.count Nat.Prime 13 by decide, Nat.nth_count (by decide)]
private lemma nth_6 : Nat.nth Nat.Prime 6 = 17 := by
  rw [show (6 : ℕ) = Nat.count Nat.Prime 17 by decide, Nat.nth_count (by decide)]
private lemma nth_7 : Nat.nth Nat.Prime 7 = 19 := by
  rw [show (7 : ℕ) = Nat.count Nat.Prime 19 by decide, Nat.nth_count (by decide)]
private lemma nth_8 : Nat.nth Nat.Prime 8 = 23 := by
  rw [show (8 : ℕ) = Nat.count Nat.Prime 23 by decide, Nat.nth_count (by decide)]
private lemma nth_9 : Nat.nth Nat.Prime 9 = 29 := by
  rw [show (9 : ℕ) = Nat.count Nat.Prime 29 by decide, Nat.nth_count (by decide)]
private lemma nth_10 : Nat.nth Nat.Prime 10 = 31 := by
  rw [show (10 : ℕ) = Nat.count Nat.Prime 31 by decide, Nat.nth_count (by decide)]

end OMA.P_oeis_a103513_R1_H1

theorem OMA.solution : OMA.R_oeis_a103513_R1.H1 := by
  intro k h2 h11
  interval_cases k
  · refine ⟨0, ?_⟩
    rw [OMA.P_oeis_a103513_R1_H1.nth_1, show primorial 3 = 6 by decide]
    norm_num
  · refine ⟨1, ?_⟩
    rw [OMA.P_oeis_a103513_R1_H1.nth_2, show primorial 5 = 30 by decide]
    norm_num
  · refine ⟨3, ?_⟩
    rw [OMA.P_oeis_a103513_R1_H1.nth_3, show primorial 7 = 210 by decide]
    norm_num
  · refine ⟨1, ?_⟩
    rw [OMA.P_oeis_a103513_R1_H1.nth_4, show primorial 11 = 2310 by decide]
    norm_num
  · refine ⟨6, ?_⟩
    rw [OMA.P_oeis_a103513_R1_H1.nth_5, show primorial 13 = 30030 by decide]
    norm_num
  · refine ⟨12, ?_⟩
    rw [OMA.P_oeis_a103513_R1_H1.nth_6, show primorial 17 = 510510 by decide]
    rw [show 510510 / 2 - 2 ^ 12 = 251159 by rfl]
    exact OMA.P_oeis_a103513_R1_H1.prime_of_lucas_cert (a := 19) (L := [(2, 1), (17, 1), (83, 1), (89, 1)]) (by omega) (by omega) rfl rfl rfl rfl
  · refine ⟨17, ?_⟩
    rw [OMA.P_oeis_a103513_R1_H1.nth_7, show primorial 19 = 9699690 by decide]
    rw [show 9699690 / 2 - 2 ^ 17 = 4718773 by rfl]
    exact OMA.P_oeis_a103513_R1_H1.prime_of_lucas_cert (a := 6) (L := [(2, 2), (3, 2), (23, 1), (41, 1), (139, 1)]) (by omega) (by omega) rfl rfl rfl rfl
  · refine ⟨16, ?_⟩
    rw [OMA.P_oeis_a103513_R1_H1.nth_8, show primorial 23 = 223092870 by decide]
    rw [show 223092870 / 2 - 2 ^ 16 = 111480899 by rfl]
    exact OMA.P_oeis_a103513_R1_H1.prime_of_lucas_cert (a := 2) (L := [(2, 1), (31, 1), (47, 1), (67, 1), (571, 1)]) (by omega) (by omega) rfl rfl rfl rfl
  · refine ⟨9, ?_⟩
    rw [OMA.P_oeis_a103513_R1_H1.nth_9, show primorial 29 = 6469693230 by decide]
    rw [show 6469693230 / 2 - 2 ^ 9 = 3234846103 by rfl]
    exact OMA.P_oeis_a103513_R1_H1.prime_of_lucas_cert (a := 5) (L := [(2, 1), (3, 1), (19, 1), (3109, 1), (9127, 1)]) (by omega) (by omega) rfl rfl rfl rfl
  · refine ⟨16, ?_⟩
    rw [OMA.P_oeis_a103513_R1_H1.nth_10, show primorial 31 = 200560490130 by decide]
    rw [show 200560490130 / 2 - 2 ^ 16 = 100280179529 by rfl]
    exact OMA.P_oeis_a103513_R1_H1.prime_of_lucas_cert (a := 3) (L := [(2, 3), (103, 1), (5701, 1), (21347, 1)]) (by omega) (by omega) rfl rfl rfl rfl
