import OMAReductions.R_SierpinskiNumber_prime_sierpinski_problem_R1_H1_R1_H2_R1

namespace ModCertificates

private def modularPower (m a : ℕ) : ℕ → ℕ :=
  Nat.binaryRec 1 (fun b _ x => (x * x * (if b then a else 1)) % m)

private def squareChain (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => squareChain m t ((x * x) % m)

private theorem cast_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod d) = x := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hd]

private theorem cast_modularPower {d m : ℕ} (hd : d ∣ m) (a k : ℕ) :
    ((modularPower m a k : ℕ) : ZMod d) = (a : ZMod d) ^ k := by
  induction k using Nat.binaryRec with
  | zero => simp [modularPower]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [modularPower]
    · rw [modularPower, Nat.binaryRec_eq b n (Or.inr (by
        intro hn
        cases b <;> simp_all)), cast_mod hd]
      push_cast
      unfold modularPower at ih
      rw [ih]
      cases b <;> simp [Nat.bit, two_mul, pow_add, mul_assoc]

private theorem cast_squareChain {d m : ℕ} (hd : d ∣ m) (t x : ℕ) :
    ((squareChain m t x : ℕ) : ZMod d) = (x : ZMod d) ^ (2 ^ t) := by
  induction t generalizing x with
  | zero => simp [squareChain]
  | succ t ih =>
    rw [squareChain, ih, cast_mod hd, Nat.cast_mul, ← pow_two, ← pow_mul,
      pow_succ']

private theorem prime_of_certificate (k t a : ℕ) (hk : 0 < k) (hsize : k < 2 ^ (t + 1))
    (hc : let m := k * 2 ^ (t + 1) + 1
          squareChain m t (modularPower m a k) + 1 = m) :
    (k * 2 ^ (t + 1) + 1).Prime := by
  let m := k * 2 ^ (t + 1) + 1
  change m.Prime
  change squareChain m t (modularPower m a k) + 1 = m at hc
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : 1 < m := by
    dsimp [m]
    have hpos : 0 < k * 2 ^ (t + 1) := by positivity
    omega
  by_contra hn
  let d := m.minFac
  have hd : d.Prime := Nat.minFac_prime hm'.ne'
  have hdm : d ∣ m := Nat.minFac_dvd m
  have hmOdd : m % 2 = 1 := by
    dsimp [m]
    rw [pow_succ, ← Nat.mul_assoc]
    omega
  have hd2 : 2 < d := by
    refine lt_of_le_of_ne hd.two_le ?_
    intro h
    have h2m : 2 ∣ m := h ▸ hdm
    simp [Nat.dvd_iff_mod_eq_zero, hmOdd] at h2m
  let : Fact d.Prime := ⟨hd⟩
  let : Fact (2 < d) := ⟨hd2⟩
  let x : ZMod d := (a : ZMod d) ^ k
  have hneg : x ^ (2 ^ t) = -1 := by
    have h := congrArg (fun j : ℕ => (j : ZMod d)) hc
    push_cast at h
    rw [cast_squareChain hdm, cast_modularPower hdm,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hx : x ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hx0 : x ≠ 0 := by
    rintro h
    simp [h] at hx
  have ho : orderOf x = 2 ^ (t + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hx
    intro p hp hpd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd)
    subst p
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), hneg]
    exact ZMod.neg_one_ne_one
  have hle : 2 ^ (t + 1) ≤ d - 1 :=
    Nat.le_of_dvd (by omega) (ho ▸ ZMod.orderOf_dvd_card_sub_one hx0)
  have hs := Nat.minFac_sq_le_self hm hn
  change d ^ 2 ≤ m at hs
  have hstrict : m < d ^ 2 := by
    have hb : (2 ^ (t + 1) : ℕ) + 1 ≤ d := by omega
    have hsquare := Nat.mul_le_mul hb hb
    have hkbound : k * 2 ^ (t + 1) ≤ 2 ^ (t + 1) * 2 ^ (t + 1) :=
      Nat.mul_le_mul_right _ hsize.le
    dsimp [m]
    nlinarith
  omega

private def T : List ℕ := [
  48612492, 89291966, 93233013, 125272435, 130071655, 165193434, 169872748, 175973799,
  227271371, 241512508, 251712456, 253431989, 296291498, 300912184, 418091402, 422572667,
  424091506, 457372375, 480911476, 565432501, 574671259, 607371411, 615191290, 655391822,
  738491202, 762612156, 775213336, 822672904, 880072843, 890031285, 895211564, 900193470,
  905292518, 912913432, 983272911, 1013631953, 1040893550, 1042071371, 1066371579, 1096391426,
  1114391366, 1167311736, 1245613236, 1267432117, 1277111496, 1328871363, 1364291462, 1381431225,
  1434011324, 1436292082, 1456371531, 1486691718, 1492391666, 1548233725, 1568873627, 1585071651,
  1601591906, 1659312204, 1681091834, 1702671595, 1727411440, 1757591482, 1829571843, 1851772279,
  1860234089, 1902831857, 1910712176, 1920133768, 1954432873, 2017092726, 2019471463, 2022193110,
  2043012492, 2046231909, 2059133641, 2087292426, 2091791398, 2093713540, 2124192302, 2138592246,
  2139012192, 2154171271, 2160232073, 2185213668, 2207712968, 2212514064, 2260992386, 2282331597,
  2292493446, 2317992102, 2342112992, 2355772351, 2388011992, 2394311716, 2395431949, 2423573507,
  2431371231, 2476091438, 2484012368, 2490792842, 2491072023, 2529831913, 2537331293, 2581733161,
  2584433857, 2586912180, 2602071223, 2603633621, 2615931229, 2633871419, 2660034089, 2675113748,
  2702411600
]

private def expW (k : ℕ) : ℕ :=
  ((T.find? fun t => t / 10000 == k).map (· % 10000)).getD 0

private def certOk (k : ℕ) : Prop :=
  let t := expW k - 1
  let m := k * 2 ^ (t + 1) + 1
  0 < k ∧ 0 < expW k ∧ k < 2 ^ (t + 1) ∧
    squareChain m t (modularPower m 3 k) + 1 = m

private theorem primeCert (k : ℕ) (h : certOk k) : (k * 2 ^ expW k + 1).Prime := by
  dsimp [certOk] at h
  obtain ⟨hk0, hn0, hsize, hc⟩ := h
  have hs : expW k - 1 + 1 = expW k := Nat.sub_add_cancel hn0
  have hp := prime_of_certificate k (expW k - 1) 3 hk0 hsize hc
  rwa [hs] at hp

end ModCertificates

open ModCertificates

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H1_R1_H2_R1.H1 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  refine ⟨expW k, ?_, ?_⟩
  · repeat' rcases hk with rfl | hk
    all_goals decide
  · repeat' rcases hk with rfl | hk
    all_goals exact primeCert _ (by dsimp [certOk]; decide +kernel)
