import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2_H4_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

private theorem seed_dvd {p d : ℕ} (h : (2 : ZMod p) ^ d = -1) : p ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [Nat.cast_add, Nat.cast_pow, h]

private theorem prime_in_certificate {q : ℕ} (hq : q.Prime)
    (factors : List (ℕ × ℕ)) (hprime : ∀ r ∈ factors, r.1.Prime)
    (hd : q ∣ (factors.map fun r => r.1 ^ r.2).prod) :
    ∃ r ∈ factors, q = r.1 := by
  induction factors with
  | nil =>
      exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons r rs ih =>
      rw [List.map_cons, List.prod_cons] at hd
      rcases hq.dvd_mul.mp hd with h | h
      · exact ⟨r, by simp, (Nat.prime_dvd_prime_iff_eq hq (hprime r (by simp))).mp
          (hq.dvd_of_dvd_pow h)⟩
      · obtain ⟨s, hs, he⟩ := ih (fun t ht => hprime t (List.mem_cons_of_mem _ ht)) h
        exact ⟨s, List.mem_cons_of_mem _ hs, he⟩

private theorem certified_prime (p a : ℕ) (factors : List (ℕ × ℕ))
    (hfac : p - 1 = (factors.map fun r => r.1 ^ r.2).prod)
    (hprime : ∀ r ∈ factors, r.1.Prime)
    (hfull : (a : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ r ∈ factors, (a : ZMod p) ^ ((p - 1) / r.1) ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hd
  rw [hfac] at hd
  obtain ⟨r, hr, rfl⟩ := prime_in_certificate hq factors hprime hd
  exact hproper r hr


private theorem prime_cert1 : Nat.Prime 3094873 := by
  refine certified_prime 3094873 7 [(2, 3), (3, 1), (11, 1), (19, 1), (617, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert2 : Nat.Prime 222830857 := by
  refine certified_prime 222830857 5 [(2, 3), (3, 2), (3094873, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_cert1
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert3 : Nat.Prime 286314449 := by
  refine certified_prime 286314449 3 [(2, 4), (7, 4), (29, 1), (257, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert4 : Nat.Prime 13369851421 := by
  refine certified_prime 13369851421 7 [(2, 2), (3, 1), (5, 1), (222830857, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_cert2
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert5 : Nat.Prime 1443943953469 := by
  refine certified_prime 1443943953469 2 [(2, 2), (3, 3), (13369851421, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_cert4
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert6 : Nat.Prime 17599749180031 := by
  refine certified_prime 17599749180031 3 [(2, 1), (3, 2), (5, 1), (683, 1), (286314449, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_cert3
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert7 : Nat.Prime 11060896584475326863 := by
  refine certified_prime 11060896584475326863 5 [(2, 1), (7, 1), (13, 1), (42089, 1), (1443943953469, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_cert5
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert8 : Nat.Prime 4911038083507045127173 := by
  refine certified_prime 4911038083507045127173 2 [(2, 2), (3, 1), (37, 1), (11060896584475326863, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_cert7
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert9 : Nat.Prime 127686990171183173306497 := by
  refine certified_prime 127686990171183173306497 5 [(2, 7), (3, 3), (73, 1), (149, 1), (193, 1), (17599749180031, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_cert6
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert10 : Nat.Prime 255373980342366346612993 := by
  refine certified_prime 255373980342366346612993 5 [(2, 8), (3, 3), (73, 1), (149, 1), (193, 1), (17599749180031, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_cert6
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert11 : Nat.Prime 19419649 := by
  refine certified_prime 19419649 11 [(2, 9), (3, 1), (47, 1), (269, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert12 : Nat.Prime 371316733 := by
  refine certified_prime 371316733 2 [(2, 2), (3, 1), (47, 1), (571, 1), (1153, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert13 : Nat.Prime 3909843799 := by
  refine certified_prime 3909843799 3 [(2, 1), (3, 1), (7, 1), (37, 1), (509, 1), (4943, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert14 : Nat.Prime 281508753527 := by
  refine certified_prime 281508753527 7 [(2, 1), (7, 1), (11, 1), (13, 1), (3823, 1), (36781, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert15 : Nat.Prime 16655723119873239323195041 := by
  refine certified_prime 16655723119873239323195041 31 [(2, 5), (3, 1), (5, 1), (13, 1), (197, 1), (1879, 1), (19419649, 1), (371316733, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_cert11
    · exact prime_cert12
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert16 : Nat.Prime 346637541139803649 := by
  refine certified_prime 346637541139803649 17 [(2, 9), (3, 2), (7, 1), (107, 1), (257, 1), (3221, 1), (121327, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert17 : Nat.Prime 3610693 := by
  refine certified_prime 3610693 2 [(2, 2), (3, 2), (100297, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert18 : Nat.Prime 36883872251 := by
  refine certified_prime 36883872251 7 [(2, 1), (5, 3), (1733, 1), (85133, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert19 : Nat.Prime 38134973197753921 := by
  refine certified_prime 38134973197753921 7 [(2, 6), (3, 2), (5, 1), (359, 1), (36883872251, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_cert18
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert20 : Nat.Prime 71469409281476993 := by
  refine certified_prime 71469409281476993 3 [(2, 7), (29, 1), (43, 1), (269, 1), (461, 1), (3610693, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_cert17
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_cert21 : Nat.Prime 957329954441330777289506711969 := by
  refine certified_prime 957329954441330777289506711969 3 [(2, 5), (11, 1), (157, 1), (587, 1), (5477, 1), (8951, 1), (12213863, 1), (49284901, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

set_option maxRecDepth 1000000 in
private theorem prime_cert22 : Nat.Prime 457024161409 := by norm_num

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
private theorem incompatible_classes {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hbalance : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hclass : ∃ k ∈ ({89, 107, 137, 149, 173, 179, 197, 227, 233, 239, 257, 263, 269, 359, 443, 449, 479, 503, 587, 701, 719, 821, 839, 857, 863, 881, 971, 1091, 1499, 1553, 1667, 1721, 2099, 2411, 2699, 2789, 2819, 3083, 3203, 3581, 3989, 4349, 4799, 5099, 5309, 5519, 5897, 6221, 6287, 6311} : Finset ℕ), m % (16 * k) = 8 * k) :
    False := by
  have supported : ∀ q : ℕ, q.Prime → q ∣ 3 ^ e → q ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨fromParent, fromSeed, uniqueParent, _, _, noSquare, _⟩ := facts hP supported hbalance
  have outsideThree : ∀ {q : ℕ}, q ≠ 3 → q ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨k, hk, hresidue⟩ := hclass
  have seedDivisor : 2 ^ (8 * k) + 1 ∣ 2 ^ m + 1 := by
    have h : m % (2 * (8 * k)) = 8 * k := by simpa [← Nat.mul_assoc] using hresidue
    simpa only [add_comm 1] using one_add_pow_dvd_of_odd_mul (z := 2) h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 59170049 | 2^(8*89) + 1, hence 59170049 ∈ P, but 5^2 | 59170049 + 1.
    have h59170049 : 59170049 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 59170049) ^ (8 * 89) = -1) |>.trans seedDivisor)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h59170049 (by norm_num)
  · -- 1489441 | 2^(8*107) + 1; its parent 744721 and 43 (via 257) both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 107) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h1489441 : 1489441 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 1489441) ^ (8 * 107) = -1) |>.trans seedDivisor)
    have h744721 : 744721 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h1489441 (by norm_num)
    exact (by norm_num : 744721 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h744721 _ h43 (by norm_num) (by norm_num))
  · -- 457024161409 | 2^(8*137) + 1 and 257 ∈ P; both supply 43.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 137) = -1) |>.trans seedDivisor)
    have h457024161409 : 457024161409 ∈ P := fromSeed _ prime_cert22 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 457024161409) ^ (8 * 137) = -1) |>.trans seedDivisor)
    exact (by norm_num : 457024161409 ≠ 257) (uniqueParent 43 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h457024161409 _ h257 (by norm_num) (by norm_num))
  · -- 255373980342366346612993 | 2^(8*149) + 1; via its parent 127686990171183173306497
    -- its descendant 4911038083507045127173 ∈ P, but 29^2 | 4911038083507045127173 + 1.
    have hQ : 255373980342366346612993 ∈ P := fromSeed _ prime_cert10 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 255373980342366346612993) ^ (8 * 149) = -1) |>.trans seedDivisor)
    have hP2 : 127686990171183173306497 ∈ P := fromParent _ prime_cert9 (by norm_num)
      (outsideThree (by norm_num)) _ hQ (by norm_num)
    have hR : 4911038083507045127173 ∈ P := fromParent _ prime_cert8 (by norm_num)
      (outsideThree (by norm_num)) _ hP2 (by norm_num)
    exact noSquare 29 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ hR (by norm_num)
  · -- 166081 | 2^(8*173) + 1; via 11863 its descendant 1483 ∈ P; both supply 7.
    have h166081 : 166081 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 166081) ^ (8 * 173) = -1) |>.trans seedDivisor)
    have h11863 : 11863 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h166081 (by norm_num)
    have h1483 : 1483 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h11863 (by norm_num)
    exact (by norm_num : 166081 ≠ 1483) (uniqueParent 7 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h166081 _ h1483 (by norm_num) (by norm_num))
  · -- 6925153 | 2^(8*179) + 1, hence 6925153 ∈ P; its parent 577 ∈ P, but 17^2 | 577 + 1.
    have h6925153 : 6925153 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 6925153) ^ (8 * 179) = -1) |>.trans seedDivisor)
    have h577 : 577 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h6925153 (by norm_num)
    exact noSquare 17 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h577 (by norm_num)
  · -- 16655723119873239323195041 | 2^(8*197) + 1; via 281508753527 its descendant
    -- 3909843799 ∈ P, but 5^2 | 3909843799 + 1.
    have hQ : 16655723119873239323195041 ∈ P := fromSeed _ prime_cert15 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 16655723119873239323195041) ^ (8 * 197) = -1) |>.trans seedDivisor)
    have hA : 281508753527 ∈ P := fromParent _ prime_cert14 (by norm_num)
      (outsideThree (by norm_num)) _ hQ (by norm_num)
    have hB : 3909843799 ∈ P := fromParent _ prime_cert13 (by norm_num)
      (outsideThree (by norm_num)) _ hA (by norm_num)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ hB (by norm_num)
  · -- 50849 | 2^(8*227) + 1, hence 50849 ∈ P, but 5^2 | 50849 + 1.
    have h50849 : 50849 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 50849) ^ (8 * 227) = -1) |>.trans seedDivisor)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h50849 (by norm_num)
  · -- 7457 | 2^(8*233) + 1 and 43 ∈ P (via 257); both 7457 and 43 supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 233) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h7457 : 7457 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 7457) ^ (8 * 233) = -1) |>.trans seedDivisor)
    exact (by norm_num : 7457 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h7457 _ h43 (by norm_num) (by norm_num))
  · -- 7649 | 2^(8*239) + 1, hence 7649 ∈ P, but 5^2 | 7649 + 1.
    have h7649 : 7649 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 7649) ^ (8 * 239) = -1) |>.trans seedDivisor)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h7649 (by norm_num)
  · -- 346637541139803649 | 2^(8*257) + 1, hence it ∈ P, but 5^2 | 346637541139803649 + 1.
    have h346637541139803649 : 346637541139803649 ∈ P := fromSeed _ prime_cert16 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 346637541139803649) ^ (8 * 257) = -1) |>.trans seedDivisor)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h346637541139803649 (by norm_num)
  · -- 58913 | 2^(8*263) + 1; via 1091 its descendant 13 ∈ P; both supply 7.
    have h58913 : 58913 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 58913) ^ (8 * 263) = -1) |>.trans seedDivisor)
    have h1091 : 1091 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h58913 (by norm_num)
    have h13 : 13 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h1091 (by norm_num)
    exact (by norm_num : 1091 ≠ 13) (uniqueParent 7 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h1091 _ h13 (by norm_num) (by norm_num))
  · -- 71469409281476993 | 2^(8*269) + 1; via 6301 its descendant 137 ∈ P; both supply 23.
    have h71469409281476993 : 71469409281476993 ∈ P := fromSeed _ prime_cert20 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 71469409281476993) ^ (8 * 269) = -1) |>.trans seedDivisor)
    have h6301 : 6301 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h71469409281476993 (by norm_num)
    have h137 : 137 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h6301 (by norm_num)
    exact (by norm_num : 6301 ≠ 137) (uniqueParent 23 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h6301 _ h137 (by norm_num) (by norm_num))
  · -- 11489 and 38134973197753921 | 2^(8*359) + 1; via the latter 29 ∈ P; 11489 and 29 supply 5.
    have h11489 : 11489 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 11489) ^ (8 * 359) = -1) |>.trans seedDivisor)
    have h38134973197753921 : 38134973197753921 ∈ P := fromSeed _ prime_cert19 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 38134973197753921) ^ (8 * 359) = -1) |>.trans seedDivisor)
    have h29 : 29 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h38134973197753921 (by norm_num)
    exact (by norm_num : 11489 ≠ 29) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h11489 _ h29 (by norm_num) (by norm_num))
  · -- 99233 | 2^(8*443) + 1; its parent 149 ∈ P, but 5^2 | 149 + 1.
    have h99233 : 99233 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 99233) ^ (8 * 443) = -1) |>.trans seedDivisor)
    have h149 : 149 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h99233 (by norm_num)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h149 (by norm_num)
  · -- 390522241 | 2^(8*449) + 1 and 43 ∈ P (via 257); both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 449) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h390522241 : 390522241 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 390522241) ^ (8 * 449) = -1) |>.trans seedDivisor)
    exact (by norm_num : 390522241 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h390522241 _ h43 (by norm_num) (by norm_num))
  · -- 15329 and 22225601 both | 2^(8*479) + 1; both supply 7.
    have h15329 : 15329 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 15329) ^ (8 * 479) = -1) |>.trans seedDivisor)
    have h22225601 : 22225601 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 22225601) ^ (8 * 479) = -1) |>.trans seedDivisor)
    exact (by norm_num : 15329 ≠ 22225601) (uniqueParent 7 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h15329 _ h22225601 (by norm_num) (by norm_num))
  · -- 16097 | 2^(8*503) + 1; its parent 2683 and 43 (via 257) both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 503) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h16097 : 16097 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 16097) ^ (8 * 503) = -1) |>.trans seedDivisor)
    have h2683 : 2683 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h16097 (by norm_num)
    exact (by norm_num : 2683 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h2683 _ h43 (by norm_num) (by norm_num))
  · -- 957329954441330777289506711969 and 131489 both | 2^(8*587) + 1; both supply 5.
    have h957329954441330777289506711969 : 957329954441330777289506711969 ∈ P := fromSeed _ prime_cert21 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 957329954441330777289506711969) ^ (8 * 587) = -1) |>.trans seedDivisor)
    have h131489 : 131489 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 131489) ^ (8 * 587) = -1) |>.trans seedDivisor)
    exact (by norm_num : 957329954441330777289506711969 ≠ 131489) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h957329954441330777289506711969 _ h131489 (by norm_num) (by norm_num))
  · -- 22433 | 2^(8*701) + 1; its parent 3739 and 43 (via 257) both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 701) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h22433 : 22433 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 22433) ^ (8 * 701) = -1) |>.trans seedDivisor)
    have h3739 : 3739 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h22433 (by norm_num)
    exact (by norm_num : 3739 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h3739 _ h43 (by norm_num) (by norm_num))
  · -- 26321153 | 2^(8*719) + 1; its parent 6577 ∈ P; both supply 23.
    have h26321153 : 26321153 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 26321153) ^ (8 * 719) = -1) |>.trans seedDivisor)
    have h6577 : 6577 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h26321153 (by norm_num)
    exact (by norm_num : 26321153 ≠ 6577) (uniqueParent 23 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h26321153 _ h6577 (by norm_num) (by norm_num))
  · -- 1287329 | 2^(8*821) + 1 and 43 ∈ P (via 257); both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 821) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h1287329 : 1287329 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 1287329) ^ (8 * 821) = -1) |>.trans seedDivisor)
    exact (by norm_num : 1287329 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h1287329 _ h43 (by norm_num) (by norm_num))
  · -- 405458497 | 2^(8*839) + 1; via 2777113 its descendant 439 ∈ P; 439 and 43 (via 257) supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 839) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h405458497 : 405458497 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 405458497) ^ (8 * 839) = -1) |>.trans seedDivisor)
    have h2777113 : 2777113 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h405458497 (by norm_num)
    have h439 : 439 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h2777113 (by norm_num)
    exact (by norm_num : 439 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h439 _ h43 (by norm_num) (by norm_num))
  · -- 3647393 | 2^(8*857) + 1; its parent 97 ∈ P, but 7^2 | 97 + 1.
    have h3647393 : 3647393 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 3647393) ^ (8 * 857) = -1) |>.trans seedDivisor)
    have h97 : 97 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h3647393 (by norm_num)
    exact noSquare 7 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h97 (by norm_num)
  · -- 1254512033 | 2^(8*863) + 1; via 1823 and 38231, both 19 and 59 ∈ P; both supply 5.
    have h1254512033 : 1254512033 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 1254512033) ^ (8 * 863) = -1) |>.trans seedDivisor)
    have h1823 : 1823 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h1254512033 (by norm_num)
    have h19 : 19 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h1823 (by norm_num)
    have h38231 : 38231 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h1254512033 (by norm_num)
    have h59 : 59 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h38231 (by norm_num)
    exact (by norm_num : 59 ≠ 19) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h59 _ h19 (by norm_num) (by norm_num))
  · -- 422881 | 2^(8*881) + 1; its parent 211441 and 43 (via 257) both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 881) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h422881 : 422881 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 422881) ^ (8 * 881) = -1) |>.trans seedDivisor)
    have h211441 : 211441 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h422881 (by norm_num)
    exact (by norm_num : 211441 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h211441 _ h43 (by norm_num) (by norm_num))
  · -- 13329889 | 2^(8*971) + 1; via 997 its descendant 499 ∈ P, but 5^2 | 499 + 1.
    have h13329889 : 13329889 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 13329889) ^ (8 * 971) = -1) |>.trans seedDivisor)
    have h997 : 997 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h13329889 (by norm_num)
    have h499 : 499 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h997 (by norm_num)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h499 (by norm_num)
  · -- 34913 | 2^(8*1091) + 1, hence 34913 ∈ P, but 23^2 | 34913 + 1.
    have h34913 : 34913 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 34913) ^ (8 * 1091) = -1) |>.trans seedDivisor)
    exact noSquare 23 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h34913 (by norm_num)
  · -- 47969 | 2^(8*1499) + 1; its parents 13 and 41 both supply 7.
    have h47969 : 47969 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 47969) ^ (8 * 1499) = -1) |>.trans seedDivisor)
    have h13 : 13 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h47969 (by norm_num)
    have h41 : 41 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h47969 (by norm_num)
    exact (by norm_num : 13 ≠ 41) (uniqueParent 7 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h13 _ h41 (by norm_num) (by norm_num))
  · -- 49697 | 2^(8*1553) + 1 and 43 ∈ P (via 257); both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 1553) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h49697 : 49697 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 49697) ^ (8 * 1553) = -1) |>.trans seedDivisor)
    exact (by norm_num : 49697 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h49697 _ h43 (by norm_num) (by norm_num))
  · -- 160033 | 2^(8*1667) + 1, hence 160033 ∈ P, but 7^2 | 160033 + 1.
    have h160033 : 160033 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 160033) ^ (8 * 1667) = -1) |>.trans seedDivisor)
    exact noSquare 7 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h160033 (by norm_num)
  · -- 6002849 | 2^(8*1721) + 1, hence 6002849 ∈ P, but 5^2 | 6002849 + 1.
    have h6002849 : 6002849 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 6002849) ^ (8 * 1721) = -1) |>.trans seedDivisor)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h6002849 (by norm_num)
  · -- 67169 | 2^(8*2099) + 1; its parent 2239 ∈ P; both supply 5.
    have h67169 : 67169 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 67169) ^ (8 * 2099) = -1) |>.trans seedDivisor)
    have h2239 : 2239 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h67169 (by norm_num)
    exact (by norm_num : 67169 ≠ 2239) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h67169 _ h2239 (by norm_num) (by norm_num))
  · -- 77153 | 2^(8*2411) + 1 and 43 ∈ P (via 257); both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 2411) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h77153 : 77153 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 77153) ^ (8 * 2411) = -1) |>.trans seedDivisor)
    exact (by norm_num : 77153 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h77153 _ h43 (by norm_num) (by norm_num))
  · -- 86369 | 2^(8*2699) + 1; its parent 2879 ∈ P; both supply 5.
    have h86369 : 86369 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 86369) ^ (8 * 2699) = -1) |>.trans seedDivisor)
    have h2879 : 2879 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h86369 (by norm_num)
    exact (by norm_num : 86369 ≠ 2879) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h86369 _ h2879 (by norm_num) (by norm_num))
  · -- 3302177 | 2^(8*2789) + 1 and 43 ∈ P (via 257); both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 2789) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h3302177 : 3302177 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 3302177) ^ (8 * 2789) = -1) |>.trans seedDivisor)
    exact (by norm_num : 3302177 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h3302177 _ h43 (by norm_num) (by norm_num))
  · -- 2706241 | 2^(8*2819) + 1 and 43 ∈ P (via 257); both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 2819) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h2706241 : 2706241 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 2706241) ^ (8 * 2819) = -1) |>.trans seedDivisor)
    exact (by norm_num : 2706241 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h2706241 _ h43 (by norm_num) (by norm_num))
  · -- 591937 | 2^(8*3083) + 1 and 257 ∈ P; both supply 43.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 3083) = -1) |>.trans seedDivisor)
    have h591937 : 591937 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 591937) ^ (8 * 3083) = -1) |>.trans seedDivisor)
    exact (by norm_num : 591937 ≠ 257) (uniqueParent 43 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h591937 _ h257 (by norm_num) (by norm_num))
  · -- 102497 | 2^(8*3203) + 1 and 43 ∈ P (via 257); both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 3203) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h102497 : 102497 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 102497) ^ (8 * 3203) = -1) |>.trans seedDivisor)
    exact (by norm_num : 102497 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h102497 _ h43 (by norm_num) (by norm_num))
  · -- 11802977 | 2^(8*3581) + 1 and 43 ∈ P (via 257); both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 3581) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h11802977 : 11802977 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 11802977) ^ (8 * 3581) = -1) |>.trans seedDivisor)
    exact (by norm_num : 11802977 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h11802977 _ h43 (by norm_num) (by norm_num))
  · -- 127649 | 2^(8*3989) + 1, hence 127649 ∈ P, but 5^2 | 127649 + 1.
    have h127649 : 127649 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 127649) ^ (8 * 3989) = -1) |>.trans seedDivisor)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h127649 (by norm_num)
  · -- 1670017 | 2^(8*4349) + 1, hence 1670017 ∈ P, but 7^2 | 1670017 + 1.
    have h1670017 : 1670017 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 1670017) ^ (8 * 4349) = -1) |>.trans seedDivisor)
    exact noSquare 7 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h1670017 (by norm_num)
  · -- 1382113 | 2^(8*4799) + 1; its parent 307 and 43 (via 257) both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 4799) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h1382113 : 1382113 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 1382113) ^ (8 * 4799) = -1) |>.trans seedDivisor)
    have h307 : 307 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h1382113 (by norm_num)
    exact (by norm_num : 307 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h307 _ h43 (by norm_num) (by norm_num))
  · -- 163169 | 2^(8*5099) + 1, hence 163169 ∈ P, but 7^2 | 163169 + 1.
    have h163169 : 163169 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 163169) ^ (8 * 5099) = -1) |>.trans seedDivisor)
    exact noSquare 7 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h163169 (by norm_num)
  · -- 169889 | 2^(8*5309) + 1; its parent 809 ∈ P; both supply 5.
    have h169889 : 169889 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 169889) ^ (8 * 5309) = -1) |>.trans seedDivisor)
    have h809 : 809 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h169889 (by norm_num)
    exact (by norm_num : 169889 ≠ 809) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h169889 _ h809 (by norm_num) (by norm_num))
  · -- 176609 | 2^(8*5519) + 1; its parent 29 ∈ P; both supply 5.
    have h176609 : 176609 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 176609) ^ (8 * 5519) = -1) |>.trans seedDivisor)
    have h29 : 29 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h176609 (by norm_num)
    exact (by norm_num : 176609 ≠ 29) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h176609 _ h29 (by norm_num) (by norm_num))
  · -- 5095009 and 6982049 both | 2^(8*5897) + 1; both supply 5.
    have h5095009 : 5095009 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 5095009) ^ (8 * 5897) = -1) |>.trans seedDivisor)
    have h6982049 : 6982049 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 6982049) ^ (8 * 5897) = -1) |>.trans seedDivisor)
    exact (by norm_num : 5095009 ≠ 6982049) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h5095009 _ h6982049 (by norm_num) (by norm_num))
  · -- 12541537 | 2^(8*6221) + 1; its parent 6270769 and 43 (via 257) both supply 11.
    have h257 : 257 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 257) ^ (8 * 6221) = -1) |>.trans seedDivisor)
    have h43 : 43 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h257 (by norm_num)
    have h12541537 : 12541537 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 12541537) ^ (8 * 6221) = -1) |>.trans seedDivisor)
    have h6270769 : 6270769 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h12541537 (by norm_num)
    exact (by norm_num : 6270769 ≠ 43) (uniqueParent 11 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h6270769 _ h43 (by norm_num) (by norm_num))
  · -- 603553 | 2^(8*6287) + 1; via 2269 its descendant 227 ∈ P; both supply 19.
    have h603553 : 603553 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 603553) ^ (8 * 6287) = -1) |>.trans seedDivisor)
    have h2269 : 2269 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h603553 (by norm_num)
    have h227 : 227 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h2269 (by norm_num)
    exact (by norm_num : 603553 ≠ 227) (uniqueParent 19 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h603553 _ h227 (by norm_num) (by norm_num))
  · -- 807809 and 74520289 both | 2^(8*6311) + 1; both supply 5.
    have h807809 : 807809 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 807809) ^ (8 * 6311) = -1) |>.trans seedDivisor)
    have h74520289 : 74520289 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 74520289) ^ (8 * 6311) = -1) |>.trans seedDivisor)
    exact (by norm_num : 807809 ≠ 74520289) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h807809 _ h74520289 (by norm_num) (by norm_num))

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2_H4_R1.H1 := by
  refine ⟨0, fun n h hiff hclass => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have simple : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → n.factorization q = 1 := by
    intro q hq hq2 hq3
    have hp := Nat.prime_of_mem_primeFactors hq
    have hpos := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
    have hle : ¬ 2 ≤ n.factorization q := fun he =>
      hq3 ((hiff q).mp ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn).mpr he⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2, hn⟩
  obtain ⟨hP, hbalance⟩ := kernel_balance_one h h3 (by decide) simple
  rw [← Nat.factorization_def n Nat.prime_two] at hclass
  exact (incompatible_classes hP hbalance hclass).elim
