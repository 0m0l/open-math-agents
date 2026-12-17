import OMAReductions.R_oeis_a000215_R2

-- Credit: @anuragbhatnagar

/-! A finite cofactor test for the converse of Hasler's divisibility conjecture.
The prime parameter in the exclusion theorem has no upper bound. The proof uses
`strip_large_prime`, `restrictions` and `four_dvd_of_test` from reduction R2,
credited there to @thepigeonslastflight, building on R1 by @DavidHallgren. -/

namespace OMA.R_oeis_a000215_R2_H4_R2

private theorem mem_products {d : ℕ} (ps : List ℕ) (prime : ∀ p ∈ ps, Nat.Prime p)
    (hd : d ∣ ps.prod) : d ∈ (ps.foldr (fun p ds => ds ++ ds.map (p * ·)) [1]) := by
  induction ps generalizing d with
  | nil => simpa [List.foldr] using Nat.dvd_one.mp hd
  | cons p ps ih =>
    have hp := prime p (by simp)
    have tail : ∀ q ∈ ps, Nat.Prime q := fun q h => prime q (by simp [h])
    obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul (show d ∣ p * ps.prod from hd)
    have mem := ih tail hb
    rcases (Nat.dvd_prime hp).mp ha with h | h
    · simp only [List.foldr_cons, List.mem_append]
      exact Or.inl (by simpa [hab, h] using mem)
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨b, mem, by simpa [h] using hab.symm⟩

private theorem all_nil (P : ℕ → Prop) : (∀ x ∈ ([] : List ℕ), P x) ↔ True := by simp

/-- Strip a large prime using the published reduction, then enumerate the divisors
of the Mersenne number left by that reduction. Factors supported on 4s can be
cancelled because 4sp - 1 is coprime to 4s. -/
private theorem of_table (s discard : ℕ) (ps xs : List ℕ)
    (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) (primes : ∀ q ∈ ps, Nat.Prime q)
    (hs : 0 < s := by decide)
    (fac : discard * ps.prod = 2 ^ (4*s) - 1 := by decide +kernel)
    (supported : discard ∣ (4*s)^32 := by decide +kernel)
    (small : (List.range (s+1)).all (fun r =>
      !decide (1 < r ∧ r % 2 = 1) || xs.contains (4*s*r)) := by decide +kernel)
    (large : (ps.foldr (fun q ds => ds ++ ds.map (q * ·)) [1]).all (fun d =>
      !decide ((d+1) % (4*s) = 0 ∧ 1 < (d+1)/(4*s) ∧ (d+1)/(4*s) % 2 = 1) ||
        xs.contains (d+1)) := by decide +kernel)
    (reject : ∀ x ∈ xs, ¬ x^4 - 1 ∣ 2^x - 1 := by
      simp only [List.forall_mem_cons, all_nil, and_true]
      repeat' apply And.intro
      all_goals
        rw [OMA.R_oeis_a000215_R2.mersenne_dvd_iff]
        simp only [Nat.reducePow, Nat.reduceSub]
        reduce_mod_char
        decide +kernel) : ¬ (4*s*p)^4 - 1 ∣ 2^(4*s*p) - 1 := by
  intro test
  apply reject (4*s*p) _ test
  have gt := hp.one_lt
  have mod2 := Nat.odd_iff.mp (hp.odd_of_ne_two odd)
  have ht : 0 < 4*s := by omega
  by_cases le : p ≤ s
  · have h := List.all_eq_true.mp small p (List.mem_range.mpr (by omega))
    simpa [gt, mod2] using h
  · have pred := OMA.R_oeis_a000215_R2.strip_large_prime s p hs hp odd (by omega)
        ((Nat.sub_one_dvd_pow_sub_one (4*s*p) 4).trans test)
    have pos : 1 ≤ 4*s*p := Nat.mul_pos ht hp.pos
    have cop : Nat.Coprime (4*s*p - 1) (4*s*p) :=
      (Nat.coprime_self_sub_left pos).mpr (by simp)
    have co := cop.of_dvd_right (dvd_mul_right (4*s) p)
    rw [← fac] at pred
    have dvd := ((co.pow_right 32).of_dvd_right supported).dvd_of_dvd_mul_left pred
    have h := List.all_eq_true.mp large _ (mem_products ps primes dvd)
    rw [Nat.sub_add_cancel pos] at h
    simpa [Nat.mul_div_cancel_left _ ht, gt, mod2] using h

private theorem lucas (n a : ℕ) (ps : List ℕ) (fac : n-1 = ps.prod)
    (primes : ∀ q ∈ ps, Nat.Prime q) (full : (a : ZMod n) ^ (n-1) = 1)
    (proper : ∀ q ∈ ps, (a : ZMod n) ^ ((n-1)/q) ≠ 1) : Nat.Prime n := by
  apply lucas_primality n a full
  intro q hq hd
  rw [fac] at hd
  obtain ⟨r, hr, hqr⟩ := hq.prime.exists_mem_multiset_dvd (s := (ps : Multiset ℕ)) hd
  exact proper q ((Nat.dvd_prime (primes r hr)).mp hqr |>.resolve_left hq.ne_one ▸ hr)

-- Each row supplies the remaining prime factors of the Mersenne number and the
-- candidate exponents. The proof of each row checks every entry and its coverage.

private theorem row4 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*1*p)^4 - 1 ∣ 2^(4*1*p) - 1 := by
  refine of_table 1 1 [3, 5]
    []
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row8 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*2*p)^4 - 1 ∣ 2^(4*2*p) - 1 := by
  refine of_table 2 1 [3, 5, 17]
    []
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row12 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*3*p)^4 - 1 ∣ 2^(4*3*p) - 1 := by
  refine of_table 3 9 [5, 7, 13]
    [36]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row16 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*4*p)^4 - 1 ∣ 2^(4*4*p) - 1 := by
  refine of_table 4 1 [3, 5, 17, 257]
    [48, 3856]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row20 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*5*p)^4 - 1 ∣ 2^(4*5*p) - 1 := by
  refine of_table 5 25 [3, 11, 31, 41]
    [60, 100]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row24 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*6*p)^4 - 1 ∣ 2^(4*6*p) - 1 := by
  refine of_table 6 9 [5, 7, 13, 17, 241]
    [72, 120, 456, 28680, 109656]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row28 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*7*p)^4 - 1 ∣ 2^(4*7*p) - 1 := by
  refine of_table 7 1 [3, 5, 29, 43, 113, 127]
    [84, 140, 196]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row32 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*8*p)^4 - 1 ∣ 2^(4*8*p) - 1 := by
  refine of_table 8 1 [3, 5, 17, 257, 65537]
    [96, 160, 224]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row36 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*9*p)^4 - 1 ∣ 2^(4*9*p) - 1 := by
  refine of_table 9 27 [5, 7, 13, 19, 37, 73, 109]
    [108, 180, 252, 324, 2556, 141156, 10304316]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row40 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*10*p)^4 - 1 ∣ 2^(4*10*p) - 1 := by
  refine of_table 10 25 [3, 11, 17, 31, 41, 61681]
    [120, 200, 280, 360]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row44 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*11*p)^4 - 1 ∣ 2^(4*11*p) - 1 := by
  refine of_table 11 1 [3, 5, 23, 89, 397, 683, 2113]
    [132, 220, 308, 396, 484]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row48 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*12*p)^4 - 1 ∣ 2^(4*12*p) - 1 := by
  refine of_table 12 9 [5, 7, 13, 17, 97, 241, 257, 673]
    [144, 240, 336, 432, 528]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem row52 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*13*p)^4 - 1 ∣ 2^(4*13*p) - 1 := by
  refine of_table 13 1 [3, 5, 53, 157, 1613, 2731, 8191]
    [156, 260, 364, 468, 572, 676]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem prime15790321 : Nat.Prime 15790321 := by
  apply lucas 15790321 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

private theorem row56 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*14*p)^4 - 1 ∣ 2^(4*14*p) - 1 := by
  refine of_table 14 1 [3, 5, 17, 29, 43, 113, 127, 15790321]
    [168, 280, 392, 504, 616, 728]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime15790321 | norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row60 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*15*p)^4 - 1 ∣ 2^(4*15*p) - 1 := by
  refine of_table 15 225 [7, 11, 13, 31, 41, 61, 151, 331, 1321]
    [180, 300, 420, 540, 660, 780, 900]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem prime6700417 : Nat.Prime 6700417 := by
  apply lucas 6700417 5 [2, 2, 2, 2, 2, 2, 2, 3, 17449] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row64 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*16*p)^4 - 1 ∣ 2^(4*16*p) - 1 := by
  refine of_table 16 1 [3, 5, 17, 257, 641, 65537, 6700417]
    [192, 320, 448, 576, 704, 832, 960]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime6700417 | norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row68 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*17*p)^4 - 1 ∣ 2^(4*17*p) - 1 := by
  refine of_table 17 1 [3, 5, 137, 953, 26317, 43691, 131071]
    [204, 340, 476, 612, 748, 884, 1020, 1156]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row72 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*18*p)^4 - 1 ∣ 2^(4*18*p) - 1 := by
  refine of_table 18 27 [5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737]
    [216, 360, 504, 648, 792, 936, 1080, 1224, 3816, 35208, 57240, 94536, 109656, 872424, 1011960, 1651896,
     1671336, 12309480, 15244632, 24784488, 40933656, 47480616, 147781656, 377759160, 438178248, 442238616,
     723688056, 1363813560, 2217267144, 3662002296, 4081230648, 4247705736, 5330004408, 6740494056,
     33795049752, 39200255784, 63989456616, 64742503896, 191489320296, 476832288024, 590531271048,
     960076672920, 1585646993736, 1767172870152, 1839256583256, 2918633925816, 14633256542184,
     16973710754040, 17130997229256, 28033504186536, 158094631572840, 206468380713960, 261106518208536,
     7417721800267416, 68454975471039288, 113059122384295656]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row76 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*19*p)^4 - 1 ∣ 2^(4*19*p) - 1 := by
  refine of_table 19 1 [3, 5, 229, 457, 174763, 524287, 525313]
    [228, 380, 532, 684, 836, 988, 1140, 1292, 1444]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem prime4278255361 : Nat.Prime 4278255361 := by
  apply lucas 4278255361 23 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row80 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*20*p)^4 - 1 ∣ 2^(4*20*p) - 1 := by
  refine of_table 20 25 [3, 11, 17, 31, 41, 257, 61681, 4278255361]
    [240, 400, 560, 720, 880, 1040, 1200, 1360, 1520, 135440, 579442627838480]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime4278255361 | norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row84 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*21*p)^4 - 1 ∣ 2^(4*21*p) - 1 := by
  refine of_table 21 441 [5, 13, 29, 43, 113, 127, 337, 1429, 5419, 14449]
    [252, 420, 588, 756, 924, 1092, 1260, 1428, 1596, 1764, 16212, 186564, 2042964, 5463108, 62871732,
     68419092, 90265644, 234232740, 688478532, 2695648788, 11375570220, 23057233668, 29518772388,
     30419521692, 43472350572, 78936433044, 908433641220, 988587445860, 1304248275708, 3833567163804,
     9947826294420, 14650182142428, 15942811327548, 164365614094332, 333153969254484, 439531668913260,
     628131993400380, 5372727417383340, 55391211949789548, 211680481775927724, 230357680871726604,
     77630538453771865212]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem prime2931542417 : Nat.Prime 2931542417 := by
  apply lucas 2931542417 3 [2, 2, 2, 2, 11, 1913, 8707] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row88 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*22*p)^4 - 1 ∣ 2^(4*22*p) - 1 := by
  refine of_table 22 1 [3, 5, 17, 23, 89, 353, 397, 683, 2113, 2931542417]
    [264, 440, 616, 792, 968, 1144, 1320, 1496, 1672, 1848]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime2931542417 | norm_num

private theorem prime2796203 : Nat.Prime 2796203 := by
  apply lucas 2796203 5 [2, 23, 89, 683] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row92 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*23*p)^4 - 1 ∣ 2^(4*23*p) - 1 := by
  refine of_table 23 1 [3, 5, 47, 277, 1013, 1657, 30269, 178481, 2796203]
    [276, 460, 644, 828, 1012, 1196, 1380, 1564, 1748, 1932, 2116]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime2796203 | norm_num

private theorem prime22253377 : Nat.Prime 22253377 := by
  apply lucas 22253377 5 [2, 2, 2, 2, 2, 2, 3, 115903] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row96 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*24*p)^4 - 1 ∣ 2^(4*24*p) - 1 := by
  refine of_table 24 9 [5, 7, 13, 17, 97, 193, 241, 257, 673, 65537, 22253377]
    [288, 480, 672, 864, 1056, 1248, 1440, 1632, 1824, 2016, 2208]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime22253377 | norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row100 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*25*p)^4 - 1 ∣ 2^(4*25*p) - 1 := by
  refine of_table 25 125 [3, 11, 31, 41, 101, 251, 601, 1801, 4051, 8101, 268501]
    [300, 500, 700, 900, 1100, 1300, 1500, 1700, 1900, 2100, 2300, 2500]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem prime308761441 : Nat.Prime 308761441 := by
  apply lucas 308761441 17 [2, 2, 2, 2, 2, 3, 5, 13, 49481] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row104 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*26*p)^4 - 1 ∣ 2^(4*26*p) - 1 := by
  refine of_table 26 1 [3, 5, 17, 53, 157, 1613, 2731, 8191, 858001, 308761441]
    [312, 520, 728, 936, 1144, 1352, 1560, 1768, 1976, 2184, 2392, 2600, 8008, 82264, 684510424, 6870014008,
     70581736264, 2472252858088, 25399642420984, 288910164774712, 587310627444424, 211350424584999544,
     2121195424491504088, 21792918596845834984, 247885210286866812712, 89204318795387208718552,
     181338875644354192893544, 76537394730761020467725476552]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime308761441 | norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row108 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*27*p)^4 - 1 ∣ 2^(4*27*p) - 1 := by
  refine of_table 27 81 [5, 7, 13, 19, 37, 73, 109, 87211, 246241, 262657, 279073]
    [324, 540, 756, 972, 1188, 1404, 1620, 1836, 2052, 2268, 2484, 2700, 2916, 141156, 4233657996,
     34758148356, 37075348836, 39392549316, 1042500178346796, 1111999907992716, 1181499637638636,
     9129470972479236, 9700060735874916, 10346728825429956, 273819969344034134316, 290933652271775121036,
     310329150323250953196, 2547788852702697549156, 76415760304747637965689996]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals norm_num

private theorem prime242906129 : Nat.Prime 242906129 := by
  apply lucas 242906129 3 [2, 2, 2, 2, 23, 660071] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

private theorem prime54410972897 : Nat.Prime 54410972897 := by
  apply lucas 54410972897 3 [2, 2, 2, 2, 2, 7, 242906129] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals first | exact prime242906129 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row112 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*28*p)^4 - 1 ∣ 2^(4*28*p) - 1 := by
  refine of_table 28 1 [3, 5, 17, 29, 43, 113, 127, 257, 5153, 15790321, 54410972897]
    [336, 560, 784, 1008, 1232, 1456, 1680, 1904, 2128, 2352, 2576, 2800, 3024]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime15790321 | exact prime54410972897 | norm_num

private theorem prime3033169 : Nat.Prime 3033169 := by
  apply lucas 3033169 7 [2, 2, 2, 2, 3, 29, 2179] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

private theorem prime107367629 : Nat.Prime 107367629 := by
  apply lucas 107367629 3 [2, 2, 29, 113, 8191] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

private theorem prime536903681 : Nat.Prime 536903681 := by
  apply lucas 536903681 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 29, 113] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row116 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*29*p)^4 - 1 ∣ 2^(4*29*p) - 1 := by
  refine of_table 29 1 [3, 5, 59, 233, 1103, 2089, 3033169, 107367629, 536903681]
    [348, 580, 812, 1044, 1276, 1508, 1740, 1972, 2204, 2436, 2668, 2900, 3132, 3364]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime3033169 | exact prime107367629 | exact prime536903681 | norm_num

private theorem prime4562284561 : Nat.Prime 4562284561 := by
  apply lucas 4562284561 11 [2, 2, 2, 2, 3, 5, 17, 19, 229, 257] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row120 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*30*p)^4 - 1 ∣ 2^(4*30*p) - 1 := by
  refine of_table 30 225 [7, 11, 13, 17, 31, 41, 61, 151, 241, 331, 1321, 61681, 4562284561]
    [360, 600, 840, 1080, 1320, 1560, 1800, 2040, 2280, 2520, 2760, 3000, 3240, 3480, 28680, 7340040,
     17764440, 74484600, 494345160, 735848520, 1768949400, 4281229800, 17950788360, 119137183320,
     134065752360, 177339493080, 479274756360, 542911862760, 1095728361960, 4594284550920, 30491703752280,
     32309846318520, 45387872500440, 109848202764840, 115505216282520, 130841758924920, 264070535232120,
     1107222576771480, 7348500604299240, 8269309671255480, 10938477272605800, 26473416866326200,
     29562146246979480, 33487346606837880, 81046425784526280, 339819936049976040, 1992903630772570440,
     2255343286710790200, 3357150337468415160, 6775546994738034360, 7124477245522054440,
     8070450532247928840, 19532188614070833240, 81896604588044225400, 543537732097300437960,
     611646112146315029400, 809073231329888053320, 1632906825731866280520, 2186587821413702273400,
     4999024588815365415000, 20960433475498572061560, 139111829267608250264520, 147406713027261922085160,
     207072389965389315422280, 501158759527622483350680, 526967664960702247889160,
     1204764925904503065014760, 5051464467595155866835720, 33525950853493588313749080,
     37726943843296857328359720, 49904445981658825016769240, 120779261046157018487513640,
     134870923412618569925523720, 9092193466234542616134692280, 30911973446423282395553231400,
     32503892542441075352051216280, 7449785600588011057328328767160]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime4562284561 | norm_num

private theorem prime715827883 : Nat.Prime 715827883 := by
  apply lucas 715827883 5 [2, 3, 7, 11, 31, 151, 331] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

private theorem prime2147483647 : Nat.Prime 2147483647 := by
  apply lucas 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row124 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*31*p)^4 - 1 ∣ 2^(4*31*p) - 1 := by
  refine of_table 31 1 [3, 5, 5581, 8681, 49477, 384773, 715827883, 2147483647]
    [372, 620, 868, 1116, 1364, 1612, 1860, 2108, 2356, 2604, 2852, 3100, 3348, 3596, 3844]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime715827883 | exact prime2147483647 | norm_num

private theorem prime2998279 : Nat.Prime 2998279 := by
  apply lucas 2998279 3 [2, 3, 3, 166571] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

private theorem prime67280421310721 : Nat.Prime 67280421310721 := by
  apply lucas 67280421310721 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 47, 373, 2998279] (by decide +kernel)
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals first | exact prime2998279 | norm_num
  · reduce_mod_char
  · simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' apply And.intro
    all_goals (reduce_mod_char; decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row128 (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ (4*32*p)^4 - 1 ∣ 2^(4*32*p) - 1 := by
  refine of_table 32 1 [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721]
    [384, 640, 896, 1152, 1408, 1664, 1920, 2176, 2432, 2688, 2944, 3200, 3456, 3712, 3968, 163456,
     42007936, 1708606336, 10712350336, 44815601536, 439111828096, 2753074036096, 11517609594496,
     111976933376896, 468460559111296, 2937080077799296, 28778071877862016, 120394363691602816,
     754829579994418816, 10997321265343901056, 30701499662476940416, 2826311565193382571136,
     7890285413256573686656, 114955754072966904017536, 720731443766843243441536, 3015212552568194759556736,
     29543628796752494332506496, 185227981048078713564474496, 774909626010026053206080896,
     7533855254680031988597191296, 31518223784463846842815693696, 197607985057661779957069741696,
     1936200800452768221069478162816, 8100183512607208638603633279616, 50785252159819077448966923615616,
     2065609832162407130537612117689216, 530861726865738632548166314246128256]
    p hp odd ?_
  simp only [List.forall_mem_cons, all_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact prime6700417 | exact prime67280421310721 | norm_num

/-- Any odd prime factor of an exponent passing Hasler's test has cofactor greater than 128. -/
theorem large_cofactor {x p : ℕ} (big : 4 < x) (test : x^4 - 1 ∣ 2^x - 1)
    (hp : p.Prime) (odd : p ≠ 2) (dvd : p ∣ x) : 128 * p < x := by
  have even := (OMA.R_oeis_a000215_R2.restrictions x big test).1
  have four := OMA.R_oeis_a000215_R2.four_dvd_of_test x big even test
  have cop : Nat.Coprime 4 p := by
    have := Nat.prime_two.coprime_iff_not_dvd.mpr (hp.odd_of_ne_two odd).not_two_dvd_nat
    exact this.pow_left 2
  obtain ⟨s, hs⟩ := cop.mul_dvd_of_dvd_of_dvd four dvd
  have eq : x = 4*s*p := by rw [hs]; ring
  have pos : 0 < s := by
    by_contra! z
    obtain rfl : s = 0 := by omega
    simp at eq
    omega
  by_contra! h
  have hb : s ≤ 32 := by
    by_contra! high
    have := Nat.mul_le_mul_right p (show 132 ≤ 4*s by omega)
    have pp := hp.pos
    omega
  rw [eq] at test
  interval_cases s
  · exact row4 p hp odd test
  · exact row8 p hp odd test
  · exact row12 p hp odd test
  · exact row16 p hp odd test
  · exact row20 p hp odd test
  · exact row24 p hp odd test
  · exact row28 p hp odd test
  · exact row32 p hp odd test
  · exact row36 p hp odd test
  · exact row40 p hp odd test
  · exact row44 p hp odd test
  · exact row48 p hp odd test
  · exact row52 p hp odd test
  · exact row56 p hp odd test
  · exact row60 p hp odd test
  · exact row64 p hp odd test
  · exact row68 p hp odd test
  · exact row72 p hp odd test
  · exact row76 p hp odd test
  · exact row80 p hp odd test
  · exact row84 p hp odd test
  · exact row88 p hp odd test
  · exact row92 p hp odd test
  · exact row96 p hp odd test
  · exact row100 p hp odd test
  · exact row104 p hp odd test
  · exact row108 p hp odd test
  · exact row112 p hp odd test
  · exact row116 p hp odd test
  · exact row120 p hp odd test
  · exact row124 p hp odd test
  · exact row128 p hp odd test

/-- What is left of Hasler's converse when the largest prime of x = 4sp is at most s. -/
def H1 : Prop :=
  ∀ s p : ℕ, 33 ≤ s → p.Prime → p ≠ 2 → p ≤ s →
    (∀ q : ℕ, q.Prime → q ∣ 4*s*p → q ≤ p) →
    ¬ (4*s*p)^4 - 1 ∣ 2^(4*s*p) - 1

/-- For each s, enumerate just the divisors 4sp - 1 of the smaller Mersenne number.
Only the other two factors of the divisibility test remain in this branch. -/
def H2 : Prop :=
  ∀ s p : ℕ, 33 ≤ s → p.Prime → p ≠ 2 → s < p →
    (∀ q : ℕ, q.Prime → q ∣ 4*s*p → q ≤ p) →
    4*s*p - 1 ∣ 2^(4*s) - 1 →
    ¬ (4*s*p + 1) * ((4*s*p)^2 + 1) ∣ 2^(4*s*p) - 1

/-- This splits the remaining Hasler converse into complementary largest-prime cases. -/
theorem main : H1 → H2 → OMA.R_oeis_a000215_R2.H4 := by
  intro balanced dominant x big four _ nonpower _ _ _ _ _ _ test
  have nonzero : x ≠ 0 := by omega
  have exists_odd : ∃ r : ℕ, r.Prime ∧ r ∣ x ∧ r ≠ 2 := by
    by_contra! no
    exact nonpower ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd nonzero (fun {_} => no _)⟩
  obtain ⟨r, hr, dr, oddr⟩ := exists_odd
  have mem := Nat.mem_primeFactors.mpr ⟨hr, dr, nonzero⟩
  let p := x.primeFactors.max' ⟨r, mem⟩
  obtain ⟨hp, dp, _⟩ := Nat.mem_primeFactors.mp (x.primeFactors.max'_mem ⟨r, mem⟩)
  have largest (q) (hq : Nat.Prime q) (dq : q ∣ x) : q ≤ p :=
    x.primeFactors.le_max' _ (Nat.mem_primeFactors.mpr ⟨hq, dq, nonzero⟩)
  have odd : p ≠ 2 := by have := largest r hr dr; have := hr.two_le; omega
  have cop : Nat.Coprime 4 p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (hp.odd_of_ne_two odd).not_two_dvd_nat).pow_left 2
  obtain ⟨s, he⟩ := cop.mul_dvd_of_dvd_of_dvd four dp
  have eq : x = 4*s*p := by rw [he]; ring
  have lower : 128*p < x := large_cofactor big test hp odd dp
  have lower' : 128*p < 4*s*p := lt_of_lt_of_eq lower eq
  have test' := eq ▸ test
  have largest' (q) (hq : Nat.Prime q) (dq : q ∣ 4*s*p) : q ≤ p := largest q hq (eq.symm ▸ dq)
  have hs : 33 ≤ s := by
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right p (show 4*s ≤ 128 by omega))) lower'
  by_cases small : p ≤ s
  · exact balanced s p hs hp odd small largest' test'
  have pred := OMA.R_oeis_a000215_R2.strip_large_prime s p (by omega) hp odd (by omega)
    ((Nat.sub_one_dvd_pow_sub_one (4*s*p) 4).trans test')
  apply dominant s p hs hp odd (by omega) largest' pred
  apply dvd_trans _ test'
  rw [← eq]
  refine ⟨x-1, ?_⟩
  have xp : 0 < x^4 := pow_pos (by omega) _
  zify [show 1 ≤ x by omega, show 1 ≤ x^4 by omega]
  ring

end OMA.R_oeis_a000215_R2_H4_R2
