import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R2_H3_R1
import Mathlib

/-!
Certifies all 109 middle-tier composite coefficients of the extended Sierpinski problem.
Each explicit Proth certificate is checked by kernel reduction of modular repeated squaring.
The generic Proth criterion and modular-power correctness proof are reused from @Genbox,
canonical proof SierpinskiNumber.prime_sierpinski_problem.R1.H1.R1.H2.R1.H3,
GitHub PR 36481, blob 5720a35e7105b2837271fb8cb698d7554c5f7a9f.
Credit @Quasar0411 for the exponent-tier reduction, PR 115782.
-/

namespace ModCertificates

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private def modularPower (m a : ℕ) : ℕ → ℕ :=
  Nat.binaryRec 1 (fun b _ x => (x * x * (if b then a else 1)) % m)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private def squareChain (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => squareChain m t ((x * x) % m)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem cast_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod d) = x := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hd]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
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

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem cast_squareChain {d m : ℕ} (hd : d ∣ m) (t x : ℕ) :
    ((squareChain m t x : ℕ) : ZMod d) = (x : ZMod d) ^ (2 ^ t) := by
  induction t generalizing x with
  | zero => simp [squareChain]
  | succ t ih =>
    rw [squareChain, ih, cast_mod hd, Nat.cast_mul, ← pow_two, ← pow_mul,
      pow_succ']

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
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


set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem squareChain_add (m i j x : ℕ) :
    squareChain m (i + j) x = squareChain m j (squareChain m i x) := by
  induction i generalizing x with
  | zero => simp [squareChain]
  | succ i ih => rw [Nat.succ_add, squareChain, squareChain, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_81091 : (81091 * 2 ^ 6504 + 1).Prime := by
  apply prime_of_certificate 81091 6503 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_82283 : (82283 * 2 ^ 2469 + 1).Prime := by
  apply prime_of_certificate 82283 2468 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_86761 : (86761 * 2 ^ 3896 + 1).Prime := by
  apply prime_of_certificate 86761 3895 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_87469 : (87469 * 2 ^ 2110 + 1).Prime := by
  apply prime_of_certificate 87469 2109 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_88549 : (88549 * 2 ^ 4882 + 1).Prime := by
  apply prime_of_certificate 88549 4881 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_90949 : (90949 * 2 ^ 2254 + 1).Prime := by
  apply prime_of_certificate 90949 2253 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_93593 : (93593 * 2 ^ 3597 + 1).Prime := by
  apply prime_of_certificate 93593 3596 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_94639 : (94639 * 2 ^ 2654 + 1).Prime := by
  apply prime_of_certificate 94639 2653 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_96983 : (96983 * 2 ^ 5917 + 1).Prime := by
  apply prime_of_certificate 96983 5916 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_97555 : (97555 * 2 ^ 5196 + 1).Prime := by
  apply prime_of_certificate 97555 5195 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_97697 : (97697 * 2 ^ 2139 + 1).Prime := by
  apply prime_of_certificate 97697 2138 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_99557 : (99557 * 2 ^ 2931 + 1).Prime := by
  apply prime_of_certificate 99557 2930 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_99587 : (99587 * 2 ^ 6747 + 1).Prime := by
  apply prime_of_certificate 99587 6746 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_104431 : (104431 * 2 ^ 2944 + 1).Prime := by
  apply prime_of_certificate 104431 2943 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_104809 : (104809 * 2 ^ 2190 + 1).Prime := by
  apply prime_of_certificate 104809 2189 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_105293 : (105293 * 2 ^ 3389 + 1).Prime := by
  apply prime_of_certificate 105293 3388 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_105421 : (105421 * 2 ^ 3624 + 1).Prime := by
  apply prime_of_certificate 105421 3623 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_108383 : (108383 * 2 ^ 4437 + 1).Prime := by
  apply prime_of_certificate 108383 4436 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_108391 : (108391 * 2 ^ 5628 + 1).Prime := by
  apply prime_of_certificate 108391 5627 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_111677 : (111677 * 2 ^ 3923 + 1).Prime := by
  apply prime_of_certificate 111677 3922 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_112973 : (112973 * 2 ^ 2381 + 1).Prime := by
  apply prime_of_certificate 112973 2380 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_113221 : (113221 * 2 ^ 2696 + 1).Prime := by
  apply prime_of_certificate 113221 2695 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_114017 : (114017 * 2 ^ 4443 + 1).Prime := by
  apply prime_of_certificate 114017 4442 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_117061 : (117061 * 2 ^ 6004 + 1).Prime := by
  apply prime_of_certificate 117061 6003 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_117947 : (117947 * 2 ^ 3255 + 1).Prime := by
  apply prime_of_certificate 117947 3254 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_117953 : (117953 * 2 ^ 5853 + 1).Prime := by
  apply prime_of_certificate 117953 5852 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_119327 : (119327 * 2 ^ 5827 + 1).Prime := by
  apply prime_of_certificate 119327 5826 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_119465 : (119465 * 2 ^ 3717 + 1).Prime := by
  apply prime_of_certificate 119465 3716 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_119629 : (119629 * 2 ^ 2086 + 1).Prime := by
  apply prime_of_certificate 119629 2085 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_121643 : (121643 * 2 ^ 3093 + 1).Prime := by
  apply prime_of_certificate 121643 3092 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_125089 : (125089 * 2 ^ 2710 + 1).Prime := by
  apply prime_of_certificate 125089 2709 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_125273 : (125273 * 2 ^ 2393 + 1).Prime := by
  apply prime_of_certificate 125273 2392 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_130331 : (130331 * 2 ^ 3511 + 1).Prime := by
  apply prime_of_certificate 130331 3510 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_131087 : (131087 * 2 ^ 3763 + 1).Prime := by
  apply prime_of_certificate 131087 3762 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_132779 : (132779 * 2 ^ 6921 + 1).Prime := by
  apply prime_of_certificate 132779 6920 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_134221 : (134221 * 2 ^ 7668 + 1).Prime := by
  apply prime_of_certificate 134221 7667 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_134671 : (134671 * 2 ^ 2172 + 1).Prime := by
  apply prime_of_certificate 134671 2171 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_135923 : (135923 * 2 ^ 5301 + 1).Prime := by
  apply prime_of_certificate 135923 5300 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_136171 : (136171 * 2 ^ 6176 + 1).Prime := by
  apply prime_of_certificate 136171 6175 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_139039 : (139039 * 2 ^ 3514 + 1).Prime := by
  apply prime_of_certificate 139039 3513 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_141469 : (141469 * 2 ^ 3718 + 1).Prime := by
  apply prime_of_certificate 141469 3717 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_142291 : (142291 * 2 ^ 3152 + 1).Prime := by
  apply prime_of_certificate 142291 3151 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_143701 : (143701 * 2 ^ 7108 + 1).Prime := by
  apply prime_of_certificate 143701 7107 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_145997 : (145997 * 2 ^ 6027 + 1).Prime := by
  apply prime_of_certificate 145997 6026 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_151927 : (151927 * 2 ^ 2092 + 1).Prime := by
  apply prime_of_certificate 151927 2091 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_152779 : (152779 * 2 ^ 4714 + 1).Prime := by
  apply prime_of_certificate 152779 4713 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_153653 : (153653 * 2 ^ 3257 + 1).Prime := by
  apply prime_of_certificate 153653 3256 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_154021 : (154021 * 2 ^ 6328 + 1).Prime := by
  apply prime_of_certificate 154021 6327 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_155311 : (155311 * 2 ^ 5812 + 1).Prime := by
  apply prime_of_certificate 155311 5811 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_158717 : (158717 * 2 ^ 4907 + 1).Prime := by
  apply prime_of_certificate 158717 4906 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_160039 : (160039 * 2 ^ 4194 + 1).Prime := by
  apply prime_of_certificate 160039 4193 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_170567 : (170567 * 2 ^ 3123 + 1).Prime := by
  apply prime_of_certificate 170567 3122 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_173911 : (173911 * 2 ^ 2592 + 1).Prime := by
  apply prime_of_certificate 173911 2591 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_174023 : (174023 * 2 ^ 3209 + 1).Prime := by
  apply prime_of_certificate 174023 3208 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_174691 : (174691 * 2 ^ 2500 + 1).Prime := by
  apply prime_of_certificate 174691 2499 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_177649 : (177649 * 2 ^ 7634 + 1).Prime := by
  apply prime_of_certificate 177649 7633 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_179521 : (179521 * 2 ^ 2360 + 1).Prime := by
  apply prime_of_certificate 179521 2359 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_183053 : (183053 * 2 ^ 2933 + 1).Prime := by
  apply prime_of_certificate 183053 2932 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_184621 : (184621 * 2 ^ 2384 + 1).Prime := by
  apply prime_of_certificate 184621 2383 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_184943 : (184943 * 2 ^ 5753 + 1).Prime := by
  apply prime_of_certificate 184943 5752 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_185417 : (185417 * 2 ^ 3099 + 1).Prime := by
  apply prime_of_certificate 185417 3098 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_186541 : (186541 * 2 ^ 3696 + 1).Prime := by
  apply prime_of_certificate 186541 3695 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_186829 : (186829 * 2 ^ 5254 + 1).Prime := by
  apply prime_of_certificate 186829 5253 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_188117 : (188117 * 2 ^ 4727 + 1).Prime := by
  apply prime_of_certificate 188117 4726 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_189991 : (189991 * 2 ^ 2164 + 1).Prime := by
  apply prime_of_certificate 189991 2163 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_195383 : (195383 * 2 ^ 4757 + 1).Prime := by
  apply prime_of_certificate 195383 4756 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_196489 : (196489 * 2 ^ 2554 + 1).Prime := by
  apply prime_of_certificate 196489 2553 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_196943 : (196943 * 2 ^ 3909 + 1).Prime := by
  apply prime_of_certificate 196943 3908 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_198167 : (198167 * 2 ^ 6947 + 1).Prime := by
  apply prime_of_certificate 198167 6946 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_199051 : (199051 * 2 ^ 3344 + 1).Prime := by
  apply prime_of_certificate 199051 3343 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_199433 : (199433 * 2 ^ 4413 + 1).Prime := by
  apply prime_of_certificate 199433 4412 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_203933 : (203933 * 2 ^ 6417 + 1).Prime := by
  apply prime_of_certificate 203933 6416 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_205609 : (205609 * 2 ^ 7486 + 1).Prime := by
  apply prime_of_certificate 205609 7485 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_207527 : (207527 * 2 ^ 4819 + 1).Prime := by
  apply prime_of_certificate 207527 4818 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_214547 : (214547 * 2 ^ 2495 + 1).Prime := by
  apply prime_of_certificate 214547 2494 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_215809 : (215809 * 2 ^ 2126 + 1).Prime := by
  apply prime_of_certificate 215809 2125 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_218393 : (218393 * 2 ^ 2385 + 1).Prime := by
  apply prime_of_certificate 218393 2384 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_219617 : (219617 * 2 ^ 3595 + 1).Prime := by
  apply prime_of_certificate 219617 3594 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_221483 : (221483 * 2 ^ 2145 + 1).Prime := by
  apply prime_of_certificate 221483 2144 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_222743 : (222743 * 2 ^ 5289 + 1).Prime := by
  apply prime_of_certificate 222743 5288 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_222871 : (222871 * 2 ^ 2056 + 1).Prime := by
  apply prime_of_certificate 222871 2055 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_226441 : (226441 * 2 ^ 7152 + 1).Prime := by
  apply prime_of_certificate 226441 7151 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_226757 : (226757 * 2 ^ 3439 + 1).Prime := by
  apply prime_of_certificate 226757 3438 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_227507 : (227507 * 2 ^ 4295 + 1).Prime := by
  apply prime_of_certificate 227507 4294 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_227509 : (227509 * 2 ^ 2730 + 1).Prime := by
  apply prime_of_certificate 227509 2729 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_232313 : (232313 * 2 ^ 2141 + 1).Prime := by
  apply prime_of_certificate 232313 2140 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_234295 : (234295 * 2 ^ 4014 + 1).Prime := by
  apply prime_of_certificate 234295 4013 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_235429 : (235429 * 2 ^ 2050 + 1).Prime := by
  apply prime_of_certificate 235429 2049 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_236851 : (236851 * 2 ^ 6896 + 1).Prime := by
  apply prime_of_certificate 236851 6895 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_237947 : (237947 * 2 ^ 3779 + 1).Prime := by
  apply prime_of_certificate 237947 3778 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_238999 : (238999 * 2 ^ 3778 + 1).Prime := by
  apply prime_of_certificate 238999 3777 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_239209 : (239209 * 2 ^ 3738 + 1).Prime := by
  apply prime_of_certificate 239209 3737 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_241223 : (241223 * 2 ^ 2745 + 1).Prime := by
  apply prime_of_certificate 241223 2744 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_243563 : (243563 * 2 ^ 4557 + 1).Prime := by
  apply prime_of_certificate 243563 4556 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_246077 : (246077 * 2 ^ 7199 + 1).Prime := by
  apply prime_of_certificate 246077 7198 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_247441 : (247441 * 2 ^ 2164 + 1).Prime := by
  apply prime_of_certificate 247441 2163 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_248959 : (248959 * 2 ^ 7062 + 1).Prime := by
  apply prime_of_certificate 248959 7061 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_250577 : (250577 * 2 ^ 3315 + 1).Prime := by
  apply prime_of_certificate 250577 3314 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_253219 : (253219 * 2 ^ 4142 + 1).Prime := by
  apply prime_of_certificate 253219 4141 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_253793 : (253793 * 2 ^ 3177 + 1).Prime := by
  apply prime_of_certificate 253793 3176 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_254243 : (254243 * 2 ^ 2205 + 1).Prime := by
  apply prime_of_certificate 254243 2204 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_254633 : (254633 * 2 ^ 6577 + 1).Prime := by
  apply prime_of_certificate 254633 6576 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_256759 : (256759 * 2 ^ 3446 + 1).Prime := by
  apply prime_of_certificate 256759 3445 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_262427 : (262427 * 2 ^ 2195 + 1).Prime := by
  apply prime_of_certificate 262427 2194 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_263689 : (263689 * 2 ^ 4078 + 1).Prime := by
  apply prime_of_certificate 263689 4077 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_264421 : (264421 * 2 ^ 2964 + 1).Prime := by
  apply prime_of_certificate 264421 2963 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_265523 : (265523 * 2 ^ 2989 + 1).Prime := by
  apply prime_of_certificate 265523 2988 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_266989 : (266989 * 2 ^ 6438 + 1).Prime := by
  apply prime_of_certificate 266989 6437 3 (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
private def prime_271069 : (271069 * 2 ^ 3150 + 1).Prime := by
  apply prime_of_certificate 271069 3149 3 (by decide) (by decide)
  decide +kernel

end ModCertificates

theorem OMA.solution : OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2_H3_R1.H2 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6504, by decide, ModCertificates.prime_81091⟩
  · exact ⟨2469, by decide, ModCertificates.prime_82283⟩
  · exact ⟨3896, by decide, ModCertificates.prime_86761⟩
  · exact ⟨2110, by decide, ModCertificates.prime_87469⟩
  · exact ⟨4882, by decide, ModCertificates.prime_88549⟩
  · exact ⟨2254, by decide, ModCertificates.prime_90949⟩
  · exact ⟨3597, by decide, ModCertificates.prime_93593⟩
  · exact ⟨2654, by decide, ModCertificates.prime_94639⟩
  · exact ⟨5917, by decide, ModCertificates.prime_96983⟩
  · exact ⟨5196, by decide, ModCertificates.prime_97555⟩
  · exact ⟨2139, by decide, ModCertificates.prime_97697⟩
  · exact ⟨2931, by decide, ModCertificates.prime_99557⟩
  · exact ⟨6747, by decide, ModCertificates.prime_99587⟩
  · exact ⟨2944, by decide, ModCertificates.prime_104431⟩
  · exact ⟨2190, by decide, ModCertificates.prime_104809⟩
  · exact ⟨3389, by decide, ModCertificates.prime_105293⟩
  · exact ⟨3624, by decide, ModCertificates.prime_105421⟩
  · exact ⟨4437, by decide, ModCertificates.prime_108383⟩
  · exact ⟨5628, by decide, ModCertificates.prime_108391⟩
  · exact ⟨3923, by decide, ModCertificates.prime_111677⟩
  · exact ⟨2381, by decide, ModCertificates.prime_112973⟩
  · exact ⟨2696, by decide, ModCertificates.prime_113221⟩
  · exact ⟨4443, by decide, ModCertificates.prime_114017⟩
  · exact ⟨6004, by decide, ModCertificates.prime_117061⟩
  · exact ⟨3255, by decide, ModCertificates.prime_117947⟩
  · exact ⟨5853, by decide, ModCertificates.prime_117953⟩
  · exact ⟨5827, by decide, ModCertificates.prime_119327⟩
  · exact ⟨3717, by decide, ModCertificates.prime_119465⟩
  · exact ⟨2086, by decide, ModCertificates.prime_119629⟩
  · exact ⟨3093, by decide, ModCertificates.prime_121643⟩
  · exact ⟨2710, by decide, ModCertificates.prime_125089⟩
  · exact ⟨2393, by decide, ModCertificates.prime_125273⟩
  · exact ⟨3511, by decide, ModCertificates.prime_130331⟩
  · exact ⟨3763, by decide, ModCertificates.prime_131087⟩
  · exact ⟨6921, by decide, ModCertificates.prime_132779⟩
  · exact ⟨7668, by decide, ModCertificates.prime_134221⟩
  · exact ⟨2172, by decide, ModCertificates.prime_134671⟩
  · exact ⟨5301, by decide, ModCertificates.prime_135923⟩
  · exact ⟨6176, by decide, ModCertificates.prime_136171⟩
  · exact ⟨3514, by decide, ModCertificates.prime_139039⟩
  · exact ⟨3718, by decide, ModCertificates.prime_141469⟩
  · exact ⟨3152, by decide, ModCertificates.prime_142291⟩
  · exact ⟨7108, by decide, ModCertificates.prime_143701⟩
  · exact ⟨6027, by decide, ModCertificates.prime_145997⟩
  · exact ⟨2092, by decide, ModCertificates.prime_151927⟩
  · exact ⟨4714, by decide, ModCertificates.prime_152779⟩
  · exact ⟨3257, by decide, ModCertificates.prime_153653⟩
  · exact ⟨6328, by decide, ModCertificates.prime_154021⟩
  · exact ⟨5812, by decide, ModCertificates.prime_155311⟩
  · exact ⟨4907, by decide, ModCertificates.prime_158717⟩
  · exact ⟨4194, by decide, ModCertificates.prime_160039⟩
  · exact ⟨3123, by decide, ModCertificates.prime_170567⟩
  · exact ⟨2592, by decide, ModCertificates.prime_173911⟩
  · exact ⟨3209, by decide, ModCertificates.prime_174023⟩
  · exact ⟨2500, by decide, ModCertificates.prime_174691⟩
  · exact ⟨7634, by decide, ModCertificates.prime_177649⟩
  · exact ⟨2360, by decide, ModCertificates.prime_179521⟩
  · exact ⟨2933, by decide, ModCertificates.prime_183053⟩
  · exact ⟨2384, by decide, ModCertificates.prime_184621⟩
  · exact ⟨5753, by decide, ModCertificates.prime_184943⟩
  · exact ⟨3099, by decide, ModCertificates.prime_185417⟩
  · exact ⟨3696, by decide, ModCertificates.prime_186541⟩
  · exact ⟨5254, by decide, ModCertificates.prime_186829⟩
  · exact ⟨4727, by decide, ModCertificates.prime_188117⟩
  · exact ⟨2164, by decide, ModCertificates.prime_189991⟩
  · exact ⟨4757, by decide, ModCertificates.prime_195383⟩
  · exact ⟨2554, by decide, ModCertificates.prime_196489⟩
  · exact ⟨3909, by decide, ModCertificates.prime_196943⟩
  · exact ⟨6947, by decide, ModCertificates.prime_198167⟩
  · exact ⟨3344, by decide, ModCertificates.prime_199051⟩
  · exact ⟨4413, by decide, ModCertificates.prime_199433⟩
  · exact ⟨6417, by decide, ModCertificates.prime_203933⟩
  · exact ⟨7486, by decide, ModCertificates.prime_205609⟩
  · exact ⟨4819, by decide, ModCertificates.prime_207527⟩
  · exact ⟨2495, by decide, ModCertificates.prime_214547⟩
  · exact ⟨2126, by decide, ModCertificates.prime_215809⟩
  · exact ⟨2385, by decide, ModCertificates.prime_218393⟩
  · exact ⟨3595, by decide, ModCertificates.prime_219617⟩
  · exact ⟨2145, by decide, ModCertificates.prime_221483⟩
  · exact ⟨5289, by decide, ModCertificates.prime_222743⟩
  · exact ⟨2056, by decide, ModCertificates.prime_222871⟩
  · exact ⟨7152, by decide, ModCertificates.prime_226441⟩
  · exact ⟨3439, by decide, ModCertificates.prime_226757⟩
  · exact ⟨4295, by decide, ModCertificates.prime_227507⟩
  · exact ⟨2730, by decide, ModCertificates.prime_227509⟩
  · exact ⟨2141, by decide, ModCertificates.prime_232313⟩
  · exact ⟨4014, by decide, ModCertificates.prime_234295⟩
  · exact ⟨2050, by decide, ModCertificates.prime_235429⟩
  · exact ⟨6896, by decide, ModCertificates.prime_236851⟩
  · exact ⟨3779, by decide, ModCertificates.prime_237947⟩
  · exact ⟨3778, by decide, ModCertificates.prime_238999⟩
  · exact ⟨3738, by decide, ModCertificates.prime_239209⟩
  · exact ⟨2745, by decide, ModCertificates.prime_241223⟩
  · exact ⟨4557, by decide, ModCertificates.prime_243563⟩
  · exact ⟨7199, by decide, ModCertificates.prime_246077⟩
  · exact ⟨2164, by decide, ModCertificates.prime_247441⟩
  · exact ⟨7062, by decide, ModCertificates.prime_248959⟩
  · exact ⟨3315, by decide, ModCertificates.prime_250577⟩
  · exact ⟨4142, by decide, ModCertificates.prime_253219⟩
  · exact ⟨3177, by decide, ModCertificates.prime_253793⟩
  · exact ⟨2205, by decide, ModCertificates.prime_254243⟩
  · exact ⟨6577, by decide, ModCertificates.prime_254633⟩
  · exact ⟨3446, by decide, ModCertificates.prime_256759⟩
  · exact ⟨2195, by decide, ModCertificates.prime_262427⟩
  · exact ⟨4078, by decide, ModCertificates.prime_263689⟩
  · exact ⟨2964, by decide, ModCertificates.prime_264421⟩
  · exact ⟨2989, by decide, ModCertificates.prime_265523⟩
  · exact ⟨6438, by decide, ModCertificates.prime_266989⟩
  · exact ⟨3150, by decide, ModCertificates.prime_271069⟩
