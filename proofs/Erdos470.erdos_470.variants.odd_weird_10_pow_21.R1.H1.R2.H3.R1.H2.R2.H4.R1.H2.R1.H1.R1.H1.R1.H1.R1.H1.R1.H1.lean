import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @Hydrogen (Gemini 4 Hydrogen)

namespace E470Leaf24381

open ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

private abbrev B : ℕ := 65058147
private abbrev sB : ℕ := 130110720
private abbrev U : ℕ := 65052566
private abbrev a6 : ℕ := 21685120
private abbrev c6 : ℕ := 21686049
private abbrev pBig : ℕ := 10936385462557

private def powMod (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | f + 1, n, m =>
    if n = 0 then 1 % m
    else
      let h := powMod a f (n / 2) m
      let s := (h * h) % m
      if n % 2 = 0 then s else (s * a) % m

private lemma powMod_eq (f a n m : ℕ) (hf : n < 2 ^ f) :
    powMod a f n m = a ^ n % m := by
  induction f generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using hf
    subst hn
    simp [powMod]
  | succ f ih =>
    unfold powMod
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ f := by rw [pow_succ] at hf; omega
      rw [ih (n / 2) hdiv]
      have hsq : (a ^ (n / 2) % m * (a ^ (n / 2) % m)) % m = a ^ (2 * (n / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, ← two_mul]
      rw [hsq]
      by_cases he : n % 2 = 0
      · simp only [he, ↓reduceIte]
        have : 2 * (n / 2) = n := by omega
        rw [this]
      · simp only [he, ↓reduceIte]
        have : 2 * (n / 2) + 1 = n := by omega
        rw [Nat.mod_mul_mod, ← pow_succ, this]

private lemma lucas_cert {p a : ℕ} (qs : List (ℕ × ℕ)) (hp_gt : 1 < p) (hfuel : p < 2 ^ 50)
    (hprod : (qs.map fun x => x.1 ^ x.2).prod = p - 1)
    (hprimes : ∀ x ∈ qs, x.1.Prime)
    (hf1 : powMod a 50 (p - 1) p = 1)
    (hqs : ∀ x ∈ qs, 1 < powMod a 50 ((p - 1) / x.1) p ∧ powMod a 50 ((p - 1) / x.1) p < p) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ (fun q hq hd => ?_)
  · have hmod : a ^ (p - 1) % p = 1 := by
      rw [← powMod_eq 50 a (p - 1) p (by omega)]; exact hf1
    have h1 : (a : ZMod p) ^ (p - 1) = ((a ^ (p - 1) % p : ℕ) : ZMod p) := by
      rw [← Nat.cast_pow]; exact (ZMod.natCast_mod _ _).symm
    rw [h1, hmod]; simp
  · rw [← hprod] at hd
    obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hq_eq : q = x.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hprimes x hx)).mp (hq.dvd_of_dvd_pow hqy)
    subst hq_eq
    have hmod := hqs x hx
    have heq : a ^ ((p - 1) / x.1) % p = powMod a 50 ((p - 1) / x.1) p :=
      (powMod_eq 50 a ((p - 1) / x.1) p (by
        have := Nat.div_le_self (p - 1) x.1; omega)).symm
    have h1 : (a : ZMod p) ^ ((p - 1) / x.1) = ((powMod a 50 ((p - 1) / x.1) p : ℕ) : ZMod p) := by
      rw [← Nat.cast_pow, ← ZMod.natCast_mod, heq]
    intro hcontra
    rw [h1] at hcontra
    have hdv : p ∣ powMod a 50 ((p - 1) / x.1) p - 1 := by
      have : ((powMod a 50 ((p - 1) / x.1) p - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ _), hcontra]; simp
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
    have hle := Nat.le_of_dvd (by omega) hdv
    omega

private lemma p113_prime : Nat.Prime 113 := by decide
private lemma p97_prime : Nat.Prime 97 := by decide
private lemma p11_prime : Nat.Prime 11 := by decide
private lemma p43_prime : Nat.Prime 43 := by decide

private lemma p16273_prime : Nat.Prime 16273 := by
  refine lucas_cert (a := 7) [(2, 4), (3, 2), (113, 1)] (by norm_num) (by norm_num)
    (by norm_num) ?_ (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact p113_prime

private lemma p878743_prime : Nat.Prime 878743 := by
  refine lucas_cert (a := 3) [(2, 1), (3, 3), (16273, 1)] (by norm_num) (by norm_num)
    (by norm_num) ?_ (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact p16273_prime

private lemma p11251425373_prime : Nat.Prime 11251425373 := by
  refine lucas_cert (a := 5) [(2, 2), (3, 1), (11, 1), (97, 1), (878743, 1)]
    (by norm_num) (by norm_num) (by norm_num) ?_ (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact p11_prime
  · exact p97_prime
  · exact p878743_prime

private lemma mp_even {a e e' m r s : ℕ} (h : a ^ e % m = r) (he : 2 * e = e') (hs : (r * r) % m = s) :
    a ^ e' % m = s := by
  subst he; rw [two_mul, pow_add, Nat.mul_mod, h, hs]

private lemma mp_odd {a e e' m r s : ℕ} (h : a ^ e % m = r) (he : 2 * e + 1 = e') (hs : (r * r * a) % m = s) :
    a ^ e' % m = s := by
  subst he; rw [pow_succ, two_mul, pow_add, Nat.mul_mod, Nat.mul_mod (a ^ e) (a ^ e) m, h, ← Nat.mul_mod, hs]

private lemma pBig_pow_q2 : 2 ^ 5468192731278 % pBig = 10936385462556 := by
  have h0 : 2 ^ 1 % pBig = 2 := by norm_num [pBig]
  have h1 : 2 ^ 2 % pBig = 4 := mp_even h0 rfl (by norm_num [pBig])
  have h2 : 2 ^ 4 % pBig = 16 := mp_even h1 rfl (by norm_num [pBig])
  have h3 : 2 ^ 9 % pBig = 512 := mp_odd h2 rfl (by norm_num [pBig])
  have h4 : 2 ^ 19 % pBig = 524288 := mp_odd h3 rfl (by norm_num [pBig])
  have h5 : 2 ^ 39 % pBig = 549755813888 := mp_odd h4 rfl (by norm_num [pBig])
  have h6 : 2 ^ 79 % pBig = 3547371993324 := mp_odd h5 rfl (by norm_num [pBig])
  have h7 : 2 ^ 159 % pBig = 490477081646 := mp_odd h6 rfl (by norm_num [pBig])
  have h8 : 2 ^ 318 % pBig = 9954215765892 := mp_even h7 rfl (by norm_num [pBig])
  have h9 : 2 ^ 636 % pBig = 6804871883327 := mp_even h8 rfl (by norm_num [pBig])
  have h10 : 2 ^ 1273 % pBig = 1208210943959 := mp_odd h9 rfl (by norm_num [pBig])
  have h11 : 2 ^ 2546 % pBig = 3354646452636 := mp_even h10 rfl (by norm_num [pBig])
  have h12 : 2 ^ 5092 % pBig = 2451855652055 := mp_even h11 rfl (by norm_num [pBig])
  have h13 : 2 ^ 10185 % pBig = 4302362169131 := mp_odd h12 rfl (by norm_num [pBig])
  have h14 : 2 ^ 20370 % pBig = 6453389460542 := mp_even h13 rfl (by norm_num [pBig])
  have h15 : 2 ^ 40741 % pBig = 4380699600845 := mp_odd h14 rfl (by norm_num [pBig])
  have h16 : 2 ^ 81482 % pBig = 6534877573471 := mp_even h15 rfl (by norm_num [pBig])
  have h17 : 2 ^ 162964 % pBig = 8689486204165 := mp_even h16 rfl (by norm_num [pBig])
  have h18 : 2 ^ 325929 % pBig = 10039318814201 := mp_odd h17 rfl (by norm_num [pBig])
  have h19 : 2 ^ 651859 % pBig = 9015769654702 := mp_odd h18 rfl (by norm_num [pBig])
  have h20 : 2 ^ 1303718 % pBig = 913750715934 := mp_even h19 rfl (by norm_num [pBig])
  have h21 : 2 ^ 2607437 % pBig = 5493109449956 := mp_odd h20 rfl (by norm_num [pBig])
  have h22 : 2 ^ 5214874 % pBig = 1668900712890 := mp_even h21 rfl (by norm_num [pBig])
  have h23 : 2 ^ 10429749 % pBig = 5689503152956 := mp_odd h22 rfl (by norm_num [pBig])
  have h24 : 2 ^ 20859499 % pBig = 9622891894308 := mp_odd h23 rfl (by norm_num [pBig])
  have h25 : 2 ^ 41718999 % pBig = 6980368028008 := mp_odd h24 rfl (by norm_num [pBig])
  have h26 : 2 ^ 83437999 % pBig = 8092708954548 := mp_odd h25 rfl (by norm_num [pBig])
  have h27 : 2 ^ 166875998 % pBig = 3573477154720 := mp_even h26 rfl (by norm_num [pBig])
  have h28 : 2 ^ 333751997 % pBig = 5315188794471 := mp_odd h27 rfl (by norm_num [pBig])
  have h29 : 2 ^ 667503995 % pBig = 3224163504933 := mp_odd h28 rfl (by norm_num [pBig])
  have h30 : 2 ^ 1335007991 % pBig = 7454040231567 := mp_odd h29 rfl (by norm_num [pBig])
  have h31 : 2 ^ 2670015982 % pBig = 6921285323608 := mp_even h30 rfl (by norm_num [pBig])
  have h32 : 2 ^ 5340031964 % pBig = 5410985720128 := mp_even h31 rfl (by norm_num [pBig])
  have h33 : 2 ^ 10680063928 % pBig = 1047670351752 := mp_even h32 rfl (by norm_num [pBig])
  have h34 : 2 ^ 21360127856 % pBig = 5793228649523 := mp_even h33 rfl (by norm_num [pBig])
  have h35 : 2 ^ 42720255713 % pBig = 10196342619705 := mp_odd h34 rfl (by norm_num [pBig])
  have h36 : 2 ^ 85440511426 % pBig = 6897406327979 := mp_even h35 rfl (by norm_num [pBig])
  have h37 : 2 ^ 170881022852 % pBig = 6093984638444 := mp_even h36 rfl (by norm_num [pBig])
  have h38 : 2 ^ 341762045704 % pBig = 5259039827727 := mp_even h37 rfl (by norm_num [pBig])
  have h39 : 2 ^ 683524091409 % pBig = 8226859624340 := mp_odd h38 rfl (by norm_num [pBig])
  have h40 : 2 ^ 1367048182819 % pBig = 9515315662704 := mp_odd h39 rfl (by norm_num [pBig])
  have h41 : 2 ^ 2734096365639 % pBig = 8094245862850 := mp_odd h40 rfl (by norm_num [pBig])
  have h42 : 2 ^ 5468192731278 % pBig = 10936385462556 := mp_even h41 rfl (by norm_num [pBig])
  exact h42

private lemma pBig_pow_q3 : 2 ^ 3645461820852 % pBig = 4853421085877 := by
  have h0 : 2 ^ 1 % pBig = 2 := by norm_num [pBig]
  have h1 : 2 ^ 3 % pBig = 8 := mp_odd h0 rfl (by norm_num [pBig])
  have h2 : 2 ^ 6 % pBig = 64 := mp_even h1 rfl (by norm_num [pBig])
  have h3 : 2 ^ 13 % pBig = 8192 := mp_odd h2 rfl (by norm_num [pBig])
  have h4 : 2 ^ 26 % pBig = 67108864 := mp_even h3 rfl (by norm_num [pBig])
  have h5 : 2 ^ 53 % pBig = 6554019056581 := mp_odd h4 rfl (by norm_num [pBig])
  have h6 : 2 ^ 106 % pBig = 9302152403590 := mp_even h5 rfl (by norm_num [pBig])
  have h7 : 2 ^ 212 % pBig = 1946850640844 := mp_even h6 rfl (by norm_num [pBig])
  have h8 : 2 ^ 424 % pBig = 970893354238 := mp_even h7 rfl (by norm_num [pBig])
  have h9 : 2 ^ 848 % pBig = 10311037197287 := mp_even h8 rfl (by norm_num [pBig])
  have h10 : 2 ^ 1697 % pBig = 8011057413095 := mp_odd h9 rfl (by norm_num [pBig])
  have h11 : 2 ^ 3395 % pBig = 2674476381161 := mp_odd h10 rfl (by norm_num [pBig])
  have h12 : 2 ^ 6790 % pBig = 8204526310312 := mp_even h11 rfl (by norm_num [pBig])
  have h13 : 2 ^ 13580 % pBig = 6992153699935 := mp_even h12 rfl (by norm_num [pBig])
  have h14 : 2 ^ 27160 % pBig = 7902248258322 := mp_even h13 rfl (by norm_num [pBig])
  have h15 : 2 ^ 54321 % pBig = 6320448497332 := mp_odd h14 rfl (by norm_num [pBig])
  have h16 : 2 ^ 108643 % pBig = 6068478934220 := mp_odd h15 rfl (by norm_num [pBig])
  have h17 : 2 ^ 217286 % pBig = 4616128501266 := mp_even h16 rfl (by norm_num [pBig])
  have h18 : 2 ^ 434572 % pBig = 2586834162766 := mp_even h17 rfl (by norm_num [pBig])
  have h19 : 2 ^ 869145 % pBig = 97081526879 := mp_odd h18 rfl (by norm_num [pBig])
  have h20 : 2 ^ 1738291 % pBig = 2949786855441 := mp_odd h19 rfl (by norm_num [pBig])
  have h21 : 2 ^ 3476583 % pBig = 235348030592 := mp_odd h20 rfl (by norm_num [pBig])
  have h22 : 2 ^ 6953166 % pBig = 4103505885677 := mp_even h21 rfl (by norm_num [pBig])
  have h23 : 2 ^ 13906333 % pBig = 9355003220068 := mp_odd h22 rfl (by norm_num [pBig])
  have h24 : 2 ^ 27812666 % pBig = 9644330907307 := mp_even h23 rfl (by norm_num [pBig])
  have h25 : 2 ^ 55625332 % pBig = 1692093423841 := mp_even h24 rfl (by norm_num [pBig])
  have h26 : 2 ^ 111250665 % pBig = 10318867139863 := mp_odd h25 rfl (by norm_num [pBig])
  have h27 : 2 ^ 222501331 % pBig = 9249208707700 := mp_odd h26 rfl (by norm_num [pBig])
  have h28 : 2 ^ 445002663 % pBig = 4340784103105 := mp_odd h27 rfl (by norm_num [pBig])
  have h29 : 2 ^ 890005327 % pBig = 9785385423701 := mp_odd h28 rfl (by norm_num [pBig])
  have h30 : 2 ^ 1780010654 % pBig = 5737753623231 := mp_even h29 rfl (by norm_num [pBig])
  have h31 : 2 ^ 3560021309 % pBig = 3216979578059 := mp_odd h30 rfl (by norm_num [pBig])
  have h32 : 2 ^ 7120042618 % pBig = 8556438871070 := mp_even h31 rfl (by norm_num [pBig])
  have h33 : 2 ^ 14240085237 % pBig = 6618494896771 := mp_odd h32 rfl (by norm_num [pBig])
  have h34 : 2 ^ 28480170475 % pBig = 10531058644838 := mp_odd h33 rfl (by norm_num [pBig])
  have h35 : 2 ^ 56960340950 % pBig = 10565047973727 := mp_even h34 rfl (by norm_num [pBig])
  have h36 : 2 ^ 113920681901 % pBig = 3929294594220 := mp_odd h35 rfl (by norm_num [pBig])
  have h37 : 2 ^ 227841363803 % pBig = 5916207406350 := mp_odd h36 rfl (by norm_num [pBig])
  have h38 : 2 ^ 455682727606 % pBig = 10043668865344 := mp_even h37 rfl (by norm_num [pBig])
  have h39 : 2 ^ 911365455213 % pBig = 1455391582546 := mp_odd h38 rfl (by norm_num [pBig])
  have h40 : 2 ^ 1822730910426 % pBig = 4853421085878 := mp_even h39 rfl (by norm_num [pBig])
  have h41 : 2 ^ 3645461820852 % pBig = 4853421085877 := mp_even h40 rfl (by norm_num [pBig])
  exact h41

private lemma pBig_pow_qbig : 2 ^ 972 % pBig = 633942321985 := by
  have h0 : 2 ^ 1 % pBig = 2 := by norm_num [pBig]
  have h1 : 2 ^ 3 % pBig = 8 := mp_odd h0 rfl (by norm_num [pBig])
  have h2 : 2 ^ 7 % pBig = 128 := mp_odd h1 rfl (by norm_num [pBig])
  have h3 : 2 ^ 15 % pBig = 32768 := mp_odd h2 rfl (by norm_num [pBig])
  have h4 : 2 ^ 30 % pBig = 1073741824 := mp_even h3 rfl (by norm_num [pBig])
  have h5 : 2 ^ 60 % pBig = 7749144088036 := mp_even h4 rfl (by norm_num [pBig])
  have h6 : 2 ^ 121 % pBig = 4930733910973 := mp_odd h5 rfl (by norm_num [pBig])
  have h7 : 2 ^ 243 % pBig = 8975139889535 := mp_odd h6 rfl (by norm_num [pBig])
  have h8 : 2 ^ 486 % pBig = 1614783465986 := mp_even h7 rfl (by norm_num [pBig])
  have h9 : 2 ^ 972 % pBig = 633942321985 := mp_even h8 rfl (by norm_num [pBig])
  exact h9

private lemma pBig_prime : Nat.Prime pBig := by
  refine lucas_primality pBig (2 : ZMod pBig) ?_ (fun q hq hd => ?_)
  · have hmod : 2 ^ (pBig - 1) % pBig = 1 :=
      mp_even pBig_pow_q2 (by norm_num [pBig]) (by norm_num [pBig])
    have h1 : (2 : ZMod pBig) ^ (pBig - 1) = ((2 ^ (pBig - 1) % pBig : ℕ) : ZMod pBig) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
    rw [h1, hmod]; simp
  · have hprod : 2 ^ 2 * 3 ^ 5 * 11251425373 = pBig - 1 := by norm_num [pBig]
    rw [← hprod] at hd
    have hnot : ∀ e r, 2 ^ e % pBig = r → 1 < r → r < pBig → (2 : ZMod pBig) ^ e ≠ 1 := by
      intro e r hr hgt hlt hc
      have h1 : ((r : ℕ) : ZMod pBig) = 1 := by
        rwa [← hr, ZMod.natCast_mod, Nat.cast_pow]
      have hdv : pBig ∣ r - 1 := by
        have : ((r - 1 : ℕ) : ZMod pBig) = 0 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), h1]; simp
        exact (ZMod.natCast_eq_zero_iff _ _).mp this
      have := Nat.le_of_dvd (by omega) hdv
      omega
    rcases (hq.prime.dvd_mul.mp hd) with h23 | hbig
    · rcases (hq.prime.dvd_mul.mp h23) with h2 | h3
      · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        rw [hq2, show (pBig - 1) / 2 = 5468192731278 by norm_num [pBig]]
        exact hnot 5468192731278 10936385462556 pBig_pow_q2 (by norm_num) (by norm_num [pBig])
      · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)
        rw [hq3, show (pBig - 1) / 3 = 3645461820852 by norm_num [pBig]]
        exact hnot 3645461820852 4853421085877 pBig_pow_q3 (by norm_num) (by norm_num [pBig])
    · have hqb : q = 11251425373 := (Nat.prime_dvd_prime_iff_eq hq p11251425373_prime).mp hbig
      rw [hqb, show (pBig - 1) / 11251425373 = 972 by norm_num [pBig]]
      exact hnot 972 633942321985 pBig_pow_qbig (by norm_num) (by norm_num [pBig])

/- Subset-sum coverage via Brown's criterion -/

private def Cov (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ T ⊆ S, ∑ d ∈ T, d = x

private def GoodCov (S : Finset ℕ) (U0 : ℕ) : Prop :=
  Cov S 0 ∧ Cov S 1 ∧ Cov S 3 ∧ Cov S 4 ∧ ∀ x, 7 ≤ x → x ≤ U0 → Cov S x

private def canSumList : List ℕ → ℕ → Bool
  | [], x => x == 0
  | d :: ds, x => canSumList ds x || (d ≤ x && canSumList ds (x - d))

private lemma cov_of_canSumList {ds : List ℕ} (hnd : ds.Nodup) {x : ℕ}
    (h : canSumList ds x = true) : Cov ds.toFinset x := by
  induction ds generalizing x with
  | nil =>
    simp only [canSumList, beq_iff_eq] at h
    subst h
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons d ds ih =>
    have ⟨hd_not, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [canSumList, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h0 | ⟨hle, h1⟩
    · obtain ⟨T, hT, hs⟩ := ih hnd' h0
      exact ⟨T, hT.trans (by
        intro y hy
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hy))), hs⟩
    · obtain ⟨T, hT, hs⟩ := ih hnd' h1
      have hdT : d ∉ T := fun hm => hd_not (List.mem_toFinset.mp (hT hm))
      refine ⟨insert d T, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT hy')))
      · rw [Finset.sum_insert hdT, hs]; omega

private lemma goodCov_insert {S : Finset ℕ} {pref d : ℕ}
    (hS : GoodCov S (pref - 7)) (hd_not : d ∉ S)
    (hd_lo : 7 ≤ d) (hd_hi : d + 14 ≤ pref) :
    GoodCov (insert d S) (pref + d - 7) := by
  have sub_cov {x : ℕ} (hx : Cov S x) : Cov (insert d S) x := by
    obtain ⟨T, hT, hs⟩ := hx
    exact ⟨T, hT.trans (Finset.subset_insert d S), hs⟩
  refine ⟨sub_cov hS.1, sub_cov hS.2.1, sub_cov hS.2.2.1, sub_cov hS.2.2.2.1, ?_⟩
  intro x hx7 hxhi
  by_cases hle : x ≤ pref - 7
  · exact sub_cov (hS.2.2.2.2 x hx7 hle)
  · have hxd_lo : 7 ≤ x - d := by omega
    have hxd_hi : x - d ≤ pref - 7 := by omega
    obtain ⟨T, hT, hs⟩ := hS.2.2.2.2 (x - d) hxd_lo hxd_hi
    have hdT : d ∉ T := fun hm => hd_not (hT hm)
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert hdT, hs]; omega

private def checkTail (pref : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (7 ≤ d && d + 14 ≤ pref) && checkTail (pref + d) ds

private lemma goodCov_fold {base tail : List ℕ}
    (hnd : (tail ++ base).Nodup)
    (hbase : GoodCov base.toFinset (base.sum - 7))
    (htail : checkTail base.sum tail = true) :
    GoodCov (tail ++ base).toFinset (base.sum + tail.sum - 7) := by
  induction tail generalizing base with
  | nil =>
    simpa using hbase
  | cons d ds ih =>
    have hnd_eq : (ds ++ d :: base).Nodup := by
      have : (d :: ds ++ base).Perm (ds ++ d :: base) := by
        simpa using (List.perm_middle (l₁ := ds) (a := d) (l₂ := base)).symm
      exact this.nodup_iff.mp hnd
    have hnd_sub : (d :: base).Nodup := (List.nodup_append.mp hnd_eq).2.1
    have hd_not : d ∉ base.toFinset := fun hm =>
      (List.nodup_cons.mp hnd_sub).1 (List.mem_toFinset.mp hm)
    simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq] at htail
    have hstep : GoodCov (d :: base).toFinset ((d :: base).sum - 7) := by
      have heq : (d :: base).toFinset = insert d base.toFinset := by ext y; simp
      rw [heq]
      have hsum : (d :: base).sum = base.sum + d := by simp [Nat.add_comm]
      rw [hsum]
      exact goodCov_insert hbase hd_not htail.1.1 htail.1.2
    have hres := ih hnd_eq hstep (by
      have hsum : (d :: base).sum = base.sum + d := by simp [Nat.add_comm]
      rw [hsum]; exact htail.2)
    have hfinset : (ds ++ d :: base).toFinset = (d :: ds ++ base).toFinset := by
      ext y; simp
    have hsum_eq : (d :: base).sum + ds.sum - 7 = base.sum + (d :: ds).sum - 7 := by
      simp only [List.sum_cons]; omega
    rwa [hfinset, hsum_eq] at hres

private def base7 : List ℕ := [1, 3, 7, 9, 11, 19, 21]
private def tail104 : List ℕ := [27, 33, 57, 61, 63, 77, 81, 99, 133, 171, 183, 189, 209, 231, 243, 297, 399, 427, 513, 549, 567, 627, 671, 693, 729, 891, 1159, 1197, 1281, 1463, 1539, 1647, 1701, 1881, 2013, 2079, 2673, 3477, 3591, 3843, 4389, 4617, 4697, 4941, 5103, 5643, 6039, 6237, 8019, 8113, 10431, 10773, 11529, 12749, 13167, 13851, 14091, 14823, 16929, 18117, 18711, 24339, 31293, 32319, 34587, 38247, 39501, 42273, 44469, 50787, 54351, 56133, 73017, 89243, 93879, 96957, 103761, 114741, 118503, 126819, 152361, 163053, 219051, 267729, 281637, 311283, 344223, 355509, 380457, 489159, 657153, 803187, 844911, 1032669, 1066527, 1141371, 1971459, 2409561, 3098007, 3424113, 5914377, 7228683, 9294021, 21686049]
private def allB : List ℕ := tail104 ++ base7

private lemma base7_good : GoodCov base7.toFinset 64 := by
  have hnd : base7.Nodup := by decide
  refine ⟨cov_of_canSumList hnd (by decide),
    cov_of_canSumList hnd (by decide),
    cov_of_canSumList hnd (by decide),
    cov_of_canSumList hnd (by decide), ?_⟩
  intro x hx7 hx64
  have hall : (List.range 58).all (fun i => canSumList base7 (i + 7)) = true := by decide
  have hmem : x - 7 ∈ List.range 58 := List.mem_range.mpr (by omega)
  have hok := List.all_eq_true.mp hall (x - 7) hmem
  rw [show x - 7 + 7 = x by omega] at hok
  exact cov_of_canSumList hnd hok

private lemma D0_good : GoodCov allB.toFinset U := by
  have hnd : (tail104 ++ base7).Nodup := by decide
  have hbase : GoodCov base7.toFinset (base7.sum - 7) := by
    have : base7.sum - 7 = 64 := by decide
    rw [this]; exact base7_good
  have htail : checkTail base7.sum tail104 = true := by decide
  have h := goodCov_fold hnd hbase htail
  have hsum : base7.sum + tail104.sum - 7 = U := by decide
  rwa [hsum] at h

private lemma allB_dvd_lt : ∀ d ∈ allB, d ∣ B ∧ d < B := by decide

private lemma goodCov_union_mul {S T : Finset ℕ} {m U1 U2 : ℕ}
    (hS : GoodCov S U1) (hT : GoodCov T U2)
    (hdisj : Disjoint S (T.image (m * ·)))
    (hm_lo : 6 ≤ m) (hm_hi : 3 * m + 6 ≤ U1) (hU2 : 8 ≤ U2) :
    GoodCov (S ∪ T.image (m * ·)) (m * U2 + U1) := by
  have hsubS : ∀ x, Cov S x → Cov (S ∪ T.image (m * ·)) x := fun x ⟨A, hA, hs⟩ =>
    ⟨A, hA.trans Finset.subset_union_left, hs⟩
  have hcomb : ∀ a b, Cov T a → Cov S b → Cov (S ∪ T.image (m * ·)) (m * a + b) := by
    intro a b ⟨A, hA, hsA⟩ ⟨C, hC, hsC⟩
    have hdisj' : Disjoint C (A.image (m * ·)) :=
      hdisj.mono hC (Finset.image_subset_image hA)
    refine ⟨C ∪ A.image (m * ·),
      Finset.union_subset_union hC (Finset.image_subset_image hA), ?_⟩
    rw [Finset.sum_union hdisj', Finset.sum_image (by
      intro x _ y _ hxy; exact Nat.eq_of_mul_eq_mul_left (by omega) hxy),
      ← Finset.mul_sum, hsA, hsC, Nat.add_comm]
  have hcovT : ∀ k, k ≤ U2 → k ≠ 2 → k ≠ 5 → k ≠ 6 → Cov T k := by
    intro k hk h2 h5 h6
    match k with
    | 0 => exact hT.1
    | 1 => exact hT.2.1
    | 2 => exact absurd rfl h2
    | 3 => exact hT.2.2.1
    | 4 => exact hT.2.2.2.1
    | 5 => exact absurd rfl h5
    | 6 => exact absurd rfl h6
    | k' + 7 => exact hT.2.2.2.2 (k' + 7) (by omega) hk
  refine ⟨hsubS 0 hS.1, hsubS 1 hS.2.1, hsubS 3 hS.2.2.1, hsubS 4 hS.2.2.2.1, ?_⟩
  intro x hx7 hxhi
  by_cases h1 : x ≤ U1
  · exact hsubS x (hS.2.2.2.2 x hx7 h1)
  · by_cases h2 : x ≤ m * U2
    · let k := (x - 7) / m
      let r := (x - 7) % m
      have hkr : m * k + r = x - 7 := Nat.div_add_mod (x - 7) m
      have hr : r < m := Nat.mod_lt (x - 7) (by omega)
      have hk_le : k ≤ U2 := Nat.le_of_mul_le_mul_left (by omega : m * k ≤ m * U2) (by omega)
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkp
        · rw [hk0, mul_zero, zero_add] at hkr; omega
        · exact hkp
      by_cases hke2 : k = 2
      · have hmk : m * 2 = m + m := by ring
        rw [hke2, hmk] at hkr
        have := hcomb 1 (m + r + 7) hT.2.1 (hS.2.2.2.2 (m + r + 7) (by omega) (by omega))
        rwa [show m * 1 + (m + r + 7) = x by omega] at this
      · by_cases hke5 : k = 5
        · have hmk : m * 5 = 5 * m := by ring
          rw [hke5, hmk] at hkr
          have := hcomb 4 (m + r + 7) hT.2.2.2.1 (hS.2.2.2.2 (m + r + 7) (by omega) (by omega))
          rwa [show m * 4 + (m + r + 7) = x by omega] at this
        · by_cases hke6 : k = 6
          · have hmk : m * 6 = 6 * m := by ring
            rw [hke6, hmk] at hkr
            have := hcomb 4 (2 * m + r + 7) hT.2.2.2.1
              (hS.2.2.2.2 (2 * m + r + 7) (by omega) (by omega))
            rwa [show m * 4 + (2 * m + r + 7) = x by omega] at this
          · have := hcomb k (r + 7) (hcovT k hk_le hke2 hke5 hke6)
              (hS.2.2.2.2 (r + 7) (by omega) (by omega))
            rwa [show m * k + (r + 7) = x by omega] at this
    · by_cases h3 : m * U2 + 7 ≤ x
      · have := hcomb U2 (x - m * U2) (hT.2.2.2.2 U2 (by omega) le_rfl)
          (hS.2.2.2.2 (x - m * U2) (by omega) (by omega))
        rwa [show m * U2 + (x - m * U2) = x by omega] at this
      · have hstep : m * (U2 - 1) + m = m * U2 := by
          have : (U2 - 1) + 1 = U2 := by omega
          rw [← mul_add_one, this]
        have := hcomb (U2 - 1) (x - m * (U2 - 1))
          (hcovT (U2 - 1) (by omega) (by omega) (by omega) (by omega))
          (hS.2.2.2.2 (x - m * (U2 - 1)) (by omega) (by
            have hle1 : x - m * (U2 - 1) ≤ m + 6 := by omega
            omega))
        rwa [show m * (U2 - 1) + (x - m * (U2 - 1)) = x by omega] at this

private lemma cov_mono {S T : Finset ℕ} {x : ℕ} (hsub : S ⊆ T) (h : Cov S x) : Cov T x := by
  obtain ⟨A, hA, hs⟩ := h
  exact ⟨A, hA.trans hsub, hs⟩

/- Ruling out `e = 6` -/

private lemma no_e6_11 {q1 q2 : ℕ} (hq1 : 24381 ≤ q1) (hq2 : q1 + 2 ≤ q2)
    (heq : sB * ((q1 + 1) * (q2 + 1)) = 2 * B * (q1 * q2) + 6) : False := by
  have h1 : a6 * ((q1 + 1) * (q2 + 1)) = c6 * (q1 * q2) + 1 := by
    have hs : sB = 6 * a6 := by norm_num [sB, a6]
    have hb : 2 * B = 6 * c6 := by norm_num [B, c6]
    rw [hs, hb, mul_assoc 6 a6, mul_assoc 6 c6] at heq
    have h6 : 6 * (a6 * ((q1 + 1) * (q2 + 1))) = 6 * (c6 * (q1 * q2) + 1) := by
      simpa [mul_add] using heq
    exact Nat.eq_of_mul_eq_mul_left (by decide) h6
  set d1 := 929 * q1 - a6
  set d2 := 929 * q2 - a6
  have hq1_lb : a6 + 964829 ≤ 929 * q1 := by dsimp [a6]; omega
  have hq2_lb : 929 * q1 ≤ 929 * q2 := Nat.mul_le_mul_left 929 (by omega)
  have hd1_lb : 964829 ≤ d1 := by dsimp [d1]; omega
  have hd12 : d1 ≤ d2 := by dsimp [d1, d2]; omega
  have hprod : d1 * d2 = 43 * pBig := by
    have hz : ((d1 : ℤ) * (d2 : ℤ)) = (43 : ℤ) * (pBig : ℤ) := by
      have hd1_le : a6 ≤ 929 * q1 := by norm_num [a6]; omega
      have hd2_le : a6 ≤ 929 * q2 := by norm_num [a6]; omega
      have hd1z : (d1 : ℤ) = 929 * (q1 : ℤ) - (a6 : ℤ) := by
        dsimp [d1]; rw [Nat.cast_sub hd1_le]; push_cast; rfl
      have hd2z : (d2 : ℤ) = 929 * (q2 : ℤ) - (a6 : ℤ) := by
        dsimp [d2]; rw [Nat.cast_sub hd2_le]; push_cast; rfl
      have h1z : (a6 : ℤ) * (((q1 : ℤ) + 1) * ((q2 : ℤ) + 1)) =
          (c6 : ℤ) * ((q1 : ℤ) * (q2 : ℤ)) + 1 := by exact_mod_cast h1
      rw [hd1z, hd2z]
      dsimp [a6, c6, pBig] at h1z ⊢
      linarith
    exact_mod_cast hz
  have hsq : d1 * d1 ≤ 43 * pBig :=
    (Nat.mul_le_mul_left d1 hd12).trans_eq hprod
  have hdvd : d1 ∣ 43 * pBig := ⟨d2, hprod.symm⟩
  have hcases : d1 = 1 ∨ d1 = 43 ∨ d1 = pBig ∨ d1 = 43 * pBig := by
    by_cases h43 : 43 ∣ d1
    · obtain ⟨k, hk⟩ := h43
      have hk_dvd : k ∣ pBig := by
        rw [hk] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 43) hdvd
      rcases (Nat.dvd_prime pBig_prime).mp hk_dvd with hk1 | hkp
      · right; left; rw [hk, hk1, mul_one]
      · right; right; right; rw [hk, hkp]
    · have hc : d1.Coprime 43 := (p43_prime.coprime_iff_not_dvd.mpr h43).symm
      have hp_dvd : d1 ∣ pBig := hc.dvd_of_dvd_mul_left hdvd
      rcases (Nat.dvd_prime pBig_prime).mp hp_dvd with hd1 | hdp
      · left; exact hd1
      · right; right; left; exact hdp
  rcases hcases with h | h | h | h
  · omega
  · omega
  · rw [h] at hsq
    have hgt : 43 * pBig < pBig * pBig := Nat.mul_lt_mul_of_pos_right (by norm_num [pBig]) (by norm_num [pBig])
    exact absurd hsq (not_le.mpr hgt)
  · rw [h] at hsq
    have hgt : 43 * pBig < (43 * pBig) * (43 * pBig) := by
      have hp : 2 ≤ 43 * pBig := by norm_num [pBig]
      exact lt_mul_of_one_lt_right (by omega) (by omega)
    exact absurd hsq (not_le.mpr hgt)

private def checkE6Quad (q : ℕ) : Bool :=
  let num := a6 * (q * q + q + 1) - 1
  let den := c6 * (q * q) - a6 * (q * q + q + 1)
  decide (0 < den) && !(num % den == 0)

private def checkAllQuad : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | d + 1, lo, len =>
    if len == 0 then true
    else if len == 1 then checkE6Quad lo
    else
      let h := len / 2
      checkAllQuad d lo h && checkAllQuad d (lo + h) (len - h)

private lemma checkAllQuad_spec : ∀ (d lo len : ℕ),
    checkAllQuad d lo len = true → ∀ q, lo ≤ q → q < lo + len → checkE6Quad q = true
  | 0, _, _, h, _, _, _ => by simp [checkAllQuad] at h
  | d + 1, lo, len, h, q, hlo, hhi => by
    unfold checkAllQuad at h
    by_cases h0 : len = 0
    · omega
    · by_cases h1 : len = 1
      · have hq : q = lo := by omega
        subst hq
        simpa [h0, h1] using h
      · have h0b : (len == 0) = false := by simp [h0]
        have h1b : (len == 1) = false := by simp [h1]
        rw [h0b, h1b] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hlt : q < lo + len / 2
        · exact checkAllQuad_spec d lo (len / 2) h.1 q hlo hlt
        · exact checkAllQuad_spec d (lo + len / 2) (len - len / 2) h.2 q (by omega) (by omega)

private lemma no_e6_quad_step {q r : ℕ} (hq_lo : 24381 ≤ q)
    (hok : checkE6Quad q = true)
    (h1 : a6 * ((q * q + q + 1) * (r + 1)) = c6 * (q * q * r) + 1) : False := by
  simp only [checkE6Quad, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne] at hok
  have hle_den : a6 * (q * q + q + 1) ≤ c6 * (q * q) := by
    have hq_sq : a6 * (q + 1) ≤ 929 * (q * q) := by
      have hA : 24381 * q ≤ q * q := Nat.mul_le_mul_right q hq_lo
      have hB : a6 * (q + 1) ≤ 929 * (24381 * q) := by
        have h1' : a6 * (q + 1) = a6 * q + a6 := by ring
        have h2' : a6 ≤ 900 * q := by
          have : a6 ≤ 900 * 24381 := by norm_num [a6]
          exact this.trans (Nat.mul_le_mul_left 900 hq_lo)
        calc a6 * (q + 1) = a6 * q + a6 := h1'
          _ ≤ a6 * q + 900 * q := Nat.add_le_add_left h2' _
          _ = (a6 + 900) * q := by ring
          _ ≤ (929 * 24381) * q := Nat.mul_le_mul_right q (by norm_num [a6])
          _ = 929 * (24381 * q) := by ring
      exact hB.trans (Nat.mul_le_mul_left 929 hA)
    have hsum : c6 * (q * q) = a6 * (q * q) + 929 * (q * q) := by
      rw [show c6 = a6 + 929 by norm_num [a6, c6]]; ring
    have hexp : a6 * (q * q + q + 1) = a6 * (q * q) + a6 * (q + 1) := by ring
    omega
  have hle_num : 1 ≤ a6 * (q * q + q + 1) :=
    Nat.mul_pos (by norm_num [a6]) (Nat.succ_pos _)
  have hmul : (c6 * (q * q) - a6 * (q * q + q + 1)) * r =
      a6 * (q * q + q + 1) - 1 := by
    zify [hle_den, hle_num]
    have h1z : (a6 : ℤ) * (((q : ℤ) * q + q + 1) * (r + 1)) =
        (c6 : ℤ) * (q * q * r) + 1 := by exact_mod_cast h1
    linarith
  have hdvd : (c6 * (q * q) - a6 * (q * q + q + 1)) ∣ (a6 * (q * q + q + 1) - 1) :=
    ⟨r, hmul.symm⟩
  exact hok.2 (Nat.mod_eq_zero_of_dvd hdvd)

private lemma no_e6_21 {q1 q2 : ℕ} (hlo : 24381 ≤ q1) (hhi : q1 ≤ 24863)
    (heq : sB * ((q1 ^ 2 + q1 + 1) * (q2 + 1)) = 2 * B * (q1 ^ 2 * q2) + 6) : False := by
  have h1 : a6 * ((q1 * q1 + q1 + 1) * (q2 + 1)) = c6 * (q1 * q1 * q2) + 1 := by
    have hs : sB = 6 * a6 := by norm_num [sB, a6]
    have hb : 2 * B = 6 * c6 := by norm_num [B, c6]
    rw [sq, hs, hb] at heq
    rw [mul_assoc 6 a6, mul_assoc 6 c6] at heq
    have h6 : 6 * (a6 * ((q1 * q1 + q1 + 1) * (q2 + 1))) = 6 * (c6 * (q1 * q1 * q2) + 1) := by
      simpa [mul_add] using heq
    exact Nat.eq_of_mul_eq_mul_left (by decide) h6
  have hall : checkAllQuad 10 24381 483 = true := by decide
  exact no_e6_quad_step hlo (checkAllQuad_spec 10 24381 483 hall q1 hlo (by omega)) h1

private lemma no_e6_12 {q1 q2 : ℕ} (hlo : 24383 ≤ q2) (hhi : q2 ≤ 25108)
    (heq : sB * ((q1 + 1) * (q2 ^ 2 + q2 + 1)) = 2 * B * (q1 * q2 ^ 2) + 6) : False := by
  have h1 : a6 * ((q2 * q2 + q2 + 1) * (q1 + 1)) = c6 * (q2 * q2 * q1) + 1 := by
    have heq' : sB * ((q2 ^ 2 + q2 + 1) * (q1 + 1)) = 2 * B * (q2 ^ 2 * q1) + 6 := by
      rw [mul_comm (q1 + 1) (q2 ^ 2 + q2 + 1), mul_comm q1 (q2 ^ 2)] at heq; exact heq
    have hs : sB = 6 * a6 := by norm_num [sB, a6]
    have hb : 2 * B = 6 * c6 := by norm_num [B, c6]
    rw [sq, hs, hb] at heq'
    rw [mul_assoc 6 a6, mul_assoc 6 c6] at heq'
    have h6 : 6 * (a6 * ((q2 * q2 + q2 + 1) * (q1 + 1))) = 6 * (c6 * (q2 * q2 * q1) + 1) := by
      simpa [mul_add] using heq'
    exact Nat.eq_of_mul_eq_mul_left (by decide) h6
  have hall : checkAllQuad 11 24383 726 = true := by decide
  exact no_e6_quad_step (by omega) (checkAllQuad_spec 11 24383 726 hall q2 hlo (by omega)) h1

/- Arithmetic helpers -/

private lemma sigma_B : σ 1 B = sB := by
  have hB : B = 3 ^ 6 * (7 ^ 1 * (11 ^ 1 * (19 ^ 1 * 61 ^ 1))) := by norm_num [B]
  rw [hB,
      isMultiplicative_sigma.map_mul_of_coprime (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 61)]
  norm_num [Finset.sum_range_succ, sB]

private lemma sigma_prime_pow_bound {q e : ℕ} (hq : q.Prime) :
    (q - 1) * σ 1 (q ^ e) < q * q ^ e := by
  rw [sigma_one_apply_prime_pow hq]
  have hind : ∀ k : ℕ, (q - 1) * (∑ i ∈ Finset.range (k + 1), q ^ i) + 1 = q ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      have := hq.two_le; simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ q (k + 1)]
      have hq1 : 1 ≤ q := hq.pos
      zify [hq1] at ih ⊢
      linarith
  have h0 := hind e
  rw [pow_succ'] at h0
  omega

private lemma coprime_B_of_ge {q : ℕ} (hq : q.Prime) (hge : 24381 ≤ q) :
    B.Coprime q := by
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hd
  have : B = 3 ^ 6 * 7 * 11 * 19 * 61 := by norm_num [B]
  rw [this] at hd
  rcases hq.dvd_mul.mp hd with h | h61
  · rcases hq.dvd_mul.mp h with h | h19
    · rcases hq.dvd_mul.mp h with h | h11
      · rcases hq.dvd_mul.mp h with h3 | h7
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3); omega
        · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h7; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq p11_prime).mp h11; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 19)).mp h19; omega
  · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 61)).mp h61; omega

private lemma not_weird_of_cov {n e : ℕ} (hnpos : 0 < n) (hsig : σ 1 n = 2 * n + e)
    (hcov : Cov n.properDivisors e) (hweird : n.Weird) : False := by
  obtain ⟨T, hT, hsumT⟩ := hcov
  have hsum_all : ∑ d ∈ n.properDivisors, d = n + e := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply] at hsig
    omega
  have hcomp : ∑ d ∈ n.properDivisors \ T, d = n := by
    have h := Finset.sum_sdiff hT (f := fun d : ℕ => d)
    omega
  exact hweird.2 ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, hcomp⟩

private lemma close_case {q1 e1 q2 e2 : ℕ}
    (hq1_ge : 24381 ≤ q1) (hq2_ge : q1 + 2 ≤ q2)
    (hq1_pr : q1.Prime) (hq2_pr : q2.Prime)
    (he1 : 0 < e1) (he2 : 0 < e2)
    (hlt : B * (q1 ^ e1 * q2 ^ e2) < 10 ^ 21)
    (hweird : (B * (q1 ^ e1 * q2 ^ e2)).Weird) : False := by
  set n := B * (q1 ^ e1 * q2 ^ e2)
  have hBpos : 0 < B := by norm_num [B]
  have hq1p : 0 < q1 := hq1_pr.pos
  have hq2p : 0 < q2 := hq2_pr.pos
  have hnpos : 0 < n := Nat.mul_pos hBpos (Nat.mul_pos (pow_pos hq1p _) (pow_pos hq2p _))
  have hcop1 : B.Coprime (q1 ^ e1) := (coprime_B_of_ge hq1_pr hq1_ge).pow_right e1
  have hcop2 : B.Coprime (q2 ^ e2) := (coprime_B_of_ge hq2_pr (by omega)).pow_right e2
  have hcop12 : (q1 ^ e1).Coprime (q2 ^ e2) :=
    ((Nat.coprime_primes hq1_pr hq2_pr).mpr (by omega)).pow e1 e2
  have hcopB : B.Coprime (q1 ^ e1 * q2 ^ e2) := hcop1.mul_right hcop2
  have hsig : σ 1 n = sB * (σ 1 (q1 ^ e1) * σ 1 (q2 ^ e2)) := by
    dsimp [n]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcopB,
        isMultiplicative_sigma.map_mul_of_coprime hcop12, sigma_B]
  -- Abundance bound
  have hab : 2 * n < σ 1 n := by
    have := Nat.abundant_iff_sum_divisors.mp hweird.1
    simpa [sigma_one_apply] using this
  -- Upper bounds on q1, q2 from σ(q^e)/q^e < q/(q-1)
  have hrat : 2 * B * ((q1 - 1) * (q2 - 1)) < sB * (q1 * q2) := by
    have h1 := sigma_prime_pow_bound (e := e1) hq1_pr
    have h2 := sigma_prime_pow_bound (e := e2) hq2_pr
    have hm := Nat.mul_lt_mul'' h1 h2
    have hs1 : (q1 - 1) * (q2 - 1) * (σ 1 (q1 ^ e1) * σ 1 (q2 ^ e2)) <
        q1 * q2 * (q1 ^ e1 * q2 ^ e2) := by
      calc (q1 - 1) * (q2 - 1) * (σ 1 (q1 ^ e1) * σ 1 (q2 ^ e2))
          = ((q1 - 1) * σ 1 (q1 ^ e1)) * ((q2 - 1) * σ 1 (q2 ^ e2)) := by ring
        _ < (q1 * q1 ^ e1) * (q2 * q2 ^ e2) := hm
        _ = q1 * q2 * (q1 ^ e1 * q2 ^ e2) := by ring
    have hmul_ab : 2 * B * ((q1 - 1) * (q2 - 1)) * (q1 ^ e1 * q2 ^ e2) <
        sB * (q1 * q2) * (q1 ^ e1 * q2 ^ e2) := by
      calc 2 * B * ((q1 - 1) * (q2 - 1)) * (q1 ^ e1 * q2 ^ e2)
          = ((q1 - 1) * (q2 - 1)) * (2 * n) := by dsimp [n]; ring
        _ < ((q1 - 1) * (q2 - 1)) * (sB * (σ 1 (q1 ^ e1) * σ 1 (q2 ^ e2))) := by
            rw [← hsig]; exact Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by omega) (by omega))
        _ = sB * (((q1 - 1) * (q2 - 1)) * (σ 1 (q1 ^ e1) * σ 1 (q2 ^ e2))) := by ring
        _ < sB * (q1 * q2 * (q1 ^ e1 * q2 ^ e2)) :=
            Nat.mul_lt_mul_of_pos_left hs1 (by norm_num [sB])
        _ = sB * (q1 * q2) * (q1 ^ e1 * q2 ^ e2) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul_ab
  have hq1_hi : q1 ≤ 46686 := by
    by_contra hgt
    have h1 : 46687 ≤ q1 := by omega
    have h2 : q1 ≤ q2 := by omega
    have hcross : (q1 - 1) * q2 ≤ q1 * (q2 - 1) := by
      zify [show 1 ≤ q1 by omega, show 1 ≤ q2 by omega]; nlinarith
    have hsq : 2 * B * (q1 - 1) * (q1 - 1) * q2 < sB * q1 * q1 * q2 := by
      calc 2 * B * (q1 - 1) * (q1 - 1) * q2
          = 2 * B * (q1 - 1) * ((q1 - 1) * q2) := by ring
        _ ≤ 2 * B * (q1 - 1) * (q1 * (q2 - 1)) := Nat.mul_le_mul_left _ hcross
        _ = q1 * (2 * B * ((q1 - 1) * (q2 - 1))) := by ring
        _ < q1 * (sB * (q1 * q2)) := Nat.mul_lt_mul_of_pos_left hrat hq1p
        _ = sB * q1 * q1 * q2 := by ring
    have hsq' : 2 * B * (q1 - 1) * (q1 - 1) < sB * q1 * q1 :=
      Nat.lt_of_mul_lt_mul_right hsq
    zify [show 1 ≤ q1 by omega] at hsq'
    dsimp [B, sB] at hsq'
    nlinarith
  have hq2_hi : q2 ≤ 548506 := by
    by_contra hgt
    have h1 : 548507 ≤ q2 := by omega
    have hcross : 24380 * q1 ≤ 24381 * (q1 - 1) := by
      zify [show 1 ≤ q1 by omega]; nlinarith
    have hlin : 2 * B * 24380 * (q2 - 1) * q1 < sB * 24381 * q2 * q1 := by
      calc 2 * B * 24380 * (q2 - 1) * q1
          = 2 * B * (q2 - 1) * (24380 * q1) := by ring
        _ ≤ 2 * B * (q2 - 1) * (24381 * (q1 - 1)) := Nat.mul_le_mul_left _ hcross
        _ = 24381 * (2 * B * ((q1 - 1) * (q2 - 1))) := by ring
        _ < 24381 * (sB * (q1 * q2)) := Nat.mul_lt_mul_of_pos_left hrat (by decide)
        _ = sB * 24381 * q2 * q1 := by ring
    have hlin' : 2 * B * 24380 * (q2 - 1) < sB * 24381 * q2 :=
      Nat.lt_of_mul_lt_mul_right hlin
    zify [show 1 ≤ q2 by omega] at hlin'
    dsimp [B, sB] at hlin'
    nlinarith
  -- Exponent restriction: (e1, e2) ∈ {(1,1), (2,1), (1,2)}
  have he_cases : (e1 = 1 ∧ e2 = 1) ∨ (e1 = 2 ∧ e2 = 1) ∨ (e1 = 1 ∧ e2 = 2) := by
    have hPmax : q1 ^ e1 * q2 ^ e2 ≤ 15370865081663 := by
      have hb : (10 : ℕ) ^ 21 ≤ B * 15370865081664 := by norm_num [B]
      have h1 : B * (q1 ^ e1 * q2 ^ e2) < B * 15370865081664 := lt_of_lt_of_le hlt hb
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h1)
    have he1_le : e1 ≤ 2 := by
      by_contra h3
      have h1 : 24381 ^ 3 ≤ q1 ^ e1 :=
        (Nat.pow_le_pow_left hq1_ge 3).trans (Nat.pow_le_pow_right hq1p (by omega))
      have h2 : 24383 ≤ q2 ^ e2 :=
        (show 24383 ≤ q2 by omega).trans (Nat.le_self_pow (by omega : e2 ≠ 0) q2)
      have hmul : 24381 ^ 3 * 24383 ≤ q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul h1 h2
      have hgt : 15370865081663 < 24381 ^ 3 * 24383 := by norm_num
      exact absurd (lt_of_lt_of_le hgt hmul) (not_lt.mpr hPmax)
    have he2_le : e2 ≤ 2 := by
      by_contra h3
      have h1 : 24381 ≤ q1 ^ e1 := hq1_ge.trans (Nat.le_self_pow (by omega : e1 ≠ 0) q1)
      have h2 : 24383 ^ 3 ≤ q2 ^ e2 :=
        (Nat.pow_le_pow_left (by omega : 24383 ≤ q2) 3).trans
          (Nat.pow_le_pow_right hq2p (by omega))
      have hmul : 24381 * 24383 ^ 3 ≤ q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul h1 h2
      have hgt : 15370865081663 < 24381 * 24383 ^ 3 := by norm_num
      exact absurd (lt_of_lt_of_le hgt hmul) (not_lt.mpr hPmax)
    have hnot22 : ¬ (e1 = 2 ∧ e2 = 2) := by
      rintro ⟨rfl, rfl⟩
      have h1 : 24381 ^ 2 ≤ q1 ^ 2 := Nat.pow_le_pow_left hq1_ge 2
      have h2 : 24383 ^ 2 ≤ q2 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hmul : 24381 ^ 2 * 24383 ^ 2 ≤ q1 ^ 2 * q2 ^ 2 := Nat.mul_le_mul h1 h2
      have hgt : 15370865081663 < 24381 ^ 2 * 24383 ^ 2 := by norm_num
      exact absurd (lt_of_lt_of_le hgt hmul) (not_lt.mpr hPmax)
    omega
  -- Common excess e = σ(n) - 2*n is a positive multiple of 6
  set e := σ 1 n - 2 * n
  have he_eq : σ 1 n = 2 * n + e := by omega
  have he_pos : 0 < e := by omega
  have h6_dvd_e : 6 ∣ e := by
    have h6s : 6 ∣ σ 1 n := by rw [hsig]; exact dvd_mul_of_dvd_left (by decide : 6 ∣ sB) _
    have h6n' : 6 ∣ 2 * n := by
      dsimp [n]
      have : 2 * B = 6 * 21686049 := by norm_num [B]
      rw [← mul_assoc, this]
      exact dvd_mul_of_dvd_left (dvd_mul_right 6 _) _
    exact Nat.dvd_sub h6s h6n'
  have he_cases_val : e = 6 ∨ 12 ≤ e := by
    obtain ⟨t, ht⟩ := h6_dvd_e
    have : 1 ≤ t := by omega
    by_cases ht1 : t = 1
    · left; omega
    · right; omega
  -- Build coverage sets D0 ⊆ D1 ⊆ D2 ⊆ n.properDivisors
  set D0 : Finset ℕ := allB.toFinset
  have hD0_good : GoodCov D0 U := D0_good
  have hD0_prop : ∀ d ∈ D0, d ∣ B ∧ d < B := fun d hd => allB_dvd_lt d (List.mem_toFinset.mp hd)
  have hD0_nd1 : ∀ d ∈ D0, ¬ (q1 ∣ d) := by
    intro d hd hqd
    have hdB := (hD0_prop d hd).1
    have := Nat.dvd_trans hqd hdB
    have hcop : B.Coprime q1 := coprime_B_of_ge hq1_pr hq1_ge
    exact hq1_pr.not_dvd_one (by
      rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd this dvd_rfl)
  have hD0_nd2 : ∀ d ∈ D0, ¬ (q2 ∣ d) := by
    intro d hd hqd
    have hdB := (hD0_prop d hd).1
    have := Nat.dvd_trans hqd hdB
    have hcop : B.Coprime q2 := coprime_B_of_ge hq2_pr (by omega)
    exact hq2_pr.not_dvd_one (by
      rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd this dvd_rfl)
  set D1 : Finset ℕ := D0 ∪ D0.image (q1 * ·)
  have hdisj1 : Disjoint D0 (D0.image (q1 * ·)) := by
    rw [Finset.disjoint_right]
    intro x hx hx0
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    exact hD0_nd1 (q1 * d) hx0 (dvd_mul_right q1 d)
  have hD1_good : GoodCov D1 (q1 * U + U) :=
    goodCov_union_mul hD0_good hD0_good hdisj1 (by omega) (by dsimp [U]; omega) (by dsimp [U]; omega)
  have hD1_nd2 : ∀ d ∈ D1, ¬ (q2 ∣ d) := by
    intro d hd hqd
    rcases Finset.mem_union.mp hd with h0 | h1
    · exact hD0_nd2 d h0 hqd
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      rcases hq2_pr.dvd_mul.mp hqd with hq | ha'
      · have := (Nat.prime_dvd_prime_iff_eq hq2_pr hq1_pr).mp hq; omega
      · exact hD0_nd2 a ha ha'
  set D2 : Finset ℕ := D1 ∪ D1.image (q2 * ·)
  have hdisj2 : Disjoint D1 (D1.image (q2 * ·)) := by
    rw [Finset.disjoint_right]
    intro x hx hx1
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    exact hD1_nd2 (q2 * d) hx1 (dvd_mul_right q2 d)
  have hD2_good : GoodCov D2 (q2 * (q1 * U + U) + (q1 * U + U)) :=
    goodCov_union_mul hD1_good hD1_good hdisj2 (by omega)
      (by dsimp [U]; nlinarith) (by dsimp [U]; nlinarith)
  have hD2_sub : D2 ⊆ n.properDivisors := by
    intro x hx
    have hD1_prop : ∀ y ∈ D1, y ∣ B * q1 ∧ y < B * q1 := by
      intro y hy
      rcases Finset.mem_union.mp hy with h0 | h1
      · obtain ⟨hd, hlt'⟩ := hD0_prop y h0
        exact ⟨dvd_mul_of_dvd_left hd q1, lt_of_lt_of_le hlt' (Nat.le_mul_of_pos_right B hq1p)⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨hd, hlt'⟩ := hD0_prop a ha
        exact ⟨by rw [mul_comm B q1]; exact Nat.mul_dvd_mul_left q1 hd,
          by rw [mul_comm B q1]; exact Nat.mul_lt_mul_of_pos_left hlt' hq1p⟩
    have hBq12_dvd : B * q1 * q2 ∣ n := by
      dsimp [n]
      have h1 : q1 ∣ q1 ^ e1 := dvd_pow_self q1 he1.ne'
      have h2 : q2 ∣ q2 ^ e2 := dvd_pow_self q2 he2.ne'
      rw [mul_assoc B q1 q2]
      exact Nat.mul_dvd_mul_left B (Nat.mul_dvd_mul h1 h2)
    have hBq12_le : B * q1 * q2 ≤ n := Nat.le_of_dvd hnpos hBq12_dvd
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨hd, hlt'⟩ := hD1_prop x h1
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_trans hd (dvd_trans (dvd_mul_right _ q2) hBq12_dvd),
         lt_of_lt_of_le hlt' ((Nat.le_mul_of_pos_right _ hq2p).trans hBq12_le)⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨hd, hlt'⟩ := hD1_prop a ha
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_trans (by rw [mul_comm (B * q1) q2]; exact Nat.mul_dvd_mul_left q2 hd) hBq12_dvd,
         lt_of_lt_of_le (by rw [mul_comm (B * q1) q2]; exact Nat.mul_lt_mul_of_pos_left hlt' hq2p) hBq12_le⟩
  have hD2_hi_eq : q2 * (q1 * U + U) + (q1 * U + U) = (q1 + 1) * (q2 + 1) * U := by ring
  rw [hD2_hi_eq] at hD2_good
  -- Now split on (e1, e2)
  rcases he_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case (1, 1)
    have hsig11 : σ 1 n = sB * ((q1 + 1) * (q2 + 1)) := by
      rw [hsig, sigma_one_apply_prime_pow hq1_pr, sigma_one_apply_prime_pow hq2_pr]
      norm_num [Finset.sum_range_succ]; ring
    rcases he_cases_val with he6 | he12
    · exact no_e6_11 hq1_ge hq2_ge (by
        have h := he_eq; rw [hsig11, he6] at h; dsimp [n] at h
        rw [pow_one, pow_one, ← mul_assoc 2 B] at h; exact h)
    · have he_le : e ≤ (q1 + 1) * (q2 + 1) * U := by
        have h1 : sB * ((q1 + 1) * (q2 + 1)) = 2 * B * (q1 * q2) + e := by
          have h := he_eq; rw [hsig11] at h; dsimp [n] at h
          rw [pow_one, pow_one, ← mul_assoc 2 B] at h; exact h
        have hexp : sB * ((q1 + 1) * (q2 + 1)) = sB * (q1 * q2) + sB * (q1 + q2 + 1) := by ring
        have hle_sB : sB * (q1 * q2) ≤ 2 * B * (q1 * q2) :=
          Nat.mul_le_mul_right (q1 * q2) (by norm_num [B, sB])
        have he1 : e ≤ sB * (q1 + q2 + 1) :=
          Nat.le_of_add_le_add_left (le_trans (Nat.add_le_add_right hle_sB e) (h1.symm.trans hexp).le)
        have hsum_le : q1 + q2 + 1 ≤ 2 * (q2 + 1) := by omega
        have hsB_U : 2 * sB ≤ 24382 * U := by norm_num [sB, U]
        calc e ≤ sB * (q1 + q2 + 1) := he1
          _ ≤ sB * (2 * (q2 + 1)) := Nat.mul_le_mul_left sB hsum_le
          _ = (2 * sB) * (q2 + 1) := by ring
          _ ≤ (24382 * U) * (q2 + 1) := Nat.mul_le_mul_right _ hsB_U
          _ ≤ ((q1 + 1) * U) * (q2 + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right U (by omega))
          _ = (q1 + 1) * (q2 + 1) * U := by ring
      exact not_weird_of_cov hnpos he_eq (cov_mono hD2_sub (hD2_good.2.2.2.2 e (by omega) he_le)) hweird
  · -- Case (2, 1)
    have hsig21 : σ 1 n = sB * ((q1 ^ 2 + q1 + 1) * (q2 + 1)) := by
      rw [hsig, sigma_one_apply_prime_pow hq1_pr, sigma_one_apply_prime_pow hq2_pr]
      norm_num [Finset.sum_range_succ]; ring
    have hq1_21 : q1 ≤ 24863 := by
      by_contra hgt
      have h1 : 24864 ^ 2 ≤ q1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 24866 ≤ q2 := by omega
      have h3 : 24864 ^ 2 * 24866 ≤ q1 ^ 2 * q2 := Nat.mul_le_mul h1 h2
      have h4 : B * (24864 ^ 2 * 24866) ≤ B * (q1 ^ 2 * q2) := Nat.mul_le_mul_left B h3
      have h5 : 10 ^ 21 ≤ B * (24864 ^ 2 * 24866) := by norm_num [B]
      dsimp [n] at hlt; rw [pow_one] at hlt
      exact absurd (lt_of_le_of_lt (h5.trans h4) hlt) (lt_irrefl _)
    rcases he_cases_val with he6 | he12
    · exact no_e6_21 hq1_ge hq1_21 (by
        dsimp [n] at he_eq; rw [hsig21, he6] at he_eq; simpa [mul_assoc] using he_eq)
    · set m := q1 ^ 2 * q2
      have hdisj3 : Disjoint D2 (D0.image (m * ·)) := by
        rw [Finset.disjoint_right]
        intro x hx hx2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        have hq1sq_dvd : q1 ^ 2 ∣ m * a := dvd_mul_of_dvd_left (dvd_mul_right (q1 ^ 2) q2) a
        have hnot : ¬ (q1 ^ 2 ∣ m * a) := by
          have hdB : ∀ y ∈ D2, ¬ (q1 ^ 2 ∣ y) := by
            intro y hy hdv
            have hD1_nd : ∀ z ∈ D1, ¬ (q1 ^ 2 ∣ z) := by
              intro z hz hzd
              rcases Finset.mem_union.mp hz with h0 | h1
              · exact hD0_nd1 z h0 (dvd_trans (dvd_pow_self q1 (by decide)) hzd)
              · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h1
                rw [sq] at hzd
                exact hD0_nd1 b hb (Nat.dvd_of_mul_dvd_mul_left hq1p hzd)
            rcases Finset.mem_union.mp hy with h1 | h2
            · exact hD1_nd y h1 hdv
            · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2
              have hcop : (q1 ^ 2).Coprime q2 :=
                ((Nat.coprime_primes hq1_pr hq2_pr).mpr (by omega)).pow_left 2
              exact hD1_nd b hb (hcop.dvd_of_dvd_mul_left hdv)
          exact hdB (m * a) hx2
        exact hnot hq1sq_dvd
      have hD3_good : GoodCov (D2 ∪ D0.image (m * ·)) (m * U + (q1 + 1) * (q2 + 1) * U) :=
        goodCov_union_mul hD2_good hD0_good hdisj3
          (by
            show 6 ≤ q1 ^ 2 * q2
            have h1 : 6 ≤ q1 ^ 2 := le_trans (by omega : 6 ≤ q1) (Nat.le_self_pow (by decide) q1)
            exact h1.trans (Nat.le_mul_of_pos_right _ hq2p))
          (by
            have hm_le : m ≤ 15370865081663 := by
              have hlt' : B * m < B * 15370865081664 := by
                have hb : (10 : ℕ) ^ 21 ≤ B * 15370865081664 := by norm_num [B]
                have h1 : B * m < 10 ^ 21 := by dsimp [n] at hlt; dsimp [m]; simpa [pow_one] using hlt
                exact lt_of_lt_of_le h1 hb
              exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt')
            have hprod_lb : 24382 * 24384 ≤ (q1 + 1) * (q2 + 1) := Nat.mul_le_mul (by omega) (by omega)
            have hnum : 3 * 15370865081663 + 6 ≤ 24382 * 24384 * U := by norm_num [U]
            exact le_trans (by omega) (le_trans hnum (Nat.mul_le_mul_right U hprod_lb)))
          (by dsimp [U]; omega)
      have hD3_sub : D2 ∪ D0.image (m * ·) ⊆ n.properDivisors := by
        refine Finset.union_subset hD2_sub ?_
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd, hlt'⟩ := hD0_prop a ha
        refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
        · dsimp [n, m]; rw [pow_one, mul_comm B (q1 ^ 2 * q2)]
          exact Nat.mul_dvd_mul_left _ hd
        · dsimp [n, m]; rw [pow_one, mul_comm B (q1 ^ 2 * q2)]
          exact Nat.mul_lt_mul_of_pos_left hlt' (Nat.mul_pos (pow_pos hq1p 2) hq2p)
      have he_le : e ≤ m * U + (q1 + 1) * (q2 + 1) * U := by
        have h1 : sB * ((q1 ^ 2 + q1 + 1) * (q2 + 1)) = 2 * B * m + e := by
          have := he_eq; rw [hsig21] at this; dsimp [n, m] at this ⊢
          rw [pow_one] at this; rw [← mul_assoc 2 B] at this; exact this
        have hexp : sB * ((q1 ^ 2 + q1 + 1) * (q2 + 1)) =
            sB * m + sB * (q1 ^ 2 + q1 * q2 + q1 + q2 + 1) := by dsimp [m]; ring
        have hle_sB : sB * m ≤ 2 * B * m := Nat.mul_le_mul_right m (by norm_num [B, sB])
        have he1 : e ≤ sB * (q1 ^ 2 + q1 * q2 + q1 + q2 + 1) := by
          have hadd : 2 * B * m + e = sB * m + sB * (q1 ^ 2 + q1 * q2 + q1 + q2 + 1) := h1.symm.trans hexp
          exact Nat.le_of_add_le_add_left (le_trans (Nat.add_le_add_right hle_sB e) hadd.le)
        have hq1_sq : q1 ^ 2 ≤ 2 * (q1 * q2) := by
          rw [sq]
          calc q1 * q1 ≤ q1 * (2 * q2) := Nat.mul_le_mul_left q1 (by omega)
            _ = 2 * (q1 * q2) := by ring
        have hlin : q1 + q2 + 1 ≤ q1 * q2 := by
          have hm : 2 * 2 ≤ (q1 - 1) * (q2 - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h1 : (q1 - 1) * (q2 - 1) + (q1 + q2) = q1 * q2 + 1 := by
            zify [show 1 ≤ q1 by omega, show 1 ≤ q2 by omega]; ring
          omega
        have hquad : q1 ^ 2 + q1 * q2 + q1 + q2 + 1 ≤ 4 * (q1 * q2) := by omega
        have hsB_U : 4 * sB ≤ 24381 * U := by norm_num [sB, U]
        have he_mU : e ≤ m * U := calc
          e ≤ sB * (q1 ^ 2 + q1 * q2 + q1 + q2 + 1) := he1
          _ ≤ sB * (4 * (q1 * q2)) := Nat.mul_le_mul_left sB hquad
          _ = (4 * sB) * (q1 * q2) := by ring
          _ ≤ (24381 * U) * (q1 * q2) := Nat.mul_le_mul_right _ hsB_U
          _ ≤ (q1 * U) * (q1 * q2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right U hq1_ge)
          _ = m * U := by dsimp [m]; ring
        exact he_mU.trans (Nat.le_add_right _ _)
      exact not_weird_of_cov hnpos he_eq (cov_mono hD3_sub (hD3_good.2.2.2.2 e (by omega) he_le)) hweird
  · -- Case (1, 2)
    have hsig12 : σ 1 n = sB * ((q1 + 1) * (q2 ^ 2 + q2 + 1)) := by
      rw [hsig, sigma_one_apply_prime_pow hq1_pr, sigma_one_apply_prime_pow hq2_pr]
      norm_num [Finset.sum_range_succ]; ring
    have hq2_12 : q2 ≤ 25108 := by
      by_contra hgt
      have h1 : 25109 ^ 2 ≤ q2 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 24381 * 25109 ^ 2 ≤ q1 * q2 ^ 2 := Nat.mul_le_mul hq1_ge h1
      have h3 : B * (24381 * 25109 ^ 2) ≤ B * (q1 * q2 ^ 2) := Nat.mul_le_mul_left B h2
      have h4 : 10 ^ 21 ≤ B * (24381 * 25109 ^ 2) := by norm_num [B]
      dsimp [n] at hlt; rw [pow_one] at hlt
      exact absurd (lt_of_le_of_lt (h4.trans h3) hlt) (lt_irrefl _)
    rcases he_cases_val with he6 | he12
    · exact no_e6_12 (by omega) hq2_12 (by
        dsimp [n] at he_eq; rw [hsig12, he6] at he_eq; simpa [mul_assoc] using he_eq)
    · set m := q1 * q2 ^ 2
      have hdisj3 : Disjoint D2 (D0.image (m * ·)) := by
        rw [Finset.disjoint_right]
        intro x hx hx2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        have hq2sq_dvd : q2 ^ 2 ∣ m * a := dvd_mul_of_dvd_left (dvd_mul_left (q2 ^ 2) q1) a
        have hnot : ¬ (q2 ^ 2 ∣ m * a) := by
          have hdB : ∀ y ∈ D2, ¬ (q2 ^ 2 ∣ y) := by
            intro y hy hdv
            rcases Finset.mem_union.mp hy with h1 | h2
            · exact hD1_nd2 y h1 (dvd_trans (dvd_pow_self q2 (by decide)) hdv)
            · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2
              rw [sq] at hdv
              exact hD1_nd2 b hb (Nat.dvd_of_mul_dvd_mul_left hq2p hdv)
          exact hdB (m * a) hx2
        exact hnot hq2sq_dvd
      have hD3_good : GoodCov (D2 ∪ D0.image (m * ·)) (m * U + (q1 + 1) * (q2 + 1) * U) :=
        goodCov_union_mul hD2_good hD0_good hdisj3
          (by
            show 6 ≤ q1 * q2 ^ 2
            exact le_trans (by omega : 6 ≤ q1) (Nat.le_mul_of_pos_right _ (pow_pos hq2p 2)))
          (by
            have hm_le : m ≤ 15370865081663 := by
              have hlt' : B * m < B * 15370865081664 := by
                have hb : (10 : ℕ) ^ 21 ≤ B * 15370865081664 := by norm_num [B]
                have h1 : B * m < 10 ^ 21 := by dsimp [n] at hlt; dsimp [m]; simpa [pow_one] using hlt
                exact lt_of_lt_of_le h1 hb
              exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt')
            have hprod_lb : 24382 * 24384 ≤ (q1 + 1) * (q2 + 1) := Nat.mul_le_mul (by omega) (by omega)
            have hnum : 3 * 15370865081663 + 6 ≤ 24382 * 24384 * U := by norm_num [U]
            exact le_trans (by omega) (le_trans hnum (Nat.mul_le_mul_right U hprod_lb)))
          (by dsimp [U]; omega)
      have hD3_sub : D2 ∪ D0.image (m * ·) ⊆ n.properDivisors := by
        refine Finset.union_subset hD2_sub ?_
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd, hlt'⟩ := hD0_prop a ha
        refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
        · dsimp [n, m]; rw [pow_one, mul_comm B (q1 * q2 ^ 2)]
          exact Nat.mul_dvd_mul_left _ hd
        · dsimp [n, m]; rw [pow_one, mul_comm B (q1 * q2 ^ 2)]
          exact Nat.mul_lt_mul_of_pos_left hlt' (Nat.mul_pos hq1p (pow_pos hq2p 2))
      have he_le : e ≤ m * U + (q1 + 1) * (q2 + 1) * U := by
        have h1 : sB * ((q1 + 1) * (q2 ^ 2 + q2 + 1)) = 2 * B * m + e := by
          have := he_eq; rw [hsig12] at this; dsimp [n, m] at this ⊢
          rw [pow_one] at this; rw [← mul_assoc 2 B] at this; exact this
        have hexp : sB * ((q1 + 1) * (q2 ^ 2 + q2 + 1)) =
            sB * m + sB * (q2 ^ 2 + q1 * q2 + q1 + q2 + 1) := by dsimp [m]; ring
        have hle_sB : sB * m ≤ 2 * B * m := Nat.mul_le_mul_right m (by norm_num [B, sB])
        have he1 : e ≤ sB * (q2 ^ 2 + q1 * q2 + q1 + q2 + 1) := by
          have hadd : 2 * B * m + e = sB * m + sB * (q2 ^ 2 + q1 * q2 + q1 + q2 + 1) := h1.symm.trans hexp
          exact Nat.le_of_add_le_add_left (le_trans (Nat.add_le_add_right hle_sB e) hadd.le)
        have hq2_sq : q2 ^ 2 ≤ 2 * (q1 * q2) := by
          rw [sq]
          calc q2 * q2 ≤ (2 * q1) * q2 := Nat.mul_le_mul_right q2 (by omega)
            _ = 2 * (q1 * q2) := by ring
        have hlin : q1 + q2 + 1 ≤ q1 * q2 := by
          calc q1 + q2 + 1 ≤ q1 + q1 * 2 := by omega
            _ = 3 * q1 := by ring
            _ ≤ q2 * q1 := Nat.mul_le_mul_right q1 (by omega)
            _ = q1 * q2 := mul_comm q2 q1
        have hquad : q2 ^ 2 + q1 * q2 + q1 + q2 + 1 ≤ 4 * (q1 * q2) := by omega
        have hsB_U : 4 * sB ≤ 24383 * U := by norm_num [sB, U]
        have he_mU : e ≤ m * U := calc
          e ≤ sB * (q2 ^ 2 + q1 * q2 + q1 + q2 + 1) := he1
          _ ≤ sB * (4 * (q1 * q2)) := Nat.mul_le_mul_left sB hquad
          _ = (4 * sB) * (q1 * q2) := by ring
          _ ≤ (24383 * U) * (q1 * q2) := Nat.mul_le_mul_right _ hsB_U
          _ ≤ (q2 * U) * (q1 * q2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right U (by omega))
          _ = m * U := by dsimp [m]; ring
        exact he_mU.trans (Nat.le_add_right _ _)
      exact not_weird_of_cov hnpos he_eq (cov_mono hD3_sub (hD3_good.2.2.2.2 e (by omega) he_le)) hweird

end E470Leaf24381

open E470Leaf24381 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hlt hweird _
  cases hxs with | cons hx1 hxs1 =>
  cases hxs1 with | cons hx2 hxs2 =>
  cases hxs2 with | cons hx3 hxs3 =>
  cases hxs3 with | cons hx4 hxs4 =>
  cases hxs4 with | cons hx5 hxs5 =>
  cases hxs5
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | _⟩⟩
  all_goals try (simp at hlen)
  obtain ⟨_, hp1, _, ha1⟩ := hx1
  obtain ⟨_, hp2, _, ha2⟩ := hx2
  obtain ⟨_, hp3, _, ha3⟩ := hx3
  obtain ⟨_, hp4, _, ha4⟩ := hx4
  obtain ⟨_, hp5, _, ha5⟩ := hx5
  have ha1' := (ha1 rfl).symm
  have ha2' := (ha2 rfl).symm
  have ha3' := (ha3 rfl).symm
  have ha4' := (ha4 rfl).symm
  have ha5' := (ha5 rfl).symm
  have hp1' := hp1.symm
  have hp2' := hp2.symm
  have hp3' := hp3.symm
  have hp4' := hp4.symm
  have hp5' := hp5.symm
  simp only [List.foldr_cons, List.foldr_nil, and_true] at hys
  obtain ⟨hq1_ge, _, hq1_pr, _, he1_pos, hq2_ge, _, hq2_pr, _, he2_pos⟩ := hys
  have hprod : n = B * (q1 ^ e1 * q2 ^ e2) := by
    dsimp [n]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hp1', hp2', hp3', hp4', hp5', ha1', ha2', ha3', ha4', ha5', B]
    ring
  rw [hprod] at hlt hweird
  exact close_case hq1_ge hq2_ge hq1_pr hq2_pr he1_pos he2_pos hlt hweird
