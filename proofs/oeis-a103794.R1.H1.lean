import OMAReductions.R_oeis_a103794_R1
import Mathlib

-- Step oeis-a103794.R1.H1: hypothesis H1 of reduction oeis-a103794.R1
-- Credit: @YevhenDiachenko0
-- H1 := ∀ n, 1 ≤ n → n ≤ 15 → ∃ b ≥ 2, Nat.Prime (b ^ prime(n) - (b - 1) ^ prime(n))
--
-- Witnesses b = 2, 2, 2, 2, 6, 2, 2, 2, 6, 3, 2, 40, 7, 5, 66 for the primes 2, 3, …, 47.
-- Primality: values below 10^6 by `norm_num`; larger ones by Lucas' criterion
-- (`lucas_primality`) with a Pratt certificate: a witness a and the factorization of p - 1,
-- whose large prime factors are certified the same way. The kernel checks a^(p-1) ≡ 1 and
-- a^((p-1)/q) ≢ 1 (mod p) with a fuelled square-and-multiply `powMod`, proved correct in ZMod.
-- prime(n) = Nat.nth Nat.Prime (n - 1) is evaluated with `Nat.nth_count`.

namespace OMA.A103794R1H1

open OMA.S_oeis_a103794

/-! ### Modular exponentiation -/

lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

/-- `powModF m f b e acc` = acc * b ^ e (mod m), by square-and-multiply with fuel `f`. -/
def powModF (m : ℕ) (f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih b e acc => cond (Nat.beq e 0) acc
      (ih (b * b % m) (e / 2) (cond (Nat.beq (e % 2) 1) (acc * b % m) acc))) f

lemma powModF_succ (m f b e acc : ℕ) : powModF m (f + 1) b e acc =
    cond (Nat.beq e 0) acc
      (powModF m f (b * b % m) (e / 2) (cond (Nat.beq (e % 2) 1) (acc * b % m) acc)) := rfl

lemma powModF_spec (m : ℕ) : ∀ f b e acc, e < 2 ^ f →
    ((powModF m f b e acc : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have h0 : e = 0 := by simpa using he
    subst h0
    change ((acc : ℕ) : ZMod m) = _
    simp
  | succ f ih =>
    intro b e acc he
    rw [powModF_succ]
    by_cases h0 : e = 0
    · subst h0
      rw [show Nat.beq 0 0 = true from rfl, cond_true]
      simp
    · rw [beq_false h0, cond_false, ih _ _ _ (by rw [pow_succ] at he; omega)]
      have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · rw [h, show Nat.beq 0 1 = false from rfl, cond_false]
        conv_rhs => rw [hsplit, h]
        push_cast [ZMod.natCast_mod]
        ring
      · rw [h, show Nat.beq 1 1 = true from rfl, cond_true]
        conv_rhs => rw [hsplit, h]
        push_cast [ZMod.natCast_mod]
        ring

def powMod (a e m : ℕ) : ℕ := powModF m 400 a e 1

lemma powMod_spec (a e m : ℕ) (he : e < 2 ^ 400) :
    ((powMod a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod
  rw [powModF_spec m 400 a e 1 he]
  simp

/-! ### Pratt certificates -/

def prodE (l : List (ℕ × ℕ)) : ℕ := (l.map (fun x => x.1 ^ x.2)).prod

/-- One Pratt step: `a` has order `p - 1` modulo `p`, given the factorization `l` of `p - 1`. -/
def recOK (p a : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  Nat.ble 2 p && Nat.blt (p - 1) (2 ^ 400) && Nat.beq (powMod a (p - 1) p % p) 1 &&
    l.all (fun x => !Nat.beq (powMod a ((p - 1) / x.1) p % p) 1) && Nat.beq (prodE l) (p - 1)

lemma pratt_of (p a : ℕ) (l : List (ℕ × ℕ)) (h : recOK p a l = true)
    (hl : ∀ x ∈ l, Nat.Prime x.1) : Nat.Prime p := by
  unfold recOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, List.all_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h2, hlt⟩, h1⟩, hq⟩, hprod⟩ := h
  have one_mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have key : ∀ k, k ≤ p - 1 → ((a : ZMod p) ^ k = 1 ↔ powMod a k p % p = 1) := by
    intro k hk
    rw [← powMod_spec a k p (by omega), ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', one_mod]
  refine lucas_primality p (a : ZMod p) ((key _ le_rfl).mpr h1) ?_
  intro q hqp hqd hpow
  rw [← hprod] at hqd
  unfold prodE at hqd
  obtain ⟨y, hy, hyd⟩ := (Prime.dvd_prod_iff hqp.prime).mp hqd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hqp (hl x hx)).mp (hqp.dvd_of_dvd_pow hyd)
  subst hqx
  rw [key _ (Nat.div_le_self _ _)] at hpow
  exact Nat.ne_of_beq_eq_false (hq x hx) hpow

/-! ### The certificates -/

lemma pr0 : Nat.Prime (6 ^ 11 - (6 - 1) ^ 11) :=
  pratt_of (6 ^ 11 - (6 - 1) ^ 11) 2
    [(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (47, 1), (653, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr1 : Nat.Prime 2565257 :=
  pratt_of 2565257 3
    [(2, 3), (320657, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [by norm_num, by norm_num])

lemma pr2 : Nat.Prime 686098506707 :=
  pratt_of 686098506707 2
    [(2, 1), (173, 1), (773, 1), (2565257, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, pr1])

lemma pr3 : Nat.Prime (6 ^ 23 - (6 - 1) ^ 23) :=
  pratt_of (6 ^ 23 - (6 - 1) ^ 23) 10
    [(2, 1), (3, 1), (5, 1), (23, 1), (31, 1), (53, 1), (686098506707, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr2])

lemma pr4 : Nat.Prime 234776411 :=
  pratt_of 234776411 11
    [(2, 1), (5, 1), (11, 1), (23, 1), (71, 1), (1307, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr5 : Nat.Prime 2817316933 :=
  pratt_of 2817316933 2
    [(2, 2), (3, 1), (234776411, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [by norm_num, by norm_num, pr4])

lemma pr6 : Nat.Prime 11269267733 :=
  pratt_of 11269267733 2
    [(2, 2), (2817316933, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [by norm_num, pr5])

lemma pr7 : Nat.Prime (3 ^ 29 - (3 - 1) ^ 29) :=
  pratt_of (3 ^ 29 - (3 - 1) ^ 29) 7
    [(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (11269267733, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr6])

lemma pr8 : Nat.Prime (2 ^ 31 - (2 - 1) ^ 31) :=
  pratt_of (2 ^ 31 - (2 - 1) ^ 31) 7
    [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr9 : Nat.Prime 1002593101 :=
  pratt_of 1002593101 10
    [(2, 2), (3, 1), (5, 2), (139, 1), (24043, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr10 : Nat.Prime 145440199 :=
  pratt_of 145440199 3
    [(2, 1), (3, 4), (897779, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num])

lemma pr11 : Nat.Prime 17751259484401 :=
  pratt_of 17751259484401 31
    [(2, 4), (3, 1), (5, 2), (13, 1), (41, 1), (101, 1), (109, 1), (2521, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr12 : Nat.Prime 818960405232022039484761 :=
  pratt_of 818960405232022039484761 11
    [(2, 3), (3, 1), (5, 1), (3631, 1), (105883, 1), (17751259484401, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr11])

lemma pr13 : Nat.Prime 400685247139061777065746508942224797 :=
  pratt_of 400685247139061777065746508942224797 2
    [(2, 2), (29, 2), (145440199, 1), (818960405232022039484761, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, pr10, pr12])

lemma pr14 : Nat.Prime (40 ^ 37 - (40 - 1) ^ 37) :=
  pratt_of (40 ^ 37 - (40 - 1) ^ 37) 17
    [(2, 3), (3, 1), (5, 1), (7, 2), (13, 1), (19, 1), (37, 1), (107, 1), (223, 2), (1002593101, 1), (400685247139061777065746508942224797, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr9, pr13])

lemma pr15 : Nat.Prime 1130413 :=
  pratt_of 1130413 14
    [(2, 2), (3, 1), (94201, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num])

lemma pr16 : Nat.Prime 1939571 :=
  pratt_of 1939571 2
    [(2, 1), (5, 1), (193957, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num])

lemma pr17 : Nat.Prime 8254814177 :=
  pratt_of 8254814177 3
    [(2, 5), (7, 1), (19, 1), (1939571, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, pr16])

lemma pr18 : Nat.Prime 37029774028471231409836573 :=
  pratt_of 37029774028471231409836573 2
    [(2, 2), (3, 1), (1607, 1), (205783, 1), (1130413, 1), (8254814177, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr15, pr17])

lemma pr19 : Nat.Prime (7 ^ 41 - (7 - 1) ^ 41) :=
  pratt_of (7 ^ 41 - (7 - 1) ^ 41) 23
    [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (41, 1), (43, 1), (59, 1), (37029774028471231409836573, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr18])

lemma pr20 : Nat.Prime 62966605843 :=
  pratt_of 62966605843 2
    [(2, 1), (3, 2), (7, 1), (127, 1), (317, 1), (12413, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr21 : Nat.Prime (5 ^ 43 - (5 - 1) ^ 43) :=
  pratt_of (5 ^ 43 - (5 - 1) ^ 43) 6
    [(2, 2), (3, 2), (5, 1), (7, 3), (29, 1), (43, 1), (67, 1), (127, 1), (293, 1), (94057, 1), (62966605843, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr20])

lemma pr22 : Nat.Prime 5159617 :=
  pratt_of 5159617 5
    [(2, 6), (3, 1), (7, 1), (11, 1), (349, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr23 : Nat.Prime 23519448529 :=
  pratt_of 23519448529 7
    [(2, 4), (3, 1), (19, 1), (31, 1), (831899, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr24 : Nat.Prime 5225440793 :=
  pratt_of 5225440793 3
    [(2, 3), (11, 1), (13, 2), (351361, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr25 : Nat.Prime 400820617 :=
  pratt_of 400820617 10
    [(2, 3), (3, 3), (7, 1), (265093, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr26 : Nat.Prime 121849467569 :=
  pratt_of 121849467569 3
    [(2, 4), (19, 1), (400820617, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [by norm_num, by norm_num, pr25])

lemma pr27 : Nat.Prime 77715349493 :=
  pratt_of 77715349493 2
    [(2, 2), (11, 1), (257, 1), (1171, 1), (5869, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

lemma pr28 : Nat.Prime 42924518985468691 :=
  pratt_of 42924518985468691 3
    [(2, 1), (3, 2), (5, 1), (17, 1), (19, 2), (77715349493, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr27])

lemma pr29 : Nat.Prime 6177963932593648366115128222457462285109601507 :=
  pratt_of 6177963932593648366115128222457462285109601507 5
    [(2, 1), (3, 2), (67, 1), (187433, 1), (5225440793, 1), (121849467569, 1), (42924518985468691, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr24, pr26, pr28])

lemma pr30 : Nat.Prime 12682952207995208914842194642242487878819194660171539 :=
  pratt_of 12682952207995208914842194642242487878819194660171539 2
    [(2, 1), (13, 1), (23, 1), (3433, 1), (6177963932593648366115128222457462285109601507, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr29])

lemma pr31 : Nat.Prime (66 ^ 47 - (66 - 1) ^ 47) :=
  pratt_of (66 ^ 47 - (66 - 1) ^ 47) 3
    [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (47, 1), (53, 1), (613, 1), (239461, 1), (5159617, 1), (23519448529, 1), (12682952207995208914842194642242487878819194660171539, 1)]
    (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr22, pr23, pr30])

/-! ### The primes prime(1), …, prime(15) -/

lemma nthP (n q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q + 1 = n) : nthPrime n = q := by
  unfold nthPrime
  rw [← hc, Nat.add_sub_cancel]
  exact Nat.nth_count hq

end OMA.A103794R1H1

open OMA.S_oeis_a103794 OMA.A103794R1H1 in
theorem OMA.solution : OMA.R_oeis_a103794_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, le_rfl, by rw [nthP 1 2 (by norm_num) (by decide +kernel)]; norm_num⟩
  · exact ⟨2, le_rfl, by rw [nthP 2 3 (by norm_num) (by decide +kernel)]; norm_num⟩
  · exact ⟨2, le_rfl, by rw [nthP 3 5 (by norm_num) (by decide +kernel)]; norm_num⟩
  · exact ⟨2, le_rfl, by rw [nthP 4 7 (by norm_num) (by decide +kernel)]; norm_num⟩
  · exact ⟨6, by norm_num, by rw [nthP 5 11 (by norm_num) (by decide +kernel)]; exact pr0⟩
  · exact ⟨2, le_rfl, by rw [nthP 6 13 (by norm_num) (by decide +kernel)]; norm_num⟩
  · exact ⟨2, le_rfl, by rw [nthP 7 17 (by norm_num) (by decide +kernel)]; norm_num⟩
  · exact ⟨2, le_rfl, by rw [nthP 8 19 (by norm_num) (by decide +kernel)]; norm_num⟩
  · exact ⟨6, by norm_num, by rw [nthP 9 23 (by norm_num) (by decide +kernel)]; exact pr3⟩
  · exact ⟨3, by norm_num, by rw [nthP 10 29 (by norm_num) (by decide +kernel)]; exact pr7⟩
  · exact ⟨2, le_rfl, by rw [nthP 11 31 (by norm_num) (by decide +kernel)]; exact pr8⟩
  · exact ⟨40, by norm_num, by rw [nthP 12 37 (by norm_num) (by decide +kernel)]; exact pr14⟩
  · exact ⟨7, by norm_num, by rw [nthP 13 41 (by norm_num) (by decide +kernel)]; exact pr19⟩
  · exact ⟨5, by norm_num, by rw [nthP 14 43 (by norm_num) (by decide +kernel)]; exact pr21⟩
  · exact ⟨66, by norm_num, by rw [nthP 15 47 (by norm_num) (by decide +kernel)]; exact pr31⟩
