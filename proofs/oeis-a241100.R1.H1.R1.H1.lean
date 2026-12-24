import OMAReductions.R_oeis_a241100_R1_H1_R1

-- Step oeis-a241100.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1
-- Credit: @Pampasgras
-- Finite settlement for 1 <= n <= 30. For each n the least candidate is the explicit term a(n)
-- (2, 11, 101, 1117, ..., matching OEIS A241100). Primality: Lucas certificates (lucas_primality)
-- checked by kernel evaluation of a fuel-bounded modular exponentiation. Minimality: a digit list
-- of length n with n - 1 equal entries is a constant list with one entry reset (list_struct), so
-- every candidate is one of at most 100 (n + 1) explicit values, each shown too short, at least
-- a(n), or composite (trial division up to 1000, or an explicit divisor from the list hard).

namespace A241100Aux
open OMA.S_oeis_a241100

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else powMod m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · simp only [powMod, h0, if_false]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      split_ifs with h1
      · rw [h1, pow_one]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        rw [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

/-- Lucas primality certificate check: `fs` is the factorization of `p - 1`. -/
def lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p) && decide (p < 2 ^ 128) && ((fs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    (powMod p 128 a (p - 1) 1 == 1) && fs.all (fun x => powMod p 128 a ((p - 1) / x.1) 1 != 1)

theorem prime_of_lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) (h : lucasOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [lucasOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h2, hbig⟩, hprod⟩, hpow⟩, hall⟩ := h
  have : Fact (1 < p) := ⟨h2⟩
  have hpm : ∀ k, k ≤ p - 1 → powMod p 128 a k 1 = a ^ k % p := by
    intro k hk; rw [powMod_eq p 128 a k 1 (by omega), one_mul]
  apply lucas_primality p (a : ZMod p)
  · have h1 : a ^ (p - 1) % p = 1 := by rw [← hpm _ le_rfl]; exact hpow
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd heq
    rw [← hprod] at hqd
    obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hfs x hx)).mp (hq.dvd_of_dvd_pow hqy)
    subst hqx
    apply hall x hx
    rw [hpm _ (Nat.div_le_self _ _)]
    have := congrArg ZMod.val heq
    rwa [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at this

/-- Decimal value of a little-endian digit list. -/
def ofD : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * ofD t

theorem ofD_eq (L : List ℕ) : ofD L = Nat.ofDigits 10 L := by
  induction L with
  | nil => rfl
  | cons h t ih => simp [ofD, Nat.ofDigits_cons, ih]

/-- A list with at most one entry different from `d` is a constant list with one entry reset. -/
theorem list_struct (d : ℕ) : ∀ L : List ℕ, L.length ≤ L.count d + 1 →
    ∃ j ≤ L.length, ∃ e, (e ∈ L ∨ e = d) ∧ L = (List.replicate L.length d).set j e
  | [], _ => ⟨0, le_refl _, d, Or.inr rfl, rfl⟩
  | a :: t, h => by
    by_cases had : a = d
    · subst had
      have h' : t.length ≤ t.count a + 1 := by
        simp only [List.length_cons, List.count_cons_self] at h; omega
      obtain ⟨j, hj, e, he, ht⟩ := list_struct a t h'
      refine ⟨j + 1, by simp only [List.length_cons]; omega, e,
        he.imp_left (List.mem_cons_of_mem _), ?_⟩
      simp only [List.length_cons, List.replicate_succ, List.set_cons_succ]
      rw [← ht]
    · have hc : t.count d = t.length := by
        have := List.count_le_length (a := d) (l := t)
        simp only [List.length_cons, List.count_cons, beq_iff_eq, had, if_false, add_zero] at h
        omega
      have ht : t = List.replicate t.length d :=
        List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ((List.count_eq_length.mp hc) b hb).symm⟩
      refine ⟨0, Nat.zero_le _, a, Or.inl List.mem_cons_self, ?_⟩
      simp only [List.length_cons, List.replicate_succ, List.set_cons_zero]
      rw [← ht]

/-- Trial division by `2, …, k`. -/
def hasFac (c : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => (decide (2 ≤ k + 1) && decide (k + 1 < c) && c % (k + 1) == 0) || hasFac c k

theorem not_prime_of_dvd {c w : ℕ} (h2 : 2 ≤ w) (hlt : w < c) (hd : c % w = 0) : ¬ c.Prime := by
  intro hc
  rcases hc.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega

theorem not_prime_of_hasFac (c : ℕ) : ∀ k, hasFac c k = true → ¬ c.Prime
  | 0, h => by simp [hasFac] at h
  | k + 1, h => by
    simp only [hasFac, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨h2, hlt⟩, hd⟩ | h
    · exact not_prime_of_dvd h2 hlt hd
    · exact not_prime_of_hasFac c k h

/-- A candidate value is fine: too short, at least `p`, or visibly composite. -/
def okCand (lo p : ℕ) (hard : List (ℕ × ℕ)) (c : ℕ) : Bool :=
  decide (c < lo) || decide (p ≤ c) || hasFac c 1000 ||
    hard.any (fun x => x.1 == c && decide (2 ≤ x.2) && decide (x.2 < c) && c % x.2 == 0)

theorem okCand_sound {lo p c : ℕ} {hard : List (ℕ × ℕ)} (h : okCand lo p hard c = true) :
    c < lo ∨ p ≤ c ∨ ¬ c.Prime := by
  simp only [okCand, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with ((h | h) | h) | ⟨x, _, ⟨⟨rfl, h2⟩, hlt⟩, hd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (not_prime_of_hasFac _ _ h))
  · exact Or.inr (Or.inr (not_prime_of_dvd h2 hlt hd))

/-- Every `n`-digit value with `n - 1` equal digits is fine. -/
def checkAll (n p : ℕ) (hard : List (ℕ × ℕ)) : Bool :=
  (List.range 10).all fun d => (List.range (n + 1)).all fun j => (List.range 10).all fun e =>
    okCand (10 ^ (n - 1)) p hard (ofD ((List.replicate n d).set j e))

theorem caseN (n j e p : ℕ) (hard : List (ℕ × ℕ)) (hn : 2 ≤ n)
    (hp : p = ofD ((List.replicate n 1).set j e))
    (hdig : ∀ l ∈ (List.replicate n 1).set j e, l < 10)
    (hlast : ∀ h : (List.replicate n 1).set j e ≠ [], ((List.replicate n 1).set j e).getLast h ≠ 0)
    (hcnt : n - 1 ≤ ((List.replicate n 1).set j e).count 1)
    (hprime : p.Prime) (hcheck : checkAll n p hard = true) :
    ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate n r} q ∧ n - 1 ≤ (Nat.digits 10 q).count 1 := by
  have hL : Nat.digits 10 p = (List.replicate n 1).set j e := by
    rw [hp, ofD_eq]; exact Nat.digits_ofDigits 10 (by norm_num) _ hdig hlast
  refine ⟨p, ⟨⟨hprime, by rw [hL]; simp, 1, by rw [hL]; exact hcnt⟩, ?_⟩, by rw [hL]; exact hcnt⟩
  rintro q ⟨hqp, hqlen, d, hqd⟩
  by_contra hlt
  push Not at hlt
  have hlenM : (Nat.digits 10 q).length ≤ (Nat.digits 10 q).count d + 1 := by omega
  obtain ⟨j', hj', e', he', hM⟩ := list_struct d _ hlenM
  have hd10 : d < 10 := by
    have : 0 < (Nat.digits 10 q).count d := by omega
    exact Nat.digits_lt_base (by norm_num) (List.count_pos_iff.mp this)
  have he10 : e' < 10 := he'.elim (Nat.digits_lt_base (by norm_num)) (fun h => h ▸ hd10)
  have hq : q = ofD ((List.replicate n d).set j' e') := by
    rw [ofD_eq, ← hqlen, ← hM, Nat.ofDigits_digits]
  simp only [checkAll, List.all_eq_true, List.mem_range] at hcheck
  have hc := hcheck d hd10 j' (by omega) e' he10
  rw [← hq] at hc
  rcases okCand_sound hc with h | h | h
  · have h1 := Nat.base_pow_length_digits_le 10 q (by norm_num) hqp.ne_zero
    rw [hqlen] at h1
    have h2 : 10 ^ n = 10 * 10 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  · omega
  · exact h hqp

def hard : List (ℕ × ℕ) := [(11111111111, 21649), (1111111111141, 89417), (1111111111811, 4373), (1111111117111, 1187), (10111111111111, 5557), (11011111111111, 166949), (11110111111111, 2851), (11111111011111, 5857), (11111111111011, 6701), (11111111111161, 436819), (111111111111113, 1163), (111111111111151, 18503), (111111111111211, 3943), (111111111111911, 47869), (10111111111111111, 10973), (11111011111111111, 12527), (11111110111111111, 1697), (111111111011111111111, 9949), (111111111111101111111, 41269), (111111111111111111311, 11497), (111111111111111111811, 12853), (1111111111111111111151, 39541), (1111111111111111111171, 3049883), (1111111111111111111181, 4243), (11111110111111111111111, 263068073), (1111111111111111111111171, 490263199889), (1111111111111111111111181, 1093), (1111111111111111111111811, 2441), (1111111111111111111117111, 1759), (111011111111111111111111111, 26453182057), (111111101111111111111111111, 15348419), (111111111111111111111111113, 1297561), (111111111111111111111111131, 2732475085597), (111111111111111111111111151, 1049), (111111111111111111111111181, 184321), (1111111111111111111111111151, 5107), (1111111111111111111111111171, 55441), (11111011111111111111111111111, 30559), (11111111111110111111111111111, 3187), (11111111111111101111111111111, 259823), (11111111111111111110111111111, 1487), (110111111111111111111111111111, 12551043404681), (111101111111111111111111111111, 933781129)]

theorem pr_1007249 : Nat.Prime 1007249 :=
  prime_of_lucasOK 1007249 3 [(2, 4), (11, 1), (59, 1), (97, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1111151 : Nat.Prime 1111151 :=
  prime_of_lucasOK 1111151 13 [(2, 1), (5, 2), (71, 1), (313, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_2014499 : Nat.Prime 2014499 :=
  prime_of_lucasOK 2014499 2 [(2, 1), (1007249, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_1007249])

theorem pr_2880131 : Nat.Prime 2880131 :=
  prime_of_lucasOK 2880131 2 [(2, 1), (5, 1), (11, 1), (26183, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_11110111 : Nat.Prime 11110111 :=
  prime_of_lucasOK 11110111 3 [(2, 1), (3, 1), (5, 1), (11, 1), (131, 1), (257, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_12426173 : Nat.Prime 12426173 :=
  prime_of_lucasOK 12426173 2 [(2, 2), (11, 1), (282413, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_41540033 : Nat.Prime 41540033 :=
  prime_of_lucasOK 41540033 3 [(2, 6), (649063, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num])

theorem pr_77384869 : Nat.Prime 77384869 :=
  prime_of_lucasOK 77384869 2 [(2, 2), (3, 1), (11, 1), (313, 1), (1873, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_101111111 : Nat.Prime 101111111 :=
  prime_of_lucasOK 101111111 17 [(2, 1), (5, 1), (29, 1), (151, 1), (2309, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_261597569 : Nat.Prime 261597569 :=
  prime_of_lucasOK 261597569 3 [(2, 7), (131, 1), (15601, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_462962963 : Nat.Prime 462962963 :=
  prime_of_lucasOK 462962963 5 [(2, 1), (7, 1), (11, 1), (751, 1), (4003, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_620160461 : Nat.Prime 620160461 :=
  prime_of_lucasOK 620160461 2 [(2, 2), (5, 1), (2441, 1), (12703, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1058313049 : Nat.Prime 1058313049 :=
  prime_of_lucasOK 1058313049 7 [(2, 3), (3, 1), (13, 1), (919, 1), (3691, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1111111121 : Nat.Prime 1111111121 :=
  prime_of_lucasOK 1111111121 11 [(2, 4), (5, 1), (7, 1), (109, 2), (167, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1155792221 : Nat.Prime 1155792221 :=
  prime_of_lucasOK 1155792221 3 [(2, 2), (5, 1), (11, 1), (31, 1), (169471, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_1372737979 : Nat.Prime 1372737979 :=
  prime_of_lucasOK 1372737979 2 [(2, 1), (3, 2), (157, 1), (485753, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_2444774557 : Nat.Prime 2444774557 :=
  prime_of_lucasOK 2444774557 2 [(2, 2), (3, 1), (7, 1), (17, 1), (37, 1), (46271, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_5417411561 : Nat.Prime 5417411561 :=
  prime_of_lucasOK 5417411561 3 [(2, 3), (5, 1), (11, 1), (443, 1), (27793, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_7530510461 : Nat.Prime 7530510461 :=
  prime_of_lucasOK 7530510461 2 [(2, 2), (5, 1), (11, 1), (311, 1), (110063, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_11111111113 : Nat.Prime 11111111113 :=
  prime_of_lucasOK 11111111113 5 [(2, 3), (3, 1), (462962963, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_462962963])

theorem pr_12094507153 : Nat.Prime 12094507153 :=
  prime_of_lucasOK 12094507153 5 [(2, 4), (3, 2), (7, 1), (13, 1), (19, 1), (31, 1), (1567, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_35132730527 : Nat.Prime 35132730527 :=
  prime_of_lucasOK 35132730527 5 [(2, 1), (227, 1), (77384869, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_77384869])

theorem pr_99661689493 : Nat.Prime 99661689493 :=
  prime_of_lucasOK 99661689493 2 [(2, 2), (3, 1), (45979, 1), (180629, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_101111111111 : Nat.Prime 101111111111 :=
  prime_of_lucasOK 101111111111 17 [(2, 1), (5, 1), (101, 1), (421, 1), (237791, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_152564573173 : Nat.Prime 152564573173 :=
  prime_of_lucasOK 152564573173 2 [(2, 2), (3, 1), (11, 1), (1155792221, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_1155792221])

theorem pr_227639380841 : Nat.Prime 227639380841 :=
  prime_of_lucasOK 227639380841 3 [(2, 3), (5, 1), (137, 1), (41540033, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_41540033])

theorem pr_460726834553 : Nat.Prime 460726834553 :=
  prime_of_lucasOK 460726834553 3 [(2, 3), (167597, 1), (343627, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num])

theorem pr_921453669107 : Nat.Prime 921453669107 :=
  prime_of_lucasOK 921453669107 2 [(2, 1), (460726834553, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, pr_460726834553])

theorem pr_1111111118111 : Nat.Prime 1111111118111 :=
  prime_of_lucasOK 1111111118111 7 [(2, 1), (5, 1), (7, 1), (1709, 1), (1879, 1), (4943, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_4307451983693 : Nat.Prime 4307451983693 :=
  prime_of_lucasOK 4307451983693 2 [(2, 2), (11, 1), (13, 1), (7530510461, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_7530510461])

theorem pr_6193793761249 : Nat.Prime 6193793761249 :=
  prime_of_lucasOK 6193793761249 7 [(2, 5), (3, 1), (47, 1), (1372737979, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_1372737979])

theorem pr_11111111111411 : Nat.Prime 11111111111411 :=
  prime_of_lucasOK 11111111111411 6 [(2, 1), (5, 1), (89417, 1), (12426173, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_12426173])

theorem pr_20286739273987 : Nat.Prime 20286739273987 :=
  prime_of_lucasOK 20286739273987 2 [(2, 1), (3, 2), (461, 1), (2444774557, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_2444774557])

theorem pr_82082386386157 : Nat.Prime 82082386386157 :=
  prime_of_lucasOK 82082386386157 5 [(2, 2), (3, 1), (13, 1), (29, 1), (105667, 1), (171707, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_111111111116111 : Nat.Prime 111111111116111 :=
  prime_of_lucasOK 111111111116111 7 [(2, 1), (5, 1), (7, 1), (293, 1), (5417411561, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_5417411561])

theorem pr_111488287702483 : Nat.Prime 111488287702483 :=
  prime_of_lucasOK 111488287702483 3 [(2, 1), (3, 2), (6193793761249, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_6193793761249])

theorem pr_1111111111111181 : Nat.Prime 1111111111111181 :=
  prime_of_lucasOK 1111111111111181 2 [(2, 2), (5, 1), (9013, 1), (17029, 1), (361967, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_10207674323697743 : Nat.Prime 10207674323697743 :=
  prime_of_lucasOK 10207674323697743 5 [(2, 1), (53, 1), (2741, 1), (35132730527, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_35132730527])

theorem pr_11111111101111111 : Nat.Prime 11111111101111111 :=
  prime_of_lucasOK 11111111101111111 3 [(2, 1), (3, 1), (5, 1), (37, 1), (16141, 1), (620160461, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_620160461])

theorem pr_101111111111111111 : Nat.Prime 101111111111111111 :=
  prime_of_lucasOK 101111111111111111 17 [(2, 1), (5, 1), (10973, 1), (921453669107, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_921453669107])

theorem pr_1111111111111111111 : Nat.Prime 1111111111111111111 :=
  prime_of_lucasOK 1111111111111111111 3 [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (52579, 1), (333667, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_2710027100271002711 : Nat.Prime 2710027100271002711 :=
  prime_of_lucasOK 2710027100271002711 11 [(2, 1), (5, 1), (11, 1), (101, 1), (271, 1), (3541, 1), (9091, 1), (27961, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_11011111111111111111 : Nat.Prime 11011111111111111111 :=
  prime_of_lucasOK 11011111111111111111 3 [(2, 1), (3, 2), (5, 1), (11, 1), (11027, 1), (500693, 1), (2014499, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_2014499])

theorem pr_111111111111111119111 : Nat.Prime 111111111111111119111 :=
  prime_of_lucasOK 111111111111111119111 11 [(2, 1), (5, 1), (8093, 1), (8999, 1), (152564573173, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_152564573173])

theorem pr_1111111111111111111511 : Nat.Prime 1111111111111111111511 :=
  prime_of_lucasOK 1111111111111111111511 11 [(2, 1), (5, 1), (41, 1), (2710027100271002711, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_2710027100271002711])

theorem pr_11111111111111111111111 : Nat.Prime 11111111111111111111111 :=
  prime_of_lucasOK 11111111111111111111111 11 [(2, 1), (5, 1), (11, 2), (23, 1), (4093, 1), (8779, 1), (21649, 1), (513239, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num])

theorem pr_105920982946721745577799 : Nat.Prime 105920982946721745577799 :=
  prime_of_lucasOK 105920982946721745577799 13 [(2, 1), (47, 1), (261597569, 1), (4307451983693, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_261597569, pr_4307451983693])

theorem pr_111011111111111111111111 : Nat.Prime 111011111111111111111111 :=
  prime_of_lucasOK 111011111111111111111111 23 [(2, 1), (5, 1), (73, 1), (137, 1), (13523, 1), (82082386386157, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_82082386386157])

theorem pr_363592104162803465791129 : Nat.Prime 363592104162803465791129 :=
  prime_of_lucasOK 363592104162803465791129 11 [(2, 3), (3, 1), (7, 1), (3301, 1), (2880131, 1), (227639380841, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, pr_2880131, pr_227639380841])

theorem pr_1111111111111111111118111 : Nat.Prime 1111111111111111111118111 :=
  prime_of_lucasOK 1111111111111111111118111 11 [(2, 1), (5, 1), (7, 1), (29, 1), (4651, 1), (5801, 1), (20286739273987, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_20286739273987])

theorem pr_11111111111101111111111111 : Nat.Prime 11111111111101111111111111 :=
  prime_of_lucasOK 11111111111101111111111111 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 2), (13, 1), (37, 1), (101, 1), (859, 1), (9901, 1), (1058313049, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, pr_1058313049])

theorem pr_111111111111111111111111191 : Nat.Prime 111111111111111111111111191 :=
  prime_of_lucasOK 111111111111111111111111191 7 [(2, 1), (5, 1), (99661689493, 1), (111488287702483, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, pr_99661689493, pr_111488287702483])

theorem pr_1111111111111111111111111511 : Nat.Prime 1111111111111111111111111511 :=
  prime_of_lucasOK 1111111111111111111111111511 11 [(2, 1), (5, 1), (1049, 1), (105920982946721745577799, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_105920982946721745577799])

theorem pr_11111111111111111111111011111 : Nat.Prime 11111111111111111111111011111 :=
  prime_of_lucasOK 11111111111111111111111011111 6 [(2, 1), (3, 2), (5, 1), (12094507153, 1), (10207674323697743, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_12094507153, pr_10207674323697743])

theorem pr_111110111111111111111111111111 : Nat.Prime 111110111111111111111111111111 :=
  prime_of_lucasOK 111110111111111111111111111111 29 [(2, 1), (5, 1), (30559, 1), (363592104162803465791129, 1)] (by decide +kernel) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, pr_363592104162803465791129])

theorem case_1 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 1 r} q ∧ 1 - 1 ≤ (Nat.digits 10 q).count 1 :=
  ⟨2, ⟨⟨Nat.prime_two, by norm_num, 0, by simp⟩, fun q hq => hq.1.two_le⟩, by simp⟩

theorem case_2 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 2 r} q ∧ 2 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 2 0 1 11 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by decide +kernel)

theorem case_3 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 3 r} q ∧ 3 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 3 1 0 101 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by decide +kernel)

theorem case_4 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 4 r} q ∧ 4 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 4 0 7 1117 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by decide +kernel)

theorem case_5 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 5 r} q ∧ 5 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 5 3 0 10111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by decide +kernel)

theorem case_6 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 6 r} q ∧ 6 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 6 4 0 101111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by decide +kernel)

theorem case_7 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 7 r} q ∧ 7 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 7 1 5 1111151 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111151 (by decide +kernel)

theorem case_8 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 8 r} q ∧ 8 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 8 3 0 11110111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11110111 (by decide +kernel)

theorem case_9 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 9 r} q ∧ 9 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 9 7 0 101111111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_101111111 (by decide +kernel)

theorem case_10 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 10 r} q ∧ 10 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 10 1 2 1111111121 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111121 (by decide +kernel)

theorem case_11 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 11 r} q ∧ 11 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 11 0 3 11111111113 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111113 (by decide +kernel)

theorem case_12 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 12 r} q ∧ 12 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 12 10 0 101111111111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_101111111111 (by decide +kernel)

theorem case_13 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 13 r} q ∧ 13 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 13 3 8 1111111118111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111118111 (by decide +kernel)

theorem case_14 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 14 r} q ∧ 14 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 14 2 4 11111111111411 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111411 (by decide +kernel)

theorem case_15 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 15 r} q ∧ 15 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 15 3 6 111111111116111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111116111 (by decide +kernel)

theorem case_16 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 16 r} q ∧ 16 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 16 1 8 1111111111111181 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111181 (by decide +kernel)

theorem case_17 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 17 r} q ∧ 17 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 17 7 0 11111111101111111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111101111111 (by decide +kernel)

theorem case_18 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 18 r} q ∧ 18 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 18 16 0 101111111111111111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_101111111111111111 (by decide +kernel)

theorem case_19 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 19 r} q ∧ 19 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 19 0 1 1111111111111111111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111 (by decide +kernel)

theorem case_20 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 20 r} q ∧ 20 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 20 17 0 11011111111111111111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11011111111111111111 (by decide +kernel)

theorem case_21 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 21 r} q ∧ 21 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 21 3 9 111111111111111119111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111119111 (by decide +kernel)

theorem case_22 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 22 r} q ∧ 22 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 22 2 5 1111111111111111111511 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111511 (by decide +kernel)

theorem case_23 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 23 r} q ∧ 23 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 23 0 1 11111111111111111111111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111111111111 (by decide +kernel)

theorem case_24 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 24 r} q ∧ 24 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 24 20 0 111011111111111111111111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111011111111111111111111 (by decide +kernel)

theorem case_25 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 25 r} q ∧ 25 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 25 3 8 1111111111111111111118111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111118111 (by decide +kernel)

theorem case_26 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 26 r} q ∧ 26 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 26 13 0 11111111111101111111111111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111101111111111111 (by decide +kernel)

theorem case_27 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 27 r} q ∧ 27 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 27 1 9 111111111111111111111111191 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111111111111111111111111191 (by decide +kernel)

theorem case_28 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 28 r} q ∧ 28 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 28 2 5 1111111111111111111111111511 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_1111111111111111111111111511 (by decide +kernel)

theorem case_29 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 29 r} q ∧ 29 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 29 5 0 11111111111111111111111011111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_11111111111111111111111011111 (by decide +kernel)

theorem case_30 : ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate 30 r} q ∧ 30 - 1 ≤ (Nat.digits 10 q).count 1 :=
  caseN 30 24 0 111110111111111111111111111111 hard (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pr_111110111111111111111111111111 (by decide +kernel)

end A241100Aux

open A241100Aux in
theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1.H1 := by
  intro n hn1 hn30
  interval_cases n
  exacts [case_1, case_2, case_3, case_4, case_5, case_6, case_7, case_8, case_9, case_10, case_11, case_12, case_13, case_14, case_15, case_16, case_17, case_18, case_19, case_20, case_21, case_22, case_23, case_24, case_25, case_26, case_27, case_28, case_29, case_30]
