import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Pampasgras
-- For each n with 215 < n <= 225 the file names one prime q_n with n digits: all digits 1 except
-- one digit e at place j (leading digit 1, so q_n < 1333...3). Primality: a list of certificates per n
-- (each factor of the certified part F of p - 1 is a small prime or certified earlier in the list), checked
-- by kernel evaluation of fuel-bounded powMod and oddNoDiv (decide +kernel). An entry uses Pocklington's
-- criterion (p < F^2, pock_sound) or the cube-root test of Brillhart, Lehmer and Selfridge (1975, Theorem 5:
-- p < F^3 and a non-square check, cube_sound); both are proved below.
-- q_n is a candidate below 2 * 10^(n-1), contradicting the premise of H1.

namespace A241100P

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc % m
    | false =>
      powMod m fuel (b * b % m) (e / 2)
        (match e % 2 == 1 with | true => acc * b % m | false => acc)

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
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [powMod, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

/-- Product of the prime powers `f ^ e` of a factor list. -/
def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: r => x.1 ^ x.2 * prodF r

/-- Each prime power is coprime to the product of the later ones. -/
def copChain : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: r => (Nat.gcd (x.1 ^ x.2) (prodF r) == 1) && copChain r

theorem pow_dvd_prodF : ∀ fs : List (ℕ × ℕ), ∀ x ∈ fs, x.1 ^ x.2 ∣ prodF fs
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: r, x, hx => by
    simp only [prodF]
    rcases List.mem_cons.1 hx with rfl | h
    · exact dvd_mul_right _ _
    · exact (pow_dvd_prodF r x h).mul_left _

theorem prodF_dvd (m : ℕ) : ∀ fs : List (ℕ × ℕ), copChain fs = true →
    (∀ x ∈ fs, x.1 ^ x.2 ∣ m) → prodF fs ∣ m
  | [], _, _ => one_dvd _
  | x :: r, h, hd => by
    simp only [copChain, Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (hd x List.mem_cons_self)
      (prodF_dvd m r h.2 (fun y hy => hd y (List.mem_cons_of_mem _ hy)))

/-- Pocklington's test: `F = prodF fs` divides `p - 1`, `F ^ 2 > p`, `a ^ (p - 1) ≡ 1`, and
`a ^ ((p - 1) / f) - 1` is coprime to `p` for each prime `f` of `fs`. -/
def pockOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let F := prodF fs
  Nat.ble 3 p && Nat.blt p (2 ^ 1024) && ((p - 1) % F == 0) &&
    Nat.blt p (F * F) && (powMod p 1024 a (p - 1) 1 == 1) && copChain fs &&
    fs.all (fun x => Nat.gcd (powMod p 1024 a ((p - 1) / x.1) 1 + p - 1) p == 1)

theorem pock_sound (p a : ℕ) (fs : List (ℕ × ℕ)) (h : pockOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [pockOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h3, hbig⟩, hdiv⟩, hsq⟩, hpow⟩, hcop⟩, hall⟩ := h
  have hpm : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 = a ^ k % p := fun k hk => by
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
  by_contra hnp
  have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hqp : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq' : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact p.minFac.Prime := ⟨hq⟩
  have hmodq : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 ≡ a ^ k [MOD p.minFac] := fun k hk => by
    rw [hpm k hk]; exact (Nat.mod_modEq _ _).of_dvd hqp
  have hapow : (a : ZMod p.minFac) ^ (p - 1) = 1 := by
    have h1 : a ^ (p - 1) ≡ 1 [MOD p.minFac] := (hmodq _ le_rfl).symm.trans (by rw [hpow])
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2
    exact h2
  have hne : (a : ZMod p.minFac) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hapow; exact zero_ne_one hapow
  have hoq : orderOf (a : ZMod p.minFac) ∣ p.minFac - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hop : orderOf (a : ZMod p.minFac) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hapow
  have key : ∀ x ∈ fs, x.1 ^ x.2 ∣ p.minFac - 1 := by
    intro x hx
    have hg := hall x hx
    obtain ⟨t, ht⟩ := hop
    have hnd : ¬ x.1 ∣ t := by
      rintro ⟨s, rfl⟩
      have hdivk : (p - 1) / x.1 = orderOf (a : ZMod p.minFac) * s := by
        rw [ht, show orderOf (a : ZMod p.minFac) * (x.1 * s) =
          (orderOf (a : ZMod p.minFac) * s) * x.1 by ring, Nat.mul_div_cancel _ (hfs x hx).pos]
      have hone : (a : ZMod p.minFac) ^ ((p - 1) / x.1) = 1 := by
        rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
      have h1 : a ^ ((p - 1) / x.1) ≡ 1 [MOD p.minFac] := by
        have hone' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p.minFac) = ((1 : ℕ) : ZMod p.minFac) := by
          push_cast; exact hone
        exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hone'
      have h2 := (hmodq _ (Nat.div_le_self _ _)).trans h1
      have h3 : powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 ≡ 0 [MOD p.minFac] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [show powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 + 1 =
          powMod p 1024 a ((p - 1) / x.1) 1 + p by omega]
        calc powMod p 1024 a ((p - 1) / x.1) 1 + p ≡ 1 + 0 [MOD p.minFac] :=
              h2.add ((Nat.modEq_zero_iff_dvd).2 hqp)
          _ = 0 + 1 := by ring
      have h4 := Nat.dvd_gcd ((Nat.modEq_zero_iff_dvd).1 h3) hqp
      rw [hg] at h4
      exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
    have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
    have h1 : x.1 ^ x.2 ∣ orderOf (a : ZMod p.minFac) * t :=
      ht ▸ (pow_dvd_prodF fs x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
    exact (hcopt.dvd_of_dvd_mul_right h1).trans hoq
  have hFq : prodF fs ∣ p.minFac - 1 := prodF_dvd _ fs hcop key
  have hFle : prodF fs ≤ p.minFac - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hFq
  have hm := Nat.mul_le_mul hFle hFle
  have h2 := hq.two_le
  have : (p.minFac - 1) * (p.minFac - 1) < p.minFac ^ 2 := by
    rw [pow_two]; exact Nat.mul_lt_mul'' (by omega) (by omega)
  omega

/-- Check that `p` has no odd divisor `≥ d` up to `√p`, with fuel. -/
def oddNoDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match p % d == 0 with
      | true => false
      | false => oddNoDiv p fuel (d + 2)

theorem oddNoDiv_sound (p : ℕ) : ∀ fuel d, oddNoDiv p fuel d = true →
    ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → d % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [oddNoDiv] at h
  | succ f ih =>
    intro d h k hdk hk2 hkodd hdodd hdvd
    simp only [oddNoDiv] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hblt : Nat.blt p (d * d) = false := by
        cases hb : Nat.blt p (d * d)
        · rfl
        · rw [Nat.blt_eq] at hb; exact absurd hb hlt
      simp only [hblt] at h
      by_cases hmod : p % d = 0
      · have hbeq : (p % d == 0) = true := beq_iff_eq.2 hmod
        simp [hbeq] at h
      · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq] at h
        have hkne : k ≠ d := by
          intro heq; subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 2) h k (by omega) hk2 hkodd (by omega) hdvd

/-- Small primes by short-circuiting odd trial division (covers all `p < 10 ^ 6`). -/
def smallOK (p : ℕ) : Bool :=
  (p == 2) || (Nat.ble 3 p && (p % 2 != 0) && oddNoDiv p 505 3)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : p.minFac ≠ 2 := by
      intro h2; rw [h2] at hqp
      exact hodd (Nat.mod_eq_zero_of_dvd hqp)
    have hq3 : 3 ≤ p.minFac := by have := hq.two_le; omega
    have hqodd : p.minFac % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hq with h2 | ho
      · exact absurd h2 hqne2
      · exact ho
    exact oddNoDiv_sound p 505 3 hnd p.minFac hq3 hsq hqodd rfl hqp

/-- Decimal value of a little-endian digit list. -/
def ofD : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * ofD t

theorem ofD_eq (L : List ℕ) : ofD L = Nat.ofDigits 10 L := by
  induction L with
  | nil => rfl
  | cons h t ih => simp [ofD, Nat.ofDigits_cons, ih]

theorem count_set_ge (d e : ℕ) : ∀ n j, n - 1 ≤ ((List.replicate n d).set j e).count d
  | 0, _ => by simp
  | n + 1, 0 => by
    simp only [List.replicate_succ, List.set_cons_zero, List.count_cons, List.count_replicate_self]
    omega
  | n + 1, j + 1 => by
    have := count_set_ge d e n j
    simp only [List.replicate_succ, List.set_cons_succ, List.count_cons_self]
    omega

/-- The `n`-digit number with all digits `1` except digit `e` at place `j` (from the right). -/
def qv (n j e : ℕ) : ℕ := ofD ((List.replicate n 1).set j e)

/-! Cube-root test (Brillhart, Lehmer and Selfridge 1975, Theorem 5): the Pocklington conditions with
`p < F ^ 3` instead of `p < F ^ 2`, plus a non-square check, so only a third of `p - 1` needs factoring. -/

/-- Under the Pocklington conditions every prime factor `q` of `p` is `1` modulo `prodF fs`. -/
theorem pock_factor (p a : ℕ) (fs : List (ℕ × ℕ)) (h3 : 3 ≤ p) (hbig : p < 2 ^ 1024)
    (hdiv : (p - 1) % prodF fs = 0) (hpow : powMod p 1024 a (p - 1) 1 = 1)
    (hcop : copChain fs = true)
    (hall : ∀ x ∈ fs, Nat.gcd (powMod p 1024 a ((p - 1) / x.1) 1 + p - 1) p = 1)
    (hfs : ∀ x ∈ fs, x.1.Prime) (q : ℕ) (hq : q.Prime) (hqp : q ∣ p) : prodF fs ∣ q - 1 := by
  have hpm : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 = a ^ k % p := fun k hk => by
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
  have : Fact q.Prime := ⟨hq⟩
  have hmodq : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 ≡ a ^ k [MOD q] := fun k hk => by
    rw [hpm k hk]; exact (Nat.mod_modEq _ _).of_dvd hqp
  have hapow : (a : ZMod q) ^ (p - 1) = 1 := by
    have h1 : a ^ (p - 1) ≡ 1 [MOD q] := (hmodq _ le_rfl).symm.trans (by rw [hpow])
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2
    exact h2
  have hne : (a : ZMod q) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hapow; exact zero_ne_one hapow
  have hoq : orderOf (a : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hop : orderOf (a : ZMod q) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hapow
  have key : ∀ x ∈ fs, x.1 ^ x.2 ∣ q - 1 := by
    intro x hx
    have hg := hall x hx
    obtain ⟨t, ht⟩ := hop
    have hnd : ¬ x.1 ∣ t := by
      rintro ⟨s, rfl⟩
      have hdivk : (p - 1) / x.1 = orderOf (a : ZMod q) * s := by
        rw [ht, show orderOf (a : ZMod q) * (x.1 * s) =
          (orderOf (a : ZMod q) * s) * x.1 by ring, Nat.mul_div_cancel _ (hfs x hx).pos]
      have hone : (a : ZMod q) ^ ((p - 1) / x.1) = 1 := by
        rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
      have h1 : a ^ ((p - 1) / x.1) ≡ 1 [MOD q] := by
        have hone' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
          push_cast; exact hone
        exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hone'
      have h2 := (hmodq _ (Nat.div_le_self _ _)).trans h1
      have h3' : powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 ≡ 0 [MOD q] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [show powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 + 1 =
          powMod p 1024 a ((p - 1) / x.1) 1 + p by omega]
        calc powMod p 1024 a ((p - 1) / x.1) 1 + p ≡ 1 + 0 [MOD q] :=
              h2.add ((Nat.modEq_zero_iff_dvd).2 hqp)
          _ = 0 + 1 := by ring
      have h4 := Nat.dvd_gcd ((Nat.modEq_zero_iff_dvd).1 h3') hqp
      rw [hg] at h4
      exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
    have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
    have h1 : x.1 ^ x.2 ∣ orderOf (a : ZMod q) * t :=
      ht ▸ (pow_dvd_prodF fs x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
    exact (hcopt.dvd_of_dvd_mul_right h1).trans hoq
  exact prodF_dvd _ fs hcop key

/-- The cube-root test: Pocklington's conditions with `p < F ^ 3`, and, writing
`(p - 1) / F = c2 * F + c1` with `c1 < F`, the number `c1 ^ 2 - 4 * c2` is negative or lies strictly
between `s ^ 2` and `(s + 1) ^ 2`, so it is not a square. -/
def cubeOK (p a : ℕ) (fs : List (ℕ × ℕ)) (s : ℕ) : Bool :=
  let F := prodF fs
  let c1 := (p - 1) / F % F
  let c2 := (p - 1) / F / F
  Nat.ble 3 p && Nat.blt p (2 ^ 1024) && ((p - 1) % F == 0) &&
    Nat.blt p (F * F * F) && (powMod p 1024 a (p - 1) 1 == 1) && copChain fs &&
    fs.all (fun x => Nat.gcd (powMod p 1024 a ((p - 1) / x.1) 1 + p - 1) p == 1) &&
    (Nat.blt (c1 * c1) (4 * c2) ||
      (Nat.blt (s * s) (c1 * c1 - 4 * c2) && Nat.blt (c1 * c1 - 4 * c2) ((s + 1) * (s + 1))))

theorem add_le_mul_add_one {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) : u + v ≤ u * v + 1 := by
  nlinarith

theorem cube_sound (p a : ℕ) (fs : List (ℕ × ℕ)) (s : ℕ) (h : cubeOK p a fs s = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [cubeOK, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h3, hbig⟩, hdiv⟩, hcube⟩, hpow⟩, hcop⟩, hall⟩, hsq⟩ := h
  have key := pock_factor p a fs h3 hbig hdiv hpow hcop hall hfs
  clear hbig hpow hcop hall hdiv
  obtain ⟨F, hF⟩ : ∃ F, prodF fs = F := ⟨_, rfl⟩
  rw [hF] at key hcube hsq
  have hF0 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with rfl | h0
    · simp at hcube
    · exact h0
  have big : ∀ t, t.Prime → t ∣ p → F + 1 ≤ t := fun t ht htp => by
    have := Nat.le_of_dvd (by have := ht.two_le; omega) (key t ht htp)
    omega
  by_contra hnp
  have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨r, hr⟩ := Nat.minFac_dvd p
  have hr2 : 2 ≤ r := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      · omega
      · have hm : p.minFac = p := by omega
        rw [hm] at hq
        exact (hnp hq).elim
    · exact h
  have hrp : r ∣ p := Dvd.intro_left _ hr.symm
  have hqr : p.minFac ≤ r := Nat.minFac_le_of_dvd hr2 hrp
  have hqF := big _ hq (Nat.minFac_dvd p)
  have hrprime : r.Prime := by
    by_contra hrn
    have h1 := Nat.minFac_sq_le_self (by omega) hrn
    have h2 := big _ (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd r).trans hrp)
    have h3' : (F + 1) * (F + 1) ≤ r :=
      calc (F + 1) * (F + 1) ≤ r.minFac * r.minFac := Nat.mul_le_mul h2 h2
        _ = r.minFac ^ 2 := (pow_two _).symm
        _ ≤ r := h1
    have h4 : (F + 1) * ((F + 1) * (F + 1)) ≤ p.minFac * r := Nat.mul_le_mul hqF h3'
    rw [← hr] at h4
    have h5 : (F + 1) * ((F + 1) * (F + 1)) = F * F * F + (3 * (F * F) + 3 * F + 1) := by ring
    omega
  obtain ⟨u, hu⟩ := key _ hq (Nat.minFac_dvd p)
  obtain ⟨v, hv⟩ := key _ hrprime hrp
  have hq2 := hq.two_le
  have hr2' := hrprime.two_le
  have hqu : p.minFac = F * u + 1 := by omega
  have hrv : r = F * v + 1 := by omega
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | h0
    · omega
    · exact h0
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | h0
    · omega
    · exact h0
  have huv : u ≤ v := Nat.le_of_mul_le_mul_left (by omega : F * u ≤ F * v) hF0
  have hp : p = F * ((u + v) + F * (u * v)) + 1 := by rw [hr, hqu, hrv]; ring
  have e2 : p = F * F * (u * v) + (F * (u + v) + 1) := by rw [hp]; ring
  have huvF : u * v < F := Nat.lt_of_mul_lt_mul_left (by omega : F * F * (u * v) < F * F * F)
  have hsum : u + v ≤ u * v + 1 := add_le_mul_add_one hu1 hv1
  have hR : (p - 1) / F = (u + v) + F * (u * v) := by
    rw [show p - 1 = F * ((u + v) + F * (u * v)) by omega, Nat.mul_div_cancel_left _ hF0]
  rw [hR] at hsq
  rcases Nat.lt_or_ge (u + v) F with hlt | hge
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hF0,
      Nat.div_eq_of_lt hlt, zero_add] at hsq
    obtain ⟨d, rfl⟩ : ∃ d, v = u + d := ⟨v - u, by omega⟩
    have hI : (u + (u + d)) * (u + (u + d)) = 4 * (u * (u + d)) + d * d := by ring
    have hD : (u + (u + d)) * (u + (u + d)) - 4 * (u * (u + d)) = d * d := by omega
    rw [hD] at hsq
    rcases hsq with hlt2 | ⟨hs1, hs2⟩
    · omega
    · have hsd : s < d := by
        by_contra hc
        have := Nat.mul_self_le_mul_self (not_lt.1 hc)
        omega
      have : (s + 1) * (s + 1) ≤ d * d := Nat.mul_self_le_mul_self (by omega : s + 1 ≤ d)
      omega
  · have hEq : u + v = F := by omega
    have hu' : u = 1 := by
      by_contra hne
      have h2u : 2 ≤ u := by omega
      have : 2 * v ≤ u * v := Nat.mul_le_mul_right v h2u
      omega
    subst hu'
    have hp3 : p = F * F * F + 1 := by rw [hp, ← hEq]; ring
    omega

/-! The `N + 1` test below (QE, qmul, qpow, lucOK, luc_sound) is copied from a241-h1/gen/infra_luc.lean (run a241, 22 Dec 2026, same owner). -/

/-- `a + b x` in the ring `ZMod p [x] / (x ^ 2 - P x - R)`. -/
structure QE (p P R : ℕ) where
  a : ZMod p
  b : ZMod p

theorem QE.ext' {p P R : ℕ} {u v : QE p P R} (h1 : u.a = v.a) (h2 : u.b = v.b) : u = v := by
  cases u; cases v; simp only at h1 h2; subst h1; subst h2; rfl

/-- The product, using `x ^ 2 = P x + R`. -/
def QE.mul' {p P R : ℕ} (u v : QE p P R) : QE p P R :=
  ⟨u.a * v.a + u.b * v.b * R, u.a * v.b + u.b * v.a + u.b * v.b * P⟩

theorem QE.mul'_assoc {p P R : ℕ} (u v w : QE p P R) :
    QE.mul' (QE.mul' u v) w = QE.mul' u (QE.mul' v w) :=
  QE.ext' (by simp only [QE.mul']; ring) (by simp only [QE.mul']; ring)

theorem QE.mul'_comm {p P R : ℕ} (u v : QE p P R) : QE.mul' u v = QE.mul' v u :=
  QE.ext' (by simp only [QE.mul']; ring) (by simp only [QE.mul']; ring)

theorem QE.one_mul' {p P R : ℕ} (u : QE p P R) : QE.mul' ⟨1, 0⟩ u = u :=
  QE.ext' (by simp only [QE.mul']; ring) (by simp only [QE.mul']; ring)

theorem QE.mul_one' {p P R : ℕ} (u : QE p P R) : QE.mul' u ⟨1, 0⟩ = u :=
  QE.ext' (by simp only [QE.mul']; ring) (by simp only [QE.mul']; ring)

instance (p P R : ℕ) : CommMonoid (QE p P R) where
  mul := QE.mul'
  one := ⟨1, 0⟩
  mul_assoc := QE.mul'_assoc
  one_mul := QE.one_mul'
  mul_one := QE.mul_one'
  mul_comm := QE.mul'_comm

theorem QE.mul_a {p P R : ℕ} (u v : QE p P R) : (u * v).a = u.a * v.a + u.b * v.b * R := rfl

theorem QE.mul_b {p P R : ℕ} (u v : QE p P R) :
    (u * v).b = u.a * v.b + u.b * v.a + u.b * v.b * P := rfl

theorem QE.one_a {p P R : ℕ} : (1 : QE p P R).a = 1 := rfl

theorem QE.one_b {p P R : ℕ} : (1 : QE p P R).b = 0 := rfl

/-- `u * v` with coordinates reduced mod `N`. -/
def qmul (N P R : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + u.2 * v.2 * R) % N, (u.1 * v.2 + u.2 * v.1 + u.2 * v.2 * P) % N)

/-- `acc * b ^ e` by repeated squaring, with fuel. -/
def qpow (N P R : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc
    | false =>
      qpow N P R fuel (qmul N P R b b) (e / 2)
        (match e % 2 == 1 with | true => qmul N P R acc b | false => acc)

/-- A coordinate pair as an element of `QE p P R`. -/
def toQ (p P R : ℕ) (u : ℕ × ℕ) : QE p P R := ⟨u.1, u.2⟩

theorem cast_mod_dvd {p N : ℕ} (h : p ∣ N) (x : ℕ) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq x N).of_dvd h)

theorem toQ_qmul {N p P R : ℕ} (h : p ∣ N) (u v : ℕ × ℕ) :
    toQ p P R (qmul N P R u v) = toQ p P R u * toQ p P R v := by
  apply QE.ext'
  · simp only [toQ, qmul, QE.mul_a, cast_mod_dvd h]; push_cast; ring
  · simp only [toQ, qmul, QE.mul_b, cast_mod_dvd h]; push_cast; ring

theorem qpow_eq {N p P R : ℕ} (h : p ∣ N) : ∀ fuel b e acc, e < 2 ^ fuel →
    toQ p P R (qpow N P R fuel b e acc) = toQ p P R acc * toQ p P R b ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [qpow]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [qpow]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [qpow, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega), toQ_qmul h]
      have he' : toQ p P R b ^ e =
          (toQ p P R b * toQ p P R b) ^ (e / 2) * toQ p P R b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true, toQ_qmul h, mul_assoc]
        congr 1
        exact mul_comm _ _
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        rfl

/-- The `N + 1` test: `F = prodF fs` divides `N + 1`, `N < (F - 2) ^ 2`, `R` is coprime to `N`,
and in `ZMod N [x] / (x ^ 2 - P x - R)` the power `x ^ (N + 1)` has `x`-coefficient `0` while
for each prime `f` of `fs` the `x`-coefficient of `x ^ ((N + 1) / f)` is coprime to `N`. -/
def lucOK (N P R : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.ble 3 N && Nat.blt (N + 1) (2 ^ 1024) && ((N + 1) % prodF fs == 0) &&
    Nat.blt N ((prodF fs - 2) * (prodF fs - 2)) && copChain fs && (Nat.gcd R N == 1) &&
    ((qpow N P R 1024 (0, 1) (N + 1) (1, 0)).2 == 0) &&
    fs.all (fun x => Nat.gcd (qpow N P R 1024 (0, 1) ((N + 1) / x.1) (1, 0)).2 N == 1)

theorem sq_lt_aux (p : ℕ) (hp : 2 ≤ p) : p * p < (p - 1) * (p + 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  nlinarith

theorem luc_sound (N P R : ℕ) (fs : List (ℕ × ℕ)) (h : lucOK N P R fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : N.Prime := by
  simp only [lucOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h3, hbig⟩, hdiv⟩, hsq⟩, hcop⟩, hR⟩, hw⟩, hall⟩ := h
  by_contra hnp
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hpN : N.minFac ∣ N := Nat.minFac_dvd N
  have hp2 : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  generalize N.minFac = p at hp hpN hp2
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ : ∃ u : QE p P R, u = ⟨0, 1⟩ := ⟨_, rfl⟩
  have hx : ∀ k, k < 2 ^ 1024 → toQ p P R (qpow N P R 1024 (0, 1) k (1, 0)) = u ^ k := by
    intro k hk
    rw [qpow_eq hpN _ _ _ _ hk]
    have h1 : toQ p P R (1, 0) = 1 := QE.ext' (by simp [toQ, QE.one_a]) (by simp [toQ, QE.one_b])
    have h2 : toQ p P R (0, 1) = u := QE.ext' (by simp [toQ, hu]) (by simp [toQ, hu])
    rw [h1, h2, one_mul]
  have hndvd : ∀ m : ℕ, Nat.gcd m N = 1 → (m : ZMod p) ≠ 0 := by
    intro m hm h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.dvd_gcd h0 hpN
    rw [hm] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hN1 : (u ^ (N + 1)).b = 0 := by
    rw [← hx _ hbig]; simp only [toQ]; rw [hw]; simp
  have hq : ∀ x ∈ fs, (u ^ ((N + 1) / x.1)).b ≠ 0 := by
    intro x hx'
    rw [← hx _ (lt_of_le_of_lt (Nat.div_le_self _ _) hbig)]
    exact hndvd _ (hall x hx')
  have hsc : ∀ (c : ZMod p) (z : QE p P R), (⟨c, 0⟩ * z : QE p P R) = ⟨c * z.a, c * z.b⟩ := by
    intro c z; apply QE.ext' <;> simp [QE.mul_a, QE.mul_b]
  have hscpow : ∀ (c : ZMod p) (m : ℕ), (⟨c, 0⟩ : QE p P R) ^ m = ⟨c ^ m, 0⟩ := by
    intro c m
    induction m with
    | zero => exact QE.ext' (by simp [QE.one_a]) (by simp [QE.one_b])
    | succ m ih => rw [pow_succ, mul_comm, ih, hsc]; exact QE.ext' (by simp [pow_succ, mul_comm]) (by simp)
  have hunit : IsUnit u := by
    have hRne := hndvd R hR
    refine isUnit_iff_exists_inv.2 ⟨⟨-(P : ZMod p) * (R : ZMod p)⁻¹, (R : ZMod p)⁻¹⟩, ?_⟩
    apply QE.ext'
    · simp only [hu, QE.mul_a, QE.one_a, zero_mul, one_mul, zero_add]
      exact inv_mul_cancel₀ hRne
    · simp only [hu, QE.mul_b, QE.one_b]; ring
  classical
  have hex : ∃ k, 0 < k ∧ (u ^ k).b = 0 := ⟨N + 1, by omega, hN1⟩
  obtain ⟨ht0, htb⟩ := Nat.find_spec hex
  have htmin : ∀ k, 0 < k → k < Nat.find hex → (u ^ k).b ≠ 0 :=
    fun k hk hkt hb => Nat.find_min hex hkt ⟨hk, hb⟩
  generalize Nat.find hex = t at ht0 htb htmin
  generalize hc : (u ^ t).a = c
  have hut : u ^ t = ⟨c, 0⟩ := QE.ext' hc htb
  have hcne : c ≠ 0 := by
    intro h0
    obtain ⟨w, hw1⟩ := (hunit.pow t).exists_right_inv
    rw [hut, h0] at hw1
    have h1 := congrArg QE.a hw1
    simp [QE.mul_a, QE.one_a] at h1
  have key : ∀ k, (u ^ k).b = 0 → t ∣ k := by
    intro k hk
    have hk' : u ^ k = ⟨c ^ (k / t), 0⟩ * u ^ (k % t) := by
      rw [← hscpow, ← hut, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hk', hsc] at hk
    have hb : (u ^ (k % t)).b = 0 := (mul_eq_zero.1 hk).resolve_left (pow_ne_zero _ hcne)
    by_contra hnd
    exact htmin (k % t) (Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h)))
      (Nat.mod_lt _ ht0) hb
  obtain ⟨s, hs⟩ := key _ hN1
  have hFt : prodF fs ∣ t := by
    apply prodF_dvd t fs hcop
    intro x hx'
    have hxp := hfs x hx'
    have hns : ¬ x.1 ∣ s := by
      rintro ⟨r, rfl⟩
      apply hq x hx'
      have : (N + 1) / x.1 = t * r := by
        rw [hs, show t * (x.1 * r) = (t * r) * x.1 by ring, Nat.mul_div_cancel _ hxp.pos]
      rw [this, pow_mul, hut, hscpow]
    have hcopt : Nat.Coprime (x.1 ^ x.2) s :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hxp).2 hns)
    have h1 : x.1 ^ x.2 ∣ t * s :=
      hs ▸ (pow_dvd_prodF fs x hx').trans (Nat.dvd_of_mod_eq_zero hdiv)
    exact hcopt.dvd_of_dvd_mul_right h1
  have aux : ∀ (s1 s2 : (ZMod p)ˣ) (k1 k2 : ℕ), k1 ≤ k2 → k2 < t →
      (⟨(s1 : ZMod p), 0⟩ : QE p P R) * u ^ k1 = ⟨(s2 : ZMod p), 0⟩ * u ^ k2 →
      s1 = s2 ∧ k1 = k2 := by
    intro s1 s2 k1 k2 hle hlt heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 : (⟨(s1 : ZMod p), 0⟩ : QE p P R) * u ^ k1 =
        ((⟨(s2 : ZMod p), 0⟩ : QE p P R) * u ^ d) * u ^ k1 := by
      rw [heq, pow_add, mul_assoc, mul_comm (u ^ k1) (u ^ d)]
    have h2 := (hunit.pow k1).mul_left_inj.1 h1
    have hb := congrArg QE.b h2
    rw [hsc] at hb
    have hdb : (u ^ d).b = 0 := by
      have : (s2 : ZMod p) * (u ^ d).b = 0 := hb.symm
      exact (mul_eq_zero.1 this).resolve_left (Units.ne_zero s2)
    have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt (key d hdb) (by omega)
    subst hd0
    have ha := congrArg QE.a h2
    rw [pow_zero, mul_one] at ha
    exact ⟨Units.ext ha, by omega⟩
  have hcount : (p - 1) * t ≤ p * p := by
    have hinj : Function.Injective (fun st : (ZMod p)ˣ × Fin t =>
        (((⟨(st.1 : ZMod p), 0⟩ : QE p P R) * u ^ (st.2 : ℕ)).a,
          ((⟨(st.1 : ZMod p), 0⟩ : QE p P R) * u ^ (st.2 : ℕ)).b)) := by
      rintro ⟨s1, k1, hk1⟩ ⟨s2, k2, hk2⟩ heq
      simp only [Prod.mk.injEq] at heq
      have hz := QE.ext' heq.1 heq.2
      rcases le_total k1 k2 with hle | hle
      · obtain ⟨h1, h2⟩ := aux s1 s2 k1 k2 hle hk2 hz
        subst h1; subst h2; rfl
      · obtain ⟨h1, h2⟩ := aux s2 s1 k2 k1 hle hk1 hz.symm
        subst h1; subst h2; rfl
    have := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_prod, ZMod.card, Nat.totient_prime hp] using this
  have hF : prodF fs ≤ t := Nat.le_of_dvd ht0 hFt
  have hp2' : 2 ≤ p := hp.two_le
  have ht2 : t ≤ p + 2 := by
    by_contra hcon
    have h5 : (p - 1) * (p + 3) ≤ (p - 1) * t := Nat.mul_le_mul_left _ (by omega)
    exact lt_irrefl _ (lt_of_lt_of_le (sq_lt_aux p hp2') (h5.trans hcount))
  have h4 : prodF fs - 2 ≤ p := by omega
  have h5 := Nat.mul_le_mul h4 h4
  rw [pow_two] at hp2
  omega

/-- One certificate entry `(p, a, fs, s)`: Pocklington (`p < F ^ 2`), the cube-root test (`p < F ^ 3`
with the non-square witness `s`), or the `N + 1` test with `P = a`, `R = s` and `F = prodF fs` dividing
`p + 1`. -/
def entryOK (p a : ℕ) (fs : List (ℕ × ℕ)) (s : ℕ) : Bool :=
  pockOK p a fs || cubeOK p a fs s || lucOK p a s fs

theorem entry_sound (p a : ℕ) (fs : List (ℕ × ℕ)) (s : ℕ) (h : entryOK p a fs s = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [entryOK, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact pock_sound p a fs h hfs
  · exact cube_sound p a fs s h hfs
  · exact luc_sound p a s fs h hfs

/-- Entries `(p, a, fs, s)` checked in order; every factor is a small prime or an earlier entry. -/
def seqOK3 : List (ℕ × ℕ × List (ℕ × ℕ) × ℕ) → List ℕ → Bool
  | [], _ => true
  | x :: r, acc => entryOK x.1 x.2.1 x.2.2.1 x.2.2.2 &&
      x.2.2.1.all (fun f => smallOK f.1 || acc.contains f.1) && seqOK3 r (x.1 :: acc)

theorem seq3_sound : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ) × ℕ)) (acc : List ℕ), seqOK3 L acc = true →
    (∀ p ∈ acc, p.Prime) → ∀ x ∈ L, x.1.Prime
  | [], _, _, _ => fun _ hx => absurd hx List.not_mem_nil
  | x :: r, acc, h, hacc => by
    simp only [seqOK3, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨hp, hfs⟩, hr⟩ := h
    have hx : x.1.Prime :=
      entry_sound _ _ _ _ hp (fun f hf => (hfs f hf).elim (small_sound _) (hacc _))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact seq3_sound r (x.1 :: acc) hr (fun p hp => (List.mem_cons.1 hp).elim (· ▸ hx) (hacc p)) y hy

/-- One length `n` with mixed entries. -/
def rowOK3 (n j e : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ) × ℕ)) : Bool :=
  let q := qv n j e
  Nat.blt (j + 1) n && Nat.blt e 10 && Nat.blt (3 * q + 1) (4 * 10 ^ (n - 1)) &&
    seqOK3 L [] && (L.map (·.1)).contains q

theorem row3_sound (n j e : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ) × ℕ)) (h : rowOK3 n j e L = true) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d) ∧
      3 * q + 1 < 4 * 10 ^ (n - 1) := by
  simp only [rowOK3, Bool.and_eq_true, Nat.blt_eq, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨⟨⟨⟨hj, he⟩, hlt⟩, hseq⟩, ⟨x, hx, hxq⟩⟩ := h
  have hprime : (qv n j e).Prime := hxq ▸ seq3_sound L [] hseq (by simp) x hx
  have hdig : Nat.digits 10 (qv n j e) = (List.replicate n 1).set j e := by
    rw [qv, ofD_eq]
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl
      rcases List.mem_or_eq_of_mem_set hl with h | h
      · rw [List.eq_of_mem_replicate h]; norm_num
      · omega
    · intro hne
      rw [List.getLast_eq_getElem]
      simp only [List.length_set, List.length_replicate]
      rw [List.getElem_set_ne (by omega)]
      simp
  refine ⟨qv n j e, ⟨hprime, by rw [hdig]; simp, 1, by rw [hdig]; exact count_set_ge 1 e n j⟩, hlt⟩

end A241100P

namespace A241100P

set_option maxHeartbeats 0 in
def r216 : PLift (rowOK3 216 66 9 [(73390018363, 38, [(9661, 1), (421, 1)], 45), (37566148699468811, 2, [(73390018363, 1)], 0), (49361919391102017653, 50, [(37566148699468811, 1)], 12), (228602741, 2, [(3413, 1), (197, 1)], 0), (13208666374979, 11, [(228602741, 1)], 53), (6808433500315675507, 54, [(13208666374979, 1)], 10), (3329675450508060503405087070962629379082378562367288664953837781613570081037549900989, 23, [(49361919391102017653, 1), (6808433500315675507, 1), (6217, 1)], 43), (6659350901016121006810174141925258758164757124734577329907675563227140162075099801977, 25, [(3329675450508060503405087070962629379082378562367288664953837781613570081037549900989, 1)], 21), (144654172758542992635562471485805340933209336170038934650177530124534847144780381885919025476487077, 41, [(6659350901016121006810174141925258758164757124734577329907675563227140162075099801977, 1)], 2), (216318367787869216168230548552155722580078115327734030160929974671558629876992484407292343940249675586622832162427895811715628580184633911926692018792375350691, 60, [(144654172758542992635562471485805340933209336170038934650177530124534847144780381885919025476487077, 1)], 47), (6326917114813195896251010232854971381019553063427798608242015542318728170926223574315027427659293371597675587849240166499801106912338145572782612455871315101828496871464903, 2, [(216318367787869216168230548552155722580078115327734030160929974671558629876992484407292343940249675586622832162427895811715628580184633911926692018792375350691, 1)], 0), (111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111119111111111111111111111111111111111111111111111111111111111111111111, 2, [(6326917114813195896251010232854971381019553063427798608242015542318728170926223574315027427659293371597675587849240166499801106912338145572782612455871315101828496871464903, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r217 : PLift (rowOK3 217 213 7 [(1392356372354119, 3, [(35437, 1), (3, 8)], 0), (3443471576660298654915425978757309791107717, 2, [(1392356372354119, 1), (91711, 1), (37, 1)], 0), (512086308858344090301084646687346992679347659524638471581221170492336264526041898801, 63, [(3443471576660298654915425978757309791107717, 1)], 53), (241478395632623022534198873822591973173887823630119468381897492715025104227371265714801957, 26, [(512086308858344090301084646687346992679347659524638471581221170492336264526041898801, 1)], 19), (4807002055059992318522122331352940428656616330828245688918159037472756506710627809333736561580455419022923654922666446713491566719979591106047578570013312239, 21, [(241478395632623022534198873822591973173887823630119468381897492715025104227371265714801957, 1)], 33), (29907072341748539614900647451059372218180259359274771247941150516895596328591469033818684533679657672871041779907253840442125817388516638496463648392495760580937201073193199, 53, [(4807002055059992318522122331352940428656616330828245688918159037472756506710627809333736561580455419022923654922666446713491566719979591106047578570013312239, 1)], 50), (5884508923866039406576728851003431658820471538557023506572538563904486234059863790851547638188603671865147122305004333025617583351707428781182352161542702273716176931946318578312129877973787367, 36, [(29907072341748539614900647451059372218180259359274771247941150516895596328591469033818684533679657672871041779907253840442125817388516638496463648392495760580937201073193199, 1)], 40), (78379518067155633602689583292923035877496808168558952679084043084601778858275061387185075915218542372218610547197413294166830891987258991324481965853260391663678849026847352616878084779209771183072001500319, 2, [(5884508923866039406576728851003431658820471538557023506572538563904486234059863790851547638188603671865147122305004333025617583351707428781182352161542702273716176931946318578312129877973787367, 1)], 0), (1117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(78379518067155633602689583292923035877496808168558952679084043084601778858275061387185075915218542372218610547197413294166830891987258991324481965853260391663678849026847352616878084779209771183072001500319, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r218 : PLift (rowOK3 218 53 0 [(2255333429, 2, [(832841, 1)], 0), (7769167349396904627670251023375013899, 2, [(2255333429, 1), (2861, 1), (1913, 1), (389, 1)], 0), (6398732843967387032776984764357801697299793, 30, [(7769167349396904627670251023375013899, 1)], 15), (38392397063804322196661908586146810183798759, 2, [(6398732843967387032776984764357801697299793, 1)], 0), (822417960246331396400521503945437179370611566043723878007960393, 2, [(38392397063804322196661908586146810183798759, 1)], 0), (73392941014385891273762108769611516166658340972577156364091496578267235971741472246590385738908587, 55, [(822417960246331396400521503945437179370611566043723878007960393, 1)], 7), (11987151940049973969958726295357763009885554150402916240662461058452985600411942270124689907730100911348840786469091325135508934995949223, 39, [(73392941014385891273762108769611516166658340972577156364091496578267235971741472246590385738908587, 1)], 27), (3666162455639131682777641099982545392651260687699310508735707072738619115511667568551655430849062408891500186452064470345926606003732264677617863291575328254990876660912752519381959, 12, [(11987151940049973969958726295357763009885554150402916240662461058452985600411942270124689907730100911348840786469091325135508934995949223, 1)], 57), (11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111111111111111111111111, 59, [(3666162455639131682777641099982545392651260687699310508735707072738619115511667568551655430849062408891500186452064470345926606003732264677617863291575328254990876660912752519381959, 1)], 13)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r219 : PLift (rowOK3 219 196 5 [(1043113, 3, [(887, 1), (7, 2)], 0), (150208273, 2, [(1043113, 1)], 0), (48925237848467, 34, [(150208273, 1)], 34), (101770819906468824635220139952995418940592227890069, 6, [(48925237848467, 1), (285161, 1), (701, 1), (163, 1), (43, 1)], 23), (3038673140767346165958402938716537218728202740341680203, 2, [(101770819906468824635220139952995418940592227890069, 1)], 0), (123766367421604081823771819866145458416940875921836943227824728989028100402624197566443151124859, 43, [(3038673140767346165958402938716537218728202740341680203, 1)], 25), (85226050479179498400041300836320421789940522749539662654901831489788001928723216854720116288083621319632981943204136105460041107505707, 35, [(123766367421604081823771819866145458416940875921836943227824728989028100402624197566443151124859, 1)], 37), (68578387388613533436672951843298364279801225819913423971860265028909010024629443335913167816267714407366584755053638219238565400750434085557345769, 2, [(85226050479179498400041300836320421789940522749539662654901831489788001928723216854720116288083621319632981943204136105460041107505707, 1)], 0), (1198541703658379906928344178914812569956493372457540677312647286572132151193555067594495101371465054179781858598226317595564562583757727970851467934314067706519, 2, [(68578387388613533436672951843298364279801225819913423971860265028909010024629443335913167816267714407366584755053638219238565400750434085557345769, 1)], 0), (25756309606122001018442942692946358008108114728335204030271124960471000510239625992096063540913045886030155192670209452013138851853727174163098612031624221266311192863492667334936825644924548123586076507347, 50, [(1198541703658379906928344178914812569956493372457540677312647286572132151193555067594495101371465054179781858598226317595564562583757727970851467934314067706519, 1)], 47), (111111111111111111111151111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(25756309606122001018442942692946358008108114728335204030271124960471000510239625992096063540913045886030155192670209452013138851853727174163098612031624221266311192863492667334936825644924548123586076507347, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r220 : PLift (rowOK3 220 117 8 [(7141707013361633, 44, [(925513, 1), (7, 2), (3, 3)], 62), (14283414026723267, 2, [(7141707013361633, 1)], 0), (3750787, 2, [(13, 2), (137, 1)], 0), (403224090955366011144854422118088558787484539342784501, 2, [(14283414026723267, 1), (3750787, 1), (57529, 1)], 0), (278621395264702627844916088012845304705211216933234605638983, 46, [(403224090955366011144854422118088558787484539342784501, 1)], 46), (142687490879034652358449947051135972419321823311039173041976203036609462354126563006193920209169999, 31, [(278621395264702627844916088012845304705211216933234605638983, 1)], 61), (387029858165853223253060408586517328039443523695599906267294062199727834109054158790886370159601761652459914325925926766847144721, 2, [(142687490879034652358449947051135972419321823311039173041976203036609462354126563006193920209169999, 1)], 0), (679545500992253495491957149538143741966952582264808407402064985048237967411067018108387555555325230276855971026356707346517785863934646717901940127294147782009961628362333775557599, 62, [(387029858165853223253060408586517328039443523695599906267294062199727834109054158790886370159601761652459914325925926766847144721, 1)], 15), (1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111118111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 50, [(679545500992253495491957149538143741966952582264808407402064985048237967411067018108387555555325230276855971026356707346517785863934646717901940127294147782009961628362333775557599, 1)], 24)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r221 : PLift (rowOK3 221 59 6 [(7599554380445110283, 42, [(51137, 1), (337, 1), (31, 1), (17, 1)], 38), (66775393561, 33, [(1663, 1), (439, 1)], 36), (1250902112070341779, 10, [(66775393561, 1)], 15), (17970886355105571495743423603115276580739269240307912257496876263383624654474061, 2, [(7599554380445110283, 1), (1250902112070341779, 1), (1753, 1)], 0), (1725205090090134863591368665899066551750969847069559576719700121284827966829509857, 2, [(17970886355105571495743423603115276580739269240307912257496876263383624654474061, 1)], 0), (13457754725043202253380725714357526227151417810636552198454304653106379155672739382941836708270338066058853150847017739, 2, [(1725205090090134863591368665899066551750969847069559576719700121284827966829509857, 1)], 0), (3223286522517589924596734426485955395201025073419364930434108758981146296126314708698464401128670006717478095471627377071391564167143608901480441940201, 47, [(13457754725043202253380725714357526227151417810636552198454304653106379155672739382941836708270338066058853150847017739, 1)], 50), (316968440143323200022143301176248186692854507861480673977861421033139156309037227789984297955626575342454752949422454835157834406867908672384821375576457143814908386656329, 2, [(3223286522517589924596734426485955395201025073419364930434108758981146296126314708698464401128670006717478095471627377071391564167143608901480441940201, 1)], 0), (37691808004331011149337544901575542764568848018687834303767345188350538787996949945455851670159464352994128946479422534491084481971507828326375491061419625429843836028123225191609745326664848027, 38, [(316968440143323200022143301176248186692854507861480673977861421033139156309037227789984297955626575342454752949422454835157834406867908672384821375576457143814908386656329, 1)], 46), (11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111611111111111111111111111111111111111111111111111111111111111, 2, [(37691808004331011149337544901575542764568848018687834303767345188350538787996949945455851670159464352994128946479422534491084481971507828326375491061419625429843836028123225191609745326664848027, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r222 : PLift (rowOK3 222 103 2 [(287374971209, 2, [(15907, 1), (641, 1)], 0), (9166112081682263, 54, [(287374971209, 1)], 42), (43742788899939227066009263, 56, [(9166112081682263, 1)], 41), (798344024076123969984372054083723431, 2, [(43742788899939227066009263, 1)], 0), (2551619269110662865425850896939151806756341, 2, [(798344024076123969984372054083723431, 1)], 0), (166539469415681262024235895734698067614292741667260686113189065605870701, 2, [(2551619269110662865425850896939151806756341, 1)], 0), (1998473632988175144290830748816376811371512900007128233358268787270448411, 36, [(166539469415681262024235895734698067614292741667260686113189065605870701, 1)], 55), (66551158461297422550978089021349671297221882854059977256294308735280478912020533, 45, [(1998473632988175144290830748816376811371512900007128233358268787270448411, 1)], 42), (343604675546364905328983413387473745004137863913748367455366819730696587110684946655016290022733285477, 53, [(66551158461297422550978089021349671297221882854059977256294308735280478912020533, 1)], 17), (1558145245252741097658437717772040777278500987794051203607221036721739561447698989992052155274151656715022417587787, 37, [(343604675546364905328983413387473745004137863913748367455366819730696587110684946655016290022733285477, 1)], 53), (5380038290276911301936895742914090308625749731552984307174110051262196447657000771454156055932249661169742094974089819172327333, 2, [(1558145245252741097658437717772040777278500987794051203607221036721739561447698989992052155274151656715022417587787, 1)], 0), (4589394914147517252567821760426563275341529673209778721413625092180638689503184849142130370269018408696096982248298426917570618025588411064814733431, 2, [(5380038290276911301936895742914090308625749731552984307174110051262196447657000771454156055932249661169742094974089819172327333, 1)], 0), (9477408206969349981595440022973205881284161725899862914940232334372783170935954525437924052724406115331465336901394572383291741700940381821963184533788802976641127737689222041971, 2, [(4589394914147517252567821760426563275341529673209778721413625092180638689503184849142130370269018408696096982248298426917570618025588411064814733431, 1)], 0), (111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 44, [(9477408206969349981595440022973205881284161725899862914940232334372783170935954525437924052724406115331465336901394572383291741700940381821963184533788802976641127737689222041971, 1)], 22)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r223 : PLift (rowOK3 223 151 5 [(1861738927, 20, [(11933, 1), (199, 1)], 58), (290431272611, 2, [(1861738927, 1)], 9), (12572188928784967, 36, [(290431272611, 1)], 33), (6710531562628263985919, 53, [(12572188928784967, 1)], 50), (161052757503078335662057, 2, [(6710531562628263985919, 1)], 0), (717983178219688411238261153533, 59, [(161052757503078335662057, 1)], 1), (9099483288805255898920032201957709817699231786711, 19, [(717983178219688411238261153533, 1)], 16), (3581066257040299663524180219989657570568874397642895733136959553051, 13, [(9099483288805255898920032201957709817699231786711, 1)], 2), (69762180878188663275870089227019183750301723207097626063385911603721378474168581490125695009436293073310124985787754567129353, 2, [(3581066257040299663524180219989657570568874397642895733136959553051, 1)], 0), (213703493084320528708847033758715597114707717996747980733823950465042357234502108650202461137313765027204226652685040250095958218583638645800450253, 2, [(69762180878188663275870089227019183750301723207097626063385911603721378474168581490125695009436293073310124985787754567129353, 1)], 0), (1111111111111111111111111111111111111111111111111111111111111111111111151111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 50, [(213703493084320528708847033758715597114707717996747980733823950465042357234502108650202461137313765027204226652685040250095958218583638645800450253, 1)], 24)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r224 : PLift (rowOK3 224 209 0 [(168028097, 2, [(138181, 1)], 0), (20144216436941, 17, [(168028097, 1)], 39), (2203661247514668619841, 2, [(20144216436941, 1)], 0), (100025953077953001727, 2, [(1913, 1), (1433, 1), (11, 2), (3, 4)], 0), (297879775431109811011167611476218229409253292857715477819529440900870638440317, 2, [(2203661247514668619841, 1), (100025953077953001727, 1)], 0), (13947045646727416603503295362314256387391495343075496419054945846068354611169834914751, 35, [(297879775431109811011167611476218229409253292857715477819529440900870638440317, 1)], 30), (924042091187000144004431775076077195502997512073896739464633100887476054098572791183751735136723, 13, [(13947045646727416603503295362314256387391495343075496419054945846068354611169834914751, 1)], 33), (39744502833483487506877048782855122061982943678351159782538174713869331020218351331952187378660866176275028684287730661, 2, [(924042091187000144004431775076077195502997512073896739464633100887476054098572791183751735136723, 1)], 0), (4181238918642065063838046108008429010282394516073449293788078736064275501739094015233122731047334005912089298783606396803263501957415752039913873026504101156759213070830601382666907906232041593209872909314511, 14, [(39744502833483487506877048782855122061982943678351159782538174713869331020218351331952187378660866176275028684287730661, 1)], 39), (172345299515654385519862292520904760980991099357988941581051381607472329651941222311193759644184442946832729773200617525617026160348163977259630596739533018415729483950054442501354599585133152530705279845128583587877, 2, [(4181238918642065063838046108008429010282394516073449293788078736064275501739094015233122731047334005912089298783606396803263501957415752039913873026504101156759213070830601382666907906232041593209872909314511, 1)], 0), (11111111111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 12, [(172345299515654385519862292520904760980991099357988941581051381607472329651941222311193759644184442946832729773200617525617026160348163977259630596739533018415729483950054442501354599585133152530705279845128583587877, 1)], 38)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r225 : PLift (rowOK3 225 191 3 [(30373573, 2, [(3121, 1), (811, 1)], 0), (3357412493725857633915216544093, 17, [(30373573, 1), (181031, 1), (53129, 1)], 36), (2855279043055887225271844201730413338727703086987, 31, [(3357412493725857633915216544093, 1)], 29), (7588049596204402945843572522541224050297572582149702401363, 25, [(2855279043055887225271844201730413338727703086987, 1)], 34), (3613580978704460770869626106684581717232710015071331277577087861, 2, [(7588049596204402945843572522541224050297572582149702401363, 1)], 0), (111668084038884198573866420390408394907230714008744339109444394402897336968936260855729756498320136085355902513629217036920459, 23, [(3613580978704460770869626106684581717232710015071331277577087861, 1)], 51), (111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(111668084038884198573866420390408394907230714008744339109444394402897336968936260855729756498320136085355902513629217036920459, 1)], 0)] = true) := ⟨by decide +kernel⟩

theorem core (n : ℕ) (h1 : 215 < n) (h2 : n ≤ 225) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d) ∧
      3 * q + 1 < 4 * 10 ^ (n - 1) := by
  interval_cases n
  · exact row3_sound _ _ _ _ r216.down
  · exact row3_sound _ _ _ _ r217.down
  · exact row3_sound _ _ _ _ r218.down
  · exact row3_sound _ _ _ _ r219.down
  · exact row3_sound _ _ _ _ r220.down
  · exact row3_sound _ _ _ _ r221.down
  · exact row3_sound _ _ _ _ r222.down
  · exact row3_sound _ _ _ _ r223.down
  · exact row3_sound _ _ _ _ r224.down
  · exact row3_sound _ _ _ _ r225.down

end A241100P

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 hall
  exfalso
  obtain ⟨q, hq, hlt⟩ := A241100P.core n h1 h2
  have := hall q hq
  generalize 10 ^ (n - 1) = P at *
  omega
