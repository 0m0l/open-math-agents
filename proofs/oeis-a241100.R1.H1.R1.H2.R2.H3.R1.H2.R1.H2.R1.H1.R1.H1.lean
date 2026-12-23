import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1
-- Credit: @Pampasgras
-- For each n with 200 < n <= 215 the file names one prime q_n with n digits: all digits 1 except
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
def r201 : PLift (rowOK3 201 34 5 [(342050158858739, 49, [(155657, 1), (6217, 1)], 35), (249755563, 2, [(220243, 1)], 0), (83826317, 19, [(311, 1), (269, 1)], 63), (1579261203577030475765758926755323161643986173391503160925480671525791969764889, 3, [(342050158858739, 1), (249755563, 1), (83826317, 1), (67577, 1), (43, 1), (13, 1), (2, 3)], 0), (2921633226617506380166654014497347849041374420774280847712139242322715144065044651, 2, [(1579261203577030475765758926755323161643986173391503160925480671525791969764889, 1)], 0), (140238394877640306247999392695872696753985972197165480690182683631490326915122143247, 62, [(2921633226617506380166654014497347849041374420774280847712139242322715144065044651, 1)], 61), (44089164573541924177677712082956288742628690481631087161160923891390465535413473746624833448720125628119409433448663053492763482587486616796203840007, 2, [(140238394877640306247999392695872696753985972197165480690182683631490326915122143247, 1)], 0), (240894401781383669863444932094714865743748521279512371095561022286478002588824309688971301136427011372655251745106726007217263269643621023822664568361260828050352999045087977328800949, 2, [(44089164573541924177677712082956288742628690481631087161160923891390465535413473746624833448720125628119409433448663053492763482587486616796203840007, 1)], 0), (111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111151111111111111111111111111111111111, 38, [(240894401781383669863444932094714865743748521279512371095561022286478002588824309688971301136427011372655251745106726007217263269643621023822664568361260828050352999045087977328800949, 1)], 18)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r202 : PLift (rowOK3 202 187 2 [(20392817, 2, [(2437, 1), (523, 1)], 0), (266860403263, 2, [(20392817, 1)], 0), (7695181785004609267, 2, [(266860403263, 1)], 0), (38144117531878519785643975237395097, 2, [(7695181785004609267, 1)], 0), (263340960669519263793959873290888241262673, 41, [(38144117531878519785643975237395097, 1)], 15), (63793294358348363577031603465224512892917483557, 54, [(263340960669519263793959873290888241262673, 1)], 53), (2988531383319620283817460809740563665077053101527825108244053521, 15, [(63793294358348363577031603465224512892917483557, 1)], 63), (334715514931797471787555610690943130488629947371116412123333994351, 20, [(2988531383319620283817460809740563665077053101527825108244053521, 1)], 24), (99768281066867140897196163865037844224558145793916889638963669128065107951804381, 46, [(334715514931797471787555610690943130488629947371116412123333994351, 1)], 18), (19138773099806320202079796227515681690571224010109619802573634677998106985151043098591846369365549, 46, [(99768281066867140897196163865037844224558145793916889638963669128065107951804381, 1)], 30), (29877347298376648404264749092812455530333832089942026377599675359476064833449441870780745448752864888411, 2, [(19138773099806320202079796227515681690571224010109619802573634677998106985151043098591846369365549, 1)], 0), (249879171974010054384563527770522745094707475814469801278274534354082936621962281045616468035792898208489959485547871313183008836265542318848972496452689, 2, [(29877347298376648404264749092812455530333832089942026377599675359476064833449441870780745448752864888411, 1)], 0), (1111111111111121111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(249879171974010054384563527770522745094707475814469801278274534354082936621962281045616468035792898208489959485547871313183008836265542318848972496452689, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r203 : PLift (rowOK3 203 133 9 [(2081617, 2, [(2551, 1)], 0), (33756800107209170601201317189, 2, [(2081617, 1), (368653, 1), (3719, 1)], 0), (29858848013, 2, [(588839, 1)], 0), (776330048339, 2, [(29858848013, 1)], 0), (3800669, 2, [(1889, 1), (503, 1)], 0), (91216057, 2, [(3800669, 1)], 0), (1024931, 2, [(6029, 1)], 0), (2049863, 2, [(1024931, 1)], 0), (434494661387856772746330187052808135134307159291837695637436797447992192311967758111363433760163081573191926543, 2, [(33756800107209170601201317189, 1), (776330048339, 1), (91216057, 1), (2049863, 1), (167, 1)], 0), (84057337192094771255505037987236261823083063036598920598018522834288569524673282484224369895241149761149710109008781, 2, [(434494661387856772746330187052808135134307159291837695637436797447992192311967758111363433760163081573191926543, 1)], 0), (60075848580958694675564141295968463433263236283034825185601546820311394285776739783052935937168655180624651790763973826319287275287566055839351, 2, [(84057337192094771255505037987236261823083063036598920598018522834288569524673282484224369895241149761149710109008781, 1)], 0), (11111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(60075848580958694675564141295968463433263236283034825185601546820311394285776739783052935937168655180624651790763973826319287275287566055839351, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r204 : PLift (rowOK3 204 105 9 [(8468441, 2, [(211711, 1)], 0), (14226980881, 2, [(8468441, 1)], 0), (152598596929607, 2, [(14226980881, 1)], 0), (309850425045705570554035237, 2, [(152598596929607, 1)], 0), (20048937363237569, 3, [(10501, 1), (701, 1), (2, 6)], 0), (1651555803150212725487241256486868971217179184271195722557947434809381868976974221, 2, [(309850425045705570554035237, 1), (20048937363237569, 1)], 0), (366545302598373639855334110104393604053677437485614113390368837099786714693684892507024422685858963603437286703146906772620045922023571117658360584017117137, 2, [(1651555803150212725487241256486868971217179184271195722557947434809381868976974221, 1)], 0), (111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111119111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(366545302598373639855334110104393604053677437485614113390368837099786714693684892507024422685858963603437286703146906772620045922023571117658360584017117137, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r205 : PLift (rowOK3 205 155 8 [(11649807677, 2, [(5099, 1), (829, 1)], 0), (256295768893, 46, [(11649807677, 1)], 14), (486949658699793137, 2, [(256295768893, 1)], 0), (58601002254895553477716481, 2, [(486949658699793137, 1)], 0), (5274090202940599812994483291, 2, [(58601002254895553477716481, 1)], 0), (298235531091940611567429203078377839521, 52, [(5274090202940599812994483291, 1)], 12), (1904090693942120856808413110662432359258013933170743178831941862061, 2, [(298235531091940611567429203078377839521, 1)], 0), (1473062267968643708411023044310291353870463778208875739570572713749798066002529319078881409205547044790742055458541441, 2, [(1904090693942120856808413110662432359258013933170743178831941862061, 1)], 0), (16748621773849464079428298538791634928985560392472847170515706051551123307933591761822799932761092937052739313802666041674837861978617716090752876159766462699547, 2, [(1473062267968643708411023044310291353870463778208875739570572713749798066002529319078881409205547044790742055458541441, 1)], 0), (1111111111111111111111111111111111111111111111111811111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 12, [(16748621773849464079428298538791634928985560392472847170515706051551123307933591761822799932761092937052739313802666041674837861978617716090752876159766462699547, 1)], 38)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r206 : PLift (rowOK3 206 103 0 [(65267771771, 2, [(94837, 1), (68821, 1)], 0), (13168164561429877, 2, [(65267771771, 1)], 0), (5763481, 2, [(48029, 1)], 0), (291078844423, 13, [(5763481, 1)], 16), (12439951, 2, [(347, 1), (239, 1)], 0), (21993833369, 2, [(12439951, 1)], 0), (5363222357, 2, [(202753, 1)], 0), (984385009, 2, [(22123, 1), (103, 1)], 0), (102860539, 2, [(15131, 1)], 0), (44092859, 2, [(214043, 1)], 0), (2071723, 2, [(1069, 1), (19, 1)], 0), (11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 7, [(13168164561429877, 1), (291078844423, 1), (21993833369, 1), (5363222357, 1), (984385009, 1), (102860539, 1), (44092859, 1), (2071723, 1), (210631, 1), (4013, 1), (1237, 1), (613, 1), (11, 2), (103, 1), (37, 1), (13, 1), (7, 1), (5, 1), (3, 1), (2, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r207 : PLift (rowOK3 207 178 6 [(1985433038093383, 2, [(1303, 1), (277, 1), (137, 1)], 0), (11912598228560297, 27, [(1985433038093383, 1)], 38), (5527445578051977809, 2, [(11912598228560297, 1)], 0), (186812517103584207364124575185773627, 1, [(5527445578051977809, 1)], 11), (23414811883738615389760769914396598894157119, 43, [(186812517103584207364124575185773627, 1)], 39), (2445479366925081753756499615063173704649228223875159289809283, 2, [(23414811883738615389760769914396598894157119, 1)], 0), (51751234362868580072995044853966881937786967673646120890944046847, 2, [(2445479366925081753756499615063173704649228223875159289809283, 1)], 0), (502128564641779804850069241973645007802130621522461985351837375307531746742640029623242277, 2, [(51751234362868580072995044853966881937786967673646120890944046847, 1)], 0), (565265262011326002362133561172549069485155091799111064196191196340524268691788932337822359974255115100461237259, 20, [(502128564641779804850069241973645007802130621522461985351837375307531746742640029623242277, 1)], 34), (1483527449066939470395836034219009481919851607580950937850123478903183870704648779108973447712859367050509557460564523527682475270335573761944490272514685392517306150131, 2, [(565265262011326002362133561172549069485155091799111064196191196340524268691788932337822359974255115100461237259, 1)], 0), (111111111111111111111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 50, [(1483527449066939470395836034219009481919851607580950937850123478903183870704648779108973447712859367050509557460564523527682475270335573761944490272514685392517306150131, 1)], 24)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r208 : PLift (rowOK3 208 75 5 [(11213639, 2, [(6101, 1)], 0), (10321886096892441006566560571, 2, [(11213639, 1), (102587, 1), (1163, 1)], 0), (1163834859738142183, 2, [(278609, 1), (5231, 1)], 0), (75332702801130467221223, 20, [(1163834859738142183, 1)], 20), (3735073, 2, [(131, 1), (3, 4)], 0), (151023941681, 35, [(3735073, 1)], 43), (142151771404333462819, 18, [(151023941681, 1)], 45), (352077146887355755999983700496528924750560528950784892928105197677916882456942382905491653551302476670266474894419933891, 60, [(10321886096892441006566560571, 1), (75332702801130467221223, 1), (142151771404333462819, 1)], 11), (465070308245544089924101880568090013478787695218654689144010723175171147456440302097910412278832096464028630446357553160761078234654190042537793, 63, [(352077146887355755999983700496528924750560528950784892928105197677916882456942382905491653551302476670266474894419933891, 1)], 59), (927916217356976381217049884568005814392095205873037571715563921651588499056194760035492249965414686102420650553610066027318755269753152249842054716243644268797440821188744658682819, 14, [(465070308245544089924101880568090013478787695218654689144010723175171147456440302097910412278832096464028630446357553160761078234654190042537793, 1)], 16), (1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(927916217356976381217049884568005814392095205873037571715563921651588499056194760035492249965414686102420650553610066027318755269753152249842054716243644268797440821188744658682819, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r209 : PLift (rowOK3 209 129 9 [(751372123, 2, [(89513, 1)], 0), (14882017008185349124704703, 25, [(751372123, 1), (16651, 1)], 30), (2337517716764775977980819209521607141814309673943161677, 35, [(14882017008185349124704703, 1), (39883, 1)], 63), (167328846535738568040614784456803961957448184963616324994456869913445572061, 2, [(2337517716764775977980819209521607141814309673943161677, 1)], 0), (6681962094943199646681824797251060117709108138680172870836343134133741187879919616857062601372745201631098361, 49, [(167328846535738568040614784456803961957448184963616324994456869913445572061, 1)], 34), (377724963102898776780114777474603569300032847866607520392361382234483116044430855986851604648150315665355934338130568759433, 2, [(6681962094943199646681824797251060117709108138680172870836343134133741187879919616857062601372745201631098361, 1)], 0), (458093041493145842794105335246371035225624838478706312273348315141880572809245476501994353664301073857750447236483395117641792473849529688498309039875519619795545817, 44, [(377724963102898776780114777474603569300032847866607520392361382234483116044430855986851604648150315665355934338130568759433, 1)], 26), (11111111111111111111111111111111111111111111111111111111111111111111111111111119111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(458093041493145842794105335246371035225624838478706312273348315141880572809245476501994353664301073857750447236483395117641792473849529688498309039875519619795545817, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r210 : PLift (rowOK3 210 165 5 [(1089703, 2, [(60539, 1)], 0), (2562981457, 2, [(1089703, 1)], 0), (256113611035097, 2, [(2562981457, 1)], 0), (171829359799, 15, [(15661, 1), (461, 1)], 63), (179057407191521305364621799635848252620832582357130289692460233524847, 41, [(256113611035097, 1), (171829359799, 1), (44279, 1), (431, 1), (3, 3)], 44), (3304654409752702099437659550639624068028595643043583092536900820952008250586757188328197421124273, 2, [(179057407191521305364621799635848252620832582357130289692460233524847, 1)], 0), (143376418555492798822248640922257196095463239498207835664726620144587188919166098313566789399053944029416722795013579703750991136275801214578727863, 2, [(3304654409752702099437659550639624068028595643043583092536900820952008250586757188328197421124273, 1)], 0), (277564458134313372036098018420562750528477904404093431508059439996597746041786805412048364476484110635281376714003934914779116133888673092455618680555145113974206691304857, 2, [(143376418555492798822248640922257196095463239498207835664726620144587188919166098313566789399053944029416722795013579703750991136275801214578727863, 1)], 0), (641209753713363548822410062641620595842094994164394435169122306814633262507455486342404716740944002053552819050218835942153592566561814700059623037462073731307735747567617713866202644279, 2, [(277564458134313372036098018420562750528477904404093431508059439996597746041786805412048364476484110635281376714003934914779116133888673092455618680555145113974206691304857, 1)], 0), (1282419507426727097644820125283241191684189988328788870338244613629266525014910972684809433481888004107105638100437671884307185133123629400119246074924147462615471495135235427732405288559, 2, [(641209753713363548822410062641620595842094994164394435169122306814633262507455486342404716740944002053552819050218835942153592566561814700059623037462073731307735747567617713866202644279, 1)], 0), (111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(1282419507426727097644820125283241191684189988328788870338244613629266525014910972684809433481888004107105638100437671884307185133123629400119246074924147462615471495135235427732405288559, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r211 : PLift (rowOK3 211 118 4 [(682880124142397, 26, [(211, 1), (13, 2), (73, 1), (7, 1), (3, 1)], 52), (51799611052816888168278604567, 2, [(682880124142397, 1)], 0), (6122837304407, 29, [(22511, 1), (1361, 1)], 27), (27453577905500106599, 49, [(6122837304407, 1)], 3), (66875692740361, 39, [(758179, 1), (97789, 1)], 32), (690024259, 3, [(18439, 1), (3, 5)], 0), (2378211608681432505243975367464137754256738619813220750736740138164151280279509291657333344809691277029028743894226763439310570681043264292775179, 2, [(51799611052816888168278604567, 1), (27453577905500106599, 1), (66875692740361, 1), (690024259, 1), (19, 1), (2, 1)], 0), (1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111141111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 17, [(2378211608681432505243975367464137754256738619813220750736740138164151280279509291657333344809691277029028743894226763439310570681043264292775179, 1)], 14)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r212 : PLift (rowOK3 212 57 0 [(699274373801, 2, [(395383, 1), (239, 1)], 0), (1361318929, 2, [(57527, 1)], 0), (833805649, 2, [(2837, 1), (157, 1)], 0), (63423089, 2, [(2269, 1), (1747, 1)], 0), (26777693598016973103934528625750252869691917156499481244238773266213304549, 2, [(699274373801, 1), (1361318929, 1), (833805649, 1), (63423089, 1)], 0), (352626055668533496045957828137401109149154846951295746754222448743550167272631801002692171049533376691826657668109, 47, [(26777693598016973103934528625750252869691917156499481244238773266213304549, 1)], 5), (131621770715970919045569613354774157850451507373752723296597865586013976373730029018461225626700211757626614005503691400856212427, 14, [(352626055668533496045957828137401109149154846951295746754222448743550167272631801002692171049533376691826657668109, 1)], 10), (212896349115634262173456082429076630142612210410380376612553383477453488238449134745915093753055194572572352367673716745500698226445570405075010943, 2, [(131621770715970919045569613354774157850451507373752723296597865586013976373730029018461225626700211757626614005503691400856212427, 1)], 0), (11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111111111111111111111111111111111111111111111111111, 2, [(212896349115634262173456082429076630142612210410380376612553383477453488238449134745915093753055194572572352367673716745500698226445570405075010943, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r213 : PLift (rowOK3 213 85 8 [(3809369, 2, [(5737, 1)], 0), (463143083021, 2, [(3809369, 1)], 0), (102481304875139734129, 2, [(463143083021, 1)], 6), (1614888432309529925367233887066141217, 30, [(102481304875139734129, 1)], 11), (808753165722434353958166130313289178433777931637120108070390363, 2, [(1614888432309529925367233887066141217, 1)], 0), (5035035412674707807695648390512369982910701967532053265282302279427760591890253, 35, [(808753165722434353958166130313289178433777931637120108070390363, 1)], 18), (503503541267470780769564839051236998291070196753205326528230227942776059189025301, 2, [(5035035412674707807695648390512369982910701967532053265282302279427760591890253, 1)], 0), (5601047865127948216471675103433821837698785384289274134317919536274870876534685048405247324614541716610499146732717233, 2, [(503503541267470780769564839051236998291070196753205326528230227942776059189025301, 1)], 0), (348442279521514206886371391534759849837556636550265887895751848568361247825148022719835473670967281173532783540656214171941409105772303697419224409891, 2, [(5601047865127948216471675103433821837698785384289274134317919536274870876534685048405247324614541716610499146732717233, 1)], 0), (111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 30, [(348442279521514206886371391534759849837556636550265887895751848568361247825148022719835473670967281173532783540656214171941409105772303697419224409891, 1)], 21)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r214 : PLift (rowOK3 214 30 4 [(4489647983, 2, [(71699, 1)], 0), (137107249618284989, 14, [(4489647983, 1)], 13), (773476187834015247037182163, 2, [(137107249618284989, 1)], 0), (4710903408722149, 44, [(20261, 1), (1531, 1), (101, 1)], 24), (85533225664452357545261, 26, [(4710903408722149, 1)], 13), (9658580102214210289, 40, [(45523, 1), (7681, 1), (193, 1)], 11), (2658147259, 56, [(1453, 1), (97, 1)], 37), (44078666903129251835503385778564859758220716046817798482496898456536407523310741541151112158167258031708748585068773161366553886552660726938467483389, 30, [(773476187834015247037182163, 1), (85533225664452357545261, 1), (9658580102214210289, 1), (2658147259, 1)], 60), (3842136213024900195667221073808995264710917078855391779773263613542785509567035804239952177594170245780925291894936723304229805335989084798420430390240324279872332317763049423570025487389617449340430667, 2, [(44078666903129251835503385778564859758220716046817798482496898456536407523310741541151112158167258031708748585068773161366553886552660726938467483389, 1)], 0), (1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111114111111111111111111111111111111, 2, [(3842136213024900195667221073808995264710917078855391779773263613542785509567035804239952177594170245780925291894936723304229805335989084798420430390240324279872332317763049423570025487389617449340430667, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r215 : PLift (rowOK3 215 28 9 [(11234487172228843, 2, [(104597, 1), (14543, 1)], 0), (27600697, 2, [(127781, 1)], 0), (28035904790297, 2, [(27600697, 1)], 0), (2131608302451302009323051961837755481055712550158340331785849865384832809291553, 33, [(11234487172228843, 1), (28035904790297, 1), (9769, 1), (6029, 1), (683, 1)], 51), (3034018042078758475622384435138736398423246632966737338779744935118589232028775506001701724679348736809245193939133197519835198367, 2, [(2131608302451302009323051961837755481055712550158340331785849865384832809291553, 1)], 0), (9384481744541989869760464578315731783530889324176031464734157631780073046218863079467755448796150914315574916533204332140018695286844761264543727341833683, 22, [(3034018042078758475622384435138736398423246632966737338779744935118589232028775506001701724679348736809245193939133197519835198367, 1)], 41), (4160477226237686823226593930871642453158261114120482986905125838809544150134558515292549554628826753285286887992302104193497340699049173080705647187349855385993334256834860753528659, 43, [(9384481744541989869760464578315731783530889324176031464734157631780073046218863079467755448796150914315574916533204332140018695286844761264543727341833683, 1)], 18), (11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111, 2, [(4160477226237686823226593930871642453158261114120482986905125838809544150134558515292549554628826753285286887992302104193497340699049173080705647187349855385993334256834860753528659, 1)], 0)] = true) := ⟨by decide +kernel⟩

theorem core (n : ℕ) (h1 : 200 < n) (h2 : n ≤ 215) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d) ∧
      3 * q + 1 < 4 * 10 ^ (n - 1) := by
  interval_cases n
  · exact row3_sound _ _ _ _ r201.down
  · exact row3_sound _ _ _ _ r202.down
  · exact row3_sound _ _ _ _ r203.down
  · exact row3_sound _ _ _ _ r204.down
  · exact row3_sound _ _ _ _ r205.down
  · exact row3_sound _ _ _ _ r206.down
  · exact row3_sound _ _ _ _ r207.down
  · exact row3_sound _ _ _ _ r208.down
  · exact row3_sound _ _ _ _ r209.down
  · exact row3_sound _ _ _ _ r210.down
  · exact row3_sound _ _ _ _ r211.down
  · exact row3_sound _ _ _ _ r212.down
  · exact row3_sound _ _ _ _ r213.down
  · exact row3_sound _ _ _ _ r214.down
  · exact row3_sound _ _ _ _ r215.down

end A241100P

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2 hall
  exfalso
  obtain ⟨q, hq, hlt⟩ := A241100P.core n h1 h2
  have := hall q hq
  generalize 10 ^ (n - 1) = P at *
  omega
