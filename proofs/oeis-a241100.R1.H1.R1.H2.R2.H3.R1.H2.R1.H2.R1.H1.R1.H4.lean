import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H4: hypothesis H4 of reduction oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1
-- Credit: @Pampasgras
-- For each n with 245 < n <= 250 the file names one prime q_n with n digits: all digits 1 except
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
def r246 : PLift (rowOK3 246 76 0 [(2817742951, 2, [(727, 1), (3, 5)], 0), (112709718041, 2, [(2817742951, 1)], 0), (524126467, 2, [(773, 1), (271, 1)], 0), (672751945591233490280823049668604081520730754304193209632267, 2, [(112709718041, 1), (524126467, 1), (138469, 1), (1951, 1), (53, 1)], 0), (657958399787056901760683522438917724334385897908528965663579039496381989483818144087088148112664559196597216388993, 26, [(672751945591233490280823049668604081520730754304193209632267, 1)], 46), (404119038989963302281581573901447035832483963724682320315083059536380654700438343236262400355989524990674075605996957378935487437, 2, [(657958399787056901760683522438917724334385897908528965663579039496381989483818144087088148112664559196597216388993, 1)], 60), (2430386799158899225015525147232424949230697292627328112309475087514395969575880146266460785217703952268333053022030342742658476233930257984503376992879002975395386993331247896900481, 2, [(404119038989963302281581573901447035832483963724682320315083059536380654700438343236262400355989524990674075605996957378935487437, 1)], 0), (547206734638185448963327451513438823967697601436081735965370106051368691278928537758242600705081660036792320309749931601757170038512649914133675541384976297540506668780206906518076950991608139005828071101, 2, [(2430386799158899225015525147232424949230697292627328112309475087514395969575880146266460785217703952268333053022030342742658476233930257984503376992879002975395386993331247896900481, 1)], 0), (111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(547206734638185448963327451513438823967697601436081735965370106051368691278928537758242600705081660036792320309749931601757170038512649914133675541384976297540506668780206906518076950991608139005828071101, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r247 : PLift (rowOK3 247 39 8 [(115724325866749, 2, [(219797, 1), (947, 1)], 0), (2726821, 2, [(15149, 1)], 0), (373389053173, 2, [(2726821, 1)], 0), (13058211731, 2, [(2843, 1), (1091, 1)], 0), (75391794845342624547571181463274789200934719306483343142270904998567187591677, 2, [(115724325866749, 1), (373389053173, 1), (13058211731, 1), (793379, 1)], 0), (33621871089310996807926466373454063745139897235274766285412828798716720198728202773381, 2, [(75391794845342624547571181463274789200934719306483343142270904998567187591677, 1)], 0), (9949178436598999872300671518639825966580346912322091812214416700928076623498680679321669606846441809693, 2, [(33621871089310996807926466373454063745139897235274766285412828798716720198728202773381, 1)], 0), (292343265680165859905231655523868839457745608692645523040186474883575979516710882257460602927495505089401203606686668943861409744491827457214641, 2, [(9949178436598999872300671518639825966580346912322091812214416700928076623498680679321669606846441809693, 1)], 0), (12997257585327818856659029360862252092416092721737921126682008568514520457961889000976848038920819170058939468904790675631033461724087635609360832992398248756281547271, 2, [(292343265680165859905231655523868839457745608692645523040186474883575979516710882257460602927495505089401203606686668943861409744491827457214641, 1)], 0), (1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111118111111111111111111111111111111111111111, 2, [(12997257585327818856659029360862252092416092721737921126682008568514520457961889000976848038920819170058939468904790675631033461724087635609360832992398248756281547271, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r248 : PLift (rowOK3 248 50 3 [(41062243, 2, [(179, 1), (173, 1)], 0), (3432639265829, 2, [(41062243, 1)], 0), (2689392335059845151661, 2, [(3432639265829, 1)], 0), (5191113212430091844724202028631054110791, 2, [(2689392335059845151661, 1)], 0), (166115622797762939031174464916193731545311, 5, [(5191113212430091844724202028631054110791, 1)], 13), (4333624367548039553445279440733662068554073369, 2, [(166115622797762939031174464916193731545311, 1)], 0), (17316122902873754526074509778105937547045624204915439, 7, [(4333624367548039553445279440733662068554073369, 1)], 20), (64155697133082655708204392746701769144846267617691637164539285814435613064405800914451443, 25, [(17316122902873754526074509778105937547045624204915439, 1)], 21), (742158925614987073369478368560020309558860586055731411229535940685827768982391801841573456279185665261785589865217563195841849680907, 37, [(64155697133082655708204392746701769144846267617691637164539285814435613064405800914451443, 1)], 6), (88316407363897858056672411115028110936065434636194543113215366977402066892313467885850395707770211598259373533573536177332497880485732489322412705702251, 54, [(742158925614987073369478368560020309558860586055731411229535940685827768982391801841573456279185665261785589865217563195841849680907, 1)], 51), (4545665616865324489987544387470849478917139000623924124401928431941288174785423238731678390729690959910595825673152598004095909009257084528046831361848741577856622473019885403015850971801944208648741, 33, [(88316407363897858056672411115028110936065434636194543113215366977402066892313467885850395707770211598259373533573536177332497880485732489322412705702251, 1)], 10), (43523375490469188663634761271628367564088972954995885066062895353451388004541642313037723624362790574474062030881082833804621091799115788716520940146630422288020647479178550728485062268010131610660683155219, 2, [(4545665616865324489987544387470849478917139000623924124401928431941288174785423238731678390729690959910595825673152598004095909009257084528046831361848741577856622473019885403015850971801944208648741, 1)], 0), (1982096483997807952678984169154480268370675174944551515338768171355460008726907065432997652565172828613997062375885606030689656901371158690367577992675159470161800722258773112770638959155453466548404942005426325893897862687417, 51, [(43523375490469188663634761271628367564088972954995885066062895353451388004541642313037723624362790574474062030881082833804621091799115788716520940146630422288020647479178550728485062268010131610660683155219, 1)], 45), (11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111, 2, [(1982096483997807952678984169154480268370675174944551515338768171355460008726907065432997652565172828613997062375885606030689656901371158690367577992675159470161800722258773112770638959155453466548404942005426325893897862687417, 1)], 0)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r249 : PLift (rowOK3 249 60 6 [(41790979, 3, [(4229, 1), (3, 4)], 0), (68447354955149, 9, [(41790979, 1)], 35), (3188112349, 2, [(59263, 1)], 0), (272190151, 2, [(604867, 1)], 0), (8375317, 2, [(587, 1), (41, 1)], 0), (5997469, 2, [(197, 1), (59, 1)], 0), (51196021685839034497655877127345110550968695894127873354420441013420640263911400982974999258844832017617, 5, [(68447354955149, 1), (3188112349, 1), (272190151, 1), (8375317, 1), (5997469, 1), (641, 1), (3, 5), (2, 4)], 0), (1464070536066527921951865039971447609289242553324114227259307844032674573243724663187143866610440837327855194537577733531, 2, [(51196021685839034497655877127345110550968695894127873354420441013420640263911400982974999258844832017617, 1)], 0), (574415334444852090302043097660821423960658879809503900582855703905976545743136063056779080256777279586068263341245549872472134510813368992719702899988683942968426529326694289, 15, [(1464070536066527921951865039971447609289242553324114227259307844032674573243724663187143866610440837327855194537577733531, 1)], 43), (111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111111111111111111111, 57, [(574415334444852090302043097660821423960658879809503900582855703905976545743136063056779080256777279586068263341245549872472134510813368992719702899988683942968426529326694289, 1)], 48)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r250 : PLift (rowOK3 250 54 4 [(12431977291, 2, [(4201, 1), (251, 1)], 0), (22329373291379638770444209, 2, [(12431977291, 1), (739, 1)], 0), (24296635737096767705397884701319, 2, [(22329373291379638770444209, 1)], 0), (22093708519, 2, [(22193, 1), (7901, 1)], 0), (3002259744311370299, 2, [(22093708519, 1)], 0), (1567500028497162650196454384009, 2, [(3002259744311370299, 1)], 0), (2058844897, 2, [(19913, 1), (359, 1)], 0), (76262440293498853709924011321, 2, [(2058844897, 1), (179, 1), (113, 1), (101, 1)], 0), (707940001, 2, [(5, 4), (3, 4)], 0), (7079400011, 2, [(707940001, 1)], 0), (5770507441466237501, 2, [(7079400011, 1)], 0), (1967377, 2, [(2411, 1)], 0), (395786972990651270992065656192778043082916097997046864939879823125495171485038793836024151741445344362711300328807776716429256479922882341516737181986206707707708755531009085763457047084879629761692211164205132887238767520250071969919, 2, [(24296635737096767705397884701319, 1), (1567500028497162650196454384009, 1), (76262440293498853709924011321, 1), (5770507441466237501, 1), (1967377, 1), (29411, 1)], 0), (1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111114111111111111111111111111111111111111111111111111111111, 2, [(395786972990651270992065656192778043082916097997046864939879823125495171485038793836024151741445344362711300328807776716429256479922882341516737181986206707707708755531009085763457047084879629761692211164205132887238767520250071969919, 1)], 0)] = true) := ⟨by decide +kernel⟩

theorem core (n : ℕ) (h1 : 245 < n) (h2 : n ≤ 250) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d) ∧
      3 * q + 1 < 4 * 10 ^ (n - 1) := by
  interval_cases n
  · exact row3_sound _ _ _ _ r246.down
  · exact row3_sound _ _ _ _ r247.down
  · exact row3_sound _ _ _ _ r248.down
  · exact row3_sound _ _ _ _ r249.down
  · exact row3_sound _ _ _ _ r250.down

end A241100P

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro n h1 h2 hall
  exfalso
  obtain ⟨q, hq, hlt⟩ := A241100P.core n h1 h2
  have := hall q hq
  generalize 10 ^ (n - 1) = P at *
  omega
