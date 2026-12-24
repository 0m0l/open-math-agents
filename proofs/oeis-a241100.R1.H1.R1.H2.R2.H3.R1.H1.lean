import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1.H2.R2.H3.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 30 < n → n ≤ 150 → (∀ t : ℕ, IsCandidate n t → 2 * 10 ^ (n - 1) ≤ t) →     ∀ q : ℕ, IsCandidate n q → ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧       (a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j).Prime ∧       a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j ≤ q

-- For each length, an explicit prime strictly below the first possible tail of 3s
-- contradicts the hypothesis that all candidates start at or above twice a power of ten.
-- The decimal list method follows adammcarter and Pampasgras on the shorter ranges.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/54eb610447ba85eccad1c2750b916d9bff561c3f/proofs/oeis-a241100.R1.H1.R1.H2.R1.H1.lean#L70-L78 (via LTS Wiki)
-- For lengths 119, 127, 129, 133, 134, 143, 147, 149, 150, the positions of the altered digits and
-- the prime divisor lists are adapted from the certificate data of Pampasgras.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/220e752ca9c5662120d1643916ba01c74f28a0c8/proofs/oeis-a241100.R1.H1.R1.H2.R2.H1.R1.H1.lean
-- The certificates here use a separate selection of sufficient prime powers,
-- a fresh witness for each node and the kernel checks every node.
namespace A241100Tail
open OMA.S_oeis_a241100 Finset

/- Primality certificates use the Pocklington and Brillhart–Lehmer–Selfridge
   proofs from the merged A038771 step. Certificate data particular to these
   decimal words are supplied below. The kernel checks all the arithmetic. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/OeisA38771.conjecture2.R1.H1.R1.H3.lean#L122-L162 (via LTS Wiki)
-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's and the Brillhart–Lehmer–Selfridge criteria

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/OeisA38771.conjecture2.R1.H1.R1.H3.lean#L164-L184 (via LTS Wiki)
/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/OeisA38771.conjecture2.R1.H1.R1.H3.lean#L186-L235 (via LTS Wiki)
theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Under Pocklington's hypotheses every prime factor `p` of `N` satisfies `p ≡ 1 (mod F)`. -/
theorem pock_dvd (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1)
    (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) : fprod fs ∣ p - 1 := by
  set F := fprod fs with hFdef
  have := Fact.mk hp
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hFR; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  exact hord ▸ orderOf_dvd_of_pow_eq_one hfer

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/OeisA38771.conjecture2.R1.H1.R1.H3.lean#L237-L254 (via LTS Wiki)
theorem le_of_pock_dvd {F p : ℕ} (hp : p.Prime) (h : F ∣ p - 1) : F + 1 ≤ p := by
  have h2 := hp.two_le
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  by_contra hN
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq2 : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hFle := le_of_pock_dvd hp
    (pock_dvd N R a fs hfs h1 hFR ha hg _ hp (Nat.minFac_dvd N))
  have : (fprod fs + 1) ^ 2 ≤ N.minFac ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/OeisA38771.conjecture2.R1.H1.R1.H3.lean#L258-L364 (via LTS Wiki)
theorem bls (N R a s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hcube : N < fprod fs ^ 3)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1)
    (hc1 : 0 < R % fprod fs)
    (hd : (R % fprod fs) ^ 2 < 4 * (R / fprod fs) ∨
      (s ^ 2 < (R % fprod fs) ^ 2 - 4 * (R / fprod fs) ∧
        (R % fprod fs) ^ 2 - 4 * (R / fprod fs) < (s + 1) ^ 2)) : N.Prime := by
  have hD := pock_dvd N R a fs hfs h1 hFR ha hg
  set F := fprod fs with hFdef
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hFR; omega
    · exact h
  by_contra hN
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd : N.minFac ∣ N := Nat.minFac_dvd N
  generalize N.minFac = p at hp hpd
  obtain ⟨y, hy⟩ := hpd
  have hy1 : y ≠ 1 := fun h => hN (by rw [hy, h, mul_one]; exact hp)
  have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hy; omega
  have hq : y.minFac.Prime := Nat.minFac_prime hy1
  have hqd : y.minFac ∣ y := Nat.minFac_dvd y
  generalize y.minFac = q at hq hqd
  obtain ⟨z, hz⟩ := hqd
  have hqN : q ∣ N := ⟨p * z, by rw [hy, hz]; ring⟩
  have hp1 := hD p hp ⟨y, hy⟩
  have hq1 := hD q hq hqN
  have hpF := le_of_pock_dvd hp hp1
  have hqF := le_of_pock_dvd hq hq1
  have hz1 : z = 1 := by
    by_contra hz1
    have hz0 : z ≠ 0 := by rintro rfl; rw [mul_zero] at hz; exact hy0 hz
    have hr : z.minFac.Prime := Nat.minFac_prime hz1
    have hrz : z.minFac ≤ z := Nat.minFac_le (by omega)
    have hrd : z.minFac ∣ z := Nat.minFac_dvd z
    generalize z.minFac = r at hr hrz hrd
    obtain ⟨t, ht⟩ := hrd
    have hrN : r ∣ N := ⟨p * q * t, by rw [hy, hz, ht]; ring⟩
    have hrF := le_of_pock_dvd hr (hD r hr hrN)
    have h3 : (F + 1) ^ 3 ≤ N := by
      rw [hy, hz]
      calc (F + 1) ^ 3 = (F + 1) * ((F + 1) * (F + 1)) := by ring
        _ ≤ p * (q * z) := Nat.mul_le_mul hpF (Nat.mul_le_mul hqF (le_trans hrF hrz))
    have : F ^ 3 < (F + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  rw [hz1, mul_one] at hz
  obtain ⟨u, hu⟩ := hp1
  obtain ⟨v, hv⟩ := hq1
  have hpe : p = F * u + 1 := by have := hp.two_le; omega
  have hqe : q = F * v + 1 := by have := hq.two_le; omega
  have hNe : N = (F * u + 1) * (F * v + 1) := by rw [hy, hz, hpe, hqe]
  have hR : R = F * (u * v) + (u + v) := by
    have h2 : F * R = F * (F * (u * v) + (u + v)) := by
      rw [← hFR, hNe]
      have : (F * u + 1) * (F * v + 1) = F * (F * (u * v) + (u + v)) + 1 := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_left hF h2
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hpe; omega
    · exact h
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hqe; omega
    · exact h
  have huv : u * v < F := by
    by_contra hc
    have : F ^ 3 ≤ N := by
      rw [hNe]
      calc F ^ 3 = F * F * F := by ring
        _ ≤ F * F * (u * v) := Nat.mul_le_mul_left _ (by omega)
        _ = (F * u) * (F * v) := by ring
        _ ≤ (F * u + 1) * (F * v + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    omega
  have hsum : u + v < F := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    have e : (u' + 1) * (v' + 1) + 1 = u' * v' + (u' + 1 + (v' + 1)) := by ring
    have h2 : u' + 1 + (v' + 1) ≤ (u' + 1) * (v' + 1) + 1 := by
      rw [e]; exact Nat.le_add_left _ _
    rcases Nat.lt_or_ge (u' + 1 + (v' + 1)) F with h | h
    · exact h
    · have hEq : u' + 1 + (v' + 1) = F := by omega
      have : R % F = 0 := by rw [hR, hEq]; simp
      omega
  have hc1' : R % F = u + v := by
    rw [hR, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hsum
  have hc2' : R / F = u * v := by
    rw [hR, Nat.mul_add_div hF, Nat.div_eq_of_lt hsum, add_zero]
  rw [hc1', hc2'] at hd
  -- (u + v) ^ 2 - 4 u v is the square of the gap between u and v
  obtain ⟨m, M, w, hmM, hsq⟩ : ∃ m M w : ℕ, M = m + w ∧
      (u + v) ^ 2 = 4 * (u * v) + w ^ 2 := by
    rcases Nat.le_total u v with h | h
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨u, u + w, w, rfl, by ring⟩
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨v, v + w, w, rfl, by ring⟩
  have hsub : (u + v) ^ 2 - 4 * (u * v) = w ^ 2 := by
    rw [hsq]; exact Nat.add_sub_cancel_left _ _
  rcases hd with hd | ⟨h1, h2⟩
  · rw [hsq] at hd; omega
  · rw [hsub] at h1 h2
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h1
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h2
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/OeisA38771.conjecture2.R1.H1.R1.H3.lean#L366-L406 (via LTS Wiki)
-- The kernel-checkable forms

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

/-- The Brillhart–Lehmer–Selfridge test as one Boolean (`s` is an integer square root witness). -/
noncomputable def blsB (N R a k s : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N (fprod fs ^ 3) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1) &&
    Nat.blt 0 (R % fprod fs) &&
    (Nat.blt ((R % fprod fs) ^ 2) (4 * (R / fprod fs)) ||
      (Nat.blt (s ^ 2) ((R % fprod fs) ^ 2 - 4 * (R / fprod fs)) &&
        Nat.blt ((R % fprod fs) ^ 2 - 4 * (R / fprod fs)) ((s + 1) ^ 2)))

theorem bls_of (N R a k s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : blsB N R a k s fs = true) : N.Prime := by
  simp only [blsB, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hFR⟩, hcube⟩, hk⟩, ha⟩, hg⟩, hc1⟩, hd⟩ := h
  refine bls N R a s fs hfs h1 hFR hcube ?_ ?_ hc1 hd
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/OeisA38771.conjecture2.R1.H1.R1.H3.lean#L416-L442 (via LTS Wiki)
def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range (Nat.sqrt n + 1)).all (fun m => Nat.blt m 2 || Nat.blt 0 (n % m))

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hle : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
    have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac (by omega) with h | h
    · exact absurd hm.two_le (by omega)
    · omega
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_cases h2 : m < 2
    · exact Or.inl h2
    · right
      by_contra h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd m hd with h | h
      · omega
      · have := Nat.sqrt_lt_self (show 1 < n by have := hp.two_le; omega)
        omega

/-- The digit 1 and then k copies of d. -/
def tailNumber (k d : ℕ) : ℕ := 10 ^ k + d * (10 ^ k / 9)

/-- Read a little-endian digit list using simple natural recursion. -/
def decimal : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 10 * decimal l

theorem decimal_eq (l : List ℕ) : decimal l = Nat.ofDigits 10 l := by
  induction l <;> simp_all [decimal, Nat.ofDigits_cons]

theorem witness (n j e p : ℕ) (hp : p.Prime)
    (h : let l := (List.replicate n 1).set j e
         decimal l = p ∧ (∀ d ∈ l, d < 10) ∧
         (∀ h : l ≠ [], l.getLast h ≠ 0) ∧ n-1 ≤ l.count 1 ∧
         p < tailNumber (n-1) 3) :
    ∃ q : ℕ, IsCandidate n q ∧ q < tailNumber (n-1) 3 := by
  let l := (List.replicate n 1).set j e
  have he : Nat.digits 10 p = l := by
    rw [← h.1, decimal_eq]
    exact Nat.digits_ofDigits 10 (by decide) _ h.2.1 h.2.2.1
  exact ⟨p, ⟨hp, by rw [he]; simp [l], 1, by rw [he]; exact h.2.2.2.1⟩, h.2.2.2.2⟩

theorem cert0 : Nat.Prime 1487 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert1 : Nat.Prime 677 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert2 : Nat.Prime 113807321951 :=
  pock_of _ 113050 2 37
    [(1487, 1), (677, 1)] ⟨cert0, cert1, trivial⟩ (by decide +kernel)

theorem cert3 : Nat.Prime 227614643903 :=
  pock_of _ 2 2 38
    [(113807321951, 1)] ⟨cert2, trivial⟩ (by decide +kernel)

theorem cert4 : Nat.Prime 1111111111111111111111151111111 :=
  bls_of _ 4881544930758589370 2 100 186624294973
    [(227614643903, 1)] ⟨cert3, trivial⟩ (by decide +kernel)

theorem cert5 : Nat.Prime 38281 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert6 : Nat.Prime 257 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert7 : Nat.Prime 11 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert8 : Nat.Prime 29 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert9 : Nat.Prime 11111111111111111111111111011111 :=
  bls_of _ 321853121018943819870 2 104 29935692614
    [(38281, 1), (257, 1), (11, 2), (29, 1)] ⟨cert5, cert6, cert7, cert8, trivial⟩ (by decide +kernel)

theorem cert10 : Nat.Prime 587 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert11 : Nat.Prime 3403427 :=
  bls_of _ 5798 2 22 514
    [(587, 1)] ⟨cert10, trivial⟩ (by decide +kernel)

theorem cert12 : Nat.Prime 26987 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert13 : Nat.Prime 11683607898118939128402858161 :=
  bls_of _ 127205510350129840 2 94 45105918391
    [(3403427, 1), (26987, 1)] ⟨cert11, cert12, trivial⟩ (by decide +kernel)

theorem cert14 : Nat.Prime 111111111111111111111111181111111 :=
  pock_of _ 9510 2 107
    [(11683607898118939128402858161, 1)] ⟨cert13, trivial⟩ (by decide +kernel)

theorem cert15 : Nat.Prime 17389 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert16 : Nat.Prime 417337 :=
  pock_of _ 24 2 19
    [(17389, 1)] ⟨cert15, trivial⟩ (by decide +kernel)

theorem cert17 : Nat.Prime 3079 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert18 : Nat.Prime 258637 :=
  pock_of _ 84 2 18
    [(3079, 1)] ⟨cert17, trivial⟩ (by decide +kernel)

theorem cert19 : Nat.Prime 1111111111111111111111111111111711 :=
  bls_of _ 10293900038330909803590 2 110 25278799451
    [(417337, 1), (258637, 1)] ⟨cert16, cert18, trivial⟩ (by decide +kernel)

theorem cert20 : Nat.Prime 3313 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert21 : Nat.Prime 241 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert22 : Nat.Prime 45774163891 :=
  pock_of _ 57330 2 36
    [(3313, 1), (241, 1)] ⟨cert20, cert21, trivial⟩ (by decide +kernel)

theorem cert23 : Nat.Prime 6574621959237343852728468113119 :=
  bls_of _ 143631721485797129898 2 103 23879652855
    [(45774163891, 1)] ⟨cert22, trivial⟩ (by decide +kernel)

theorem cert24 : Nat.Prime 11111111111111111111111111111171111 :=
  pock_of _ 1690 2 114
    [(6574621959237343852728468113119, 1)] ⟨cert23, trivial⟩ (by decide +kernel)

theorem cert25 : Nat.Prime 131 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert26 : Nat.Prime 1206773 :=
  bls_of _ 9212 2 21 38
    [(131, 1)] ⟨cert25, trivial⟩ (by decide +kernel)

theorem cert27 : Nat.Prime 769 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert28 : Nat.Prime 542782256294501659209197 :=
  bls_of _ 584889355154108 2 79 901633613
    [(1206773, 1), (769, 1)] ⟨cert26, cert27, trivial⟩ (by decide +kernel)

theorem cert29 : Nat.Prime 111111111111111111111111111111191111 :=
  pock_of _ 204706601630 2 117
    [(542782256294501659209197, 1)] ⟨cert28, trivial⟩ (by decide +kernel)

theorem cert30 : Nat.Prime 937 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert31 : Nat.Prime 792703 :=
  pock_of _ 846 2 20
    [(937, 1)] ⟨cert30, trivial⟩ (by decide +kernel)

theorem cert32 : Nat.Prime 4217 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert33 : Nat.Prime 311 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert34 : Nat.Prime 1111111111111111111111111111151111111 :=
  bls_of _ 1068766908870033285517510 2 120 47230167960
    [(792703, 1), (4217, 1), (311, 1)] ⟨cert31, cert32, cert33, trivial⟩ (by decide +kernel)

theorem cert35 : Nat.Prime 29339 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert36 : Nat.Prime 1849682888089 :=
  bls_of _ 63045192 2 41 25019
    [(29339, 1)] ⟨cert35, trivial⟩ (by decide +kernel)

theorem cert37 : Nat.Prime 149 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert38 : Nat.Prime 11111111111111111111111111111111111161 :=
  bls_of _ 40315675725289367065560 2 124 227868841782146
    [(1849682888089, 1), (149, 1)] ⟨cert36, cert37, trivial⟩ (by decide +kernel)

theorem cert39 : Nat.Prime 13 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert40 : Nat.Prime 238967 :=
  bls_of _ 1414 2 18 61
    [(13, 2)] ⟨cert39, trivial⟩ (by decide +kernel)

theorem cert41 : Nat.Prime 457860773 :=
  pock_of _ 1916 2 29
    [(238967, 1)] ⟨cert40, trivial⟩ (by decide +kernel)

theorem cert42 : Nat.Prime 48520153529943023 :=
  pock_of _ 105971414 2 56
    [(457860773, 1)] ⟨cert41, trivial⟩ (by decide +kernel)

theorem cert43 : Nat.Prime 111111111111111111111111111111111111311 :=
  bls_of _ 2289999165862935973970 2 127 41999863745060461
    [(48520153529943023, 1)] ⟨cert42, trivial⟩ (by decide +kernel)

theorem cert44 : Nat.Prime 59809 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert45 : Nat.Prime 21442244209 :=
  bls_of _ 358512 2 35 59466
    [(59809, 1)] ⟨cert44, trivial⟩ (by decide +kernel)

theorem cert46 : Nat.Prime 385960395763 :=
  pock_of _ 18 2 39
    [(21442244209, 1)] ⟨cert45, trivial⟩ (by decide +kernel)

theorem cert47 : Nat.Prime 16210336622047 :=
  pock_of _ 42 2 44
    [(385960395763, 1)] ⟨cert46, trivial⟩ (by decide +kernel)

theorem cert48 : Nat.Prime 1111111111111111111111111111111117111111 :=
  bls_of _ 68543370629326439701835130 2 130 4690777402346
    [(16210336622047, 1)] ⟨cert47, trivial⟩ (by decide +kernel)

theorem cert49 : Nat.Prime 9020567 :=
  bls_of _ 10726 2 24 633
    [(29, 2)] ⟨cert8, trivial⟩ (by decide +kernel)

theorem cert50 : Nat.Prime 4556145000766969 :=
  bls_of _ 505084104 2 53 8952918
    [(9020567, 1)] ⟨cert49, trivial⟩ (by decide +kernel)

theorem cert51 : Nat.Prime 11111111111111111161111111111111111111111 :=
  bls_of _ 2438708844701100837923190 2 134 2870845255134483
    [(4556145000766969, 1)] ⟨cert50, trivial⟩ (by decide +kernel)

theorem cert52 : Nat.Prime 101 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert53 : Nat.Prime 98981 :=
  bls_of _ 980 2 17 70
    [(101, 1)] ⟨cert52, trivial⟩ (by decide +kernel)

theorem cert54 : Nat.Prime 4081184593 :=
  pock_of _ 41232 2 32
    [(98981, 1)] ⟨cert53, trivial⟩ (by decide +kernel)

theorem cert55 : Nat.Prime 9241 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert56 : Nat.Prime 277231 :=
  pock_of _ 30 2 19
    [(9241, 1)] ⟨cert55, trivial⟩ (by decide +kernel)

theorem cert57 : Nat.Prime 111111111111111111111111111111111211111111 :=
  bls_of _ 98204063982691010655778170 2 137 507139286732117
    [(4081184593, 1), (277231, 1)] ⟨cert54, cert56, trivial⟩ (by decide +kernel)

theorem cert58 : Nat.Prime 31357 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert59 : Nat.Prime 18437917 :=
  pock_of _ 588 2 25
    [(31357, 1)] ⟨cert58, trivial⟩ (by decide +kernel)

theorem cert60 : Nat.Prime 2101922539 :=
  pock_of _ 114 2 31
    [(18437917, 1)] ⟨cert59, trivial⟩ (by decide +kernel)

theorem cert61 : Nat.Prime 86792585480389 :=
  pock_of _ 41292 2 47
    [(2101922539, 1)] ⟨cert60, trivial⟩ (by decide +kernel)

theorem cert62 : Nat.Prime 27600042182763703 :=
  pock_of _ 318 2 55
    [(86792585480389, 1)] ⟨cert61, trivial⟩ (by decide +kernel)

theorem cert63 : Nat.Prime 1111111111111111111111111111111111118111111 :=
  bls_of _ 40257587425174402250547370 2 140 21141746644892339
    [(27600042182763703, 1)] ⟨cert62, trivial⟩ (by decide +kernel)

theorem cert64 : Nat.Prime 3610212913 :=
  bls_of _ 133776 2 32 25827
    [(26987, 1)] ⟨cert12, trivial⟩ (by decide +kernel)

theorem cert65 : Nat.Prime 607 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert66 : Nat.Prime 7 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert67 : Nat.Prime 5 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert68 : Nat.Prime 3 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert69 : Nat.Prime 11111111111111111111111111111111111111611111 :=
  bls_of _ 48288830248686366262358356202 2 143 60985572963295
    [(3610212913, 1), (607, 1), (7, 1), (5, 1), (3, 1)] ⟨cert64, cert65, cert66, cert67, cert68, trivial⟩ (by decide +kernel)

theorem cert70 : Nat.Prime 15131 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert71 : Nat.Prime 77470721 :=
  pock_of _ 5120 2 27
    [(15131, 1)] ⟨cert70, trivial⟩ (by decide +kernel)

theorem cert72 : Nat.Prime 2371 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert73 : Nat.Prime 389 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert74 : Nat.Prime 111111111111111111111111111111111111111151111 :=
  bls_of _ 222147125184847005084065061270 2 147 389483947706463
    [(77470721, 1), (2371, 1), (389, 1), (7, 1)] ⟨cert71, cert72, cert73, cert66, trivial⟩ (by decide +kernel)

theorem cert75 : Nat.Prime 523 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert76 : Nat.Prime 3966433 :=
  bls_of _ 7584 2 22 261
    [(523, 1)] ⟨cert75, trivial⟩ (by decide +kernel)

theorem cert77 : Nat.Prime 6379 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert78 : Nat.Prime 283 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert79 : Nat.Prime 40428400352907592360600955234157860977 :=
  bls_of _ 5646084809891792930106096 2 125 5379037374319
    [(3966433, 1), (6379, 1), (283, 1)] ⟨cert76, cert77, cert78, trivial⟩ (by decide +kernel)

theorem cert80 : Nat.Prime 1111111111111111111111111111111111181111111111 :=
  pock_of _ 27483430 2 150
    [(40428400352907592360600955234157860977, 1)] ⟨cert79, trivial⟩ (by decide +kernel)

theorem cert81 : Nat.Prime 863 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert82 : Nat.Prime 4439273 :=
  bls_of _ 5144 2 23 828
    [(863, 1)] ⟨cert81, trivial⟩ (by decide +kernel)

theorem cert83 : Nat.Prime 3666904026979335983 :=
  bls_of _ 826014535934 2 62 3448096
    [(4439273, 1)] ⟨cert82, trivial⟩ (by decide +kernel)

theorem cert84 : Nat.Prime 1111111111111111111111111111111711111111111111 :=
  bls_of _ 303010687745325200766118170 2 150 730100666679750962
    [(3666904026979335983, 1)] ⟨cert83, trivial⟩ (by decide +kernel)

theorem cert85 : Nat.Prime 11111111111111111111111111111117111111111111111 :=
  pock_of _ 10 2 153
    [(1111111111111111111111111111111711111111111111, 1)] ⟨cert84, trivial⟩ (by decide +kernel)

theorem cert86 : Nat.Prime 2131 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert87 : Nat.Prime 166219 :=
  pock_of _ 78 2 18
    [(2131, 1)] ⟨cert86, trivial⟩ (by decide +kernel)

theorem cert88 : Nat.Prime 415547501 :=
  pock_of _ 2500 2 29
    [(166219, 1)] ⟨cert87, trivial⟩ (by decide +kernel)

theorem cert89 : Nat.Prime 8081525413602899 :=
  pock_of _ 19447898 2 53
    [(415547501, 1)] ⟨cert88, trivial⟩ (by decide +kernel)

theorem cert90 : Nat.Prime 111111111111111111111111111111111111111111311111 :=
  bls_of _ 13748779521758089370524965369890 2 157 2990166649241219
    [(8081525413602899, 1)] ⟨cert89, trivial⟩ (by decide +kernel)

theorem cert91 : Nat.Prime 733 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert92 : Nat.Prime 5755517 :=
  bls_of _ 7852 2 23 521
    [(733, 1)] ⟨cert91, trivial⟩ (by decide +kernel)

theorem cert93 : Nat.Prime 509 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert94 : Nat.Prime 709547 :=
  bls_of _ 1394 2 20 375
    [(509, 1)] ⟨cert93, trivial⟩ (by decide +kernel)

theorem cert95 : Nat.Prime 4257283 :=
  pock_of _ 6 2 23
    [(709547, 1)] ⟨cert94, trivial⟩ (by decide +kernel)

theorem cert96 : Nat.Prime 5449 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert97 : Nat.Prime 1111111111111111111111111111111111111111111111811 :=
  bls_of _ 8321925452156422718309123173790 2 160 132532764018161192
    [(5755517, 1), (4257283, 1), (5449, 1)] ⟨cert92, cert95, cert96, trivial⟩ (by decide +kernel)

theorem cert98 : Nat.Prime 97 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert99 : Nat.Prime 373207501 :=
  pock_of _ 6156 2 29
    [(5, 4), (97, 1)] ⟨cert67, cert98, trivial⟩ (by decide +kernel)

theorem cert100 : Nat.Prime 1087 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert101 : Nat.Prime 1043521 :=
  pock_of _ 960 2 20
    [(1087, 1)] ⟨cert100, trivial⟩ (by decide +kernel)

theorem cert102 : Nat.Prime 421 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert103 : Nat.Prime 11111111111111111111111111111111111111111161111111 :=
  bls_of _ 67767870290640618753488910664710 2 163 37368668464987971
    [(373207501, 1), (1043521, 1), (421, 1)] ⟨cert99, cert101, cert102, trivial⟩ (by decide +kernel)

theorem cert104 : Nat.Prime 38371 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert105 : Nat.Prime 844163 :=
  pock_of _ 22 2 20
    [(38371, 1)] ⟨cert104, trivial⟩ (by decide +kernel)

theorem cert106 : Nat.Prime 1688327 :=
  pock_of _ 2 2 21
    [(844163, 1)] ⟨cert105, trivial⟩ (by decide +kernel)

theorem cert107 : Nat.Prime 2779523129987 :=
  pock_of _ 1646318 2 42
    [(1688327, 1)] ⟨cert106, trivial⟩ (by decide +kernel)

theorem cert108 : Nat.Prime 1549 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert109 : Nat.Prime 145683451 :=
  bls_of _ 94050 2 28 1109
    [(1549, 1)] ⟨cert108, trivial⟩ (by decide +kernel)

theorem cert110 : Nat.Prime 111111111111111111111111111111111111111111111111911 :=
  bls_of _ 274395495409107924057186319430 2 167 43444149550979893662
    [(2779523129987, 1), (145683451, 1)] ⟨cert107, cert109, trivial⟩ (by decide +kernel)

theorem cert111 : Nat.Prime 2657 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert112 : Nat.Prime 2045891 :=
  pock_of _ 770 2 21
    [(2657, 1)] ⟨cert111, trivial⟩ (by decide +kernel)

theorem cert113 : Nat.Prime 2 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert114 : Nat.Prime 643073 :=
  pock_of _ 157 3 20
    [(2, 12)] ⟨cert113, trivial⟩ (by decide +kernel)

theorem cert115 : Nat.Prime 1598966335367291386877 :=
  pock_of _ 1215336532 2 71
    [(2045891, 1), (643073, 1)] ⟨cert112, cert114, trivial⟩ (by decide +kernel)

theorem cert116 : Nat.Prime 1111111111111111111111111111111111111111111151111111 :=
  bls_of _ 694893373634337811231853002430 2 170 1037441770625398024189
    [(1598966335367291386877, 1)] ⟨cert115, trivial⟩ (by decide +kernel)

theorem cert117 : Nat.Prime 7727 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert118 : Nat.Prime 259163581 :=
  bls_of _ 33540 2 28 2631
    [(7727, 1)] ⟨cert117, trivial⟩ (by decide +kernel)

theorem cert119 : Nat.Prime 1704113037618968861 :=
  bls_of _ 6575434060 2 61 96344534
    [(259163581, 1)] ⟨cert118, trivial⟩ (by decide +kernel)

theorem cert120 : Nat.Prime 11111111111111111111111111111111111111111111113111111 :=
  bls_of _ 6520172585872498851207477621072510 2 173 266751921691622975
    [(1704113037618968861, 1)] ⟨cert119, trivial⟩ (by decide +kernel)

theorem cert121 : Nat.Prime 3491 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert122 : Nat.Prime 839 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert123 : Nat.Prime 255767440970343457 :=
  bls_of _ 87323965344 2 58 279857
    [(3491, 1), (839, 1)] ⟨cert121, cert122, trivial⟩ (by decide +kernel)

theorem cert124 : Nat.Prime 30211 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert125 : Nat.Prime 5754651703 :=
  bls_of _ 190482 2 33 9215
    [(30211, 1)] ⟨cert124, trivial⟩ (by decide +kernel)

theorem cert126 : Nat.Prime 111111111111111111111111111111101111111111111111111111 :=
  pock_of _ 75490654199528304825530410 2 177
    [(255767440970343457, 1), (5754651703, 1)] ⟨cert123, cert125, trivial⟩ (by decide +kernel)

theorem cert127 : Nat.Prime 37861 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert128 : Nat.Prime 20146467046933 :=
  bls_of _ 532116612 2 45 18116
    [(37861, 1)] ⟨cert127, trivial⟩ (by decide +kernel)

theorem cert129 : Nat.Prime 558339187738701163 :=
  pock_of _ 27714 2 59
    [(20146467046933, 1)] ⟨cert128, trivial⟩ (by decide +kernel)

theorem cert130 : Nat.Prime 136234761808243083773 :=
  pock_of _ 244 2 67
    [(558339187738701163, 1)] ⟨cert129, trivial⟩ (by decide +kernel)

theorem cert131 : Nat.Prime 1111111111111111111111111111111111111111711111111111111 :=
  bls_of _ 8155856085211591761011029519739070 2 180 89372099050673975047
    [(136234761808243083773, 1)] ⟨cert130, trivial⟩ (by decide +kernel)

theorem cert132 : Nat.Prime 9733 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert133 : Nat.Prime 116797 :=
  pock_of _ 12 2 17
    [(9733, 1)] ⟨cert132, trivial⟩ (by decide +kernel)

theorem cert134 : Nat.Prime 19621897 :=
  pock_of _ 168 2 25
    [(116797, 1)] ⟨cert133, trivial⟩ (by decide +kernel)

theorem cert135 : Nat.Prime 26740407281249 :=
  pock_of _ 1362784 2 45
    [(19621897, 1)] ⟨cert134, trivial⟩ (by decide +kernel)

theorem cert136 : Nat.Prime 2552214453740709628780845427681223819 :=
  bls_of _ 95444112982167709588682 2 121 12304363154122
    [(26740407281249, 1)] ⟨cert135, trivial⟩ (by decide +kernel)

theorem cert137 : Nat.Prime 11111111111111111111111111111111111111111111111111111141 :=
  pock_of _ 4353517822464278060 2 183
    [(2552214453740709628780845427681223819, 1)] ⟨cert136, trivial⟩ (by decide +kernel)

theorem cert138 : Nat.Prime 9547 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert139 : Nat.Prime 95471 :=
  pock_of _ 10 2 17
    [(9547, 1)] ⟨cert138, trivial⟩ (by decide +kernel)

theorem cert140 : Nat.Prime 11647463 :=
  pock_of _ 122 2 24
    [(95471, 1)] ⟨cert139, trivial⟩ (by decide +kernel)

theorem cert141 : Nat.Prime 115091493768751 :=
  pock_of _ 9881250 2 47
    [(11647463, 1)] ⟨cert140, trivial⟩ (by decide +kernel)

theorem cert142 : Nat.Prime 10093 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert143 : Nat.Prime 302791 :=
  pock_of _ 30 2 19
    [(10093, 1)] ⟨cert142, trivial⟩ (by decide +kernel)

theorem cert144 : Nat.Prime 5450239 :=
  pock_of _ 18 2 23
    [(302791, 1)] ⟨cert143, trivial⟩ (by decide +kernel)

theorem cert145 : Nat.Prime 111111111111111111111111111111111111113111111111111111111 :=
  bls_of _ 177132689457270642028981922415733990 2 187 566118083213394998201
    [(115091493768751, 1), (5450239, 1)] ⟨cert141, cert144, trivial⟩ (by decide +kernel)

theorem cert146 : Nat.Prime 2081 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert147 : Nat.Prime 7017133 :=
  bls_of _ 3372 2 23 1290
    [(2081, 1)] ⟨cert146, trivial⟩ (by decide +kernel)

theorem cert148 : Nat.Prime 249459078151 :=
  pock_of _ 35550 2 38
    [(7017133, 1)] ⟨cert147, trivial⟩ (by decide +kernel)

theorem cert149 : Nat.Prime 78017 :=
  bls_of _ 1219 3 17 0
    [(2, 6)] ⟨cert113, trivial⟩ (by decide +kernel)

theorem cert150 : Nat.Prime 5477417537 :=
  pock_of _ 70208 2 33
    [(78017, 1)] ⟨cert149, trivial⟩ (by decide +kernel)

theorem cert151 : Nat.Prime 1111111111111111111111111111121111111111111111111111111111 :=
  bls_of _ 813171837779271654801843629629035530 2 190 390992360868111313547
    [(249459078151, 1), (5477417537, 1)] ⟨cert148, cert150, trivial⟩ (by decide +kernel)

theorem cert152 : Nat.Prime 13723 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert153 : Nat.Prime 9461 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert154 : Nat.Prime 314771507589681089 :=
  bls_of _ 2424428096 2 59 87428641
    [(13723, 1), (9461, 1)] ⟨cert152, cert153, trivial⟩ (by decide +kernel)

theorem cert155 : Nat.Prime 4987 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert156 : Nat.Prime 16995697 :=
  pock_of _ 3408 2 25
    [(4987, 1)] ⟨cert155, trivial⟩ (by decide +kernel)

theorem cert157 : Nat.Prime 12032953477 :=
  pock_of _ 708 2 34
    [(16995697, 1)] ⟨cert156, trivial⟩ (by decide +kernel)

theorem cert158 : Nat.Prime 1853074835459 :=
  pock_of _ 154 2 41
    [(12032953477, 1)] ⟨cert157, trivial⟩ (by decide +kernel)

theorem cert159 : Nat.Prime 11111111111111111111111111111111111111111111111111117111111 :=
  pock_of _ 19048865617339146007244652610 2 193
    [(314771507589681089, 1), (1853074835459, 1)] ⟨cert154, cert158, trivial⟩ (by decide +kernel)

theorem cert160 : Nat.Prime 19753 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert161 : Nat.Prime 9431859971 :=
  bls_of _ 477490 2 34 3417
    [(19753, 1)] ⟨cert160, trivial⟩ (by decide +kernel)

theorem cert162 : Nat.Prime 2833 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert163 : Nat.Prime 4742443 :=
  pock_of _ 1674 2 23
    [(2833, 1)] ⟨cert162, trivial⟩ (by decide +kernel)

theorem cert164 : Nat.Prime 36241 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert165 : Nat.Prime 111111111111111111111111111111111111111111111111111111111311 :=
  bls_of _ 68542170615854897720441733787750167470 2 197 196900082886021041670
    [(9431859971, 1), (4742443, 1), (36241, 1)] ⟨cert161, cert163, cert164, trivial⟩ (by decide +kernel)

theorem cert166 : Nat.Prime 1901 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert167 : Nat.Prime 1223 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert168 : Nat.Prime 703391504113 :=
  pock_of _ 302544 2 40
    [(1901, 1), (1223, 1)] ⟨cert166, cert167, trivial⟩ (by decide +kernel)

theorem cert169 : Nat.Prime 299644780752139 :=
  pock_of _ 426 2 49
    [(703391504113, 1)] ⟨cert168, trivial⟩ (by decide +kernel)

theorem cert170 : Nat.Prime 9973 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert171 : Nat.Prime 230535869 :=
  bls_of _ 23116 2 28 3169
    [(9973, 1)] ⟨cert170, trivial⟩ (by decide +kernel)

theorem cert172 : Nat.Prime 1111111111111111111111111111111111111111181111111111111111111 :=
  bls_of _ 16084674117650933438251021539502265210 2 200 58767294877051007041743
    [(299644780752139, 1), (230535869, 1)] ⟨cert169, cert171, trivial⟩ (by decide +kernel)

theorem cert173 : Nat.Prime 41 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert174 : Nat.Prime 506351 :=
  pock_of _ 494 2 19
    [(41, 1), (5, 2)] ⟨cert173, cert67, trivial⟩ (by decide +kernel)

theorem cert175 : Nat.Prime 6329387501 :=
  pock_of _ 12500 2 33
    [(506351, 1)] ⟨cert174, trivial⟩ (by decide +kernel)

theorem cert176 : Nat.Prime 265834275043 :=
  pock_of _ 42 2 38
    [(6329387501, 1)] ⟨cert175, trivial⟩ (by decide +kernel)

theorem cert177 : Nat.Prime 3356567 :=
  bls_of _ 4958 2 22 218
    [(677, 1)] ⟨cert1, trivial⟩ (by decide +kernel)

theorem cert178 : Nat.Prime 109 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert179 : Nat.Prime 11111111111111111111111111111111111111111111111111111111711111 :=
  bls_of _ 22848342079686218233524496760947660138318 2 203 3426457921781422195
    [(265834275043, 1), (3356567, 1), (109, 1), (5, 1)] ⟨cert176, cert177, cert178, cert67, trivial⟩ (by decide +kernel)

theorem cert180 : Nat.Prime 26041 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert181 : Nat.Prime 66196223 :=
  pock_of _ 2542 2 26
    [(26041, 1)] ⟨cert180, trivial⟩ (by decide +kernel)

theorem cert182 : Nat.Prime 842891821955191051 :=
  bls_of _ 12733231350 2 60 23556533
    [(66196223, 1)] ⟨cert181, trivial⟩ (by decide +kernel)

theorem cert183 : Nat.Prime 3873066119564177218408514090249187028052295994229 :=
  bls_of _ 4594974133905018691747353604828 2 162 736688083577647681
    [(842891821955191051, 1)] ⟨cert182, trivial⟩ (by decide +kernel)

theorem cert184 : Nat.Prime 111111111111111111111111111111111111111111111111111111113111111 :=
  pock_of _ 28688152404590 2 207
    [(3873066119564177218408514090249187028052295994229, 1)] ⟨cert183, trivial⟩ (by decide +kernel)

theorem cert185 : Nat.Prime 19429 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert186 : Nat.Prime 6256139 :=
  pock_of _ 322 2 23
    [(19429, 1)] ⟨cert185, trivial⟩ (by decide +kernel)

theorem cert187 : Nat.Prime 1488335468101 :=
  pock_of _ 237900 2 41
    [(6256139, 1)] ⟨cert186, trivial⟩ (by decide +kernel)

theorem cert188 : Nat.Prime 1481 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert189 : Nat.Prime 10087162814739009579504454620875873426591153 :=
  bls_of _ 4576285815051279017249927792 2 143 181198577849131
    [(1488335468101, 1), (1481, 1)] ⟨cert187, cert188, trivial⟩ (by decide +kernel)

theorem cert190 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111118111 :=
  pock_of _ 110151003955997855870 2 210
    [(10087162814739009579504454620875873426591153, 1)] ⟨cert189, trivial⟩ (by decide +kernel)

theorem cert191 : Nat.Prime 613 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert192 : Nat.Prime 11401801 :=
  bls_of _ 18600 2 24 209
    [(613, 1)] ⟨cert191, trivial⟩ (by decide +kernel)

theorem cert193 : Nat.Prime 9498118929936323 :=
  bls_of _ 833036722 2 54 705248
    [(11401801, 1)] ⟨cert192, trivial⟩ (by decide +kernel)

theorem cert194 : Nat.Prime 8233 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert195 : Nat.Prime 1926523 :=
  pock_of _ 234 2 21
    [(8233, 1)] ⟨cert194, trivial⟩ (by decide +kernel)

theorem cert196 : Nat.Prime 11111111111111111111111111111111111111111111111111111117111111111 :=
  bls_of _ 607219470887826019075518428040227974407590 2 213 16202594662930647221535
    [(9498118929936323, 1), (1926523, 1)] ⟨cert193, cert195, trivial⟩ (by decide +kernel)

theorem cert197 : Nat.Prime 397 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert198 : Nat.Prime 3999379 :=
  bls_of _ 10074 2 22 148
    [(397, 1)] ⟨cert197, trivial⟩ (by decide +kernel)

theorem cert199 : Nat.Prime 671895673 :=
  pock_of _ 168 2 30
    [(3999379, 1)] ⟨cert198, trivial⟩ (by decide +kernel)

theorem cert200 : Nat.Prime 6718956731 :=
  pock_of _ 10 2 33
    [(671895673, 1)] ⟨cert199, trivial⟩ (by decide +kernel)

theorem cert201 : Nat.Prime 3308629300959793 :=
  pock_of _ 492432 2 52
    [(6718956731, 1)] ⟨cert200, trivial⟩ (by decide +kernel)

theorem cert202 : Nat.Prime 199 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert203 : Nat.Prime 493919 :=
  bls_of _ 2482 2 19 93
    [(199, 1)] ⟨cert202, trivial⟩ (by decide +kernel)

theorem cert204 : Nat.Prime 8779 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert205 : Nat.Prime 111111111111111111111111111111111111111111111111111111011111111111 :=
  bls_of _ 7744771289900027975819117069907144896270 2 217 9878662892440155407022928
    [(3308629300959793, 1), (493919, 1), (8779, 1)] ⟨cert201, cert203, cert204, trivial⟩ (by decide +kernel)

theorem cert206 : Nat.Prime 1081939 :=
  bls_of _ 6402 2 21 148
    [(13, 2)] ⟨cert39, trivial⟩ (by decide +kernel)

theorem cert207 : Nat.Prime 12831796541 :=
  pock_of _ 11860 2 34
    [(1081939, 1)] ⟨cert206, trivial⟩ (by decide +kernel)

theorem cert208 : Nat.Prime 46633 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert209 : Nat.Prime 4604822219 :=
  bls_of _ 98746 2 33 5479
    [(46633, 1)] ⟨cert208, trivial⟩ (by decide +kernel)

theorem cert210 : Nat.Prime 56087 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert211 : Nat.Prime 3028699 :=
  pock_of _ 54 2 22
    [(56087, 1)] ⟨cert210, trivial⟩ (by decide +kernel)

theorem cert212 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111112111111 :=
  bls_of _ 6208705263253645601450280340895375064910 2 220 30182952059883070956293991
    [(12831796541, 1), (4604822219, 1), (3028699, 1)] ⟨cert207, cert209, cert211, trivial⟩ (by decide +kernel)

theorem cert213 : Nat.Prime 331 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert214 : Nat.Prime 73483 :=
  pock_of _ 222 2 17
    [(331, 1)] ⟨cert213, trivial⟩ (by decide +kernel)

theorem cert215 : Nat.Prime 24371 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert216 : Nat.Prime 966614250541150332787 :=
  bls_of _ 539750390802 2 70 703278708
    [(73483, 1), (24371, 1)] ⟨cert214, cert215, trivial⟩ (by decide +kernel)

theorem cert217 : Nat.Prime 271 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert218 : Nat.Prime 895927 :=
  bls_of _ 3306 2 20 53
    [(271, 1)] ⟨cert217, trivial⟩ (by decide +kernel)

theorem cert219 : Nat.Prime 105719387 :=
  pock_of _ 118 2 27
    [(895927, 1)] ⟨cert218, trivial⟩ (by decide +kernel)

theorem cert220 : Nat.Prime 11111111111111111111111111111111111111111111111111411111111111111111 :=
  bls_of _ 108730068278574457234253143290893677190 2 223 31445018324520658488919817396
    [(966614250541150332787, 1), (105719387, 1)] ⟨cert216, cert219, trivial⟩ (by decide +kernel)

theorem cert221 : Nat.Prime 8513 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert222 : Nat.Prime 629963 :=
  pock_of _ 74 2 20
    [(8513, 1)] ⟨cert221, trivial⟩ (by decide +kernel)

theorem cert223 : Nat.Prime 1992899123523769 :=
  bls_of _ 3163517736 2 51 473512
    [(629963, 1)] ⟨cert222, trivial⟩ (by decide +kernel)

theorem cert224 : Nat.Prime 877 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert225 : Nat.Prime 303736673 :=
  bls_of _ 346336 2 29 797
    [(877, 1)] ⟨cert224, trivial⟩ (by decide +kernel)

theorem cert226 : Nat.Prime 111111191111111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 183558819299691260699305042675434405566735030 2 227 353878957365703779225374
    [(1992899123523769, 1), (303736673, 1)] ⟨cert223, cert225, trivial⟩ (by decide +kernel)

theorem cert227 : Nat.Prime 338431 :=
  bls_of _ 870 2 19 91
    [(389, 1)] ⟨cert73, trivial⟩ (by decide +kernel)

theorem cert228 : Nat.Prime 2963 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert229 : Nat.Prime 148151 :=
  pock_of _ 50 2 18
    [(2963, 1)] ⟨cert228, trivial⟩ (by decide +kernel)

theorem cert230 : Nat.Prime 667594621687753387 :=
  pock_of _ 13314906 2 60
    [(338431, 1), (148151, 1)] ⟨cert227, cert229, trivial⟩ (by decide +kernel)

theorem cert231 : Nat.Prime 2014558715005614951116770808384255315974676456791 :=
  bls_of _ 3017637724391168192812285063170 2 161 340520837627035955
    [(667594621687753387, 1)] ⟨cert230, trivial⟩ (by decide +kernel)

theorem cert232 : Nat.Prime 1111111111111111111111111111111111111111111111111111111151111111111111 :=
  pock_of _ 551540693668992535210 2 230
    [(2014558715005614951116770808384255315974676456791, 1)] ⟨cert231, trivial⟩ (by decide +kernel)

theorem cert233 : Nat.Prime 15329 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert234 : Nat.Prime 6806077 :=
  pock_of _ 444 2 23
    [(15329, 1)] ⟨cert233, trivial⟩ (by decide +kernel)

theorem cert235 : Nat.Prime 4854747499793 :=
  pock_of _ 713296 2 43
    [(6806077, 1)] ⟨cert234, trivial⟩ (by decide +kernel)

theorem cert236 : Nat.Prime 1697 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert237 : Nat.Prime 234762070409 :=
  pock_of _ 235672 2 38
    [(1697, 1), (587, 1)] ⟨cert236, cert10, trivial⟩ (by decide +kernel)

theorem cert238 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111131111 :=
  bls_of _ 9749063807105928141806207866958486730329283030 2 233 717470228594723495919330
    [(4854747499793, 1), (234762070409, 1)] ⟨cert235, cert237, trivial⟩ (by decide +kernel)

theorem cert239 : Nat.Prime 3581 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert240 : Nat.Prime 58126793 :=
  bls_of _ 16232 2 26 1907
    [(3581, 1)] ⟨cert239, trivial⟩ (by decide +kernel)

theorem cert241 : Nat.Prime 56150482039 :=
  pock_of _ 966 2 36
    [(58126793, 1)] ⟨cert240, trivial⟩ (by decide +kernel)

theorem cert242 : Nat.Prime 35407 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert243 : Nat.Prime 141629 :=
  pock_of _ 4 2 18
    [(35407, 1)] ⟨cert242, trivial⟩ (by decide +kernel)

theorem cert244 : Nat.Prime 125684642014199965316413198497058227689328673 :=
  bls_of _ 15804346211625835495269321312 2 147 5274418801606619
    [(56150482039, 1), (141629, 1)] ⟨cert241, cert243, trivial⟩ (by decide +kernel)

theorem cert245 : Nat.Prime 80775041020605778738664686825312930716405163609821310298429 :=
  pock_of _ 642680280789436 2 196
    [(125684642014199965316413198497058227689328673, 1)] ⟨cert244, trivial⟩ (by decide +kernel)

theorem cert246 : Nat.Prime 111111111111111111111111111111111111111111111111111111111115111111111111 :=
  pock_of _ 1375562422590 2 237
    [(80775041020605778738664686825312930716405163609821310298429, 1)] ⟨cert245, trivial⟩ (by decide +kernel)

theorem cert247 : Nat.Prime 8867 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert248 : Nat.Prime 189133111 :=
  bls_of _ 21330 2 28 3595
    [(8867, 1)] ⟨cert247, trivial⟩ (by decide +kernel)

theorem cert249 : Nat.Prime 2609 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert250 : Nat.Prime 1784557 :=
  pock_of _ 684 2 21
    [(2609, 1)] ⟨cert249, trivial⟩ (by decide +kernel)

theorem cert251 : Nat.Prime 2027 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert252 : Nat.Prime 113513 :=
  pock_of _ 56 2 17
    [(2027, 1)] ⟨cert251, trivial⟩ (by decide +kernel)

theorem cert253 : Nat.Prime 59 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert254 : Nat.Prime 82129 :=
  bls_of _ 1392 3 17 33
    [(59, 1)] ⟨cert253, trivial⟩ (by decide +kernel)

theorem cert255 : Nat.Prime 1111111111111111111111111111141111111111111111111111111111111111111111111 :=
  bls_of _ 353115973431773882212574328643942907732742453090 2 240 2691060697631492142672139
    [(189133111, 1), (1784557, 1), (113513, 1), (82129, 1)] ⟨cert248, cert250, cert252, cert254, trivial⟩ (by decide +kernel)

theorem cert256 : Nat.Prime 1237 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert257 : Nat.Prime 1084324513 :=
  bls_of _ 876576 2 31 778
    [(1237, 1)] ⟨cert256, trivial⟩ (by decide +kernel)

theorem cert258 : Nat.Prime 661 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert259 : Nat.Prime 23185237 :=
  bls_of _ 35076 2 25 40
    [(661, 1)] ⟨cert258, trivial⟩ (by decide +kernel)

theorem cert260 : Nat.Prime 50423 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert261 : Nat.Prime 100847 :=
  pock_of _ 2 2 17
    [(50423, 1)] ⟨cert260, trivial⟩ (by decide +kernel)

theorem cert262 : Nat.Prime 1124922988730611827175433713913575307967358797313576015912151 :=
  bls_of _ 443699555081125437596909734324935452450 2 200 1708344808441625949713
    [(1084324513, 1), (23185237, 1), (100847, 1)] ⟨cert257, cert259, cert261, trivial⟩ (by decide +kernel)

theorem cert263 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111116111111 :=
  pock_of _ 9877219349610 2 243
    [(1124922988730611827175433713913575307967358797313576015912151, 1)] ⟨cert262, trivial⟩ (by decide +kernel)

theorem cert264 : Nat.Prime 260453 :=
  bls_of _ 1748 2 18 108
    [(149, 1)] ⟨cert37, trivial⟩ (by decide +kernel)

theorem cert265 : Nat.Prime 1562719 :=
  pock_of _ 6 2 21
    [(260453, 1)] ⟨cert264, trivial⟩ (by decide +kernel)

theorem cert266 : Nat.Prime 11848535459 :=
  pock_of _ 7582 2 34
    [(1562719, 1)] ⟨cert265, trivial⟩ (by decide +kernel)

theorem cert267 : Nat.Prime 94788283673 :=
  pock_of _ 8 2 37
    [(11848535459, 1)] ⟨cert266, trivial⟩ (by decide +kernel)

theorem cert268 : Nat.Prime 1626756524396027 :=
  pock_of _ 17162 2 51
    [(94788283673, 1)] ⟨cert267, trivial⟩ (by decide +kernel)

theorem cert269 : Nat.Prime 60589 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert270 : Nat.Prime 7537 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert271 : Nat.Prime 71 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert272 : Nat.Prime 111111111111111111111111111111111111111119111111111111111111111111111111111 :=
  bls_of _ 2106610694770667990364614658377840752498798380310 2 246 48204648688964564811583104
    [(1626756524396027, 1), (60589, 1), (7537, 1), (71, 1)] ⟨cert268, cert269, cert270, cert271, trivial⟩ (by decide +kernel)

theorem cert273 : Nat.Prime 5333 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert274 : Nat.Prime 1770557 :=
  pock_of _ 332 2 21
    [(5333, 1)] ⟨cert273, trivial⟩ (by decide +kernel)

theorem cert275 : Nat.Prime 7387259234177513 :=
  bls_of _ 4172279816 2 53 847523
    [(1770557, 1)] ⟨cert274, trivial⟩ (by decide +kernel)

theorem cert276 : Nat.Prime 12701916213832499892487057575434599912543397 :=
  bls_of _ 1719435559411055822713439492 2 144 6092145326248503
    [(7387259234177513, 1)] ⟨cert275, trivial⟩ (by decide +kernel)

theorem cert277 : Nat.Prime 203345408532395761083821649285090074776304269048499 :=
  pock_of _ 16009034 2 168
    [(12701916213832499892487057575434599912543397, 1)] ⟨cert276, trivial⟩ (by decide +kernel)

theorem cert278 : Nat.Prime 52640432597598355463291077993729837837491438737123033129 :=
  pock_of _ 258872 2 186
    [(203345408532395761083821649285090074776304269048499, 1)] ⟨cert277, trivial⟩ (by decide +kernel)

theorem cert279 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111141111111111 :=
  pock_of _ 21107560410926485590 2 250
    [(52640432597598355463291077993729837837491438737123033129, 1)] ⟨cert278, trivial⟩ (by decide +kernel)

theorem cert280 : Nat.Prime 233 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert281 : Nat.Prime 12279101 :=
  bls_of _ 52700 2 24 29
    [(233, 1)] ⟨cert280, trivial⟩ (by decide +kernel)

theorem cert282 : Nat.Prime 213830097690848069 :=
  bls_of _ 17414149268 2 58 2384049
    [(12279101, 1)] ⟨cert281, trivial⟩ (by decide +kernel)

theorem cert283 : Nat.Prime 427660195381696139 :=
  pock_of _ 2 2 59
    [(213830097690848069, 1)] ⟨cert282, trivial⟩ (by decide +kernel)

theorem cert284 : Nat.Prime 1627301783932362666000793 :=
  pock_of _ 3805128 2 81
    [(427660195381696139, 1)] ⟨cert283, trivial⟩ (by decide +kernel)

theorem cert285 : Nat.Prime 18919 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert286 : Nat.Prime 851577487441 :=
  bls_of _ 45011760 2 40 3457
    [(18919, 1)] ⟨cert285, trivial⟩ (by decide +kernel)

theorem cert287 : Nat.Prime 11111111111111111111111111111111111111111111111111111111411111111111111111111 :=
  bls_of _ 8017984608737738781609324404159632352470 2 253 1284538282384368527784661648899327764
    [(1627301783932362666000793, 1), (851577487441, 1)] ⟨cert284, cert286, trivial⟩ (by decide +kernel)

theorem cert288 : Nat.Prime 2828083 :=
  pock_of _ 366 2 22
    [(7727, 1)] ⟨cert117, trivial⟩ (by decide +kernel)

theorem cert289 : Nat.Prime 136641658229 :=
  pock_of _ 48316 2 37
    [(2828083, 1)] ⟨cert288, trivial⟩ (by decide +kernel)

theorem cert290 : Nat.Prime 997 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert291 : Nat.Prime 95713 :=
  pock_of _ 96 2 17
    [(997, 1)] ⟨cert290, trivial⟩ (by decide +kernel)

theorem cert292 : Nat.Prime 574279 :=
  pock_of _ 6 2 20
    [(95713, 1)] ⟨cert291, trivial⟩ (by decide +kernel)

theorem cert293 : Nat.Prime 56359 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert294 : Nat.Prime 1021 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert295 : Nat.Prime 227 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert296 : Nat.Prime 111111111111111111111111111111111111111311111111111111111111111111111111111111 :=
  bls_of _ 108401814898438220402726974520077621880738681761570 2 256 600080685555314680907268807
    [(136641658229, 1), (574279, 1), (56359, 1), (1021, 1), (227, 1)] ⟨cert289, cert292, cert293, cert294, cert295, trivial⟩ (by decide +kernel)

theorem cert297 : Nat.Prime 46619 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert298 : Nat.Prime 85685723 :=
  pock_of _ 1838 2 27
    [(46619, 1)] ⟨cert297, trivial⟩ (by decide +kernel)

theorem cert299 : Nat.Prime 2056457353 :=
  pock_of _ 24 2 31
    [(85685723, 1)] ⟨cert298, trivial⟩ (by decide +kernel)

theorem cert300 : Nat.Prime 6277 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert301 : Nat.Prime 150649 :=
  pock_of _ 24 2 18
    [(6277, 1)] ⟨cert300, trivial⟩ (by decide +kernel)

theorem cert302 : Nat.Prime 151 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert303 : Nat.Prime 480050543473942180729179097525963557802672360547939 :=
  bls_of _ 101602099886644996917142336061654 2 169 4533853914007874184
    [(2056457353, 1), (150649, 1), (151, 1), (101, 1)] ⟨cert299, cert301, cert302, cert52, trivial⟩ (by decide +kernel)

theorem cert304 : Nat.Prime 91540062433810944481487163729415329049776254877286319357166999491 :=
  pock_of _ 190688384125910 2 216
    [(480050543473942180729179097525963557802672360547939, 1)] ⟨cert303, trivial⟩ (by decide +kernel)

theorem cert305 : Nat.Prime 4115226348559670781893004115226337448559670781893004115226337448559670781893 :=
  pock_of _ 44955468012 2 252
    [(91540062433810944481487163729415329049776254877286319357166999491, 1)] ⟨cert304, trivial⟩ (by decide +kernel)

theorem cert306 : Nat.Prime 1111111114111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 270 2 260
    [(4115226348559670781893004115226337448559670781893004115226337448559670781893, 1)] ⟨cert305, trivial⟩ (by decide +kernel)

theorem cert307 : Nat.Prime 47381 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert308 : Nat.Prime 12319061 :=
  pock_of _ 260 2 24
    [(47381, 1)] ⟨cert307, trivial⟩ (by decide +kernel)

theorem cert309 : Nat.Prime 24638123 :=
  pock_of _ 2 2 25
    [(12319061, 1)] ⟨cert308, trivial⟩ (by decide +kernel)

theorem cert310 : Nat.Prime 41539875379 :=
  pock_of _ 1686 2 36
    [(24638123, 1)] ⟨cert309, trivial⟩ (by decide +kernel)

theorem cert311 : Nat.Prime 368857 :=
  bls_of _ 3384 2 19 0
    [(109, 1)] ⟨cert178, trivial⟩ (by decide +kernel)

theorem cert312 : Nat.Prime 28033133 :=
  pock_of _ 76 2 25
    [(368857, 1)] ⟨cert311, trivial⟩ (by decide +kernel)

theorem cert313 : Nat.Prime 281 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert314 : Nat.Prime 9440477 :=
  bls_of _ 33596 2 24 155
    [(281, 1)] ⟨cert313, trivial⟩ (by decide +kernel)

theorem cert315 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111011111111111 :=
  bls_of _ 18376552335821678590053372130589598137912151868428318 3 263 378298215255704354378086257
    [(41539875379, 1), (28033133, 1), (9440477, 1), (11, 1), (5, 1)] ⟨cert310, cert312, cert314, cert7, cert67, trivial⟩ (by decide +kernel)

theorem cert316 : Nat.Prime 73 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert317 : Nat.Prime 67 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert318 : Nat.Prime 665177 :=
  pock_of _ 136 2 20
    [(73, 1), (67, 1)] ⟨cert316, cert317, trivial⟩ (by decide +kernel)

theorem cert319 : Nat.Prime 156407081688019 :=
  bls_of _ 235136034 2 48 328552
    [(665177, 1)] ⟨cert318, trivial⟩ (by decide +kernel)

theorem cert320 : Nat.Prime 6569097430896799 :=
  pock_of _ 42 2 53
    [(156407081688019, 1)] ⟨cert319, trivial⟩ (by decide +kernel)

theorem cert321 : Nat.Prime 16567 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert322 : Nat.Prime 6229193 :=
  pock_of _ 376 2 23
    [(16567, 1)] ⟨cert321, trivial⟩ (by decide +kernel)

theorem cert323 : Nat.Prime 1229 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert324 : Nat.Prime 167 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert325 : Nat.Prime 111111111111111111111111111111111111111113111111111111111111111111111111111111111 :=
  bls_of _ 13229750271281484929478653303700138149678564827638110 2 266 3642378885908360991696633449
    [(6569097430896799, 1), (6229193, 1), (1229, 1), (167, 1)] ⟨cert320, cert322, cert323, cert324, trivial⟩ (by decide +kernel)

theorem cert326 : Nat.Prime 269 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert327 : Nat.Prime 98993 :=
  bls_of _ 368 2 17 98
    [(269, 1)] ⟨cert326, trivial⟩ (by decide +kernel)

theorem cert328 : Nat.Prime 443638587270919 :=
  bls_of _ 4481514726 2 49 2588
    [(98993, 1)] ⟨cert327, trivial⟩ (by decide +kernel)

theorem cert329 : Nat.Prime 613471 :=
  bls_of _ 3630 2 20 80
    [(13, 2)] ⟨cert39, trivial⟩ (by decide +kernel)

theorem cert330 : Nat.Prime 92020651 :=
  pock_of _ 150 2 27
    [(613471, 1)] ⟨cert329, trivial⟩ (by decide +kernel)

theorem cert331 : Nat.Prime 91919724658340121533761565141095007436253790216111147434569105724085237 :=
  bls_of _ 15111508903163209911304043777535199135687112756 2 236 5286541318061779331750562
    [(443638587270919, 1), (92020651, 1), (149, 1)] ⟨cert328, cert330, cert37, trivial⟩ (by decide +kernel)

theorem cert332 : Nat.Prime 1111111111111111111111111111111111111111111111121111111111111111111111111111111111 :=
  pock_of _ 12087842030 2 270
    [(91919724658340121533761565141095007436253790216111147434569105724085237, 1)] ⟨cert331, trivial⟩ (by decide +kernel)

theorem cert333 : Nat.Prime 1619 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert334 : Nat.Prime 896927 :=
  pock_of _ 554 2 20
    [(1619, 1)] ⟨cert333, trivial⟩ (by decide +kernel)

theorem cert335 : Nat.Prime 8384473597 :=
  pock_of _ 9348 2 33
    [(896927, 1)] ⟨cert334, trivial⟩ (by decide +kernel)

theorem cert336 : Nat.Prime 4457 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert337 : Nat.Prime 2843567 :=
  pock_of _ 638 2 22
    [(4457, 1)] ⟨cert336, trivial⟩ (by decide +kernel)

theorem cert338 : Nat.Prime 5186666209 :=
  pock_of _ 1824 2 33
    [(2843567, 1)] ⟨cert337, trivial⟩ (by decide +kernel)

theorem cert339 : Nat.Prime 5233 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert340 : Nat.Prime 219787 :=
  pock_of _ 42 2 18
    [(5233, 1)] ⟨cert339, trivial⟩ (by decide +kernel)

theorem cert341 : Nat.Prime 239 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert342 : Nat.Prime 11111111111111111111111111111111111111111111111111171111111111111111111111111111111 :=
  bls_of _ 4863999116985644384674032741183069657977795565988709990 2 273 4710587614629374478085508
    [(8384473597, 1), (5186666209, 1), (219787, 1), (239, 1)] ⟨cert335, cert338, cert340, cert341, trivial⟩ (by decide +kernel)

theorem cert343 : Nat.Prime 49433 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert344 : Nat.Prime 565315789 :=
  pock_of _ 11436 2 30
    [(49433, 1)] ⟨cert343, trivial⟩ (by decide +kernel)

theorem cert345 : Nat.Prime 281527262923 :=
  pock_of _ 498 2 39
    [(565315789, 1)] ⟨cert344, trivial⟩ (by decide +kernel)

theorem cert346 : Nat.Prime 62649387927306883 :=
  pock_of _ 222534 2 56
    [(281527262923, 1)] ⟨cert345, trivial⟩ (by decide +kernel)

theorem cert347 : Nat.Prime 40801 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert348 : Nat.Prime 408011 :=
  pock_of _ 10 2 19
    [(40801, 1)] ⟨cert347, trivial⟩ (by decide +kernel)

theorem cert349 : Nat.Prime 1627963891 :=
  pock_of _ 3990 2 31
    [(408011, 1)] ⟨cert348, trivial⟩ (by decide +kernel)

theorem cert350 : Nat.Prime 191 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert351 : Nat.Prime 111111111111111111111111111111111111111111111111111111115111111111111111111111111111 :=
  bls_of _ 5703776809880695267680730129809191118783327759965994570 2 276 10544964703615501560001822549
    [(62649387927306883, 1), (1627963891, 1), (191, 1)] ⟨cert346, cert349, cert350, trivial⟩ (by decide +kernel)

theorem cert352 : Nat.Prime 1283 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert353 : Nat.Prime 1200889 :=
  pock_of _ 936 2 21
    [(1283, 1)] ⟨cert352, trivial⟩ (by decide +kernel)

theorem cert354 : Nat.Prime 557757699607 :=
  pock_of _ 464454 2 40
    [(1200889, 1)] ⟨cert353, trivial⟩ (by decide +kernel)

theorem cert355 : Nat.Prime 463 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert356 : Nat.Prime 9934129 :=
  bls_of _ 21456 2 24 157
    [(463, 1)] ⟨cert355, trivial⟩ (by decide +kernel)

theorem cert357 : Nat.Prime 203977 :=
  pock_of _ 72 2 18
    [(2833, 1)] ⟨cert162, trivial⟩ (by decide +kernel)

theorem cert358 : Nat.Prime 18269 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert359 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111141111111111 :=
  bls_of _ 53812868799003264621990771567137763621936978945910535490 2 280 11316509091606318828810497355
    [(557757699607, 1), (9934129, 1), (203977, 1), (18269, 1)] ⟨cert354, cert356, cert357, cert358, trivial⟩ (by decide +kernel)

theorem cert360 : Nat.Prime 14051 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert361 : Nat.Prime 4443347731 :=
  bls_of _ 316230 2 33 7107
    [(14051, 1)] ⟨cert360, trivial⟩ (by decide +kernel)

theorem cert362 : Nat.Prime 20101 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert363 : Nat.Prime 5628281 :=
  pock_of _ 280 2 23
    [(20101, 1)] ⟨cert362, trivial⟩ (by decide +kernel)

theorem cert364 : Nat.Prime 11256563 :=
  pock_of _ 2 2 24
    [(5628281, 1)] ⟨cert363, trivial⟩ (by decide +kernel)

theorem cert365 : Nat.Prime 259229 :=
  bls_of _ 916 2 18 66
    [(283, 1)] ⟨cert78, trivial⟩ (by decide +kernel)

theorem cert366 : Nat.Prime 19207 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert367 : Nat.Prime 2879 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert368 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111113111 :=
  bls_of _ 15497319848836778748498856083348106921637267070526122510 2 283 678319761121629990096746801246
    [(4443347731, 1), (11256563, 1), (259229, 1), (19207, 1), (2879, 1)] ⟨cert361, cert364, cert365, cert366, cert367, trivial⟩ (by decide +kernel)

theorem cert369 : Nat.Prime 179 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert370 : Nat.Prime 1664701 :=
  bls_of _ 9300 2 21 170
    [(179, 1)] ⟨cert369, trivial⟩ (by decide +kernel)

theorem cert371 : Nat.Prime 731216584849 :=
  pock_of _ 439248 2 40
    [(1664701, 1)] ⟨cert370, trivial⟩ (by decide +kernel)

theorem cert372 : Nat.Prime 31 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert373 : Nat.Prime 8905681 :=
  bls_of _ 10640 3 24 595
    [(31, 1), (3, 3)] ⟨cert372, cert68, trivial⟩ (by decide +kernel)

theorem cert374 : Nat.Prime 449 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert375 : Nat.Prime 8239151 :=
  bls_of _ 18350 2 23 389
    [(449, 1)] ⟨cert374, trivial⟩ (by decide +kernel)

theorem cert376 : Nat.Prime 743 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert377 : Nat.Prime 768263 :=
  bls_of _ 1034 2 20 290
    [(743, 1)] ⟨cert376, trivial⟩ (by decide +kernel)

theorem cert378 : Nat.Prime 1536527 :=
  pock_of _ 2 2 21
    [(768263, 1)] ⟨cert377, trivial⟩ (by decide +kernel)

theorem cert379 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111113111111111111111111111111 :=
  bls_of _ 1347788245010198331537329008001017196811110005135070470 2 286 15064677593804277121936898632137
    [(731216584849, 1), (8905681, 1), (8239151, 1), (1536527, 1)] ⟨cert371, cert373, cert375, cert378, trivial⟩ (by decide +kernel)

theorem cert380 : Nat.Prime 2459 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert381 : Nat.Prime 978683 :=
  pock_of _ 398 2 20
    [(2459, 1)] ⟨cert380, trivial⟩ (by decide +kernel)

theorem cert382 : Nat.Prime 12169154179212659 :=
  bls_of _ 12434214326 2 54 46810
    [(978683, 1)] ⟨cert381, trivial⟩ (by decide +kernel)

theorem cert383 : Nat.Prime 317 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert384 : Nat.Prime 157867 :=
  bls_of _ 498 2 18 180
    [(317, 1)] ⟨cert383, trivial⟩ (by decide +kernel)

theorem cert385 : Nat.Prime 44004794783 :=
  bls_of _ 278746 2 36 120878
    [(157867, 1)] ⟨cert384, trivial⟩ (by decide +kernel)

theorem cert386 : Nat.Prime 27678751 :=
  bls_of _ 44286 5 25 535
    [(5, 4)] ⟨cert67, trivial⟩ (by decide +kernel)

theorem cert387 : Nat.Prime 1111111111111111811111111111111111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 74963629978076546714026590684865734711997768369572130 2 290 4987657948835407902959608675322962
    [(12169154179212659, 1), (44004794783, 1), (27678751, 1)] ⟨cert382, cert385, cert386, trivial⟩ (by decide +kernel)

theorem cert388 : Nat.Prime 163 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert389 : Nat.Prime 2577031 :=
  bls_of _ 15810 2 22 160
    [(163, 1)] ⟨cert388, trivial⟩ (by decide +kernel)

theorem cert390 : Nat.Prime 1482493777433 :=
  pock_of _ 575272 2 41
    [(2577031, 1)] ⟨cert389, trivial⟩ (by decide +kernel)

theorem cert391 : Nat.Prime 1177100059281803 :=
  pock_of _ 794 2 51
    [(1482493777433, 1)] ⟨cert390, trivial⟩ (by decide +kernel)

theorem cert392 : Nat.Prime 190027 :=
  bls_of _ 782 2 18 52
    [(3, 5)] ⟨cert68, trivial⟩ (by decide +kernel)

theorem cert393 : Nat.Prime 86272259 :=
  pock_of _ 454 2 27
    [(190027, 1)] ⟨cert392, trivial⟩ (by decide +kernel)

theorem cert394 : Nat.Prime 2760712289 :=
  pock_of _ 32 2 32
    [(86272259, 1)] ⟨cert393, trivial⟩ (by decide +kernel)

theorem cert395 : Nat.Prime 97989135092336364683391611185066509128567751993936020645771 :=
  bls_of _ 30153893339647093827214766249265310 2 196 2920104256733246057396678
    [(1177100059281803, 1), (2760712289, 1)] ⟨cert391, cert394, trivial⟩ (by decide +kernel)

theorem cert396 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111117111 :=
  pock_of _ 113391256088146657657995981410 2 293
    [(97989135092336364683391611185066509128567751993936020645771, 1)] ⟨cert395, trivial⟩ (by decide +kernel)

theorem cert397 : Nat.Prime 4961054419 :=
  bls_of _ 299454 2 33 1247
    [(16567, 1)] ⟨cert321, trivial⟩ (by decide +kernel)

theorem cert398 : Nat.Prime 28351 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert399 : Nat.Prime 5733503900610107058386787954095787869 :=
  bls_of _ 40764088836708358500172 2 123 132812362157251
    [(4961054419, 1), (28351, 1)] ⟨cert397, cert398, trivial⟩ (by decide +kernel)

theorem cert400 : Nat.Prime 360671449093448134660694756552603252105442774671 :=
  pock_of _ 62905939430 2 158
    [(5733503900610107058386787954095787869, 1)] ⟨cert399, trivial⟩ (by decide +kernel)

theorem cert401 : Nat.Prime 2549184826369099175921153696385499384827761861281896951527024149 :=
  pock_of _ 7067886390166188 2 211
    [(360671449093448134660694756552603252105442774671, 1)] ⟨cert400, trivial⟩ (by decide +kernel)

theorem cert402 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111113111 :=
  pock_of _ 43586918438303623981555390 2 296
    [(2549184826369099175921153696385499384827761861281896951527024149, 1)] ⟨cert401, trivial⟩ (by decide +kernel)

theorem cert403 : Nat.Prime 21673 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert404 : Nat.Prime 20806081 :=
  pock_of _ 960 2 25
    [(21673, 1)] ⟨cert403, trivial⟩ (by decide +kernel)

theorem cert405 : Nat.Prime 831660669733 :=
  pock_of _ 39972 2 40
    [(20806081, 1)] ⟨cert404, trivial⟩ (by decide +kernel)

theorem cert406 : Nat.Prime 38447 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert407 : Nat.Prime 6305309 :=
  pock_of _ 164 2 23
    [(38447, 1)] ⟨cert406, trivial⟩ (by decide +kernel)

theorem cert408 : Nat.Prime 599634885901 :=
  pock_of _ 95100 2 40
    [(6305309, 1)] ⟨cert407, trivial⟩ (by decide +kernel)

theorem cert409 : Nat.Prime 2591 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert410 : Nat.Prime 14115769 :=
  bls_of _ 5448 2 24 265
    [(2591, 1)] ⟨cert409, trivial⟩ (by decide +kernel)

theorem cert411 : Nat.Prime 1111111111111111111111111111111115111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 157841025075962054568317036918055276301064313534741369813430 2 300 4304833843123991153304597876083
    [(831660669733, 1), (599634885901, 1), (14115769, 1)] ⟨cert405, cert408, cert410, trivial⟩ (by decide +kernel)

theorem cert412 : Nat.Prime 540041 :=
  bls_of _ 920 2 20 332
    [(587, 1)] ⟨cert10, trivial⟩ (by decide +kernel)

theorem cert413 : Nat.Prime 58324429 :=
  pock_of _ 108 2 26
    [(540041, 1)] ⟨cert412, trivial⟩ (by decide +kernel)

theorem cert414 : Nat.Prime 28167899634409 :=
  pock_of _ 482952 2 45
    [(58324429, 1)] ⟨cert413, trivial⟩ (by decide +kernel)

theorem cert415 : Nat.Prime 412244442817592769093201893996642605881306745703 :=
  bls_of _ 6172609335458364338388249505618 2 159 4562122454098729
    [(28167899634409, 1), (2371, 1)] ⟨cert414, cert72, trivial⟩ (by decide +kernel)

theorem cert416 : Nat.Prime 8252418229080536354257511891488874485461368912794422196687132717229 :=
  pock_of _ 20018264340150274676 2 223
    [(412244442817592769093201893996642605881306745703, 1)] ⟨cert415, trivial⟩ (by decide +kernel)

theorem cert417 : Nat.Prime 11111111111111111111111111111111111111111111111111111141111111111111111111111111111111111111 :=
  pock_of _ 1346406689854481977074590 2 303
    [(8252418229080536354257511891488874485461368912794422196687132717229, 1)] ⟨cert416, trivial⟩ (by decide +kernel)

theorem cert418 : Nat.Prime 6361 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert419 : Nat.Prime 76333 :=
  pock_of _ 12 2 17
    [(6361, 1)] ⟨cert418, trivial⟩ (by decide +kernel)

theorem cert420 : Nat.Prime 12203176258789 :=
  bls_of _ 159867636 2 44 26333
    [(76333, 1)] ⟨cert419, trivial⟩ (by decide +kernel)

theorem cert421 : Nat.Prime 8515596050555622403 :=
  pock_of _ 697818 2 63
    [(12203176258789, 1)] ⟨cert420, trivial⟩ (by decide +kernel)

theorem cert422 : Nat.Prime 17 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert423 : Nat.Prime 1254839 :=
  bls_of _ 4342 2 21 0
    [(17, 2)] ⟨cert422, trivial⟩ (by decide +kernel)

theorem cert424 : Nat.Prime 132991327999118733199877413185595204665522303586510456082663201 :=
  bls_of _ 12445726784711207166392171439367229600 2 207 8895386804068305581173580
    [(8515596050555622403, 1), (1254839, 1)] ⟨cert421, cert423, trivial⟩ (by decide +kernel)

theorem cert425 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111118111111 :=
  pock_of _ 835476363630622507150736359110 2 306
    [(132991327999118733199877413185595204665522303586510456082663201, 1)] ⟨cert424, trivial⟩ (by decide +kernel)

theorem cert426 : Nat.Prime 4493 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert427 : Nat.Prime 188707 :=
  pock_of _ 42 2 18
    [(4493, 1)] ⟨cert426, trivial⟩ (by decide +kernel)

theorem cert428 : Nat.Prime 28433993347 :=
  pock_of _ 150678 2 35
    [(188707, 1)] ⟨cert427, trivial⟩ (by decide +kernel)

theorem cert429 : Nat.Prime 8814537937571 :=
  pock_of _ 310 2 44
    [(28433993347, 1)] ⟨cert428, trivial⟩ (by decide +kernel)

theorem cert430 : Nat.Prime 1889 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert431 : Nat.Prime 1964561 :=
  pock_of _ 1040 2 21
    [(1889, 1)] ⟨cert430, trivial⟩ (by decide +kernel)

theorem cert432 : Nat.Prime 307 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert433 : Nat.Prime 322351 :=
  bls_of _ 1050 2 19 128
    [(307, 1)] ⟨cert432, trivial⟩ (by decide +kernel)

theorem cert434 : Nat.Prime 2900187212014853819239301659628941869566881720478755828502614752236701957913776662737 :=
  bls_of _ 199139706514308326416771105208774936802069971095302573584 2 281 2159466750251643745590713461
    [(8814537937571, 1), (1964561, 1), (322351, 1), (2609, 1)] ⟨cert429, cert431, cert433, cert249, trivial⟩ (by decide +kernel)

theorem cert435 : Nat.Prime 1111111111111111111111118111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 383117030 2 310
    [(2900187212014853819239301659628941869566881720478755828502614752236701957913776662737, 1)] ⟨cert434, trivial⟩ (by decide +kernel)

theorem cert436 : Nat.Prime 3109 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert437 : Nat.Prime 1784567 :=
  pock_of _ 574 2 21
    [(3109, 1)] ⟨cert436, trivial⟩ (by decide +kernel)

theorem cert438 : Nat.Prime 13969398966976963 :=
  bls_of _ 7827892686 2 54 781823
    [(1784567, 1)] ⟨cert437, trivial⟩ (by decide +kernel)

theorem cert439 : Nat.Prime 6733 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert440 : Nat.Prime 194888475979 :=
  bls_of _ 28945266 2 38 0
    [(6733, 1)] ⟨cert439, trivial⟩ (by decide +kernel)

theorem cert441 : Nat.Prime 10103 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert442 : Nat.Prime 202061 :=
  pock_of _ 20 2 18
    [(10103, 1)] ⟨cert441, trivial⟩ (by decide +kernel)

theorem cert443 : Nat.Prime 569812021 :=
  pock_of _ 2820 2 30
    [(202061, 1)] ⟨cert442, trivial⟩ (by decide +kernel)

theorem cert444 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111131111111111 :=
  bls_of _ 7162456593500444462099030552106319396551033861676534054830 2 313 26711505254091719126292656240287982
    [(13969398966976963, 1), (194888475979, 1), (569812021, 1)] ⟨cert438, cert440, cert443, trivial⟩ (by decide +kernel)

theorem cert445 : Nat.Prime 14983 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert446 : Nat.Prime 1977757 :=
  pock_of _ 132 2 21
    [(14983, 1)] ⟨cert445, trivial⟩ (by decide +kernel)

theorem cert447 : Nat.Prime 25094825071697 :=
  bls_of _ 12688528 2 45 821985
    [(1977757, 1)] ⟨cert446, trivial⟩ (by decide +kernel)

theorem cert448 : Nat.Prime 10477 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert449 : Nat.Prime 8899478111 :=
  bls_of _ 849430 2 34 792
    [(10477, 1)] ⟨cert448, trivial⟩ (by decide +kernel)

theorem cert450 : Nat.Prime 53396868667 :=
  pock_of _ 6 2 36
    [(8899478111, 1)] ⟨cert449, trivial⟩ (by decide +kernel)

theorem cert451 : Nat.Prime 6053 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert452 : Nat.Prime 29574959 :=
  pock_of _ 4886 2 25
    [(6053, 1)] ⟨cert451, trivial⟩ (by decide +kernel)

theorem cert453 : Nat.Prime 3138114080677084515029416838297971024098111504913047097537889040240130999944675048757663 :=
  bls_of _ 79185308679866218572592368364853779926745606745375770182 2 291 27483305553389423970001734067423
    [(25094825071697, 1), (53396868667, 1), (29574959, 1)] ⟨cert447, cert450, cert452, trivial⟩ (by decide +kernel)

theorem cert454 : Nat.Prime 111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111 :=
  pock_of _ 35406970 2 316
    [(3138114080677084515029416838297971024098111504913047097537889040240130999944675048757663, 1)] ⟨cert453, trivial⟩ (by decide +kernel)

theorem cert455 : Nat.Prime 61 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert456 : Nat.Prime 245587 :=
  pock_of _ 66 2 18
    [(61, 2)] ⟨cert455, trivial⟩ (by decide +kernel)

theorem cert457 : Nat.Prime 2246629877 :=
  pock_of _ 9148 2 32
    [(245587, 1)] ⟨cert456, trivial⟩ (by decide +kernel)

theorem cert458 : Nat.Prime 13577 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert459 : Nat.Prime 600782251 :=
  bls_of _ 44250 2 30 3518
    [(13577, 1)] ⟨cert458, trivial⟩ (by decide +kernel)

theorem cert460 : Nat.Prime 8233427 :=
  pock_of _ 274 2 23
    [(199, 1), (151, 1)] ⟨cert202, cert302, trivial⟩ (by decide +kernel)

theorem cert461 : Nat.Prime 95393 :=
  bls_of _ 352 2 17 80
    [(271, 1)] ⟨cert217, trivial⟩ (by decide +kernel)

theorem cert462 : Nat.Prime 190787 :=
  pock_of _ 2 2 18
    [(95393, 1)] ⟨cert461, trivial⟩ (by decide +kernel)

theorem cert463 : Nat.Prime 139 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert464 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111111111 :=
  bls_of _ 3770202248723055252464590179280062626640779183973197534749119630 2 320 211089191644659166260127382100872
    [(2246629877, 1), (600782251, 1), (8233427, 1), (190787, 1), (139, 1)] ⟨cert457, cert459, cert460, cert462, cert463, trivial⟩ (by decide +kernel)

theorem cert465 : Nat.Prime 11261 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert466 : Nat.Prime 29124324301 :=
  bls_of _ 2586300 2 35 7530
    [(11261, 1)] ⟨cert465, trivial⟩ (by decide +kernel)

theorem cert467 : Nat.Prime 465989188817 :=
  pock_of _ 16 2 39
    [(29124324301, 1)] ⟨cert466, trivial⟩ (by decide +kernel)

theorem cert468 : Nat.Prime 4007 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert469 : Nat.Prime 200351 :=
  pock_of _ 50 2 18
    [(4007, 1)] ⟨cert468, trivial⟩ (by decide +kernel)

theorem cert470 : Nat.Prime 24960929687 :=
  pock_of _ 124586 2 35
    [(200351, 1)] ⟨cert469, trivial⟩ (by decide +kernel)

theorem cert471 : Nat.Prime 593 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert472 : Nat.Prime 40650151 :=
  bls_of _ 68550 2 26 354
    [(593, 1)] ⟨cert471, trivial⟩ (by decide +kernel)

theorem cert473 : Nat.Prime 24385575022755883245773836005508362356870920723921408641936700860824174359733 :=
  bls_of _ 51574406606936107276693726640955182473507976308 2 254 244157878670465320713811525385
    [(465989188817, 1), (24960929687, 1), (40650151, 1)] ⟨cert467, cert470, cert472, trivial⟩ (by decide +kernel)

theorem cert474 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111 :=
  pock_of _ 455642776548945730670 2 323
    [(24385575022755883245773836005508362356870920723921408641936700860824174359733, 1)] ⟨cert473, trivial⟩ (by decide +kernel)

theorem cert475 : Nat.Prime 2758213 :=
  pock_of _ 324 2 22
    [(8513, 1)] ⟨cert221, trivial⟩ (by decide +kernel)

theorem cert476 : Nat.Prime 17025675556403321 :=
  bls_of _ 6172719640 2 54 2597158
    [(2758213, 1)] ⟨cert475, trivial⟩ (by decide +kernel)

theorem cert477 : Nat.Prime 2477 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert478 : Nat.Prime 325886228279182433949355410736668882257218516565265134330219038297331 :=
  bls_of _ 1288980836573145973821903189303903264878462302 2 228 238218123363045169857481
    [(17025675556403321, 1), (2477, 1), (109, 1), (11, 1), (5, 1)] ⟨cert476, cert477, cert178, cert7, cert67, trivial⟩ (by decide +kernel)

theorem cert479 : Nat.Prime 181784855387972728215557210696017674327253103249590341868120390170569605613831 :=
  pock_of _ 557816930 2 257
    [(325886228279182433949355410736668882257218516565265134330219038297331, 1)] ⟨cert478, trivial⟩ (by decide +kernel)

theorem cert480 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111811111111 :=
  pock_of _ 611223145481361468810 2 326
    [(181784855387972728215557210696017674327253103249590341868120390170569605613831, 1)] ⟨cert479, trivial⟩ (by decide +kernel)

theorem cert481 : Nat.Prime 22349 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert482 : Nat.Prime 62621899 :=
  pock_of _ 2802 2 26
    [(22349, 1)] ⟨cert481, trivial⟩ (by decide +kernel)

theorem cert483 : Nat.Prime 1377681779 :=
  pock_of _ 22 2 31
    [(62621899, 1)] ⟨cert482, trivial⟩ (by decide +kernel)

theorem cert484 : Nat.Prime 60617998277 :=
  pock_of _ 44 2 36
    [(1377681779, 1)] ⟨cert483, trivial⟩ (by decide +kernel)

theorem cert485 : Nat.Prime 133602068202509 :=
  pock_of _ 2204 2 47
    [(60617998277, 1)] ⟨cert484, trivial⟩ (by decide +kernel)

theorem cert486 : Nat.Prime 359 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert487 : Nat.Prime 1483377949 :=
  pock_of _ 5668 5 31
    [(3, 6), (359, 1)] ⟨cert68, cert486, trivial⟩ (by decide +kernel)

theorem cert488 : Nat.Prime 6327430481279083023791093467298822240869140693462217088080799717382473 :=
  bls_of _ 31927313915433332455901599634379271585756262792 2 232 50681474549859516844616
    [(133602068202509, 1), (1483377949, 1)] ⟨cert485, cert487, trivial⟩ (by decide +kernel)

theorem cert489 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111 :=
  pock_of _ 175602262940469515461931506070 2 330
    [(6327430481279083023791093467298822240869140693462217088080799717382473, 1)] ⟨cert488, trivial⟩ (by decide +kernel)

theorem cert490 : Nat.Prime 61007 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert491 : Nat.Prime 3313032964489 :=
  bls_of _ 54305784 2 42 9553
    [(61007, 1)] ⟨cert490, trivial⟩ (by decide +kernel)

theorem cert492 : Nat.Prime 659 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert493 : Nat.Prime 23492033 :=
  bls_of _ 35648 2 25 60
    [(659, 1)] ⟨cert492, trivial⟩ (by decide +kernel)

theorem cert494 : Nat.Prime 1571 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert495 : Nat.Prime 471301 :=
  pock_of _ 300 2 19
    [(1571, 1)] ⟨cert494, trivial⟩ (by decide +kernel)

theorem cert496 : Nat.Prime 34819 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert497 : Nat.Prime 181 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert498 : Nat.Prime 11111111113111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 3204251837831749067735974006306712508459686011154380322858896931518 2 333 1194169357116198296085439168426031
    [(3313032964489, 1), (23492033, 1), (471301, 1), (34819, 1), (181, 1), (5, 1), (3, 1)] ⟨cert491, cert493, cert495, cert496, cert497, cert67, cert68, trivial⟩ (by decide +kernel)

theorem cert499 : Nat.Prime 53959 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert500 : Nat.Prime 647509 :=
  pock_of _ 12 2 20
    [(53959, 1)] ⟨cert499, trivial⟩ (by decide +kernel)

theorem cert501 : Nat.Prime 34965487 :=
  pock_of _ 54 2 26
    [(647509, 1)] ⟨cert500, trivial⟩ (by decide +kernel)

theorem cert502 : Nat.Prime 28249084911951260993 :=
  bls_of _ 807913383616 2 65 840993
    [(34965487, 1)] ⟨cert501, trivial⟩ (by decide +kernel)

theorem cert503 : Nat.Prime 56498169823902521987 :=
  pock_of _ 2 2 66
    [(28249084911951260993, 1)] ⟨cert502, trivial⟩ (by decide +kernel)

theorem cert504 : Nat.Prime 338989018943415131923 :=
  pock_of _ 6 2 69
    [(56498169823902521987, 1)] ⟨cert503, trivial⟩ (by decide +kernel)

theorem cert505 : Nat.Prime 9769 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert506 : Nat.Prime 1996946449231 :=
  pock_of _ 83130 2 41
    [(9769, 1), (2459, 1)] ⟨cert505, cert380, trivial⟩ (by decide +kernel)

theorem cert507 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111611 :=
  bls_of _ 5659882870917958692747082065291185387038350196142125375130774861930 2 336 16049668133737429323491104231185308
    [(338989018943415131923, 1), (1996946449231, 1), (29, 1)] ⟨cert504, cert506, cert8, trivial⟩ (by decide +kernel)

theorem cert508 : Nat.Prime 3343 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert509 : Nat.Prime 7011828839 :=
  bls_of _ 2097466 2 33 1404
    [(3343, 1)] ⟨cert508, trivial⟩ (by decide +kernel)

theorem cert510 : Nat.Prime 7245510810611819659 :=
  pock_of _ 1033326822 2 63
    [(7011828839, 1)] ⟨cert509, trivial⟩ (by decide +kernel)

theorem cert511 : Nat.Prime 162750685700417043725725933421786177821491382605468293 :=
  bls_of _ 22462279051747654464671599891403788 2 177 6666418280193366016
    [(7245510810611819659, 1)] ⟨cert510, trivial⟩ (by decide +kernel)

theorem cert512 : Nat.Prime 7728966916646753644721758996538457931705631021277238312872317 :=
  pock_of _ 47489612 2 203
    [(162750685700417043725725933421786177821491382605468293, 1)] ⟨cert511, trivial⟩ (by decide +kernel)

theorem cert513 : Nat.Prime 156809388008345124165650371582869966070841287885902998950065597273921913617359 :=
  pock_of _ 20288531403932774 2 257
    [(7728966916646753644721758996538457931705631021277238312872317, 1)] ⟨cert512, trivial⟩ (by decide +kernel)

theorem cert514 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111 :=
  pock_of _ 7085743559256667090003290 2 339
    [(156809388008345124165650371582869966070841287885902998950065597273921913617359, 1)] ⟨cert513, trivial⟩ (by decide +kernel)

theorem cert515 : Nat.Prime 104639 :=
  pock_of _ 226 2 17
    [(463, 1)] ⟨cert355, trivial⟩ (by decide +kernel)

theorem cert516 : Nat.Prime 837113 :=
  pock_of _ 8 2 20
    [(104639, 1)] ⟨cert515, trivial⟩ (by decide +kernel)

theorem cert517 : Nat.Prime 97105109 :=
  pock_of _ 116 2 27
    [(837113, 1)] ⟨cert516, trivial⟩ (by decide +kernel)

theorem cert518 : Nat.Prime 2837468382784093 :=
  pock_of _ 29220588 2 52
    [(97105109, 1)] ⟨cert517, trivial⟩ (by decide +kernel)

theorem cert519 : Nat.Prime 6011 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert520 : Nat.Prime 215891077 :=
  bls_of _ 35916 2 28 5860
    [(6011, 1)] ⟨cert519, trivial⟩ (by decide +kernel)

theorem cert521 : Nat.Prime 33457 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert522 : Nat.Prime 14639 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert523 : Nat.Prime 79 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert524 : Nat.Prime 11111111111911111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 468776970786747543653514462385772857952167271837612182237688762745030 2 343 16317928458752362073580129087282350
    [(2837468382784093, 1), (215891077, 1), (33457, 1), (14639, 1), (79, 1)] ⟨cert518, cert520, cert521, cert522, cert523, trivial⟩ (by decide +kernel)

theorem cert525 : Nat.Prime 25849 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert526 : Nat.Prime 99239067217 :=
  bls_of _ 3839184 2 37 13531
    [(25849, 1)] ⟨cert525, trivial⟩ (by decide +kernel)

theorem cert527 : Nat.Prime 3914015447987453844033972847871 :=
  bls_of _ 39440268411924062110 2 102 19519493914
    [(99239067217, 1)] ⟨cert526, trivial⟩ (by decide +kernel)

theorem cert528 : Nat.Prime 34719782853380947692503080563509928731 :=
  pock_of _ 8870630 2 125
    [(3914015447987453844033972847871, 1)] ⟨cert527, trivial⟩ (by decide +kernel)

theorem cert529 : Nat.Prime 21712810179356066755018633590837260276981070509 :=
  pock_of _ 625372868 2 154
    [(34719782853380947692503080563509928731, 1)] ⟨cert528, trivial⟩ (by decide +kernel)

theorem cert530 : Nat.Prime 41561773602621065993833223414209524169439534052126185849757636751 :=
  pock_of _ 1914159118939695750 2 215
    [(21712810179356066755018633590837260276981070509, 1)] ⟨cert529, trivial⟩ (by decide +kernel)

theorem cert531 : Nat.Prime 14781459193348135522414918848508800603533005865089989644347572104536612877351783167081363 :=
  pock_of _ 355650346750744835702862 2 293
    [(41561773602621065993833223414209524169439534052126185849757636751, 1)] ⟨cert530, trivial⟩ (by decide +kernel)

theorem cert532 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111 :=
  pock_of _ 7516924388703970 2 346
    [(14781459193348135522414918848508800603533005865089989644347572104536612877351783167081363, 1)] ⟨cert531, trivial⟩ (by decide +kernel)

theorem cert533 : Nat.Prime 228341 :=
  bls_of _ 980 2 18 47
    [(233, 1)] ⟨cert280, trivial⟩ (by decide +kernel)

theorem cert534 : Nat.Prime 17136992051 :=
  pock_of _ 75050 2 34
    [(228341, 1)] ⟨cert533, trivial⟩ (by decide +kernel)

theorem cert535 : Nat.Prime 3761 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert536 : Nat.Prime 797333 :=
  pock_of _ 212 2 20
    [(3761, 1)] ⟨cert535, trivial⟩ (by decide +kernel)

theorem cert537 : Nat.Prime 100183 :=
  bls_of _ 354 2 17 70
    [(283, 1)] ⟨cert78, trivial⟩ (by decide +kernel)

theorem cert538 : Nat.Prime 6473 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert539 : Nat.Prime 1051 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert540 : Nat.Prime 137 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert541 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111111111 :=
  bls_of _ 6246029140678199030057351418695748985300066605090418925509893864109643 41 349 26525612101101405917503867571245610
    [(17136992051, 1), (797333, 1), (100183, 1), (6473, 1), (1051, 1), (191, 1), (137, 1), (73, 1), (5, 1), (2, 1)] ⟨cert534, cert536, cert537, cert538, cert539, cert350, cert540, cert316, cert67, cert113, trivial⟩ (by decide +kernel)

theorem cert542 : Nat.Prime 1667 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert543 : Nat.Prime 163367 :=
  pock_of _ 98 2 18
    [(1667, 1)] ⟨cert542, trivial⟩ (by decide +kernel)

theorem cert544 : Nat.Prime 20399310557 :=
  pock_of _ 124868 2 35
    [(163367, 1)] ⟨cert543, trivial⟩ (by decide +kernel)

theorem cert545 : Nat.Prime 407986211141 :=
  pock_of _ 20 2 39
    [(20399310557, 1)] ⟨cert544, trivial⟩ (by decide +kernel)

theorem cert546 : Nat.Prime 446928494994408451 :=
  pock_of _ 1095450 2 59
    [(407986211141, 1)] ⟨cert545, trivial⟩ (by decide +kernel)

theorem cert547 : Nat.Prime 3307 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert548 : Nat.Prime 2096639 :=
  pock_of _ 634 2 21
    [(3307, 1)] ⟨cert547, trivial⟩ (by decide +kernel)

theorem cert549 : Nat.Prime 4193279 :=
  pock_of _ 2 2 22
    [(2096639, 1)] ⟨cert548, trivial⟩ (by decide +kernel)

theorem cert550 : Nat.Prime 50319349 :=
  pock_of _ 12 2 26
    [(4193279, 1)] ⟨cert549, trivial⟩ (by decide +kernel)

theorem cert551 : Nat.Prime 223490409535627879711262994640419805291995437033535184018189417 :=
  bls_of _ 9937698864390861535216457112961196184 2 208 8422211897407999350814935
    [(446928494994408451, 1), (50319349, 1)] ⟨cert546, cert550, trivial⟩ (by decide +kernel)

theorem cert552 : Nat.Prime 29865100299493950827005580393957518147833886882367116624242708411351809916129465999636823 :=
  pock_of _ 133630343966652336400980966 2 294
    [(223490409535627879711262994640419805291995437033535184018189417, 1)] ⟨cert551, trivial⟩ (by decide +kernel)

theorem cert553 : Nat.Prime 46275136989908493970761498934241947499135649853734009753669764129981195727883055102683927403824231 :=
  pock_of _ 1549472010 2 325
    [(29865100299493950827005580393957518147833886882367116624242708411351809916129465999636823, 1)] ⟨cert552, trivial⟩ (by decide +kernel)

theorem cert554 : Nat.Prime 9496676163343000949667616334283000949667616334283000949667616334283000949667616334283000949667616334283 :=
  pock_of _ 205222 2 343
    [(46275136989908493970761498934241947499135649853734009753669764129981195727883055102683927403824231, 1)] ⟨cert553, trivial⟩ (by decide +kernel)

theorem cert555 : Nat.Prime 11111111111111311111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 1170 2 353
    [(9496676163343000949667616334283000949667616334283000949667616334283000949667616334283000949667616334283, 1)] ⟨cert554, trivial⟩ (by decide +kernel)

theorem cert556 : Nat.Prime 291337 :=
  bls_of _ 1464 2 19 70
    [(199, 1)] ⟨cert202, trivial⟩ (by decide +kernel)

theorem cert557 : Nat.Prime 1951 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert558 : Nat.Prime 109205207670487301 :=
  pock_of _ 192127900 2 57
    [(291337, 1), (1951, 1)] ⟨cert556, cert557, trivial⟩ (by decide +kernel)

theorem cert559 : Nat.Prime 1104719880794649536917 :=
  pock_of _ 10116 2 70
    [(109205207670487301, 1)] ⟨cert558, trivial⟩ (by decide +kernel)

theorem cert560 : Nat.Prime 501971 :=
  bls_of _ 4970 2 19 15
    [(101, 1)] ⟨cert52, trivial⟩ (by decide +kernel)

theorem cert561 : Nat.Prime 8306716854583643 :=
  bls_of _ 16548200702 2 53 224715
    [(501971, 1)] ⟨cert560, trivial⟩ (by decide +kernel)

theorem cert562 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111 :=
  bls_of _ 12108097616058420138764358191156869787153787470195613849871243428120810 2 356 3983861748731547143184451397962050482
    [(1104719880794649536917, 1), (8306716854583643, 1)] ⟨cert559, cert561, trivial⟩ (by decide +kernel)

theorem cert563 : Nat.Prime 1530703 :=
  bls_of _ 4986 2 21 73
    [(307, 1)] ⟨cert432, trivial⟩ (by decide +kernel)

theorem cert564 : Nat.Prime 36534990642737 :=
  bls_of _ 23868112 2 46 907566
    [(1530703, 1)] ⟨cert563, trivial⟩ (by decide +kernel)

theorem cert565 : Nat.Prime 2080608676558993487009 :=
  pock_of _ 56948384 2 71
    [(36534990642737, 1)] ⟨cert564, trivial⟩ (by decide +kernel)

theorem cert566 : Nat.Prime 14327 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert567 : Nat.Prime 19456067 :=
  pock_of _ 1358 2 25
    [(14327, 1)] ⟨cert566, trivial⟩ (by decide +kernel)

theorem cert568 : Nat.Prime 5992468637 :=
  pock_of _ 308 2 33
    [(19456067, 1)] ⟨cert567, trivial⟩ (by decide +kernel)

theorem cert569 : Nat.Prime 190578356456158970685428527801254266346507487987360026920016740130766188385325763524009 :=
  bls_of _ 15285420911368615998591061921229998166421654656466623176 2 287 8046069846701206923314991820547
    [(2080608676558993487009, 1), (5992468637, 1)] ⟨cert565, cert568, trivial⟩ (by decide +kernel)

theorem cert570 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111141111111111 :=
  pock_of _ 5830206177513727016790 2 359
    [(190578356456158970685428527801254266346507487987360026920016740130766188385325763524009, 1)] ⟨cert569, trivial⟩ (by decide +kernel)

theorem cert571 : Nat.Prime 1297 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert572 : Nat.Prime 24404353 :=
  bls_of _ 18816 2 25 657
    [(1297, 1)] ⟨cert571, trivial⟩ (by decide +kernel)

theorem cert573 : Nat.Prime 2663 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert574 : Nat.Prime 2306159 :=
  pock_of _ 866 2 22
    [(2663, 1)] ⟨cert573, trivial⟩ (by decide +kernel)

theorem cert575 : Nat.Prime 17539 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert576 : Nat.Prime 5347 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert577 : Nat.Prime 592171730205508317546930077788213003015279636606021634392017139 :=
  bls_of _ 112195674404765797671422280563235765422718 2 209 602104856846853793621
    [(24404353, 1), (2306159, 1), (17539, 1), (5347, 1)] ⟨cert572, cert574, cert575, cert576, trivial⟩ (by decide +kernel)

theorem cert578 : Nat.Prime 1194649617203513301852446926650252065135037200007534469308992944287157 :=
  pock_of _ 2017404 2 230
    [(592171730205508317546930077788213003015279636606021634392017139, 1)] ⟨cert577, trivial⟩ (by decide +kernel)

theorem cert579 : Nat.Prime 47619727900922394129439991999885712700657628442315842607275346790668438125306551998366643333 :=
  pock_of _ 39860832176377104684276 2 305
    [(1194649617203513301852446926650252065135037200007534469308992944287157, 1)] ⟨cert578, trivial⟩ (by decide +kernel)

theorem cert580 : Nat.Prime 11111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 233329999999766670 2 363
    [(47619727900922394129439991999885712700657628442315842607275346790668438125306551998366643333, 1)] ⟨cert579, trivial⟩ (by decide +kernel)

theorem cert581 : Nat.Prime 491 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert582 : Nat.Prime 5112293 :=
  bls_of _ 10412 2 23 100
    [(491, 1)] ⟨cert581, trivial⟩ (by decide +kernel)

theorem cert583 : Nat.Prime 641234910991 :=
  pock_of _ 125430 2 40
    [(5112293, 1)] ⟨cert582, trivial⟩ (by decide +kernel)

theorem cert584 : Nat.Prime 1381 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert585 : Nat.Prime 44310767 :=
  bls_of _ 32086 2 26 322
    [(1381, 1)] ⟨cert584, trivial⟩ (by decide +kernel)

theorem cert586 : Nat.Prime 859 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert587 : Nat.Prime 118543 :=
  pock_of _ 138 2 17
    [(859, 1)] ⟨cert586, trivial⟩ (by decide +kernel)

theorem cert588 : Nat.Prime 492409076773804596131384146814118389146571147978054307843836026692232397 :=
  bls_of _ 146192034373069922501119000701134346718265295476 2 239 395792933179471683786147
    [(641234910991, 1), (44310767, 1), (118543, 1)] ⟨cert583, cert585, cert587, trivial⟩ (by decide +kernel)

theorem cert589 : Nat.Prime 1338397415215807320560869994089582628803729174473230291978016950711089188989821 :=
  pock_of _ 2718060 2 260
    [(492409076773804596131384146814118389146571147978054307843836026692232397, 1)] ⟨cert588, trivial⟩ (by decide +kernel)

theorem cert590 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111111111111111 :=
  pock_of _ 83018025773155885399519463294910 2 366
    [(1338397415215807320560869994089582628803729174473230291978016950711089188989821, 1)] ⟨cert589, trivial⟩ (by decide +kernel)

theorem cert591 : Nat.Prime 251861 :=
  bls_of _ 980 2 18 208
    [(257, 1)] ⟨cert6, trivial⟩ (by decide +kernel)

theorem cert592 : Nat.Prime 13993255110397 :=
  bls_of _ 55559436 2 44 150015
    [(251861, 1)] ⟨cert591, trivial⟩ (by decide +kernel)

theorem cert593 : Nat.Prime 173 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert594 : Nat.Prime 103 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert595 : Nat.Prime 150427999 :=
  pock_of _ 8442 2 28
    [(173, 1), (103, 1)] ⟨cert593, cert594, trivial⟩ (by decide +kernel)

theorem cert596 : Nat.Prime 2771729 :=
  bls_of _ 1712 2 22 92
    [(1619, 1)] ⟨cert333, trivial⟩ (by decide +kernel)

theorem cert597 : Nat.Prime 461 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert598 : Nat.Prime 8252747821095388731954473547662053112474519873288417584623418147794780961155054432080179 :=
  bls_of _ 3068311537251628203835304093987652272678856323494294204254 2 293 1327743149900100096674612237759
    [(13993255110397, 1), (150427999, 1), (2771729, 1), (461, 1)] ⟨cert592, cert595, cert596, cert597, trivial⟩ (by decide +kernel)

theorem cert599 : Nat.Prime 1111111115111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 134635292292698837005090 2 369
    [(8252747821095388731954473547662053112474519873288417584623418147794780961155054432080179, 1)] ⟨cert598, trivial⟩ (by decide +kernel)

theorem cert600 : Nat.Prime 49417 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert601 : Nat.Prime 3217936207 :=
  bls_of _ 65118 2 32 15700
    [(49417, 1)] ⟨cert600, trivial⟩ (by decide +kernel)

theorem cert602 : Nat.Prime 32179362071 :=
  pock_of _ 10 2 35
    [(3217936207, 1)] ⟨cert601, trivial⟩ (by decide +kernel)

theorem cert603 : Nat.Prime 2188196620829 :=
  pock_of _ 68 2 41
    [(32179362071, 1)] ⟨cert602, trivial⟩ (by decide +kernel)

theorem cert604 : Nat.Prime 13855372161135278573 :=
  pock_of _ 6331868 2 64
    [(2188196620829, 1)] ⟨cert603, trivial⟩ (by decide +kernel)

theorem cert605 : Nat.Prime 3067 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert606 : Nat.Prime 269897 :=
  pock_of _ 88 2 19
    [(3067, 1)] ⟨cert605, trivial⟩ (by decide +kernel)

theorem cert607 : Nat.Prime 3512439559 :=
  pock_of _ 13014 2 32
    [(269897, 1)] ⟨cert606, trivial⟩ (by decide +kernel)

theorem cert608 : Nat.Prime 367049 :=
  bls_of _ 3784 2 19 0
    [(97, 1)] ⟨cert98, trivial⟩ (by decide +kernel)

theorem cert609 : Nat.Prime 145690378043350716352518730144141176634253720365620208555988552540991623650410284009596613 :=
  bls_of _ 8156047936579703621128988345625185605784437160680231084 2 297 13713545569414710121158153363722563
    [(13855372161135278573, 1), (3512439559, 1), (367049, 1)] ⟨cert604, cert607, cert608, trivial⟩ (by decide +kernel)

theorem cert610 : Nat.Prime 11111111111111111111111111119111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 76265236320582258931470 2 373
    [(145690378043350716352518730144141176634253720365620208555988552540991623650410284009596613, 1)] ⟨cert609, trivial⟩ (by decide +kernel)

theorem cert611 : Nat.Prime 1373 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert612 : Nat.Prime 7430677 :=
  bls_of _ 5412 2 23 1292
    [(1373, 1)] ⟨cert611, trivial⟩ (by decide +kernel)

theorem cert613 : Nat.Prime 44584063 :=
  pock_of _ 6 2 26
    [(7430677, 1)] ⟨cert612, trivial⟩ (by decide +kernel)

theorem cert614 : Nat.Prime 300809388758386398948998396047 :=
  bls_of _ 41648247239276321641 5 98 5364241288
    [(44584063, 1), (3, 4), (2, 1)] ⟨cert613, cert68, cert113, trivial⟩ (by decide +kernel)

theorem cert615 : Nat.Prime 130267014060094464614268085686111129659 :=
  pock_of _ 433055014 2 127
    [(300809388758386398948998396047, 1)] ⟨cert614, trivial⟩ (by decide +kernel)

theorem cert616 : Nat.Prime 644040117513107033052941415632133425034097 :=
  pock_of _ 4944 2 139
    [(130267014060094464614268085686111129659, 1)] ⟨cert615, trivial⟩ (by decide +kernel)

theorem cert617 : Nat.Prime 7858755254144847024118759591262030008283010475414802220043651 :=
  pock_of _ 12202275976985100450 2 203
    [(644040117513107033052941415632133425034097, 1)] ⟨cert616, trivial⟩ (by decide +kernel)

theorem cert618 : Nat.Prime 6486197039400797138906087586717610397206127256137826903939718171006894643552767151628007 :=
  pock_of _ 825346614017513992680851106 2 292
    [(7858755254144847024118759591262030008283010475414802220043651, 1)] ⟨cert617, trivial⟩ (by decide +kernel)

theorem cert619 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111112111111111111111111111111111111111111111111 :=
  pock_of _ 17130394040785367851238730 2 376
    [(6486197039400797138906087586717610397206127256137826903939718171006894643552767151628007, 1)] ⟨cert618, trivial⟩ (by decide +kernel)

theorem cert620 : Nat.Prime 37 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert621 : Nat.Prime 29912651 :=
  bls_of _ 21850 2 25 1314
    [(37, 2)] ⟨cert620, trivial⟩ (by decide +kernel)

theorem cert622 : Nat.Prime 491407207311787969 :=
  bls_of _ 16428072768 2 59 6027368
    [(29912651, 1)] ⟨cert621, trivial⟩ (by decide +kernel)

theorem cert623 : Nat.Prime 6653 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert624 : Nat.Prime 212897 :=
  pock_of _ 32 2 18
    [(6653, 1)] ⟨cert623, trivial⟩ (by decide +kernel)

theorem cert625 : Nat.Prime 1038511567 :=
  pock_of _ 4878 2 30
    [(212897, 1)] ⟨cert624, trivial⟩ (by decide +kernel)

theorem cert626 : Nat.Prime 2107154508604939 :=
  pock_of _ 2029014 2 51
    [(1038511567, 1)] ⟨cert625, trivial⟩ (by decide +kernel)

theorem cert627 : Nat.Prime 15873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015973015873 :=
  bls_of _ 211403251698813863818997497214965692585727340701534649548321160991705393291 5 373 46274695934539795430806221579761761866
    [(491407207311787969, 1), (2107154508604939, 1), (103, 1), (2, 6), (11, 1)] ⟨cert622, cert626, cert594, cert113, cert7, trivial⟩ (by decide +kernel)

theorem cert628 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111118111111111 :=
  pock_of _ 70 2 379
    [(15873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015973015873, 1)] ⟨cert627, trivial⟩ (by decide +kernel)

theorem cert629 : Nat.Prime 27701 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert630 : Nat.Prime 1122027287539 :=
  bls_of _ 40504938 2 41 6075
    [(27701, 1)] ⟨cert629, trivial⟩ (by decide +kernel)

theorem cert631 : Nat.Prime 37963884173800737684547 :=
  pock_of _ 33835081014 2 76
    [(1122027287539, 1)] ⟨cert630, trivial⟩ (by decide +kernel)

theorem cert632 : Nat.Prime 3041 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert633 : Nat.Prime 537618391 :=
  bls_of _ 176790 2 30 411
    [(3041, 1)] ⟨cert632, trivial⟩ (by decide +kernel)

theorem cert634 : Nat.Prime 6451420693 :=
  pock_of _ 12 2 33
    [(537618391, 1)] ⟨cert633, trivial⟩ (by decide +kernel)

theorem cert635 : Nat.Prime 15401 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert636 : Nat.Prime 5791 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert637 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111111 :=
  bls_of _ 508661657581296838891671544038821952437737053774578280257771748633270815510 2 383 5780549219489654873587365960976227037438
    [(37963884173800737684547, 1), (6451420693, 1), (15401, 1), (5791, 1)] ⟨cert631, cert634, cert635, cert636, trivial⟩ (by decide +kernel)

theorem cert638 : Nat.Prime 2011 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert639 : Nat.Prime 937127 :=
  pock_of _ 466 2 20
    [(2011, 1)] ⟨cert638, trivial⟩ (by decide +kernel)

theorem cert640 : Nat.Prime 34051446673 :=
  pock_of _ 36336 2 35
    [(937127, 1)] ⟨cert639, trivial⟩ (by decide +kernel)

theorem cert641 : Nat.Prime 127 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert642 : Nat.Prime 57300877 :=
  pock_of _ 2988 2 26
    [(151, 1), (127, 1)] ⟨cert302, cert641, trivial⟩ (by decide +kernel)

theorem cert643 : Nat.Prime 4354866653 :=
  pock_of _ 76 2 33
    [(57300877, 1)] ⟨cert642, trivial⟩ (by decide +kernel)

theorem cert644 : Nat.Prime 1601 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert645 : Nat.Prime 2862589 :=
  bls_of _ 1788 2 22 186
    [(1601, 1)] ⟨cert644, trivial⟩ (by decide +kernel)

theorem cert646 : Nat.Prime 1316790941 :=
  pock_of _ 460 2 31
    [(2862589, 1)] ⟨cert645, trivial⟩ (by decide +kernel)

theorem cert647 : Nat.Prime 5309 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert648 : Nat.Prime 132045449 :=
  bls_of _ 24872 2 27 3635
    [(5309, 1)] ⟨cert647, trivial⟩ (by decide +kernel)

theorem cert649 : Nat.Prime 29951595974590570325761160871169567612737984209192927192681471694033615114080954381242607368412598983 :=
  bls_of _ 1161633885230690899595941941961055210924254055641750328263972742 2 334 7947766949995373388372352667837606922
    [(34051446673, 1), (4354866653, 1), (1316790941, 1), (132045449, 1)] ⟨cert640, cert643, cert646, cert648, trivial⟩ (by decide +kernel)

theorem cert650 : Nat.Prime 4704077857385296613082744881782407610986176847959004373173781218378143455357098371300438942853409145874049 :=
  pock_of _ 157056 2 352
    [(29951595974590570325761160871169567612737984209192927192681471694033615114080954381242607368412598983, 1)] ⟨cert649, trivial⟩ (by decide +kernel)

theorem cert651 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111911111111111111111111111111111111 :=
  pock_of _ 23620168390 2 386
    [(4704077857385296613082744881782407610986176847959004373173781218378143455357098371300438942853409145874049, 1)] ⟨cert650, trivial⟩ (by decide +kernel)

theorem cert652 : Nat.Prime 6229 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert653 : Nat.Prime 68344589 :=
  bls_of _ 10972 2 27 4742
    [(6229, 1)] ⟨cert652, trivial⟩ (by decide +kernel)

theorem cert654 : Nat.Prime 1366891781 :=
  pock_of _ 20 2 31
    [(68344589, 1)] ⟨cert653, trivial⟩ (by decide +kernel)

theorem cert655 : Nat.Prime 20243667276611 :=
  pock_of _ 14810 2 45
    [(1366891781, 1)] ⟨cert654, trivial⟩ (by decide +kernel)

theorem cert656 : Nat.Prime 200379511297460790181 :=
  pock_of _ 9898380 2 68
    [(20243667276611, 1)] ⟨cert655, trivial⟩ (by decide +kernel)

theorem cert657 : Nat.Prime 21841 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert658 : Nat.Prime 1672902396509 :=
  bls_of _ 76594588 2 41 20041
    [(21841, 1)] ⟨cert657, trivial⟩ (by decide +kernel)

theorem cert659 : Nat.Prime 16247837011367737277 :=
  pock_of _ 9712364 2 64
    [(1672902396509, 1)] ⟨cert658, trivial⟩ (by decide +kernel)

theorem cert660 : Nat.Prime 1114111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 342199711128215206637590718160061786708930221954140862203640176018519183181030 2 389 2099223620749305457504589745131019339670
    [(200379511297460790181, 1), (16247837011367737277, 1)] ⟨cert656, cert659, trivial⟩ (by decide +kernel)

theorem cert661 : Nat.Prime 631 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert662 : Nat.Prime 29423271996721 :=
  bls_of _ 461679120 2 45 11754
    [(631, 1), (101, 1)] ⟨cert661, cert52, trivial⟩ (by decide +kernel)

theorem cert663 : Nat.Prime 1540602521748311561 :=
  pock_of _ 52360 2 61
    [(29423271996721, 1)] ⟨cert662, trivial⟩ (by decide +kernel)

theorem cert664 : Nat.Prime 688257283284215983424500438553016306009763773001 :=
  bls_of _ 446745525577334260255932693000 2 159 755355267865435422
    [(1540602521748311561, 1)] ⟨cert663, trivial⟩ (by decide +kernel)

theorem cert665 : Nat.Prime 5383757579382304506656199112372586717432147004672652567329215877807108323503 :=
  pock_of _ 7822303824657211411573277502 2 252
    [(688257283284215983424500438553016306009763773001, 1)] ⟨cert664, trivial⟩ (by decide +kernel)

theorem cert666 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111611111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 2063820843951507182366290134161349621305370 2 393
    [(5383757579382304506656199112372586717432147004672652567329215877807108323503, 1)] ⟨cert665, trivial⟩ (by decide +kernel)

theorem cert667 : Nat.Prime 49117 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert668 : Nat.Prime 45678811 :=
  pock_of _ 930 2 26
    [(49117, 1)] ⟨cert667, trivial⟩ (by decide +kernel)

theorem cert669 : Nat.Prime 274072867 :=
  pock_of _ 6 2 29
    [(45678811, 1)] ⟨cert668, trivial⟩ (by decide +kernel)

theorem cert670 : Nat.Prime 162037309998332473 :=
  bls_of _ 591219816 2 58 43074081
    [(274072867, 1)] ⟨cert669, trivial⟩ (by decide +kernel)

theorem cert671 : Nat.Prime 2447 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert672 : Nat.Prime 2083 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert673 : Nat.Prime 713522780587 :=
  pock_of _ 139986 2 40
    [(2447, 1), (2083, 1)] ⟨cert671, cert672, trivial⟩ (by decide +kernel)

theorem cert674 : Nat.Prime 7537654654121069 :=
  pock_of _ 10564 2 53
    [(713522780587, 1)] ⟨cert673, trivial⟩ (by decide +kernel)

theorem cert675 : Nat.Prime 187591454069079876950451707978556344281334513054670984377671297866851411410426835004974989 :=
  bls_of _ 153589592823733868420257023257896688722800967252273412124 2 297 1016063011386920781888805973770736
    [(162037309998332473, 1), (7537654654121069, 1)] ⟨cert670, cert674, trivial⟩ (by decide +kernel)

theorem cert676 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111 :=
  pock_of _ 592303693483791883440237648990 2 396
    [(187591454069079876950451707978556344281334513054670984377671297866851411410426835004974989, 1)] ⟨cert675, trivial⟩ (by decide +kernel)

theorem cert677 : Nat.Prime 10253 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert678 : Nat.Prime 1066313 :=
  pock_of _ 104 2 21
    [(10253, 1)] ⟨cert677, trivial⟩ (by decide +kernel)

theorem cert679 : Nat.Prime 94558946023730543 :=
  bls_of _ 88678414334 2 57 626314
    [(1066313, 1)] ⟨cert678, trivial⟩ (by decide +kernel)

theorem cert680 : Nat.Prime 189117892047461087 :=
  pock_of _ 2 2 58
    [(94558946023730543, 1)] ⟨cert679, trivial⟩ (by decide +kernel)

theorem cert681 : Nat.Prime 219953 :=
  bls_of _ 944 2 18 11
    [(233, 1)] ⟨cert280, trivial⟩ (by decide +kernel)

theorem cert682 : Nat.Prime 262623883 :=
  pock_of _ 1194 2 28
    [(219953, 1)] ⟨cert681, trivial⟩ (by decide +kernel)

theorem cert683 : Nat.Prime 584600763559 :=
  pock_of _ 2226 2 40
    [(262623883, 1)] ⟨cert682, trivial⟩ (by decide +kernel)

theorem cert684 : Nat.Prime 16368821379653 :=
  pock_of _ 28 2 44
    [(584600763559, 1)] ⟨cert683, trivial⟩ (by decide +kernel)

theorem cert685 : Nat.Prime 14381987874144331284082081790359704319047095236259597181701062544669784682435158600920531491841 :=
  bls_of _ 4537001611541288532447224853721057518859847857905122690421685 3 313 2521851243906526014467284696634292
    [(189117892047461087, 1), (16368821379653, 1), (2, 10)] ⟨cert680, cert684, cert113, trivial⟩ (by decide +kernel)

theorem cert686 : Nat.Prime 1111111111111111111111111111111811111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 77257130296198196494944710 2 399
    [(14381987874144331284082081790359704319047095236259597181701062544669784682435158600920531491841, 1)] ⟨cert685, trivial⟩ (by decide +kernel)

theorem cert687 : Nat.Prime 131011 :=
  pock_of _ 330 2 17
    [(397, 1)] ⟨cert197, trivial⟩ (by decide +kernel)

theorem cert688 : Nat.Prime 6090291709483221568467253 :=
  bls_of _ 4394259658794708 2 83 1017765447
    [(131011, 1), (149, 1), (71, 1)] ⟨cert687, cert37, cert271, trivial⟩ (by decide +kernel)

theorem cert689 : Nat.Prime 16231 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert690 : Nat.Prime 438042229 :=
  bls_of _ 26988 2 29 10756
    [(16231, 1)] ⟨cert689, trivial⟩ (by decide +kernel)

theorem cert691 : Nat.Prime 5169774386659 :=
  pock_of _ 11802 2 43
    [(438042229, 1)] ⟨cert690, trivial⟩ (by decide +kernel)

theorem cert692 : Nat.Prime 20679097546637 :=
  pock_of _ 4 2 45
    [(5169774386659, 1)] ⟨cert691, trivial⟩ (by decide +kernel)

theorem cert693 : Nat.Prime 95176739299020083076851715602908191685033455726754403943375972685637157946307803448159 :=
  bls_of _ 755720399440273478537013885668552139158905055678 2 286 64018583872210761686029204028573001773
    [(6090291709483221568467253, 1), (20679097546637, 1)] ⟨cert688, cert692, trivial⟩ (by decide +kernel)

theorem cert694 : Nat.Prime 11111111111111114111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 116741876144789417588142476513655290 2 403
    [(95176739299020083076851715602908191685033455726754403943375972685637157946307803448159, 1)] ⟨cert693, trivial⟩ (by decide +kernel)

theorem cert695 : Nat.Prime 46549 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert696 : Nat.Prime 9961487 :=
  pock_of _ 214 2 24
    [(46549, 1)] ⟨cert695, trivial⟩ (by decide +kernel)

theorem cert697 : Nat.Prime 4884992742606875566348673 :=
  bls_of _ 3831155509374877 3 83 123468444
    [(9961487, 1), (2, 7)] ⟨cert696, cert113, trivial⟩ (by decide +kernel)

theorem cert698 : Nat.Prime 7237 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert699 : Nat.Prime 60993437 :=
  bls_of _ 8428 2 26 1190
    [(7237, 1)] ⟨cert698, trivial⟩ (by decide +kernel)

theorem cert700 : Nat.Prime 1097881867 :=
  pock_of _ 18 2 31
    [(60993437, 1)] ⟨cert699, trivial⟩ (by decide +kernel)

theorem cert701 : Nat.Prime 34319 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert702 : Nat.Prime 68639 :=
  pock_of _ 2 2 17
    [(34319, 1)] ⟨cert701, trivial⟩ (by decide +kernel)

theorem cert703 : Nat.Prime 1235503 :=
  pock_of _ 18 2 21
    [(68639, 1)] ⟨cert702, trivial⟩ (by decide +kernel)

theorem cert704 : Nat.Prime 2161 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert705 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111151111111 :=
  bls_of _ 7759600893478630524144256697501342406383619451023321967855211011192964656821870 2 406 4811008019534714890479588880644615859175651
    [(4884992742606875566348673, 1), (1097881867, 1), (1235503, 1), (2161, 1)] ⟨cert697, cert700, cert703, cert704, trivial⟩ (by decide +kernel)

theorem cert706 : Nat.Prime 967 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert707 : Nat.Prime 223 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert708 : Nat.Prime 5455168727966035186687 :=
  bls_of _ 115513498112234 2 73 32176717
    [(967, 1), (223, 1), (73, 1), (3, 1)] ⟨cert706, cert707, cert316, cert68, trivial⟩ (by decide +kernel)

theorem cert709 : Nat.Prime 18340037235997779792093479773 :=
  pock_of _ 3361956 2 94
    [(5455168727966035186687, 1)] ⟨cert708, trivial⟩ (by decide +kernel)

theorem cert710 : Nat.Prime 2617 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert711 : Nat.Prime 145416223 :=
  bls_of _ 55566 2 28 608
    [(2617, 1)] ⟨cert710, trivial⟩ (by decide +kernel)

theorem cert712 : Nat.Prime 5725236827132741521 :=
  bls_of _ 39371376240 2 63 108996029
    [(145416223, 1)] ⟨cert711, trivial⟩ (by decide +kernel)

theorem cert713 : Nat.Prime 34415855818890893532421908978851291069484972344788469093923367716928407781904983829502957797773 :=
  bls_of _ 327766757165060461210101278100830324059734279484 2 315 12763587381499671028602352905276066408982015284
    [(18340037235997779792093479773, 1), (5725236827132741521, 1)] ⟨cert709, cert712, trivial⟩ (by decide +kernel)

theorem cert714 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181 :=
  pock_of _ 32284860703688247230762297660 2 409
    [(34415855818890893532421908978851291069484972344788469093923367716928407781904983829502957797773, 1)] ⟨cert713, trivial⟩ (by decide +kernel)

theorem cert715 : Nat.Prime 16811 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert716 : Nat.Prime 336221 :=
  pock_of _ 20 2 19
    [(16811, 1)] ⟨cert715, trivial⟩ (by decide +kernel)

theorem cert717 : Nat.Prime 1442388091 :=
  pock_of _ 4290 2 31
    [(336221, 1)] ⟨cert716, trivial⟩ (by decide +kernel)

theorem cert718 : Nat.Prime 31732538003 :=
  pock_of _ 22 2 35
    [(1442388091, 1)] ⟨cert717, trivial⟩ (by decide +kernel)

theorem cert719 : Nat.Prime 16943 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert720 : Nat.Prime 203317 :=
  pock_of _ 12 2 18
    [(16943, 1)] ⟨cert719, trivial⟩ (by decide +kernel)

theorem cert721 : Nat.Prime 3881 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert722 : Nat.Prime 419 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert723 : Nat.Prime 7721266028244918105852714970696425336707610358370107583265820521021061354847515428721 :=
  bls_of _ 79723417621682911471636984822336439558363850668410919355 31 282 84193304637848049837433973850
    [(31732538003, 1), (203317, 1), (3881, 1), (419, 1), (127, 1), (59, 1), (2, 4), (11, 1), (7, 1)] ⟨cert718, cert720, cert721, cert722, cert641, cert253, cert113, cert7, cert66, trivial⟩ (by decide +kernel)

theorem cert724 : Nat.Prime 142951138032580067303660442807230085459892974246725558347631800126093166071805689115808847186789 :=
  pock_of _ 18513950628 2 317
    [(7721266028244918105852714970696425336707610358370107583265820521021061354847515428721, 1)] ⟨cert723, trivial⟩ (by decide +kernel)

theorem cert725 : Nat.Prime 11111111111111111111111171111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 77726636276087372385584710990 2 413
    [(142951138032580067303660442807230085459892974246725558347631800126093166071805689115808847186789, 1)] ⟨cert724, trivial⟩ (by decide +kernel)

theorem cert726 : Nat.Prime 1693 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert727 : Nat.Prime 162529 :=
  pock_of _ 96 2 18
    [(1693, 1)] ⟨cert726, trivial⟩ (by decide +kernel)

theorem cert728 : Nat.Prime 35862691844191 :=
  bls_of _ 220654110 2 46 102256
    [(162529, 1)] ⟨cert727, trivial⟩ (by decide +kernel)

theorem cert729 : Nat.Prime 49367 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert730 : Nat.Prime 2468351 :=
  pock_of _ 50 2 22
    [(49367, 1)] ⟨cert729, trivial⟩ (by decide +kernel)

theorem cert731 : Nat.Prime 9942517829 :=
  pock_of _ 4028 2 34
    [(2468351, 1)] ⟨cert730, trivial⟩ (by decide +kernel)

theorem cert732 : Nat.Prime 571 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert733 : Nat.Prime 68521 :=
  pock_of _ 120 2 17
    [(571, 1)] ⟨cert732, trivial⟩ (by decide +kernel)

theorem cert734 : Nat.Prime 5197454893 :=
  bls_of _ 75852 2 33 7330
    [(68521, 1)] ⟨cert733, trivial⟩ (by decide +kernel)

theorem cert735 : Nat.Prime 889879 :=
  bls_of _ 6402 2 20 0
    [(139, 1)] ⟨cert463, trivial⟩ (by decide +kernel)

theorem cert736 : Nat.Prime 4809135888048198266754035339608851321760423918892996972518497724749337370521823133033619964756808921358387 :=
  bls_of _ 2916124749611108338132172557638195506655432720081697656120148035042 2 352 606043466123262022274818075257712889521
    [(35862691844191, 1), (9942517829, 1), (5197454893, 1), (889879, 1)] ⟨cert728, cert731, cert734, cert735, trivial⟩ (by decide +kernel)

theorem cert737 : Nat.Prime 119111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 24767674252484618530 2 416
    [(4809135888048198266754035339608851321760423918892996972518497724749337370521823133033619964756808921358387, 1)] ⟨cert736, trivial⟩ (by decide +kernel)

theorem cert738 : Nat.Prime 31567 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert739 : Nat.Prime 11364121 :=
  pock_of _ 360 2 24
    [(31567, 1)] ⟨cert738, trivial⟩ (by decide +kernel)

theorem cert740 : Nat.Prime 839767 :=
  pock_of _ 102 2 20
    [(8233, 1)] ⟨cert194, trivial⟩ (by decide +kernel)

theorem cert741 : Nat.Prime 5996671679361029740979 :=
  pock_of _ 628370254 2 73
    [(11364121, 1), (839767, 1)] ⟨cert739, cert740, trivial⟩ (by decide +kernel)

theorem cert742 : Nat.Prime 927391571718446578523630377951 :=
  pock_of _ 154651050 2 100
    [(5996671679361029740979, 1)] ⟨cert741, trivial⟩ (by decide +kernel)

theorem cert743 : Nat.Prime 47 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert744 : Nat.Prime 1863269 :=
  bls_of _ 2332 2 21 733
    [(47, 1), (17, 1)] ⟨cert743, cert422, trivial⟩ (by decide +kernel)

theorem cert745 : Nat.Prime 5998908388679494933 :=
  bls_of _ 3219561098628 2 63 1824105
    [(1863269, 1)] ⟨cert744, trivial⟩ (by decide +kernel)

theorem cert746 : Nat.Prime 1387476603204412986372791941 :=
  pock_of _ 231288180 2 91
    [(5998908388679494933, 1)] ⟨cert745, trivial⟩ (by decide +kernel)

theorem cert747 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111811111111111111111111111111111111111111111111 :=
  bls_of _ 863512597049441552072553449799126011360092666542401871012743320444210 2 419 983185240013769433851752091537126700196035028901773112433
    [(927391571718446578523630377951, 1), (1387476603204412986372791941, 1)] ⟨cert742, cert746, trivial⟩ (by decide +kernel)

theorem cert748 : Nat.Prime 20947 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert749 : Nat.Prime 2371577447 :=
  bls_of _ 113218 2 32 8482
    [(20947, 1)] ⟨cert748, trivial⟩ (by decide +kernel)

theorem cert750 : Nat.Prime 37019 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert751 : Nat.Prime 121496359 :=
  pock_of _ 3282 2 27
    [(37019, 1)] ⟨cert750, trivial⟩ (by decide +kernel)

theorem cert752 : Nat.Prime 26002967 :=
  bls_of _ 33814 2 25 746
    [(769, 1)] ⟨cert27, trivial⟩ (by decide +kernel)

theorem cert753 : Nat.Prime 909091 :=
  pock_of _ 910 2 20
    [(37, 1), (3, 3)] ⟨cert620, cert68, trivial⟩ (by decide +kernel)

theorem cert754 : Nat.Prime 30169 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert755 : Nat.Prime 4649 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert756 : Nat.Prime 2311 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert757 : Nat.Prime 11111111111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 21057574455434666157867227211882367475381367123111373341325594466293880859236768190 2 423 129352406935635204911505812354620252757605776
    [(2371577447, 1), (121496359, 1), (26002967, 1), (909091, 1), (30169, 1), (4649, 1), (2311, 1), (239, 1)] ⟨cert749, cert751, cert752, cert753, cert754, cert755, cert756, cert341, trivial⟩ (by decide +kernel)

theorem cert758 : Nat.Prime 555967 :=
  bls_of _ 1206 2 20 283
    [(461, 1)] ⟨cert597, trivial⟩ (by decide +kernel)

theorem cert759 : Nat.Prime 8199144911145985007 :=
  bls_of _ 64967131334 2 63 98013707
    [(555967, 1), (227, 1)] ⟨cert758, cert295, trivial⟩ (by decide +kernel)

theorem cert760 : Nat.Prime 201741928333525636133636681 :=
  pock_of _ 24605240 2 88
    [(8199144911145985007, 1)] ⟨cert759, trivial⟩ (by decide +kernel)

theorem cert761 : Nat.Prime 90429221175946608206813191588463119 :=
  pock_of _ 448242078 2 117
    [(201741928333525636133636681, 1)] ⟨cert760, trivial⟩ (by decide +kernel)

theorem cert762 : Nat.Prime 314512831249942303343296280344674727883 :=
  pock_of _ 3478 2 128
    [(90429221175946608206813191588463119, 1)] ⟨cert761, trivial⟩ (by decide +kernel)

theorem cert763 : Nat.Prime 20070924443004706659624555944529641109775794560268766630405884045329400007 :=
  pock_of _ 63815916073244113866742176978939282 2 244
    [(314512831249942303343296280344674727883, 1)] ⟨cert762, trivial⟩ (by decide +kernel)

theorem cert764 : Nat.Prime 111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 5535923939459426492317678480805931247622930625064158730 2 426
    [(20070924443004706659624555944529641109775794560268766630405884045329400007, 1)] ⟨cert763, trivial⟩ (by decide +kernel)

theorem cert765 : Nat.Prime 15973 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert766 : Nat.Prime 1804501757 :=
  bls_of _ 112972 2 31 1160
    [(15973, 1)] ⟨cert765, trivial⟩ (by decide +kernel)

theorem cert767 : Nat.Prime 8963 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert768 : Nat.Prime 179261 :=
  pock_of _ 20 2 18
    [(8963, 1)] ⟨cert767, trivial⟩ (by decide +kernel)

theorem cert769 : Nat.Prime 16903 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert770 : Nat.Prime 378168894727230374331323757913470785314406898543244889457961164037 :=
  bls_of _ 26079866802703387147828993058136068269500953 5 218 5293899988363527587740
    [(1804501757, 1), (179261, 1), (16903, 1), (17, 1), (13, 1), (2, 2), (3, 1)] ⟨cert766, cert768, cert769, cert422, cert39, cert113, cert68, trivial⟩ (by decide +kernel)

theorem cert771 : Nat.Prime 12223211671528517350982359682865408316795466331307353917739490335762996017834588866957 :=
  pock_of _ 32322096930645244188 2 283
    [(378168894727230374331323757913470785314406898543244889457961164037, 1)] ⟨cert770, trivial⟩ (by decide +kernel)

theorem cert772 : Nat.Prime 78766376011329765809730325796384691193429985038944588645913275723656746338926090658670909 :=
  pock_of _ 6444 2 296
    [(12223211671528517350982359682865408316795466331307353917739490335762996017834588866957, 1)] ⟨cert771, trivial⟩ (by decide +kernel)

theorem cert773 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111141111111111111111111111 :=
  pock_of _ 14106414023050758915388594326397887977790 2 429
    [(78766376011329765809730325796384691193429985038944588645913275723656746338926090658670909, 1)] ⟨cert772, trivial⟩ (by decide +kernel)

theorem cert774 : Nat.Prime 21799 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert775 : Nat.Prime 392383 :=
  pock_of _ 18 2 19
    [(21799, 1)] ⟨cert774, trivial⟩ (by decide +kernel)

theorem cert776 : Nat.Prime 675683527 :=
  pock_of _ 1722 2 30
    [(392383, 1)] ⟨cert775, trivial⟩ (by decide +kernel)

theorem cert777 : Nat.Prime 2702734109 :=
  pock_of _ 4 2 32
    [(675683527, 1)] ⟨cert776, trivial⟩ (by decide +kernel)

theorem cert778 : Nat.Prime 799850813341316459 :=
  pock_of _ 295941362 2 60
    [(2702734109, 1)] ⟨cert777, trivial⟩ (by decide +kernel)

theorem cert779 : Nat.Prime 3253793108672475355213 :=
  pock_of _ 4068 2 72
    [(799850813341316459, 1)] ⟨cert778, trivial⟩ (by decide +kernel)

theorem cert780 : Nat.Prime 1427 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert781 : Nat.Prime 1407023 :=
  pock_of _ 986 2 21
    [(1427, 1)] ⟨cert780, trivial⟩ (by decide +kernel)

theorem cert782 : Nat.Prime 43561432081 :=
  pock_of _ 30960 2 36
    [(1407023, 1)] ⟨cert781, trivial⟩ (by decide +kernel)

theorem cert783 : Nat.Prime 435614320811 :=
  pock_of _ 10 2 39
    [(43561432081, 1)] ⟨cert782, trivial⟩ (by decide +kernel)

theorem cert784 : Nat.Prime 40343 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert785 : Nat.Prime 3388813 :=
  pock_of _ 84 2 22
    [(40343, 1)] ⟨cert784, trivial⟩ (by decide +kernel)

theorem cert786 : Nat.Prime 7462166227 :=
  pock_of _ 2202 2 33
    [(3388813, 1)] ⟨cert785, trivial⟩ (by decide +kernel)

theorem cert787 : Nat.Prime 36250428122087425367754521351866480712120520232359009188943397570143228087791620330010049959941283158071757222211763973709 :=
  bls_of _ 3427331694241688307074038810556685826705940874104889898653459143322454811303228 2 404 9588910288381458256242719300974094206282941
    [(3253793108672475355213, 1), (435614320811, 1), (7462166227, 1)] ⟨cert779, cert783, cert786, trivial⟩ (by decide +kernel)

theorem cert788 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111113111111111111111111111111111111 :=
  pock_of _ 306509790 2 433
    [(36250428122087425367754521351866480712120520232359009188943397570143228087791620330010049959941283158071757222211763973709, 1)] ⟨cert787, trivial⟩ (by decide +kernel)

theorem cert789 : Nat.Prime 61933 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert790 : Nat.Prime 7431961 :=
  pock_of _ 120 2 23
    [(61933, 1)] ⟨cert789, trivial⟩ (by decide +kernel)

theorem cert791 : Nat.Prime 45246328827330472069 :=
  bls_of _ 6088074039588 2 66 4819373
    [(7431961, 1)] ⟨cert790, trivial⟩ (by decide +kernel)

theorem cert792 : Nat.Prime 1913 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert793 : Nat.Prime 171619057 :=
  bls_of _ 89712 2 28 1713
    [(1913, 1)] ⟨cert792, trivial⟩ (by decide +kernel)

theorem cert794 : Nat.Prime 54231622013 :=
  pock_of _ 316 2 36
    [(171619057, 1)] ⟨cert793, trivial⟩ (by decide +kernel)

theorem cert795 : Nat.Prime 5839 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert796 : Nat.Prime 6796597 :=
  pock_of _ 1164 2 23
    [(5839, 1)] ⟨cert795, trivial⟩ (by decide +kernel)

theorem cert797 : Nat.Prime 2025385907 :=
  pock_of _ 298 2 31
    [(6796597, 1)] ⟨cert796, trivial⟩ (by decide +kernel)

theorem cert798 : Nat.Prime 23753 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert799 : Nat.Prime 2422807 :=
  pock_of _ 102 2 22
    [(23753, 1)] ⟨cert798, trivial⟩ (by decide +kernel)

theorem cert800 : Nat.Prime 1366463149 :=
  pock_of _ 564 2 31
    [(2422807, 1)] ⟨cert799, trivial⟩ (by decide +kernel)

theorem cert801 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111 :=
  bls_of _ 16361225914628430793088231291324752281834161836399937970163833694310867988471830410 2 436 3381605992175356915596053242418377579567801842358
    [(45246328827330472069, 1), (54231622013, 1), (2025385907, 1), (1366463149, 1)] ⟨cert791, cert794, cert797, cert800, trivial⟩ (by decide +kernel)

theorem cert802 : Nat.Prime 3083 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert803 : Nat.Prime 2549 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert804 : Nat.Prime 27599959290064171 :=
  bls_of _ 3512085510 2 55 7164627
    [(3083, 1), (2549, 1)] ⟨cert802, cert803, trivial⟩ (by decide +kernel)

theorem cert805 : Nat.Prime 673 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert806 : Nat.Prime 951623 :=
  bls_of _ 1414 2 20 67
    [(673, 1)] ⟨cert805, trivial⟩ (by decide +kernel)

theorem cert807 : Nat.Prime 4773340969 :=
  pock_of _ 5016 2 33
    [(951623, 1)] ⟨cert806, trivial⟩ (by decide +kernel)

theorem cert808 : Nat.Prime 3270878612502979594263472764006822096669810167784048067939129 :=
  bls_of _ 24827530701856502564746143562663272 2 202 79469246241798395058852285
    [(27599959290064171, 1), (4773340969, 1)] ⟨cert804, cert807, trivial⟩ (by decide +kernel)

theorem cert809 : Nat.Prime 1924953414500540996661021206680582315787382714742538400356702435336365395736479716798050933346486672577281389 :=
  pock_of _ 588512642181944459966838554015797214343902112972 2 360
    [(3270878612502979594263472764006822096669810167784048067939129, 1)] ⟨cert808, trivial⟩ (by decide +kernel)

theorem cert810 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111118111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 577214545942352642824990 2 439
    [(1924953414500540996661021206680582315787382714742538400356702435336365395736479716798050933346486672577281389, 1)] ⟨cert809, trivial⟩ (by decide +kernel)

theorem cert811 : Nat.Prime 217771 :=
  bls_of _ 3570 2 18 28
    [(61, 1)] ⟨cert455, trivial⟩ (by decide +kernel)

theorem cert812 : Nat.Prime 416378153 :=
  pock_of _ 1912 2 29
    [(217771, 1)] ⟨cert811, trivial⟩ (by decide +kernel)

theorem cert813 : Nat.Prime 627709 :=
  bls_of _ 2172 2 20 148
    [(17, 2)] ⟨cert422, trivial⟩ (by decide +kernel)

theorem cert814 : Nat.Prime 30130033 :=
  pock_of _ 48 2 25
    [(627709, 1)] ⟨cert813, trivial⟩ (by decide +kernel)

theorem cert815 : Nat.Prime 3739136331692781085000623505315532749 :=
  bls_of _ 298046316220334247852 2 122 3169911636750758
    [(416378153, 1), (30130033, 1)] ⟨cert812, cert814, trivial⟩ (by decide +kernel)

theorem cert816 : Nat.Prime 8299301979107383339458790099390719768918064654099 :=
  pock_of _ 2219577261402 2 163
    [(3739136331692781085000623505315532749, 1)] ⟨cert815, trivial⟩ (by decide +kernel)

theorem cert817 : Nat.Prime 557185157798521181542641042123253926005353528826676254413 :=
  pock_of _ 67136388 2 189
    [(8299301979107383339458790099390719768918064654099, 1)] ⟨cert816, trivial⟩ (by decide +kernel)

theorem cert818 : Nat.Prime 92593937938635691636903287548926733564911136314973204547388975666638969271103 :=
  pock_of _ 166181630365893145654 2 256
    [(557185157798521181542641042123253926005353528826676254413, 1)] ⟨cert817, trivial⟩ (by decide +kernel)

theorem cert819 : Nat.Prime 168353682964874487314302066635509964808026853622418246907500292813618439904343662660671491352000311077564701 :=
  pock_of _ 1818193358148852738150985724900 2 357
    [(92593937938635691636903287548926733564911136314973204547388975666638969271103, 1)] ⟨cert818, trivial⟩ (by decide +kernel)

theorem cert820 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111119111111111111111111111111111111111111111111111111111 :=
  pock_of _ 65998622159215528127194110 2 442
    [(168353682964874487314302066635509964808026853622418246907500292813618439904343662660671491352000311077564701, 1)] ⟨cert819, trivial⟩ (by decide +kernel)

theorem cert821 : Nat.Prime 265423 :=
  pock_of _ 186 2 19
    [(1427, 1)] ⟨cert780, trivial⟩ (by decide +kernel)

theorem cert822 : Nat.Prime 2087 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert823 : Nat.Prime 6291822780198971930358671 :=
  bls_of _ 11358356062432670 2 83 491315720
    [(265423, 1), (2087, 1)] ⟨cert821, cert822, trivial⟩ (by decide +kernel)

theorem cert824 : Nat.Prime 647 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert825 : Nat.Prime 3141833 :=
  bls_of _ 4856 2 22 326
    [(647, 1)] ⟨cert824, trivial⟩ (by decide +kernel)

theorem cert826 : Nat.Prime 62836661 :=
  pock_of _ 20 2 26
    [(3141833, 1)] ⟨cert825, trivial⟩ (by decide +kernel)

theorem cert827 : Nat.Prime 1326425550354522333696036167049068503754339321752015199527752606532113585551 :=
  bls_of _ 3355005974485927570326072820166032508039050 2 250 74277998718004852800840058458948
    [(6291822780198971930358671, 1), (62836661, 1)] ⟨cert823, cert826, trivial⟩ (by decide +kernel)

theorem cert828 : Nat.Prime 2063926617891003466677668453776194762661138329649456120233231057939156249244916230969892238727621 :=
  pock_of _ 1556006379204143386620 2 320
    [(1326425550354522333696036167049068503754339321752015199527752606532113585551, 1)] ⟨cert827, trivial⟩ (by decide +kernel)

theorem cert829 : Nat.Prime 110601269187752999298429431593485039958021593804734353365166371220154586927007284110263802378428839738974185086885312480871 :=
  pock_of _ 53587791459741657731719470 2 406
    [(2063926617891003466677668453776194762661138329649456120233231057939156249244916230969892238727621, 1)] ⟨cert828, trivial⟩ (by decide +kernel)

theorem cert830 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111 :=
  pock_of _ 1004609729410 2 446
    [(110601269187752999298429431593485039958021593804734353365166371220154586927007284110263802378428839738974185086885312480871, 1)] ⟨cert829, trivial⟩ (by decide +kernel)

theorem cert831 : Nat.Prime 4643 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert832 : Nat.Prime 409401169 :=
  bls_of _ 88176 2 29 4601
    [(4643, 1)] ⟨cert831, trivial⟩ (by decide +kernel)

theorem cert833 : Nat.Prime 189170865756196547 :=
  bls_of _ 462067234 2 58 52666064
    [(409401169, 1)] ⟨cert832, trivial⟩ (by decide +kernel)

theorem cert834 : Nat.Prime 33203 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert835 : Nat.Prime 344744557603 :=
  bls_of _ 10382934 2 39 23597
    [(33203, 1)] ⟨cert834, trivial⟩ (by decide +kernel)

theorem cert836 : Nat.Prime 7883 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert837 : Nat.Prime 94597 :=
  pock_of _ 12 2 17
    [(7883, 1)] ⟨cert836, trivial⟩ (by decide +kernel)

theorem cert838 : Nat.Prime 32162981 :=
  pock_of _ 340 2 25
    [(94597, 1)] ⟨cert837, trivial⟩ (by decide +kernel)

theorem cert839 : Nat.Prime 43034068579 :=
  pock_of _ 1338 2 36
    [(32162981, 1)] ⟨cert838, trivial⟩ (by decide +kernel)

theorem cert840 : Nat.Prime 5531 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert841 : Nat.Prime 1111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 439139142834138108160504641877162640666111630996449900019796764164616461192521852985189330 2 449 100785174095703723208827632703786771489709288
    [(189170865756196547, 1), (344744557603, 1), (43034068579, 1), (5531, 1), (163, 1)] ⟨cert833, cert835, cert839, cert840, cert388, trivial⟩ (by decide +kernel)

theorem cert842 : Nat.Prime 1423 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert843 : Nat.Prime 63913009057 :=
  bls_of _ 615264 2 36 95868
    [(1423, 1), (73, 1)] ⟨cert842, cert316, trivial⟩ (by decide +kernel)

theorem cert844 : Nat.Prime 615865755273253 :=
  pock_of _ 9636 2 50
    [(63913009057, 1)] ⟨cert843, trivial⟩ (by decide +kernel)

theorem cert845 : Nat.Prime 599 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert846 : Nat.Prime 152147 :=
  pock_of _ 254 2 18
    [(599, 1)] ⟨cert845, trivial⟩ (by decide +kernel)

theorem cert847 : Nat.Prime 6694469 :=
  pock_of _ 44 2 23
    [(152147, 1)] ⟨cert846, trivial⟩ (by decide +kernel)

theorem cert848 : Nat.Prime 32089 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert849 : Nat.Prime 5776021 :=
  pock_of _ 180 2 23
    [(32089, 1)] ⟨cert848, trivial⟩ (by decide +kernel)

theorem cert850 : Nat.Prime 14723 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert851 : Nat.Prime 463553653083553424174571630671242755699855681500967483350688092388831164473796299349845648376076902866213 :=
  bls_of _ 64654784185686012053329909237930370799191630487462006359634549228348 2 348 5187102357515398005439711140820240411
    [(615865755273253, 1), (6694469, 1), (5776021, 1), (14723, 1), (13, 2), (11, 2)] ⟨cert844, cert847, cert849, cert850, cert39, cert7, trivial⟩ (by decide +kernel)

theorem cert852 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111 :=
  pock_of _ 23969417643891125136907538507470 2 452
    [(463553653083553424174571630671242755699855681500967483350688092388831164473796299349845648376076902866213, 1)] ⟨cert851, trivial⟩ (by decide +kernel)

theorem cert853 : Nat.Prime 965711 :=
  bls_of _ 2690 2 20 176
    [(359, 1)] ⟨cert486, trivial⟩ (by decide +kernel)

theorem cert854 : Nat.Prime 5794267 :=
  pock_of _ 6 2 23
    [(965711, 1)] ⟨cert853, trivial⟩ (by decide +kernel)

theorem cert855 : Nat.Prime 68279642329 :=
  pock_of _ 11784 2 36
    [(5794267, 1)] ⟨cert854, trivial⟩ (by decide +kernel)

theorem cert856 : Nat.Prime 3459319798956457 :=
  pock_of _ 50664 2 52
    [(68279642329, 1)] ⟨cert855, trivial⟩ (by decide +kernel)

theorem cert857 : Nat.Prime 47269 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert858 : Nat.Prime 472691 :=
  pock_of _ 10 2 19
    [(47269, 1)] ⟨cert857, trivial⟩ (by decide +kernel)

theorem cert859 : Nat.Prime 85084381 :=
  pock_of _ 180 2 27
    [(472691, 1)] ⟨cert858, trivial⟩ (by decide +kernel)

theorem cert860 : Nat.Prime 443 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert861 : Nat.Prime 536917 :=
  bls_of _ 1212 2 20 325
    [(443, 1)] ⟨cert860, trivial⟩ (by decide +kernel)

theorem cert862 : Nat.Prime 15033677 :=
  pock_of _ 28 2 24
    [(536917, 1)] ⟨cert861, trivial⟩ (by decide +kernel)

theorem cert863 : Nat.Prime 119813 :=
  pock_of _ 308 2 17
    [(389, 1)] ⟨cert73, trivial⟩ (by decide +kernel)

theorem cert864 : Nat.Prime 23 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert865 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111 :=
  bls_of _ 9011997490022979665544571940104322586024443546431464935717601971608675970712399163126531210 2 456 3581964780427359142727241127395496352522190711
    [(3459319798956457, 1), (85084381, 1), (15033677, 1), (119813, 1), (137, 1), (101, 1), (73, 1), (23, 1), (13, 1), (11, 1), (7, 1)] ⟨cert856, cert859, cert862, cert863, cert540, cert52, cert316, cert864, cert39, cert7, cert66, trivial⟩ (by decide +kernel)

theorem cert866 : Nat.Prime 6781 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert867 : Nat.Prime 4257274733869 :=
  pock_of _ 952692 2 42
    [(6781, 1), (659, 1)] ⟨cert866, cert492, trivial⟩ (by decide +kernel)

theorem cert868 : Nat.Prime 45058995783269497 :=
  pock_of _ 10584 2 56
    [(4257274733869, 1)] ⟨cert867, trivial⟩ (by decide +kernel)

theorem cert869 : Nat.Prime 26849 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert870 : Nat.Prime 644377 :=
  pock_of _ 24 2 20
    [(26849, 1)] ⟨cert869, trivial⟩ (by decide +kernel)

theorem cert871 : Nat.Prime 19994605908721 :=
  bls_of _ 31029360 2 45 99263
    [(644377, 1)] ⟨cert870, trivial⟩ (by decide +kernel)

theorem cert872 : Nat.Prime 529206865631399650063012661618643193360491565719260788495505684613822595716307 :=
  bls_of _ 587396172996899362966122313317892642594940513538 2 259 572675040290895769164966448992
    [(45058995783269497, 1), (19994605908721, 1)] ⟨cert868, cert871, trivial⟩ (by decide +kernel)

theorem cert873 : Nat.Prime 4706846053205951156369135349092905201577539909465013842313637393211431014716973531129473033 :=
  pock_of _ 8894151529176 2 302
    [(529206865631399650063012661618643193360491565719260788495505684613822595716307, 1)] ⟨cert872, trivial⟩ (by decide +kernel)

theorem cert874 : Nat.Prime 1451247860481812694831946735848958260024478854888934572592140667615852707535126770826790186512842134807483 :=
  pock_of _ 308327029198954 2 350
    [(4706846053205951156369135349092905201577539909465013842313637393211431014716973531129473033, 1)] ⟨cert873, trivial⟩ (by decide +kernel)

theorem cert875 : Nat.Prime 258464378288760576352586244596035924040400274519282806590674521009578279596932724872227122221499092220876488747918541 :=
  pock_of _ 178098025380 2 387
    [(1451247860481812694831946735848958260024478854888934572592140667615852707535126770826790186512842134807483, 1)] ⟨cert874, trivial⟩ (by decide +kernel)

theorem cert876 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111114111111111111111111111 :=
  pock_of _ 4298894565152648767710 2 459
    [(258464378288760576352586244596035924040400274519282806590674521009578279596932724872227122221499092220876488747918541, 1)] ⟨cert875, trivial⟩ (by decide +kernel)

theorem cert877 : Nat.Prime 1031 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert878 : Nat.Prime 32649709 :=
  bls_of _ 31668 2 25 737
    [(1031, 1)] ⟨cert877, trivial⟩ (by decide +kernel)

theorem cert879 : Nat.Prime 91644076395593 :=
  pock_of _ 2806888 2 47
    [(32649709, 1)] ⟨cert878, trivial⟩ (by decide +kernel)

theorem cert880 : Nat.Prime 77617 :=
  bls_of _ 1584 2 17 11
    [(7, 2)] ⟨cert66, trivial⟩ (by decide +kernel)

theorem cert881 : Nat.Prime 20523487141 :=
  bls_of _ 264420 2 35 31568
    [(77617, 1)] ⟨cert880, trivial⟩ (by decide +kernel)

theorem cert882 : Nat.Prime 857 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert883 : Nat.Prime 83987 :=
  pock_of _ 98 2 17
    [(857, 1)] ⟨cert882, trivial⟩ (by decide +kernel)

theorem cert884 : Nat.Prime 34938593 :=
  pock_of _ 416 2 26
    [(83987, 1)] ⟨cert883, trivial⟩ (by decide +kernel)

theorem cert885 : Nat.Prime 643 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert886 : Nat.Prime 462659179090656975596010919241771782737438434929292954337692978431456397310389483956799795855417 :=
  bls_of _ 10949372884426967082787733497956974550629412217127735298229768 2 318 39215388640789204226895827861128872
    [(91644076395593, 1), (20523487141, 1), (34938593, 1), (643, 1)] ⟨cert879, cert881, cert884, cert885, trivial⟩ (by decide +kernel)

theorem cert887 : Nat.Prime 11110111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 24013597077978022839227876586186987234595830 2 462
    [(462659179090656975596010919241771782737438434929292954337692978431456397310389483956799795855417, 1)] ⟨cert886, trivial⟩ (by decide +kernel)

theorem cert888 : Nat.Prime 12163 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert889 : Nat.Prime 3206038237091 :=
  pock_of _ 595010 2 42
    [(12163, 1), (443, 1)] ⟨cert888, cert860, trivial⟩ (by decide +kernel)

theorem cert890 : Nat.Prime 13397 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert891 : Nat.Prime 187559 :=
  pock_of _ 14 2 18
    [(13397, 1)] ⟨cert890, trivial⟩ (by decide +kernel)

theorem cert892 : Nat.Prime 375119 :=
  pock_of _ 2 2 19
    [(187559, 1)] ⟨cert891, trivial⟩ (by decide +kernel)

theorem cert893 : Nat.Prime 1742746606151 :=
  bls_of _ 4645850 2 41 144421
    [(375119, 1)] ⟨cert892, trivial⟩ (by decide +kernel)

theorem cert894 : Nat.Prime 1198651 :=
  bls_of _ 9150 2 21 109
    [(131, 1)] ⟨cert25, trivial⟩ (by decide +kernel)

theorem cert895 : Nat.Prime 14383813 :=
  pock_of _ 12 2 24
    [(1198651, 1)] ⟨cert894, trivial⟩ (by decide +kernel)

theorem cert896 : Nat.Prime 57535253 :=
  pock_of _ 4 2 26
    [(14383813, 1)] ⟨cert895, trivial⟩ (by decide +kernel)

theorem cert897 : Nat.Prime 1277 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert898 : Nat.Prime 446951 :=
  pock_of _ 350 2 19
    [(1277, 1)] ⟨cert897, trivial⟩ (by decide +kernel)

theorem cert899 : Nat.Prime 3575609 :=
  pock_of _ 8 2 22
    [(446951, 1)] ⟨cert898, trivial⟩ (by decide +kernel)

theorem cert900 : Nat.Prime 111111111111111111111111111111111111111111111111911111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 552324900466172763769395379839549972232149476596622200651630439245853941766475325666081722610 2 466 172187316489645259045603986543898261962073304969
    [(3206038237091, 1), (1742746606151, 1), (57535253, 1), (3575609, 1), (659, 2), (31, 1), (13, 1)] ⟨cert889, cert893, cert896, cert899, cert492, cert372, cert39, trivial⟩ (by decide +kernel)

theorem cert901 : Nat.Prime 1777 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert902 : Nat.Prime 529547 :=
  pock_of _ 298 2 20
    [(1777, 1)] ⟨cert901, trivial⟩ (by decide +kernel)

theorem cert903 : Nat.Prime 35543921305575281 :=
  bls_of _ 67121372240 2 55 230894
    [(529547, 1)] ⟨cert902, trivial⟩ (by decide +kernel)

theorem cert904 : Nat.Prime 284351370444602249 :=
  pock_of _ 8 2 58
    [(35543921305575281, 1)] ⟨cert903, trivial⟩ (by decide +kernel)

theorem cert905 : Nat.Prime 1133507 :=
  bls_of _ 1474 2 21 704
    [(769, 1)] ⟨cert27, trivial⟩ (by decide +kernel)

theorem cert906 : Nat.Prime 89831888335472531 :=
  bls_of _ 79251286790 2 57 1011377
    [(1133507, 1)] ⟨cert905, trivial⟩ (by decide +kernel)

theorem cert907 : Nat.Prime 16189 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert908 : Nat.Prime 194269 :=
  pock_of _ 12 2 18
    [(16189, 1)] ⟨cert907, trivial⟩ (by decide +kernel)

theorem cert909 : Nat.Prime 5791935967 :=
  pock_of _ 29814 2 33
    [(194269, 1)] ⟨cert908, trivial⟩ (by decide +kernel)

theorem cert910 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111 :=
  bls_of _ 421467951316587041337330616311368074827430449767843754265932426088388961158673352064545935530 2 469 2491731482124848832206838487208768146424666755433
    [(284351370444602249, 1), (89831888335472531, 1), (5791935967, 1), (173, 1), (103, 1)] ⟨cert904, cert906, cert909, cert593, cert594, trivial⟩ (by decide +kernel)

theorem cert911 : Nat.Prime 20857952803 :=
  bls_of _ 321738 2 35 62421
    [(269, 1), (241, 1)] ⟨cert326, cert21, trivial⟩ (by decide +kernel)

theorem cert912 : Nat.Prime 1493617928087816816909522802773 :=
  bls_of _ 71609037674732378524 2 101 18341277211
    [(20857952803, 1)] ⟨cert911, trivial⟩ (by decide +kernel)

theorem cert913 : Nat.Prime 27561959 :=
  bls_of _ 52102 2 25 259
    [(23, 2)] ⟨cert864, trivial⟩ (by decide +kernel)

theorem cert914 : Nat.Prime 18461157979696057693 :=
  bls_of _ 669805726788 2 65 22561128
    [(27561959, 1)] ⟨cert913, trivial⟩ (by decide +kernel)

theorem cert915 : Nat.Prime 26544705893299161388140281113530481388333764989579853856639359247284902082498107256654440764152865482798730538883013 :=
  bls_of _ 962674484879513328444364780389568213169197814978510426480773693508 2 384 10765463294650144922084201973556374003331179352038
    [(1493617928087816816909522802773, 1), (18461157979696057693, 1)] ⟨cert912, cert914, trivial⟩ (by decide +kernel)

theorem cert916 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111161111111111111111111111111111111111 :=
  pock_of _ 418581059280673937899315470 2 472
    [(26544705893299161388140281113530481388333764989579853856639359247284902082498107256654440764152865482798730538883013, 1)] ⟨cert915, trivial⟩ (by decide +kernel)

theorem cert917 : Nat.Prime 35401 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert918 : Nat.Prime 822223627 :=
  pock_of _ 23226 2 30
    [(35401, 1)] ⟨cert917, trivial⟩ (by decide +kernel)

theorem cert919 : Nat.Prime 513067543249 :=
  pock_of _ 624 2 39
    [(822223627, 1)] ⟨cert918, trivial⟩ (by decide +kernel)

theorem cert920 : Nat.Prime 68090219799661289 :=
  pock_of _ 132712 2 56
    [(513067543249, 1)] ⟨cert919, trivial⟩ (by decide +kernel)

theorem cert921 : Nat.Prime 62753 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert922 : Nat.Prime 2297 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert923 : Nat.Prime 10007097321731681 :=
  pock_of _ 69424480 2 54
    [(62753, 1), (2297, 1)] ⟨cert921, cert922, trivial⟩ (by decide +kernel)

theorem cert924 : Nat.Prime 3163 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert925 : Nat.Prime 221411 :=
  pock_of _ 70 2 18
    [(3163, 1)] ⟨cert924, trivial⟩ (by decide +kernel)

theorem cert926 : Nat.Prime 442823 :=
  pock_of _ 2 2 19
    [(221411, 1)] ⟨cert925, trivial⟩ (by decide +kernel)

theorem cert927 : Nat.Prime 1892765434069 :=
  bls_of _ 4274316 2 41 288908
    [(442823, 1)] ⟨cert926, trivial⟩ (by decide +kernel)

theorem cert928 : Nat.Prime 111111111111111111111211111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 58015144881324646240935353314326177283523013155208276639120871652981069462901488604780213751606 10 476 1562758287015077786642180298337013608480881064485
    [(68090219799661289, 1), (10007097321731681, 1), (1892765434069, 1), (3, 3), (11, 1), (5, 1)] ⟨cert920, cert923, cert927, cert68, cert7, cert67, trivial⟩ (by decide +kernel)

theorem cert929 : Nat.Prime 401 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert930 : Nat.Prime 441101 :=
  bls_of _ 1100 2 19 297
    [(401, 1)] ⟨cert929, trivial⟩ (by decide +kernel)

theorem cert931 : Nat.Prime 10260891463 :=
  pock_of _ 23262 2 34
    [(441101, 1)] ⟨cert930, trivial⟩ (by decide +kernel)

theorem cert932 : Nat.Prime 8656680707277702881 :=
  pock_of _ 843657760 2 63
    [(10260891463, 1)] ⟨cert931, trivial⟩ (by decide +kernel)

theorem cert933 : Nat.Prime 115471 :=
  pock_of _ 90 2 17
    [(1283, 1)] ⟨cert352, trivial⟩ (by decide +kernel)

theorem cert934 : Nat.Prime 374818867 :=
  pock_of _ 3246 2 29
    [(115471, 1)] ⟨cert933, trivial⟩ (by decide +kernel)

theorem cert935 : Nat.Prime 1267802328495481 :=
  pock_of _ 3382440 2 51
    [(374818867, 1)] ⟨cert934, trivial⟩ (by decide +kernel)

theorem cert936 : Nat.Prime 1217 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert937 : Nat.Prime 4111027 :=
  bls_of _ 3378 2 22 943
    [(1217, 1)] ⟨cert936, trivial⟩ (by decide +kernel)

theorem cert938 : Nat.Prime 65776433 :=
  pock_of _ 16 2 26
    [(4111027, 1)] ⟨cert937, trivial⟩ (by decide +kernel)

theorem cert939 : Nat.Prime 476807179832299 :=
  pock_of _ 7248906 2 49
    [(65776433, 1)] ⟨cert938, trivial⟩ (by decide +kernel)

theorem cert940 : Nat.Prime 301101248711595055214540023003581930942955867214917463648214096572713166391465982661066490808605718353561103423186258003619 :=
  bls_of _ 57539598316768876167982922651807386934415853783034565083089989678012859862 2 407 3086364247180000085865417290408844426448880890159
    [(8656680707277702881, 1), (1267802328495481, 1), (476807179832299, 1)] ⟨cert932, cert935, cert939, trivial⟩ (by decide +kernel)

theorem cert941 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171111111111 :=
  pock_of _ 3690157765421195106690 2 479
    [(301101248711595055214540023003581930942955867214917463648214096572713166391465982661066490808605718353561103423186258003619, 1)] ⟨cert940, trivial⟩ (by decide +kernel)

theorem cert942 : Nat.Prime 5882353 :=
  pock_of _ 1968 2 23
    [(61, 1), (7, 2)] ⟨cert455, cert66, trivial⟩ (by decide +kernel)

theorem cert943 : Nat.Prime 333667 :=
  bls_of _ 1998 2 19 160
    [(167, 1)] ⟨cert324, trivial⟩ (by decide +kernel)

theorem cert944 : Nat.Prime 98641 :=
  bls_of _ 720 2 17 34
    [(137, 1)] ⟨cert540, trivial⟩ (by decide +kernel)

theorem cert945 : Nat.Prime 52579 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert946 : Nat.Prime 9901 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert947 : Nat.Prime 8929 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert948 : Nat.Prime 3169 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert949 : Nat.Prime 19 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert950 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101 :=
  bls_of _ 1432958446944937967532904912058926101720068135000013016670269654105904647516929121282742703603844 3 482 6419069581777436218294626263777833167810742631418
    [(5882353, 1), (333667, 1), (98641, 1), (52579, 1), (9901, 1), (8929, 1), (3169, 1), (137, 1), (101, 1), (73, 1), (37, 1), (5, 2), (19, 1), (17, 1), (13, 1), (11, 1), (3, 2), (7, 1)] ⟨cert942, cert943, cert944, cert945, cert946, cert947, cert948, cert540, cert52, cert316, cert620, cert67, cert949, cert422, cert39, cert7, cert68, cert66, trivial⟩ (by decide +kernel)

theorem cert951 : Nat.Prime 170711 :=
  bls_of _ 430 2 18 32
    [(397, 1)] ⟨cert197, trivial⟩ (by decide +kernel)

theorem cert952 : Nat.Prime 1873547303035411 :=
  bls_of _ 10974965310 2 51 125829
    [(170711, 1)] ⟨cert951, trivial⟩ (by decide +kernel)

theorem cert953 : Nat.Prime 27277 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert954 : Nat.Prime 479002122821 :=
  bls_of _ 17560660 2 39 21548
    [(27277, 1)] ⟨cert953, trivial⟩ (by decide +kernel)

theorem cert955 : Nat.Prime 1069 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert956 : Nat.Prime 233858717 :=
  bls_of _ 218764 2 28 687
    [(1069, 1)] ⟨cert955, trivial⟩ (by decide +kernel)

theorem cert957 : Nat.Prime 13096088153 :=
  pock_of _ 56 2 34
    [(233858717, 1)] ⟨cert956, trivial⟩ (by decide +kernel)

theorem cert958 : Nat.Prime 16926025084379280986301030464664089338957591632250546298000137849447682063564400090451142917185340491128860840844131 :=
  bls_of _ 17779775413750075935354881047647807247993886870603330565677242837433088824110 3 383 156403332760116063406795590749173289577
    [(1873547303035411, 1), (479002122821, 1), (13096088153, 1), (3, 4)] ⟨cert952, cert954, cert957, cert68, trivial⟩ (by decide +kernel)

theorem cert959 : Nat.Prime 14916233676120504722801473097848543971761937649791476728683207631794736164374987961942190901594160798589102271741299413923929590913 :=
  pock_of _ 881260284193152 2 433
    [(16926025084379280986301030464664089338957591632250546298000137849447682063564400090451142917185340491128860840844131, 1)] ⟨cert958, trivial⟩ (by decide +kernel)

theorem cert960 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 7449005796214470 2 486
    [(14916233676120504722801473097848543971761937649791476728683207631794736164374987961942190901594160798589102271741299413923929590913, 1)] ⟨cert959, trivial⟩ (by decide +kernel)

theorem cert961 : Nat.Prime 29207 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert962 : Nat.Prime 2793357481 :=
  bls_of _ 95640 2 32 8018
    [(29207, 1)] ⟨cert961, trivial⟩ (by decide +kernel)

theorem cert963 : Nat.Prime 78214009469 :=
  pock_of _ 28 2 37
    [(2793357481, 1)] ⟨cert962, trivial⟩ (by decide +kernel)

theorem cert964 : Nat.Prime 8603541041591 :=
  pock_of _ 110 2 43
    [(78214009469, 1)] ⟨cert963, trivial⟩ (by decide +kernel)

theorem cert965 : Nat.Prime 1011260214028606141 :=
  pock_of _ 117540 2 60
    [(8603541041591, 1)] ⟨cert964, trivial⟩ (by decide +kernel)

theorem cert966 : Nat.Prime 203785113290188595109757 :=
  pock_of _ 201516 2 78
    [(1011260214028606141, 1)] ⟨cert965, trivial⟩ (by decide +kernel)

theorem cert967 : Nat.Prime 133183 :=
  bls_of _ 882 2 18 126
    [(151, 1)] ⟨cert302, trivial⟩ (by decide +kernel)

theorem cert968 : Nat.Prime 1598197 :=
  pock_of _ 12 2 21
    [(133183, 1)] ⟨cert967, trivial⟩ (by decide +kernel)

theorem cert969 : Nat.Prime 43 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert970 : Nat.Prime 10608882771056372497997 :=
  bls_of _ 154372836376276 2 74 37874613
    [(1598197, 1), (43, 1)] ⟨cert968, cert969, trivial⟩ (by decide +kernel)

theorem cert971 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  bls_of _ 73641425486757018060063026917642379507449533811427239912398872566830527639263674556965709624616210 2 489 12349725880462979295260272174992266040885818227688
    [(203785113290188595109757, 1), (10608882771056372497997, 1), (997, 1), (7, 1)] ⟨cert966, cert970, cert290, cert66, trivial⟩ (by decide +kernel)

theorem cert972 : Nat.Prime 1909588651 :=
  bls_of _ 230766 2 31 7340
    [(331, 1), (5, 2)] ⟨cert213, cert67, trivial⟩ (by decide +kernel)

theorem cert973 : Nat.Prime 15521136555329 :=
  pock_of _ 8128 2 44
    [(1909588651, 1)] ⟨cert972, trivial⟩ (by decide +kernel)

theorem cert974 : Nat.Prime 7119337 :=
  bls_of _ 28707 10 23 185
    [(31, 1), (2, 3)] ⟨cert372, cert113, trivial⟩ (by decide +kernel)

theorem cert975 : Nat.Prime 8286908269 :=
  pock_of _ 1164 2 33
    [(7119337, 1)] ⟨cert974, trivial⟩ (by decide +kernel)

theorem cert976 : Nat.Prime 348050147299 :=
  pock_of _ 42 2 39
    [(8286908269, 1)] ⟨cert975, trivial⟩ (by decide +kernel)

theorem cert977 : Nat.Prime 1319002215385033604363282237443718512542382967 :=
  pock_of _ 244163185976248636946 2 150
    [(15521136555329, 1), (348050147299, 1)] ⟨cert973, cert976, trivial⟩ (by decide +kernel)

theorem cert978 : Nat.Prime 2361208655158949097339908579071818454300922707517035429069420710012222926137080429137 :=
  pock_of _ 1790147603709431309136485147217501916208 2 281
    [(1319002215385033604363282237443718512542382967, 1)] ⟨cert977, trivial⟩ (by decide +kernel)

theorem cert979 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111 :=
  pock_of _ 4705687947922224713099565850439094891637676451636531747544301030 2 492
    [(2361208655158949097339908579071818454300922707517035429069420710012222926137080429137, 1)] ⟨cert978, trivial⟩ (by decide +kernel)

theorem cert980 : Nat.Prime 25261 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert981 : Nat.Prime 252611 :=
  pock_of _ 10 2 18
    [(25261, 1)] ⟨cert980, trivial⟩ (by decide +kernel)

theorem cert982 : Nat.Prime 227855123 :=
  pock_of _ 902 2 28
    [(252611, 1)] ⟨cert981, trivial⟩ (by decide +kernel)

theorem cert983 : Nat.Prime 111027877204703 :=
  pock_of _ 487274 2 47
    [(227855123, 1)] ⟨cert982, trivial⟩ (by decide +kernel)

theorem cert984 : Nat.Prime 25980523265900503 :=
  pock_of _ 234 2 55
    [(111027877204703, 1)] ⟨cert983, trivial⟩ (by decide +kernel)

theorem cert985 : Nat.Prime 1605232610506928478359 :=
  pock_of _ 61786 2 71
    [(25980523265900503, 1)] ⟨cert984, trivial⟩ (by decide +kernel)

theorem cert986 : Nat.Prime 21341 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert987 : Nat.Prime 74821547 :=
  pock_of _ 3506 2 27
    [(21341, 1)] ⟨cert986, trivial⟩ (by decide +kernel)

theorem cert988 : Nat.Prime 383385606829 :=
  pock_of _ 5124 2 39
    [(74821547, 1)] ⟨cert987, trivial⟩ (by decide +kernel)

theorem cert989 : Nat.Prime 54585675929099363 :=
  pock_of _ 142378 2 56
    [(383385606829, 1)] ⟨cert988, trivial⟩ (by decide +kernel)

theorem cert990 : Nat.Prime 13799 := (isPrimeB_iff _).mp (by decide +kernel)

theorem cert991 : Nat.Prime 138083612417 :=
  bls_of _ 10006784 2 38 2508
    [(13799, 1)] ⟨cert990, trivial⟩ (by decide +kernel)

theorem cert992 : Nat.Prime 46904290823111523151842254301768673734687362504617691917582161445177112273825523592402224314386584341002488018393848367173237882753597 :=
  bls_of _ 3876624779255325583962425783479110026792077772685461309399136743945942643684506567564 2 445 10128109738602467388133305113996829388507196218770
    [(1605232610506928478359, 1), (54585675929099363, 1), (138083612417, 1)] ⟨cert985, cert989, cert991, trivial⟩ (by decide +kernel)

theorem cert993 : Nat.Prime 111111111111111111111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  pock_of _ 2368890119885630 2 496
    [(46904290823111523151842254301768673734687362504617691917582161445177112273825523592402224314386584341002488018393848367173237882753597, 1)] ⟨cert992, trivial⟩ (by decide +kernel)

-- For each length put one exceptional digit in a string of ones.

theorem found31 : ∃ q : ℕ, IsCandidate 31 q ∧ q < tailNumber (31-1) 3 :=
  witness 31 7 5 _ cert4 (by decide +kernel)

theorem found32 : ∃ q : ℕ, IsCandidate 32 q ∧ q < tailNumber (32-1) 3 :=
  witness 32 5 0 _ cert9 (by decide +kernel)

theorem found33 : ∃ q : ℕ, IsCandidate 33 q ∧ q < tailNumber (33-1) 3 :=
  witness 33 7 8 _ cert14 (by decide +kernel)

theorem found34 : ∃ q : ℕ, IsCandidate 34 q ∧ q < tailNumber (34-1) 3 :=
  witness 34 2 7 _ cert19 (by decide +kernel)

theorem found35 : ∃ q : ℕ, IsCandidate 35 q ∧ q < tailNumber (35-1) 3 :=
  witness 35 4 7 _ cert24 (by decide +kernel)

theorem found36 : ∃ q : ℕ, IsCandidate 36 q ∧ q < tailNumber (36-1) 3 :=
  witness 36 4 9 _ cert29 (by decide +kernel)

theorem found37 : ∃ q : ℕ, IsCandidate 37 q ∧ q < tailNumber (37-1) 3 :=
  witness 37 7 5 _ cert34 (by decide +kernel)

theorem found38 : ∃ q : ℕ, IsCandidate 38 q ∧ q < tailNumber (38-1) 3 :=
  witness 38 1 6 _ cert38 (by decide +kernel)

theorem found39 : ∃ q : ℕ, IsCandidate 39 q ∧ q < tailNumber (39-1) 3 :=
  witness 39 2 3 _ cert43 (by decide +kernel)

theorem found40 : ∃ q : ℕ, IsCandidate 40 q ∧ q < tailNumber (40-1) 3 :=
  witness 40 6 7 _ cert48 (by decide +kernel)

theorem found41 : ∃ q : ℕ, IsCandidate 41 q ∧ q < tailNumber (41-1) 3 :=
  witness 41 22 6 _ cert51 (by decide +kernel)

theorem found42 : ∃ q : ℕ, IsCandidate 42 q ∧ q < tailNumber (42-1) 3 :=
  witness 42 8 2 _ cert57 (by decide +kernel)

theorem found43 : ∃ q : ℕ, IsCandidate 43 q ∧ q < tailNumber (43-1) 3 :=
  witness 43 6 8 _ cert63 (by decide +kernel)

theorem found44 : ∃ q : ℕ, IsCandidate 44 q ∧ q < tailNumber (44-1) 3 :=
  witness 44 5 6 _ cert69 (by decide +kernel)

theorem found45 : ∃ q : ℕ, IsCandidate 45 q ∧ q < tailNumber (45-1) 3 :=
  witness 45 4 5 _ cert74 (by decide +kernel)

theorem found46 : ∃ q : ℕ, IsCandidate 46 q ∧ q < tailNumber (46-1) 3 :=
  witness 46 10 8 _ cert80 (by decide +kernel)

theorem found47 : ∃ q : ℕ, IsCandidate 47 q ∧ q < tailNumber (47-1) 3 :=
  witness 47 15 7 _ cert85 (by decide +kernel)

theorem found48 : ∃ q : ℕ, IsCandidate 48 q ∧ q < tailNumber (48-1) 3 :=
  witness 48 5 3 _ cert90 (by decide +kernel)

theorem found49 : ∃ q : ℕ, IsCandidate 49 q ∧ q < tailNumber (49-1) 3 :=
  witness 49 2 8 _ cert97 (by decide +kernel)

theorem found50 : ∃ q : ℕ, IsCandidate 50 q ∧ q < tailNumber (50-1) 3 :=
  witness 50 7 6 _ cert103 (by decide +kernel)

theorem found51 : ∃ q : ℕ, IsCandidate 51 q ∧ q < tailNumber (51-1) 3 :=
  witness 51 2 9 _ cert110 (by decide +kernel)

theorem found52 : ∃ q : ℕ, IsCandidate 52 q ∧ q < tailNumber (52-1) 3 :=
  witness 52 7 5 _ cert116 (by decide +kernel)

theorem found53 : ∃ q : ℕ, IsCandidate 53 q ∧ q < tailNumber (53-1) 3 :=
  witness 53 6 3 _ cert120 (by decide +kernel)

theorem found54 : ∃ q : ℕ, IsCandidate 54 q ∧ q < tailNumber (54-1) 3 :=
  witness 54 22 0 _ cert126 (by decide +kernel)

theorem found55 : ∃ q : ℕ, IsCandidate 55 q ∧ q < tailNumber (55-1) 3 :=
  witness 55 14 7 _ cert131 (by decide +kernel)

theorem found56 : ∃ q : ℕ, IsCandidate 56 q ∧ q < tailNumber (56-1) 3 :=
  witness 56 1 4 _ cert137 (by decide +kernel)

theorem found57 : ∃ q : ℕ, IsCandidate 57 q ∧ q < tailNumber (57-1) 3 :=
  witness 57 18 3 _ cert145 (by decide +kernel)

theorem found58 : ∃ q : ℕ, IsCandidate 58 q ∧ q < tailNumber (58-1) 3 :=
  witness 58 28 2 _ cert151 (by decide +kernel)

theorem found59 : ∃ q : ℕ, IsCandidate 59 q ∧ q < tailNumber (59-1) 3 :=
  witness 59 6 7 _ cert159 (by decide +kernel)

theorem found60 : ∃ q : ℕ, IsCandidate 60 q ∧ q < tailNumber (60-1) 3 :=
  witness 60 2 3 _ cert165 (by decide +kernel)

theorem found61 : ∃ q : ℕ, IsCandidate 61 q ∧ q < tailNumber (61-1) 3 :=
  witness 61 19 8 _ cert172 (by decide +kernel)

theorem found62 : ∃ q : ℕ, IsCandidate 62 q ∧ q < tailNumber (62-1) 3 :=
  witness 62 5 7 _ cert179 (by decide +kernel)

theorem found63 : ∃ q : ℕ, IsCandidate 63 q ∧ q < tailNumber (63-1) 3 :=
  witness 63 6 3 _ cert184 (by decide +kernel)

theorem found64 : ∃ q : ℕ, IsCandidate 64 q ∧ q < tailNumber (64-1) 3 :=
  witness 64 3 8 _ cert190 (by decide +kernel)

theorem found65 : ∃ q : ℕ, IsCandidate 65 q ∧ q < tailNumber (65-1) 3 :=
  witness 65 9 7 _ cert196 (by decide +kernel)

theorem found66 : ∃ q : ℕ, IsCandidate 66 q ∧ q < tailNumber (66-1) 3 :=
  witness 66 11 0 _ cert205 (by decide +kernel)

theorem found67 : ∃ q : ℕ, IsCandidate 67 q ∧ q < tailNumber (67-1) 3 :=
  witness 67 6 2 _ cert212 (by decide +kernel)

theorem found68 : ∃ q : ℕ, IsCandidate 68 q ∧ q < tailNumber (68-1) 3 :=
  witness 68 17 4 _ cert220 (by decide +kernel)

theorem found69 : ∃ q : ℕ, IsCandidate 69 q ∧ q < tailNumber (69-1) 3 :=
  witness 69 61 9 _ cert226 (by decide +kernel)

theorem found70 : ∃ q : ℕ, IsCandidate 70 q ∧ q < tailNumber (70-1) 3 :=
  witness 70 13 5 _ cert232 (by decide +kernel)

theorem found71 : ∃ q : ℕ, IsCandidate 71 q ∧ q < tailNumber (71-1) 3 :=
  witness 71 4 3 _ cert238 (by decide +kernel)

theorem found72 : ∃ q : ℕ, IsCandidate 72 q ∧ q < tailNumber (72-1) 3 :=
  witness 72 12 5 _ cert246 (by decide +kernel)

theorem found73 : ∃ q : ℕ, IsCandidate 73 q ∧ q < tailNumber (73-1) 3 :=
  witness 73 43 4 _ cert255 (by decide +kernel)

theorem found74 : ∃ q : ℕ, IsCandidate 74 q ∧ q < tailNumber (74-1) 3 :=
  witness 74 6 6 _ cert263 (by decide +kernel)

theorem found75 : ∃ q : ℕ, IsCandidate 75 q ∧ q < tailNumber (75-1) 3 :=
  witness 75 33 9 _ cert272 (by decide +kernel)

theorem found76 : ∃ q : ℕ, IsCandidate 76 q ∧ q < tailNumber (76-1) 3 :=
  witness 76 10 4 _ cert279 (by decide +kernel)

theorem found77 : ∃ q : ℕ, IsCandidate 77 q ∧ q < tailNumber (77-1) 3 :=
  witness 77 20 4 _ cert287 (by decide +kernel)

theorem found78 : ∃ q : ℕ, IsCandidate 78 q ∧ q < tailNumber (78-1) 3 :=
  witness 78 38 3 _ cert296 (by decide +kernel)

theorem found79 : ∃ q : ℕ, IsCandidate 79 q ∧ q < tailNumber (79-1) 3 :=
  witness 79 69 4 _ cert306 (by decide +kernel)

theorem found80 : ∃ q : ℕ, IsCandidate 80 q ∧ q < tailNumber (80-1) 3 :=
  witness 80 11 0 _ cert315 (by decide +kernel)

theorem found81 : ∃ q : ℕ, IsCandidate 81 q ∧ q < tailNumber (81-1) 3 :=
  witness 81 39 3 _ cert325 (by decide +kernel)

theorem found82 : ∃ q : ℕ, IsCandidate 82 q ∧ q < tailNumber (82-1) 3 :=
  witness 82 34 2 _ cert332 (by decide +kernel)

theorem found83 : ∃ q : ℕ, IsCandidate 83 q ∧ q < tailNumber (83-1) 3 :=
  witness 83 31 7 _ cert342 (by decide +kernel)

theorem found84 : ∃ q : ℕ, IsCandidate 84 q ∧ q < tailNumber (84-1) 3 :=
  witness 84 27 5 _ cert351 (by decide +kernel)

theorem found85 : ∃ q : ℕ, IsCandidate 85 q ∧ q < tailNumber (85-1) 3 :=
  witness 85 10 4 _ cert359 (by decide +kernel)

theorem found86 : ∃ q : ℕ, IsCandidate 86 q ∧ q < tailNumber (86-1) 3 :=
  witness 86 3 3 _ cert368 (by decide +kernel)

theorem found87 : ∃ q : ℕ, IsCandidate 87 q ∧ q < tailNumber (87-1) 3 :=
  witness 87 24 3 _ cert379 (by decide +kernel)

theorem found88 : ∃ q : ℕ, IsCandidate 88 q ∧ q < tailNumber (88-1) 3 :=
  witness 88 71 8 _ cert387 (by decide +kernel)

theorem found89 : ∃ q : ℕ, IsCandidate 89 q ∧ q < tailNumber (89-1) 3 :=
  witness 89 3 7 _ cert396 (by decide +kernel)

theorem found90 : ∃ q : ℕ, IsCandidate 90 q ∧ q < tailNumber (90-1) 3 :=
  witness 90 3 3 _ cert402 (by decide +kernel)

theorem found91 : ∃ q : ℕ, IsCandidate 91 q ∧ q < tailNumber (91-1) 3 :=
  witness 91 57 5 _ cert411 (by decide +kernel)

theorem found92 : ∃ q : ℕ, IsCandidate 92 q ∧ q < tailNumber (92-1) 3 :=
  witness 92 37 4 _ cert417 (by decide +kernel)

theorem found93 : ∃ q : ℕ, IsCandidate 93 q ∧ q < tailNumber (93-1) 3 :=
  witness 93 6 8 _ cert425 (by decide +kernel)

theorem found94 : ∃ q : ℕ, IsCandidate 94 q ∧ q < tailNumber (94-1) 3 :=
  witness 94 69 8 _ cert435 (by decide +kernel)

theorem found95 : ∃ q : ℕ, IsCandidate 95 q ∧ q < tailNumber (95-1) 3 :=
  witness 95 10 3 _ cert444 (by decide +kernel)

theorem found96 : ∃ q : ℕ, IsCandidate 96 q ∧ q < tailNumber (96-1) 3 :=
  witness 96 40 9 _ cert454 (by decide +kernel)

theorem found97 : ∃ q : ℕ, IsCandidate 97 q ∧ q < tailNumber (97-1) 3 :=
  witness 97 37 7 _ cert464 (by decide +kernel)

theorem found98 : ∃ q : ℕ, IsCandidate 98 q ∧ q < tailNumber (98-1) 3 :=
  witness 98 35 4 _ cert474 (by decide +kernel)

theorem found99 : ∃ q : ℕ, IsCandidate 99 q ∧ q < tailNumber (99-1) 3 :=
  witness 99 8 8 _ cert480 (by decide +kernel)

theorem found100 : ∃ q : ℕ, IsCandidate 100 q ∧ q < tailNumber (100-1) 3 :=
  witness 100 23 2 _ cert489 (by decide +kernel)

theorem found101 : ∃ q : ℕ, IsCandidate 101 q ∧ q < tailNumber (101-1) 3 :=
  witness 101 90 3 _ cert498 (by decide +kernel)

theorem found102 : ∃ q : ℕ, IsCandidate 102 q ∧ q < tailNumber (102-1) 3 :=
  witness 102 2 6 _ cert507 (by decide +kernel)

theorem found103 : ∃ q : ℕ, IsCandidate 103 q ∧ q < tailNumber (103-1) 3 :=
  witness 103 31 7 _ cert514 (by decide +kernel)

theorem found104 : ∃ q : ℕ, IsCandidate 104 q ∧ q < tailNumber (104-1) 3 :=
  witness 104 92 9 _ cert524 (by decide +kernel)

theorem found105 : ∃ q : ℕ, IsCandidate 105 q ∧ q < tailNumber (105-1) 3 :=
  witness 105 19 9 _ cert532 (by decide +kernel)

theorem found106 : ∃ q : ℕ, IsCandidate 106 q ∧ q < tailNumber (106-1) 3 :=
  witness 106 29 2 _ cert541 (by decide +kernel)

theorem found107 : ∃ q : ℕ, IsCandidate 107 q ∧ q < tailNumber (107-1) 3 :=
  witness 107 92 3 _ cert555 (by decide +kernel)

theorem found108 : ∃ q : ℕ, IsCandidate 108 q ∧ q < tailNumber (108-1) 3 :=
  witness 108 26 5 _ cert562 (by decide +kernel)

theorem found109 : ∃ q : ℕ, IsCandidate 109 q ∧ q < tailNumber (109-1) 3 :=
  witness 109 10 4 _ cert570 (by decide +kernel)

theorem found110 : ∃ q : ℕ, IsCandidate 110 q ∧ q < tailNumber (110-1) 3 :=
  witness 110 61 0 _ cert580 (by decide +kernel)

theorem found111 : ∃ q : ℕ, IsCandidate 111 q ∧ q < tailNumber (111-1) 3 :=
  witness 111 42 5 _ cert590 (by decide +kernel)

theorem found112 : ∃ q : ℕ, IsCandidate 112 q ∧ q < tailNumber (112-1) 3 :=
  witness 112 102 5 _ cert599 (by decide +kernel)

theorem found113 : ∃ q : ℕ, IsCandidate 113 q ∧ q < tailNumber (113-1) 3 :=
  witness 113 84 9 _ cert610 (by decide +kernel)

theorem found114 : ∃ q : ℕ, IsCandidate 114 q ∧ q < tailNumber (114-1) 3 :=
  witness 114 42 2 _ cert619 (by decide +kernel)

theorem found115 : ∃ q : ℕ, IsCandidate 115 q ∧ q < tailNumber (115-1) 3 :=
  witness 115 9 8 _ cert628 (by decide +kernel)

theorem found116 : ∃ q : ℕ, IsCandidate 116 q ∧ q < tailNumber (116-1) 3 :=
  witness 116 38 4 _ cert637 (by decide +kernel)

theorem found117 : ∃ q : ℕ, IsCandidate 117 q ∧ q < tailNumber (117-1) 3 :=
  witness 117 32 9 _ cert651 (by decide +kernel)

theorem found118 : ∃ q : ℕ, IsCandidate 118 q ∧ q < tailNumber (118-1) 3 :=
  witness 118 114 4 _ cert660 (by decide +kernel)

theorem found119 : ∃ q : ℕ, IsCandidate 119 q ∧ q < tailNumber (119-1) 3 :=
  witness 119 59 6 _ cert666 (by decide +kernel)

theorem found120 : ∃ q : ℕ, IsCandidate 120 q ∧ q < tailNumber (120-1) 3 :=
  witness 120 17 2 _ cert676 (by decide +kernel)

theorem found121 : ∃ q : ℕ, IsCandidate 121 q ∧ q < tailNumber (121-1) 3 :=
  witness 121 89 8 _ cert686 (by decide +kernel)

theorem found122 : ∃ q : ℕ, IsCandidate 122 q ∧ q < tailNumber (122-1) 3 :=
  witness 122 105 4 _ cert694 (by decide +kernel)

theorem found123 : ∃ q : ℕ, IsCandidate 123 q ∧ q < tailNumber (123-1) 3 :=
  witness 123 7 5 _ cert705 (by decide +kernel)

theorem found124 : ∃ q : ℕ, IsCandidate 124 q ∧ q < tailNumber (124-1) 3 :=
  witness 124 1 8 _ cert714 (by decide +kernel)

theorem found125 : ∃ q : ℕ, IsCandidate 125 q ∧ q < tailNumber (125-1) 3 :=
  witness 125 100 7 _ cert725 (by decide +kernel)

theorem found126 : ∃ q : ℕ, IsCandidate 126 q ∧ q < tailNumber (126-1) 3 :=
  witness 126 123 9 _ cert737 (by decide +kernel)

theorem found127 : ∃ q : ℕ, IsCandidate 127 q ∧ q < tailNumber (127-1) 3 :=
  witness 127 44 8 _ cert747 (by decide +kernel)

theorem found128 : ∃ q : ℕ, IsCandidate 128 q ∧ q < tailNumber (128-1) 3 :=
  witness 128 113 0 _ cert757 (by decide +kernel)

theorem found129 : ∃ q : ℕ, IsCandidate 129 q ∧ q < tailNumber (129-1) 3 :=
  witness 129 109 0 _ cert764 (by decide +kernel)

theorem found130 : ∃ q : ℕ, IsCandidate 130 q ∧ q < tailNumber (130-1) 3 :=
  witness 130 22 4 _ cert773 (by decide +kernel)

theorem found131 : ∃ q : ℕ, IsCandidate 131 q ∧ q < tailNumber (131-1) 3 :=
  witness 131 30 3 _ cert788 (by decide +kernel)

theorem found132 : ∃ q : ℕ, IsCandidate 132 q ∧ q < tailNumber (132-1) 3 :=
  witness 132 26 3 _ cert801 (by decide +kernel)

theorem found133 : ∃ q : ℕ, IsCandidate 133 q ∧ q < tailNumber (133-1) 3 :=
  witness 133 72 8 _ cert810 (by decide +kernel)

theorem found134 : ∃ q : ℕ, IsCandidate 134 q ∧ q < tailNumber (134-1) 3 :=
  witness 134 51 9 _ cert820 (by decide +kernel)

theorem found135 : ∃ q : ℕ, IsCandidate 135 q ∧ q < tailNumber (135-1) 3 :=
  witness 135 3 6 _ cert830 (by decide +kernel)

theorem found136 : ∃ q : ℕ, IsCandidate 136 q ∧ q < tailNumber (136-1) 3 :=
  witness 136 107 5 _ cert841 (by decide +kernel)

theorem found137 : ∃ q : ℕ, IsCandidate 137 q ∧ q < tailNumber (137-1) 3 :=
  witness 137 22 7 _ cert852 (by decide +kernel)

theorem found138 : ∃ q : ℕ, IsCandidate 138 q ∧ q < tailNumber (138-1) 3 :=
  witness 138 9 0 _ cert865 (by decide +kernel)

theorem found139 : ∃ q : ℕ, IsCandidate 139 q ∧ q < tailNumber (139-1) 3 :=
  witness 139 21 4 _ cert876 (by decide +kernel)

theorem found140 : ∃ q : ℕ, IsCandidate 140 q ∧ q < tailNumber (140-1) 3 :=
  witness 140 135 0 _ cert887 (by decide +kernel)

theorem found141 : ∃ q : ℕ, IsCandidate 141 q ∧ q < tailNumber (141-1) 3 :=
  witness 141 92 9 _ cert900 (by decide +kernel)

theorem found142 : ∃ q : ℕ, IsCandidate 142 q ∧ q < tailNumber (142-1) 3 :=
  witness 142 23 2 _ cert910 (by decide +kernel)

theorem found143 : ∃ q : ℕ, IsCandidate 143 q ∧ q < tailNumber (143-1) 3 :=
  witness 143 34 6 _ cert916 (by decide +kernel)

theorem found144 : ∃ q : ℕ, IsCandidate 144 q ∧ q < tailNumber (144-1) 3 :=
  witness 144 122 2 _ cert928 (by decide +kernel)

theorem found145 : ∃ q : ℕ, IsCandidate 145 q ∧ q < tailNumber (145-1) 3 :=
  witness 145 10 7 _ cert941 (by decide +kernel)

theorem found146 : ∃ q : ℕ, IsCandidate 146 q ∧ q < tailNumber (146-1) 3 :=
  witness 146 1 0 _ cert950 (by decide +kernel)

theorem found147 : ∃ q : ℕ, IsCandidate 147 q ∧ q < tailNumber (147-1) 3 :=
  witness 147 71 5 _ cert960 (by decide +kernel)

theorem found148 : ∃ q : ℕ, IsCandidate 148 q ∧ q < tailNumber (148-1) 3 :=
  witness 148 87 5 _ cert971 (by decide +kernel)

theorem found149 : ∃ q : ℕ, IsCandidate 149 q ∧ q < tailNumber (149-1) 3 :=
  witness 149 22 7 _ cert979 (by decide +kernel)

theorem found150 : ∃ q : ℕ, IsCandidate 150 q ∧ q < tailNumber (150-1) 3 :=
  witness 150 101 0 _ cert993 (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem finite_range (n : ℕ) (hn : 30 < n) (hmax : n ≤ 150) :
    ∃ q : ℕ, IsCandidate n q ∧ q < tailNumber (n-1) 3 := by
  interval_cases n
  · exact found31
  · exact found32
  · exact found33
  · exact found34
  · exact found35
  · exact found36
  · exact found37
  · exact found38
  · exact found39
  · exact found40
  · exact found41
  · exact found42
  · exact found43
  · exact found44
  · exact found45
  · exact found46
  · exact found47
  · exact found48
  · exact found49
  · exact found50
  · exact found51
  · exact found52
  · exact found53
  · exact found54
  · exact found55
  · exact found56
  · exact found57
  · exact found58
  · exact found59
  · exact found60
  · exact found61
  · exact found62
  · exact found63
  · exact found64
  · exact found65
  · exact found66
  · exact found67
  · exact found68
  · exact found69
  · exact found70
  · exact found71
  · exact found72
  · exact found73
  · exact found74
  · exact found75
  · exact found76
  · exact found77
  · exact found78
  · exact found79
  · exact found80
  · exact found81
  · exact found82
  · exact found83
  · exact found84
  · exact found85
  · exact found86
  · exact found87
  · exact found88
  · exact found89
  · exact found90
  · exact found91
  · exact found92
  · exact found93
  · exact found94
  · exact found95
  · exact found96
  · exact found97
  · exact found98
  · exact found99
  · exact found100
  · exact found101
  · exact found102
  · exact found103
  · exact found104
  · exact found105
  · exact found106
  · exact found107
  · exact found108
  · exact found109
  · exact found110
  · exact found111
  · exact found112
  · exact found113
  · exact found114
  · exact found115
  · exact found116
  · exact found117
  · exact found118
  · exact found119
  · exact found120
  · exact found121
  · exact found122
  · exact found123
  · exact found124
  · exact found125
  · exact found126
  · exact found127
  · exact found128
  · exact found129
  · exact found130
  · exact found131
  · exact found132
  · exact found133
  · exact found134
  · exact found135
  · exact found136
  · exact found137
  · exact found138
  · exact found139
  · exact found140
  · exact found141
  · exact found142
  · exact found143
  · exact found144
  · exact found145
  · exact found146
  · exact found147
  · exact found148
  · exact found149
  · exact found150

theorem leading_one (n : ℕ) (hn : 30 < n) (hmax : n ≤ 150) :
    ∃ q : ℕ, IsCandidate n q ∧ q < 2 * 10 ^ (n - 1) := by
  obtain ⟨q,hq,hlt⟩ := finite_range n hn hmax
  unfold tailNumber at hlt
  exact ⟨q,hq,by omega⟩

end A241100Tail

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1.H1 := by
  intro n hn hmax hall
  obtain ⟨q,hq,hlt⟩ := A241100Tail.leading_one n hn hmax
  exact (not_lt_of_ge (hall q hq) hlt).elim
