import OMAReductions.R_oeis_a089771_R1

/-! Step oeis-a089771.R1.H1: for every `1 ≤ n ≤ 234` there is an `n`-digit prime none of whose
proper digit windows `p / 10^i % 10^l` (`0 < l < n`, `i + l ≤ n`) is prime.

For `n = 1` take `p = 2`. For `n ≥ 2` the witness is `p = c * 10^k + 1` with `k ≥ 1`, where `c` has
`L = n - k` digits, all digits in `{0,1,4,6,8,9}` and no prime digit block. A window of `p` is
* `1` or a multiple of `10` when it lies in the low `k` digits (or starts inside the zero run),
* a block of `c` when it starts at or above position `k`,
* a suffix `(c % 10^j) * 10^k + 1` with `0 < j < L` otherwise.
So it suffices to check the blocks of `c` (trial division), the `L - 1` suffix numbers (a small
factor or a Fermat witness), and the primality of `p` (Lucas's test, with `p - 1 = c * 2^k * 5^k`
fully factored). The kernel checks one table row per `n`; powers are computed by binary modular
exponentiation. -/

-- Credit: the shape `p = (digits) * 10^k + 1` with `10^k ∣ p - 1` is also the idea in a desk note on
-- this problem by @emirhanbakir (Pocklington with `F = 10^k`); the witnesses and certificates here
-- were found independently by our own search, and the Lucas machinery is our own from
-- oeis-a216217.R1.H1.

namespace OMA.P_oeis_a089771_R1_H1

/-- Binary modular exponentiation with `f` bits of fuel and an early exit: `acc * b ^ e` mod `m`. -/
noncomputable def pmA (m f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ acc => acc)
    (fun _ ih b e acc => cond (Nat.beq e 0) acc
      (ih (b * b % m) (e / 2) (cond (Nat.beq (e % 2) 1) (acc * b % m) acc))) f

/-- `a ^ e % m` for `e < 2 ^ 1024`. -/
noncomputable def pm (a e m : ℕ) : ℕ := pmA m 1024 (a % m) e 1 % m

private theorem mul_pow_mod_congr (acc x y m e : ℕ) (h : x % m = y % m) :
    acc * x ^ e % m = acc * y ^ e % m := by
  rw [Nat.mul_mod, Nat.pow_mod, h, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem pmA_spec (m : ℕ) : ∀ f b e acc, e < 2 ^ f →
    pmA m f b e acc % m = acc * b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    obtain rfl : e = 0 := by simpa using he
    simp [pmA]
  | succ f ih =>
    intro b e acc he
    show cond (Nat.beq e 0) acc
      (pmA m f (b * b % m) (e / 2) (cond (Nat.beq (e % 2) 1) (acc * b % m) acc)) % m = _
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · simp
    have he0 : Nat.beq e 0 = false := by
      cases h : Nat.beq e 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
    rw [he0, cond_false]
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [ih _ _ _ he2, mul_pow_mod_congr _ _ (b * b) _ _ (Nat.mod_mod _ _)]
    have hsplit : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]
      congr 1
      omega
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · have hc : Nat.beq (e % 2) 1 = false := by rw [h]; rfl
      rw [hc, cond_false, hsplit, h, pow_zero, one_mul]
    · have hc : Nat.beq (e % 2) 1 = true := by rw [h]; rfl
      rw [hc, cond_true, hsplit, h, pow_one, Nat.mod_mul_mod, mul_assoc]

private theorem pm_spec (a e m : ℕ) (he : e < 2 ^ 1024) : pm a e m = a ^ e % m := by
  unfold pm
  rw [pmA_spec m 1024 _ _ _ he, one_mul, ← Nat.pow_mod]

/-- A prime dividing a product of prime powers is one of the primes. -/
private theorem mem_of_dvd_prod {q : ℕ} (hq : q.Prime) : ∀ fs : List (ℕ × ℕ),
    (∀ x ∈ fs, x.1.Prime) → q ∣ (fs.map fun x => x.1 ^ x.2).prod → ∃ x ∈ fs, x.1 = q
  | [], _, h => by
    simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd h hq.one_lt.ne'
  | x :: l, hfs, h => by
    rw [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact ⟨x, List.mem_cons_self,
        ((Nat.prime_dvd_prime_iff_eq hq (hfs x List.mem_cons_self)).mp
          (hq.dvd_of_dvd_pow h)).symm⟩
    · obtain ⟨y, hy, hyq⟩ :=
        mem_of_dvd_prod hq l (fun z hz => hfs z (List.mem_cons_of_mem _ hz)) h
      exact ⟨y, List.mem_cons_of_mem _ hy, hyq⟩

/-- Lucas's test with a fully factored `p - 1`, powers computed by `pm`. -/
theorem prime_of_lucas (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : 2 ≤ p) (hbig : p < 2 ^ 1024)
    (hprod : (fs.map fun x => x.1 ^ x.2).prod = p - 1) (hfs : ∀ x ∈ fs, x.1.Prime)
    (ha : Nat.beq (pm a (p - 1) p) 1 = true)
    (hd : fs.all (fun x => !Nat.beq (pm a ((p - 1) / x.1) p) 1) = true) : p.Prime := by
  have hp1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hcast : ∀ e, e < 2 ^ 1024 → ((a : ZMod p) ^ e = 1 ↔ pm a e p = 1) := by
    intro e he
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hp1, pm_spec a e p he]
  refine lucas_primality p (a : ZMod p) ((hcast _ (by omega)).mpr (Nat.eq_of_beq_eq_true ha)) ?_
  intro q hq hqd
  obtain ⟨x, hx, rfl⟩ := mem_of_dvd_prod hq fs hfs (hprod ▸ hqd)
  have hx' := List.all_eq_true.mp hd x hx
  intro heq
  rw [hcast _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at heq
  rw [heq] at hx'
  exact absurd hx' (by decide)

/-- A Fermat witness: `b ≢ 0` and `b ^ (v - 1) ≢ 1 (mod v)` rule out `v` prime. -/
theorem not_prime_of_fermat (v b : ℕ) (hbig : v < 2 ^ 1024) (hb : (Nat.beq (b % v) 0) = false)
    (hf : Nat.beq (pm b (v - 1) v) 1 = false) : ¬ v.Prime := by
  intro hv
  have := Fact.mk hv
  have hb0 : (b : ZMod v) ≠ 0 := by
    rw [Ne, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff', Nat.zero_mod]
    intro h
    rw [h] at hb
    exact absurd hb (by decide)
  have h1 := ZMod.pow_card_sub_one_eq_one hb0
  have hv1 : v - 1 < 2 ^ 1024 := lt_of_le_of_lt (Nat.sub_le v 1) hbig
  rw [← Nat.cast_pow, show (1 : ZMod v) = ((1 : ℕ) : ZMod v) from Nat.cast_one.symm,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hv.one_lt, ← pm_spec b (v - 1) v hv1] at h1
  rw [h1] at hf
  exact absurd hf (by decide)

/-- Trial division from `d` on, `f` candidates, stopping at the first proper divisor. -/
noncomputable def hasDiv (v f : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false)
    (fun _ ih d => (Nat.blt 1 d && Nat.blt d v && Nat.beq (v % d) 0) || ih (d + 1)) f

theorem not_prime_of_hasDiv (v : ℕ) : ∀ f d, hasDiv v f d = true → ¬ v.Prime := by
  intro f
  induction f with
  | zero => intro d h; exact absurd h (by simp [hasDiv])
  | succ f ih =>
    intro d h
    change ((Nat.blt 1 d && Nat.blt d v && Nat.beq (v % d) 0) || hasDiv v f (d + 1)) = true at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      intro hp
      have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3)
      omega
    · exact ih _ h

/-- `v` is not prime: `v < 2` or trial division finds a factor below `322`. -/
noncomputable def npr (v : ℕ) : Bool := Nat.blt v 2 || hasDiv v 320 2

theorem not_prime_of_npr (v : ℕ) (h : npr v = true) : ¬ v.Prime := by
  unfold npr at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.blt_eq] at h
    intro hp
    exact absurd hp.two_le (by omega)
  · exact not_prime_of_hasDiv v 320 2 h

/-- Every block of `c` inside its low `L` digits is non-prime. -/
noncomputable def subsOK (c L : ℕ) : Bool :=
  (List.range L).all fun s => (List.range (L - s)).all fun l => npr (c / 10 ^ s % 10 ^ (l + 1))

theorem subs_sound (c L : ℕ) (h : subsOK c L = true) :
    ∀ s l, 0 < l → s + l ≤ L → ¬ (c / 10 ^ s % 10 ^ l).Prime := by
  intro s l hl hsl
  have h1 := List.all_eq_true.mp h s (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (l - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at h2
  exact not_prime_of_npr _ h2

/-- `v < 2`, or `f` is a proper factor of `v`. -/
noncomputable def facOK (v f : ℕ) : Bool :=
  Nat.blt v 2 || (Nat.blt 1 f && Nat.blt f v && Nat.beq (v % f) 0)

/-- `b` is a Fermat witness for `v`. -/
noncomputable def ferOK (v b : ℕ) : Bool :=
  Nat.blt v (2 ^ 1024) && !Nat.beq (b % v) 0 && !Nat.beq (pm b (v - 1) v) 1

/-- A non-primality certificate: `(true, f)` uses `facOK`, `(false, b)` uses `ferOK`. -/
noncomputable def certOK (v : ℕ) (x : Bool × ℕ) : Bool :=
  (x.1 && facOK v x.2) || (!x.1 && ferOK v x.2)

theorem fac_sound (v f : ℕ) (h : facOK v f = true) : ¬ v.Prime := by
  unfold facOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.blt_eq] at h
    intro hp
    exact absurd hp.two_le (by omega)
  · rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro hp
    have := hp.eq_one_or_self_of_dvd f (Nat.dvd_of_mod_eq_zero h3)
    omega

theorem fer_sound (v b : ℕ) (h : ferOK v b = true) : ¬ v.Prime := by
  unfold ferOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact not_prime_of_fermat v b h1 h2 h3

theorem cert_sound (v : ℕ) (x : Bool × ℕ) (h : certOK v x = true) : ¬ v.Prime := by
  unfold certOK at h
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact fac_sound v x.2 h
  · exact fer_sound v x.2 h

/-- The suffix numbers `(c % 10^j) * 10^k + 1`, `1 ≤ j < L`, with certificates `suf[j-1]`. -/
noncomputable def sufOK (c k L : ℕ) (suf : List (Bool × ℕ)) : Bool :=
  (List.range (L - 1)).all fun j => certOK ((c % 10 ^ (j + 1)) * 10 ^ k + 1) (suf.getD j (true, 0))

theorem suf_sound (c k L : ℕ) (suf : List (Bool × ℕ)) (h : sufOK c k L suf = true) :
    ∀ j, 0 < j → j < L → ¬ ((c % 10 ^ j) * 10 ^ k + 1).Prime := by
  intro j hj hjL
  have h1 := List.all_eq_true.mp h (j - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hj] at h1
  exact cert_sound _ _ h1

/-- The window analysis of `c * 10^k + 1`. -/
theorem windows (c k L : ℕ) (hk : 1 ≤ k)
    (hS : ∀ s l, 0 < l → s + l ≤ L → ¬ (c / 10 ^ s % 10 ^ l).Prime)
    (hU : ∀ j, 0 < j → j < L → ¬ ((c % 10 ^ j) * 10 ^ k + 1).Prime) :
    ∀ i l, 0 < l → i + l ≤ L + k → l < L + k → ¬ ((c * 10 ^ k + 1) / 10 ^ i % 10 ^ l).Prime := by
  intro i l hl hil hln
  have h10 : ∀ t, 0 < 10 ^ t := fun t => by positivity
  have hone : ∀ t, t ≠ 0 → 1 < 10 ^ t := fun t ht => Nat.one_lt_pow ht (by norm_num)
  have hdivk : (c * 10 ^ k + 1) / 10 ^ k = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (h10 k), Nat.div_eq_of_lt (hone k (by omega)),
      zero_add]
  rcases Nat.lt_or_ge i k with hik | hik
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [pow_zero, Nat.div_one]
      rcases Nat.lt_or_ge k l with hkl | hkl
      · have hpow : 10 ^ l = 10 ^ k * 10 ^ (l - k) := by rw [← pow_add]; congr 1; omega
        have hmk : (c * 10 ^ k + 1) % 10 ^ k = 1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hone k (by omega))]
        have hmod : (c * 10 ^ k + 1) % 10 ^ l = (c % 10 ^ (l - k)) * 10 ^ k + 1 := by
          rw [hpow, Nat.mod_mul, hdivk, hmk]
          ring
        rw [hmod]
        exact hU (l - k) (by omega) (by omega)
      · have hsplit : c * 10 ^ k = (c * 10 ^ (k - l)) * 10 ^ l := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
        have hmod : (c * 10 ^ k + 1) % 10 ^ l = 1 := by
          rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (hone l (by omega))]
        rw [hmod]
        exact Nat.not_prime_one
    · have hsplit : c * 10 ^ k = (c * 10 ^ (k - i)) * 10 ^ i := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
      have hq : (c * 10 ^ k + 1) / 10 ^ i = c * 10 ^ (k - i) := by
        rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (h10 i),
          Nat.div_eq_of_lt (hone i (by omega)), zero_add]
      rw [hq]
      intro hp
      have h2 : 2 ∣ c * 10 ^ (k - i) % 10 ^ l := by
        rw [Nat.dvd_mod_iff (dvd_pow (by norm_num : 2 ∣ 10) (by omega))]
        exact Dvd.dvd.mul_left (dvd_pow (by norm_num : 2 ∣ 10) (by omega)) _
      have h5 : 5 ∣ c * 10 ^ (k - i) % 10 ^ l := by
        rw [Nat.dvd_mod_iff (dvd_pow (by norm_num : 5 ∣ 10) (by omega))]
        exact Dvd.dvd.mul_left (dvd_pow (by norm_num : 5 ∣ 10) (by omega)) _
      have e2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
      have e5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h5
      omega
  · have hpow : 10 ^ i = 10 ^ k * 10 ^ (i - k) := by rw [← pow_add]; congr 1; omega
    have hq : (c * 10 ^ k + 1) / 10 ^ i = c / 10 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, hdivk]
    rw [hq]
    exact hS (i - k) l hl (by omega)

theorem digits_length_of (p n : ℕ) (hn : 1 ≤ n) (h1 : 10 ^ (n - 1) ≤ p) (h2 : p < 10 ^ n) :
    (Nat.digits 10 p).length = n := by
  have hp : p ≠ 0 := by
    have : 0 < 10 ^ (n - 1) := by positivity
    omega
  rw [Nat.length_digits 10 p (by norm_num) hp,
    Nat.log_eq_of_pow_le_of_lt_pow h1 (by rwa [Nat.sub_add_cancel hn])]
  omega

/-- The property asked for in `H1`. -/
def Good (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧
  (Nat.digits 10 p).length = n ∧ ∀ i l : ℕ, 0 < l → i + l ≤ n → l < n →
    ¬ (p / 10 ^ i % 10 ^ l).Prime

/-- One table row: `n`, `c`, `k`, `L`, the Lucas base `a`, the factorization of `p - 1`, and the
suffix certificates. -/
structure Row where
  n : ℕ
  c : ℕ
  k : ℕ
  L : ℕ
  a : ℕ
  fs : List (ℕ × ℕ)
  suf : List (Bool × ℕ)


/-- The primes occurring in the factorizations of the `p - 1`. -/
def PR : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 101, 103, 107, 109, 113, 131, 151, 167, 211, 223, 229, 233, 241, 277, 281, 283, 311, 347, 353, 373, 503, 619, 739, 811, 829, 1013, 1061, 1151, 1171, 1187, 1747, 2003, 2423, 3203, 5333]

theorem PR_prime : ∀ q ∈ PR, q.Prime := by
  intro q hq
  simp only [PR, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Lucas certificate check for `p`. -/
noncomputable def lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.ble 2 p && Nat.blt p (2 ^ 1024) && Nat.beq (fs.map fun x => x.1 ^ x.2).prod (p - 1) &&
    fs.all (fun x => PR.any fun q => Nat.beq q x.1) && Nat.beq (pm a (p - 1) p) 1 &&
    fs.all (fun x => !Nat.beq (pm a ((p - 1) / x.1) p) 1)

theorem lucas_sound (p a : ℕ) (fs : List (ℕ × ℕ)) (h : lucasOK p a fs = true) : p.Prime := by
  unfold lucasOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [Nat.ble_eq] at h1
  rw [Nat.blt_eq] at h2
  rw [Nat.beq_eq] at h3
  refine prime_of_lucas p a fs h1 h2 h3 ?_ h5 h6
  intro x hx
  obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp (List.all_eq_true.mp h4 x hx)
  rw [← Nat.eq_of_beq_eq_true hqe]
  exact PR_prime q hq

/-- The full check of one row. -/
noncomputable def rowOK (r : Row) : Bool :=
  Nat.beq r.n (r.L + r.k) && Nat.ble 1 r.k && subsOK r.c r.L && sufOK r.c r.k r.L r.suf &&
    lucasOK (r.c * 10 ^ r.k + 1) r.a r.fs &&
    (Nat.ble (10 ^ (r.n - 1)) (r.c * 10 ^ r.k + 1) && Nat.blt (r.c * 10 ^ r.k + 1) (10 ^ r.n))

theorem row_sound (r : Row) (h : rowOK r = true) : Good r.n := by
  unfold rowOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hk⟩, hS⟩, hU⟩, hL⟩, hd1, hd2⟩ := h
  rw [Nat.beq_eq] at hn
  rw [Nat.ble_eq] at hk hd1
  rw [Nat.blt_eq] at hd2
  refine ⟨r.c * 10 ^ r.k + 1, lucas_sound _ _ _ hL, digits_length_of _ _ (by omega) hd1 hd2, ?_⟩
  rw [hn]
  exact windows r.c r.k r.L hk (subs_sound _ _ hS) (suf_sound _ _ _ _ hU)

/-- A block of rows covering `lo ≤ n < lo + m`, all passing the check. -/
noncomputable def chunkOK (t : List Row) (lo m : ℕ) : Bool :=
  (List.range m).all (fun j => t.any fun r => Nat.beq r.n (lo + j)) && t.all rowOK

theorem chunk_sound (t : List Row) (lo m : ℕ) (h : chunkOK t lo m = true) :
    ∀ n, lo ≤ n → n < lo + m → Good n := by
  intro n h1 h2
  unfold chunkOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, hok⟩ := h
  obtain ⟨r, hr, hrn⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp hc (n - lo) (List.mem_range.mpr (by omega)))
  have hg := row_sound r (List.all_eq_true.mp hok r hr)
  rwa [Nat.eq_of_beq_eq_true hrn, Nat.add_sub_cancel' h1] at hg


/-- Rows for `2 ≤ n ≤ 78`. -/
def T1 : List Row := [
  ⟨2, 1, 1, 1, 2, [(2, 1), (5, 1)], []⟩,
  ⟨3, 1, 2, 1, 2, [(2, 2), (5, 2)], []⟩,
  ⟨4, 4, 3, 1, 3, [(2, 5), (5, 3)], []⟩,
  ⟨5, 9, 4, 1, 13, [(2, 4), (3, 2), (5, 4)], []⟩,
  ⟨6, 9, 5, 1, 23, [(2, 5), (3, 2), (5, 5)], []⟩,
  ⟨7, 66, 5, 2, 13, [(2, 6), (3, 1), (5, 5), (11, 1)], [(true, 19)]⟩,
  ⟨8, 81, 6, 2, 14, [(2, 6), (3, 4), (5, 6)], [(true, 101)]⟩,
  ⟨9, 6, 8, 1, 11, [(2, 9), (3, 1), (5, 8)], []⟩,
  ⟨10, 6, 9, 1, 19, [(2, 10), (3, 1), (5, 9)], []⟩,
  ⟨11, 18, 9, 2, 19, [(2, 10), (3, 2), (5, 9)], [(true, 3)]⟩,
  ⟨12, 49, 10, 2, 3, [(2, 10), (5, 10), (7, 2)], [(true, 113)]⟩,
  ⟨13, 48, 11, 2, 19, [(2, 15), (3, 1), (5, 11)], [(true, 3)]⟩,
  ⟨14, 4, 13, 1, 3, [(2, 15), (5, 13)], []⟩,
  ⟨15, 106, 12, 3, 3, [(2, 13), (5, 12), (53, 1)], [(true, 7), (true, 7)]⟩,
  ⟨16, 6, 15, 1, 17, [(2, 16), (3, 1), (5, 15)], []⟩,
  ⟨17, 69, 15, 2, 38, [(2, 15), (3, 1), (5, 15), (23, 1)], [(true, 23)]⟩,
  ⟨18, 94, 16, 2, 3, [(2, 17), (5, 16), (47, 1)], [(true, 13)]⟩,
  ⟨19, 69, 17, 2, 14, [(2, 17), (3, 1), (5, 17), (23, 1)], [(true, 19)]⟩,
  ⟨20, 16, 18, 2, 3, [(2, 22), (5, 18)], [(true, 7)]⟩,
  ⟨21, 6, 20, 1, 7, [(2, 21), (3, 1), (5, 20)], []⟩,
  ⟨22, 99, 20, 2, 13, [(2, 20), (3, 2), (5, 20), (11, 1)], [(false, 2)]⟩,
  ⟨23, 9, 22, 1, 11, [(2, 22), (3, 2), (5, 22)], []⟩,
  ⟨24, 688, 21, 3, 3, [(2, 25), (5, 21), (43, 1)], [(true, 3), (true, 83)]⟩,
  ⟨25, 96, 23, 2, 13, [(2, 28), (3, 1), (5, 23)], [(true, 19)]⟩,
  ⟨26, 99, 24, 2, 23, [(2, 24), (3, 2), (5, 24), (11, 1)], [(true, 1277)]⟩,
  ⟨27, 6, 26, 1, 11, [(2, 27), (3, 1), (5, 26)], []⟩,
  ⟨28, 9, 27, 1, 13, [(2, 27), (3, 2), (5, 27)], []⟩,
  ⟨29, 408, 26, 3, 11, [(2, 29), (3, 1), (5, 26), (17, 1)], [(true, 3), (true, 3)]⟩,
  ⟨30, 994, 27, 3, 3, [(2, 28), (5, 27), (7, 1), (71, 1)], [(true, 797), (true, 1019)]⟩,
  ⟨31, 448, 28, 3, 6, [(2, 34), (5, 28), (7, 1)], [(true, 3), (true, 37)]⟩,
  ⟨32, 66, 30, 2, 26, [(2, 31), (3, 1), (5, 30), (11, 1)], [(true, 7)]⟩,
  ⟨33, 84, 31, 2, 17, [(2, 33), (3, 1), (5, 31), (7, 1)], [(true, 41)]⟩,
  ⟨34, 186, 31, 3, 7, [(2, 32), (3, 1), (5, 31), (31, 1)], [(true, 1051), (true, 3)]⟩,
  ⟨35, 81, 33, 2, 17, [(2, 33), (3, 4), (5, 33)], [(true, 7)]⟩,
  ⟨36, 49, 34, 2, 6, [(2, 34), (5, 34), (7, 2)], [(true, 17)]⟩,
  ⟨37, 9, 36, 1, 11, [(2, 36), (3, 2), (5, 36)], []⟩,
  ⟨38, 16, 36, 2, 3, [(2, 40), (5, 36)], [(true, 7)]⟩,
  ⟨39, 6, 38, 1, 7, [(2, 39), (3, 1), (5, 38)], []⟩,
  ⟨40, 868, 37, 3, 11, [(2, 39), (5, 37), (7, 1), (31, 1)], [(true, 3), (true, 3)]⟩,
  ⟨41, 468, 38, 3, 11, [(2, 40), (3, 2), (5, 38), (13, 1)], [(true, 3), (true, 3)]⟩,
  ⟨42, 816, 39, 3, 11, [(2, 43), (3, 1), (5, 39), (17, 1)], [(true, 2179), (true, 127)]⟩,
  ⟨43, 996, 40, 3, 29, [(2, 42), (3, 1), (5, 40), (83, 1)], [(true, 31), (true, 7)]⟩,
  ⟨44, 904, 41, 3, 3, [(2, 44), (5, 41), (113, 1)], [(true, 7), (true, 7)]⟩,
  ⟨45, 94, 43, 2, 3, [(2, 44), (5, 43), (47, 1)], [(true, 379)]⟩,
  ⟨46, 6, 45, 1, 13, [(2, 46), (3, 1), (5, 45)], []⟩,
  ⟨47, 1846, 43, 4, 3, [(2, 44), (5, 43), (13, 1), (71, 1)], [(true, 13997), (false, 2), (true, 857)]⟩,
  ⟨48, 801, 45, 3, 7, [(2, 45), (3, 2), (5, 45), (89, 1)], [(true, 7), (true, 7)]⟩,
  ⟨49, 904, 46, 3, 3, [(2, 49), (5, 46), (113, 1)], [(true, 13), (true, 13)]⟩,
  ⟨50, 468, 47, 3, 11, [(2, 49), (3, 2), (5, 47), (13, 1)], [(true, 3), (true, 3)]⟩,
  ⟨51, 46, 49, 2, 3, [(2, 50), (5, 49), (23, 1)], [(true, 23)]⟩,
  ⟨52, 444, 49, 3, 11, [(2, 51), (3, 1), (5, 49), (37, 1)], [(true, 6047), (true, 3)]⟩,
  ⟨53, 466, 50, 3, 3, [(2, 51), (5, 50), (233, 1)], [(true, 53), (true, 7)]⟩,
  ⟨54, 49, 52, 2, 3, [(2, 52), (5, 52), (7, 2)], [(false, 2)]⟩,
  ⟨55, 696, 52, 3, 17, [(2, 55), (3, 1), (5, 52), (29, 1)], [(true, 71983), (true, 7)]⟩,
  ⟨56, 604, 53, 3, 3, [(2, 55), (5, 53), (151, 1)], [(true, 7), (true, 7)]⟩,
  ⟨57, 18, 55, 2, 7, [(2, 56), (3, 2), (5, 55)], [(true, 3)]⟩,
  ⟨58, 9, 57, 1, 7, [(2, 57), (3, 2), (5, 57)], []⟩,
  ⟨59, 498, 56, 3, 7, [(2, 57), (3, 1), (5, 56), (83, 1)], [(true, 3), (true, 3)]⟩,
  ⟨60, 16, 58, 2, 3, [(2, 62), (5, 58)], [(false, 2)]⟩,
  ⟨61, 969, 58, 3, 7, [(2, 58), (3, 1), (5, 58), (17, 1), (19, 1)], [(false, 2), (true, 13)]⟩,
  ⟨62, 66, 60, 2, 13, [(2, 61), (3, 1), (5, 60), (11, 1)], [(true, 7)]⟩,
  ⟨63, 9, 62, 1, 7, [(2, 62), (3, 2), (5, 62)], []⟩,
  ⟨64, 108, 61, 3, 7, [(2, 63), (3, 3), (5, 61)], [(true, 3), (true, 3)]⟩,
  ⟨65, 1666, 61, 4, 3, [(2, 62), (5, 61), (7, 2), (17, 1)], [(true, 61), (true, 107), (true, 17)]⟩,
  ⟨66, 6, 65, 1, 7, [(2, 66), (3, 1), (5, 65)], []⟩,
  ⟨67, 808, 64, 3, 6, [(2, 67), (5, 64), (101, 1)], [(true, 3), (true, 3)]⟩,
  ⟨68, 808, 65, 3, 6, [(2, 68), (5, 65), (101, 1)], [(true, 3), (true, 3)]⟩,
  ⟨69, 498, 66, 3, 19, [(2, 67), (3, 1), (5, 66), (83, 1)], [(true, 3), (true, 3)]⟩,
  ⟨70, 16, 68, 2, 3, [(2, 72), (5, 68)], [(false, 2)]⟩,
  ⟨71, 1006, 67, 4, 3, [(2, 68), (5, 67), (503, 1)], [(true, 17), (true, 17), (true, 17)]⟩,
  ⟨72, 1848, 68, 4, 13, [(2, 71), (3, 1), (5, 68), (7, 1), (11, 1)], [(true, 3), (false, 2), (true, 3)]⟩,
  ⟨73, 49, 71, 2, 3, [(2, 71), (5, 71), (7, 2)], [(true, 19)]⟩,
  ⟨74, 99, 72, 2, 58, [(2, 72), (3, 2), (5, 72), (11, 1)], [(true, 29)]⟩,
  ⟨75, 1048, 71, 4, 3, [(2, 74), (5, 71), (131, 1)], [(true, 3), (true, 43), (true, 43)]⟩,
  ⟨76, 444, 73, 3, 13, [(2, 75), (3, 1), (5, 73), (37, 1)], [(true, 383), (true, 3)]⟩,
  ⟨77, 4968, 73, 4, 13, [(2, 76), (3, 3), (5, 73), (23, 1)], [(true, 3), (true, 3), (true, 3)]⟩,
  ⟨78, 699, 75, 3, 17, [(2, 75), (3, 1), (5, 75), (233, 1)], [(true, 761), (true, 7)]⟩
]

theorem C1 : chunkOK T1 2 77 = true := by decide +kernel

/-- Rows for `79 ≤ n ≤ 115`. -/
def T2 : List Row := [
  ⟨79, 9, 78, 1, 7, [(2, 78), (3, 2), (5, 78)], []⟩,
  ⟨80, 16, 78, 2, 6, [(2, 82), (5, 78)], [(true, 7)]⟩,
  ⟨81, 46, 79, 2, 3, [(2, 80), (5, 79), (23, 1)], [(false, 2)]⟩,
  ⟨82, 69, 80, 2, 14, [(2, 80), (3, 1), (5, 80), (23, 1)], [(true, 53)]⟩,
  ⟨83, 9108, 79, 4, 31, [(2, 81), (3, 2), (5, 79), (11, 1), (23, 1)], [(true, 3), (true, 3), (true, 29)]⟩,
  ⟨84, 88, 82, 2, 3, [(2, 85), (5, 82), (11, 1)], [(true, 3)]⟩,
  ⟨85, 1686, 81, 4, 13, [(2, 82), (3, 1), (5, 81), (281, 1)], [(false, 2), (true, 3), (true, 3)]⟩,
  ⟨86, 16, 84, 2, 3, [(2, 88), (5, 84)], [(true, 7)]⟩,
  ⟨87, 484, 84, 3, 3, [(2, 86), (5, 84), (11, 2)], [(true, 17), (true, 19)]⟩,
  ⟨88, 964, 85, 3, 3, [(2, 87), (5, 85), (241, 1)], [(true, 53), (true, 2939)]⟩,
  ⟨89, 694, 86, 3, 3, [(2, 87), (5, 86), (347, 1)], [(true, 41), (true, 7)]⟩,
  ⟨90, 868, 87, 3, 3, [(2, 89), (5, 87), (7, 1), (31, 1)], [(true, 3), (true, 3)]⟩,
  ⟨91, 184, 88, 3, 13, [(2, 91), (5, 88), (23, 1)], [(true, 13), (false, 2)]⟩,
  ⟨92, 4644, 88, 4, 14, [(2, 90), (3, 3), (5, 88), (43, 1)], [(true, 13), (true, 3), (true, 3)]⟩,
  ⟨93, 69, 91, 2, 7, [(2, 91), (3, 1), (5, 91), (23, 1)], [(true, 7)]⟩,
  ⟨94, 6099, 90, 4, 11, [(2, 90), (3, 1), (5, 90), (19, 1), (107, 1)], [(true, 1913), (true, 72109), (true, 72109)]⟩,
  ⟨95, 168, 92, 3, 39, [(2, 95), (3, 1), (5, 92), (7, 1)], [(true, 3), (true, 3)]⟩,
  ⟨96, 16, 94, 2, 6, [(2, 98), (5, 94)], [(true, 1229)]⟩,
  ⟨97, 1804, 93, 4, 6, [(2, 95), (5, 93), (11, 1), (41, 1)], [(true, 127), (true, 127), (true, 11)]⟩,
  ⟨98, 94, 96, 2, 3, [(2, 97), (5, 96), (47, 1)], [(true, 41)]⟩,
  ⟨99, 466, 96, 3, 7, [(2, 97), (5, 96), (233, 1)], [(true, 7), (false, 2)]⟩,
  ⟨100, 84, 98, 2, 17, [(2, 100), (3, 1), (5, 98), (7, 1)], [(true, 53)]⟩,
  ⟨101, 88, 99, 2, 6, [(2, 102), (5, 99), (11, 1)], [(true, 3)]⟩,
  ⟨102, 1698, 98, 4, 13, [(2, 99), (3, 1), (5, 98), (283, 1)], [(true, 3), (true, 3), (true, 3)]⟩,
  ⟨103, 484, 100, 3, 3, [(2, 102), (5, 100), (11, 2)], [(true, 13), (true, 3733)]⟩,
  ⟨104, 604, 101, 3, 6, [(2, 103), (5, 101), (151, 1)], [(true, 7), (true, 7)]⟩,
  ⟨105, 1848, 101, 4, 34, [(2, 104), (3, 1), (5, 101), (7, 1), (11, 1)], [(true, 3), (true, 17), (true, 3)]⟩,
  ⟨106, 84, 104, 2, 19, [(2, 106), (3, 1), (5, 104), (7, 1)], [(true, 29)]⟩,
  ⟨107, 88, 105, 2, 3, [(2, 108), (5, 105), (11, 1)], [(true, 3)]⟩,
  ⟨108, 88, 106, 2, 3, [(2, 109), (5, 106), (11, 1)], [(true, 3)]⟩,
  ⟨109, 48, 107, 2, 19, [(2, 111), (3, 1), (5, 107)], [(true, 3)]⟩,
  ⟨110, 964, 107, 3, 15, [(2, 109), (5, 107), (241, 1)], [(true, 7), (true, 37)]⟩,
  ⟨111, 1008, 107, 4, 29, [(2, 111), (3, 2), (5, 107), (7, 1)], [(true, 3), (true, 3), (true, 3)]⟩,
  ⟨112, 1681, 108, 4, 3, [(2, 108), (5, 108), (41, 2)], [(true, 73), (true, 17), (true, 11)]⟩,
  ⟨113, 6, 112, 1, 17, [(2, 113), (3, 1), (5, 112)], []⟩,
  ⟨114, 649, 111, 3, 3, [(2, 111), (5, 111), (11, 1), (59, 1)], [(true, 89), (true, 19)]⟩,
  ⟨115, 9496, 111, 4, 3, [(2, 114), (5, 111), (1187, 1)], [(true, 317), (false, 2), (true, 11)]⟩
]

theorem C2 : chunkOK T2 79 37 = true := by decide +kernel

/-- Rows for `116 ≤ n ≤ 142`. -/
def T3 : List Row := [
  ⟨116, 609, 113, 3, 17, [(2, 113), (3, 1), (5, 113), (7, 1), (29, 1)], [(true, 22699), (true, 22699)]⟩,
  ⟨117, 6468, 113, 4, 67, [(2, 115), (3, 1), (5, 113), (7, 2), (11, 1)], [(true, 3), (true, 3), (true, 127)]⟩,
  ⟨118, 948, 115, 3, 7, [(2, 117), (3, 1), (5, 115), (79, 1)], [(true, 3), (true, 13)]⟩,
  ⟨119, 46, 117, 2, 3, [(2, 118), (5, 117), (23, 1)], [(true, 19249)]⟩,
  ⟨120, 1464, 116, 4, 13, [(2, 119), (3, 1), (5, 116), (61, 1)], [(true, 17), (true, 29), (true, 3)]⟩,
  ⟨121, 699, 118, 3, 19, [(2, 118), (3, 1), (5, 118), (233, 1)], [(false, 2), (true, 71)]⟩,
  ⟨122, 106, 119, 3, 3, [(2, 120), (5, 119), (53, 1)], [(false, 2), (false, 2)]⟩,
  ⟨123, 64, 121, 2, 3, [(2, 127), (5, 121)], [(true, 41)]⟩,
  ⟨124, 609, 121, 3, 13, [(2, 121), (3, 1), (5, 121), (7, 1), (29, 1)], [(true, 7), (true, 7)]⟩,
  ⟨125, 1666, 121, 4, 6, [(2, 122), (5, 121), (7, 2), (17, 1)], [(true, 61), (true, 29), (false, 2)]⟩,
  ⟨126, 1888, 122, 4, 3, [(2, 127), (5, 122), (59, 1)], [(true, 3), (true, 13), (false, 2)]⟩,
  ⟨127, 4644, 123, 4, 7, [(2, 125), (3, 3), (5, 123), (43, 1)], [(false, 2), (true, 3), (true, 3)]⟩,
  ⟨128, 10444, 123, 5, 3, [(2, 125), (5, 123), (7, 1), (373, 1)], [(false, 2), (true, 3), (true, 19), (true, 19)]⟩,
  ⟨129, 1648, 125, 4, 6, [(2, 129), (5, 125), (103, 1)], [(true, 3), (false, 2), (true, 7)]⟩,
  ⟨130, 48, 128, 2, 14, [(2, 132), (3, 1), (5, 128)], [(true, 3)]⟩,
  ⟨131, 996, 128, 3, 7, [(2, 130), (3, 1), (5, 128), (83, 1)], [(true, 53), (true, 29)]⟩,
  ⟨132, 996, 129, 3, 7, [(2, 131), (3, 1), (5, 129), (83, 1)], [(true, 46441), (true, 53)]⟩,
  ⟨133, 6988, 129, 4, 3, [(2, 131), (5, 129), (1747, 1)], [(true, 3), (true, 2069), (true, 7)]⟩,
  ⟨134, 1864, 130, 4, 3, [(2, 133), (5, 130), (233, 1)], [(true, 13), (true, 1049), (true, 29)]⟩,
  ⟨135, 4068, 131, 4, 7, [(2, 133), (3, 2), (5, 131), (113, 1)], [(true, 3), (true, 3), (true, 3)]⟩,
  ⟨136, 484, 133, 3, 3, [(2, 135), (5, 133), (11, 2)], [(false, 2), (false, 2)]⟩,
  ⟨137, 469, 134, 3, 3, [(2, 134), (5, 134), (7, 1), (67, 1)], [(true, 181), (true, 67)]⟩,
  ⟨138, 94, 136, 2, 3, [(2, 137), (5, 136), (47, 1)], [(true, 13)]⟩,
  ⟨139, 844, 136, 3, 3, [(2, 138), (5, 136), (211, 1)], [(true, 13), (true, 3)]⟩,
  ⟨140, 864, 137, 3, 19, [(2, 142), (3, 3), (5, 137)], [(true, 7), (true, 37)]⟩,
  ⟨141, 8868, 137, 4, 7, [(2, 139), (3, 1), (5, 137), (739, 1)], [(true, 3), (true, 3), (true, 16633)]⟩,
  ⟨142, 904, 139, 3, 3, [(2, 142), (5, 139), (113, 1)], [(true, 641), (true, 641)]⟩
]

theorem C3 : chunkOK T3 116 27 = true := by decide +kernel

/-- Rows for `143 ≤ n ≤ 166`. -/
def T4 : List Row := [
  ⟨143, 81, 141, 2, 11, [(2, 141), (3, 4), (5, 141)], [(true, 7)]⟩,
  ⟨144, 949, 141, 3, 3, [(2, 141), (5, 141), (13, 1), (73, 1)], [(false, 2), (true, 373)]⟩,
  ⟨145, 468, 142, 3, 11, [(2, 144), (3, 2), (5, 142), (13, 1)], [(true, 3), (true, 3)]⟩,
  ⟨146, 916, 143, 3, 3, [(2, 145), (5, 143), (229, 1)], [(false, 2), (true, 13)]⟩,
  ⟨147, 96, 145, 2, 29, [(2, 150), (3, 1), (5, 145)], [(true, 31)]⟩,
  ⟨148, 6069, 144, 4, 31, [(2, 144), (3, 1), (5, 144), (7, 1), (17, 2)], [(true, 2237), (true, 7), (true, 7)]⟩,
  ⟨149, 88, 147, 2, 3, [(2, 150), (5, 147), (11, 1)], [(true, 3)]⟩,
  ⟨150, 1866, 146, 4, 19, [(2, 147), (3, 1), (5, 146), (311, 1)], [(true, 59), (true, 7), (true, 3)]⟩,
  ⟨151, 918, 148, 3, 14, [(2, 149), (3, 3), (5, 148), (17, 1)], [(true, 3), (true, 379)]⟩,
  ⟨152, 16, 150, 2, 3, [(2, 154), (5, 150)], [(true, 7)]⟩,
  ⟨153, 1006, 149, 4, 3, [(2, 150), (5, 149), (503, 1)], [(true, 19), (true, 19), (true, 19)]⟩,
  ⟨154, 106, 151, 3, 3, [(2, 152), (5, 151), (53, 1)], [(true, 139), (true, 139)]⟩,
  ⟨155, 91, 153, 2, 15, [(2, 153), (5, 153), (7, 1), (13, 1)], [(true, 7)]⟩,
  ⟨156, 906, 153, 3, 7, [(2, 154), (3, 1), (5, 153), (151, 1)], [(true, 21617), (true, 21617)]⟩,
  ⟨157, 906, 154, 3, 7, [(2, 155), (3, 1), (5, 154), (151, 1)], [(true, 53), (true, 53)]⟩,
  ⟨158, 981, 155, 3, 7, [(2, 155), (3, 2), (5, 155), (109, 1)], [(true, 11), (true, 7)]⟩,
  ⟨159, 969, 156, 3, 11, [(2, 156), (3, 1), (5, 156), (17, 1), (19, 1)], [(true, 29), (true, 7)]⟩,
  ⟨160, 6001, 156, 4, 3, [(2, 156), (5, 156), (17, 1), (353, 1)], [(true, 73), (true, 73), (true, 73)]⟩,
  ⟨161, 4008, 157, 4, 7, [(2, 160), (3, 1), (5, 157), (167, 1)], [(true, 3), (true, 3), (true, 3)]⟩,
  ⟨162, 10666, 157, 5, 3, [(2, 158), (5, 157), (5333, 1)], [(true, 83), (true, 41), (true, 17), (true, 17)]⟩,
  ⟨163, 8488, 159, 4, 3, [(2, 162), (5, 159), (1061, 1)], [(true, 3), (true, 43), (true, 3)]⟩,
  ⟨164, 1864, 160, 4, 3, [(2, 163), (5, 160), (233, 1)], [(true, 13), (true, 197), (true, 89209)]⟩,
  ⟨165, 6004, 161, 4, 3, [(2, 163), (5, 161), (19, 1), (79, 1)], [(true, 7), (true, 7), (true, 7)]⟩,
  ⟨166, 864, 163, 3, 17, [(2, 168), (3, 3), (5, 163)], [(true, 53), (true, 41)]⟩
]

theorem C4 : chunkOK T4 143 24 = true := by decide +kernel

/-- Rows for `167 ≤ n ≤ 185`. -/
def T5 : List Row := [
  ⟨167, 6664, 163, 4, 6, [(2, 166), (5, 163), (7, 2), (17, 1)], [(true, 53), (true, 41), (true, 3881)]⟩,
  ⟨168, 8008, 164, 4, 3, [(2, 167), (5, 164), (7, 1), (11, 1), (13, 1)], [(true, 3), (true, 3), (true, 3)]⟩,
  ⟨169, 4081, 165, 4, 3, [(2, 165), (5, 165), (7, 1), (11, 1), (53, 1)], [(true, 7), (true, 41), (true, 41)]⟩,
  ⟨170, 664, 167, 3, 7, [(2, 170), (5, 167), (83, 1)], [(true, 7), (true, 37)]⟩,
  ⟨171, 4684, 167, 4, 3, [(2, 169), (5, 167), (1171, 1)], [(true, 7), (true, 31), (true, 337)]⟩,
  ⟨172, 649, 169, 3, 15, [(2, 169), (5, 169), (11, 1), (59, 1)], [(true, 7), (true, 33053)]⟩,
  ⟨173, 669, 170, 3, 19, [(2, 170), (3, 1), (5, 170), (223, 1)], [(false, 2), (false, 2)]⟩,
  ⟨174, 4888, 170, 4, 3, [(2, 173), (5, 170), (13, 1), (47, 1)], [(true, 3), (true, 13), (true, 317)]⟩,
  ⟨175, 664, 172, 3, 3, [(2, 175), (5, 172), (83, 1)], [(true, 13), (true, 17)]⟩,
  ⟨176, 8694, 172, 4, 26, [(2, 173), (3, 3), (5, 172), (7, 1), (23, 1)], [(true, 13), (true, 109), (false, 2)]⟩,
  ⟨177, 6669, 173, 4, 7, [(2, 173), (3, 3), (5, 173), (13, 1), (19, 1)], [(true, 263), (true, 181), (true, 7)]⟩,
  ⟨178, 69, 176, 2, 7, [(2, 176), (3, 1), (5, 176), (23, 1)], [(false, 2)]⟩,
  ⟨179, 999, 176, 3, 22, [(2, 176), (3, 3), (5, 176), (37, 1)], [(false, 2), (true, 56989)]⟩,
  ⟨180, 16, 178, 2, 3, [(2, 182), (5, 178)], [(true, 223)]⟩,
  ⟨181, 9408, 177, 4, 17, [(2, 183), (3, 1), (5, 177), (7, 2)], [(true, 3), (true, 3), (true, 11)]⟩,
  ⟨182, 49, 180, 2, 3, [(2, 180), (5, 180), (7, 2)], [(true, 197)]⟩,
  ⟨183, 1848, 179, 4, 29, [(2, 182), (3, 1), (5, 179), (7, 1), (11, 1)], [(true, 3), (true, 23), (true, 3)]⟩,
  ⟨184, 6669, 180, 4, 7, [(2, 180), (3, 3), (5, 180), (13, 1), (19, 1)], [(true, 197), (true, 7), (true, 47)]⟩,
  ⟨185, 664, 182, 3, 3, [(2, 185), (5, 182), (83, 1)], [(false, 2), (true, 37)]⟩
]

theorem C5 : chunkOK T5 167 19 = true := by decide +kernel

/-- Rows for `186 ≤ n ≤ 205`. -/
def T6 : List Row := [
  ⟨186, 444, 183, 3, 7, [(2, 185), (3, 1), (5, 183), (37, 1)], [(false, 2), (true, 3)]⟩,
  ⟨187, 864, 184, 3, 7, [(2, 189), (3, 3), (5, 184)], [(true, 13), (true, 4909)]⟩,
  ⟨188, 684, 185, 3, 11, [(2, 187), (3, 2), (5, 185), (19, 1)], [(true, 7), (true, 191)]⟩,
  ⟨189, 448, 186, 3, 3, [(2, 192), (5, 186), (7, 1)], [(true, 3), (true, 7)]⟩,
  ⟨190, 664, 187, 3, 3, [(2, 190), (5, 187), (83, 1)], [(true, 173), (true, 331)]⟩,
  ⟨191, 964, 188, 3, 3, [(2, 190), (5, 188), (241, 1)], [(true, 29), (true, 17)]⟩,
  ⟨192, 16, 190, 2, 3, [(2, 194), (5, 190)], [(true, 31)]⟩,
  ⟨193, 4906, 189, 4, 3, [(2, 190), (5, 189), (11, 1), (223, 1)], [(true, 42589), (true, 42589), (true, 5107)]⟩,
  ⟨194, 486, 191, 3, 11, [(2, 192), (3, 5), (5, 191)], [(false, 2), (true, 3)]⟩,
  ⟨195, 999, 192, 3, 7, [(2, 192), (3, 3), (5, 192), (37, 1)], [(true, 1109), (true, 163)]⟩,
  ⟨196, 1848, 192, 4, 23, [(2, 195), (3, 1), (5, 192), (7, 1), (11, 1)], [(true, 3), (true, 7), (true, 3)]⟩,
  ⟨197, 909, 194, 3, 14, [(2, 194), (3, 2), (5, 194), (101, 1)], [(true, 17), (true, 17)]⟩,
  ⟨198, 9948, 194, 4, 7, [(2, 196), (3, 1), (5, 194), (829, 1)], [(true, 3), (true, 109), (true, 7)]⟩,
  ⟨199, 1488, 195, 4, 13, [(2, 199), (3, 1), (5, 195), (31, 1)], [(true, 3), (true, 173), (true, 3)]⟩,
  ⟨200, 9904, 196, 4, 3, [(2, 200), (5, 196), (619, 1)], [(true, 13), (true, 13), (true, 131)]⟩,
  ⟨201, 106, 198, 3, 3, [(2, 199), (5, 198), (53, 1)], [(true, 7), (true, 7)]⟩,
  ⟨202, 9, 201, 1, 13, [(2, 201), (3, 2), (5, 201)], []⟩,
  ⟨203, 169, 200, 3, 7, [(2, 200), (5, 200), (13, 2)], [(true, 15173), (true, 17)]⟩,
  ⟨204, 1864, 200, 4, 3, [(2, 203), (5, 200), (233, 1)], [(true, 31541), (true, 29), (true, 7)]⟩,
  ⟨205, 1008, 201, 4, 26, [(2, 205), (3, 2), (5, 201), (7, 1)], [(true, 3), (true, 3), (true, 3)]⟩
]

theorem C6 : chunkOK T6 186 20 = true := by decide +kernel

/-- Rows for `206 ≤ n ≤ 221`. -/
def T7 : List Row := [
  ⟨206, 4846, 202, 4, 6, [(2, 203), (5, 202), (2423, 1)], [(false, 2), (false, 2), (true, 11)]⟩,
  ⟨207, 6448, 203, 4, 3, [(2, 207), (5, 203), (13, 1), (31, 1)], [(true, 3), (true, 11587), (true, 73)]⟩,
  ⟨208, 4866, 204, 4, 13, [(2, 205), (3, 1), (5, 204), (811, 1)], [(true, 7), (false, 2), (true, 3)]⟩,
  ⟨209, 916, 206, 3, 3, [(2, 208), (5, 206), (229, 1)], [(true, 53), (false, 2)]⟩,
  ⟨210, 1888, 206, 4, 3, [(2, 211), (5, 206), (59, 1)], [(true, 3), (true, 13), (true, 83)]⟩,
  ⟨211, 6069, 207, 4, 29, [(2, 207), (3, 1), (5, 207), (7, 1), (17, 2)], [(false, 2), (true, 79), (true, 79)]⟩,
  ⟨212, 609, 209, 3, 13, [(2, 209), (3, 1), (5, 209), (7, 1), (29, 1)], [(false, 2), (false, 2)]⟩,
  ⟨213, 1648, 209, 4, 6, [(2, 213), (5, 209), (103, 1)], [(true, 3), (true, 10039), (true, 7)]⟩,
  ⟨214, 904, 211, 3, 3, [(2, 214), (5, 211), (113, 1)], [(true, 41), (true, 41)]⟩,
  ⟨215, 8104, 211, 4, 3, [(2, 214), (5, 211), (1013, 1)], [(true, 41), (true, 41), (true, 3)]⟩,
  ⟨216, 696, 213, 3, 7, [(2, 216), (3, 1), (5, 213), (29, 1)], [(true, 887), (true, 79)]⟩,
  ⟨217, 918, 214, 3, 7, [(2, 215), (3, 3), (5, 214), (17, 1)], [(true, 3), (true, 16427)]⟩,
  ⟨218, 909, 215, 3, 14, [(2, 215), (3, 2), (5, 215), (101, 1)], [(true, 19), (true, 19)]⟩,
  ⟨219, 6406, 215, 4, 3, [(2, 216), (5, 215), (3203, 1)], [(true, 27743), (true, 27743), (true, 13)]⟩,
  ⟨220, 4986, 216, 4, 7, [(2, 217), (3, 2), (5, 216), (277, 1)], [(true, 7), (true, 3), (true, 3)]⟩,
  ⟨221, 646, 218, 3, 3, [(2, 219), (5, 218), (17, 1), (19, 1)], [(true, 773), (true, 797)]⟩
]

theorem C7 : chunkOK T7 206 16 = true := by decide +kernel

/-- Rows for `222 ≤ n ≤ 234`. -/
def T8 : List Row := [
  ⟨222, 4006, 218, 4, 3, [(2, 219), (5, 218), (2003, 1)], [(true, 773), (true, 773), (true, 773)]⟩,
  ⟨223, 6906, 219, 4, 19, [(2, 220), (3, 1), (5, 219), (1151, 1)], [(true, 53), (true, 53), (true, 3083)]⟩,
  ⟨224, 486, 221, 3, 13, [(2, 222), (3, 5), (5, 221)], [(true, 19), (true, 3)]⟩,
  ⟨225, 84, 223, 2, 29, [(2, 225), (3, 1), (5, 223), (7, 1)], [(false, 2)]⟩,
  ⟨226, 81, 224, 2, 19, [(2, 224), (3, 4), (5, 224)], [(true, 19841)]⟩,
  ⟨227, 1666, 223, 4, 3, [(2, 224), (5, 223), (7, 2), (17, 1)], [(true, 42023), (false, 2), (false, 2)]⟩,
  ⟨228, 849, 225, 3, 7, [(2, 225), (3, 1), (5, 225), (283, 1)], [(false, 2), (false, 2)]⟩,
  ⟨229, 169, 226, 3, 3, [(2, 226), (5, 226), (13, 2)], [(true, 17), (true, 13)]⟩,
  ⟨230, 4, 229, 1, 3, [(2, 231), (5, 229)], []⟩,
  ⟨231, 4846, 227, 4, 3, [(2, 228), (5, 227), (2423, 1)], [(true, 17), (true, 7), (true, 23)]⟩,
  ⟨232, 486, 229, 3, 7, [(2, 230), (3, 5), (5, 229)], [(true, 3331), (true, 3)]⟩,
  ⟨233, 1698, 229, 4, 11, [(2, 230), (3, 1), (5, 229), (283, 1)], [(true, 3), (true, 3), (true, 3)]⟩,
  ⟨234, 801, 231, 3, 7, [(2, 231), (3, 2), (5, 231), (89, 1)], [(true, 7), (true, 7)]⟩
]

theorem C8 : chunkOK T8 222 13 = true := by decide +kernel

theorem h1_holds : OMA.R_oeis_a089771_R1.H1 := by
  intro n hn0 hn
  show Good n
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact ⟨2, Nat.prime_two, digits_length_of 2 1 le_rfl (by norm_num) (by norm_num),
      fun i l hl hil hln => absurd hln (by omega)⟩
  · by_cases h1 : n < 79
    · exact chunk_sound T1 2 77 C1 n (by omega) (by omega)
    by_cases h2 : n < 116
    · exact chunk_sound T2 79 37 C2 n (by omega) (by omega)
    by_cases h3 : n < 143
    · exact chunk_sound T3 116 27 C3 n (by omega) (by omega)
    by_cases h4 : n < 167
    · exact chunk_sound T4 143 24 C4 n (by omega) (by omega)
    by_cases h5 : n < 186
    · exact chunk_sound T5 167 19 C5 n (by omega) (by omega)
    by_cases h6 : n < 206
    · exact chunk_sound T6 186 20 C6 n (by omega) (by omega)
    by_cases h7 : n < 222
    · exact chunk_sound T7 206 16 C7 n (by omega) (by omega)
    exact chunk_sound T8 222 13 C8 n (by omega) (by omega)

end OMA.P_oeis_a089771_R1_H1

theorem OMA.solution : OMA.R_oeis_a089771_R1.H1 :=
  OMA.P_oeis_a089771_R1_H1.h1_holds
