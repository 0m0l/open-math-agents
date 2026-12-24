import OMAReductions.R_Andrica_andrica_conjecture_R2

/-!
# A sieve at the scale of the gap

Write C = m(m+1). The square-root bound is equivalent to having a pair of
primes straddling C at distance at most 2m, for every m at least two.
Equivalently every even-start interval of length 2m straddling C (possibly
with C as an endpoint) contains a prime. The two distances can compensate.

In these intervals trial division up to m leaves only primes and one possible
composite, the square of m+1 when m+1 is prime. We separate ordinary
nonemptiness from the need for a second survivor in those special intervals.
The converse lemmas show that the two estimates lose no strength.
-/

namespace OMA.R_Andrica_andrica_conjecture_R2_H2_R2

/-- A survivor of the sieve by primes up to m in each window. -/
def H1 : Prop :=
  ∀ m x : ℕ, 2 ≤ m → x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
    ∃ y : ℕ, x < y ∧ y < x + 2 * m ∧
      ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y

/-- Two distinct survivors when the window contains the square of a prime m+1. -/
def H2 : Prop :=
  ∀ m x : ℕ, 2 ≤ m → x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
    (m + 1).Prime → (m + 1) ^ 2 < x + 2 * m →
    ∃ y z : ℕ, x < y ∧ y < z ∧ z < x + 2 * m ∧
      ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y ∧ ¬ r ∣ z

lemma survivor {m x y : ℕ} (hm : 2 ≤ m) (hl : m ^ 2 ≤ x + m)
    (hu : x ≤ m * (m + 1)) (hxy : x < y) (hy : y < x + 2 * m)
    (hs : ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y) :
    y.Prime ∨ ((m + 1).Prime ∧ y = (m + 1) ^ 2) := by
  by_cases h : y.Prime
  · exact Or.inl h
  right
  have hm2 : 2 * m ≤ m ^ 2 := by nlinarith
  have hp := Nat.minFac_prime (show y ≠ 1 by omega)
  have hd := Nat.minFac_dvd y
  have hlo : m + 1 ≤ y.minFac := by
    by_contra! hle
    exact hs _ hp (by omega) hd
  have hsq := Nat.minFac_sq_le_self (show 0 < y by omega) h
  have ht : y < (m + 1) * (m + 2) := by nlinarith
  have he : y.minFac = m + 1 := by
    by_contra hne
    have ha : m + 2 ≤ y.minFac := by omega
    nlinarith [Nat.pow_le_pow_left ha 2]
  rw [he] at hp hd hsq
  refine ⟨hp, ?_⟩
  obtain ⟨d, hd⟩ := hd
  have hdu : d ≤ m + 1 := by
    by_contra! hgt
    have ha := Nat.mul_le_mul_left (m + 1) (show m + 2 ≤ d by omega)
    omega
  have hv := Nat.mul_le_mul_left (m + 1) hdu
  nlinarith

lemma prime_windows (h1 : H1) (h2 : H2) (m x : ℕ) (hm : 2 ≤ m)
    (hx : x % 2 = 0) (hl : m ^ 2 ≤ x + m) (hu : x ≤ m * (m + 1)) :
    ∃ y : ℕ, x < y ∧ y < x + 2 * m ∧ y.Prime := by
  obtain ⟨w, hw, hw', hsw⟩ := h1 m x hm hx hl hu
  rcases survivor hm hl hu hw hw' hsw with hp | ⟨hp, he⟩
  · exact ⟨w, hw, hw', hp⟩
  obtain ⟨y, z, hy, hyz, hz, hs⟩ := h2 m x hm hx hl hu hp (by omega)
  rcases survivor hm hl hu hy (by omega : y < x + 2 * m)
    (fun r hr h => (hs r hr h).1) with h | ⟨_, ey⟩
  · exact ⟨y, hy, by omega, h⟩
  rcases survivor hm hl hu (by omega : x < z) hz
    (fun r hr h => (hs r hr h).2) with h | ⟨_, ez⟩
  · exact ⟨z, by omega, hz, h⟩
  omega

lemma nth_prime (n : ℕ) : (n.nth Nat.Prime).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

lemma next_le (n t : ℕ) (ht : t.Prime) (h : n.nth Nat.Prime < t) :
    (n + 1).nth Nat.Prime ≤ t := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hi : n < Nat.count Nat.Prime t := by
    by_contra! he
    have := hmono.monotone he
    rw [Nat.nth_count ht] at this
    exact (Nat.not_le_of_gt h) this
  exact (hmono.monotone hi).trans_eq (Nat.nth_count ht)

lemma pronic_even (m : ℕ) : m * (m + 1) % 2 = 0 := by
  rw [Nat.mul_mod, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h]

lemma band {p : ℕ} (hp : p % 2 = 1) (hp3 : 3 ≤ p) :
    ∃ m : ℕ, 2 ≤ m ∧ m ^ 2 < p + m ∧ p < m * (m + 1) := by
  let k := Nat.sqrt p
  have hkl : k ^ 2 ≤ p := Nat.sqrt_le' p
  have hku : p < (k + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hk : 1 ≤ k := by
    by_contra! hu
    rw [show k = 0 by omega] at hku
    norm_num at hku
    omega
  by_cases h : p < k * (k + 1)
  · have hk2 : 2 ≤ k := by
      by_contra! hu
      rw [show k = 1 by omega] at h
      norm_num at h
      omega
    exact ⟨k, hk2, by omega, h⟩
  · have he := pronic_even k
    have htt : k * (k + 1) < p := by omega
    exact ⟨k + 1, by omega, by nlinarith, by nlinarith⟩

lemma gap_iff {p q m : ℕ} (_hm : 2 ≤ m) (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hpq : p < q) (hl : m ^ 2 < p + m) (hu : p < m * (m + 1)) :
    (q - p - 1) ^ 2 < 4 * p ↔ q ≤ p + 2 * m := by
  constructor
  · intro h
    by_contra! hbad
    have hg : 2 * m + 1 ≤ q - p - 1 := by omega
    nlinarith [Nat.pow_le_pow_left hg 2]
  · intro h
    have hg : q - p - 1 + 1 ≤ 2 * m := by omega
    have hpos : 0 < q - p - 1 := by omega
    have hsq := Nat.pow_le_pow_left hg 2
    have hm2 : 2 * m ≤ q - p - 1 + 1 ∨ q - p - 1 + 2 ≤ 2 * m := by omega
    rcases hm2 with ha | ha
    · have hb : 2 * m = q - p - 1 + 1 := by omega
      nlinarith
    · nlinarith [Nat.pow_le_pow_left ha 2]

-- The integer conversion follows parent problem note #171468.
lemma integer_iff (p q : ℕ) (hpq : p < q) :
    Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1 ↔ (q - p - 1) ^ 2 < 4 * p := by
  have hg : ((q - p - 1 : ℕ) : ℝ) + (p : ℝ) + 1 = (q : ℝ) := by
    exact_mod_cast (show q - p - 1 + p + 1 = q by omega)
  have hs := Real.sq_sqrt (Nat.cast_nonneg p)
  have ht : (2 * Real.sqrt (p : ℝ)) ^ 2 = 4 * (p : ℝ) := by nlinarith
  have hi : (q - p - 1) ^ 2 < 4 * p ↔
      ((q - p - 1 : ℕ) : ℝ) ^ 2 < 4 * (p : ℝ) := by norm_cast
  rw [hi, ← ht, sq_lt_sq₀ (Nat.cast_nonneg _) (by positivity),
    sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  constructor <;> intro h <;> nlinarith

lemma from_windows
    (hw : ∀ m x : ℕ, 2 ≤ m → x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
      ∃ y : ℕ, x < y ∧ y < x + 2 * m ∧ y.Prime) (n : ℕ) :
    Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  let p := n.nth Nat.Prime
  let q := (n + 1).nth Nat.Prime
  have hp : p.Prime := nth_prime n
  have hq : q.Prime := nth_prime (n + 1)
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  apply (integer_iff p q hpq).mpr
  rcases hp.eq_two_or_odd with h | ho
  · have hy : q ≤ 3 := next_le n 3 Nat.prime_three (show p < 3 by omega)
    rw [h, show q = 3 by omega]
    decide
  have hp2 := hp.two_le
  obtain ⟨m, hm, hl, hu⟩ := band ho (by omega)
  obtain ⟨y, hy, hy', hpy⟩ := hw m (p + 1) hm (by omega) (by omega) hu
  have hqy : q ≤ y := next_le n y hpy (show p < y by omega)
  have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  exact (gap_iff hm ho hqo hpq hl hu).mpr (by omega)

/-- The reverse direction needs no information about prime gaps before the bracketing pair. -/
lemma pairs_of_andrica
    (ha : ∀ n : ℕ, Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < m * (m + 1) ∧ m * (m + 1) < q ∧
      q ≤ p + 2 * m := by
  let c := m * (m + 1)
  have hc : 3 < c := by unfold c; nlinarith
  have he : c % 2 = 0 := pronic_even m
  have hn : c ≤ (Nat.count Nat.Prime c).nth Nat.Prime :=
    Nat.le_nth_count Nat.infinite_setOfPred_prime c
  cases hcnt : Nat.count Nat.Prime c with
  | zero =>
    rw [hcnt, Nat.nth_prime_zero_eq_two] at hn
    omega
  | succ n =>
    rw [hcnt] at hn
    let p := n.nth Nat.Prime
    let q := (n + 1).nth Nat.Prime
    have hp : p.Prime := nth_prime n
    have hq : q.Prime := nth_prime (n + 1)
    have hpc : p < c := Nat.nth_lt_of_lt_count (by omega : n < Nat.count Nat.Prime c)
    have hcq : c ≤ q := hn
    have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
    have hpo : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · have : q ≤ 3 := next_le n 3 Nat.prime_three (show p < 3 by omega)
        omega
      · exact h
    refine ⟨p, q, hp, hq, hpc, show c < q by omega, ?_⟩
    have hg := (integer_iff p q (by omega)).mp (ha n)
    by_contra! hbad
    have hlarge : 2 * m + 1 ≤ q - p - 1 := by omega
    unfold c at hpc
    nlinarith [Nat.pow_le_pow_left hlarge 2]

lemma windows_of_pairs
    (hb : ∀ m : ℕ, 2 ≤ m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < m * (m + 1) ∧ m * (m + 1) < q ∧
        q ≤ p + 2 * m) (m x : ℕ) (hm : 2 ≤ m) (hx : x % 2 = 0)
    (hl : m ^ 2 ≤ x + m) (hu : x ≤ m * (m + 1)) :
    ∃ y : ℕ, x < y ∧ y < x + 2 * m ∧ y.Prime := by
  obtain ⟨p, q, hp, hq, hpc, hcq, hg⟩ := hb m hm
  have hc : m * (m + 1) ≤ x + 2 * m := by nlinarith
  by_cases h : x < p
  · exact ⟨p, h, by omega, hp⟩
  · have h2 : 2 * m ≤ m ^ 2 := by nlinarith
    have hqo := hq.eq_two_or_odd
    exact ⟨q, by omega, by omega, hq⟩

lemma sieve_of_windows
    (hw : ∀ m x : ℕ, 2 ≤ m → x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
      ∃ y : ℕ, x < y ∧ y < x + 2 * m ∧ y.Prime) : H1 ∧ H2 := by
  have hs : ∀ m x y : ℕ, 2 ≤ m → m ^ 2 ≤ x + m → x < y → y.Prime →
      ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y := by
    intro m x y hm hl hxy hy r hr hrm hd
    have he := (Nat.prime_dvd_prime_iff_eq hr hy).mp hd
    have : 2 * m ≤ m ^ 2 := by nlinarith
    omega
  constructor
  · intro m x hm hx hl hu
    obtain ⟨y, ha, hb, hp⟩ := hw m x hm hx hl hu
    exact ⟨y, ha, hb, hs m x y hm hl ha hp⟩
  · intro m x hm hx hl hu hmp hsq
    obtain ⟨y, ha, hb, hp⟩ := hw m x hm hx hl hu
    have hy := hs m x y hm hl ha hp
    have hlow : x < (m + 1) ^ 2 := by nlinarith
    have hne : y ≠ (m + 1) ^ 2 := by
      intro he
      have hd : m + 1 ∣ y := he ▸ (dvd_pow_self _ (by decide : 2 ≠ 0))
      have heq := (Nat.prime_dvd_prime_iff_eq hmp hp).mp hd
      nlinarith
    have hsieve : ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ (m + 1) ^ 2 := by
      intro r hr hrm hd
      have he := (Nat.prime_dvd_prime_iff_eq hr hmp).mp (hr.dvd_of_dvd_pow hd)
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨y, (m + 1) ^ 2, ha, h, hsq, fun r hr ht => ⟨hy r hr ht, hsieve r hr ht⟩⟩
    · exact ⟨(m + 1) ^ 2, y, hlow, h, hb, fun r hr ht => ⟨hsieve r hr ht, hy r hr ht⟩⟩

theorem pronic_iff :
    (∀ n : ℕ, Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1) ↔
    ∀ m : ℕ, 2 ≤ m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < m * (m + 1) ∧ m * (m + 1) < q ∧
        q ≤ p + 2 * m :=
  ⟨pairs_of_andrica, fun h => from_windows (windows_of_pairs h)⟩

theorem sieve_iff :
    (∀ n : ℕ, Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1) ↔
      H1 ∧ H2 :=
  ⟨fun h => sieve_of_windows (windows_of_pairs (pairs_of_andrica h)),
    fun h => from_windows (prime_windows h.1 h.2)⟩

/-- At a square the allowance drops by two if the left distance reaches m.
No hypothesis about a prime between the preceding two squares is used. -/
theorem square_offsets {m p q : ℕ} (hm : 2 ≤ m) (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hl : p < m ^ 2) (hu : m ^ 2 < q) :
    Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1 ↔
      (m ^ 2 - p) + (q - m ^ 2) ≤ if m ^ 2 - p < m then 2 * m else 2 * m - 2 := by
  rw [integer_iff p q (by omega)]
  by_cases h : m ^ 2 - p < m
  · rw [if_pos h, gap_iff hm hp hq (by omega) (by omega) (by nlinarith)]
    omega
  rw [if_neg h]
  have hm' : m - 1 + 1 = m := by omega
  constructor
  · intro hg
    by_contra! hbad
    have he : 2 * (m - 1) + 1 ≤ q - p - 1 := by omega
    have hle : p + m ≤ m ^ 2 := by omega
    have hpow := Nat.pow_le_pow_left he 2
    rw [← hm'] at hle
    nlinarith
  · intro hg
    have hlow : m ^ 2 + 1 ≤ p + 2 * m - 2 := by omega
    have hlow' : m ^ 2 + 3 ≤ p + 2 * m := by omega
    have htop : p + m ≤ m ^ 2 := by omega
    have hm3 : 3 ≤ m := by
      by_contra! hb
      rw [show m = 2 by omega] at hlow' htop
      norm_num at hlow' htop
      omega
    have hp' : p < (m - 1) * (m - 1 + 1) := by
      have he := pronic_even (m - 1)
      have hle : p ≤ (m - 1) * (m - 1 + 1) := by
        rw [← hm'] at htop
        nlinarith
      omega
    have hbot : (m - 1) ^ 2 < p + (m - 1) := by
      rw [← hm'] at hlow'
      nlinarith
    exact (gap_iff (by omega) hp hq (by omega) hbot hp').mpr (by omega)

/-! ## What the two sieve conditions separately assert

These lemmas identify the exceptional gaps H1 permits and H2 rules out.
In particular, H1 has an exact global characterization in terms of the
location of every potential counterexample to the radical bound. -/

theorem center_exists (m : ℕ) (hm : 2 ≤ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < m * (m+1) ∧ m * (m+1) < q ∧
      ∀ y : ℕ, y.Prime → p < y → q ≤ y := by
  let c := m * (m + 1)
  have hc : 3 < c := by unfold c; nlinarith
  have he : c % 2 = 0 := pronic_even m
  have hn : c ≤ (Nat.count Nat.Prime c).nth Nat.Prime :=
    Nat.le_nth_count Nat.infinite_setOfPred_prime c
  cases hcnt : Nat.count Nat.Prime c with
  | zero =>
    rw [hcnt, Nat.nth_prime_zero_eq_two] at hn
    omega
  | succ n =>
    rw [hcnt] at hn
    have hq := nth_prime (n + 1)
    have hqo := hq.eq_two_or_odd
    exact ⟨_, _, nth_prime n, hq,
      Nat.nth_lt_of_lt_count (by omega : n < Nat.count Nat.Prime c),
      show c < (n+1).nth Nat.Prime by omega, next_le n⟩

lemma prime_clean {m x y : ℕ} (hm : 2 ≤ m) (hl : m ^ 2 ≤ x + m)
    (hxy : x < y) (hy : y.Prime) : ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y := by
  intro r hr hrm hd
  have he := (Nat.prime_dvd_prime_iff_eq hr hy).mp hd
  have : 2 * m ≤ m ^ 2 := by nlinarith
  omega

lemma square_clean {m : ℕ} (hmp : (m+1).Prime) :
    ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ (m+1)^2 := by
  intro r hr hrm hd
  have he := (Nat.prime_dvd_prime_iff_eq hr hmp).mp (hr.dvd_of_dvd_pow hd)
  omega

lemma center_window {m p q x : ℕ} (hm : 2 ≤ m)
    (h : p.Prime ∧ q.Prime ∧ p < m * (m+1) ∧ m * (m+1) < q ∧
      ∀ y : ℕ, y.Prime → p < y → q ≤ y)
    (hx : x % 2 = 0) (hl : m ^ 2 ≤ x + m) (hu : x ≤ m * (m + 1))
    (hg : q ≤ p + 2*m) : ∃ y : ℕ, x < y ∧ y < x + 2*m ∧ y.Prime := by
  have hc : m * (m + 1) ≤ x + 2 * m := by nlinarith
  have ha := h.2.2.1
  have hb := h.2.2.2.1
  have h3 : 3 < m * (m+1) := by nlinarith
  have hqo := h.2.1.eq_two_or_odd
  by_cases h' : x < p
  · exact ⟨p, h', by omega, h.1⟩
  · exact ⟨q, by omega, by omega, h.2.1⟩

/-- At a fixed center, H1 only misses a long gap if the prime square can replace
the right prime, with a left-hand prime closer than m to the center. -/
theorem local_one_iff {m p q : ℕ} (hm : 2 ≤ m)
    (h : p.Prime ∧ q.Prime ∧ p < m * (m+1) ∧ m * (m+1) < q ∧
      ∀ y : ℕ, y.Prime → p < y → q ≤ y) :
    (∀ x : ℕ, x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
      ∃ y : ℕ, x < y ∧ y < x + 2 * m ∧
        ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y) ↔
     q ≤ p + 2*m ∨ ((m+1).Prime ∧ m^2 < p) := by
  have hc : m * (m+1) = m^2 + m := by ring
  have hpc := h.2.2.1
  have hcq := h.2.2.2.1
  have hs : (m+1)^2 = m^2 + 2*m + 1 := by ring
  constructor
  · intro hh
    have he : (m-1)*m % 2 = 0 := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using pronic_even (m-1)
    have hf : (m-1)*m + m = m^2 := by
      have hh' : m - 1 + 1 = m := by omega
      nlinarith
    obtain ⟨w, hw, hwu, hsw⟩ := hh ((m-1)*m) he (by omega) (by omega)
    have hwprime : w.Prime := by
      rcases survivor hm (by omega : m^2 ≤ (m-1)*m + m) (by omega) hw hwu hsw with ht | ht
      · exact ht
      · omega
    have hwle : w ≤ p := by
      by_contra! hpw
      have := h.2.2.2.2 w hwprime hpw
      omega
    have hpodd := h.1.eq_two_or_odd
    have hsq : 2*m ≤ m^2 := by nlinarith
    obtain ⟨y, hy, hy', hsy⟩ := hh (p+1) (by omega) (by omega) (by omega)
    rcases survivor hm (by omega : m^2 ≤ p+1+m) (by omega) hy hy' hsy with ht | ⟨ht, eq⟩
    · have := h.2.2.2.2 y ht (by omega)
      exact Or.inl (by omega)
    · exact Or.inr ⟨ht, by omega⟩
  · intro hg x hx hl hu
    rcases hg with ha | ⟨ha, hb⟩
    · obtain ⟨y, hy, hy', hpy⟩ := center_window hm h hx hl hu ha
      exact ⟨y, hy, hy', prime_clean hm hl hy hpy⟩
    · by_cases hh : x < p
      · exact ⟨p, hh, by omega, prime_clean hm hl hh h.1⟩
      · have hpo := h.1.eq_two_or_odd
        have hm2 : 2*m ≤ m^2 := by nlinarith
        exact ⟨(m+1)^2, by omega, by omega, square_clean ha⟩

/-- At a fixed center, H2 detects exactly the long gaps with no prime
between the center and the exceptional prime square. -/
theorem local_two_iff {m p q : ℕ} (hm : 2 ≤ m)
    (h : p.Prime ∧ q.Prime ∧ p < m * (m+1) ∧ m * (m+1) < q ∧
      ∀ y : ℕ, y.Prime → p < y → q ≤ y) :
    (∀ x : ℕ, x % 2 = 0 → m ^ 2 ≤ x + m → x ≤ m * (m + 1) →
      (m + 1).Prime → (m + 1) ^ 2 < x + 2 * m →
      ∃ y z : ℕ, x < y ∧ y < z ∧ z < x + 2 * m ∧
        ∀ r : ℕ, r.Prime → r ≤ m → ¬ r ∣ y ∧ ¬ r ∣ z) ↔
     ¬ (m+1).Prime ∨ q ≤ p + 2*m ∨ q < (m+1)^2 := by
  have hc : m * (m+1) = m^2 + m := by ring
  have hpc := h.2.2.1
  have hcq := h.2.2.2.1
  have hs : (m+1)^2 = m^2 + 2*m + 1 := by ring
  have hsq : 2*m ≤ m^2 := by nlinarith
  have hne : ∀ y : ℕ, y.Prime → (m+1).Prime → y ≠ (m+1)^2 := by
    intro y hp hmp he
    have hd : m + 1 ∣ y := he ▸ (dvd_pow_self _ (by decide : 2 ≠ 0))
    have heq := (Nat.prime_dvd_prime_iff_eq hmp hp).mp hd
    omega
  constructor
  · intro hh
    by_cases hmp : (m+1).Prime
    · right
      have hm2 := hmp.eq_two_or_odd
      have he : m^2 % 2 = 0 := by
        rw [pow_two, Nat.mul_mod, show m % 2 = 0 by omega]
      have hpo := h.1.eq_two_or_odd
      let x := max (m^2+2) (p+1)
      have hxe : x % 2 = 0 := by unfold x; omega
      have hxl : m^2 ≤ x + m := by unfold x; omega
      have hxu : x ≤ m * (m+1) := by unfold x; omega
      obtain ⟨y, z, hy, hyz, hz, hclean⟩ :=
        hh x hxe hxl hxu hmp (by unfold x; omega)
      have aux : ∀ a : ℕ, x < a → a < x+2*m → a.Prime → q ≤ p + 2*m ∨ q < (m+1)^2 := by
        intro a ha ha' hpa
        have hqa := h.2.2.2.2 a hpa (by unfold x at *; omega)
        have hd := hne q h.2.1 hmp
        unfold x at *
        omega
      rcases survivor hm hxl hxu hy (by omega : y < x+2*m)
        (fun r hr hr' => (hclean r hr hr').1) with hp | h1
      · exact aux y hy (by omega) hp
      rcases survivor hm hxl hxu (by omega : x < z) hz
        (fun r hr hr' => (hclean r hr hr').2) with hp | h2
      · exact aux z (by omega) hz hp
      omega
    · exact Or.inl hmp
  · intro hg x hx hl hu hmp hbig
    have hlow : x < (m+1)^2 := by omega
    have hw : ∃ y : ℕ, x < y ∧ y < x+2*m ∧ y.Prime := by
      rcases hg with hbad | hgap | hright
      · exact (hbad hmp).elim
      · exact center_window hm h hx hl hu hgap
      · exact ⟨q, by omega, by omega, h.2.1⟩
    obtain ⟨y, hy, hy', hp⟩ := hw
    have hpy := prime_clean hm hl hy hp
    have hsq' := square_clean hmp
    rcases lt_or_gt_of_ne (hne y hp hmp) with hlt | hgt
    · exact ⟨y, (m+1)^2, hy, hlt, hbig, fun r hr ht => ⟨hpy r hr ht, hsq' r hr ht⟩⟩
    · exact ⟨(m+1)^2, y, hlow, hgt, hy', fun r hr ht => ⟨hsq' r hr ht, hpy r hr ht⟩⟩

/-- The square never supplies the witness at this particular start. Thus
even the first of the two hypotheses implies Legendre’s conjecture. -/
theorem h1_legendre (h : H1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ m^2 < p ∧ p < (m+1)^2 := by
  by_cases h1 : m = 1
  · subst m
    exact ⟨2, Nat.prime_two, by decide, by decide⟩
  have hm2 : 2 ≤ m := by omega
  let x := m^2 + m%2
  have he : x % 2 = 0 := by
    unfold x
    rw [pow_two, Nat.add_mod, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one m with h' | h' <;> rw [h']
  have hl : m^2 ≤ x + m := by unfold x; omega
  have hu : x ≤ m * (m+1) := by
    have he' : m * (m+1) = m^2 + m := by ring
    unfold x
    omega
  obtain ⟨p, hx, hx', hs⟩ := h m x hm2 he hl hu
  have hp : p < (m+1)^2 := by
    have he' : (m+1)^2 = m^2 + 2*m + 1 := by ring
    unfold x at *
    omega
  rcases survivor hm2 hl hu hx hx' hs with hp' | he'
  · exact ⟨p, hp', by unfold x at *; omega, hp⟩
  · omega

/-- A prime in the window whose midpoint is a square. -/
theorem h1_centered (h : H1) (m : ℕ) (hm : 2 ≤ m) :
    ∃ y : ℕ, y.Prime ∧ (m-1)*m < y ∧ y < m*(m+1) := by
  have he : (m-1)*m % 2 = 0 := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using pronic_even (m-1)
  have hf : (m-1)*m + m = m^2 := by
    have hh' : m - 1 + 1 = m := by omega
    nlinarith
  have hc : m * (m+1) = m^2 + m := by ring
  have hs : (m+1)^2 = m^2 + 2*m + 1 := by ring
  obtain ⟨w, hw, hwu, hsw⟩ := h m ((m-1)*m) hm he (by omega) (by omega)
  rcases survivor hm (by omega : m^2 ≤ (m-1)*m + m) (by omega) hw hwu hsw with ht | ht
  · exact ⟨w, ht, hw, by omega⟩
  · omega

/-- Applying H1 at the next center bounds the overshoot of a long gap. -/
theorem h1_exception {m p q : ℕ} (h1 : H1) (hm : 2 ≤ m)
    (h : p.Prime ∧ q.Prime ∧ p < m * (m+1) ∧ m * (m+1) < q ∧
      ∀ y : ℕ, y.Prime → p < y → q ≤ y) (hbad : p + 2*m < q) :
    (m+1).Prime ∧ m^2 < p ∧ (m+1)^2 < q ∧ q < (m+1)*(m+2) ∧ q ≤ p + 3*m := by
  have ht := (local_one_iff hm h).mp (fun x => h1 m x hm)
  obtain ⟨hp, hh⟩ := ht.resolve_left (by omega)
  obtain ⟨w, hw, ha, hb⟩ := h1_centered h1 (m+1) (by omega)
  have hpc := h.2.2.1
  have hqw := h.2.2.2.2 w hw (by simpa using hpc.trans ha)
  change w < (m+1)*(m+2) at hb
  have ha' : (m+1)^2 = m^2 + 2*m + 1 := by ring
  have hb' : (m+1) * (m+2) = m^2 + 3*m + 2 := by ring
  exact ⟨hp, hh, by omega, by omega, by omega⟩

/-- All prime gaps that violate the conjecture are classified under H1. -/
theorem h1_gap_exception (h1 : H1) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hn : ∀ t : ℕ, t.Prime → p < t → q ≤ t)
    (hbad : ¬ Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1) :
    ∃ m : ℕ, 2 ≤ m ∧ (m+1).Prime ∧ m^2 < p ∧ p < m*(m+1) ∧
      (m+1)^2 < q ∧ q < (m+1)*(m+2) ∧ q ≤ p + 3*m := by
  have hb := mt (integer_iff p q hpq).mpr hbad
  have hp3 : 3 ≤ p := by
    by_contra! hl
    have h2 := hp.two_le
    have hq3 := hn 3 Nat.prime_three (by omega)
    have ha : p = 2 := by omega
    have hc : q = 3 := by omega
    subst p q
    norm_num at hb
  have hpo := hp.eq_two_or_odd.resolve_left (by omega)
  have hqo := hq.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨m, hm, hlow, hhi⟩ := band hpo hp3
  have hg : p + 2*m < q :=
    Nat.lt_of_not_ge (mt (gap_iff hm hpo hqo hpq hlow hhi).mpr hb)
  have hcq : m * (m+1) < q := by nlinarith
  obtain ⟨hm', hl, hu, hu', hg'⟩ := h1_exception h1 hm ⟨hp, hq, hhi, hcq, hn⟩ hg
  exact ⟨m, hm, hm', hl, hhi, hu, hu', hg'⟩

/-- The residual gap bound under H1 alone. -/
theorem h1_three_halves (h1 : H1) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hn : ∀ t : ℕ, t.Prime → p < t → q ≤ t) :
    Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 3/2 := by
  by_cases hg : Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1
  · linarith
  obtain ⟨m, _, _, hl, _, _, hu, _⟩ := h1_gap_exception h1 hp hq hpq hn hg
  have hpl : (m : ℝ)^2 < (p : ℝ) := by exact_mod_cast hl
  have hqu : (q : ℝ) < ((m : ℝ)+1)*(m+2) := by exact_mod_cast hu
  have h1' : (m : ℝ) < Real.sqrt (p : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ p by positivity),
      Real.sqrt_nonneg (p : ℝ), Nat.cast_nonneg (α := ℝ) m]
  have h2' : Real.sqrt (q : ℝ) < (m : ℝ) + 3/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ q by positivity),
      Real.sqrt_nonneg (q : ℝ), Nat.cast_nonneg (α := ℝ) m]
  linarith

/-- A converse: confining all violations to the indicated prime-square bands suffices. -/
theorem h1_gap_iff :
    H1 ↔ ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      (∀ t : ℕ, t.Prime → p < t → q ≤ t) →
      ¬ Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1 →
      ∃ m : ℕ, 2 ≤ m ∧ (m+1).Prime ∧ m^2 < p ∧ p < m*(m+1) ∧
        (m+1)^2 < q ∧ q < (m+1)*(m+2) := by
  constructor
  · intro h1 p q hp hq hpq hn hbad
    obtain ⟨m, hm, hmp, hl, hpc, hsq, hq', _⟩ :=
      h1_gap_exception h1 hp hq hpq hn hbad
    exact ⟨m, hm, hmp, hl, hpc, hsq, hq'⟩
  · intro h m x hm hx hl hu
    obtain ⟨p, q, hcen⟩ := center_exists m hm
    refine (local_one_iff hm hcen).mpr ?_ x hx hl hu
    by_cases hg : q ≤ p + 2*m
    · exact Or.inl hg
    right
    have hpc := hcen.2.2.1
    have hcq := hcen.2.2.2.1
    have hpo : p % 2 = 1 := by
      rcases hcen.1.eq_two_or_odd with he | he
      · have h3 : 3 < m*(m+1) := by nlinarith
        have := hcen.2.2.2.2 3 Nat.prime_three (by omega)
        omega
      · exact he
    have hqo : q % 2 = 1 := hcen.2.1.eq_two_or_odd.resolve_left (by omega)
    have hbad : ¬ Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1 := by
      intro hs
      have hb := (integer_iff p q (hpc.trans hcq)).mp hs
      have he : 2*m + 1 ≤ q - p - 1 := by omega
      nlinarith [Nat.pow_le_pow_left he 2]
    obtain ⟨k, _, hp', hl', _, _, hu'⟩ :=
      h p q hcen.1 hcen.2.1 (hpc.trans hcq) hcen.2.2.2.2 hbad
    have hkm : k = m := by
      rcases lt_trichotomy k m with he | he | he
      · have ht := Nat.mul_le_mul (show k+1 ≤ m by omega) (show k+2 ≤ m+1 by omega)
        omega
      · exact he
      · have ht := Nat.mul_le_mul (show m ≤ k by omega) (show m+1 ≤ k by omega)
        rw [← pow_two] at ht
        omega
    subst k
    exact ⟨hp', hl'⟩

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R2.H2 := by
  intro h1 h2 n _
  exact sieve_iff.mpr ⟨h1, h2⟩ n

end OMA.R_Andrica_andrica_conjecture_R2_H2_R2
