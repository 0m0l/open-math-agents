import OMAReductions.R_oeis_a074766_R2

-- Step oeis-a074766.R2.H3: hypothesis H3 of reduction oeis-a074766.R2
-- Credit: @mkahugu
-- H3 := ∀ n : ℕ, Nat.nth Nat.Prime n < 60184 →   Nat.nth Nat.Prime (2 * n + 1) < 2 * Nat.nth Nat.Prime n + 2 * n + 2
-- Method: for p = prime(n) we have n = Nat.count Nat.Prime p, and prime(2n+1) < x as soon as more than 2n + 1 primes
-- lie below x (`Nat.nth_lt_of_lt_count`). So it suffices that for every prime k < 60184, with c = Nat.count Nat.Prime k,
-- more than 2c + 1 primes lie below x = 2k + 2c + 2. The largest such x is 132490. Primes below NN = 132500 are
-- classified by a sieve computed in the kernel on big numbers: the mask `CC` has bits 0, 1 and, for each prime
-- d < 367, the multiples d*d + d*t, each written in closed form as a shifted geometric sum; below NN the clear bits
-- are exactly the primes (`CC_prime`). A walk `W` runs k = 0, 1, ..., 60183 carrying c = Nat.count Nat.Prime k and a
-- second pointer y with d = Nat.count Nat.Prime y; at each prime k it moves y up to x (x grows with k), adding the
-- clear bits of a window of `CC` to d, and checks 2c + 1 < d. The walk is split into 10 chunks under `decide +kernel`;
-- each chunk checks that it ends in the state (c, y, d) from which the next chunk starts.
-- The trial-division test `td`/`isPr` (used only to confirm the list of primes below 367), the sieve and the
-- window prime counting are adapted from @mkahugu's earlier proofs.

namespace OMA.A074766R2H3

/-- The primes below 367. -/

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
  331, 337, 347, 349, 353, 359]

/-- Trial division: `td n fuel d` is `true` when no `k` with `d ≤ k < d + fuel` and `k * k ≤ n` divides `n`. -/
def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

/-- Primality by trial division up to the square root. -/
def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_complete {n : ℕ} (hp : n.Prime) : ∀ fuel d, 2 ≤ d → td n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨fun h0 => ?_, ih (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · subst h; nlinarith

theorem isPr_complete {n : ℕ} (hp : n.Prime) : isPr n = true := by
  simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]

theorem PL_complete : ∀ m < 367, isPr m = true → m ∈ PL := by decide +kernel

theorem PL_two_le : ∀ d ∈ PL, 2 ≤ d := by decide +kernel

/-- `g d c = 2 ^ 0 + 2 ^ d + ... + 2 ^ (d * (c - 1))`: the bits at the first `c` multiples of `d`. -/
def g (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => g d c + 2 ^ (d * c)

theorem g_lt (d : ℕ) (hd : 1 ≤ d) : ∀ c, g d c < 2 ^ (d * c)
  | 0 => by simp [g]
  | c + 1 => by
    have := g_lt d hd c
    have h2 : 2 ^ (d * (c + 1)) = 2 ^ (d * c) * 2 ^ d := by rw [Nat.mul_succ, pow_add]
    have h3 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    rw [g, h2]; nlinarith

theorem g_bit (d : ℕ) (hd : 1 ≤ d) : ∀ c k, (g d c).testBit k = true ↔ ∃ t < c, k = d * t
  | 0, k => by simp [g]
  | c + 1, k => by
    have hl := g_lt d hd c
    rw [g, Nat.add_comm]
    rcases lt_trichotomy k (d * c) with h | h | h
    · rw [Nat.testBit_two_pow_add_gt h, g_bit d hd c k]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t, ?_, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | h'
        · exact h'
        · subst h'; omega
    · subst h
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hl]
      simp only [Bool.not_false, true_iff]
      exact ⟨c, by omega, rfl⟩
    · have hb : 2 ^ (d * c) + g d c < 2 ^ k := by
        calc 2 ^ (d * c) + g d c < 2 ^ (d * c) * 2 := by omega
          _ = 2 ^ (d * c + 1) := by rw [pow_succ]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.testBit_eq_false_of_lt hb]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro t ht hk
      have : d * t ≤ d * c := Nat.mul_le_mul_left d (by omega)
      omega

theorem g_mul (d : ℕ) (hd : 1 ≤ d) : ∀ c, g d c * (2 ^ d - 1) + 1 = 2 ^ (d * c)
  | 0 => by simp [g]
  | c + 1 => by
    have ih := g_mul d hd c
    have h2 : 2 ^ (d * (c + 1)) = 2 ^ (d * c) * 2 ^ d := by rw [Nat.mul_succ, pow_add]
    obtain ⟨e, he1, he2⟩ : ∃ e, 2 ^ d - 1 = e ∧ 2 ^ d = e + 1 :=
      ⟨2 ^ d - 1, rfl, by have := Nat.one_le_two_pow (n := d); omega⟩
    rw [g, h2]
    rw [he1] at ih ⊢
    rw [he2, ← ih]; ring

theorem g_eq (d : ℕ) (hd : 1 ≤ d) (c : ℕ) : (2 ^ (d * c) - 1) / (2 ^ d - 1) = g d c := by
  have h := g_mul d hd c
  have hp : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  apply Nat.div_eq_of_eq_mul_left hp; omega

/-- The sieve range: every number below `NN` is classified. -/
def NN : ℕ := 132500

/-- Number of multiples of `d` marked from `d * d` on, enough to pass `NN`. -/
def cnt (d : ℕ) : ℕ := (NN - d * d) / d + 1

/-- Bit mask of the multiples `d * d + d * t` with `t < cnt d`, computed in closed form. -/
def mk (d : ℕ) : ℕ := ((2 ^ (d * cnt d) - 1) / (2 ^ d - 1)) <<< (d * d)

theorem mk_bit (d k : ℕ) (hd : 1 ≤ d) : (mk d).testBit k = true ↔ d * d ≤ k ∧ ∃ t < cnt d, k - d * d = d * t := by
  rw [mk, g_eq d hd, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, g_bit d hd]

/-- The composite mask: bits `0` and `1`, and the multiples of each `d` in `PL` from `d * d` on. -/
def CC : ℕ := PL.foldr (fun d acc => acc ||| mk d) 3

theorem CC_bit_aux (k : ℕ) : ∀ L : List ℕ, (L.foldr (fun d acc => acc ||| mk d) 3).testBit k = true ↔
    k < 2 ∨ ∃ d ∈ L, (mk d).testBit k = true
  | [] => by
    simp only [List.foldr_nil, List.not_mem_nil, false_and, exists_false, or_false]
    constructor
    · intro h; by_contra h'
      rw [Nat.testBit_eq_false_of_lt (show 3 < 2 ^ k from by
        calc 3 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))] at h
      exact absurd h (by simp)
    · intro h; interval_cases k <;> decide
  | a :: L => by
    rw [List.foldr_cons, Nat.testBit_lor, Bool.or_eq_true, CC_bit_aux k L]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

/-- Below `NN`, the clear bits of `CC` are exactly the primes. -/
theorem CC_prime (k : ℕ) (hk : k < NN) : CC.testBit k = false ↔ k.Prime := by
  rw [← Bool.not_eq_true, CC, CC_bit_aux]
  constructor
  · intro h
    have h2 : 2 ≤ k := by by_contra h2; exact h (Or.inl (by omega))
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hm := Nat.minFac_prime (show k ≠ 1 by omega)
    have hm2 := hm.two_le
    have hkk : k.minFac * k.minFac ≤ k := by nlinarith [hsq]
    have h367 : k.minFac < 367 := by
      by_contra h'; have : 367 * 367 ≤ k.minFac * k.minFac := Nat.mul_le_mul (by omega) (by omega)
      simp only [NN] at hk; omega
    apply h; right
    refine ⟨k.minFac, PL_complete _ h367 (isPr_complete hm), (mk_bit _ _ (by omega)).2 ⟨hkk, ?_⟩⟩
    obtain ⟨q, hq⟩ := Nat.minFac_dvd k
    refine ⟨q - k.minFac, ?_, ?_⟩
    · simp only [cnt, NN] at hk ⊢
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
      have : k.minFac * (q - k.minFac) = k - k.minFac * k.minFac := by rw [Nat.mul_sub]; omega
      rw [Nat.mul_comm] at this; omega
    · rw [Nat.mul_sub]; omega
  · intro hp h
    rcases h with h | ⟨d, hd, hb⟩
    · have := hp.two_le; omega
    · have h2 := PL_two_le d hd
      obtain ⟨hdd, t, _, ht⟩ := (mk_bit d k (by omega)).1 hb
      have hdk : d ∣ k := ⟨d + t, by rw [Nat.mul_add]; omega⟩
      rcases hp.eq_one_or_self_of_dvd d hdk with h' | h'
      · omega
      · subst h'; nlinarith

/-- `pz w l` counts the clear bits of `w` among bits `0, ..., l - 1`. -/
def pz (w l : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ r w => (1 - w % 2) + r (w / 2)) l w

theorem pz_eq : ∀ l w, pz w l = Nat.count (fun i => w.testBit i = false) l
  | 0, w => by simp [pz]
  | l + 1, w => by
    have ih := pz_eq l (w / 2)
    have e : pz w (l + 1) = (1 - w % 2) + pz (w / 2) l := rfl
    rw [e, ih, Nat.count_succ']
    simp only [Nat.testBit_succ, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [h, Nat.add_comm]

theorem count_congr' {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ l, (∀ i < l, (p i ↔ q i)) → Nat.count p l = Nat.count q l
  | 0, _ => by simp
  | l + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, count_congr' l (fun i hi => h i (by omega))]
    by_cases hp : p l
    · simp [hp, (h l (by omega)).1 hp]
    · simp [hp, mt (h l (by omega)).2 hp]

/-- The window of `CC` at bits `a, ..., a + l - 1`. -/
def win (a l : ℕ) : ℕ := (CC >>> a) % 2 ^ l

theorem count_step (a l : ℕ) (h : a + l ≤ NN) : Nat.count Nat.Prime (a + l) = Nat.count Nat.Prime a + pz (win a l) l := by
  rw [Nat.count_add, pz_eq]
  congr 1
  apply count_congr' l
  intro i hi
  rw [win, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, ← CC_prime (a + i) (by omega)]
  simp [hi]


/-- `P k`: if `k` is prime then more than `2c + 1` primes lie below `2k + 2c + 2`, where `c` counts the primes below `k`. -/
def P (k : ℕ) : Prop := k.Prime → 2 * Nat.count Nat.Prime k + 1 < Nat.count Nat.Prime (2 * k + 2 * Nat.count Nat.Prime k + 2)

/-- `W c' y' d' f k c y d`: walk over `k, ..., k + f - 1` with `c` the primes below `k` and `d` the primes below `y`; at
each prime `k` (clear bit of `CC`) move `y` to `x = 2k + 2c + 2`, update `d` from a window of `CC`, check `2c + 1 < d`;
at the end require the state `(c', y', d')`. -/
def W (c' y' d' : ℕ) (f : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ c y d => c == c' && y == y' && d == d')
    (fun _ r k c y d => decide (k < NN) && cond (CC.testBit k) (r (k + 1) c y d)
      (decide (y ≤ 2 * k + 2 * c + 2) && decide (2 * k + 2 * c + 2 ≤ NN) &&
        decide (2 * c + 1 < d + pz (win y (2 * k + 2 * c + 2 - y)) (2 * k + 2 * c + 2 - y)) &&
        r (k + 1) (c + 1) (2 * k + 2 * c + 2) (d + pz (win y (2 * k + 2 * c + 2 - y)) (2 * k + 2 * c + 2 - y)))) f

theorem W_sound (c' y' d' : ℕ) : ∀ f k c y d, Nat.count Nat.Prime k = c → Nat.count Nat.Prime y = d →
    W c' y' d' f k c y d = true →
    (∀ m, k ≤ m → m < k + f → P m) ∧ Nat.count Nat.Prime (k + f) = c' ∧ Nat.count Nat.Prime y' = d'
  | 0, k, c, y, d, hc, hd, h => by
    have e : W c' y' d' 0 k c y d = (c == c' && y == y' && d == d') := rfl
    rw [e] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    subst h1 h2 h3
    exact ⟨fun m h1 h2 => absurd h2 (by omega), hc, hd⟩
  | f + 1, k, c, y, d, hc, hd, h => by
    have e : W c' y' d' (f + 1) k c y d = (decide (k < NN) && cond (CC.testBit k) (W c' y' d' f (k + 1) c y d)
      (decide (y ≤ 2 * k + 2 * c + 2) && decide (2 * k + 2 * c + 2 ≤ NN) &&
        decide (2 * c + 1 < d + pz (win y (2 * k + 2 * c + 2 - y)) (2 * k + 2 * c + 2 - y)) &&
        W c' y' d' f (k + 1) (c + 1) (2 * k + 2 * c + 2)
          (d + pz (win y (2 * k + 2 * c + 2 - y)) (2 * k + 2 * c + 2 - y)))) := rfl
    rw [e, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, h⟩ := h
    cases hb : CC.testBit k with
    | true =>
      rw [hb, Bool.cond_true] at h
      have hnp : ¬ k.Prime := fun hp => by rw [(CC_prime k hk).2 hp] at hb; exact absurd hb (by simp)
      have hc' : Nat.count Nat.Prime (k + 1) = c := by rw [Nat.count_succ, if_neg hnp, hc]; rfl
      obtain ⟨ih1, ih2, ih3⟩ := W_sound c' y' d' f (k + 1) c y d hc' hd h
      refine ⟨fun m h1 h2 => ?_, by rw [show k + (f + 1) = k + 1 + f by omega]; exact ih2, ih3⟩
      rcases Nat.eq_or_lt_of_le h1 with h1 | h1
      · subst h1; exact fun hp => absurd hp hnp
      · exact ih1 m (by omega) (by omega)
    | false =>
      rw [hb, Bool.cond_false] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have hp : k.Prime := (CC_prime k hk).1 hb
      have hc' : Nat.count Nat.Prime (k + 1) = c + 1 := by rw [Nat.count_succ, if_pos hp, hc]
      have hx := count_step y (2 * k + 2 * c + 2 - y) (by omega)
      rw [Nat.add_sub_cancel' h1, hd] at hx
      obtain ⟨ih1, ih2, ih3⟩ := W_sound c' y' d' f (k + 1) (c + 1) _ _ hc' hx h4
      refine ⟨fun m hm1 hm2 => ?_, by rw [show k + (f + 1) = k + 1 + f by omega]; exact ih2, ih3⟩
      rcases Nat.eq_or_lt_of_le hm1 with hm1 | hm1
      · subst hm1; intro _; rw [hc, hx]; exact h3
      · exact ih1 m (by omega) (by omega)

theorem s0 : (∀ m, 0 ≤ m → m < 6019 → P m) ∧ Nat.count Nat.Prime 6019 = 785 ∧ Nat.count Nat.Prime 13592 = 1607 :=
  W_sound 785 13592 1607 6019 0 0 0 0 (Nat.count_zero _) (Nat.count_zero _) (by decide +kernel)

theorem s1 : (∀ m, 6019 ≤ m → m < 12038 → P m) ∧ Nat.count Nat.Prime 12038 = 1441 ∧ Nat.count Nat.Prime 26956 = 2957 :=
  W_sound 1441 26956 2957 6019 6019 785 13592 1607 s0.2.1 s0.2.2 (by decide +kernel)

theorem s2 : (∀ m, 12038 ≤ m → m < 18057 → P m) ∧ Nat.count Nat.Prime 18057 = 2069 ∧ Nat.count Nat.Prime 40236 = 4225 :=
  W_sound 2069 40236 4225 6019 12038 1441 26956 2957 s1.2.1 s1.2.2 (by decide +kernel)

theorem s3 : (∀ m, 18057 ≤ m → m < 24076 → P m) ∧ Nat.count Nat.Prime 24076 = 2677 ∧ Nat.count Nat.Prime 53496 = 5452 :=
  W_sound 2677 53496 5452 6019 18057 2069 40236 4225 s2.2.1 s2.2.2 (by decide +kernel)

theorem s4 : (∀ m, 24076 ≤ m → m < 30095 → P m) ∧ Nat.count Nat.Prime 30095 = 3253 ∧ Nat.count Nat.Prime 66688 = 6646 :=
  W_sound 3253 66688 6646 6019 24076 2677 53496 5452 s3.2.1 s3.2.2 (by decide +kernel)

theorem s5 : (∀ m, 30095 ≤ m → m < 36114 → P m) ∧ Nat.count Nat.Prime 36114 = 3836 ∧ Nat.count Nat.Prime 79890 = 7826 :=
  W_sound 3836 79890 7826 6019 30095 3253 66688 6646 s4.2.1 s4.2.2 (by decide +kernel)

theorem s6 : (∀ m, 36114 ≤ m → m < 42133 → P m) ∧ Nat.count Nat.Prime 42133 = 4404 ∧ Nat.count Nat.Prime 93070 = 8988 :=
  W_sound 4404 93070 8988 6019 36114 3836 79890 7826 s5.2.1 s5.2.2 (by decide +kernel)

theorem s7 : (∀ m, 42133 ≤ m → m < 48152 → P m) ∧ Nat.count Nat.Prime 48152 = 4957 ∧ Nat.count Nat.Prime 106176 = 10117 :=
  W_sound 4957 106176 10117 6019 42133 4404 93070 8988 s6.2.1 s6.2.2 (by decide +kernel)

theorem s8 : (∀ m, 48152 ≤ m → m < 54171 → P m) ∧ Nat.count Nat.Prime 54171 = 5515 ∧ Nat.count Nat.Prime 119364 = 11246 :=
  W_sound 5515 119364 11246 6019 48152 4957 106176 10117 s7.2.1 s7.2.2 (by decide +kernel)

theorem s9 : (∀ m, 54171 ≤ m → m < 60184 → P m) ∧ Nat.count Nat.Prime 60184 = 6076 ∧ Nat.count Nat.Prime 132490 = 12365 :=
  W_sound 6076 132490 12365 6013 54171 5515 119364 11246 s8.2.1 s8.2.2 (by decide +kernel)

theorem allP (m : ℕ) (hm : m < 60184) : P m := by
  by_cases a0 : m < 6019
  · exact s0.1 m (by omega) (by omega)
  by_cases a1 : m < 12038
  · exact s1.1 m (by omega) (by omega)
  by_cases a2 : m < 18057
  · exact s2.1 m (by omega) (by omega)
  by_cases a3 : m < 24076
  · exact s3.1 m (by omega) (by omega)
  by_cases a4 : m < 30095
  · exact s4.1 m (by omega) (by omega)
  by_cases a5 : m < 36114
  · exact s5.1 m (by omega) (by omega)
  by_cases a6 : m < 42133
  · exact s6.1 m (by omega) (by omega)
  by_cases a7 : m < 48152
  · exact s7.1 m (by omega) (by omega)
  by_cases a8 : m < 54171
  · exact s8.1 m (by omega) (by omega)
  · exact s9.1 m (by omega) (by omega)

end OMA.A074766R2H3

open OMA.A074766R2H3 in
theorem OMA.solution : OMA.R_oeis_a074766_R2.H3 := by
  intro n hn
  have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime n) = n := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  have h := allP _ hn hp
  rw [hc] at h
  exact Nat.nth_lt_of_lt_count h
