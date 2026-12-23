import OMAReductions.R_oeis_a238405_R1

-- Step oeis-a238405.R1.H1: hypothesis H1 of reduction oeis-a238405.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, n ≤ 1000 → (6 < n → 0 < a n) ∧     (a n = 1 ↔ n ∈ ({5, 7, 13, 16, 18, 24, 29, 71, 72, 158} : Finset ℕ))
-- Method: primes below NN = 8100 are classified by a sieve bit mask `CC` computed in the kernel. Two tables packed
-- into bit fields of single numbers give `prime k` (k ≤ 999, 13-bit fields) and `π m` (m ≤ 999, 8-bit fields); each
-- table is built from `CC` and then verified step by step (`okP`, `okI`), so only the checks are trusted. Triangular
-- numbers below 8256 are a bit mask `TR`. For n ≤ 1000, `a n` equals a computable count of `k < n` (`a_eq`). For
-- n ≤ 158 the count is computed exactly (`okA`); for 159 ≤ n ≤ 1000 a search finds two indices (`sr`), so a n ≥ 2.
-- The table, count and search checks run under `decide +kernel` in 15 chunks.
-- The sieve (`td`/`isPr`, `g`, `mk`, `CC`, `CC_prime`) and the window counting (`pz`, `win`, `count_step`) are
-- adapted from @mkahugu's earlier proofs.

namespace OMA.A238405R1H1

open OMA.S_oeis_a238405

/-- The primes below 90. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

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

theorem PL_complete : ∀ m < 90, isPr m = true → m ∈ PL := by decide +kernel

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
def NN : ℕ := 8100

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
    have h90 : k.minFac < 90 := by
      by_contra h'; have : 90 * 90 ≤ k.minFac * k.minFac := Nat.mul_le_mul (by omega) (by omega)
      simp only [NN] at hk; omega
    apply h; right
    refine ⟨k.minFac, PL_complete _ h90 (isPr_complete hm), (mk_bit _ _ (by omega)).2 ⟨hkk, ?_⟩⟩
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


/-! ### Tables of `prime k` (`k ≤ 999`) and `π m` (`m ≤ 999`), packed into bit fields of one number each -/

/-- Scan `x, x + 1, ...` for `fuel` steps; the `j`-th clear bit of `CC` met (counting from `j = k`) is stored at bits
`13 * j` of `acc`. -/
def bP (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ r x k acc => cond (CC.testBit x) (r (x + 1) k acc) (r (x + 1) (k + 1) (acc ||| x <<< (13 * k)))) fuel

/-- The prime table; it is only trusted through the checks `okP` below. -/
def PR : ℕ := bP 7920 0 1 0

/-- Field `k` of `PR` (intended: `prime k`). -/
def PRv (k : ℕ) : ℕ := (PR >>> (13 * k)) % 8192

/-- Scan `m, m + 1, ...` for `fuel` steps, keeping the number `c` of clear bits of `CC` seen; after bit `m` the count is
stored at bits `8 * m` of `acc`. -/
def bI (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ r m c acc => r (m + 1) (c + cond (CC.testBit m) 0 1) (acc ||| (c + cond (CC.testBit m) 0 1) <<< (8 * m))) fuel

/-- The prime-counting table; it is only trusted through the checks `okI` below. -/
def PIT : ℕ := bI 1000 0 0 0

/-- Field `m` of `PIT` (intended: `π m`). -/
def PIv (m : ℕ) : ℕ := (PIT >>> (8 * m)) % 256

/-- Step `i` of the prime table check: `PRv (i + 1)` is prime, below `PRv (i + 2) < NN`, and exactly one prime lies in
`[PRv (i + 1), PRv (i + 2))`. -/
def okP (i : ℕ) : Bool :=
  PRv (i + 1) < PRv (i + 2) && PRv (i + 2) < NN && !CC.testBit (PRv (i + 1)) && PRv (i + 1) ≤ 7907 &&
    pz (win (PRv (i + 1)) (PRv (i + 2) - PRv (i + 1))) (PRv (i + 2) - PRv (i + 1)) == 1

theorem okP0 : (List.range' 0 500).all okP = true := by decide +kernel
theorem okP1 : (List.range' 500 499).all okP = true := by decide +kernel

theorem PR1 : PRv 1 = 2 := by decide +kernel

theorem okP_of (i : ℕ) (hi : i < 999) : okP i = true := by
  rcases (by omega : i < 500 ∨ 500 ≤ i) with h | h
  · exact List.all_eq_true.1 okP0 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 okP1 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem PR_count : ∀ i, i < 999 → Nat.count Nat.Prime (PRv (i + 1)) = i ∧ PRv (i + 1) < NN
  | 0, _ => by rw [PR1]; exact ⟨by decide, by decide⟩
  | i + 1, hi => by
    obtain ⟨ih1, ih2⟩ := PR_count i (by omega)
    have h := okP_of i (by omega)
    simp only [okP, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, h5⟩ := h
    have := count_step (PRv (i + 1)) (PRv (i + 2) - PRv (i + 1)) (by omega)
    rw [Nat.add_sub_cancel' (by omega), ih1, h5] at this
    exact ⟨this, h2⟩

theorem prime_eq (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 999) : prime k = PRv k ∧ PRv k ≤ 7907 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have h := okP_of i (by omega)
  simp only [okP, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, _⟩ := h
  obtain ⟨hc, hN⟩ := PR_count i (by omega)
  refine ⟨?_, h4⟩
  have e := Nat.nth_count ((CC_prime _ hN).1 h3)
  rw [hc] at e
  rw [prime, Nat.add_sub_cancel, e]

/-- Step `m` of the prime-counting table check. -/
def okI (m : ℕ) : Bool := PIv (m + 1) == PIv m + pz (win (m + 1) 1) 1 && PIv (m + 1) ≤ 168

theorem okI_all : (List.range 999).all okI = true := by decide +kernel

theorem PI0 : PIv 0 = 0 := by decide +kernel

theorem PI_eq : ∀ m, m ≤ 999 → PIv m = Nat.primeCounting m ∧ PIv m ≤ 168
  | 0, _ => by rw [PI0]; exact ⟨by decide, by decide⟩
  | m + 1, hm => by
    have ih := (PI_eq m (by omega)).1
    have h := List.all_eq_true.1 okI_all m (List.mem_range.2 (by omega))
    simp only [okI, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hs := count_step (m + 1) 1 (by simp only [NN]; omega)
    refine ⟨?_, h.2⟩
    show PIv (m + 1) = Nat.count Nat.Prime (m + 1 + 1)
    rw [hs, h.1, ih]
    rfl

/-! ### Triangular numbers -/

/-- `trm c` has bit `t * (t + 1) / 2` set for each `t < c`. -/
def trm : ℕ → ℕ := Nat.rec 0 (fun t r => r ||| 2 ^ (t * (t + 1) / 2))

theorem trm_bit : ∀ c v, (trm c).testBit v = true ↔ ∃ t < c, v = t * (t + 1) / 2
  | 0, v => by simp [trm]
  | c + 1, v => by
    rw [show trm (c + 1) = trm c ||| 2 ^ (c * (c + 1) / 2) from rfl, Nat.testBit_lor, Bool.or_eq_true, trm_bit c v,
      Nat.testBit_two_pow]
    constructor
    · rintro (⟨t, ht, rfl⟩ | h)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨c, by omega, (of_decide_eq_true h).symm⟩
    · rintro ⟨t, ht, rfl⟩
      rcases (by omega : t < c ∨ t = c) with h | rfl
      · exact Or.inl ⟨t, h, rfl⟩
      · exact Or.inr (by simp)

/-- The triangular numbers below `128 * 129 / 2 = 8256`, as a bit mask. -/
def TR : ℕ := trm 128

theorem tri_iff (v : ℕ) (hv : v < 8256) : (∃ t, v = t * (t + 1) / 2) ↔ TR.testBit v = true := by
  rw [TR, trm_bit]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_, rfl⟩
    by_contra h
    have h' : 128 * 129 ≤ t * (t + 1) := Nat.mul_le_mul (by omega) (by omega)
    generalize t * (t + 1) = s at h' hv
    omega
  · rintro ⟨t, _, h⟩
    exact ⟨t, h⟩

/-! ### The count `a n` as a computable count -/

/-- The test for index `k` in `a n`, read from the tables. -/
def f (n k : ℕ) : Bool := TR.testBit (PRv k + PIv (n - k))

theorem key (n k : ℕ) (h0 : 0 < k) (hk : k < n) (hn : n ≤ 1000) :
    (∃ t : ℕ, prime k + Nat.primeCounting (n - k) = t * (t + 1) / 2) ↔ f n k = true := by
  obtain ⟨hp, hb⟩ := prime_eq k (by omega) (by omega)
  obtain ⟨hi, hb'⟩ := PI_eq (n - k) (by omega)
  rw [hp, ← hi, f, ← tri_iff _ (by omega)]

theorem a_eq (n : ℕ) (hn : n ≤ 1000) : a n = Nat.count (fun k => 0 < k ∧ f n k = true) n := by
  rw [Nat.count_eq_card_filter_range]
  unfold a
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range]
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    exact ⟨h1, h0, (key n k h0 h1 hn).1 h⟩
  · rintro ⟨h1, h0, h⟩
    exact ⟨⟨h0, h1⟩, (key n k h0 h1 hn).2 h⟩

/-- `cntU n m` counts the `k < m` with `0 < k` and `f n k`. -/
def cntU (n m : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun j r => r + cond (j != 0 && f n j) 1 0) m

theorem cntU_eq (n : ℕ) : ∀ m, cntU n m = Nat.count (fun k => 0 < k ∧ f n k = true) m
  | 0 => by simp [cntU]
  | m + 1 => by
    rw [Nat.count_succ, ← cntU_eq n m]
    show cntU n m + cond (m != 0 && f n m) 1 0 = _
    congr 1
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · cases hf : f n m
      · simp
      · simp [h.ne']

/-- Search `k, k + 1, ... < n` for indices with `f n k`; true once a second one is found (`c` counts those found). -/
def sr (n fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ r k c => k < n && cond (f n k) (c == 1 || r (k + 1) 1) (r (k + 1) c)) fuel

theorem sr_sound (n : ℕ) : ∀ fuel k c, 0 < k → c ≤ Nat.count (fun k => 0 < k ∧ f n k = true) k →
    sr n fuel k c = true → 2 ≤ Nat.count (fun k => 0 < k ∧ f n k = true) n
  | 0, _, _, _, _, h => by simp [sr] at h
  | fuel + 1, k, c, hk, hc, h => by
    have e : sr n (fuel + 1) k c = (k < n && cond (f n k) (c == 1 || sr n fuel (k + 1) 1) (sr n fuel (k + 1) c)) := rfl
    rw [e] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hkn, h⟩ := h
    have hs := Nat.count_succ (fun k => 0 < k ∧ f n k = true) k
    cases hf : f n k
    · rw [hf] at h
      simp only [hf, Bool.false_eq_true, and_false, if_false, add_zero] at hs
      exact sr_sound n fuel (k + 1) c (by omega) (by omega) h
    · rw [hf] at h
      simp only [hf, and_true, if_pos hk] at hs
      simp only [cond_true, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · have := Nat.count_monotone (fun k => 0 < k ∧ f n k = true) (show k + 1 ≤ n by omega)
        omega
      · exact sr_sound n fuel (k + 1) 1 (by omega) (by omega) h

/-! ### The finite checks -/

/-- Membership in the exceptional set. -/
def inS (n : ℕ) : Bool :=
  n == 5 || n == 7 || n == 13 || n == 16 || n == 18 || n == 24 || n == 29 || n == 71 || n == 72 || n == 158

theorem inS_iff (n : ℕ) : inS n = true ↔ n ∈ ({5, 7, 13, 16, 18, 24, 29, 71, 72, 158} : Finset ℕ) := by
  simp [inS, or_assoc]

/-- For `n ≤ 158`: the exact count is positive when `n > 6`, and equals `1` exactly on the exceptional set. -/
def okA (n : ℕ) : Bool := (n ≤ 6 || 0 < cntU n n) && ((cntU n n == 1) == inS n)

theorem okA0 : (List.range' 0 100).all okA = true := by decide +kernel
theorem okA1 : (List.range' 100 59).all okA = true := by decide +kernel

theorem okA_of (n : ℕ) (h : n ≤ 158) : okA n = true := by
  rcases (by omega : n < 100 ∨ 100 ≤ n) with h' | h'
  · exact List.all_eq_true.1 okA0 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 okA1 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem okB0 : (List.range' 159 101).all (fun n => sr n n 1 0) = true := by decide +kernel
theorem okB1 : (List.range' 260 100).all (fun n => sr n n 1 0) = true := by decide +kernel
theorem okB2 : (List.range' 360 100).all (fun n => sr n n 1 0) = true := by decide +kernel
theorem okB3 : (List.range' 460 100).all (fun n => sr n n 1 0) = true := by decide +kernel
theorem okB4 : (List.range' 560 100).all (fun n => sr n n 1 0) = true := by decide +kernel
theorem okB5 : (List.range' 660 100).all (fun n => sr n n 1 0) = true := by decide +kernel
theorem okB6 : (List.range' 760 100).all (fun n => sr n n 1 0) = true := by decide +kernel
theorem okB7 : (List.range' 860 141).all (fun n => sr n n 1 0) = true := by decide +kernel

theorem okB_of (n : ℕ) (h1 : 159 ≤ n) (h2 : n ≤ 1000) : sr n n 1 0 = true := by
  by_cases h0 : n < 260
  · exact List.all_eq_true.1 okB0 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h1 : n < 360
  · exact List.all_eq_true.1 okB1 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h2 : n < 460
  · exact List.all_eq_true.1 okB2 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h3 : n < 560
  · exact List.all_eq_true.1 okB3 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h4 : n < 660
  · exact List.all_eq_true.1 okB4 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h5 : n < 760
  · exact List.all_eq_true.1 okB5 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h6 : n < 860
  · exact List.all_eq_true.1 okB6 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  exact List.all_eq_true.1 okB7 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem main_h1 : ∀ n : ℕ, n ≤ 1000 → (6 < n → 0 < a n) ∧
    (a n = 1 ↔ n ∈ ({5, 7, 13, 16, 18, 24, 29, 71, 72, 158} : Finset ℕ)) := by
  intro n hn
  rw [a_eq n hn, ← inS_iff]
  by_cases h : n ≤ 158
  · have hA := okA_of n h
    rw [← cntU_eq]
    simp only [okA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hA
    obtain ⟨h1, h2⟩ := hA
    refine ⟨fun h6 => by omega, ?_⟩
    rw [← h2]
    simp
  · have hB := sr_sound n n 1 0 (by omega) (Nat.zero_le _) (okB_of n (by omega) hn)
    have hS : inS n = false := by simp [inS]; omega
    rw [hS]
    constructor
    · intro; omega
    · constructor
      · intro; omega
      · simp

end OMA.A238405R1H1

theorem OMA.solution : OMA.R_oeis_a238405_R1.H1 := by
  exact OMA.A238405R1H1.main_h1
