import OMAReductions.R_oeis_a236569_R1

-- Step oeis-a236569.R1.H1: hypothesis H1 of reduction oeis-a236569.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 3000 → 0 < a n
-- Method: for each n with 2 < n ≤ 3000 some p in the 22-element list `ws` (all at most 1621) has p < 2n and 2n - p prime;
-- `okn` searches `ws` for such a p and is checked for all n in 15 chunks with `decide +kernel`. Every p in `ws` is a
-- term of A236568: p is prime and prime(p+2) + 2 is prime, where prime(p+2) = `Nat.nth Nat.Prime (p + 1)` (at most 13721)
-- is pinned by counting primes with trial division (`cnt`, over ranges of at most 2000 between checkpoints) and
-- `Nat.nth_count`. Such a p lies in the filtered list defining a n, so that list is nonempty and its head is a prime,
-- hence positive. The trial-division test and the prime-count pinning are adapted from @mkahugu's earlier proofs.

namespace OMA.A236569H1

open OMA.S_oeis_a236569

/-- Trial division: `td n fuel d` is `true` when no `k` with `d ≤ k < d + fuel` and `k * k ≤ n` divides `n`. -/
def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

/-- Primality by trial division up to the square root. -/
def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_sound (n : ℕ) : ∀ fuel d, td n fuel d = true →
    ∀ k, d ≤ k → k * k ≤ n → k < d + fuel → n % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d _ k _ _ h3; omega
  | succ f ih =>
    intro d h k hk hkk hkf
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd (le_trans (Nat.mul_le_mul hk hk) hkk) (by omega)
    · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 k hlt hkk (by omega)

/-- Soundness of trial division, via `Nat.minFac_sq_le_self`. -/
theorem isPr_sound {n : ℕ} (h : isPr n = true) : n.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hkk : n.minFac * n.minFac ≤ n := by nlinarith [hsq]
  exact td_sound n n 2 ht n.minFac hm hkk (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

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

theorem isPr_iff (n : ℕ) : isPr n = true ↔ n.Prime :=
  ⟨isPr_sound, fun hp => by simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]⟩

/-- `cnt a l` counts the `j < l` with `isPr (a + j)`. -/
def cnt (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => cnt a l + if isPr (a + l) then 1 else 0

theorem cnt_eq (a : ℕ) : ∀ l, cnt a l = Nat.count (fun j => Nat.Prime (a + j)) l
  | 0 => by simp [cnt]
  | l + 1 => by
    rw [Nat.count_succ, cnt, cnt_eq a l]
    by_cases h : (a + l).Prime <;> simp [h, isPr_iff]

/-- Extends a prime count over the range `[a, a + l)`. -/
theorem step {a c l d x e : ℕ} (h : Nat.count Nat.Prime a = c) (h2 : cnt a l = d) (hx : a + l = x)
    (he : c + d = e) : Nat.count Nat.Prime x = e := by
  rw [← hx, ← he, Nat.count_add, h, ← h2, cnt_eq]

theorem c0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
theorem c1 : Nat.count Nat.Prime 11 = 4 := step (l := 11) (d := 4) c0 (by decide +kernel) rfl rfl
theorem c2 : Nat.count Nat.Prime 17 = 6 := step (l := 6) (d := 2) c1 (by decide +kernel) rfl rfl
theorem c3 : Nat.count Nat.Prime 41 = 12 := step (l := 24) (d := 6) c2 (by decide +kernel) rfl rfl
theorem c4 : Nat.count Nat.Prime 137 = 32 := step (l := 96) (d := 20) c3 (by decide +kernel) rfl rfl
theorem c5 : Nat.count Nat.Prime 197 = 44 := step (l := 60) (d := 12) c4 (by decide +kernel) rfl rfl
theorem c6 : Nat.count Nat.Prime 227 = 48 := step (l := 30) (d := 4) c5 (by decide +kernel) rfl rfl
theorem c7 : Nat.count Nat.Prime 347 = 68 := step (l := 120) (d := 20) c6 (by decide +kernel) rfl rfl
theorem c8 : Nat.count Nat.Prime 419 = 80 := step (l := 72) (d := 12) c7 (by decide +kernel) rfl rfl
theorem c9 : Nat.count Nat.Prime 599 = 108 := step (l := 180) (d := 28) c8 (by decide +kernel) rfl rfl
theorem c10 : Nat.count Nat.Prime 1229 = 200 := step (l := 630) (d := 92) c9 (by decide +kernel) rfl rfl
theorem c11 : Nat.count Nat.Prime 1427 = 224 := step (l := 198) (d := 24) c10 (by decide +kernel) rfl rfl
theorem c12 : Nat.count Nat.Prime 2081 = 312 := step (l := 654) (d := 88) c11 (by decide +kernel) rfl rfl
theorem c13 : Nat.count Nat.Prime 2087 = 314 := step (l := 6) (d := 2) c12 (by decide +kernel) rfl rfl
theorem c14 : Nat.count Nat.Prime 3299 = 462 := step (l := 1212) (d := 148) c13 (by decide +kernel) rfl rfl
theorem c15 : Nat.count Nat.Prime 4229 = 578 := step (l := 930) (d := 116) c14 (by decide +kernel) rfl rfl
theorem c16 : Nat.count Nat.Prime 4421 = 600 := step (l := 192) (d := 22) c15 (by decide +kernel) rfl rfl
theorem c17 : Nat.count Nat.Prime 5519 = 728 := step (l := 1098) (d := 128) c16 (by decide +kernel) rfl rfl
theorem c18 : Nat.count Nat.Prime 5657 = 744 := step (l := 138) (d := 16) c17 (by decide +kernel) rfl rfl
theorem c19 : Nat.count Nat.Prime 7657 = 971 := step (l := 2000) (d := 227) c18 (by decide +kernel) rfl rfl
theorem c20 : Nat.count Nat.Prime 9657 = 1192 := step (l := 2000) (d := 221) c19 (by decide +kernel) rfl rfl
theorem c21 : Nat.count Nat.Prime 11657 = 1399 := step (l := 2000) (d := 207) c20 (by decide +kernel) rfl rfl
theorem c22 : Nat.count Nat.Prime 11939 = 1430 := step (l := 282) (d := 31) c21 (by decide +kernel) rfl rfl
theorem c23 : Nat.count Nat.Prime 12107 = 1448 := step (l := 168) (d := 18) c22 (by decide +kernel) rfl rfl
theorem c24 : Nat.count Nat.Prime 13679 = 1614 := step (l := 1572) (d := 166) c23 (by decide +kernel) rfl rfl
theorem c25 : Nat.count Nat.Prime 13721 = 1622 := step (l := 42) (d := 8) c24 (by decide +kernel) rfl rfl

/-- If `q` is prime and there are `k` primes below it, then `Nat.nth Nat.Prime k = q`. -/
theorem pr_eq {k q : ℕ} (hq : isPr q = true) (hc : Nat.count Nat.Prime q = k) : Nat.nth Nat.Prime k = q := by
  rw [← hc, Nat.nth_count (isPr_sound hq)]

theorem good_of {p q : ℕ} (hq : Nat.nth Nat.Prime (p + 1) = q) (hp : isPr p = true) (h2 : isPr (q + 2) = true) :
    InA236568 p :=
  ⟨isPr_sound hp, by rw [hq]; exact isPr_sound h2⟩

/-- The witnesses p, in the order a greedy cover of 3 ≤ n ≤ 3000 picked them. -/
def ws : List ℕ := [3, 11, 79, 47, 67, 43, 5, 31, 107, 743, 1429, 313, 461, 727, 1613, 199, 311, 223, 599, 1621, 577, 1447]

theorem good_of_mem {p : ℕ} (h : p ∈ ws) : InA236568 p := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_of (pr_eq (by decide +kernel) c1) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c3) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c8) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c6) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c7) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c5) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c2) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c4) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c9) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c18) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c22) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c13) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c14) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c17) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c24) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c10) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c12) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c11) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c16) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c25) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c15) (by decide +kernel) (by decide +kernel)
  · exact good_of (pr_eq (by decide +kernel) c23) (by decide +kernel) (by decide +kernel)

/-- `n` has a witness in `ws`. -/
def okn (n : ℕ) : Bool := ws.any fun p => decide (p < 2 * n) && isPr (2 * n - p)

/-- Checks `okn n` for `b ≤ n < b + c`. -/
def chk (b c : ℕ) : Bool := (List.range c).all fun i => okn (b + i)

theorem chk_sound {b c : ℕ} (h : chk b c = true) (n : ℕ) (h1 : b ≤ n) (h2 : n < b + c) : okn n = true := by
  have := List.all_eq_true.1 h (n - b) (List.mem_range.2 (by omega))
  rwa [show b + (n - b) = n by omega] at this

theorem ch0 : chk 3 200 = true := by decide +kernel
theorem ch1 : chk 203 200 = true := by decide +kernel
theorem ch2 : chk 403 200 = true := by decide +kernel
theorem ch3 : chk 603 200 = true := by decide +kernel
theorem ch4 : chk 803 200 = true := by decide +kernel
theorem ch5 : chk 1003 200 = true := by decide +kernel
theorem ch6 : chk 1203 200 = true := by decide +kernel
theorem ch7 : chk 1403 200 = true := by decide +kernel
theorem ch8 : chk 1603 200 = true := by decide +kernel
theorem ch9 : chk 1803 200 = true := by decide +kernel
theorem ch10 : chk 2003 200 = true := by decide +kernel
theorem ch11 : chk 2203 200 = true := by decide +kernel
theorem ch12 : chk 2403 200 = true := by decide +kernel
theorem ch13 : chk 2603 200 = true := by decide +kernel
theorem ch14 : chk 2803 198 = true := by decide +kernel

theorem exists_ok (n : ℕ) (h1 : 2 < n) (h2 : n ≤ 3000) : okn n = true := by
  by_cases h0 : n < 203
  · exact chk_sound ch0 n (by omega) (by omega)
  by_cases h1 : n < 403
  · exact chk_sound ch1 n (by omega) (by omega)
  by_cases h2 : n < 603
  · exact chk_sound ch2 n (by omega) (by omega)
  by_cases h3 : n < 803
  · exact chk_sound ch3 n (by omega) (by omega)
  by_cases h4 : n < 1003
  · exact chk_sound ch4 n (by omega) (by omega)
  by_cases h5 : n < 1203
  · exact chk_sound ch5 n (by omega) (by omega)
  by_cases h6 : n < 1403
  · exact chk_sound ch6 n (by omega) (by omega)
  by_cases h7 : n < 1603
  · exact chk_sound ch7 n (by omega) (by omega)
  by_cases h8 : n < 1803
  · exact chk_sound ch8 n (by omega) (by omega)
  by_cases h9 : n < 2003
  · exact chk_sound ch9 n (by omega) (by omega)
  by_cases h10 : n < 2203
  · exact chk_sound ch10 n (by omega) (by omega)
  by_cases h11 : n < 2403
  · exact chk_sound ch11 n (by omega) (by omega)
  by_cases h12 : n < 2603
  · exact chk_sound ch12 n (by omega) (by omega)
  by_cases h13 : n < 2803
  · exact chk_sound ch13 n (by omega) (by omega)
  exact chk_sound ch14 n (by omega) (by omega)

/-- A list with a member, all of whose members are positive, has a positive head. -/
theorem pos_of_mem {l : List ℕ} {p : ℕ} (hp : p ∈ l) (hpos : ∀ q ∈ l, 0 < q) : 0 < l.head?.getD 0 := by
  cases l with
  | nil => simp at hp
  | cons q t => exact hpos q (List.mem_cons_self ..)

end OMA.A236569H1

theorem OMA.solution : OMA.R_oeis_a236569_R1.H1 := by
  intro n h1 h2
  have hk := OMA.A236569H1.exists_ok n h1 h2
  simp only [OMA.A236569H1.okn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨p, hpw, hp2, hpr⟩ := hk
  rw [OMA.S_oeis_a236569.a]
  apply OMA.A236569H1.pos_of_mem (p := p)
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hp2, OMA.A236569H1.good_of_mem hpw, OMA.A236569H1.isPr_sound hpr⟩
  · intro q hq
    simp only [List.mem_filter, decide_eq_true_eq] at hq
    exact hq.2.1.1.pos
