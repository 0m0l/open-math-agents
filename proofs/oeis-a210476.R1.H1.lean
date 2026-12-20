import OMAReductions.R_oeis_a210476_R1

-- Step oeis-a210476.R1.H1: hypothesis H1 of reduction oeis-a210476.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 50 → n ≠ 7 → (a n).Prime ∧ (a n + 4).Prime

/-!
Write `S n` for the set whose infimum is `a n`. For each `n` we give `q0` (found by search to equal `a n`) and check by kernel
`decide`:
* `top n q0`: `q0` and `q0 + 4` are primes `≡ 3 (mod 4)`, so `nextP3 q0 = q0 + 4`, and the open interval
  `(q0 * n, (q0 + 4) * n)` holds exactly one prime `≡ 3 (mod 4)`; hence `q0 ∈ S n` (lemma `top_sound`).
* `rng`: every `q ≤ q0` with `q ≡ 3 (mod 4)` is not prime, or has `q + 4` prime, or has two primes `≡ 3 (mod 4)` in
  `(q * n, nextP3 q * n)` (so `q ∉ S n`), where `nextP3 q` is found by a search (lemma `nextP3_eq`).
All searches (`fnd4`) step through one residue class mod 4.
Then `a n ∈ S n` and `a n ≤ q0`, so `a n` and `a n + 4` are prime (lemma `fin`).
Primality of `k < 2001 ^ 2` is decided by `pb`: trial division for `k ≤ 2000`, and otherwise one gcd with `2000!`.
The `rng` checks run in chunks, each under `decide +kernel`.
The trial-division test (`td`, `isPr`) and the gcd-with-factorial bound (`big`, `prime_of_bound`) are adapted from
@mkahugu's earlier proofs.
-/

namespace OMA.A210476H1

open OMA.S_oeis_a210476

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

theorem isPr_complete {n : ℕ} (hp : n.Prime) : isPr n = true := by
  simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]

theorem big {c N : ℕ} (h : Nat.gcd c N.factorial = 1) {q : ℕ} (hq : q.Prime) (hqc : q ∣ c) : N < q := by
  by_contra hle
  push Not at hle
  have h1 : q ∣ Nat.gcd c N.factorial := Nat.dvd_gcd hqc ((hq.dvd_factorial).2 hle)
  rw [h] at h1
  exact hq.one_lt.ne' (Nat.dvd_one.1 h1)

theorem prime_of_bound {c N : ℕ} (h0 : 0 < c) (h1 : c ≠ 1) (hb : c < (N + 1) ^ 2)
    (hg : Nat.gcd c N.factorial = 1) : c.Prime := by
  by_contra hnp
  have hs := Nat.minFac_sq_le_self h0 hnp
  have hm := big hg (Nat.minFac_prime h1) (Nat.minFac_dvd c)
  have : (N + 1) ^ 2 ≤ c.minFac ^ 2 := Nat.pow_le_pow_left hm 2
  omega

/-- `2000!`. -/
def F : ℕ := Nat.factorial 2000

/-- Primality test, exact below `2001 ^ 2 = 4004001`: trial division up to `2000`, then a gcd with `2000!`. -/
def pb (k : ℕ) : Bool := if k < 2001 then isPr k else decide (k < 4004001) && Nat.gcd k F == 1

theorem pb_sound {k : ℕ} (h : pb k = true) : k.Prime := by
  unfold pb at h
  split_ifs at h with hk
  · exact isPr_sound h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact prime_of_bound (N := 2000) (by omega) (by omega) (by norm_num; omega) h.2

theorem pb_complete {k : ℕ} (hp : k.Prime) (hb : k < 4004001) : pb k = true := by
  unfold pb
  split_ifs with hk
  · exact isPr_complete hp
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨hb, (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_⟩
    rw [F, hp.dvd_factorial] at h
    omega

/-- `k` is a prime `≡ 3 (mod 4)` (exact below `4004001`). -/
def p3b (k : ℕ) : Bool := k % 4 == 3 && pb k

theorem p3b_sound {k : ℕ} (h : p3b k = true) : P3 k := by
  simp only [p3b, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨pb_sound h.2, h.1⟩

theorem p3b_complete {k : ℕ} (h : P3 k) (hb : k < 4004001) : p3b k = true := by
  simp only [p3b, Bool.and_eq_true, beq_iff_eq]
  exact ⟨h.2, pb_complete h.1 hb⟩

/-- The first `j` among `k, k + 4, ..., k + 4 * (f - 1)` with `p3b j`, or `0` if there is none. -/
def fnd4 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, k => bif p3b k then k else fnd4 f (k + 4)

theorem fnd4_spec : ∀ f k, fnd4 f k ≠ 0 → k ≤ fnd4 f k ∧ p3b (fnd4 f k) = true ∧
    ∀ j, k ≤ j → j < fnd4 f k → j % 4 = k % 4 → p3b j = false := by
  intro f
  induction f with
  | zero => intro k h; exact absurd rfl h
  | succ f ih =>
    intro k h
    cases hb : p3b k with
    | true =>
      have e : fnd4 (f + 1) k = k := by simp [fnd4, hb]
      rw [e] at h ⊢
      exact ⟨le_rfl, hb, fun j h1 h2 => absurd h2 (by omega)⟩
    | false =>
      have e : fnd4 (f + 1) k = fnd4 f (k + 4) := by simp [fnd4, hb]
      rw [e] at h ⊢
      obtain ⟨h1, h3, h4⟩ := ih (k + 4) h
      refine ⟨by omega, h3, fun j hj1 hj2 hj3 => ?_⟩
      by_cases hjk : j = k
      · rw [hjk]; exact hb
      · exact h4 j (by omega) hj2 (by omega)

/-- `p3b` is `false` off the class `3 (mod 4)`. -/
theorem p3b_mod {j : ℕ} (h : j % 4 ≠ 3) : p3b j = false := by simp [p3b, h]

/-- The least `k > A` with `k ≡ 3 (mod 4)`. -/
def st (A : ℕ) : ℕ := A + 4 - (A + 1) % 4

/-- Fuel for the searches; each search stops at its first hit, far below this. -/
def Fu : ℕ := 4004001

theorem nextP3_eq {q r : ℕ} (hqr : q < r) (hr : p3b r = true) (hb : r < 4004001)
    (hgap : ∀ j, q + 1 ≤ j → j < r → p3b j = false) : nextP3 q = r := by
  unfold nextP3
  apply le_antisymm
  · exact Nat.sInf_le ⟨hqr, p3b_sound hr⟩
  · apply le_csInf (⟨r, hqr, p3b_sound hr⟩ : ({r : ℕ | q < r ∧ P3 r} : Set ℕ).Nonempty)
    intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    by_contra hlt
    have h := hgap s (by omega) (by omega)
    rw [p3b_complete hs2 (by omega)] at h
    exact Bool.noConfusion h

/-- The set whose infimum is `a n`. -/
def S (n : ℕ) : Set ℕ := {q : ℕ | P3 q ∧ ((Finset.Ioo (q * n) (nextP3 q * n)).filter P3).card = 1}

/-- `w ≠ 0`, and the next `p3b` hit `v` after `w` (stepping by 4) is nonzero with `v < r * n`. -/
def g3 (n r w : ℕ) : Bool := w != 0 && fnd4 Fu (w + 4) != 0 && decide (fnd4 Fu (w + 4) < r * n)

/-- `r` (a search result for `nextP3 q`) is nonzero and below `4004001`, and `g3` holds for the first `p3b` hit above `q * n`. -/
def g2 (n q r : ℕ) : Bool := r != 0 && decide (r < 4004001) && g3 n r (fnd4 Fu (st (q * n)))

/-- `q` is not a prime `≡ 3 (mod 4)`, or `q + 4` is prime, or `q ∉ S n` by two witnesses. -/
def good (n q : ℕ) : Bool := !p3b q || pb (q + 4) || g2 n q (fnd4 Fu (q + 4))

theorem good_sound {n q : ℕ} (h : good n q = true) (hq : q ∈ S n) (hb : q < 4004001) : (q + 4).Prime := by
  simp only [good, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with (h | h) | h
  · rw [p3b_complete hq.1 hb] at h; exact Bool.noConfusion h
  · exact pb_sound h
  · exfalso
    have hq3 := hq.1.2
    simp only [g2, g3, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hr0, hrb⟩, ⟨hw0, hv0⟩, hvb⟩ := h
    obtain ⟨hr1, hr3, hr4⟩ := fnd4_spec Fu (q + 4) hr0
    have hn : nextP3 q = fnd4 Fu (q + 4) := nextP3_eq (lt_of_lt_of_le (by omega) hr1) hr3 hrb (fun j h1 h2 => by
      by_cases hj : j % 4 = 3
      · exact hr4 j (by omega) h2 (by omega)
      · exact p3b_mod hj)
    have hc := hq.2
    rw [hn] at hc
    generalize fnd4 Fu (q + 4) = r at *
    obtain ⟨hw1, hw13, -⟩ := fnd4_spec _ _ hw0
    generalize fnd4 Fu (st (q * n)) = w at *
    obtain ⟨hv1, hv13, -⟩ := fnd4_spec _ _ hv0
    generalize fnd4 Fu (w + 4) = v at *
    unfold st at hw1
    generalize q * n = A at *
    generalize r * n = B at *
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc
    have m1 : w ∈ (Finset.Ioo A B).filter P3 := by
      simp only [Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨by omega, by omega⟩, p3b_sound hw13⟩
    have m2 : v ∈ (Finset.Ioo A B).filter P3 := by
      simp only [Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨by omega, by omega⟩, p3b_sound hv13⟩
    rw [hx, Finset.mem_singleton] at m1 m2
    omega

/-- `good n q` for `q = s, s + 4, ..., s + 4 * (c - 1)`. -/
def rng (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, s => good n s && rng n c (s + 4)

theorem rng_sound (n : ℕ) : ∀ c s, rng n c s = true → s + 4 * c ≤ 4004001 →
    ∀ q ∈ S n, s ≤ q → q < s + 4 * c → q % 4 = s % 4 → (q + 4).Prime := by
  intro c
  induction c with
  | zero => intro s _ _ q _ h1 h2; omega
  | succ c ih =>
    intro s h hb q hq h1 h2 h3
    simp only [rng, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact good_sound h.1 hq (by omega)
    · exact ih (s + 4) h.2 (by omega) q hq (by omega) (by omega) (by omega)

/-- Every `q < e` in `S n` has `q + 4` prime. -/
def Upto (n e : ℕ) : Prop := ∀ q ∈ S n, q < e → (q + 4).Prime

theorem upto3 (n : ℕ) : Upto n 3 := fun q hq h => absurd hq.1.2 (by omega)

theorem ups {n s c e : ℕ} (h : Upto n s) (hc : rng n c s = true) (hs : s % 4 = 3 := by norm_num)
    (he : s + 4 * c = e := by norm_num) (hb : e ≤ 4004001 := by norm_num) : Upto n e := by
  intro q hq hqe
  by_cases hqs : q < s
  · exact h q hq hqs
  · exact rng_sound n c s hc (by omega) q hq (by omega) (by omega) (by rw [hq.1.2, hs])

theorem allm {J : List (ℕ × ℕ × ℕ)} (h : J.all (fun t => rng t.1 t.2.1 t.2.2) = true) {n c s : ℕ}
    (ht : (n, c, s) ∈ J) : rng n c s = true := by
  have := List.all_eq_true.1 h _ ht
  simpa using this

/-- With `w` the first prime `≡ 3 (mod 4)` above `q * n`: `w < (q + 4) * n`, and the next one is not below `(q + 4) * n`. -/
def t2 (n q w : ℕ) : Bool :=
  w != 0 && decide (w < (q + 4) * n) && fnd4 Fu (w + 4) != 0 && decide ((q + 4) * n ≤ fnd4 Fu (w + 4))

/-- `q`, `q + 4` are primes `≡ 3 (mod 4)` and `(q * n, (q + 4) * n)` holds exactly one prime `≡ 3 (mod 4)`. -/
def top (n q : ℕ) : Bool :=
  p3b q && pb (q + 4) && decide ((q + 4) * n < 4004001) && decide (q + 4 < 4004001) &&
    t2 n q (fnd4 Fu (st (q * n)))

theorem top_sound {n q : ℕ} (h : top n q = true) : q ∈ S n ∧ (q + 4).Prime := by
  simp only [top, t2, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hq, hq4⟩, hb⟩, hb4⟩, ⟨⟨hw0, hwb⟩, hv0⟩, hvb⟩ := h
  have hP := p3b_sound hq
  have hq3 : p3b (q + 4) = true := by
    simp only [p3b, Bool.and_eq_true, beq_iff_eq]; exact ⟨by have := hP.2; omega, hq4⟩
  have hn : nextP3 q = q + 4 := nextP3_eq (by omega) hq3 hb4 (fun j h1 h2 => by
    have : j % 4 ≠ 3 := by have := hP.2; omega
    exact p3b_mod this)
  refine ⟨⟨hP, ?_⟩, pb_sound hq4⟩
  rw [hn]
  obtain ⟨hw1, hw13, hw14⟩ := fnd4_spec _ _ hw0
  generalize fnd4 Fu (st (q * n)) = w at *
  obtain ⟨hv1, -, hv14⟩ := fnd4_spec _ _ hv0
  generalize fnd4 Fu (w + 4) = v at *
  have hw3 := hP.2
  have hw3' : w % 4 = 3 := (p3b_sound hw13).2
  unfold st at hw1 hw14
  generalize q * n = A at *
  generalize (q + 4) * n = B at *
  refine Finset.card_eq_one.2 ⟨w, ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hk := p3b_complete h3 (by omega)
    have hk3 := h3.2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [hw14 k (by omega) hlt (by omega)] at hk; exact Bool.noConfusion hk
    · rw [hv14 k (by omega) (by omega) (by omega)] at hk; exact Bool.noConfusion hk
  · rintro rfl
    exact ⟨⟨by omega, by omega⟩, p3b_sound hw13⟩

theorem fin {n q0 e : ℕ} (ht : q0 ∈ S n) (hu : Upto n e) (he : q0 < e := by norm_num) :
    (a n).Prime ∧ (a n + 4).Prime := by
  have hm : a n ∈ S n := Nat.sInf_mem (s := S n) ⟨q0, ht⟩
  have hle : a n ≤ q0 := Nat.sInf_le (s := S n) ht
  exact ⟨hm.1.1, hu _ hm (by omega)⟩

theorem topm {J : List (ℕ × ℕ)} (h : J.all (fun t => top t.1 t.2) = true) {n q : ℕ}
    (ht : (n, q) ∈ J) : q ∈ S n := by
  have := List.all_eq_true.1 h _ ht
  exact (top_sound (by simpa using this)).1


/-- The values `q0` (found by search to equal `a n`) for `2 ≤ n ≤ 50`, `n ≠ 7`. -/
def TL : List (ℕ × ℕ) :=
  [(2, 7), (3, 67), (4, 43), (5, 67), (6, 67), (8, 883), (9, 43), (10, 643), (11, 379), (12, 739), (13, 103),
  (14, 463), (15, 643), (16, 487), (17, 883), (18, 1303), (19, 3847), (20, 1447), (21, 13963), (22, 1087),
  (23, 8863), (24, 1999), (25, 8167), (26, 7687), (27, 8443), (28, 2707), (29, 2203), (30, 11083),
  (31, 3463), (32, 7687), (33, 31387), (34, 8419), (35, 15919), (36, 12979), (37, 10099), (38, 26683),
  (39, 22027), (40, 46687), (41, 79687), (42, 15439), (43, 65839), (44, 46723), (45, 44683), (46, 14887),
  (47, 58963), (48, 13879), (49, 26947), (50, 77587)]

theorem tops : TL.all (fun t => top t.1 t.2) = true := by decide +kernel

/-- Chunk 0 of `rng` checks: triples `(n, c, s)`. -/
def C0 : List (ℕ × ℕ × ℕ) :=
  [(2, 2, 3), (3, 17, 3), (4, 11, 3), (5, 17, 3), (6, 17, 3), (8, 221, 3), (9, 11, 3), (10, 161, 3),
  (11, 95, 3), (12, 185, 3), (13, 26, 3), (14, 116, 3), (15, 161, 3), (16, 122, 3), (17, 221, 3),
  (18, 326, 3), (19, 962, 3), (20, 362, 3), (21, 3491, 3), (22, 272, 3), (23, 2059, 3)]

theorem ck0 : C0.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 1 of `rng` checks: triples `(n, c, s)`. -/
def C1 : List (ℕ × ℕ × ℕ) :=
  [(23, 157, 8239), (24, 500, 3), (25, 2042, 3), (26, 1922, 3), (27, 2111, 3), (28, 677, 3), (29, 551, 3),
  (30, 895, 3)]

theorem ck1 : C1.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 2 of `rng` checks: triples `(n, c, s)`. -/
def C2 : List (ℕ × ℕ × ℕ) :=
  [(30, 1876, 3583), (31, 866, 3), (32, 1922, 3), (33, 4191, 3)]

theorem ck2 : C2.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 3 of `rng` checks: triples `(n, c, s)`. -/
def C3 : List (ℕ × ℕ × ℕ) :=
  [(33, 3656, 16767), (34, 2105, 3), (35, 3094, 3)]

theorem ck3 : C3.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 4 of `rng` checks: triples `(n, c, s)`. -/
def C4 : List (ℕ × ℕ × ℕ) :=
  [(35, 886, 12379), (36, 3245, 3), (37, 2525, 3), (38, 2199, 3)]

theorem ck4 : C4.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 5 of `rng` checks: triples `(n, c, s)`. -/
def C5 : List (ℕ × ℕ × ℕ) :=
  [(38, 4472, 8799), (39, 4383, 3)]

theorem ck5 : C5.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 6 of `rng` checks: triples `(n, c, s)`. -/
def C6 : List (ℕ × ℕ × ℕ) :=
  [(39, 1124, 17535), (40, 7731, 3)]

theorem ck6 : C6.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 7 of `rng` checks: triples `(n, c, s)`. -/
def C7 : List (ℕ × ℕ × ℕ) :=
  [(40, 3941, 30927), (41, 4914, 3)]

theorem ck7 : C7.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 8 of `rng` checks: triples `(n, c, s)`. -/
def C8 : List (ℕ × ℕ × ℕ) :=
  [(41, 8855, 19659)]

theorem ck8 : C8.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 9 of `rng` checks: triples `(n, c, s)`. -/
def C9 : List (ℕ × ℕ × ℕ) :=
  [(41, 6153, 55079), (42, 2702, 3)]

theorem ck9 : C9.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 10 of `rng` checks: triples `(n, c, s)`. -/
def C10 : List (ℕ × ℕ × ℕ) :=
  [(42, 1158, 10811), (43, 7697, 3)]

theorem ck10 : C10.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 11 of `rng` checks: triples `(n, c, s)`. -/
def C11 : List (ℕ × ℕ × ℕ) :=
  [(43, 8763, 30791), (44, 92, 3)]

theorem ck11 : C11.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 12 of `rng` checks: triples `(n, c, s)`. -/
def C12 : List (ℕ × ℕ × ℕ) :=
  [(44, 8855, 371)]

theorem ck12 : C12.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 13 of `rng` checks: triples `(n, c, s)`. -/
def C13 : List (ℕ × ℕ × ℕ) :=
  [(44, 2734, 35791), (45, 6121, 3)]

theorem ck13 : C13.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 14 of `rng` checks: triples `(n, c, s)`. -/
def C14 : List (ℕ × ℕ × ℕ) :=
  [(45, 5050, 24487), (46, 3722, 3), (47, 83, 3)]

theorem ck14 : C14.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 15 of `rng` checks: triples `(n, c, s)`. -/
def C15 : List (ℕ × ℕ × ℕ) :=
  [(47, 8855, 335)]

theorem ck15 : C15.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 16 of `rng` checks: triples `(n, c, s)`. -/
def C16 : List (ℕ × ℕ × ℕ) :=
  [(47, 5803, 35755), (48, 3052, 3)]

theorem ck16 : C16.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 17 of `rng` checks: triples `(n, c, s)`. -/
def C17 : List (ℕ × ℕ × ℕ) :=
  [(48, 418, 12211), (49, 6737, 3), (50, 1700, 3)]

theorem ck17 : C17.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 18 of `rng` checks: triples `(n, c, s)`. -/
def C18 : List (ℕ × ℕ × ℕ) :=
  [(50, 8855, 6803)]

theorem ck18 : C18.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

/-- Chunk 19 of `rng` checks: triples `(n, c, s)`. -/
def C19 : List (ℕ × ℕ × ℕ) :=
  [(50, 8842, 42223)]

theorem ck19 : C19.all (fun t => rng t.1 t.2.1 t.2.2) = true := by decide +kernel

theorem R2 : (a 2).Prime ∧ (a 2 + 4).Prime := by
  have u0 : Upto 2 3 := upto3 2
  have u1 : Upto 2 11 := ups u0 (allm ck0 (n := 2) (c := 2) (s := 3) (by decide))
  exact fin (topm tops (n := 2) (q := 7) (by decide)) u1

theorem R3 : (a 3).Prime ∧ (a 3 + 4).Prime := by
  have u0 : Upto 3 3 := upto3 3
  have u1 : Upto 3 71 := ups u0 (allm ck0 (n := 3) (c := 17) (s := 3) (by decide))
  exact fin (topm tops (n := 3) (q := 67) (by decide)) u1

theorem R4 : (a 4).Prime ∧ (a 4 + 4).Prime := by
  have u0 : Upto 4 3 := upto3 4
  have u1 : Upto 4 47 := ups u0 (allm ck0 (n := 4) (c := 11) (s := 3) (by decide))
  exact fin (topm tops (n := 4) (q := 43) (by decide)) u1

theorem R5 : (a 5).Prime ∧ (a 5 + 4).Prime := by
  have u0 : Upto 5 3 := upto3 5
  have u1 : Upto 5 71 := ups u0 (allm ck0 (n := 5) (c := 17) (s := 3) (by decide))
  exact fin (topm tops (n := 5) (q := 67) (by decide)) u1

theorem R6 : (a 6).Prime ∧ (a 6 + 4).Prime := by
  have u0 : Upto 6 3 := upto3 6
  have u1 : Upto 6 71 := ups u0 (allm ck0 (n := 6) (c := 17) (s := 3) (by decide))
  exact fin (topm tops (n := 6) (q := 67) (by decide)) u1

theorem R8 : (a 8).Prime ∧ (a 8 + 4).Prime := by
  have u0 : Upto 8 3 := upto3 8
  have u1 : Upto 8 887 := ups u0 (allm ck0 (n := 8) (c := 221) (s := 3) (by decide))
  exact fin (topm tops (n := 8) (q := 883) (by decide)) u1

theorem R9 : (a 9).Prime ∧ (a 9 + 4).Prime := by
  have u0 : Upto 9 3 := upto3 9
  have u1 : Upto 9 47 := ups u0 (allm ck0 (n := 9) (c := 11) (s := 3) (by decide))
  exact fin (topm tops (n := 9) (q := 43) (by decide)) u1

theorem R10 : (a 10).Prime ∧ (a 10 + 4).Prime := by
  have u0 : Upto 10 3 := upto3 10
  have u1 : Upto 10 647 := ups u0 (allm ck0 (n := 10) (c := 161) (s := 3) (by decide))
  exact fin (topm tops (n := 10) (q := 643) (by decide)) u1

theorem R11 : (a 11).Prime ∧ (a 11 + 4).Prime := by
  have u0 : Upto 11 3 := upto3 11
  have u1 : Upto 11 383 := ups u0 (allm ck0 (n := 11) (c := 95) (s := 3) (by decide))
  exact fin (topm tops (n := 11) (q := 379) (by decide)) u1

theorem R12 : (a 12).Prime ∧ (a 12 + 4).Prime := by
  have u0 : Upto 12 3 := upto3 12
  have u1 : Upto 12 743 := ups u0 (allm ck0 (n := 12) (c := 185) (s := 3) (by decide))
  exact fin (topm tops (n := 12) (q := 739) (by decide)) u1

theorem R13 : (a 13).Prime ∧ (a 13 + 4).Prime := by
  have u0 : Upto 13 3 := upto3 13
  have u1 : Upto 13 107 := ups u0 (allm ck0 (n := 13) (c := 26) (s := 3) (by decide))
  exact fin (topm tops (n := 13) (q := 103) (by decide)) u1

theorem R14 : (a 14).Prime ∧ (a 14 + 4).Prime := by
  have u0 : Upto 14 3 := upto3 14
  have u1 : Upto 14 467 := ups u0 (allm ck0 (n := 14) (c := 116) (s := 3) (by decide))
  exact fin (topm tops (n := 14) (q := 463) (by decide)) u1

theorem R15 : (a 15).Prime ∧ (a 15 + 4).Prime := by
  have u0 : Upto 15 3 := upto3 15
  have u1 : Upto 15 647 := ups u0 (allm ck0 (n := 15) (c := 161) (s := 3) (by decide))
  exact fin (topm tops (n := 15) (q := 643) (by decide)) u1

theorem R16 : (a 16).Prime ∧ (a 16 + 4).Prime := by
  have u0 : Upto 16 3 := upto3 16
  have u1 : Upto 16 491 := ups u0 (allm ck0 (n := 16) (c := 122) (s := 3) (by decide))
  exact fin (topm tops (n := 16) (q := 487) (by decide)) u1

theorem R17 : (a 17).Prime ∧ (a 17 + 4).Prime := by
  have u0 : Upto 17 3 := upto3 17
  have u1 : Upto 17 887 := ups u0 (allm ck0 (n := 17) (c := 221) (s := 3) (by decide))
  exact fin (topm tops (n := 17) (q := 883) (by decide)) u1

theorem R18 : (a 18).Prime ∧ (a 18 + 4).Prime := by
  have u0 : Upto 18 3 := upto3 18
  have u1 : Upto 18 1307 := ups u0 (allm ck0 (n := 18) (c := 326) (s := 3) (by decide))
  exact fin (topm tops (n := 18) (q := 1303) (by decide)) u1

theorem R19 : (a 19).Prime ∧ (a 19 + 4).Prime := by
  have u0 : Upto 19 3 := upto3 19
  have u1 : Upto 19 3851 := ups u0 (allm ck0 (n := 19) (c := 962) (s := 3) (by decide))
  exact fin (topm tops (n := 19) (q := 3847) (by decide)) u1

theorem R20 : (a 20).Prime ∧ (a 20 + 4).Prime := by
  have u0 : Upto 20 3 := upto3 20
  have u1 : Upto 20 1451 := ups u0 (allm ck0 (n := 20) (c := 362) (s := 3) (by decide))
  exact fin (topm tops (n := 20) (q := 1447) (by decide)) u1

theorem R21 : (a 21).Prime ∧ (a 21 + 4).Prime := by
  have u0 : Upto 21 3 := upto3 21
  have u1 : Upto 21 13967 := ups u0 (allm ck0 (n := 21) (c := 3491) (s := 3) (by decide))
  exact fin (topm tops (n := 21) (q := 13963) (by decide)) u1

theorem R22 : (a 22).Prime ∧ (a 22 + 4).Prime := by
  have u0 : Upto 22 3 := upto3 22
  have u1 : Upto 22 1091 := ups u0 (allm ck0 (n := 22) (c := 272) (s := 3) (by decide))
  exact fin (topm tops (n := 22) (q := 1087) (by decide)) u1

theorem R23 : (a 23).Prime ∧ (a 23 + 4).Prime := by
  have u0 : Upto 23 3 := upto3 23
  have u1 : Upto 23 8239 := ups u0 (allm ck0 (n := 23) (c := 2059) (s := 3) (by decide))
  have u2 : Upto 23 8867 := ups u1 (allm ck1 (n := 23) (c := 157) (s := 8239) (by decide))
  exact fin (topm tops (n := 23) (q := 8863) (by decide)) u2

theorem R24 : (a 24).Prime ∧ (a 24 + 4).Prime := by
  have u0 : Upto 24 3 := upto3 24
  have u1 : Upto 24 2003 := ups u0 (allm ck1 (n := 24) (c := 500) (s := 3) (by decide))
  exact fin (topm tops (n := 24) (q := 1999) (by decide)) u1

theorem R25 : (a 25).Prime ∧ (a 25 + 4).Prime := by
  have u0 : Upto 25 3 := upto3 25
  have u1 : Upto 25 8171 := ups u0 (allm ck1 (n := 25) (c := 2042) (s := 3) (by decide))
  exact fin (topm tops (n := 25) (q := 8167) (by decide)) u1

theorem R26 : (a 26).Prime ∧ (a 26 + 4).Prime := by
  have u0 : Upto 26 3 := upto3 26
  have u1 : Upto 26 7691 := ups u0 (allm ck1 (n := 26) (c := 1922) (s := 3) (by decide))
  exact fin (topm tops (n := 26) (q := 7687) (by decide)) u1

theorem R27 : (a 27).Prime ∧ (a 27 + 4).Prime := by
  have u0 : Upto 27 3 := upto3 27
  have u1 : Upto 27 8447 := ups u0 (allm ck1 (n := 27) (c := 2111) (s := 3) (by decide))
  exact fin (topm tops (n := 27) (q := 8443) (by decide)) u1

theorem R28 : (a 28).Prime ∧ (a 28 + 4).Prime := by
  have u0 : Upto 28 3 := upto3 28
  have u1 : Upto 28 2711 := ups u0 (allm ck1 (n := 28) (c := 677) (s := 3) (by decide))
  exact fin (topm tops (n := 28) (q := 2707) (by decide)) u1

theorem R29 : (a 29).Prime ∧ (a 29 + 4).Prime := by
  have u0 : Upto 29 3 := upto3 29
  have u1 : Upto 29 2207 := ups u0 (allm ck1 (n := 29) (c := 551) (s := 3) (by decide))
  exact fin (topm tops (n := 29) (q := 2203) (by decide)) u1

theorem R30 : (a 30).Prime ∧ (a 30 + 4).Prime := by
  have u0 : Upto 30 3 := upto3 30
  have u1 : Upto 30 3583 := ups u0 (allm ck1 (n := 30) (c := 895) (s := 3) (by decide))
  have u2 : Upto 30 11087 := ups u1 (allm ck2 (n := 30) (c := 1876) (s := 3583) (by decide))
  exact fin (topm tops (n := 30) (q := 11083) (by decide)) u2

theorem R31 : (a 31).Prime ∧ (a 31 + 4).Prime := by
  have u0 : Upto 31 3 := upto3 31
  have u1 : Upto 31 3467 := ups u0 (allm ck2 (n := 31) (c := 866) (s := 3) (by decide))
  exact fin (topm tops (n := 31) (q := 3463) (by decide)) u1

theorem R32 : (a 32).Prime ∧ (a 32 + 4).Prime := by
  have u0 : Upto 32 3 := upto3 32
  have u1 : Upto 32 7691 := ups u0 (allm ck2 (n := 32) (c := 1922) (s := 3) (by decide))
  exact fin (topm tops (n := 32) (q := 7687) (by decide)) u1

theorem R33 : (a 33).Prime ∧ (a 33 + 4).Prime := by
  have u0 : Upto 33 3 := upto3 33
  have u1 : Upto 33 16767 := ups u0 (allm ck2 (n := 33) (c := 4191) (s := 3) (by decide))
  have u2 : Upto 33 31391 := ups u1 (allm ck3 (n := 33) (c := 3656) (s := 16767) (by decide))
  exact fin (topm tops (n := 33) (q := 31387) (by decide)) u2

theorem R34 : (a 34).Prime ∧ (a 34 + 4).Prime := by
  have u0 : Upto 34 3 := upto3 34
  have u1 : Upto 34 8423 := ups u0 (allm ck3 (n := 34) (c := 2105) (s := 3) (by decide))
  exact fin (topm tops (n := 34) (q := 8419) (by decide)) u1

theorem R35 : (a 35).Prime ∧ (a 35 + 4).Prime := by
  have u0 : Upto 35 3 := upto3 35
  have u1 : Upto 35 12379 := ups u0 (allm ck3 (n := 35) (c := 3094) (s := 3) (by decide))
  have u2 : Upto 35 15923 := ups u1 (allm ck4 (n := 35) (c := 886) (s := 12379) (by decide))
  exact fin (topm tops (n := 35) (q := 15919) (by decide)) u2

theorem R36 : (a 36).Prime ∧ (a 36 + 4).Prime := by
  have u0 : Upto 36 3 := upto3 36
  have u1 : Upto 36 12983 := ups u0 (allm ck4 (n := 36) (c := 3245) (s := 3) (by decide))
  exact fin (topm tops (n := 36) (q := 12979) (by decide)) u1

theorem R37 : (a 37).Prime ∧ (a 37 + 4).Prime := by
  have u0 : Upto 37 3 := upto3 37
  have u1 : Upto 37 10103 := ups u0 (allm ck4 (n := 37) (c := 2525) (s := 3) (by decide))
  exact fin (topm tops (n := 37) (q := 10099) (by decide)) u1

theorem R38 : (a 38).Prime ∧ (a 38 + 4).Prime := by
  have u0 : Upto 38 3 := upto3 38
  have u1 : Upto 38 8799 := ups u0 (allm ck4 (n := 38) (c := 2199) (s := 3) (by decide))
  have u2 : Upto 38 26687 := ups u1 (allm ck5 (n := 38) (c := 4472) (s := 8799) (by decide))
  exact fin (topm tops (n := 38) (q := 26683) (by decide)) u2

theorem R39 : (a 39).Prime ∧ (a 39 + 4).Prime := by
  have u0 : Upto 39 3 := upto3 39
  have u1 : Upto 39 17535 := ups u0 (allm ck5 (n := 39) (c := 4383) (s := 3) (by decide))
  have u2 : Upto 39 22031 := ups u1 (allm ck6 (n := 39) (c := 1124) (s := 17535) (by decide))
  exact fin (topm tops (n := 39) (q := 22027) (by decide)) u2

theorem R40 : (a 40).Prime ∧ (a 40 + 4).Prime := by
  have u0 : Upto 40 3 := upto3 40
  have u1 : Upto 40 30927 := ups u0 (allm ck6 (n := 40) (c := 7731) (s := 3) (by decide))
  have u2 : Upto 40 46691 := ups u1 (allm ck7 (n := 40) (c := 3941) (s := 30927) (by decide))
  exact fin (topm tops (n := 40) (q := 46687) (by decide)) u2

theorem R41 : (a 41).Prime ∧ (a 41 + 4).Prime := by
  have u0 : Upto 41 3 := upto3 41
  have u1 : Upto 41 19659 := ups u0 (allm ck7 (n := 41) (c := 4914) (s := 3) (by decide))
  have u2 : Upto 41 55079 := ups u1 (allm ck8 (n := 41) (c := 8855) (s := 19659) (by decide))
  have u3 : Upto 41 79691 := ups u2 (allm ck9 (n := 41) (c := 6153) (s := 55079) (by decide))
  exact fin (topm tops (n := 41) (q := 79687) (by decide)) u3

theorem R42 : (a 42).Prime ∧ (a 42 + 4).Prime := by
  have u0 : Upto 42 3 := upto3 42
  have u1 : Upto 42 10811 := ups u0 (allm ck9 (n := 42) (c := 2702) (s := 3) (by decide))
  have u2 : Upto 42 15443 := ups u1 (allm ck10 (n := 42) (c := 1158) (s := 10811) (by decide))
  exact fin (topm tops (n := 42) (q := 15439) (by decide)) u2

theorem R43 : (a 43).Prime ∧ (a 43 + 4).Prime := by
  have u0 : Upto 43 3 := upto3 43
  have u1 : Upto 43 30791 := ups u0 (allm ck10 (n := 43) (c := 7697) (s := 3) (by decide))
  have u2 : Upto 43 65843 := ups u1 (allm ck11 (n := 43) (c := 8763) (s := 30791) (by decide))
  exact fin (topm tops (n := 43) (q := 65839) (by decide)) u2

theorem R44 : (a 44).Prime ∧ (a 44 + 4).Prime := by
  have u0 : Upto 44 3 := upto3 44
  have u1 : Upto 44 371 := ups u0 (allm ck11 (n := 44) (c := 92) (s := 3) (by decide))
  have u2 : Upto 44 35791 := ups u1 (allm ck12 (n := 44) (c := 8855) (s := 371) (by decide))
  have u3 : Upto 44 46727 := ups u2 (allm ck13 (n := 44) (c := 2734) (s := 35791) (by decide))
  exact fin (topm tops (n := 44) (q := 46723) (by decide)) u3

theorem R45 : (a 45).Prime ∧ (a 45 + 4).Prime := by
  have u0 : Upto 45 3 := upto3 45
  have u1 : Upto 45 24487 := ups u0 (allm ck13 (n := 45) (c := 6121) (s := 3) (by decide))
  have u2 : Upto 45 44687 := ups u1 (allm ck14 (n := 45) (c := 5050) (s := 24487) (by decide))
  exact fin (topm tops (n := 45) (q := 44683) (by decide)) u2

theorem R46 : (a 46).Prime ∧ (a 46 + 4).Prime := by
  have u0 : Upto 46 3 := upto3 46
  have u1 : Upto 46 14891 := ups u0 (allm ck14 (n := 46) (c := 3722) (s := 3) (by decide))
  exact fin (topm tops (n := 46) (q := 14887) (by decide)) u1

theorem R47 : (a 47).Prime ∧ (a 47 + 4).Prime := by
  have u0 : Upto 47 3 := upto3 47
  have u1 : Upto 47 335 := ups u0 (allm ck14 (n := 47) (c := 83) (s := 3) (by decide))
  have u2 : Upto 47 35755 := ups u1 (allm ck15 (n := 47) (c := 8855) (s := 335) (by decide))
  have u3 : Upto 47 58967 := ups u2 (allm ck16 (n := 47) (c := 5803) (s := 35755) (by decide))
  exact fin (topm tops (n := 47) (q := 58963) (by decide)) u3

theorem R48 : (a 48).Prime ∧ (a 48 + 4).Prime := by
  have u0 : Upto 48 3 := upto3 48
  have u1 : Upto 48 12211 := ups u0 (allm ck16 (n := 48) (c := 3052) (s := 3) (by decide))
  have u2 : Upto 48 13883 := ups u1 (allm ck17 (n := 48) (c := 418) (s := 12211) (by decide))
  exact fin (topm tops (n := 48) (q := 13879) (by decide)) u2

theorem R49 : (a 49).Prime ∧ (a 49 + 4).Prime := by
  have u0 : Upto 49 3 := upto3 49
  have u1 : Upto 49 26951 := ups u0 (allm ck17 (n := 49) (c := 6737) (s := 3) (by decide))
  exact fin (topm tops (n := 49) (q := 26947) (by decide)) u1

theorem R50 : (a 50).Prime ∧ (a 50 + 4).Prime := by
  have u0 : Upto 50 3 := upto3 50
  have u1 : Upto 50 6803 := ups u0 (allm ck17 (n := 50) (c := 1700) (s := 3) (by decide))
  have u2 : Upto 50 42223 := ups u1 (allm ck18 (n := 50) (c := 8855) (s := 6803) (by decide))
  have u3 : Upto 50 77591 := ups u2 (allm ck19 (n := 50) (c := 8842) (s := 42223) (by decide))
  exact fin (topm tops (n := 50) (q := 77587) (by decide)) u3

end OMA.A210476H1

theorem OMA.solution : OMA.R_oeis_a210476_R1.H1 := by
  intro n h2 h50 h7
  interval_cases n
  · exact OMA.A210476H1.R2
  · exact OMA.A210476H1.R3
  · exact OMA.A210476H1.R4
  · exact OMA.A210476H1.R5
  · exact OMA.A210476H1.R6
  · exact absurd rfl h7
  · exact OMA.A210476H1.R8
  · exact OMA.A210476H1.R9
  · exact OMA.A210476H1.R10
  · exact OMA.A210476H1.R11
  · exact OMA.A210476H1.R12
  · exact OMA.A210476H1.R13
  · exact OMA.A210476H1.R14
  · exact OMA.A210476H1.R15
  · exact OMA.A210476H1.R16
  · exact OMA.A210476H1.R17
  · exact OMA.A210476H1.R18
  · exact OMA.A210476H1.R19
  · exact OMA.A210476H1.R20
  · exact OMA.A210476H1.R21
  · exact OMA.A210476H1.R22
  · exact OMA.A210476H1.R23
  · exact OMA.A210476H1.R24
  · exact OMA.A210476H1.R25
  · exact OMA.A210476H1.R26
  · exact OMA.A210476H1.R27
  · exact OMA.A210476H1.R28
  · exact OMA.A210476H1.R29
  · exact OMA.A210476H1.R30
  · exact OMA.A210476H1.R31
  · exact OMA.A210476H1.R32
  · exact OMA.A210476H1.R33
  · exact OMA.A210476H1.R34
  · exact OMA.A210476H1.R35
  · exact OMA.A210476H1.R36
  · exact OMA.A210476H1.R37
  · exact OMA.A210476H1.R38
  · exact OMA.A210476H1.R39
  · exact OMA.A210476H1.R40
  · exact OMA.A210476H1.R41
  · exact OMA.A210476H1.R42
  · exact OMA.A210476H1.R43
  · exact OMA.A210476H1.R44
  · exact OMA.A210476H1.R45
  · exact OMA.A210476H1.R46
  · exact OMA.A210476H1.R47
  · exact OMA.A210476H1.R48
  · exact OMA.A210476H1.R49
  · exact OMA.A210476H1.R50
