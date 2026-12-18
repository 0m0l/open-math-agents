import OMAReductions.R_oeis_a074766_R1

-- Step oeis-a074766.R1.H1: hypothesis H1 of reduction oeis-a074766.R1
-- Credit: @JJYYY-JJY
-- Finite check in the kernel: one pass over the numbers prime to 6 from 5 below 467473 counts the
-- primes (the numbers skipped are even or multiples of 3; a number m >= 692 below 692^2 is prime
-- iff it is coprime to the product of the primes up to 691, which the kernel decides by one gcd).
-- A second pointer y runs at half speed: it is always the (c/2)-th prime (0-indexed) when c primes
-- have been seen, and it moves to the next prime after each odd c. At the prime x = prime(2n)
-- (c = 2n - 1) it checks x < 2 y + 2n with y = prime(n). The scan runs in chunks.

namespace OMA.A074766Proof

open Nat

/-- The primes up to `691`, enough for trial division below `692 ^ 2 = 478864`. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
    547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691]

/-- Trial division by every `d` with `2 ≤ d ≤ 26`; decides primality below `27 ^ 2 = 729`. -/
def isPrimeT (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range' 2 25).all (fun d => decide (m ≤ d) || m % d != 0)

theorem isPrimeT_iff {m : ℕ} (hm : m < 729) : isPrimeT m = true ↔ m.Prime := by
  unfold isPrimeT
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hp
    have hm0 : 0 < m := by omega
    have hsq := Nat.minFac_sq_le_self hm0 hp
    have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt h2).1 hp
    have hge : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
    have h27 : m.minFac < 27 := by nlinarith
    rcases hall m.minFac ⟨hge, by omega⟩ with h | h
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdm : m ≤ d
    · exact Or.inl hdm
    · right
      intro h0
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

theorem smallPrimes_complete : ∀ d < 692, isPrimeT d = true → d ∈ smallPrimes := by
  decide +kernel

theorem smallPrimes_two_le : ∀ d ∈ smallPrimes, 2 ≤ d := by decide +kernel

/-- The product of the primes up to `691`. -/
def P : ℕ :=
  27771430913146044712156219115012732149015337058745243774375474371978395728107173008782747458575903820497344261101333156469136833289328084229401057505005215261077328417649807720533310592783171487952296983742789708502518237023426083874832018749447215424764928016413509553872836856095214672430

theorem P_eq : P = smallPrimes.prod := by decide +kernel

theorem smallPrimes_ok : ∀ d ∈ smallPrimes, d < 692 ∧ isPrimeT d = true := by decide +kernel

/-- Primality below `692 ^ 2`: trial division below `692`; above it, no common factor with the
product of the primes up to `691` (the kernel computes `Nat.gcd` in one step). -/
def isPrimeB (m : ℕ) : Bool := if m < 692 then isPrimeT m else decide (Nat.gcd m P = 1)

theorem isPrimeB_iff {m : ℕ} (hm : m < 478864) : isPrimeB m = true ↔ m.Prime := by
  unfold isPrimeB
  split_ifs with h
  · exact isPrimeT_iff (by omega)
  · simp only [decide_eq_true_eq]
    constructor
    · intro hg
      by_contra hp
      have hm0 : 0 < m := by omega
      have hsq := Nat.minFac_sq_le_self hm0 hp
      have hmp := Nat.minFac_prime (show m ≠ 1 by omega)
      have h692 : m.minFac < 692 := by nlinarith
      have hmem := smallPrimes_complete _ h692 ((isPrimeT_iff (by omega)).2 hmp)
      have hdvd : m.minFac ∣ Nat.gcd m P :=
        Nat.dvd_gcd (Nat.minFac_dvd m) (by rw [P_eq]; exact List.dvd_prod hmem)
      rw [hg] at hdvd
      exact hmp.one_lt.ne' (Nat.dvd_one.1 hdvd)
    · intro hp
      have hc : Nat.Coprime m smallPrimes.prod := by
        rw [Nat.coprime_list_prod_right_iff]
        intro d hd
        obtain ⟨hd1, hd2⟩ := smallPrimes_ok d hd
        exact (Nat.coprime_primes hp ((isPrimeT_iff (by omega)).1 hd2)).2 (by omega)
      rw [P_eq]
      exact hc

/-- The least `z' ≥ z` that passes `isPrimeB`, searching at most `f` numbers. -/
def nxt : ℕ → ℕ → ℕ
  | 0, z => z
  | f + 1, z => if isPrimeB z then z else nxt f (z + 1)

theorem nxt_spec : ∀ (f z w : ℕ), z ≤ w → w < nxt f z → isPrimeB w = false
  | 0, z, w, h1, h2 => by rw [nxt] at h2; omega
  | f + 1, z, w, h1, h2 => by
    by_cases hz : isPrimeB z = true
    · rw [nxt, if_pos hz] at h2
      omega
    · rw [nxt, if_neg hz] at h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · simpa using hz
      · exact nxt_spec f (z + 1) w h1 h2

theorem le_nxt : ∀ (f z : ℕ), z ≤ nxt f z
  | 0, z => le_refl z
  | f + 1, z => by
    by_cases hz : isPrimeB z = true
    · rw [nxt, if_pos hz]
    · rw [nxt, if_neg hz]
      exact le_trans (Nat.le_succ z) (le_nxt f (z + 1))

theorem count_const (a : ℕ) : ∀ d, (∀ w, a ≤ w → w < a + d → ¬ w.Prime) →
    count Nat.Prime (a + d) = count Nat.Prime a
  | 0, _ => rfl
  | d + 1, h => by
    rw [← Nat.add_assoc, Nat.count_succ, count_const a d (fun w h1 h2 => h w h1 (by omega)),
      if_neg (h (a + d) (by omega) (by omega))]
    rfl

/-- The next prime after the prime `nth Nat.Prime h`, when it is below `692 ^ 2`. -/
theorem nth_succ_of_nxt {h y : ℕ} (hy : y = nth Nat.Prime h)
    (hp : isPrimeB (nxt 200 (y + 1)) = true) (hb : nxt 200 (y + 1) < 478864) :
    nth Nat.Prime (h + 1) = nxt 200 (y + 1) := by
  obtain ⟨z, hz⟩ : ∃ z, z = nxt 200 (y + 1) := ⟨_, rfl⟩
  rw [← hz] at hp hb ⊢
  have hzp : z.Prime := (isPrimeB_iff hb).1 hp
  have hyz : y + 1 ≤ z := by rw [hz]; exact le_nxt 200 (y + 1)
  have hyp : y.Prime := by rw [hy]; exact Nat.prime_nth_prime h
  have hcy : count Nat.Prime (nth Nat.Prime h) = h :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime h
  rw [← hy] at hcy
  have hcy1 : count Nat.Prime (y + 1) = h + 1 := by simp [Nat.count_succ, hcy, hyp]
  have hgap : ∀ w, y + 1 ≤ w → w < y + 1 + (z - (y + 1)) → ¬ w.Prime := by
    intro w h1 h2 hw
    have hwb : w < 478864 := by omega
    have := nxt_spec 200 (y + 1) w h1 (by rw [← hz]; omega)
    rw [(isPrimeB_iff hwb).2 hw] at this
    exact absurd this (by decide)
  have hcz : count Nat.Prime z = h + 1 := by
    rw [show z = y + 1 + (z - (y + 1)) by omega, count_const (y + 1) _ hgap, hcy1]
  rw [← hcz]
  exact Nat.nth_count hzp

/-- Between two numbers prime to `6` (gap `2` after `x ≡ 5`, gap `4` after `x ≡ 1` mod `6`), every
number is even or a multiple of `3`, so not prime. -/
theorem gap_count {x g : ℕ} (hx : 5 ≤ x) (hw : (x % 6 = 5 ∧ g = 2) ∨ (x % 6 = 1 ∧ g = 4)) :
    count Nat.Prime (x + g) = count Nat.Prime (x + 1) := by
  rw [show x + g = x + 1 + (g - 1) by omega]
  apply count_const
  intro w h1 h2 hp
  have h23 : 2 ∣ w ∨ 3 ∣ w := by omega
  rcases h23 with h | h
  · rcases hp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega

/-- `go f x g c y` scans `f` numbers prime to `6` from `x`, where `g` is the gap to the next one
(`2` or `4`), `c` the number of primes below `x` and `y` the prime of index `c / 2` (0-indexed).
At each prime `x` with odd `c = 2n - 1` it checks `x < 2 y + 2n`, then moves `y` to the next
prime. It returns the state after the scan, or `none` if a check failed. -/
def go : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0, x, g, c, y => some (x, g, c, y)
  | f + 1, x, g, c, y =>
    if isPrimeB x then
      if c % 2 = 1 then
        if (decide (x < 2 * y + c + 1) && isPrimeB (nxt 200 (y + 1)) &&
            decide (nxt 200 (y + 1) < 478864)) = true then
          go f (x + g) (6 - g) (c + 1) (nxt 200 (y + 1))
        else none
      else go f (x + g) (6 - g) (c + 1) y
    else go f (x + g) (6 - g) c y

theorem go_chunk_aux : ∀ (f k x g c y x' g' c' y' : ℕ), go f x g c y = some (x', g', c', y') →
    go (f + k) x g c y = go k x' g' c' y'
  | 0, k, x, g, c, y, x', g', c', y', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [Nat.zero_add]
  | f + 1, k, x, g, c, y, x', g', c', y', h => by
    rw [show f + 1 + k = (f + k) + 1 by omega, go]
    rw [go] at h
    split_ifs at h ⊢
    all_goals exact go_chunk_aux f k _ _ _ _ x' g' c' y' h

theorem go_chunk {f k x g c y x' g' c' y' : ℕ} (h : go f x g c y = some (x', g', c', y')) :
    go (f + k) x g c y = go k x' g' c' y' :=
  go_chunk_aux f k x g c y x' g' c' y' h

theorem go_le : ∀ (f x g c y x' g' c' y' : ℕ), go f x g c y = some (x', g', c', y') → x ≤ x'
  | 0, x, g, c, y, x', g', c', y', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | f + 1, x, g, c, y, x', g', c', y', h => by
    rw [go] at h
    split_ifs at h
    all_goals exact le_trans (Nat.le_add_right x g) (go_le f _ _ _ _ x' g' c' y' h)

theorem go_lt {f x g c y x' g' c' y' : ℕ} (hg : 1 ≤ g)
    (h : go (f + 1) x g c y = some (x', g', c', y')) : x < x' := by
  rw [go] at h
  split_ifs at h
  all_goals exact lt_of_lt_of_le (by omega) (go_le f _ _ _ _ x' g' c' y' h)

theorem go_sound : ∀ (f x g c y x' g' c' y' : ℕ), go f x g c y = some (x', g', c', y') →
    x' ≤ 478864 → 5 ≤ x → ((x % 6 = 5 ∧ g = 2) ∨ (x % 6 = 1 ∧ g = 4)) →
    count Nat.Prime x = c → y = nth Nat.Prime (c / 2) →
    count Nat.Prime x' = c' ∧
    ∀ n, c ≤ 2 * n - 1 → 1 ≤ n → nth Nat.Prime (2 * n - 1) < x' →
      nth Nat.Prime (2 * n - 1) < 2 * nth Nat.Prime (n - 1) + 2 * n
  | 0, x, g, c, y, x', g', c', y', h, _, _, _, hc, _ => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl, -⟩ := h
    refine ⟨hc, fun n hn _ hlt => ?_⟩
    exfalso
    have hle : x ≤ nth Nat.Prime (2 * n - 1) :=
      (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).1 (hc ▸ hn)
    omega
  | f + 1, x, g, c, y, x', g', c', y', h, hb, h5, hw, hc, hy => by
    have hg : 1 ≤ g := by omega
    have hx : x < 478864 := lt_of_lt_of_le (go_lt hg h) hb
    have hw' : ((x + g) % 6 = 5 ∧ 6 - g = 2) ∨ ((x + g) % 6 = 1 ∧ 6 - g = 4) := by omega
    have hgap := gap_count h5 hw
    rw [go] at h
    by_cases hpx : isPrimeB x = true
    · have hxp : x.Prime := (isPrimeB_iff hx).1 hpx
      have hnth : nth Nat.Prime c = x := hc ▸ Nat.nth_count hxp
      have hc' : count Nat.Prime (x + g) = c + 1 := by
        rw [hgap]
        simp [Nat.count_succ, hc, hxp]
      rw [if_pos hpx] at h
      by_cases hodd : c % 2 = 1
      · rw [if_pos hodd] at h
        by_cases hk : (decide (x < 2 * y + c + 1) && isPrimeB (nxt 200 (y + 1)) &&
            decide (nxt 200 (y + 1) < 478864)) = true
        · rw [if_pos hk] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          obtain ⟨⟨hineq, hnp⟩, hnb⟩ := hk
          have hy' : nxt 200 (y + 1) = nth Nat.Prime ((c + 1) / 2) := by
            rw [← nth_succ_of_nxt hy hnp hnb]
            congr 1
            omega
          obtain ⟨h1, h2⟩ := go_sound f (x + g) (6 - g) (c + 1) _ x' g' c' y' h hb (by omega) hw'
            hc' hy'
          refine ⟨h1, fun n hn h1n hlt => ?_⟩
          rcases Nat.lt_or_ge (2 * n - 1) (c + 1) with hlt' | hge
          · have hcn : 2 * n - 1 = c := by omega
            have hn1 : n - 1 = c / 2 := by omega
            rw [hcn, hnth, hn1, ← hy]
            omega
          · exact h2 n hge h1n hlt
        · rw [if_neg hk] at h
          simp at h
      · rw [if_neg hodd] at h
        have hy' : y = nth Nat.Prime ((c + 1) / 2) := by
          rw [hy]
          congr 1
          omega
        obtain ⟨h1, h2⟩ := go_sound f (x + g) (6 - g) (c + 1) y x' g' c' y' h hb (by omega) hw'
          hc' hy'
        refine ⟨h1, fun n hn h1n hlt => ?_⟩
        rcases Nat.lt_or_ge (2 * n - 1) (c + 1) with hlt' | hge
        · omega
        · exact h2 n hge h1n hlt
    · rw [if_neg hpx] at h
      have hxp : ¬ x.Prime := fun hh => hpx ((isPrimeB_iff hx).2 hh)
      have hc' : count Nat.Prime (x + g) = c := by
        rw [hgap]
        simp [Nat.count_succ, hc, hxp]
      exact go_sound f (x + g) (6 - g) c y x' g' c' y' h hb (by omega) hw' hc' hy

theorem count_five : count Nat.Prime 5 = 2 := by decide

-- The scan in chunks: each chunk is its own kernel computation, which keeps memory small.
set_option maxRecDepth 100000 in
theorem chunk0 : go 6000 5 2 2 3 = some (18005, 2, 2064, 8233) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk1 : go 6000 18005 2 2064 8233 = some (36005, 2, 3824, 16519) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk2 : go 6000 36005 2 3824 16519 = some (54005, 2, 5501, 24889) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3 : go 6000 54005 2 5501 24889 = some (72005, 2, 7128, 33301) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4 : go 6000 72005 2 7128 33301 = some (90005, 2, 8714, 41651) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk5 : go 6000 90005 2 8714 41651 = some (108005, 2, 10274, 50051) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk6 : go 6000 108005 2 10274 50051 = some (126005, 2, 11819, 58379) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk7 : go 6000 126005 2 11819 58379 = some (144005, 2, 13343, 66949) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk8 : go 6000 144005 2 13343 66949 = some (162005, 2, 14852, 75377) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk9 : go 6000 162005 2 14852 75377 = some (180005, 2, 16343, 83761) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk10 : go 6000 180005 2 16343 83761 = some (198005, 2, 17821, 92251) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk11 : go 6000 198005 2 17821 92251 = some (216005, 2, 19287, 100613) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk12 : go 6000 216005 2 19287 100613 = some (234005, 2, 20746, 109111) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk13 : go 6000 234005 2 20746 109111 = some (252005, 2, 22204, 117701) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk14 : go 6000 252005 2 22204 117701 = some (270005, 2, 23643, 126019) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk15 : go 6000 270005 2 23643 126019 = some (288005, 2, 25062, 134371) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk16 : go 6000 288005 2 25062 134371 = some (306005, 2, 26489, 142759) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk17 : go 6000 306005 2 26489 142759 = some (324005, 2, 27919, 151303) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk18 : go 6000 324005 2 27919 151303 = some (342005, 2, 29343, 159833) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk19 : go 6000 342005 2 29343 159833 = some (360005, 2, 30757, 168541) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk20 : go 6000 360005 2 30757 168541 = some (378005, 2, 32140, 176807) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk21 : go 6000 378005 2 32140 176807 = some (396005, 2, 33548, 185327) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk22 : go 6000 396005 2 33548 185327 = some (414005, 2, 34911, 193507) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk23 : go 6000 414005 2 34911 193507 = some (432005, 2, 36318, 202127) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk24 : go 6000 432005 2 36318 202127 = some (450005, 2, 37707, 210491) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk25 : go 5823 450005 2 37707 210491 = some (467473, 4, 39016, 218797) := by
  decide +kernel

theorem walk : go (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (6000 + (5823)))))))))))))))))))))))))) 5 2 2 3 = some (467473, 4, 39016, 218797) :=
  (go_chunk chunk0).trans ((go_chunk chunk1).trans ((go_chunk chunk2).trans ((go_chunk chunk3).trans ((go_chunk chunk4).trans ((go_chunk chunk5).trans ((go_chunk chunk6).trans ((go_chunk chunk7).trans ((go_chunk chunk8).trans ((go_chunk chunk9).trans ((go_chunk chunk10).trans ((go_chunk chunk11).trans ((go_chunk chunk12).trans ((go_chunk chunk13).trans ((go_chunk chunk14).trans ((go_chunk chunk15).trans ((go_chunk chunk16).trans ((go_chunk chunk17).trans ((go_chunk chunk18).trans ((go_chunk chunk19).trans ((go_chunk chunk20).trans ((go_chunk chunk21).trans ((go_chunk chunk22).trans ((go_chunk chunk23).trans ((go_chunk chunk24).trans chunk25))))))))))))))))))))))))

theorem nat_ineq {n : ℕ} (h1 : 1 ≤ n) (hn : n < 19509) :
    nth Nat.Prime (2 * n - 1) < 2 * nth Nat.Prime (n - 1) + 2 * n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  obtain ⟨hcount, hall⟩ := go_sound _ 5 2 2 3 _ _ _ _ walk (by norm_num) (by norm_num)
    (by norm_num) count_five (by norm_num [Nat.nth_prime_one_eq_three])
  exact hall n (by omega) h1 (Nat.nth_lt_of_lt_count (by omega))

end OMA.A074766Proof

open OMA.S_oeis_a074766 OMA.A074766Proof in
theorem OMA.solution : OMA.R_oeis_a074766_R1.H1 := by
  intro n h1 hn
  have key := nat_ineq h1 hn
  unfold prime
  push_cast
  omega
