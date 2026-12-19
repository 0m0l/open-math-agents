import OMAReductions.R_oeis_a280074_R2

-- Step oeis-a280074.R2.H2 of reduction oeis-a280074.R2
-- Credit: @Miaozhh233

namespace EighthGap

private def cap : ℕ := 15629706728408103441375

private def largePrimes : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
    239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
    331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
    421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]

private def thirdPrimes : List ℕ := 5 :: 7 :: 11 :: 13 :: largePrimes

private def away (x m : ℕ) : Bool :=
  decide (7 < x % m ∧ x % m + 7 < m)

private def passes (p q x : ℕ) : Bool :=
  away x 256 || thirdPrimes.all fun r => r == p || r == q || away x (r ^ 8)

/-- The last case checks that the unused tail is above the cap.
Consequently the initial fuel is not a mathematical assumption. -/
private def scan (p q step : ℕ) (x : ℕ) : ℕ → Bool
  | 0 => decide (cap < x)
  | n + 1 => decide (cap < x) || (passes p q x && scan p q step (x + step) n)

/-- Newton lifting only proposes an inverse: each proposal is checked in 'pair'. -/
private def liftInv (p m y : ℕ) : ℕ :=
  y * (m + 2 - (p * y) % m) % m

private def guess (p q : ℕ) : ℕ :=
  let m := q ^ 8
  let y := p ^ (q - 2) % q
  let z := liftInv p m (liftInv p m (liftInv p m y))
  z ^ 8 % m

private def pair (p q : ℕ) : Bool :=
  let a := p ^ 8
  let b := q ^ 8
  let i := guess p q
  p == q || ((i * a % b == 1 % b) &&
    (List.range' 1 7).all fun d => scan p q (a * b) (a * (i * d % b)) 150)

private def row (p : ℕ) : Bool := largePrimes.all (pair p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem coverTest :
    ((List.range' 17 484).all fun n => decide (n.Prime → n ∈ largePrimes)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem checked : largePrimes.all row = true := by decide +kernel

private theorem scan_sound {p q s x k : ℕ} (h : scan p q s x k = true)
    (n : ℕ) (hn : x + s * n ≤ cap) : passes p q (x + s * n) = true := by
  induction k generalizing x n with
  | zero =>
    simp only [scan, decide_eq_true_eq] at h
    omega
  | succ k ih =>
    rw [scan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h, ht⟩
    · omega
    cases n with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using h
    | succ n =>
      have e : x + s * (n + 1) = x + s + s * n := by ring
      rw [e] at hn ⊢
      exact ih ht n hn

/-- If x = t+d is a multiple of a and t is a multiple of b, the verified
inverse i of a modulo b places x in a single explicit progression. -/
private theorem progression {a b i t d : ℕ}
    (hi : i * a % b = 1 % b) (ha : a ∣ t + d) (hb : b ∣ t) :
    ∃ n, t + d = a * (i * d % b) + (a * b) * n := by
  obtain ⟨k, hk⟩ := ha
  have h₁ : i * a ≡ 1 [MOD b] := hi
  have h₂ : t + d ≡ d [MOD b] := by
    simpa only [zero_add] using hb.modEq_zero_nat.add_right d
  have h₃ : k ≡ i * d [MOD b] := by
    calc
      k = 1 * k := (one_mul k).symm
      _ ≡ i * a * k [MOD b] := (h₁.mul_right k).symm
      _ = i * (t + d) := by rw [hk, mul_assoc]
      _ ≡ i * d [MOD b] := h₂.mul_left i
  have hm : k % b = i * d % b := h₃
  refine ⟨k / b, ?_⟩
  rw [hk, ← hm, mul_assoc a b, ← mul_add, Nat.mod_add_div]

private theorem pair_sound {p q t d : ℕ} (ok : pair p q = true)
    (hne : p ≠ q) (h1 : 1 ≤ d) (h7 : d ≤ 7) (bound : t + d ≤ cap)
    (hp : p ^ 8 ∣ t + d) (hq : q ^ 8 ∣ t) : passes p q (t + d) = true := by
  simp only [pair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hne,
    false_or, List.all_eq_true] at ok
  obtain ⟨hi, run⟩ := ok
  obtain ⟨n, e⟩ := progression hi hp hq
  rw [e] at bound ⊢
  exact scan_sound (run d (List.mem_range'_1.mpr ⟨h1, by omega⟩)) n bound

private theorem prime_mem {p : ℕ} (hp : p.Prime) (lo : 17 ≤ p) (hi : p ≤ 500) :
    p ∈ largePrimes := by
  have hh := List.all_eq_true.mp coverTest p (List.mem_range'_1.mpr ⟨lo, by omega⟩)
  exact of_decide_eq_true hh hp

private theorem third_mem {r : ℕ} (hr : r.Prime) (lo : 5 ≤ r) (hi : r ≤ 500) :
    r ∈ thirdPrimes := by
  by_cases h : 17 ≤ r
  · simp [thirdPrimes, prime_mem hr h hi]
  have test : ((List.range' 5 12).all fun n =>
      decide (n.Prime → n ∈ thirdPrimes)) = true := by decide +kernel
  have hh := List.all_eq_true.mp test r (List.mem_range'_1.mpr ⟨lo, by omega⟩)
  exact of_decide_eq_true hh hr

private theorem finish {p q r x : ℕ} (h : passes p q x = true)
    (hr : r ∈ thirdPrimes) (hrp : r ≠ p) (hrq : r ≠ q) :
    (7 < x % 256 ∧ x % 256 + 7 < 256) ∨
    (7 < x % (r ^ 8) ∧ x % (r ^ 8) + 7 < r ^ 8) := by
  rw [passes, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (of_decide_eq_true h)
  · have hu := List.all_eq_true.mp h r hr
    right
    simpa only [Bool.or_eq_true, beq_iff_eq, hrp, hrq, false_or, away,
      decide_eq_true_eq] using hu

end EighthGap

open EighthGap

theorem OMA.solution : OMA.R_oeis_a280074_R2.H2 := by
  intro p q r hp hq hr hpq hrp hrq hpl hql hrl hpu hqu hru t d h1 h7 hc hpd hqt
  have rp := List.all_eq_true.mp checked p (prime_mem hp hpl hpu)
  have ok := List.all_eq_true.mp rp q (prime_mem hq hql hqu)
  exact finish (pair_sound ok hpq h1 h7 hc hpd hqt) (third_mem hr hrl hru) hrp hrq
