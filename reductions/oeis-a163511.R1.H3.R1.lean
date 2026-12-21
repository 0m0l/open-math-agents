import OMAReductions.R_oeis_a163511_R1

/-!
A fifth-power counterexample can be taken to have an odd root. Its residue modulo 31
must lie in one of five classes. There is another exclusion independent of those classes:
if a root is 2^r * a + b with a ≡ 1 mod 8, b odd, b^5 < 2^r, and r ≥ 3,
the second binomial block has low bits 101. Below a dyadic multiple, subtraction
can force a run of one, two, or three zeros between ones. The walk forbids
all of these short zero-runs. For a small odd offset above a dyadic multiple
with odd multiplier, the exact length of the zero-run across the binomial
boundary must be divisible by five. The leading fourteen bits and the odd
root residue modulo 1024 give independent restrictions. In combination with
the modulo-31 classes, they leave only roots with a forbidden binary block
below 2^20. At arbitrary scales the unfinished zero block gives a window
restriction at every binary position. Fifth powers are injective on odd
residues modulo powers of two, giving a bound on the number of root classes.
Fixed-width windows alone miss the phase of sufficiently long zero gaps.
For roots whose binomial terms fit in separate binary blocks, four exact
zero gaps give incompatible constraints on the middle coefficient lengths.

The modulo-31 restriction also appears in the public A163511 research notes.
-/

namespace OMA.R_oeis_a163511_R1_H3_R1

open Relation

private theorem stripZeroBlock {m : ℕ}
    (h : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (32 * m)) :
    ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m := by
  generalize heq : 32 * m = v at h
  cases h with
  | refl => omega
  | @tail u v walk edge =>
    rcases edge with e | e
    · omega
    · have he : u = m := by omega
      exact he ▸ walk

private theorem walkMod31 {m : ℕ}
    (h : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m) :
    m % 31 ∈ [16, 2, 5, 11, 23] := by
  induction h with
  | refl => decide
  | tail _ edge ih =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
    rcases edge with e | e <;> rw [e]
    · rcases ih with ih | ih | ih | ih | ih <;> omega
    · omega

private theorem rootMod31 (n : ℕ) (h : n ^ 5 % 31 ∈ [16, 2, 5, 11, 23]) :
    n % 31 ∈ [7, 14, 19, 25, 28] := by
  have certificate : ∀ r : Fin 31,
      (r : ℕ) ^ 5 % 31 ∈ [16, 2, 5, 11, 23] → (r : ℕ) ∈ [7, 14, 19, 25, 28] := by decide
  let r : Fin 31 := ⟨n % 31, Nat.mod_lt _ (by decide)⟩
  apply certificate r
  change (n % 31) ^ 5 % 31 ∈ _
  rw [← Nat.pow_mod]
  exact h

/-- Cutting inside an appended five-zero block leaves an even prefix. -/
private theorem divInsideZeroBlock (u i : ℕ) (hi : i < 5) :
    (32 * u) / 2 ^ i = 2 * (2 ^ (4 - i) * u) := by
  have hpow : (2 : ℕ) ^ (5 - i) * 2 ^ i = 32 := by
    rw [← pow_add, show 5 - i + i = 5 by omega]
    decide
  have hdiv : (32 * u) / 2 ^ i = 2 ^ (5 - i) * u := by
    rw [← hpow]
    rw [show (2 : ℕ) ^ (5 - i) * 2 ^ i * u = 2 ^ i * (2 ^ (5 - i) * u) by ac_rfl,
      Nat.mul_div_cancel_left _ (by positivity)]
  rw [hdiv, show 5 - i = 4 - i + 1 by omega, pow_succ', Nat.mul_assoc]

/-- The walk has no run of one, two, or three zeros between two ones. -/
private theorem walkAvoidsShortZeroRuns {m : ℕ}
    (h : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m) :
    (m % 16 = 0 ∨ Odd m) ∧ ∀ i : ℕ,
      (m / 2 ^ i) % 8 ≠ 5 ∧ (m / 2 ^ i) % 16 ≠ 9 ∧ (m / 2 ^ i) % 32 ≠ 17 := by
  induction h with
  | refl =>
    refine ⟨by decide, fun i => ?_⟩
    by_cases hi : i < 5
    · interval_cases i <;> decide
    · have hpow : 16 < (2 : ℕ) ^ i := by
        calc
          16 < (2 : ℕ) ^ 5 := by decide
          _ ≤ 2 ^ i := pow_le_pow_right₀ (by decide) (by omega)
      simp [Nat.div_eq_of_lt hpow]
  | @tail u v _ edge ih =>
    rcases edge with rfl | rfl
    · refine ⟨Or.inr (Nat.odd_iff.mpr (by omega)), fun i => ?_⟩
      cases i with
      | zero =>
        simp only [pow_zero, Nat.div_one]
        rcases ih.1 with h | h
        · exact ⟨by omega, by omega, by omega⟩
        · have hpar := Nat.odd_iff.mp h
          exact ⟨by omega, by omega, by omega⟩
      | succ i =>
        have hdiv : (2 * u + 1) / 2 = u := by omega
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        exact ih.2 i
    · refine ⟨Or.inl (by omega), fun i => ?_⟩
      by_cases hi : 5 ≤ i
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
        have hdiv : (32 * u) / 32 = u := by omega
        rw [pow_add, show (2 : ℕ) ^ 5 = 32 by decide, ← Nat.div_div_eq_div_mul, hdiv]
        exact ih.2 j
      · rw [divInsideZeroBlock u i (by omega)]
        exact ⟨by omega, by omega, by omega⟩

private theorem fifthExpansion (t a b : ℕ) :
    ∃ c : ℕ, (t * a + b) ^ 5 = b ^ 5 + (5 * a * b ^ 4 + t * c) * t := by
  refine ⟨10 * a ^ 2 * b ^ 3 + t * (10 * a ^ 3 * b ^ 2 + t * (5 * a ^ 4 * b + t * a ^ 5)), ?_⟩
  ring

/-- A small odd offset from a dyadic multiple forces a block 101 when its multiplier is 1 mod 8. -/
private theorem nearDyadicObstruction (r a b : ℕ) (hr : 3 ≤ r) (ha : a % 8 = 1) (hodd : Odd b)
    (hb : b ^ 5 < 2 ^ r) :
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 ((2 ^ r * a + b) ^ 5) := by
  intro walk
  let t : ℕ := 2 ^ r
  obtain ⟨c, hexpand⟩ := fifthExpansion t a b
  have ht : 0 < t := by dsimp [t]; positivity
  have h8 : 8 ∣ t := by
    refine ⟨2 ^ (r - 3), ?_⟩
    change (2 : ℕ) ^ r = _
    conv_lhs => rw [show r = 3 + (r - 3) by omega, pow_add]
    rfl
  have hpar := Nat.odd_iff.mp hodd
  have hs : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  have hb4 : b ^ 4 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases hs with hs | hs | hs | hs <;> rw [hs]
  have hfive : 5 * a * b ^ 4 ≡ 5 [MOD 8] := by
    have hbase : a ≡ 1 [MOD 8] := ha
    have hfour : b ^ 4 ≡ 1 [MOD 8] := hb4
    simpa using (hbase.mul_left 5).mul hfour
  have hzero : t * c ≡ 0 [MOD 8] := (h8.mul_right c).modEq_zero_nat
  apply ((walkAvoidsShortZeroRuns walk).2 r).1
  rw [hexpand]
  change ((b ^ 5 + (5 * a * b ^ 4 + t * c) * t) / t) % 8 = 5
  rw [Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hb, zero_add]
  simpa only [add_zero, Nat.ModEq] using hfive.add hzero

/-- Below a dyadic multiple, subtraction forces a short zero-run between ones. -/
private theorem belowDyadicObstruction (n r a b : ℕ) (hr : 3 ≤ r)
    (ha : Odd a) (ha16 : a % 16 ≠ 13) (hbOdd : Odd b)
    (hb : b ^ 5 < 2 ^ (r - 1)) (hn : n + b = 2 ^ r * a) :
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5) := by
  intro walk
  let s : ℕ := 2 ^ (r - 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : (2 : ℕ) ^ r = 2 * s := by
    change (2 : ℕ) ^ r = 2 * 2 ^ (r - 1)
    conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ']
  have hs4 : 4 ∣ s := by
    refine ⟨2 ^ (r - 3), ?_⟩
    change (2 : ℕ) ^ (r - 1) = _
    conv_lhs => rw [show r - 1 = 2 + (r - 3) by omega, pow_add]
    rfl
  obtain ⟨d, hd⟩ := hs4
  have hdz : (s : ℤ) = 4 * (d : ℤ) := by exact_mod_cast hd
  have hsum : n + b = 2 * s * a := by simpa only [ht] using hn
  have hz : (n : ℤ) = 2 * (s : ℤ) * a - b := by
    have hcast : (n : ℤ) + b = 2 * (s : ℤ) * a := by exact_mod_cast hsum
    omega
  let c : ℤ := -5 * (a : ℤ) ^ 2 * b ^ 3 + s *
    (10 * (a : ℤ) ^ 3 * b ^ 2 + s * (-10 * (a : ℤ) ^ 4 * b + s * (4 * (a : ℤ) ^ 5)))
  have hexpand : (n : ℤ) ^ 5 + (b : ℤ) ^ 5 =
      (10 * (a : ℤ) * b ^ 4) * s + 8 * (s : ℤ) ^ 2 * c := by
    rw [hz]
    dsimp [c]
    ring
  let k : ℕ := 10 * a * b ^ 4
  have hmod : n ^ 5 + b ^ 5 ≡ k * s [MOD s * 32] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-(d : ℤ) * c, ?_⟩
    change ((10 * a * b ^ 4 * s : ℕ) : ℤ) - ((n ^ 5 + b ^ 5 : ℕ) : ℤ) =
      ((s * 32 : ℕ) : ℤ) * (-(d : ℤ) * c)
    push_cast
    rw [hexpand, hdz]
    ring
  have ha2 := Nat.odd_iff.mp ha
  have hb2 := Nat.odd_iff.mp hbOdd
  have hab : 0 < a := by omega
  have hbb : 0 < b := by omega
  have hbpos : 0 < b ^ 5 := by positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hrem : s - b ^ 5 < s := by omega
  have hcancel : ((k - 1) * s + (s - b ^ 5)) + b ^ 5 = k * s := by
    rw [add_assoc, Nat.sub_add_cancel (le_of_lt hb)]
    calc
      (k - 1) * s + s = (k - 1 + 1) * s := by rw [add_mul, one_mul]
      _ = k * s := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hnmod : n ^ 5 ≡ (k - 1) * s + (s - b ^ 5) [MOD s * 32] := by
    apply Nat.ModEq.add_right_cancel' (b ^ 5)
    rw [hcancel]
    exact hmod
  have hquot : n ^ 5 / s % 32 = (k - 1) % 32 := by
    have hdiv := congrArg (fun x : ℕ => x / s) hnmod
    change (n ^ 5 % (s * 32)) / s = (((k - 1) * s + (s - b ^ 5)) % (s * 32)) / s at hdiv
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at hdiv
    rw [add_comm ((k - 1) * s), Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hrem,
      zero_add] at hdiv
    exact hdiv
  have hclasses : b % 16 = 1 ∨ b % 16 = 3 ∨ b % 16 = 5 ∨ b % 16 = 7 ∨
      b % 16 = 9 ∨ b % 16 = 11 ∨ b % 16 = 13 ∨ b % 16 = 15 := by omega
  have hb4 : b ^ 4 ≡ 1 [MOD 16] := by
    change b ^ 4 % 16 = 1
    rw [Nat.pow_mod]
    rcases hclasses with h | h | h | h | h | h | h | h <;> rw [h]
  have hlin : k % 32 = (10 * a) % 32 := by
    have hm := (hb4.mul_left (5 * a)).mul_left' 2
    simpa [k, Nat.ModEq, mul_one, ← mul_assoc] using hm
  have hbad : n ^ 5 / s % 8 = 5 ∨ n ^ 5 / s % 16 = 9 ∨ n ^ 5 / s % 32 = 17 := by
    omega
  have havoid := (walkAvoidsShortZeroRuns walk).2 (r - 1)
  change n ^ 5 / s % 8 ≠ 5 ∧ n ^ 5 / s % 16 ≠ 9 ∧ n ^ 5 / s % 32 ≠ 17 at havoid
  rcases hbad with e | e | e
  · exact havoid.1 e
  · exact havoid.2.1 e
  · exact havoid.2.2 e

/-- Cutting a walk at any binary position can leave a partial zero block.
The initial seed can also contribute a prefix of at most five bits. -/
private theorem prefixPhase {m : ℕ}
    (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m) (i : ℕ) :
    ∃ d q : ℕ, d < 5 ∧ (q = 0 ∨ q = 1 ∨
      ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 q) ∧
      m / 2 ^ i = 2 ^ d * q := by
  induction walk generalizing i with
  | refl =>
    by_cases hi : i < 5
    · refine ⟨4 - i, 1, by omega, Or.inr (Or.inl rfl), ?_⟩
      have hpow : (2 : ℕ) ^ i * 2 ^ (4 - i) = 16 := by
        rw [← pow_add, show i + (4 - i) = 4 by omega]
        decide
      rw [← hpow, Nat.mul_div_cancel_left _ (by positivity), mul_one]
    · have hpow : 16 < (2 : ℕ) ^ i := by
        calc
          16 < (2 : ℕ) ^ 5 := by decide
          _ ≤ 2 ^ i := pow_le_pow_right₀ (by decide) (by omega)
      exact ⟨0, 0, by decide, Or.inl rfl, by simp [Nat.div_eq_of_lt hpow]⟩
  | @tail u v walk edge ih =>
    rcases edge with rfl | rfl
    · cases i with
      | zero =>
        refine ⟨0, 2 * u + 1, by decide, Or.inr (Or.inr (walk.tail (Or.inl rfl))), ?_⟩
        simp
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * u + 1) / 2 = u by omega]
        exact ih i
    · by_cases hi : 5 ≤ i
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [pow_add, show (2 : ℕ) ^ 5 = 32 by decide, ← Nat.div_div_eq_div_mul,
          show (32 * u) / 32 = u by omega]
        exact ih j
      · by_cases hz : i = 0
        · subst i
          refine ⟨0, 32 * u, by decide, Or.inr (Or.inr (walk.tail (Or.inr rfl))), ?_⟩
          simp
        · refine ⟨5 - i, u, by omega, Or.inr (Or.inr walk), ?_⟩
          rw [divInsideZeroBlock u i (by omega), show 5 - i = 4 - i + 1 by omega,
            pow_succ', Nat.mul_assoc]

private theorem oddPrefix {m : ℕ}
    (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m)
    (i : ℕ) (ho : Odd (m / 2 ^ i)) (hg : 1 < m / 2 ^ i) :
    ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (m / 2 ^ i) := by
  obtain ⟨d, q, _, hq, he⟩ := prefixPhase walk i
  cases d with
  | zero =>
    simp only [pow_zero, one_mul] at he
    rcases hq with rfl | rfl | hq
    · omega
    · omega
    · exact he ▸ hq
  | succ d =>
    rw [pow_succ', Nat.mul_assoc] at he
    have hpar := Nat.odd_iff.mp ho
    omega

private theorem trailingZeros {m k a : ℕ}
    (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m)
    (ha : Odd a) (hg : 1 < a) (he : m = 2 ^ k * a) : 5 ∣ k := by
  induction walk generalizing k with
  | refl =>
    by_cases hsmall : k < 5
    · have hpar := Nat.odd_iff.mp ha
      interval_cases k <;> norm_num at he <;> omega
    · have hpow : 16 < (2 : ℕ) ^ k := by
        calc
          16 < (2 : ℕ) ^ 5 := by decide
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by decide) (by omega)
      have hle : (2 : ℕ) ^ k ≤ 2 ^ k * a := Nat.le_mul_of_pos_right _ (by omega)
      omega
  | @tail u v walk edge ih =>
    rcases edge with rfl | rfl
    · cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ', Nat.mul_assoc] at he
        omega
    · by_cases hsmall : k < 5
      · have hpar := Nat.odd_iff.mp ha
        interval_cases k <;> norm_num at he <;> omega
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ k)
        rw [pow_add, show (2 : ℕ) ^ 5 = 32 by decide, Nat.mul_assoc] at he
        have hu : u = 2 ^ j * a := by omega
        exact dvd_add (by decide) (ih hu)

private theorem internalGap {m i k a : ℕ}
    (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m)
    (ha : Odd a) (hg : 1 < a) (he : m / 2 ^ i = 2 * (2 ^ k * a) + 1) : 5 ∣ k := by
  have ha_pos : 0 < a := by omega
  have hpos : 0 < 2 ^ k * a := by positivity
  have hodd : Odd (m / 2 ^ i) := Nat.odd_iff.mpr (by rw [he]; omega)
  have hgt : 1 < m / 2 ^ i := by rw [he]; omega
  have hprefix := oddPrefix walk i hodd hgt
  rw [he] at hprefix
  generalize hq : 2 * (2 ^ k * a) + 1 = q at hprefix
  cases hprefix with
  | refl => omega
  | @tail u v walk edge =>
    rcases edge with e | e
    · exact trailingZeros walk ha hg (by omega)
    · omega

/-- The gap crossing from the leading part of the power to its small odd offset
is an internal gap, so its length is divisible by five. -/
private theorem binomialGap (r s a b : ℕ) (hsr : s < r) (ha : Odd a) (hb : Odd b)
    (hlo : 2 ^ s ≤ b ^ 5) (hhi : b ^ 5 < 2 ^ (s + 1))
    (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16
      ((2 ^ r * a + b) ^ 5)) : 5 ∣ r - s - 1 := by
  let t : ℕ := 2 ^ r
  obtain ⟨c, hexpand⟩ := fifthExpansion t a b
  let u : ℕ := 5 * a * b ^ 4 + t * c
  have ht : t = 2 * 2 ^ (r - 1) := by
    dsimp [t]
    conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ']
  have hu : Odd u := by
    apply Nat.odd_iff.mpr
    have hodd := Nat.odd_iff.mp ((Odd.mul (by decide : Odd (5 : ℕ)) ha).mul (hb.pow : Odd (b ^ 4)))
    change (5 * a * b ^ 4 + t * c) % 2 = 1
    rw [ht, Nat.mul_assoc 2]
    omega
  have hgt : 1 < u := by
    have ha_pos : 0 < a := by have := Nat.odd_iff.mp ha; omega
    have hb_pos : 0 < b := by have := Nat.odd_iff.mp hb; omega
    have hpos : 0 < a * b ^ 4 := by positivity
    change 1 < 5 * a * b ^ 4 + t * c
    rw [mul_assoc 5 a]
    omega
  have hlow : b ^ 5 / 2 ^ s = 1 := by
    exact Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa [pow_succ'] using hhi)
  have ht' : t = 2 * 2 ^ (r - s - 1) * 2 ^ s := by
    dsimp [t]
    conv_lhs => rw [show r = (r - s - 1 + 1) + s by omega, pow_add, pow_succ']
  apply internalGap (i := s) walk hu hgt
  change ((t * a + b) ^ 5) / 2 ^ s = _
  change (t * a + b) ^ 5 = b ^ 5 + u * t at hexpand
  rw [hexpand, ht', show u * (2 * 2 ^ (r - s - 1) * 2 ^ s) =
    (2 * (2 ^ (r - s - 1) * u)) * 2 ^ s by ac_rfl,
    Nat.add_mul_div_right _ _ (by positivity), hlow, add_comm]


private theorem gapAtBlockBoundary {m i r l s c w : ℕ}
    (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m)
    (hr : l < r) (hlo : 2 ^ l ≤ c) (hhi : c < 2 ^ (l + 1))
    (hw : Odd w) (hgt : 1 < w) (he : m / 2 ^ i = c + 2 ^ r * (2 ^ s * w)) :
    5 ∣ r + s - l - 1 := by
  apply internalGap (i := i + l) walk hw hgt
  have htwo : (2 : ℕ) ^ l > 0 := by positivity
  have hquot : c / 2 ^ l = 1 := by
    exact Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa [pow_succ'] using hhi)
  have hsplit : (2 : ℕ) ^ r * (2 ^ s * w) =
      (2 * (2 ^ (r + s - l - 1) * w)) * 2 ^ l := by
    conv_lhs => rw [← mul_assoc, ← pow_add, show r + s = (r + s - l - 1 + 1) + l by omega,
      pow_add, pow_succ']
    ac_rfl
  rw [pow_add, ← Nat.div_div_eq_div_mul, he, hsplit, Nat.add_mul_div_right _ _ htwo, hquot, add_comm]

private theorem logBoundsOfProduct {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    2 ^ (a.log2 + b.log2) ≤ a * b ∧ a * b < 2 ^ (a.log2 + b.log2 + 2) := by
  constructor
  · rw [pow_add]
    exact Nat.mul_le_mul (Nat.log2_self_le ha.ne') (Nat.log2_self_le hb.ne')
  · rw [show a.log2 + b.log2 + 2 = (a.log2 + 1) + (b.log2 + 1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self

private theorem logBalance {c₁ c₂ c₃ c₄ : ℕ} (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (h₃ : 0 < c₃) (h₄ : 0 < c₄) (he : c₂ * c₃ = 4 * (c₁ * c₄)) :
    c₁.log2 + c₄.log2 < c₂.log2 + c₃.log2 ∧
      c₂.log2 + c₃.log2 < c₁.log2 + c₄.log2 + 4 := by
  obtain ⟨hl₁, hh₁⟩ := logBoundsOfProduct h₁ h₄
  obtain ⟨hl₂, hh₂⟩ := logBoundsOfProduct h₂ h₃
  have hl : 2 ^ (c₁.log2 + c₄.log2 + 2) ≤ c₂ * c₃ := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_comm _ 4, he]
    exact Nat.mul_le_mul_left _ hl₁
  have hh : c₂ * c₃ < 2 ^ (c₁.log2 + c₄.log2 + 4) := by
    rw [show c₁.log2 + c₄.log2 + 4 = (c₁.log2 + c₄.log2 + 2) + 2 by omega,
      pow_add, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_comm _ 4, he]
    exact Nat.mul_lt_mul_of_pos_left hh₁ (by decide)
  have hL := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hl.trans_lt hh₂)
  have hR := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hl₂.trans_lt hh)
  exact ⟨by omega, hR⟩

set_option maxHeartbeats 1500000 in
/-- When the binomial terms fit in separate blocks, four internal gaps force
incompatible conditions on the logarithms of the middle coefficients. -/
private theorem separatedBinomialObstruction (r a b : ℕ) (hr : 3 ≤ r) (ha : Odd a) (hb : Odd b)
    (h₀ : b ^ 5 < 2 ^ r) (h₁ : 5 * a * b ^ 4 < 2 ^ r) (h₂ : 10 * a ^ 2 * b ^ 3 < 2 ^ r)
    (h₃ : 10 * a ^ 3 * b ^ 2 < 2 ^ r) (h₄ : 5 * a ^ 4 * b < 2 ^ r) :
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 ((2 ^ r * a + b) ^ 5) := by
  intro walk
  by_cases haOne : a = 1
  · subst a
    exact nearDyadicObstruction r 1 b hr (by decide) hb h₀ walk
  have hapos : 0 < a := by have h := Nat.odd_iff.mp ha; omega
  have hbpos : 0 < b := by have h := Nat.odd_iff.mp hb; omega
  let t : ℕ := 2 ^ r
  let m : ℕ := (t * a + b) ^ 5
  let c₁ : ℕ := 5 * a * b ^ 4
  let c₂ : ℕ := 10 * a ^ 2 * b ^ 3
  let c₃ : ℕ := 10 * a ^ 3 * b ^ 2
  let c₄ : ℕ := 5 * a ^ 4 * b
  let c₅ : ℕ := a ^ 5
  let u₄ : ℕ := c₄ + t * c₅
  let u₃ : ℕ := c₃ + t * u₄
  let u₂ : ℕ := c₂ + t * u₃
  let u₁ : ℕ := c₁ + t * u₂
  have hm : m = b ^ 5 + t * u₁ := by dsimp [m, u₁, u₂, u₃, u₄, c₁, c₂, c₃, c₄, c₅]; ring
  have ht : 0 < t := by dsimp [t]; positivity
  have next (i c u : ℕ) (hc : c < t) (he : m / 2 ^ i = c + t * u) : m / 2 ^ (i + r) = u := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, he]
    change (c + t * u) / t = u
    rw [Nat.mul_comm t u, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hc, zero_add]
  have hv₁ : m / 2 ^ (0 + r) = u₁ := next 0 (b ^ 5) u₁ h₀ (by simpa using hm)
  have hv₂ : m / 2 ^ ((0 + r) + r) = u₂ := next (0 + r) c₁ u₂ h₁ hv₁
  have hv₃ : m / 2 ^ (((0 + r) + r) + r) = u₃ := next ((0 + r) + r) c₂ u₃ h₂ hv₂
  have hv₄ : m / 2 ^ ((((0 + r) + r) + r) + r) = u₄ := next (((0 + r) + r) + r) c₃ u₄ h₃ hv₃
  let h : ℕ := 2 ^ (r - 1)
  have hEven : 2 ∣ h := by
    dsimp [h]
    exact (by decide : 2 ∣ (2 : ℕ) ^ 1).trans (pow_dvd_pow _ (by omega))
  have ht2 : t = 2 * h := by
    dsimp [t, h]
    conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ']
  have addEven (d x : ℕ) (hd : Odd d) : Odd (d + h * x) := by
    obtain ⟨z, hz⟩ := hEven
    have hpar := Nat.odd_iff.mp hd
    apply Nat.odd_iff.mpr
    rw [hz, Nat.mul_assoc]
    omega
  let d₂ : ℕ := 5 * a ^ 2 * b ^ 3
  let d₃ : ℕ := 5 * a ^ 3 * b ^ 2
  let w₂ : ℕ := d₂ + h * u₃
  let w₃ : ℕ := d₃ + h * u₄
  have hu₂ : u₂ = 2 ^ 1 * w₂ := by dsimp [u₂, c₂, w₂, d₂]; rw [ht2]; ring
  have hu₃ : u₃ = 2 ^ 1 * w₃ := by dsimp [u₃, c₃, w₃, d₃]; rw [ht2]; ring
  have odd5 : Odd (5 : ℕ) := by decide
  have ho₂ : Odd w₂ := addEven _ _ ((odd5.mul ha.pow).mul hb.pow)
  have ho₃ : Odd w₃ := addEven _ _ ((odd5.mul ha.pow).mul hb.pow)
  have ho₄ : Odd u₄ := by
    have hc : Odd c₄ := (odd5.mul ha.pow).mul hb
    have hp := Nat.odd_iff.mp hc
    apply Nat.odd_iff.mpr
    change (c₄ + t * c₅) % 2 = 1
    rw [ht2, Nat.mul_assoc]
    omega
  have ho₅ : Odd c₅ := ha.pow
  have hgt₂ : 1 < w₂ := by
    have hm : 0 < a ^ 2 * b ^ 3 := by positivity
    dsimp [w₂, d₂]
    rw [mul_assoc 5]
    omega
  have hgt₃ : 1 < w₃ := by
    have hm : 0 < a ^ 3 * b ^ 2 := by positivity
    dsimp [w₃, d₃]
    rw [mul_assoc 5]
    omega
  have hgt₄ : 1 < u₄ := by
    have hm : 0 < a ^ 4 * b := by positivity
    dsimp [u₄, c₄]
    rw [mul_assoc 5]
    omega
  have hgt₅ : 1 < c₅ := by
    exact Nat.one_lt_pow (by decide : 5 ≠ 0) (by omega : 1 < a)
  have hp₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hp₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hp₃ : 0 < c₃ := by dsimp [c₃]; positivity
  have hp₄ : 0 < c₄ := by dsimp [c₄]; positivity
  have hr₁ := (Nat.log2_lt hp₁.ne').2 h₁
  have hr₂ := (Nat.log2_lt hp₂.ne').2 h₂
  have hr₃ := (Nat.log2_lt hp₃.ne').2 h₃
  have hr₄ := (Nat.log2_lt hp₄.ne').2 h₄
  have hg₁ := gapAtBlockBoundary walk hr₁ (Nat.log2_self_le hp₁.ne') Nat.lt_log2_self
    ho₂ hgt₂ (by simpa only [u₁, hu₂] using hv₁)
  have hg₂ := gapAtBlockBoundary walk hr₂ (Nat.log2_self_le hp₂.ne') Nat.lt_log2_self
    ho₃ hgt₃ (by simpa only [u₂, hu₃] using hv₂)
  have hg₃ := gapAtBlockBoundary (s := 0) walk hr₃ (Nat.log2_self_le hp₃.ne') Nat.lt_log2_self
    ho₄ hgt₄ (by simpa only [u₃, pow_zero, one_mul] using hv₃)
  have hg₄ := gapAtBlockBoundary (s := 0) walk hr₄ (Nat.log2_self_le hp₄.ne') Nat.lt_log2_self
    ho₅ hgt₅ (by simpa only [u₄, pow_zero, one_mul] using hv₄)
  have hprod : c₂ * c₃ = 4 * (c₁ * c₄) := by dsimp [c₁, c₂, c₃, c₄]; ring
  obtain ⟨hL, hR⟩ := logBalance hp₁ hp₂ hp₃ hp₄ hprod
  rw [Nat.dvd_iff_mod_eq_zero] at hg₁ hg₂ hg₃ hg₄
  omega

private theorem paddedThirtyThree (k : ℕ) :
    ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (33 * 2 ^ (5 * k)) := by
  induction k with
  | zero =>
    simpa using (ReflTransGen.refl (r := fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) (a := 16)).tail
      (show 33 = 2 * 16 + 1 ∨ 33 = 32 * 16 from Or.inl rfl)
  | succ k ih =>
    have he : 33 * 2 ^ (5 * (k + 1)) = 32 * (33 * 2 ^ (5 * k)) := by
      rw [show 5 * (k + 1) = 5 * k + 5 by omega, pow_add, show (2 : ℕ) ^ 5 = 32 by decide]
      ac_rfl
    rw [he]
    exact ih.tail (Or.inr rfl)

/-- Overlapping windows of any fixed width can all occur in legal words even
when the full word has an illegal long internal gap. -/
theorem boundedWindowsDoNotCharacterizeWalk (w l : ℕ) (hl : w ≤ l) (hpos : 0 < l)
    (hgap : ¬ 5 ∣ l - 1) :
    (∀ i : ℕ, ∃ v t : ℕ,
      ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 v ∧
      ((33 * 2 ^ l + 1) / 2 ^ i) % 2 ^ w = (v / 2 ^ t) % 2 ^ w) ∧
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (33 * 2 ^ l + 1) := by
  have hPow : (2 : ℕ) ^ l = 2 * 2 ^ (l - 1) := by
    conv_lhs => rw [show l = l - 1 + 1 by omega, pow_succ']
  constructor
  · intro i
    cases i with
    | zero =>
      have hstep := (paddedThirtyThree w).tail
        (show 2 * (33 * 2 ^ (5 * w)) + 1 = 2 * (33 * 2 ^ (5 * w)) + 1 ∨
          2 * (33 * 2 ^ (5 * w)) + 1 = 32 * (33 * 2 ^ (5 * w)) from Or.inl rfl)
      have hv : 2 * (33 * 2 ^ (5 * w)) + 1 = 33 * 2 ^ (5 * w + 1) + 1 := by
        rw [pow_succ']
        ac_rfl
      rw [hv] at hstep
      refine ⟨_, 0, hstep, ?_⟩
      simp only [pow_zero, Nat.div_one]
      have hmod (j : ℕ) (hj : w ≤ j) : (33 * 2 ^ j + 1) % 2 ^ w = 1 % 2 ^ w := by
        have hd : 2 ^ w ∣ 33 * 2 ^ j := dvd_mul_of_dvd_right (pow_dvd_pow _ hj) _
        have he := hd.modEq_zero_nat.add_right 1
        simpa only [Nat.ModEq, zero_add] using he
      rw [hmod l hl, hmod (5 * w + 1) (by omega)]
    | succ i =>
      have hhalf : (33 * 2 ^ l + 1) / 2 = (33 * 2 ^ l) / 2 := by
        rw [hPow, ← Nat.mul_assoc, show 33 * 2 = 2 * 33 by decide, Nat.mul_assoc 2]
        omega
      have hcut : (33 * 2 ^ l + 1) / 2 ^ (i + 1) = (33 * 2 ^ l) / 2 ^ (i + 1) := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hhalf]
      have hpad : (33 * 2 ^ (5 * l)) / 2 ^ (4 * l) = 33 * 2 ^ l := by
        rw [show 5 * l = 4 * l + l by omega, pow_add,
          show 33 * (2 ^ (4 * l) * 2 ^ l) = 2 ^ (4 * l) * (33 * 2 ^ l) by ac_rfl,
          Nat.mul_div_cancel_left _ (by positivity)]
      refine ⟨33 * 2 ^ (5 * l), 4 * l + (i + 1), paddedThirtyThree l, ?_⟩
      have hshift : (2 : ℕ) ^ (4 * l + (i + 1)) = 2 ^ (4 * l) * 2 ^ (i + 1) := by rw [pow_add]
      rw [hcut, hshift, ← Nat.div_div_eq_div_mul, hpad]
  · intro walk
    apply hgap
    apply internalGap (i := 0) (a := 33) walk (by decide) (by decide)
    rw [pow_zero, Nat.div_one, hPow]
    congr 1
    ac_rfl

private theorem walkMod1024 {m : ℕ}
    (h : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m) :
    m % 1024 ∈ [0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96, 127, 131, 135,
      193, 224, 255, 263, 271, 387, 449, 480, 511, 512, 527, 543, 775, 899, 961, 992, 1023] := by
  let positions : List ℕ := [0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96, 127, 131, 135,
    193, 224, 255, 263, 271, 387, 449, 480, 511, 512, 527, 543, 775, 899, 961, 992, 1023]
  change m % 1024 ∈ positions
  have closed : ∀ r ∈ positions, (2 * r + 1) % 1024 ∈ positions ∧
      (32 * r) % 1024 ∈ positions := by decide
  induction h with
  | refl => decide
  | @tail u v _ edge ih =>
    have hu : u ≡ u % 1024 [MOD 1024] := (Nat.mod_mod _ _).symm
    have hr := closed (u % 1024) ih
    rcases edge with rfl | rfl
    · have he := (hu.mul_left 2).add_right 1
      change (2 * u + 1) % 1024 = (2 * (u % 1024) + 1) % 1024 at he
      rw [he]
      exact hr.1
    · have he := hu.mul_left 32
      change (32 * u) % 1024 = (32 * (u % 1024)) % 1024 at he
      rw [he]
      exact hr.2

/-- Every ten-bit window is a walk residue shifted by the unfinished zero block. -/
private theorem walkBinaryWindow {m : ℕ}
    (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m) (i : ℕ) :
    ∃ d ∈ ([0, 1, 2, 3, 4] : List ℕ),
      ∃ q ∈ [0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96, 127, 131, 135, 193, 224, 255,
        263, 271, 387, 449, 480, 511, 512, 527, 543, 775, 899, 961, 992, 1023],
        (m / 2 ^ i) % 1024 = (2 ^ d * q) % 1024 := by
  obtain ⟨d, q, hd, hq, he⟩ := prefixPhase walk i
  have hdMem : d ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    interval_cases d <;> decide
  refine ⟨d, hdMem, q % 1024, ?_, ?_⟩
  · rcases hq with rfl | rfl | hq
    · decide
    · decide
    · exact walkMod1024 hq
  · rw [he, Nat.mul_mod (2 ^ d) q, Nat.mul_mod (2 ^ d) (q % 1024), Nat.mod_mod]

private theorem oddFifthInject {k a b : ℕ} (ha : Odd a) (hb : Odd b)
    (h : a ^ 5 ≡ b ^ 5 [MOD 2 ^ k]) : a ≡ b [MOD 2 ^ k] := by
  have ordered (x y : ℕ) (hx : Odd x) (hy : Odd y) (hxy : x ≤ y)
      (hp : x ^ 5 ≡ y ^ 5 [MOD 2 ^ k]) : x ≡ y [MOD 2 ^ k] := by
    let c : ℕ := y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4
    have hc₁ : Even (y ^ 4 + y ^ 3 * x) := hy.pow.add_odd (hy.pow.mul hx)
    have hc₂ : Even (y ^ 2 * x ^ 2 + y * x ^ 3) := (hy.pow.mul hx.pow).add_odd (hy.mul hx.pow)
    have hc : Odd c := by
      simpa only [c, add_assoc] using (hc₁.add hc₂).add_odd (hx.pow : Odd (x ^ 4))
    have hcoprime : Nat.Coprime (2 ^ k) c := by
      apply Nat.Coprime.pow_left
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff.mp hc]
      decide
    have hexpand : y ^ 5 = x ^ 5 + c * (y - x) := by
      dsimp [c]
      zify [hxy]
      ring
    have hdiff := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hxy 5)).1 hp
    rw [hexpand, Nat.add_sub_cancel_left] at hdiff
    exact (Nat.modEq_iff_dvd' hxy).2 (hcoprime.dvd_of_dvd_mul_left hdiff)
  rcases le_total a b with hab | hba
  · exact ordered a b ha hb hab h
  · exact (ordered b a hb ha hba h.symm).symm

private theorem sparseFromWindows (digits : Finset ℕ)
    (hWindow : ∀ m : ℕ,
      ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m →
      ∀ i : ℕ, (m / 2 ^ i) % 1024 ∈ digits) (k : ℕ) :
    ∃ residues : Finset ℕ, residues.card ≤ digits.card ^ k ∧
      ∀ n : ℕ, Odd n →
        ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5) →
        n % 1024 ^ k ∈ residues := by
  let block (j : ℕ) : Finset ℕ := Nat.rec {0} (fun _ s =>
    (digits ×ˢ s).image (fun xy => xy.1 + 1024 * xy.2)) j
  have hCard (j : ℕ) : (block j).card ≤ digits.card ^ j := by
    induction j with
    | zero => simp [block]
    | succ j ih =>
      change ((digits ×ˢ block j).image (fun xy => xy.1 + 1024 * xy.2)).card ≤ digits.card ^ (j + 1)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, pow_succ']
      exact Nat.mul_le_mul_left _ ih
  have hWalk {m : ℕ} (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m)
      (j i : ℕ) : (m / 2 ^ i) % 1024 ^ j ∈ block j := by
    induction j generalizing i with
    | zero => simp [block, Nat.mod_one]
    | succ j ih =>
      have he : (m / 2 ^ i) / 1024 = m / 2 ^ (i + 10) := by
        rw [pow_add, Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 10 = 1024 by decide]
      have hdigit := hWindow m walk i
      change (m / 2 ^ i) % 1024 ^ (j + 1) ∈
        (digits ×ˢ block j).image (fun xy => xy.1 + 1024 * xy.2)
      rw [pow_succ', Nat.mod_mul, he]
      exact Finset.mem_image.mpr ⟨((m / 2 ^ i) % 1024, (m / 2 ^ (i + 10)) % 1024 ^ j),
        Finset.mem_product.mpr ⟨hdigit, ih (i + 10)⟩, rfl⟩
  cases k with
  | zero =>
    exact ⟨{0}, by simp, by simp [Nat.mod_one]⟩
  | succ k =>
    let m : ℕ := 1024 ^ (k + 1)
    let roots := (Finset.range m).filter (fun n => n % 2 = 1 ∧ n ^ 5 % m ∈ block (k + 1))
    have hinj : Set.InjOn (fun n : ℕ => n ^ 5 % m) (↑roots : Set ℕ) := by
      intro a ha b hb h
      have hA := Finset.mem_filter.mp ha
      have hB := Finset.mem_filter.mp hb
      have hmod : m = 2 ^ (10 * (k + 1)) := by dsimp [m]; rw [pow_mul]; rfl
      have h' : a ^ 5 ≡ b ^ 5 [MOD 2 ^ (10 * (k + 1))] := by
        change a ^ 5 % m = b ^ 5 % m at h
        rw [hmod] at h
        exact h
      have hab := oddFifthInject (Nat.odd_iff.mpr hA.2.1) (Nat.odd_iff.mpr hB.2.1) h'
      change a % (2 ^ (10 * (k + 1))) = b % (2 ^ (10 * (k + 1))) at hab
      rw [← hmod, Nat.mod_eq_of_lt (Finset.mem_range.mp hA.1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hB.1)] at hab
      exact hab
    have hmap : Set.MapsTo (fun n : ℕ => n ^ 5 % m) (↑roots : Set ℕ) (↑(block (k + 1)) : Set ℕ) := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2.2
    refine ⟨roots, (Finset.card_le_card_of_injOn _ hmap hinj).trans (hCard (k + 1)), ?_⟩
    intro n hn walk
    have hm : 0 < m := by dsimp [m]; positivity
    have hEven : 2 ∣ m := (by decide : 2 ∣ (1024 : ℕ)).trans (dvd_pow_self _ (by omega))
    have hParity : n % m % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd n hEven]
      exact Nat.odd_iff.mp hn
    have hwalk := hWalk walk (k + 1) 0
    simp only [pow_zero, Nat.div_one] at hwalk
    change n ^ 5 % m ∈ block (k + 1) at hwalk
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.mod_lt n hm), hParity, by rwa [← Nat.pow_mod]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- At each scale 1024^k, at most 91^k residue classes can contain an odd root
whose fifth power belongs to the walk. The set is independent of the root. -/
theorem sparseOddRootResidues (k : ℕ) :
    ∃ residues : Finset ℕ, residues.card ≤ 91 ^ k ∧
      ∀ n : ℕ, Odd n →
        ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5) →
        n % 1024 ^ k ∈ residues := by
  let digitList : List ℕ := ([0, 1, 2, 3, 4] : List ℕ).flatMap fun d =>
    ([0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96, 127, 131, 135, 193, 224, 255,
      263, 271, 387, 449, 480, 511, 512, 527, 543, 775, 899, 961, 992, 1023] : List ℕ).map
      (fun q => (2 ^ d * q) % 1024)
  let digits := digitList.toFinset
  have hDigits : digits.card = 91 := by decide
  have hWindow (m : ℕ)
      (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m) (i : ℕ) :
      (m / 2 ^ i) % 1024 ∈ digits := by
    obtain ⟨d, hd, q, hq, hwindow⟩ := walkBinaryWindow walk i
    have hqList : (2 ^ d * q) % 1024 ∈ digitList :=
      List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
    rw [hwindow]
    exact List.mem_toFinset.mpr hqList
  have h := sparseFromWindows digits hWindow k
  rw [hDigits] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rootMod1024 (n : ℕ) (hodd : Odd n)
    (h : n ^ 5 % 1024 ∈ [0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96, 127, 131, 135,
      193, 224, 255, 263, 271, 387, 449, 480, 511, 512, 527, 543, 775, 899, 961, 992, 1023]) :
    n % 1024 ∈ [1, 19, 83, 193, 207, 211, 255, 359, 415, 417, 449, 487, 511,
      595, 639, 705, 719, 743, 831, 833, 851, 927, 975, 999, 1023] := by
  have certificate : ∀ r : Fin 512,
      (2 * (r : ℕ) + 1) ^ 5 % 1024 ∈ [0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96,
        127, 131, 135, 193, 224, 255, 263, 271, 387, 449, 480, 511, 512, 527, 543, 775,
        899, 961, 992, 1023] →
      2 * (r : ℕ) + 1 ∈ [1, 19, 83, 193, 207, 211, 255, 359, 415, 417, 449, 487, 511,
        595, 639, 705, 719, 743, 831, 833, 851, 927, 975, 999, 1023] := by decide
  have hlt := Nat.mod_lt n (by decide : 0 < 1024)
  let r : Fin 512 := ⟨n % 1024 / 2, by omega⟩
  have hp := Nat.odd_iff.mp hodd
  have he : 2 * (r : ℕ) + 1 = n % 1024 := by dsimp [r]; omega
  obtain hr := certificate r
  rw [he, ← Nat.pow_mod] at hr
  exact hr h

private theorem leadingBoundary (u : ℕ)
    (hu : u ∈ [16, 33, 67, 135, 271, 512, 543, 1025, 1056, 1087, 2051, 2113, 2144,
      2175, 4103, 4227, 4289, 4320, 4351]) (v : ℕ) (hv : v = 2 * u + 1 ∨ v = 32 * u) :
    v ∈ [16, 33, 67, 135, 271, 512, 543, 1025, 1056, 1087, 2051, 2113, 2144,
      2175, 4103, 4227, 4289, 4320, 4351] ∨
    ∃ e ∈ ([0, 1, 2, 3, 4] : List ℕ), ∃ p ∈ [8192, 8200, 8204, 8206, 8207, 8448,
      8452, 8454, 8455, 8576, 8578, 8579, 8640, 8641, 8672, 8688, 8696, 8700, 8702, 8703],
      p * 2 ^ e ≤ v ∧ v < (p + 1) * 2 ^ e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hv with rfl | rfl <;>
    rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst u <;> decide

/-- After the walk reaches fourteen bits, the leading fourteen bits stay fixed. -/
private theorem walkLeadingInterval {m : ℕ}
    (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m) :
    m ∈ [16, 33, 67, 135, 271, 512, 543, 1025, 1056, 1087, 2051, 2113, 2144,
      2175, 4103, 4227, 4289, 4320, 4351] ∨
    ∃ e p : ℕ, p ∈ [8192, 8200, 8204, 8206, 8207, 8448, 8452, 8454, 8455, 8576,
      8578, 8579, 8640, 8641, 8672, 8688, 8696, 8700, 8702, 8703] ∧
      p * 2 ^ e ≤ m ∧ m < (p + 1) * 2 ^ e := by
  induction walk with
  | refl => exact Or.inl (by decide)
  | @tail u v walk edge ih =>
    rcases ih with hs | ⟨e, p, hp, hlo, hhi⟩
    · rcases leadingBoundary u hs v edge with h | ⟨d, _, q, hq, hlo, hhi⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, q, hq, hlo, hhi⟩
    · right
      rcases edge with rfl | rfl
      · refine ⟨e + 1, p, hp, ?_, ?_⟩
        · rw [pow_succ', Nat.mul_left_comm p 2]
          omega
        · rw [pow_succ', Nat.mul_left_comm (p + 1) 2]
          omega
      · have he : (2 : ℕ) ^ (e + 5) = 32 * 2 ^ e := by
          rw [Nat.add_comm e 5, pow_add]
          rfl
        refine ⟨e + 5, p, hp, ?_, ?_⟩
        · rw [he, Nat.mul_left_comm p 32]
          omega
        · rw [he, Nat.mul_left_comm (p + 1) 32]
          omega

/-- The leading fourteen bits confine fifth-power roots to one hundred intervals
on every dyadic scale. -/
private theorem rootLeadingInterval {n k : ℕ} (hn : 0 < n) (hk₁ : 2 ^ k ≤ n)
    (hk₂ : n < 2 ^ (k + 1))
    (walk : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5)) :
    ∃ j p : ℕ, j < 5 ∧ p ∈ [8192, 8200, 8204, 8206, 8207, 8448, 8452, 8454, 8455,
      8576, 8578, 8579, 8640, 8641, 8672, 8688, 8696, 8700, 8702, 8703] ∧
      p * 2 ^ (5 * k + j) ≤ 8192 * n ^ 5 ∧ 8192 * n ^ 5 < (p + 1) * 2 ^ (5 * k + j) := by
  have padded := ((walk.tail (Or.inr rfl)).tail (Or.inr rfl)).tail (Or.inr rfl)
  rw [show 32 * (32 * (32 * n ^ 5)) = 32768 * n ^ 5 by ring] at padded
  have hpos : 0 < n ^ 5 := by positivity
  rcases walkLeadingInterval padded with hsmall | ⟨e, p, hp, hlo, hhi⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
    omega
  have hpBounds : 8192 ≤ p ∧ p + 1 ≤ 16384 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  have he : 2 ≤ e := by
    by_contra! h
    interval_cases e <;> norm_num at hhi <;> omega
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_left_comm p 4] at hlo
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_left_comm (p + 1) 4] at hhi
  have hfLo : p * 2 ^ f ≤ 8192 * n ^ 5 := by omega
  have hfHi : 8192 * n ^ 5 < (p + 1) * 2 ^ f := by omega
  have hpLo : 2 ^ (13 + f) ≤ 8192 * n ^ 5 := by
    rw [pow_add, show (2 : ℕ) ^ 13 = 8192 by decide]
    exact (Nat.mul_le_mul_right _ hpBounds.1).trans hfLo
  have hpHi : 8192 * n ^ 5 < 2 ^ (14 + f) := by
    rw [pow_add, show (2 : ℕ) ^ 14 = 16384 by decide]
    exact hfHi.trans_le (Nat.mul_le_mul_right _ hpBounds.2)
  have hnLo : 2 ^ (13 + 5 * k) ≤ 8192 * n ^ 5 := by
    rw [pow_add, Nat.mul_comm 5 k, pow_mul, show (2 : ℕ) ^ 13 = 8192 by decide]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk₁ _)
  have hnHi : 8192 * n ^ 5 < 2 ^ (13 + 5 * (k + 1)) := by
    rw [pow_add, Nat.mul_comm 5 (k + 1), pow_mul, show (2 : ℕ) ^ 13 = 8192 by decide]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hk₂ (by decide)) (by decide)
  have hL := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hnLo.trans_lt hpHi)
  have hU := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hpLo.trans_lt hnHi)
  let j := f - 5 * k
  have hj : j < 5 := by dsimp [j]; omega
  have hsum : 5 * k + j = f := by dsimp [j]; omega
  exact ⟨j, p, hj, hp, hsum ▸ hfLo, hsum ▸ hfHi⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
/-- In the range below 2^20, the two binary ends and the mod-31 classes
leave only roots whose fifth power contains 101. -/
private theorem boundedRootObstruction (n : ℕ) (hn : 0 < n) (hsmall : n < 1048576)
    (h31 : n % 31 ∈ [7, 14, 19, 25, 28])
    (h1024 : n % 1024 ∈ [1, 19, 83, 193, 207, 211, 255, 359, 415, 417, 449, 487, 511,
      595, 639, 705, 719, 743, 831, 833, 851, 927, 975, 999, 1023])
    (hleading : ∃ j p : ℕ, j < 5 ∧ p ∈ [8192, 8200, 8204, 8206, 8207, 8448, 8452,
      8454, 8455, 8576, 8578, 8579, 8640, 8641, 8672, 8688, 8696, 8700, 8702, 8703] ∧
      p * 2 ^ (5 * n.log2 + j) ≤ 8192 * n ^ 5 ∧
      8192 * n ^ 5 < (p + 1) * 2 ^ (5 * n.log2 + j)) :
    ∃ i : ℕ, (n ^ 5 / 2 ^ i) % 8 = 5 := by
  -- Compute trial endpoints quickly, then check the required inequalities directly.
  let rootGuess (k j p : ℕ) := Nat.nthRoot.go 3 ((p * 2 ^ (5 * k + j) - 1) / 8192)
    32 (2 ^ (k + 1))
  let low (k j p : ℕ) := rootGuess k j p + 1
  let high (k j p : ℕ) := rootGuess k j (p + 1)
  let endpoints (k j p : ℕ) : Prop :=
    8192 * rootGuess k j p ^ 5 < p * 2 ^ (5 * k + j) ∧
    (p + 1) * 2 ^ (5 * k + j) ≤ 8192 * (high k j p + 1) ^ 5
  let tests (x : ℕ) : Bool :=
    if x % 31 ∈ [7, 14, 19, 25, 28] ∧
        x % 1024 ∈ [1, 19, 83, 193, 207, 211, 255, 359, 415, 417, 449, 487, 511,
          595, 639, 705, 719, 743, 831, 833, 851, 927, 975, 999, 1023] then
      (List.range 100).any (fun i => decide ((x ^ 5 / 2 ^ i) % 8 = 5))
    else true
  let prefixes : List ℕ := [8192, 8200, 8204, 8206, 8207, 8448, 8452, 8454, 8455, 8576,
    8578, 8579, 8640, 8641, 8672, 8688, 8696, 8700, 8702, 8703]
  let row (k : ℕ) : Bool := (List.range 5).all (fun j =>
    prefixes.all (fun p =>
      decide (8192 * rootGuess k j p ^ 5 < p * 2 ^ (5 * k + j) ∧
        (p + 1) * 2 ^ (5 * k + j) ≤ 8192 * (high k j p + 1) ^ 5) &&
      (List.range' (low k j p) (high k j p + 1 - low k j p)).all tests))
  have certificate : ∀ k < 20, row k = true := by
    intro k hk
    interval_cases k <;> decide
  obtain ⟨j, p, hj, hp, hlo, hhi⟩ := hleading
  let k := n.log2
  have hk : k < 20 := (Nat.log2_lt (Nat.ne_of_gt hn)).2 (by simpa using hsmall)
  have hrow := certificate k hk
  have hjRow := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  have hpRow := List.all_eq_true.mp hjRow p hp
  obtain ⟨hcheckBounds, hcheckTests⟩ := Bool.and_eq_true_iff.mp hpRow
  have hbounds : endpoints k j p := of_decide_eq_true hcheckBounds
  have hl : low k j p ≤ n := by
    apply Nat.succ_le_of_lt
    by_contra! h
    have hpow := Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left h 5)
    exact (not_lt_of_ge (hlo.trans hpow)) hbounds.1
  have hu : n ≤ high k j p := by
    by_contra! h
    have hpow := Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 5)
    exact (not_lt_of_ge (hbounds.2.trans hpow)) hhi
  have hmem : n ∈ List.range' (low k j p) (high k j p + 1 - low k j p) := by
    rw [List.mem_range'_1]
    omega
  have htests := List.all_eq_true.mp hcheckTests n hmem
  simp only [tests, if_pos (And.intro h31 h1024)] at htests
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp htests
  exact ⟨i, of_decide_eq_true hi⟩

set_option maxHeartbeats 1800000 in
/-- An unbounded family satisfies the fixed modular and leading-interval tests.
Its window starting at bit five rules out the walk. -/
theorem fixedFiltersFamily (j r n : ℕ) (hj : 4 ≤ j) (hr : r = 5 * j + 2)
    (hn : n = 451 * 2 ^ r + 19) :
    Odd n ∧ n % 31 = 25 ∧ n % 1024 = 19 ∧
    2 ^ (r + 8) ≤ n ∧ n < 2 ^ (r + 9) ∧
    8688 * 2 ^ (5 * (r + 8) + 4) ≤ 8192 * n ^ 5 ∧
    8192 * n ^ 5 < 8689 * 2 ^ (5 * (r + 8) + 4) ∧
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5) := by
  have hR : 22 ≤ r := by omega
  have htwo : 0 < (2 : ℕ) ^ r := by positivity
  have h19 : 19 < (2 : ℕ) ^ r :=
    (by decide : 19 < (2 : ℕ) ^ 22).trans_le (pow_le_pow_right₀ (by decide) hR)
  have ha : Odd n := by
    have ht : (2 : ℕ) ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ']
    apply Nat.odd_iff.mpr
    rw [hn, ht, ← Nat.mul_assoc, show 451 * 2 = 2 * 451 by decide, Nat.mul_assoc 2]
    omega
  have h31 : n % 31 = 25 := by
    have ht : (2 : ℕ) ^ r ≡ 4 [MOD 31] := by
      rw [hr, pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
      have hc : (2 : ℕ) ^ 5 ≡ 1 [MOD 31] := by decide
      simpa only [one_pow, one_mul] using (hc.pow j).mul_right 4
    have hcong := (ht.mul_left 451).add_right 19
    rw [hn]
    exact hcong
  have ht15 : 19 ≡ n [MOD 2 ^ 15] := by
    apply (Nat.modEq_iff_dvd' (by rw [hn]; omega : 19 ≤ n)).2
    rw [hn, Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : 15 ≤ r)) _
  have h1024 : n % 1024 = 19 :=
    (ht15.of_dvd (by decide : 1024 ∣ (2 : ℕ) ^ 15)).symm
  have hrangeLo : 2 ^ (r + 8) ≤ n := by
    rw [pow_add, show (2 : ℕ) ^ 8 = 256 by decide, hn, Nat.mul_comm _ 256]
    omega
  have hrangeHi : n < 2 ^ (r + 9) := by
    rw [pow_add, show (2 : ℕ) ^ 9 = 512 by decide, hn, Nat.mul_comm _ 512]
    omega
  have hLo : 8688 * 2 ^ (5 * (r + 8) + 4) ≤ 8192 * n ^ 5 := by
    calc
      _ = (8688 * 2 ^ 44) * (2 ^ r) ^ 5 := by
        rw [show 5 * (r + 8) + 4 = 44 + r * 5 by omega, pow_add, pow_mul]
        ring
      _ ≤ (8192 * 451 ^ 5) * (2 ^ r) ^ 5 := Nat.mul_le_mul_right _ (by decide)
      _ = 8192 * (451 * 2 ^ r) ^ 5 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [hn]; omega) 5)
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hR
  let base : ℕ := 451 * 2 ^ 22 + 19
  have hupper : n ≤ base * 2 ^ s := by
    have hpos : 0 < (2 : ℕ) ^ s := by positivity
    rw [hn, hs, pow_add, ← Nat.mul_assoc]
    dsimp [base]
    omega
  have hHi : 8192 * n ^ 5 < 8689 * 2 ^ (5 * (r + 8) + 4) := by
    calc
      _ ≤ 8192 * (base * 2 ^ s) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hupper 5)
      _ = (8192 * base ^ 5) * (2 ^ s) ^ 5 := by ring
      _ < (8689 * 2 ^ 154) * (2 ^ s) ^ 5 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = _ := by
        rw [show 5 * (r + 8) + 4 = 154 + s * 5 by omega, pow_add, pow_mul]
        ring
  refine ⟨ha, h31, h1024, hrangeLo, hrangeHi, hLo, hHi, fun walk => ?_⟩
  have hbit := congrArg (fun x : ℕ => x / 2 ^ 5) (ht15.pow 5)
  change (19 ^ 5 % 2 ^ 15) / 2 ^ 5 = (n ^ 5 % 2 ^ 15) / 2 ^ 5 at hbit
  rw [show (2 : ℕ) ^ 15 = 2 ^ 5 * 1024 by decide,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at hbit
  have hbad : (n ^ 5 / 2 ^ 5) % 1024 = 578 := hbit.symm
  have hno : ¬ ∃ d ∈ ([0, 1, 2, 3, 4] : List ℕ),
      ∃ q ∈ [0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96, 127, 131, 135, 193, 224, 255,
        263, 271, 387, 449, 480, 511, 512, 527, 543, 775, 899, 961, 992, 1023],
        578 = (2 ^ d * q) % 1024 := by decide
  have hwindow := walkBinaryWindow walk 5
  rw [hbad] at hwindow
  exact hno hwindow

/-- The surviving root classes 7 and 14 modulo 31. -/
def H1 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → Odd n → n % 31 ∈ [7, 14] →
    n % 1024 ∈ [1, 19, 83, 193, 207, 211, 255, 359, 415, 417, 449, 487, 511,
      595, 639, 705, 719, 743, 831, 833, 851, 927, 975, 999, 1023] →
    (∃ j p : ℕ, j < 5 ∧ p ∈ [8192, 8200, 8204, 8206, 8207, 8448, 8452, 8454, 8455,
      8576, 8578, 8579, 8640, 8641, 8672, 8688, 8696, 8700, 8702, 8703] ∧
      p * 2 ^ (5 * n.log2 + j) ≤ 8192 * n ^ 5 ∧
      8192 * n ^ 5 < (p + 1) * 2 ^ (5 * n.log2 + j)) →
    (∀ i : ℕ, ∃ d ∈ ([0, 1, 2, 3, 4] : List ℕ),
      ∃ q ∈ [0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96, 127, 131, 135, 193, 224, 255,
        263, 271, 387, 449, 480, 511, 512, 527, 543, 775, 899, 961, 992, 1023],
        (n ^ 5 / 2 ^ i) % 1024 = (2 ^ d * q) % 1024) →
    (∀ r a b : ℕ, 3 ≤ r → Odd a → Odd b → b ^ 5 < 2 ^ r → 5 * a * b ^ 4 < 2 ^ r →
      10 * a ^ 2 * b ^ 3 < 2 ^ r → 10 * a ^ 3 * b ^ 2 < 2 ^ r →
      5 * a ^ 4 * b < 2 ^ r → n ≠ 2 ^ r * a + b) →
    (∀ r a b : ℕ, 3 ≤ r → a % 8 = 1 → Odd b → b ^ 5 < 2 ^ r → n ≠ 2 ^ r * a + b) →
    (∀ r a b : ℕ, 3 ≤ r → Odd a → a % 16 ≠ 13 → Odd b → b ^ 5 < 2 ^ (r - 1) →
      n + b ≠ 2 ^ r * a) →
    (∀ r s a b : ℕ, s < r → Odd a → Odd b → 2 ^ s ≤ b ^ 5 → b ^ 5 < 2 ^ (s + 1) →
      n = 2 ^ r * a + b → 5 ∣ r - s - 1) →
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5)

/-- The other three surviving root classes modulo 31. -/
def H2 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → Odd n → n % 31 ∈ [19, 25, 28] →
    n % 1024 ∈ [1, 19, 83, 193, 207, 211, 255, 359, 415, 417, 449, 487, 511,
      595, 639, 705, 719, 743, 831, 833, 851, 927, 975, 999, 1023] →
    (∃ j p : ℕ, j < 5 ∧ p ∈ [8192, 8200, 8204, 8206, 8207, 8448, 8452, 8454, 8455,
      8576, 8578, 8579, 8640, 8641, 8672, 8688, 8696, 8700, 8702, 8703] ∧
      p * 2 ^ (5 * n.log2 + j) ≤ 8192 * n ^ 5 ∧
      8192 * n ^ 5 < (p + 1) * 2 ^ (5 * n.log2 + j)) →
    (∀ i : ℕ, ∃ d ∈ ([0, 1, 2, 3, 4] : List ℕ),
      ∃ q ∈ [0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96, 127, 131, 135, 193, 224, 255,
        263, 271, 387, 449, 480, 511, 512, 527, 543, 775, 899, 961, 992, 1023],
        (n ^ 5 / 2 ^ i) % 1024 = (2 ^ d * q) % 1024) →
    (∀ r a b : ℕ, 3 ≤ r → Odd a → Odd b → b ^ 5 < 2 ^ r → 5 * a * b ^ 4 < 2 ^ r →
      10 * a ^ 2 * b ^ 3 < 2 ^ r → 10 * a ^ 3 * b ^ 2 < 2 ^ r →
      5 * a ^ 4 * b < 2 ^ r → n ≠ 2 ^ r * a + b) →
    (∀ r a b : ℕ, 3 ≤ r → a % 8 = 1 → Odd b → b ^ 5 < 2 ^ r → n ≠ 2 ^ r * a + b) →
    (∀ r a b : ℕ, 3 ≤ r → Odd a → a % 16 ≠ 13 → Odd b → b ^ 5 < 2 ^ (r - 1) →
      n + b ≠ 2 ^ r * a) →
    (∀ r s a b : ℕ, s < r → Odd a → Odd b → 2 ^ s ≤ b ^ 5 → b ^ 5 < 2 ^ (s + 1) →
      n = 2 ^ r * a + b → 5 ∣ r - s - 1) →
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5)

theorem main : H1 → H2 → OMA.R_oeis_a163511_R1.H3 := by
  intro first second
  unfold OMA.R_oeis_a163511_R1.H3
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn walk
    by_cases ho : Odd n
    · have hnotNear : ∀ r a b : ℕ, 3 ≤ r → a % 8 = 1 → Odd b → b ^ 5 < 2 ^ r →
          n ≠ 2 ^ r * a + b := by
        intro r a b hr ha hbOdd hb he
        exact nearDyadicObstruction r a b hr ha hbOdd hb (he ▸ walk)
      have hnotBelow : ∀ r a b : ℕ, 3 ≤ r → Odd a → a % 16 ≠ 13 → Odd b →
          b ^ 5 < 2 ^ (r - 1) → n + b ≠ 2 ^ r * a := by
        intro r a b hr ha ha16 hbOdd hb he
        exact belowDyadicObstruction n r a b hr ha ha16 hbOdd hb he walk
      have hgap : ∀ r s a b : ℕ, s < r → Odd a → Odd b → 2 ^ s ≤ b ^ 5 →
          b ^ 5 < 2 ^ (s + 1) → n = 2 ^ r * a + b → 5 ∣ r - s - 1 := by
        intro r s a b hsr ha hb hlo hhi he
        exact binomialGap r s a b hsr ha hb hlo hhi (he ▸ walk)
      have hSeparated : ∀ r a b : ℕ, 3 ≤ r → Odd a → Odd b → b ^ 5 < 2 ^ r →
          5 * a * b ^ 4 < 2 ^ r → 10 * a ^ 2 * b ^ 3 < 2 ^ r → 10 * a ^ 3 * b ^ 2 < 2 ^ r →
          5 * a ^ 4 * b < 2 ^ r → n ≠ 2 ^ r * a + b := by
        intro r a b hr ha hb h₀ h₁ h₂ h₃ h₄ he
        exact separatedBinomialObstruction r a b hr ha hb h₀ h₁ h₂ h₃ h₄ (he ▸ walk)
      have hm := rootMod31 n (walkMod31 walk)
      have h1024 := rootMod1024 n ho (walkMod1024 walk)
      have hleading := rootLeadingInterval hn (Nat.log2_self_le (Nat.ne_of_gt hn)) Nat.lt_log2_self walk
      have hlarge : 1048576 ≤ n := by
        by_contra! hsmall
        obtain ⟨i, hi⟩ := boundedRootObstruction n hn hsmall hm h1024 hleading
        exact ((walkAvoidsShortZeroRuns walk).2 i).1 hi
      have hsplit : n % 31 ∈ [7, 14] ∨ n % 31 ∈ [19, 25, 28] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        tauto
      rcases hsplit with hc | hc
      · exact first n hlarge ho hc h1024 hleading (walkBinaryWindow walk) hSeparated hnotNear hnotBelow hgap walk
      · exact second n hlarge ho hc h1024 hleading (walkBinaryWindow walk) hSeparated hnotNear hnotBelow hgap walk
    · have he : n = 2 * (n / 2) := by
        have hpar : n % 2 ≠ 1 := fun he => ho (Nat.odd_iff.mpr he)
        omega
      have hshape : 32 * (n / 2) ^ 5 = n ^ 5 := by
        conv_rhs => rw [he, mul_pow]
        rfl
      have hwalk := stripZeroBlock (m := (n / 2) ^ 5) (hshape.symm ▸ walk)
      exact ih (n / 2) (by omega) (by omega) hwalk

end OMA.R_oeis_a163511_R1_H3_R1
