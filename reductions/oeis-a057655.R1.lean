import OMAStatements.S_oeis_a057655

-- Reduction oeis-a057655.R1 of A057655: The circle problem: number of points (x,y) in square lattice with x^2 + y^2 <= n.
-- Credit: @eskrishnaram-ai

/-!
# Jacobi–Dirichlet hyperbola sawtooth reduction for OEIS A057655

This reduction decomposes `OMA.S_oeis_a057655.main` (`a(n) - π n = O(n^(1/4 + ε))`) into:
* `H1` (known, Jacobi's two-squares divisor-floor formula):
  `a(n) = 1 + 4 ∑_{d=1}^n χ₄(d) ⌊n / d⌋`.
* `H2` (equivalent open analytic core):
  the Dirichlet-hyperbola sawtooth sum over `⌊n^(1/4)⌋ < d ≤ ⌊n^(1/2)⌋` is `O(n^(1/4 + ε))`
  for all `ε > 0`, where `ψ(x) = Int.fract x - 1/2`.

`main` proves from `H1` and `H2` via Dirichlet's hyperbola method, Leibniz's alternating series
for `π / 4` with explicit telescoping tail bounds, floor-to-sawtooth conversion, and small-divisor
`O(n^(1/4))` pruning that `a(n) - π n = O(n^(1/4 + ε))`.
-/

namespace OMA.R_oeis_a057655_R1

open Filter Asymptotics
open scoped Topology

/-- Jacobi's two-squares divisor-floor identity for `a(n)`:
`a(n) = 1 + 4 ∑_{d=1}^n χ₄(d) ⌊n / d⌋`. -/
def H1 : Prop :=
  ∀ n : ℕ, (OMA.S_oeis_a057655.a n : ℤ) =
    1 + 4 * ∑ d ∈ Finset.Icc 1 n,
      (if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0) * ((n / d : ℕ) : ℤ)

/-- Hyperbolic sawtooth cancellation bound on `⌊n^(1/4)⌋ < d ≤ ⌊n^(1/2)⌋`
(mathematically equivalent to `OMA.S_oeis_a057655.main`). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun n : ℕ =>
      ∑ a ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt n)) (Nat.sqrt n),
        (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) *
          (Int.fract ((n : ℝ) / a) - 1 / 2) +
      ∑ b ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt n)) (Nat.sqrt n),
        (Int.fract ((n : ℝ) / (4 * b) + 3 / 4) -
          Int.fract ((n : ℝ) / (4 * b) + 1 / 4))) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε))

lemma chi4Z_sum (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 m, (if a % 4 = 1 then (1 : ℤ) else if a % 4 = 3 then -1 else 0) =
      if m % 4 = 1 ∨ m % 4 = 2 then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    have hm : (m + 1) % 4 = (m % 4 + 1) % 4 := Nat.add_mod m 1 4
    have hlt := Nat.mod_lt m (by omega : 0 < 4)
    interval_cases h : m % 4 <;> simp [hm]

lemma hyperbola_chi4Z (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n,
      (if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0) * ((n / d : ℕ) : ℤ) =
    ∑ a ∈ Finset.Icc 1 (Nat.sqrt n),
      (if a % 4 = 1 then (1 : ℤ) else if a % 4 = 3 then -1 else 0) * ((n / a : ℕ) : ℤ) +
    ∑ b ∈ Finset.Icc 1 (Nat.sqrt n),
      (∑ a ∈ Finset.Icc 1 (n / b),
        (if a % 4 = 1 then (1 : ℤ) else if a % 4 = 3 then -1 else 0)) -
    (Nat.sqrt n : ℤ) * ∑ a ∈ Finset.Icc 1 (Nat.sqrt n),
      (if a % 4 = 1 then (1 : ℤ) else if a % 4 = 3 then -1 else 0) := by
  let f : ℕ → ℤ := fun a => if a % 4 = 1 then 1 else if a % 4 = 3 then -1 else 0
  change ∑ d ∈ Finset.Icc 1 n, f d * ((n / d : ℕ) : ℤ) =
    ∑ a ∈ Finset.Icc 1 (Nat.sqrt n), f a * ((n / a : ℕ) : ℤ) +
    ∑ b ∈ Finset.Icc 1 (Nat.sqrt n), (∑ a ∈ Finset.Icc 1 (n / b), f a) -
    (Nat.sqrt n : ℤ) * ∑ a ∈ Finset.Icc 1 (Nat.sqrt n), f a
  set U := Nat.sqrt n
  have hUn : U ≤ n := Nat.sqrt_le_self n
  have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Ioc U n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 U ∪ Finset.Ioc U n = Finset.Icc 1 n := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have htail :
      ∑ a ∈ Finset.Ioc U n, f a * ((n / a : ℕ) : ℤ) =
      ∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Ioc U n, if a ≤ n / b then f a else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_Ioc] at ha
    have ha0 : 0 < a := by omega
    have hcard : ((n / a : ℕ) : ℤ) = ∑ _b ∈ Finset.Icc 1 (n / a), (1 : ℤ) := by
      simp [Finset.sum_const, Nat.card_Icc]
    rw [hcard, Finset.mul_sum]
    simp only [mul_one]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hb1, hba⟩
      have hab : a * b ≤ n := by
        have := (Nat.le_div_iff_mul_le ha0).mp hba
        linarith [mul_comm a b]
      have hU : b ≤ U := by
        by_contra hlt
        have h1 : U + 1 ≤ a := ha.1
        have h2 : U + 1 ≤ b := by omega
        have hmul : (U + 1) * (U + 1) ≤ a * b := Nat.mul_le_mul h1 h2
        have hsqrt : n < (U + 1) * (U + 1) := Nat.lt_succ_sqrt n
        omega
      have hb0 : 0 < b := by omega
      exact ⟨⟨hb1, hU⟩, (Nat.le_div_iff_mul_le hb0).mpr hab⟩
    · rintro ⟨⟨hb1, _⟩, hab⟩
      have hb0 : 0 < b := by omega
      have hba : b * a ≤ n := by
        have := (Nat.le_div_iff_mul_le hb0).mp hab
        linarith [mul_comm a b]
      exact ⟨hb1, (Nat.le_div_iff_mul_le ha0).mpr hba⟩
  rw [htail]
  have hinner :
      ∑ b ∈ Finset.Icc 1 U, (∑ a ∈ Finset.Ioc U n, if a ≤ n / b then f a else 0) =
      ∑ b ∈ Finset.Icc 1 U, (∑ a ∈ Finset.Icc 1 (n / b), f a - ∑ a ∈ Finset.Icc 1 U, f a) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_Icc] at hb
    have hb0 : 0 < b := by omega
    have hUb : U ≤ n / b := (Nat.le_div_iff_mul_le hb0).mpr (by
      have hU2 : U * U ≤ n := by simpa [sq] using Nat.sqrt_le' n
      calc U * b ≤ U * U := Nat.mul_le_mul_left U hb.2
        _ ≤ n := hU2)
    have hbn : n / b ≤ n := Nat.div_le_self n b
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Ioc U n).filter (fun a => a ≤ n / b) = Finset.Ioc U (n / b) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rw [hfilt]
    have hdisj2 : Disjoint (Finset.Icc 1 U) (Finset.Ioc U (n / b)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
      omega
    have hunion2 : Finset.Icc 1 U ∪ Finset.Ioc U (n / b) = Finset.Icc 1 (n / b) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hsum2 : ∑ a ∈ Finset.Icc 1 U, f a + ∑ a ∈ Finset.Ioc U (n / b), f a =
        ∑ a ∈ Finset.Icc 1 (n / b), f a := by
      rw [← Finset.sum_union hdisj2, hunion2]
    omega
  rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
  have hcardU : (U + 1 - 1 : ℕ) = U := by omega
  simp only [nsmul_eq_mul, hcardU]
  ring

lemma floor_div_add_quarter (n b k : ℕ) (hb : 1 ≤ b) :
    (((n / b + k) / 4 : ℕ) : ℤ) = ⌊(n : ℝ) / (4 * (b : ℝ)) + (k : ℝ) / 4⌋ := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set q : ℕ := n / b
  have hq1 : q * b ≤ n := Nat.div_mul_le_self n b
  have hq2 : n < (q + 1) * b := by
    simpa [mul_comm, q] using Nat.lt_mul_div_succ n (by omega : 0 < b)
  have hq1r : (q : ℝ) ≤ (n : ℝ) / (b : ℝ) := (le_div_iff₀ hb0).mpr (by exact_mod_cast hq1)
  have hq2r : (n : ℝ) / (b : ℝ) < (q : ℝ) + 1 :=
    (div_lt_iff₀ hb0).mpr (by exact_mod_cast hq2)
  set t : ℕ := (q + k) / 4
  set r : ℕ := (q + k) % 4
  have hqk : q + k = 4 * t + r := by omega
  have hr : r ≤ 3 := by omega
  have hqr : (q : ℝ) + (k : ℝ) = 4 * (t : ℝ) + (r : ℝ) := by exact_mod_cast hqk
  have hrr : (r : ℝ) ≤ 3 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have heq : (n : ℝ) / (4 * (b : ℝ)) + (k : ℝ) / 4 = ((n : ℝ) / (b : ℝ) + (k : ℝ)) / 4 := by
    field_simp
  rw [heq]
  symm
  rw [Int.floor_eq_iff]
  simp only [Int.cast_natCast]
  constructor
  · have hlo : 4 * (t : ℝ) ≤ (n : ℝ) / (b : ℝ) + (k : ℝ) := by linarith
    linarith
  · have hhi : (n : ℝ) / (b : ℝ) + (k : ℝ) < 4 * ((t : ℝ) + 1) := by linarith
    linarith

lemma S_sawtooth (n b : ℕ) (hb : 1 ≤ b) :
    (if (n / b) % 4 = 1 ∨ (n / b) % 4 = 2 then (1 : ℝ) else 0) - 1 / 2 =
      Int.fract ((n : ℝ) / (4 * (b : ℝ)) + 1 / 4) -
        Int.fract ((n : ℝ) / (4 * (b : ℝ)) + 3 / 4) := by
  have hint :
      (if (n / b) % 4 = 1 ∨ (n / b) % 4 = 2 then (1 : ℤ) else 0) =
        (((n / b + 3) / 4 : ℕ) : ℤ) - (((n / b + 1) / 4 : ℕ) : ℤ) := by
    omega
  have hreal :
      (if (n / b) % 4 = 1 ∨ (n / b) % 4 = 2 then (1 : ℝ) else 0) =
        ((((n / b + 3) / 4 : ℕ) : ℤ) : ℝ) - ((((n / b + 1) / 4 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hint
  rw [hreal]
  have hf3 : ((((n / b + 3) / 4 : ℕ) : ℤ) : ℝ) =
      (⌊(n : ℝ) / (4 * (b : ℝ)) + 3 / 4⌋ : ℝ) := by
    exact_mod_cast floor_div_add_quarter n b 3 hb
  have hf1 : ((((n / b + 1) / 4 : ℕ) : ℤ) : ℝ) =
      (⌊(n : ℝ) / (4 * (b : ℝ)) + 1 / 4⌋ : ℝ) := by
    exact_mod_cast floor_div_add_quarter n b 1 hb
  rw [hf3, hf1, Int.fract, Int.fract]
  ring

lemma nat_div_eq_sub_fract (n a : ℕ) (ha : 1 ≤ a) :
    ((n / a : ℕ) : ℝ) = (n : ℝ) / (a : ℝ) - Int.fract ((n : ℝ) / (a : ℝ)) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hq1 : (n / a : ℕ) * a ≤ n := Nat.div_mul_le_self n a
  have hq2 : n < (n / a + 1) * a := by
    simpa [mul_comm] using Nat.lt_mul_div_succ n (by omega : 0 < a)
  have hfl : ((n / a : ℕ) : ℤ) = ⌊(n : ℝ) / (a : ℝ)⌋ := by
    symm
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · exact (le_div_iff₀ ha0).mpr (by exact_mod_cast hq1)
    · have h2 : (n : ℝ) < (((n / a : ℕ) : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hq2
      exact (div_lt_iff₀ ha0).mpr h2
  have hflr : (((n / a : ℕ) : ℤ) : ℝ) = (⌊(n : ℝ) / (a : ℝ)⌋ : ℝ) := by exact_mod_cast hfl
  simp only [Int.cast_natCast] at hflr
  rw [Int.fract, ← hflr]
  ring

lemma chi4_sum_eq_leibniz_even (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 (2 * m),
      (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) / a =
    ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 1 + 1)]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 1)]
    rw [Finset.sum_range_succ, ih]
    have h2 : (2 * m + 2) % 4 = 0 ∨ (2 * m + 2) % 4 = 2 := by omega
    have hzero : (if (2 * m + 2) % 4 = 1 then (1 : ℝ)
        else if (2 * m + 2) % 4 = 3 then -1 else 0) = 0 := by
      rcases h2 with h | h <;> simp [h]
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, hzero, zero_div, add_zero]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (2 * (k + k) + 1) % 4 = 1 := by omega
      have hpow : (-1 : ℝ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      simp [h1, hpow]
    · have h3 : (2 * (2 * k + 1) + 1) % 4 = 3 := by omega
      have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul]; norm_num
      simp [h3, hpow]

lemma chi4_sum_eq_leibniz_odd (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 (2 * m + 1),
      (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) / a =
    ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 1), chi4_sum_eq_leibniz_even,
    Finset.sum_range_succ]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (2 * (k + k) + 1) % 4 = 1 := by omega
    have hpow : (-1 : ℝ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    simp [h1, hpow]
  · have h3 : (2 * (2 * k + 1) + 1) % 4 = 3 := by omega
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    simp [h3, hpow]

lemma leibniz_even_diff_bounds {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    1 / (2 * (4 * (K : ℝ) + 1)) - 1 / (2 * (4 * (N : ℝ) + 1)) ≤
      (∑ i ∈ Finset.range (2 * N), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) -
      (∑ i ∈ Finset.range (2 * K), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) ∧
    (∑ i ∈ Finset.range (2 * N), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) -
      (∑ i ∈ Finset.range (2 * K), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) ≤
      1 / (2 * (4 * (K : ℝ) - 1)) - 1 / (2 * (4 * (N : ℝ) - 1)) := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ N hKN ih =>
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have h4m1 : (4 * (N : ℝ) - 1) ≠ 0 := by linarith
    have h4p1 : (4 * (N : ℝ) + 1) ≠ 0 := by linarith
    have h4p3 : (4 * (N : ℝ) + 3) ≠ 0 := by linarith
    have h4p5 : (4 * (N : ℝ) + 5) ≠ 0 := by linarith
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hp1 : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hterm :
        (-1 : ℝ) ^ (2 * N) / (2 * ((2 * N : ℕ) : ℝ) + 1) +
          (-1 : ℝ) ^ (2 * N + 1) / (2 * ((2 * N + 1 : ℕ) : ℝ) + 1) =
        2 / ((4 * (N : ℝ) + 1) * (4 * (N : ℝ) + 3)) := by
      rw [hp1, hp2]; push_cast; field_simp; ring
    have hlo_step :
        1 / (2 * (4 * (N : ℝ) + 1)) - 1 / (2 * (4 * ((N + 1 : ℕ) : ℝ) + 1)) ≤
        2 / ((4 * (N : ℝ) + 1) * (4 * (N : ℝ) + 3)) := by
      push_cast
      have : 1 / (2 * (4 * (N : ℝ) + 1)) - 1 / (2 * (4 * ((N : ℝ) + 1) + 1)) =
          2 / ((4 * (N : ℝ) + 1) * (4 * (N : ℝ) + 5)) := by field_simp; ring
      rw [this]
      gcongr
      linarith
    have hhi_step :
        2 / ((4 * (N : ℝ) + 1) * (4 * (N : ℝ) + 3)) ≤
        1 / (2 * (4 * (N : ℝ) - 1)) - 1 / (2 * (4 * ((N + 1 : ℕ) : ℝ) - 1)) := by
      push_cast
      have h4N3eq : 4 * ((N : ℝ) + 1) - 1 = 4 * (N : ℝ) + 3 := by ring
      rw [h4N3eq]
      have : 1 / (2 * (4 * (N : ℝ) - 1)) - 1 / (2 * (4 * (N : ℝ) + 3)) =
          2 / ((4 * (N : ℝ) - 1) * (4 * (N : ℝ) + 3)) := by field_simp; ring
      rw [this]
      gcongr <;> nlinarith
    constructor <;> linarith [ih.1, ih.2]

lemma leibniz_odd_diff_bounds {K N : ℕ} (hKN : K ≤ N) :
    1 / (2 * (4 * (K : ℝ) + 3)) - 1 / (2 * (4 * (N : ℝ) + 3)) ≤
      (∑ i ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) -
      (∑ i ∈ Finset.range (2 * N + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) ∧
    (∑ i ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) -
      (∑ i ∈ Finset.range (2 * N + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) ≤
      1 / (2 * (4 * (K : ℝ) + 1)) - 1 / (2 * (4 * (N : ℝ) + 1)) := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ N hKN ih =>
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h4p1 : (4 * (N : ℝ) + 1) ≠ 0 := by linarith
    have h4p3 : (4 * (N : ℝ) + 3) ≠ 0 := by linarith
    have h4p5 : (4 * (N : ℝ) + 5) ≠ 0 := by linarith
    have h4p7 : (4 * (N : ℝ) + 7) ≠ 0 := by linarith
    have hstep : ∑ i ∈ Finset.range (2 * (N + 1) + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) =
        ∑ i ∈ Finset.range (2 * N + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) +
        ((-1 : ℝ) ^ (2 * N + 1) / (2 * ((2 * N + 1 : ℕ) : ℝ) + 1) +
          (-1 : ℝ) ^ (2 * N + 2) / (2 * ((2 * N + 2 : ℕ) : ℝ) + 1)) := by
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      ring_nf
    have hp1 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * N + 2) = 1 := by
      rw [show 2 * N + 2 = 2 * (N + 1) by omega, pow_mul]; norm_num
    have hterm :
        -((-1 : ℝ) ^ (2 * N + 1) / (2 * ((2 * N + 1 : ℕ) : ℝ) + 1) +
          (-1 : ℝ) ^ (2 * N + 2) / (2 * ((2 * N + 2 : ℕ) : ℝ) + 1)) =
        2 / ((4 * (N : ℝ) + 3) * (4 * (N : ℝ) + 5)) := by
      rw [hp1, hp2]; push_cast; field_simp; ring
    have hlo_step :
        1 / (2 * (4 * (N : ℝ) + 3)) - 1 / (2 * (4 * ((N + 1 : ℕ) : ℝ) + 3)) ≤
        2 / ((4 * (N : ℝ) + 3) * (4 * (N : ℝ) + 5)) := by
      push_cast
      have h4N7 : 4 * ((N : ℝ) + 1) + 3 = 4 * (N : ℝ) + 7 := by ring
      rw [h4N7]
      have : 1 / (2 * (4 * (N : ℝ) + 3)) - 1 / (2 * (4 * (N : ℝ) + 7)) =
          2 / ((4 * (N : ℝ) + 3) * (4 * (N : ℝ) + 7)) := by field_simp; ring
      rw [this]
      gcongr
      linarith
    have hhi_step :
        2 / ((4 * (N : ℝ) + 3) * (4 * (N : ℝ) + 5)) ≤
        1 / (2 * (4 * (N : ℝ) + 1)) - 1 / (2 * (4 * ((N + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      have h4N5 : 4 * ((N : ℝ) + 1) + 1 = 4 * (N : ℝ) + 5 := by ring
      rw [h4N5]
      have : 1 / (2 * (4 * (N : ℝ) + 1)) - 1 / (2 * (4 * (N : ℝ) + 5)) =
          2 / ((4 * (N : ℝ) + 1) * (4 * (N : ℝ) + 5)) := by field_simp; ring
      rw [this]
      gcongr
      linarith
    rw [hstep]
    constructor <;> linarith [ih.1, ih.2]

lemma tendsto_inv_linear (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => 1 / (a * (N : ℝ) + b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => a * (N : ℝ) + b) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add tendsto_const_nhds
  convert h1.inv_tendsto_atTop using 1
  ext N
  simp [one_div]

lemma leibniz_even_limit_bounds {K : ℕ} (hK : 1 ≤ K) :
    1 / (2 * (4 * (K : ℝ) + 1)) ≤
      Real.pi / 4 - ∑ i ∈ Finset.range (2 * K), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) ∧
    Real.pi / 4 - ∑ i ∈ Finset.range (2 * K), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) ≤
      1 / (2 * (4 * (K : ℝ) - 1)) := by
  set S0 : ℝ := ∑ i ∈ Finset.range (2 * K), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)
  have hmul : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hlim : Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range (2 * N), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) - S0)
      atTop (𝓝 (Real.pi / 4 - S0)) :=
    (Real.tendsto_sum_pi_div_four.comp hmul).sub tendsto_const_nhds
  have hlo : Tendsto (fun N : ℕ => 1 / (2 * (4 * (K : ℝ) + 1)) - 1 / (8 * (N : ℝ) + 2))
      atTop (𝓝 (1 / (2 * (4 * (K : ℝ) + 1)) - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_linear 8 2 (by norm_num))
  have hhi : Tendsto (fun N : ℕ => 1 / (2 * (4 * (K : ℝ) - 1)) - 1 / (8 * (N : ℝ) - 2))
      atTop (𝓝 (1 / (2 * (4 * (K : ℝ) - 1)) - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_linear 8 (-2) (by norm_num))
  have hle1 : (fun N : ℕ => 1 / (2 * (4 * (K : ℝ) + 1)) - 1 / (8 * (N : ℝ) + 2)) ≤ᶠ[atTop]
      (fun N : ℕ => (∑ i ∈ Finset.range (2 * N), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) - S0) := by
    refine eventually_atTop.mpr ⟨K, fun N hKN => ?_⟩
    dsimp only
    have h := (leibniz_even_diff_bounds hK hKN).1
    have heq : 2 * (4 * (N : ℝ) + 1) = 8 * (N : ℝ) + 2 := by ring
    rwa [← heq]
  have hle2 : (fun N : ℕ => (∑ i ∈ Finset.range (2 * N), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) - S0) ≤ᶠ[atTop]
      (fun N : ℕ => 1 / (2 * (4 * (K : ℝ) - 1)) - 1 / (8 * (N : ℝ) - 2)) := by
    refine eventually_atTop.mpr ⟨K, fun N hKN => ?_⟩
    dsimp only
    have h := (leibniz_even_diff_bounds hK hKN).2
    have heq : 2 * (4 * (N : ℝ) - 1) = 8 * (N : ℝ) - 2 := by ring
    rwa [← heq]
  constructor
  · simpa using le_of_tendsto_of_tendsto hlo hlim hle1
  · simpa using le_of_tendsto_of_tendsto hlim hhi hle2

lemma leibniz_odd_limit_bounds (K : ℕ) :
    1 / (2 * (4 * (K : ℝ) + 3)) ≤
      (∑ i ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) - Real.pi / 4 ∧
    (∑ i ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) - Real.pi / 4 ≤
      1 / (2 * (4 * (K : ℝ) + 1)) := by
  set S0 : ℝ := ∑ i ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)
  have hmul : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hlim : Tendsto (fun N : ℕ =>
      S0 - (∑ i ∈ Finset.range (2 * N + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)))
      atTop (𝓝 (S0 - Real.pi / 4)) :=
    tendsto_const_nhds.sub (Real.tendsto_sum_pi_div_four.comp hmul)
  have hlo : Tendsto (fun N : ℕ => 1 / (2 * (4 * (K : ℝ) + 3)) - 1 / (8 * (N : ℝ) + 6))
      atTop (𝓝 (1 / (2 * (4 * (K : ℝ) + 3)) - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_linear 8 6 (by norm_num))
  have hhi : Tendsto (fun N : ℕ => 1 / (2 * (4 * (K : ℝ) + 1)) - 1 / (8 * (N : ℝ) + 2))
      atTop (𝓝 (1 / (2 * (4 * (K : ℝ) + 1)) - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_linear 8 2 (by norm_num))
  have hle1 : (fun N : ℕ => 1 / (2 * (4 * (K : ℝ) + 3)) - 1 / (8 * (N : ℝ) + 6)) ≤ᶠ[atTop]
      (fun N : ℕ => S0 - (∑ i ∈ Finset.range (2 * N + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1))) := by
    refine eventually_atTop.mpr ⟨K, fun N hKN => ?_⟩
    dsimp only
    have h := (leibniz_odd_diff_bounds hKN).1
    have heq : 2 * (4 * (N : ℝ) + 3) = 8 * (N : ℝ) + 6 := by ring
    rwa [← heq]
  have hle2 : (fun N : ℕ => S0 - (∑ i ∈ Finset.range (2 * N + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1))) ≤ᶠ[atTop]
      (fun N : ℕ => 1 / (2 * (4 * (K : ℝ) + 1)) - 1 / (8 * (N : ℝ) + 2)) := by
    refine eventually_atTop.mpr ⟨K, fun N hKN => ?_⟩
    dsimp only
    have h := (leibniz_odd_diff_bounds hKN).2
    have heq : 2 * (4 * (N : ℝ) + 1) = 8 * (N : ℝ) + 2 := by ring
    rwa [← heq]
  constructor
  · simpa using le_of_tendsto_of_tendsto hlo hlim hle1
  · simpa using le_of_tendsto_of_tendsto hlim hhi hle2

lemma tail_abs_le_12 {n U : ℕ} {a b tail : ℝ}
    (hU4 : (4 : ℝ) ≤ (U : ℝ))
    (hU2_lo : (U : ℝ) ^ 2 ≤ (n : ℝ)) (hU2_hi : (n : ℝ) ≤ ((U : ℝ) + 1) ^ 2)
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb1 : b ≤ 1)
    (hlo : 1 / (2 * ((U : ℝ) + a)) ≤ tail) (hhi : tail ≤ 1 / (2 * ((U : ℝ) - b))) :
    |2 * (U : ℝ) - 4 * (n : ℝ) * tail| ≤ 12 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hUm1 : (0 : ℝ) < (U : ℝ) - 1 := by linarith
  have hUmb : (0 : ℝ) < (U : ℝ) - b := by linarith
  have hUp2 : (0 : ℝ) < (U : ℝ) + 2 := by linarith
  have hUpa : (0 : ℝ) < (U : ℝ) + a := by linarith
  have h1 : 4 * (n : ℝ) * tail ≤ 4 * (n : ℝ) * (1 / (2 * ((U : ℝ) - b))) := by gcongr
  have h2 : 4 * (n : ℝ) * (1 / (2 * ((U : ℝ) + a))) ≤ 4 * (n : ℝ) * tail := by gcongr
  have hupper : 4 * (n : ℝ) * (1 / (2 * ((U : ℝ) - b))) - 2 * (U : ℝ) ≤ 12 := by
    have hdiv : 4 * (n : ℝ) * (1 / (2 * ((U : ℝ) - b))) = 2 * (n : ℝ) / ((U : ℝ) - b) := by
      field_simp; ring
    have hsub : 2 * (n : ℝ) / ((U : ℝ) - b) ≤ 2 * (((U : ℝ) + 1) ^ 2) / ((U : ℝ) - 1) := by
      gcongr
    have hbd : 2 * (((U : ℝ) + 1) ^ 2) / ((U : ℝ) - 1) - 2 * (U : ℝ) ≤ 12 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hUm1]
      nlinarith
    linarith
  have hlower : 2 * (U : ℝ) - 4 * (n : ℝ) * (1 / (2 * ((U : ℝ) + a))) ≤ 12 := by
    have hdiv : 4 * (n : ℝ) * (1 / (2 * ((U : ℝ) + a))) = 2 * (n : ℝ) / ((U : ℝ) + a) := by
      field_simp; ring
    have hsub : 2 * ((U : ℝ) ^ 2) / ((U : ℝ) + 2) ≤ 2 * (n : ℝ) / ((U : ℝ) + a) := by
      gcongr
    have hbd : 2 * (U : ℝ) - 2 * ((U : ℝ) ^ 2) / ((U : ℝ) + 2) ≤ 12 := by
      rw [sub_le_iff_le_add]
      have hdiv2 : 2 * (U : ℝ) - 12 ≤ 2 * ((U : ℝ) ^ 2) / ((U : ℝ) + 2) := by
        rw [le_div_iff₀ hUp2]
        nlinarith
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma tail_cancellation_bound {n : ℕ} (hn : 16 ≤ n) :
    |4 * (n : ℝ) * (∑ a ∈ Finset.Icc 1 (Nat.sqrt n),
        (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) / a) -
      Real.pi * (n : ℝ) -
      4 * ((Nat.sqrt n : ℝ)) *
        (if Nat.sqrt n % 4 = 1 ∨ Nat.sqrt n % 4 = 2 then (1 : ℝ) else 0) +
      2 * ((Nat.sqrt n : ℝ))| ≤ 12 := by
  set U := Nat.sqrt n
  have hU4 : 4 ≤ U := by
    by_contra! hlt
    have hU3 : U + 1 ≤ 4 := by omega
    have hsq : n < (U + 1) * (U + 1) := Nat.lt_succ_sqrt n
    have : (U + 1) * (U + 1) ≤ 16 := Nat.mul_le_mul hU3 hU3
    omega
  have hU2_lo : (U : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast Nat.sqrt_le' n
  have hU2_hi : (n : ℝ) ≤ ((U : ℝ) + 1) ^ 2 := by
    have hlt : n < (U + 1) * (U + 1) := Nat.lt_succ_sqrt n
    calc (n : ℝ) ≤ (((U + 1) * (U + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
      _ = ((U : ℝ) + 1) ^ 2 := by push_cast; ring
  have hU4r : (4 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU4
  set m := U / 4
  have hm1 : 1 ≤ m := by omega
  have hmod := Nat.mod_lt U (by omega : 0 < 4)
  interval_cases hr : U % 4
  · have hUeq : U = 2 * (2 * m) := by omega
    have hSU0 : (if (0 : ℕ) = 1 ∨ (0 : ℕ) = 2 then (1 : ℝ) else 0) = 0 := by norm_num
    rw [hSU0, mul_zero, sub_zero]
    nth_rw 1 [hUeq]
    rw [chi4_sum_eq_leibniz_even]
    have hb := leibniz_even_limit_bounds (K := m) hm1
    have hK1 : 2 * (4 * (m : ℝ) + 1) = 2 * ((U : ℝ) + 1) := by
      have : (U : ℝ) = 4 * (m : ℝ) := by exact_mod_cast (by omega : U = 4 * m)
      linarith
    have hK2 : 2 * (4 * (m : ℝ) - 1) = 2 * ((U : ℝ) - 1) := by
      have : (U : ℝ) = 4 * (m : ℝ) := by exact_mod_cast (by omega : U = 4 * m)
      linarith
    rw [hK1, hK2] at hb
    set tail := Real.pi / 4 - ∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)
    have hval : 4 * (n : ℝ) * (∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) -
        Real.pi * (n : ℝ) + 2 * (U : ℝ) = 2 * (U : ℝ) - 4 * (n : ℝ) * tail := by
      dsimp [tail]; ring
    rw [hval]
    exact tail_abs_le_12 hU4r hU2_lo hU2_hi (by norm_num) (by norm_num) (by norm_num)
      hb.1 hb.2
  · have hUeq : U = 2 * (2 * m) + 1 := by omega
    have hSU1 : (if (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 then (1 : ℝ) else 0) = 1 := by norm_num
    rw [hSU1, mul_one]
    nth_rw 1 [hUeq]
    rw [chi4_sum_eq_leibniz_odd]
    have hb := leibniz_odd_limit_bounds m
    have hK1 : 2 * (4 * (m : ℝ) + 3) = 2 * ((U : ℝ) + 2) := by
      have : (U : ℝ) = 4 * (m : ℝ) + 1 := by exact_mod_cast (by omega : U = 4 * m + 1)
      linarith
    have hK2 : 2 * (4 * (m : ℝ) + 1) = 2 * ((U : ℝ) - 0) := by
      have : (U : ℝ) = 4 * (m : ℝ) + 1 := by exact_mod_cast (by omega : U = 4 * m + 1)
      linarith
    rw [hK1, hK2] at hb
    set tail := (∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) - Real.pi / 4
    have hval : 4 * (n : ℝ) * (∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) -
        Real.pi * (n : ℝ) - 4 * (U : ℝ) + 2 * (U : ℝ) = -(2 * (U : ℝ) - 4 * (n : ℝ) * tail) := by
      dsimp [tail]; ring
    rw [hval, abs_neg]
    exact tail_abs_le_12 hU4r hU2_lo hU2_hi (by norm_num) (by norm_num) (by norm_num)
      hb.1 hb.2
  · have hUeq : U = 2 * (2 * m + 1) := by omega
    have hSU1 : (if (2 : ℕ) = 1 ∨ (2 : ℕ) = 2 then (1 : ℝ) else 0) = 1 := by norm_num
    rw [hSU1, mul_one]
    nth_rw 1 [hUeq]
    rw [chi4_sum_eq_leibniz_even]
    have hb := leibniz_odd_limit_bounds m
    have hK1 : 2 * (4 * (m : ℝ) + 3) = 2 * ((U : ℝ) + 1) := by
      have : (U : ℝ) = 4 * (m : ℝ) + 2 := by exact_mod_cast (by omega : U = 4 * m + 2)
      linarith
    have hK2 : 2 * (4 * (m : ℝ) + 1) = 2 * ((U : ℝ) - 1) := by
      have : (U : ℝ) = 4 * (m : ℝ) + 2 := by exact_mod_cast (by omega : U = 4 * m + 2)
      linarith
    rw [hK1, hK2] at hb
    set tail := (∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) - Real.pi / 4
    have hval : 4 * (n : ℝ) * (∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) -
        Real.pi * (n : ℝ) - 4 * (U : ℝ) + 2 * (U : ℝ) = -(2 * (U : ℝ) - 4 * (n : ℝ) * tail) := by
      dsimp [tail]; ring
    rw [hval, abs_neg]
    exact tail_abs_le_12 hU4r hU2_lo hU2_hi (by norm_num) (by norm_num) (by norm_num)
      hb.1 hb.2
  · have hUeq : U = 2 * (2 * m + 1) + 1 := by omega
    have hSU0 : (if (3 : ℕ) = 1 ∨ (3 : ℕ) = 2 then (1 : ℝ) else 0) = 0 := by norm_num
    rw [hSU0, mul_zero, sub_zero]
    nth_rw 1 [hUeq]
    rw [chi4_sum_eq_leibniz_odd]
    have h2m : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
    rw [h2m]
    have hb := leibniz_even_limit_bounds (K := m + 1) (by omega)
    have hK1 : 2 * (4 * ((m + 1 : ℕ) : ℝ) + 1) = 2 * ((U : ℝ) + 2) := by
      have : (U : ℝ) = 4 * (m : ℝ) + 3 := by exact_mod_cast (by omega : U = 4 * m + 3)
      push_cast; linarith
    have hK2 : 2 * (4 * ((m + 1 : ℕ) : ℝ) - 1) = 2 * ((U : ℝ) - 0) := by
      have : (U : ℝ) = 4 * (m : ℝ) + 3 := by exact_mod_cast (by omega : U = 4 * m + 3)
      push_cast; linarith
    rw [hK1, hK2] at hb
    set tail := Real.pi / 4 - ∑ i ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)
    have hval : 4 * (n : ℝ) * (∑ i ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) -
        Real.pi * (n : ℝ) + 2 * (U : ℝ) = 2 * (U : ℝ) - 4 * (n : ℝ) * tail := by
      dsimp [tail]; ring
    rw [hval]
    exact tail_abs_le_12 hU4r hU2_lo hU2_hi (by norm_num) (by norm_num) (by norm_num)
      hb.1 hb.2

lemma nat_sqrt_sqrt_le_rpow (n : ℕ) :
    ((Nat.sqrt (Nat.sqrt n) : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
  set V := Nat.sqrt (Nat.sqrt n)
  set U := Nat.sqrt n
  have hV2 : V * V ≤ U := by simpa [sq] using Nat.sqrt_le' U
  have hU2 : U * U ≤ n := by simpa [sq] using Nat.sqrt_le' n
  have hV4 : V ^ 4 ≤ n := by
    calc V ^ 4 = (V * V) * (V * V) := by ring
      _ ≤ U * U := Nat.mul_le_mul hV2 hV2
      _ ≤ n := hU2
  have hV4r : (V : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hV4
  have hV0 : (0 : ℝ) ≤ (V : ℝ) := Nat.cast_nonneg V
  have hpow : (V : ℝ) = ((V : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast (V : ℝ) 4, ← Real.rpow_mul hV0]
    norm_num
  rw [hpow]
  exact Real.rpow_le_rpow (by positivity) hV4r (by norm_num)

lemma pointwise_reduction_bound (h1 : H1) {n : ℕ} (hn : 16 ≤ n) :
    |(OMA.S_oeis_a057655.a n : ℝ) - Real.pi * (n : ℝ)| ≤
      4 * |∑ a ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt n)) (Nat.sqrt n),
          (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) *
            (Int.fract ((n : ℝ) / a) - 1 / 2) +
        ∑ b ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt n)) (Nat.sqrt n),
          (Int.fract ((n : ℝ) / (4 * b) + 3 / 4) -
            Int.fract ((n : ℝ) / (4 * b) + 1 / 4))| +
      6 * (n : ℝ) ^ ((1 : ℝ) / 4) + 15 := by
  set U := Nat.sqrt n
  set V := Nat.sqrt (Nat.sqrt n)
  have hVU : V ≤ U := Nat.sqrt_le_self U
  have ha_eq : (OMA.S_oeis_a057655.a n : ℝ) =
      1 + 4 * ((∑ d ∈ Finset.Icc 1 n,
        (if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0) * ((n / d : ℕ) : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h1 n
  rw [ha_eq, hyperbola_chi4Z n]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
    Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero]
  have hchi_a :
      ∑ a ∈ Finset.Icc 1 U,
        (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) * ((n / a : ℕ) : ℝ) =
      (n : ℝ) * (∑ a ∈ Finset.Icc 1 U,
          (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) / a) -
        (1 / 2 : ℝ) * (if U % 4 = 1 ∨ U % 4 = 2 then (1 : ℝ) else 0) -
        ∑ a ∈ Finset.Icc 1 U,
          (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) *
            (Int.fract ((n : ℝ) / a) - 1 / 2) := by
    have hsum1 :
        ∑ a ∈ Finset.Icc 1 U,
          (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) * ((n / a : ℕ) : ℝ) =
        ∑ a ∈ Finset.Icc 1 U,
          ((n : ℝ) * ((if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) / a) -
            (1 / 2 : ℝ) * (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) -
            (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) *
              (Int.fract ((n : ℝ) / a) - 1 / 2)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_Icc] at ha
      rw [nat_div_eq_sub_fract n a ha.1]
      ring
    rw [hsum1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hSU : ∑ a ∈ Finset.Icc 1 U,
        (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) =
        if U % 4 = 1 ∨ U % 4 = 2 then (1 : ℝ) else 0 := by
      exact_mod_cast chi4Z_sum U
    rw [hSU]
  have hchi_b :
      ∑ b ∈ Finset.Icc 1 U,
        (∑ a ∈ Finset.Icc 1 (n / b),
          (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0)) =
      (U : ℝ) / 2 -
        ∑ b ∈ Finset.Icc 1 U,
          (Int.fract ((n : ℝ) / (4 * b) + 3 / 4) -
            Int.fract ((n : ℝ) / (4 * b) + 1 / 4)) := by
    have hsum2 :
        ∑ b ∈ Finset.Icc 1 U,
          (∑ a ∈ Finset.Icc 1 (n / b),
            (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0)) =
        ∑ b ∈ Finset.Icc 1 U,
          ((1 / 2 : ℝ) -
            (Int.fract ((n : ℝ) / (4 * b) + 3 / 4) -
              Int.fract ((n : ℝ) / (4 * b) + 1 / 4))) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_Icc] at hb
      have hSb : ∑ a ∈ Finset.Icc 1 (n / b),
          (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) =
          if (n / b) % 4 = 1 ∨ (n / b) % 4 = 2 then (1 : ℝ) else 0 := by
        exact_mod_cast chi4Z_sum (n / b)
      rw [hSb]
      linarith [S_sawtooth n b hb.1]
    rw [hsum2, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    have hcardU : (U + 1 - 1 : ℕ) = U := by omega
    simp only [nsmul_eq_mul, hcardU]
    ring
  have hSU : ∑ a ∈ Finset.Icc 1 U,
      (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) =
      if U % 4 = 1 ∨ U % 4 = 2 then (1 : ℝ) else 0 := by
    exact_mod_cast chi4Z_sum U
  change |1 +
      4 *
        (∑ a ∈ Finset.Icc 1 U,
            (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) * ((n / a : ℕ) : ℝ) +
          ∑ b ∈ Finset.Icc 1 U,
            ∑ a ∈ Finset.Icc 1 (n / b),
              (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) -
          (U : ℝ) *
            ∑ a ∈ Finset.Icc 1 U,
              (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0)) -
      Real.pi * (n : ℝ)| ≤ _
  rw [hchi_a, hchi_b, hSU]
  set S_U : ℝ := if U % 4 = 1 ∨ U % 4 = 2 then (1 : ℝ) else 0
  set tailTerm : ℝ :=
    4 * (n : ℝ) * (∑ a ∈ Finset.Icc 1 U,
        (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) / a) -
      Real.pi * (n : ℝ) - 4 * (U : ℝ) * S_U + 2 * (U : ℝ)
  set sawA : ℝ := ∑ a ∈ Finset.Icc 1 U,
    (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) *
      (Int.fract ((n : ℝ) / a) - 1 / 2)
  set sawB : ℝ := ∑ b ∈ Finset.Icc 1 U,
    (Int.fract ((n : ℝ) / (4 * b) + 3 / 4) -
      Int.fract ((n : ℝ) / (4 * b) + 1 / 4))
  have hid :
      1 + 4 * ((n : ℝ) * (∑ a ∈ Finset.Icc 1 U,
          (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) / a) -
          (1 / 2 : ℝ) * S_U - sawA + ((U : ℝ) / 2 - sawB) - (U : ℝ) * S_U) -
        Real.pi * (n : ℝ) =
      1 + tailTerm - 2 * S_U - 4 * (sawA + sawB) := by
    dsimp [tailTerm]
    ring
  rw [hid]
  have htail_bd : |tailTerm| ≤ 12 := tail_cancellation_bound hn
  have hSU_bd : |S_U| ≤ 1 := by
    dsimp [S_U]
    split_ifs <;> norm_num
  have hdisj : Disjoint (Finset.Icc 1 V) (Finset.Ioc V U) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 V ∪ Finset.Ioc V U = Finset.Icc 1 U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  set sawA_lo := ∑ a ∈ Finset.Icc 1 V,
    (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) *
      (Int.fract ((n : ℝ) / a) - 1 / 2)
  set sawA_hi := ∑ a ∈ Finset.Ioc V U,
    (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) *
      (Int.fract ((n : ℝ) / a) - 1 / 2)
  set sawB_lo := ∑ b ∈ Finset.Icc 1 V,
    (Int.fract ((n : ℝ) / (4 * b) + 3 / 4) -
      Int.fract ((n : ℝ) / (4 * b) + 1 / 4))
  set sawB_hi := ∑ b ∈ Finset.Ioc V U,
    (Int.fract ((n : ℝ) / (4 * b) + 3 / 4) -
      Int.fract ((n : ℝ) / (4 * b) + 1 / 4))
  have hsawA : sawA = sawA_lo + sawA_hi := by
    dsimp [sawA, sawA_lo, sawA_hi]
    rw [← hunion, Finset.sum_union hdisj]
  have hsawB : sawB = sawB_lo + sawB_hi := by
    dsimp [sawB, sawB_lo, sawB_hi]
    rw [← hunion, Finset.sum_union hdisj]
  have hAlo_bd : |sawA_lo| ≤ (V : ℝ) / 2 := by
    calc |sawA_lo| ≤ ∑ a ∈ Finset.Icc 1 V,
          |(if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0) *
            (Int.fract ((n : ℝ) / a) - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 V, (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        have h1 : |if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0| ≤ 1 := by
          split_ifs <;> norm_num
        have h2 : |Int.fract ((n : ℝ) / a) - 1 / 2| ≤ 1 / 2 := by
          have hf0 := Int.fract_nonneg ((n : ℝ) / a)
          have hf1 := Int.fract_lt_one ((n : ℝ) / a)
          rw [abs_le]; constructor <;> linarith
        nlinarith [abs_nonneg (if a % 4 = 1 then (1 : ℝ) else if a % 4 = 3 then -1 else 0),
          abs_nonneg (Int.fract ((n : ℝ) / a) - 1 / 2)]
      _ = (V : ℝ) / 2 := by
        simp [Finset.sum_const, Nat.card_Icc]
        ring
  have hBlo_bd : |sawB_lo| ≤ (V : ℝ) := by
    calc |sawB_lo| ≤ ∑ b ∈ Finset.Icc 1 V,
          |Int.fract ((n : ℝ) / (4 * b) + 3 / 4) -
            Int.fract ((n : ℝ) / (4 * b) + 1 / 4)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Finset.Icc 1 V, (1 : ℝ) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have ha0 := Int.fract_nonneg ((n : ℝ) / (4 * (b : ℝ)) + 3 / 4)
        have ha1 := Int.fract_lt_one ((n : ℝ) / (4 * (b : ℝ)) + 3 / 4)
        have hb0 := Int.fract_nonneg ((n : ℝ) / (4 * (b : ℝ)) + 1 / 4)
        have hb1 := Int.fract_lt_one ((n : ℝ) / (4 * (b : ℝ)) + 1 / 4)
        rw [abs_le]; constructor <;> linarith
      _ = (V : ℝ) := by
        simp [Finset.sum_const, Nat.card_Icc]
  have hV_bd : (V : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := nat_sqrt_sqrt_le_rpow n
  rw [hsawA, hsawB]
  have htri : |1 + tailTerm - 2 * S_U - 4 * (sawA_lo + sawA_hi + (sawB_lo + sawB_hi))| ≤
      1 + |tailTerm| + 2 * |S_U| + 4 * |sawA_lo| + 4 * |sawB_lo| + 4 * |sawA_hi + sawB_hi| := by
    have hsplit : 1 + tailTerm - 2 * S_U - 4 * (sawA_lo + sawA_hi + (sawB_lo + sawB_hi)) =
        (1 + tailTerm - 2 * S_U - 4 * sawA_lo - 4 * sawB_lo) - 4 * (sawA_hi + sawB_hi) := by
      ring
    rw [hsplit]
    have e1 := abs_sub (1 + tailTerm - 2 * S_U - 4 * sawA_lo - 4 * sawB_lo) (4 * (sawA_hi + sawB_hi))
    have e2 := abs_sub (1 + tailTerm - 2 * S_U - 4 * sawA_lo) (4 * sawB_lo)
    have e3 := abs_sub (1 + tailTerm - 2 * S_U) (4 * sawA_lo)
    have e4 := abs_sub (1 + tailTerm) (2 * S_U)
    have e5 := abs_add_le (1 : ℝ) tailTerm
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at e1 e2 e3
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at e4
    norm_num at e5
    linarith
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a057655.main := by
  intro h1 h2 ε hε
  obtain ⟨C, hC⟩ := (h2 ε hε).bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  refine IsBigO.of_bound (4 * max C 0 + 21) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 16, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hrpow_pos : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4 + ε) := by positivity
  have hrpow_one : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
    Real.one_le_rpow h1n (by linarith)
  have hrpow_quarter : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
  have hC_bd := hN₀ n hn0
  simp only [Real.norm_eq_abs, abs_of_nonneg hrpow_pos] at hC_bd ⊢
  have hC_max : C * (n : ℝ) ^ ((1 : ℝ) / 4 + ε) ≤ max C 0 * (n : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) hrpow_pos
  have hpt := pointwise_reduction_bound h1 hn16
  linarith

end OMA.R_oeis_a057655_R1
