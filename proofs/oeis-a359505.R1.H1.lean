import OMAReductions.R_oeis_a359505_R1

-- Step oeis-a359505.R1.H1: hypothesis H1 of reduction oeis-a359505.R1
-- Credit: @absane

/-!
Kernel-checked finite verification for `5 ≤ n ≤ 65536`, `n ≠ 11`. For each `n` a Bool checker
either finds a proper divisor `2 ≤ d < n` (so `n` is not prime), or finds `a` in a short list
of small numbers and `b = a ^ (n - 2) % n` with `a * b % n = 1`, `2 ≤ a < n`, `b < n`,
`gcd a b = 1` and `a`, `b` squarefree (trial division by `4`, `9` and `x * x` for
`x ≡ ±1 (mod 6)`). Then `w = a * b` works: `1 < w ≤ n * n`, `n ∣ w - 1`, `w` is squarefree,
and every prime factor divides `a` or `b`, hence is below `n`.
(The hypothesis `¬ Squarefree (p + 1)` is not needed.)
-/

namespace OMA.A359505H1

theorem prime_mod {x : ℕ} (hx : x.Prime) (h5 : 5 ≤ x) : x % 2 = 1 ∧ x % 3 ≠ 0 := by
  constructor
  · by_contra h
    have := hx.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  · intro h
    have := hx.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega

/-- No `x * x` with `x ∈ {d, d + 2, d + 6, d + 8, …}` divides `b` (fuelled). -/
def sqLoop (b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if b < d * d then true else
      (b % (d * d) != 0) && (b % ((d + 2) * (d + 2)) != 0) && sqLoop b f (d + 6)

/-- Squarefreeness test for `0 < b < 2 ^ 16`. -/
def sqfB (b : ℕ) : Bool := Nat.blt 0 b && (b % 4 != 0) && (b % 9 != 0) && sqLoop b 100 5

theorem sqLoop_spec (b : ℕ) (hb : 0 < b) : ∀ f d, d % 6 = 5 → sqLoop b f d = true →
    ∀ x, x.Prime → d ≤ x → ¬ x * x ∣ b
  | 0, d, _, h => by simp [sqLoop] at h
  | f + 1, d, hd, h => by
    intro x hx hdx hdvd
    simp only [sqLoop] at h
    split_ifs at h with hlt
    · have := Nat.le_of_dvd hb hdvd
      have : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨hx2, hx3⟩ := prime_mod hx (by omega)
      rcases Nat.eq_or_lt_of_le hdx with rfl | hlt'
      · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · by_cases he : x = d + 2
        · subst he; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact sqLoop_spec b hb f (d + 6) (by omega) h3 x hx (by omega) hdvd

theorem sqfB_spec {b : ℕ} (h : sqfB b = true) : Squarefree b := by
  simp only [sqfB, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hb, h4⟩, h9⟩, hl⟩ := h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  by_cases hx5 : 5 ≤ x
  · exact sqLoop_spec b hb 100 5 rfl hl x hx hx5 hdvd
  · have h2 := hx.two_le
    interval_cases x
    · exact h4 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact h9 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact absurd hx (by decide)

/-- `a ^ e % n` by binary exponentiation (fuelled; used only to propose `b`). -/
def pm (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | f + 1, e => if e = 0 then 1 % n else
      (pm n a f (e / 2) * pm n a f (e / 2) * (if e % 2 = 1 then a else 1)) % n

/-- `d` is a proper divisor of `n`. -/
def isDiv (n d : ℕ) : Bool := Nat.ble 2 d && Nat.blt d n && (n % d == 0)

theorem isDiv_spec {n d : ℕ} (h : isDiv n d = true) : ¬ n.Prime := by
  simp only [isDiv, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2) with h1 | h1 <;> omega

/-- Some proper divisor among `2, 3` and `d, d + 2, d + 6, …` while `d * d ≤ n` (fuelled). -/
def divLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then false else isDiv n d || isDiv n (d + 2) || divLoop n f (d + 6)

theorem divLoop_spec (n : ℕ) : ∀ f d, divLoop n f d = true → ¬ n.Prime
  | 0, d, h => by simp [divLoop] at h
  | f + 1, d, h => by
    simp only [divLoop] at h
    split_ifs at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact isDiv_spec h
    · exact isDiv_spec h
    · exact divLoop_spec n f (d + 6) h

/-- Validity of the pair `(a, b)` for `n`. -/
def pairOk (n a b : ℕ) : Bool :=
  Nat.ble 2 a && Nat.blt a n && Nat.blt b n && (Nat.gcd a b == 1) && (a * b % n == 1) &&
    sqfB a && sqfB b

def wit (n : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => pairOk n a (pm n a 20 (n - 2)) || wit n as

def A : List ℕ :=
  [2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33, 34, 35, 37, 38, 39]

def good (n : ℕ) : Bool :=
  n == 11 || isDiv n 2 || isDiv n 3 || divLoop n 50 5 || wit n A

def allGood : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => good n && allGood k (n + 1)

theorem allGood_spec : ∀ k n, allGood k n = true → ∀ m, n ≤ m → m < n + k → good m = true
  | 0, n, _, m, h1, h2 => by omega
  | k + 1, n, h, m, h1, h2 => by
    simp only [allGood, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact allGood_spec k (n + 1) h.2 m h1 (by omega)

theorem c0 : allGood 4096 5 = true := by decide +kernel
theorem c1 : allGood 4096 4101 = true := by decide +kernel
theorem c2 : allGood 4096 8197 = true := by decide +kernel
theorem c3 : allGood 4096 12293 = true := by decide +kernel
theorem c4 : allGood 4096 16389 = true := by decide +kernel
theorem c5 : allGood 4096 20485 = true := by decide +kernel
theorem c6 : allGood 4096 24581 = true := by decide +kernel
theorem c7 : allGood 4096 28677 = true := by decide +kernel
theorem c8 : allGood 4096 32773 = true := by decide +kernel
theorem c9 : allGood 4096 36869 = true := by decide +kernel
theorem c10 : allGood 4096 40965 = true := by decide +kernel
theorem c11 : allGood 4096 45061 = true := by decide +kernel
theorem c12 : allGood 4096 49157 = true := by decide +kernel
theorem c13 : allGood 4096 53253 = true := by decide +kernel
theorem c14 : allGood 4096 57349 = true := by decide +kernel
theorem c15 : allGood 4096 61445 = true := by decide +kernel

theorem good_all (n : ℕ) (h5 : 5 ≤ n) (h : n ≤ 65536) : good n = true := by
  have key : ∀ i, i < 16 → 5 + 4096 * i ≤ n → n < 5 + 4096 * (i + 1) → good n = true := by
    intro i hi hlo hhi
    interval_cases i
    · exact allGood_spec _ _ c0 n hlo (by omega)
    · exact allGood_spec _ _ c1 n hlo (by omega)
    · exact allGood_spec _ _ c2 n hlo (by omega)
    · exact allGood_spec _ _ c3 n hlo (by omega)
    · exact allGood_spec _ _ c4 n hlo (by omega)
    · exact allGood_spec _ _ c5 n hlo (by omega)
    · exact allGood_spec _ _ c6 n hlo (by omega)
    · exact allGood_spec _ _ c7 n hlo (by omega)
    · exact allGood_spec _ _ c8 n hlo (by omega)
    · exact allGood_spec _ _ c9 n hlo (by omega)
    · exact allGood_spec _ _ c10 n hlo (by omega)
    · exact allGood_spec _ _ c11 n hlo (by omega)
    · exact allGood_spec _ _ c12 n hlo (by omega)
    · exact allGood_spec _ _ c13 n hlo (by omega)
    · exact allGood_spec _ _ c14 n hlo (by omega)
    · exact allGood_spec _ _ c15 n hlo (by omega)
  exact key ((n - 5) / 4096) (by omega) (by omega) (by omega)

theorem of_pair (n a b : ℕ) (h5 : 5 ≤ n) (h : pairOk n a b = true) :
    ∃ w : ℕ, 1 < w ∧ w ≤ n * n ∧ n ∣ w - 1 ∧ Squarefree w ∧ ∀ q ∈ w.primeFactors, q < n := by
  simp only [pairOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha2, han⟩, hbn⟩, hg⟩, hm⟩, hsa⟩, hsb⟩ := h
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · rw [Nat.mul_zero, Nat.zero_mod] at hm; omega
    · exact h
  refine ⟨a * b, ?_, Nat.mul_le_mul han.le hbn.le, ?_, ?_, ?_⟩
  · have : 2 * 1 ≤ a * b := Nat.mul_le_mul ha2 hb0
    omega
  · have := Nat.mod_add_div (a * b) n
    rw [hm] at this
    exact ⟨(a * b) / n, by omega⟩
  · exact Nat.squarefree_mul_iff.mpr ⟨hg, sqfB_spec hsa, sqfB_spec hsb⟩
  · intro q hq
    obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
    rcases (Nat.Prime.dvd_mul hqp).mp hqd with h | h
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) han
    · exact lt_of_le_of_lt (Nat.le_of_dvd hb0 h) hbn

theorem of_wit (n : ℕ) (h5 : 5 ≤ n) : ∀ l, wit n l = true →
    ∃ w : ℕ, 1 < w ∧ w ≤ n * n ∧ n ∣ w - 1 ∧ Squarefree w ∧ ∀ q ∈ w.primeFactors, q < n
  | [], h => by simp [wit] at h
  | a :: as, h => by
    simp only [wit, Bool.or_eq_true] at h
    rcases h with h | h
    · exact of_pair n a _ h5 h
    · exact of_wit n h5 as h

end OMA.A359505H1

open OMA.A359505H1 in
theorem OMA.solution : OMA.R_oeis_a359505_R1.H1 := by
  intro p hp h5 h65 h11 _
  have hg := good_all p h5 h65
  simp only [good, Bool.or_eq_true, beq_iff_eq] at hg
  rcases hg with (((h | h) | h) | h) | h
  · exact absurd h h11
  · exact absurd hp (isDiv_spec h)
  · exact absurd hp (isDiv_spec h)
  · exact absurd hp (divLoop_spec p 50 5 h)
  · exact of_wit p h5 A h
