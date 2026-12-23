import OMAReductions.R_oeis_a276069_R1

-- Step oeis-a276069.R1.H1: hypothesis H1 of reduction oeis-a276069.R1
-- Credit: @ajghergich
-- H1 := ∀ n : ℕ, n ≤ 958 → (n ∈ ZeroIndices ↔ n ∈
--         ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ))
-- Kernel-checked Boolean certificates. Off the list, a search finds a pair of A274987 primes
-- summing to 2n. On the list, every split 2n = p + q has a member with a small divisor, either
-- of p itself or of its reflection 2 * 3^k - p, where 3^k ≤ 2p - 1 < 3^(k+1).
-- The trial-division checker `pl`/`pr` is adapted from proofs/OeisA229969.conjecture_3b.R1.H2.R1.H1.lean.

namespace OMA.A276069H1

open OMA.S_oeis_a276069

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_sound (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with rfl | ⟨⟨h1, h2⟩, h3⟩
  · exact Nat.prime_two
  · by_contra hp
    have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
    have hd := Nat.minFac_dvd x
    have hodd : x.minFac % 2 = 1 := by
      rcases h4.eq_two_or_odd with h5 | h5
      · rw [h5] at hd; omega
      · exact h5
    rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
    · omega
    · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)

/-- `hd f x d`: some `m ≥ d` with `m * m ≤ x` divides `x` (searched upward, `f` steps). -/
def hd : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, d => Nat.ble (d * d) x && (Nat.beq (x % d) 0 || hd f x (d + 1))

theorem hd_sound : ∀ f x d, 2 ≤ d → hd f x d = true → ¬ x.Prime := by
  intro f
  induction f with
  | zero => intro x d _ h; simp [hd] at h
  | succ f ih =>
    intro x d hd2 h hp
    simp only [hd, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq] at h
    obtain ⟨hle, h | h⟩ := h
    · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h1 | h1
      · omega
      · subst h1
        have := Nat.mul_le_mul_left d hd2
        omega
    · exact ih x (d + 1) (by omega) h hp

/-- `k` is the exponent of the largest power of three at most `2 p - 1`. -/
def rb (p k : ℕ) : Bool := Nat.ble (3 ^ k) (2 * p - 1) && Nat.blt (2 * p - 1) (3 ^ (k + 1))

theorem rb_log {p k : ℕ} (h : rb p k = true) : Nat.log 3 (2 * p - 1) = k := by
  simp only [rb, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  exact Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2

/-- A certificate that `p` is in A274987. -/
def isA (p : ℕ) : Bool :=
  pr p && (List.range 10).any fun k => rb p k && pr (2 * 3 ^ k - p)

theorem isA_sound (p : ℕ) (h : isA p = true) : inA274987 p := by
  simp only [isA, Bool.and_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨hp, k, _, hk, hr⟩ := h
  exact ⟨pr_sound p hp, by rw [rb_log hk]; exact pr_sound _ hr⟩

/-- A certificate that `p` is not in A274987. -/
def notA (p : ℕ) : Bool :=
  Nat.blt p 2 || hd p p 2 ||
    (List.range 10).any fun k =>
      rb p k && (Nat.blt (2 * 3 ^ k - p) 2 || hd (2 * 3 ^ k - p) (2 * 3 ^ k - p) 2)

theorem notA_sound (p : ℕ) (h : notA p = true) : ¬ inA274987 p := by
  rintro ⟨hp, hr⟩
  simp only [notA, Bool.or_eq_true, Nat.blt_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨k, _, hk, h⟩
  · exact absurd hp.two_le (by omega)
  · exact hd_sound _ _ _ le_rfl h hp
  · rw [rb_log hk] at hr
    rcases h with h | h
    · exact absurd hr.two_le (by omega)
    · exact hd_sound _ _ _ le_rfl h hr

def good (n : ℕ) : Bool :=
  (List.range (2 * n + 1)).any fun p => isA p && isA (2 * n - p)

def bad (n : ℕ) : Bool :=
  (List.range (2 * n + 1)).all fun p => notA p || notA (2 * n - p)

theorem good_sound (n : ℕ) (h : good n = true) : HasDecomposition n := by
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨p, hp, h1, h2⟩ := h
  exact ⟨p, 2 * n - p, isA_sound p h1, isA_sound _ h2, by omega⟩

theorem bad_sound (n : ℕ) (h : bad n = true) : ¬ HasDecomposition n := by
  rintro ⟨p, q, hp, hq, hpq⟩
  simp only [bad, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  have hq' : q = 2 * n - p := by omega
  rcases h p (by omega) with h | h
  · exact notA_sound p h hp
  · rw [← hq'] at h
    exact notA_sound q h hq

def exc : List ℕ := [1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958]

theorem mem_iff (n : ℕ) :
    n ∈ ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ) ↔
      exc.any (Nat.beq n) = true := by
  simp [exc, Nat.beq_eq]

def chk (n : ℕ) : Bool := if exc.any (Nat.beq n) = true then bad n else (Nat.beq n 0 || good n)

theorem chk_of_range {lo len n : ℕ} (h : (List.range' lo len).all chk = true)
    (h1 : lo ≤ n) (h2 : n < lo + len) : chk n = true := by
  rw [List.all_eq_true] at h
  exact h n (List.mem_range'_1.mpr ⟨h1, h2⟩)

def c0 : (List.range' 0 100).all chk = true := by decide +kernel
def c1 : (List.range' 100 100).all chk = true := by decide +kernel
def c2 : (List.range' 200 100).all chk = true := by decide +kernel
def c3 : (List.range' 300 100).all chk = true := by decide +kernel
def c4 : (List.range' 400 100).all chk = true := by decide +kernel
def c5 : (List.range' 500 100).all chk = true := by decide +kernel
def c6 : (List.range' 600 100).all chk = true := by decide +kernel
def c7 : (List.range' 700 100).all chk = true := by decide +kernel
def c8 : (List.range' 800 100).all chk = true := by decide +kernel
def c9 : (List.range' 900 59).all chk = true := by decide +kernel

theorem chk_le (n : ℕ) (hn : n ≤ 958) : chk n = true := by
  rcases Nat.lt_or_ge n 100 with h | h
  · exact chk_of_range c0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 200 with h' | h'
  · exact chk_of_range c1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 300 with h'' | h''
  · exact chk_of_range c2 (by omega) (by omega)
  rcases Nat.lt_or_ge n 400 with h3 | h3
  · exact chk_of_range c3 (by omega) (by omega)
  rcases Nat.lt_or_ge n 500 with h4 | h4
  · exact chk_of_range c4 (by omega) (by omega)
  rcases Nat.lt_or_ge n 600 with h5 | h5
  · exact chk_of_range c5 (by omega) (by omega)
  rcases Nat.lt_or_ge n 700 with h6 | h6
  · exact chk_of_range c6 (by omega) (by omega)
  rcases Nat.lt_or_ge n 800 with h7 | h7
  · exact chk_of_range c7 (by omega) (by omega)
  rcases Nat.lt_or_ge n 900 with h8 | h8
  · exact chk_of_range c8 (by omega) (by omega)
  · exact chk_of_range c9 (by omega) (by omega)

end OMA.A276069H1

open OMA.A276069H1 in
theorem OMA.solution : OMA.R_oeis_a276069_R1.H1 := by
  intro n hn
  have hc := chk_le n hn
  rw [mem_iff]
  simp only [OMA.S_oeis_a276069.ZeroIndices, Set.mem_ofPred_eq]
  unfold chk at hc
  by_cases he : exc.any (Nat.beq n) = true
  · rw [if_pos he] at hc
    have hpos : 0 < n := by
      rw [← mem_iff] at he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      omega
    exact iff_of_true ⟨hpos, bad_sound n hc⟩ he
  · rw [if_neg he] at hc
    refine iff_of_false ?_ he
    rintro ⟨hpos, hnd⟩
    simp only [Bool.or_eq_true, Nat.beq_eq] at hc
    rcases hc with h0 | hg
    · omega
    · exact hnd (good_sound n hg)
