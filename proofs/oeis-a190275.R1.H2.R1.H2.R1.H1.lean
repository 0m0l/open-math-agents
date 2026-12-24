import OMAReductions.R_oeis_a190275_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a190275.R1.H2.R1.H2.R1.H1: A primality test by trial division, a divisor search and a search through a fixed list of primes q with q * (p - 1) - 1 prime are defined as computations with soundness lemmas; the kernel evaluates the combined test at every p from 551 to 8550 in eight blocks, and each outcome gives the two primes or contradicts the primality of p.
-- Credit: @jacobtop-tcg

namespace OMA.Aux190275

/-- Trial division of `x` by `d, d + 2, ...`: true once `x < d * d` is reached with no divisor found. -/
def td : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, d => if x < d * d then true else if x % d = 0 then false else td f x (d + 2)

theorem td_sound : ∀ f x d, td f x d = true →
    ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro x d h; simp [td] at h
  | succ f ih =>
    intro x d h m hm hmx hpar
    rw [td] at h
    by_cases h1 : x < d * d
    · have h2 := Nat.mul_le_mul hm hm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : x % d = 0
      · rw [if_pos h2] at h
        exact absurd h (by decide)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · exact h2
        · exact ih x (d + 2) h m (by omega) hmx (by omega)

/-- A primality test that the kernel can run. -/
def pr (x : ℕ) : Bool :=
  decide (2 ≤ x) && (decide (x = 2) || (decide (x % 2 = 1) && td x x 3))

theorem pr_sound (x : ℕ) (h : pr x = true) : Nat.Prime x := by
  simp only [pr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h3⟩ := h
  rcases h3 with rfl | ⟨hodd, htd⟩
  · exact Nat.prime_two
  · rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ x := Nat.le_sqrt.mp hms
    by_cases hm : m % 2 = 1
    · exact td_sound x x 3 htd m (by omega) hmm (by omega) (Nat.mod_eq_zero_of_dvd hdvd)
    · have h4 : 2 ∣ x := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hdvd
      omega

/-- Looks for a proper divisor among `d, d + 1, ...`. -/
def cd : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, d => (decide (x % d = 0) && decide (d < x)) || cd f x (d + 1)

theorem cd_sound : ∀ f x d, cd f x d = true → 2 ≤ d → ¬ Nat.Prime x := by
  intro f
  induction f with
  | zero => intro x d h; simp [cd] at h
  | succ f ih =>
    intro x d h hd
    simp only [cd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h0, hlt⟩ | h
    · intro hp
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
    · exact ih x (d + 1) h (by omega)

/-- Looks in a list for a prime `q` with `q * (p - 1) - 1` prime. -/
def sqs : List ℕ → ℕ → Bool
  | [], _ => false
  | q :: l, p => (pr (q * (p - 1) - 1) && pr q) || sqs l p

theorem sqs_sound : ∀ (l : List ℕ) (p : ℕ), 3 < p → sqs l p = true →
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q < r ∧ p * q = q + r + 1 := by
  intro l
  induction l with
  | nil => intro p _ h; simp [sqs] at h
  | cons q l ih =>
    intro p hp h
    simp only [sqs, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · have hq := pr_sound _ h2
      have hq2 : 2 ≤ q := hq.two_le
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel] at h1
      have h3 : 3 * q ≤ q * m := by
        rw [Nat.mul_comm q m]
        exact Nat.mul_le_mul_right q (by omega)
      have e : (m + 1) * q = q * m + q := by ring
      exact ⟨q, q * m - 1, hq, pr_sound _ h1, by omega, by omega⟩
    · exact ih p hp h

/-- `g` holds at `lo, lo + 1, ..., lo + k - 1`. -/
def ar : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | k + 1, lo, g => g lo && ar k (lo + 1) g

theorem ar_spec : ∀ k lo (g : ℕ → Bool), ar k lo g = true →
    ∀ n, lo ≤ n → n < lo + k → g n = true := by
  intro k
  induction k with
  | zero => intro lo g _ n h1 h2; omega
  | succ k ih =>
    intro lo g h n h1 h2
    simp only [ar, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) g h.2 n (by omega) (by omega)

/-- The values of `q` that are tried. -/
def cands : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]

/-- The claim at `p`, as a computation. -/
def good (p : ℕ) : Bool := cd 100 p 2 || sqs cands p

theorem c0 : ar 1000 551 good = true := by decide +kernel

theorem c1 : ar 1000 1551 good = true := by decide +kernel

theorem c2 : ar 1000 2551 good = true := by decide +kernel

theorem c3 : ar 1000 3551 good = true := by decide +kernel

theorem c4 : ar 1000 4551 good = true := by decide +kernel

theorem c5 : ar 1000 5551 good = true := by decide +kernel

theorem c6 : ar 1000 6551 good = true := by decide +kernel

theorem c7 : ar 1000 7551 good = true := by decide +kernel

end OMA.Aux190275

theorem OMA.solution : OMA.R_oeis_a190275_R1_H2_R1_H2_R1.H1 := by
  show ∀ p : ℕ, 550 < p → p ≤ 8550 → p.Prime → 2 < p → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ p * q = q + r + 1
  intro p h0 h1 hp _
  have hg : OMA.Aux190275.good p = true := by
    by_cases q0 : p < 1551
    · exact OMA.Aux190275.ar_spec 1000 551 OMA.Aux190275.good OMA.Aux190275.c0 p (by omega) (by omega)
    by_cases q1 : p < 2551
    · exact OMA.Aux190275.ar_spec 1000 1551 OMA.Aux190275.good OMA.Aux190275.c1 p (by omega) (by omega)
    by_cases q2 : p < 3551
    · exact OMA.Aux190275.ar_spec 1000 2551 OMA.Aux190275.good OMA.Aux190275.c2 p (by omega) (by omega)
    by_cases q3 : p < 4551
    · exact OMA.Aux190275.ar_spec 1000 3551 OMA.Aux190275.good OMA.Aux190275.c3 p (by omega) (by omega)
    by_cases q4 : p < 5551
    · exact OMA.Aux190275.ar_spec 1000 4551 OMA.Aux190275.good OMA.Aux190275.c4 p (by omega) (by omega)
    by_cases q5 : p < 6551
    · exact OMA.Aux190275.ar_spec 1000 5551 OMA.Aux190275.good OMA.Aux190275.c5 p (by omega) (by omega)
    by_cases q6 : p < 7551
    · exact OMA.Aux190275.ar_spec 1000 6551 OMA.Aux190275.good OMA.Aux190275.c6 p (by omega) (by omega)
    exact OMA.Aux190275.ar_spec 1000 7551 OMA.Aux190275.good OMA.Aux190275.c7 p (by omega) (by omega)
  simp only [OMA.Aux190275.good, Bool.or_eq_true] at hg
  rcases hg with hg | hg
  · exact absurd hp (OMA.Aux190275.cd_sound 100 p 2 hg (by norm_num))
  · exact OMA.Aux190275.sqs_sound OMA.Aux190275.cands p (by omega) hg
