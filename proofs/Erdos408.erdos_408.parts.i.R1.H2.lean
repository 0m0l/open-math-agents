import OMAReductions.R_Erdos408_erdos_408_parts_i_R1
import Mathlib
-- Step Erdos408.erdos_408.parts.i.R1.H2: Pillai's bound f(n) <= log2(n) + 1 <= (2 / log 2) * log n.
-- Credit: @lennyRug
-- The totient of an even number is at most half of it, and every iterate of the totient beyond the
-- first is even until it reaches 1, so the (k+1)-st iterate is 1 or at most n / 2^k.

namespace OMA.P_e408

theorem tot_half : ∀ m : ℕ, Even m → Nat.totient m ≤ m / 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by have := hm.two_dvd; omega⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      simp
    by_cases ht : 2 ∣ t
    · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two ht]
      have := ih t (by omega) (even_iff_two_dvd.mpr ht)
      omega
    · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two ht]
      have := Nat.totient_le t
      omega

theorem iter_pos (n : ℕ) (hn : 0 < n) : ∀ k : ℕ, 0 < Nat.totient^[k] n
  | 0 => hn
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact Nat.totient_pos.mpr (iter_pos n hn k)

theorem iter_bound (n : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, Nat.totient^[k + 1] n = 1 ∨ Nat.totient^[k + 1] n * 2 ^ k ≤ n
  | 0 => by
    right
    simpa using Nat.totient_le n
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    rcases iter_bound n hn k with h | h
    · left
      rw [h]
      rfl
    · by_cases h1 : Nat.totient^[k + 1] n = 1
      · left
        rw [h1]
        rfl
      · right
        have hpos := iter_pos n hn (k + 1)
        have hx : 2 < Nat.totient^[k] n := by
          by_contra hle
          have hxpos := iter_pos n hn k
          rw [Function.iterate_succ_apply'] at h1
          have : Nat.totient^[k] n = 1 ∨ Nat.totient^[k] n = 2 := by omega
          rcases this with h2 | h2 <;> rw [h2] at h1 <;> exact h1 (by decide)
        have heven : Even (Nat.totient^[k + 1] n) := by
          rw [Function.iterate_succ_apply']
          exact Nat.totient_even hx
        have hhalf := tot_half _ heven
        have h3 : Nat.totient (Nat.totient^[k + 1] n) * 2 ≤ Nat.totient^[k + 1] n := by omega
        calc Nat.totient (Nat.totient^[k + 1] n) * 2 ^ (k + 1)
            = Nat.totient (Nat.totient^[k + 1] n) * 2 * 2 ^ k := by ring
          _ ≤ Nat.totient^[k + 1] n * 2 ^ k := Nat.mul_le_mul_right _ h3
          _ ≤ n := h

theorem f_le (n : ℕ) (hn : 0 < n) : Erdos408.f n ≤ Nat.log 2 n + 1 := by
  have h1 : Nat.totient^[Nat.log 2 n + 1] n = 1 := by
    rcases iter_bound n hn (Nat.log 2 n) with h | h
    · exact h
    · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hpos := iter_pos n hn (Nat.log 2 n + 1)
      have h2 : Nat.totient^[Nat.log 2 n + 1] n * 2 ^ Nat.log 2 n < 2 * 2 ^ Nat.log 2 n := by
        rw [pow_succ] at hlt
        omega
      have h3 := Nat.lt_of_mul_lt_mul_right h2
      omega
  exact Nat.sInf_le ⟨by omega, h1⟩

end OMA.P_e408

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_i_R1.H2 := by
  refine ⟨2 / Real.log 2, fun n hn => ?_⟩
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := OMA.P_e408.f_le n (by omega)
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h3 : ((2 : ℝ)) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast h2
  have h4 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h3
  have h5 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h6 : (Erdos408.f n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast h1
  have h7 : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hL]
    exact h4
  have h8 : (1 : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hL]
    linarith
  have h9 : 2 / Real.log 2 * Real.log n = Real.log n / Real.log 2 + Real.log n / Real.log 2 := by
    ring
  linarith
