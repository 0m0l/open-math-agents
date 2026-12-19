import FormalConjectures.OEIS.«197630»

-- Lerch’s integral quotient, its size, and the residue classes left by parity.
namespace OMA.R_OeisA197630_conjecture_R2
open OeisA197630

def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
  (lerchQuotient p : ℤ) * p^2 = (∑ k ∈ Finset.range p, (k : ℤ)^(p-1)) - p - (p-1).factorial

def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → 2 < lerchQuotient p

def H3 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 1 → ¬ (lerchQuotient p).Prime

lemma parity_sum (e : ℕ) (he : 0 < e) (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ZMod 2)^e) = ((n / 2 : ℕ) : ZMod 2) := by
  have fixed (x : ZMod 2) : x^e = x := by
    fin_cases x
    · exact zero_pow (by omega)
    · exact one_pow e
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, fixed]
    by_cases h : n % 2 = 0
    · have eq : n = 2*(n/2) := by omega
      have cz : (n : ZMod 2) = 0 := by
        conv_lhs => rw [eq]
        push_cast
        simp [show (2 : ZMod 2) = 0 by decide]
      rw [cz, add_zero, show (n+1)/2 = n/2 by omega]
    · have eq : n = 2*(n/2)+1 := by omega
      have co : (n : ZMod 2) = 1 := by
        conv_lhs => rw [eq]
        push_cast
        simp [show (2 : ZMod 2) = 0 by decide]
      rw [co, show (n+1)/2 = n/2+1 by omega]; push_cast; rfl

lemma not_prime_three_mod_four (formula : H1) (size : H2) (p : ℕ) (hp : p.Prime)
    (h7 : 7 ≤ p) (h : p%4 = 3) : ¬ (lerchQuotient p).Prime := by
  intro prime
  have identity := congrArg (fun z : ℤ => (z : ZMod 2)) (formula p hp h7)
  push_cast at identity
  have cp : (p : ZMod 2) = 1 := by
    have eq : p = 2*(p/2)+1 := by omega
    conv_lhs => rw [eq]
    push_cast; simp [show (2 : ZMod 2) = 0 by decide]
  have cq : ((p/2 : ℕ) : ZMod 2) = 1 := by
    have eq : p/2 = 2*(p/4)+1 := by omega
    rw [eq]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
  have fac : ((p-1).factorial : ZMod 2) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial (by decide) (by omega))
  rw [parity_sum _ (by omega), cp, cq, fac] at identity
  have zero : (lerchQuotient p : ZMod 2) = 0 := by simpa using identity
  have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
  rcases (Nat.dvd_prime prime).mp dv with h | h
  · omega
  · have := size p hp h7; omega

theorem main : H1 → H2 → H3 → type_of% @OeisA197630.conjecture := by
  intro formula size rest n hn prime
  let p := Nat.nth Nat.Prime (n-1)
  have pp : p.Prime := Nat.prime_nth_prime _
  have eq : a n = lerchQuotient p := if_pos hn
  rw [eq] at prime ⊢
  by_cases h7 : 7 ≤ p
  · have odd := pp.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := odd
    by_cases h : p%4 = 1
    · exact (rest p pp h7 h prime).elim
    · exact (not_prime_three_mod_four formula size p pp h7 (by omega) prime).elim
  · have small : p = 2 ∨ p = 3 ∨ p = 5 := by interval_cases p <;> norm_num at *
    rcases small with h | h | h <;> rw [h] at prime ⊢ <;> revert prime <;> decide

end OMA.R_OeisA197630_conjecture_R2
