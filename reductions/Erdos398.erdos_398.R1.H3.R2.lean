import OMAReductions.R_Erdos398_erdos_398_R1

/-!
For p = n + k + 1 prime, Wilson's theorem replaces n! modulo p by
-(-1)^k / k!. Multiplying n! + 1 by the square of k! gives a test
involving only the gap k. H2 asks for a prime passing this test in
a bounded interval, a stronger conjecture than the required exclusion.
-/

namespace OMA.R_Erdos398_erdos_398_R1_H3_R2

def H1 : Prop :=
  ∀ p n k : ℕ, p.Prime → n + k + 1 = p →
    (n.factorial : ZMod p) * k.factorial = -((-1 : ZMod p) ^ k)

def H2 : Prop :=
  ∀ n : ℕ, 128 ≤ n → ∃ p k : ℕ, p.Prime ∧ n + k + 1 = p ∧ k ≤ n ∧
    ¬ IsSquare ((k.factorial : ZMod p) * (k.factorial - (-1 : ZMod p) ^ k))

section Proof

theorem reflection : H1 := by
  intro p n k hp
  letI : Fact p.Prime := ⟨hp⟩
  induction k generalizing n with
  | zero =>
    intro h
    have hn : n = p - 1 := by omega
    rw [hn, ZMod.wilsons_lemma]
    simp
  | succ k ih =>
    intro h
    have hs := ih (n + 1) (by omega)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hs
    have hz : (n : ZMod p) + 1 + (k + 1 : ZMod p) = 0 := by
      have he : n + 1 + (k + 1) = p := by omega
      simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] using
        congrArg (fun a : ℕ => (a : ZMod p)) he
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      eq_neg_of_add_eq_zero_right hz, pow_succ]
    linear_combination -hs

theorem main : H1 → H2 → OMA.R_Erdos398_erdos_398_R1.H3 := by
  intro reflect sieve n hn x hx
  obtain ⟨p, k, hp, he, _, hns⟩ := sieve n hn
  have hr := reflect p n k hp he
  have hd : 4 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
  have hf : n.factorial = 4 * (x * (x + 1)) := by
    rw [← hx, Nat.mul_div_cancel' hd]
  have hc : (n.factorial : ZMod p) = 4 * (x * (x + 1 : ZMod p)) := by
    rw [hf]
    push_cast
    rfl
  apply hns
  refine ⟨(2 * (x : ZMod p) + 1) * k.factorial, ?_⟩
  linear_combination (k.factorial : ZMod p)^2 * hc - (k.factorial : ZMod p) * hr

end Proof

end OMA.R_Erdos398_erdos_398_R1_H3_R2
