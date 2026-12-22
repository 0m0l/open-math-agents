import OMAReductions.R_oeis_a090698_R1

/-! Three small-prime divisibility tests for the square exponent.
Their periods are considerably smaller than the original exponent. -/
namespace OMA.R_oeis_a090698_R1_H2_R1

private theorem period_mod (q t e : ℕ) (period : 4^t ≡ 1 [MOD q]) :
    4^e ≡ 4^(e%t) [MOD q] := by
  have expand : 4^e=4^(e%t)*(4^t)^(e/t) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [expand]
  simpa using (Nat.ModEq.refl (4^(e%t))).mul (period.pow (e/t))

private theorem composite (n q t j : ℕ) (nlo : 6≤n)
    (qlo : 2≤q) (qhi : q<100) (period : 4^t ≡ 1 [MOD q])
    (residue : n%t=j) (hit : 4^(j^2%t) ≡ 3 [MOD q]) :
    ¬ (4^(n^2)-3).Prime := by
  have square : n^2%t=j^2%t := by
    rw [Nat.pow_mod, residue]
  have value := (period_mod q t (n^2) period).trans (by simpa only [square] using hit)
  have divides : q ∣ 4^(n^2)-3 := value.symm.dvd'
  have hpow : 4^4≤4^(n^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  norm_num at hpow
  exact Nat.not_prime_of_dvd_of_lt divides qlo (by omega)

private def Hit23 (n : ℕ) : Prop := n%11=2 ∨ n%11=9
private def Hit59 (n : ℕ) : Prop := n%29=5 ∨ n%29=24
private def Hit83 (n : ℕ) : Prop := n%41=6 ∨ n%41=35

theorem screened (n : ℕ) (nlo : 6≤n) (h : Hit23 n ∨ Hit59 n ∨ Hit83 n) :
    ¬ (4^(n^2)-3).Prime := by
  rcases h with h | h | h
  · rcases h with h | h
    · exact composite n 23 11 2 nlo (by decide) (by decide) (by decide) h (by decide)
    · exact composite n 23 11 9 nlo (by decide) (by decide) (by decide) h (by decide)
  · rcases h with h | h
    · exact composite n 59 29 5 nlo (by decide) (by decide) (by decide) h (by decide)
    · exact composite n 59 29 24 nlo (by decide) (by decide) (by decide) h (by decide)
  · rcases h with h | h
    · exact composite n 83 41 6 nlo (by decide) (by decide) (by decide) h (by decide)
    · exact composite n 83 41 35 nlo (by decide) (by decide) (by decide) h (by decide)

private def Candidate (n : ℕ) : Prop :=
  6≤n ∧ (2*n^2+1).Prime ∧ n%5≠2 ∧ n%5≠3 ∧
    ¬ Hit23 n ∧ ¬ Hit59 n ∧ ¬ Hit83 n

def H1 : Prop := ∀ n : ℕ, Candidate n → n%2=0 → ¬ (4^(n^2)-3).Prime
def H2 : Prop := ∀ n : ℕ, Candidate n → n%2=1 → ¬ (4^(n^2)-3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090698_R1.H2 := by
  intro even odd p n hp heq h2 h3
  have exp : p-1=2*n^2 := by omega
  rw [exp, pow_mul, show (2:ℕ)^2=4 by decide]
  by_cases small : n<6
  · have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · subst p
      norm_num at hp
    · decide
    · exact (h2 rfl).elim
    · exact (h3 rfl).elim
    · subst p
      norm_num at hp
    · subst p
      norm_num at hp
  · have nlo : 6≤n := by omega
    by_cases h : Hit23 n ∨ Hit59 n ∨ Hit83 n
    · exact screened n nlo h
    · have c : Candidate n := ⟨nlo, heq ▸ hp, h2,h3,
        fun h23 => h (Or.inl h23),fun h59 => h (Or.inr (Or.inl h59)),
        fun h83 => h (Or.inr (Or.inr h83))⟩
      rcases (show n%2=0 ∨ n%2=1 by omega) with r | r
      · exact even n c r
      · exact odd n c r

end OMA.R_oeis_a090698_R1_H2_R1
