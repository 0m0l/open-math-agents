import OMAStatements.S_oeis_a224529

/-!
The coefficient formula in H2 is the residue change of variables
B = q/t and M = f q (dt/dq)/t. The second requirement is a Hecke
relation for M. H1 transfers this relation at all prime powers.
-/

namespace OMA.R_oeis_a224529_R1

open PowerSeries OMA.S_oeis_a224529

def H1 : Prop :=
  ∀ (B M : PowerSeries ℤ) (p : ℕ), Nat.Prime p →
    (∀ i : ℕ, coeff (p*i) M - coeff i M =
      (p:ℤ)^2 * (coeff i M - if p ∣ i then coeff (i/p) M else 0)) →
    ∀ n r : ℕ, p^r ∣ n →
      (p:ℤ)^(r+1) ∣ coeff (p*n) (M * B^(p*n)) - coeff n (M * B^n)

def H2 : Prop :=
  ∃ B M : PowerSeries ℤ,
    (∀ n : ℕ, a n = ((coeff n (M * B^n) : ℤ) : ℚ)) ∧
    ∀ p : ℕ, Nat.Prime p → jacobiSym p 23 = 1 →
      ∀ i : ℕ, coeff (p*i) M - coeff i M =
      (p:ℤ)^2 * (coeff i M - if p ∣ i then coeff (i/p) M else 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224529.main := by
  intro transfer identity p n hp hj _
  obtain ⟨B,M,eq,h⟩ := identity
  obtain ⟨z,hz⟩ := transfer B M p hp (h p hp hj) n 0 (by simp)
  simp only [zero_add,pow_one] at hz
  refine ⟨z,?_⟩
  rw [eq,eq,Nat.mul_comm n p]
  apply (eq_div_iff (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0)).mpr
  rw [mul_comm]
  exact_mod_cast hz.symm

end OMA.R_oeis_a224529_R1
