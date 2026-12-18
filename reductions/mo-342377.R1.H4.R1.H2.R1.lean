import OMAReductions.R_mo_342377_R1_H4_R1

namespace OMA.R_mo_342377_R1_H4_R1_H2_R1

/- For even length 2r the polynomial has square leading term. Clearing the
   denominators of its polynomial square-root approximation costs at most
   D = 4^r. The coefficient sum of the approximation is bounded by M below:
   expand 2D (1+U)^(1/2) to order r, with U = ∏ (1+jT) - 1. The remaining
   polynomial after subtracting squares has degree < r and coefficient sum
   at most D^2 (4 (2r)! + 9) + M^2, with M = 2D (r+1) ((2r)!)^r.
   The cutoff in H1 dominates these bounds. H2 concerns only the remaining
   finite window of starting values at each even length. -/
private theorem oddProduct (r k : ℕ) :
    k.ascFactorial (2*r+1) = (k+r) * ∏ i ∈ Finset.range r, ((k+r)^2 - (i+1)^2) := by
  induction r generalizing k with
  | zero => simp [Nat.ascFactorial_succ]
  | succ r ih =>
    have split : k.ascFactorial (2*(r+1)+1) =
        (k+2*r+2) * (k * (k+1).ascFactorial (2*r+1)) := by
      rw [show 2*(r+1)+1 = (1+(2*r+1))+1 by omega, Nat.ascFactorial_succ,
        ← Nat.ascFactorial_mul_ascFactorial k 1 (2*r+1),
        show k.ascFactorial 1 = k by simp [Nat.ascFactorial],
        show k+(1+(2*r+1)) = k+2*r+2 by omega]
    rw [split, ih, Finset.prod_range_succ, show k+1+r = k+(r+1) by omega]
    have fac : (k+(r+1))^2 - (r+1)^2 = k*(k+2*r+2) := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [fac]
    ring

/-- At length six the scaled square lies strictly between consecutive squares
    once k ≥ 50. The remaining finite check uses exact integer square roots. -/
private theorem six (k z : ℕ) (hk : 2 ≤ k)
    (he : z^2 = 4 * k.ascFactorial 6 + 9) : False := by
  by_cases hs : k < 50
  · have cert : ∀ i : Fin 50, 2 ≤ i.val →
        (4 * i.val.ascFactorial 6 + 9).sqrt ^ 2 ≠ 4 * i.val.ascFactorial 6 + 9 := by decide +kernel
    apply cert ⟨k, hs⟩ hk
    change (4 * k.ascFactorial 6 + 9).sqrt ^ 2 = 4 * k.ascFactorial 6 + 9
    rw [← he, pow_two z, Nat.sqrt_eq, pow_two]
  · let x : ℤ := 2 * (k : ℤ) + 5
    let q : ℤ := 2*x^3 - 35*x
    have hx : 105 ≤ x := by dsimp [x]; omega
    have he' : (z : ℤ)^2 = 4 * ((k:ℤ)+5) * (k+4) * (k+3) * (k+2) * (k+1) * k + 9 := by
      norm_num [Nat.ascFactorial_succ, Nat.ascFactorial] at he
      exact_mod_cast (show z^2 = 4*(k+5)*(k+4)*(k+3)*(k+2)*(k+1)*k+9 by nlinarith [he])
    have id : (8*(z:ℤ))^2 = q^2 - 189*x^2 - 324 := by
      dsimp [q,x]; linear_combination 64 * he'
    have gap : 189*x^2+324 < 2*q-1 := by
      dsimp [q]
      nlinarith [mul_nonneg (show 0 ≤ 4*x-190 by omega) (sq_nonneg x),
        mul_nonneg (show 0 ≤ x-100 by omega) (show 0 ≤ x+30 by omega)]
    have hq : 0 ≤ q := by nlinarith [sq_nonneg x]
    by_cases h : 8*(z:ℤ) < q
    · nlinarith [mul_nonneg (show 0 ≤ q-1-8*(z:ℤ) by omega)
         (show 0 ≤ q-1+8*(z:ℤ) by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ 8*(z:ℤ)-q by omega)
         (show 0 ≤ 8*(z:ℤ)+q by omega), sq_nonneg x]

def H1 : Prop := ∀ r k z : ℕ, 4 ≤ r → 2 ≤ k →
  z ^ 2 = 4 * k.ascFactorial (2 * r) + 9 → k ≤ (8 * (2*r).factorial) ^ (4*r+4)

def H2 : Prop := ∃ b : ℕ, ∀ r k z : ℕ, 4 ≤ r → 2 ≤ k → k ≤ (8 * (2*r).factorial) ^ (4*r+4) →
  z ^ 2 = 4 * k.ascFactorial (2 * r) + 9 → r ≤ b

/-- At odd length the middle term survives the symmetric pairing. -/
def H3 : Prop := ∃ b : ℕ, ∀ r x z : ℕ, 2 ≤ r → r + 2 ≤ x →
  z ^ 2 = 4 * (x * ∏ i ∈ Finset.range r, (x ^ 2 - (i + 1) ^ 2)) + 9 → r ≤ b

theorem main : H1 → H2 → H3 → OMA.R_mo_342377_R1_H4_R1.H2 := by
  rintro h1 ⟨be, he⟩ ⟨bo, ho⟩
  refine ⟨2 * max be bo + 1, ?_⟩
  intro k l z hk hl hz
  let r := l / 2
  have hr : r = l / 2 := rfl
  by_cases even : l % 2 = 0
  · have len : l = 2*r := by omega
    by_cases h6 : l = 6
    · rw [h6] at hz
      exact (six k z hk hz).elim
    rw [len] at hz
    have bound := he r k z (by omega) hk (h1 r k z (by omega) hk hz) hz
    omega
  · have len : l = 2*r+1 := by omega
    rw [len, oddProduct] at hz
    have bound := ho r (k+r) z (by omega) (by omega) hz
    omega

end OMA.R_mo_342377_R1_H4_R1_H2_R1
