import OMAReductions.R_oeis_a093811_R1

-- Credit: @IbnouT
/-! A uniform two-integer estimate leaves an explicit finite range of exponents.
The third step transfers a competitor to an admissible pair, with a uniform
error strictly smaller than the separation between 93/81 and 94/81. -/
namespace OMA.R_oeis_a093811_R1_H2_R1
open Finset OMA.S_oeis_a093811

def H1 : Prop :=
  ∀ k : ℕ, 2<k → k<3*(23+10^27*24) → recordAt (10^k-4)

def H2 : Prop :=
  let S (A b : ℕ) := ∑ q∈(A.gcd b).divisors,
    (((Nat.digits 10 (A/q-1)).prod:ℕ):ℝ)/(A:ℝ)^Real.logb 10 9 *
    ((Nat.digits 10 (b/q-1)).map (fun e : ℕ => (9-(e:ℝ))/9)).prod
  ∀ s A b : ℕ, 0<A → 0<b → A≤10^s → (A=10^s → b≠2 ∧ b≠4) →
    (A:ℝ)^Real.logb 10 9*S A b≤(93/81:ℝ)*9^s

def H3 : Prop :=
  let S (A b : ℕ) := ∑ q∈(A.gcd b).divisors,
    (((Nat.digits 10 (A/q-1)).prod:ℕ):ℝ)/(A:ℝ)^Real.logb 10 9 *
    ((Nat.digits 10 (b/q-1)).map (fun e : ℕ => (9-(e:ℝ))/9)).prod
  ∀ K n : ℕ, 3*(23+10^27*24)≤K → n<10^K → n≠10^K-2 → n≠10^K-4 →
    (digitProductSum n:ℝ)≤9^K ∨ ∃ s A b : ℕ, 0<A ∧ 0<b ∧ A≤10^s ∧
      (A=10^s → b≠2 ∧ b≠4) ∧ (digitProductSum n:ℝ)≤
      ((A:ℝ)^Real.logb 10 9*S A b/9^s+3/250)*9^K

theorem main : H1 → H2 → H3 → OMA.R_oeis_a093811_R1.H2 := by
  intro early gap window K kp
  by_cases small : K<3*(23+10^27*24)
  · exact early K kp small
  have large : 3*(23+10^27*24)≤K := Nat.le_of_not_gt small
  obtain ⟨j,eq⟩ : ∃ j,K=j+2 := ⟨K-2,by omega⟩
  have pk : 0<(9:ℝ)^K := by positivity
  have four : (94/81:ℝ)*9^K≤(digitProductSum (10^K-4):ℝ) := by
    have low : 94*9^j≤digitProductSum (10^(j+2)-4) := by rw [Digit93811.four_split]; omega
    have hr : (94:ℝ)*9^j≤(digitProductSum (10^(j+2)-4):ℝ) := by exact_mod_cast low
    rw [eq,pow_add]; norm_num; linarith only [hr]
  have ten : 4<10^K := (by decide : 4<10^2).trans_le (Nat.pow_le_pow_right (by decide) kp.le)
  refine ⟨by omega,?_⟩
  intro n _ earlier
  rcases window K n large (by omega) (by omega) (by omega) with h|⟨s,A,b,ap,bp,le,exc,h⟩
  · exact_mod_cast h.trans_lt ((show (9:ℝ)^K<(94/81:ℝ)*9^K by linarith only [pk]).trans_le four)
  · have bound := (div_le_iff₀ (by positivity : 0<(9:ℝ)^s)).mpr (gap s A b ap bp le exc)
    have top := h.trans (mul_le_mul_of_nonneg_right (add_le_add bound (le_refl (3/250:ℝ))) pk.le)
    exact_mod_cast top.trans_lt ((mul_lt_mul_of_pos_right (by norm_num : (93/81:ℝ)+3/250<94/81) pk).trans_le four)

end OMA.R_oeis_a093811_R1_H2_R1
