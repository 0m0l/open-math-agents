import OMAStatements.S_oeis_a325023

/-!
# A fivefold perfect counterexample to A325023

The witness is the fivefold perfect number of Carmichael (1911), identifier 5.0944123 in the Multiply Perfect Numbers database of Achim Flammenkamp (https://wwwhomes.uni-bielefeld.de/achim/mpn.html). Its divisor count is 3195666432. Both the witness and its divisor count are 2 modulo 5, so five divides their difference and does not divide the divisor count. Multiplicativity certifies both divisor statistics from the prime factorization.

Source: https://oeis.org/A325023
-/

-- Credit: @KoaOkano

namespace A325023Counterexample

-- Evaluate the witness and its two divisor statistics directly from the same prime powers.
private def number : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * number fs

private def divisorSum : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => (∑ k ∈ Finset.range (e + 1), p ^ k) * divisorSum fs

private def divisorCount : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, e) :: fs => (e + 1) * divisorCount fs

private def Certified : List (ℕ × ℕ) → Prop
  | [] => True
  | (p, e) :: fs => p.Prime ∧ (p ^ e).Coprime (number fs) ∧ Certified fs

private theorem statistics (fs : List (ℕ × ℕ)) (h : Certified fs) :
    ArithmeticFunction.sigma 1 (number fs) = divisorSum fs ∧
      ArithmeticFunction.sigma 0 (number fs) = divisorCount fs := by
  induction fs with
  | nil => simp [number, divisorSum, divisorCount]
  | cons pe fs ih =>
    rcases pe with ⟨p, e⟩
    obtain ⟨hp, hc, hs⟩ := h
    obtain ⟨hsum, hcount⟩ := ih hs
    constructor
    · rw [number, divisorSum, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
        ArithmeticFunction.sigma_one_apply_prime_pow hp, hsum]
    · rw [number, divisorCount, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
        ArithmeticFunction.sigma_zero_apply_prime_pow hp, hcount]

private def factors : List (ℕ × ℕ) :=
  [(2, 42), (3, 13), (7, 5), (11, 2), (13, 1), (19, 2), (31, 1), (41, 1), (43, 1),
   (61, 1), (83, 1), (127, 1), (163, 1), (307, 1), (331, 1), (431, 1), (547, 2),
   (613, 1), (1093, 1), (9719, 1), (2099863, 1)]

private theorem certificate : Certified factors := by
  simp only [factors, Certified]
  repeat' apply And.intro
  all_goals first | decide +kernel | norm_num

open OMA.S_oeis_a325023 in
set_option maxRecDepth 4096 in
theorem fails : IsTerm (number factors) ∧ ¬ sigma (number factors) ∣
    number factors * tau (number factors) := by
  have ⟨hsum, hcount⟩ := statistics factors certificate
  have hs : sigma (number factors) = divisorSum factors :=
    (ArithmeticFunction.sigma_one_apply _).symm.trans hsum
  have ht : tau (number factors) = divisorCount factors :=
    (ArithmeticFunction.sigma_zero_apply _).symm.trans hcount
  unfold IsTerm
  rw [hs, ht]
  decide +kernel

end A325023Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325023.main) := by
  intro h
  obtain ⟨yes, no⟩ := A325023Counterexample.fails
  exact no ((Set.ext_iff.mp h _).mp yes).2.2.1
