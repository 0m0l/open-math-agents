import OMAReductions.R_oeis_a048799_R1
import Mathlib

/-!
A048799.R1.H2. A factorial bound for the finite middle block in @OriRune’s reduction.
Credit: @follperson with OpenAI Codex. The prime-power estimate adapts @Mapika’s A109038 proof.
-/

/-!
The elementary divisor estimate d(n)^4 = O(n), with an explicit natural constant.
The exponent-grouping argument adapts @Mapika's reusable divisor estimate in
proofs/oeis-a109038.lean, PR #98826, from exponent fourteen to exponent four.
The underlying prime-power estimate is the standard elementary divisor bound.
-/
namespace OMA.FactorialDivisors

private lemma prime_power_bound (p e : ℕ) (hp : 2 ≤ p) :
    (e+1)^4 ≤ (if p<16 then 4^4 else 1)*p^e := by
  split_ifs with hsmall
  · have hquot : e+1 ≤ 4*(e/4+1) := by omega
    have hle : e+1 ≤ 4*2^(e/4) :=
      hquot.trans (Nat.mul_le_mul_left 4 (e/4).lt_two_pow_self)
    calc
      (e+1)^4 ≤ (4*2^(e/4))^4 := Nat.pow_le_pow_left hle 4
      _ = 4^4*2^(e/4*4) := by rw [mul_pow, ← pow_mul]
      _ ≤ 4^4*p^e := Nat.mul_le_mul_left _ <|
        (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self e 4)).trans
          (Nat.pow_le_pow_left hp e)
  · rw [one_mul]
    calc
      (e+1)^4 ≤ (2^e)^4 := Nat.pow_le_pow_left e.lt_two_pow_self 4
      _ = 16^e := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ p^e := Nat.pow_le_pow_left (by omega) e

lemma fourth_power_bound_explicit (n : ℕ) (hn : 0<n) :
    n.divisors.card^4 ≤ (4^4)^16*n := by
  have hsmall : (n.primeFactors.filter (fun p => p<16)).card ≤ 16 := by
    calc
      _ ≤ (Finset.range 16).card := Finset.card_le_card (fun _ hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = _ := Finset.card_range _
  have hcoef : (∏ p ∈ n.primeFactors, (if p<16 then (4:ℕ)^4 else 1)) ≤ (4^4)^16 := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    exact pow_le_pow_right₀ (by norm_num) hsmall
  calc
    n.divisors.card^4 = ∏ p ∈ n.primeFactors, (n.factorization p+1)^4 := by
      rw [Nat.card_divisors hn.ne', Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (if p<16 then 4^4 else 1)*p^(n.factorization p) :=
      Finset.prod_le_prod' (fun p hp =>
        prime_power_bound p _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = (∏ p ∈ n.primeFactors, (if p<16 then 4^4 else 1))*n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne']
    _ ≤ (4^4)^16*n := Nat.mul_le_mul_right n hcoef

theorem fourth_power_bound : ∃ C : ℕ, 0<C ∧
    ∀ n : ℕ, 0<n → n.divisors.card^4 ≤ C*n :=
  ⟨(4^4)^16, by positivity, fourth_power_bound_explicit⟩

end OMA.FactorialDivisors

namespace OMA.FactorialDivisors
open Finset
open scoped BigOperators

lemma factorial_scale (C k : ℕ) (hC : C ≤ k) (hk : 10 ≤ k) :
    C * (40*k * (2*k).factorial)^4 ≤ (3*k).factorial^3 := by
  let u := 2*k
  let A := (2*k).factorial
  have hu : 0 < u := by dsimp [u]; omega
  have h40 : 40*k ≤ u^2 := by dsimp [u]; nlinarith [Nat.mul_le_mul_left k hk]
  have hCu : C ≤ u := by dsimp [u]; omega
  have hsmall : C * (40*k)^4 ≤ u^k := calc
    C * (40*k)^4 ≤ u * (u^2)^4 := Nat.mul_le_mul hCu (Nat.pow_le_pow_left h40 4)
    _ = u^9 := by ring
    _ ≤ u^k := Nat.pow_le_pow_right hu (by omega)
  have hA : A ≤ (u^k)^2 := calc
    A ≤ u^(2*k) := Nat.factorial_le_pow _
    _ = (u^k)^2 := by rw [Nat.mul_comm 2 k, pow_mul]
  have hblock : A*u^k ≤ (3*k).factorial := calc
    A*u^k ≤ A*(u+1)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ u) k)
    _ ≤ (u+k).factorial := Nat.factorial_mul_pow_le_factorial
    _ = (3*k).factorial := by congr 1; dsimp [u]; omega
  calc
    C*(40*k*A)^4 = A^4*(C*(40*k)^4) := by ring
    _ ≤ A^4*u^k := Nat.mul_le_mul_left _ hsmall
    _ = A^3*(A*u^k) := by ring
    _ ≤ A^3*((u^k)^2*u^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
    _ = (A*u^k)^3 := by ring
    _ ≤ (3*k).factorial^3 := Nat.pow_le_pow_left hblock _

lemma scaled_divisor_count (C k M : ℕ) (hC : C ≤ k) (hk : 10 ≤ k)
    (hM : (3*k).factorial ≤ M) (hcard : M.divisors.card^4 ≤ C*M) :
    40*k * (2*k).factorial * M.divisors.card ≤ M := by
  let A := 40*k * (2*k).factorial
  have hscale : C*A^4 ≤ M^3 := (factorial_scale C k hC hk).trans (Nat.pow_le_pow_left hM 3)
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).1
  change (A * M.divisors.card)^4 ≤ M^4
  calc
    (A * M.divisors.card)^4 = A^4 * M.divisors.card^4 := mul_pow _ _ _
    _ ≤ A^4*(C*M) := Nat.mul_le_mul_left _ hcard
    _ = (C*A^4)*M := by ring
    _ ≤ M^3*M := Nat.mul_le_mul_right _ hscale
    _ = M^4 := by ring

lemma normalized_block (C k : ℕ) (hC : C ≤ k) (hk : 10 ≤ k)
    (hcard : ∀ M : ℕ, 0 < M → M.divisors.card^4 ≤ C*M) :
    ((2*k).factorial : ℝ) * ∑ j ∈ Ico (3*k) (8*k),
      ((((j+1).factorial.divisors.card-j.factorial.divisors.card : ℕ) : ℝ)/(j+1).factorial)
      ≤ 1/8 := by
  rw [Finset.mul_sum]
  have hkR : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  calc
    _ ≤ ∑ _ ∈ Ico (3*k) (8*k), 1/(40*(k:ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hjk := (mem_Ico.mp hj).1
      let M := (j+1).factorial
      have hpos : 0 < M := Nat.factorial_pos _
      have hM : (3*k).factorial ≤ M := Nat.factorial_le (by omega)
      have hcount := scaled_divisor_count C k M hC hk hM (hcard M hpos)
      have bound : 40*k*(2*k).factorial*(M.divisors.card-j.factorial.divisors.card) ≤ M :=
        (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans hcount
      have mb : (40:ℝ)*k*(2*k).factorial*((M.divisors.card-j.factorial.divisors.card : ℕ):ℝ) ≤ M := by
        exact_mod_cast bound
      have hmr : 0 < (M:ℝ) := by exact_mod_cast hpos
      change ((2*k).factorial : ℝ)*(_ / (M:ℝ)) ≤ 1/(40*(k:ℝ))
      rw [← mul_div_assoc, div_le_div_iff₀ hmr (by positivity)]
      linarith only [mb]
    _ = 1/8 := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show 8*k-3*k=5*k by omega]
      push_cast
      field_simp
      norm_num

end OMA.FactorialDivisors

theorem OMA.solution : OMA.R_oeis_a048799_R1.H2 := by
  obtain ⟨C, _, hc⟩ := OMA.FactorialDivisors.fourth_power_bound
  refine ⟨max C 10, ?_⟩
  intro k hk
  exact OMA.FactorialDivisors.normalized_block C k ((le_max_left _ _).trans hk)
    ((le_max_right _ _).trans hk) hc
