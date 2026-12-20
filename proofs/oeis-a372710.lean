import OMAStatements.S_oeis_a372710
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OMA.P_oeis_a372710
open OMA.S_oeis_a372710

open Finset Filter Topology

private def fa : ℕ := 65536 ^ 16

private lemma bd {m n : ℕ} (h : m ≤ n * n) : m.divisors.card ≤ fa * (n.sqrt + 1) := by
  classical
  have df (k : ℕ) : k.divisors.card ^ 4 ≤ fa * k := by
    rcases eq_or_ne k 0 with rfl | pos; · simp
    have fac : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self pos
    have sm : (k.primeFactors.filter (· < 16)).card ≤ 16 :=
      (card_le_card (t := range 16) fun _ hi => mem_range.2 (mem_filter.1 hi).2).trans (by simp)
    have pfb p e (hp : p.Prime) : (e + 1) ^ 4 ≤ (if p < 16 then 65536 else 1) * p ^ e := by
      split
      · have es : (e + 1) ^ 4 ≤ 65536 * 2 ^ e := if he : e < 8 then by interval_cases e <;> decide else by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 8 ≤ e)
          clear he; induction r with
          | zero => decide
          | succ r ih =>
            change (8 + r + 1 + 1) ^ 4 ≤ 65536 * 2 ^ (8 + r + 1); rw [pow_succ 2]
            have : (8 + r + 1 + 1) ^ 4 ≤ 2 * (8 + r + 1) ^ 4 := by
              calc _ ≤ (8 + r + 1 + 1) ^ 4 + (r ^ 4 + 32 * r ^ 3 + 372 * r ^ 2 + 1832 * r + 3122) := Nat.le_add_right _ _
                _ = _ := by ring
            omega
        exact es.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _))
      · rw [one_mul]; calc _ ≤ (2 ^ e) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self _
          _ = 16 ^ e := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
          _ ≤ p ^ e := Nat.pow_le_pow_left (by omega) _
    calc _ = ∏ p ∈ k.primeFactors, (k.factorization p + 1) ^ 4 := by rw [Nat.card_divisors pos, prod_pow]
      _ ≤ ∏ p ∈ k.primeFactors, (if p < 16 then 65536 else 1) * p ^ k.factorization p :=
          prod_le_prod' fun p hp => pfb p _ (Nat.prime_of_mem_primeFactors hp)
      _ = 65536 ^ (k.primeFactors.filter (· < 16)).card * k := by rw [prod_mul_distrib, fac, ← prod_filter]; simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) sm)
  have sqr := Nat.lt_succ_sqrt' n
  exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).1 <| calc
    _ ≤ fa * m := df m
    _ ≤ fa * (n * n) := Nat.mul_le_mul_left _ h
    _ ≤ fa * ((n.sqrt + 1) ^ 2 * (n.sqrt + 1) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul sqr.le sqr.le)
    _ = fa * (n.sqrt + 1) ^ 4 := by ring
    _ ≤ fa ^ 4 * (n.sqrt + 1) ^ 4 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ = _ := (mul_pow ..).symm

private lemma stp : ∀ m, 2 * (∑ i ∈ range m, (i + 1)) = m * (m + 1)
  | 0 => by simp
  | m + 1 => by rw [sum_range_succ]; nlinarith [stp m]

private lemma sml (n : ℕ) : n ^ 4 ≤ 4 * square mass n := by
  let s := ∑ i ∈ range n, (i + 1)
  have le : n * n ≤ 2 * s := by rw [stp]; nlinarith
  have sl : s * s ≤ square mass n := calc
    _ = ∑ j ∈ range n, ∑ k ∈ range n, (j + 1) * (k + 1) := by
      simp only [s, Finset.sum_mul, Finset.mul_sum]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => Nat.mul_comm _ _
    _ ≤ _ := sum_le_sum fun j _ => sum_le_sum fun k _ =>
      single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ (by positivity))
  calc _ = n * n * (n * n) := by ring
    _ ≤ (2 * s) * (2 * s) := Nat.mul_le_mul le le
    _ = 4 * (s * s) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ sl

private lemma cr : Tendsto (fun n : ℕ => ((fa * (n.sqrt + 1) : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have si : Tendsto (fun n : ℕ => (n.sqrt : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop (b ^ 2)] with n hn; exact Nat.le_sqrt.2 (by simpa [pow_two] using hn)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (by simpa using (tendsto_inv_atTop_zero.comp si).const_mul (2 * (fa : ℝ)))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have sr : (0 : ℝ) < n.sqrt := by exact_mod_cast Nat.le_sqrt.2 (by simpa using hn)
  rw [← div_eq_mul_inv, div_le_div_iff₀ nr sr]
  exact_mod_cast calc fa * (n.sqrt + 1) * n.sqrt = fa * (n.sqrt * n.sqrt + n.sqrt) := by ring
    _ ≤ fa * (n + n) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.sqrt_le n) (Nat.sqrt_le_self n))
    _ = _ := by ring

private lemma wng (x : ℕ → ℕ) (h : ∀ n, x n ≤ n * (n ^ 2 * (fa * (n.sqrt + 1)))) (y : ℕ → ℕ) (c : ℕ) (lo : ∀ n, n ^ 4 ≤ c * y n) :
    Tendsto (fun n : ℕ => (x n : ℝ) / y n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (by simpa using cr.const_mul (c : ℝ))
  filter_upwards [eventually_ge_atTop 1] with n hn
  by_cases hy : y n = 0; · simp [hy]; positivity
  have pos : (0 : ℝ) < y n := by exact_mod_cast Nat.pos_of_ne_zero hy
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc, div_le_div_iff₀ pos nr]
  exact_mod_cast calc x n * n ≤ n * (n ^ 2 * (fa * (n.sqrt + 1))) * n := Nat.mul_le_mul_right _ (h n)
    _ = fa * (n.sqrt + 1) * n ^ 4 := by ring
    _ ≤ fa * (n.sqrt + 1) * (c * y n) := Nat.mul_le_mul_left _ (lo n)
    _ = _ := by ring

private lemma sol : type_of% @main := by
  let dg (f : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, f ((j + 1) * (j + 1))
  have hi (f : ℕ → ℕ) (n : ℕ) : 2 * triangle f n = square f n + dg f n := by
    induction n with
    | zero => simp [triangle, square, dg]
    | succ n ih =>
      have bx : square f (n + 1) = square f n + 2 * ∑ k ∈ range n, f ((n + 1) * (k + 1)) + f ((n + 1) * (n + 1)) := by
        simp only [square, sum_range_succ, sum_add_distrib]
        rw [show (∑ j ∈ range n, f ((j + 1) * (n + 1))) = ∑ j ∈ range n, f ((n + 1) * (j + 1)) from
          sum_congr rfl fun j _ => by rw [Nat.mul_comm]]
        omega
      rw [bx]; change 2 * ∑ j ∈ range (n + 1), row f (j + 1) = square f n + _ + _ + ∑ j ∈ range (n + 1), f ((j + 1) * (j + 1))
      rw [sum_range_succ, sum_range_succ]; change 2 * (triangle f n + row f (n + 1)) = square f n + _ + _ + (dg f n + _)
      rw [row, sum_range_succ]; omega
  have mc {j k n : ℕ} (hj : j ≤ n) (hk : k ≤ n) : mass (j * k) ≤ n ^ 2 * (fa * (n.sqrt + 1)) :=
    (calc mass (j * k) ≤ ∑ _ ∈ (j * k).divisors, (j * k) := sum_le_sum fun _ hd => Nat.divisor_le hd
      _ = j * k * (j * k).divisors.card := by simp [Nat.mul_comm]).trans
      (Nat.mul_le_mul (by simpa [pow_two] using Nat.mul_le_mul hj hk) (bd (Nat.mul_le_mul hj hk)))
  have h n : row mass n ≤ n * (n ^ 2 * (fa * (n.sqrt + 1))) ∧ dg mass n ≤ n * (n ^ 2 * (fa * (n.sqrt + 1))) :=
    ⟨calc row mass n = ∑ k ∈ range n, mass (n * (k + 1)) := rfl
        _ ≤ ∑ _ ∈ range n, n ^ 2 * (fa * (n.sqrt + 1)) := sum_le_sum fun k hk => by have := mem_range.1 hk; exact mc le_rfl (by omega)
        _ = n * (n ^ 2 * (fa * (n.sqrt + 1))) := by simp,
     calc dg mass n = ∑ k ∈ range n, mass ((k + 1) * (k + 1)) := rfl
        _ ≤ ∑ _ ∈ range n, n ^ 2 * (fa * (n.sqrt + 1)) := sum_le_sum fun k hk => by have := mem_range.1 hk; exact mc (by omega) (by omega)
        _ = n * (n ^ 2 * (fa * (n.sqrt + 1))) := by simp⟩
  refine ⟨wng _ (fun n => (h n).1) _ 4 sml,
    (wng _ (fun n => (h n).1) (fun n => n ^ 4) 1 fun _ => by simp).congr fun n => by push_cast; rfl, ?_⟩
  have dl := wng (dg mass) (fun n => (h n).2) _ 4 sml
  refine (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add dl).div_const 2 :
      Tendsto (fun n : ℕ => (1 + (dg mass n : ℝ) / square mass n) / 2) atTop (𝓝 (1 / 2 : ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (square mass n : ℝ) ≠ 0 := by
    have : 0 < n ^ 4 := by positivity
    exact_mod_cast (by have := sml n; omega : 0 < square mass n).ne'
  have id : 2 * (triangle mass n : ℝ) = square mass n + dg mass n := by exact_mod_cast hi mass n
  field_simp; linarith

end OMA.P_oeis_a372710

theorem OMA.solution : type_of% @OMA.S_oeis_a372710.main := OMA.P_oeis_a372710.sol
