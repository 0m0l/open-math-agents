import OMAReductions.R_oeis_a005528_R2
-- Credit: @bmbernie (Codex, gpt-6.3-astra)
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# A quadratic LCM bound for Størmer numbers

This proves the upper bound in Cilleruelo's quadratic LCM theorem
(https://arxiv.org/abs/1001.3438), in the form of UlteriorAI's
LeftToSolve reduction oeis-a005528.R2.H1.

For each split prime the two roots of -1 give repeated prime factors.
After reserving one term for the LCM, their product has logarithm at
least N log N - O(N). The needed prime sum follows from a divisor
rearrangement twisted by the real character modulo four.
-/

/-! ## Repeated prime factors and the LCM -/

section
/-! The two roots of -1 modulo each split prime give repeated factors in the product. -/

namespace Stormer
open Finset

/-- One complete progression of representatives of a root in the first full blocks. -/
private def blocks (N : ℕ) {p : ℕ} (r : ZMod p) : Finset ℕ :=
  (range (N / p)).image (fun i => r.val + p * i)

private theorem blocks_card (N : ℕ) {p : ℕ} [Fact p.Prime] (r : ZMod p) :
    (blocks N r).card = N / p := by
  unfold blocks
  rw [card_image_of_injective, card_range]
  exact fun _ _ h => Nat.mul_left_cancel (Fact.out : p.Prime).pos (Nat.add_left_cancel h)

private theorem blocks_cast {N p k : ℕ} [Fact p.Prime] {r : ZMod p}
    (hk : k ∈ blocks N r) : (k : ZMod p) = r := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hk
  simp [Nat.cast_add, Nat.cast_mul]

private theorem blocks_mem {N p k : ℕ} [Fact p.Prime] {r : ZMod p}
    (hr : r ^ 2 = -1) (hk : k ∈ blocks N r) :
    k ∈ Icc 1 N ∧ p ∣ k ^ 2 + 1 := by
  have he := blocks_cast hk
  constructor
  · have hpos : k ≠ 0 := by
      rintro rfl
      rw [← he] at hr
      simp at hr
    refine mem_Icc.mpr ⟨by omega, ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have h := (Nat.mul_le_mul_left p (show i + 1 ≤ N / p from mem_range.mp hi)).trans
      (Nat.mul_div_le N p)
    rw [Nat.mul_succ] at h
    have := r.val_lt
    omega
  · rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, he, hr, neg_add_cancel]

/-- Even after deleting any one index, at least two hits per full block minus one remain. -/
private theorem prime_erase_dvd (N k p : ℕ) (hp : p.Prime) (hm : p % 4 = 1) :
    p ^ (2 * (N / p) - 1) ∣ ∏ j ∈ (Icc 1 N).erase k, (j ^ 2 + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hs : r ^ 2 = -1 := (pow_two r).trans hr.symm
  have hd : Disjoint (blocks N r) (blocks N (-r)) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    rcases (ZMod.neg_eq_self_iff r).mp ((blocks_cast hj').symm.trans (blocks_cast hj)) with h | h
    · simp [h] at hs
    · omega
  let s := blocks N r ∪ blocks N (-r)
  have hc : s.card = 2 * (N / p) := by
    rw [card_union_of_disjoint hd, blocks_card, blocks_card, two_mul]
  have ht : ∀ j ∈ s, j ∈ Icc 1 N ∧ p ∣ j ^ 2 + 1 := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact blocks_mem hs hj
    · exact blocks_mem (by rw [neg_sq, hs]) hj
  refine dvd_trans (pow_dvd_pow p (show 2 * (N / p) - 1 ≤ (s.erase k).card by
    rw [← hc]; exact pred_card_le_card_erase)) ?_
  rw [← prod_const]
  refine dvd_trans (prod_dvd_prod_of_dvd _ (fun j => j ^ 2 + 1) fun j hj =>
    (ht j (mem_erase.mp hj).2).2) ?_
  exact prod_dvd_prod_of_subset _ _ _ fun j hj =>
    mem_erase.mpr ⟨(mem_erase.mp hj).1, (ht j (mem_erase.mp hj).2).1⟩

/-- Every factor of the lcm can be set aside while retaining the divisor D. -/
private theorem reserve_lcm (s : Finset ℕ) (f : ℕ → ℕ) (D : ℕ) (hd : 0 < D)
    (h : ∀ k : ℕ, D ∣ ∏ j ∈ s.erase k, f j) :
    D * s.lcm f ∣ ∏ j ∈ s, f j := by
  have hk : ∀ k ∈ s, D * f k ∣ ∏ j ∈ s, f j := by
    intro k hk
    rw [← prod_erase_mul s f hk]
    exact Nat.mul_dvd_mul_right (h k) (f k)
  have hdvd : D ∣ ∏ j ∈ s, f j :=
    (h 0).trans (prod_dvd_prod_of_subset _ _ _ (erase_subset 0 s))
  obtain ⟨a, ha⟩ := hdvd
  rw [ha]
  refine Nat.mul_dvd_mul_left D (Finset.lcm_dvd fun k hks =>
    Nat.dvd_of_mul_dvd_mul_left hd ?_)
  rw [← ha]
  exact hk k hks

theorem finite_dvd (N : ℕ) :
    ((∏ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 4 = 1), p ^ (2 * (N / p) - 1)) *
      ((Finset.Icc 1 N).lcm (fun k => k ^ 2 + 1))) ∣ (∏ k ∈ Finset.Icc 1 N, (k ^ 2 + 1)) := by
  refine reserve_lcm _ (fun k => k ^ 2 + 1) _ (prod_pos fun p hp =>
    pow_pos (mem_filter.mp hp).2.1.pos _) fun k => ?_
  refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq hne =>
    Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes _ _ (mem_filter.mp hp).2.1
      (mem_filter.mp hq).2.1 hne)) fun p hp => ?_
  exact prime_erase_dvd N k p (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2

end Stormer
end

/-! ## Bounding the product -/

section
namespace Stormer

open Finset

/-- Bound each term by twice the square of the endpoint. -/
theorem product_upper (N : ℕ) (h : 1 ≤ N) :
    Real.log ((∏ k ∈ Finset.Icc 1 N, (k ^ 2 + 1) : ℕ) : ℝ) ≤
      (N : ℝ) * (2 * Real.log N + Real.log 2) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast h
  have hn' : (N : ℝ) ≠ 0 := by linarith
  rw [Nat.cast_prod, Real.log_prod (fun k _ => by positivity)]
  calc
    _ ≤ ∑ _k ∈ Icc 1 N, (2 * Real.log N + Real.log 2) := by
      refine sum_le_sum fun k hk => ?_
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hk).2
      have hx : ((k ^ 2 + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 * 2 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      refine (Real.log_le_log (by positivity) hx).trans ?_
      rw [Real.log_mul (pow_ne_zero _ hn') (by norm_num), Real.log_pow]
      simp
    _ = _ := by simp [Nat.card_Icc, mul_add]

end Stormer
end

/-! ## Rearranging the logarithmic divisor sum -/

section
namespace Stormer
open Finset

theorem sum_log (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, f n * Real.log n) =
      ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d * ∑ m ∈ Icc 1 (N/d), f (m*d) := by
  simp_rw [← ArithmeticFunction.vonMangoldt_sum, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2, a.1 / a.2⟩) (fun a _ => ⟨a.2 * a.1, a.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at *
    obtain ⟨⟨hn, hn'⟩, hd, _⟩ := h
    have dp := Nat.pos_of_dvd_of_pos hd hn
    have dn := Nat.le_of_dvd hn hd
    exact ⟨⟨dp, dn.trans hn'⟩, Nat.div_pos dn dp, Nat.div_le_div_right hn'⟩
  · rintro ⟨d,m⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at *
    obtain ⟨⟨hd, _⟩, hm, h⟩ := h
    have hp := Nat.mul_pos hm hd
    exact ⟨⟨hp, (Nat.le_div_iff_mul_le hd).mp h⟩, dvd_mul_left _ _, hp.ne'⟩
  · rintro ⟨n,d⟩ h
    simp only [mem_sigma, Nat.mem_divisors] at h
    simp [Nat.div_mul_cancel h.2.1]
  · rintro ⟨d,m⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp [Nat.mul_div_cancel _ h.1.1]
  · rintro ⟨n,d⟩ h
    simp only [mem_sigma, Nat.mem_divisors] at h
    simp [Nat.div_mul_cancel h.2.1, mul_comm]

end Stormer
end

/-! ## The real character modulo four -/

section
open Finset
noncomputable section
namespace Stormer

def chi (n : ℕ) : ℝ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

theorem chi_mul (m n : ℕ) : chi (m*n) = chi m * chi n := by
  unfold chi
  rw [Nat.mul_mod]
  have hm : m % 4 < 4 := Nat.mod_lt _ (by decide)
  have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases m % 4 <;> interval_cases n % 4 <;> norm_num

private def flag (n : ℕ) : ℝ := if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0

private lemma flag_diff (n : ℕ) : chi (n+1) = flag (n+1) - flag n := by
  unfold chi flag
  split_ifs <;> first | omega | norm_num

/-- The alternating partial sums lie in nested intervals of width w n. -/
private lemma bracket (w : ℕ → ℝ) (a : ℕ) (pos : ∀ n, a ≤ n → 0 ≤ w n)
    (dec : ∀ n, a ≤ n → w (n+1) ≤ w n) :
    ∃ C : ℝ, ∀ n : ℕ, a ≤ n → |(∑ m ∈ Icc 1 n, chi m * w m) - C| ≤ w n := by
  let S (n : ℕ) := ∑ m ∈ Icc 1 n, chi m * w m
  let L (n : ℕ) := S n - flag n * w n
  let U (n : ℕ) := L n + w n
  have nest (n m : ℕ) (hn : a ≤ n) (hm : n ≤ m) : L n ≤ L m ∧ U m ≤ U n := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ m hm ih =>
      have hs : S (m+1) = S m + (flag (m+1) - flag m) * w (m+1) := by
        simp only [S, sum_Icc_succ_top (show 1 ≤ m+1 by omega), flag_diff]
      have hd := dec m (hn.trans hm)
      refine ⟨ih.1.trans ?_, le_trans ?_ ih.2⟩
      all_goals
        simp only [U,L,hs]
        rcases show flag m = 0 ∨ flag m = 1 by unfold flag; split <;> simp with h|h <;>
          rw [h] <;> linarith
  have sep (n m : ℕ) (hn : a ≤ n) (hm : a ≤ m) : L n ≤ U m := by
    rcases le_total n m with h|h
    · exact (nest n m hn h).1.trans (le_add_of_nonneg_right (pos m hm))
    · exact le_trans (le_add_of_nonneg_right (pos n hn)) (nest m n hm h).2
  obtain ⟨C,hL,hU⟩ := exists_between_of_forall_le
    (s := L '' Set.Ici a) (t := U '' Set.Ici a)
    ⟨L a,a,Set.mem_Ici.mpr le_rfl,rfl⟩ ⟨U a,a,Set.mem_Ici.mpr le_rfl,rfl⟩ (by
      rintro _ ⟨n,hn,rfl⟩ _ ⟨m,hm,rfl⟩
      exact sep n m hn hm)
  refine ⟨C,fun n hn => ?_⟩
  have lo : L n ≤ C := hL ⟨n,hn,rfl⟩
  have hi : C ≤ U n := hU ⟨n,hn,rfl⟩
  change |S n - C| ≤ w n
  simp only [U,L,flag] at lo hi
  split_ifs at lo hi <;> apply abs_le.mpr <;> constructor <;> linarith [pos n hn]



theorem alternating : ∃ C B : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    |(∑ n ∈ Icc 1 N, chi n / (n : ℝ)) - C| ≤ 2 / (N : ℝ) ∧
    |∑ n ∈ Icc 1 N, chi n * Real.log n / (n : ℝ)| ≤ B := by
  obtain ⟨C,hC⟩ := bracket (fun n => 1 / (n:ℝ)) 1 (by intros; positivity) (by
    intro n hn
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast Nat.le_succ n))
  obtain ⟨D,hD⟩ := bracket (fun n => Real.log n / (n:ℝ)) 3 (by
    intro n hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) (by positivity))
    (by
      intro n hn
      have h : Real.exp 1 ≤ (n:ℝ) := Real.exp_one_lt_three.le.trans (by exact_mod_cast hn)
      exact Real.log_div_self_antitoneOn h (h.trans (by exact_mod_cast Nat.le_succ n))
        (by exact_mod_cast Nat.le_succ n))
  refine ⟨C,|D| + 1,?_,fun N hN => ⟨?_,?_⟩⟩
  · have h := hC 2 (by decide)
    rw [show Icc 1 2 = ({1,2} : Finset ℕ) by decide] at h
    norm_num [chi] at h
    linarith [(abs_le.mp h).2]
  · simpa only [← mul_div_assoc,mul_one] using (hC N hN).trans
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (by positivity))
  · by_cases hn : 3 ≤ N
    · have h := hD N hn
      simp only [← mul_div_assoc] at h
      have h1 : Real.log N / (N:ℝ) ≤ 1 := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < N)]
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < N)]
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2, le_abs_self D, neg_le_abs D]
    · interval_cases N
      · norm_num [chi]; positivity
      · rw [show Icc 1 2 = ({1,2} : Finset ℕ) by decide]
        norm_num [chi]; positivity

end Stormer
end
end

/-! ## Chebyshev bounds and the twisted sum -/

section
namespace Stormer
open Finset ArithmeticFunction

private theorem floor_half {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    (N : ℝ) ≤ 2 * (N / d : ℕ) * (d : ℝ) := by
  have h := Nat.div_add_mod N d
  have hm := Nat.mod_lt N hd
  have hq := Nat.div_pos hdN hd
  have he : N ≤ 2 * (N / d) * d := by
    have : d ≤ d * (N / d) := Nat.le_mul_of_pos_right _ hq
    nlinarith
  exact_mod_cast he

private theorem twist_term {C : ℝ}
    (hC : ∀ n : ℕ, 1 ≤ n → |(∑ m ∈ Icc 1 n, chi m / (m : ℝ)) - C| ≤ 2 / (n : ℝ))
    {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    vonMangoldt d * (∑ m ∈ Icc 1 (N / d), chi (m*d) / ((m*d : ℕ) : ℝ)) ≤
      C * (chi d * vonMangoldt d / (d : ℝ)) + 4 / (N : ℝ) * vonMangoldt d := by
  have hq := Nat.div_pos hdN hd
  have hn : 0 < N := hd.trans hdN
  have hchi : |chi d| ≤ 1 := by unfold chi; split_ifs <;> simp
  have hsum : (∑ m ∈ Icc 1 (N / d), chi (m*d) / ((m*d : ℕ) : ℝ)) =
      chi d / d * ∑ m ∈ Icc 1 (N / d), chi m / (m : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [chi_mul, Nat.cast_mul, ← mul_div_mul_comm, mul_comm (chi d), mul_comm (d : ℝ)]
  have hmain : chi d / d * ((∑ m ∈ Icc 1 (N / d), chi m / (m : ℝ)) - C) ≤ 4 / (N : ℝ) := by
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_div, Nat.abs_cast]
    refine (mul_le_mul (div_le_div_of_nonneg_right hchi (by positivity)) (hC _ hq)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [floor_half hd hdN]
  rw [hsum, ← div_mul_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_left hmain (vonMangoldt_nonneg (n := d))]

private theorem psi_aux {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ Icc 1 N, 4 / (N : ℝ) * vonMangoldt d) ≤ 4 * (Real.log 4 + 4) := by
  rw [← mul_sum]
  have h := Chebyshev.psi_le_const_mul_self (x := N) (by positivity)
  rw [Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_succ_left_eq_Ioc] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4 / N)).trans ?_
  apply le_of_eq
  field_simp

/-- Lower bound for the logarithmically weighted von Mangoldt sum twisted by
the nonprincipal character modulo four. -/
theorem twist : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    -C ≤ ∑ n ∈ Icc 1 N, chi n * vonMangoldt n / (n : ℝ) := by
  obtain ⟨C, B, hpos, h⟩ := alternating
  refine ⟨(B + 4 * (Real.log 4 + 4)) / C, fun N hN => ?_⟩
  have hconv := sum_log N (fun n => chi n / (n : ℝ))
  simp only [div_mul_eq_mul_div] at hconv
  have hl := (abs_le.mp (h N hN).2).1
  rw [hconv] at hl
  have hs := hl.trans (sum_le_sum fun d hd =>
    twist_term (fun n hn => (h n hn).1) (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
  rw [sum_add_distrib, ← mul_sum] at hs
  rw [← neg_div, div_le_iff₀ hpos]
  linarith only [hs, psi_aux hN]

end Stormer
end

/-! ## Removing higher prime powers -/

section
open Finset Real
open ArithmeticFunction hiding log id
namespace Stormer
noncomputable section

private theorem factorial_log (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log n) = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Nat.factorial_succ,
      Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]

theorem untwisted (N : ℕ) (h : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ d ∈ Icc 1 N, vonMangoldt d / (d : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast h
  have hs := sum_log N (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
    Nat.add_sub_cancel, factorial_log] at hs
  have hh := Stirling.le_log_factorial_stirling (by omega : N ≠ 0)
  have hl : (N : ℝ) * (Real.log N - 1) ≤ Real.log N.factorial := by
    linarith [Real.log_nonneg hn, Real.log_nonneg (show 1 ≤ 2 * Real.pi by
      linarith [Real.two_le_pi])]
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < N)
  refine hl.trans ?_
  rw [hs, mul_sum]
  refine sum_le_sum fun d _ => ?_
  calc
    _ ≤ vonMangoldt d * ((N : ℝ) / d) :=
      mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg
    _ = _ := by ring

private def tail (n : ℕ) : ℝ := (if n.Prime then 0 else vonMangoldt n) / n

private theorem tail_sum : Summable tail := by
  refine (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr ?_
  intro n
  simp [tail, vonMangoldt.residueClass, Set.indicator, Subsingleton.elim (n : ZMod 1) 0]

private theorem tail_pos (n : ℕ) : 0 ≤ tail n := by
  unfold tail
  split <;> simp [div_nonneg, vonMangoldt_nonneg]

def splitPrimes (N : ℕ) := (Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 4 = 1)

variable (χ : ℕ → ℝ)
variable (hc : ∀ n, χ n = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0)

include hc in
private theorem weight_le (n : ℕ) :
    vonMangoldt n / (n : ℝ) + χ n * vonMangoldt n / (n : ℝ) ≤
    (if n.Prime ∧ n % 4 = 1 then 2 * (Real.log n / n) else 0) +
    2 * tail n + (if n = 2 then Real.log 2 else 0) := by
  rw [hc]
  by_cases hp : n.Prime
  · rw [vonMangoldt_apply_prime hp]
    rcases hp.eq_two_or_odd with rfl | ho
    · norm_num [tail, Nat.prime_two]
      linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
    have h2 : n ≠ 2 := by omega
    by_cases h : n % 4 = 1
    · simp [hp, h, h2, tail]; linarith
    · have h3 : n % 4 = 3 := by omega
      simp [hp, h3, h2, tail, neg_div]
  · have h2 : n ≠ 2 := by rintro rfl; exact hp Nat.prime_two
    have ht := tail_pos n
    simp only [tail, hp, h2, false_and, if_false] at *
    split_ifs <;> simp only [one_mul, neg_mul, zero_mul, neg_div, zero_div] <;> linarith

include hc in
theorem split_lower
    (ht : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → -C ≤ ∑ n ∈ Icc 1 N, χ n * vonMangoldt n / (n : ℝ)) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
      Real.log N - K ≤ 2 * ∑ p ∈ splitPrimes N, Real.log p / p := by
  obtain ⟨C,hC⟩ := ht
  refine ⟨1 + C + 2 * (∑' n, tail n) + Real.log 2, fun N h => ?_⟩
  have hi := sum_le_sum (s := Icc 1 N) (fun n _ => weight_le χ hc n)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter,
    ← mul_sum, ← mul_sum, sum_ite_eq'] at hi
  have h2 : (if 2 ∈ Icc 1 N then Real.log 2 else 0) ≤ Real.log 2 := by
    split <;> simp [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  unfold splitPrimes
  linarith [untwisted N h, hC N h, tail_sum.sum_le_tsum (Icc 1 N) (fun n _ => tail_pos n)]

end
end Stormer
end

/-! ## The logarithm of the reserved product and the final bound -/

section
open Finset Filter
open ArithmeticFunction hiding log id
namespace Stormer

def reserve (N : ℕ) : ℕ := ∏ p ∈ splitPrimes N, p ^ (2 * (N / p) - 1)

private theorem reserve_pos (N : ℕ) : 0 < reserve N :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.1.pos _

private theorem floor_cost {p N : ℕ} (hp : p.Prime) :
    (N : ℝ) * (2 * (Real.log p / p)) ≤
      Real.log ((p ^ (2 * (N / p) - 1) : ℕ) : ℝ) + 3 * vonMangoldt p := by
  rw [Nat.cast_pow, Real.log_pow, vonMangoldt_apply_prime hp]
  have hf : (N : ℝ) / p ≤ (↑(N / p : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p), add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add hp.pos (a := N)).le
  have he : (2:ℝ) * (↑(N / p : ℕ) : ℝ) ≤ ((2 * (N / p) - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show 2 * (N / p) ≤ 2 * (N / p) - 1 + 1 by omega)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le)
  have hh : 2 * ((N : ℝ) / p) ≤ ((2 * (N / p) - 1 : ℕ) : ℝ) + 3 := by linarith
  calc
    _ = 2 * ((N : ℝ) / p) * Real.log p := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh hl).trans (by ring_nf; exact le_rfl)

private theorem reserve_bound (N : ℕ) :
    (N : ℝ) * (2 * ∑ p ∈ splitPrimes N, Real.log p / p) ≤
      Real.log (reserve N) + 3 * ((Real.log 4 + 4) * N) := by
  have hs : ∑ p ∈ splitPrimes N, vonMangoldt p ≤ (Real.log 4 + 4) * N := by
    have h := Chebyshev.psi_le_const_mul_self (x := N) (by positivity)
    rw [Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_succ_left_eq_Ioc] at h
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)).trans h
  have ht := sum_le_sum (s := splitPrimes N) fun p hp =>
    floor_cost (N := N) (mem_filter.mp hp).2.1
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum] at ht
  rw [reserve, Nat.cast_prod, Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (mem_filter.mp hp).2.1.ne_zero))]
  exact ht.trans (by gcongr)

private theorem log_lcm_le (N : ℕ) :
    Real.log (reserve N) + Real.log ((Icc 1 N).lcm (fun k => k ^ 2 + 1) : ℕ) ≤
      Real.log ((∏ k ∈ Icc 1 N, (k ^ 2 + 1) : ℕ) : ℝ) := by
  have hd := reserve_pos N
  have hl : (Icc 1 N).lcm (fun k => k ^ 2 + 1) ≠ 0 :=
    lcm_ne_zero_iff.mpr fun _ _ => by positivity
  rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul]
  apply Real.log_le_log (by positivity)
  exact Nat.cast_le.mpr (Nat.le_of_dvd (prod_pos fun _ _ => by positivity) (finite_dvd N))

/-- The upper bound requested in the Størmer number reduction R2.H1. -/
theorem lcm_upper :
    let L (N : ℕ) : ℕ := (Finset.Icc 1 N).lcm (fun k => k ^ 2 + 1)
    ∀ b : ℝ, 1 < b → ∀ᶠ N : ℕ in atTop,
      Real.log (L N) ≤ b * ((N : ℝ) * Real.log N) := by
  intro L b hb
  obtain ⟨K,hK⟩ := split_lower chi (fun _ => rfl) twist
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop
    ((K + 3 * (Real.log 4 + 4) + Real.log 2) / (b - 1)))] with N hN h
  have he := (div_le_iff₀ (sub_pos.mpr hb)).mp h
  simp only [Function.comp_apply] at he
  have hn : (0:ℝ) ≤ N := by positivity
  have hd := (mul_le_mul_of_nonneg_left (hK N hN) hn).trans (reserve_bound N)
  dsimp only [L]
  linarith only [hd, log_lcm_le N, product_upper N hN, mul_le_mul_of_nonneg_left he hn]

end Stormer
end

theorem OMA.solution : OMA.R_oeis_a005528_R2.H1 := by
  exact Stormer.lcm_upper
