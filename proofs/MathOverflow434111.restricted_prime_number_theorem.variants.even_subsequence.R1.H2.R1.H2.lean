import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H2_R1
import Mathlib

/-! The proper prime powers congruent to two modulo three have exponent at least three. -/


/-! # Counting composite prime powers in the residue class two modulo three -/

namespace MathOverflow434111

/-- The number of composite prime powers at most `X` that are congruent to two modulo three. -/
def exceptionalPrimePowCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n ↦ n % 3 = 2 ∧ IsPrimePow n ∧ ¬ Nat.Prime n).card

/-- The admissible bases and exponents lie in a box bounded by the cube root and binary logarithm. -/
theorem exceptionalPrimePowCount_le (X : ℕ) :
    exceptionalPrimePowCount X ≤ (Nat.nthRoot 3 X + 1) * (Nat.log 2 X + 1) := by
  let box := (Finset.range (Nat.nthRoot 3 X + 1)) ×ˢ (Finset.range (Nat.log 2 X + 1))
  let power (a : ℕ × ℕ) := a.1 ^ a.2
  have hsubset : (Finset.Icc 1 X).filter
      (fun n ↦ n % 3 = 2 ∧ IsPrimePow n ∧ ¬ Nat.Prime n) ⊆ box.image power := by
    intro n hn
    obtain ⟨hn, hmod, hpp, hnprime⟩ := Finset.mem_filter.mp hn
    have hnX := (Finset.mem_Icc.mp hn).2
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk3 : 3 ≤ k := by
      by_contra! hlt
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · exact hnprime (by simpa using hp)
      · rw [Nat.pow_mod] at hmod
        have hpmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
        rcases hpmod with h | h | h <;> norm_num [h] at hmod
    have hpRoot : p ≤ Nat.nthRoot 3 X :=
      (Nat.le_nthRoot_iff (by decide)).mpr ((Nat.pow_le_pow_right hp.pos hk3).trans hnX)
    have hkLog : k ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le k).trans hnX)
    apply Finset.mem_image.mpr
    refine ⟨(p, k), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpRoot),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hkLog)⟩
  calc
    exceptionalPrimePowCount X ≤ (box.image power).card := Finset.card_le_card hsubset
    _ ≤ box.card := Finset.card_image_le
    _ = _ := by simp [box, Finset.card_product]

/-- A real-valued bound for the same count, suitable for asymptotic estimates. -/
theorem exceptionalPrimePowCount_le_real (X : ℕ) (hX : 1 ≤ X) :
    (exceptionalPrimePowCount X : ℝ) ≤
      2 / Real.log 2 * (X : ℝ) ^ (1 / 3 : ℝ) * (Real.log (X : ℝ) + 1) := by
  have hXreal : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hroot : (Nat.nthRoot 3 X : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    have hpow : (Nat.nthRoot 3 X : ℝ) ^ 3 ≤ X := by
      exact_mod_cast Nat.pow_nthRoot_le (n := 3) (a := X) (Or.inl (by decide))
    calc
      (Nat.nthRoot 3 X : ℝ) = ((Nat.nthRoot 3 X : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hrootOne : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow hXreal (by norm_num)
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (Nat.log 2 X : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb X 2
  have hlogShift : (Nat.log 2 X : ℝ) + 1 ≤ (Real.log (X : ℝ) + 1) / Real.log 2 := by
    have hlogTwoLe := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    apply (le_div_iff₀ hlogTwo).mpr
    rw [add_mul, one_mul]
    linarith [(le_div_iff₀ hlogTwo).mp hlog]
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXreal
  calc
    (exceptionalPrimePowCount X : ℝ) ≤
        ((Nat.nthRoot 3 X : ℝ) + 1) * ((Nat.log 2 X : ℝ) + 1) := by
      exact_mod_cast exceptionalPrimePowCount_le X
    _ ≤ (2 * (X : ℝ) ^ (1 / 3 : ℝ)) * ((Real.log (X : ℝ) + 1) / Real.log 2) :=
      mul_le_mul (by linarith) hlogShift (by positivity) (by positivity)
    _ = _ := by ring

end MathOverflow434111


/-! # An eventual upper bound on the sums of the first `2 * m` primes -/

open Filter

namespace PrimeSumGrowth

-- Chebyshev's nth-prime estimate from `FiroozDensity` in `.oma/FiroozLogScale.lean`.
private theorem nth_prime_mul_log_two_le (n : ℕ) :
    (Nat.nth Nat.Prime n : ℝ) * Real.log 2 ≤
      ((n : ℝ) + 3) * Real.log (Nat.nth Nat.Prime n) := by
  let p := Nat.nth Nat.Prime n
  have hp : (2 : ℝ) ≤ p := by
    exact_mod_cast (show 2 ≤ p from (Nat.le_add_left 2 n).trans (Nat.add_two_le_nth_prime n))
  have hp_log : 0 < Real.log p := Real.log_pos (by linarith)
  have hcount : Nat.primeCounting p = n + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  have hcheb := Chebyshev.pi_ge p
  rw [hcount, Nat.cast_add, Nat.cast_one, div_le_iff₀ hp_log] at hcheb
  have hlog : Real.log ((p : ℝ) + 1) ≤ 2 * Real.log p := calc
    Real.log ((p : ℝ) + 1) ≤ Real.log ((p : ℝ) ^ 2) := by
      apply Real.log_le_log (by positivity)
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    _ = 2 * Real.log p := by simp [Real.log_pow]
  change (p : ℝ) * Real.log 2 ≤ ((n : ℝ) + 3) * Real.log p
  linarith

private theorem sum_le_mul_nth_prime (n : ℕ) :
    MathOverflow434111.S n ≤ n * Nat.nth Nat.Prime n := by
  unfold MathOverflow434111.S
  calc
    _ ≤ ∑ _k ∈ Finset.range n, Nat.nth Nat.Prime n := by
      exact Finset.sum_le_sum fun k hk =>
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Finset.mem_range.mp hk).le
    _ = _ := by simp

theorem exists_cutoff :
    ∃ T : ℕ, ∀ m ≥ T, (MathOverflow434111.S (2 * m) : ℝ) ≤ (m : ℝ) ^ ((5 : ℝ) / 2) := by
  have hlog_two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < (1 : ℝ) / 3 by norm_num)).def
    (show 0 < Real.log 2 / 10 from div_pos hlog_two (by norm_num))
  obtain ⟨A, hA⟩ := eventually_atTop.1 hsmall
  obtain ⟨N, hN⟩ := exists_nat_gt A
  refine ⟨max N 1, ?_⟩
  intro m hm
  have hmN : (N : ℝ) ≤ m := by exact_mod_cast (le_max_left N 1).trans hm
  have hm_one : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right N 1).trans hm
  let p : ℝ := Nat.nth Nat.Prime (2 * m)
  let x := 2 * p
  have hp_index : 2 * (m : ℝ) + 2 ≤ p := by
    dsimp [p]
    exact_mod_cast Nat.add_two_le_nth_prime (2 * m)
  have hp : 0 < p := by linarith
  have hx : 0 < x := by
    dsimp [x]
    positivity
  have hxA : A ≤ x := by
    dsimp [x]
    linarith
  have hlog : Real.log x ≤ (Real.log 2 / 10) * x ^ ((1 : ℝ) / 3) := by
    have h := hA x hxA
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x ^ ((1 : ℝ) / 3) by positivity)] at h
    exact (le_abs_self _).trans h
  have hcheb : p * Real.log 2 ≤ (2 * (m : ℝ) + 3) * Real.log p := by
    simpa only [p, Nat.cast_mul, Nat.cast_ofNat] using nth_prime_mul_log_two_le (2 * m)
  have hprod : x * Real.log 2 ≤ ((m : ℝ) * x ^ ((1 : ℝ) / 3)) * Real.log 2 := calc
    x * Real.log 2 ≤ 2 * (2 * (m : ℝ) + 3) * Real.log p := by
      dsimp [x]
      linarith only [hcheb]
    _ ≤ 2 * (2 * (m : ℝ) + 3) * ((Real.log 2 / 10) * x ^ ((1 : ℝ) / 3)) := by
      have hpx : p ≤ x := by
        dsimp [x]
        linarith
      exact mul_le_mul_of_nonneg_left ((Real.log_le_log hp hpx).trans hlog) (by positivity)
    _ = (2 * (2 * (m : ℝ) + 3) / 10 * x ^ ((1 : ℝ) / 3)) * Real.log 2 := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx.le _)) hlog_two.le
  have hroot : x ^ ((2 : ℝ) / 3) ≤ (m : ℝ) := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hx ((1 : ℝ) / 3))).1
    rw [← Real.rpow_add hx, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
    exact (mul_le_mul_iff_left₀ hlog_two).1 hprod
  have hx_bound : x ≤ (m : ℝ) ^ ((3 : ℝ) / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hroot
      (show 0 ≤ (3 : ℝ) / 2 by norm_num)
    rw [← Real.rpow_mul hx.le, show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one] at h
    exact h
  calc
    (MathOverflow434111.S (2 * m) : ℝ) ≤ (2 * (m : ℝ)) * p := by
      dsimp [p]
      exact_mod_cast sum_le_mul_nth_prime (2 * m)
    _ = (m : ℝ) * x := by
      dsimp [x]
      ring
    _ ≤ (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_left hx_bound (by positivity)
    _ = (m : ℝ) ^ ((5 : ℝ) / 2) := by
      have hm_pos : 0 < (m : ℝ) := by linarith
      rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one]

end PrimeSumGrowth


/-! A count of order m^(5/6) log m is negligible on the restricted prime-number scale. -/
namespace PrimeSumLoss
open Filter Asymptotics Topology

theorem negligible (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ n : ℕ in atTop, E n ≤ C * (n:ℝ)^((5:ℝ)/6) * (Real.log n + 1)) :
    E =o[atTop] (fun n : ℕ => (n:ℝ)/(2*Real.log n)) := by
  apply isLittleO_iff.mpr
  intro c hc
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/24)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hbound, hl.def (by norm_num : (0:ℝ)<1),
    (tendsto_atTop.1 ht) (4*C/c), eventually_ge_atTop 2] with n hn hlog hlarge hn2
  have hx : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp : 0 < Real.log (n:ℝ) := Real.log_pos hx
  have hpos := hx.le.trans' (by norm_num : (0:ℝ)≤1)
  change ‖Real.log (n:ℝ)‖ ≤ 1 * ‖(n:ℝ)^((1:ℝ)/24)‖ at hlog
  rw [Real.norm_eq_abs, abs_of_pos hp, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos _), one_mul] at hlog
  change 4*C/c ≤ (n:ℝ)^((1:ℝ)/12) at hlarge
  have hlarge' := (div_le_iff₀ hc).mp hlarge
  have hsmall : (1:ℝ) ≤ (n:ℝ)^((1:ℝ)/24) := Real.one_le_rpow hx.le (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg (hE n), Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/(2*Real.log n)), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (C*(n:ℝ)^((5:ℝ)/6)*(2*(n:ℝ)^((1:ℝ)/24)))*(2*(n:ℝ)^((1:ℝ)/24)) := by
      apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
      exact hn.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = (4*C)*((n:ℝ)^((5:ℝ)/6)*(n:ℝ)^((1:ℝ)/24)*(n:ℝ)^((1:ℝ)/24)) := by ring
    _ ≤ ((n:ℝ)^((1:ℝ)/12)*c)*((n:ℝ)^((5:ℝ)/6)*(n:ℝ)^((1:ℝ)/24)*(n:ℝ)^((1:ℝ)/24)) := mul_le_mul_of_nonneg_right hlarge' (by positivity)
    _ = _ := by
      rw [mul_comm ((n:ℝ)^((1:ℝ)/12)) c, mul_assoc]
      congr 1
      rw [← Real.rpow_add (by positivity : (0:ℝ)<n), ← Real.rpow_add (by positivity : (0:ℝ)<n), ← Real.rpow_add (by positivity : (0:ℝ)<n)]
      norm_num
end PrimeSumLoss


/-! Proper prime powers congruent to two modulo three give a negligible index count. -/
namespace MathOverflow434111
open Filter Asymptotics Finset
open scoped Classical

theorem even_sum_strict : StrictMono (fun k : ℕ => S (2*k)) := by
  have h : StrictMono S := strictMono_nat_of_lt_succ fun n => by
    unfold S
    rw [sum_range_succ]
    exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime n).pos
  exact fun _ _ hab => h (by omega)

theorem exceptional_card_le (m : ℕ) :
    ((Icc 1 m).filter (fun k => IsPrimePow (S (2*k)) ∧ ¬ (S (2*k)).Prime ∧ S (2*k)%3=2)).card ≤
      exceptionalPrimePowCount (S (2*m)) := by
  apply card_le_card_of_injOn (fun k => S (2*k))
  · intro k hk
    obtain ⟨hlo,hw,hp,hr⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hw.one_lt.le,even_sum_strict.monotone (mem_Icc.mp hlo).2⟩,hr,hw,hp⟩
  · exact even_sum_strict.injective.injOn

theorem exceptional_index_negligible :
    (fun m : ℕ => (((Icc 1 m).filter (fun k => IsPrimePow (S (2*k)) ∧
      ¬ (S (2*k)).Prime ∧ S (2*k)%3=2)).card : ℝ)) =o[atTop]
      (fun m : ℕ => (m:ℝ)/(2*Real.log m)) := by
  obtain ⟨T,hT⟩ := PrimeSumGrowth.exists_cutoff
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply PrimeSumLoss.negligible _ (fun _ => by positivity) (3*(2/Real.log 2)) (by positivity)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 2] with m hm hm2
  have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hX : 1 ≤ S (2*m) := (Nat.zero_le _).trans_lt (even_sum_strict (show 0 < m by omega))
  have hroot : (S (2*m):ℝ)^((1:ℝ)/3) ≤ (m:ℝ)^((5:ℝ)/6) := calc
    _ ≤ ((m:ℝ)^((5:ℝ)/2))^((1:ℝ)/3) := Real.rpow_le_rpow (by positivity) (hT m hm) (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hpos.le]; norm_num
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < S (2*m) by omega)) (hT m hm)
  rw [Real.log_rpow hpos] at hl
  have hlog : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  calc
    _ ≤ (exceptionalPrimePowCount (S (2*m)):ℝ) := by exact_mod_cast exceptional_card_le m
    _ ≤ _ := exceptionalPrimePowCount_le_real _ hX
    _ ≤ (2/Real.log 2*(m:ℝ)^((5:ℝ)/6))*(3*(Real.log m+1)) := by
      apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by ring
end MathOverflow434111

theorem OMA.solution : OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H2_R1.H2 := MathOverflow434111.exceptional_index_negligible
