import OMAReductions.R_oeis_a156874_R1
import Mathlib

-- Credit: @Zihanbubu
-- A156874: a Vaughan decomposition on the 2p+1 side.
-- For the classical identity see e.g. H. Helfgott, arXiv:1205.5252.
namespace OMA.R_oeis_a156874_R1_H1_R1
open OMA.S_oeis_a156874 ArithmeticFunction Finset Filter
open scoped Topology Classical
noncomputable section

/-- Type I main term. Only short divisors occur: the two coefficients
are supported up to U and U^2, respectively. -/
def H1 : Prop :=
  let U (n : ℕ) := Nat.nthRoot 5 n
  let I (u m : ℕ) :=
    (∑ i ∈ m.divisors with i ≤ u, (moebius i:ℝ)*Real.log (m/i:ℕ)) -
      ∑ d ∈ m.divisors with d ≤ u^2,
        ∑ t ∈ d.divisorsAntidiagonal with t.1 ≤ u ∧ t.2 ≤ u, (moebius t.1:ℝ)*vonMangoldt t.2
  Tendsto (fun n : ℕ =>
    (∑ p ∈ Icc 1 n with Nat.Prime p, Real.log p * I (U n) (2*p+1)) / n)
    atTop (𝓝 (2*C2))

/-- Cancellation with both variables strictly larger than the cutoff.
The first weight is a truncated divisor sum. -/
def H2 : Prop :=
  let U (n : ℕ) := Nat.nthRoot 5 n
  let D (n d : ℕ) := ∑ i ∈ d.divisors with i ≤ U n, (moebius i : ℝ)
  Tendsto (fun n : ℕ =>
    (∑ p ∈ Icc 1 n with Nat.Prime p, Real.log p *
      ∑ t ∈ (2*p+1).divisorsAntidiagonal with U n < t.1 ∧ U n < t.2,
        D n t.1 * vonMangoldt t.2) / n)
    atTop (𝓝 0)

/-- The large-large term of Vaughan's identity. -/
lemma large (U : ℕ) (hU : 0 < U) (a v : ArithmeticFunction ℝ)
    (ha : ∀ i, a i = if i ≤ U then (moebius i:ℝ) else 0)
    (hv : ∀ i, v i = if i ≤ U then vonMangoldt i else 0)
    (m : ℕ) :
    ((a * (zeta : ArithmeticFunction ℝ) - 1) * (vonMangoldt - v)) m =
    ∑ t ∈ m.divisorsAntidiagonal with U < t.1 ∧ U < t.2,
      (∑ i ∈ t.1.divisors with i ≤ U, (moebius i:ℝ)) * vonMangoldt t.2 := by
  let Z : ArithmeticFunction ℝ := zeta
  have l (d : ℕ) : (a * Z) d = ∑ i ∈ d.divisors with i ≤ U, (moebius i:ℝ) := by
    rw [show (a * Z) d = ∑ i ∈ d.divisors, a i from coe_mul_zeta_apply,sum_filter]
    exact sum_congr rfl fun i _ => ha i
  have s (d : ℕ) (h : d ≤ U) : (a * Z) d = (1 : ArithmeticFunction ℝ) d := by
    let μ : ArithmeticFunction ℝ := moebius
    have e : μ * Z = 1 := coe_moebius_mul_coe_zeta
    rw [← e,show (a * Z) d = ∑ i ∈ d.divisors, a i from coe_mul_zeta_apply,
      show (μ * Z) d = ∑ i ∈ d.divisors, μ i from coe_mul_zeta_apply]
    refine sum_congr rfl fun i hi => ?_
    have b := Nat.mem_divisors.mp hi
    rw [ha,if_pos ((Nat.le_of_dvd (Nat.pos_of_ne_zero b.2) b.1).trans h)]
    rfl
  rw [ArithmeticFunction.mul_apply,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  change ((a * Z) t.1 - (1 : ArithmeticFunction ℝ) t.1) * (vonMangoldt t.2 - v t.2) = _
  by_cases b : U < t.1
  · by_cases c : U < t.2
    · have z : t.1 ≠ 1 := by omega
      rw [if_pos ⟨b,c⟩,l,one_apply_ne z,hv,if_neg (not_le.mpr c),sub_zero,sub_zero]
    · rw [if_neg (fun h => c h.2),hv,if_pos (le_of_not_gt c),sub_self,mul_zero]
  · rw [if_neg (fun h => b h.1),s _ (le_of_not_gt b),sub_self,zero_mul]

lemma tiny (U : ℕ → ℕ) (w : ∀ n : ℕ, U n = Nat.nthRoot 5 n)
    (v : ℕ → ArithmeticFunction ℝ)
    (hv : ∀ n i, v n i = if i ≤ U n then vonMangoldt i else 0) :
    Tendsto (fun n : ℕ => (∑ p ∈ Icc 1 n with Nat.Prime p,
        Real.log p * v n (2*p+1)) / n) atTop (𝓝 0) := by
  have d : Tendsto (fun n : ℕ => (Real.log n)^2 / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      OMA.R_oeis_a156874_R1.decay (show (0:ℝ)<1/2 by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ))) d
  · filter_upwards with n
    apply div_nonneg _ (Nat.cast_nonneg n)
    refine sum_nonneg fun p hp => ?_
    have a := Real.log_nonneg (show (1:ℝ) ≤ p by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1)
    rw [hv]
    apply mul_nonneg a
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have u : U n ^ 2 ≤ n := by
    by_cases e : U n = 0
    · simp [e]
    apply (Nat.pow_le_pow_right (Nat.pos_of_ne_zero e) (by decide : 2 ≤ 5)).trans
    rw [w]; exact Nat.pow_nthRoot_le (.inl (by decide))
  have t : U n ≤ n := (show U n ≤ U n ^ 2 by nlinarith).trans u
  have j : (U n:ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast u)
  have l : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  let S := (Icc 1 n).filter Nat.Prime
  let A := S.filter fun p => 2*p+1 ≤ U n
  have b : A ⊆ Icc 1 (U n) := by
    intro p hp
    obtain ⟨a1, d1⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp a1).1).1,by omega⟩
  have k : (A.card:ℝ) ≤ Real.sqrt n := by
    apply le_trans _ j
    exact_mod_cast (show A.card ≤ U n by simpa using card_le_card b)
  have sn : 0 < Real.sqrt n := by positivity
  have z : (Real.log n)^2 / Real.sqrt n = Real.sqrt n * (Real.log n)^2 / n := by
    rw [div_eq_div_iff sn.ne' (by positivity)]
    rw [mul_comm (Real.sqrt _),mul_assoc,← sq,Real.sq_sqrt (by positivity)]
  rw [z]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  simp only [hv,mul_ite,mul_zero,← sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_right k (sq_nonneg (Real.log n)))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
  obtain ⟨c,f⟩ := mem_Icc.mp (mem_filter.mp hp1).1
  rw [sq]
  exact mul_le_mul
    (Real.log_le_log (by exact_mod_cast c : (0:ℝ)<p) (by exact_mod_cast f))
    (vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hp2.trans t)))
    vonMangoldt_nonneg l


lemma short (U : ℕ) (a v : ArithmeticFunction ℝ)
    (ha : ∀ i, a i = if i ≤ U then (moebius i:ℝ) else 0)
    (hv : ∀ i, v i = if i ≤ U then vonMangoldt i else 0)
    (m : ℕ) :
    (a * ArithmeticFunction.log) m - (a * v * (zeta : ArithmeticFunction ℝ)) m =
      (∑ i ∈ m.divisors with i ≤ U, (moebius i:ℝ)*Real.log (m/i:ℕ)) -
      ∑ d ∈ m.divisors with d ≤ U^2,
        ∑ t ∈ d.divisorsAntidiagonal with t.1 ≤ U ∧ t.2 ≤ U, (moebius t.1:ℝ)*vonMangoldt t.2 := by
  apply congrArg₂ (· - ·)
  · rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
      (fun i j => a i * ArithmeticFunction.log j),sum_filter]
    refine sum_congr rfl fun d _ => ?_
    rw [ha,log_apply,ite_mul,zero_mul]
  · rw [coe_mul_zeta_apply,sum_filter]
    refine sum_congr rfl fun d _ => ?_
    rw [ArithmeticFunction.mul_apply,sum_filter]
    split
    next =>
      refine sum_congr rfl fun t _ => ?_
      rw [ha,hv]
      by_cases j : t.1 ≤ U <;> by_cases k : t.2 ≤ U <;> simp [j,k]
    next e =>
      refine sum_eq_zero fun t ht => ?_
      rw [ha,hv]
      obtain ⟨r,_⟩ := Nat.mem_divisorsAntidiagonal.mp ht
      by_cases j : t.1 ≤ U
      · have k : ¬t.2 ≤ U := fun k => e (by rw [← r,sq];exact Nat.mul_le_mul j k)
        rw [if_neg k,mul_zero]
      rw [if_neg j,zero_mul]

lemma split_weight (U : ℕ) (hU : 0 < U) (a v : ArithmeticFunction ℝ)
    (ha : ∀ i, a i = if i ≤ U then (moebius i:ℝ) else 0)
    (hv : ∀ i, v i = if i ≤ U then vonMangoldt i else 0)
    (m : ℕ) :
    vonMangoldt m =
      ((∑ i ∈ m.divisors with i ≤ U, (moebius i:ℝ)*Real.log (m/i:ℕ)) -
      ∑ d ∈ m.divisors with d ≤ U^2,
        ∑ t ∈ d.divisorsAntidiagonal with t.1 ≤ U ∧ t.2 ≤ U, (moebius t.1:ℝ)*vonMangoldt t.2) -
      (∑ t ∈ m.divisorsAntidiagonal with U < t.1 ∧ U < t.2,
        (∑ i ∈ t.1.divisors with i ≤ U, (moebius i:ℝ)) * vonMangoldt t.2) + v m := by
  let Z : ArithmeticFunction ℝ := zeta
  have e : vonMangoldt = (a * ArithmeticFunction.log - a * v * Z) -
      (a * Z - 1) * (vonMangoldt - v) + v := by
    rw [← vonMangoldt_mul_zeta]
    change vonMangoldt = a * (vonMangoldt * Z) - a * v * Z -
      (a * Z - 1) * (vonMangoldt - v) + v
    ring
  rw [← short U a v ha hv,← large U hU a v ha hv]
  exact congrArg (fun f : ArithmeticFunction ℝ => f m) e

theorem main : H1 → H2 → OMA.R_oeis_a156874_R1.H1 := by
  intro h1 h2
  let U (n : ℕ) := Nat.nthRoot 5 n
  let A (n : ℕ) : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ U n then (moebius d:ℝ) else 0, by simp⟩
  let V (n : ℕ) : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ U n then vonMangoldt d else 0, by simp⟩
  have e := tiny U (fun _ => rfl) V (fun _ _ => rfl)
  unfold H1 at h1
  unfold H2 at h2
  have r := (h1.sub h2).add e
  rw [sub_zero,add_zero] at r
  apply r.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hu : 0 < U n := by
    have u : n < (U n+1)^5 := Nat.lt_pow_nthRoot_add_one (by decide) _
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z] at u
    norm_num at u
    omega
  rw [← sub_div,← add_div,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sub,← mul_add]
  exact congrArg (fun t => Real.log p * t)
    (split_weight _ hu (A n) (V n) (fun _ => rfl) (fun _ => rfl) (2*p+1)).symm

end
end OMA.R_oeis_a156874_R1_H1_R1
