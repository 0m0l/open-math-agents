import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R3
import Mathlib

/-!
# The smoothed prime sum from two one-variable estimates

The first input concerns a cubic mean over odd moduli. The second controls
the total absolute error for primes in the single residue class -2, without
divisor weights. Switching the two finite sums and differencing the cubic
mean at the endpoints gives a lower bound for the parent smoothed sum.
Both analytic estimates remain hypotheses.
-/

namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H1_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

/-- Quadratic main term with linear remainder for the cubic cutoff. -/
def H1 : Prop :=
  ∃ A K : ℝ, 1.3202 ≤ A ∧ 0 ≤ K ∧ ∀ᶠ t : ℝ in atTop,
    |(∑ d ∈ (Icc 1 ⌊Real.exp t⌋₊).filter Odd,
      (μ d : ℝ) / d.totient * (max (t - Real.log d) 0)^3) - 3*A*t^2| ≤ K*t

/-- Dyadic distribution estimate up to the upper cutoff. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let L := Real.log x
    let e := L/2 - L^((400:ℝ)⁻¹)
    let P := (Ioc x (2*x)).filter Nat.Prime
    L^3 * (∑ d ∈ (Icc 1 ⌊Real.exp e⌋₊).filter Odd,
      |(∑ p ∈ P with d ∣ p+2, Real.log p) - (x:ℝ)/d.totient|) ≤ x

lemma mem_mods (d : ℕ) (t : ℝ) :
    d ∈ (Icc 1 ⌊Real.exp t⌋₊).filter Odd ↔ Odd d ∧ Real.log d ≤ t := by
  have aux (h : Odd d) : 0 < d := by rw [Nat.odd_iff] at h; omega
  rw [mem_filter, mem_Icc, Nat.le_floor_iff (Real.exp_pos t).le]
  constructor
  · rintro ⟨⟨_, he⟩, ho⟩
    exact ⟨ho, (Real.log_le_iff_le_exp (by exact_mod_cast aux ho)).mpr he⟩
  · rintro ⟨ho, he⟩
    exact ⟨⟨aux ho, (Real.log_le_iff_le_exp (by exact_mod_cast aux ho)).mp he⟩, ho⟩

lemma extend_cubic {t e : ℝ} (hte : t ≤ e) :
    (∑ d ∈ (Icc 1 ⌊Real.exp t⌋₊).filter Odd,
      (μ d : ℝ) / d.totient * (max (t - Real.log d) 0)^3) =
    ∑ d ∈ (Icc 1 ⌊Real.exp e⌋₊).filter Odd,
      (μ d : ℝ) / d.totient * (max (t - Real.log d) 0)^3 := by
  apply sum_subset
  · intro d hd
    rw [mem_mods] at hd ⊢
    exact ⟨hd.1, hd.2.trans hte⟩
  · intro d hd hn
    rw [mem_mods] at hd hn
    have h := lt_of_not_ge (fun h => hn ⟨hd.1, h⟩)
    rw [max_eq_right (sub_nonpos.mpr h.le)]
    simp

lemma model_sum (x : ℕ) (e w : ℝ) (hw : 0 ≤ w) :
    let C := fun t : ℝ => ∑ d ∈ (Icc 1 ⌊Real.exp t⌋₊).filter Odd,
      (μ d : ℝ) / d.totient * (max (t - Real.log d) 0)^3
    let W := fun d : ℕ => (μ d : ℝ) *
      ((max (e - Real.log d) 0)^3 - (max (e - Real.log d - w) 0)^3)
    (∑ d ∈ (Icc 1 ⌊Real.exp e⌋₊).filter Odd, W d * ((x:ℝ) / d.totient)) =
      x * (C e - C (e-w)) := by
  dsimp only
  rw [extend_cubic (sub_le_self e hw), ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [show e - w - Real.log d = e - Real.log d - w by ring]
  ring

lemma switch_sum (x : ℕ) (hx : 2 ≤ x) (e w : ℝ) (hw : 0 ≤ w) :
    let P := (Ioc x (2*x)).filter Nat.Prime
    let W := fun d : ℕ => (μ d : ℝ) *
      ((max (e - Real.log d) 0)^3 - (max (e - Real.log d - w) 0)^3)
    (∑ p ∈ P, Real.log p * (∑ d ∈ (p+2).divisors, W d)) =
      ∑ d ∈ (Icc 1 ⌊Real.exp e⌋₊).filter Odd, W d * (∑ p ∈ P with d ∣ p+2, Real.log p) := by
  intro P W
  conv_rhs =>
    arg 2
    ext d
    rw [sum_filter, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpI, hprime⟩ := mem_filter.mp hp
  have hpgt := (mem_Ioc.mp hpI).1
  have hodd : Odd (p+2) := (hprime.odd_of_ne_two (by omega)).add_even (by decide)
  rw [mul_sum]
  simp_rw [mul_ite, mul_zero, ← sum_filter]
  symm
  calc
    _ = ∑ d ∈ ((Icc 1 ⌊Real.exp e⌋₊).filter Odd).filter (fun d => d ∣ p+2), Real.log p * W d :=
      sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      apply sum_subset
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩
      · intro d hd hn
        have hdv := (Nat.mem_divisors.mp hd).1
        have h : e < Real.log d := lt_of_not_ge fun hle =>
          hn (mem_filter.mpr ⟨(mem_mods d e).mpr ⟨hodd.of_dvd_nat hdv, hle⟩, hdv⟩)
        unfold W
        rw [max_eq_right (sub_nonpos.mpr h.le),
          max_eq_right (show e - Real.log d - w ≤ 0 by linarith)]
        simp

lemma weight_bound {L e w : ℝ} (hL : 0 ≤ L) (he : e ≤ L) (hw : 0 ≤ w) (d : ℕ) :
    |(μ d : ℝ) *
      ((max (e - Real.log d) 0)^3 - (max (e - Real.log d - w) 0)^3)| ≤ L^3 := by
  have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  have h₁ : max (e - Real.log d - w) 0 ≤ max (e - Real.log d) 0 :=
    max_le_max (sub_le_self _ hw) le_rfl
  have h₂ : max (e - Real.log d) 0 ≤ L :=
    max_le ((sub_le_self _ (Real.log_natCast_nonneg d)).trans he) hL
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) h₁ 3))]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) h₁ 3)) hm).trans
    ((sub_le_self _ (by positivity)).trans (pow_le_pow_left₀ (le_max_right _ _) h₂ 3))

lemma weighted_error (S : Finset ℕ) (f g : ℕ → ℝ) {L e w X : ℝ}
    (hL : 0 ≤ L) (he : e ≤ L) (hw : 0 ≤ w)
    (h : L^3 * (∑ d ∈ S, |f d - g d|) ≤ X) :
    let W := fun d : ℕ => (μ d : ℝ) *
      ((max (e - Real.log d) 0)^3 - (max (e - Real.log d - w) 0)^3)
    (∑ d ∈ S, W d * g d) - X ≤ ∑ d ∈ S, W d * f d := by
  intro W
  rw [sub_le_comm, ← sum_sub_distrib]
  refine le_trans ?_ h
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  rw [← mul_sub, abs_sub_comm (f d)]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (weight_bound hL he hw d) (abs_nonneg _))

lemma difference_bound (C : ℝ → ℝ) {A K L e w : ℝ} (hA : 1.3202 ≤ A) (hK : 0 ≤ K)
    (hL : 1 ≤ L) (hsq : w^2 = L) (hw : 100000*(K+1) ≤ w)
    (he : L/2 - w ≤ e) (he' : e ≤ L)
    (hu : |C e - 3*A*e^2| ≤ K*e)
    (hl : |C (e-w) - 3*A*(e-w)^2| ≤ K*(e-w)) :
    1.32003 * L * (3*w) + 1 < C e - C (e-w) := by
  have hw0 : 0 ≤ w := by linarith
  have hmain : L - 3*w ≤ 2*e - w := by linarith
  have hpos : 0 ≤ L - 3*w := by nlinarith
  have hprod := mul_le_mul hA hmain hpos (by linarith : 0 ≤ A)
  have hlead := mul_le_mul_of_nonneg_right hprod hw0
  have hcost := mul_le_mul_of_nonneg_left (show e + (e-w) ≤ 2*L by linarith) hK
  have hmargin := mul_le_mul_of_nonneg_right hw (show 0 ≤ L by linarith)
  linarith only [hL, hsq, hlead, hcost, hmargin, (abs_le.mp hu).1,
    (abs_le.mp hl).2, mul_nonneg hK (show 0 ≤ L by linarith)]

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R3_H2_R3.H1 := by
  rintro ⟨A, K, hA, hK, hc⟩ hd
  obtain ⟨T, hT⟩ := eventually_atTop.1 hc
  have hlim : Tendsto (fun x : ℕ => Real.sqrt (Real.log x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hd, eventually_ge_atTop 2,
    hlim.eventually (eventually_ge_atTop (100000*(K+1))),
    hlim.eventually (eventually_ge_atTop T)] with x hx hx2 hw hwT
  let L := Real.log x
  let w := Real.sqrt L
  let e := L/2 - L^((400:ℝ)⁻¹)
  let P := (Ioc x (2*x)).filter Nat.Prime
  change 100000*(K+1) ≤ w at hw
  change T ≤ w at hwT
  have hw0 : 0 < w := by linarith
  have hsq : w^2 = L := Real.sq_sqrt (Real.log_natCast_nonneg x)
  have hL : 1 ≤ L := by nlinarith
  have he : L/2 - w ≤ e := by
    apply sub_le_sub_left
    rw [show w = L ^ ((1:ℝ)/2) from Real.sqrt_eq_rpow L]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have he' : e ≤ L := by
    have hpow := Real.rpow_nonneg (show 0 ≤ L by linarith) ((400:ℝ)⁻¹)
    unfold e
    linarith
  have hlow : T ≤ e-w := by nlinarith
  let C := fun t : ℝ => ∑ d ∈ (Icc 1 ⌊Real.exp t⌋₊).filter Odd,
    (μ d : ℝ) / d.totient * (max (t - Real.log d) 0)^3
  let W := fun d : ℕ => (μ d : ℝ) *
    ((max (e - Real.log d) 0)^3 - (max (e - Real.log d - w) 0)^3)
  have hdiff := difference_bound C hA hK hL hsq hw he he'
    (hT e (by linarith)) (hT (e-w) hlow)
  have herr := weighted_error ((Icc 1 ⌊Real.exp e⌋₊).filter Odd)
    (fun d => ∑ p ∈ P with d ∣ p+2, Real.log p)
    (fun d => (x:ℝ) / d.totient) (by linarith : 0 ≤ L) he' hw0.le (X := x) hx
  dsimp only at herr
  rw [model_sum x e w hw0.le, ← switch_sum x hx2 e w hw0.le] at herr
  change 1.32003 * ((x:ℝ)*L) <
    ∑ p ∈ P, Real.log p * ((∑ d ∈ (p+2).divisors, W d) / (3*w))
  simp_rw [← mul_div_assoc]
  rw [← sum_div, lt_div_iff₀ (by positivity : (0:ℝ) < 3*w)]
  have hxpos : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_left hdiff hxpos]) herr

end OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H1_R1
