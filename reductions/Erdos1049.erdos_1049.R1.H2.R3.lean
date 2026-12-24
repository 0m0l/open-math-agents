import OMAReductions.R_Erdos1049_erdos_1049_R1
import Mathlib

/-! Rational moment enclosures for the Lambert series.

The moments of the geometric nodes give a rational functional M. An identity
(1-X)B+P²=1 expresses the series as M(B) plus a positive remainder between
M(P²) and M(P²)/(1-r). The Hankel matrix of M differs from its geometrically
rescaled copy by a rank-one matrix, giving the prescribed square-exponential
moment in H1. H2 asks for arithmetic separation of the resulting enclosures.

For related work on geometric moments and rational Lambert values see W. Cook,
Geometric Moments and Rational Lambert Values, and W. Zudilin's work on the
generalized q-logarithm. The two-sided polynomial norm and Farey test here use
the elementary geometric moments r^(k+1)/(1-r^(k+1)). -/

namespace OMA.R_Erdos1049_erdos_1049_R1_H2_R3

open Polynomial

/-- Construct a normalized rational polynomial with the exact geometric moment
at order m, and its companion polynomial for evaluating the center. -/
def H1 : Prop :=
  ∀ r : ℚ, 0 < r → r < 1 → ∀ m : ℕ,
    let M := fun T : ℚ[X] => ∑ k ∈ T.support, T.coeff k * (r^(k+1) / (1-r^(k+1)))
    ∃ P B : ℚ[X], P.natDegree ≤ m ∧ P.eval 1 = 1 ∧ (1-X)*B + P^2 = 1 ∧
      M (P^2) = r^((m+1)^2) / (1-r^((m+1)^2))

/-- At some order the entire rational moment enclosure is strictly inside a
Farey interval whose interior excludes every denominator up to the requested
height. All quantities in this condition are rational or integral. -/
def H2 : Prop :=
  ∀ t : ℚ, 1 < t → (∀ z : ℤ, t ≠ (z : ℚ)) → ∀ K : ℕ,
    let r := t⁻¹
    let M := fun T : ℚ[X] => ∑ k ∈ T.support, T.coeff k * (r^(k+1) / (1-r^(k+1)))
    ∃ m : ℕ, ∀ P B : ℚ[X], P.natDegree ≤ m → P.eval 1 = 1 →
      (1-X)*B + P^2 = 1 →
      let v := r^((m+1)^2) / (1-r^((m+1)^2))
      M (P^2) = v → ∃ a b c d : ℤ, 0 < b ∧ 0 < d ∧ b*c-a*d = 1 ∧
        (a : ℚ)/b < M B+v ∧ M B+v/(1-r) < (c : ℚ)/d ∧ (K : ℤ) < b+d

open scoped BigOperators

theorem hasSum_weighted_polynomial_eval_geometric
    (r : ℝ) (hr : 0 < r) (h1 : r < 1) (T : Polynomial ℝ) :
    HasSum (fun j : ℕ => r^(j+1) * T.eval (r^(j+1)))
      (∑ k ∈ T.support, T.coeff k * (r^(k+1) / (1-r^(k+1)))) := by
  have hg (k : ℕ) :
      HasSum (fun j : ℕ => T.coeff k * (r^(k+1))^(j+1))
        (T.coeff k * (r^(k+1) / (1-r^(k+1)))) := by
    have hq : r^(k+1) < 1 := pow_lt_one₀ hr.le h1 (by omega)
    simpa only [pow_succ', div_eq_mul_inv] using
      ((hasSum_geometric_of_lt_one (pow_nonneg hr.le (k+1)) hq).mul_left
        (r^(k+1))).mul_left (T.coeff k)
  convert hasSum_sum (s := T.support) (fun k _ => hg k) using 1
  ext j
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm, ← pow_succ', ← pow_mul, ← pow_mul, Nat.mul_comm]

lemma lambertMomentBound {r v : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (G : ℕ → ℝ) (hG : ∀ j, 0 ≤ G j) (hg : HasSum G v) :
    ∃ E : ℝ, HasSum (fun j : ℕ => G j / (1 - r ^ (j + 1))) E ∧
      v ≤ E ∧ E ≤ v / (1 - r) := by
  let f (j : ℕ) := G j / (1 - r ^ (j + 1))
  have hden (j : ℕ) : 1 - r ≤ 1 - r ^ (j + 1) := by
    have hp : r ^ (j + 1) ≤ r ^ 1 :=
      pow_le_pow_of_le_one hr.le hr1.le (by omega)
    rw [pow_one] at hp
    linarith
  have hpos (j : ℕ) : 0 < 1 - r ^ (j + 1) :=
    (sub_pos.mpr hr1).trans_le (hden j)
  have hf (j : ℕ) : 0 ≤ f j := div_nonneg (hG j) (hpos j).le
  have hlower (j : ℕ) : G j ≤ f j := by
    change G j ≤ G j / (1 - r ^ (j + 1))
    apply (le_div_iff₀ (hpos j)).mpr
    have hp := pow_nonneg hr.le (j + 1)
    nlinarith [mul_nonneg (hG j) hp]
  have hupper (j : ℕ) : f j ≤ G j / (1 - r) :=
    div_le_div_of_nonneg_left (hG j) (sub_pos.mpr hr1) (hden j)
  have hmajor : HasSum (fun j => G j / (1 - r)) (v / (1 - r)) := by
    simpa only [div_eq_mul_inv] using hg.mul_right (1 - r)⁻¹
  have hs : Summable f := Summable.of_nonneg_of_le hf hupper hmajor.summable
  refine ⟨∑' j, f j, hs.hasSum, ?_, ?_⟩
  · rw [← hg.tsum_eq]
    exact hg.summable.tsum_le_tsum hlower hs
  · rw [← hmajor.tsum_eq]
    exact hs.tsum_le_tsum hupper hmajor.summable

open Polynomial
open scoped BigOperators

lemma hasSum_lambertRatMoment (r : ℚ) (hr : 0 < r) (hr1 : r < 1)
    (T : Polynomial ℚ) :
    HasSum (fun j : ℕ => (r : ℝ) ^ (j + 1) *
      (T.map (Rat.castHom ℝ)).eval ((r : ℝ) ^ (j + 1)))
      ((∑ k ∈ T.support, T.coeff k * (r ^ (k + 1) / (1 - r ^ (k + 1))) : ℚ) : ℝ) := by
  have hpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlt : (r : ℝ) < 1 := by exact_mod_cast hr1
  have hinj : Function.Injective (Rat.castHom ℝ) := Rat.cast_injective
  convert hasSum_weighted_polynomial_eval_geometric (r : ℝ) hpos hlt
    (T.map (Rat.castHom ℝ)) using 1
  rw [support_map_of_injective _ hinj]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_sub,
    Rat.cast_one, Rat.cast_pow, coeff_map]
  rfl

theorem lambertRatMomentEnclosure (r : ℚ) (hr : 0 < r) (hr1 : r < 1)
    (B P : Polynomial ℚ) (hBP : (1 - X) * B + P ^ 2 = 1) :
    let M := fun T : Polynomial ℚ =>
      ∑ k ∈ T.support, T.coeff k * (r ^ (k + 1) / (1 - r ^ (k + 1)))
    let S := ∑' j : ℕ, (r : ℝ) ^ (j + 1) / (1 - (r : ℝ) ^ (j + 1))
    ((M B + M (P ^ 2) : ℚ) : ℝ) ≤ S ∧
    S ≤ ((M B + M (P ^ 2) / (1 - r) : ℚ) : ℝ) := by
  dsimp
  have hpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlt : (r : ℝ) < 1 := by exact_mod_cast hr1
  let G (j : ℕ) := (r : ℝ) ^ (j + 1) *
    ((P ^ 2).map (Rat.castHom ℝ)).eval ((r : ℝ) ^ (j + 1))
  have hG (j : ℕ) : 0 ≤ G j := by
    dsimp [G]
    rw [Polynomial.map_pow, eval_pow]
    exact mul_nonneg (pow_nonneg hpos.le _) (sq_nonneg _)
  obtain ⟨E, hE, hEl, hEu⟩ :=
    lambertMomentBound hpos hlt G hG (hasSum_lambertRatMoment r hr hr1 (P ^ 2))
  have hS := (hasSum_lambertRatMoment r hr hr1 B).add hE
  have hterm (j : ℕ) :
      (r : ℝ) ^ (j + 1) * (B.map (Rat.castHom ℝ)).eval ((r : ℝ) ^ (j + 1)) +
      G j / (1 - (r : ℝ) ^ (j + 1)) =
      (r : ℝ) ^ (j + 1) / (1 - (r : ℝ) ^ (j + 1)) := by
    let x := (r : ℝ) ^ (j + 1)
    have hx : 0 < 1 - x := sub_pos.mpr (pow_lt_one₀ hpos.le hlt (by omega))
    have hval := congrArg (fun T : Polynomial ℚ => (T.map (Rat.castHom ℝ)).eval x) hBP
    simp only [Polynomial.map_one, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_add, eval_one, eval_sub, eval_X, eval_mul, eval_add] at hval
    change x * (B.map (Rat.castHom ℝ)).eval x +
      (x * ((P ^ 2).map (Rat.castHom ℝ)).eval x) / (1 - x) = x / (1 - x)
    apply (eq_div_iff hx.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hx.ne']
    linear_combination x * hval
  simp only [hterm] at hS
  rw [hS.tsum_eq]
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
  exact ⟨add_le_add_right hEl _, add_le_add_right hEu _⟩

namespace Farey

/-- A rational strictly between two adjacent Farey fractions has denominator
at least the sum of the endpoint denominators. -/
theorem den_ge_of_farey_interval (a b c d : ℤ) (q : ℚ)
    (hb : 0 < b) (hd : 0 < d) (hdet : b * c - a * d = 1)
    (hlo : (a : ℝ) / b < (q : ℝ)) (hhi : (q : ℝ) < (c : ℝ) / d) :
    b + d ≤ (q.den : ℤ) := by
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hqR : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hlo hhi
  have hloZ : a * (q.den : ℤ) < q.num * b := by
    exact_mod_cast (div_lt_div_iff₀ hbR hqR).mp hlo
  have hhiZ : q.num * d < c * (q.den : ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hqR hdR).mp hhi
  have hloOne : 1 ≤ q.num * b - a * (q.den : ℤ) := by omega
  have hhiOne : 1 ≤ c * (q.den : ℤ) - q.num * d := by omega
  calc
    b + d ≤ b * (c * (q.den : ℤ) - q.num * d) +
        d * (q.num * b - a * (q.den : ℤ)) := by
      simpa using add_le_add (mul_le_mul_of_nonneg_left hhiOne hb.le)
        (mul_le_mul_of_nonneg_left hloOne hd.le)
    _ = (b * c - a * d) * (q.den : ℤ) := by ring
    _ = q.den := by rw [hdet, one_mul]

/-- Farey intervals with arbitrarily large endpoint denominator sums certify
irrationality when they strictly enclose the same real number. -/
theorem irrational_of_farey_intervals (x : ℝ)
    (h : ∀ B : ℤ, ∃ a b c d : ℤ, 0 < b ∧ 0 < d ∧ b * c - a * d = 1 ∧
      (a : ℝ) / b < x ∧ x < (c : ℝ) / d ∧ B < b + d) :
    Irrational x := by
  rintro ⟨q, rfl⟩
  obtain ⟨a, b, c, d, hb, hd, hdet, hlo, hhi, hB⟩ := h q.den
  exact (not_lt_of_ge (den_ge_of_farey_interval a b c d q hb hd hdet hlo hhi)) hB


end Farey

/- Arbitrarily large Farey brackets for irrational real numbers. -/

namespace FareyComplete

/-- Every irrational real lies strictly between Farey neighbors whose
denominator sum exceeds any prescribed natural number. -/
theorem exists_farey_bracket (x : ℝ) (hx : Irrational x) (B : ℕ) :
    ∃ a b c d : ℤ, 0 < b ∧ 0 < d ∧ c * b - a * d = 1 ∧
      (B : ℤ) < b + d ∧ (a : ℝ) / b < x ∧ x < (c : ℝ) / d := by
  induction B with
  | zero =>
    refine ⟨⌊x⌋, 1, ⌊x⌋ + 1, 1, by norm_num, by norm_num, by ring,
      by norm_num, ?_, ?_⟩
    · simpa using (lt_of_le_of_ne (Int.floor_le x) (hx.ne_int ⌊x⌋).symm)
    · rw [Int.cast_one, div_one, Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one x
  | succ B ih =>
    obtain ⟨a, b, c, d, hb, hd, hdet, hsum, hleft, hright⟩ := ih
    have hbd : 0 < b + d := by omega
    rcases lt_or_gt_of_ne ((irrational_iff_ne_rational x).mp hx (a + c) (b + d)
      hbd.ne') with hmid | hmid
    · refine ⟨a, b, a + c, b + d, hb, hbd, ?_, by omega, hleft, hmid⟩
      calc
        (a + c) * b - a * (b + d) = c * b - a * d := by ring
        _ = 1 := hdet
    · refine ⟨a + c, b + d, c, d, hbd, hd, ?_, by omega, hmid, hright⟩
      calc
        c * (b + d) - (a + c) * d = c * b - a * d := by ring
        _ = 1 := hdet

end FareyComplete

/- A common Farey bracket for all sufficiently short enclosures. -/

open Filter
open scoped Topology

namespace Necessity

/-- For an irrational center, any family of enclosures whose widths are bounded
by a sequence tending to zero eventually fits into a common Farey bracket. -/
theorem exists_common_farey_bracket (x : ℝ) (hx : Irrational x) (K : ℕ)
    (width : ℕ → ℝ) (hwidth : Tendsto width atTop (𝓝 0)) :
    ∃ m : ℕ, ∃ a b c d : ℤ, 0 < b ∧ 0 < d ∧ b * c - a * d = 1 ∧
      (K : ℤ) < b + d ∧
      ∀ L U : ℝ, L ≤ x → x ≤ U → U - L ≤ width m →
        (a : ℝ) / b < L ∧ U < (c : ℝ) / d := by
  obtain ⟨a, b, c, d, hb, hd, hdet, hsum, hl, hu⟩ :=
    FareyComplete.exists_farey_bracket x hx K
  let gap := min (x - (a : ℝ) / b) ((c : ℝ) / d - x)
  have hgap : 0 < gap := lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  have hsmall : ∀ᶠ m in atTop, width m < gap := (tendsto_order.1 hwidth).2 gap hgap
  obtain ⟨m, hm⟩ := eventually_atTop.1 hsmall
  refine ⟨m, a, b, c, d, hb, hd, ?_, hsum, ?_⟩
  · rwa [mul_comm b c]
  · intro L U hL hU hwidthm
    have hdist := hwidthm.trans_lt (hm m le_rfl)
    have hleft : gap ≤ x - (a : ℝ) / b := min_le_left _ _
    have hright : gap ≤ (c : ℝ) / d - x := min_le_right _ _
    exact ⟨by linarith, by linarith⟩

/-- The upper and lower moment corrections at square exponents have vanishing difference. -/
theorem tendsto_lambert_width (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) :
    Tendsto (fun m : ℕ =>
      let v := r ^ ((m + 1) ^ 2) / (1 - r ^ ((m + 1) ^ 2))
      v / (1 - r) - v) atTop (𝓝 0) := by
  have hindex : Tendsto (fun m : ℕ => (m + 1) ^ 2) atTop atTop := by
    refine tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n, ?_⟩)
    intro m hm
    exact hm.trans (by nlinarith [Nat.zero_le (m * m)])
  have hpow : Tendsto (fun m : ℕ => r ^ ((m + 1) ^ 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).comp hindex
  have hv : Tendsto (fun m : ℕ => r ^ ((m + 1) ^ 2) / (1 - r ^ ((m + 1) ^ 2)))
      atTop (𝓝 0) := by
    simpa [Pi.div_def] using hpow.div (tendsto_const_nhds.sub hpow)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hd := hv.div tendsto_const_nhds (sub_pos.mpr hr₁).ne'
  simpa [Pi.sub_def, Pi.div_def] using hd.sub hv

end Necessity

/-- Reindex the original positive-integer series at its reciprocal base. -/
theorem reciprocal_series (t : ℚ) (ht : 1 < t) :
    (∑' n : ℕ+, 1 / ((t : ℝ) ^ (n : ℕ) - 1)) =
      ∑' j : ℕ, ((t⁻¹ : ℚ) : ℝ) ^ (j+1) / (1-((t⁻¹ : ℚ) : ℝ) ^ (j+1)) := by
  rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ => 1 / ((t : ℝ)^k - 1))]
  apply tsum_congr
  intro j
  have htR : 1 < (t : ℝ) := by exact_mod_cast ht
  have hp : 1 < (t : ℝ)^(j+1) := one_lt_pow₀ htR (by omega)
  rw [Rat.cast_inv, inv_pow]
  field_simp

theorem main : H1 → H2 → OMA.R_Erdos1049_erdos_1049_R1.H2 := by
  intro hkernel hsep t ht hnon
  let r : ℚ := t⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hr1 : r < 1 := (inv_lt_one₀ (by linarith : 0 < t)).mpr ht
  let M := fun T : ℚ[X] => ∑ k ∈ T.support, T.coeff k * (r^(k+1)/(1-r^(k+1)))
  let S := ∑' j : ℕ, (r : ℝ)^(j+1)/(1-(r : ℝ)^(j+1))
  rw [reciprocal_series t ht]
  change Irrational S
  apply Farey.irrational_of_farey_intervals
  intro K
  obtain ⟨m, hm⟩ := hsep t ht hnon K.toNat
  obtain ⟨P, B, hdeg, hone, hBP, hnorm⟩ := hkernel r hr hr1 m
  obtain ⟨a,b,c,d,hb,hd,hdet,hl,hu,hK⟩ := hm P B hdeg hone hBP hnorm
  let v := r^((m+1)^2)/(1-r^((m+1)^2))
  change M (P^2) = v at hnorm
  change (a : ℚ)/b < M B + v at hl
  change M B + v/(1-r) < (c : ℚ)/d at hu
  have hbound := lambertRatMomentEnclosure r hr hr1 B P hBP
  change ((M B + M (P^2) : ℚ) : ℝ) ≤ S ∧ S ≤ ((M B + M (P^2)/(1-r) : ℚ) : ℝ) at hbound
  rw [hnorm] at hbound
  refine ⟨a,b,c,d,hb,hd,hdet, ?_, ?_, by omega⟩
  · exact lt_of_lt_of_le (by exact_mod_cast hl) hbound.1
  · exact lt_of_le_of_lt hbound.2 (by exact_mod_cast hu)

/-- The arithmetic certificate condition loses no irrational cases, since the
width tends to zero uniformly over all polynomials attaining the prescribed moment. -/
theorem certificates_of_irrationality (hi : OMA.R_Erdos1049_erdos_1049_R1.H2) : H2 := by
  intro t ht hn K
  let r := t⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hr1 : r < 1 := (inv_lt_one₀ (by linarith : 0 < t)).mpr ht
  let M := fun T : ℚ[X] => ∑ k ∈ T.support, T.coeff k * (r^(k+1)/(1-r^(k+1)))
  let S := ∑' j : ℕ, (r : ℝ)^(j+1)/(1-(r : ℝ)^(j+1))
  have hS : Irrational S := by
    have hx := hi t ht hn
    rw [reciprocal_series t ht] at hx
    exact hx
  obtain ⟨m,a,b,c,d,hb,hd,hdet,hK,hbr⟩ :=
    Necessity.exists_common_farey_bracket S hS K _
      (Necessity.tendsto_lambert_width (r : ℝ) (by exact_mod_cast hr) (by exact_mod_cast hr1))
  refine ⟨m, ?_⟩
  intro P B _ _ hBP
  dsimp only
  intro hv
  let v := r^((m+1)^2)/(1-r^((m+1)^2))
  change M (P^2) = v at hv
  have he := lambertRatMomentEnclosure r hr hr1 B P hBP
  change ((M B+M (P^2) : ℚ) : ℝ) ≤ S ∧ S ≤ ((M B+M (P^2)/(1-r) : ℚ) : ℝ) at he
  rw [hv] at he
  obtain ⟨hl, hu⟩ := hbr _ _ he.1 he.2 (by dsimp [v]; push_cast; linarith)
  refine ⟨a,b,c,d,hb,hd,hdet,?_,?_,hK⟩
  · change (a : ℚ)/b < M B+v
    exact_mod_cast hl
  · change M B+v/(1-r) < (c : ℚ)/d
    exact_mod_cast hu

open Polynomial
open scoped BigOperators

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem lambertFourThirdsCertificate :
    let r := (3 / 4 : ℚ)
    let M := fun T : ℚ[X] => ∑ k ∈ T.support, T.coeff k * (r^(k+1) / (1-r^(k+1)))
    ∃ P B : ℚ[X], P.natDegree ≤ 4 ∧ P.eval 1 = 1 ∧ (1-X)*B + P^2 = 1 ∧
      M (P^2) = 847288609443 / 1125052618233181 ∧
      M B = 69090017995623512283126668475564 / 10493839276327591219280830636975 ∧
      (0 : ℤ) < 12 ∧ (0 : ℤ) < 17 ∧ (12 : ℤ) * 112 - 79 * 17 = 1 ∧
      (12 : ℤ) + 17 = 29 ∧
      (79 : ℚ) / 12 < M B + M (P^2) ∧
      M B + M (P^2) / (1-r) < (112 : ℚ) / 17 := by
  dsimp only
  let P : ℚ[X] :=
    monomial 0 (61917364224 / 1440528320401) + monomial 1 (-1759416422400 / 1440528320401) +
    monomial 2 (10915085188800 / 1440528320401) +
    monomial 3 (-22857418447500 / 1440528320401) +
    monomial 4 (15080360637277 / 1440528320401)
  let B : ℚ[X] :=
    monomial 0 (2071288081884878637678625 / 2075121841877326112800801) +
    monomial 1 (2289164936779734302113825 / 2075121841877326112800801) +
    monomial 2 (-2158047820972915730628575 / 2075121841877326112800801) +
    monomial 3 (39080854651635001612091425 / 2075121841877326112800801) +
    monomial 4 (-162357137171941660002504671 / 2075121841877326112800801) +
    monomial 5 (389689470250959987609104929 / 2075121841877326112800801) +
    monomial 6 (-461978949900562746372940271 / 2075121841877326112800801) +
    monomial 7 (227417276950333565561974729 / 2075121841877326112800801)
  have hdeg : P.natDegree ≤ 4 := by dsimp [P]; compute_degree!
  have heval : P.eval 1 = 1 := by norm_num [P, eval_add, eval_monomial]
  have hid : (1-X)*B + P^2 = 1 := by
    apply Polynomial.funext
    intro x
    simp only [P, B, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_monomial]
    ring
  let M := fun T : ℚ[X] =>
    ∑ k ∈ T.support, T.coeff k * ((3/4)^(k+1) / (1-(3/4)^(k+1)))
  let w (k : ℕ) : ℚ := (3/4)^(k+1) / (1-(3/4)^(k+1))
  let L : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum (fun k : ℕ => LinearMap.mulRight ℚ (w k))
  have hmon (n : ℕ) (a : ℚ) : L (monomial n a) = a * w n := by
    change (monomial n a).sum (fun k c => c * w k) = _
    exact Polynomial.sum_monomial_index a _ (zero_mul _)
  have hv : M (P^2) = 847288609443 / 1125052618233181 := by
    change L (P^2) = _
    simp only [P, pow_two, mul_add, add_mul, monomial_mul_monomial, map_add, hmon]
    decide +kernel
  have hb : M B = 69090017995623512283126668475564 / 10493839276327591219280830636975 := by
    change L B = _
    simp only [B, map_add, hmon]
    decide +kernel
  refine ⟨P, B, hdeg, heval, hid, hv, hb, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · change (79 : ℚ) / 12 < M B + M (P^2)
    rw [hv, hb]
    norm_num
  · change M B + M (P^2) / (1 - (3/4 : ℚ)) < (112 : ℚ) / 17
    rw [hv, hb]
    norm_num

/-- The order-four enclosure at t=4/3 excludes every rational value with
reduced denominator smaller than 29. -/
theorem four_thirds_denominator (q : ℚ)
    (hq : (q : ℝ) = ∑' n : ℕ+, 1 / (((4/3 : ℚ) : ℝ)^(n : ℕ)-1)) :
    29 ≤ q.den := by
  obtain ⟨P,B,_,_,hBP,_,_,hb,hd,hdet,_,hl,hu⟩ := lambertFourThirdsCertificate
  have he := lambertRatMomentEnclosure (3/4) (by norm_num) (by norm_num) B P hBP
  rw [reciprocal_series (4/3) (by norm_num), show (4/3 : ℚ)⁻¹ = 3/4 by norm_num] at hq
  dsimp only at he
  rw [← hq] at he
  have hlo : (79 : ℝ)/12 < (q : ℝ) := by
    rw [← show ((79/12 : ℚ) : ℝ) = (79 : ℝ)/12 by norm_num]
    exact ((Rat.cast_lt (K := ℝ)).mpr hl).trans_le he.1
  have hhi : (q : ℝ) < (112 : ℝ)/17 := by
    rw [← show ((112/17 : ℚ) : ℝ) = (112 : ℝ)/17 by norm_num]
    exact he.2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr hu)
  have h := Farey.den_ge_of_farey_interval 79 12 112 17 q hb hd hdet hlo hhi
  omega

end OMA.R_Erdos1049_erdos_1049_R1_H2_R3
