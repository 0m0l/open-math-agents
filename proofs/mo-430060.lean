import OMAStatements.S_mo_430060
import Mathlib.Algebra.Field.GeomSum

open OMA.S_mo_430060
open Filter Finset

namespace OMA.P_mo_430060

private lemma sub_exp_ne {t : ℝ} (ht : t ≠ 0) : 1 - Real.exp (-t) ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm fun h => ht (neg_eq_zero.mp ((Real.exp_eq_one_iff (x := -t)).mp h)))

private lemma todd_div {t : ℝ} (ht : t ≠ 0) :
    toddFunc t / t = 1 / (1 - Real.exp (-t)) := by
  unfold toddFunc
  field_simp [ht, sub_exp_ne ht]

private lemma punctured_ne : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, t ≠ 0 := by
  filter_upwards [show ({0} : Set ℝ)ᶜ ∈ nhdsWithin 0 {0}ᶜ from self_mem_nhdsWithin] with t ht
  simpa using ht

private lemma todd_limits :
    Tendsto toddFunc (nhdsWithin 0 {0}ᶜ) (nhds 1) ∧
    Tendsto (fun t : ℝ => (toddFunc t - 1) / t) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2 : ℝ)) := by
  let q (t : ℝ) := (Real.exp (-t) - (1 - t + t ^ 2 / 2)) / t ^ 2
  have hneg : Tendsto (fun t : ℝ => -t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using (tendsto_id (x := nhds (0 : ℝ))).neg.mono_left nhdsWithin_le_nhds
  have hq : Tendsto q (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    convert (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero.comp hneg using 1
    funext t
    simp [q, Function.comp_def, Finset.sum_range_succ, pow_two, Nat.factorial]
    ring
  let p (t : ℝ) := 1 / 2 + q t
  have hp : Tendsto p (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2 : ℝ)) := by
    simpa [p] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hq
  have hid : Tendsto id (nhdsWithin 0 {0}ᶜ) (nhds (0 : ℝ)) := nhdsWithin_le_nhds
  have hd : Tendsto (fun t => 1 - t * p t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hid.mul hp)
  have he : ∀ t : ℝ, t ≠ 0 → 1 - Real.exp (-t) = t * (1 - t * p t) := by
    intro t ht
    dsimp [p, q]
    field_simp
    ring
  have hh : ∀ t : ℝ, t ≠ 0 → toddFunc t = 1 / (1 - t * p t) := by
    intro t ht
    rw [toddFunc, he t ht, div_eq_div_iff]
    · ring
    · rw [← he t ht]
      exact sub_exp_ne ht
    · exact fun h => sub_exp_ne ht (by simp [he t ht, h])
  constructor
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).div hd one_ne_zero
    simpa using h.congr' (punctured_ne.mono fun t ht => (hh t ht).symm)
  · have h := hp.div hd one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [punctured_ne] with t ht
    have hn : 1 - t * p t ≠ 0 := fun h => sub_exp_ne ht (by simp [he t ht, h])
    change p t / (1 - t * p t) = (toddFunc t - 1) / t
    rw [hh t ht]
    field_simp [ht, hn, show 1 - p t * t ≠ 0 by rwa [mul_comm]]
    <;> ring

private lemma exp_factor (a b : ℝ) :
    Real.exp a * (1 - Real.exp (-(a - b))) = Real.exp a - Real.exp b := by
  rw [mul_sub, mul_one, ← Real.exp_add]
  congr 1
  ring

private lemma denom_det {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.projVandermonde 1 (fun i => Real.exp (x i))).det =
      Real.exp (∑ i, weylRho n i * x i) * weylDenom x := by
  rw [Matrix.det_projVandermonde, Real.exp_sum, weylDenom, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.one_apply, one_mul, ← exp_factor, Finset.prod_mul_distrib,
    Finset.prod_const, Fin.card_Ioi, weylRho, Real.exp_nat_mul]

private lemma denom_sum {n : ℕ} (x : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i, weylRho n i * x (σ i))) =
      Real.exp (∑ i, weylRho n i * x i) * weylDenom x := by
  rw [← denom_det, Matrix.det_apply']
  simp only [Matrix.projVandermonde_apply, Pi.one_apply, one_pow, one_mul, Fin.val_rev,
    weylRho, Real.exp_sum, Real.exp_nat_mul, Nat.sub_sub, Nat.add_comm 1]

private lemma denom_ne {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    weylDenom x ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_exp_ne (sub_ne_zero.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne))

private lemma local_term {n : ℕ} (μ x : Fin n → ℝ) (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin n)) :
    toddLocalizationTerm μ x σ =
      (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i, (μ i + weylRho n i) * x (σ i)) /
        (Real.exp (∑ i, weylRho n i * x i) * weylDenom x) := by
  let y : Fin n → ℝ := x ∘ σ
  have d := Matrix.det_permute σ (Matrix.projVandermonde (1 : Fin n → ℝ) (fun i => Real.exp (x i)))
  change (Matrix.projVandermonde 1 (fun i => Real.exp (y i))).det = _ at d
  rw [denom_det, denom_det] at d
  have hs : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hprod : (∏ i : Fin n, ∏ j ∈ Ioi i, toddFunc (y i - y j) / (y i - y j)) =
      (weylDenom y)⁻¹ := by
    rw [weylDenom, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [todd_div (sub_ne_zero.mpr ((hx.comp σ.injective).ne (mem_Ioi.mp hj).ne)), one_div]
  change Real.exp (∑ i, μ i * y i) *
    (∏ i : Fin n, ∏ j ∈ Ioi i, toddFunc (y i - y j) / (y i - y j)) = _
  rw [hprod]
  simp only [add_mul, Finset.sum_add_distrib, Real.exp_add]
  change Real.exp (∑ i, μ i * y i) * (weylDenom y)⁻¹ =
    _ * (Real.exp (∑ i, μ i * y i) * Real.exp (∑ i, weylRho n i * y i)) / _
  have h := congrArg ((Equiv.Perm.sign σ : ℝ) * ·) d
  simp only [← mul_assoc, hs, one_mul] at h
  rw [← h]
  have hy := denom_ne (hx.comp σ.injective)
  field_simp [hy, Real.exp_ne_zero]

private lemma rank_two (m : ℕ) (a b : ℝ) (hab : a ≠ b) :
    Real.exp ((m : ℝ) * a) * (toddFunc (a - b) / (a - b)) +
      Real.exp ((m : ℝ) * b) * (toddFunc (b - a) / (b - a)) =
      ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * a + ((m - k : ℕ) : ℝ) * b) := by
  have ha := sub_exp_ne (sub_ne_zero.mpr hab)
  have hb := sub_exp_ne (sub_ne_zero.mpr hab.symm)
  have hd := sub_ne_zero.mpr (Real.exp_injective.ne hab)
  simp_rw [Real.exp_add, Real.exp_nat_mul]
  have hg := geom₂_sum (Real.exp_injective.ne hab) (m + 1)
  rw [Nat.add_sub_cancel] at hg
  rw [hg, todd_div (sub_ne_zero.mpr hab), todd_div (sub_ne_zero.mpr hab.symm)]
  have ea : Real.exp a ^ m * (1 / (1 - Real.exp (-(a - b)))) =
      Real.exp a ^ (m + 1) / (Real.exp a - Real.exp b) := by
    rw [← exp_factor a b, pow_succ]
    field_simp [ha, Real.exp_ne_zero]
  have eb : Real.exp b ^ m * (1 / (1 - Real.exp (-(b - a)))) =
      -(Real.exp b ^ (m + 1) / (Real.exp a - Real.exp b)) := by
    rw [show Real.exp a - Real.exp b = -(Real.exp b * (1 - Real.exp (-(b - a)))) by
      rw [exp_factor]; ring, pow_succ]
    field_simp [hb, Real.exp_ne_zero]
    <;> ring
  rw [ea, eb, ← sub_eq_add_neg, sub_div]

end OMA.P_mo_430060

open OMA.P_mo_430060

theorem OMA.solution : type_of% @OMA.S_mo_430060.main := by
  refine ⟨⟨?_, todd_limits⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hn : 1 - Real.exp t ≠ 0 := by simpa using sub_exp_ne (neg_ne_zero.mpr ht)
    have h := exp_factor t 0
    simp only [sub_zero, Real.exp_zero] at h
    unfold toddFunc
    rw [neg_neg]
    field_simp [sub_exp_ne ht, hn]
    linear_combination h
  · intro n μ x hx
    refine ⟨local_term μ x hx, ?_⟩
    simp_rw [local_term μ x hx, weylCharSum, div_eq_mul_inv, Finset.sum_mul]
  · exact fun _ x => denom_sum x
  · intro n x hx
    simp_rw [local_term (fun _ => 0) x hx, zero_add, div_eq_mul_inv]
    rw [← Finset.sum_mul, denom_sum, mul_inv_cancel₀ (mul_ne_zero (Real.exp_ne_zero _) (denom_ne hx))]
  · intro m
    refine ⟨rank_two m, ?_⟩
    have hc : Continuous (fun t : ℝ => ∑ k ∈ Finset.range (m + 1),
        Real.exp ((k : ℝ) * t + ((m - k : ℕ) : ℝ) * 0)) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    have hs : Tendsto (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * t))
        (nhdsWithin 0 {0}ᶜ) (nhds ((m : ℝ) + 1)) := by simpa using h
    apply hs.congr'
    filter_upwards [punctured_ne] with t ht
    simpa using (rank_two m t 0 ht).symm
