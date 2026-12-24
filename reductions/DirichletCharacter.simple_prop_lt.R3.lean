import FormalConjectures.Paper.RiemannZetaZeros

/-! Reduction via a dyadic second moment of zero multiplicities.

The first input identifies critical strip zeros with critical line zeros.
The second bounds the quadratic multiplicity count on the exact dyadic window.
The finite counting inequality then yields a proportion of at least 679/1000.
-/

namespace OMA.R_DirichletCharacter_simple_prop_lt_R3
open ZetaZeros Filter Asymptotics Finset

private theorem mt_threshold_lt : (3 - montgomeryTaylorConst⁻¹) / 2 < (839 : ℝ) / 1000 := by
  let u := Real.sqrt 2
  let x := 1 / u
  have hu : 0 < u := by dsimp [u]; positivity
  have hu2 : u ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx2 : x ^ 2 = 1 / 2 := by dsimp [x]; rw [div_pow, hu2]; norm_num
  have hx1 : x ≤ 1 := by nlinarith
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_le_one hx hx1
  have habs : |x| ≤ 1 := by rwa [abs_of_pos hx]
  have hc : 0 < Real.cos x := Real.cos_pos_of_le_one habs
  have hs_upper : Real.sin x ≤ (23 / 25) * x := by
    have h := (abs_le.mp (Real.sin_bound habs)).2
    rw [abs_of_pos hx,
      show x ^ 5 = x * (x ^ 2) ^ 2 by ring, show x ^ 3 = x * x ^ 2 by ring, hx2] at h
    linarith
  have hs_sq : Real.sin x ^ 2 ≤ ((23 / 25 : ℝ) * x) ^ 2 :=
    pow_le_pow_left₀ hs.le hs_upper _
  have hc_lower : (759 / 1000 : ℝ) < Real.cos x := by
    have hps := Real.sin_sq_add_cos_sq x
    rw [mul_pow, hx2] at hs_sq
    by_contra! h
    have hc_sq : Real.cos x ^ 2 ≤ (759 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hc.le h _
    linarith
  have hcot : (411 / 500 : ℝ) < x * (Real.cos x / Real.sin x) := by
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hs).mpr
    have hle := mul_le_mul_of_nonneg_left hs_upper (by norm_num : (0 : ℝ) ≤ 411 / 500)
    have hlt := mul_lt_mul_of_pos_left hc_lower hx
    nlinarith
  have heq : montgomeryTaylorConst⁻¹ = 1 / 2 + x * (Real.cos x / Real.sin x) := by
    change (u * Real.tan x / (1 + Real.tan x / u))⁻¹ =
      1 / 2 + x * (Real.cos x / Real.sin x)
    rw [inv_div]
    have htan : Real.tan x ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_ne_zero hs.ne' hc.ne'
    calc
      (1 + Real.tan x / u) / (u * Real.tan x) =
          (u * Real.tan x)⁻¹ + (u ^ 2)⁻¹ := by
            field_simp [hu.ne', htan]
      _ = 1 / 2 + x * (Real.cos x / Real.sin x) := by
          simp [hu2, Real.tan_eq_sin_div_cos, inv_div, x, one_div,
            mul_comm, add_comm]
  rw [heq]
  linarith

private theorem mt_simple_threshold :
    2 - montgomeryTaylorConst⁻¹ < (679 : ℝ) / 1000 := by
  linarith [mt_threshold_lt]

private theorem simple_count_bound {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (bound : 1000 * (∑ i ∈ s, m i ^ 2) ≤ 1321 * (∑ i ∈ s, m i)) :
    679 * (∑ i ∈ s, m i) ≤ 1000 * (s.filter (fun i => m i = 1)).card := by
  have hpoint (i : ι) : 2 * m i ≤ m i ^ 2 + (if m i = 1 then 1 else 0) := by
    by_cases h : m i = 1
    · simp [h]
    · simp only [if_neg h, add_zero]
      by_cases hz : m i = 0
      · simp [hz]
      · have hm : 2 ≤ m i := by omega
        simpa [pow_two] using Nat.mul_le_mul_right (m i) hm
  have hsum : ∑ i ∈ s, 2 * m i ≤ ∑ i ∈ s, (m i ^ 2 + (if m i = 1 then 1 else 0)) :=
    sum_le_sum (fun i _ => hpoint i)
  rw [← mul_sum, sum_add_distrib, ← sum_filter] at hsum
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at hsum
  omega

private theorem simple_prop_lt_of_eventually_679 {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (certificate : ∃ T₀ : ℝ, ∀ T ≥ T₀,
      679 * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        1000 * Ns (DirichletCharacter.LFunction χ) T (2 * T)) :
    ∃ c > 2 - montgomeryTaylorConst⁻¹, ∃ o : ℝ → ℝ,
      o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (c - o T) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        Ns (DirichletCharacter.LFunction χ) T (2 * T) := by
  obtain ⟨T₀, cert⟩ := certificate
  let c : ℝ := 679 / 1000
  let o : ℝ → ℝ := fun T => if T ≥ T₀ then 0 else c
  have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[atTop] o := by
    filter_upwards [eventually_ge_atTop T₀] with t ht
    simp [o, ht]
  have hz : (fun _ : ℝ => (0 : ℝ)) =o[atTop] (1 : ℝ → ℝ) := isLittleO_zero (1 : ℝ → ℝ) atTop
  refine ⟨c, mt_simple_threshold, o, hz.congr' heq EventuallyEq.rfl, ?_⟩
  intro T _
  by_cases ht : T ≥ T₀
  · have hon : (679 : ℝ) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        1000 * Ns (DirichletCharacter.LFunction χ) T (2 * T) := by
      exact_mod_cast cert T ht
    simp only [o, if_pos ht, sub_zero, c]
    linarith
  · simp [o, ht]

private theorem analyticOrderNatAt_eq_one_iff {f : ℂ → ℂ} {z : ℂ} :
    analyticOrderNatAt f z = 1 ↔ analyticOrderAt f z = 1 := by
  unfold analyticOrderNatAt
  constructor
  · intro hn
    have htop : analyticOrderAt f z ≠ ⊤ := by
      intro h
      rw [h, ENat.toNat_top] at hn
      contradiction
    rw [← ENat.natCast_toNat htop, hn, Nat.cast_one]
  · intro hn
    rw [hn, ENat.toNat_one]

private theorem finite_pinned_simple_bound {f : ℂ → ℂ} {T : ℝ}
    (finite : (nontrivialZeros f T (2 * T)).Finite)
    (line : ∀ z ∈ nontrivialZeros f T (2 * T), z.re = 1 / 2)
    (bound : 1000 * (∑ z ∈ finite.toFinset, (analyticOrderNatAt f z) ^ 2) ≤
      1321 * N f T (2 * T)) :
    679 * N f T (2 * T) ≤ 1000 * Ns f T (2 * T) := by
  classical
  have hn : N f T (2 * T) = ∑ z ∈ finite.toFinset, analyticOrderNatAt f z := by
    unfold N Complex.zeroCountOn
    exact finsum_mem_eq_finite_toFinset_sum _ finite
  have hns : Ns f T (2 * T) =
      (finite.toFinset.filter (fun z => analyticOrderNatAt f z = 1)).card := by
    unfold Ns
    have hsets : {z ∈ nontrivialZeros f T (2 * T) |
        z.re = 1 / 2 ∧ analyticOrderAt f z = 1} =
        ↑(finite.toFinset.filter (fun z => analyticOrderNatAt f z = 1)) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_filter, Set.Finite.mem_toFinset,
        analyticOrderNatAt_eq_one_iff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, line z h.1, h.2⟩⟩
    rw [hsets, Set.ncard_coe_finset]
  rw [hn, hns]
  rw [hn] at bound
  exact simple_count_bound _ _ bound

private theorem simple_prop_lt_of_dyadic_moment {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (line : ∀ z : ℂ, DirichletCharacter.LFunction χ z = 0 →
      0 < z.re → z.re < 1 → z.re = 1 / 2)
    (moment : ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∃ finite : (nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T)).Finite,
        1000 * (∑ z ∈ finite.toFinset, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z) ^ 2) ≤
          1321 * N (DirichletCharacter.LFunction χ) T (2 * T)) :
    ∃ c > 2 - montgomeryTaylorConst⁻¹, ∃ o : ℝ → ℝ,
      o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (c - o T) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
        Ns (DirichletCharacter.LFunction χ) T (2 * T) := by
  apply simple_prop_lt_of_eventually_679 χ
  obtain ⟨T₀, cert⟩ := moment
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨finite, bound⟩ := cert T hT
  exact finite_pinned_simple_bound finite (fun z hz => line z hz.1 hz.2.1 hz.2.2.1) bound

def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ z : ℂ, DirichletCharacter.LFunction χ z = 0 →
      0 < z.re → z.re < 1 → z.re = 1 / 2

def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ∃ finite : (nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T)).Finite,
        1000 * (∑ z ∈ finite.toFinset, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z) ^ 2) ≤
          1321 * N (DirichletCharacter.LFunction χ) T (2 * T)

theorem main :
    H1 → H2 → type_of% @DirichletCharacter.simple_prop_lt := by
  intro line moment M _ χ prim
  exact simple_prop_lt_of_dyadic_moment χ (line M χ prim) (moment M χ prim)

end OMA.R_DirichletCharacter_simple_prop_lt_R3
