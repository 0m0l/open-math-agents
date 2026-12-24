import OMAStatements.S_mo_514833
import Mathlib
namespace OMA_H_O
open OMA.S_mo_514833

lemma mult (q : ℝ) (h0 : 0 < q) (h1 : q ≤ 1/2) :
    Multipliable (fun j : ℕ ↦ 1 - q ^ (j + 5)) := by
  have hs : Summable (fun j : ℕ ↦ q ^ (j + 5)) :=
    (summable_nat_add_iff 5).2 (summable_geometric_of_lt_one h0.le (by linarith))
  have := Real.multipliable_one_add_of_summable hs.neg
  simpa [sub_eq_add_neg] using this

lemma fin_lo (q : ℝ) (h0 : 0 < q) (h1 : q ≤ 1/2) (n : ℕ) :
    1 - q^5 * (1-q)⁻¹ + q^(n+5) * (1-q)⁻¹ ≤ ∏ j ∈ Finset.range n, (1 - q ^ (j + 5)) ∧
    ∏ j ∈ Finset.range n, (1 - q ^ (j + 5)) ≤ 1 ∧
    0 ≤ ∏ j ∈ Finset.range n, (1 - q ^ (j + 5)) := by
  have hd : (1-q)⁻¹ * (1-q) = 1 := inv_mul_cancel₀ (by linarith)
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    rw [Finset.prod_range_succ]
    have t0 : 0 < q^(n+5) := by positivity
    have t1 : q^(n+5) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e : q^(n+1+5) * (1-q)⁻¹ = q^(n+5) * (1-q)⁻¹ - q^(n+5) := by
      have : q^(n+1+5) = q^(n+5) * q := by ring
      rw [this]
      linear_combination (-q^(n+5)) * hd
    refine ⟨?_, ?_, mul_nonneg c (by linarith)⟩
    · rw [e]; nlinarith [mul_le_mul_of_nonneg_right b t0.le]
    · nlinarith [mul_nonneg c t0.le]

lemma fin_hi (q : ℝ) (h0 : 0 < q) (h1 : q ≤ 1/2) (n : ℕ) :
    ∏ j ∈ Finset.range (n+1), (1 - q ^ (j + 5)) ≤ 1 - q^5 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have t0 : 0 < q^(n+1+5) := by positivity
    nlinarith [mul_nonneg (fin_lo q h0 h1 (n+1)).2.2 t0.le]

lemma qb (p : ℕ) (hp : 2 ≤ p) : 0 < (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1/2 := by
  have : (2:ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨by positivity, ?_⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) this

lemma lo (p : ℕ) (hp : 2 ≤ p) :
    1 - 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) ≤ clmEulerProduct p := by
  obtain ⟨h0, h1⟩ := qb p hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have e : 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) = ((p:ℝ)⁻¹)^5 * (1-(p:ℝ)⁻¹)⁻¹ := by
    have a : (p:ℝ) ≠ 0 := by positivity
    have b : (p:ℝ) - 1 ≠ 0 := by linarith
    have c : 1 - (p:ℝ)⁻¹ = ((p:ℝ) - 1) / p := by field_simp
    rw [c]; field_simp
  rw [e]
  refine ge_of_tendsto' (mult _ h0 h1).hasProd.tendsto_prod_nat (fun n => ?_)
  have := (fin_lo _ h0 h1 n).1
  have h3 : 0 ≤ ((p:ℝ)⁻¹)^(n+5) * (1-(p:ℝ)⁻¹)⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.2 (by linarith))
  linarith

lemma hi (p : ℕ) (hp : 2 ≤ p) : clmEulerProduct p ≤ 1 - ((p:ℝ)⁻¹)^5 := by
  obtain ⟨h0, h1⟩ := qb p hp
  exact le_of_tendsto' ((mult _ h0 h1).hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 1))
    (fun n => fin_hi _ h0 h1 n)

lemma lo2 (p : ℕ) (hp : 2 ≤ p) : 1 - (p:ℝ)⁻¹ ≤ clmEulerProduct p := by
  refine le_trans ?_ (lo p hp)
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h4 : (p:ℝ) ≤ (p:ℝ)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have : 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) ≤ (p:ℝ)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by linarith) (by nlinarith)
  linarith

lemma grp (G : Type) [AddCommGroup G] (g₁ g₂ g₃ : G) (h : g₁ + g₂ + g₃ = 0) :
      AddSubgroup.closure ({g₁, g₂, g₃} : Set G) = AddSubgroup.closure ({g₁, g₂} : Set G) := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    have a : g₁ ∈ AddSubgroup.closure ({g₁, g₂} : Set G) := AddSubgroup.subset_closure (by simp)
    have b : g₂ ∈ AddSubgroup.closure ({g₁, g₂} : Set G) := AddSubgroup.subset_closure (by simp)
    rintro x (rfl | rfl | rfl)
    · exact a
    · exact b
    · rw [eq_neg_of_add_eq_zero_right h]
      exact neg_mem (add_mem a b)
  · apply AddSubgroup.closure_mono
    rintro x (rfl | rfl) <;> simp

lemma roots : ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      tayaPoly r₁ = 0 ∧ tayaPoly r₂ = 0 ∧ tayaPoly r₃ = 0 := by
  have hc : Continuous tayaPoly := by unfold tayaPoly; fun_prop
  obtain ⟨a, ha, ha'⟩ := intermediate_value_Ioo (by norm_num : (-20:ℝ) ≤ -10) hc.continuousOn
    (show (0:ℝ) ∈ _ by constructor <;> norm_num [tayaPoly])
  obtain ⟨b, hb, hb'⟩ := intermediate_value_Ioo' (by norm_num : (-10:ℝ) ≤ 0) hc.continuousOn
    (show (0:ℝ) ∈ _ by constructor <;> norm_num [tayaPoly])
  obtain ⟨c, hc1, hc'⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 20) hc.continuousOn
    (show (0:ℝ) ∈ _ by constructor <;> norm_num [tayaPoly])
  exact ⟨a, b, c, ha.2.trans hb.1, hb.2.trans hc1.1, ha', hb', hc'⟩

lemma z7 (x : ZMod 7) : Polynomial.eval x (tayaPolyInt.map (Int.castRingHom (ZMod 7))) ≠ 0 := by
  have h1 : (243 : ZMod 7) = 5 := by reduce_mod_char
  have h2 : (1287 : ZMod 7) = 6 := by reduce_mod_char
  have e : Polynomial.eval x (tayaPolyInt.map (Int.castRingHom (ZMod 7)))
      = x^3 - x^2 - 243 * x - 1287 := by simp [tayaPolyInt]
  rw [e, h1, h2]
  clear e h1 h2; revert x; decide

lemma d1 (y : ℤ) : (Polynomial.derivative tayaPolyInt).eval y = 3*y^2 - 2*y - 243 := by
  simp [tayaPolyInt, Polynomial.derivative_X_pow]
lemma d2 (y : ℤ) : (Polynomial.derivative tayaScaledInt).eval y = 3*(3*y^2) - 2*y - 81 := by
  simp [tayaScaledInt, Polynomial.derivative_X_pow]
lemma e1 (y : ℤ) : tayaPolyInt.eval y = y^3 - y^2 - 243*y - 1287 := by
  simp [tayaPolyInt]
lemma e2 (y : ℤ) : tayaScaledInt.eval y = 3*y^3 - y^2 - 81*y - 143 := by
  simp [tayaScaledInt]
end OMA_H_O

open OMA_H_O OMA.S_mo_514833 in
theorem OMA.solution : type_of% @OMA.S_mo_514833.main := by
  refine ⟨fun p hp => ?_, fun p₁ p₂ h1 h2 => ?_, ?_, ?_, fun G _ g₁ g₂ g₃ h => ⟨grp G g₁ g₂ g₃ h, fun x => ?_⟩,
    by norm_num, roots, z7, ?_, fun y => ?_, ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := qb p hp
    refine ⟨mult _ h0 h1, lo p hp, ?_, ?_⟩
    · linarith [lo2 p hp]
    · have := hi p hp
      have : 0 < ((p:ℝ)⁻¹)^5 := by positivity
      linarith
  · refine (hi p₁ h1).trans_lt (lt_of_lt_of_le ?_ (lo p₂ (by omega)))
    have a : (2:ℝ) ≤ p₁ := by exact_mod_cast h1
    have b : (p₁:ℝ) + 1 ≤ p₂ := by exact_mod_cast h2
    have c : (p₁:ℝ)^4 < (p₂:ℝ)^4 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    have d : 1 / ((p₂ : ℝ) ^ 4 * ((p₂ : ℝ) - 1)) < ((p₁:ℝ)⁻¹)^5 := by
      rw [inv_pow, one_div]
      apply inv_strictAnti₀ (by positivity)
      have : (p₂:ℝ)^4 * p₁ ≤ (p₂:ℝ)^4 * (p₂ - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    linarith
  · have := lo 5 (by norm_num)
    norm_num at this ⊢
    linarith
  · have h : Filter.Tendsto (fun p : ℕ => 1 - (p:ℝ)⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with p hp using lo2 p hp
    · filter_upwards [Filter.eventually_ge_atTop 2] with p hp
      have := hi p hp
      have : 0 ≤ ((p:ℝ)⁻¹)^5 := by positivity
      linarith
  · rw [← grp G g₁ g₂ g₃ h]
    exact QuotientAddGroup.eq_zero_iff x
  · rw [e1, d1]; norm_num
  · rw [e1, e2]; ring
  · rw [e2, d2]; norm_num
  · rw [e2, d2]; norm_num
