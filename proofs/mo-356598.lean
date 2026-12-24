import OMAStatements.S_mo_356598
import Mathlib

/-!
# Find distribution that minimises a function of its moments (MathOverflow 356598): proof

Following the MathOverflow answers and @marcusbuffett's proof (#57074). With `x_1 = a`, the ratio exceeds `1/a` exactly when
`a x_3 > x_2^2`, and `a x_3 - x_2^2 = a ∫ x (x - x_2/a)^2 f(x) dx > 0` because the integrand is
nonnegative and vanishes only at two points. Densities uniform on `(0,h] ∪ (2a-h, 2a]` have
mean `a`, variance `V = a^2 - a h + h^2/3` and ratio `a / V`, which tends to `1/a` as `h → 0`.
-/

namespace OMA.P_mo_356598

open MeasureTheory OMA.S_mo_356598 Filter Topology

theorem pos_int {f g : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f) (hf1 : ∫ x, f x = 1)
    (hgf : ∀ x, 0 ≤ g x * f x) (hgi : Integrable fun x => g x * f x) (p q : ℝ)
    (hz : ∀ x, g x = 0 → x = p ∨ x = q) : 0 < ∫ x, g x * f x := by
  rw [integral_pos_iff_support_of_nonneg (fun x => hgf x) hgi]
  have h1 : 0 < volume (Function.support f) := by
    rw [← integral_pos_iff_support_of_nonneg (fun x => hf0 x) hfi, hf1]; exact one_pos
  have hnull : volume ({p, q} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  calc 0 < volume (Function.support f) := h1
    _ = volume (Function.support f \ {p, q}) := (measure_sdiff_null hnull).symm
    _ ≤ volume (Function.support fun x => g x * f x) := by
      apply measure_mono
      intro x hx
      simp only [Set.mem_sdiff, Function.mem_support, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢
      intro h
      rcases mul_eq_zero.mp h with h | h
      · exact hx.2 (hz x h)
      · exact hx.1 h

theorem lower (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) (hf : IsDensityWithMean a f) :
    1 / a < ratio f := by
  obtain ⟨-, hf0, hfneg, hf1, I, hm1⟩ := hf
  have I0 : Integrable f := by simpa using I 0 (by norm_num)
  -- Both strict inequalities come from the same weighted square.
  have quad (k : ℕ) (hk : k ≤ 1) (c : ℝ) :
      0 < moment f (k+2) - 2*c * moment f (k+1) + c^2 * moment f k := by
    have h₂ := I (k+2) (by omega)
    have h₁ := (I (k+1) (by omega)).const_mul (2*c)
    have h₀ := (I k (by omega)).const_mul (c^2)
    have he : (fun x => x^k * (x-c)^2 * f x) = fun x =>
        x^(k+2) * f x - 2*c * (x^(k+1) * f x) + c^2 * (x^k * f x) := by
      funext x
      ring
    have hi : Integrable (fun x => x^k * (x-c)^2 * f x) := by
      rw [he]
      exact (h₂.sub h₁).add h₀
    have hp : 0 < ∫ x, x^k * (x-c)^2 * f x := by
      apply pos_int hf0 I0 hf1 _ hi 0 c
      · intro x hx
        by_cases h : x = 0
        · exact Or.inl h
        right
        by_contra hne
        exact mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ (sub_ne_zero.mpr hne)) hx
      · intro x
        rcases le_or_gt x 0 with hx | hx
        · simp [hfneg x hx]
        · exact mul_nonneg (mul_nonneg (pow_nonneg hx.le _) (sq_nonneg _)) (hf0 x)
    erw [he, integral_add (h₂.sub h₁) h₀, integral_sub h₂ h₁, integral_const_mul,
      integral_const_mul] at hp
    exact hp
  have hm0 : moment f 0 = 1 := by simpa [moment] using hf1
  have hV : 0 < moment f 2 - a^2 := by
    have h := quad 0 (by decide) a
    rw [hm0, show 0+1 = (1:ℕ) from rfl, hm1] at h
    linarith
  have hkey : moment f 2 ^ 2 < a * moment f 3 := by
    have h := quad 1 le_rfl (moment f 2 / a)
    rw [hm1] at h
    field_simp at h
    linarith
  unfold ratio
  rw [hm1, div_lt_div_iff₀ ha (by positivity)]
  nlinarith

/-- Uniform mass `1/2` on `(0,h]` and `1/2` on `(2a-h, 2a]`. -/
noncomputable def dens (a h : ℝ) : ℝ → ℝ := fun x =>
  (Set.Ioc 0 h).indicator (fun _ => 1 / (2 * h)) x +
    (Set.Ioc (2 * a - h) (2 * a)).indicator (fun _ => 1 / (2 * h)) x

theorem ind_int (u w : ℝ) (k : ℕ) (C : ℝ) :
    Integrable ((Set.Ioc u w).indicator fun x => C * x ^ k) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self

theorem ind_integral (u w : ℝ) (huw : u ≤ w) (k : ℕ) (C : ℝ) :
    ∫ x, (Set.Ioc u w).indicator (fun x => C * x ^ k) x =
      C * ((w ^ (k + 1) - u ^ (k + 1)) / (k + 1)) := by
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le huw,
    intervalIntegral.integral_const_mul, integral_pow]

theorem dens_eq (a h : ℝ) (k : ℕ) : (fun x => x ^ k * dens a h x) =
    fun x => (Set.Ioc 0 h).indicator (fun x => 1 / (2 * h) * x ^ k) x +
      (Set.Ioc (2 * a - h) (2 * a)).indicator (fun x => 1 / (2 * h) * x ^ k) x := by
  funext x
  simp only [dens, Set.indicator_apply]
  split_ifs <;> ring

theorem dens_int (a h : ℝ) (k : ℕ) : Integrable fun x => x ^ k * dens a h x := by
  rw [dens_eq]
  exact (ind_int _ _ _ _).add (ind_int _ _ _ _)

theorem dens_moment (a h : ℝ) (hh : 0 < h) (_ha : h ≤ a) (k : ℕ) :
    ∫ x, x ^ k * dens a h x = 1 / (2 * h) * ((h ^ (k + 1) - 0 ^ (k + 1)) / (k + 1)) +
      1 / (2 * h) * (((2 * a) ^ (k + 1) - (2 * a - h) ^ (k + 1)) / (k + 1)) := by
  rw [dens_eq, integral_add (ind_int _ _ _ _) (ind_int _ _ _ _), ind_integral _ _ hh.le,
    ind_integral _ _ (by linarith)]

theorem dens_ok (a h : ℝ) (hh : 0 < h) (ha : h ≤ a) : IsDensityWithMean a (dens a h) := by
  have hm := dens_moment a h hh ha
  refine ⟨?_, ?_, ?_, ?_, fun k _ => dens_int a h k, ?_⟩
  · exact (measurable_const.indicator measurableSet_Ioc).add
      (measurable_const.indicator measurableSet_Ioc)
  · intro x
    have : 0 ≤ 1 / (2 * h) := by positivity
    simp only [dens, Set.indicator_apply]
    split_ifs <;> linarith
  · intro x hx
    simp only [dens]
    rw [Set.indicator_of_notMem, Set.indicator_of_notMem, add_zero]
    · simp only [Set.mem_Ioc, not_and, not_le]; intro h3; linarith
    · simp only [Set.mem_Ioc, not_and, not_le]; intro h3; linarith
  · have := hm 0
    simp only [pow_zero, one_mul] at this
    rw [this]; field_simp; ring
  · unfold moment
    rw [hm 1]; field_simp; ring

theorem upper (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, IsDensityWithMean a f ∧ ratio f < 1 / a + ε := by
  let V (h : ℝ) := a^2 - a*h + h^2/3
  have hc : ContinuousAt (fun h => a / V h) 0 := by
    exact continuousAt_const.div (by unfold V; fun_prop) (by simp [V, ha.ne'])
  have hlim : Filter.Tendsto (fun h => a / V h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1/a)) := by
    have h0 : a / V 0 = 1/a := by simp [V]; field_simp
    simpa only [h0] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hsmall : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), h ∈ Set.Ioo 0 a := Ioo_mem_nhdsGT ha
  obtain ⟨h, ⟨hh, hha⟩, hclose⟩ :=
    (hsmall.and (hlim.eventually_lt_const (lt_add_of_pos_right _ hε))).exists
  have hd := dens_ok a h hh hha.le
  refine ⟨dens a h, hd, ?_⟩
  have hm := dens_moment a h hh hha.le
  have hV : 0 < V h := by dsimp [V]; nlinarith [mul_pos ha (sub_pos.mpr hha)]
  suffices ratio (dens a h) = a / V h by rwa [this]
  unfold ratio
  rw [hd.2.2.2.2.2]
  have h₂ : moment (dens a h) 2 = a^2 + V h := by
    unfold moment V
    rw [hm 2]; field_simp; ring
  have h₃ : moment (dens a h) 3 = a^3 + 3*a*V h := by
    unfold moment V
    rw [hm 3]; field_simp; ring
  rw [h₂, h₃, add_sub_cancel_left]
  field_simp
  ring

end OMA.P_mo_356598

open OMA.P_mo_356598 in
theorem OMA.solution : type_of% @OMA.S_mo_356598.main := by
  intro a ha
  exact ⟨fun f hf => lower a ha f hf, fun ε hε => upper a ha ε hε⟩
