import OMAStatements.S_mo_173099
import Mathlib

open OMA.S_mo_173099

namespace MoVM173099

noncomputable def G (c x : ℝ) : ℝ :=
  (besselI0 c)⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (c * Real.cos t)

theorem cont (c : ℝ) : Continuous fun t : ℝ => Real.exp (c * Real.cos t) := by fun_prop

theorem I_pos (c : ℝ) : 0 < besselI0 c := by
  unfold besselI0
  apply mul_pos (by positivity)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (cont c).intervalIntegrable _ _
  · intro x _; positivity
  · positivity

theorem hasDeriv (c x : ℝ) :
    HasDerivAt (G c) ((besselI0 c)⁻¹ * Real.exp (c * Real.cos x)) x :=
  ((cont c).integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul _

theorem shift (c x : ℝ) : G c (x + 2 * Real.pi) = G c x + 2 * Real.pi := by
  unfold G
  rw [← intervalIntegral.integral_add_adjacent_intervals ((cont c).intervalIntegrable 0 x)
    ((cont c).intervalIntegrable x (x + 2 * Real.pi))]
  have hp : Function.Periodic (fun t : ℝ => Real.exp (c * Real.cos t)) (2 * Real.pi) := by
    intro t; simp [Real.cos_periodic t]
  rw [hp.intervalIntegral_add_eq x 0, zero_add]
  have hI := I_pos c
  have : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (c * Real.cos t) = 2 * Real.pi * besselI0 c := by
    unfold besselI0; field_simp
  rw [this, mul_add]; field_simp

theorem shift_int (c x : ℝ) (n : ℤ) : G c (x + n * (2 * Real.pi)) = G c x + n * (2 * Real.pi) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show x + (k + 1) * (2 * Real.pi) = (x + k * (2 * Real.pi)) + 2 * Real.pi by ring, shift, ih]
    ring
  | pred k ih =>
    push_cast
    have := shift c (x + (-(k : ℝ) - 1) * (2 * Real.pi))
    rw [show x + (-(k : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = x + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, ih] at this
    push_cast at this
    linarith

theorem mono (c : ℝ) : StrictMono (G c) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDeriv c x).deriv]
  have := I_pos c
  positivity

theorem gcont (c : ℝ) : Continuous (G c) :=
  continuous_iff_continuousAt.2 fun x => (hasDeriv c x).continuousAt

theorem surj (c : ℝ) : Function.Surjective (G c) := by
  intro y
  obtain ⟨n, hn⟩ := exists_nat_ge (|y| / (2 * Real.pi))
  have hpi := Real.pi_pos
  have h0 : G c 0 = 0 := by simp [G]
  have ha := shift_int c 0 (-(n : ℤ))
  have hb := shift_int c 0 (n : ℤ)
  simp only [zero_add, h0] at ha hb
  push_cast at ha hb
  have hn' : |y| ≤ n * (2 * Real.pi) := by
    rw [div_le_iff₀ (by positivity)] at hn; linarith
  have hab : -(n : ℝ) * (2 * Real.pi) ≤ n * (2 * Real.pi) := by nlinarith [abs_nonneg y]
  have hy : y ∈ Set.Icc (G c (-(n : ℝ) * (2 * Real.pi))) (G c (n * (2 * Real.pi))) := by
    rw [ha, hb]; constructor <;> [linarith [neg_abs_le y]; linarith [le_abs_self y]]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab (gcont c).continuousOn hy
  exact ⟨x, hx⟩

end MoVM173099

open MoVM173099 in
theorem OMA.solution : type_of% @OMA.S_mo_173099.main := by
  intro κ _
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (G 1) (mono 1) (surj 1) with he
  have hef : ∀ y, G 1 (e.symm y) = y := fun y => by
    have := e.apply_symm_apply y
    rwa [he, StrictMono.coe_orderIsoOfSurjective] at this
  set T : ℝ → ℝ := fun x => e.symm (G κ x) with hT
  have hGT : ∀ x, G 1 (T x) = G κ x := fun x => hef _
  have hTd : ∀ x, HasDerivAt T (((besselI0 1)⁻¹ * Real.exp (1 * Real.cos (T x)))⁻¹ *
      ((besselI0 κ)⁻¹ * Real.exp (κ * Real.cos x))) x := by
    intro x
    have hI := I_pos 1
    have h1 : HasDerivAt (fun y => e.symm y)
        ((besselI0 1)⁻¹ * Real.exp (1 * Real.cos (e.symm (G κ x))))⁻¹ (G κ x) :=
      HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hasDeriv 1 _)
        (by positivity) (Filter.Eventually.of_forall hef)
    exact h1.comp x (hasDeriv κ x)
  have hTinj : Function.Injective T := by
    intro x y h
    have := congrArg (G 1) h
    rw [hGT, hGT] at this
    exact (mono κ).injective this
  have hTsurj : Function.Surjective T := by
    intro z
    obtain ⟨x, hx⟩ := surj κ (G 1 z)
    exact ⟨x, by simp only [hT, hx]; have := e.symm_apply_apply z; rwa [he,
      StrictMono.coe_orderIsoOfSurjective] at this⟩
  have hTshift : ∀ x (n : ℤ), T (x + n * (2 * Real.pi)) = T x + n * (2 * Real.pi) := by
    intro x n
    apply (mono 1).injective
    rw [hGT, shift_int, shift_int, hGT]
  have hper : Function.Periodic (fun x => ((T x : ℝ) : AddCircle (2 * Real.pi))) (2 * Real.pi) := by
    intro x
    have := hTshift x 1
    simp only [Int.cast_one, one_mul] at this
    simp only [this, AddCircle.coe_add_period]
  refine ⟨T, fun x => (hTd x).differentiableAt, ⟨hper.lift, ⟨?_, ?_⟩, fun x => hper.lift_coe x⟩, ?_⟩
  · intro p q hpq
    induction p using QuotientAddGroup.induction_on with | H x => ?_
    induction q using QuotientAddGroup.induction_on with | H y => ?_
    have h1 : ((T x : ℝ) : AddCircle (2 * Real.pi)) = ((T y : ℝ) : AddCircle (2 * Real.pi)) := by
      have e1 := hper.lift_coe x
      have e2 := hper.lift_coe y
      exact e1.symm.trans (hpq.trans e2)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h1 ⊢
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul] at hk ⊢
    have h2 : T y = T (x + k * (2 * Real.pi)) := by rw [hTshift]; linarith
    have := hTinj h2
    linarith
  · intro p
    induction p using QuotientAddGroup.induction_on with | H z => ?_
    obtain ⟨x, hx⟩ := hTsurj z
    exact ⟨(x : AddCircle (2 * Real.pi)), by rw [hper.lift_coe, hx]⟩
  · intro x
    rw [(hTd x).deriv]
    have h1 := I_pos 1
    have h2 := I_pos κ
    rw [abs_of_pos (by positivity), one_mul]
    field_simp
