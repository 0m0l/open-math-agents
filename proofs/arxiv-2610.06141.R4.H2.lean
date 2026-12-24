import OMAReductions.R_arxiv_2610_06141_R4
import Mathlib
open OMA.S_arxiv_2610_06141 Finset

private theorem truncate {ι : Type} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (limit : ∀ i, f i ≤ 1) (u : ℝ)
    (lo : 1 ≤ u) (hi : u < 2) (cap : ∑ i, f i ≤ u) :
    ∑ i, max (f i - (1-(2-u))) 0 ≤ 2-u := by
  classical
  let S := univ.filter (fun i => 1-(2-u) < f i)
  have he : ∑ i, max (f i - (1-(2-u))) 0 =
      ∑ i ∈ S, (f i - (1-(2-u))) := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  rw [he]
  by_cases small : S.card ≤ 1
  · calc
      _ ≤ ∑ _i ∈ S, (2-u) := sum_le_sum (fun i _ => by linarith [limit i])
      _ ≤ 2-u := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left (by linarith) (by exact_mod_cast small)
  · have bound : ∑ i ∈ S, f i ≤ u :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hf i)).trans cap
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    have m : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    nlinarith

theorem OMA.solution : OMA.R_arxiv_2610_06141_R4.H2 := by
  classical
  intro N V b L bp bl lb y peak budget
  let d := Module.finrank ℝ V
  have lp : 0 < L := bp.trans_le bl
  constructor
  · let x (i : Fin d) : V := ‖y i‖⁻¹ • y i
    have unit (i) : ‖x i‖ = 1 := by
      have h := bp.trans_le (peak i)
      unfold x
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h.ne']
    refine ⟨x,unit,?_⟩
    intro j
    apply truncate (fun i => |(x i).val j|) (fun i => abs_nonneg _) _
      _ ((one_le_div bp).mpr bl) ((div_lt_iff₀ bp).mpr lb)
    · apply le_trans _ (div_le_div_of_nonneg_right (budget j) bp.le)
      rw [sum_div]
      apply sum_le_sum
      intro i _
      have h := bp.trans_le (peak i)
      change |‖y i‖⁻¹ * (y i).val j| ≤ _
      rw [abs_mul,abs_of_pos (by positivity : 0 < ‖y i‖⁻¹),← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (abs_nonneg _) bp (peak i)
    · intro i
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (x i).val j).trans_eq (unit i)
  · let T : (Fin d → ℝ) →ₗ[ℝ] V :=
      { toFun := fun a => ∑ i, a i • y i
        map_add' := by intro a z; simp [add_smul,sum_add_distrib]
        map_smul' := by intro r a; simp [smul_sum,mul_smul] }
    have ht (a) : ‖T a‖ ≤ L * ‖a‖ := by
      rw [Submodule.coe_norm]
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ L * ‖a‖)).mpr
      intro j
      change ‖((∑ i, a i • y i : V).val) j‖ ≤ _
      rw [Submodule.coe_sum,Finset.sum_apply,mul_comm]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (budget j) (norm_nonneg a))
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      change ‖a i * (y i).val j‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs ((y i).val j)]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (abs_nonneg _)
    have low (a) : (2*b-L) * ‖a‖ ≤ ‖T a‖ := by
      suffices h : ‖a‖ ≤ (‖T a‖ + L * ‖a‖) / (2*b) by
        rw [le_div_iff₀ (by positivity : 0 < 2*b)] at h
        linarith
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (‖T a‖ + L * ‖a‖) / (2*b))).mpr
      intro i
      let z := fun j => if i = j then a j else - a j
      have hz : ‖z‖ ≤ ‖a‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
        intro j
        unfold z
        split <;> simpa using norm_le_pi_norm a j
      have eq : T a + T z = (2 * a i) • y i := by
        rw [← map_add]
        change ∑ j, (a j + z j) • y j = _
        rw [sum_eq_single_of_mem i (mem_univ i)]
        · simp [z,two_mul]
        · intro j _ hj
          simp [z,Ne.symm hj]
      have h := (norm_add_le (T a) (T z)).trans (add_le_add_right
        ((ht z).trans (mul_le_mul_of_nonneg_left hz lp.le)) _)
      rw [eq,norm_smul,norm_mul,Real.norm_ofNat] at h
      rw [le_div_iff₀ (by positivity : 0 < 2*b)]
      nlinarith only [h,mul_le_mul_of_nonneg_left (peak i) (norm_nonneg (a i))]
    have inj : Function.Injective T := by
      intro a z he
      have h := low (a-z)
      rw [map_sub,he,sub_self,norm_zero] at h
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right h (by linarith)) (norm_nonneg _)))
    have eqd : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ V := by simp [d]
    let E := (LinearEquiv.ofBijective T ⟨inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqd).mp inj⟩).toContinuousLinearEquiv
    have normE : ‖E.toContinuousLinearMap‖ ≤ L :=
      ContinuousLinearMap.opNorm_le_bound _ lp.le ht
    have invE : ‖E.symm.toContinuousLinearMap‖ ≤ 1 / (2*b-L) := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by have hp := sub_pos.mpr lb; positivity)
      intro v
      have h : (2*b-L)*‖E.symm v‖ ≤ ‖E (E.symm v)‖ := low _
      rw [E.apply_symm_apply] at h
      rw [one_div,← div_eq_inv_mul]
      exact (le_div_iff₀' (by linarith : 0 < 2*b-L)).mpr h
    unfold distanceToSupSpace
    refine le_trans (csInf_le ?_ ⟨E.symm,rfl⟩) ?_
    · refine ⟨0,?_⟩
      rintro _ ⟨A,rfl⟩
      positivity
    · apply (mul_le_mul invE normE (norm_nonneg E.toContinuousLinearMap) (by have hp := sub_pos.mpr lb; positivity)).trans
      rw [one_div,← div_eq_inv_mul]
