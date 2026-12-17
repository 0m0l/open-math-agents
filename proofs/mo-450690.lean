import OMAStatements.S_mo_450690
import Mathlib

open MeasureTheory Real Set

namespace P450690

open OMA.S_mo_450690

abbrev St := Fin (10000 + 1)

noncomputable def a : St → Fin 1 → ℝ := fun x _ => if x = 0 then 0 else 1

noncomputable def lm : ℝ := 1000

noncomputable def E (t : ℝ) : ℝ := exp (-lm * t)

noncomputable def Zt (t : ℝ) : ℝ := 1 + 10000 * E t

theorem E_pos (t : ℝ) : 0 < E t := exp_pos _

theorem Zt_pos (t : ℝ) : 0 < Zt t := by
  unfold Zt; have := E_pos t; linarith

theorem Zt_ge (t : ℝ) : 1 ≤ Zt t := by
  unfold Zt; have := E_pos t; linarith

theorem J_eq (x : St) (w : Fin 1 → ℝ) : J a x w = (if x = 0 then 0 else 1) * w 0 := by
  simp [J, a, Fin.sum_univ_one]

theorem Z_eq (w : Fin 1 → ℝ) : Z a lm w = Zt (w 0) := by
  unfold Z
  rw [Fin.sum_univ_succ]
  simp only [J_eq, if_pos rfl, ↓reduceIte, if_true, Fin.succ_ne_zero, if_false, zero_mul, mul_zero, exp_zero,
    one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Zt E
  push_cast
  ring

theorem ent_eq (w : Fin 1 → ℝ) :
    ∑ x, gibbs a lm x w * log (gibbs a lm x w) =
      -(log (Zt (w 0)) + lm * w 0 * (10000 * E (w 0)) / Zt (w 0)) := by
  have hZp := Zt_pos (w 0)
  have hE := E_pos (w 0)
  have hz : Zt (w 0) = 1 + 10000 * E (w 0) := rfl
  have h2 : (1 + 10000 * E (w 0)) / Zt (w 0) = 1 := by rw [← hz]; exact div_self hZp.ne'
  rw [Fin.sum_univ_succ]
  simp only [gibbs, J_eq, Z_eq, if_pos rfl, ↓reduceIte, if_true, Fin.succ_ne_zero, if_false, zero_mul, mul_zero,
    exp_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hEd : exp (-lm * w 0) = E (w 0) := rfl
  rw [hEd, log_div (by norm_num) hZp.ne', log_one, log_div hE.ne' hZp.ne']
  have hlE : log (E (w 0)) = -lm * w 0 := by unfold E; rw [log_exp]
  rw [hlE]
  push_cast
  linear_combination (-log (Zt (w 0))) * h2

theorem ann_eq (w : Fin 1 → ℝ) (K : ℝ) (hK : 0 < K) :
    ∑ x, (gibbs a lm x w * (Z a lm w / K)) * log (gibbs a lm x w * (Z a lm w / K)) =
      -(log K * Zt (w 0) / K) - lm * w 0 * (10000 * E (w 0)) / K := by
  have hZp := Zt_pos (w 0)
  have hE := E_pos (w 0)
  have helper : ∀ x, gibbs a lm x w * (Z a lm w / K) = exp (-lm * J a x w) / K := by
    intro x
    unfold gibbs
    rw [Z_eq]
    field_simp
  simp_rw [helper]
  rw [Fin.sum_univ_succ]
  simp only [J_eq, if_pos rfl, ↓reduceIte, if_true, Fin.succ_ne_zero, if_false, zero_mul, mul_zero,
    exp_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hEd : exp (-lm * w 0) = E (w 0) := rfl
  rw [hEd, log_div (by norm_num) hK.ne', log_one, log_div hE.ne' hK.ne']
  have hlE : log (E (w 0)) = -lm * w 0 := by unfold E; rw [log_exp]
  rw [hlE]
  unfold Zt
  push_cast
  ring

theorem cube_int (f : ℝ → ℝ) : ∫ w in cube 1, f (w 0) = ∫ t in Icc (0 : ℝ) 1, f t := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have hc : cube 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 := by
    ext w
    simp [cube, MeasurableEquiv.funUnique, Pi.le_def, Fin.forall_fin_one]
  rw [hc]
  exact hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding f
    (Icc 0 1)

theorem E_cont : Continuous E := by unfold E; fun_prop

theorem Zt_cont : Continuous Zt := by unfold Zt; exact continuous_const.add (continuous_const.mul E_cont)

noncomputable def hf (t : ℝ) : ℝ := log (Zt t) + lm * t * (10000 * E t) / Zt t

theorem hf_cont : Continuous hf := by
  unfold hf
  refine (Zt_cont.log (fun t => (Zt_pos t).ne')).add ?_
  exact ((continuous_const.mul continuous_id).mul (continuous_const.mul E_cont)).div Zt_cont
    (fun t => (Zt_pos t).ne')

theorem exp_big (n : ℕ) : (2.718 : ℝ) ^ n ≤ exp n := by
  rw [← exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) n

theorem hf_le_A (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 40) : hf t ≤ 35 := by
  unfold hf
  have hZp := Zt_pos t
  have hE := E_pos t
  have hE1 : E t ≤ 1 := by
    unfold E; rw [exp_le_one_iff]; unfold lm; nlinarith
  have h1 : log (Zt t) ≤ 10 := by
    rw [log_le_iff_le_exp hZp]
    have := exp_big 10
    unfold Zt
    push_cast at this
    nlinarith
  have h2 : lm * t * (10000 * E t) / Zt t ≤ 25 := by
    rw [div_le_iff₀ hZp]
    unfold Zt lm
    nlinarith
  linarith

theorem hf_le_eps (t : ℝ) (ht0 : 1 / 40 ≤ t) (ht : t ≤ 1) : hf t ≤ 1 / 100 := by
  unfold hf
  have hZp := Zt_pos t
  have hZ1 := Zt_ge t
  have hE := E_pos t
  have hEs : E t ≤ exp (-25) := by
    unfold E; rw [exp_le_exp]; unfold lm; nlinarith
  have h25 : exp (-25) ≤ 1 / 10 ^ 10 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have := exp_big 25
    push_cast at this
    norm_num at this ⊢
    linarith
  have h1 : log (Zt t) ≤ 10000 * E t := by
    have := log_le_sub_one_of_pos hZp
    unfold Zt at this ⊢
    linarith
  have h2 : lm * t * (10000 * E t) / Zt t ≤ lm * t * (10000 * E t) := by
    apply div_le_self _ hZ1
    unfold lm; positivity
  have h3 : lm * t * (10000 * E t) ≤ 1000 * 10000 * E t := by
    unfold lm; nlinarith
  nlinarith

theorem intZt : ∫ t in Icc (0 : ℝ) 1, Zt t = 1 + 10 * (1 - exp (-1000)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold Zt E lm
  rw [intervalIntegral.integral_add (f := fun _ => (1 : ℝ))
    (g := fun x => 10000 * exp (-1000 * x)) intervalIntegrable_const
    ((continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => exp x) (by norm_num : (-1000 : ℝ) ≠ 0),
    integral_exp]
  simp
  ring

theorem K_ge : 6 ≤ ∫ t in Icc (0 : ℝ) 1, Zt t := by
  rw [intZt]
  have : exp (-1000) ≤ 1 / 2 := by
    have h1 : exp (-1000) ≤ exp (-1) := exp_le_exp.mpr (by norm_num)
    have h2 : exp (-1) < 1 / 2 := by
      rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
      linarith [exp_one_gt_d9]
    linarith
  linarith

end P450690

open P450690 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450690.main) := by
  intro h
  have hJ : ∀ x, ∀ w ∈ OMA.S_mo_450690.cube 1, 0 ≤ OMA.S_mo_450690.J a x w := by
    intro x w hw
    rw [J_eq]
    have : 0 ≤ w 0 := hw.1 0
    split_ifs <;> linarith
  have hmain := h St 1 a hJ lm (by unfold lm; norm_num)
  set K := ∫ t in Icc (0 : ℝ) 1, Zt t with hKdef
  have hK6 := K_ge
  have hKpos : 0 < K := by linarith
  have hKcube : ∫ v in OMA.S_mo_450690.cube 1, OMA.S_mo_450690.Z a lm v = K := by
    simp_rw [Z_eq]
    exact cube_int Zt
  -- Hq
  have hHq : OMA.S_mo_450690.Hq a lm = ∫ t in Icc (0 : ℝ) 1, hf t := by
    unfold OMA.S_mo_450690.Hq
    simp_rw [ent_eq]
    rw [cube_int (fun t => -(log (Zt t) + lm * t * (10000 * E t) / Zt t)), integral_neg, neg_neg]
    rfl
  have hHa : OMA.S_mo_450690.Ha a lm =
      ∫ t in Icc (0 : ℝ) 1, (log K * Zt t / K + lm * t * (10000 * E t) / K) := by
    unfold OMA.S_mo_450690.Ha OMA.S_mo_450690.nu
    rw [hKcube]
    simp_rw [ann_eq _ K hKpos]
    rw [cube_int (fun t => -(log K * Zt t / K) - lm * t * (10000 * E t) / K), ← integral_neg]
    congr 1
    funext t
    ring
  -- bounds
  have hHq_le : OMA.S_mo_450690.Hq a lm ≤ 9 / 10 := by
    rw [hHq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 40)
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
    have b1 : ∫ t in (0 : ℝ)..1 / 40, hf t ≤ ∫ t in (0 : ℝ)..1 / 40, (35 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hf_cont.intervalIntegrable _ _)
        intervalIntegrable_const
      intro t ht
      exact hf_le_A t ht.1 ht.2
    have b2 : ∫ t in (1 / 40 : ℝ)..1, hf t ≤ ∫ t in (1 / 40 : ℝ)..1, (1 / 100 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hf_cont.intervalIntegrable _ _)
        intervalIntegrable_const
      intro t ht
      exact hf_le_eps t ht.1 ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at b1 b2
    norm_num at b1 b2
    linarith
  have hHa_ge : 1 ≤ OMA.S_mo_450690.Ha a lm := by
    rw [hHa]
    have hint1 : IntegrableOn (fun t => log K * Zt t / K) (Icc (0 : ℝ) 1) :=
      ((continuous_const.mul Zt_cont).div_const K).integrableOn_Icc
    have hint2 : IntegrableOn (fun t => log K * Zt t / K + lm * t * (10000 * E t) / K)
        (Icc (0 : ℝ) 1) := by
      apply Continuous.integrableOn_Icc
      exact ((continuous_const.mul Zt_cont).div_const K).add
        (((continuous_const.mul continuous_id).mul (continuous_const.mul E_cont)).div_const K)
    have hmono : ∫ t in Icc (0 : ℝ) 1, log K * Zt t / K ≤
        ∫ t in Icc (0 : ℝ) 1, (log K * Zt t / K + lm * t * (10000 * E t) / K) := by
      apply setIntegral_mono_on hint1 hint2 measurableSet_Icc
      intro t ht
      have : 0 ≤ lm * t * (10000 * E t) / K := by
        have := E_pos t
        have : 0 ≤ t := ht.1
        unfold lm; positivity
      linarith
    have heq : ∫ t in Icc (0 : ℝ) 1, log K * Zt t / K = log K := by
      simp_rw [mul_div_assoc]
      rw [integral_const_mul, integral_div, ← hKdef, div_self hKpos.ne', mul_one]
    have hlog : 1 ≤ log K := by
      rw [le_log_iff_exp_le hKpos]
      linarith [exp_one_lt_d9]
    linarith
  linarith
