import OMAStatements.S_mo_468532
import Mathlib

-- Problem: mo-468532
-- Upstream: https://mathoverflow.net/questions/468532
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


open Set Matrix ComplexConjugate OMA.S_mo_468532

namespace OMA.Aux_mo_468532

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma formula (p : V →L[ℂ] ℂ) (w v : V) :
    project p w v = v - ((p w)⁻¹ * p v) • w := rfl

lemma transfer (p q : V →L[ℂ] ℂ) (w : V) (hp : p w ≠ 0) (hq : q w ≠ 0)
    (v : V) (hv : p v = 0) :
    q (project q w v) = 0 ∧ project p w (project q w v) = v := by
  constructor
  · rw [formula, map_sub, map_smul, smul_eq_mul, mul_comm _ (q w), ← mul_assoc,
      mul_inv_cancel₀ hq, one_mul, sub_self]
  · have hw : project p w w = 0 := by simp [formula, hp]
    have h : project p w v = v := by simp [formula, hv]
    rw [formula q, map_sub, map_smul, hw, smul_zero, sub_zero, h]

end OMA.Aux_mo_468532

open OMA.Aux_mo_468532

theorem OMA.solution : type_of% @OMA.S_mo_468532.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ π u s t x P U hx hs hu he du dp
    have h := hs.eq ((dp.comp x du hu).congr he.symm (he hx).symm)
      (hasFDerivWithinAt_id x s)
    exact ⟨h, fun y => ⟨U y, DFunLike.congr_fun h y⟩⟩
  · intro V _ _ X _ p a hp ha
    obtain ⟨w, hw⟩ := ha 1
    have h₀ : p a w ≠ 0 := by rw [hw]; exact one_ne_zero
    refine ⟨{x | p x w ≠ 0}, w, isOpen_ne_fun (hp.clm_apply continuous_const)
      continuous_const, h₀, ?_, (project (p a) w).continuous.comp continuous_snd, ?_⟩
    · simp only [formula]
      have hc : Continuous (fun z : X × V => p z.1) := hp.comp continuous_fst
      exact continuous_snd.continuousOn.sub
        ((((hc.clm_apply continuous_const).continuousOn.inv₀ (fun _ hz => hz.1)).mul
          (hc.clm_apply continuous_snd).continuousOn).smul continuousOn_const)
    · intro x hx
      change p x w ≠ 0 at hx
      refine ⟨?_, transfer _ _ w h₀ hx, transfer _ _ w hx h₀⟩
      intro y
      exact ⟨(y / p x w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]⟩
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro X _ A b hA hb hdet hn
    have hc : Continuous (fun x => relative (A x) (b x)) := hA.matrix_det.div hb hn
    have h : ∀ x, relative (A x) (b x) ≠ 0 := fun x => div_ne_zero (hdet x) (hn x)
    refine ⟨hc, hc.div (Complex.continuous_conj.comp hc) ?_, fun x => ⟨h x, ?_⟩⟩
    · intro x
      simpa using h x
    · rw [doubled, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (h x))]
  · intro A B b c
    have h : relative (A * B) (b * c) = relative A b * relative B c := by
      rw [relative, det_mul, relative, relative, div_mul_div_comm]
    exact ⟨h, by rw [h, doubled, map_mul, doubled, doubled, div_mul_div_comm]⟩
  · intro B C hB
    have h (D : Matrix (Fin n) (Fin n) ℂ) : relative (fromBlocks B 0 C D) B.det = D.det := by
      rw [relative, det_fromBlocks_zero₁₂, mul_comm, mul_div_cancel_right₀ _ hB]
    refine ⟨h, ?_⟩
    intro R hR
    rw [h, ← RingHom.map_det, doubled]
    simp [hR]
