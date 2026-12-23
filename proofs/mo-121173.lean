import OMAStatements.S_mo_121173
import Mathlib

open OMA.S_mo_121173
open Filter Set Topology
open scoped ContDiff
open Module.End

namespace OMA.P_mo_121173

lemma grad_scale {n : ℕ} (f : E n → ℝ) (c : ℝ) :
    gradient (c • f) = c • gradient f := by
  funext x
  unfold gradient
  rw [fderiv_const_smul_field]
  exact map_smul _ c _

lemma hess_scale {n : ℕ} (f : E n → ℝ) (c : ℝ) (p : E n) :
    hessian (c • f) p = c • hessian f p := by
  unfold hessian
  rw [grad_scale, fderiv_const_smul_field]
  rfl

lemma scale_stable_subset {n : ℕ} {f g : E n → ℝ} {c : ℝ}
    (hc : 0 < c) (hg : gradient g = c • gradient f) (p : E n) :
    stableSet f p ⊆ stableSet g p := by
  rintro x ⟨γ, hx, hd, ht⟩
  refine ⟨fun t => γ (c * t), ?_, ?_, ?_⟩
  · simpa using hx
  · intro t h
    have hct : c * t ∈ Ici (0 : ℝ) := mul_nonneg hc.le h
    have hdtime : HasDerivWithinAt (fun t : ℝ => c * t) c (Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt (s := Ici 0)
    have hm : MapsTo (fun t : ℝ => c * t) (Ici 0) (Ici 0) :=
      fun t ht => mul_nonneg hc.le ht
    have hcomp := (hd (c * t) hct).scomp t hdtime hm
    rw [hg, Pi.smul_apply, ← smul_neg]
    exact hcomp
  · exact ht.comp ((tendsto_const_mul_atTop_of_pos hc).2 tendsto_id)

lemma scale_eigenspace {n : ℕ} {f : E n → ℝ} {c : ℝ} (hc : c ≠ 0)
    (p : E n) (r : ℝ) :
    (hessian (c • f) p).eigenspace (c * r) = (hessian f p).eigenspace r := by
  rw [hess_scale]
  ext v
  simp only [mem_eigenspace_iff, LinearMap.smul_apply, mul_smul]
  constructor
  · intro h
    have hh := congrArg (fun w : E n => c⁻¹ • w) h
    simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_smul] using hh
  · exact fun h => congrArg (fun w : E n => c • w) h

end OMA.P_mo_121173

open OMA.P_mo_121173

theorem OMA.solution : type_of% @OMA.S_mo_121173.main := by
  intro n f hf hfin hn B hB
  classical
  let S : Set ℝ := ⋃ p ∈ criticalPoints f, {r | (hessian f p).HasEigenvalue r}
  have hS : S.Finite := hfin.biUnion fun p _ => (hessian f p).finite_hasEigenvalue
  obtain ⟨d, hd⟩ := (hS.image (fun r => B / |r|)).bddAbove
  let c := max 1 d
  have h1 : 1 ≤ c := le_max_left _ _
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one h1
  have hc0 := hc.ne'
  have hd' : d ≤ c := le_max_right _ _
  refine ⟨c • f, c, h1, hf.const_smul c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    simp [criticalPoints, grad_scale, hc0]
  · intro p
    apply Subset.antisymm
    · apply scale_stable_subset (inv_pos.2 hc)
      rw [grad_scale, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    · exact scale_stable_subset hc (grad_scale f c) p
  · intro p
    unfold morseIndex
    apply congrArg (fun s : Submodule ℝ (E n) => Module.finrank ℝ s)
    apply le_antisymm
    · apply iSup_le
      intro r
      have hneg : (r : ℝ) / c < 0 := div_neg_of_neg_of_pos r.property hc
      have heq : c * ((r : ℝ) / c) = r := by field_simp
      rw [← heq, scale_eigenspace hc0]
      exact le_iSup (fun q : {r : ℝ // r < 0} => (hessian f p).eigenspace (q : ℝ)) ⟨_, hneg⟩
    · apply iSup_le
      intro r
      have hneg : c * (r : ℝ) < 0 := mul_neg_of_pos_of_neg hc r.property
      rw [← scale_eigenspace hc0 p (r : ℝ)]
      exact le_iSup (fun q : {r : ℝ // r < 0} => (hessian (c • f) p).eigenspace (q : ℝ)) ⟨_, hneg⟩
  · exact scale_eigenspace hc0
  · intro p hp r hr
    have hp' : p ∈ criticalPoints f := by
      simpa [criticalPoints, grad_scale, hc0] using hp
    have heq : c * (r / c) = r := by field_simp
    have hr' : (hessian f p).HasEigenvalue (r / c) := by
      rwa [← heq, hasEigenvalue_iff, scale_eigenspace hc0, ← hasEigenvalue_iff] at hr
    have hne : r / c ≠ 0 := fun h => hn p hp' (h ▸ hr')
    have hmem : r / c ∈ S := mem_iUnion₂.mpr ⟨p, hp', hr'⟩
    have hbound : B / |r / c| ≤ c := le_trans (hd ⟨_, hmem, rfl⟩) hd'
    have hmul := (div_le_iff₀ (abs_pos.mpr hne)).mp hbound
    have habs : c * |r / c| = |r| := by
      calc
        c * |r / c| = |c * (r / c)| := by rw [abs_mul, abs_of_pos hc]
        _ = |r| := by rw [heq]
    rw [habs] at hmul
    exact hmul
  · intro x a ha h
    rw [grad_scale, Pi.smul_apply, real_inner_smul_right]
    exact le_trans h (le_mul_of_one_le_left (ha.trans h) h1)
