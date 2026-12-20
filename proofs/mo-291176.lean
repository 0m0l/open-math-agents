import OMAStatements.S_mo_291176
import Mathlib

-- Problem: mo-291176
-- Upstream: https://mathoverflow.net/questions/291176
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


open MeasureTheory OMA.S_mo_291176
open scoped ENNReal
namespace OMA.Aux_mo_291176

lemma dominated {p q : ℝ≥0∞} {s : ℝ} {a x : Idx → ℝ}
    (ha : besov p q s a) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ i, ‖x i‖ ≤ C * ‖a i‖) : besov p q s x := by
  obtain ⟨u, hu, he⟩ := ha
  refine ⟨C • u, hu.const_smul C, fun j => ?_⟩
  refine le_trans (b := eLpNorm (C • fun k : ℤ => row p s j * a (j,k)) p Measure.count)
    (eLpNorm_mono fun k => ?_) ?_
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hc]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  · rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc, eLpNorm_const_smul,
      ← ofReal_norm, Real.norm_of_nonneg hc]
    exact mul_le_mul_right (he j) _

lemma estimate (w v : Idx → ℝ) (M c : ℝ) (hw : ∀ k, ‖w k‖ ≤ M)
    (hv : Summable (fun k => ‖v k‖)) :
    ‖∑' k, w k * (c * v k)‖ ≤ (M * ∑' k, ‖v k‖) * ‖c‖ := by
  have hb (k : Idx) : ‖w k * (c * v k)‖ ≤ M * ‖v k‖ * ‖c‖ := by
    rw [norm_mul, norm_mul, mul_comm ‖c‖, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact hw k
  have hm := (hv.mul_left M).mul_right ‖c‖
  have ht : Summable (fun k => w k * (c * v k)) := Summable.of_norm_bounded hm hb
  exact ht.hasSum.norm_le_of_bounded ((hv.hasSum.mul_left M).mul_right ‖c‖) hb

lemma slice (z : Coeff) (v : Abs Idx) (g : Idx → Idx × Idx)
    (hg : Function.Injective g) (c : ℝ) (f : Idx × Idx → ℝ)
    (hs : Function.support f ⊆ Set.range g)
    (hf : ∀ k, f (g k) = c * v k) :
    ‖∑' d, z d * f d‖ ≤ (‖z‖ * ∑' k, ‖v k‖) * ‖c‖ := by
  have sub : Function.support (fun d => z d * f d) ⊆ Set.range g := by
    intro d hd
    apply hs
    change f d ≠ 0
    intro h
    exact hd (by simp [h])
  rw [← hg.tsum_eq sub]
  simp_rw [hf]
  exact estimate (fun k => z (g k)) v ‖z‖ c
    (fun k => lp.norm_apply_le_norm ENNReal.top_ne_zero z (g k)) (by simpa using v.2.summable)

noncomputable def build (T : S₂ →L[ℝ] Abs (Idx × Idx)) :
    Coeff →ₗ[ℝ] StrongDual ℝ S₂ :=
  let D : Coeff →L[ℝ] Abs (Idx × Idx) →L[ℝ] ℝ :=
    lp.dualPairing ∞ 1 (fun _ => ContinuousLinearMap.mul ℝ ℝ)
      (K := ‖ContinuousLinearMap.mul ℝ ℝ‖₊) (fun _ => le_rfl)
  { toFun := fun z => (D z).comp T
    map_add' := by intro x y; rw [map_add]; rfl
    map_smul' := by intro c x; rw [map_smul]; rfl }

end OMA.Aux_mo_291176

open OMA.Aux_mo_291176

theorem OMA.solution : type_of% @OMA.S_mo_291176.main := by
  intro p q P Q s t _ _ _ _ a b ha hb ba bb ψ l r _ hl hd A B T hA hB hT
  have ev (z : Coeff) (u v : S) :
      build T z (l u v) = ∑' d : Idx × Idx, z d * (A u d.1 * B v d.2) := by
    change (∑' d, z d * T (l u v) d) = _
    apply tsum_congr
    rintro ⟨i,j⟩
    rw [hT]
  have hw (z : Coeff) (i j : Idx) :
      build T z (l (ψ i) (ψ j)) = z (i,j) * (a i * b j) := by
    rw [ev, tsum_eq_single (i,j)]
    · simp [hA, hB]
    · rintro ⟨k,m⟩ h
      by_cases e : k = i
      · subst k
        have ne : m ≠ j := fun h' => h (by rw [h'])
        simp [hB, ne]
      · simp [hA, e]
  refine ⟨build T, ?_, hw, ?_, ?_⟩
  · intro x y he
    apply lp.ext
    funext ⟨i,j⟩
    apply mul_right_cancel₀ (mul_pos (ha i) (hb j)).ne'
    rw [← hw, ← hw, he]
  · intro F
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨‖z‖, norm_nonneg _, fun i j => ?_⟩
      have hp := mul_pos (ha i) (hb j)
      rw [hw, norm_mul, Real.norm_of_nonneg hp.le]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero z _) hp.le
    · rintro ⟨M,_,hm⟩
      let f : Idx × Idx → ℝ := fun d => F (l (ψ d.1) (ψ d.2)) / (a d.1 * b d.2)
      have hf : Memℓp f ∞ := by
        apply memℓp_infty
        refine ⟨M, ?_⟩
        rintro _ ⟨⟨i,j⟩,rfl⟩
        have hp := mul_pos (ha i) (hb j)
        dsimp only [f]
        rw [norm_div, Real.norm_of_nonneg hp.le]
        exact (div_le_iff₀ hp).mpr (hm i j)
      refine ⟨⟨f,hf⟩, ContinuousLinearMap.ext_on hd ?_⟩
      rintro _ ⟨⟨i,j⟩,rfl⟩
      exact (hw ⟨f,hf⟩ i j).trans (div_mul_cancel₀ _ (mul_pos (ha i) (hb j)).ne')
  · intro z φ
    constructor
    · refine dominated ba (‖z‖ * ∑' k, ‖B φ k‖) (by positivity) fun i => ?_
      rw [ContinuousLinearMap.comp_apply, ← hl, ev]
      apply slice z (B φ) (fun k => (i,k)) (fun _ _ h => (Prod.mk.inj h).2)
      · rintro ⟨m,n⟩ h
        by_cases e : m = i
        · exact ⟨n, by simp [e]⟩
        · exact False.elim (h (by simp [hA, e]))
      · intro k
        simp [hA]
    · refine dominated bb (‖z‖ * ∑' k, ‖A φ k‖) (by positivity) fun j => ?_
      rw [ContinuousLinearMap.comp_apply, ev]
      apply slice z (A φ) (fun k => (k,j)) (fun _ _ h => (Prod.mk.inj h).1)
      · rintro ⟨m,n⟩ h
        by_cases e : n = j
        · exact ⟨m, by simp [e]⟩
        · exact False.elim (h (by simp [hB, e]))
      · intro k
        simp [hB, mul_comm]
