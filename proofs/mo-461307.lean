import OMAStatements.S_mo_461307

open OMA.S_mo_461307
open Set

namespace OMA.P_mo_461307

lemma singlePoint (x : ℝ) : EuclideanSpace.single (0 : Fin 2) x = point x 0 := by
  ext i
  fin_cases i <;> simp [point, EuclideanSpace.single_apply]

lemma isoVar {f : ℝ → Plane} (hf : Isometry f) (s : Set ℝ) :
    eVariationOn f s = eVariationOn id s := by
  simp only [eVariationOn, hf.edist_eq, id_eq]

lemma idVar (a b : ℝ) :
    eVariationOn (id : ℝ → ℝ) (Icc a b) = ENNReal.ofReal (b - a) := by
  have h : MonotoneOn (id : ℝ → ℝ) univ := monotone_id.monotoneOn _
  simpa using h.eVariationOn_eq (mem_univ a) (mem_univ b)

end OMA.P_mo_461307

open OMA.P_mo_461307

theorem OMA.solution : type_of% @OMA.S_mo_461307.main := by
  let b : ℝ := Real.exp 1
  have hb : 0 < b := Real.exp_pos _
  let f : ℝ → Plane := fun t => EuclideanSpace.single 0 (1 + min t (b - t))
  have hsing : Isometry (EuclideanSpace.single (0 : Fin 2) : ℝ → Plane) :=
    fun x y => EuclideanSpace.edist_single_same _ _ _
  have hc : Continuous f :=
    hsing.continuous.comp (continuous_const.add (continuous_id.min
      (continuous_const.sub continuous_id)))
  have hstart : f 0 = point 1 0 := by
    simp [f, min_eq_left hb.le, singlePoint]
  have hend : f b = point 1 0 := by
    simp [f, min_eq_right hb.le, singlePoint]
  have hpt : point 1 0 ∈ constructible := by
    apply mem_iUnion.mpr
    exact ⟨0, by simp [stage]⟩
  refine ⟨b, hb, f, hc.continuousOn, hstart ▸ ?_, hend ▸ ?_, ?_, ?_⟩
  · exact hpt
  · exact hpt
  · let g : ℝ → Plane := fun t => EuclideanSpace.single 0 (1 + t)
    let k : ℝ → Plane := fun t => EuclideanSpace.single 0 (1 + (b - t))
    have hg : Isometry g := by
      intro x y
      simp only [g, edist_dist, EuclideanSpace.dist_single_same, Real.dist_eq]
      congr 2
      ring
    have hk : Isometry k := by
      intro x y
      simp only [k, edist_dist, EuclideanSpace.dist_single_same, Real.dist_eq]
      rw [show 1 + (b - x) - (1 + (b - y)) = -(x-y) by ring, abs_neg]
    have hfg : EqOn f g (Icc 0 (b/2)) := by
      intro t ht
      dsimp [f, g]
      rw [min_eq_left (by linarith [ht.2])]
    have hfk : EqOn f k (Icc (b/2) b) := by
      intro t ht
      dsimp [f, k]
      rw [min_eq_right (by linarith [ht.1])]
    have hadd := eVariationOn.Icc_add_Icc f (s := univ)
      (show (0 : ℝ) ≤ b/2 by linarith) (show b/2 ≤ b by linarith)
      (mem_univ (b/2))
    simp only [univ_inter] at hadd
    rw [← hadd, eVariationOn.congr hfg, eVariationOn.congr hfk,
      isoVar hg, isoVar hk, idVar, idVar,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    change b/2 - 0 + (b - b/2) = b
    ring
  · intro p q _ x hx
    apply mem_iUnion.mpr
    exact ⟨0, Or.inr hx.2⟩
