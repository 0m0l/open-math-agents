import OMAStatements.S_mo_257489
import Mathlib

namespace OMA_H_C

open OMA.S_mo_257489.MO257489 Set Metric

theorem quotientSphere {B : Type} [TopologicalSpace B] [T2Space B]
    (H : ChordCondition B) : Nonempty (B ≃ₜ Quotient antipodal) := by
  classical
  obtain ⟨K, hK, hc, h0, p, hp, hsur, hpair, hline⟩ := H
  have hn := mem_interior_iff_mem_nhds.mp h0
  have hg (x : E) (hx : x ≠ 0) : 0 < gauge K x :=
    (gauge_pos (absorbent_nhds_zero hn)
      (NormedSpace.isVonNBounded_of_isBounded ℝ hK.isBounded)).2 hx
  have sn (x : S) : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have spos (x : S) : 0 < gauge K (x : E) := hg _ (by
    intro h
    simpa [h] using sn x)
  let g : S → frontier K := fun x =>
    ⟨(gauge K (x : E))⁻¹ • (x : E), (gauge_eq_one_iff_mem_frontier hc hn).1 (by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr (spos x).le), smul_eq_mul,
        inv_mul_cancel₀ (spos x).ne'])⟩
  have cg : Continuous g :=
    (((continuous_gauge hc hn).comp continuous_subtype_val).inv₀
      (fun x => (spos x).ne')).smul continuous_subtype_val |>.subtype_mk _
  have restore (x : S) : gauge K (x : E) • (g x : E) = (x : E) := by
    change gauge K (x : E) • ((gauge K (x : E))⁻¹ • (x : E)) = (x : E)
    rw [smul_smul, mul_inv_cancel₀ (spos x).ne', one_smul]
  have gs : Function.Surjective g := by
    intro z
    have hz := (gauge_eq_one_iff_mem_frontier hc hn).2 z.property
    have zn : ‖(z : E)‖ ≠ 0 := by
      intro h
      have hz0 := norm_eq_zero.mp h
      simp [hz0] at hz
    let u : S := ⟨‖(z : E)‖⁻¹ • (z : E), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ zn])⟩
    refine ⟨u, Subtype.ext ?_⟩
    change (gauge K (‖(z : E)‖⁻¹ • (z : E)))⁻¹ • (‖(z : E)‖⁻¹ • (z : E)) = (z : E)
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), smul_eq_mul, hz,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ zn, one_smul]
  let f : S → B := p ∘ g
  have forward (x y : S) (h : f x = f y) : antipodal.r x y := by
    obtain ⟨t, ht⟩ := hline (g x) (g y) h
    have he : (y : E) = (gauge K (y : E) * t * (gauge K (x : E))⁻¹) • (x : E) := by
      calc
        (y : E) = gauge K (y : E) • (g y : E) := (restore y).symm
        _ = gauge K (y : E) • (t • (g x : E)) :=
          congrArg (fun v : E => gauge K (y : E) • v) ht
        _ = _ := by simp only [g, smul_smul, mul_assoc]
    let a := gauge K (y : E) * t * (gauge K (x : E))⁻¹
    change (y : E) = a • (x : E) at he
    have ha : |a| = 1 := by
      have hh := congrArg (fun v : E => ‖v‖) he
      simpa only [norm_smul, sn, Real.norm_eq_abs, mul_one] using hh.symm
    rcases le_total 0 a with ha₀ | ha₀
    · rw [abs_of_nonneg ha₀] at ha
      exact Or.inl (Subtype.ext (by simpa [ha] using he.symm))
    · rw [abs_of_nonpos ha₀] at ha
      have : a = -1 := by linarith
      exact Or.inr (by simpa [this] using he)
  have backward (x y : S) (h : antipodal.r x y) : f x = f y := by
    rcases h with rfl | h
    · rfl
    obtain ⟨z, hz, hpz⟩ := hpair (g x)
    obtain ⟨w, rfl⟩ := gs z
    rcases forward x w hpz with rfl | hw
    · exact (hz rfl).elim
    · have e : y = w := Subtype.ext (h.trans hw.symm)
      exact hpz.trans (congrArg f e.symm)
  let F : Quotient antipodal → B := Quotient.lift f backward
  have CF : Continuous F := (hp.comp cg).quotient_lift backward
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have bij : Function.Bijective F := by
    constructor
    · intro q r
      induction q using Quotient.inductionOn with
      | _ x =>
        induction r using Quotient.inductionOn with
        | _ y =>
          exact fun h => Quotient.sound (forward x y h)
    · intro b
      obtain ⟨z, rfl⟩ := hsur b
      obtain ⟨x, rfl⟩ := gs z
      exact ⟨Quotient.mk _ x, rfl⟩
  exact ⟨((Equiv.ofBijective F bij).toHomeomorphOfContinuousClosed CF CF.isClosedMap).symm⟩

end OMA_H_C

theorem OMA.solution : type_of% @OMA.S_mo_257489.main := by
  intro M _ _ _ _ h
  exact OMA_H_C.quotientSphere h
