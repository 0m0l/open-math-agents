import OMAReductions.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1
import Mathlib

/-!
# Joint smooth family continuity of composed disk diffeomorphisms

Composing two boundary-relative diffeomorphisms along independent interval
parameters yields a boundary-relative diffeomorphism whose spatial derivatives
of every order vary continuously on the product parameter space times the unit
4-disk, by the multilinear Faa di Bruno formula for formal Taylor series.
-/

open scoped ContDiff
open OMA.S_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere

namespace OMA.H2Proof

private lemma mapsTo_disk (d : RelativeDiffeomorphism) (x : Disk) :
    d.equiv (x : Space) ∈ Metric.closedBall (0 : Space) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx : ‖(x : Space)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  by_contra! hgt
  obtain ⟨r, -, hr1, hfix⟩ := d.fixesCollar
  have hfixed : d.equiv (d.equiv (x : Space)) = d.equiv (x : Space) :=
    hfix (d.equiv (x : Space)) (by linarith)
  have heq : d.equiv (x : Space) = (x : Space) := d.equiv.injective hfixed
  rw [heq] at hgt
  linarith

private def compDiffeo (d₁ d₂ : RelativeDiffeomorphism) : RelativeDiffeomorphism where
  equiv := d₂.equiv.trans d₁.equiv
  smooth := d₁.smooth.comp d₂.smooth
  smoothInverse := d₂.smoothInverse.comp d₁.smoothInverse
  fixesCollar := by
    obtain ⟨r₁, hr₁0, hr₁1, hfix₁⟩ := d₁.fixesCollar
    obtain ⟨r₂, hr₂0, hr₂1, hfix₂⟩ := d₂.fixesCollar
    refine ⟨max r₁ r₂, lt_max_of_lt_left hr₁0, max_lt hr₁1 hr₂1, ?_⟩
    intro x hx
    change d₁.equiv (d₂.equiv x) = x
    rw [hfix₂ x (le_trans (le_max_right r₁ r₂) hx), hfix₁ x (le_trans (le_max_left r₁ r₂) hx)]

private lemma continuous_eval_disk {X : Type} [TopologicalSpace X]
    {q : X → RelativeDiffeomorphism} (hq : IsContinuousFamily q) :
    Continuous (fun p : X × Disk =>
      (⟨(q p.1).equiv (p.2 : Space), mapsTo_disk (q p.1) p.2⟩ : Disk)) := by
  refine Continuous.subtype_mk ?_ _
  have h0 : Continuous (fun p : X × Disk =>
      (continuousMultilinearCurryFin0 ℝ Space Space)
        (iteratedFDeriv ℝ 0 ((q p.1).equiv : Space → Space) (p.2 : Space))) :=
    (continuousMultilinearCurryFin0 ℝ Space Space).continuous.comp (hq 0)
  refine h0.congr ?_
  intro p
  simp [iteratedFDeriv_zero_eq_comp]

end OMA.H2Proof

theorem OMA.solution : OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1.H2 := by
  intro p q hp hq
  let H : Interval × Interval → RelativeDiffeomorphism :=
    fun st => OMA.H2Proof.compDiffeo (p st.1) (q st.2)
  refine ⟨H, ?_, fun _ _ _ => rfl⟩
  have hqDisk : Continuous (fun tx : Interval × Disk =>
      (⟨(q tx.1).equiv (tx.2 : Space), OMA.H2Proof.mapsTo_disk (q tx.1) tx.2⟩ : Disk)) :=
    OMA.H2Proof.continuous_eval_disk hq
  intro k
  have hcont : Continuous (fun w : (Interval × Interval) × Disk =>
      ∑ c : OrderedFinpartition k,
        (c.compAlongOrderedFinpartitionL ℝ Space Space Space)
          (iteratedFDeriv ℝ c.length ((p w.1.1).equiv : Space → Space)
            ((q w.1.2).equiv (w.2 : Space)))
          (fun m => iteratedFDeriv ℝ (c.partSize m)
            ((q w.1.2).equiv : Space → Space) (w.2 : Space))) := by
    refine continuous_finsetSum Finset.univ fun c _ => ?_
    let B := c.compAlongOrderedFinpartitionL ℝ Space Space Space
    have h1 : Continuous (fun w : (Interval × Interval) × Disk =>
        iteratedFDeriv ℝ c.length ((p w.1.1).equiv : Space → Space)
          ((q w.1.2).equiv (w.2 : Space))) := by
      have hmap : Continuous (fun w : (Interval × Interval) × Disk =>
          (w.1.1, (⟨(q w.1.2).equiv (w.2 : Space),
            OMA.H2Proof.mapsTo_disk (q w.1.2) w.2⟩ : Disk))) :=
        (continuous_fst.comp continuous_fst).prodMk
          (hqDisk.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      exact (hp c.length).comp hmap
    have h2 : Continuous (fun w : (Interval × Interval) × Disk =>
        fun m : Fin c.length => iteratedFDeriv ℝ (c.partSize m)
          ((q w.1.2).equiv : Space → Space) (w.2 : Space)) :=
      continuous_pi fun m =>
        (hq (c.partSize m)).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact B.continuous_uncurry_of_multilinear.comp (h1.prodMk h2)
  refine hcont.congr ?_
  intro w
  have hcomp : ((H w.1).equiv : Space → Space) =
      ((p w.1.1).equiv : Space → Space) ∘ ((q w.1.2).equiv : Space → Space) := rfl
  have hle : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
    exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  rw [hcomp, iteratedFDeriv_comp (p w.1.1).smooth.contDiffAt (q w.1.2).smooth.contDiffAt hle]
  rfl
