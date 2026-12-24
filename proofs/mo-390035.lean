import OMAStatements.S_mo_390035
import Mathlib

open Topology MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_390035.main := by
  intro H K G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ν η _ _ _ _ i j e φ he hφm hφ
  have hcomp : ∀ (h0 : H) (k0 : K),
      (fun x => (i h0 * j k0) * x) ∘ e = e ∘ (fun p : H × K => (h0 * φ k0 p.1, k0 * p.2)) := by
    intro h0 k0
    funext p
    simp only [Function.comp_apply, he, map_mul]
    rw [mul_assoc (i h0), ← mul_assoc (j k0), hφ]
    simp only [mul_assoc]
  have hΨm : ∀ (h0 : H) (k0 : K), Measurable (fun p : H × K => (h0 * φ k0 p.1, k0 * p.2)) := by
    intro h0 k0
    exact ((measurable_const_mul h0).comp ((hφm k0).comp measurable_fst)).prodMk
      ((measurable_const_mul k0).comp measurable_snd)
  have hmap : ∀ (h0 : H) (k0 : K),
      Measure.map (fun x => (i h0 * j k0) * x) (Measure.map e (ν.prod η)) =
        Measure.map e ((Measure.map (fun h => h0 * φ k0 h) ν).prod
          (Measure.map (fun k => k0 * k) η)) := by
    intro h0 k0
    have hf : Measurable (fun h => h0 * φ k0 h) := (measurable_const_mul h0).comp (hφm k0)
    have hg : Measurable (fun k => k0 * k) := measurable_const_mul k0
    rw [Measure.map_map (measurable_const_mul _) e.continuous.measurable, hcomp,
      Measure.map_prod_map (f := fun h => h0 * φ k0 h) (g := fun k => k0 * k) ν η hf hg,
      Measure.map_map e.continuous.measurable (hf.prodMap hg)]
    rfl
  have hη : ∀ k0 : K, Measure.map (fun k => k0 * k) η = η := fun k0 => map_mul_left_eq_self η k0
  constructor
  · intro hHaar k
    refine ⟨hφm k, ?_⟩
    have h1 := map_mul_left_eq_self (Measure.map e (ν.prod η)) (j k)
    have h2 := hmap 1 k
    rw [map_one, one_mul] at h2
    simp only [one_mul] at h2
    rw [h2, hη] at h1
    have h3 : (Measure.map (φ k) ν).prod η = ν.prod η := by
      have := congrArg (Measure.map e.symm) h1
      rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
        Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
        e.symm_comp_self, Measure.map_id, Measure.map_id] at this
    obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds (1 : K)
    have hBpos : 0 < η (interior C) :=
      (isOpen_interior).measure_pos η ⟨1, mem_interior_iff_mem_nhds.mpr hCn⟩
    have hBfin : η (interior C) ≠ ⊤ :=
      ne_top_of_le_ne_top hC.measure_lt_top.ne (measure_mono interior_subset)
    ext A hA
    have := congrArg (fun m => m (A ×ˢ interior C)) h3
    simp only [Measure.prod_prod] at this
    exact (ENNReal.mul_left_inj hBpos.ne' hBfin).mp this
  · intro hpres
    have hφν : ∀ k, Measure.map (φ k) ν = ν := fun k => (hpres k).map_eq
    have hinv : (Measure.map e (ν.prod η)).IsMulLeftInvariant := by
      constructor
      intro g
      obtain ⟨⟨h0, k0⟩, rfl⟩ := e.surjective g
      have hν0 : Measure.map (fun h => h0 * φ k0 h) ν = ν := by
        rw [show (fun h => h0 * φ k0 h) = (fun x => h0 * x) ∘ φ k0 from rfl,
          ← Measure.map_map (measurable_const_mul h0) (hφm k0), hφν, map_mul_left_eq_self ν h0]
      rw [he, hmap, hη, hν0]
    have hfin : IsFiniteMeasureOnCompacts (Measure.map e (ν.prod η)) :=
      MeasureTheory.Measure.IsFiniteMeasureOnCompacts.map (ν.prod η) e
    have hpos : (Measure.map e (ν.prod η)).IsOpenPosMeasure :=
      e.continuous.isOpenPosMeasure_map e.surjective
    exact ⟨⟩
