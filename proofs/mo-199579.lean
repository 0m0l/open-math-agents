import OMAStatements.S_mo_199579

open OMA.S_mo_199579
open Set
open scoped BigOperators

namespace OMA.P_mo_199579

lemma profile_eq {n : ℕ} (L : Submodule ℝ (Heights n)) (u x : Heights n) (hx : x ∈ L)
    {t : ℝ} (ht : 0 < t) : supportProfile L (t • u + x) = supportProfile L u := by
  have h : ∀ (w x : Heights n) (t : ℝ), x ∈ L → 0 < t →
      supportProfile L w ⊆ supportProfile L (t • w + x) := by
    rintro w x t hx ht S ⟨a, ha, hle, heq⟩
    exact ⟨t • a + x, L.add_mem (L.smul_mem _ ha) hx, fun i => by simp [ht, hle i],
      fun i => by simp [ht.ne', ← heq i]⟩
  refine Subset.antisymm ?_ (h u x t hx ht)
  have := h (t • u + x) (-(t⁻¹ • x)) t⁻¹ (neg_mem (L.smul_mem _ hx)) (inv_pos.2 ht)
  simpa [smul_add, ht.ne'] using this

lemma intersection_profile_cones {n : ℕ} (L : Submodule ℝ (Heights n)) :
    (L : Set (Heights n)) =
      ⋂₀ range (fun w => closure {v | supportProfile L v = supportProfile L w}) := by
  refine Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rintro C ⟨u, rfl⟩
    exact mem_closure_of_tendsto (b := nhdsWithin (0 : ℝ) (Ioi 0)) (f := fun t : ℝ => t • u + x)
      (((by fun_prop : Continuous fun t : ℝ => t • u + x).tendsto' 0 x (by simp)).mono_left
        nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht => profile_eq L u x hx ht)
  · refine closure_minimal (fun y hy => ?_) L.closed_of_finiteDimensional
      (mem_sInter.mp hx _ (mem_range_self 0))
    have h : univ ∈ supportProfile L 0 := ⟨0, L.zero_mem, by simp⟩
    rw [← hy] at h
    obtain ⟨a, ha, -, heq⟩ := h
    exact (funext fun i => (heq i).2 trivial : a = y) ▸ ha

end OMA.P_mo_199579

open OMA.P_mo_199579

theorem OMA.solution : type_of% @OMA.S_mo_199579.main := by
  intro n d hn hd F hF
  have hc {d : ℕ} (p : Fin n → Heights d) (w : Heights n) :
      liftedCells p w = supportProfile (LinearMap.range (evaluate p)) w := by
    ext
    simp [liftedCells, supportProfile, evaluate]
  constructor
  · rintro ⟨p, ⟨hinj, ⟨a, ha⟩, hvert⟩, rfl⟩
    have hfan : secondaryFan p = range (fun w => closure
        {v | supportProfile (LinearMap.range (evaluate p)) v =
          supportProfile (LinearMap.range (evaluate p)) w}) := by
      simp only [secondaryFan, hc]
    refine ⟨LinearMap.range (evaluate p), hfan ▸ intersection_profile_cones _, by simpa using LinearMap.finrank_range_of_inj hinj,
      ⟨a, funext ha⟩, fun i => ?_, hfan⟩
    obtain ⟨c, h⟩ := hvert i
    exact ⟨_, ⟨c, rfl⟩, h⟩
  · rintro ⟨L, hL, hr, hone, hvert, hfan⟩
    let b := Module.finBasisOfFinrankEq ℝ L hr
    let p : Fin n → Heights d := fun i j => (b j).val i
    have he : evaluate p = L.subtype ∘ₗ b.equivFun.symm.toLinearMap := by
      refine LinearMap.ext fun a => funext fun i => ?_
      simp [p, evaluate, pairing, b.equivFun_symm_apply]
    have hp : LinearMap.range (evaluate p) = L := by simp [he, LinearMap.range_comp]
    rw [← hp] at hone hvert
    obtain ⟨a, ha⟩ := hone
    refine ⟨p, ⟨he ▸ L.injective_subtype.comp b.equivFun.symm.injective,
      ⟨a, congrFun ha⟩, fun i => ?_⟩, ?_⟩
    · obtain ⟨_, ⟨c, rfl⟩, h⟩ := hvert i
      exact ⟨c, h⟩
    · simpa only [secondaryFan, hc, hp] using hfan
