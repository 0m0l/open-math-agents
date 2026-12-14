import OMAStatements.S_mo_281615
import Mathlib

open scoped unitInterval

namespace MO281615P

lemma zconst {Z : Type} [TopologicalSpace Z] [TotallyDisconnectedSpace Z] (g : C(I, Z))
    (t u : I) : g t = g u :=
  (isPreconnected_range g.continuous).subsingleton ⟨t, rfl⟩ ⟨u, rfl⟩

end MO281615P

theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by
  intro V Z _ _ _ _
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hpU, rfl⟩
  let s : Set.range (OMA.S_mo_281615.endpoints (X := V × Z)) → C(I, V × Z) := fun r =>
    ⟨fun t => ((p t).1 + (1 - (t : ℝ)) • (r.1.1.1 - (p 0).1) + (t : ℝ) • (r.1.2.1 - (p 1).1),
      r.1.1.2), by fun_prop⟩
  have hs : Continuous s := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    show Continuous (fun x : Set.range (OMA.S_mo_281615.endpoints (X := V × Z)) × I =>
      ((p x.2).1 + (1 - (x.2 : ℝ)) • (x.1.1.1.1 - (p 0).1) + (x.2 : ℝ) • (x.1.1.2.1 - (p 1).1),
        x.1.1.1.2))
    fun_prop
  have hsp : s ⟨OMA.S_mo_281615.endpoints p, Set.mem_range_self p⟩ = p := by
    ext t
    · simp [s, OMA.S_mo_281615.endpoints]
    · simp only [s, OMA.S_mo_281615.endpoints, ContinuousMap.coe_mk]
      exact MO281615P.zconst ((ContinuousMap.snd).comp p) 0 t
  have hes : ∀ r, (⟨OMA.S_mo_281615.endpoints (s r), Set.mem_range_self (s r)⟩ :
      Set.range (OMA.S_mo_281615.endpoints (X := V × Z))) = r := by
    rintro ⟨r, q, rfl⟩
    apply Subtype.ext
    have hq := MO281615P.zconst ((ContinuousMap.snd).comp q) 0 1
    simp only [ContinuousMap.comp_apply, ContinuousMap.snd_apply] at hq
    simp only [s, OMA.S_mo_281615.endpoints, ContinuousMap.coe_mk]
    ext <;> simp [hq]
  have hmem : s ⁻¹' U ∈ nhds (⟨OMA.S_mo_281615.endpoints p, Set.mem_range_self p⟩ :
      Set.range (OMA.S_mo_281615.endpoints (X := V × Z))) := by
    apply hs.continuousAt.preimage_mem_nhds
    rw [hsp]
    exact hU.mem_nhds hpU
  filter_upwards [hmem] with r hr
  exact ⟨s r, hr, hes r⟩
