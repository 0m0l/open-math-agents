import OMAStatements.S_mo_485693
import Mathlib

/-!
Source: https://mathoverflow.net/questions/485693
Credit: @Kay0k1

Topological graph-closure step in controlled Chow modifications. For any dense open U and continuous map to a Hausdorff target, the graph closure projects densely and acquires no new points above U. This preserves any prescribed point of U; constructing a quasi-projective scheme model is not addressed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_485693.main := by
  intro X Y _ _ _ U hu hd f hf G
  constructor
  · apply hd.mono
    intro x hx
    exact ⟨(x,f x), subset_closure ⟨hx,rfl⟩,rfl⟩
  · intro x hx y
    constructor
    · intro h
      by_contra hn
      obtain ⟨V,W,hv,hw,hy,hfx,hdj⟩ := t2_separation hn
      have hc := hf.continuousAt (hu.mem_nhds hx)
      have ho : {p : X × Y | p.2 ∈ V ∧ f p.1 ∈ W} ∈ nhds (x,y) :=
        Filter.inter_mem (continuous_snd.continuousAt (hv.mem_nhds hy))
          ((hc.comp continuous_fst.continuousAt) (hw.mem_nhds hfx))
      obtain ⟨p,⟨h1,h2⟩,_,he⟩ := mem_closure_iff_nhds.mp h _ ho
      exact Set.disjoint_left.mp hdj h1 (he.symm ▸ h2)
    · rintro rfl
      exact subset_closure ⟨hx,rfl⟩
