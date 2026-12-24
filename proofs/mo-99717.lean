import OMAStatements.S_mo_99717

/-!
Source: https://mathoverflow.net/questions/99717
Credit: @Kay0k1

First blow-up of a rational normal quintic on the affine curve chart. In transverse coordinates a,b,c,d (subtract powers of the first coordinate), the first projective direction chart represents incidence data by five free parameters. No global gluing or higher centers.
-/

open OMA.S_mo_99717

theorem OMA.solution : type_of% @OMA.S_mo_99717.main := by
  intro K _
  refine ⟨⟨fun ⟨x,a,u,v,w⟩ => ⟨((x,a,a*u,a*v,a*w),(u,v,w)),rfl,rfl,rfl⟩,
    fun p => (p.val.1.1,p.val.1.2.1,p.val.2), ?_, ?_⟩⟩
  · intro p
    rfl
  · rintro ⟨⟨⟨x,a,b,c,d⟩,u,v,w⟩,hb,hc,hd⟩
    change b = a*u at hb
    change c = a*v at hc
    change d = a*w at hd
    subst b c d
    rfl
