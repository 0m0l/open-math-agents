import OMAStatements.S_mo_126607

def P := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2
instance : DecidableEq P := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
instance : Fintype P := inferInstanceAs (Fintype (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
instance : Group P := @Group.ofLeftAxioms P ⟨fun ⟨s, a, b, c, d⟩ ⟨t, e, f, g, h⟩ => (s + t + b * e + d * g, a + e, b + f, c + g, d + h)⟩
  ⟨fun ⟨s, a, b, c, d⟩ => (s + b * a + d * c, a, b, c, d)⟩ ⟨(0, 0, 0, 0, 0)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem OMA.solution : type_of% @OMA.S_mo_126607.main :=
  ⟨P, inferInstance, inferInstance, by simp only [Subgroup.mem_center_iff]; decide +kernel⟩
