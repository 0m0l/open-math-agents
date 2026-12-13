import Mathlib

namespace OMA.S_mo_299260

def twist {H L : Type*} [Group H] [Group L] (a : L) (f : H →* L) : H →* L :=
  (MulAut.conj a).toMonoidHom.comp f

/-- Representation theory of finite groups with additional structures
https://mathoverflow.net/questions/299260

For a subgroup G of the ambient linear group L and a representative f of
an ambient conjugacy class, the G-classes within it are parametrized by
double cosets G a C, C the centralizer of the image of f, restricted to a
for which the conjugate lands in G. Also identifies the stabilizer in G. -/
theorem main : ∀ {H L : Type*} [Group H] [Finite H] [Group L] (G : Subgroup L) (f : H →* L),
    ({g : G | twist (g : L) f = f} = {g : G | (g : L) ∈ Subgroup.centralizer (Set.range f)}) ∧
    ∀ a b : L, (∀ h, twist a f h ∈ G) → (∀ h, twist b f h ∈ G) →
      ((∃ g : G, twist (g : L) (twist a f) = twist b f) ↔
       ∃ (g : G) (c : Subgroup.centralizer (Set.range f)), b = (g : L) * a * (c : L)) := by sorry

end OMA.S_mo_299260
