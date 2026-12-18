import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Fox colorings and dihedral representations of a knot group

Source: https://mathoverflow.net/questions/341313, comment on the question (score 14):
tricolorings correspond to (certain) representations of the fundamental group of the
knot complement into `S_3`, and more generally `p`-colorings correspond to (certain)
representations into the dihedral group with `2p` elements.
Credit: @yhay81

Conventions. A knot diagram is given abstractly by its `n` arcs (`Fin n`) and its `m` crossings
(`Fin m`); crossing `k` is a triple `(o, u₁, u₂)` of the over-arc and the two under-arcs. A
(Fox) `p`-coloring is `c : Fin n → ZMod p` with `2 c(o) = c(u₁) + c(u₂)` at every crossing.
By the Wirtinger presentation (one generator, a meridian, per arc and one relation
`x_{u₂} = x_o x_{u₁} x_o⁻¹` per crossing), a representation of the knot group into a group `G`
is the same as `x : Fin n → G` satisfying these relations; the "certain" representations are
those sending every meridian to a reflection. The dihedral group of order `2p` is Mathlib's
`DihedralGroup p`, with reflections `DihedralGroup.sr a`; for `p = 3` it is isomorphic to `S_3`.

Stated: `c ↦ (i ↦ sr (c i))` is a bijection from the `p`-colorings of the diagram onto the
Wirtinger representations into `DihedralGroup p` that send every meridian to a reflection.
Not stated here: the knot group itself as a fundamental group (the Wirtinger presentation is
encoded by its relations), the topological invariance, and the rest of the thread.
-/

namespace OMA.S_mo_341313

/-- A `p`-coloring of the diagram with crossings `cr k = (over, under₁, under₂)`. -/
def IsColoring (p : ℕ) {n m : ℕ} (cr : Fin m → Fin n × Fin n × Fin n) (c : Fin n → ZMod p) :
    Prop :=
  ∀ k, 2 * c (cr k).1 = c (cr k).2.1 + c (cr k).2.2

/-- A Wirtinger representation into `DihedralGroup p` sending every meridian to a reflection. -/
def IsReflectionRep (p : ℕ) {n m : ℕ} (cr : Fin m → Fin n × Fin n × Fin n)
    (x : Fin n → DihedralGroup p) : Prop :=
  (∀ i, ∃ a, x i = DihedralGroup.sr a) ∧
    ∀ k, x (cr k).2.2 = x (cr k).1 * x (cr k).2.1 * (x (cr k).1)⁻¹

/-- `p`-colorings correspond bijectively, via `c ↦ (i ↦ sr (c i))`, to the representations
into the dihedral group of order `2p` that send meridians to reflections. -/
theorem main :
    ∀ (p n m : ℕ) (cr : Fin m → Fin n × Fin n × Fin n),
      ∃ e : {c // IsColoring p cr c} ≃ {x // IsReflectionRep p cr x},
        ∀ c i, (e c).1 i = DihedralGroup.sr (c.1 i) := by
  sorry

end OMA.S_mo_341313
