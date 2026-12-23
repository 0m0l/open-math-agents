import Mathlib

/-!
# Does Suz contain M₁₃?

Source: https://mathoverflow.net/questions/428405

Could the Mathieu groupoid M₁₃ embed into the sporadic Suzuki group Suz?
We use the interpretation in the source discussion where an embedding is injective
on the whole set of arrows and preserves composition of every composable pair.
The target group is viewed as a groupoid with one object.

The 13 holes are the points of PG(2,3). An elementary move from p to q swaps
p and q and swaps the other two points of their line. Arrows are endpoint-tagged
permutations obtained by composing moves along legal paths, including empty paths.
We use the lines in equation (2–2) of Conway, Elkies and Martin.
See https://arxiv.org/abs/math/0508630 and §1.1 of Gill, Gillespie, Praeger and Semeraro,
https://research-information.bris.ac.uk/ws/portalfiles/portal/112041590/Conway_s_groupoid_and_its_relatives.pdf.

The target uses the presentation in §4.21 of Praeger and Soicher,
https://ndl.ethernet.edu.et/bitstream/123456789/53526/1/Cheryl%20E.%20Praeger.pdf#page=108,
also recorded as GPLTable.Suz.1 at https://doris.tudelft.nl/~rlindenbergh/GPL/gpl.g.
-/

namespace OMA.S_mo_428405

abbrev Point := Fin 13

def lines : List (Finset Point) :=
  [{0, 1, 2, 3}, {0, 4, 5, 6}, {0, 9, 10, 11}, {0, 7, 8, 12},
   {1, 4, 8, 9}, {1, 6, 7, 11}, {1, 5, 10, 12}, {3, 5, 8, 11},
   {3, 4, 7, 10}, {2, 4, 11, 12}, {2, 6, 8, 10}, {2, 5, 7, 9},
   {3, 6, 9, 12}]

/-- Permutations realized by legal paths with the indicated initial and final holes. -/
inductive MovePath : Point → Point → Equiv.Perm Point → Prop
  | identity (p : Point) : MovePath p p 1
  | step {p q r s : Point} (hpq : p ≠ q)
      (hline : ({p, q, r, s} : Finset Point) ∈ lines) :
      MovePath p q (Equiv.swap p q * Equiv.swap r s)
  | comp {p q r : Point} {σ τ : Equiv.Perm Point} :
      MovePath p q σ → MovePath q r τ → MovePath p r (τ * σ)

/-- The set of all arrows of the Mathieu groupoid. -/
structure M13Arrow where
  source : Point
  target : Point
  perm : Equiv.Perm Point
  legal : MovePath source target perm

def M13Arrow.identity (p : Point) : M13Arrow :=
  ⟨p, p, 1, .identity p⟩

def M13Arrow.comp (f g : M13Arrow) (h : f.target = g.source) : M13Arrow :=
  ⟨f.source, g.target, g.perm * f.perm, f.legal.comp (h ▸ g.legal)⟩

/-- Coxeter labels for a–b–c–d–e and the triangle b–f–g–b. -/
def suzLabel (i j : Fin 7) : ℕ :=
  match i.val, j.val with
  | 0, 1 => 5
  | 1, 2 => 3
  | 2, 3 => 8
  | 3, 4 => 3
  | 1, 5 => 3
  | 5, 6 => 4
  | 1, 6 => 3
  | _, _ => 2

def suzRelators : Set (FreeGroup (Fin 7)) :=
  let a := FreeGroup.of (0 : Fin 7)
  let b := FreeGroup.of (1 : Fin 7)
  let c := FreeGroup.of (2 : Fin 7)
  let d := FreeGroup.of (3 : Fin 7)
  let e := FreeGroup.of (4 : Fin 7)
  let f := FreeGroup.of (5 : Fin 7)
  let g := FreeGroup.of (6 : Fin 7)
  {w | (∃ i : Fin 7, w = (FreeGroup.of i)^2) ∨
    (∃ i j : Fin 7, i < j ∧ w = (FreeGroup.of i * FreeGroup.of j)^(suzLabel i j)) ∨
    w ∈ ({a * ((c * d)^4)⁻¹, a * ((f * g)^2)⁻¹, (a * b * c * f)^5,
      (b * f * g)^5, ((b * c * d * c * d)^5 * e)^3, (a * b * c * g)^5} :
      Set (FreeGroup (Fin 7)))}

abbrev Suz := PresentedGroup suzRelators

theorem main :
    ∃ F : M13Arrow → Suz, Function.Injective F ∧
      ∀ (f g : M13Arrow) (h : f.target = g.source), F (f.comp g h) = F g * F f := by
  sorry

end OMA.S_mo_428405
