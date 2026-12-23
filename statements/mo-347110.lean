import Mathlib.Init

/-!
Yes, also for a nonproper X over an imperfect field. Work on a
compactification over k (Nagata), with open immersion j. With Λ=ℤ/n,
A=Hʳ(j!F), B=H^(2d−r)(Rj*F∨(d)), use the usual derived cup on the
compactification, valued in T=H^(2d)(j!F ⊗ᴸ Rj*F∨(d)). Compose with
the coefficient morphism m to j!Λ(d), then with the compact trace.
This is the standard construction of the duality pairing.

For each σ, the inputs below are ordinary cup and coefficient
functoriality for complexes, plus the following facts. By projection
formula and adjunction the coefficient morphism with this source is
determined by restriction to X. There it is a pairing on stalks
(values at all geometric points, bundled together) F × F∨(d) → Λ(d).
transport describes restriction after change of geometric points:
dual transport is conjugation, with the twist retained on the output.
We prove that evaluation descends equivariantly.

For top compact cohomology H use point classes with their standard
degree-one normalization and compatibility of cycle classes with
isomorphisms. They generate additively by top-degree duality on
connected components. Smooth nonempty components have rational points
over a separably closed field; equivalently use topological invariance
of the étale site for the purely inseparable extension to the algebraic
closure. No Galois invariance of the trace or the final pairing is an
input. R below can be any additive target, here Λ.
-/
namespace OMA.S_mo_347110


theorem main :
    ∀ (G A B T H M P U V R : Type) (cup : A → B → T)
      (apply : M → T → H) (m : M) (rest : M → U → (U → V) → V)
      (zero : H) (add : H → H → H) (addR : R → R → R)
      (one : R) (cl : P → H) (tr : H → R)
      (a : G → A → A) (b : G → B → B) (t : G → T → T) (h : G → H → H)
      (act : G → M → M) (point : G → P → P) (back : G → U → U)
      (tw : G → V → V) (untw : G → V → V),
    (∀ m₁ m₂, (∀ x l, rest m₁ x l = rest m₂ x l) → m₁ = m₂) →
    (∀ x l, rest m x l = l x) →
    (∀ s v, tw s (untw s v) = v) →
    (∀ s, ∃ forward : U → U, (∀ x, forward (back s x) = x) ∧
      ∀ q x l, rest (act s q) x l = tw s
        (rest q (back s x) (fun y => untw s (l (forward y))))) →
    (∀ s x y, cup (a s x) (b s y) = t s (cup x y)) →
    (∀ s q z, h s (apply q z) = apply (act s q) (t s z)) →
    (∀ s, h s zero = zero) →
    (∀ s x y, h s (add x y) = add (h s x) (h s y)) →
    (∀ s p, h s (cl p) = cl (point s p)) →
    (∀ z, ∃ ps : List P, z = ps.foldr (fun p y => add (cl p) y) zero) →
    (∀ x y, tr (add x y) = addR (tr x) (tr y)) →
    (∀ p, tr (cl p) = one) →
    (∀ s z, tr (h s z) = tr z) ∧
    ∀ s x y, tr (apply m (cup (a s x) (b s y))) = tr (apply m (cup x y)) := by
  sorry

end OMA.S_mo_347110
