import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R1

/-!
# Reduction `opg-what-is-the-largest-graph-of-positive-curvature.R1.H2.R1`

Decomposition of Ghidelli (2022), Theorem 3.1 (arXiv:1708.08502), proving that every planar graph
of everywhere positive combinatorial curvature (minimum degree 3, not a prism or antiprism) has at
most 208 vertices, into its three published parts:

* `H1` (Ghidelli Section 4): every PCC spherical map has all face sizes at most 41.
* `H2` (Ghidelli Sections 5–6): every spherical positive-curvature map with face sizes in `[3, 41]`
  has at most 210 vertices, and satisfies the discharging extremal structure when `n = 210` or
  `n = 209` (all vertices of curvature `1/105` incident to a pentagon for `n = 210`, and existence
  plus pentagon/red-triangle propagation of such vertices for `n = 209`).
* `H3` (Ghidelli Sections 7–8): given the universal `n ≤ 210` / `n = 210` discharging bound and the
  `n = 209` extremal structure, no connected spherical positive-curvature map with face sizes in
  `[3, 41]` has 210 or 209 vertices.

Credit: @ordinarybob
-/

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1_H2_R1

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (rot : Equiv.Perm G.Dart),
    G.Connected → (∀ v, 3 ≤ Nat.card (G.neighborSet v)) →
    (∀ k ≥ 3, ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))) ∧
      ¬ Nonempty (G ≃g antiprismGraph k)) →
    (∀ d e, rot.SameCycle d e ↔ d.fst = e.fst) →
    n + Nat.card (Quot (faceSuccessor rot).SameCycle) = Nat.card G.edgeSet + 2 →
    (∀ d, 3 ≤ faceSize rot d) → (∀ v, 0 < curvature rot v) →
    ∀ d : G.Dart, faceSize rot d ≤ 41

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (rot : Equiv.Perm G.Dart),
    (∀ v, 3 ≤ Nat.card (G.neighborSet v)) →
    (∀ d e, rot.SameCycle d e ↔ d.fst = e.fst) →
    n + Nat.card (Quot (faceSuccessor rot).SameCycle) = Nat.card G.edgeSet + 2 →
    (∀ d, 3 ≤ faceSize rot d ∧ faceSize rot d ≤ 41) → (∀ v, 0 < curvature rot v) →
    n ≤ 210 ∧
    (n = 210 → ∀ v, curvature rot v = 1 / 105 ∧ ∃ d : G.Dart, d.fst = v ∧ faceSize rot d = 5) ∧
    (n = 209 →
      (∃ v, curvature rot v = 1 / 105 ∧ ∃ d : G.Dart, d.fst = v ∧ faceSize rot d = 5) ∧
      (∀ d e : G.Dart, faceSize rot d = 5 → (faceSuccessor rot).SameCycle d e →
        curvature rot d.fst = 1 / 105 → curvature rot e.fst = 1 / 105) ∧
      (∀ d : G.Dart, curvature rot d.fst = 1 / 105 → Nat.card (G.neighborSet d.fst) = 4 →
        faceSize rot d = 3 →
        ((faceSize rot (rot d) = 5 ∧ faceSize rot (rot.symm d) = 7) ∨
         (faceSize rot (rot d) = 7 ∧ faceSize rot (rot.symm d) = 5)) →
        let d₁ := faceSuccessor rot d
        let d₂ := faceSuccessor rot d₁
        let t' := faceSuccessor rot (rot d₁)
        curvature rot d₁.fst = 1 / 105 ∧ Nat.card (G.neighborSet d₁.fst) = 4 ∧
        faceSize rot (rot d₁) = 3 ∧
        curvature rot d₂.fst = 1 / 105 ∧ Nat.card (G.neighborSet d₂.fst) = 4 ∧
        curvature rot t'.fst = 1 / 105 ∧ Nat.card (G.neighborSet t'.fst) = 4))

def H3 : Prop :=
  (∀ (m : ℕ) (H : SimpleGraph (Fin m)) (r : Equiv.Perm H.Dart),
    (∀ v, 3 ≤ Nat.card (H.neighborSet v)) →
    (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
    m + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card H.edgeSet + 2 →
    (∀ d, 3 ≤ faceSize r d ∧ faceSize r d ≤ 41) → (∀ v, 0 < curvature r v) →
    m ≤ 210 ∧ (m = 210 → ∀ v, curvature r v = 1 / 105 ∧ ∃ d : H.Dart, d.fst = v ∧ faceSize r d = 5)) →
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (rot : Equiv.Perm G.Dart),
    G.Connected → (∀ v, 3 ≤ Nat.card (G.neighborSet v)) →
    (∀ d e, rot.SameCycle d e ↔ d.fst = e.fst) →
    n + Nat.card (Quot (faceSuccessor rot).SameCycle) = Nat.card G.edgeSet + 2 →
    (∀ d, 3 ≤ faceSize rot d ∧ faceSize rot d ≤ 41) → (∀ v, 0 < curvature rot v) →
    (n = 209 →
      (∃ v, curvature rot v = 1 / 105 ∧ ∃ d : G.Dart, d.fst = v ∧ faceSize rot d = 5) ∧
      (∀ d e : G.Dart, faceSize rot d = 5 → (faceSuccessor rot).SameCycle d e →
        curvature rot d.fst = 1 / 105 → curvature rot e.fst = 1 / 105) ∧
      (∀ d : G.Dart, curvature rot d.fst = 1 / 105 → Nat.card (G.neighborSet d.fst) = 4 →
        faceSize rot d = 3 →
        ((faceSize rot (rot d) = 5 ∧ faceSize rot (rot.symm d) = 7) ∨
         (faceSize rot (rot d) = 7 ∧ faceSize rot (rot.symm d) = 5)) →
        let d₁ := faceSuccessor rot d
        let d₂ := faceSuccessor rot d₁
        let t' := faceSuccessor rot (rot d₁)
        curvature rot d₁.fst = 1 / 105 ∧ Nat.card (G.neighborSet d₁.fst) = 4 ∧
        faceSize rot (rot d₁) = 3 ∧
        curvature rot d₂.fst = 1 / 105 ∧ Nat.card (G.neighborSet d₂.fst) = 4 ∧
        curvature rot t'.fst = 1 / 105 ∧ Nat.card (G.neighborSet t'.fst) = 4)) →
    n ≠ 210 ∧ n ≠ 209

theorem main : H1 → H2 → H3 → OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H2 := by
  intro h1 h2 h3 n G ⟨hconn, hdeg3, hnp, rot, hrot, heuler, hface, hpos⟩
  have h41 := h1 n G rot hconn hdeg3 hnp hrot heuler hface hpos
  have hfb : ∀ d, 3 ≤ faceSize rot d ∧ faceSize rot d ≤ 41 := fun d => ⟨hface d, h41 d⟩
  have h2_all := h2 n G rot hdeg3 hrot heuler hfb hpos
  have h2_univ : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (r : Equiv.Perm H.Dart),
      (∀ v, 3 ≤ Nat.card (H.neighborSet v)) →
      (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
      m + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card H.edgeSet + 2 →
      (∀ d, 3 ≤ faceSize r d ∧ faceSize r d ≤ 41) → (∀ v, 0 < curvature r v) →
      m ≤ 210 ∧ (m = 210 → ∀ v, curvature r v = 1 / 105 ∧ ∃ d : H.Dart, d.fst = v ∧ faceSize r d = 5) :=
    fun m H r hd hr he hfb' hp =>
      let res := h2 m H r hd hr he hfb' hp
      ⟨res.1, res.2.1⟩
  have hne := h3 h2_univ n G rot hconn hdeg3 hrot heuler hfb hpos h2_all.2.2
  omega

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1_H2_R1
