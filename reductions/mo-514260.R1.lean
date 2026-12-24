import OMAStatements.S_mo_514260
import Mathlib

/-!
# Kelly–Ulam reconstruction: the degree sequence is free, the rest is the core

Two finite graphs `G`, `H` on `n ≥ 3` vertices are *hypomorphic* when there is a bijection
`f : V ≃ W` such that every vertex-deleted card `G - v` is isomorphic to `H - f v`.  The
reconstruction conjecture asserts that hypomorphic graphs are isomorphic.

* `H1` is the classical Kelly-style counting step: a hypomorphism automatically preserves every
  vertex degree.  Indeed, writing `e(·)` for the number of edges, `e(G - v) = e(G) - deg v`, so
  summing over `v` gives `Σ_v e(G - v) = (n - 2) e(G)`.  Since the cards of `G` and `H` have the
  same edge counts (card by card), `e(G) = e(H)` as `n ≥ 3`, and then
  `deg v = e(G) - e(G - v) = e(H) - e(H - f v) = deg (f v)`.
* `H2` is the reconstruction conjecture restricted to hypomorphisms that are *known* to be
  degree-preserving, i.e. the genuinely open core in which the degree sequence has already been
  reconstructed vertex by vertex.

`H1` and `H2` are stated for finite types in `Type`; the proof of `main` first transports an
arbitrary hypomorphic pair (in any universe) to `Fin n` via a choice of enumerations, then feeds the
degree-preservation obtained from `H1` into `H2`, and finally pulls the isomorphism back.
-/

-- Credit: @longvvy

namespace OMA.R_mo_514260_R1

/-- Kelly-style counting: every hypomorphism between finite graphs on at least three vertices
preserves vertex degrees. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V ≃ W), 3 ≤ Fintype.card V →
    (∀ v : V, Nonempty (G.induce {w | w ≠ v} ≃g H.induce {w | w ≠ f v})) →
    ∀ v : V, G.degree v = H.degree (f v)

/-- The reconstruction conjecture for hypomorphisms that already preserve all degrees. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V ≃ W), 3 ≤ Fintype.card V →
    (∀ v : V, Nonempty (G.induce {w | w ≠ v} ≃g H.induce {w | w ≠ f v})) →
    (∀ v : V, G.degree v = H.degree (f v)) →
    Nonempty (G ≃g H)

section

/-- Transport of a vertex-deleted card along a relabelling of the vertex set. -/
private lemma induce_iso {V V' : Type*} (e : V ≃ V') (G : SimpleGraph V') (u : V) (u' : V')
    (hu : e u = u') :
    Nonempty ((G.comap e).induce {w | w ≠ u} ≃g G.induce {w | w ≠ u'}) := by
  subst hu
  refine ⟨{ toEquiv := e.subtypeEquiv (fun a => by simp), map_rel_iff' := ?_ }⟩
  intro a b
  exact Iff.rfl

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_514260.main := by
  intro h1 h2 V W _ _ G H h3 hyp
  classical
  obtain ⟨f, hf⟩ := hyp
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr f
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eW : W ≃ Fin (Fintype.card V) := (Fintype.equivFin W).trans (finCongr hc.symm)
  let g : Fin (Fintype.card V) ≃ Fin (Fintype.card V) := eV.symm.trans (f.trans eW)
  have hf' : ∀ v, Nonempty (G.induce {w | w ≠ v} ≃g H.induce {w | w ≠ f v}) := hf
  have hypo : ∀ a : Fin (Fintype.card V),
      Nonempty ((G.comap eV.symm).induce {w | w ≠ a} ≃g
        (H.comap eW.symm).induce {w | w ≠ g a}) := by
    intro a
    obtain ⟨i1⟩ := induce_iso eV.symm G a (eV.symm a) rfl
    obtain ⟨i2⟩ := hf' (eV.symm a)
    obtain ⟨i3⟩ := induce_iso eW.symm H (g a) (f (eV.symm a)) (by simp [g])
    exact ⟨(i1.trans i2).trans i3.symm⟩
  have h3' : 3 ≤ Fintype.card (Fin (Fintype.card V)) := by simpa using h3
  have hd := h1 (G.comap eV.symm) (H.comap eW.symm) g h3' hypo
  obtain ⟨φ⟩ := h2 (G.comap eV.symm) (H.comap eW.symm) g h3' hypo hd
  exact ⟨(SimpleGraph.Iso.comap eV.symm G).symm.trans
    (φ.trans (SimpleGraph.Iso.comap eW.symm H))⟩

end OMA.R_mo_514260_R1
