import FormalConjectures.Paper.ReedOmegaDeltaChi
import Mathlib

/-!
# Reed's ω Δ χ conjecture: arbitrary vertex type, from two *restricted finite-graph* statements

Reed's conjecture is stated for an arbitrary vertex type, `∀ {V} (G : SimpleGraph V), 2χ ≤ ω+Δ+2`,
with the two `ℕ∞`-valued invariants `G.ecliqueNum` and `G.emaxDegree`. The evidence for it is about
*finite* graphs, where the relevant numbers are the `ℕ`-valued `G.cliqueNum` and `G.maxDegree`. This
reduction carries the conjecture over to an arbitrary vertex type and, in the same step, splits the
finite-graph statement at the point `Δ = ω + 2`:

* `H1` — the finite-graph statement in the **near-Brooks range** `Δ ≤ ω + 2`. This range is settled
  mathematics. Brooks' theorem, in its precise form: a connected graph with maximum degree `Δ ≥ 3`
  that is neither complete nor an odd cycle satisfies `χ ≤ Δ`; consequently `χ ≤ Δ` whenever
  `ω < Δ` (the excluded cases are complete graphs, where `ω = Δ + 1`, and odd cycles, where
  `Δ = 2` and `ω = Δ`), so that `2χ ≤ 2Δ ≤ ω + Δ + 2`; and the case `ω ≥ Δ` is greedy colouring,
  which gives `χ ≤ Δ + 1 ≤ ω + 1`
  and hence `2χ ≤ 2ω + 2 ≤ ω + Δ + 2`. This file *assumes* `H1` rather than proving it: the
  reduction's task is to move the statement between formulations, and re-deriving Brooks is not part
  of it.
* `H2` — the finite-graph statement in the **wide gap** `ω + 2 < Δ`, i.e. `ω ≤ Δ − 3`. This contains
  the open core of Reed's conjecture; the smallest cases still open are the triangle-free ones with
  `Δ = 5` or `Δ = 7`.
  Everything the reduction does is reduce the arbitrary-`V` statement to this finite-graph statement,
  with the near-Brooks half carved off.

The cut here is not the cut of `@marcusbuffett`'s merged reduction
`ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1`, which splits the *conjecture* according to
`emaxDegree ≤ ecliqueNum` (i.e. `ω ≥ Δ`) versus `ecliqueNum < emaxDegree` (credited here); this file
instead splits the *finite-graph statement* at the point `Δ = ω + 2`, in the `ℕ`-valued vocabulary
`cliqueNum`/`maxDegree` of the finite formulation.

Proved in this file (no hypothesis):
* the finite/infinite API bridge `G.emaxDegree = (G.maxDegree : ℕ∞)` and
  `G.ecliqueNum = (G.cliqueNum : ℕ∞)`, so the two formulations speak about the same numbers;
* the de Bruijn–Erdős compactness step — `G` is `n`-colourable as soon as every finite induced
  subgraph is — together with the `ℕ∞` halving arithmetic that turns the pointwise bound on
  induced subgraphs into the bound on `G` itself;
* the two induced-subgraph monotonicity facts the compactness step consumes.
-/

open SimpleGraph



namespace OMA.ReedCompactness


/- Colouring compactness (de Bruijn–Erdős) in the `Finset`-indexed form used by the compactness lemma below. -/



/-- de Bruijn–Erdős, `Finset` form: a graph is `n`-colourable as soon as every finite induced
subgraph is. -/
theorem colorable_of_forall_induce {V : Type} (G : SimpleGraph V) (n : ℕ)
    (h : ∀ S : Finset V, (G.induce (S : Set V)).Colorable n) : G.Colorable n := by
  classical
  have key : ∀ G' : G.Subgraph, G'.verts.Finite → (G'.coe →g completeGraph (Fin n)) := by
    intro G' hfin
    haveI : Fintype ↥G'.verts := hfin.fintype
    have hS : (G.induce (G'.verts : Set V)).Colorable n := by
      have hh := h hfin.toFinset
      rwa [hfin.coe_toFinset] at hh
    exact (hS.some).comp ⟨fun v => v, fun huv => G'.adj_sub huv⟩
  exact SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom key





/-- `ecliqueNum` does not increase on a finite induced subgraph. -/
lemma ecliqueNum_induce_le {V : Type} (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).ecliqueNum ≤ G.ecliqueNum := by
  classical
  unfold SimpleGraph.ecliqueNum
  refine iSup_le fun t => iSup_le fun ht => ?_
  have hc : G.IsClique (Subtype.val '' (t : Set ↥(S : Set V))) := by
    rw [← SimpleGraph.isClique_induce_iff]; exact ht
  have hcl : G.IsClique ((t.image (Function.Embedding.subtype (· ∈ (S : Set V))) : Finset V) : Set V) := by
    convert hc using 2
    ext y; simp [Finset.coe_image, Set.mem_image]
  have hcard : (t.image (Function.Embedding.subtype (· ∈ (S : Set V)))).card = t.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have := le_iSup₂ (f := fun (s : Finset V) (_ : G.IsClique (s : Set V)) => (s.card : ℕ∞))
    (t.image (Function.Embedding.subtype (· ∈ (S : Set V)))) hcl
  rwa [hcard] at this

/-- `emaxDegree` does not increase on a finite induced subgraph. -/
lemma emaxDegree_induce_le {V : Type} (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).emaxDegree ≤ G.emaxDegree := by
  classical
  unfold SimpleGraph.emaxDegree SimpleGraph.edegree
  refine iSup_le fun x => ?_
  have h1 : ((G.induce (S : Set V)).neighborSet x).encard ≤ (G.neighborSet (x : V)).encard := by
    have himg : (Subtype.val '' ((G.induce (S : Set V)).neighborSet x)).encard
        = ((G.induce (S : Set V)).neighborSet x).encard :=
      Subtype.val_injective.encard_image _
    rw [← himg]
    refine Set.encard_le_encard ?_
    rintro y ⟨a, ha, rfl⟩
    have ha' : (G.induce (S : Set V)).Adj x a := ha
    simpa using ha'
  exact h1.trans (le_iSup (fun v : V => (G.neighborSet v).encard) (x : V))

/-- Integer halving for `ℕ∞`: `2x ≤ N` forces `x ≤ N/2`. -/
lemma le_half_of_two_mul_le {x : ℕ∞} {N : ℕ} (h : 2 * x ≤ (N : ℕ∞)) :
    x ≤ ((N / 2 : ℕ) : ℕ∞) := by
  rcases eq_or_ne x ⊤ with hx | hx
  · subst hx
    rw [ENat.mul_top (by norm_num)] at h
    exact absurd h (by simp)
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hx
  rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.cast_le] at h
  rw [Nat.cast_le]
  omega

/-- de Bruijn–Erdős compactness for Reed's inequality: the bound for every finite induced
subgraph implies the bound for `G`. -/
theorem compact_colourable : ∀ {V : Type} (G : SimpleGraph V),
    (∀ S : Finset V,
      2 * (G.induce (S : Set V)).chromaticNumber ≤
        (G.induce (S : Set V)).ecliqueNum + (G.induce (S : Set V)).emaxDegree + 2) →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2 := by
  intro V G h
  rcases eq_or_ne G.emaxDegree ⊤ with hD | hD
  · rw [hD]
    simp
  rcases eq_or_ne G.ecliqueNum ⊤ with hW | hW
  · rw [hW]
    simp
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hD
  obtain ⟨w, hw⟩ := ENat.ne_top_iff_exists.mp hW
  -- every finite induced subgraph is `(w+d+2)/2`-colourable
  have hcol : ∀ S : Finset V, (G.induce (S : Set V)).Colorable ((w + d + 2) / 2) := by
    intro S
    have hS := h S
    have hω : (G.induce (S : Set V)).ecliqueNum ≤ (w : ℕ∞) := by rw [hw]; exact ecliqueNum_induce_le G S
    have hΔ : (G.induce (S : Set V)).emaxDegree ≤ (d : ℕ∞) := by rw [hd]; exact emaxDegree_induce_le G S
    have hcast : ((w + d + 2 : ℕ) : ℕ∞) = (w : ℕ∞) + (d : ℕ∞) + 2 := by push_cast; ring
    have h2 : 2 * (G.induce (S : Set V)).chromaticNumber ≤ ((w + d + 2 : ℕ) : ℕ∞) := by
      refine hS.trans ?_
      rw [hcast]
      gcongr
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_half_of_two_mul_le h2)
  have hchi : G.chromaticNumber ≤ (((w + d + 2) / 2 : ℕ) : ℕ∞) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_of_forall_induce G _ hcol)
  have hfinal : 2 * (((w + d + 2) / 2 : ℕ) : ℕ∞) ≤ (G.ecliqueNum + G.emaxDegree + 2) := by
    rw [← hw, ← hd, ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
    omega
  calc 2 * G.chromaticNumber ≤ 2 * (((w + d + 2) / 2 : ℕ) : ℕ∞) := by gcongr
    _ ≤ G.ecliqueNum + G.emaxDegree + 2 := hfinal

end OMA.ReedCompactness

/- ## The bridge between the finite and the arbitrary-vertex formulation -/

namespace OMA.ReedBridge

theorem edegree_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.edegree v = (G.degree v : ℕ∞) := by
  rw [SimpleGraph.edegree, Set.encard_eq_coe_toFinset_card, SimpleGraph.degree,
    SimpleGraph.neighborFinset_def]

/-- **The maximum-degree bridge.** On a finite vertex type the extended (`ℕ∞`) maximum degree is the
cast of the `ℕ`-valued `G.maxDegree`. -/
theorem emaxDegree_eq_maxDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.emaxDegree = (G.maxDegree : ℕ∞) := by
  rw [SimpleGraph.emaxDegree]
  have hfun : (fun v => G.edegree v) = fun v => (G.degree v : ℕ∞) := by
    funext v; exact edegree_eq_degree G v
  rw [hfun]
  rcases isEmpty_or_nonempty V with hV | hV
  · -- no vertices: both sides are `0`
    rw [iSup_of_empty, SimpleGraph.maxDegree_of_subsingleton]
    rfl
  · refine le_antisymm (iSup_le fun v => ?_) ?_
    · exact_mod_cast G.degree_le_maxDegree v
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      rw [hv]
      exact le_iSup (fun v => (G.degree v : ℕ∞)) v

/- ## The clique number bridge -/

/-- **The clique-number bridge.** On a finite vertex type the extended (`ℕ∞`) clique number
`⨆ (s : Finset V) (_ : G.IsClique s), #s` is the cast of the `ℕ`-valued
`G.cliqueNum = sSup {n | ∃ s, G.IsNClique n s}`.

No `DecidableEq` is needed: `Finset V`, `IsClique` and the `ℕ∞`-supremum are all decidable-equality
free, and the two Mathlib facts used (`IsClique.card_le_cliqueNum`,
`exists_isNClique_cliqueNum`) are unconditional.

Note the universe: `SimpleGraph.ecliqueNum` is declared as `{V : Type}` (universe `0`), not
`{V : Type*}`, so this lemma (and the extended Reed statement) live at universe `0`; `maxDegree` /
`emaxDegree` are universe polymorphic, but the bridge is stated where both sides make sense. -/
theorem ecliqueNum_eq_cliqueNum {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.ecliqueNum = (G.cliqueNum : ℕ∞) := by
  rw [SimpleGraph.ecliqueNum]
  refine le_antisymm (iSup₂_le fun s hs => ?_) ?_
  · -- every clique is no bigger than `cliqueNum`
    have h : s.card ≤ G.cliqueNum := SimpleGraph.IsClique.card_le_cliqueNum (tc := hs)
    exact_mod_cast h
  · -- `cliqueNum` is attained by an actual clique (so the `ℕ∞`-supremum reaches it)
    obtain ⟨s, hs, hcard⟩ := G.exists_isNClique_cliqueNum
    have h := le_iSup₂ (f := fun (t : Finset V) (_ : G.IsClique (t : Set V)) =>
      (Finset.card t : ℕ∞)) s hs
    rw [hcard] at h
    exact h

/- ## The finite/infinite bridge -/

/-- The finite/infinite bridge, proved: on a finite vertex type the two `ℕ∞`-valued invariants of
the conjecture are the casts of the `ℕ`-valued `cliqueNum` and `maxDegree` used by `H1` and `H2`. -/
theorem emaxDegree_ecliqueNum_bridge :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.emaxDegree = (G.maxDegree : ℕ∞) ∧ G.ecliqueNum = (G.cliqueNum : ℕ∞) :=
  fun {V} _ _ G _ => ⟨@emaxDegree_eq_maxDegree V _ _ G _, @ecliqueNum_eq_cliqueNum V _ G⟩

end OMA.ReedBridge

/- ## The reduction -/

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R3

open ReedOmegaDeltaChi

/-- The finite-graph statement in the **near-Brooks range** `Δ ≤ ω + 2`. It is a hypothesis of this
reduction, not something proved here: the range is settled mathematics (Brooks' theorem for `ω < Δ`,
greedy colouring for `ω ≥ Δ`), and `main` uses it only to dispose of the finite induced subgraphs
that fall in it. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let ω := G.cliqueNum
    let Δ := G.maxDegree
    Δ ≤ ω + 2 → 2 * G.chromaticNumber ≤ (ω : ℕ∞) + (Δ : ℕ∞) + 2

/-- The finite-graph statement in the **wide gap** `ω + 2 < Δ`: the open core of Reed's conjecture in
finite language; the smallest cases still open are triangle-free with `Δ = 5` or `Δ = 7`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let ω := G.cliqueNum
    let Δ := G.maxDegree
    ω + 2 < Δ → 2 * G.chromaticNumber ≤ (ω : ℕ∞) + (Δ : ℕ∞) + 2

/-- **The reduction.** Every finite induced subgraph of `G` is in the near-Brooks range or in the
wide gap, so `H1` and `H2` bound it; compactness (proved above) then transfers the bound to `G`. -/
theorem main : H1 → H2 → type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture := by
  classical
  intro h1 h2 V G
  refine OMA.ReedCompactness.compact_colourable G fun S => ?_
  have key : 2 * (G.induce (S : Set V)).chromaticNumber ≤
      ((G.induce (S : Set V)).cliqueNum : ℕ∞) +
        ((G.induce (S : Set V)).maxDegree : ℕ∞) + 2 := by
    by_cases hle : (G.induce (S : Set V)).maxDegree ≤ (G.induce (S : Set V)).cliqueNum + 2
    · exact h1 (G.induce (S : Set V)) hle
    · exact h2 (G.induce (S : Set V)) (by omega)
  obtain ⟨e₁, e₂⟩ := OMA.ReedBridge.emaxDegree_ecliqueNum_bridge (G.induce (S : Set V))
  rw [e₁, e₂]
  exact key

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R3
