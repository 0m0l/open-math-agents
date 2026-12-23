import OMAReductions.R_opg_m_n_cycle_covers_R1

/-!
Reduction opg-m-n-cycle-covers.R1.H1.R1. Credit: @bobjones523.

A nowhere-zero binary 8-flow is given by three even sets A, B, C covering every edge.
On the edges of A, prescribe a fourth even set D to coincide with B ∩ C. Extension is
an ordinary parity problem in the graph with A deleted. A cut having no remaining edges
must meet the prescribed set evenly. H1 asks for an 8-flow with this extra cut condition.
H2 is the general extension criterion, independent of flows and double covers.
The five output sets have respective indicators x, x+y+z+t, y+t, z+t, t over F₂.
For x=0 the pair (y,z) is nonzero. For x=1 the prescribed bit is t=yz.
These two facts make each edge occur twice.

For the flow approach to the Celmins–Preissmann conjecture see
*5-Cycle Double Covers, 4-Flows, and Catlin Reduction*, doi:10.1137/22M1472425.
-/

namespace OMA.R_opg_m_n_cycle_covers_R1_H1_R1

open OMA.S_opg_m_n_cycle_covers SimpleGraph
open scoped symmDiff

/-- Choose a covering triple whose common edges cross each cut supported on A evenly. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    3 ≤ G.maxDegree → (∃ v : V, Odd (G.degree v)) → G.Connected →
    ∃ A B C : Finset (Sym2 V),
      IsBinaryCycle G A ∧ IsBinaryCycle G B ∧ IsBinaryCycle G C ∧
      (∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B ∨ e ∈ C) ∧
      ∀ U : Finset V,
        (∀ u ∈ U, ∀ v ∉ U, G.Adj u v → s(u,v) ∈ A) →
        Even (∑ u ∈ U, ((Finset.univ \ U).filter fun v => s(u,v) ∈ A ∩ B ∩ C).card)

/-- Extend a prescribed characteristic function on A to an even edge set of G. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A F : Finset (Sym2 V)), A ⊆ G.edgeFinset → F ⊆ A →
    (∀ U : Finset V,
      (∀ u ∈ U, ∀ v ∉ U, G.Adj u v → s(u,v) ∈ A) →
      Even (∑ u ∈ U, ((Finset.univ \ U).filter fun v => s(u,v) ∈ F).card)) →
    ∃ D : Finset (Sym2 V), IsBinaryCycle G D ∧ ∀ e ∈ A, e ∈ D ↔ e ∈ F

/-- The symmetric difference of two even-cardinality finite sets has even cardinality. -/
theorem even_card_symmDiff {V : Type} [DecidableEq V] (A B : Finset V)
    (ha : Even A.card) (hb : Even B.card) : Even (A ∆ B).card := by
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  have hd : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  rw [Nat.even_iff] at *
  omega

private theorem xor_binary {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset (Sym2 V)} (ha : IsBinaryCycle G A) (hb : IsBinaryCycle G B) :
    IsBinaryCycle G (A ∆ B) := by
  constructor
  · intro e he
    rcases Finset.mem_symmDiff.mp he with h | h
    · exact ha.1 e h.1
    · exact hb.1 e h.1
  · intro v
    have hset : (Finset.univ.filter fun w => s(v,w) ∈ A ∆ B) =
        (Finset.univ.filter fun w => s(v,w) ∈ A) ∆
        (Finset.univ.filter fun w => s(v,w) ∈ B) := by
      ext w
      simp [Finset.mem_symmDiff]
    rw [hset]
    exact even_card_symmDiff _ _ (ha.2 v) (hb.2 v)

theorem main : H1 → H2 → OMA.R_opg_m_n_cycle_covers_R1.H1 := by
  classical
  intro hflow hext V _ _ G _ hbr hdeg hodd hconn
  obtain ⟨A, B, C, ha, hb, hc, allEdges, cuts⟩ := hflow V G hbr hdeg hodd hconn
  have hsub : A ∩ B ∩ C ⊆ A := fun e he =>
    (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1
  obtain ⟨D, hd, fixed⟩ := hext V G A (A ∩ B ∩ C)
    (fun e he => G.mem_edgeFinset.mpr (ha.1 e he)) hsub cuts
  let cover : Fin 5 → Finset (Sym2 V) := ![A, ((A ∆ B) ∆ C) ∆ D, B ∆ D, C ∆ D, D]
  refine ⟨cover, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact xor_binary (xor_binary (xor_binary ha hb) hc) hd
    · exact xor_binary hb hd
    · exact xor_binary hc hd
    · exact hd
  · intro e he
    have support := allEdges e he
    have prescription := fixed e
    have five : (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
    rw [five]
    by_cases ea : e ∈ A <;> by_cases eb : e ∈ B <;> by_cases ec : e ∈ C <;>
      by_cases ed : e ∈ D <;>
      simp_all [cover, Finset.filter_insert, Finset.filter_singleton, Finset.mem_symmDiff]

end OMA.R_opg_m_n_cycle_covers_R1_H1_R1
