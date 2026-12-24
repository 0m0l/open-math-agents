import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H1.R1`

Splits `n = 9` (`R_3(C_9) <= 33`) by pigeonhole on the `33 * 32 = 1056` directed edges of `K_33`
into two independent statements:
* `H1`: Independence floor `alpha(c i) <= 13` for every colour class of a `C_9`-free
  3-edge-colouring of `K_33`.
* `H2`: Extremal density bound `sum_v deg_G(v) <= 350` (i.e., `e(G) <= 175`) for every
  `C_9`-free simple graph `G` on `Fin 33` with independence number at most `13`.

Since `3 * 350 = 1050 < 1056`, at least one colour class has degree sum at least `352 > 350`,
yielding a monochromatic `C_9`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1

open SimpleGraph
open Classical

/-- Independence floor at `n = 9`: in any `C_9`-free 3-edge-colouring of `K_33`, every
independent set of any colour class has cardinality at most `13`. -/
def H1 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 33),
    (⊤ : SimpleGraph (Fin 33)).IsEdgeColouring c →
    (∀ i, ¬ (cycleGraph 9 ⊑ c i)) →
    ∀ i, ∀ S : Finset (Fin 33),
      (∀ u ∈ S, ∀ v ∈ S, ¬ (c i).Adj u v) → S.card ≤ 13

/-- Extremal Turan-Ramsey bound at `n = 9`: every `C_9`-free simple graph on `Fin 33` with
independence number at most `13` has total degree sum at most `350` (at most `175` edges). -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 33),
    ¬ (cycleGraph 9 ⊑ G) →
    (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
    ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card ≤ 350

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1.H1 := by
  intro hAlpha hDeg c hc
  by_contra hNo
  have hNo' : ∀ i, ¬ (cycleGraph 9 ⊑ c i) := fun i hi => hNo ⟨i, hi⟩
  have hBound : ∀ i : Fin 3, ∑ v : Fin 33, (Finset.univ.filter ((c i).Adj v)).card ≤ 350 := by
    intro i
    exact hDeg (c i) (hNo' i) (hAlpha c hc hNo' i)
  have hSumLe : ∑ i : Fin 3, ∑ v : Fin 33, (Finset.univ.filter ((c i).Adj v)).card ≤ 1050 := by
    calc ∑ i : Fin 3, ∑ v : Fin 33, (Finset.univ.filter ((c i).Adj v)).card
        ≤ ∑ _i : Fin 3, 350 := Finset.sum_le_sum (fun i _ => hBound i)
      _ = 1050 := by decide
  have hRow : ∀ v : Fin 33,
      ∑ i : Fin 3, (Finset.univ.filter ((c i).Adj v)).card ≥ 32 := by
    intro v
    have hSub : (Finset.univ.erase v) ⊆
        Finset.univ.biUnion (fun i : Fin 3 => Finset.univ.filter ((c i).Adj v)) := by
      intro w hw
      have hne : v ≠ w := (Finset.mem_erase.mp hw).1.symm
      have htop : (⊤ : SimpleGraph (Fin 33)).Adj v w := hne
      have hsup : (⨆ i, c i).Adj v w := hc.1 ▸ htop
      obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hsup
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hi⟩⟩
    have hCard1 : (Finset.univ.erase v).card = 32 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    calc 32 = (Finset.univ.erase v).card := hCard1.symm
      _ ≤ (Finset.univ.biUnion (fun i : Fin 3 => Finset.univ.filter ((c i).Adj v))).card :=
          Finset.card_le_card hSub
      _ ≤ ∑ i : Fin 3, (Finset.univ.filter ((c i).Adj v)).card := Finset.card_biUnion_le
  have hSumGe : 1056 ≤ ∑ i : Fin 3, ∑ v : Fin 33, (Finset.univ.filter ((c i).Adj v)).card := by
    rw [Finset.sum_comm]
    calc 1056 = ∑ _v : Fin 33, 32 := by decide
      _ ≤ ∑ v : Fin 33, ∑ i : Fin 3, (Finset.univ.filter ((c i).Adj v)).card :=
          Finset.sum_le_sum (fun v _ => hRow v)
  omega

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1
