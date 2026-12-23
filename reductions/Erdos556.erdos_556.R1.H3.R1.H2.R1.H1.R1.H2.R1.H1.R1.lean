import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1`

Clean 2-way split of `Case0` (`r_o = 0`: `Fin 33` graph with no odd cycle of length `>= 9`
and `alpha(G) <= 13` satisfies `sum_v deg_G(v) <= 350`):
- `H1`: Odd-Ear Parity Miracle — every 2-connected non-bipartite `C_{>=9}`-odd-free block is `C_{>=13}`-free.
- `H2`: Block-Cut + Kopylov/Bollobas/Disintegration bound — `r_o = 0`, `alpha(G) <= 13`, and `H1` imply `sum_v deg_G(v) <= 350`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph
open Classical

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 33)) (B : Finset (Fin 33)),
    (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce (B : Set (Fin 33))).induce {u | u ≠ v}).Connected) →
    ¬ (G.induce (B : Set (Fin 33))).IsBipartite →
    (∀ L : ℕ, 9 ≤ L → Odd L → ¬ (cycleGraph L ⊑ G.induce (B : Set (Fin 33)))) →
    ∀ c : ℕ, 13 ≤ c → ¬ (cycleGraph c ⊑ G.induce (B : Set (Fin 33)))

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 33),
    (∀ c : ℕ, 9 ≤ c → Odd c → ¬ (cycleGraph c ⊑ G)) →
    (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
    (∀ B : Finset (Fin 33),
      (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce (B : Set (Fin 33))).induce {u | u ≠ v}).Connected) →
      ¬ (G.induce (B : Set (Fin 33))).IsBipartite →
      ∀ c : ℕ, 13 ≤ c → ¬ (cycleGraph c ⊑ G.induce (B : Set (Fin 33)))) →
    ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card ≤ 350

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 G hnoOdd hAlpha
  refine h2 G hnoOdd hAlpha (fun B h2c hnb => h1 G B h2c hnb (fun L hL9 hLodd hsub => ?_))
  obtain ⟨f⟩ := hsub
  exact hnoOdd L hL9 hLodd ⟨⟨⟨fun x => (f x).1, fun h => f.toHom.map_rel h⟩,
    fun _ _ h => f.injective (Subtype.ext h)⟩⟩

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
