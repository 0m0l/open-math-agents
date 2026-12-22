import OMAReductions.R_Erdos1174_erdos_1174_parts_i_R1
import Mathlib

-- Step Erdos1174.erdos_1174.parts.i.R1.H1: the bridge from a symmetric irreflexive relation with
-- no four pairwise related points to a K4-free simple graph, and from symmetric two-argument
-- colourings to colourings of unordered pairs.

/-!
The graph is the relation itself. A 4-clique is a set {a, b, c, d} of four distinct, pairwise
adjacent vertices, which the hypothesis on the relation forbids. A colouring of unordered pairs
gives the symmetric colouring (u, v) to c s(u, v), and its monochromatic triangle is the one wanted.
-/

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_i_R1.H1 := by
  rintro ⟨V, E, hsym, hirr, h4, hc⟩
  refine ⟨V, SimpleGraph.mk E ⟨fun u v h => hsym u v h⟩ ⟨fun u h => hirr u h⟩, ?_, ?_⟩
  · intro s hs
    classical
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsd⟩ := Finset.card_eq_four.mp hs.card_eq
    subst hsd
    have hq := hs.isClique
    exact h4 a b c d (hq (by simp) (by simp) hab) (hq (by simp) (by simp) hac)
      (hq (by simp) (by simp) had) (hq (by simp) (by simp) hbc) (hq (by simp) (by simp) hbd)
      (hq (by simp) (by simp) hcd)
  · intro c
    exact hc (fun u v => c s(u, v)) (fun u v => by rw [Sym2.eq_swap])
