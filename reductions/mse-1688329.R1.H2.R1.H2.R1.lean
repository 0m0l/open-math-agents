import OMAReductions.R_mse_1688329_R1_H2_R1
import Mathlib

/-! Passage to a critical core.
H1: every nonempty finite graph of minimum degree at least 3 contains a connected subgraph of
minimum degree at least 3 in which every edge has an end of degree exactly 3 and in which no
proper nonempty vertex set induces minimum degree at least 3.
H2: the open core. The conjecture for such critical graphs in which, in addition, two distinct
vertices have at most one common neighbour (no 4-cycle). -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R1_H2_R1
open OMA.S_mse_1688329

def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) →
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W) (_ : DecidableRel K.Adj)
    (f : K →g G), Function.Injective f ∧ (K.Connected ∧ (∀ w, 3 ≤ K.degree w) ∧
      (∀ a b, K.Adj a b → K.degree a = 3 ∨ K.degree b = 3) ∧
      (∀ U : Finset W, U.Nonempty →
        (∀ u ∈ U, 3 ≤ (K.neighborFinset u ∩ U).card) → U = Finset.univ))

def H2 : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W)
  [DecidableRel K.Adj], (K.Connected ∧ (∀ w, 3 ≤ K.degree w) ∧
      (∀ a b, K.Adj a b → K.degree a = 3 ∨ K.degree b = 3) ∧
      (∀ U : Finset W, U.Nonempty →
        (∀ u ∈ U, 3 ≤ (K.neighborFinset u ∩ U).card) → U = Finset.univ)) →
  (∀ a b, a ≠ b → (K.neighborFinset a ∩ K.neighborFinset b).card ≤ 1) → HasPowerOfTwoCycle K

theorem four {V : Type} (G : SimpleGraph V) {v a w b : V}
    (ha : G.Adj v a) (haw : G.Adj a w) (hb : G.Adj v b) (hbw : G.Adj b w)
    (hab : a ≠ b) (hw : w ≠ v) : HasPowerOfTwoCycle G := by
  let c : G.Walk v v := .cons ha (.cons haw (.cons hbw.symm (.cons hb.symm .nil)))
  refine ⟨v, c, 2, ?_, rfl⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by change 3 ≤ 4; decide⟩
  simp [c, SimpleGraph.Walk.isPath_def, ha.ne.symm, haw.ne, hb.ne.symm, hbw.ne.symm, hab, hw]

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hm _ _
  obtain ⟨W, _, _, K, _, f, hf, hK⟩ := h1 V G hm
  have key : HasPowerOfTwoCycle K := by
    by_cases h : ∀ a b, a ≠ b → (K.neighborFinset a ∩ K.neighborFinset b).card ≤ 1
    · exact h2 W K hK h
    · push_neg at h
      obtain ⟨a, b, hab, hc⟩ := h
      obtain ⟨c, hc1, d, hd1, hcd⟩ := Finset.one_lt_card.mp hc
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hc1 hd1
      exact four K hc1.1 hc1.2.symm hd1.1 hd1.2.symm hcd hab.symm
  obtain ⟨u, p, k, hp, hk⟩ := key
  exact ⟨f u, p.map f, k, hp.map hf, by rw [SimpleGraph.Walk.length_map, hk]⟩

end OMA.R_mse_1688329_R1_H2_R1_H2_R1
