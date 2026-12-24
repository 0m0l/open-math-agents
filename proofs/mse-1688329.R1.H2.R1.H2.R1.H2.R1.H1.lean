import OMAReductions.R_mse_1688329_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Every part comes from deleting a vertex set: a proper nonempty vertex set always contains a
vertex with at most two neighbours inside it. -/

namespace OMA.P_mse_1688329_R1_H2_R1_H2_R1_H2_R1_H1

variable {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]

/-- Removing one vertex from `S` lowers the inner degree sum by at most twice its inner degree. -/
theorem peel (S : Finset W) (u : W) (hu : u ∈ S) :
    ∑ x ∈ S, (K.neighborFinset x ∩ S).card ≤
      ∑ x ∈ S.erase u, (K.neighborFinset x ∩ S.erase u).card +
        2 * (K.neighborFinset u ∩ S).card := by
  rw [← Finset.add_sum_erase S _ hu]
  have h1 : ∀ x ∈ S.erase u, (K.neighborFinset x ∩ S).card ≤
      (K.neighborFinset x ∩ S.erase u).card + (if K.Adj u x then 1 else 0) := by
    intro x _
    by_cases h : K.Adj u x
    · rw [if_pos h]
      refine (Finset.card_le_card (t := insert u (K.neighborFinset x ∩ S.erase u)) ?_).trans
        (Finset.card_insert_le _ _)
      intro y hy
      obtain ⟨h2, h3⟩ := Finset.mem_inter.mp hy
      by_cases e : y = u
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr
          ⟨h2, Finset.mem_erase.mpr ⟨e, h3⟩⟩))
    · rw [if_neg h, Nat.add_zero]
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨h2, h3⟩ := Finset.mem_inter.mp hy
      refine Finset.mem_inter.mpr ⟨h2, Finset.mem_erase.mpr ⟨?_, h3⟩⟩
      rintro rfl
      exact h ((K.mem_neighborFinset x y).mp h2).symm
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at h2
  have h3 : ((S.erase u).filter fun x => K.Adj u x).card ≤ (K.neighborFinset u ∩ S).card := by
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_inter.mpr ⟨(K.mem_neighborFinset u y).mpr h5, Finset.mem_of_mem_erase h4⟩
  omega

/-- Edge count of proper vertex sets. -/
theorem count (esc : ∀ U : Finset W, U.Nonempty → U ≠ Finset.univ →
      ∃ u ∈ U, (K.neighborFinset u ∩ U).card ≤ 2) (n : ℕ) :
    ∀ S : Finset W, S.card = n + 2 → S ≠ Finset.univ →
      ∑ x ∈ S, (K.neighborFinset x ∩ S).card + 6 ≤ 4 * (n + 2) := by
  induction n with
  | zero =>
    intro S hS _
    have h : ∑ x ∈ S, (K.neighborFinset x ∩ S).card ≤ S.card • 1 := by
      refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
      have h1 : K.neighborFinset x ∩ S ⊆ S.erase x := by
        intro y hy
        obtain ⟨h2, h3⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_erase.mpr ⟨((K.mem_neighborFinset x y).mp h2).ne.symm, h3⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem hx] at h2
      omega
    rw [hS] at h
    simp only [smul_eq_mul] at h
    omega
  | succ n ih =>
    intro S hS hne
    obtain ⟨u, hu, hu2⟩ := esc S (Finset.card_pos.mp (by omega)) hne
    have h1 := peel K S u hu
    have h2 := ih (S.erase u) (by rw [Finset.card_erase_of_mem hu]; omega)
      (fun h => Finset.notMem_erase u S (h ▸ Finset.mem_univ u))
    omega

end OMA.P_mse_1688329_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_1688329_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro W _ _ K _ ⟨hc, hd, hE, hU⟩
  have esc : ∀ U : Finset W, U.Nonempty → U ≠ Finset.univ →
      ∃ u ∈ U, (K.neighborFinset u ∩ U).card ≤ 2 := by
    intro U h1 h2
    by_contra h
    push Not at h
    exact h2 (hU U h1 fun u hu => h u hu)
  have nb : ∀ v, ∃ w, K.Adj v w ∧ K.degree w = 3 := by
    intro v
    by_contra no
    push Not at no
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [K.card_neighborFinset_eq_degree]; have := hd v; omega :
        0 < (K.neighborFinset v).card)
    have hvw := (K.mem_neighborFinset v w).mp hw
    obtain ⟨u, hu, hu2⟩ := esc (Finset.univ.erase v)
      ⟨w, Finset.mem_erase.mpr ⟨hvw.ne.symm, Finset.mem_univ _⟩⟩
      (fun h => Finset.notMem_erase v Finset.univ (Finset.eq_univ_iff_forall.mp h v))
    have h1 : (K.neighborFinset u).erase v ⊆ K.neighborFinset u ∩ Finset.univ.erase v := by
      intro y hy
      obtain ⟨h2, h3⟩ := Finset.mem_erase.mp hy
      exact Finset.mem_inter.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩⟩
    have h2 := Finset.card_le_card h1
    have h3 := hd u
    by_cases h : K.Adj v u
    · have h4 := no u h
      have h5 := Finset.pred_card_le_card_erase (s := K.neighborFinset u) (a := v)
      rw [K.card_neighborFinset_eq_degree] at h5
      omega
    · rw [Finset.erase_eq_of_notMem (fun h6 => h ((K.mem_neighborFinset u v).mp h6).symm),
        K.card_neighborFinset_eq_degree] at h2
      omega
  refine ⟨nb, ?_, ?_, ?_⟩
  · have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.univ.filter fun v => 3 < K.degree v)
      (t := Finset.univ.filter fun v => K.degree v = 3) K.Adj
    have h2 := Finset.card_nsmul_le_sum (Finset.univ.filter fun v => 3 < K.degree v)
      (fun b => ((Finset.univ.filter fun v => K.degree v = 3).bipartiteAbove K.Adj b).card) 4 (by
        intro b hb
        have hb := (Finset.mem_filter.mp hb).2
        have h3 : K.neighborFinset b ⊆
            (Finset.univ.filter fun v => K.degree v = 3).bipartiteAbove K.Adj b := by
          intro y hy
          have hy := (K.mem_neighborFinset b y).mp hy
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hy⟩
          rcases hE b y hy with h | h
          · omega
          · exact h
        have h4 := Finset.card_le_card h3
        rw [K.card_neighborFinset_eq_degree] at h4
        exact le_trans hb h4)
    have h5 := Finset.sum_le_card_nsmul (Finset.univ.filter fun v => K.degree v = 3)
      (fun a => ((Finset.univ.filter fun v => 3 < K.degree v).bipartiteBelow K.Adj a).card) 2 (by
        intro a ha
        have ha := (Finset.mem_filter.mp ha).2
        obtain ⟨w, hw, hw3⟩ := nb a
        have h3 : (Finset.univ.filter fun v => 3 < K.degree v).bipartiteBelow K.Adj a ⊆
            (K.neighborFinset a).erase w := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
          have hy1 := (Finset.mem_filter.mp hy1).2
          refine Finset.mem_erase.mpr ⟨?_, (K.mem_neighborFinset a y).mpr hy2.symm⟩
          rintro rfl
          omega
        have h4 := Finset.card_le_card h3
        rw [Finset.card_erase_of_mem ((K.mem_neighborFinset a w).mpr hw),
          K.card_neighborFinset_eq_degree, ha] at h4
        exact h4)
    simp only [smul_eq_mul] at h2 h5
    omega
  · obtain ⟨v⟩ := hc.nonempty
    obtain ⟨a, _, ha⟩ := nb v
    have h1 := K.degree_lt_card_verts a
    have h2 : (Finset.univ.erase a).card = Fintype.card W - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    have h3 := count K esc (Fintype.card W - 3) (Finset.univ.erase a) (by omega)
      (fun h => Finset.notMem_erase a Finset.univ (Finset.eq_univ_iff_forall.mp h a))
    have h4 := peel K Finset.univ a (Finset.mem_univ a)
    simp only [Finset.inter_univ, K.card_neighborFinset_eq_degree] at h4
    omega
  · intro S hS hne h3 hcl
    have hne2 : Sᶜ ≠ Finset.univ := by
      intro h
      obtain ⟨s, hs⟩ := hS
      exact Finset.mem_compl.mp (h ▸ Finset.mem_univ s) hs
    have hn : Sᶜ.Nonempty := by
      by_contra h
      exact hne ((Finset.compl_eq_empty_iff S).mp (Finset.not_nonempty_iff_eq_empty.mp h))
    obtain ⟨b, hb, hb2⟩ := esc Sᶜ hn hne2
    have hbS := Finset.mem_compl.mp hb
    have h4 := Finset.card_inter_add_card_sdiff (K.neighborFinset b) S
    rw [Finset.sdiff_eq_inter_compl, K.card_neighborFinset_eq_degree] at h4
    refine ⟨b, ?_, by omega⟩
    have h5 := hd b
    by_contra h6
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (K.neighborFinset b ∩ S).card)
    obtain ⟨h7, h8⟩ := Finset.mem_inter.mp hs
    exact hbS (hcl s h8 b ((K.mem_neighborFinset b s).mp h7).symm (by omega))
