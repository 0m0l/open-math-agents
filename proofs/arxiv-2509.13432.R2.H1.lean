import OMAReductions.R_arxiv_2509_13432_R2
import Mathlib


/-!
Step arxiv-2509.13432.R2.H1 (credit: @lennyRug).
Vertex-transitivity makes all in-degrees equal, and they sum to `2 n`, so every in-degree is `2`.
Counting edges gives Hall's condition for the out-neighbourhoods, so Hall's theorem yields an
injective (hence bijective) choice `f` of out-neighbours.  The other out-neighbour `g` is then
injective too, because a vertex has only two in-neighbours and one of them is used by `f`.
-/

namespace OMA.Fact2

open OMA.S_arxiv_2509_13432

theorem factor (n : ℕ) (hn : 0 < n) (edge : Fin n → Fin n → Prop)
    (hvt : vertexTransitive edge) (hout : ∀ v, {u | edge v u}.ncard = 2) :
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, edge v (F i v)) ∧ (∀ v u, edge v u → ∃! i, F i v = u) := by
  classical
  have hNcard : ∀ v, ((Finset.univ : Finset (Fin n)).bipartiteAbove edge v).card = 2 := by
    intro v
    rw [← hout v, ← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [Finset.mem_bipartiteAbove]
  have hIconst : ∀ x y, ((Finset.univ : Finset (Fin n)).bipartiteBelow edge x).card
      = ((Finset.univ : Finset (Fin n)).bipartiteBelow edge y).card := by
    intro x y
    obtain ⟨σ, hσ, hauto⟩ := hvt x y
    refine Finset.card_bij (fun u _ => σ u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and] at hu ⊢
      have h := (hauto u x).2 hu
      rwa [hσ] at h
    · intro a _ b _ h
      exact σ.injective h
    · intro w hw
      simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨σ.symm w, ?_, by simp⟩
      exact (hauto (σ.symm w) x).1 (by rw [Equiv.apply_symm_apply, hσ]; exact hw)
  have hIcard : ∀ u, ((Finset.univ : Finset (Fin n)).bipartiteBelow edge u).card = 2 := by
    intro u
    have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n))) edge
    rw [Finset.sum_congr rfl (fun v _ => hNcard v),
      Finset.sum_congr rfl (fun w _ => hIconst w u)] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact (Nat.eq_of_mul_eq_mul_left hn hsum).symm
  have hall : ∀ S : Finset (Fin n), S.card ≤
      (S.biUnion (fun v => (Finset.univ : Finset (Fin n)).bipartiteAbove edge v)).card := by
    intro S
    generalize hT : S.biUnion (fun v => (Finset.univ : Finset (Fin n)).bipartiteAbove edge v) = T
    have h1 : ∑ v ∈ S, (T.bipartiteAbove edge v).card = ∑ u ∈ T, (S.bipartiteBelow edge u).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow edge
    have h2 : ∀ v ∈ S, (T.bipartiteAbove edge v).card = 2 := by
      intro v hv
      rw [← hNcard v]
      congr 1
      ext u
      simp only [Finset.mem_bipartiteAbove, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hu
      rw [← hT]
      exact Finset.mem_biUnion.mpr ⟨v, hv, by simp [Finset.mem_bipartiteAbove, hu]⟩
    have h3 : ∀ u ∈ T, (S.bipartiteBelow edge u).card ≤ 2 := by
      intro u _
      rw [← hIcard u]
      apply Finset.card_le_card
      intro w hw
      simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and] at hw ⊢
      exact hw.2
    have h4 : S.card * 2 ≤ T.card * 2 := by
      calc S.card * 2 = ∑ v ∈ S, (T.bipartiteAbove edge v).card := by
            rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
        _ = ∑ u ∈ T, (S.bipartiteBelow edge u).card := h1
        _ ≤ ∑ u ∈ T, 2 := Finset.sum_le_sum h3
        _ = T.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
  have hfedge : ∀ v, edge v (f v) := fun v => by
    have h := hfmem v
    simpa [Finset.mem_bipartiteAbove] using h
  have hex : ∀ v, ∃ w, edge v w ∧ w ≠ f v := by
    intro v
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne
      (s := (Finset.univ : Finset (Fin n)).bipartiteAbove edge v) (by rw [hNcard v]; norm_num) (f v)
    exact ⟨w, by simpa [Finset.mem_bipartiteAbove] using hw, hne⟩
  choose g hgedge hgne using hex
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  have hginj : Function.Injective g := by
    intro v v' hvv
    by_contra hne
    obtain ⟨w, hw⟩ := hfbij.2 (g v)
    have hwne : w ≠ v := by
      rintro rfl
      exact hgne w hw.symm
    have hwne' : w ≠ v' := by
      rintro rfl
      exact hgne w (hvv.symm.trans hw.symm)
    have hsub : ({w, v, v'} : Finset (Fin n)) ⊆
        (Finset.univ : Finset (Fin n)).bipartiteBelow edge (g v) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and]
      rcases hz with h | h | h
      · rw [h, ← hw]
        exact hfedge w
      · rw [h]
        exact hgedge v
      · rw [h, hvv]
        exact hgedge v'
    have hc := Finset.card_le_card hsub
    rw [hIcard, Finset.card_insert_of_notMem (by simp [hwne, hwne']), Finset.card_pair hne] at hc
    omega
  have hgbij : Function.Bijective g := Finite.injective_iff_bijective.mp hginj
  refine ⟨![Equiv.ofBijective f hfbij, Equiv.ofBijective g hgbij], ?_, ?_⟩
  · intro v i
    fin_cases i
    · exact hfedge v
    · exact hgedge v
  · intro v u hvu
    have hpair : (Finset.univ : Finset (Fin n)).bipartiteAbove edge v = {f v, g v} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_bipartiteAbove, Finset.mem_univ, true_and]
        rcases hz with h | h
        · rw [h]
          exact hfedge v
        · rw [h]
          exact hgedge v
      · rw [hNcard v, Finset.card_pair (hgne v).symm]
    have hu : u = f v ∨ u = g v := by
      have hmem : u ∈ (Finset.univ : Finset (Fin n)).bipartiteAbove edge v := by
        simp [Finset.mem_bipartiteAbove, hvu]
      rw [hpair] at hmem
      simpa using hmem
    rcases hu with h | h
    · refine ⟨0, h.symm, ?_⟩
      intro j hj
      fin_cases j
      · rfl
      · exact absurd (hj.trans h) (hgne v)
    · refine ⟨1, h.symm, ?_⟩
      intro j hj
      fin_cases j
      · exact absurd (hj.trans h).symm (hgne v)
      · rfl

end OMA.Fact2

open OMA.Fact2 in
theorem OMA.solution : OMA.R_arxiv_2509_13432_R2.H1 := by
  intro n hn edge _ _ hvt hout
  exact factor n hn edge hvt hout
