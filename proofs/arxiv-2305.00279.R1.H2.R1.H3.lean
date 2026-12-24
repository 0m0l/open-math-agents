import OMAReductions.R_arxiv_2305_00279_R1_H2_R1
import Mathlib

/-!
At a separating vertex v, weight the two sides by the numbers of
neighbors on the opposite side, with opposite signs. The Laplacian
keeps the weights at neighbors of v and vanishes elsewhere. Applying
it again at a non-neighbor detects any common neighbor with v.
-/
-- Credit: @pankajarm

open scoped Classical

theorem OMA.solution : OMA.R_arxiv_2305_00279_R1_H2_R1.H3 := by
  intro n G L hL v S hv hcut hA hB i j hvi hij hj
  let A := Finset.univ.filter (fun u => G.Adj v u ∧ u ∈ S)
  let B := Finset.univ.filter (fun u => G.Adj v u ∧ u ∉ S)
  have hapos : 0 < A.card := by
    obtain ⟨u, hu, he⟩ := hA
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hu⟩⟩
  have hbpos : 0 < B.card := by
    obtain ⟨u, hu, he⟩ := hB
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hu⟩⟩
  let f : Fin n → ℂ := fun u =>
    if u ∈ S then (B.card : ℂ) else if u = v then 0 else -(A.card : ℂ)
  have hfv : f v = 0 := by simp [f, hv]
  have hsame (u w : Fin n) (hu : u ≠ v) (hw : w ≠ v) (e : G.Adj u w) :
      f u = f w := by
    have hs : u ∈ S ↔ w ∈ S :=
      ⟨fun h => (hcut u h w e).resolve_left hw,
       fun h => (hcut w h u e.symm).resolve_left hu⟩
    simp only [f, hs, if_neg hu, if_neg hw]
  have hzero : L f v = 0 := by
    have hsplit (u : Fin n) :
        (if G.Adj v u then f v - f u else 0) =
          (if G.Adj v u ∧ u ∈ S then -(B.card : ℂ) else 0) +
          (if G.Adj v u ∧ u ∉ S then (A.card : ℂ) else 0) := by
      by_cases hu : G.Adj v u
      · have huv := hu.ne.symm
        by_cases hs : u ∈ S <;> simp [hu, hfv, f, hs, huv]
      · simp [hu]
    unfold L
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (A.card : ℂ) * -(B.card : ℂ) + (B.card : ℂ) * (A.card : ℂ) = 0
    ring
  have hLf (u : Fin n) : L f u = if G.Adj v u then f u else 0 := by
    by_cases he : u = v
    · subst u
      simp [hzero]
    unfold L
    rw [Finset.sum_eq_single v]
    · rw [hfv, sub_zero, G.adj_comm]
    · intro w _ hw
      split_ifs with e
      · exact sub_eq_zero.mpr (hsame u w he hw e)
      · rfl
    · simp
  have hfix := hL f (fun u => by rw [hLf]; split_ifs <;> simp)
  by_contra hmiss
  have hfj : f j ≠ 0 := by
    have ha : (A.card : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
    have hb : (B.card : ℂ) ≠ 0 := by exact_mod_cast hbpos.ne'
    by_cases hs : j ∈ S <;> simp [f, hs, hj, ha, hb]
  let C := Finset.univ.filter (fun u => G.Adj j u ∧ G.Adj v u)
  have hcpos : 0 < C.card := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm, hvi⟩⟩
  have hLj : L f j = 0 := by rw [hLf, if_neg hmiss]
  have heval : L (L f) j = (C.card : ℂ) * (-f j) := by
    have heach (u : Fin n) :
        (if G.Adj j u then L f j - L f u else 0) =
          if G.Adj j u ∧ G.Adj v u then -f j else 0 := by
      rw [hLj, hLf]
      by_cases e : G.Adj j u
      · by_cases h : G.Adj v u
        · simp [e, h, hsame j u hj h.ne.symm e]
        · simp [e, h]
      · simp [e]
    change (∑ u : Fin n, if G.Adj j u then L f j - L f u else 0) = _
    simp_rw [heach]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hfix, hLj] at heval
  exact mul_ne_zero (by exact_mod_cast hcpos.ne') (neg_ne_zero.mpr hfj) heval.symm
