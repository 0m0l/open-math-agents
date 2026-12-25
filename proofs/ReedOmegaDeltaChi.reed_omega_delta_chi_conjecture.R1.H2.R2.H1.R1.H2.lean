import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1
import Mathlib

/-! A coloring extension for the triangle-free branch of Reed’s conjecture. -/
-- Credit: @pankajarm
open SimpleGraph Finset
open scoped BigOperators ENat

/-- The neighbors receive one fresh color. The center can reuse any old color. -/
private theorem extendStar {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V)
    (ht : G.CliqueFree 3) (hk : 0 < k)
    (hc : (G.induce ((G.neighborSet v ∪ {v})ᶜ : Set V)).Colorable k) :
    G.Colorable (k + 1) := by
  classical
  obtain ⟨C⟩ := hc
  let S : Set V := (G.neighborSet v ∪ {v})ᶜ
  let old (x : V) : Fin k := if h : x ∈ S then C ⟨x, h⟩ else ⟨0, hk⟩
  refine ⟨Coloring.mk (fun x => if x ∈ G.neighborSet v then Fin.last k else
    (old x).castSucc) ?_⟩
  intro x y hxy
  by_cases hx : x ∈ G.neighborSet v
  · by_cases hy : y ∈ G.neighborSet v
    · exact (G.isIndepSet_neighborSet_of_triangleFree ht v hx hy hxy.ne hxy).elim
    · rw [if_pos hx, if_neg hy]
      exact (Fin.castSucc_ne_last _).symm
  rw [if_neg hx]
  by_cases hy : y ∈ G.neighborSet v
  · rw [if_pos hy]
    exact Fin.castSucc_ne_last _
  rw [if_neg hy]
  have xs : x ∈ S := by
    rintro (h | h)
    · exact hx h
    · change x = v at h
      subst x
      exact hy hxy
  have ys : y ∈ S := by
    rintro (h | h)
    · exact hy h
    · change y = v at h
      subst y
      exact hx hxy.symm
  apply (Fin.castSucc_injective k).ne
  dsimp only [old]
  rw [dif_pos xs, dif_pos ys]
  exact C.valid hxy

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1.H2 :=
  @extendStar
