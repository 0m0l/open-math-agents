import OMAStatements.S_mo_424850
import Mathlib
-- Credit: @pankajarm

namespace OMA.X178W3A
open OMA.S_mo_424850

theorem pair_symm (u v : Fin 6 → ℤ) : e6Pair u v = e6Pair v u := by
  unfold e6Pair; ring

theorem pair_simple : ∀ i j : Fin 6, e6Pair (simpleRoot i) (simpleRoot j) = e6Cartan i j := by
  decide

theorem pair_pos (v : Fin 6 → ℤ) (h : ∃ i : Fin 6, v i ≠ 0) : 0 < e6Pair v v := by
  obtain ⟨i, hi⟩ := h
  have hp : 0 < v i ^ 2 := by positivity
  unfold e6Pair
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hp
  · nlinarith [sq_nonneg (2*v 1 - v 3), sq_nonneg (-v 0 + 2*v 2 - v 3), sq_nonneg (-v 0 + 2*v 3 - 2*v 4), sq_nonneg (-v 0 + 2*v 4 - 2*v 5), sq_nonneg (-v 0 + 2*v 5)]
  · nlinarith [sq_nonneg (2*v 0 - v 2), sq_nonneg (3*v 2 - 2*v 3), sq_nonneg (-3*v 1 + 4*v 3 - 3*v 4), sq_nonneg (-3*v 1 + 5*v 4 - 4*v 5), sq_nonneg (-v 1 + 2*v 5)]
  · nlinarith [sq_nonneg (2*v 0 - v 2), sq_nonneg (2*v 1 - v 3), sq_nonneg (-2*v 2 + 3*v 3 - 2*v 4), sq_nonneg (-2*v 2 + 4*v 4 - 3*v 5), sq_nonneg (-2*v 2 + 5*v 5)]
  · nlinarith [sq_nonneg (2*v 0 - v 2), sq_nonneg (2*v 1 - v 3), sq_nonneg (3*v 2 - 2*v 3), sq_nonneg (-v 3 + 2*v 4 - v 5), sq_nonneg (-v 3 + 3*v 5)]
  · nlinarith [sq_nonneg (2*v 0 - v 2), sq_nonneg (2*v 1 - v 3), sq_nonneg (3*v 2 - 2*v 3), sq_nonneg (5*v 3 - 6*v 4), sq_nonneg (-v 4 + 2*v 5)]
  · nlinarith [sq_nonneg (2*v 0 - v 2), sq_nonneg (2*v 1 - v 3), sq_nonneg (3*v 2 - 2*v 3), sq_nonneg (5*v 3 - 6*v 4), sq_nonneg (4*v 4 - 5*v 5)]

theorem refl_props (k : Fin 6) (u v : Fin 6 → ℤ) :
    e6Refl k (e6Refl k u) = u ∧ e6Pair (e6Refl k u) (e6Refl k v) = e6Pair u v := by
  constructor
  · funext i
    fin_cases k <;> fin_cases i <;> simp [e6Refl, e6Pair, simpleRoot] <;> ring
  · fin_cases k <;> simp [e6Refl, e6Pair, simpleRoot] <;> ring

theorem word_pair (w : List (Fin 6)) : ∀ u v : Fin 6 → ℤ,
    e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v := by
  induction w with
  | nil => intro u v; rfl
  | cons k ks ih =>
    intro u v
    simp only [applyWeylWord]
    rw [ih, (refl_props k u v).2]

theorem theta_word : applyWeylWord [2, 3, 1, 4, 3, 2, 5, 4, 3, 1] (simpleRoot 0) = e6HighestRoot := by
  funext i; revert i; decide

theorem div3 : ∀ v : Fin 6 → ℤ, inIntSpan6 basisA2x3 v → 3 ∣ v 3 := by
  rintro v ⟨c, rfl⟩
  simp [intComb6, basisA2x3, simpleRoot, e6Alpha0, e6HighestRoot]

theorem div2 : ∀ v : Fin 6 → ℤ, inIntSpan6 basisA5xA1Del2 v → 2 ∣ v 1 := by
  rintro v ⟨c, rfl⟩
  simp [intComb6, basisA5xA1Del2, simpleRoot, e6Alpha0, e6HighestRoot]

theorem fwd : ∀ i : Fin 6, inIntSpan6 basisA5xA1Del3
    (applyWeylWord [1, 3, 2, 4, 3, 1, 5, 4, 3, 2] (basisA5xA1Del2 i)) := by
  intro i
  fin_cases i
  · exact ⟨![-1, -1, -1, -1, -1, 0], by funext j; revert j; decide⟩
  · exact ⟨![0, 0, 0, 0, 1, 0], by funext j; revert j; decide⟩
  · exact ⟨![0, 0, 0, 1, 0, 0], by funext j; revert j; decide⟩
  · exact ⟨![0, 0, 1, 0, 0, 0], by funext j; revert j; decide⟩
  · exact ⟨![0, 1, 0, 0, 0, 0], by funext j; revert j; decide⟩
  · exact ⟨![0, 0, 0, 0, 0, -1], by funext j; revert j; decide⟩

theorem bwd : ∀ i : Fin 6, inIntSpan6 basisA5xA1Del2
    (applyWeylWord [1, 3, 2, 4, 3, 1, 5, 4, 3, 2].reverse (basisA5xA1Del3 i)) := by
  intro i
  fin_cases i
  · exact ⟨![-1, -1, -1, -1, -1, 0], by funext j; revert j; decide⟩
  · exact ⟨![0, 0, 0, 0, 1, 0], by funext j; revert j; decide⟩
  · exact ⟨![0, 0, 0, 1, 0, 0], by funext j; revert j; decide⟩
  · exact ⟨![0, 0, 1, 0, 0, 0], by funext j; revert j; decide⟩
  · exact ⟨![0, 1, 0, 0, 0, 0], by funext j; revert j; decide⟩
  · exact ⟨![0, 0, 0, 0, 0, -1], by funext j; revert j; decide⟩

end OMA.X178W3A

open OMA.S_mo_424850 in
theorem OMA.solution : type_of% @OMA.S_mo_424850.main := by
  refine ⟨⟨OMA.X178W3A.pair_symm, OMA.X178W3A.pair_simple, OMA.X178W3A.pair_pos,
    OMA.X178W3A.refl_props, ⟨by decide, ⟨_, OMA.X178W3A.theta_word⟩, by decide⟩⟩,
    ⟨by decide, OMA.X178W3A.div3, ?_, by decide, OMA.X178W3A.div2, ?_⟩,
    ⟨by decide, ⟨_, OMA.X178W3A.word_pair _, OMA.X178W3A.fwd, OMA.X178W3A.bwd⟩⟩,
    ⟨by decide, by decide, by decide⟩⟩
  · intro h
    have := OMA.X178W3A.div3 _ h
    revert this; decide
  · intro h
    have := OMA.X178W3A.div2 _ h
    revert this; decide

