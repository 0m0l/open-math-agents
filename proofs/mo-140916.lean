import OMAStatements.S_mo_140916

open OMA.S_mo_140916

namespace OMA.P_mo_140916

lemma le_max4' (f : Fin 4 → ℝ) (k : Fin 4) : f k ≤ max4 f := by
  unfold max4
  fin_cases k
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

lemma eq_max4' (f : Fin 4 → ℝ) (i : Fin 4) (h : ∀ k, f k ≤ f i) : f i = max4 f :=
  le_antisymm (le_max4' f i) (max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3)))

lemma dist_eq' (one : Bool) (x p : Point) : dist one x p = max4 (forms one x p) := by
  cases one
  · show max |x.1 - p.1| |x.2 - p.2| =
      max (max (x.1 - p.1) (-(x.1 - p.1))) (max (x.2 - p.2) (-(x.2 - p.2)))
    simp only [abs_eq_max_neg]
  · show |x.1 - p.1| + |x.2 - p.2| =
      max (max ((x.1 - p.1) + (x.2 - p.2)) ((x.1 - p.1) - (x.2 - p.2)))
        (max (-(x.1 - p.1) + (x.2 - p.2)) (-(x.1 - p.1) - (x.2 - p.2)))
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith

end OMA.P_mo_140916

open OMA.P_mo_140916 in
theorem OMA.solution : type_of% @OMA.S_mo_140916.main := by
  refine ⟨dist_eq', ?_, ?_, ?_⟩
  · intro one p q x
    rw [dist_eq', dist_eq']
    constructor
    · intro h
      obtain ⟨i, hi⟩ := Finite.exists_max (forms one x p)
      obtain ⟨j, hj⟩ := Finite.exists_max (forms one x q)
      refine ⟨i, j, hi, hj, ?_⟩
      rw [eq_max4' _ _ hi, eq_max4' _ _ hj, h]
    · rintro ⟨i, j, hi, hj, h⟩
      rw [← eq_max4' _ _ hi, ← eq_max4' _ _ hj, h]
  · intro one S p q hp hq x
    simp only [Set.mem_inter_iff, cell, Set.mem_ofPred_eq, dist_eq']
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := Finite.exists_max (forms one x p)
      obtain ⟨j, hj⟩ := Finite.exists_max (forms one x q)
      have hpq : max4 (forms one x p) = max4 (forms one x q) :=
        le_antisymm (h1 q hq) (h2 p hp)
      refine ⟨i, j, hi, hj, by rw [eq_max4' _ _ hi, eq_max4' _ _ hj, hpq], fun r hr => ?_⟩
      obtain ⟨k, hk⟩ := Finite.exists_max (forms one x r)
      refine ⟨k, ?_⟩
      rw [eq_max4' _ _ hi, eq_max4' _ _ hk]
      exact h1 r hr
    · rintro ⟨i, j, hi, hj, h, hr⟩
      have hmax : ∀ r ∈ S, max4 (forms one x p) ≤ max4 (forms one x r) := by
        intro r hr'
        obtain ⟨k, hk⟩ := hr r hr'
        rw [← eq_max4' _ _ hi]
        exact hk.trans (le_max4' _ k)
      refine ⟨hmax, fun r hr' => ?_⟩
      rw [← eq_max4' _ _ hj, ← h, eq_max4' _ _ hi]
      exact hmax r hr'
  · intro x p
    simp only [S_mo_140916.dist, rotate, if_true, Bool.false_eq_true, if_false]
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
