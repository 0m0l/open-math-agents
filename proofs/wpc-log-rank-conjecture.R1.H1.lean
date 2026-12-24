import OMAReductions.R_wpc_log_rank_conjecture_R1

/-!
# Bookkeeping step H1 of the log-rank reduction

We show that a bound `D(f) ≤ C · (log₂ rank)^k` for all `Fin m × Fin n` Boolean functions of
rank at least two implies the log-rank conjecture in its stated form for arbitrary finite
domains. Proof outline:

* Reindexing along `Fintype.equivFin` changes neither the communication complexity (protocols
  are pulled back along the equivalences with the same depth) nor the rank (`rank_submatrix`).
* A `0/1` matrix of rank at most one has every `2 × 2` minor equal to zero, so `f x y` holds
  exactly when row `x` and column `y` are both nonzero; Alice and Bob each send one bit, giving
  complexity at most `2`.
* With constant `C + 2` both cases fit under `(C + 2) · (log₂ rank)^k + (C + 2)`.
-/

namespace OMAH1LogRank

open OMA.S_wpc_log_rank_conjecture

/-- Pull a protocol back along maps of the inputs. -/
def comap {X Y X' Y' : Type} (α : X → X') (β : Y → Y') : Protocol X' Y' → Protocol X Y
  | .leaf b => .leaf b
  | .alice a p q => .alice (fun x => a (α x)) (comap α β p) (comap α β q)
  | .bob b p q => .bob (fun y => b (β y)) (comap α β p) (comap α β q)

lemma comap_eval {X Y X' Y' : Type} (α : X → X') (β : Y → Y') (P : Protocol X' Y') (x : X)
    (y : Y) : (comap α β P).eval x y = P.eval (α x) (β y) := by
  induction P with
  | leaf b => rfl
  | alice a p q ihp ihq => simp [comap, Protocol.eval, ihp, ihq]
  | bob b p q ihp ihq => simp [comap, Protocol.eval, ihp, ihq]

lemma comap_depth {X Y X' Y' : Type} (α : X → X') (β : Y → Y') (P : Protocol X' Y') :
    (comap α β P).depth = P.depth := by
  induction P with
  | leaf b => rfl
  | alice a p q ihp ihq => simp [comap, Protocol.depth, ihp, ihq]
  | bob b p q ihp ihq => simp [comap, Protocol.depth, ihp, ihq]

lemma commComplexity_equiv {X Y X' Y' : Type} (eX : X ≃ X') (eY : Y ≃ Y')
    (f : X → Y → Bool) :
    commComplexity (fun (i : X') (j : Y') => f (eX.symm i) (eY.symm j)) = commComplexity f := by
  unfold commComplexity
  congr 1
  ext d
  constructor
  · rintro ⟨P, hd, hP⟩
    refine ⟨comap eX eY P, by rw [comap_depth, hd], fun x y => ?_⟩
    rw [comap_eval, hP]; simp
  · rintro ⟨P, hd, hP⟩
    exact ⟨comap eX.symm eY.symm P, by rw [comap_depth, hd], fun x y => by rw [comap_eval, hP]⟩

lemma rank_le_one_mem {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (h : (commMatrix f).rank ≤ 1) (x x' : X) (y y' : Y) (h1 : f x y' = true)
    (h2 : f x' y = true) : f x y = true := by
  classical
  by_contra hxy
  have hle := Matrix.rank_submatrix_le (commMatrix f) ![x, x'] ![y, y']
  set A := (commMatrix f).submatrix ![x, x'] ![y, y'] with hA
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have e00 : A 0 0 = 0 := by rw [hA, Matrix.submatrix_apply]; exact if_neg hxy
    have e01 : A 0 1 = 1 := by rw [hA, Matrix.submatrix_apply]; exact if_pos h1
    have e10 : A 1 0 = 1 := by rw [hA, Matrix.submatrix_apply]; exact if_pos h2
    rw [e00, e01, e10]
    norm_num
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (Ne.isUnit hdet)
  have := Matrix.rank_of_isUnit A hu
  rw [Fintype.card_fin] at this
  omega

lemma commComplexity_le_two {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (h : (commMatrix f).rank ≤ 1) : commComplexity f ≤ 2 := by
  classical
  let P : Protocol X Y := .alice (fun x => decide (∃ y, f x y = true)) (.leaf false)
    (.bob (fun y => decide (∃ x, f x y = true)) (.leaf false) (.leaf true))
  apply Nat.sInf_le
  refine ⟨P, rfl, fun x y => ?_⟩
  simp only [P, Protocol.eval]
  by_cases hx : ∃ y, f x y = true
  · by_cases hy : ∃ x, f x y = true
    · obtain ⟨y', hy'⟩ := hx
      obtain ⟨x', hx'⟩ := hy
      rw [if_pos (decide_eq_true ⟨y', hy'⟩), if_pos (decide_eq_true ⟨x', hx'⟩)]
      exact (rank_le_one_mem f h x x' y y' hy' hx').symm
    · have : f x y = false := by
        cases hf : f x y
        · rfl
        · exact absurd ⟨x, hf⟩ hy
      simp [hy, this, show ∃ y, f x y = true from hx]
  · have : f x y = false := by
      cases hf : f x y
      · rfl
      · exact absurd ⟨y, hf⟩ hx
    simp [hx, this]

end OMAH1LogRank

open OMA.S_wpc_log_rank_conjecture in
theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R1.H1 := by
  rintro ⟨k, C, hC, hbound⟩
  refine ⟨k, (C : ℝ) + 2, fun X Y _ _ _ _ f => ?_⟩
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  by_cases hr : 2 ≤ (commMatrix f).rank
  · let eX := Fintype.equivFin X
    let eY := Fintype.equivFin Y
    let g : Fin (Fintype.card X) → Fin (Fintype.card Y) → Bool :=
      fun i j => f (eX.symm i) (eY.symm j)
    have hmat : commMatrix g = (commMatrix f).submatrix eX.symm eY.symm := rfl
    have hrank : (commMatrix g).rank = (commMatrix f).rank := by
      rw [hmat, Matrix.rank_submatrix]
    have hcc : commComplexity g = commComplexity f := OMAH1LogRank.commComplexity_equiv eX eY f
    have hb := hbound _ _ g (by rw [hrank]; exact hr)
    rw [hcc, hrank] at hb
    have hL : (0 : ℝ) ≤ Real.logb 2 (commMatrix f).rank := by
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast (show 1 ≤ (commMatrix f).rank by omega)
    have hp : (0 : ℝ) ≤ Real.logb 2 (commMatrix f).rank ^ k := pow_nonneg hL k
    nlinarith
  · have h1 : (commMatrix f).rank ≤ 1 := by omega
    have hc := OMAH1LogRank.commComplexity_le_two f h1
    have hlog : Real.logb 2 (commMatrix f).rank = 0 := by
      interval_cases h : (commMatrix f).rank <;> simp
    rw [hlog]
    have hp : (0 : ℝ) ≤ (0 : ℝ) ^ k := by
      rcases k with _ | k <;> simp
    have : (commComplexity f : ℝ) ≤ 2 := by exact_mod_cast hc
    nlinarith
