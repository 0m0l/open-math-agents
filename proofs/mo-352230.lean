import OMAStatements.S_mo_352230

open OMA.S_mo_352230

namespace OMA.P_mo_352230

noncomputable def A (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, c; c, 0]

noncomputable def fM : Fin 8 → ℝ := ![2, -2, 0, 0, 0, 0, 0, 0]

noncomputable def fN : Fin 2 → ℝ := ![1, -1]

lemma eval_A (c x : ℝ) : (A c).charpoly.eval x = x ^ 2 - c ^ 2 := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  simp [A]
  ring

lemma mult_pos (c x : ℝ) (h : x ^ 2 - c ^ 2 = 0) :
    (0 : ℝ) < ((A c).charpoly.rootMultiplicity x : ℝ) := by
  rw [Nat.cast_pos, Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot, eval_A, h]

lemma mult_zero (c x : ℝ) (h : x ^ 2 - c ^ 2 ≠ 0) :
    (A c).charpoly.rootMultiplicity x = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  rw [Polynomial.IsRoot, eval_A]
  exact h

lemma tri (c : ℝ) : blockTridiagonal (k := 0) (fun i : Fin 2 => i) (A c) := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · intro i j h1 h2
    fin_cases i <;> fin_cases j <;> simp_all [A]

lemma momM : hasMoments (k := 0) (fun i : Fin 2 => i) (fun _ => 1) (fun a => A (fM a)) := by
  refine ⟨fun a => tri _, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  constructor <;> simp [average, Fin.sum_univ_succ, A, fM] <;> norm_num

lemma momN : hasMoments (k := 0) (fun i : Fin 2 => i) (fun _ => 1) (fun a => A (fN a)) := by
  refine ⟨fun a => tri _, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  constructor <;> simp [average, Fin.sum_univ_succ, A, fN] <;> norm_num

end OMA.P_mo_352230

open OMA.P_mo_352230 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352230.main) := by
  intro h
  have key := h 0 2 8 2 (by norm_num) (by norm_num) (fun i => i) (fun b => ⟨b, rfl⟩)
    (fun _ => 1) (fun a => A (fM a)) (fun a => A (fN a)) momM momN 1
  have hM : spectralMass (fun a => A (fM a)) 1 = 0 := by
    unfold spectralMass average
    rw [Finset.sum_eq_zero]
    · simp
    · intro a _
      rw [mult_zero]
      · simp
      · fin_cases a <;> simp [fM] <;> norm_num
  have hN : 0 < spectralMass (fun a => A (fN a)) 1 := by
    unfold spectralMass average
    apply div_pos _ (by norm_num)
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro a _
    apply div_pos _ (by norm_num)
    apply mult_pos
    fin_cases a <;> simp [fN]
  rw [key] at hM
  linarith
