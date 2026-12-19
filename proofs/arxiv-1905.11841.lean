import OMAStatements.S_arxiv_1905_11841
import Mathlib

/-!
# Counterexample to Reineke's total linear-slope stability conjecture on E7

Disproves `OMA.S_arxiv_1905_11841.main` using an orientation of the Dynkin quiver `E_7`
(following Marczinzik's refutation of Reineke's linear-slope conjecture) and five finite-dimensional
indecomposable brick representations over `ℂ`, each conjugated so that a critical subrepresentation
is spanned by standard basis prefixes:
1. `(0, 0, 0, 1, 0, 0, 0) ⊆ (0, 0, 1, 1, 0, 0, 0)` (weight `10`)
2. `(0, 0, 0, 0, 1, 1, 0) ⊆ (0, 0, 0, 1, 1, 1, 0)` (weight `10`)
3. `(0, 0, 1, 1, 0, 0, 1) ⊆ (0, 1, 2, 1, 0, 0, 1)` (weight `10`)
4. `(0, 1, 1, 0, 0, 0, 0) ⊆ (1, 2, 2, 1, 1, 0, 1)` (weight `5`)
5. `(1, 1, 1, 1, 1, 0, 0) ⊆ (1, 1, 2, 2, 2, 1, 1)` (weight `2`)

Every endomorphism of each representation is a scalar multiple of the identity, hence each
is indecomposable. The stability inequalities for these five subrepresentations yield a positive
Farkas combination summing identically to `0 < 0`.
-/

open OMA.S_arxiv_1905_11841

namespace OMA.P_arxiv_1905_11841

private abbrev s0 : Fin 6 → Fin 7
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 6

private abbrev t0 : Fin 6 → Fin 7
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 4
  | 5 => 2

private lemma hs0_dynkin : dynkin s0 t0 := by
  unfold dynkin
  right; right
  refine ⟨by decide, fun e => ?_⟩
  fin_cases e <;> decide

private lemma indecomp_of_all_smul {d : Fin 7 → ℕ}
    (E : (v : Fin 7) → Square ℂ (d v)) (hidem : ∀ v, E v * E v = E v)
    {v0 : Fin 7} (i0 : Fin (d v0)) (c : ℂ) (hscalar : ∀ v, E v = c • 1) :
    (∀ v, E v = 0) ∨ (∀ v, E v = 1) := by
  have hcc : c * c = c := by
    have h1 := congr_fun (congr_fun (hidem v0) i0) i0
    rw [hscalar v0] at h1
    simpa [Matrix.smul_mul, Matrix.mul_smul, mul_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul] using h1
  have hfac : c * (c - 1) = 0 := by linear_combination hcc
  rcases mul_eq_zero.mp hfac with hc0 | hc1
  · left
    intro v
    simp [hscalar v, hc0]
  · right
    intro v
    have hc : c = 1 := sub_eq_zero.mp hc1
    simp [hscalar v, hc]

private lemma stable_ineq_of_unit {d : Fin 7 → ℕ} {R : Arrows ℂ s0 t0 d}
    {w : Fin 7 → ℤ} (hst : stable R w) (b : Fin 7 → ℕ)
    (hb_le : ∀ v, b v ≤ d v) (hb_pos : 0 < ∑ v, b v) (hb_lt : ∑ v, b v < ∑ v, d v)
    (hblock : ∀ e (i : Fin (d (t0 e))) (j : Fin (d (s0 e))),
      b (t0 e) ≤ i.val → j.val < b (s0 e) → R e i j = 0) :
    (∑ v, w v * (b v : ℤ)) * (∑ v, (d v : ℤ)) <
    (∑ v, w v * (d v : ℤ)) * (∑ v, (b v : ℤ)) := by
  refine hst b hb_le hb_pos hb_lt (fun _ => 1) fun e i j hi hj => ?_
  simp [hblock e i j hi hj]

private abbrev d1 : Fin 7 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0

private abbrev b1 : Fin 7 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0

private def R1 : Arrows ℂ s0 t0 d1
  | 0 => 0
  | 1 => 0
  | 2 => !![1]
  | 3 => 0
  | 4 => 0
  | 5 => 0

private lemma R1_indecomp : indecomposable R1 := by
  intro E hcomm hidem
  have he2 := hcomm 2
  dsimp [R1, s0, t0, d1] at he2
  have hc23 : E 3 0 0 = E 2 0 0 := by
    have h00 := congr_fun (congr_fun he2 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using h00
  refine indecomp_of_all_smul E hidem (v0 := 2) 0 (E 2 0 0) fun v => ?_
  fin_cases v <;> ext i j
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · fin_cases i; fin_cases j; simp
  · fin_cases i; fin_cases j; simpa using hc23
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · exact Fin.elim0 i

private abbrev d2 : Fin 7 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 0

private abbrev b2 : Fin 7 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 1
  | 6 => 0

private def R2 : Arrows ℂ s0 t0 d2
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => !![-1]
  | 4 => !![1]
  | 5 => 0

private lemma R2_indecomp : indecomposable R2 := by
  intro E hcomm hidem
  have he3 := hcomm 3
  have he4 := hcomm 4
  dsimp [R2, s0, t0, d2] at he3 he4
  have hc34 : E 4 0 0 = E 3 0 0 := by
    have h00 := congr_fun (congr_fun he3 0) 0
    simp [Matrix.mul_apply] at h00
    exact h00
  have hc45 : E 4 0 0 = E 5 0 0 := by
    have h00 := congr_fun (congr_fun he4 0) 0
    simpa [Matrix.mul_apply] using h00
  refine indecomp_of_all_smul E hidem (v0 := 3) 0 (E 3 0 0) fun v => ?_
  fin_cases v <;> ext i j
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · fin_cases i; fin_cases j; simp
  · fin_cases i; fin_cases j; simpa using hc34
  · fin_cases i; fin_cases j; simpa [← hc45] using hc34
  · exact Fin.elim0 i

private abbrev d3 : Fin 7 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 1

private abbrev b3 : Fin 7 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 1

private def R3 : Arrows ℂ s0 t0 d3
  | 0 => 0
  | 1 => !![-1; -1]
  | 2 => !![1, 0]
  | 3 => 0
  | 4 => 0
  | 5 => !![1; 0]

private lemma R3_indecomp : indecomposable R3 := by
  intro E hcomm hidem
  have he1 := hcomm 1
  have he2 := hcomm 2
  have he5 := hcomm 5
  dsimp [R3, s0, t0, d3] at he1 he2 he5
  have h5_0 : E 2 0 0 = E 6 0 0 := by
    have h := congr_fun (congr_fun he5 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h5_1 : E 2 1 0 = 0 := by
    have h := congr_fun (congr_fun he5 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h2_0 : E 3 0 0 = E 2 0 0 := by
    have h := congr_fun (congr_fun he2 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h2_1 : E 2 0 1 = 0 := by
    have h := congr_fun (congr_fun he2 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  have h1_0 : E 2 0 0 + E 2 0 1 = E 1 0 0 := by
    have h := congr_fun (congr_fun he1 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination -h
  have h1_1 : E 2 1 0 + E 2 1 1 = E 1 0 0 := by
    have h := congr_fun (congr_fun he1 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination -h
  have he200 : E 2 0 0 = E 1 0 0 := by linear_combination h1_0 - h2_1
  have he211 : E 2 1 1 = E 1 0 0 := by linear_combination h1_1 - h5_1
  refine indecomp_of_all_smul E hidem (v0 := 1) 0 (E 1 0 0) fun v => ?_
  fin_cases v <;> ext i j
  · exact Fin.elim0 i
  · fin_cases i; fin_cases j; simp
  · fin_cases i <;> fin_cases j
    · simpa using he200
    · simpa using h2_1
    · simpa using h5_1
    · simpa using he211
  · fin_cases i; fin_cases j
    have : E 3 0 0 = E 1 0 0 := by linear_combination h2_0 + he200
    simpa using this
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · fin_cases i; fin_cases j
    have : E 6 0 0 = E 1 0 0 := by linear_combination -h5_0 + he200
    simpa using this

private abbrev d4 : Fin 7 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 1

private abbrev b4 : Fin 7 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0

private def R4 : Arrows ℂ s0 t0 d4
  | 0 => !![1; 1]
  | 1 => !![-1, 0; 0, -1]
  | 2 => !![0, 1]
  | 3 => !![1]
  | 4 => 0
  | 5 => !![0; 1]

private lemma R4_indecomp : indecomposable R4 := by
  intro E hcomm hidem
  have he0 := hcomm 0
  have he1 := hcomm 1
  have he2 := hcomm 2
  have he3 := hcomm 3
  have he5 := hcomm 5
  dsimp [R4, s0, t0, d4] at he0 he1 he2 he3 he5
  have h34 : E 4 0 0 = E 3 0 0 := by
    have h := congr_fun (congr_fun he3 0) 0
    simpa [Matrix.mul_apply] using h
  have h5_0 : E 2 0 1 = 0 := by
    have h := congr_fun (congr_fun he5 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h5_1 : E 2 1 1 = E 6 0 0 := by
    have h := congr_fun (congr_fun he5 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h2_0 : E 2 1 0 = 0 := by
    have h := congr_fun (congr_fun he2 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  have h2_1 : E 3 0 0 = E 2 1 1 := by
    have h := congr_fun (congr_fun he2 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h1_00 : E 2 0 0 = E 1 0 0 := by
    have h := congr_fun (congr_fun he1 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h1_01 : E 2 0 1 = E 1 0 1 := by
    have h := congr_fun (congr_fun he1 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h1_10 : E 2 1 0 = E 1 1 0 := by
    have h := congr_fun (congr_fun he1 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h1_11 : E 2 1 1 = E 1 1 1 := by
    have h := congr_fun (congr_fun he1 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h0_0 : E 1 0 0 + E 1 0 1 = E 0 0 0 := by
    have h := congr_fun (congr_fun he0 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h0_1 : E 1 1 0 + E 1 1 1 = E 0 0 0 := by
    have h := congr_fun (congr_fun he0 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have he101 : E 1 0 1 = 0 := by linear_combination -h1_01 + h5_0
  have he110 : E 1 1 0 = 0 := by linear_combination -h1_10 + h2_0
  have he100 : E 1 0 0 = E 0 0 0 := by linear_combination h0_0 - he101
  have he111 : E 1 1 1 = E 0 0 0 := by linear_combination h0_1 - he110
  have he200 : E 2 0 0 = E 0 0 0 := by linear_combination h1_00 + he100
  have he211 : E 2 1 1 = E 0 0 0 := by linear_combination h1_11 + he111
  refine indecomp_of_all_smul E hidem (v0 := 0) 0 (E 0 0 0) fun v => ?_
  fin_cases v <;> ext i j
  · fin_cases i; fin_cases j; simp
  · fin_cases i <;> fin_cases j
    · simpa using he100
    · simpa using he101
    · simpa using he110
    · simpa using he111
  · fin_cases i <;> fin_cases j
    · simpa using he200
    · simpa using h5_0
    · simpa using h2_0
    · simpa using he211
  · fin_cases i; fin_cases j
    have : E 3 0 0 = E 0 0 0 := by linear_combination h2_1 + he211
    simpa using this
  · fin_cases i; fin_cases j
    have : E 4 0 0 = E 0 0 0 := by linear_combination h34 + h2_1 + he211
    simpa using this
  · exact Fin.elim0 i
  · fin_cases i; fin_cases j
    have : E 6 0 0 = E 0 0 0 := by linear_combination -h5_1 + he211
    simpa using this

private abbrev d5 : Fin 7 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 1
  | 6 => 1

private abbrev b5 : Fin 7 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 0

private def R5 : Arrows ℂ s0 t0 d5
  | 0 => !![-1]
  | 1 => !![-1; 0]
  | 2 => !![1, 1; 0, -1]
  | 3 => !![1, 0; 0, 1]
  | 4 => !![1; -1]
  | 5 => !![1; -1]

private lemma R5_indecomp : indecomposable R5 := by
  intro E hcomm hidem
  have he0 := hcomm 0
  have he1 := hcomm 1
  have he2 := hcomm 2
  have he3 := hcomm 3
  have he4 := hcomm 4
  have he5 := hcomm 5
  dsimp [R5, s0, t0, d5] at he0 he1 he2 he3 he4 he5
  have h01 : E 1 0 0 = E 0 0 0 := by
    have h := congr_fun (congr_fun he0 0) 0
    simp [Matrix.mul_apply] at h
    exact h
  have h1_0 : E 2 0 0 = E 1 0 0 := by
    have h := congr_fun (congr_fun he1 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h1_1 : E 2 1 0 = 0 := by
    have h := congr_fun (congr_fun he1 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h5_0 : E 2 0 0 - E 2 0 1 = E 6 0 0 := by
    have h := congr_fun (congr_fun he5 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h5_1 : E 2 1 0 - E 2 1 1 = -E 6 0 0 := by
    have h := congr_fun (congr_fun he5 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h4_0 : E 4 0 0 - E 4 0 1 = E 5 0 0 := by
    have h := congr_fun (congr_fun he4 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h4_1 : E 4 1 0 - E 4 1 1 = -E 5 0 0 := by
    have h := congr_fun (congr_fun he4 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have h3_00 : E 4 0 0 = E 3 0 0 := by
    have h := congr_fun (congr_fun he3 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h3_01 : E 4 0 1 = E 3 0 1 := by
    have h := congr_fun (congr_fun he3 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h3_10 : E 4 1 0 = E 3 1 0 := by
    have h := congr_fun (congr_fun he3 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h3_11 : E 4 1 1 = E 3 1 1 := by
    have h := congr_fun (congr_fun he3 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h2_00 : E 3 0 0 = E 2 0 0 + E 2 1 0 := by
    have h := congr_fun (congr_fun he2 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h2_01 : E 3 0 0 - E 3 0 1 = E 2 0 1 + E 2 1 1 := by
    have h := congr_fun (congr_fun he2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination h
  have h2_10 : E 3 1 0 = 0 - E 2 1 0 := by
    have h := congr_fun (congr_fun he2 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h2_11 : E 3 1 0 - E 3 1 1 = -E 2 1 1 := by
    have h := congr_fun (congr_fun he2 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination h
  have he211 : E 2 1 1 = E 6 0 0 := by linear_combination -h5_1 + h1_1
  have he310 : E 3 1 0 = 0 := by linear_combination h2_10 - h1_1
  have he311 : E 3 1 1 = E 2 1 1 := by linear_combination -h2_11 + he310
  have he410 : E 4 1 0 = 0 := by linear_combination h3_10 + he310
  have he411 : E 4 1 1 = E 6 0 0 := by linear_combination h3_11 + he311 + he211
  have he56 : E 5 0 0 = E 6 0 0 := by linear_combination h4_1 - he410 + he411
  have he60 : E 6 0 0 = E 0 0 0 := by
    linear_combination -h4_0 + h3_00 - h3_01 + h2_01 - h5_0 + he211 - he56 + h1_0 + h01
  have he200 : E 2 0 0 = E 0 0 0 := by linear_combination h1_0 + h01
  have he201 : E 2 0 1 = 0 := by linear_combination -h5_0 + he200 - he60
  have he300 : E 3 0 0 = E 0 0 0 := by linear_combination h2_00 + h1_1 + he200
  have he400 : E 4 0 0 = E 0 0 0 := by linear_combination h3_00 + he300
  have he301 : E 3 0 1 = 0 := by linear_combination -h3_01 + he400 - h4_0 - he56 - he60
  refine indecomp_of_all_smul E hidem (v0 := 0) 0 (E 0 0 0) fun v => ?_
  fin_cases v <;> ext i j
  · fin_cases i; fin_cases j; simp
  · fin_cases i; fin_cases j; simpa using h01
  · fin_cases i <;> fin_cases j
    · simpa using he200
    · simpa using he201
    · simpa using h1_1
    · have : E 2 1 1 = E 0 0 0 := by linear_combination he211 + he60
      simpa using this
  · fin_cases i <;> fin_cases j
    · simpa using he300
    · simpa using he301
    · simpa using he310
    · have : E 3 1 1 = E 0 0 0 := by linear_combination he311 + he211 + he60
      simpa using this
  · fin_cases i <;> fin_cases j
    · simpa using he400
    · have : E 4 0 1 = 0 := by linear_combination h3_01 + he301
      simpa using this
    · simpa using he410
    · have : E 4 1 1 = E 0 0 0 := by linear_combination he411 + he60
      simpa using this
  · fin_cases i; fin_cases j
    have : E 5 0 0 = E 0 0 0 := by linear_combination he56 + he60
    simpa using this
  · fin_cases i; fin_cases j; simpa using he60

end OMA.P_arxiv_1905_11841

open OMA.S_arxiv_1905_11841 OMA.P_arxiv_1905_11841 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1905_11841.main) := by
  intro h
  obtain ⟨w, hw⟩ := h ℂ 6 s0 t0 hs0_dynkin
  have hi1 : (∑ v, w v * (b1 v : ℤ)) * (∑ v, (d1 v : ℤ)) <
      (∑ v, w v * (d1 v : ℤ)) * (∑ v, (b1 v : ℤ)) := by
    refine stable_ineq_of_unit ((hw d1 R1 (by decide)).mpr R1_indecomp) b1
      (by intro v; fin_cases v <;> decide) (by decide) (by decide) ?_
    intro e i j hi hj
    have hiLt := i.isLt
    have hjLt := j.isLt
    fin_cases e <;> dsimp [R1, s0, t0, b1, d1] at hi hj hiLt hjLt ⊢
    all_goals omega
  have hi2 : (∑ v, w v * (b2 v : ℤ)) * (∑ v, (d2 v : ℤ)) <
      (∑ v, w v * (d2 v : ℤ)) * (∑ v, (b2 v : ℤ)) := by
    refine stable_ineq_of_unit ((hw d2 R2 (by decide)).mpr R2_indecomp) b2
      (by intro v; fin_cases v <;> decide) (by decide) (by decide) ?_
    intro e i j hi hj
    have hiLt := i.isLt
    have hjLt := j.isLt
    fin_cases e <;> dsimp [R2, s0, t0, b2, d2] at hi hj hiLt hjLt ⊢
    all_goals omega
  have hi3 : (∑ v, w v * (b3 v : ℤ)) * (∑ v, (d3 v : ℤ)) <
      (∑ v, w v * (d3 v : ℤ)) * (∑ v, (b3 v : ℤ)) := by
    refine stable_ineq_of_unit ((hw d3 R3 (by decide)).mpr R3_indecomp) b3
      (by intro v; fin_cases v <;> decide) (by decide) (by decide) ?_
    intro e i j hi hj
    have hiLt := i.isLt
    have hjLt := j.isLt
    fin_cases e <;> dsimp [R3, s0, t0, b3, d3] at hi hj hiLt hjLt ⊢
    all_goals first | omega | (fin_cases i <;> fin_cases j <;> simp at hi hj ⊢)
  have hi4 : (∑ v, w v * (b4 v : ℤ)) * (∑ v, (d4 v : ℤ)) <
      (∑ v, w v * (d4 v : ℤ)) * (∑ v, (b4 v : ℤ)) := by
    refine stable_ineq_of_unit ((hw d4 R4 (by decide)).mpr R4_indecomp) b4
      (by intro v; fin_cases v <;> decide) (by decide) (by decide) ?_
    intro e i j hi hj
    have hiLt := i.isLt
    have hjLt := j.isLt
    fin_cases e <;> dsimp [R4, s0, t0, b4, d4] at hi hj hiLt hjLt ⊢
    all_goals first | omega | (fin_cases i <;> fin_cases j <;> simp at hi hj ⊢)
  have hi5 : (∑ v, w v * (b5 v : ℤ)) * (∑ v, (d5 v : ℤ)) <
      (∑ v, w v * (d5 v : ℤ)) * (∑ v, (b5 v : ℤ)) := by
    refine stable_ineq_of_unit ((hw d5 R5 (by decide)).mpr R5_indecomp) b5
      (by intro v; fin_cases v <;> decide) (by decide) (by decide) ?_
    intro e i j hi hj
    have hiLt := i.isLt
    have hjLt := j.isLt
    fin_cases e <;> dsimp [R5, s0, t0, b5, d5] at hi hj hiLt hjLt ⊢
    all_goals first | omega | (fin_cases i <;> fin_cases j <;> simp at hi hj ⊢)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] at hi1 hi2 hi3 hi4 hi5
  dsimp [b1, d1, b2, d2, b3, d3, b4, d4, b5, d5] at hi1 hi2 hi3 hi4 hi5
  norm_num at hi1 hi2 hi3 hi4 hi5
  linarith
