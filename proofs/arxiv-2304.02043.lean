import OMAStatements.S_arxiv_2304_02043

namespace OMA.S_arxiv_2304_02043.Disp
open Finset

lemma pc1 {d : ℕ} (f : Fin 1 → Point d) (a : Fin d) :
    productCoefficient 1 f (Finsupp.single a 1) = f 0 a := by
  simp only [productCoefficient]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

lemma pc2 {d : ℕ} (f : Fin 2 → Point d) (a b : Fin d) :
    productCoefficient 2 f (Finsupp.single a 1 + Finsupp.single b 1) =
      f 0 a * f 1 b + (if a = b then 0 else f 0 b * f 1 a) := by
  rw [productCoefficient]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · have : Finsupp.single a 1 + Finsupp.single a 1 - Finsupp.single a 1 = Finsupp.single a (1:ℕ) :=
        add_tsub_cancel_left _ _
      rw [this, pc1]; simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · rw [Finset.sum_eq_add a b hab]
    · have h1 : Finsupp.single a 1 + Finsupp.single b 1 - Finsupp.single a 1 = Finsupp.single b (1:ℕ) :=
        add_tsub_cancel_left _ _
      have h2 : Finsupp.single a 1 + Finsupp.single b 1 - Finsupp.single b 1 = Finsupp.single a (1:ℕ) :=
        add_tsub_cancel_right _ _
      rw [h1, h2, pc1, pc1]
      simp [hab, Ne.symm hab]
    · intro c _ hc
      simp [Ne.symm hc.1, Ne.symm hc.2]
    · simp
    · simp

def V : Fin 5 → Point 3 := ![![0,1,0], ![0,0,1], ![1,0,2], ![1,1,1], ![1,3,0]]

def cA : Cell 3 2 := ⟨![1,2,3], ![4,0], by decide⟩
def cB : Cell 3 2 := ⟨![1,3,4], ![0,2], by decide⟩
def cC : Cell 3 2 := ⟨![1,4,0], ![2,3], by decide⟩

noncomputable def S : Fin 12 → Cell 3 2 := fun i => if i.val < 10 then cA else if i.val = 10 then cB else cC

lemma S_cases (i : Fin 12) : S i = cA ∨ S i = cB ∨ S i = cC := by
  unfold S; split_ifs <;> simp

lemma V_nonneg : ∀ i j, 0 ≤ V i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [V]

lemma V_coord : ∀ j : Fin 2, ∃ i, V i = fun ℓ => if ℓ = j.succ then 1 else 0 := by
  intro j; fin_cases j
  · exact ⟨0, by ext ℓ; fin_cases ℓ <;> simp [V]⟩
  · exact ⟨1, by ext ℓ; fin_cases ℓ <;> simp [V]⟩

lemma V_ext : ∀ i, V i ∉ Cone V {j | j ≠ i} := by
  intro i ⟨c, hc0, hcS, hc⟩
  have := hc0 0; have := hc0 1; have := hc0 2; have := hc0 3; have := hc0 4
  fin_cases i <;>
  · have e0 := hc 0; have e1 := hc 1; have e2 := hc 2
    simp [V, Fin.sum_univ_five] at e0 e1 e2 hcS
    linarith

lemma volA : volume V cA = 1 := by
  unfold volume
  rw [show (fun i j => V (cA.inside j) i : Matrix (Fin 3) (Fin 3) ℝ) = !![0,1,1;0,0,1;1,2,1] from by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, cA]]
  simp [Matrix.det_fin_three]

lemma volB : volume V cB = 2 := by
  unfold volume
  rw [show (fun i j => V (cB.inside j) i : Matrix (Fin 3) (Fin 3) ℝ) = !![0,1,1;0,1,3;1,1,0] from by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, cB]]
  simp [Matrix.det_fin_three]; norm_num

lemma volC : volume V cC = 1 := by
  unfold volume
  rw [show (fun i j => V (cC.inside j) i : Matrix (Fin 3) (Fin 3) ℝ) = !![0,1,0;0,3,1;1,0,0] from by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, cC]]
  simp [Matrix.det_fin_three]

lemma vol_ne : ∀ i, volume V (S i) ≠ 0 := by
  intro i
  rcases S_cases i with h | h | h <;> rw [h] <;> simp [volA, volB, volC]

lemma cover : ∀ x ∈ Cone V Set.univ, ∃ i c, (∀ j, 0 ≤ c j) ∧ cellPoint V (S i) c = x := by
  rintro x ⟨c, hc0, -, hc⟩
  have e0 := hc 0; have e1 := hc 1; have e2 := hc 2
  simp [V, Fin.sum_univ_five] at e0 e1 e2
  have := hc0 0; have := hc0 1; have := hc0 2; have := hc0 3; have := hc0 4
  by_cases h1 : x 1 - x 0 ≤ 0
  · refine ⟨0, ![x 2 - 2 * x 0 + x 1, x 0 - x 1, x 1], ?_, ?_⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · ext j; fin_cases j <;> simp [cellPoint, S, cA, V, Fin.sum_univ_three]
      all_goals ring
  by_cases h2 : x 1 - 3 * x 0 ≤ 0
  · refine ⟨10, ![x 2 - (3 * x 0 - x 1) / 2, (3 * x 0 - x 1) / 2, (x 1 - x 0) / 2], ?_, ?_⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · ext j; fin_cases j <;> simp [cellPoint, S, cB, V, Fin.sum_univ_three]
      all_goals ring
  · refine ⟨11, ![x 2, x 0, x 1 - 3 * x 0], ?_, ?_⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · ext j; fin_cases j <;> simp [cellPoint, S, cC, V, Fin.sum_univ_three] <;> ring

lemma compat : ∀ i j c c', (∀ a, 0 ≤ c a) → (∀ a, 0 ≤ c' a) →
    cellPoint V (S i) c = cellPoint V (S j) c' →
    ∀ a, (S i).inside a ∉ Set.range (S j).inside → c a = 0 := by
  intro i j c c' hc hc' heq a ha
  have e0 := congrFun heq 0; have e1 := congrFun heq 1; have e2 := congrFun heq 2
  have := hc 0; have := hc 1; have := hc 2; have := hc' 0; have := hc' 1; have := hc' 2
  rcases S_cases i with hi | hi | hi <;> rcases S_cases j with hj | hj | hj <;>
    rw [hi, hj] at e0 e1 e2 ha <;>
    simp [cellPoint, cA, cB, cC, V, Fin.sum_univ_three] at e0 e1 e2 <;>
    fin_cases a <;> simp [cA, cB, cC] at ha ⊢ <;>
    linarith
lemma adj_eq (a b : Fin 3) :
    adjointCoefficient V S (Finsupp.single a 1 + Finsupp.single b 1) =
      !![(1:ℝ),13,3;13,30,6;3,6,2] a b := by
  unfold adjointCoefficient
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, pc2]
  simp [S, volA, volB, volC]
  fin_cases a <;> fin_cases b <;> simp [V, cA, cB, cC] <;> norm_num

lemma hess (x y : Point 3) :
    normalizedHessianForm (adjointCoefficient V S) 0 x y =
      ∑ i, ∑ j, x i * !![(1:ℝ),13,3;13,30,6;3,6,2] i j * y j := by
  simp [normalizedHessianForm, adj_eq]

end OMA.S_arxiv_2304_02043.Disp

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2304_02043.main) := by
  intro h
  open OMA.S_arxiv_2304_02043 OMA.S_arxiv_2304_02043.Disp in
  obtain ⟨-, -, hH⟩ := h 2 2 12 V S V_nonneg V_coord V_ext ⟨vol_ne, cover, compat⟩
  open OMA.S_arxiv_2304_02043 OMA.S_arxiv_2304_02043.Disp in
  have key := hH 0 (by simp) ![0, 1, 0] ![0, 1, -5] (by
    rw [hess]; simp [Fin.sum_univ_three]; norm_num)
  open OMA.S_arxiv_2304_02043 OMA.S_arxiv_2304_02043.Disp in
  rw [hess, hess] at key
  simp [Fin.sum_univ_three] at key
  norm_num at key
