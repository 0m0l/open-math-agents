import OMAStatements.S_arxiv_2402_00158
import Mathlib
open OMA.S_arxiv_2402_00158
private lemma halfunit : IsUnit (2 : MvPolynomial (Fin 2) ℂ) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)).map (MvPolynomial.C (σ := Fin 2))
private lemma ev (k : ℕ) : let n := k+2; y^(2*n+2) ∈ Ieven n ∧ x*y^(2*n+1) ∈ Ieven n := by
  dsimp only
  let n := k+2
  have a : φ₃^2 ∈ Ieven n := Ideal.subset_span (by simp)
  have b : φ₂ n ^2 ∈ Ieven n := Ideal.subset_span (by simp)
  have c : φ₁ n * φ₂ n * φ₃ ∈ Ieven n := Ideal.subset_span (by simp)
  constructor
  · convert (Ieven n).sub_mem ((Ieven n).mul_mem_left (y^2) b) ((Ieven n).mul_mem_left (x^(2*k+2)-2*x^k*y^n) a) using 1 <;> unfold φ₂ φ₃ n <;> ring
  · apply ((Ieven n).unit_mul_mem_iff_mem halfunit).mp
    convert (Ieven n).add_mem ((Ieven n).sub_mem ((Ieven n).mul_mem_left (x*y) b) c) ((Ieven n).mul_mem_left (2*x^(k+1)*y^(k+1)) a) using 1 <;> unfold φ₁ φ₂ φ₃ n <;> ring
private lemma od (k : ℕ) : let n := k+1; y^(2*n+2) ∈ Iodd n ∧ x*y^(2*n+1) ∈ Iodd n := by
  dsimp only
  let n := k+1
  have a : φ₃^2 ∈ Iodd n := Ideal.subset_span (by simp)
  have b : φ₁ n * φ₂ n ∈ Iodd n := Ideal.subset_span (by simp)
  have c : φ₂ n ^2 * φ₃ ∈ Iodd n := Ideal.subset_span (by simp)
  constructor
  · convert (Iodd n).sub_mem ((Iodd n).mul_mem_left (x^(2*k)) a) ((Iodd n).mul_mem_left (y^2) b) using 1 <;> unfold φ₁ φ₂ φ₃ n <;> ring
  · apply ((Iodd n).unit_mul_mem_iff_mem halfunit).mp
    convert (Iodd n).sub_mem ((Iodd n).add_mem c ((Iodd n).mul_mem_left (2*x^k*y^k) a)) ((Iodd n).mul_mem_left (x*y) b) using 1 <;> unfold φ₁ φ₂ φ₃ n <;> ring
private lemma cnt (n : ℕ) (hn : 1 ≤ n) : (standardMonomials n).ncard = 8*n-1 := by
  classical
  let A := (Finset.range 1) ×ˢ Finset.range (2*n+2)
  let B := ({1} : Finset ℕ) ×ˢ Finset.range (2*n+1)
  let C := (Finset.Ico 2 (2*n)) ×ˢ Finset.range 2
  have h : standardMonomials n = ((A ∪ B ∪ C : Finset _) : Set _) := by
    ext ⟨i,j⟩
    simp [A,B,C,standardMonomials] <;> omega
  have d : Disjoint A B := by simp [Finset.disjoint_left,A,B] <;> omega
  have e : Disjoint (A ∪ B) C := by simp [Finset.disjoint_left,A,B,C]; omega
  rw [h, Set.ncard_coe_finset, Finset.card_union_of_disjoint e, Finset.card_union_of_disjoint d]
  simp [A,B,C]; omega
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00158.main := by
  intro n hn
  refine ⟨?_, ?_, cnt n hn⟩
  · rintro ⟨m,hm⟩
    obtain ⟨k,hk⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    rw [hk]; exact ev k
  · intro _
    obtain ⟨k,hk⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    rw [hk]; exact od k
