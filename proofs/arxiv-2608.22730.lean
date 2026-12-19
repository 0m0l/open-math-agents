import OMAStatements.S_arxiv_2608_22730
import Mathlib

open OMA.S_arxiv_2608_22730
open scoped BigOperators

private def crossM {d : ℕ} (x y : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec x y + Matrix.vecMulVec y x

private lemma extendM {d : ℕ} {s : Set (Fin d → ℝ)} {P : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)} {y : Fin d → ℝ} (h : ∀ x ∈ s, crossM x y ∈ P) {x : Fin d → ℝ} (hx : x ∈ Submodule.span ℝ s) : crossM x y ∈ P := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => convert P.zero_mem using 1 <;> ext i j <;> simp [crossM, Matrix.vecMulVec]
  | add x z _ _ ih jh => convert P.add_mem ih jh using 1; ext i j; simp [crossM, Matrix.vecMulVec]; ring
  | smul r x _ ih => convert P.smul_mem r ih using 1; ext i j; simp [crossM, Matrix.vecMulVec]; ring

 theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22730.main := by
  classical
  intro d hd T A
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => obtain ⟨i,j,_,rfl⟩ := hx; ext a b; exact mul_comm _ _
    | zero => rfl
    | add _ _ _ _ ih jh => exact ih.add jh
    | smul r _ _ ih => exact ih.smul r
  intro hA
  let I := {i : Fin (d+1) // i ≠ 0}
  let v : I → Fin d → ℝ := fun i => T.points i - T.points 0
  have li : LinearIndependent ℝ v := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
  haveI : Nonempty I := ⟨⟨1, by rcases hd with rfl|rfl <;> decide⟩⟩
  have hv := li.span_eq_top_of_card_eq_finrank (by rcases hd with rfl|rfl <;> simp [I])
  let P := Submodule.span ℝ (edgeTensors T)
  have sq (i j : Fin (d+1)) : Matrix.vecMulVec (T.points i - T.points j) (T.points i - T.points j) ∈ P := by
    by_cases hij : i = j
    · subst j; convert P.zero_mem using 1 <;> ext a b <;> simp [Matrix.vecMulVec]
    · exact Submodule.subset_span ⟨i,j,hij,rfl⟩
  have base (i j : I) : crossM (v i) (v j) ∈ P := by
    convert P.sub_mem (P.add_mem (sq i 0) (sq j 0)) (sq i j) using 1
    ext a b; simp [crossM, v, Matrix.vecMulVec]; ring
  have full (x y : Fin d → ℝ) : crossM x y ∈ P := by
    apply extendM (s := Set.range v) _ (hv.symm ▸ Submodule.mem_top)
    rintro _ ⟨i,rfl⟩
    rw [show crossM (v i) y = crossM y (v i) from add_comm _ _]
    apply extendM (s := Set.range v) _ (hv.symm ▸ Submodule.mem_top)
    rintro _ ⟨j,rfl⟩; exact base j i
  have total := P.sum_mem (t := Finset.univ) (fun i _ => full (Pi.single i 1) (A i))
  have half := P.smul_mem (1/2 : ℝ) total
  change A ∈ P
  have eq : A = (1/2 : ℝ) • ∑ i, crossM (Pi.single i 1) (A i) := by
    ext a b
    simp [Matrix.sum_apply, crossM, Matrix.vecMulVec, Pi.single_apply, ite_mul, mul_ite, Finset.sum_add_distrib, hA.apply b a] <;> ring 
  rw [eq]
  exact half
