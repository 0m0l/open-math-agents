import OMAStatements.S_mo_334232
import Mathlib

-- Problem: mo-334232
-- Upstream: https://mathoverflow.net/questions/334232
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_334232
namespace OMA.Aux_mo_334232

lemma fs (n : ℕ) (f : Fin n → ℤ) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

variable {r : ℕ} (d : Fin r → Fin r) (N : Fin r → Fin r → Fin r → ℕ)

lemma row (U : Fin r → Fin r → ℤ) (x y : Fin r) :
    matMul r (hypInv1 r d) U x y = U (d x) y := by
  simp [matMul, fs, hypInv1, ite_mul]

lemma triple (f : Fin r × Fin r × Fin r → ℤ) :
    finSum r (fun a => finSum r (fun b => finSum r (fun c => f (a,b,c)))) =
    ∑ x, f x := by
  simp only [fs, Fintype.sum_prod_type]

lemma diag (x : Fin r × Fin r × Fin r) :
    spineMul r (hypInv2 r d N) (spineId r N) x x = hypInv2 r d N x x := by
  unfold spineMul
  rw [triple (fun y => hypInv2 r d N x y * spineId r N y x)]
  simp only [spineId, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mul_one]
  unfold hypInv2
  split_ifs <;> simp_all

lemma bounds {α : Type} [Fintype α] (f g : α → ℤ) (e a : α)
    (he : f e = 1) (ha : f a < g a) (h : ∀ i, 0 ≤ f i ∧ f i ≤ g i) :
    1 ≤ ∑ i, f i ∧ ∑ i, f i < ∑ i, g i := by
  constructor
  · rw [← he]
    exact Finset.single_le_sum (fun i _ => (h i).1) (Finset.mem_univ e)
  · exact Finset.sum_lt_sum (fun i _ => (h i).2) ⟨a, Finset.mem_univ a, ha⟩

lemma tr (M : (Fin r × Fin r × Fin r) → (Fin r × Fin r × Fin r) → ℤ) :
    spineTrace r M = ∑ x, M x x := triple (fun x => M x x)

end OMA.Aux_mo_334232
open OMA.Aux_mo_334232

theorem OMA.solution : type_of% @OMA.S_mo_334232.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro r d N ⟨_, ⟨e, he, hu⟩, _⟩ ⟨a, ha⟩
    simp only [wrtTrace, fs, row, tr, diag]
    refine and_assoc.mp ⟨bounds _ _ e a ?_ ?_ ?_,
      bounds _ _ (e,e,e) (a,d a,e) ?_ ?_ ?_⟩
    · simp [matId, he]
    · simp [matId, ha]
    · intro i
      simp [matId]
      split <;> norm_num
    · simp [hypInv2, he, hu]
    · simp [hypInv2, spineId, ha, hu]
    · intro i
      unfold hypInv2 spineId
      split_ifs <;> grind
  · intro r d N _ h
    constructor
    · intro U
      simp only [wrtTrace, row, h]
    · intro U hU
      have eq : hypInv2 r d N = spineId r N := by
        funext x y
        simp [hypInv2, spineId, h]
      rw [eq, hU]
  · refine ⟨fun a => -a, fun a b c => if a + b + c = 0 then 1 else 0, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold isFusionData
      decide
    · decide
    · simp only [wrtTrace, row]
      decide
    · decide
    · simp only [spineTrace, diag]
      decide
