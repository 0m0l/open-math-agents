import OMAStatements.S_mo_275196
import Mathlib

-- Problem: mo-275196
-- Upstream: https://mathoverflow.net/questions/275196
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_275196
open OMA.S_mo_275196
variable {k : Type*} [Field k] {n : ℕ}

lemma fs (f : Fin n → k) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

lemma assoc (A B C : Fin n → Fin n → k) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, fs, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma entry (A : Fin n → Fin n → k) (c : k) (i j : Fin n) :
    matMul A (fun a b => matScalar c a b + regNilp a b) i j =
      matMul (fun a b => matScalar c a b + regNilp a b) A i j ↔
    (if h : 0 < j.val then A i ⟨j.val - 1, by omega⟩ else 0) =
    (if h : i.val + 1 < n then A ⟨i.val + 1, h⟩ j else 0) := by
  have l : (∑ r : Fin n, A i r * regNilp r j) =
      (if h : 0 < j.val then A i ⟨j.val - 1, by omega⟩ else 0) := by
    split
    · rw [Finset.sum_eq_single_of_mem (⟨j.val - 1, by omega⟩ : Fin n) (Finset.mem_univ _)]
      · simp [regNilp, show j.val - 1 + 1 = j.val by omega]
      · intro r _ hr
        simp [Fin.ext_iff] at hr
        simp [regNilp, show r.val + 1 ≠ j.val by omega]
    · apply Finset.sum_eq_zero
      intro r _
      simp [regNilp, show r.val + 1 ≠ j.val by omega]
  have r : (∑ t : Fin n, regNilp i t * A t j) =
      (if h : i.val + 1 < n then A ⟨i.val + 1, h⟩ j else 0) := by
    split
    · rw [Finset.sum_eq_single_of_mem (⟨i.val + 1, by omega⟩ : Fin n) (Finset.mem_univ _)]
      · simp [regNilp]
      · intro t _ ht
        simp [Fin.ext_iff] at ht
        simp [regNilp, show i.val + 1 ≠ t.val by omega]
    · apply Finset.sum_eq_zero
      intro t _
      simp [regNilp, show i.val + 1 ≠ t.val by omega]
  simp only [matMul, fs, mul_add, add_mul, Finset.sum_add_distrib, l, r]
  simp [matScalar, mul_ite, ite_mul, mul_comm c]

lemma comm (A : Fin n → Fin n → k) (c : k) :
    matMul A (fun a b => matScalar c a b + regNilp a b) =
      matMul (fun a b => matScalar c a b + regNilp a b) A ↔ isUpperToeplitz A := by
  simp only [funext_iff, entry]
  constructor
  · intro H
    constructor
    · intro i j
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
      induction j using Fin.induction generalizing i with
      | zero =>
        intro lt
        let p : Fin _ := ⟨i.val - 1, show i.val - 1 < n + 1 by omega⟩
        have e := H p 0
        have hp : p.val + 1 = i.val := by dsimp [p]; omega
        simp [hp, i.isLt] at e; exact e.symm
      | succ j ih =>
        intro lt
        let p : Fin _ := ⟨i.val - 1, show i.val - 1 < n + 1 by omega⟩
        have hp : p.val + 1 = i.val := by dsimp [p]; omega
        have e := H p j.succ
        refine Eq.trans ?_ (ih p (by simp at lt ⊢; omega))
        simp [hp, i.isLt] at e; exact e.symm
    · intro i j hi hj
      simpa [hi] using H i ⟨j.val + 1, hj⟩
  · rintro ⟨lo, step⟩ i j
    split <;> split
    · simpa using step i ⟨j.val - 1, by omega⟩ (by omega) (by simp; omega) |>.trans
        (by congr 1; ext; simp; omega)
    · apply lo; simp; omega
    · symm; apply lo; simp; omega
    · rfl

lemma br (A : Fin n → Fin n → k) (c : k) :
    matBracket A (fun a b => matScalar c a b + regNilp a b) = (fun _ _ => 0) ↔
      isUpperToeplitz A := by
  rw [← comm A c]
  simp only [funext_iff, matBracket, sub_eq_zero]

lemma diag (A : Fin n → Fin n → k) (h : isUpperToeplitz A) (hn : 0 < n)
    (i : Fin n) : A i i = A ⟨0, hn⟩ ⟨0, hn⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (h.2 i.castSucc i.castSucc (by simp) (by simp)).symm.trans ih

end OMA.Aux_mo_275196

open OMA.S_mo_275196 OMA.Aux_mo_275196

theorem OMA.solution : type_of% @OMA.S_mo_275196.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ n μ σ sur mono
    have mp : ∀ A B : Fin n → Fin n → k, inParabolic μ A → inParabolic μ B →
        inParabolic μ (matMul A B) := by
      intro A B a b i j lt
      rw [matMul, fs]
      apply Finset.sum_eq_zero
      intro r _
      by_cases h : μ i < μ r
      · rw [a i r h, zero_mul]
      · rw [b r j (by omega), mul_zero]
    have mu : ∀ A B : Fin n → Fin n → k, inUnipRad μ A → inUnipRad μ B →
        inUnipRad μ (matMul A B) := by
      intro A B a b i j lt
      rw [matMul, fs]
      apply Finset.sum_eq_zero
      intro r _
      by_cases h : μ i ≤ μ r
      · rw [a i r h, zero_mul]
      · rw [b r j (by omega), mul_zero]
    have mb : ∀ A B : Fin n → Fin n → k, inBorel σ A → inBorel σ B →
        inBorel σ (matMul A B) := by
      intro A B a b i j lt
      rw [matMul, fs]
      apply Finset.sum_eq_zero
      intro r _
      obtain ⟨t, rfl⟩ := sur r
      by_cases h : t.val < i.val
      · rw [a i t h, zero_mul]
      · rw [b t j (by omega), mul_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B a b
      exact ⟨mp A B a b, fun i j h => by rw [matBracket, mp A B a b i j h, mp B A b a i j h, sub_zero]⟩
    · intro A B a b
      exact ⟨mu A B a b, fun i j h => by rw [matBracket, mu A B a b i j h, mu B A b a i j h, sub_zero]⟩
    · intro A B a b
      exact ⟨mb A B a b, fun i j h => by rw [matBracket, mb A B a b i j h, mb B A b a i j h, sub_zero]⟩
    · exact fun A a i j h => a _ _ (mono j i h.le)
    · intro A a i j
      obtain ⟨s, rfl⟩ := sur i
      obtain ⟨t, rfl⟩ := sur j
      intro lt
      exact a s t (lt_of_not_ge fun h => lt.not_ge (mono s t h))
    · intro i j h
      dsimp only at h
      simp [regNilp, show i.val + 1 ≠ j.val by omega]
    · intro A
      constructor <;> intro a i j h <;> exact a i j (by simp only at *; omega)
  · intro k _ n hn hc c ne X
    refine ⟨?_, fun A => br A c, ?_, ?_, ?_, fun _ h => h.1.1, ?_⟩
    · simp [matTrace, fs, X, matScalar, regNilp, nsmul_eq_mul, hc]
    · intro A a
      let z : Fin n := ⟨0, by omega⟩
      refine ⟨A z z, fun i j => A i j - matScalar (A z z) i j, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro i j h
        simp [a.1 i j h, matScalar, show i ≠ j by omega]
      · intro i j hi hj
        dsimp only
        rw [a.2 i j hi hj]
        simp [matScalar, Fin.ext_iff]
      · intro i
        exact sub_eq_zero.mpr (by simpa [matScalar, z] using diag A a (by omega) i)
      · intro i j
        exact (sub_add_cancel _ _).symm
    · intro h
      exact ne (by simpa [X, matScalar, regNilp] using h.2 ⟨0, by omega⟩)
    · rintro g h ⟨a, ga⟩ ⟨b, hb⟩
      constructor
      · rw [← comm _ c, assoc, (comm h c).mpr b, ← assoc, (comm g c).mpr a, assoc]
      · intro i
        rw [matMul, fs, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · simp [ga, hb]
        · intro r _ hr
          rcases lt_or_gt_of_ne hr with l|l
          · rw [a.1 i r l, zero_mul]
          · rw [b.1 r i l, mul_zero]
    · intro i j h
      simp [X, matScalar, regNilp, show i ≠ j by omega, show i.val + 1 ≠ j.val by omega]
  · intro k _ hc c X g
    unfold X
    rw [br]
    constructor
    · rintro ⟨det, a⟩
      have l := a.1 1 0 (by decide)
      have d : g 0 0 = g 1 1 := a.2 0 0 (by decide) (by decide)
      rw [l, ← d, mul_zero, sub_zero] at det
      have e : g 0 0 = 1 := by
        apply sub_eq_zero.mp
        apply mul_self_eq_zero.mp
        linear_combination det - g 0 0 * hc + hc
      exact ⟨e, d ▸ e, l⟩
    · rintro ⟨a, b, l⟩
      refine ⟨by simp [a, b, l], ?_, ?_⟩
      · intro i j h
        fin_cases i <;> fin_cases j <;> first | exact l | contradiction
      · intro i j hi hj
        fin_cases i <;> fin_cases j <;> first | exact a.trans b.symm | contradiction
