import OMAStatements.S_mo_506901
import Mathlib

-- Problem: mo-506901
-- Upstream: https://mathoverflow.net/questions/506901
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_506901
open OMA.S_mo_506901

lemma sr {R : Type} [CommRing R] (n : ℕ) (f : Fin n → R) :
    sumFinR n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinR]
  | succ n ih => rw [sumFinR, ih, Fin.sum_univ_castSucc]

lemma sn (n : ℕ) (f : Fin n → ℕ) : sumFinNat n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => rw [sumFinNat, ih, Fin.sum_univ_castSucc]

lemma si (n : ℕ) (f : Fin n → ℤ) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_castSucc]

lemma small {R : Type} [CommRing R] (a b : ℤ) (h : a ≠ b) :
    Subsingleton ((weightRep R b).space a) := by
  simp [weightRep, h]
  infer_instance

end OMA.Aux_mo_506901

open OMA.S_mo_506901 OMA.Aux_mo_506901

theorem OMA.solution : type_of% @OMA.S_mo_506901.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro d l m r s t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [si, lineBundleCocycle, Finset.sum_sub_distrib]
    all_goals
      funext j
      simp only [lineBundleCocycle, laurentMul, laurentInv]
      split_ifs <;> omega
  · intro R _ d φ w v
    by_cases h : w = 1
    · have := small (R := R) w 0 (by omega)
      have hv : v = (gradedPow (weightRep R 0) (d + 1)).zero w := by
        funext i
        exact Subsingleton.elim _ _
      rw [hv, φ.map_zero]
    · have := small (R := R) w 1 h
      exact Subsingleton.elim _ _
  · intro R _ d m f hf e he
    rw [eulerMap, sr]
    apply Finset.sum_eq_zero
    intro r _
    unfold mulVar
    split
    · rfl
    next h =>
      apply hf
      rw [sn] at he ⊢
      have hh : (∑ j, if j = r then e r - 1 else e j) + 1 = ∑ j, e j := by
        have one : (∑ j, if j = r then (1 : ℕ) else 0) = 1 := by simp
        conv_lhs => rhs; rw [← one]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split <;> grind
      omega
  · intro R _ d h
    refine ⟨fun _ => polyOne d, ?_, ?_⟩
    · intro r e he
      simp [polyOne, show sumFinNat (d+1) e ≠ 0 by omega]
    · intro he
      let e : Fin (d+1) → ℕ := fun i => if i = 0 then 1 else 0
      have hh := congrFun he e
      rw [eulerMap, sr, Finset.sum_eq_single (0 : Fin (d+1))] at hh
      · apply h
        have hz : (fun j => if j = 0 then e 0 - 1 else e j) = fun _ => 0 := by
          funext j
          simp [e]
        simp only [mulVar, show e 0 ≠ 0 by simp [e], ↓reduceIte, hz] at hh
        simpa [polyOne, sn] using hh
      · intro i _ hi
        simp [mulVar, e, hi]
      · simp
  · intro R _ d h
    rintro ⟨f, hf⟩
    apply h
    simpa [eulerMap, sr, mulVar, polyOne, sn] using
      (congrFun hf (fun _ => 0)).symm
  · intro A _ d u r hr
    refine ⟨?_, ?_, ?_⟩
    · intro c
      simp [chartEuler, sr, chartSection, mul_ite, hr]
    · intro j hj
      have eq : ∀ k, u k * cotangentBasis u r j k =
          (if k = j then u j else 0) - (if k = r then u j else 0) := by
        intro k
        unfold cotangentBasis
        split_ifs <;> simp_all
      simp [chartEuler, sr, eq, Finset.sum_sub_distrib]
    · intro a ha k
      rw [chartEuler, sr] at ha
      rw [sr]
      have eq : ∀ j, (if j = r then 0 else a j * cotangentBasis u r j k) =
          (if j = k then a k else 0) - (if k = r then 1 else 0) * (u j * a j) := by
        intro j
        unfold cotangentBasis
        split_ifs <;> grind
      simp [eq, Finset.sum_sub_distrib, ha]
  · intro A _ d u v r s hrs hr hs hinv hv
    constructor
    · intro j hj hj'
      funext k
      have h := hv j
      simp only [vecScale, vecSub, cotangentBasis]
      split_ifs <;> grind
    · funext k
      simp only [vecScale, cotangentBasis]
      split_ifs <;> grind
  · intro d _
    rintro ⟨a, h, h₂⟩
    unfold twiceElemSym2 at h₂
    simp only [si] at h h₂
    have hn : 0 ≤ ∑ i, (a i * a i + 2 * a i + 1) := by
      apply Finset.sum_nonneg
      intro i _
      nlinarith [sq_nonneg (a i + 1)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h] at hn
    simp at hn
    rw [h] at h₂
    nlinarith
  · exact ⟨fun _ => -2, by norm_num [sumFinInt]⟩
