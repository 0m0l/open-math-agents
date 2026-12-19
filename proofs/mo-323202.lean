import OMAStatements.S_mo_323202
import Mathlib

open Matrix
open scoped BigOperators
open OMA.S_mo_323202

theorem det_add_vecMulVec_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (u v : ι → ℝ) : (A + vecMulVec u v).det = A.det + ∑ j, v j * (A.updateCol j u).det := by
  classical
  let w : Finset ι → ι → ℝ := fun S k => if k ∈ S then v k else 0
  have key : ∀ S : Finset ι, (A + vecMulVec u (w S)).det =
      A.det + ∑ j ∈ S, v j * (A.updateCol j u).det := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : w ∅ = 0 := by funext k; simp [w]
      rw [this]; simp
    | insert j S hj ih =>
      set AS := A + vecMulVec u (w S) with hAS
      have hcolj : ∀ i, AS i j = A i j := by
        intro i; simp [AS, w, vecMulVec_apply, hj]
      have h1 : A + vecMulVec u (w (insert j S)) =
          AS.updateCol j ((fun i => AS i j) + v j • u) := by
        ext i k
        by_cases hk : k = j
        · subst hk; simp [AS, w, vecMulVec_apply, hj, updateCol_self]; ring
        · simp [AS, w, vecMulVec_apply, hk, updateCol_ne hk, Finset.mem_insert]
      have h2a : AS.updateCol j u = A.updateCol j u + vecMulVec u (w S) := by
        ext i k
        by_cases hk : k = j
        · subst hk; simp [w, hj, vecMulVec_apply]
        · simp [AS, updateCol_ne hk]
      have h2b : A.updateCol j u * (1 + replicateCol Unit (Pi.single j (1 : ℝ)) *
          replicateRow Unit (w S)) = A.updateCol j u + vecMulVec u (w S) := by
        ext i k
        simp only [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
        congr 1
        rw [← Matrix.mul_assoc]
        simp only [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, Finset.univ_unique,
          Finset.sum_singleton, vecMulVec_apply]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Pi.single_apply, hb]
        · simp
      have h2 : AS.updateCol j u = A.updateCol j u *
          (1 + replicateCol Unit (Pi.single j (1 : ℝ)) * replicateRow Unit (w S)) := by
        rw [h2a, h2b]
      have hE : (1 + replicateCol Unit (Pi.single j (1 : ℝ)) * replicateRow Unit (w S)).det = 1 := by
        rw [det_one_add_replicateCol_mul_replicateRow]
        simp [dotProduct, w, Pi.single_apply, hj]
      rw [h1, det_updateCol_add, det_updateCol_smul, updateCol_eq_self, h2, det_mul, hE, mul_one,
        ih, Finset.sum_insert hj]
      ring
  have hw : w Finset.univ = v := by funext k; simp [w]
  have h := key Finset.univ
  rw [hw] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_323202.main := by
  intro ι _ _ A _
  have hdet : ∀ (b c : ι → ℝ) (s : Finset ι), (principal (A - vecMulVec b c) s).det =
      (principal A s).det - ∑ i : s, ∑ j : s, (principal A s).adjugate j i * (b i * c j) := by
    intro b c s
    have e : principal (A - vecMulVec b c) s =
        principal A s + vecMulVec (fun i : s => -b i) (fun j : s => c j) := by
      ext i j
      simp [principal, vecMulVec_apply, sub_eq_add_neg]
    rw [e, det_add_vecMulVec_aux]
    have hc : ∀ j : s, ((principal A s).updateCol j (fun i : s => -b i)).det =
        ∑ i : s, (principal A s).adjugate j i * (-b i) := by
      intro j
      rw [← cramer_apply, cramer_eq_adjugate_mulVec]
      rfl
    simp_rw [hc]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · rintro ⟨b, c, h⟩
    refine ⟨vecMulVec b c, fun i j k l => by simp only [vecMulVec_apply]; ring, fun s => ?_⟩
    have := h s
    rw [hdet] at this
    simp only [vecMulVec_apply]
    linarith
  · rintro ⟨X, hm, hs⟩
    have hbc : ∃ b c : ι → ℝ, ∀ i j, X i j = b i * c j := by
      by_cases hX : ∀ i j, X i j = 0
      · exact ⟨0, 0, fun i j => by simp [hX i j]⟩
      · simp only [not_forall] at hX
        obtain ⟨i0, j0, h0⟩ := hX
        refine ⟨fun i => X i j0, fun j => X i0 j / X i0 j0, fun i j => ?_⟩
        have := hm i j i0 j0
        field_simp
        linarith
    obtain ⟨b, c, hbc⟩ := hbc
    refine ⟨b, c, fun s => ?_⟩
    rw [hdet]
    have := hs s
    simp only [hbc] at this
    linarith
