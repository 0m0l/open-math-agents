import OMAStatements.S_mo_47690
import Mathlib

-- Problem: mo-47690
-- Upstream: https://mathoverflow.net/questions/47690
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_47690
open OMA.S_mo_47690
variable {n : ℕ} (Q : LoopFreeQuiver n) (v w : Fin n → ℤ)

lemma sums (m : ℕ) (f : Fin m → ℤ) : sumFin m f = ∑ i, f i := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma symC (i j : Fin n) : cartanMatrix Q j i = cartanMatrix Q i j := by
  simp only [cartanMatrix, eq_comm (a := j), Q.adj_symm j i]

lemma commute : dot v w = dot w v := by
  simp only [dot, sums, mul_comm]

lemma pair (M : Fin n → Fin n → ℤ) :
    dot (matVec M v) w = dot v (matVec (langlandsDual M) w) := by
  simp only [dot, matVec, langlandsDual, sums, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma cv (i : Fin n) :
    matVec (cartanMatrix Q) v i = 2 * v i - matVec (adjInt Q) v i := by
  have h (j : Fin n) : cartanMatrix Q i j * v j =
      (if j = i then 2 * v j else 0) - adjInt Q i j * v j := by
    by_cases e : i = j
    · subst j; simp [cartanMatrix, adjInt, Q.adj_diag]
    · simp [cartanMatrix, adjInt, e, Ne.symm e]
  simp [matVec, sums, h, Finset.sum_sub_distrib]

lemma updateDot (k : Fin n) (u : Fin n → ℤ) :
    dot u (reflectDimVec Q k v w) = dot u v + u k * nakajimaWeight Q v w k := by
  have h (i : Fin n) : u i * reflectDimVec Q k v w i =
      u i * v i + if i = k then u k * nakajimaWeight Q v w k else 0 := by
    by_cases e : i = k
    · subst i; simp [reflectDimVec, nakajimaWeight, cv]; ring
    · simp [reflectDimVec, e]
  simp [dot, sums, h, Finset.sum_add_distrib]

lemma reflMV (k i : Fin n) :
    matVec (cartanMatrix Q) (reflectDimVec Q k v w) i =
    matVec (cartanMatrix Q) v i + cartanMatrix Q i k * nakajimaWeight Q v w k :=
  updateDot Q v w k (cartanMatrix Q i)

lemma reflDim (k : Fin n) :
    nakajimaDim Q (reflectDimVec Q k v w) w = nakajimaDim Q v w := by
  have s : langlandsDual (cartanMatrix Q) = cartanMatrix Q := funext fun i => funext (symC Q i)
  let r := reflectDimVec Q k v w
  change 2 * dot r w - dot r (matVec (cartanMatrix Q) r) = _
  rw [commute r w, commute r (matVec _ r), updateDot, updateDot, pair r v, s,
    commute r, updateDot, reflMV, commute w v, commute (matVec _ v) v]
  have d : cartanMatrix Q k k = 2 := by simp [cartanMatrix]
  rw [d]
  unfold nakajimaDim quadForm nakajimaWeight
  ring

lemma LL (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (i.castAdd n) (j.castAdd n) = cartanMatrix Q i j := by
  simp [cartanMatrix, doubledCopyQuiver, Fin.ext_iff]

lemma RR (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (Fin.natAdd n i) (Fin.natAdd n j) = cartanMatrix Q i j := by
  simp [cartanMatrix, doubledCopyQuiver, Fin.ext_iff]

lemma LR (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (i.castAdd n) (Fin.natAdd n j) =
      if i = j then -1 else 0 := by
  by_cases e : i.val = j.val <;> simp [cartanMatrix, doubledCopyQuiver, Fin.ext_iff, e] <;> omega

lemma RL (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (Fin.natAdd n i) (j.castAdd n) =
      if i = j then -1 else 0 := by
  rw [symC, LR]
  simp only [eq_comm (a := j)]

lemma swapL (i : Fin n) : swapIdx (i.castAdd n) = Fin.natAdd n i := by
  simp [swapIdx, Fin.ext_iff, Nat.add_comm]

lemma swapR (i : Fin n) : swapIdx (Fin.natAdd n i) = i.castAdd n := by
  simp [swapIdx, Fin.ext_iff]

lemma doubled :
    quadForm (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) =
    quadForm (cartanMatrix Q) w - nakajimaDim Q v w := by
  have l (i : Fin n) : joinVec v w (i.castAdd n) = v i := by simp [joinVec]
  have r (i : Fin n) : joinVec v w (Fin.natAdd n i) = w i := by simp [joinVec]
  simp only [quadForm, nakajimaDim, dot, matVec, sums, Fin.sum_univ_add (a := n) (b := n),
    l, r, LL, RR, LR, RL]
  simp [mul_add, Finset.sum_add_distrib, mul_comm]
  ring

end OMA.Aux_mo_47690

open OMA.S_mo_47690 OMA.Aux_mo_47690

theorem OMA.solution : type_of% @OMA.S_mo_47690.main := by
  refine ⟨?_, ?_, ?_, by decide, ?_, by decide, ?_, by decide, by decide⟩
  · intro n Q v w
    refine ⟨?_, ?_, ?_⟩
    · simp only [repSpaceDim, gaugeGroupDim, nakajimaDim, quadForm, dot, sums, cv,
        mul_sub, mul_left_comm (v _) 2, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      ring
    · simp only [nakajimaDim, quadForm, nakajimaWeight, dot, sums, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm]
      ring
    · intro k
      refine ⟨?_, reflDim Q v w k⟩
      intro i
      unfold weylReflect nakajimaWeight
      rw [reflMV]
      unfold nakajimaWeight
      ring
  · intro n Q
    exact ⟨symC Q, fun v w => pair v w _⟩
  · intro n Q
    refine ⟨?_, doubled Q⟩
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [swapL, swapR, LL, RR, LR, RL]
  · intro x hx
    simp only [quadForm, dot, matVec, sums, Nat.reduceAdd, Fin.sum_univ_two]
    change 0 < x 0 * (2 * x 0 + -1 * x 1) + x 1 * (-1 * x 0 + 2 * x 1)
    obtain ⟨i, hi⟩ := hx
    have hp := sq_pos_of_ne_zero hi
    fin_cases i <;> norm_num at hp <;>
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  · intro i
    fin_cases i <;> decide
