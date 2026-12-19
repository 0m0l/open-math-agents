import OMAStatements.S_mo_127478
import Mathlib

-- Problem: mo-127478
-- Upstream: https://mathoverflow.net/questions/127478
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_127478
open OMA.S_mo_127478

lemma sum_eq {K : Type} [CommRing K] (n : ℕ) (f : Fin n → K) :
    finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

variable {K : Type} [CommRing K] {a b c d : ℕ}

lemma mv (A : Fin a → Fin b → K) (B : Fin b → Fin c → K) (x : Fin c → K) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  simp only [matVec, matMul, sum_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma assocM (A : Fin a → Fin b → K) (B : Fin b → Fin c → K) (C : Fin c → Fin d → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  exact congrFun (mv A B (fun k => C k j)) i

lemma oneM (A : Fin a → Fin b → K) : matMul (matOne a) A = A := by
  funext i j
  simp [matMul, sum_eq, matOne, ← Fin.ext_iff]

lemma zeroM (A : Fin a → Fin b → K) :
    matMul A (fun _ (_ : Fin c) => 0) = fun _ _ => 0 := by
  funext i j
  simp [matMul, sum_eq]

lemma Mzero (A : Fin b → Fin c → K) :
    matMul (fun (_ : Fin a) _ => 0) A = fun _ _ => 0 := by
  funext i j
  simp [matMul, sum_eq]

lemma small : ∀ a x y z : Fin 7, x.val + y.val + z.val ≤ a.val →
    a.val^2 + x.val^2 + y.val^2 + z.val^2 = 48 →
    a.val = 6 ∧ x.val = 2 ∧ y.val = 2 ∧ z.val = 2 := by decide +kernel

lemma uniqueD (v w : Fin 4 → ℕ)
    (h : ∀ i, finSum 4 (fun j => cartanD4 i j * (v j : ℤ)) = (w i : ℤ))
    (hd : nakajimaDim cartanD4 (fun i => (v i : ℤ)) (fun i => (w i : ℤ)) = 24) :
    v 0 = 6 ∧ v 1 = 4 ∧ v 2 = 4 ∧ v 3 = 4 ∧
    w 0 = 0 ∧ w 1 = 2 ∧ w 2 = 2 ∧ w 3 = 2 := by
  unfold nakajimaDim at hd
  simp only [h, two_mul, add_sub_cancel_right] at hd
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [finSum, cartanD4, show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
    show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
    show (⟨3, by decide⟩ : Fin 4) = 3 from rfl] at h0 h1 h2 h3 hd
  have e : (v 0 : ℤ)^2 + (w 1 : ℤ)^2 + (w 2 : ℤ)^2 + (w 3 : ℤ)^2 = 48 := by
    rw [← h0, ← h1, ← h2, ← h3] at hd
    rw [← h1, ← h2, ← h3]
    linear_combination 2 * hd
  have ha : v 0 < 7 := by
    by_contra! hh
    have hh' : (7 : ℤ) ≤ v 0 := by omega
    nlinarith
  have hs : w 1 + w 2 + w 3 ≤ v 0 := by omega
  have hn : (v 0)^2 + (w 1)^2 + (w 2)^2 + (w 3)^2 = 48 := by exact_mod_cast e
  have hr := small ⟨v 0, ha⟩ ⟨w 1, by omega⟩ ⟨w 2, by omega⟩ ⟨w 3, by omega⟩ hs hn
  simp only at hr
  omega

lemma delta (n k : ℕ) (x : ℤ) :
    (∑ j : Fin n, if j.val = k then x else 0) = if k < n then x else 0 := by
  by_cases h : k < n
  · simp [h, show ∀ j : Fin n, j.val = k ↔ j = ⟨k,h⟩ from fun j => ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩]
  · simp [h, show ∀ j : Fin n, j.val ≠ k from fun j => by omega]

lemma rowA (n : ℕ) (i : Fin (n-1)) :
    finSum (n-1) (fun j => cartanA (n-1) i j * dimVecA n j) = frameVecA n i := by
  have f (j : Fin (n-1)) :
      cartanA (n-1) i j * dimVecA n j =
        (if j.val = i.val then 2 * ((i.val : ℤ)+1) else 0) +
        (if j.val = i.val-1 then -(i.val : ℤ) else 0) +
        (if j.val = i.val+1 then -((i.val : ℤ)+2) else 0) := by
    unfold cartanA dimVecA
    split_ifs <;> omega
  simp only [sum_eq, f, Finset.sum_add_distrib, delta, frameVecA]
  split_ifs <;> omega

lemma multD : tensorZeroWeightMultD4 = 4960 := by decide +kernel

end OMA.Aux_mo_127478

open OMA.S_mo_127478 OMA.Aux_mo_127478

theorem OMA.solution : type_of% @OMA.S_mo_127478.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, uniqueD, ?_⟩
  · intro n hn
    refine ⟨rowA n, ?_⟩
    unfold nakajimaDim
    simp only [rowA, two_mul, add_sub_cancel_right]
    have f (i : Fin (n-1)) : dimVecA n i * frameVecA n i =
        if i.val = n-2 then (n : ℤ) * (n-1) else 0 := by
      unfold dimVecA frameVecA
      split_ifs with h h' <;> try omega
      · rw [show (i.val : ℤ) + 1 = n - 1 by omega, mul_comm]
    simp only [sum_eq, f, delta, if_pos (show n-2 < n-1 by omega)]
  · intro K _ B S j i h
    obtain ⟨hs, hi⟩ := h
    dsimp only [springerEndo]
    have hj : matMul (matMul j i) j = matMul (matMul j B) S := by
      rw [assocM, hi, assocM]
    have hb : matMul (matMul j i) (matMul j B) = fun _ _ => 0 := by
      rw [← assocM, hj, assocM, hs, zeroM]
    refine ⟨?_, ?_, mv j i, ?_, ?_⟩
    · intro u
      rw [← mv, hb]
      funext r
      simp [matVec, sum_eq]
    · intro v
      rw [← mv, hj, mv]
    · rw [← assocM (matMul j i) j i, hj, ← assocM (matMul j i) _ i,
        ← assocM (matMul j i) _ S, hb, Mzero, Mzero]
    · intro g G t T hg ht
      dsimp only [isNakajimaA2Rep, springerEndo]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [assocM _ T, ← assocM T, ← assocM T, ht.2, oneM,
          assocM, ← assocM S, hs, Mzero, zeroM]
      · rw [assocM t i, ← assocM i, hi, assocM _ G, ← assocM G, ← assocM G,
          hg.2, oneM, assocM, assocM]
      · rw [assocM, ← assocM T, ht.2, oneM]
  · intro K _ x y z
    refine ⟨![![1], ![0]], ![![0, x]], ![![1,0], ![0,1], ![0,0]],
      ![![0,x,y], ![0,0,z]], ⟨?_, ?_⟩, ?_⟩
    all_goals
      funext r s
      fin_cases r <;> fin_cases s <;> norm_num [matMul, finSum, springerEndo, strictUpper3]
  · decide +kernel
  · decide +kernel
  · intro a k v h hd
    let w : Fin 4 → ℕ := fun i => if i.val = a.val then k else 0
    have hw : singleFrameD4 a k = fun i => (w i : ℤ) := by
      funext i
      simp [w, singleFrameD4]
    rw [hw] at hd
    simp only [hw] at h
    have hu := uniqueD v w h hd
    fin_cases a <;> norm_num [w] at hu
  · have h := multD
    exact ⟨h, by rw [h]; decide⟩
