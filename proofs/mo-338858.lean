import OMAStatements.S_mo_338858
import Mathlib

-- Problem: mo-338858
-- Upstream: https://mathoverflow.net/questions/338858
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_338858
open OMA.S_mo_338858

def p (u v : Fin 6) (k : ℕ) : ℤ :=
  if s3Bruhat u v then if k = 0 then 1 else 0 else 0

lemma strict : ∀ u v, s3Bruhat u v = true → u ≠ v → s3Len u < s3Len v := by
  decide

lemma bound : ∀ u, s3Len u ≤ 3 := by decide

lemma high (u v : Fin 6) (k : ℕ) (h : 3 < k) : klR u v k = 0 := by
  unfold klR
  simp only [beq_iff_eq]
  split <;> split <;> try omega
  split <;> simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
    show k ≠ 3 by omega]

lemma mulP (u z v : Fin 6) (k : ℕ) (hz : s3Bruhat z v = true) :
    polyMul (klR u z) (p z v) k = klR u z k := by
  have aux (n : ℕ) (hn : n ≤ k) :
      (List.range n).foldl (fun acc i => acc + klR u z i * p z v (k-i)) (0 : ℤ) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp [p, hz, show k - n ≠ 0 by omega]
  unfold polyMul
  rw [List.range_succ, List.foldl_append, aux k le_rfl]
  simp [p, hz]

def total (u v : Fin 6) (k : ℕ) : ℤ :=
  (List.finRange 6).foldl (fun acc z =>
    if s3Bruhat u z && u != z && s3Bruhat z v then acc + klR u z k else acc) 0

lemma rhs (u v : Fin 6) (P : Fin 6 → Fin 6 → ℕ → ℤ) (k : ℕ)
    (h : ∀ z, s3Bruhat u z = true → u ≠ z → s3Bruhat z v = true →
      polyMul (klR u z) (P z v) k = klR u z k) :
    klDualityRHS u v P k = total u v k := by
  unfold klDualityRHS total
  congr 1
  funext a z
  split
  next hz =>
    simp only [Bool.and_eq_true, bne_iff_ne] at hz
    rw [h z hz.1.1 hz.1.2 hz.2]
  rfl

lemma small : ∀ u v : Fin 6, ∀ k : Fin 4, s3Bruhat u v = true → u ≠ v →
    total u v k = (if k.val = s3Len v - s3Len u then 1 else 0) -
      (if k.val = 0 then 1 else 0) := by
  decide

lemma large (u v : Fin 6) (k : ℕ) (hk : 3 < k) : total u v k = 0 := by
  unfold total
  simp only [high _ _ k hk, add_zero, ite_self]
  rfl

lemma recSmall : ∀ u v s : Fin 6, ∀ k : Fin 5,
        (s = 1 ∨ s = 2) → s3Len (s3Mul s v) < s3Len v →
        klR u v k =
          if s3Len (s3Mul s u) < s3Len u then
            klR (s3Mul s u) (s3Mul s v) k
          else
            (if k.val = 0 then 0 else klR (s3Mul s u) (s3Mul s v) (k.val - 1)) +
              ((if k.val = 0 then 0 else klR u (s3Mul s v) (k.val - 1)) - klR u (s3Mul s v) k) := by
  decide

lemma formula (u v : Fin 6) (k : ℕ) (h : s3Bruhat u v = true) (hne : u ≠ v) :
    total u v k = (if k = s3Len v - s3Len u then 1 else 0) -
      (if k = 0 then 1 else 0) := by
  by_cases hk : k < 4
  · exact small u v ⟨k, hk⟩ h hne
  have := bound v
  rw [large u v k (by omega), if_neg (by omega), if_neg (by omega)]
  simp

lemma exampleDim : ∀ w : Fin 6, inWI w = true → s3Len 0 < s3Len w →
    p (s3Mul 1 0) (s3Mul 1 w) 0 = 1 ∧ parabolicExtDim p 0 w (s3Len w) = 1 := by
  decide

end OMA.Aux_mo_338858

open OMA.S_mo_338858 OMA.Aux_mo_338858

theorem OMA.solution : type_of% @OMA.S_mo_338858.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W le len extDim mono prop y w h j
    by_contra hn
    exact (Nat.not_le_of_lt h) (mono y w (prop y w j hn).1)
  · decide
  · intro u v s k hs hv
    by_cases hk : k < 5
    · exact recSmall u v s ⟨k, hk⟩ hs hv
    simp [high _ _ k (by omega), high _ _ (k - 1) (by omega)]
  · intro P diag deg dual u v huv
    suffices ∀ n : ℕ, ∀ a, 3 < s3Len a + n → s3Bruhat a v = true → P a v 0 = 1 from
      this 4 u (by omega) huv
    intro n
    induction n with
    | zero =>
      intro a ha
      have := bound a
      omega
    | succ n ih =>
      intro a ha hav
      by_cases he : a = v
      · subst a
        exact diag v
      have lt := strict a v hav he
      have hr : klDualityRHS a v P 0 = total a v 0 := by
        apply rhs
        intro z haz hn hzv
        have := strict a z haz hn
        change 0 + klR a z 0 * P z v 0 = klR a z 0
        rw [ih z (by omega) hzv, mul_one, zero_add]
      have hd := dual a v 0 hav he
      rw [hr, formula a v 0 hav he, if_pos (Nat.zero_le _), Nat.sub_zero,
        deg a v _ hav he (by omega), if_neg (show 0 ≠ s3Len v - s3Len a by omega),
        if_pos rfl] at hd
      omega
  · refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u k
      have hr : ∀ a, s3Bruhat a a = true := by decide
      simp [p, hr]
    · intro u v k h
      simp [p, h]
    · intro u v k h hn hk
      have := strict u v h hn
      simp [p, show k ≠ 0 by omega]
    · intro u v k h hn
      rw [rhs u v p k (fun z _ _ hz => mulP u z v k hz), formula u v k h hn]
      simp only [p, h, ↓reduceIte]
      split_ifs <;> omega
    · intro y w j hj
      unfold parabolicExtDim at hj
      split at hj
      next h =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hm : ∀ a b, s3Bruhat a b = true → s3Len a ≤ s3Len b := by decide
        have := hm y w h.1.1
        exact ⟨h.1.1, by omega⟩
      exact False.elim (hj rfl)
    · intro w hw hl
      obtain ⟨hp, hd⟩ := exampleDim w hw hl
      exact ⟨hp, s3Len w, hd⟩
