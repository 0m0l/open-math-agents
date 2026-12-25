import OMAStatements.S_mo_245014
import Mathlib

namespace OMA.P_mo_245014
open OMA.S_mo_245014

lemma intPow_eq (p : Int) : ∀ n, intPow p n = p ^ n
  | 0 => by rw [intPow, pow_zero]
  | n + 1 => by rw [intPow, intPow_eq p n, pow_succ]; ring

lemma leibniz (n : Nat) (f : Series) (hn : 1 ≤ n) :
    dOp (xPowMul n f) = pAdd (pScale (n : Int) (xPowMul (n - 1) f)) (xPowMul n (dOp f)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  funext k
  simp only [dOp, xPowMul, pAdd, pScale, Nat.add_sub_cancel]
  rcases lt_trichotomy k m with h | h | h
  · rw [if_pos (by omega), if_pos h, if_pos (by omega)]; ring
  · subst h
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = m + 1 + j := ⟨k - (m + 1), by omega⟩
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show m + 1 + j + 1 - (m + 1) = j + 1 by omega, show m + 1 + j - m = j + 1 by omega,
      show m + 1 + j - (m + 1) = j by omega]
    push_cast; ring

/-- multiplication by (1 - x^n) -/
def A (n : Nat) (f : Series) : Series := pSub f (xPowMul n f)

lemma A_scale (n : Nat) (c : Int) (f : Series) : A n (pScale c f) = pScale c (A n f) := by
  funext k; simp only [A, pSub, pScale, xPowMul]; split_ifs <;> ring

lemma A_sub (n : Nat) (f g : Series) : A n (pSub f g) = pSub (A n f) (A n g) := by
  funext k; simp only [A, pSub, xPowMul]; split_ifs <;> ring

lemma xPow_comm (a b : Nat) (f : Series) : xPowMul a (xPowMul b f) = xPowMul b (xPowMul a f) := by
  funext k; simp only [xPowMul]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

lemma A_xPow (n m : Nat) (f : Series) : A n (xPowMul m f) = xPowMul m (A n f) := by
  funext k; simp only [A, pSub]
  rw [xPow_comm n m f]
  simp only [xPowMul, pSub]; split_ifs <;> first | simp | omega | rfl

lemma dOp_sub (f g : Series) : dOp (pSub f g) = pSub (dOp f) (dOp g) := by
  funext k; simp only [dOp, pSub]; ring

lemma dOp_unit : dOp unitSeries = zeroSeries := by
  funext k; simp [dOp, unitSeries, zeroSeries]

lemma fermat_key (n : Nat) (hn : 1 ≤ n) : ∀ k : Nat,
    A n (dOp (oneMinusXPow n k)) = pScale (-((k * n : Nat) : Int)) (xPowMul (n - 1) (oneMinusXPow n k))
  | 0 => by
    funext j
    simp [oneMinusXPow, dOp_unit, A, pSub, pScale, xPowMul, zeroSeries]
  | k + 1 => by
    have ih := fermat_key n hn k
    have hg : oneMinusXPow n (k + 1) = A n (oneMinusXPow n k) := rfl
    rw [hg]
    unfold A
    rw [dOp_sub, leibniz n _ hn]
    have e1 : pSub (dOp (oneMinusXPow n k)) (pAdd (pScale (n : Int) (xPowMul (n - 1) (oneMinusXPow n k)))
        (xPowMul n (dOp (oneMinusXPow n k)))) =
        pSub (A n (dOp (oneMinusXPow n k))) (pScale (n : Int) (xPowMul (n - 1) (oneMinusXPow n k))) := by
      funext j; simp only [A, pSub, pAdd]; ring
    rw [e1]
    change A n (pSub _ _) = _
    rw [A_sub, ih, A_scale, A_scale, A_xPow]
    funext j
    simp only [pSub, pScale, A]
    push_cast; ring

end OMA.P_mo_245014

open OMA.S_mo_245014 OMA.P_mo_245014 in
/-- Coefficientwise verification of the Weyl/sl2/Casimir identities, and an induction for the Fermat flat sections using Leibniz for x^n and multiplication by (1 - x^n). -/
theorem OMA.solution : type_of% @OMA.S_mo_245014.main := by
  refine ⟨⟨?_, fun n f hn => leibniz n f hn⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro f; funext k
    rcases k with _ | k <;> simp [commOp, dOp, xMul, pSub] <;> push_cast <;> ring
  · intro lam f; funext k
    rcases k with _ | k <;> simp [commOp, hOp, eOp, dOp, xMul, pSub, pScale] <;> push_cast <;> ring
  · intro lam f; funext k
    rcases k with _ | _ | k <;> simp [commOp, hOp, fOp, dOp, xMul, pSub, pScale] <;> push_cast <;> ring
  · intro lam f; funext k
    rcases k with _ | _ | k <;> simp [commOp, hOp, eOp, fOp, dOp, xMul, pSub, pScale] <;> push_cast <;> ring
  · intro lam f; funext k
    rcases k with _ | _ | k <;>
      simp [casimirOp, hOp, eOp, fOp, dOp, xMul, pSub, pScale, pAdd] <;> push_cast <;> ring
  · intro lam f hf
    refine ⟨?_, ?_, ?_⟩
    · intro k hk; simp [eOp, dOp, hf (k + 1) (by omega)]
    · intro k hk
      rcases k with _ | k
      · omega
      · simp [hOp, pSub, pScale, xMul, dOp, hf (k + 1) hk]
    · intro k hk
      rcases k with _ | _ | k
      · omega
      · have : lam = 0 := by omega
        subst this; simp [fOp, pSub, pScale, xMul]
      · simp only [fOp, pSub, pScale, xMul, dOp]
        rcases Nat.lt_or_ge lam (k + 1) with h | h
        · rw [hf (k + 1) h]; ring
        · have : lam = k + 1 := by omega
          subst this; push_cast; ring
  · intro n x y z hn hx hy hz
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases m with _ | m
    · simp [intPow] at hx
    · simp only [intPow_eq, Nat.add_sub_cancel] at *
      have hz' := neg_eq_zero.mp hz
      have hne : ((m + 1 + 1 : Nat) : Int) ≠ 0 := by positivity
      refine ⟨pow_eq_zero_iff (n := m + 1) (by omega) |>.mp ((mul_eq_zero.mp hx).resolve_left hne),
        pow_eq_zero_iff (n := m + 1) (by omega) |>.mp ((mul_eq_zero.mp hy).resolve_left hne),
        pow_eq_zero_iff (n := m + 1) (by omega) |>.mp ((mul_eq_zero.mp hz').resolve_left hne)⟩
  · intro n x y z hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [intPow_eq, Nat.add_sub_cancel]
    ring
  · intro n x y z
    refine ⟨by ring, by ring, by ring⟩
  · intro n k hn
    funext j
    have := congrFun (fermat_key n hn k) j
    simp only [fermatOp, pAdd, pSub, pScale, zeroSeries]
    simp only [A, pSub, pScale] at this
    rw [this]; ring
