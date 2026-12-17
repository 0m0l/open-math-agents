import OMAStatements.S_mo_283176
import Mathlib

namespace OMA.Aux283176

open Matrix

def mk (n k : ℕ) (B : Fin k → Fin (n - k) → Bool) : Matrix (Fin n) (Fin n) Bool :=
  fun i j => if hi : i.val < k then
      (if hj : j.val < k then decide (i.val = j.val)
        else B ⟨i.val, hi⟩ ⟨j.val - k, by have := j.isLt; omega⟩)
    else false

def cast01 (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) ℚ :=
  A.map fun b => if b then (1 : ℚ) else 0

def P (n k : ℕ) : Matrix (Fin n) (Fin k) ℚ := fun i l => if i.val = l.val then 1 else 0

def R (n k : ℕ) : Matrix (Fin k) (Fin n) ℚ := fun l i => if i.val = l.val then 1 else 0

def Q (n k : ℕ) (hk : k ≤ n) (B : Fin k → Fin (n - k) → Bool) : Matrix (Fin k) (Fin n) ℚ :=
  fun l j => cast01 n (mk n k B) ⟨l.val, lt_of_lt_of_le l.isLt hk⟩ j

theorem m1 (n k : ℕ) (B : Fin k → Fin (n - k) → Bool) (i j : Fin n) (hi : ¬ i.val < k) :
    cast01 n (mk n k B) i j = 0 := by
  simp [cast01, mk, hi]

theorem m2 (n k : ℕ) (B : Fin k → Fin (n - k) → Bool) (i j : Fin n) (hi : i.val < k)
    (hj : j.val < k) : cast01 n (mk n k B) i j = if i.val = j.val then 1 else 0 := by
  simp [cast01, mk, hi, hj]

theorem upper (n k : ℕ) (hk : k ≤ n) (B : Fin k → Fin (n - k) → Bool) :
    cast01 n (mk n k B) = P n k * Q n k hk B := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < k
  · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin k)]
    · simp [P, Q]
    · intro l _ hl
      have hne : i.val ≠ l.val := fun h => hl (Fin.ext h.symm)
      simp [P, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [m1 n k B i j hi]
    symm
    apply Finset.sum_eq_zero
    intro l _
    have hne : i.val ≠ l.val := by
      have := l.isLt
      omega
    simp [P, hne]

theorem lower (n k : ℕ) (hk : k ≤ n) (B : Fin k → Fin (n - k) → Bool) :
    R n k * cast01 n (mk n k B) * P n k = 1 := by
  ext l l'
  rw [Matrix.mul_apply,
    Finset.sum_eq_single (⟨l'.val, lt_of_lt_of_le l'.isLt hk⟩ : Fin n)]
  · rw [Matrix.mul_apply,
      Finset.sum_eq_single (⟨l.val, lt_of_lt_of_le l.isLt hk⟩ : Fin n)]
    · rw [m2 n k B _ _ l.isLt l'.isLt]
      simp [R, P, Matrix.one_apply, Fin.ext_iff]
    · intro i _ hi
      have hne : i.val ≠ l.val := fun h => hi (Fin.ext h)
      simp [R, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    have hne : j.val ≠ l'.val := fun h => hj (Fin.ext h)
    simp [P, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem rank_eq (n k : ℕ) (hk : k ≤ n) (B : Fin k → Fin (n - k) → Bool) :
    (cast01 n (mk n k B)).rank = k := by
  apply le_antisymm
  · have h := Matrix.rank_mul_le_left (P n k) (Q n k hk B)
    rw [← upper n k hk B] at h
    exact h.trans ((Matrix.rank_le_card_width (P n k)).trans_eq (Fintype.card_fin k))
  · have h1 : (R n k * cast01 n (mk n k B) * P n k).rank = k := by
      rw [lower n k hk B, Matrix.rank_one, Fintype.card_fin]
    have h2 : (R n k * cast01 n (mk n k B) * P n k).rank ≤ (R n k * cast01 n (mk n k B)).rank :=
      Matrix.rank_mul_le_left _ _
    have h3 : (R n k * cast01 n (mk n k B)).rank ≤ (cast01 n (mk n k B)).rank :=
      Matrix.rank_mul_le_right _ _
    omega

theorem inj (n k : ℕ) (hk : k ≤ n) (B B' : Fin k → Fin (n - k) → Bool)
    (h : mk n k B = mk n k B') : B = B' := by
  funext a c
  have hc : k + c.val < n := by
    have := c.isLt
    omega
  have h1 := congrFun (congrFun h ⟨a.val, lt_of_lt_of_le a.isLt hk⟩) ⟨k + c.val, hc⟩
  simpa [mk] using h1

end OMA.Aux283176

open OMA.Aux283176 in
theorem OMA.solution : type_of% @OMA.S_mo_283176.main := by
  intro n k hk
  have hcard : Nat.card (Fin k → Fin (n - k) → Bool) = 2 ^ (k * (n - k)) := by
    first
      | rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
      | simp [Nat.card_eq_fintype_card, ← pow_mul, mul_comm]
  rw [← hcard]
  exact Nat.card_le_card_of_injective
    (fun B => (⟨mk n k B, rank_eq n k hk B⟩ :
      {A : Matrix (Fin n) (Fin n) Bool // (A.map fun b => if b then (1 : ℚ) else 0).rank = k}))
    (fun B B' h => inj n k hk B B' (congrArg Subtype.val h))
