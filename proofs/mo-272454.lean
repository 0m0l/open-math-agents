import OMAStatements.S_mo_272454
import Mathlib

open OMA.S_mo_272454

namespace OMA.P_mo_272454

def shiftGrid (n : ℕ) (a b : ℤ) (h : Grid) : Grid :=
  fun x y => if x ≤ y ∧ y ≤ n then h x y - b * (x : ℤ) + (a+b) * (y : ℤ) else 0

lemma shift_hive {n : ℕ} {α β γ : Weight n} {h : Grid}
    (H : IsHive α β γ h) (a b : ℤ) :
    IsHive (addWeight α a) (addWeight β b) (addWeight γ (a+b)) (shiftGrid n a b h) := by
  constructor
  · simp [shiftGrid, H.origin]
  · intro x y hxy
    simp [shiftGrid, hxy]
  · intro x y hx hy
    simp only [shiftGrid, if_pos (show x+1 ≤ y ∧ y ≤ n by omega),
      if_pos (show x ≤ y+1 ∧ y+1 ≤ n by omega),
      if_pos (show x ≤ y ∧ y ≤ n by omega),
      if_pos (show x+1 ≤ y+1 ∧ y+1 ≤ n by omega)]
    push_cast
    linarith only [H.first x y hx hy]
  · intro x y hx hy
    simp only [shiftGrid, if_pos (show x ≤ y ∧ y ≤ n by omega),
      if_pos (show x+2 ≤ y+1 ∧ y+1 ≤ n by omega),
      if_pos (show x+1 ≤ y ∧ y ≤ n by omega),
      if_pos (show x+1 ≤ y+1 ∧ y+1 ≤ n by omega)]
    push_cast
    linarith only [H.second x y hx hy]
  · intro x y hx hy
    simp only [shiftGrid, if_pos (show x ≤ y ∧ y ≤ n by omega),
      if_pos (show x+1 ≤ y+2 ∧ y+2 ≤ n by omega),
      if_pos (show x ≤ y+1 ∧ y+1 ≤ n by omega),
      if_pos (show x+1 ≤ y+1 ∧ y+1 ≤ n by omega)]
    push_cast
    linarith only [H.third x y hx hy]
  · intro i
    have hi := i.isLt
    simp only [shiftGrid, addWeight, if_pos (show i.val+1 ≤ i.val+1 ∧ i.val+1 ≤ n by omega),
      if_pos (show i.val ≤ i.val ∧ i.val ≤ n by omega)]
    push_cast
    linarith only [H.edgeA i]
  · intro i
    have hi := i.isLt
    simp only [shiftGrid, addWeight, if_pos (show n-(i.val+1) ≤ n ∧ n ≤ n by omega),
      if_pos (show n-i.val ≤ n ∧ n ≤ n by omega)]
    rw [show ((n-(i.val+1) : ℕ) : ℤ) = ((n-i.val : ℕ) : ℤ) - 1 by omega]
    linarith only [H.edgeB i]
  · intro i
    have hi := i.isLt
    simp only [shiftGrid, addWeight, if_pos (show 0 ≤ i.val+1 ∧ i.val+1 ≤ n by omega),
      if_pos (show 0 ≤ i.val ∧ i.val ≤ n by omega)]
    push_cast
    linarith only [H.edgeC i]

def hiveEquiv {n : ℕ} (α β γ : Weight n) (a b : ℤ) :
    Hive α β γ ≃ Hive (addWeight α a) (addWeight β b) (addWeight γ (a+b)) where
  toFun h := ⟨shiftGrid n a b h.val, shift_hive h.property a b⟩
  invFun h := ⟨shiftGrid n (-a) (-b) h.val, by
    have H := shift_hive h.property (-a) (-b)
    have ha : addWeight (addWeight α a) (-a) = α := by
      funext i
      simp [addWeight]
    have hb : addWeight (addWeight β b) (-b) = β := by
      funext i
      simp [addWeight]
    have hc : addWeight (addWeight γ (a+b)) (-a + -b) = γ := by
      funext i
      dsimp [addWeight]
      ring
    rw [ha,hb,hc] at H
    exact H⟩
  left_inv h := by
    apply Subtype.ext
    funext x y
    by_cases hc : x ≤ y ∧ y ≤ n
    · simp only [shiftGrid, if_pos hc]
      ring
    · simp only [shiftGrid, if_neg hc]
      exact (h.property.outside x y hc).symm
  right_inv h := by
    apply Subtype.ext
    funext x y
    by_cases hc : x ≤ y ∧ y ≤ n
    · simp only [shiftGrid, if_pos hc]
      ring
    · simp only [shiftGrid, if_neg hc]
      exact (h.property.outside x y hc).symm

lemma nonempty_shift {n : ℕ} (α β γ : Weight n) (a b : ℤ) :
    Nonempty (Hive α β γ) ↔ Nonempty (Hive (addWeight α a) (addWeight β b) (addWeight γ (a+b))) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨hiveEquiv α β γ a b h⟩
  · rintro ⟨h⟩
    exact ⟨(hiveEquiv α β γ a b).symm h⟩

lemma dom_shift {n : ℕ} {w : Weight n} (H : dominant w) (a : ℤ) : dominant (addWeight w a) := by
  intro i j hij
  exact add_le_add_left (H i j hij) a

lemma scale_shift {n : ℕ} (w : Weight n) (a : ℤ) (k : ℕ) :
    scaleWeight (addWeight w a) k = addWeight (scaleWeight w k) ((k : ℤ)*a) := by
  funext i
  dsimp [scaleWeight, addWeight]
  ring

end OMA.P_mo_272454

open OMA.P_mo_272454

theorem OMA.solution : type_of% @OMA.S_mo_272454.main := by
  constructor
  · intro n α β γ a b
    exact ⟨hiveEquiv α β γ a b⟩
  · intro n k hk H α β γ hα hβ hγ
    obtain ⟨A,hA⟩ := Finite.bddBelow_range α
    obtain ⟨B,hB⟩ := Finite.bddBelow_range β
    obtain ⟨C,hC⟩ := Finite.bddBelow_range γ
    let a := max 0 (-A) + max 0 (-C)
    let b := max 0 (-B)
    have ha (i : Fin n) : 0 ≤ addWeight α a i := by
      have hi := hA (Set.mem_range_self i)
      dsimp [a, addWeight]
      omega
    have hb (i : Fin n) : 0 ≤ addWeight β b i := by
      have hi := hB (Set.mem_range_self i)
      dsimp [b, addWeight]
      omega
    have hc (i : Fin n) : 0 ≤ addWeight γ (a+b) i := by
      have hi := hC (Set.mem_range_self i)
      dsimp [a, b, addWeight]
      omega
    have HS := H _ _ _ (dom_shift hα a) (dom_shift hβ b) (dom_shift hγ (a+b)) ha hb hc
    unfold Saturates at HS ⊢
    rw [scale_shift, scale_shift, scale_shift] at HS
    rw [show (k : ℤ) * (a+b) = (k : ℤ)*a + (k : ℤ)*b by ring] at HS
    exact (nonempty_shift α β γ a b).trans (HS.trans
      (nonempty_shift (scaleWeight α k) (scaleWeight β k) (scaleWeight γ k) ((k : ℤ)*a) ((k : ℤ)*b)).symm)
