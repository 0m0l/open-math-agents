import OMAReductions.R_mo_365570_R1
import Mathlib

/-!
# mo-365570, R1.H2: removing a rim hook

Write `L x = λ_x` and `v = β_i - r`.  The rim-hook conditions say `v < β_k` for `i < k ≤ j` and
`β_k < v` for `k > j`.  Hence `v ≥ l - 1 - j` (so row `j` gets the nonnegative value
`v - (l - 1 - j)`), rows `i+1 … j` are nonempty (a zero row there would force `v` into a gap of
width one between consecutive beta numbers), and `λ_{j+1} < λ_j`.  With these facts the new
beta numbers are the shifted ones and every comparison `λ'_b ≤ λ'_a` (`a ≤ b`) reduces to the
monotonicity of `λ` plus linear arithmetic.
-/

namespace D28mo365570R1H2

open OMA.S_mo_365570

theorem h2 {l : Nat} (lam : Fin l → Nat) (r : Nat) (i j : Fin l)
    (hP : IsPartition lam) (hR : isRimHook lam r i j) :
    IsPartition (removeRimHook lam r i j) ∧
    (∀ k : Fin l, betaSeq (removeRimHook lam r i j) k =
      if h : i ≤ k ∧ k < j then betaSeq lam ⟨k.val + 1, Nat.lt_of_le_of_lt h.2 j.isLt⟩
      else if k = j then betaSeq lam i - r else betaSeq lam k) := by
  obtain ⟨hij, hr1, hmid, hout⟩ := hR
  let L : Nat → Nat := fun x => if h : x < l then lam ⟨x, h⟩ else 0
  have hL : ∀ (x : Nat) (h : x < l), lam ⟨x, h⟩ = L x := fun x h => by
    show lam ⟨x, h⟩ = (if h : x < l then lam ⟨x, h⟩ else 0)
    rw [dif_pos h]
  have hLf : ∀ k : Fin l, lam k = L k.val := fun k => hL k.val k.isLt
  have mono : ∀ x y : Nat, x ≤ y → y < l → L y ≤ L x := by
    intro x y hxy hy
    rw [← hL x (Nat.lt_of_le_of_lt hxy hy), ← hL y hy]
    exact hP ⟨x, Nat.lt_of_le_of_lt hxy hy⟩ ⟨y, hy⟩ hxy
  have hbeta : ∀ (f : Fin l → Nat) (k : Fin l), betaSeq f k = f k + (l - 1 - k.val) :=
    fun _ _ => rfl
  have hI : i.val ≤ j.val := hij
  have hjl := j.isLt
  rw [hbeta, hLf] at hr1
  have G : i.val < j.val → L i.val + (l - 1 - i.val) - r < L j.val + (l - 1 - j.val) := by
    intro h
    have g := hmid j h (Nat.le_refl _)
    rw [hbeta, hbeta, hLf, hLf] at g
    exact g
  have Hj : j.val + 1 < l → L (j.val + 1) + (l - 1 - (j.val + 1)) <
      L i.val + (l - 1 - i.val) - r := by
    intro h
    have g := hout ⟨j.val + 1, h⟩ (show j.val < j.val + 1 from Nat.lt_succ_self _)
    rw [hbeta, hbeta, hLf, hLf] at g
    exact g
  have hrr : ∀ k : Fin l, removeRimHook lam r i j k =
      if i.val ≤ k.val ∧ k.val < j.val then L (k.val + 1) - 1
      else if k.val = j.val then L i.val + (l - 1 - i.val) - r - (l - 1 - j.val)
      else L k.val := by
    intro k
    unfold removeRimHook
    by_cases hk : i ≤ k ∧ k < j
    · have hk' : i.val ≤ k.val ∧ k.val < j.val := ⟨hk.1, hk.2⟩
      rw [dif_pos hk, if_pos hk', hL]
    · have hk' : ¬ (i.val ≤ k.val ∧ k.val < j.val) := fun h => hk ⟨h.1, h.2⟩
      rw [dif_neg hk, if_neg hk']
      by_cases hkj : k = j
      · have hkj' : k.val = j.val := congrArg Fin.val hkj
        rw [if_pos hkj, if_pos hkj', hbeta, hLf]
        rfl
      · have hkj' : ¬ k.val = j.val := fun h => hkj (Fin.ext h)
        rw [if_neg hkj, if_neg hkj', hLf]
  refine ⟨fun a b hab => ?_, fun k => ?_⟩
  · have hab' : a.val ≤ b.val := hab
    have hal := a.isLt
    have hbl := b.isLt
    show removeRimHook lam r i j b ≤ removeRimHook lam r i j a
    rw [hrr, hrr]
    have m1 := mono (a.val + 1) (b.val + 1)
    have m2 := mono a.val (b.val + 1)
    have m3 := mono (a.val + 1) j.val
    have m4 := mono a.val j.val
    have m5 := mono (j.val + 1) b.val
    have m6 := mono a.val b.val
    have m8 := mono a.val i.val
    have m9 := mono (j.val + 1) j.val
    repeat' split
    all_goals omega
  · rw [hbeta, hrr]
    by_cases hk : i ≤ k ∧ k < j
    · have hk' : i.val ≤ k.val ∧ k.val < j.val := ⟨hk.1, hk.2⟩
      rw [dif_pos hk, if_pos hk', hbeta]
      simp only
      rw [← hL (k.val + 1) (Nat.lt_of_le_of_lt hk.2 j.isLt)]
      have hpos : 1 ≤ lam ⟨k.val + 1, Nat.lt_of_le_of_lt hk.2 j.isLt⟩ := by
        rw [hL]
        refine Classical.byContradiction fun hne => ?_
        have hm := mono (k.val + 1) j.val (by omega) hjl
        have g := G (by omega)
        by_cases h1 : j.val + 1 < l
        · have hh := Hj h1
          omega
        · omega
      omega
    · have hk' : ¬ (i.val ≤ k.val ∧ k.val < j.val) := fun h => hk ⟨h.1, h.2⟩
      rw [dif_neg hk, if_neg hk']
      by_cases hkj : k = j
      · have hkj' : k.val = j.val := congrArg Fin.val hkj
        rw [if_pos hkj, if_pos hkj', hbeta, hLf]
        by_cases h1 : j.val + 1 < l
        · have hh := Hj h1
          omega
        · omega
      · have hkj' : ¬ k.val = j.val := fun h => hkj (Fin.ext h)
        rw [if_neg hkj, if_neg hkj', hbeta, hLf]

end D28mo365570R1H2

theorem OMA.solution : OMA.R_mo_365570_R1.H2 := by
  intro l lam r i j hP hR
  exact D28mo365570R1H2.h2 lam r i j hP hR
