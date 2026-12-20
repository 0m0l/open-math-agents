import OMAStatements.S_mo_434068
import Mathlib

-- Problem: mo-434068
-- Upstream: https://mathoverflow.net/questions/434068
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_434068
open OMA.S_mo_434068

lemma shift (p r : Nat) (a : 1 ≤ r) (b : r < p) (w : Fin p → Int) (i : Fin p) :
    (hAct p (r-1 : Int) (d1Map p r w) i - d1Map p r (hAct p (p-1-r : Int) w) i) % (p : Int) = 0 ∧
    fAct p (d1Map p r w) i = d1Map p r (fAct p w) i ∧
    (eAct p (r-1 : Int) (d1Map p r w) i - d1Map p r (eAct p (p-1-r : Int) w) i) % (p : Int) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hAct, d1Map]
    split
    · rw [Nat.cast_sub (by omega), ← Int.dvd_iff_emod_eq_zero]
      exact ⟨-w ⟨i.val-r, by omega⟩, by ring⟩
    · simp
  · simp only [fAct, d1Map]
    split_ifs <;> first | rfl | omega | congr 1; apply Fin.ext; dsimp; omega
  · simp only [eAct, d1Map]
    by_cases h : r ≤ i.val
    · rw [dif_pos h, dif_pos (show i.val-r+1 < p by omega)]
      rw [← Int.dvd_iff_emod_eq_zero]
      by_cases t : i.val+1 < p
      · rw [dif_pos t, dif_pos (show r ≤ i.val+1 by omega)]
        simp only [show i.val+1-r = i.val-r+1 by omega]
        refine ⟨-((i.val-r+1 : Nat) : Int) * w ⟨i.val-r+1, by omega⟩, ?_⟩
        push_cast [Nat.cast_sub h]
        ring
      · rw [dif_neg t, show (p : Int)-1-r-↑(i.val-r) = 0 by omega]
        simp
    · rw [dif_neg h, dif_pos (show i.val+1 < p by omega)]
      split
      · rw [show (r : Int)-1-i.val = 0 by omega]
        simp
      · simp

lemma imageShift (p r : Nat) (v : Fin p → Int) :
    (∀ i : Fin p, i.val < r → v i = 0) ↔ ∃ w, d1Map p r w = v := by
  constructor
  · intro h
    refine ⟨fun i => if t : i.val+r < p then v ⟨i.val+r,t⟩ else 0, ?_⟩
    funext i
    unfold d1Map
    split
    · simp [Nat.sub_add_cancel (show r ≤ i.val by omega)]
    · exact (h i (by omega)).symm
  · rintro ⟨w,rfl⟩ i hi
    simp [d1Map, Nat.not_le.mpr hi]

lemma kernelShift (p r : Nat) (v : Fin p → Int) :
    (∀ i, d1Map p r v i = 0) ↔ ∃ w, d1Map p (p-r) w = v := by
  rw [← imageShift]
  constructor
  · intro h i hi
    simpa [d1Map] using h ⟨i.val+r, by omega⟩
  · intro h i
    unfold d1Map
    split
    · apply h
      dsimp
      omega
    · rfl

lemma sum_eq (g : Nat → Int) (n : Nat) :
    intSum g n = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, ih, Finset.sum_range_succ]

lemma sumFin (n : Nat) (g : Fin n → Int) :
    intSum (fun j => if hj : j < n then g ⟨j,hj⟩ else 0) n = ∑ j, g j := by
  rw [sum_eq, ← Fin.sum_univ_eq_sum_range]
  simp

lemma chain (n : Nat) (k j : Fin n) (m : Nat) (hm : k.val+m ≤ n) :
    intSum (fun s =>
        if hs : k.val + s < n then
          altOne s * openChainVerma n ⟨k.val + s, hs⟩ j
        else 0) m = simpleClass n k j -
        altOne m * (if j.val = k.val+m then 1 else 0) := by
  induction m with
  | zero => simp [intSum, simpleClass, altOne, Fin.ext_iff]
  | succ m ih =>
    have ha : altOne (m+1) = -altOne m := by
      unfold altOne
      split_ifs <;> omega
    rw [intSum, ih (by omega), dif_pos (by omega), ha]
    simp only [openChainVerma, ← Nat.add_assoc]
    ring

lemma bracket (p : Nat) (l : Int) (v : Fin p → Int) (i : Fin p) :
    ((eAct p l (fAct p v) i - fAct p (eAct p l v) i) - hAct p l v i) % (p : Int) = 0 := by
  have fe : fAct p (eAct p l v) i = (i.val : Int) * (l - i.val + 1) * v i := by
    unfold fAct
    split
    next h =>
      simp only [eAct, Nat.sub_add_cancel h, dif_pos i.isLt, Fin.eta, Nat.cast_sub h,
        Nat.cast_one]
      ring
    next h => simp [show i.val = 0 by omega]
  rw [fe, ← Int.dvd_iff_emod_eq_zero]
  unfold eAct hAct
  split
  · refine ⟨0, ?_⟩
    simp [fAct]
    ring
  · refine ⟨-(l - i.val) * v i, ?_⟩
    rw [show (p : Int) = i.val+1 by omega]
    ring

end OMA.Aux_mo_434068

open OMA.S_mo_434068 OMA.Aux_mo_434068

theorem OMA.solution : type_of% @OMA.S_mo_434068.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p l v i
    refine ⟨bracket p l v i, ?_, ?_⟩
    · simp only [hAct, eAct]
      split <;> push_cast <;> ring_nf <;> simp
    · simp only [hAct, fAct]
      split
      next h =>
        push_cast [Nat.cast_sub h]
        ring_nf
        simp
      next => simp
  · intro p r a b
    dsimp only
    refine ⟨shift p r a b, ?_, ?_, ?_, ?_, kernelShift p r, ?_⟩
    · have h := shift p (p-r) (by omega) (by omega)
      rw [show ((p-r : Nat) : Int)-1 = (p : Int)-1-r by omega,
          show (p : Int)-1-↑(p-r) = (r : Int)-1 by omega] at h
      exact h
    · intro v i
      refine ⟨rfl, ?_, ?_⟩
      · simp only [projMap, fAct]
      · simp only [projMap, eAct]
        rw [dif_pos (show i.val+1 < p by omega)]
        split
        · rfl
        · rw [show (r : Int)-1-i.val = 0 by omega]
          simp
    · intro u
      refine ⟨fun i => if h : i.val < r then u ⟨i.val,h⟩ else 0, ?_⟩
      funext i
      simp [projMap]
    · intro v
      rw [← imageShift]
      exact ⟨fun h i t => h ⟨i.val,t⟩, fun h i => h ⟨i.val,by omega⟩ i.isLt⟩
    · intro v
      have h := kernelShift p (p-r) v
      rw [show p-(p-r) = r by omega] at h
      exact h
  · rintro n m Z k h ⟨c,hc⟩
    have bad : (2 : Int) ∣ ∑ j : Fin n, simpleClass n k j := by
      simp_rw [← hc, sum_eq]
      rw [Finset.sum_comm]
      apply Finset.dvd_sum
      intro i hi
      rw [← Finset.mul_sum]
      apply dvd_mul_of_dvd_right
      rw [← sumFin, Int.dvd_iff_emod_eq_zero]
      exact h i (Finset.mem_range.mp hi)
    simp [simpleClass] at bad
  · intro n k j
    rw [chain n k j _ (by omega), if_neg (show j.val ≠ k.val+(n-k.val) by omega)]
    simp
