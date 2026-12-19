import OMAStatements.S_mo_499443
import Mathlib

open OMA.S_mo_499443

theorem OMA.cls_le {R : Type} [CommRing R] {r : R} {k : ℕ} (h : r ^ k = 0) :
    nilpotencyClass r ≤ k := Nat.sInf_le h

theorem OMA.neg_aux {R : Type} [CommRing R] (s : R) (hs : IsNilpotent s) :
    IsNilpotent (-s) ∧ nilpotencyClass (-s) ≤ nilpotencyClass s := by
  have h : (-s) ^ nilpotencyClass s = 0 := by
    rw [neg_pow, pow_nilpotencyClass hs, mul_zero]
  exact ⟨⟨_, h⟩, OMA.cls_le h⟩

theorem OMA.deg_neg {R : Type} [CommRing R] (r : R) : deg (-r) = deg r := by
  unfold deg
  by_cases hr : IsNilpotent r
  · have h1 := OMA.neg_aux r hr
    have h2 := OMA.neg_aux (-r) h1.1
    rw [neg_neg] at h2
    rw [if_pos hr, if_pos h1.1]
    exact_mod_cast le_antisymm h1.2 h2.2
  · have hn : ¬ IsNilpotent (-r) := fun h => hr (by simpa using (OMA.neg_aux (-r) h).1)
    rw [if_neg hr, if_neg hn]

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold de deg
    constructor
    · intro h
      by_cases hn : IsNilpotent (x - y)
      · rw [if_pos hn] at h
        have hc : nilpotencyClass (x - y) ≤ 1 := by
          have : ((nilpotencyClass (x - y) - 1 : ℕ) : ℕ∞) = 0 := by
            rw [ENat.coe_sub, ENat.coe_one]; exact h
          have : nilpotencyClass (x - y) - 1 = 0 := by exact_mod_cast this
          omega
        have := pow_eq_zero_of_le hc (pow_nilpotencyClass hn)
        rw [pow_one] at this
        exact sub_eq_zero.mp this
      · rw [if_neg hn] at h
        simp at h
    · intro h
      subst h
      have hn : IsNilpotent (x - x) := by simp
      rw [if_pos hn]
      have hc : nilpotencyClass (x - x) ≤ 1 := OMA.cls_le (by simp)
      rw [← ENat.coe_one, ← ENat.coe_sub]
      have : nilpotencyClass (x - x) - 1 = 0 := by omega
      rw [this]; rfl
  · intro x y
    unfold de
    rw [← neg_sub y x, OMA.deg_neg]
  · intro x y z
    unfold de deg
    by_cases ha : IsNilpotent (x - y)
    · by_cases hb : IsNilpotent (y - z)
      · have hk : (x - z) ^ ((nilpotencyClass (x - y) - 1) + (nilpotencyClass (y - z) - 1) + 1) = 0 := by
          have e : x - z = (x - y) + (y - z) := by ring
          rw [e]
          exact Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (Commute.all _ _)
            (pow_nilpotencyClass ha) (pow_nilpotencyClass hb) (by omega)
        have hc : IsNilpotent (x - z) := ⟨_, hk⟩
        have hle := OMA.cls_le hk
        rw [if_pos ha, if_pos hb, if_pos hc]
        rw [← ENat.coe_one, ← ENat.coe_sub, ← ENat.coe_sub, ← ENat.coe_sub, ← ENat.coe_add,
          ENat.coe_le_coe]
        omega
      · rw [if_neg hb]
        simp
    · rw [if_neg ha]
      simp
