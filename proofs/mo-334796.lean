import OMAStatements.S_mo_334796
import Mathlib

namespace OMA.S_mo_334796

lemma kup {n : ℕ} (c : ZMod n → ℕ) (hc : ∀ x, 0 < c x ∧ c x ≤ c (x+1)+1) (x : ZMod n) :
    ∀ b : ℕ, c x ≤ c (x + b) + b := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    have := (hc (x + b)).2
    have e : x + ((b + 1 : ℕ) : ZMod n) = x + b + 1 := by push_cast; ring
    rw [e]
    omega

end OMA.S_mo_334796

open OMA.S_mo_334796 in
theorem OMA.solution : type_of% @OMA.S_mo_334796.main := by
  intro F _ n _ c hc i s k t hk ht
  unfold viaProj
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨j, a, b, l, hl, rfl⟩
    refine ⟨⟨l, ?_⟩, rfl⟩
    have h1 := kup c hc s b.val
    have hj : s + (b.val : ZMod n) = j := b.2.1
    rw [hj] at h1
    have h2 := a.2.2.2
    omega
  · rintro ⟨⟨l, hl⟩, rfl⟩
    have hlt : l.val < c s := lt_of_lt_of_le l.2.2.1 ht.2
    refine ⟨s, ⟨l.val, l.2.1, hlt, hl⟩, ⟨0, by simp, ht.1, by simpa using ht.2⟩, l, by simp, rfl⟩
