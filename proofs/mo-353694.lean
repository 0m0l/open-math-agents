import OMAStatements.S_mo_353694
import Mathlib

namespace OMA.MO353694

theorem left_unit {A ι : Type*} [NonUnitalRing A] (e : ι → A) (hid : ∀ i, e i * e i = e i)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (S : Finset ι) (i : ι) (hi : i ∈ S) :
    e i * (∑ j ∈ S, e j) = e i := by
  classical
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => horth i j (Ne.symm hj))
    (fun h => absurd hi h), hid]

theorem right_unit {A ι : Type*} [NonUnitalRing A] (e : ι → A) (hid : ∀ i, e i * e i = e i)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (S : Finset ι) (i : ι) (hi : i ∈ S) :
    (∑ j ∈ S, e j) * e i = e i := by
  classical
  rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => horth j i hj)
    (fun h => absurd hi h), hid]

end OMA.MO353694

open OMA.S_mo_353694 OMA.MO353694 in
theorem OMA.solution : type_of% @OMA.S_mo_353694.main := by
  intro A ι _ e hprim horth
  classical
  have hid : ∀ i, e i * e i = e i := fun i => (hprim i).1
  constructor
  · rintro ⟨⟨hL, _⟩, ⟨hR, _⟩⟩ a
    obtain ⟨s, f, hf, hfs⟩ := hL a
    obtain ⟨t, g, hg, hgt⟩ := hR a
    refine ⟨s ∪ t, ?_, ?_⟩
    · conv_lhs => rw [← hgt]
      conv_rhs => rw [← hgt]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨x, hx⟩ := hg i hi
      rw [hx, ← mul_assoc, right_unit e hid horth _ i (Finset.mem_union_right _ hi)]
    · conv_lhs => rw [← hfs]
      conv_rhs => rw [← hfs]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨x, hx⟩ := hf i hi
      rw [hx, mul_assoc, left_unit e hid horth _ i (Finset.mem_union_left _ hi)]
  · intro h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a
      obtain ⟨s, h1, h2⟩ := h a
      refine ⟨s, fun i => a * e i, fun i _ => ⟨a, rfl⟩, ?_⟩
      rw [← Finset.mul_sum, h2]
    · intro s f hf hsum i hi
      have key : (∑ j ∈ s, f j) * e i = f i := by
        rw [Finset.sum_mul, Finset.sum_eq_single i]
        · obtain ⟨x, hx⟩ := hf i hi
          rw [hx, mul_assoc, hid]
        · intro j hj hji
          obtain ⟨x, hx⟩ := hf j hj
          rw [hx, mul_assoc, horth j i hji, mul_zero]
        · intro h'; exact absurd hi h'
      rw [hsum, zero_mul] at key
      exact key.symm
    · intro a
      obtain ⟨s, h1, h2⟩ := h a
      refine ⟨s, fun i => e i * a, fun i _ => ⟨a, rfl⟩, ?_⟩
      rw [← Finset.sum_mul, h1]
    · intro s f hf hsum i hi
      have key : e i * (∑ j ∈ s, f j) = f i := by
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · obtain ⟨x, hx⟩ := hf i hi
          rw [hx, ← mul_assoc, hid]
        · intro j hj hji
          obtain ⟨x, hx⟩ := hf j hj
          rw [hx, ← mul_assoc, horth i j (Ne.symm hji), zero_mul]
        · intro h'; exact absurd hi h'
      rw [hsum, mul_zero] at key
      exact key.symm
