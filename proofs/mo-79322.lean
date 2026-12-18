import OMAStatements.S_mo_79322
import Mathlib

/-!
Every element of the list divides n. Conversely a divisor d ≤ sqrt n is a small divisor, and a
divisor d > sqrt n has cofactor n / d ≤ sqrt n (otherwise n = d * (n / d) ≥ (sqrt n + 1)^2 > n),
so d = n / (n / d) is in the image. The max'/min' statements then follow from membership.
-/

theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  have key : ∀ d, d ∈ OMA.S_mo_79322.pairedDivisors n ↔ d ∣ n := by
    intro d
    simp only [OMA.S_mo_79322.pairedDivisors, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (⟨_, h⟩ | ⟨a, ⟨_, ha⟩, rfl⟩)
      · exact h
      · exact Nat.div_dvd_of_dvd ha
    · intro hd
      have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
      rcases le_or_gt d n.sqrt with h | h
      · exact Or.inl ⟨⟨dpos, h⟩, hd⟩
      · refine Or.inr ⟨n / d, ⟨⟨Nat.div_pos (Nat.le_of_dvd hn hd) dpos, ?_⟩,
          Nat.div_dvd_of_dvd hd⟩, Nat.div_div_self hd hn.ne'⟩
        by_contra hc
        have h2 : n.sqrt + 1 ≤ n / d := not_le.1 hc
        have h1 : n.sqrt + 1 ≤ d := h
        nlinarith [Nat.mul_le_mul h1 h2, Nat.lt_succ_sqrt n, Nat.mul_div_cancel' hd]
  refine ⟨key, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · have hm := Finset.max'_mem _ h
    rw [Finset.mem_filter] at hm
    exact ⟨(key _).1 hm.1, hm.2⟩
  · rintro d ⟨hd, hdm⟩
    exact Finset.le_max' _ d (Finset.mem_filter.2 ⟨(key d).2 hd, hdm⟩)
  · have hm := Finset.min'_mem _ h
    rw [Finset.mem_filter] at hm
    exact ⟨(key _).1 hm.1, hm.2⟩
  · rintro d ⟨hd, hdm⟩
    exact Finset.min'_le _ d (Finset.mem_filter.2 ⟨(key d).2 hd, hdm⟩)
