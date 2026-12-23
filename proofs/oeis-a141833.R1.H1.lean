import OMAReductions.R_oeis_a141833_R1
-- Step oeis-a141833.R1.H1: hypothesis H1 of reduction oeis-a141833.R1
-- Credit: @ehsanmok
-- For 2 <= n <= 200 the kernel runs the Euclidean algorithm on every k < n: some coprime k has all
-- partial quotients at most 5, and every coprime k has a partial quotient at least 2.

namespace OMA.A

open OMA.S_oeis_a141833

def a (n k : ℕ) : Bool := Nat.ble 1 k && Nat.gcd k n == 1

def l (n : ℕ) : Bool :=
  (List.range n).all fun k => !(a n k) || Nat.ble 2 ((quots n k).foldr max 0)

def u (n : ℕ) : Bool :=
  (List.range n).any fun k => a n k && Nat.ble ((quots n k).foldr max 0) 5

theorem c : (List.range 199).all (fun i => l (i + 2) && u (i + 2)) = true := by
  decide +kernel

end OMA.A

open OMA.S_oeis_a141833 OMA.A

theorem OMA.solution : OMA.R_oeis_a141833_R1.H1 := by
  intro n h2 h200
  have h := List.all_eq_true.mp c (n - 2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h2, Bool.and_eq_true] at h
  obtain ⟨hlow, hup⟩ := h
  obtain ⟨k, hk, hkc⟩ := List.any_eq_true.mp hup
  simp only [a, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hkc
  obtain ⟨⟨hk1, hcop⟩, hk5⟩ := hkc
  have hmem : (quots n k).foldr max 0 ∈
      {v | ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 = v} :=
    ⟨k, hk1, List.mem_range.mp hk, hcop, rfl⟩
  constructor
  · apply le_csInf ⟨_, hmem⟩
    rintro v ⟨j, hj1, hjn, hjc, rfl⟩
    have := List.all_eq_true.mp hlow j (List.mem_range.mpr hjn)
    simp only [a, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Nat.ble_eq,
      beq_eq_false_iff_ne] at this
    rcases this with (h | h) | h
    · have h' := Nat.ble_eq.mpr hj1
      rw [h] at h'
      exact absurd h' (by decide)
    · exact absurd hjc h
    · exact h
  · exact (Nat.sInf_le hmem).trans hk5

