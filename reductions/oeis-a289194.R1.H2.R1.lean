import OMAReductions.R_oeis_a289194_R1

-- Reduction oeis-a289194.R1.H2.R1 of step oeis-a289194.R1.H2
-- Credit: @joce

namespace OMA.R_oeis_a289194_R1_H2_R1
open OMA.S_oeis_a289194

private theorem bit_succ_mul_two (x i : ℕ) : (x * 2).testBit (i + 1) = x.testBit i := by
  simpa using Nat.testBit_mul_two_pow x (i + 1) 1

private theorem noIsolatedOne_mul_two (x : ℕ) :
    NoIsolatedOne (x * 2) ↔ NoIsolatedOne x := by
  constructor
  · intro h i hi
    have hbit : (x * 2).testBit (i + 1) = true := (bit_succ_mul_two x i).trans hi
    rcases h _ hbit with hn | ⟨_, hp⟩
    · exact Or.inl (by simpa only [bit_succ_mul_two] using hn)
    · rw [Nat.add_sub_cancel] at hp
      cases i with
      | zero => simp at hp
      | succ j =>
        exact Or.inr ⟨by omega, by simpa only [bit_succ_mul_two, Nat.add_sub_cancel] using hp⟩
  · intro h i hi
    cases i with
    | zero => simp at hi
    | succ j =>
      rw [bit_succ_mul_two] at hi
      rcases h j hi with hn | ⟨hj, hp⟩
      · exact Or.inl (by simpa only [bit_succ_mul_two] using hn)
      · refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        cases j with
        | zero => omega
        | succ k =>
          simpa only [bit_succ_mul_two, Nat.add_sub_cancel] using hp

private theorem inj {a : ℕ → ℕ} (ha : IsSeq a) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · cases j with
    | zero => omega
    | succ k => exact ((ha.2 k).1.2.1 i (by omega) hij).elim
  · exact h
  · cases i with
    | zero => omega
    | succ k => exact ((ha.2 k).1.2.1 j (by omega) hij.symm).elim

private theorem eventually_incompatible_of_absent {a : ℕ → ℕ} (ha : IsSeq a) {m : ℕ}
    (hm : 0 < m) (habsent : ∀ n, a n ≠ m) :
    ∃ N, ∀ n ≥ N, ¬ NoIsolatedOne (a n * m) := by
  let S : Set ℕ := (fun n => a (n + 1)) ⁻¹' Set.Iic m
  have hi : Function.Injective (fun n => a (n + 1)) := by
    intro i j h
    have := inj ha h
    omega
  have hS : S.Finite := (Set.finite_Iic m).preimage hi.injOn
  obtain ⟨bound, hbound⟩ := hS.bddAbove
  refine ⟨bound + 1, fun n hn hprod => ?_⟩
  have hmin : a (n + 1) ≤ m := (ha.2 n).2 ⟨hm, fun k _ => habsent k, hprod⟩
  have hnS : n ∈ S := hmin
  have := hbound hnS
  omega

private theorem noIsolatedOne_mul_pow_two (x k : ℕ) :
    NoIsolatedOne (x * 2 ^ k) ↔ NoIsolatedOne x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Nat.mul_assoc, noIsolatedOne_mul_two, ih]

private theorem all_shifts_of_compatible_of_frequent_class {a : ℕ → ℕ} (ha : IsSeq a)
    {u m : ℕ} (hm : 0 < m) (hedge : NoIsolatedOne (u * m))
    (hfreq : (∀ N, ∃ n ≥ N, ∃ k, a n = u * 2 ^ k)) (j : ℕ) :
    ∃ n, a n = m * 2 ^ j := by
  by_contra! habsent
  have hpos : 0 < m * 2 ^ j := by positivity
  obtain ⟨N, hN⟩ := eventually_incompatible_of_absent ha hpos habsent
  obtain ⟨n, hn, k, hk⟩ := hfreq N
  apply hN n hn
  rw [hk, show (u * 2 ^ k) * (m * 2 ^ j) = ((u * m) * 2 ^ k) * 2 ^ j by ac_rfl]
  rwa [noIsolatedOne_mul_pow_two, noIsolatedOne_mul_pow_two]

private theorem frequent_of_all_shifts {a : ℕ → ℕ} {m : ℕ} (hm : 0 < m)
    (all : ∀ j, ∃ n, a n = m * 2 ^ j) : (∀ N, ∃ n ≥ N, ∃ k, a n = m * 2 ^ k) := by
  intro N
  let bound := (Finset.range N).sup a
  obtain ⟨n, hn⟩ := all bound
  refine ⟨n, ?_, bound, hn⟩
  by_contra! hN
  have hle : a n ≤ bound := Finset.le_sup (f := a) (Finset.mem_range.mpr hN)
  have hpow : bound < 2 ^ bound := Nat.lt_two_pow_self
  have hmul : 2 ^ bound ≤ m * 2 ^ bound := Nat.le_mul_of_pos_left _ hm
  omega

/-- Some class under multiplication by powers of two is visited arbitrarily late. -/
def H1 : Prop :=
  ∀ a, IsSeq a → ∃ u > 0, ∀ N, ∃ n ≥ N, ∃ k, a n = u * 2 ^ k

/-- The compatibility graph has a positive-length path between every pair of
positive integers. This is a statement about binary products alone. -/
def H2 : Prop :=
  ∀ u > 0, ∀ v > 0, Relation.TransGen (fun x y => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x * y)) u v

theorem main : H1 → H2 → OMA.R_oeis_a289194_R1.H2 := by
  intro hRecurringClass hConnected _ a ha m hm
  obtain ⟨u, hu, hfreq⟩ := hRecurringClass a ha
  have along : ∀ {v},
      Relation.TransGen (fun x y => 0 < x ∧ 0 < y ∧ NoIsolatedOne (x * y)) u v →
      ∀ j, ∃ n, a n = v * 2 ^ j := by
    intro v route
    induction route with
    | single edge =>
      exact all_shifts_of_compatible_of_frequent_class ha edge.2.1 edge.2.2 hfreq
    | tail _ edge ih =>
      exact all_shifts_of_compatible_of_frequent_class ha edge.2.1 edge.2.2
        (frequent_of_all_shifts edge.1 ih)
  simpa using along (hConnected u hu m hm) 0

end OMA.R_oeis_a289194_R1_H2_R1
