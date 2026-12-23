import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2

/-!
# Integer multiple covers for Erdős 542

Visit the demands in decreasing order. Top up a deficit at the *largest*
multiple not exceeding n, so the same weight can pay for several smaller
demands later. This needs no linear programming or external witness data.
We treat the packed output purely as a hint: recheck every inequality and
the total independently on the decoded function. Even a carry from a slot
would not affect soundness.

Credit: @jmillertasirio
-/

namespace MultipleCover
open Finset

private def val (z i : ℕ) := (z >>> (32*i)) % 4294967296

-- We sum along the multiples, not by filtering the entire interval.
private def row (z a : ℕ) : ℕ → ℕ := Nat.rec 0 (fun i s => s + val z (a*(i+1)))

private def put (n a z : ℕ) :=
  if Nat.ble (a*a) n then z else
  let k := n/a
  let need := (1000000000+a-1)/a - row z a k
  z + (need <<< (32*(a*k)))

private def build (n : ℕ) : ℕ → ℕ := Nat.rec 0 (fun i z => put n (n-i) z)

private def test (n z : ℕ) : ℕ → Bool := Nat.rec true (fun i h =>
  let a := i+1
  h && (Nat.ble (a*a) n || Nat.ble 1000000000 (a * row z a (n/a))))

private def check (n : ℕ) :=
  let z := build n n
  Nat.ble (row z 1 n) 998405781 && test n z n

private theorem row_sum (z a k : ℕ) :
    row z a k = ∑ i ∈ range k, val z (a*(i+1)) := by
  induction k with
  | zero => simp [row]
  | succ k h => rw [sum_range_succ, ← h]; rfl

private theorem row_eq (z n a : ℕ) (ha : 0 < a) :
    row z a (n/a) = ∑ m ∈ (Icc 1 n).filter (fun m => a ∣ m), val z m := by
  rw [row_sum]
  refine sum_bij (fun i _ => a*(i+1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have h := (Nat.le_div_iff_mul_le ha).mp (show i+1 ≤ n/a from mem_range.mp hi)
    rw [mul_comm] at h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact Nat.mul_pos ha (by omega),h⟩,dvd_mul_right _ _⟩
  · intro i _ j _ h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left ha h)
  · intro m hm
    obtain ⟨h,k,rfl⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    have hk : k ≠ 0 := by rintro rfl; simp at hl
    rw [mul_comm] at hu
    have := (Nat.le_div_iff_mul_le ha).mpr hu
    exact ⟨k-1,mem_range.mpr (by omega),congrArg (a*·) (by omega)⟩

private theorem demand {n z k : ℕ} (h : test n z k = true) (a : ℕ)
    (ha : 0 < a) (hk : a ≤ k) (hh : n < a*a) : 1000000000 ≤ a * row z a (n/a) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (test n z k && (Nat.ble ((k+1)*(k+1)) n ||
      Nat.ble 1000000000 ((k+1) * row z (k+1) (n/(k+1))))) = true at h
    rw [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq] at h
    by_cases e : a = k+1
    · subst a; exact h.2.resolve_left (not_le.mpr hh)
    · exact ih h.1 (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem blocks (i : Fin 123) : ∀ j : Fin 8,
    check (42+i.val*8+j.val) = true := by
  fin_cases i <;> decide +kernel

private theorem verified (j : Fin 982) : check (42+j.val) = true := by
  have h := blocks ⟨j.val/8,by omega⟩ ⟨j.val%8,by omega⟩
  change check (42+j.val/8*8+j.val%8) = true at h
  rwa [show 42+j.val/8*8+j.val%8 = 42+j.val by omega] at h

/-- A modest saving on the permitted total, uniform across the whole window. -/
theorem cover (n : ℕ) (hl : 42 ≤ n) (hu : n < 1024) : ∃ w : ℕ → ℕ,
    (∑ m ∈ Icc 1 n, w m) ≤ 998405781 ∧
    ∀ a ∈ Icc 1 n, n < a*a →
      1000000000 ≤ a * ∑ m ∈ (Icc 1 n).filter (fun m => a ∣ m), w m := by
  have h := verified ⟨n-42,by omega⟩
  change check (42+(n-42)) = true at h
  rw [Nat.add_sub_of_le hl,check,Bool.and_eq_true,Nat.ble_eq] at h
  let z := build n n
  refine ⟨val z,?_,?_⟩
  · have one := row_eq z n 1 (by decide)
    simpa using one.symm.le.trans
      (show row z 1 (n/1) ≤ 998405781 by rw [Nat.div_one]; exact h.1)
  · intro a ha hs
    obtain ⟨l,u⟩ := mem_Icc.mp ha
    rw [← row_eq z n a l]
    exact demand h.2 a l u hs

end MultipleCover

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2.H1 := by
  intro n hl hu
  obtain ⟨w,hw,h⟩ := MultipleCover.cover n hl hu
  exact ⟨w,hw.trans (by decide),h⟩
