import OMAReductions.R_oeis_a256587_R1_H3_R1

-- Credit: @kumagi
namespace A256587ScreenFinite
def tri (a : ℕ) := a*(a+1)/2
def A (a b c : ℕ) := tri a+6*tri b+8*tri c

/-- Bit n of this union records n = t + w * tri i for a bit t of seed. -/
def extend (seed w : ℕ) : ℕ → ℕ
  | 0 => seed
  | k+1 => extend seed w k ||| (seed <<< (w*tri (k+1)))

theorem extend_sound (s w k n : ℕ) (h : (extend s w k).testBit n = true) :
    ∃ i t, s.testBit t=true ∧ n=t+w*tri i := by
  induction k with
  | zero => exact ⟨0,n,h,by simp [tri]⟩
  | succ k ih =>
    rw [extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      have hle := of_decide_eq_true h.1
      exact ⟨k+1,n-w*tri (k+1),h.2,by omega⟩

def coverage := extend (extend (extend 1 1 362) 6 148) 8 128

theorem represented_of_bit (n : ℕ) (hn : coverage.testBit n=true) : ∃ a b c, n=A a b c := by
  obtain ⟨c,s,hs,hc⟩ := extend_sound _ _ _ _ hn
  obtain ⟨b,t,ht,hb⟩ := extend_sound _ _ _ _ hs
  obtain ⟨a,u,hu,ha⟩ := extend_sound _ _ _ _ ht
  have hz : u=0 := by
    change (2^(0:ℕ)).testBit u=true at hu
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hu
    exact hu.symm
  exact ⟨a,b,c,by unfold A; omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem full_mask : ((coverage >>> 107) &&& (2^65430-1)) = 2^65430-1 := by
  decide +kernel

theorem finite_coverage (n : ℕ) (hl : 107≤n) (hu : n≤65536) : ∃ a b c, n=A a b c := by
  apply represented_of_bit
  have h := congrArg (fun t : ℕ => t.testBit (n-107)) full_mask
  have hr : n-107<65430 := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hr, decide_true, Bool.and_true, show 107+(n-107)=n by omega] at h
  exact h

end A256587ScreenFinite

theorem OMA.solution : OMA.R_oeis_a256587_R1_H3_R1.H1 := A256587ScreenFinite.finite_coverage
