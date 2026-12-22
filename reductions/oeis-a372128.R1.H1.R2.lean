import OMAReductions.R_oeis_a372128_R1

/-!
Finite certificates for the two-bit step in Sigrist's greedy OR sequence.
Call k a jump at s if the right child is the parent OR 2^s. Such a step
must add that bit, so the left child is at least 2^s. If the parent
already contains bit r, the smaller candidate 2^s + 2^r gives the same
right child. A missing pair would thus confine all those left children
to an interval of length 2^r.

Use counts for the lower bits. For the upper bits a single pair of
large jumps per scale suffices, via the OR of their parent labels.
Both hypotheses below are open.
-/
namespace OMA.R_oeis_a372128_R1_H1_R2
open OMA.S_oeis_a372128 OMA.R_oeis_a372128_R1

/-- For a lower bit, enough distinct jumps whose parent carries it. -/
def H1 : Prop := ∀ s r : ℕ, r < s / 2 →
    ∃ S : Finset ℕ, 2^r < S.card ∧ ∀ k ∈ S,
      a (2*k+3) = (a (k+1) ||| 2^s) ∧ (a (k+1)).testBit r = true

/-- Two jumps (possibly coincident) with large left children whose
parents jointly cover the upper half of the s low bits. -/
def H2 : Prop := ∀ s : ℕ, 0 < s → ∃ i j : ℕ,
    a (2*i+3) = (a (i+1) ||| 2^s) ∧ 2^s + 2^(s-1) ≤ a (2*i+2) ∧
    a (2*j+3) = (a (j+1) ||| 2^s) ∧ 2^s + 2^(s-1) ≤ a (2*j+2) ∧
    ((a (i+1) ||| a (j+1) ||| (2^(s/2)-1)) % 2^s) = 2^s - 1

theorem jump_floor {s k : ℕ} (jump : a (2*k+3) = (a (k+1) ||| 2^s)) :
    2^s ≤ a (2*k+2) := by
  have off : (a (k+1)).testBit s = false := by
    by_contra! on
    have eq : a (2*k+3) = a (k+1) := by
      rw [jump]
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases e : b = s
      · subst b; simp [on]
      simp [Ne.symm e]
    have := seq_injective (Nat.succ_pos _) (Nat.succ_pos _) eq
    omega
  have eq := congrArg (fun t : ℕ => t.testBit s) jump
  rw [right_value] at eq
  apply Nat.ge_two_pow_of_testBit
  simpa [off] using eq

/-- The exclusion interval works for every submask below the jump. -/
theorem trap {s k u : ℕ} (lt : u < 2^s) (sub : (a (k+1) ||| u) = a (k+1))
    (jump : a (2*k+3) = (a (k+1) ||| 2^s))
    (missing : ∀ t : ℕ, 2^s + u ∉ terms t) :
    2^s ≤ a (2*k+2) ∧ a (2*k+2) < 2^s + u := by
  have same : ((2^s+u) ||| a (k+1)) = a (2*k+3) := by
    rw [jump,Nat.add_comm,← Nat.or_two_pow_eq_add_of_lt lt,Nat.or_right_comm,
        Nat.or_comm u,sub]
  have out : a (2*k+3) ∉ terms k := by
    intro mem
    obtain ⟨b,hb,e⟩ := history_mem.mp mem
    have := seq_injective (Nat.succ_pos _) (Nat.succ_pos _) e
    omega
  have diff : a (2*k+3) ≠ 2^s+u := fun e =>
    missing (k+1) (history_mem.mpr ⟨2*k+2,by omega,e⟩)
  have p := parent_mem k
  have g := (pick_least p ((history_valid k).2 _ p)).2
  rw [← left_value,parent_eq_value] at g
  have le := g (show 0 < 2^s+u ∧ 2^s+u ∉ terms k ∧
      ((2^s+u) ||| a (k+1)) ∉ terms k ∧ ((2^s+u) ||| a (k+1)) ≠ 2^s+u from
    ⟨by omega,missing k,by rwa [same],by rwa [same]⟩)
  have ne : a (2*k+2) ≠ 2^s+u := fun e =>
    missing (k+1) (history_mem.mpr ⟨2*k+1,by omega,e⟩)
  exact ⟨jump_floor jump,by omega⟩

theorem budget {s u : ℕ} (lt : u < 2^s) (missing : ∀ t : ℕ, 2^s+u ∉ terms t)
    (S : Finset ℕ) (jumps : ∀ k ∈ S, a (2*k+3) = (a (k+1) ||| 2^s) ∧
      (a (k+1) ||| u) = a (k+1)) : S.card ≤ u := by
  let f := fun k => a (2*k+2) - 2^s
  have bounds := fun k (h : k ∈ S) => trap lt (jumps k h).2 (jumps k h).1 missing
  have maps : Set.MapsTo f ↑S ↑(Finset.range u) := by
    intro k hk
    have := bounds k hk
    apply Finset.mem_range.mpr
    unfold f
    omega
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj e
    have := bounds i hi
    have := bounds j hj
    unfold f at e
    have eq : a (2*i+2) = a (2*j+2) := by omega
    have := seq_injective (Nat.succ_pos _) (Nat.succ_pos _) eq
    omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f maps inj

theorem has_bit {x r : ℕ} (on : x.testBit r = true) : (x ||| 2^r) = x := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases e : b = r
  · subst b; simp [on]
  simp [Ne.symm e]

theorem hits (low : H1) (high : H2) (r s : ℕ) (hrs : r < s) :
    ∃ t, 2^s + 2^r ∈ terms t := by
  by_contra! missing
  have lt := Nat.pow_lt_pow_right (a := 2) (by decide) hrs
  by_cases h : r < s / 2
  · obtain ⟨S,large,jumps⟩ := low s r h
    exact (not_le_of_gt large) (budget lt missing S (fun k hk =>
      ⟨(jumps k hk).1,has_bit (jumps k hk).2⟩))
  obtain ⟨i,j,ji,li,jj,lj,mask⟩ := high s (by omega)
  have hit : (a (i+1)).testBit r = true ∨ (a (j+1)).testBit r = true := by
    have test := congrArg (fun t : ℕ => t.testBit r) mask
    simpa [hrs,h] using test
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ s-1)
  rcases hit with on|on
  · have := trap lt (has_bit on) ji missing
    omega
  have := trap lt (has_bit on) jj missing
  omega

theorem main : H1 → H2 → OMA.R_oeis_a372128_R1.H1 := by
  intro low high r s hrs no
  obtain ⟨t,mem⟩ := hits low high r s hrs
  obtain ⟨i,_,x⟩ := history_mem.mp mem
  rw [Nat.add_comm (2^s) (2^r)] at x
  match i with
  | 0 =>
    have b : a (0+1) = 1 := value_at (k := 0) (i := 0) (by decide)
    have := Nat.two_pow_pos r
    have := Nat.two_pow_pos s
    omega
  | i+1 =>
    by_cases e : i%2 = 0
    · exact ⟨i/2,by rwa [show 2*(i/2)+2 = i+1+1 by omega]⟩
    have odd : 2*(i/2)+3 = i+1+1 := by omega
    rw [← odd] at x
    obtain ⟨y,z⟩ := (right_two_bits_iff hrs).mp x
    exact (no _ y z).elim

end OMA.R_oeis_a372128_R1_H1_R2
