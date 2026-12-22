import OMAReductions.R_oeis_a238645_R1

/-! Search in the index j=(p-1)/2 of an odd prime p. Once
the squarefree count reaches three, even values can be skipped
before a primality test. The case j=1 can supply one witness. -/
namespace OMA.R_oeis_a238645_R1_H1_R1

open OMA.S_oeis_a238645

private theorem monotoneQ : Monotone Q := by
  intro x y le
  unfold Q
  apply Finset.card_le_card
  intro z hz
  obtain ⟨inRange,sfree⟩ := Finset.mem_filter.mp hz
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp inRange
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi.trans le⟩,sfree⟩

theorem odd_count {n j : ℕ} (lo : 3≤n) (pos : 1≤j) (prime : (Q (j*n)).Prime) :
    Q (j*n)%2=1 := by
  have h3 : Q 3=3 := by decide +kernel
  have le := Nat.mul_le_mul_right n pos
  have bound : 3≤Q (j*n) := by
    have h := monotoneQ (show 3≤j*n by omega)
    omega
  rcases prime.eq_two_or_odd with h | h <;> omega

private def Good (n j : ℕ) : Prop :=
  1≤j ∧ j<n ∧ (2*j+1).Prime ∧ Q (j*n)%2=1 ∧ (Q (j*n)).Prime

private theorem as_member {n j : ℕ} (h : Good n j) :
    2*j+1 ∈ (Finset.range (2*n)).filter (fun p =>
      p.Prime ∧ Odd p ∧ (Q ((p-1)/2*n)).Prime) := by
  obtain ⟨lo,hi,prime,_,works⟩ := h
  have odd : Odd (2*j+1) := ⟨j,rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime,odd,by
    rw [show (2*j+1-1)/2=j by omega]; exact works⟩

private theorem two {n j k : ℕ} (different : j≠k) (hj : Good n j) (hk : Good n k) :
    2≤a n := by
  let W := (Finset.range (2*n)).filter (fun p => p.Prime ∧ Odd p ∧ (Q ((p-1)/2*n)).Prime)
  have subset : ({2*j+1,2*k+1} : Finset ℕ) ⊆ W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact as_member hj
    · rw [Finset.mem_singleton.mp hx]
      exact as_member hk
  have ne : 2*j+1≠2*k+1 := by omega
  have absent : 2*j+1 ∉ ({2*k+1} : Finset ℕ) := by rwa [Finset.mem_singleton]
  have card : ({2*j+1,2*k+1} : Finset ℕ).card=2 := by
    rw [Finset.card_insert_of_notMem absent,Finset.card_singleton]
  change 2≤W.card
  rw [← card]
  exact Finset.card_le_card subset

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem finite {n : ℕ} (lo : 42≤n) (hi : n≤54) (even : Even n) : 2≤a n := by
  obtain ⟨m,hm⟩ := even
  have vals : n=42 ∨ n=44 ∨ n=46 ∨ n=48 ∨ n=50 ∨ n=52 ∨ n=54 := by omega
  rcases vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two (j:=11) (k:=23) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (j:=1) (k:=21) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (j:=8) (k:=11) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (j:=1) (k:=3) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (j:=1) (k:=2) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (j:=6) (k:=11) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (j:=2) (k:=6) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)

def H1 : Prop := ∀ n : ℕ, 54<n → Even n → (Q n).Prime → ∃ j : ℕ, 2≤j ∧ Good n j
def H2 : Prop := ∀ n : ℕ, 54<n → Even n → ¬(Q n).Prime →
  ∃ j k : ℕ, 2≤j ∧ j<k ∧ Good n j ∧ Good n k

theorem main : H1 → H2 → OMA.R_oeis_a238645_R1.H1 := by
  intro one twoMore n lo even
  by_cases small : n≤54
  · have h : 42≤n := by obtain ⟨j,hj⟩ := even; omega
    exact finite h small even
  by_cases first : (Q n).Prime
  · obtain ⟨j,large,hit⟩ := one n (by omega) even first
    have p : (Q (1*n)).Prime := by simpa using first
    have known : Good n 1 :=
      ⟨by decide,by omega,Nat.prime_three,odd_count (by omega) (by decide) p,p⟩
    exact two (by omega) known hit
  · obtain ⟨j,k,_,lt,hit,other⟩ := twoMore n (by omega) even first
    exact two lt.ne hit other

end OMA.R_oeis_a238645_R1_H1_R1
