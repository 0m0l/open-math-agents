import OMAReductions.R_oeis_a239330_R1

/-! For even n the windows are full blocks of width n:
writing the odd prime as 2j+1 sends it to (nj,n(j+1)].
If the first block already qualifies, only one more is needed. -/
namespace OMA.R_oeis_a239330_R1_H1_R1

open OMA.S_oeis_a239330

private def block (n j : ℕ) : ℕ :=
  Nat.primeCounting (n*(j+1))-Nat.primeCounting (n*j)

private def Good (n j : ℕ) : Prop :=
  1≤j ∧ 2*j+1≤n ∧ (2*j+1).Prime ∧ (block n j).Prime

private theorem as_member {n j : ℕ} (h : Good n j) :
    2*j+1 ∈ (Finset.Icc 3 n).filter (fun p =>
      p.Prime ∧ (Nat.primeCounting (n*(p+1)/2)-Nat.primeCounting (n*(p-1)/2)).Prime) := by
  obtain ⟨lo,hi,prime,works⟩ := h
  have upper : n*(2*j+1+1)/2=n*(j+1) := by
    rw [show n*(2*j+1+1)=n*(j+1)*2 by ring]
    simp
  have lower : n*(2*j+1-1)/2=n*j := by
    rw [show 2*j+1-1=2*j by omega,show n*(2*j)=n*j*2 by ring]
    simp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hi⟩,prime,by
    rw [upper,lower]; exact works⟩

private theorem two {n j k : ℕ} (different : j≠k) (hj : Good n j) (hk : Good n k) :
    2≤a n := by
  let W := (Finset.Icc 3 n).filter (fun p =>
    p.Prime ∧ (Nat.primeCounting (n*(p+1)/2)-Nat.primeCounting (n*(p-1)/2)).Prime)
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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem finite {n : ℕ} (lo : 26≤n) (hi : n≤40) (even : Even n) : 2≤a n := by
  obtain ⟨j,hj⟩ := even
  have vals : n=26 ∨ n=28 ∨ n=30 ∨ n=32 ∨ n=34 ∨ n=36 ∨ n=38 ∨ n=40 := by omega
  rcases vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two (j:=5) (k:=8) (by decide) (by unfold Good block; decide +kernel) (by unfold Good block; decide +kernel)
  · exact two (j:=1) (k:=2) (by decide) (by unfold Good block; decide +kernel) (by unfold Good block; decide +kernel)
  · exact two (j:=1) (k:=2) (by decide) (by unfold Good block; decide +kernel) (by unfold Good block; decide +kernel)
  · exact two (j:=1) (k:=3) (by decide) (by unfold Good block; decide +kernel) (by unfold Good block; decide +kernel)
  · exact two (j:=2) (k:=5) (by decide) (by unfold Good block; decide +kernel) (by unfold Good block; decide +kernel)
  · exact two (j:=6) (k:=8) (by decide) (by unfold Good block; decide +kernel) (by unfold Good block; decide +kernel)
  · exact two (j:=5) (k:=6) (by decide) (by unfold Good block; decide +kernel) (by unfold Good block; decide +kernel)
  · exact two (j:=3) (k:=6) (by decide) (by unfold Good block; decide +kernel) (by unfold Good block; decide +kernel)

def H1 : Prop := ∀ n : ℕ, 40<n → Even n → (block n 1).Prime →
  ∃ j : ℕ, 2≤j ∧ Good n j
def H2 : Prop := ∀ n : ℕ, 40<n → Even n → ¬(block n 1).Prime →
  ∃ j k : ℕ, 2≤j ∧ j<k ∧ Good n j ∧ Good n k

theorem main : H1 → H2 → OMA.R_oeis_a239330_R1.H1 := by
  intro one twoMore n lo even
  by_cases small : n≤40
  · exact finite (by omega) small even
  by_cases first : (block n 1).Prime
  · obtain ⟨j,large,hit⟩ := one n (by omega) even first
    have known : Good n 1 := ⟨by decide,by omega,Nat.prime_three,first⟩
    exact two (by omega) known hit
  · obtain ⟨j,k,_,lt,hit,other⟩ := twoMore n (by omega) even first
    exact two lt.ne hit other

end OMA.R_oeis_a239330_R1_H1_R1
