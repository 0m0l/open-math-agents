import OMAReductions.R_oeis_a239430_R1

/-! A prime interval count cannot also be a square. This rules
out the diagonal and prevents the two orientations of a single
unordered decomposition from both qualifying. One witness on
each side of the midpoint completes that index immediately. -/
namespace OMA.R_oeis_a239430_R1_H1_R1

open OMA.S_oeis_a239430

private def Good (n k : ℕ) : Prop :=
  0<k ∧ k<n ∧ (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k))

theorem orientation_unique {n k : ℕ} (g : Good n k) : ¬ Good n (n-k) := by
  rintro ⟨_,_,_,h⟩
  obtain ⟨_,lt,prime,_⟩ := g
  rw [show n-(n-k)=k by omega] at h
  exact (Nat.prime_iff.mp prime).not_isSquare h

private theorem two {n k l : ℕ} (ne : k≠l) (hk : Good n k) (hl : Good n l) : 2≤a n := by
  classical
  let W := (Finset.Ico 1 n).filter (fun j =>
    (intervalCount j).Prime ∧ IsSquare (intervalCount (n-j)))
  have mem {j : ℕ} (h : Good n j) : j ∈ W := by
    obtain ⟨lo,hi,p,q⟩ := h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,p,q⟩
  have subset : ({k,l} : Finset ℕ) ⊆ W := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact mem hk
    · rw [Finset.mem_singleton.mp hj]
      exact mem hl
  change 2≤W.card
  simpa [ne] using Finset.card_le_card subset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem finite {n : ℕ} (lo : 32≤n) (hi : n≤48) (even : Even n) : 2≤a n := by
  obtain ⟨j,hj⟩ := even
  have vals : n=32 ∨ n=34 ∨ n=36 ∨ n=38 ∨ n=40 ∨ n=42 ∨ n=44 ∨ n=46 ∨ n=48 := by omega
  rcases vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two (k:=13) (l:=14) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (k:=14) (l:=16) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (k:=16) (l:=21) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (k:=21) (l:=23) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (k:=4) (l:=21) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (k:=4) (l:=6) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (k:=6) (l:=7) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (k:=7) (l:=8) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)
  · exact two (k:=4) (l:=7) (by decide) (by unfold Good; decide +kernel) (by unfold Good; decide +kernel)

private def Below (n k : ℕ) : Prop := 2*k<n ∧ Good n k
private def Above (n k : ℕ) : Prop := n<2*k ∧ Good n k

def H1 : Prop := ∀ n : ℕ, 48<n → Even n → (∀ k, ¬ Above n k) →
  ∃ u v : ℕ, u<v ∧ Below n u ∧ Below n v
def H2 : Prop := ∀ n : ℕ, 48<n → Even n → (∀ k, ¬ Below n k) →
  ∃ u v : ℕ, u<v ∧ Above n u ∧ Above n v

theorem main : H1 → H2 → OMA.R_oeis_a239430_R1.H1 := by
  intro low high n lo even
  by_cases small : n≤48
  · have h : 32≤n := by obtain ⟨j,hj⟩ := even; omega
    exact finite h small even
  by_cases above : ∃ k, Above n k
  · by_cases below : ∃ k, Below n k
    · obtain ⟨k,kl,good⟩ := below
      obtain ⟨j,jh,other⟩ := above
      exact two (by omega) good other
    · obtain ⟨u,v,lt,hu,hv⟩ := high n (by omega) even (fun k h => below ⟨k,h⟩)
      exact two lt.ne hu.2 hv.2
  · obtain ⟨u,v,lt,hu,hv⟩ := low n (by omega) even (fun k h => above ⟨k,h⟩)
    exact two lt.ne hu.2 hv.2

end OMA.R_oeis_a239430_R1_H1_R1
