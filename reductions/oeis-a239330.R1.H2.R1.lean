import OMAReductions.R_oeis_a239330_R1

/-! A prime count is either two or odd. Two windows with
count two finish an index immediately. A unique such window
needs one odd prime count, while the remaining case needs two. -/
namespace OMA.R_oeis_a239330_R1_H2_R1

open OMA.S_oeis_a239330

private def count (n p : ℕ) : ℕ :=
  Nat.primeCounting (n*(p+1)/2)-Nat.primeCounting (n*(p-1)/2)

private def Eligible (n p : ℕ) : Prop := 3≤p ∧ p≤n ∧ p.Prime
private def Good (n p : ℕ) : Prop := Eligible n p ∧ (count n p).Prime
private def Two (n p : ℕ) : Prop := Eligible n p ∧ count n p=2
private def OddCount (n p : ℕ) : Prop := Good n p ∧ count n p%2=1

theorem classify {n p : ℕ} (h : Good n p) : Two n p ∨ OddCount n p := by
  rcases h.2.eq_two_or_odd with two | odd
  · exact Or.inl ⟨h.1,two⟩
  · exact Or.inr ⟨h,odd⟩

private theorem two_is_good {n p : ℕ} (h : Two n p) : Good n p := by
  exact ⟨h.1,by rw [h.2]; exact Nat.prime_two⟩

private theorem count_two {n p q : ℕ} (ne : p≠q) (pGood : Good n p) (qGood : Good n q) : 2≤a n := by
  let W := (Finset.Icc 3 n).filter (fun j => j.Prime ∧ (count n j).Prime)
  have mem {j : ℕ} (g : Good n j) : j∈W := by
    obtain ⟨⟨lo,hi,prime⟩,countPrime⟩ := g
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,prime,countPrime⟩
  have incl : ({p,q} : Finset ℕ) ⊆ W := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact mem pGood
    · rw [Finset.mem_singleton.mp hj]
      exact mem qGood
  change 2≤W.card
  simpa [ne] using Finset.card_le_card incl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem finite {n : ℕ} (lo : 25<n) (hi : n≤41) (odd : Odd n) : 2≤a n := by
  obtain ⟨t,ht⟩ := odd
  have vals : n=27 ∨ n=29 ∨ n=31 ∨ n=33 ∨ n=35 ∨ n=37 ∨ n=39 ∨ n=41 := by omega
  rcases vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact count_two (p:=3) (q:=11) (by decide) (by unfold Good Eligible count; decide +kernel) (by unfold Good Eligible count; decide +kernel)
  · exact count_two (p:=5) (q:=7) (by decide) (by unfold Good Eligible count; decide +kernel) (by unfold Good Eligible count; decide +kernel)
  · exact count_two (p:=3) (q:=13) (by decide) (by unfold Good Eligible count; decide +kernel) (by unfold Good Eligible count; decide +kernel)
  · exact count_two (p:=3) (q:=5) (by decide) (by unfold Good Eligible count; decide +kernel) (by unfold Good Eligible count; decide +kernel)
  · exact count_two (p:=7) (q:=13) (by decide) (by unfold Good Eligible count; decide +kernel) (by unfold Good Eligible count; decide +kernel)
  · exact count_two (p:=7) (q:=11) (by decide) (by unfold Good Eligible count; decide +kernel) (by unfold Good Eligible count; decide +kernel)
  · exact count_two (p:=11) (q:=13) (by decide) (by unfold Good Eligible count; decide +kernel) (by unfold Good Eligible count; decide +kernel)
  · exact count_two (p:=11) (q:=17) (by decide) (by unfold Good Eligible count; decide +kernel) (by unfold Good Eligible count; decide +kernel)

def H1 : Prop := ∀ n : ℕ, 41<n → Odd n → (∃ p, Two n p) →
  (∀ p q, Two n p → Two n q → p=q) → ∃ q, OddCount n q
def H2 : Prop := ∀ n : ℕ, 41<n → Odd n → (∀ p, ¬ Two n p) →
  ∃ p q, p≠q ∧ OddCount n p ∧ OddCount n q

theorem main : H1 → H2 → OMA.R_oeis_a239330_R1.H2 := by
  intro one none n lo odd
  by_cases small : n≤41
  · exact finite lo small odd
  by_cases many : ∃ p q, p≠q ∧ Two n p ∧ Two n q
  · obtain ⟨p,q,ne,hp,hq⟩ := many
    exact count_two ne (two_is_good hp) (two_is_good hq)
  by_cases single : ∃ p, Two n p
  · obtain ⟨p,hp⟩ := single
    have unique : ∀ j k, Two n j → Two n k → j=k := by
      intro j k hj hk
      by_contra ne
      exact many ⟨j,k,ne,hj,hk⟩
    obtain ⟨q,hq⟩ := one n (by omega) odd ⟨p,hp⟩ unique
    have different : p≠q := by
      intro h
      have pcount := hp.2
      have qcount := hq.2
      rw [h] at pcount
      omega
    exact count_two different (two_is_good hp) hq.1
  · obtain ⟨p,q,ne,hp,hq⟩ := none n (by omega) odd (fun p h => single ⟨p,h⟩)
    exact count_two ne hp.1 hq.1

end OMA.R_oeis_a239330_R1_H2_R1
