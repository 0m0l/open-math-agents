import OMAReductions.R_oeis_a254661_R1

-- Reduction oeis-a254661.R1.H2.R1 of step oeis-a254661.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a254661_R1_H2_R1

open OMA.S_oeis_a254661

-- Only triples outside both reflection classes can be unique.
def H1 : Prop := ∀ n : ℕ, n ≤ 188 → a n = 1 →
  ∀ x y z : ℕ, x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 = n →
  (2 * x + 1 + 2 * y) % 9 ≠ 0 → (2 * x + 1 + 7 * y) % 9 ≠ 0 →
  n ∈ ({0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188} : Finset ℕ)

def H2 : Prop := ∀ n : ℕ, 188 < n → a n = 1 →
  ∀ x y z : ℕ, x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 = n →
  (2 * x + 1 + 2 * y) % 9 ≠ 0 → (2 * x + 1 + 7 * y) % 9 ≠ 0 →
  False

lemma diffSq (a b c : ℕ) (h : a + b = c) :
    a ^ 2 + 2 * b * c = c ^ 2 + b ^ 2 := by
  rw [← h]
  ring

-- Two rational isometries of X^2 + 32 y^2, with X = 2x+1.
set_option maxHeartbeats 1000000 in
lemma reflectPair (x y : ℕ)
    (h : (2*x+1+2*y) % 9 = 0 ∨ (2*x+1+7*y) % 9 = 0) :
    ∃ u k : ℕ, k ≠ y ∧
      u*(u+1)/2 + (2*k)^2 = x*(x+1)/2 + (2*y)^2 := by
  suffices hs : ∃ u k : ℕ, k ≠ y ∧
      u*(u+1) + 2*(2*k)^2 = x*(x+1) + 2*(2*y)^2 by
    obtain ⟨u,k,hn,he⟩ := hs
    exact ⟨u,k,hn,by omega⟩
  rcases h with h | h
  · obtain ⟨d,hd⟩ := Nat.dvd_of_mod_eq_zero h
    obtain ⟨u,hu⟩ : ∃ u : ℕ, 9*(2*u+1) = 7*(2*x+1)+32*y :=
      ⟨x+2*y-d, by omega⟩
    have su := congrArg (fun v : ℕ => v^2) hu
    by_cases le : 7*y ≤ 2*x+1
    · obtain ⟨k,hk⟩ : ∃ k : ℕ, 9*k+7*y = 2*x+1 :=
        ⟨d-y, by omega⟩
      refine ⟨u,k,by omega,?_⟩
      nlinarith only [su, diffSq _ _ _ hk]
    · obtain ⟨k,hk⟩ : ∃ k : ℕ, 9*k+(2*x+1) = 7*y :=
        ⟨y-d, by omega⟩
      refine ⟨u,k,by omega,?_⟩
      nlinarith only [su, diffSq _ _ _ hk]
  · obtain ⟨k,hk₀⟩ := Nat.dvd_of_mod_eq_zero h
    have hk : 9*k = 2*x+1+7*y := hk₀.symm
    have sk := congrArg (fun v : ℕ => v^2) hk
    by_cases le : 32*y ≤ 7*(2*x+1)
    · obtain ⟨u,hu⟩ : ∃ u : ℕ, 9*(2*u+1)+32*y = 7*(2*x+1) :=
        ⟨x-k-y, by omega⟩
      refine ⟨u,k,by omega,?_⟩
      nlinarith only [sk, diffSq _ _ _ hu]
    · obtain ⟨u,hu⟩ : ∃ u : ℕ, 9*(2*u+1)+7*(2*x+1) = 32*y :=
        ⟨k+y-x-1, by omega⟩
      refine ⟨u,k,by omega,?_⟩
      nlinarith only [sk, diffSq _ _ _ hu]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a254661_R1.H2 := by
  intro small large n hn
  have hc := hn
  unfold a at hc
  obtain ⟨⟨x,y,z⟩, he⟩ := Finset.card_eq_one.mp hc
  have hm := Finset.mem_singleton_self (x,y,z)
  rw [← he, Finset.mem_filter] at hm
  have e : x*(x+1)/2 + (2*y)^2 + z*(3*z+1)/2 = n := hm.2
  have hz : z < n+1 := by
    have hb := hm.1
    simp only [Finset.mem_product, Finset.mem_range] at hb
    exact hb.2.2
  have avoid : ¬ ((2*x+1+2*y) % 9 = 0 ∨ (2*x+1+7*y) % 9 = 0) := by
    intro h
    obtain ⟨u,k,ne,eq⟩ := reflectPair x y h
    have eu : u*(u+1)/2 + (2*k)^2 + z*(3*z+1)/2 = n := by rw [eq, e]
    have lu : 2*u ≤ u*(u+1) := by nlinarith [Nat.le_mul_self u]
    have lk : k ≤ (2*k)^2 := by nlinarith [Nat.le_mul_self k]
    have hu : u < n+1 := by omega
    have hk : k < n+1 := by omega
    apply ne
    have ht : (u,k,z) ∈ ({(x,y,z)} : Finset (ℕ × ℕ × ℕ)) := by
      rw [← he, Finset.mem_filter]
      refine ⟨?_, eu⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hu, hk, hz⟩
    exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) (Finset.mem_singleton.mp ht)
  have hh := not_or.mp avoid
  by_cases h : n ≤ 188
  · exact small n h hn x y z e hh.1 hh.2
  · exact (large n (by omega) hn x y z e hh.1 hh.2).elim

end OMA.R_oeis_a254661_R1_H2_R1
