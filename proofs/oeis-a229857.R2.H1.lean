import OMAReductions.R_oeis_a229857_R2

open Finset OMA.S_oeis_a229857

private def countGood (F a : ℕ) : ℕ → ℕ
  | 0 => if Nat.gcd (256*a+129) F = 1 then 1 else 0
  | k+1 => countGood F a k + countGood F (a+2^k) k

private theorem block (F a k : ℕ) :
    ∃ s : Finset ℕ, s.card = countGood F a k ∧
      ∀ j ∈ s, a ≤ j ∧ j < a+2^k ∧ Nat.gcd (256*j+129) F = 1 := by
  induction k generalizing a with
  | zero =>
    by_cases h : Nat.gcd (256*a+129) F = 1
    · exact ⟨{a}, by simp [countGood,h], by simp [h]⟩
    · exact ⟨∅, by simp [countGood,h], by simp⟩
  | succ k ih =>
    obtain ⟨s,hs,us⟩ := ih a
    obtain ⟨t,ht,ut⟩ := ih (a+2^k)
    have dis : Disjoint s t := disjoint_left.mpr fun j js jt =>
      (us j js).2.1.not_ge (ut j jt).1
    refine ⟨s ∪ t, by rw [card_union_of_disjoint dis, hs, ht, countGood],?_⟩
    intro j hj
    rw [pow_succ]
    rcases mem_union.mp hj with u|u
    · have := us j u
      omega
    · have := ut j u
      omega

private theorem tested (j : ℕ) (hj : j < 40960)
    (h : Nat.gcd (256*j+129) (Nat.factorial 3340) = 1) :
    Nat.Prime (256*j+129) := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
  intro d hd le dv
  have sm : Nat.sqrt (256*j+129) < 3341 := Nat.sqrt_lt.mpr (by omega)
  have := Nat.dvd_gcd dv (Nat.dvd_factorial (by omega) (by omega : d ≤ 3340))
  rw [h] at this
  have := Nat.eq_one_of_dvd_one this
  omega

set_option maxHeartbeats 3000000 in
private theorem enough : 5044 ≤ countGood (Nat.factorial 3340) 0 15 +
    countGood (Nat.factorial 3340) 32768 13 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a229857_R2.H1 := by
  obtain ⟨s,hs,us⟩ := block (Nat.factorial 3340) 0 15
  obtain ⟨t,ht,ut⟩ := block (Nat.factorial 3340) 32768 13
  have dis : Disjoint s t := by
    refine disjoint_left.mpr ?_
    intro j js jt
    have := us j js
    have := ut j jt
    omega
  have ub : 5044 ≤ (s ∪ t).card := by
    rw [card_union_of_disjoint dis, hs, ht]
    exact enough
  apply le_trans ub
  unfold f
  apply card_le_card_of_injOn (fun j => 256*j+129)
  · intro j hj
    have ok : j < 40960 ∧ Nat.gcd (256*j+129) (Nat.factorial 3340) = 1 := by
      rcases mem_union.mp hj with h|h
      · have := us j h
        omega
      · have := ut j h
        omega
    apply mem_filter.mpr
    change 256*j+129 ∈ Icc 129 11155759 ∧ Nat.Prime (256*j+129) ∧
      128 ∣ 256*j+129-1 ∧ Odd ((256*j+129-1)/128)
    exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,tested j ok.1 ok.2,by omega,⟨j,by omega⟩⟩
  · intro i _ j _ he
    change 256*i+129=256*j+129 at he
    omega
