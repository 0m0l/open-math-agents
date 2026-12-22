import OMAReductions.R_OeisA229969_conjecture_3b_R1_H2_R1

/-! Separate the finite fixed-x window, elementary small-summand cases,
and the two residue branches of the remaining tail. -/

namespace OMA.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1

/-- The finite window has explicit witnesses with x fixed to 2. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n ≤ 8192 →
  ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 2 + y + z = n ∧
    (2*y+1).Prime ∧ (2*z+1).Prime ∧ (4*y*z+1).Prime

/-- In residue 2 modulo 3, the x=1 case requires the (1,1) shortcut
(@BigBastid, parent desk note 893613). The (2,3) shortcut is also removed. -/
def H2 : Prop := ∀ n : ℕ, 8192 < n → n % 3 = 2 →
  ¬ (2*(n-2)+1).Prime → ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime) →
  ∃ x y z : ℕ, (x = 2 ∨ x = 3) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
    (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime

/-- The other residues after the (1,1), (2,1), and (2,3) shortcuts. -/
def H3 : Prop := ∀ n : ℕ, 8192 < n → n % 3 ≠ 2 →
  ¬ (2*(n-2)+1).Prime → ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime) →
  ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime) →
  ∃ x y z : ℕ, x ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
    (2*y+1).Prime ∧ (2*z+1).Prime ∧ (2*x*y*z+1).Prime

private theorem head_primes {x : ℕ} (hx : x ∈ ({1,2,3} : Finset ℕ)) :
    0 < x ∧ (2*x+1).Prime := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

theorem main : H1 → H2 → H3 → OMA.R_OeisA229969_conjecture_3b_R1_H2_R1.H2 := by
  intro finite residueTwo otherResidues n _ hlo
  by_cases hsmall : n ≤ 8192
  · obtain ⟨y,z,hy,hz,hsum,hpy,hpz,hprod⟩ := finite n hlo hsmall
    exact ⟨2,y,z,by decide,hy,hz,hsum,by decide,by decide,hpy,hpz,hprod⟩
  by_cases onesPrime : (2*(n-2)+1).Prime
  · exact ⟨1,1,n-2,by decide,by decide,by omega,by omega,by decide,by decide,by decide,
      onesPrime,onesPrime⟩
  by_cases twoThreePrimes : (2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime
  · exact ⟨2,3,n-5,by decide,by decide,by omega,by omega,by decide,by decide,by decide,
      twoThreePrimes.1,twoThreePrimes.2⟩
  by_cases hres : n % 3 = 2
  · obtain ⟨x,y,z,hx,hy,hz,hsum,hpy,hpz,hprod⟩ :=
      residueTwo n (by omega) hres onesPrime twoThreePrimes
    have hmem : x ∈ ({1,2,3} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr hx
    have ⟨hpos,hpx⟩ := head_primes hmem
    exact ⟨x,y,z,hpos,hy,hz,hsum,hmem,hpx,hpy,hpz,hprod⟩
  · by_cases twoOnePrimes : (2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime
    · exact ⟨2,1,n-3,by decide,by decide,by omega,by omega,by decide,by decide,by decide,
        twoOnePrimes.1,twoOnePrimes.2⟩
    · obtain ⟨x,y,z,hx,hy,hz,hsum,hpy,hpz,hprod⟩ :=
        otherResidues n (by omega) hres onesPrime twoOnePrimes twoThreePrimes
      have ⟨hpos,hpx⟩ := head_primes hx
      exact ⟨x,y,z,hpos,hy,hz,hsum,hx,hpx,hpy,hpz,hprod⟩

end OMA.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1
