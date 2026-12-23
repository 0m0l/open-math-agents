import OMAReductions.R_oeis_a308028_R1

/-! Check 24 additional inputs. An even square can be written as
4t², so the two equations determine p and q from n, t and r.
For n ≡ 1 modulo three, separating witnesses involving the prime
three leaves only candidates with t divisible by three. -/
namespace OMA.R_oeis_a308028_R1_H2_R1

private def Witness (n : ℕ) : Prop := ∃ p q r : ℕ,
  p.Prime ∧ p≠2 ∧ q.Prime ∧ q≠2 ∧ r.Prime ∧ r≠2 ∧
    p+q+r=2*n+1 ∧ IsSquare (2*p+4*q+6*r)

private theorem finiteBlock {n : ℕ} (lo : 1007≤n) (hi : n≤1030) : Witness n := by
  interval_cases n
  · exact ⟨1987,23,5,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨64,by decide⟩⟩
  · exact ⟨1993,17,7,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨64,by decide⟩⟩
  · exact ⟨1993,23,3,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨64,by decide⟩⟩
  · exact ⟨1999,17,5,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨64,by decide⟩⟩
  · exact ⟨1871,149,3,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1879,139,7,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨2011,11,5,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨64,by decide⟩⟩
  · exact ⟨2017,5,7,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨64,by decide⟩⟩
  · exact ⟨2017,11,3,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨64,by decide⟩⟩
  · exact ⟨1907,107,19,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨2027,3,5,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨64,by decide⟩⟩
  · exact ⟨2029,5,3,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨64,by decide⟩⟩
  · exact ⟨1913,113,13,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1907,131,3,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1931,89,23,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1949,59,37,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1933,97,17,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1931,107,11,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1931,113,7,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1951,79,23,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1949,89,17,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1973,47,37,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1951,97,11,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩
  · exact ⟨1949,107,5,by norm_num,by decide,by norm_num,by decide,by norm_num,by decide,by decide,⟨66,by decide⟩⟩

private def left (n t r : ℕ) : ℕ := 4*n+2+r-2*t^2
private def middle (n t r : ℕ) : ℕ := 2*(t^2-n-r)-1

private def Candidate (n t r : ℕ) : Prop :=
  n+r+2≤t^2 ∧ 2*t^2+3≤4*n+2+r ∧ r.Prime ∧ 3≤r ∧
    (left n t r).Prime ∧ (middle n t r).Prime

private theorem yields {n t r : ℕ} (c : Candidate n t r) : Witness n := by
  obtain ⟨lo,hi,hr,hr3,hp,hq⟩ := c
  let p := left n t r
  let q := middle n t r
  have hp3 : 3≤p := by dsimp [p,left]; omega
  have hq3 : 3≤q := by dsimp [q,middle]; omega
  refine ⟨p,q,r,hp,by omega,hq,by omega,hr,by omega,?_ ,⟨2*t,?_⟩⟩
  · dsimp [p,q,left,middle]
    omega
  · have hp' : p+2*t^2=4*n+2+r := by dsimp [p,left]; omega
    have hq' : q+2*n+2*r+1=2*t^2 := by dsimp [q,middle]; omega
    nlinarith

private def ContainsThree (n : ℕ) : Prop :=
  ∃ t r : ℕ, Candidate n t r ∧ (r=3 ∨ left n t r=3 ∨ middle n t r=3)

def H1 : Prop := ∀ n : ℕ, 1031≤n → n%3=1 → ¬ContainsThree n →
  ∃ t r : ℕ, Candidate n t r ∧ t%3=0

def H2 : Prop := ∀ n : ℕ, 1031≤n → n%3≠1 → ¬ContainsThree n →
  ∃ t r : ℕ, Candidate n t r

theorem main : H1 → H2 → OMA.R_oeis_a308028_R1.H2 := by
  intro multiple other n _ lo
  change Witness n
  by_cases small : n≤1030
  · exact finiteBlock (by omega) small
  by_cases three : ContainsThree n
  · obtain ⟨t,r,c,_⟩ := three
    exact yields c
  by_cases h : n%3=1
  · obtain ⟨t,r,c,_⟩ := multiple n (by omega) h three
    exact yields c
  · obtain ⟨t,r,c⟩ := other n (by omega) h three
    exact yields c

end OMA.R_oeis_a308028_R1_H2_R1
