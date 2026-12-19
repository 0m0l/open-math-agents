import OMAReductions.R_Erdos727_erdos_727_R1

/-! Ordinary descending witnesses outside an explicit set of prime-power
classes yield factorial squares at their own lower endpoints. The one-witness
supply at cofinal widths then gives infinitely many starts at each smaller
width. The earlier subwindow comparison by kaleidoKurt builds on reductions
by GlobalARB and mattdorman; the width-four-and-up target is shunendo181-boop's.
-/

namespace OMA.R_Erdos727_erdos_727_R1_H4_R1

/-- If a real width-3d descending witness fails the factorial-square test,
its endpoint satisfies one of the displayed pairs of congruences. -/
def H1 : Prop := ∀ d n : ℕ, 4≤d → 3*d≤n → n.descFactorial (3*d) ∣ n.centralBinom →
  ¬ n.factorial^2 ∣ (2*(n-d)).factorial →
  ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p≤2*d-1 ∧ ∃ i<d, ∃ j<d, Nat.ModEq p n i ∧
    Nat.ModEq (p^(1+((2*d).factorial.factorization p-(d-1).factorial.factorization p)))
      (2*n) (2*j+1)

/-- At cofinal widths there is one ordinary witness outside the explicitly
listed residue classes. Its absolute height and its frequency are unrestricted. -/
def H2 : Prop := ∀ B : ℕ, ∃ d ≥ max B 4, ∃ n ≥ 3*d,
  n.descFactorial (3*d) ∣ n.centralBinom ∧
  ∀ p : ℕ, p.Prime → p≠2 → p≤2*d-1 → ∀ i<d, ∀ j<d, Nat.ModEq p n i →
    ¬Nat.ModEq (p^(1+((2*d).factorial.factorization p-(d-1).factorial.factorization p)))
      (2*n) (2*j+1)

theorem main : H1 → H2 → OMA.R_Erdos727_erdos_727_R1.H4 := by
  intro collision supply k _
  apply Set.infinite_of_forall_exists_gt
  intro A
  obtain ⟨d,hd,n,hn,hw,good⟩ := supply (A+k+1)
  have hsq : n.factorial^2 ∣ (2*(n-d)).factorial := by
    by_contra bad
    obtain ⟨p,hp,hpt,hbound,i,hi,j,hj,hm,hq⟩ := collision d n (by omega) hn hw bad
    exact good p hp hpt hbound i hi j hj hm hq
  refine ⟨n-d,?_,by omega⟩
  exact (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (by omega : n-d+k≤n)) 2).trans hsq

end OMA.R_Erdos727_erdos_727_R1_H4_R1
