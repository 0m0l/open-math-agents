import OMAReductions.R_oeis_a233360_R1

/-! Every survivor on a large diagonal has odd represented value.
The Lucas sequence has period three modulo two, so the necessary
parity of the strict partition number is determined by the Lucas index. -/
namespace OMA.R_oeis_a233360_R1_H1_R1
open OMA.S_oeis_a233360
open Classical

private theorem lucasBlock (k : ℕ) :
    L (3*k)%2=0 ∧ L (3*k+1)%2=1 ∧ L (3*k+2)%2=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h0,h1,h2⟩
    have h3 : L (3*k+3)%2=0 := by
      change (L (3*k+2)+L (3*k+1))%2=0
      omega
    have h4 : L (3*k+4)%2=1 := by
      change (L (3*k+3)+L (3*k+2))%2=1
      omega
    have h5 : L (3*k+5)%2=1 := by
      change (L (3*k+4)+L (3*k+3))%2=1
      omega
    simpa only [Nat.mul_succ,add_assoc] using And.intro h3 (And.intro h4 h5)

private theorem lucasParity (k : ℕ) : L k%2=if k%3=0 then 0 else 1 := by
  have cases : k=3*(k/3) ∨ k=3*(k/3)+1 ∨ k=3*(k/3)+2 := by omega
  obtain ⟨h0,h1,h2⟩ := lucasBlock (k/3)
  rcases cases with h|h|h
  · have e : k%3=0 := by omega
    rw [if_pos e]
    exact (congrArg (fun x => L x%2) h).trans h0
  · have e : k%3≠0 := by omega
    rw [if_neg e]
    exact (congrArg (fun x => L x%2) h).trans h1
  · have e : k%3≠0 := by omega
    rw [if_neg e]
    exact (congrArg (fun x => L x%2) h).trans h2

private noncomputable def survivors (N : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.Ico 1 (2*N)) ×ˢ (Finset.Ico 1 (2*N))).filter fun (k,m) =>
    N ≤ k+m ∧ k+m < 2*N ∧ 2 ≤ L k + q m ∧
    ∀ d : ℕ, d.Prime → d∣L k+q m → L k+q m<2*d^2)

private noncomputable def oddPartition (N : ℕ) : Finset (ℕ × ℕ) :=
  (survivors N).filter fun (k,m) => k%3=0 ∧ q m%2=1

private noncomputable def evenPartition (N : ℕ) : Finset (ℕ × ℕ) :=
  (survivors N).filter fun (k,m) => k%3≠0 ∧ q m%2=0

private theorem survivesOdd {N k m : ℕ} (big : 24≤N) (h : (k,m)∈survivors N) :
    (L k+q m)%2=1 := by
  obtain ⟨_,hn,_,_,hs⟩ := Finset.mem_filter.mp h
  by_contra! bad
  have even : 2∣L k+q m := Nat.dvd_of_mod_eq_zero (by omega)
  have v := hs 2 Nat.prime_two even
  have diag := OMA.R_oeis_a233360_R1.diagonal_bound k m
  norm_num at v
  omega

private theorem partition {N : ℕ} (big : 24≤N) :
    (survivors N).card = (oddPartition N).card+(evenPartition N).card := by
  have split : survivors N = oddPartition N ∪ evenPartition N := by
    ext p
    obtain ⟨k,m⟩ := p
    simp only [oddPartition,evenPartition,Finset.mem_union,Finset.mem_filter]
    constructor
    · intro h
      have odd := survivesOdd big h
      have lucas := lucasParity k
      by_cases e : k%3=0
      · exact Or.inl ⟨h,e,by simp only [if_pos e] at lucas; omega⟩
      · exact Or.inr ⟨h,e,by simp only [if_neg e] at lucas; omega⟩
    · exact fun h => h.elim And.left And.left
  have dis : Disjoint (oddPartition N) (evenPartition N) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨k,m⟩ h₁ h₂
    exact (Finset.mem_filter.mp h₂).2.1 (Finset.mem_filter.mp h₁).2.1
  rw [split,Finset.card_union_of_disjoint dis]

def H1 : Prop := ∀ D : ℕ, ∃ N≥D, (N+1)/2 ≤ (oddPartition N).card

def H2 : Prop := ∃ D : ℕ, ∀ N≥D, N/2 ≤ (evenPartition N).card

theorem main : H1 → H2 → OMA.R_oeis_a233360_R1.H1 := by
  rintro first ⟨D,second⟩ B
  obtain ⟨N,hn,lb⟩ := first (max 24 (max D B))
  have both : max D B≤N := (le_max_right _ _).trans hn
  have p := partition ((le_max_left _ _).trans hn)
  have rb := second N ((le_max_left _ _).trans both)
  refine ⟨N,(le_max_right _ _).trans both,?_⟩
  change N≤(survivors N).card
  omega

end OMA.R_oeis_a233360_R1_H1_R1
