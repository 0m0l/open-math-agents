import OMAReductions.R_oeis_a233360_R1

/-! A large diagonal has no balanced semiprime representation with
smaller prime two. Split the remaining odd balanced semiprimes
into prime squares and products of distinct odd primes. -/
namespace OMA.R_oeis_a233360_R1_H2_R1
open OMA.S_oeis_a233360
open Classical

private noncomputable def window (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 (2*N)) ×ˢ (Finset.Ico 1 (2*N))).filter fun (k,m) =>
    N≤k+m ∧ k+m<2*N

private noncomputable def squares (N : ℕ) : Finset (ℕ × ℕ) :=
  (window N).filter fun (k,m) =>
    ∃ p : ℕ, p.Prime ∧ 2<p ∧ L k+q m=p^2

private noncomputable def distinct (N : ℕ) : Finset (ℕ × ℕ) :=
  (window N).filter fun (k,m) =>
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 2<p ∧ p+2≤r ∧ r<2*p ∧ L k+q m=p*r

def H1 : Prop := ∃ D : ℕ, ∀ N≥D, 2*(squares N).card<N

def H2 : Prop := ∃ D : ℕ, ∀ N≥D, 2*(distinct N).card<N

theorem main : H1 → H2 → OMA.R_oeis_a233360_R1.H2 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max 21 (max A B),?_⟩
  intro N large
  have both : max A B≤N := (le_max_right _ _).trans large
  have lo : 21≤N := (le_max_left _ _).trans large
  have sq := ha N ((le_max_left _ _).trans both)
  have dis := hb N ((le_max_right _ _).trans both)
  let s := (((Finset.Ico 1 (2*N)) ×ˢ (Finset.Ico 1 (2*N))).filter fun (k,m) =>
    N ≤ k+m ∧ k+m < 2*N ∧
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ r ∧ r < 2*p ∧ L k + q m = p*r)
  change s.card<N
  have incl : s⊆squares N ∪ distinct N := by
    rintro ⟨k,m⟩ h
    obtain ⟨hbox,hn,hn',p,r,hp,hr,hpr,hl,he⟩ := Finset.mem_filter.mp h
    have windowMem : (k,m)∈window N := Finset.mem_filter.mpr ⟨hbox,hn,hn'⟩
    have big : 2<p := by
      have hp₂ := hp.two_le
      by_contra! small
      have eq : p=2 := by omega
      have bound := OMA.R_oeis_a233360_R1.diagonal_bound k m
      rw [he,eq] at bound
      omega
    by_cases eq : p=r
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨windowMem,p,hp,big,by simpa only [← eq,pow_two] using he⟩
    · have op := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have or := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨windowMem,p,r,hp,hr,big,by omega,hl,he⟩
  have bound := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  omega

end OMA.R_oeis_a233360_R1_H2_R1
