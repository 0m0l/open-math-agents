import OMAReductions.R_oeis_a054723_R1

/-! Use the three mod-60 classes that avoid the local obstructions
from 2, 3 and 5 for this form of Sophie Germain prime. The smaller
sieve cutoff for the second form separates the lower count from the
loss when the cutoff is raised far enough to force primality. -/
namespace OMA.R_oeis_a054723_R1_H2_R1

private def partialSieve (X : ℕ) : Finset ℕ :=
  (Finset.Ico X (2*X)).filter fun p =>
    (p%60=11 ∨ p%60=23 ∨ p%60=59) ∧ X<p.minFac ∧ X.sqrt<(2*p+1).minFac

private def losses (X : ℕ) : Finset ℕ :=
  (partialSieve X).filter fun p => (2*p+1).minFac≤X

private theorem primeAtCutoff {X v : ℕ} (large : 5≤X) (pos : 0<v)
    (size : v≤4*X+1) (least : X<v.minFac) : v.Prime := by
  by_contra h
  have lower := Nat.pow_le_pow_left least.le 2
  have upper := Nat.minFac_sq_le_self pos h
  have scaled := Nat.mul_le_mul_right X (show 5≤X by omega)
  nlinarith only [lower,upper,size,scaled,large]

def H1 : Prop := ∃ C : ℕ, 0<C ∧ ∀ N : ℕ, ∃ X≥N,
  X/(C*(X.log2+1)^2)<(partialSieve X).card

def H2 : Prop := ∃ N : ℕ, ∀ X≥N, 2*(losses X).card≤(partialSieve X).card

theorem main : H1 → H2 → OMA.R_oeis_a054723_R1.H2 := by
  rintro ⟨C,_,count⟩ ⟨N,loss⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨X,hx,many⟩ := count (max 5 (max (B+1) N))
  have large : 5≤X := (le_max_left _ _).trans hx
  have both : max (B+1) N≤X := (le_max_right _ _).trans hx
  have few := loss X ((le_max_right _ _).trans both)
  have any : 0<(partialSieve X).card := (Nat.zero_le _).trans_lt many
  have surviving : ∃ p∈partialSieve X, p∉losses X := by
    by_contra! all
    have le := Finset.card_le_card (show partialSieve X⊆losses X from fun p hp => all p hp)
    have ge := Finset.card_le_card (show losses X⊆partialSieve X from Finset.filter_subset _ _)
    rw [le_antisymm ge le] at few
    clear many le ge
    omega
  obtain ⟨p,hp,kept⟩ := surviving
  obtain ⟨mem,residues,hpFac,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp mem
  have hqFac : X<(2*p+1).minFac :=
    lt_of_not_ge fun h => kept (Finset.mem_filter.mpr ⟨hp,h⟩)
  have pp := primeAtCutoff large (by omega : 0<p) (by omega) hpFac
  have qp := primeAtCutoff large (by omega : 0<2*p+1) (by omega) hqFac
  exact ⟨p,⟨pp,by omega,qp⟩,lt_of_lt_of_le ((le_max_left _ _).trans both) lo⟩

end OMA.R_oeis_a054723_R1_H2_R1
