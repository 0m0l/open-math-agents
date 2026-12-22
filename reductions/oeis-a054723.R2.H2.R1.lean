import OMAReductions.R_oeis_a054723_R2

/-! For a dyadic-size interval of indices, a least prime factor above
the square of its left endpoint implies primality for either cubic.
Separate the lower sieve with the smaller cutoff on the second cubic
from the estimate for candidates it loses at the higher cutoff. -/
namespace OMA.R_oeis_a054723_R2_H2_R1

private def P (n : ℕ) : ℕ := 2304*n^3+2592*n^2+972*n+121
private def Q (n : ℕ) : ℕ := 6*P n+1

private def partialSieve (X : ℕ) : Finset ℕ :=
  (Finset.Ico X (2*X)).filter fun n => X^2 < (P n).minFac ∧ X < (Q n).minFac

private def losses (X : ℕ) : Finset ℕ :=
  (partialSieve X).filter fun n => (Q n).minFac ≤ X^2

private theorem cubicBounds {X n : ℕ} (hp : 1≤X) (hn : n≤2*X) :
    P n≤190000*X^3 ∧ Q n≤190000*X^3 := by
  have n2 := Nat.pow_le_pow_left hn 2
  have n3 := Nat.pow_le_pow_left hn 3
  have x1 : X≤X^3 := Nat.le_self_pow (by decide) _
  have x2 : X^2≤X^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have x3 : 1≤X^3 := Nat.one_le_pow _ _ hp
  constructor <;> simp only [Q,P] <;> nlinarith only [n2,n3,hn,x1,x2,x3]

private theorem primeOfLargeFactor {X v : ℕ} (size : 200000≤X)
    (positive : 0<v) (valueBound : v≤190000*X^3) (factor : X^2<v.minFac) :
    v.Prime := by
  by_contra notPrime
  have fac := Nat.minFac_sq_le_self positive notPrime
  have low := Nat.pow_le_pow_left factor.le 2
  have quartic : 200000*X^3≤(X^2)^2 := by
    calc
      _ ≤ X*X^3 := Nat.mul_le_mul_right _ size
      _ = _ := by ring
  have strict : 190000*X^3<200000*X^3 :=
    Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  exact (not_le_of_gt strict) (quartic.trans (low.trans (fac.trans valueBound)))

def H1 : Prop := ∃ C : ℕ, 0<C ∧ ∀ B : ℕ, ∃ X≥B,
  X/(C*(X.log2+1)^2) < (partialSieve X).card

def H2 : Prop := ∃ B : ℕ, ∀ X≥B, 2*(losses X).card≤(partialSieve X).card

theorem main : H1 → H2 → OMA.R_oeis_a054723_R2.H2 := by
  rintro ⟨C,_,many⟩ ⟨B,loss⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨X,hX,large⟩ := many (max 200000 (max (N+1) B))
  have size : 200000≤X := (le_max_left _ _).trans hX
  have both : max (N+1) B≤X := (le_max_right _ _).trans hX
  have small := loss X ((le_max_right _ _).trans both)
  have positiveCount : 0<(partialSieve X).card := (Nat.zero_le _).trans_lt large
  have existsGood : ∃ n∈partialSieve X, n∉losses X := by
    by_contra! h
    have nle := Finset.card_le_card (show partialSieve X⊆losses X from fun n hn => h n hn)
    have back := Finset.card_le_card (show losses X⊆partialSieve X from Finset.filter_subset _ _)
    rw [le_antisymm back nle] at small
    clear large nle back
    omega
  obtain ⟨n,hn,good⟩ := existsGood
  obtain ⟨interval,hp,_⟩ := Finset.mem_filter.mp hn
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp interval
  have qb : X^2<(Q n).minFac := by
    by_contra! h
    exact good (Finset.mem_filter.mpr ⟨hn,h⟩)
  have bounds := cubicBounds (by omega : 1≤X) hi.le
  have pPrime := primeOfLargeFactor size (v:=P n) (by unfold P; positivity) bounds.1 hp
  have qPrime := primeOfLargeFactor size (v:=Q n) (by unfold Q; positivity) bounds.2 qb
  exact ⟨n,⟨pPrime,qPrime⟩,lt_of_lt_of_le ((le_max_left _ _).trans both) lo⟩

end OMA.R_oeis_a054723_R2_H2_R1
