import OMAReductions.R_oeis_a124648_R1

/-! Split the seventh-power sieve budget into bases invertible
modulo ten and the remaining bases. The former admit the permutation
of seventh-power lifts proved in the parent reduction. The inequality
below accounts for cancellation of local deficits before summation. -/
namespace OMA.R_oeis_a124648_R1_H2_R1

private def candidates (k j : ℕ) : Finset ℕ :=
  let bases := (Finset.Ico (100^k) (100^(k+1))).filter fun n =>
    ∀ i : Fin 6, 0 ∉ Nat.digits 10 (n^(i.val+1))
  bases.filter fun n => ∀ t : Fin (7*j), n^7/10^t.val%10 ≠ 0

private def unitCount (k j : ℕ) : ℕ :=
  ((candidates k j).filter fun n => n.Coprime 10).card

private def nonunitCount (k j : ℕ) : ℕ :=
  ((candidates k j).filter fun n => ¬n.Coprime 10).card

private def budget (c : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 2^j*(2*c (j+1)-c j)

private theorem count_split (k j : ℕ) :
    (candidates k j).card = unitCount k j + nonunitCount k j :=
  (Finset.card_filter_add_card_filter_not (s:=candidates k j)
    (p:=fun n => n.Coprime 10)).symm

private theorem budget_split (k : ℕ) :
    budget (fun j => (candidates k j).card) k ≤
      budget (unitCount k) k + budget (nonunitCount k) k := by
  unfold budget
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  dsimp only
  rw [count_split k j,count_split k (j+1),← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

def H1 : Prop := ∃ K : ℕ, ∀ k≥K, 4*budget (unitCount k) k≤2^k

def H2 : Prop := ∃ K : ℕ, ∀ k≥K, 4*budget (nonunitCount k) k≤2^k

theorem main : H1 → H2 → OMA.R_oeis_a124648_R1.H2 := by
  rintro ⟨K,first⟩ ⟨M,second⟩
  refine ⟨max K M,?_⟩
  intro k hk
  have hu := first k ((le_max_left _ _).trans hk)
  have hn := second k ((le_max_right _ _).trans hk)
  have sum := budget_split k
  change 2*budget (fun j => (candidates k j).card) k ≤ 2^k
  omega

end OMA.R_oeis_a124648_R1_H2_R1
