import OMAReductions.R_oeis_a214016_R1

-- Reduction oeis-a214016.R1.H1.R1 of step oeis-a214016.R1.H1
-- Credit: @Pampasgras

namespace OMA.R_oeis_a214016_R1_H1_R1

/- Sift q = 2p-1 at its fifth root, so a surviving odd factor count
   (with multiplicity) means either a prime or a product of three primes.
   The parity and triple-product estimates allow bounded initial errors. -/

/-- Unboundedly many sifted shifts of primes. -/
def H1 : Prop := ∀ B : ℕ, ∃ X : ℕ,
  B < ((Finset.range X).filter fun p => p.Prime ∧ 2*p-1 < (2*p-1).minFac ^ 5).card

/-- A one-sided Liouville bound, expressed as a lower count for odd parity. -/
def H2 : Prop := ∃ A : ℕ, ∀ X : ℕ,
  let s := (Finset.range X).filter fun p => p.Prime ∧ 2*p-1 < (2*p-1).minFac ^ 5
  3 * s.card ≤ 8 * (s.filter fun p => (2*p-1).primeFactorsList.length % 2 = 1).card + A

/-- An upper bound for sifted shifts that are products of three primes. -/
def H3 : Prop := ∃ B : ℕ, ∀ X : ℕ,
  let s := (Finset.range X).filter fun p => p.Prime ∧ 2*p-1 < (2*p-1).minFac ^ 5
  3 * (s.filter fun p => (2*p-1).primeFactorsList.length = 3).card ≤ s.card + B

lemma lower (m : ℕ) (l : List ℕ) (h : ∀ a ∈ l, m ≤ a) : m ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma sift (q : ℕ) (hq : 1 < q) (hs : q < q.minFac ^ 5)
    (ho : q.primeFactorsList.length % 2 = 1) :
    q.Prime ∨ q.primeFactorsList.length = 3 := by
  have prod := Nat.prod_primeFactorsList (n := q) (by omega)
  have bound := lower q.minFac q.primeFactorsList fun _ ha =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ha).two_le
      (Nat.dvd_of_mem_primeFactorsList ha)
  rw [prod] at bound
  have small : q.primeFactorsList.length < 5 := by
    by_contra! h
    exact (not_le_of_gt hs) ((Nat.pow_le_pow_right (Nat.minFac_pos q) h).trans bound)
  by_cases h : q.primeFactorsList.length = 3
  · exact Or.inr h
  left
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp
    (show q.primeFactorsList.length = 1 by omega)
  have hp := Nat.prime_of_mem_primeFactorsList (n := q) (p := a) (by simp [ha])
  rw [ha, List.prod_singleton] at prod
  exact prod ▸ hp

theorem main : H1 → H2 → H3 → OMA.R_oeis_a214016_R1.H1 := by
  rintro h ⟨A,a⟩ ⟨B,b⟩ N
  obtain ⟨X,hX⟩ := h (24*N + 3*A + 8*B)
  refine ⟨X, ?_⟩
  let s := (Finset.range X).filter fun p => p.Prime ∧ 2*p-1 < (2*p-1).minFac ^ 5
  let o := s.filter fun p => (2*p-1).primeFactorsList.length % 2 = 1
  let t := s.filter fun p => (2*p-1).primeFactorsList.length = 3
  let g := (Finset.range X).filter fun p => p.Prime ∧ (2*p-1).Prime
  have sub : o ⊆ g ∪ t := by
    intro p hp
    obtain ⟨hs,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hp,hq⟩ := Finset.mem_filter.mp hs
    have := hp.two_le
    rcases sift (2*p-1) (by omega) hq ho with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hp,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,h⟩)
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le g t)
  have d : 3*s.card ≤ 8*o.card + A := a X
  have e : 3*t.card ≤ s.card + B := b X
  change 24*N + 3*A + 8*B < s.card at hX
  change N < g.card
  omega

end OMA.R_oeis_a214016_R1_H1_R1
