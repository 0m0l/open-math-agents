import OMAReductions.R_oeis_a214016_R1

-- Reduction oeis-a214016.R1.H1.R2 of step oeis-a214016.R1.H1
-- Credit: @Pampasgras

namespace OMA.R_oeis_a214016_R1_H1_R2

/- Sift q = 2p-1 at the power 2/7, where an odd factor count (with multiplicity) means
   a prime or a product of three primes, and compare with the shifts sifted at their tenth root,
   whose count has a lower bound of the right size from the linear sieve. -/

/-- Unboundedly many shifts 2p-1 with no prime factor up to their tenth root. -/
def H1 : Prop := ∀ B : ℕ, ∃ X : ℕ,
  B < ((Finset.range X).filter fun p => p.Prime ∧ 2*p-1 < (2*p-1).minFac ^ 10).card

/-- Parity share: up to a bounded error, an eighth of those shifts q satisfy q^2 < minFac(q)^7
(no prime factor up to q^(2/7)) and have an odd number of prime factors. -/
def H2 : Prop := ∃ A : ℕ, ∀ X : ℕ,
  ((Finset.range X).filter fun p => p.Prime ∧ 2*p-1 < (2*p-1).minFac ^ 10).card ≤
    8 * ((Finset.range X).filter fun p => p.Prime ∧ (2*p-1)^2 < (2*p-1).minFac ^ 7 ∧
      (2*p-1).primeFactorsList.length % 2 = 1).card + A

/-- Triple share: up to a bounded error, at most a ninth of them satisfy q^2 < minFac(q)^7
and have exactly three prime factors. -/
def H3 : Prop := ∃ B : ℕ, ∀ X : ℕ,
  9 * ((Finset.range X).filter fun p => p.Prime ∧ (2*p-1)^2 < (2*p-1).minFac ^ 7 ∧
      (2*p-1).primeFactorsList.length = 3).card ≤
    ((Finset.range X).filter fun p => p.Prime ∧ 2*p-1 < (2*p-1).minFac ^ 10).card + B

lemma lower (m : ℕ) (l : List ℕ) (h : ∀ a ∈ l, m ≤ a) : m ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma sift (q : ℕ) (hq : 1 < q) (hs : q ^ 2 < q.minFac ^ 7)
    (ho : q.primeFactorsList.length % 2 = 1) :
    q.Prime ∨ q.primeFactorsList.length = 3 := by
  have prod := Nat.prod_primeFactorsList (n := q) (by omega)
  have bound := lower q.minFac q.primeFactorsList fun _ ha =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ha).two_le
      (Nat.dvd_of_mem_primeFactorsList ha)
  rw [prod] at bound
  have small : q.primeFactorsList.length < 4 := by
    by_contra! h
    have h1 : q.minFac ^ 4 ≤ q := (Nat.pow_le_pow_right (Nat.minFac_pos q) h).trans bound
    have h2 : q.minFac ^ 8 ≤ q ^ 2 := by
      calc q.minFac ^ 8 = (q.minFac ^ 4) ^ 2 := by ring
        _ ≤ q ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : q.minFac ^ 7 ≤ q.minFac ^ 8 :=
      Nat.pow_le_pow_right (Nat.minFac_pos q) (by norm_num)
    exact (not_le_of_gt hs) (h3.trans h2)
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
  obtain ⟨X,hX⟩ := h (72*N + 9*A + 8*B)
  refine ⟨X, ?_⟩
  let s := (Finset.range X).filter fun p => p.Prime ∧ 2*p-1 < (2*p-1).minFac ^ 10
  let o := (Finset.range X).filter fun p => p.Prime ∧ (2*p-1)^2 < (2*p-1).minFac ^ 7 ∧
      (2*p-1).primeFactorsList.length % 2 = 1
  let t := (Finset.range X).filter fun p => p.Prime ∧ (2*p-1)^2 < (2*p-1).minFac ^ 7 ∧
      (2*p-1).primeFactorsList.length = 3
  let g := (Finset.range X).filter fun p => p.Prime ∧ (2*p-1).Prime
  have sub : o ⊆ g ∪ t := by
    intro p hp
    obtain ⟨hx, hp, hq, ho⟩ := Finset.mem_filter.mp hp
    have := hp.two_le
    rcases sift (2*p-1) (by omega) hq ho with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hp, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hp, hq, h⟩)
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le g t)
  have d : s.card ≤ 8*o.card + A := a X
  have e : 9*t.card ≤ s.card + B := b X
  change 72*N + 9*A + 8*B < s.card at hX
  change N < g.card
  omega

end OMA.R_oeis_a214016_R1_H1_R2
