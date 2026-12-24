import OMAStatements.S_oeis_a338985

-- Reduction oeis-a338985.R1 of A338985: a(n) is the first prime p such that the sum of 2*n consecutive primes starting at p is an oblong number, or 0 if there is no such 
-- Credit: @bravehon8690
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a338985_R1
open Finset
open OMA.S_oeis_a338985

/-- Finite preparation. Find an interval with 2n marked entries centred in
mean at t(2nt+1). M is a common multiple of the unmarked entries. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ (t a b M : ℕ) (S : Finset ℕ),
    2 ≤ a ∧ 0 < M ∧ S ⊆ Icc a b ∧ S.card = 2*n ∧
    (∑ s ∈ S, s) = 2*n*(t*(2*n*t+1)) ∧
    (∀ j ∈ Icc a b, j ∉ S → j ∣ M) ∧
    (∀ s ∈ S, Nat.Coprime s ((2*n)*M*(4*n).factorial)) ∧
    (∀ s ∈ S, ∀ z : ℕ, (4*n*t+1)^2 ≠ 8*n*s+z^2)

/-- A restricted quadratic case of Schinzel H. The leading and linear
terms are shared. Small primes and divisors of A*M are avoided at zero.
All remaining primes exceed the sum of the degrees. -/
def H2 : Prop := ∀ (A B M : ℕ) (S : Finset ℕ), 0 < A → 0 < M →
    (∀ s ∈ S, Nat.Coprime s (A*M*(2*S.card).factorial)) →
    (∀ s ∈ S, ∀ z : ℕ, B^2 ≠ 4*A*s+z^2) →
    ∃ x : ℕ, 0 < x ∧ ∀ s ∈ S, Nat.Prime (s + M*x*(A*(M*x)+B))

lemma interval_sum (T : Finset ℕ) (l u : ℕ)
    (ht : ∀ p, p ∈ T ↔ l ≤ p ∧ p ≤ u ∧ Nat.Prime p) :
    ∃ i, consecSum i T.card = ∑ p ∈ T, p := by
  let i := Nat.count Nat.Prime l
  let k := Nat.count Nat.Prime (u+1) - i
  let f := fun j => Nat.nth Nat.Prime (i+j)
  have hi : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hf : Function.Injective f := fun x y h =>
    Nat.add_left_cancel ((Nat.nth_strictMono hi).injective h)
  have he : (range k).image f = T := by
    ext p
    rw [ht, mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      rw [mem_range] at hj
      have hu : i+j < Nat.count Nat.Prime (u+1) := by unfold k at hj; omega
      exact ⟨(Nat.le_nth_count hi l).trans ((Nat.nth_strictMono hi).monotone
        (Nat.le_add_right i j)), Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hu),
        Nat.nth_mem_of_infinite hi _⟩
    · rintro ⟨hl,hu,hp⟩
      have hlow : i ≤ Nat.count Nat.Prime p := Nat.count_monotone _ hl
      have hhigh : Nat.count Nat.Prime p < Nat.count Nat.Prime (u+1) := by
        apply (Nat.nth_strictMono hi).lt_iff_lt.mp
        rw [Nat.nth_count hp]
        exact lt_of_lt_of_le (by omega : p < u+1) (Nat.le_nth_count hi _)
      refine ⟨Nat.count Nat.Prime p - i, mem_range.mpr (by unfold k; omega), ?_⟩
      unfold f
      rw [Nat.add_sub_of_le hlow, Nat.nth_count hp]
  refine ⟨i, ?_⟩
  rw [← he, card_image_of_injective _ hf, card_range, sum_image hf.injOn]
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338985.main := by
  intro h1 h2 n hn
  obtain ⟨t,a,b,M,S,ha,hm,hs,hc,hsum,hgap,hcop,hd⟩ := h1 n hn
  obtain ⟨x,hx,hprime⟩ := h2 (2*n) (4*n*t+1) M S (by omega) hm
    (by rw [hc, show 2*(2*n) = 4*n by ring]; exact hcop)
    (by rw [show 4*(2*n) = 8*n by ring]; exact hd)
  let D := M*x*(2*n*(M*x)+(4*n*t+1))
  have hD : 0 < D := by unfold D; positivity
  let g := fun j : ℕ => j+D
  have hg : Function.Injective g := fun _ _ h => Nat.add_right_cancel h
  have ht : ∀ p, p ∈ S.image g ↔ a+D ≤ p ∧ p ≤ b+D ∧ Nat.Prime p := by
    intro p
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hl,hu⟩ := mem_Icc.mp (hs hj)
      exact ⟨Nat.add_le_add_right hl _,Nat.add_le_add_right hu _,hprime j hj⟩
    · rintro ⟨hl,hu,hp⟩
      let j := p-D
      have he : j+D = p := by unfold j; omega
      refine ⟨j, ?_, he⟩
      by_contra hj
      have hjM := hgap j (mem_Icc.mpr ⟨by omega,by omega⟩) hj
      have hjD : j ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hjM _) _
      have hjp : j ∣ p := he ▸ (dvd_add (dvd_refl j) hjD)
      rcases hp.eq_one_or_self_of_dvd j hjp with h | h <;> omega
  obtain ⟨i,hi⟩ := interval_sum _ _ _ ht
  rw [card_image_of_injective _ hg, hc, sum_image hg.injOn] at hi
  refine ⟨i,2*n*(t+M*x),?_⟩
  rw [hi]
  unfold g
  rw [sum_add_distrib, hsum, sum_const, smul_eq_mul, hc]
  unfold D
  ring

end OMA.R_oeis_a338985_R1
