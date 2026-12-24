import OMAReductions.R_oeis_a354717_R1

/-!
# A354717 via a logarithmic moment of adjacent gcds

Delete the isolated terms (indices divisible by four). For each remaining
term consider the least prime shared with its immediate predecessor in this
stream. H2 asks for a bounded truncated mean of the binary logarithm of
this prime along unbounded prefixes. It does not require controlling the
second predecessor or the size of the gcd itself.

H1 is a one-term distribution question under a covering condition on blocks.
If a positive fraction of isolates avoid m, sieve multiples of m already
in the sequence, excluding small primes outside m. The thresholds are
dyadic. A lower bound of order N/(r+1) for every fixed level r suffices
since the harmonic series diverges. H1 includes the case m=1.

First use H1 with m=1. Rough values in the stream cost a level in H2,
so many rough values must be isolates, giving many isolates avoiding the
desired m. Now use H1 with this m. If m lacks opportunities, *every*
sieved multiple costs a level in H2, a contradiction. This works for all
m>1. Neither estimate is asserted in this file.

Source: https://oeis.org/A354717. Uses the phase and existence results
of #163027. Unlike #300917 there is no hypothesis about prefix coverage,
and unlike #304114 no assumption at first occurrences.
-/

namespace OMA.R_oeis_a354717_R1_H2_R3
open OMA.S_oeis_a354717 Finset

/-- Counting sifted terms, without any test on gcds between nearby values.
The cutoff K also discards an arbitrary initial segment. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ b : ℕ, 1 < b →
    (∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ j, 4*k < j ∧ j < 4*k+4 ∧ ¬ (a j).Coprime b) →
    ∀ m : ℕ, 0 < m → ∀ A D K : ℕ, ∃ R L : ℕ, ∀ N ≥ L,
      (m = 1 ∨ ∃ F : Finset ℕ, N ≤ A * F.card ∧
        ∀ i ∈ F, i < N ∧ i%4 = 0 ∧ (a i).Coprime m) →
      ∃ W : ℕ → Finset ℕ, D*N < ∑ r ∈ range R, (W r).card ∧
        ∀ r < R, ∀ i ∈ W r, K ≤ i ∧ i < N ∧ m ∣ a i ∧
          ∀ d : ℕ, 1 < d → d ≤ K + 2^r → d ∣ a i → ¬ d.Coprime m

/-- Truncated tail sum for the least shared factor. The bound C may depend
on the starting threshold K but must be independent of the truncation R. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ K : ℕ, ∃ C : ℕ, ∀ R L : ℕ, ∃ N ≥ L,
    ∃ E : ℕ → Finset ℕ, (∑ r ∈ range R, (E r).card) ≤ C*N ∧
      ∀ r < R, ∀ i < N, 4 ≤ i → i%4 ≠ 0 → i ∉ E r →
        ∃ d : ℕ, 1 < d ∧ d ≤ K + 2^r ∧ d ∣ a i ∧
          d ∣ a (if i%4 = 1 then i-2 else i-1)

variable {a : ℕ → ℕ} {m K i d N R : ℕ}

/-- A multiple in the stream cannot share a factor of m with the previous
stream term if m has stopped being available. -/
lemma blocked (ha : Valid a) (one : a 0 = 1) (hm : 1 < m)
    (no : ∀ t ≥ K, ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)))
    (late : K ≤ i) (lo : 4 ≤ i) (dv : m ∣ a i) :
    i%4 ≠ 0 ∧ (a (if i%4 = 1 then i-2 else i-1)).Coprime m := by
  have ci : i%4 ≠ 0 := by
    intro eq
    apply no i late
    intro j lt near
    exact iff_of_true (Nat.Coprime.of_dvd_right dv
      ((FourCoprime.local_rule ha one lt near).mpr (Or.inr eq))) (Or.inr eq)
  refine ⟨ci, ?_⟩
  by_contra bad
  let u := if i%4 = 1 then i-2 else i-1
  let v := if i%4 = 3 then i+2 else i+1
  have geo : i < v ∧ v%4 ≠ 0 := by unfold v; split <;> omega
  apply no v (by omega)
  intro j lt near
  by_cases hj : j%4 = 0
  · have cop : (a j).Coprime (a i) := by
      rcases lt_or_ge j i with h|h
      · exact (FourCoprime.local_rule ha one h (by omega)).mpr (Or.inl hj)
      · exact ((FourCoprime.local_rule ha one (show i < j by omega)
          (by unfold v at lt; split at lt <;> omega)).mpr (Or.inr hj)).symm
    exact iff_of_true (Nat.Coprime.of_dvd_right dv cop) (Or.inl hj)
  · refine iff_of_false ?_ (not_or_intro hj geo.2)
    have wherej : j = u ∨ j = i := by
      unfold v at lt near
      unfold u
      split_ifs at lt near ⊢ <;> omega
    rcases wherej with rfl|rfl
    · exact bad
    · exact Nat.not_coprime_of_dvd_of_dvd hm dv (dvd_refl m)

/-- A common exception set F may be reused at all R thresholds. -/
lemma add_cost (W E : ℕ → Finset ℕ) (F : Finset ℕ)
    (cover : ∀ r < R, ∀ i ∈ W r, i ∈ E r ∨ i ∈ F) :
    (∑ r ∈ range R, (W r).card) ≤ (∑ r ∈ range R, (E r).card) + R*F.card := by
  calc
    _ ≤ ∑ r ∈ range R, ((E r).card + F.card) := by
      apply sum_le_sum
      intro r hr
      have sub : W r ⊆ E r ∪ F := fun i hi =>
        mem_union.mpr (cover r (mem_range.mp hr) i hi)
      exact (card_le_card sub).trans (card_union_le _ _)
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_range]
      rfl

/-- The same exceptional levels cannot account for both kinds of terms. -/
lemma frequent (h₁ : H1) (h₂ : H2) (ha : LexLeast a) (hm : 1 < m) (k : ℕ) :
    ∃ n ≥ k, ∀ j < n, n ≤ j+3 → ((a j).Coprime m ↔ j%4 = 0 ∨ n%4 = 0) := by
  by_contra fail
  have no : ∀ t ≥ k, ¬ (∀ j < t, t ≤ j+3 →
      ((a j).Coprime m ↔ j%4 = 0 ∨ t%4 = 0)) :=
    fun t ht h => fail ⟨t,ht,h⟩
  let K := k + m + 4
  have one : a 0 = 1 := by
    rw [FourCoprime.unique ha]
    exact FourCoprime.start (by decide : 0 < 4)
  have cover : ∃ k₀ : ℕ, ∀ t ≥ k₀, ∃ j, 4*t < j ∧ j < 4*t+4 ∧ ¬ (a j).Coprime m := by
    refine ⟨k, ?_⟩
    intro t ht
    by_contra! all
    apply no (4*t+4) (by omega)
    intro j lt near
    exact iff_of_true (all j (by omega) lt) (Or.inr (by omega))
  obtain ⟨C,hC⟩ := h₂ a ha K
  have supply := h₁ a ha m hm cover
  obtain ⟨R,L,hR⟩ := supply 1 (by decide) 1 (C+1) K
  obtain ⟨S,M,hS⟩ := supply m (by omega) R C K
  obtain ⟨N,hn,E,cost,edge⟩ := hC (R+S) (L+M)
  have subcost (t : ℕ) (ht : t ≤ R+S) : (∑ r ∈ range t, (E r).card) ≤ C*N := by
    apply le_trans _ cost
    exact sum_le_sum_of_subset (range_mono ht)
  obtain ⟨W,big,rough⟩ := hR N (by omega) (Or.inl rfl)
  let F := (range N).filter (fun i => i%4 = 0 ∧ (a i).Coprime m)
  have bill : (∑ r ∈ range R, (W r).card) ≤ (∑ r ∈ range R, (E r).card) + R*F.card := by
    apply add_cost
    intro r hr i hi
    obtain ⟨late,lt,_,test⟩ := rough r hr i hi
    by_cases iso : i%4 = 0
    · refine Or.inr (mem_filter.mpr ⟨mem_range.mpr lt,iso,?_⟩)
      by_contra notcop
      have gt : 1 < Nat.gcd (a i) m := by
        have pos := Nat.gcd_pos_of_pos_right (a i) (show 0 < m by omega)
        unfold Nat.Coprime at notcop
        omega
      exact test _ gt (le_trans (Nat.le_of_dvd (by omega : 0 < m) (Nat.gcd_dvd_right _ _))
        (le_trans (by unfold K; omega : m ≤ K) (Nat.le_add_right _ _))) (Nat.gcd_dvd_left _ _) (Nat.coprime_one_right _)
    · left
      by_contra clean
      obtain ⟨d,hd,lim,di,_⟩ := edge r (by omega) i lt (by unfold K at late; omega) iso clean
      exact test d hd lim di (Nat.coprime_one_right d)
  have room := subcost R (by omega)
  have nf : N ≤ R*F.card := by rw [Nat.add_mul,one_mul] at big; omega
  obtain ⟨V,more,rich⟩ := hS N (by omega) (Or.inr ⟨F,nf,fun i hi =>
    ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩⟩)
  have spent : (∑ r ∈ range S, (V r).card) ≤ ∑ r ∈ range S, (E r).card := by
    apply sum_le_sum
    intro r hr
    apply card_le_card
    intro i hi
    obtain ⟨late,lt,div,test⟩ := rich r (mem_range.mp hr) i hi
    unfold K at late
    obtain ⟨ci,free⟩ := blocked ha.1 one hm no (by omega : k ≤ i) (by omega) div
    by_contra clean
    obtain ⟨d,hd,lim,di,du⟩ := edge r (by have := mem_range.mp hr; omega) i lt
      (by omega) ci clean
    exact test d hd lim di (Nat.Coprime.of_dvd_left du free)
  exact more.not_ge (spent.trans (subcost S (by omega)))

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1.H2 := by
  intro h₁ h₂ m hm _ k
  exact frequent h₁ h₂ FourCoprime.lexicographically_least hm k

end OMA.R_oeis_a354717_R1_H2_R3
