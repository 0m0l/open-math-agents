import OMAReductions.R_oeis_a359337_R1
import Mathlib.Tactic

/-!
For A359337, first freeze all primes except the last. The new coefficient
array has the form f s = c + shift s u. Before finding the next prime,
discard any position beaten by a fixed competitor for every shift.
Different competitors may have different witnessing shifts in the
definition of live. Thus this test does not need any maximizer as input.

The curvature estimate only concerns surviving endpoints. It is uniform
in the shift, even composite shifts. Arithmetic enters separately, as a
prime in an open interval whenever adjacent slopes cancel.
-/

namespace OMA.R_oeis_a359337_R1_H1_R1
open Polynomial

private theorem screened_unique (f : ℕ → ℕ → ℕ) (p : ℕ)
    (live : ℕ → Prop)
    (screen : ∀ j, (∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, f s i ≤ f s j) → live j)
    (bend : ∀ j k : ℕ, j % 2 = k % 2 → j + 4 ≤ k → live j → live k →
      ∀ s : ℕ, f s j + f s k < f s (j+2) + f s (k-2))
    (edge : ∀ j : ℕ, live j → live (j+2) → f p j ≠ f p (j+2))
    (j k : ℕ) (hp : j % 2 = k % 2)
    (hj : ∀ i : ℕ, i % 2 = j % 2 → f p i ≤ f p j)
    (hk : ∀ i : ℕ, i % 2 = k % 2 → f p i ≤ f p k) : j = k := by
  have lj := screen j (fun i h => ⟨p, hj i h⟩)
  have lk := screen k (fun i h => ⟨p, hk i h⟩)
  have he := le_antisymm (hk j hp) (hj k hp.symm)
  have close : ∀ a b : ℕ, a % 2 = b % 2 → live a → live b →
      (∀ i : ℕ, i % 2 = a % 2 → f p i ≤ f p a) →
      (∀ i : ℕ, i % 2 = b % 2 → f p i ≤ f p b) → b < a+4 := by
    intro a b hab ha hb ma mb
    by_contra h
    have h₁ := bend a b hab (by omega) ha hb p
    exact (not_lt_of_ge (Nat.add_le_add (ma (a+2) (by omega)) (mb (b-2) (by omega)))) h₁
  have hleft := close j k hp lj lk hj hk
  have hright := close k j hp.symm lk lj hk hj
  rcases (show j = k ∨ k = j+2 ∨ j = k+2 by omega) with eq | eq | eq
  · exact eq
  · subst k
    exact (edge j lj lk he).elim
  · subst j
    exact (edge k lk lj he.symm).elim

private theorem parity_peak (b : ℕ[X]) (j : ℕ) :
    ∃ k : ℕ, k % 2 = j % 2 ∧ ∀ i : ℕ, i % 2 = j % 2 → b.coeff i ≤ b.coeff k := by
  let S := (insert j b.support).filter (fun i => i % 2 = j % 2)
  have mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image S b.coeff ⟨j, mem⟩
  refine ⟨k, (Finset.mem_filter.mp hk).2, ?_⟩
  intro i hi
  by_cases h : b.coeff i = 0
  · rw [h]; exact Nat.zero_le _
  · exact hmax i (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
      (Polynomial.mem_support_iff.mpr h), hi⟩)

/-- Moving two separated surviving endpoints one parity step inward
strictly increases their sum, uniformly over the translated summand. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let u : ℕ[X] := ∏ k ∈ Finset.range m,
      ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i
    let c := u * (∑ i ∈ Finset.range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)
    let f := fun (s j : ℕ) => c.coeff j + (u * X^s).coeff j
    let live := fun j => ∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, f s i ≤ f s j
    ∀ j k : ℕ, j % 2 = k % 2 → j + 4 ≤ k → live j → live k →
      ∀ s : ℕ, f s j + f s k < f s (j+2) + f s (k-2)

/-- At a surviving edge, a prime shift cancelling the old slope must
skip at least one prime. No maximality of either endpoint is assumed. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let u : ℕ[X] := ∏ k ∈ Finset.range m,
      ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i
    let c := u * (∑ i ∈ Finset.range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)
    let f := fun (s j : ℕ) => c.coeff j + (u * X^s).coeff j
    let live := fun j => ∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, f s i ≤ f s j
    ∀ j : ℕ, live j → live (j+2) →
      ∀ q : ℕ, Nat.Prime q → Nat.nth Nat.Prime (m+1) < q →
        c.coeff j + (u * X^q).coeff j = c.coeff (j+2) + (u * X^q).coeff (j+2) →
          ∃ r : ℕ, Nat.Prime r ∧ Nat.nth Nat.Prime (m+1) < r ∧ r < q

/-- The prime obstruction is exact under the curvature hypothesis.
Any surviving flat edge then attains the maximum of its parity. -/
theorem obstruction_necessary : H1 → OMA.R_oeis_a359337_R1.H1 → H2 := by
  intro curvature unique m hm
  let u : ℕ[X] := ∏ k ∈ Finset.range m,
      ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i
  let c := u * (∑ i ∈ Finset.range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)
  let f := fun (s j : ℕ) => c.coeff j + (u * X^s).coeff j
  let live := fun j => ∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, f s i ≤ f s j
  change ∀ j : ℕ, live j → live (j+2) → ∀ q : ℕ, Nat.Prime q →
      Nat.nth Nat.Prime (m+1) < q → f q j = f q (j+2) →
      ∃ r : ℕ, Nat.Prime r ∧ Nat.nth Nat.Prime (m+1) < r ∧ r < q
  intro j hj hj' q hq hprev tie
  let p := Nat.nth Nat.Prime (m+2)
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have step : Nat.nth Nat.Prime (m+1) < p :=
    Nat.nth_strictMono hinf (Nat.lt_succ_self (m+1))
  by_cases lt : p < q
  · exact ⟨p, Nat.nth_mem_of_infinite hinf (m+2), step, lt⟩
  have eq : q = p := le_antisymm (le_of_not_gt lt) (le_of_not_gt (fun h =>
    (not_lt_of_ge (Nat.le_nth_of_lt_nth_succ (k := m+1) h hq)) hprev))
  subst q
  change f p j = f p (j+2) at tie
  obtain ⟨k,hk,top⟩ := parity_peak (c + u * X^p) j
  simp only [Polynomial.coeff_add] at top
  change ∀ i : ℕ, i % 2 = j % 2 → f p i ≤ f p k at top
  have lk : live k := fun i hi => ⟨p, top i (hi.trans hk)⟩
  have bound : f p k ≤ f p j := by
    rcases (show j+4 ≤ k ∨ k+2 ≤ j ∨ k = j ∨ k = j+2 by omega) with h|h|h|h
    · have strict : f p j + f p k < f p (j+2) + f p (k-2) :=
        curvature m hm j k hk.symm h hj lk p
      have aux := top (k-2) (by omega)
      omega
    · have strict : f p k + f p (j+2) < f p (k+2) + f p (j+2-2) :=
        curvature m hm k (j+2) (by omega) (by omega) lk hj' p
      have aux := top (k+2) (by omega)
      rw [Nat.add_sub_cancel] at strict
      omega
    · rw [h]
    · rw [h, tie]
  have splitLast : (∏ k ∈ Finset.range (m+1),
        ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i) =
        c + u * X^p := by
      rw [Finset.prod_range_succ, Finset.sum_range_succ _ (m+2), mul_add]
  have uniq := unique (m+1) (by omega) j (j+2) (by omega)
  simp only [splitLast, Polynomial.coeff_add] at uniq
  have absurdEq := uniq (fun i hi => le_trans (top i hi) bound)
    (fun i hi => le_trans (top i (by omega)) (le_trans bound (le_of_eq tie)))
  omega

theorem main : H1 → H2 → OMA.R_oeis_a359337_R1.H1 := by
  intro curvature skip n hn j k hp hj hk
  cases n with
  | zero => omega
  | succ m =>
    have hm : 4 ≤ m := by omega
    let u : ℕ[X] := ∏ k ∈ Finset.range m,
      ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i
    let c := u * (∑ i ∈ Finset.range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)
    let f := fun (s j : ℕ) => c.coeff j + (u * X^s).coeff j
    let live := fun j => ∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, f s i ≤ f s j
    let p := Nat.nth Nat.Prime (m+2)
    have splitLast : (∏ k ∈ Finset.range (m+1),
        ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i) =
        c + u * X^p := by
      rw [Finset.prod_range_succ, Finset.sum_range_succ _ (m+2), mul_add]
    have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
    have prime : Nat.Prime p := Nat.nth_mem_of_infinite hinf (m+2)
    have step : Nat.nth Nat.Prime (m+1) < p :=
      Nat.nth_strictMono hinf (Nat.lt_succ_self (m+1))
    have edge : ∀ a, live a → live (a+2) → f p a ≠ f p (a+2) := by
      intro a ha hb eq
      obtain ⟨r, hr, lo, hi⟩ := skip m hm a ha hb p prime step eq
      exact (not_lt_of_ge (Nat.le_nth_of_lt_nth_succ (k := m+1) hi hr)) lo
    simp only [splitLast, Polynomial.coeff_add] at hj hk
    exact screened_unique f p live (fun _ h => h) (curvature m hm) edge j k hp hj hk

end OMA.R_oeis_a359337_R1_H1_R1
