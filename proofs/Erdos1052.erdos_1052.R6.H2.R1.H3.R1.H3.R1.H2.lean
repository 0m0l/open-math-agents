import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1_H3_R1
/- References:
L. E. Dickson, Finiteness of the Odd Perfect and Primitive Abundant Numbers with n Distinct Prime Factors, 1913, https://doi.org/10.2307/2370405
M. V. Subbarao and L. J. Warren, Unitary Perfect Numbers, Theorem 4, 1966, https://doi.org/10.4153/CMB-1966-018-4
Lean tuple lemma adapted from reductions/Erdos1052.erdos_1052.R2.H2.R6.H2.R2.lean.
-/
import Mathlib.Order.WellQuasiOrder

open scoped BigOperators

/-- On positive tuples of fixed length, an exact product of abundancy factors
is an antichain in the coordinatewise order. Dickson's lemma makes it finite. -/
private lemma finite_product_level (n : ℕ) (t : ℚ) :
    {x : Fin n → ℕ | (∀ i, 0 < x i) ∧ (∏ i, (1 + 1 / (x i : ℚ))) = t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  obtain ⟨hxpos, hxprod⟩ := hx
  obtain ⟨_, hyprod⟩ := hy
  have hstrict : ∃ i, x i < y i := by
    by_contra! h
    exact hne (le_antisymm hle h)
  obtain ⟨j, hj⟩ := hstrict
  have hlt : (∏ i, (1 + 1 / (y i : ℚ))) < ∏ i, (1 + 1 / (x i : ℚ)) := by
    apply Finset.prod_lt_prod
    · intro i hi
      positivity
    · intro i hi
      have hpos : 0 < (x i : ℚ) := by exact_mod_cast hxpos i
      have hxy : (x i : ℚ) ≤ (y i : ℚ) := by exact_mod_cast hle i
      linarith [one_div_le_one_div_of_le hpos hxy]
    · have hpos : 0 < (x j : ℚ) := by exact_mod_cast hxpos j
      have hxy : (x j : ℚ) < (y j : ℚ) := by exact_mod_cast hj
      exact ⟨j, Finset.mem_univ _, by linarith [one_div_lt_one_div_of_lt hpos hxy]⟩
  rw [hxprod, hyprod] at hlt
  exact lt_irrefl _ hlt

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1_H3_R1.H2 := by
  classical
  intro a ha _
  let values (k : ℕ) := (fun x : Fin k → ℕ => ∏ i, x i) ''
    {x | (∀ i, 0 < x i) ∧ (∏ i, (1 + 1 / (x i : ℚ))) = 2}
  have hfinite (k : ℕ) : (values k).Finite := (finite_product_level k 2).image _
  refine ((Set.finite_Iic (a + 2)).biUnion (t := values) (fun k _ => hfinite k)).subset ?_
  rintro n ⟨hn, h3dvd, haeq, _, _, _, _, _, _, hweight, hbalance⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra hnot
    have hz : padicValNat 2 n = 0 :=
      padicValNat.eq_zero_of_not_dvd fun hd =>
        hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0⟩)
    omega
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn0⟩⟩
  have hcard : n.primeFactors.card ≤ a + 2 := by
    have h := Finset.card_erase_add_one h2mem
    omega
  refine Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, hcard, ?_⟩
  let e := (n.primeFactors.orderIsoOfFin rfl).toEquiv
  let x := fun i => (e i : ℕ) ^ n.factorization (e i)
  have reindex {α : Type} [CommMonoid α] (f : ℕ → α) :
      (∏ i, f (e i)) = ∏ p ∈ n.primeFactors, f p :=
    (e.prod_comp (fun p : n.primeFactors => f p)).trans (Finset.prod_coe_sort _ f)
  refine ⟨x, ⟨fun i => pow_pos (Nat.prime_of_mem_primeFactors (e i).property).pos _, ?_⟩, ?_⟩
  · change (∏ i, (1 + 1 / (((e i : ℕ) ^ n.factorization (e i) : ℕ) : ℚ))) = 2
    simp only [Nat.cast_pow]
    let f (p : ℕ) : ℚ := 1 + 1 / ((p : ℚ) ^ n.factorization p)
    change (∏ i, f (e i)) = 2
    rw [reindex f, ← Finset.mul_prod_erase n.primeFactors f h2mem,
      ← Finset.mul_prod_erase (n.primeFactors.erase 2) f h3mem]
    have hf2 : n.factorization 2 = a := (Nat.factorization_def n Nat.prime_two).trans haeq
    simpa only [f, hf2, Nat.cast_ofNat, one_div, mul_assoc] using hbalance
  · exact (reindex (fun p => p ^ n.factorization p)).trans
      (Nat.prod_primeFactors_pow_factorization hn0).symm
