import OMAStatements.S_oeis_a095258

-- Reduction oeis-a095258.R1 of A095258: a(n+1) is the smallest divisor of (2 + sum of first n terms) but not occurring earlier; a(1) = 1.
-- Credit: @survexman
-- Ported from the merged sibling reduction oeis-a095259.R1 (same two steps, stated for A095258 itself).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a095258_R1

open Finset OMA.S_oeis_a095258

/-- Prime powers: the quotient test for `p^e` succeeds at arbitrarily late steps. -/
def H1 : Prop := ∀ prime exponent bound : ℕ, prime.Prime → 0 < exponent →
  ∃ index ≥ bound,
    let term := a (index+1)
    prime^exponent / (prime^exponent).gcd term ∣ (2 + (prefixList index).sum) / term + 1

/-- Coprime coupling: two coprime moduli that both divide some terms divide many shifted sums
at the same time. -/
def H2 : Prop := ∀ left right : ℕ, 1 < left → 1 < right → left.Coprime right →
  (∃ index, left ∣ a (index+1)) → (∃ index, right ∣ a (index+1)) →
  ∃ horizon : ℕ, left*right ≤ ((Finset.range horizon).filter fun index =>
    left ∣ 2 + (prefixList index).sum ∧ right ∣ 2 + (prefixList index).sum).card

theorem prefix_snoc (index : ℕ) :
    prefixList (index+1) = prefixList index ++ [a (index+1)] := by
  cases index with
  | zero => rfl
  | succ index => simp [a, prefixList]

private theorem greedy (index : ℕ) :
    0 < a (index+1) ∧ a (index+1) ∉ prefixList index ∧
    a (index+1) ∣ 2 + (prefixList index).sum ∧
    ∀ value : ℕ, 0 < value → value ∉ prefixList index → value ∣ 2 + (prefixList index).sum →
      a (index+1) ≤ value := by
  cases index with
  | zero => simp [a, prefixList]; exact fun _ positive _ => positive
  | succ index =>
    let previous := prefixList (index+1)
    let choices : Set ℕ := {value | 1 ≤ value ∧ value ∉ previous ∧ value ∣ 2 + previous.sum}
    have existsChoice : choices.Nonempty := by
      refine ⟨2+previous.sum, by omega, ?_, dvd_rfl⟩
      intro member
      have := List.le_sum_of_mem member
      omega
    have selected : a (index+1+1) = sInf choices := by simp [a, prefixList, choices, previous]
    rw [selected]
    obtain ⟨positive, fresh, divides⟩ := Nat.sInf_mem existsChoice
    exact ⟨positive, fresh, divides, fun value pos unused divisor => Nat.sInf_le ⟨pos, unused, divisor⟩⟩

theorem in_prefix {value : ℕ} (horizon : ℕ) :
    value ∈ prefixList horizon ↔ ∃ index < horizon, a (index+1) = value := by
  induction horizon with
  | zero => simp [prefixList]
  | succ horizon ih =>
    rw [prefix_snoc, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨index, before, equal⟩ | equal)
      · exact ⟨index, by omega, equal⟩
      · exact ⟨horizon, by omega, equal.symm⟩
    · rintro ⟨index, before, equal⟩
      by_cases last : index = horizon
      · exact Or.inr (last ▸ equal.symm)
      · exact Or.inl ⟨index, by omega, equal⟩

private theorem distinct_terms : Function.Injective fun index : ℕ => a (index+1) := by
  intro first second equal
  rcases lt_trichotomy first second with lower | same | higher
  · exact False.elim ((greedy second).2.1 ((in_prefix second).2 ⟨first, lower, equal⟩))
  · exact same
  · exact False.elim ((greedy first).2.1 ((in_prefix first).2 ⟨second, higher, equal.symm⟩))

theorem missing_hits {value horizon : ℕ} (positive : 0 < value) (absent : value ∉ prefixList horizon) :
    ((Finset.range horizon).filter fun index => value ∣ 2 + (prefixList index).sum).card < value := by
  let hits := (Finset.range horizon).filter fun index => value ∣ 2 + (prefixList index).sum
  have maps : Set.MapsTo (fun index => a (index+1)) (hits : Set ℕ) (Finset.Ico 1 value : Finset ℕ) := by
    intro index belongs
    obtain ⟨indexMem, divides⟩ := Finset.mem_filter.mp belongs
    have before := Finset.mem_range.mp indexMem
    have absentEarlier : value ∉ prefixList index := by
      intro member
      obtain ⟨previous, older, found⟩ := (in_prefix index).1 member
      exact absent ((in_prefix horizon).2 ⟨previous, lt_trans older before, found⟩)
    have bound := (greedy index).2.2.2 value positive absentEarlier divides
    have notEqual : a (index+1) ≠ value := fun found => absent ((in_prefix horizon).2 ⟨index, before, found⟩)
    exact Finset.mem_Ico.mpr ⟨(greedy index).1, lt_of_le_of_ne bound notEqual⟩
  have count := Finset.card_le_card_of_injOn (fun index => a (index+1)) maps distinct_terms.injOn
  change hits.card < value
  rw [Nat.card_Ico] at count
  omega

theorem shifted_sum_step (index : ℕ) :
    2 + (prefixList (index+1)).sum =
      a (index+1) * ((2+(prefixList index).sum) / a (index+1) + 1) := by
  rw [prefix_snoc, List.sum_append, Nat.mul_add, Nat.mul_div_cancel' (greedy index).2.2.1]
  simp [add_assoc]

theorem quotient_test {modulus : ℕ} (positive : 0 < modulus) (index : ℕ) :
    modulus ∣ 2+(prefixList (index+1)).sum ↔
    modulus / modulus.gcd (a (index+1)) ∣ (2+(prefixList index).sum) / a (index+1) + 1 := by
  rw [shifted_sum_step, ← Nat.dvd_gcd_mul_iff_dvd_mul]
  let common := modulus.gcd (a (index+1))
  let factor := (2+(prefixList index).sum) / a (index+1) + 1
  change modulus ∣ common * factor ↔ modulus / common ∣ factor
  have split : common * (modulus/common) = modulus := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  calc
    modulus ∣ common * factor ↔ common * (modulus/common) ∣ common * factor := by rw [split]
    _ ↔ _ := Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_left _ positive)

private theorem arbitrarily_many (query : ℕ → Prop) [DecidablePred query]
    (cofinal : ∀ bound : ℕ, ∃ index ≥ bound, query index) (amount : ℕ) :
    ∃ horizon : ℕ, amount ≤ ((Finset.range horizon).filter query).card := by
  induction amount with
  | zero => exact ⟨0, by simp⟩
  | succ amount ih =>
    obtain ⟨bound, enough⟩ := ih
    obtain ⟨index, beyond, hit⟩ := cofinal bound
    let previous := (Finset.range bound).filter query
    have fresh : index ∉ previous := fun mem => (not_lt_of_ge beyond) (mem_range.mp (mem_filter.mp mem).1)
    have within : insert index previous ⊆ (Finset.range (index+1)).filter query := by
      intro item member
      rcases mem_insert.mp member with rfl | old
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega), hit⟩
      · obtain ⟨bounded, yes⟩ := mem_filter.mp old
        have := mem_range.mp bounded
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), yes⟩
    have larger := Finset.card_le_card within
    rw [Finset.card_insert_of_notMem fresh] at larger
    change amount ≤ previous.card at enough
    exact ⟨index+1, by omega⟩

theorem occurs_of_hits {value horizon : ℕ} (positive : 0 < value)
    (many : value ≤ ((Finset.range horizon).filter fun index => value ∣ 2+(prefixList index).sum).card) :
    ∃ index < horizon, a (index+1) = value := by
  apply (in_prefix horizon).1
  by_contra absent
  exact (not_le_of_gt (missing_hits positive absent)) many

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095258.main := by
  intro powers coupled
  have cover : ∀ value : ℕ, 0 < value → ∃ index, a (index+1) = value := by
    apply Nat.recOnPosPrimePosCoprime
    · intro prime exponent hp he positive
      have cofinal : ∀ bound : ℕ, ∃ index ≥ bound, prime^exponent ∣ 2+(prefixList index).sum := by
        intro bound
        obtain ⟨index, beyond, test⟩ := powers prime exponent bound hp he
        exact ⟨index+1, by omega, (quotient_test positive index).2 test⟩
      obtain ⟨horizon, enough⟩ := arbitrarily_many _ cofinal (prime^exponent)
      obtain ⟨index, _, found⟩ := occurs_of_hits positive enough
      exact ⟨index, found⟩
    · intro impossible; omega
    · exact fun _ => ⟨0, rfl⟩
    · intro left right hl hr coprime leftSeen rightSeen positive
      obtain ⟨first, foundLeft⟩ := leftSeen (by omega)
      obtain ⟨second, foundRight⟩ := rightSeen (by omega)
      obtain ⟨horizon, enough⟩ := coupled left right hl hr coprime
        ⟨first, by rw [foundLeft]⟩ ⟨second, by rw [foundRight]⟩
      have combined : ((Finset.range horizon).filter fun index => left ∣ 2+(prefixList index).sum ∧
          right ∣ 2+(prefixList index).sum) ⊆
          (Finset.range horizon).filter fun index => left*right ∣ 2+(prefixList index).sum := by
        intro index member
        obtain ⟨bounded, firstDivides, secondDivides⟩ := mem_filter.mp member
        exact mem_filter.mpr ⟨bounded, coprime.mul_dvd_of_dvd_of_dvd firstDivides secondDivides⟩
      obtain ⟨index, _, found⟩ := occurs_of_hits positive (enough.trans (Finset.card_le_card combined))
      exact ⟨index, found⟩
  intro m hm
  obtain ⟨index, found⟩ := cover m (by omega)
  refine ⟨index+1, ⟨by omega, found⟩, ?_⟩
  rintro n ⟨hn, equal⟩
  obtain ⟨pred, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact congrArg Nat.succ (distinct_terms (equal.trans found.symm))

end OMA.R_oeis_a095258_R1
