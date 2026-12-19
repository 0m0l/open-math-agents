import OMAStatements.S_oeis_a357993

-- Credit: @treybeathard-jpg
-- The earlier R1 of @thehalvo derives conditions on the schedule of low
-- weights before the proposed deadline. Here a bound from independent
-- dyadic sweeps instead restricts the interval *after* a missed deadline.
namespace OMA.R_oeis_a357993_R2
open OMA.S_oeis_a357993

/-- For the positive sequence with the prescribed unused ranks, every
large power 2^e occurs by 2^e plus an explicit polynomial in e. The
finite exceptional exponents share a single explicit cutoff. -/
def H1 : Prop := ∃ a : ℕ → ℕ, a 1 = 1 ∧ (∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
     unusedBelow a n (a (n+1))+1 = (Nat.digits 2 (a n)).sum) ∧
  ∀ e : ℕ, 2 < e → ∃ i : ℕ, 0 < i ∧ a i = 2^e ∧ i ≤ (if 66 ≤ e then 2^e+16*(e+3)^6+(e+1)*(e+2)
       else 2^66+16*(66+3)^6+(66+1)*(66+2)+1)

/-- Within the possible late window, an as-yet unused power never has
the rank requested by the preceding term. For large e this tests at
most a polynomial number of indices. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 1 = 1 → (∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
     unusedBelow a n (a (n+1))+1 = (Nat.digits 2 (a n)).sum) →
  ∀ e n : ℕ, 2 < e → 0 < n → 2^e+2*e ≤ n+1 → n+1 ≤ (if 66 ≤ e then 2^e+16*(e+3)^6+(e+1)*(e+2)
       else 2^66+16*(66+3)^6+(66+1)*(66+2)+1) →
    Unused a n (2^e) → unusedBelow a n (2^e)+1 ≠ (Nat.digits 2 (a n)).sum

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357993.main := by
  rintro ⟨a,first,rule,window⟩ excluded
  refine ⟨a,first,rule,?_⟩
  intro e he
  obtain ⟨i,hp,hai,hu⟩ := window e he
  refine ⟨i,hp,hai,?_⟩
  by_contra! hlate
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hn : 0 < n := by omega
  obtain ⟨hnew,hrank⟩ := rule n hn
  rw [hai] at hnew hrank
  exact excluded a first rule e n he hn hlate hu hnew hrank

end OMA.R_oeis_a357993_R2
