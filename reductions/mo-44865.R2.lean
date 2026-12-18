import OMAStatements.S_mo_44865

-- Credit: @bigdegenenergy

namespace OMA.R_mo_44865_R2

open OMA.S_mo_44865 (d p IsFullyComposite IsLargelyComposite)

private lemma two_mul_le_product {m : ℕ} (hm : 2 < m) (heven : 2 ∣ m) :
    2 * m ≤ p m := by
  have hm0 : m ≠ 0 := by omega
  have hsub : ({2, m} : Finset ℕ) ⊆ m.divisors := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk | hk
    · subst k
      exact Nat.mem_divisors.mpr ⟨heven, hm0⟩
    · subst k
      exact Nat.mem_divisors_self m hm0
  have hprod : (∏ k ∈ ({2, m} : Finset ℕ), k) ≤ p m :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun k _ => Nat.zero_le k)
      (fun _ hk _ => Nat.pos_of_mem_divisors hk)
  simpa [show (2 : ℕ) ≠ m by omega] using hprod

/-- The two record conditions agree at every prime. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Prime → (IsFullyComposite n ↔ IsLargelyComposite n)

/-- The remaining case: the two record conditions agree at every composite integer. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → (IsFullyComposite n ↔ IsLargelyComposite n)

/-- Both conditions hold at 2 and 3, and neither holds at any other prime. -/
theorem prime_case : H1 := by
  intro n hn
  have hn2 := hn.two_le
  by_cases hsmall : n ≤ 3
  · have hfc : IsFullyComposite n := by
      intro m hm hmn
      interval_cases n <;> interval_cases m <;> decide
    have hlc : IsLargelyComposite n := by
      intro m hm hmn
      interval_cases n <;> interval_cases m <;> decide
    exact ⟨fun _ => hlc, fun _ => hfc⟩
  · have hodd : n % 2 = 1 := hn.eq_two_or_odd.resolve_left (by omega)
    have hn5 : 5 ≤ n := by omega
    have hne : (1 : ℕ) ≠ n := by omega
    have hdn : d n = 2 := by simp [d, hn.divisors, hne]
    have hpn : p n = n := by simp [p, hn.divisors, hne]
    have hnotlc : ¬ IsLargelyComposite n := by
      intro hlc
      have hle := hlc 4 (by omega) (by omega)
      have hd4 : d 4 = 3 := by decide
      omega
    have hnotfc : ¬ IsFullyComposite n := by
      intro hfc
      have heven : 2 ∣ n - 1 := by omega
      have hle := hfc (n - 1) (by omega) (by omega)
      have hlower := two_mul_le_product (m := n - 1) (by omega) heven
      omega
    exact ⟨fun h => (hnotfc h).elim, fun h => (hnotlc h).elim⟩

/-- Apart from 1, every positive integer is covered by exactly one of the two cases. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_44865.main := by
  intro h1 h2 n hn
  by_cases hone : n = 1
  · subst n
    have hfc : IsFullyComposite 1 := by
      intro m hm hlt
      omega
    have hlc : IsLargelyComposite 1 := by
      intro m hm hlt
      omega
    exact ⟨fun _ => hlc, fun _ => hfc⟩
  · by_cases hprime : n.Prime
    · exact h1 n hprime
    · exact h2 n (by omega) hprime

end OMA.R_mo_44865_R2
