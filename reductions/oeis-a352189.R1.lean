import OMAStatements.S_oeis_a352189

open OMA.S_oeis_a352189

namespace OMA.R_oeis_a352189_R1

/-- A greedy sequence exists, has no repetitions, and contains the primes in increasing order. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, Greedy a ∧ Function.Injective a ∧
    (∀ p : ℕ, p.Prime → ∃ i, a i = p) ∧
    ∀ p q i j : ℕ, p.Prime → q.Prime → p < q → a i = p → a j = q → i < j

/-- Every appearing composite is followed by a smaller prime. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Greedy a → ∀ m i : ℕ, 1 < m → ¬m.Prime → a i = m →
    ∃ p j : ℕ, p.Prime ∧ p < m ∧ a j = p ∧ i < j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352189.main := by
  rintro ⟨a, ha, hinj, happears, horder⟩ hcomposite
  refine ⟨a, ha, fun m hm => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi, hrecord⟩
    by_contra! h
    obtain ⟨p, j, hp, hpm, hj, hij⟩ := hcomposite a ha m i (by omega) h.2 hi
    exact (Nat.not_lt_of_ge hij.le) (hrecord p hp.pos hpm j hj)
  · rintro (rfl | hp)
    · exact ⟨0, ha.1, fun k hk hkle => by omega⟩
    obtain ⟨i, hi⟩ := happears m hp
    refine ⟨i, hi, fun k hk hkm j hj => ?_⟩
    rcases eq_or_ne k 1 with rfl | hk1
    · have hzero : j = 0 := hinj (hj.trans ha.1.symm)
      have hine : i ≠ 0 := fun he => hp.ne_one (hi.symm.trans (he ▸ ha.1))
      omega
    by_cases hkp : k.Prime
    · exact horder k m j i hkp hp hkm hj hi
    · obtain ⟨p, t, hpp, hpk, ht, hjt⟩ := hcomposite a ha k j (by omega) hkp hj
      exact hjt.trans (horder p m t i hpp hp (hpk.trans hkm) ht hi)

end OMA.R_oeis_a352189_R1
