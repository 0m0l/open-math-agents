import OMAStatements.S_oeis_a338441

/-!
One may start a new infinite tail at a cut between coprime terms.
A sufficiently late cut avoiding a prescribed finite set of primes
therefore forces the appearance of each fixed squarefree value.
-/

namespace OMA.R_oeis_a338441_R1

open OMA.S_oeis_a338441

/-- An arbitrary squarefree first term can be extended with all later
terms above an arbitrary bound. -/
def H1 : Prop :=
  ∀ m B : ℕ, Squarefree m → ∃ g : ℕ → ℕ, Valid g ∧ g 0 = m ∧ ∀ j, B < g (j+1)

/-- At a coprime cut, the next value is no larger than any unused
squarefree candidate coprime to the term preceding the cut. -/
def H2 : Prop :=
  (∀ m B : ℕ, Squarefree m → ∃ g : ℕ → ℕ, Valid g ∧ g 0 = m ∧ ∀ j, B < g (j+1)) →
  ∀ f : ℕ → ℕ, IsLexMin f → ∀ i m : ℕ, (f i).Coprime (f (i+1)) →
    (f i).Coprime m → Squarefree m → (∀ j, j ≤ i → f j ≠ m) → f (i+1) ≤ m

/-- Recurrence problem. Find arbitrarily late cuts whose preceding
term has no small prime factor. -/
def H3 : Prop :=
  ∀ f : ℕ → ℕ, IsLexMin f → ∀ N : ℕ, ∃ i : ℕ, N < i ∧
    (f i).Coprime (f (i+1)) ∧ ∀ p : ℕ, p.Prime → p ∣ f i → N < p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a338441.main := by
  intro extend greedy cuts f hf
  ext m
  constructor
  · rintro ⟨i,rfl⟩
    exact hf.1.2.1 i
  intro hm
  change Squarefree m at hm
  by_contra miss
  have large : ∃ N : ℕ, ∀ j, N < j → m < f j := by
    have fin := (Set.finite_Iic m).preimage hf.1.1.injOn
    obtain ⟨N,hN⟩ := fin.bddAbove
    exact ⟨N,fun j hj => lt_of_not_ge (fun h => hj.not_ge (hN (show j ∈ f ⁻¹' Set.Iic m from h)))⟩
  obtain ⟨N,hN⟩ := large
  obtain ⟨i,hi,cut,rough⟩ := cuts f hf (N+m)
  have co : (f i).Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra ne
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd ne
    have h := rough p hp (dvd_trans dv (Nat.gcd_dvd_left _ _))
    have l := Nat.le_of_dvd (Nat.pos_of_ne_zero hm.ne_zero)
      (dvd_trans dv (Nat.gcd_dvd_right _ _))
    omega
  exact (hN (i+1) (by omega)).not_ge
    (greedy extend f hf i m cut co hm (fun j _ eq => miss ⟨j,eq⟩))

end OMA.R_oeis_a338441_R1
