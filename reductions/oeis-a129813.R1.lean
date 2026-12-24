import OMAStatements.S_oeis_a129813

-- Reduction oeis-a129813.R1 of A129813: Lesser of consecutive prime pairs whose last digits differ by 8.
-- Splits the conjecture into:
--   H1: the Twin Prime Conjecture (infinitely many twin primes p, p + 2), and
--   H2: twin primes ending in 9 have lower asymptotic density at least 1/4 among all twin primes
--       (conjecturally 1/3, equidistributed across the three admissible classes 1, 7, 9 mod 10).

namespace OMA.R_oeis_a129813_R1

private lemma twin_mod_ten_mem {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) (hmod : p % 10 = 9) :
    ∃ q : ℕ, OMA.S_oeis_a129813.ConsecutivePrimes p q ∧
      OMA.S_oeis_a129813.LastDigitsDifferBy 8 p q := by
  refine ⟨p + 2, ⟨hp, hp2, by omega, ?_⟩, ?_⟩
  · intro r hpr hrp2 hr
    have hr_eq : r = p + 1 := by omega
    subst hr_eq
    have heven : 2 ∣ p + 1 := by omega
    rcases (Nat.dvd_prime hr).mp heven with h2 | h2
    · omega
    · omega
  · unfold OMA.S_oeis_a129813.LastDigitsDifferBy
    have h1 : (p : ℤ) % 10 = 9 := by omega
    have h2 : ((p + 2 : ℕ) : ℤ) % 10 = 1 := by omega
    rw [h1, h2]
    rfl

private lemma twin_mod_ten_infinite
    (h1 : {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite)
    (h2 : ∃ X : ℕ, ∀ x ≥ X,
      ((Finset.range x).filter (fun p => p.Prime ∧ (p + 2).Prime)).card ≤
      4 * ((Finset.range x).filter (fun p => p.Prime ∧ (p + 2).Prime ∧ p % 10 = 9)).card) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ p % 10 = 9}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  rcases h2 with ⟨X, hX⟩
  let F : Finset ℕ := hfin.toFinset
  rcases h1.exists_subset_card_eq (4 * F.card + 1) with ⟨G, hGsub, hGcard⟩
  let x : ℕ := max X (G.sup id + 1)
  have hxX : x ≥ X := le_max_left _ _
  have hG_le : G.card ≤ ((Finset.range x).filter (fun p => p.Prime ∧ (p + 2).Prime)).card := by
    apply Finset.card_le_card
    intro p hpG
    rw [Finset.mem_filter, Finset.mem_range]
    have hpS : p ∈ {p : ℕ | p.Prime ∧ (p + 2).Prime} := hGsub hpG
    have hp_le : p ≤ G.sup id := Finset.le_sup (f := id) hpG
    exact ⟨lt_of_le_of_lt hp_le (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), hpS⟩
  have hF_le : ((Finset.range x).filter (fun p => p.Prime ∧ (p + 2).Prime ∧ p % 10 = 9)).card ≤ F.card := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hfin.mem_toFinset.mpr hp.2
  have hbound := hX x hxX
  omega

def H1 : Prop :=
  {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite

def H2 : Prop :=
  ∃ X : ℕ, ∀ x ≥ X,
    ((Finset.range x).filter (fun p => p.Prime ∧ (p + 2).Prime)).card ≤
    4 * ((Finset.range x).filter (fun p => p.Prime ∧ (p + 2).Prime ∧ p % 10 = 9)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129813.main := by
  intro h1 h2
  have hinf := twin_mod_ten_infinite h1 h2
  exact hinf.mono (fun p hp => twin_mod_ten_mem hp.1 hp.2.1 hp.2.2)

end OMA.R_oeis_a129813_R1
