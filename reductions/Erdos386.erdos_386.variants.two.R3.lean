import FormalConjectures.ErdosProblems.«386»
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos386_erdos_386_variants_two_R3

open Nat Filter
open scoped BigOperators

private lemma squarefree_prime_index_prod (s : Finset ℕ) :
    Squarefree (∏ i ∈ s, nth Nat.Prime i) := by
  have hinj : Function.Injective (nth Nat.Prime) :=
    (nth_strictMono infinite_setOfPred_prime).injective
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (Nat.squarefree_mul (Nat.Coprime.prod_right ?_)).2
      ⟨(Nat.prime_iff.mp (Nat.prime_nth_prime a)).squarefree, ih⟩
    intro b hb
    exact (Nat.coprime_primes (Nat.prime_nth_prime a) (Nat.prime_nth_prime b)).2
      (fun h => ha (hinj h ▸ hb))

private lemma four_dvd_choose_of_residue {n : ℕ} (h : n % 8 = 0 ∨ n % 8 = 1) :
    4 ∣ n.choose 2 := by
  have hd : 8 ∣ n * (n - 1) := by
    rcases h with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega : (n - 1) % 8 = 0)) _
  obtain ⟨k, hk⟩ := hd
  rw [Nat.choose_two_right, hk, Nat.mul_comm 8 k,
    Nat.mul_div_assoc k (by decide : 2 ∣ 8)]
  exact ⟨k, Nat.mul_comm k 4⟩

/-- No consecutive-prime product occurs in the two forbidden residue classes. -/
def H1 : Prop :=
  ∀ n p q : ℕ, n % 8 = 0 ∨ n % 8 = 1 →
    n.choose 2 ≠ ∏ i ∈ Finset.Ico p q, nth Nat.Prime i

/-- Open remainder: infinitely many solutions in the other six classes, taken together. -/
def H2 : Prop :=
  ∃ᶠ n : ℕ in atTop, 2 ≤ n - 2 ∧ 2 ≤ n % 8 ∧
    ∃ p q : ℕ, n.choose 2 = ∏ i ∈ Finset.Ico p q, nth Nat.Prime i

lemma residue_obstruction : H1 := by
  intro n p q h heq
  have hd := four_dvd_choose_of_residue h
  rw [heq] at hd
  exact (Nat.squarefree_iff_prime_squarefree.mp (squarefree_prime_index_prod _) 2 Nat.prime_two) hd

-- H1 shows that restricting the search to the six remaining classes loses no solutions.
lemma restricted_iff (h₁ : H1) :
    H2 ↔ (∃ᶠ n : ℕ in atTop, 2 ≤ n - 2 ∧
      ∃ p q : ℕ, n.choose 2 = ∏ i ∈ Finset.Ico p q, nth Nat.Prime i) := by
  constructor
  · intro h₂
    exact h₂.mono (fun _ ⟨hn, _, hpq⟩ => ⟨hn, hpq⟩)
  · intro h
    refine h.mono ?_
    intro n hn
    obtain ⟨p, q, heq⟩ := hn.2
    have hr : ¬ (n % 8 = 0 ∨ n % 8 = 1) := fun hb => h₁ n p q hb heq
    exact ⟨hn.1, by omega, p, q, heq⟩

theorem main : H1 → H2 → type_of% @Erdos386.erdos_386.variants.two := by
  intro h₁ h₂
  exact (restricted_iff h₁).mp h₂

end OMA.R_Erdos386_erdos_386_variants_two_R3
