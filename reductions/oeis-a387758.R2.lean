import OMAStatements.S_oeis_a387758
import Mathlib

/-!
# Local minima and prime powers in A387758

H1 proves that every prime power occurs either alone or multiplied by one
distinct prime. It also gives arbitrarily late multiples of each prime power.
If a prime power is missed, all late multiples of its base must be strict
local minima. H2 asks to break this restriction once arbitrarily far out.
After resolving the prime powers the remaining obstruction is a finite
set of primes. H3 asks for adjacent terms where the larger meets this set
and the smaller avoids it, arbitrarily late.
-/
namespace OMA.R_oeis_a387758_R2
open OMA.S_oeis_a387758

def H1 : Prop :=
  Good a ∧ a 1 = 1 ∧
  (∀ p K : ℕ, p.Prime → 0 < K →
    ∃ i ≥ 1, a i = p^K ∨ ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ a i = r*p^K) ∧
  (∀ p K b : ℕ, p.Prime → ∃ i ≥ b, p^K ∣ a i) ∧
  (∀ m : ℕ, 1 < m → (∀ i, 1 ≤ i → a i ≠ m) →
    ∃ B, ∀ i ≥ B, Nat.Coprime (min (a i) (a (i+1))) m →
      Nat.Coprime (max (a i) (a (i+1))) m) ∧
  (∀ m p K : ℕ, p.Prime → m = p^K → 1 < m → (∀ i, 1 ≤ i → a i ≠ m) →
    ∃ B, ∀ i ≥ B, p ∣ a i → a i < a (i-1) ∧ a i < a (i+1))

def H2 : Prop :=
  (∀ p K : ℕ, p.Prime → 0 < K →
    ∃ i ≥ 1, a i = p^K ∨ ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ a i = r*p^K) →
  (∀ p K b : ℕ, p.Prime → ∃ i ≥ b, p^K ∣ a i) →
  ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ i ≥ B, p ∣ a i ∧
    (a (i-1) ≤ a i ∨ a (i+1) ≤ a i)

def H3 : Prop :=
  (∀ p K : ℕ, p.Prime → 0 < K → ∃ i ≥ 1, a i = p^K) →
  ∀ m : ℕ, 1 < m → (∀ p K : ℕ, p.Prime → 0 < K → m ≠ p^K) →
  ∀ B : ℕ, ∃ i ≥ B, Nat.Coprime (min (a i) (a (i+1))) m ∧
    ¬ Nat.Coprime (max (a i) (a (i+1))) m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387758.main := by
  rintro ⟨ha,one,cov,recP,slope,valley⟩ act mix
  have hit : ∀ p K : ℕ, p.Prime → 0 < K → ∃ i ≥ 1, a i = p^K := by
    intro p K hp hk
    by_contra! miss
    obtain ⟨B,hB⟩ := valley (p^K) p K hp rfl (one_lt_pow₀ hp.one_lt hk.ne') miss
    obtain ⟨i,hi,d,u⟩ := act cov recP p hp B
    obtain ⟨l,r⟩ := hB i hi d
    exact u.elim l.not_ge r.not_ge
  refine ⟨fun i hi => ha.1 i hi, ha.2.1, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  change ∃ i, 1 ≤ i ∧ a i = m
  rcases hm.eq_or_lt with e|e
  · exact ⟨1,le_rfl,one.trans e⟩
  by_contra! h
  have excl : ∀ p K : ℕ, p.Prime → 0 < K → m ≠ p^K := by
    intro p K hp hk he
    obtain ⟨i,hi,hv⟩ := hit p K hp hk
    exact h i hi (hv.trans he.symm)
  obtain ⟨B,hB⟩ := slope m e h
  obtain ⟨i,hi,u,w⟩ := mix hit m e excl B
  exact w (hB i hi u)

end OMA.R_oeis_a387758_R2
