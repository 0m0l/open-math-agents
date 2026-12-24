import OMAReductions.R_oeis_a283806_R1

/-!
For a fixed size k of an irredundant cover, only primes dividing
2^d-1 for 1 ≤ d ≤ 2^(k-1) need to be considered. A common period
is at most (2^(k-1))^k. This yields a finite problem for each k.
-/

namespace OMA.R_oeis_a283806_R1_H3_R1

open OMA.S_oeis_a283806

/-- An irredundant cover gives bounded periods. -/
def H1 : Prop :=
  ∀ n : ℕ, InA101036 n → ∃ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ ∃ d : ℕ, 0 < d ∧ d ≤ 2^(S.card-1) ∧ q ∣ 2^d-1) ∧
    ∀ i : ℕ, ∃ q ∈ S, n ≡ 2^i [MOD q]

/-- At each cardinality this is a finite test of candidate prime sets,
prime offsets, and exponents. -/
def H2 : Prop :=
  ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ ∃ d : ℕ, 0 < d ∧ d ≤ 2^(S.card-1) ∧ q ∣ 2^d-1) →
    ∀ p ∈ S, ∀ j < (2^(S.card-1))^S.card,
      ∃ i < (2^(S.card-1))^S.card, ∀ q ∈ S, ¬ p+2^j ≡ 2^i [MOD q]

theorem main : H1 → H2 → OMA.R_oeis_a283806_R1.H3 := by
  intro extract clear p prime
  refine ⟨0, ?_⟩
  rintro e _ ⟨_, h⟩
  obtain ⟨S, good, all⟩ := extract _ h
  obtain ⟨q, hq, eq⟩ := all e
  have pm : p ∈ S := by
    have div : q ∣ p := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' (2^e)
      (by rw [zero_add]; exact eq))
    rwa [← (Nat.prime_dvd_prime_iff_eq (good q hq).1 prime).mp div]
  have chooseD (r : ℕ) (hr : r ∈ S) := (good r hr).2
  choose! d hd using chooseD
  let L := ∏ r ∈ S, d r
  have pos : 0 < L := Finset.prod_pos fun r hr => (hd r hr).1
  have bound : L ≤ (2^(S.card-1))^S.card := by
    have comp : L ≤ ∏ _r ∈ S, 2^(S.card-1) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun r hr => (hd r hr).2.1
    simpa using comp
  obtain ⟨i, _, miss⟩ := clear S good p pm (e%L) ((Nat.mod_lt e pos).trans_le bound)
  obtain ⟨r, hr, cover⟩ := all i
  have period : 2^L ≡ 1 [MOD r] := by
    have div : d r ∣ L := Finset.dvd_prod_of_mem d hr
    obtain ⟨m, hm⟩ := div
    have per := ((Nat.modEq_iff_dvd' (by apply Nat.succ_le_of_lt; positivity : 1 ≤ 2^(d r))).mpr
      (hd r hr).2.2).symm
    rw [hm,pow_mul]
    simpa using per.pow m
  have v := (period.pow (e/L)).mul_left (2^(e%L))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at v
  exact miss r hr ((v.symm.add_left p).trans cover)

end OMA.R_oeis_a283806_R1_H3_R1
