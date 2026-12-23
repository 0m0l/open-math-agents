import OMAStatements.S_oeis_a234615

-- Reduction oeis-a234615.R1 of A234615: Zhi-Wei Sun conjecture that a(n) > 0 for all n > 7.
-- Decouples the finite range 8 <= n <= 36 into:
--   H1: primality of q(p) - 1 for the six small primes p in {5, 11, 13, 17, 19, 23},
--   H2: representation of every 8 <= n <= 36 with prime(k) + phi(n - k) in {5, 11, 13, 17, 19, 23},
--   H3: the remaining asymptotic range n > 36.

namespace OMA.R_oeis_a234615_R1

private lemma small_set_prime {p : ℕ}
    (hp : p ∈ ({5, 11, 13, 17, 19, 23} : Finset ℕ)) : p.Prime := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma a_pos_of_good {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (hgood : OMA.S_oeis_a234615.Good n k) : 0 < OMA.S_oeis_a234615.a n := by
  classical
  unfold OMA.S_oeis_a234615.a
  refine Finset.card_pos.mpr ⟨k, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ioo]
  exact ⟨⟨hk0, hkn⟩, hgood⟩

def H1 : Prop :=
  ∀ p ∈ ({5, 11, 13, 17, 19, 23} : Finset ℕ), (OMA.S_oeis_a234615.q p - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 36 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      OMA.S_oeis_a234615.prime k + Nat.totient (n - k) ∈ ({5, 11, 13, 17, 19, 23} : Finset ℕ)

def H3 : Prop :=
  ∀ n : ℕ, 36 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ OMA.S_oeis_a234615.Good n k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a234615.main := by
  intro h1 h2 h3 n hn
  rcases le_or_gt n 36 with hle | hgt
  · rcases h2 n hn hle with ⟨k, hk0, hkn, hmem⟩
    exact a_pos_of_good hk0 hkn ⟨small_set_prime hmem, h1 _ hmem⟩
  · rcases h3 n hgt with ⟨k, hk0, hkn, hgood⟩
    exact a_pos_of_good hk0 hkn hgood

end OMA.R_oeis_a234615_R1
