import OMAStatements.S_oeis_a215486

-- Reduction oeis-a215486.R2 of A215486: n - 1 mod phi(n), where phi(n) is Euler's totient function.
-- All composite `n` that are even or not squarefree are disposed of inside `main`; the finite range
-- `n <= 400` is checked by kernel computation in `fin_check`; the remaining odd squarefree composite
-- tail is split by the residue of `n` modulo 3 into the three steps H1, H2, H3.

namespace OMA.R_oeis_a215486_R2

/-- No composite `n` with `1 <= n <= 400` satisfies `(n - 1) % phi(n) = 0`; proved by computation. -/
lemma fin_check :
    (List.range 401).all
      (fun n => decide ((1 ≤ n) → (((n - 1) % Nat.totient n = 0) → (n = 1 ∨ Nat.Prime n)))) = true := by
  decide +kernel

/-- Odd squarefree composite `n > 400` with `n ≡ 0 (mod 3)`: `phi(n)` does not divide `n - 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 400 < n → Odd n → ¬ n.Prime → Squarefree n → n % 3 = 0 →
    (n - 1) % Nat.totient n ≠ 0

/-- Odd squarefree composite `n > 400` with `n ≡ 1 (mod 3)`: `phi(n)` does not divide `n - 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n → Odd n → ¬ n.Prime → Squarefree n → n % 3 = 1 →
    (n - 1) % Nat.totient n ≠ 0

/-- Odd squarefree composite `n > 400` with `n ≡ 2 (mod 3)`: `phi(n)` does not divide `n - 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 400 < n → Odd n → ¬ n.Prime → Squarefree n → n % 3 = 2 →
    (n - 1) % Nat.totient n ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a215486.main := by
  intro h1 h2 h3 n hn
  unfold OMA.S_oeis_a215486.a
  constructor
  · intro h
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    by_cases hnp : n.Prime
    · exact Or.inr hnp
    exfalso
    by_cases he : Even n
    · have hn2eq : n ≠ 2 := by rintro rfl; exact hnp Nat.prime_two
      have hn2 : 2 < n := by omega
      obtain ⟨t, ht⟩ := Nat.totient_even hn2
      obtain ⟨s, hs⟩ := he
      have hd := Nat.dvd_of_mod_eq_zero h
      rw [ht] at hd
      have h2d : 2 ∣ n - 1 := Nat.dvd_trans (Dvd.intro t (by ring)) hd
      omega
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      by_cases hsq : Squarefree n
      · by_cases hle : n ≤ 400
        · have hmem : n ∈ List.range 401 := List.mem_range.mpr (by omega)
          have hall := List.all_eq_true.mp fin_check n hmem
          have hfin : (1 ≤ n) → (((n - 1) % Nat.totient n = 0) → (n = 1 ∨ Nat.Prime n)) :=
            of_decide_eq_true hall
          rcases hfin hn h with e | hp
          · exact hn1 e
          · exact hnp hp
        · have hgt : 400 < n := by omega
          have hmodlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
          rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1' | h2'
          · exact absurd h (h1 n hgt ho hnp hsq h0)
          · exact absurd h (h2 n hgt ho hnp hsq h1')
          · exact absurd h (h3 n hgt ho hnp hsq h2')
      · obtain ⟨p, hp, d⟩ := by simpa [Nat.squarefree_iff_prime_squarefree] using hsq
        have e : p ∣ (p * p).totient := by rw [Nat.totient_mul_of_prime_of_dvd hp dvd_rfl]; exact dvd_mul_right _ _
        have hsub := Nat.dvd_sub ((dvd_mul_right p p).trans d) ((e.trans (Nat.totient_dvd_of_dvd d)).trans (Nat.dvd_of_mod_eq_zero h))
        rw [show n - (n - 1) = 1 by omega] at hsub
        exact hp.not_dvd_one hsub
  · rintro (rfl | hp)
    · simp
    · rw [Nat.totient_prime hp, Nat.mod_self]

end OMA.R_oeis_a215486_R2
