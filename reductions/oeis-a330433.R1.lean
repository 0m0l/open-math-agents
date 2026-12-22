import OMAStatements.S_oeis_a330433

-- Reduction oeis-a330433.R1 of A330433.
-- Credit: @jagraj28
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Let `k` be a term. A prime `k` is not a term, since `[k]` is its only prime partition with
least part `k`. If `k` is even, then `k = 4` fails (its only prime partition is `2 + 2`), and for
even `k ≥ 6` we use primes `p ≤ q` with `p + q = k < 4 p`. Then `p` is odd, and any prime
partition of `k` with least part `p` is `p` plus odd primes `≥ p` summing to the odd number `q`;
there must be an odd number of them, and three or more would give `k ≥ 4 p`, so the partition is
exactly `{p, q}`, contradicting the term property. The Goldbach hypothesis of the target is not
used. H1 asserts the existence of such `p, q` for even `n` in `[6, 1000]` (finite check), and H2
for even `n > 1000` (a strengthened Goldbach statement with the smaller prime above `n / 4`). -/

namespace OMA.R_oeis_a330433_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 1000 → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ p ≤ q ∧ n < 4 * p

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ p ≤ q ∧ n < 4 * p

/-- A prime `k` is not a term: `[k]` is the only prime partition of `k` with least part `k`. -/
theorem not_term_of_prime (k : ℕ) (hk : k.Prime) : ¬ OMA.S_oeis_a330433.IsTerm k := by
  rintro ⟨-, h⟩
  let π : Nat.Partition k := ⟨{k}, by simpa using hk.pos, by simp⟩
  obtain ⟨π', hne, -, hm, hle⟩ := h k π ⟨by simpa [π] using hk, by simp [π], by simp [π]⟩
  apply hne
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hm
  have hs := π'.parts_sum
  rw [ht, Multiset.sum_cons] at hs
  have ht0 : t = 0 := by
    by_contra hne0
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne0
    have h1 := hle a (by rw [ht]; exact Multiset.mem_cons_of_mem ha)
    have h2 : a ≤ t.sum := Multiset.le_sum_of_mem ha
    have := hk.pos; omega
  apply Nat.Partition.ext; simp [π, ht, ht0]

/-- If `p ≤ q` are primes with `p + q = k < 4 p` (and `p` odd unless `p = q = 2`), then
`{p, q}` is the only prime partition of `k` with least part `p`. -/
theorem parts_eq {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hk : p + q = k)
    (h4 : k < 4 * p) (h2 : p = 2 → q = 2) (π : Nat.Partition k)
    (h : OMA.S_oeis_a330433.IsPrimePartitionWithLeast π p) : π.parts = {p, q} := by
  obtain ⟨hpr, hm, hle⟩ := h
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hm
  have hs := π.parts_sum
  rw [ht, Multiset.sum_cons] at hs
  have htp : ∀ a ∈ t, a.Prime ∧ p ≤ a := fun a ha =>
    ⟨hpr a (by rw [ht]; exact Multiset.mem_cons_of_mem ha),
      hle a (by rw [ht]; exact Multiset.mem_cons_of_mem ha)⟩
  have hts : t.sum = q := by omega
  have hcard : Multiset.card t • p ≤ t.sum :=
    Multiset.card_nsmul_le_sum (fun a ha => (htp a ha).2)
  rw [smul_eq_mul] at hcard
  have hp2 := hp.two_le
  rcases (show Multiset.card t = 0 ∨ Multiset.card t = 1 ∨ Multiset.card t = 2 ∨
      3 ≤ Multiset.card t by omega) with hc | hc | hc | hc
  · rw [Multiset.card_eq_zero] at hc
    subst hc
    have := hq.pos
    simp at hts
    omega
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc
    simp at hts
    subst hts
    rw [ht]
    rfl
  · exfalso
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
    simp at hts
    obtain ⟨ha, hpa⟩ := htp a (by simp)
    obtain ⟨hb, hpb⟩ := htp b (by simp)
    by_cases hp2' : p = 2
    · have := h2 hp2'
      omega
    · obtain ⟨x, hx⟩ := ha.odd_of_ne_two (by omega)
      obtain ⟨y, hy⟩ := hb.odd_of_ne_two (by omega)
      obtain ⟨z, hz⟩ := hq.odd_of_ne_two (by omega)
      omega
  · exfalso
    have : 3 * p ≤ Multiset.card t * p := Nat.mul_le_mul_right p hc
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330433.main := by
  intro h1 h2 _ k hk
  have hnp : ¬ k.Prime := fun hkp => not_term_of_prime k hkp hk
  refine ⟨?_, hnp⟩
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  obtain ⟨hk2, h⟩ := hk
  have key : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k ∧ p ≤ q ∧ k < 4 * p ∧
      (p = 2 → q = 2) := by
    rcases (show k = 2 ∨ k = 4 ∨ 6 ≤ k by obtain ⟨m, hm⟩ := hodd; omega) with rfl | rfl | h6
    · exact absurd Nat.prime_two hnp
    · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl, le_rfl, by norm_num, fun _ => rfl⟩
    · obtain ⟨p, q, hp, hq, hpq, hle, h4⟩ :
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k ∧ p ≤ q ∧ k < 4 * p := by
        rcases le_or_gt k 1000 with hk' | hk'
        · exact h1 k h6 hk' hodd
        · exact h2 k hk' hodd
      refine ⟨p, q, hp, hq, hpq, hle, h4, fun hp2 => ?_⟩
      exfalso
      subst hp2
      obtain ⟨m, hm⟩ := hodd
      have := hq.even_iff.mp ⟨m - 1, by omega⟩
      omega
  obtain ⟨p, q, hp, hq, hpq, hle, h4, h22⟩ := key
  let π0 : Nat.Partition k :=
    ⟨{p, q}, by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl
      · exact hp.pos
      · exact hq.pos, by simpa using hpq⟩
  have hπ0 : OMA.S_oeis_a330433.IsPrimePartitionWithLeast π0 p :=
    ⟨by simp [π0, hp, hq], by simp [π0], by simp [π0, hle]⟩
  obtain ⟨π', hne, hπ'⟩ := h p π0 hπ0
  exact hne (Nat.Partition.ext (parts_eq hp hq hle hpq h4 h22 π' hπ'))

end OMA.R_oeis_a330433_R1
