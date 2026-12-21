import OMAStatements.S_oeis_a161460
import Mathlib

/-!
# Reduction oeis-a161460.R2: structural decomposition of unique (d(k), d(k+1)) pairs

For any positive integer `n`, `(Nat.divisors n).card` is odd if and only if `n` is a square, and
equals `2` if and only if `n` is prime. If neither `k` nor `k + 1` is a square, then both
`d(k)` and `d(k + 1)` are even and at least `2`. They cannot both equal `2`, because `k` and
`k + 1` cannot both be prime unless `k = 2`.

This reduces `OMA.S_oeis_a161460.main` into four genuinely distinct sub-problems (strictly finer
than the 2-hypothesis split in open PR #229966):
- `H1`: finite base case — all 15 even pairs `(a, b) ≠ (2, 2)` with `2 ≤ a, b ≤ 8` are attained
  at least twice (largest second witness is `170`, for `(8, 6)` at `152` and `170`).
- `H2`: prime-before-composite tail — every prime `k` with non-square `k + 1` and `d(k + 1) > 8`
  shares its divisor count `d(k + 1)` with another prime `m ≠ k`.
- `H3`: composite-before-prime tail — every non-square `k` with `d(k) > 8` and prime `k + 1`
  shares its divisor count `d(k)` with another `m ≠ k` such that `m + 1` is prime.
- `H4`: composite-composite tail — every consecutive non-square pair `(k, k + 1)` with
  `4 ≤ d(k)`, `4 ≤ d(k + 1)` and `8 < max (d(k)) (d(k + 1))` repeats at some `m ≠ k`.
-/

namespace OMA.R_oeis_a161460_R2

open OMA.S_oeis_a161460

/-- Bounded base case: every even pair `(a, b) ≠ (2, 2)` with `2 ≤ a, b ≤ 8` occurs at least
twice among positive integers. -/
def H1 : Prop :=
  ∀ a b : ℕ, Even a → Even b → 2 ≤ a → 2 ≤ b → a ≤ 8 → b ≤ 8 → ¬ (a = 2 ∧ b = 2) →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≠ v ∧
      (Nat.divisors u).card = a ∧ (Nat.divisors (u + 1)).card = b ∧
      (Nat.divisors v).card = a ∧ (Nat.divisors (v + 1)).card = b

/-- Prime-before-composite tail: every prime `k` with non-square `k + 1` and `d(k + 1) > 8`
has another prime `m ≠ k` with `d(m + 1) = d(k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → Nat.Prime k → ¬ IsSquare (k + 1) → 8 < (Nat.divisors (k + 1)).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime m ∧
      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card

/-- Composite-before-prime tail: every non-square `k` with `d(k) > 8` and prime `k + 1`
has another positive `m ≠ k` with `m + 1` prime and `d(m) = d(k)`. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ IsSquare k → Nat.Prime (k + 1) → 8 < (Nat.divisors k).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime (m + 1) ∧
      (Nat.divisors m).card = (Nat.divisors k).card

/-- Composite-composite tail: every consecutive non-square pair `(k, k + 1)` with
`4 ≤ d(k)`, `4 ≤ d(k + 1)` and `8 < max (d(k)) (d(k + 1))` repeats at some positive `m ≠ k`. -/
def H4 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ IsSquare k → ¬ IsSquare (k + 1) →
    4 ≤ (Nat.divisors k).card → 4 ≤ (Nat.divisors (k + 1)).card →
    8 < max (Nat.divisors k).card (Nat.divisors (k + 1)).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧
      (Nat.divisors m).card = (Nat.divisors k).card ∧
      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card

lemma odd_prod {f : ℕ → ℕ} (S : Finset ℕ) :
    Odd (∏ i ∈ S, f i) ↔ ∀ i ∈ S, Odd (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih => simp [hx, Nat.odd_mul, ih]

lemma odd_card_divisors_iff_isSquare {n : ℕ} (hn : n ≠ 0) :
    Odd (Nat.divisors n).card ↔ IsSquare n := by
  rw [Nat.card_divisors hn, odd_prod]
  constructor
  · intro h
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    rw [← pow_two, ← Finset.prod_pow]
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
      _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul]
        have ho := Nat.odd_iff.mp (h p hp)
        congr 1
        omega
  · rintro ⟨x, rfl⟩ p _
    have hx : x ≠ 0 := by
      intro h0
      subst h0
      exact hn (by simp)
    rw [Nat.factorization_mul hx hx, Finsupp.add_apply]
    exact ⟨x.factorization p, by omega⟩

lemma card_divisors_eq_two_iff_prime {n : ℕ} :
    (Nat.divisors n).card = 2 ↔ Nat.Prime n := by
  constructor
  · intro hc
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hc
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at hc
    have hsub : ({1, n} : Finset ℕ) ⊆ Nat.divisors n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      rcases hx with h | h <;> subst x
      · exact ⟨one_dvd n, hn0⟩
      · exact ⟨dvd_refl n, hn0⟩
    have hcard : ({1, n} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hn1]), Finset.card_singleton]
    have heq : ({1, n} : Finset ℕ) = Nat.divisors n :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [Nat.prime_def_lt']
    refine ⟨by omega, ?_⟩
    intro m hm2 hmlt hdvd
    have hmem : m ∈ ({1, n} : Finset ℕ) := by
      rw [heq]
      exact Nat.mem_divisors.mpr ⟨hdvd, hn0⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · intro hp
    rw [hp.divisors, Finset.card_insert_of_notMem (by simp [Ne.symm hp.ne_one]),
        Finset.card_singleton]

lemma even_card_divisors_ge_two {n : ℕ} (hn : 0 < n) (he : Even (Nat.divisors n).card) :
    2 ≤ (Nat.divisors n).card := by
  have hmem : 1 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn⟩
  have hpos : 0 < (Nat.divisors n).card := Finset.card_pos.mpr ⟨1, hmem⟩
  obtain ⟨r, hr⟩ := he
  omega

lemma both_prime_eq_two {k : ℕ} (h1 : Nat.Prime k) (h2 : Nat.Prime (k + 1)) : k = 2 := by
  rcases Nat.even_or_odd k with he | ho
  · have h2k : 2 ∣ k := he.two_dvd
    exact (h1.eq_one_or_self_of_dvd 2 h2k).resolve_left (by decide) |>.symm
  · have h2k1 : 2 ∣ k + 1 := (ho.add_odd odd_one).two_dvd
    have hk1 : k + 1 = 2 := ((h2.eq_one_or_self_of_dvd 2 h2k1).resolve_left (by decide)).symm
    have hk : k = 1 := by omega
    subst hk
    exact False.elim (Nat.not_prime_one h1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a161460.main := by
  intro hBase hPC hCP hCC k hInSeq
  by_contra hnot
  push_neg at hnot
  obtain ⟨hkne2, hnsq1, hnsq2⟩ := hnot
  obtain ⟨hkpos, huniq⟩ := hInSeq
  have ha_even : Even (Nat.divisors k).card := by
    rw [← Nat.not_odd_iff_even]
    exact fun ho => hnsq1 ((odd_card_divisors_iff_isSquare (Nat.ne_of_gt hkpos)).mp ho)
  have hb_even : Even (Nat.divisors (k + 1)).card := by
    rw [← Nat.not_odd_iff_even]
    exact fun ho => hnsq2 ((odd_card_divisors_iff_isSquare (by omega)).mp ho)
  have ha_ge2 : 2 ≤ (Nat.divisors k).card := even_card_divisors_ge_two hkpos ha_even
  have hb_ge2 : 2 ≤ (Nat.divisors (k + 1)).card := even_card_divisors_ge_two (by omega) hb_even
  have hnot22 : ¬ ((Nat.divisors k).card = 2 ∧ (Nat.divisors (k + 1)).card = 2) := by
    rintro ⟨ha2, hb2⟩
    exact hkne2 (both_prime_eq_two (card_divisors_eq_two_iff_prime.mp ha2)
                                   (card_divisors_eq_two_iff_prime.mp hb2))
  by_cases hle : (Nat.divisors k).card ≤ 8 ∧ (Nat.divisors (k + 1)).card ≤ 8
  · obtain ⟨u, v, hupos, hvpos, huv, hua, hub, hva, hvb⟩ :=
      hBase (Nat.divisors k).card (Nat.divisors (k + 1)).card
            ha_even hb_even ha_ge2 hb_ge2 hle.1 hle.2 hnot22
    by_cases huk : u = k
    · exact huniq v hvpos (by omega) ⟨hva, hvb⟩
    · exact huniq u hupos huk ⟨hua, hub⟩
  · have hgt8 : 8 < (Nat.divisors k).card ∨ 8 < (Nat.divisors (k + 1)).card := by omega
    by_cases ha2 : (Nat.divisors k).card = 2
    · have hb8 : 8 < (Nat.divisors (k + 1)).card := by omega
      obtain ⟨m, hmpos, hmne, hmp, hmb⟩ :=
        hPC k hkpos (card_divisors_eq_two_iff_prime.mp ha2) hnsq2 hb8
      exact huniq m hmpos hmne ⟨by rw [card_divisors_eq_two_iff_prime.mpr hmp, ha2], hmb⟩
    · by_cases hb2 : (Nat.divisors (k + 1)).card = 2
      · have ha8 : 8 < (Nat.divisors k).card := by omega
        obtain ⟨m, hmpos, hmne, hmp, hma⟩ :=
          hCP k hkpos hnsq1 (card_divisors_eq_two_iff_prime.mp hb2) ha8
        exact huniq m hmpos hmne ⟨hma, by rw [card_divisors_eq_two_iff_prime.mpr hmp, hb2]⟩
      · obtain ⟨ra, hra⟩ := ha_even
        obtain ⟨rb, hrb⟩ := hb_even
        have ha4 : 4 ≤ (Nat.divisors k).card := by omega
        have hb4 : 4 ≤ (Nat.divisors (k + 1)).card := by omega
        have hmax8 : 8 < max (Nat.divisors k).card (Nat.divisors (k + 1)).card := by
          rcases hgt8 with ha8 | hb8 <;> omega
        obtain ⟨m, hmpos, hmne, hma, hmb⟩ :=
          hCC k hkpos hnsq1 hnsq2 ha4 hb4 hmax8
        exact huniq m hmpos hmne ⟨hma, hmb⟩

end OMA.R_oeis_a161460_R2
