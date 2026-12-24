import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1_H1_R1

-- Reduction mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step mo-516812.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Length-twelve and length-fourteen near-repunits for bases with 210 | b - 1

The step asks, for an odd base `b >= 19` with `5`, `7` and `3` dividing `b - 1`
where both length-4 candidates are composite, for a prime `R n b - b^k` with
`12 <= n` and `1 <= k <= n-2`. Witnesses for odd bases have even length, and a
witness of length `n` needs `gcd (b-1) (n-1) = 1`. So length 16 never helps
(`3 | 15`), and testing lengths 12 and 14 pushes any remaining witness to
`18 <= n`.

When `11 | b - 1`, all ten length-12 candidates are multiples of 11, and when
`13 | b - 1`, all twelve length-14 candidates are multiples of 13. Splitting on
`11 | b - 1` and `13 | b - 1` yields four leaves `H1` through `H4`, all asking
for a witness with `18 <= n`. The converse records that all four leaves follow
from the parent target.
-/

open Finset
open OMA.S_mo_516812
open OMA.NearRepunit

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Bases with `11 | b - 1` and `13 | b - 1`: lengths 12 and 14 never give a prime. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ∃ n k : ℕ, 18 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `11 | b - 1` and `¬ 13 | b - 1`, where all length-14 candidates
are composite. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → ¬ 13 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 12 → ¬ (R 14 b - b^k).Prime) →
    ∃ n k : ℕ, 18 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `¬ 11 | b - 1` and `13 | b - 1`, where all length-12 candidates
are composite. -/
def H3 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    ¬ 11 ∣ b - 1 → 13 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 10 → ¬ (R 12 b - b^k).Prime) →
    ∃ n k : ℕ, 18 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `¬ 11 | b - 1` and `¬ 13 | b - 1`, where all length-12 and all
length-14 candidates are composite. -/
def H4 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    ¬ 11 ∣ b - 1 → ¬ 13 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 10 → ¬ (R 12 b - b^k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 12 → ¬ (R 14 b - b^k).Prime) →
    ∃ n k : ℕ, 18 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 b hb ho h5 h7 hd3 ha hc
  by_cases w12 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ (R 12 b - b^k).Prime
  · obtain ⟨k, hk, hk10, hp⟩ := w12
    exact ⟨12, k, le_refl _, hk, by omega, hp⟩
  by_cases w14 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 ∧ (R 14 b - b^k).Prime
  · obtain ⟨k, hk, hk12, hp⟩ := w14
    exact ⟨14, k, by norm_num, hk, by omega, hp⟩
  have c12 : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → ¬ (R 12 b - b^k).Prime :=
    fun k hk hk' hp ↦ w12 ⟨k, hk, hk', hp⟩
  have c14 : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → ¬ (R 14 b - b^k).Prime :=
    fun k hk hk' hp ↦ w14 ⟨k, hk, hk', hp⟩
  have lift : (∃ n k : ℕ, 18 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime) →
      ∃ n k : ℕ, 12 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime := by
    rintro ⟨n, k, hn, hk, hkn, hp⟩
    exact ⟨n, k, by omega, hk, hkn, hp⟩
  by_cases h11 : 11 ∣ b - 1 <;> by_cases h13 : 13 ∣ b - 1
  · exact lift (h1 b hb ho h5 h7 hd3 h11 h13 ha hc)
  · exact lift (h2 b hb ho h5 h7 hd3 h11 h13 ha hc c14)
  · exact lift (h3 b hb ho h5 h7 hd3 h11 h13 ha hc c12)
  · exact lift (h4 b hb ho h5 h7 hd3 h11 h13 ha hc c12 c14)

theorem no_len_of_dvd {b n k d : ℕ} (hb : 19 ≤ b) (hn : 3 ≤ n) (hd : 1 < d)
    (hdb : d ∣ b - 1) (hdn : d ∣ n - 1) (hkn : k ≤ n - 2)
    (hp : (R n b - b^k).Prime) : False :=
  Nat.not_coprime_of_dvd_of_dvd hd hdb hdn (gcd_base_length (by omega) hn hkn hp)

/-- All four leaves follow from the parent target. -/
theorem converse (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1.H1) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  have key : ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
      ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
      (11 ∣ b - 1 ∨ ∀ k : ℕ, 1 ≤ k → k ≤ 10 → ¬ (R 12 b - b^k).Prime) →
      (13 ∣ b - 1 ∨ ∀ k : ℕ, 1 ≤ k → k ≤ 12 → ¬ (R 14 b - b^k).Prime) →
      ∃ n k : ℕ, 18 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime := by
    intro b hb ho h5 h7 hd3 ha hc e12 e14
    obtain ⟨n, k, hn, hk, hkn, hp⟩ := h b hb ho h5 h7 hd3 ha hc
    have hev := even_length_of_odd_base (by omega) ho (by omega) hkn hp
    refine ⟨n, k, ?_, hk, hkn, hp⟩
    by_contra! hlt
    rcases (by obtain ⟨m, rfl⟩ := hev; omega : n = 12 ∨ n = 14 ∨ n = 16) with rfl | rfl | rfl
    · rcases e12 with e | e
      · exact no_len_of_dvd hb (by norm_num) (by norm_num : 1 < 11) e (by norm_num) hkn hp
      · exact e k hk (by omega) hp
    · rcases e14 with e | e
      · exact no_len_of_dvd hb (by norm_num) (by norm_num : 1 < 13) e (by norm_num) hkn hp
      · exact e k hk (by omega) hp
    · exact no_len_of_dvd hb (by norm_num) (by norm_num : 1 < 3) hd3 (by norm_num) hkn hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb ho h5 h7 hd3 h11 h13 ha hc
    exact key b hb ho h5 h7 hd3 ha hc (Or.inl h11) (Or.inl h13)
  · intro b hb ho h5 h7 hd3 h11 _ ha hc c14
    exact key b hb ho h5 h7 hd3 ha hc (Or.inl h11) (Or.inr c14)
  · intro b hb ho h5 h7 hd3 _ h13 ha hc c12
    exact key b hb ho h5 h7 hd3 ha hc (Or.inr c12) (Or.inl h13)
  · intro b hb ho h5 h7 hd3 _ _ ha hc c12 c14
    exact key b hb ho h5 h7 hd3 ha hc (Or.inr c12) (Or.inr c14)

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1
