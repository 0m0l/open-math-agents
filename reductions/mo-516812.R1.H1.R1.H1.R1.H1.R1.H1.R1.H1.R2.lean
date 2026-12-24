import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2 of step mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Length-eighteen and length-twenty near-repunits for bases with 30030 | b - 1

The step asks, for an odd base `b >= 19` with `5`, `7`, `3`, `11` and `13`
dividing `b - 1` where both length-4 candidates are composite, for a prime
`R n b - b^k` with `18 <= n` and `1 <= k <= n-2`. Witnesses for odd bases have
even length, and a witness of length `n` needs `gcd (b-1) (n-1) = 1`. So length
22 never helps (`3 | 21`), and testing lengths 18 and 20 pushes any remaining
witness to `24 <= n`.

When `17 | b - 1`, all sixteen length-18 candidates are multiples of 17, and
when `19 | b - 1`, all eighteen length-20 candidates are multiples of 19.
Splitting on `17 | b - 1` and `19 | b - 1` yields four leaves `H1` through `H4`,
all asking for a witness with `24 <= n`. The converse records that all four
leaves follow from the parent target.
-/

open Finset
open OMA.S_mo_516812
open OMA.NearRepunit

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2

/-- Bases with `17 | b - 1` and `19 | b - 1`: lengths 18 and 20 never give a prime. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ∃ n k : ℕ, 24 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `17 | b - 1` and `¬ 19 | b - 1`, where all length-20 candidates
are composite. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → ¬ 19 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 18 → ¬ (R 20 b - b^k).Prime) →
    ∃ n k : ℕ, 24 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `¬ 17 | b - 1` and `19 | b - 1`, where all length-18 candidates
are composite. -/
def H3 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → ¬ 17 ∣ b - 1 → 19 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 16 → ¬ (R 18 b - b^k).Prime) →
    ∃ n k : ℕ, 24 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `¬ 17 | b - 1` and `¬ 19 | b - 1`, where all length-18 and all
length-20 candidates are composite. -/
def H4 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → ¬ 17 ∣ b - 1 → ¬ 19 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 16 → ¬ (R 18 b - b^k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 18 → ¬ (R 20 b - b^k).Prime) →
    ∃ n k : ℕ, 24 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 b hb ho h5 h7 hd3 h11 h13 ha hc
  by_cases w18 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ (R 18 b - b^k).Prime
  · obtain ⟨k, hk, hk16, hp⟩ := w18
    exact ⟨18, k, le_refl _, hk, by omega, hp⟩
  by_cases w20 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 18 ∧ (R 20 b - b^k).Prime
  · obtain ⟨k, hk, hk18, hp⟩ := w20
    exact ⟨20, k, by norm_num, hk, by omega, hp⟩
  have c18 : ∀ k : ℕ, 1 ≤ k → k ≤ 16 → ¬ (R 18 b - b^k).Prime :=
    fun k hk hk' hp ↦ w18 ⟨k, hk, hk', hp⟩
  have c20 : ∀ k : ℕ, 1 ≤ k → k ≤ 18 → ¬ (R 20 b - b^k).Prime :=
    fun k hk hk' hp ↦ w20 ⟨k, hk, hk', hp⟩
  have lift : (∃ n k : ℕ, 24 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime) →
      ∃ n k : ℕ, 18 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime := by
    rintro ⟨n, k, hn, hk, hkn, hp⟩
    exact ⟨n, k, by omega, hk, hkn, hp⟩
  by_cases h17 : 17 ∣ b - 1 <;> by_cases h19 : 19 ∣ b - 1
  · exact lift (h1 b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc)
  · exact lift (h2 b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc c20)
  · exact lift (h3 b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc c18)
  · exact lift (h4 b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc c18 c20)

theorem no_len_of_dvd {b n k d : ℕ} (hb : 19 ≤ b) (hn : 3 ≤ n) (hd : 1 < d)
    (hdb : d ∣ b - 1) (hdn : d ∣ n - 1) (hkn : k ≤ n - 2)
    (hp : (R n b - b^k).Prime) : False :=
  Nat.not_coprime_of_dvd_of_dvd hd hdb hdn (gcd_base_length (by omega) hn hkn hp)

/-- All four leaves follow from the parent target. -/
theorem converse (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  have key : ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
      11 ∣ b - 1 → 13 ∣ b - 1 →
      ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
      (17 ∣ b - 1 ∨ ∀ k : ℕ, 1 ≤ k → k ≤ 16 → ¬ (R 18 b - b^k).Prime) →
      (19 ∣ b - 1 ∨ ∀ k : ℕ, 1 ≤ k → k ≤ 18 → ¬ (R 20 b - b^k).Prime) →
      ∃ n k : ℕ, 24 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime := by
    intro b hb ho h5 h7 hd3 h11 h13 ha hc e18 e20
    obtain ⟨n, k, hn, hk, hkn, hp⟩ := h b hb ho h5 h7 hd3 h11 h13 ha hc
    have hev := even_length_of_odd_base (by omega) ho (by omega) hkn hp
    refine ⟨n, k, ?_, hk, hkn, hp⟩
    by_contra! hlt
    rcases (by obtain ⟨m, rfl⟩ := hev; omega : n = 18 ∨ n = 20 ∨ n = 22) with rfl | rfl | rfl
    · rcases e18 with e | e
      · exact no_len_of_dvd hb (by norm_num) (by norm_num : 1 < 17) e (by norm_num) hkn hp
      · exact e k hk (by omega) hp
    · rcases e20 with e | e
      · exact no_len_of_dvd hb (by norm_num) (by norm_num : 1 < 19) e (by norm_num) hkn hp
      · exact e k hk (by omega) hp
    · exact no_len_of_dvd hb (by norm_num) (by norm_num : 1 < 3) hd3 (by norm_num) hkn hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc
    exact key b hb ho h5 h7 hd3 h11 h13 ha hc (Or.inl h17) (Or.inl h19)
  · intro b hb ho h5 h7 hd3 h11 h13 h17 _ ha hc c20
    exact key b hb ho h5 h7 hd3 h11 h13 ha hc (Or.inl h17) (Or.inr c20)
  · intro b hb ho h5 h7 hd3 h11 h13 _ h19 ha hc c18
    exact key b hb ho h5 h7 hd3 h11 h13 ha hc (Or.inr c18) (Or.inl h19)
  · intro b hb ho h5 h7 hd3 h11 h13 _ _ ha hc c18 c20
    exact key b hb ho h5 h7 hd3 h11 h13 ha hc (Or.inr c18) (Or.inr c20)

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
