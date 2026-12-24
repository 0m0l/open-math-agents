import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2

-- Reduction mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1 of step mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1
-- Credit: @bigdegenenergy

/-!
Length-24 and length-30 near-repunits for bases with 9699690 | b - 1

The step asks, for an odd base `b >= 19` with `3`, `5`, `7`, `11`, `13`, `17`
and `19` dividing `b - 1` where both length-4 candidates are composite, for a
prime `R n b - b^k` with `24 <= n` and `1 <= k <= n-2`. Witnesses for odd bases
have even length, and a witness of length `n` needs `gcd (b-1) (n-1) = 1`. So
length 26 never helps (`5 | 25`) and length 28 never helps (`3 | 27`). Testing
lengths 24 and 30 pushes any remaining witness to `32 <= n`.

When `23 | b - 1`, all twenty-two length-24 candidates are multiples of 23, and
when `29 | b - 1`, all twenty-eight length-30 candidates are multiples of 29.
Splitting on `23 | b - 1` and `29 | b - 1` yields four leaves `H1` through `H4`,
all asking for a witness with `32 <= n`. The converse records that all four
leaves follow from the parent target.
-/

open Finset
open OMA.S_mo_516812
open OMA.NearRepunit

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1

/-- Bases with `23 | b - 1` and `29 | b - 1`: lengths 24 and 30 never give a prime. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ∃ n k : ℕ, 32 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `23 | b - 1` and `¬ 29 | b - 1`, where all length-30 candidates
are composite. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → ¬ 29 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 28 → ¬ (R 30 b - b^k).Prime) →
    ∃ n k : ℕ, 32 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `¬ 23 | b - 1` and `29 | b - 1`, where all length-24 candidates
are composite. -/
def H3 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → ¬ 23 ∣ b - 1 → 29 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 22 → ¬ (R 24 b - b^k).Prime) →
    ∃ n k : ℕ, 32 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `¬ 23 | b - 1` and `¬ 29 | b - 1`, where all length-24 and all
length-30 candidates are composite. -/
def H4 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → ¬ 23 ∣ b - 1 → ¬ 29 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 22 → ¬ (R 24 b - b^k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 28 → ¬ (R 30 b - b^k).Prime) →
    ∃ n k : ℕ, 32 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4 b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc
  by_cases w24 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 22 ∧ (R 24 b - b^k).Prime
  · obtain ⟨k, hk, hk22, hp⟩ := w24
    exact ⟨24, k, le_refl _, hk, hk22, hp⟩
  by_cases w30 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 28 ∧ (R 30 b - b^k).Prime
  · obtain ⟨k, hk, hk28, hp⟩ := w30
    exact ⟨30, k, by norm_num, hk, hk28, hp⟩
  have c24 : ∀ k : ℕ, 1 ≤ k → k ≤ 22 → ¬ (R 24 b - b^k).Prime :=
    fun k hk hk' hp ↦ w24 ⟨k, hk, hk', hp⟩
  have c30 : ∀ k : ℕ, 1 ≤ k → k ≤ 28 → ¬ (R 30 b - b^k).Prime :=
    fun k hk hk' hp ↦ w30 ⟨k, hk, hk', hp⟩
  have lift : (∃ n k : ℕ, 32 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime) →
      ∃ n k : ℕ, 24 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime := by
    rintro ⟨n, k, hn, hk, hkn, hp⟩
    exact ⟨n, k, (by norm_num : 24 ≤ 32).trans hn, hk, hkn, hp⟩
  by_cases h23 : 23 ∣ b - 1 <;> by_cases h29 : 29 ∣ b - 1
  · exact lift (h1 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc)
  · exact lift (h2 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc c30)
  · exact lift (h3 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc c24)
  · exact lift (h4 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc c24 c30)

theorem even_window {n : ℕ} (hev : Even n) (h1 : 24 ≤ n) (h2 : n < 32) :
    n = 24 ∨ n = 26 ∨ n = 28 ∨ n = 30 := by
  obtain ⟨m, rfl⟩ := hev
  omega

theorem no_len_of_dvd {b n k d : ℕ} (hb : 19 ≤ b) (hn : 3 ≤ n) (hd : 1 < d)
    (hdb : d ∣ b - 1) (hdn : d ∣ n - 1) (hkn : k ≤ n - 2)
    (hp : (R n b - b^k).Prime) : False :=
  Nat.not_coprime_of_dvd_of_dvd hd hdb hdn (gcd_base_length (by omega) hn hkn hp)

/-- All four leaves follow from the parent target. -/
theorem converse (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  have key : ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
      11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 →
      ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
      (23 ∣ b - 1 ∨ ∀ k : ℕ, 1 ≤ k → k ≤ 22 → ¬ (R 24 b - b^k).Prime) →
      (29 ∣ b - 1 ∨ ∀ k : ℕ, 1 ≤ k → k ≤ 28 → ¬ (R 30 b - b^k).Prime) →
      ∃ n k : ℕ, 32 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime := by
    intro b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc e24 e30
    obtain ⟨n, k, hn, hk, hkn, hp⟩ := h b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc
    have hev := even_length_of_odd_base ((by norm_num : 2 ≤ 19).trans hb) ho
      ((by norm_num : 3 ≤ 24).trans hn) hkn hp
    refine ⟨n, k, ?_, hk, hkn, hp⟩
    by_contra! hlt
    rcases even_window hev hn hlt with rfl | rfl | rfl | rfl
    · rcases e24 with e | e
      · exact no_len_of_dvd hb (by norm_num) (by norm_num : 1 < 23) e (by norm_num) hkn hp
      · exact e k hk hkn hp
    · exact no_len_of_dvd hb (by norm_num) (by norm_num : 1 < 5) h5 (by norm_num) hkn hp
    · exact no_len_of_dvd hb (by norm_num) (by norm_num : 1 < 3) hd3 (by norm_num) hkn hp
    · rcases e30 with e | e
      · exact no_len_of_dvd hb (by norm_num) (by norm_num : 1 < 29) e (by norm_num) hkn hp
      · exact e k hk hkn hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc (Or.inl h23) (Or.inl h29)
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 _ ha hc c30
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc (Or.inl h23) (Or.inr c30)
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 _ h29 ha hc c24
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc (Or.inr c24) (Or.inl h29)
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 _ _ ha hc c24 c30
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 ha hc (Or.inr c24) (Or.inr c30)

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
