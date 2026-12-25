import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1

-- Reduction mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1 of step mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Length-32 and length-38 near-repunits for bases with 6469693230 | b - 1

The step asks, for an odd base `b >= 19` with every prime from `3` to `29`
dividing `b - 1` and both length-4 candidates composite, for a prime
`R n b - b^k` with `32 <= n` and `1 <= k <= n-2`. Witnesses for odd bases have
even length, and a witness of length `n` needs `gcd (b-1) (n-1) = 1`. So
lengths 34, 36 and 40 never help (`3 | 33`, `5 | 35`, `3 | 39`). Testing
lengths 32 and 38 pushes any remaining witness to `42 <= n`.

When `31 | b - 1`, all thirty length-32 candidates are multiples of 31, and
when `37 | b - 1`, all thirty-six length-38 candidates are multiples of 37.
Splitting on `31 | b - 1` and `37 | b - 1` yields four leaves `H1` through `H4`,
all asking for a witness with `42 <= n`. The converse records that all four
leaves follow from the parent target.
-/

open Finset
open OMA.S_mo_516812
open OMA.NearRepunit

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1

/-- Bases with `31 | b - 1` and `37 | b - 1`: lengths 32 and 38 never give a prime. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
    31 ∣ b - 1 → 37 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ∃ n k : ℕ, 42 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `31 | b - 1` and `¬ 37 | b - 1`, where all length-38 candidates
are composite. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
    31 ∣ b - 1 → ¬ 37 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ¬ (R 38 b - b^k).Prime) →
    ∃ n k : ℕ, 42 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `¬ 31 | b - 1` and `37 | b - 1`, where all length-32 candidates
are composite. -/
def H3 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
    ¬ 31 ∣ b - 1 → 37 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 30 → ¬ (R 32 b - b^k).Prime) →
    ∃ n k : ℕ, 42 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `¬ 31 | b - 1` and `¬ 37 | b - 1`, where all length-32 and all
length-38 candidates are composite. -/
def H4 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
    ¬ 31 ∣ b - 1 → ¬ 37 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 30 → ¬ (R 32 b - b^k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 36 → ¬ (R 38 b - b^k).Prime) →
    ∃ n k : ℕ, 42 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc
  by_cases w32 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 30 ∧ (R 32 b - b^k).Prime
  · obtain ⟨k, hk, hk30, hp⟩ := w32
    exact ⟨32, k, le_refl _, hk, hk30, hp⟩
  by_cases w38 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 36 ∧ (R 38 b - b^k).Prime
  · obtain ⟨k, hk, hk36, hp⟩ := w38
    exact ⟨38, k, by norm_num, hk, hk36, hp⟩
  have c32 : ∀ k : ℕ, 1 ≤ k → k ≤ 30 → ¬ (R 32 b - b^k).Prime :=
    fun k hk hk' hp ↦ w32 ⟨k, hk, hk', hp⟩
  have c38 : ∀ k : ℕ, 1 ≤ k → k ≤ 36 → ¬ (R 38 b - b^k).Prime :=
    fun k hk hk' hp ↦ w38 ⟨k, hk, hk', hp⟩
  have lift : (∃ n k : ℕ, 42 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime) →
      ∃ n k : ℕ, 32 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime := by
    rintro ⟨n, k, hn, hk, hkn, hp⟩
    exact ⟨n, k, (by norm_num : 32 ≤ 42).trans hn, hk, hkn, hp⟩
  by_cases h31 : 31 ∣ b - 1 <;> by_cases h37 : 37 ∣ b - 1
  · exact lift (h1 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc)
  · exact lift (h2 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc c38)
  · exact lift (h3 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc c32)
  · exact lift (h4 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc c32 c38)

theorem even_window42 {n : ℕ} (hev : Even n) (h1 : 32 ≤ n) (h2 : n < 42) :
    n = 32 ∨ n = 34 ∨ n = 36 ∨ n = 38 ∨ n = 40 := by
  obtain ⟨m, rfl⟩ := hev
  omega

theorem no_len_dvd {b n k d : ℕ} (hb : 19 ≤ b) (hn : 3 ≤ n) (hd : 1 < d)
    (hdb : d ∣ b - 1) (hdn : d ∣ n - 1) (hkn : k ≤ n - 2)
    (hp : (R n b - b^k).Prime) : False :=
  Nat.not_coprime_of_dvd_of_dvd hd hdb hdn (gcd_base_length (by omega) hn hkn hp)

/-- All four leaves follow from the parent target. -/
theorem converse (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H1) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  have key : ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
      11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
      ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
      (31 ∣ b - 1 ∨ ∀ k : ℕ, 1 ≤ k → k ≤ 30 → ¬ (R 32 b - b^k).Prime) →
      (37 ∣ b - 1 ∨ ∀ k : ℕ, 1 ≤ k → k ≤ 36 → ¬ (R 38 b - b^k).Prime) →
      ∃ n k : ℕ, 42 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime := by
    intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc e32 e38
    obtain ⟨n, k, hn, hk, hkn, hp⟩ := h b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc
    have hev := even_length_of_odd_base ((by norm_num : 2 ≤ 19).trans hb) ho
      ((by norm_num : 3 ≤ 32).trans hn) hkn hp
    refine ⟨n, k, ?_, hk, hkn, hp⟩
    by_contra! hlt
    rcases even_window42 hev hn hlt with rfl | rfl | rfl | rfl | rfl
    · rcases e32 with e | e
      · exact no_len_dvd hb (by norm_num) (by norm_num : 1 < 31) e (by norm_num) hkn hp
      · exact e k hk hkn hp
    · exact no_len_dvd hb (by norm_num) (by norm_num : 1 < 3) hd3 (by norm_num) hkn hp
    · exact no_len_dvd hb (by norm_num) (by norm_num : 1 < 5) h5 (by norm_num) hkn hp
    · rcases e38 with e | e
      · exact no_len_dvd hb (by norm_num) (by norm_num : 1 < 37) e (by norm_num) hkn hp
      · exact e k hk hkn hp
    · exact no_len_dvd hb (by norm_num) (by norm_num : 1 < 3) hd3 (by norm_num) hkn hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc (Or.inl h31) (Or.inl h37)
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 _ ha hc c38
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc (Or.inl h31) (Or.inr c38)
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 _ h37 ha hc c32
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc (Or.inr c32) (Or.inl h37)
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 _ _ ha hc c32 c38
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 ha hc (Or.inr c32) (Or.inr c38)

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
