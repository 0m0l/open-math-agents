import OMAStatements.S_oeis_a387889

-- Reduction oeis-a387889.R1 of A387889: First difference of consecutive odd perfect powers (no perfect power between them).
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A387889 to a finite witness and large odd perfect-power gap exclusions

We prove directly that:
* `GapAt 25 2` holds (since `25 = 5^2`, `27 = 3^3`, and `26` is not a perfect power).
* Every recorded gap in `GapAt` is a positive even integer, so any descent below `10` must land at
  `gap ∈ {2, 4, 6, 8}`.
* Up to `121`, the only odd perfect powers are `9, 25, 27, 49, 81, 121`, and the only recorded odd
  gaps with `start < 121` is `(25, 2)` and with `start ≤ 121, gap ≤ 8` are `(25, 2)` and `(121, 4)`.
  Neither `(25, 2)` nor `(121, 4)` can be the target of a strict descent.

This reduces the conjecture to:
* `H1`: `DescentTo 10` (witnessed by `(1331, 38) -> (2187, 10)`).
* `H2`: no odd consecutive perfect-power gap of size `2` starts above `25`.
* `H3`: no odd consecutive perfect-power gap of size `4` starts above `121`.
* `H4`: no odd consecutive perfect-power gap of size `6` or `8` starts above `121`.
-/

namespace OMA.R_oeis_a387889_R1

open OMA.S_oeis_a387889

/-- Finite witness that `10` is a descent value (e.g. `(1331, 38) -> (2187, 10)`). -/
def H1 : Prop := DescentTo 10

/-- No odd consecutive perfect powers above `25` differ by `2`. -/
def H2 : Prop := ∀ s : ℕ, 25 < s → ¬ GapAt s 2

/-- No odd consecutive perfect powers above `121` differ by `4`. -/
def H3 : Prop := ∀ s : ℕ, 121 < s → ¬ GapAt s 4

/-- No odd consecutive perfect powers above `121` differ by `6` or `8`. -/
def H4 : Prop := ∀ s : ℕ, 121 < s → ¬ GapAt s 6 ∧ ¬ GapAt s 8

lemma gap_at_25_2 : GapAt 25 2 := by
  refine ⟨by decide, by decide, by norm_num,
    ⟨5, 2, by norm_num, by norm_num, by norm_num⟩,
    ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro n h1 h2 ⟨b, e, hb, he, hbe⟩
  have hn : n = 26 := by omega
  subst hn
  have hev : Even (b ^ e) := by rw [← hbe]; decide
  have heb : Even b := (Nat.even_pow.mp hev).1
  obtain ⟨k, rfl⟩ := heb
  have h4 : 4 ∣ 2 ^ e := by
    have : 2 ^ 2 ∣ 2 ^ e := Nat.pow_dvd_pow 2 he
    simpa using this
  have hpow : (k + k) ^ e = 2 ^ e * k ^ e := by
    rw [show k + k = 2 * k by omega, mul_pow]
  have hd : 4 ∣ 26 := by
    rw [hbe, hpow]
    exact dvd_mul_of_dvd_left h4 _
  norm_num at hd

lemma odd_pp_le_129 {n : ℕ} (hodd : Odd n) (hle : n ≤ 129) (hp : PerfectPower n) :
    n = 9 ∨ n = 25 ∨ n = 27 ∨ n = 49 ∨ n = 81 ∨ n = 121 ∨ n = 125 := by
  obtain ⟨b, e, hb, he, rfl⟩ := hp
  have hob : Odd b := by
    by_contra hne
    have heb : Even b := Nat.not_odd_iff_even.mp hne
    have hev : Even (b ^ e) := heb.pow_of_ne_zero (by omega)
    exact (Nat.not_odd_iff_even.mpr hev) hodd
  have hb3 : 3 ≤ b := by
    obtain ⟨m, rfl⟩ := hob
    omega
  have hb11 : b ≤ 11 := by
    by_contra hgt
    have h1 : 144 ≤ b ^ 2 := by nlinarith
    have h2 : b ^ 2 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    omega
  have he4 : e ≤ 4 := by
    by_contra hgt
    have h1 : 3 ^ 5 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb3 e
    omega
  interval_cases b <;> interval_cases e <;>
    first | omega | exact absurd hodd (by decide) | norm_num

lemma no_gap_at_of_le_121 {s g : ℕ} (hs : s ≤ 121) (hg : g ≤ 8) (h : GapAt s g) :
    (s = 25 ∧ g = 2) ∨ (s = 121 ∧ g = 4) := by
  have h1 := odd_pp_le_129 h.1 (by omega) h.2.2.2.1
  have h2 := odd_pp_le_129 h.2.1 (by omega) h.2.2.2.2.1
  have hpos : 0 < g := h.2.2.1
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega

lemma gap_before_121 {s prev : ℕ} (hlt : s < 121) (h : GapAt s prev) :
    s = 25 ∧ prev = 2 := by
  have h1 := odd_pp_le_129 h.1 (by omega) h.2.2.2.1
  have hpos : 0 < prev := h.2.2.1
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hle : 9 + prev ≤ 16 := by
      by_contra hgt
      exact h.2.2.2.2.2 16 (by norm_num) (by omega)
        ⟨4, 2, by norm_num, by norm_num, by norm_num⟩
    have h2 := odd_pp_le_129 h.2.1 (by omega) h.2.2.2.2.1
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
  · have hle : 25 + prev ≤ 27 := by
      by_contra hgt
      exact h.2.2.2.2.2 27 (by norm_num) (by omega)
        ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
    have h2 := odd_pp_le_129 h.2.1 (by omega) h.2.2.2.2.1
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
  · have hle : 27 + prev ≤ 32 := by
      by_contra hgt
      exact h.2.2.2.2.2 32 (by norm_num) (by omega)
        ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
    have h2 := odd_pp_le_129 h.2.1 (by omega) h.2.2.2.2.1
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
  · have hle : 49 + prev ≤ 64 := by
      by_contra hgt
      exact h.2.2.2.2.2 64 (by norm_num) (by omega)
        ⟨8, 2, by norm_num, by norm_num, by norm_num⟩
    have h2 := odd_pp_le_129 h.2.1 (by omega) h.2.2.2.2.1
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
  · have hle : 81 + prev ≤ 100 := by
      by_contra hgt
      exact h.2.2.2.2.2 100 (by norm_num) (by omega)
        ⟨10, 2, by norm_num, by norm_num, by norm_num⟩
    have h2 := odd_pp_le_129 h.2.1 (by omega) h.2.2.2.2.1
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
  · omega
  · omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a387889.main := by
  intro h1 h2 h3 h4
  refine ⟨⟨25, gap_at_25_2, ?_⟩, ⟨h1, ?_⟩⟩
  · intro s hs
    by_cases hle : s ≤ 121
    · rcases no_gap_at_of_le_121 hle (by norm_num) hs with ⟨rfl, _⟩ | ⟨_, hcontra⟩
      · rfl
      · omega
    · exact absurd hs (h2 s (by omega))
  · intro g hg
    by_contra hlt
    push Not at hlt
    obtain ⟨start, next, prev, hsn, hgp, hstart, hnext, _⟩ := hg
    have hevg : Even g := by
      obtain ⟨a, ha⟩ := hnext.1
      obtain ⟨b, hb⟩ := hnext.2.1
      exact ⟨b - a, by omega⟩
    have hpos : 0 < g := hnext.2.2.1
    have hgcases : g = 2 ∨ g = 4 ∨ g = 6 ∨ g = 8 := by
      obtain ⟨k, rfl⟩ := hevg
      omega
    by_cases hle : next ≤ 121
    · rcases no_gap_at_of_le_121 hle (by omega) hnext with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := gap_before_121 (by omega) hstart
        omega
      · have := gap_before_121 hsn hstart
        omega
    · rcases hgcases with rfl | rfl | rfl | rfl
      · exact h2 next (by omega) hnext
      · exact h3 next (by omega) hnext
      · exact (h4 next (by omega)).1 hnext
      · exact (h4 next (by omega)).2 hnext

end OMA.R_oeis_a387889_R1
