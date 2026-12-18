import OMAReductions.R_Erdos675_erdos_675_parts_i_R1_H2_R2

/-!
# Erdos675.erdos_675.parts.i.R1.H2.R2.H1: a common shift for three sums of two squares

For integers `a, b, c` with `b - c` not `2 (mod 4)`, write `b - c = n^2 - n'^2`, take `e` large
with `e ≡ 1 + n^2 - (b - a) (mod 2)`, put `s = (1 + n^2 - (b - a) - e^2) / 2` and
`t = s^2 + e^2 - a > 0`. Then `a + t = s^2 + e^2`, `b + t = (s-1)^2 + n^2` and
`c + t = (s-1)^2 + n'^2`. Among three numbers some pairwise difference is not `2 (mod 4)`,
so relabelling covers every triple.
-/

namespace OMA.W60Erdos675

/-- Core identity: for integers `a b c` whose difference `b - c` is not `2 mod 4`, some positive
shift `t` puts all of `a + t`, `b + t`, `c + t` among sums of two squares.
With `n^2 - n'^2 = b - c`, `e` large of the right parity and `s = (1 + n^2 - e^2 - (b - a)) / 2`,
put `t = s^2 + e^2 - a`; then `b + t = (s-1)^2 + n^2` and `c + t = (s-1)^2 + n'^2`. -/
theorem key_shift (a b c : ℤ) (h : (b - c) % 4 ≠ 2) :
    ∃ t : ℕ, 0 < t ∧ (∃ x y : ℤ, a + t = x ^ 2 + y ^ 2) ∧ (∃ x y : ℤ, b + t = x ^ 2 + y ^ 2) ∧
      (∃ x y : ℤ, c + t = x ^ 2 + y ^ 2) := by
  obtain ⟨n, n', hn⟩ : ∃ n n' : ℤ, n ^ 2 - n' ^ 2 = b - c := by
    rcases Int.emod_two_eq_zero_or_one (b - c) with h2 | h2
    · obtain ⟨k, hk⟩ : ∃ k, b - c = 4 * k := ⟨(b - c) / 4, by omega⟩
      exact ⟨k + 1, k - 1, by rw [hk]; ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, b - c = 2 * k + 1 := ⟨(b - c) / 2, by omega⟩
      exact ⟨k + 1, k, by rw [hk]; ring⟩
  set q : ℤ := 1 + n ^ 2 - (b - a) with hq
  set e : ℤ := 2 * (|a| + 2) + q % 2 with he
  have hq2 : 0 ≤ q % 2 := Int.emod_nonneg _ (by norm_num)
  have he_pos : 2 * |a| + 4 ≤ e := by rw [he]; linarith
  have hpar : (q - e ^ 2) % 2 = 0 := by
    have : e ^ 2 = e * e := by ring
    rw [this]
    have h1 : e % 2 = q % 2 := by rw [he]; omega
    rw [Int.sub_emod, Int.mul_emod, h1]
    rcases Int.emod_two_eq_zero_or_one q with h3 | h3 <;> simp [h3]
  obtain ⟨s, hs⟩ : ∃ s, q - e ^ 2 = 2 * s := ⟨(q - e ^ 2) / 2, by omega⟩
  have habs : a ≤ |a| := le_abs_self a
  have habs0 : 0 ≤ |a| := abs_nonneg a
  have he2 : a < e ^ 2 := by nlinarith
  have htpos : 0 < s ^ 2 + e ^ 2 - a := by nlinarith [sq_nonneg s]
  refine ⟨(s ^ 2 + e ^ 2 - a).toNat, by omega, ?_, ?_, ?_⟩
  · refine ⟨s, e, ?_⟩
    rw [Int.toNat_of_nonneg htpos.le]; ring
  · refine ⟨s - 1, n, ?_⟩
    rw [Int.toNat_of_nonneg htpos.le]
    have : 2 * s = 1 + n ^ 2 - (b - a) - e ^ 2 := by rw [← hs]
    nlinarith
  · refine ⟨s - 1, n', ?_⟩
    rw [Int.toNat_of_nonneg htpos.le]
    have : 2 * s = 1 + n ^ 2 - (b - a) - e ^ 2 := by rw [← hs]
    nlinarith

theorem toNatSq {m : ℕ} {t : ℕ} (h : ∃ x y : ℤ, (m : ℤ) + t = x ^ 2 + y ^ 2) :
    ∃ x y : ℕ, m + t = x ^ 2 + y ^ 2 := by
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨x.natAbs, y.natAbs, ?_⟩
  have : ((m + t : ℕ) : ℤ) = ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast; rw [sq_abs, sq_abs]; exact hxy
  exact_mod_cast this

theorem common_shift (a b c : ℕ) :
    ∃ t : ℕ, 0 < t ∧ (∃ x y : ℕ, a + t = x ^ 2 + y ^ 2) ∧ (∃ x y : ℕ, b + t = x ^ 2 + y ^ 2) ∧
      (∃ x y : ℕ, c + t = x ^ 2 + y ^ 2) := by
  by_cases h1 : ((b : ℤ) - c) % 4 = 2
  · by_cases h2 : ((a : ℤ) - c) % 4 = 2
    · have h3 : ((a : ℤ) - b) % 4 ≠ 2 := by omega
      obtain ⟨t, ht, hc, ha, hb⟩ := key_shift (c : ℤ) a b h3
      exact ⟨t, ht, toNatSq ha, toNatSq hb, toNatSq hc⟩
    · obtain ⟨t, ht, hb, ha, hc⟩ := key_shift (b : ℤ) a c h2
      exact ⟨t, ht, toNatSq ha, toNatSq hb, toNatSq hc⟩
  · obtain ⟨t, ht, ha, hb, hc⟩ := key_shift (a : ℤ) b c h1
    exact ⟨t, ht, toNatSq ha, toNatSq hb, toNatSq hc⟩

end OMA.W60Erdos675

theorem OMA.solution : OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R2.H1 := by
  intro a _ b _ c _ _ _ _ _ _ _
  obtain ⟨t, ht, ha, hb, hc⟩ := OMA.W60Erdos675.common_shift a b c
  exact ⟨t, ht, ha, hb, hc⟩
