import OMAReductions.R_oeis_a338139_R1_H2_R1

/-!
Scaling all four coordinates by two multiplies both quadratic forms by four.
Thus the open tail reduces to inputs not divisible by four; a finite bridge
and explicit two-square shifts remove further cases.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a338139_R1_H2_R1_H2_R1

private def Good (n : ℕ) : Prop :=
  ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

theorem scale4 {n : ℕ} (h : Good n) : Good (4 * n) := by
  rcases h with ⟨x, y, z, w, k, hzw, hn, hq⟩
  refine ⟨2*x, 2*y, 2*z, 2*w, k+2, by omega, ?_, ?_⟩
  · rw [hn]
    ring
  · push_cast
    rw [pow_add]
    linear_combination 4 * hq

private theorem from_shift {n b z w : ℕ}
    (hb : (∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10)
    (hn : n = b + z ^ 2 + w ^ 2) : Good n := by
  suffices hw : ∃ x y k : ℕ, b = x^2 + y^2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k by
    rcases hw with ⟨x, y, k, hxy, hq⟩
    rcases le_total z w with h | h
    · exact ⟨x, y, z, w, k, h, by rw [hn, hxy], hq⟩
    · exact ⟨x, y, w, z, k, h, by rw [hn, hxy]; ac_rfl, hq⟩
  rcases hb with ⟨r, rfl⟩ | rfl | rfl | rfl
  · refine ⟨2^r, 0, r*2, ?_, ?_⟩
    · rw [← pow_mul, Nat.mul_comm r 2, pow_mul]
      simp
    · push_cast
      simp [pow_mul]
  · exact ⟨1, 1, 4, by decide, by decide⟩
  · exact ⟨2, 1, 3, by decide, by decide⟩
  · exact ⟨3, 1, 1, by decide, by decide⟩

private structure Row where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  k : ℕ
  deriving Inhabited

private def Row.valid (n : ℕ) (r : Row) : Bool :=
  decide (r.z ≤ r.w ∧ n = r.x^2 + r.y^2 + r.z^2 + r.w^2 ∧
    (r.x^2 + 26 * r.y^2 - 11 * r.x * r.y : ℤ) = 2 ^ r.k)

private theorem Row.good {n : ℕ} (r : Row) (h : r.valid n = true) : Good n := by
  exact ⟨r.x, r.y, r.z, r.w, r.k, of_decide_eq_true h⟩

private def rows0 : List Row := [
  ⟨2, 0, 3, 10, 2⟩,
  ⟨1, 0, 7, 8, 0⟩,
  ⟨1, 1, 7, 8, 4⟩,
  ⟨3, 1, 5, 9, 1⟩,
  ⟨1, 0, 4, 10, 0⟩,
  ⟨1, 0, 6, 9, 0⟩,
  ⟨1, 1, 6, 9, 4⟩,
  ⟨2, 0, 4, 10, 2⟩,
  ⟨2, 0, 6, 9, 2⟩,
  ⟨1, 0, 0, 11, 0⟩,
  ⟨1, 0, 1, 11, 0⟩,
  ⟨1, 1, 1, 11, 4⟩,
  ⟨2, 0, 0, 11, 2⟩,
  ⟨1, 0, 2, 11, 0⟩,
  ⟨1, 1, 2, 11, 4⟩,
  ⟨8, 0, 0, 8, 6⟩]

private theorem rows0_checked : ∀ i : Fin 16,
    ((rows0[i.val]?).getD default).valid (113 + i.val) = true := by decide +kernel

private def rows1 : List Row := [
  ⟨1, 0, 8, 8, 0⟩,
  ⟨1, 1, 8, 8, 4⟩,
  ⟨1, 0, 3, 11, 0⟩,
  ⟨1, 1, 3, 11, 4⟩,
  ⟨2, 1, 8, 8, 3⟩,
  ⟨2, 0, 3, 11, 2⟩,
  ⟨2, 1, 3, 11, 3⟩,
  ⟨2, 2, 8, 8, 6⟩,
  ⟨1, 0, 6, 10, 0⟩,
  ⟨1, 0, 4, 11, 0⟩,
  ⟨1, 1, 4, 11, 4⟩,
  ⟨2, 0, 6, 10, 2⟩,
  ⟨2, 0, 4, 11, 2⟩,
  ⟨2, 1, 4, 11, 3⟩,
  ⟨9, 1, 5, 6, 3⟩,
  ⟨2, 2, 6, 10, 6⟩]

private theorem rows1_checked : ∀ i : Fin 16,
    ((rows1[i.val]?).getD default).valid (129 + i.val) = true := by decide +kernel

private def rows2 : List Row := [
  ⟨1, 0, 0, 12, 0⟩,
  ⟨1, 0, 1, 12, 0⟩,
  ⟨1, 0, 5, 11, 0⟩,
  ⟨1, 1, 5, 11, 4⟩,
  ⟨1, 0, 2, 12, 0⟩,
  ⟨1, 0, 7, 10, 0⟩,
  ⟨1, 1, 7, 10, 4⟩,
  ⟨2, 0, 2, 12, 2⟩,
  ⟨2, 0, 7, 10, 2⟩,
  ⟨1, 0, 3, 12, 0⟩,
  ⟨1, 1, 3, 12, 4⟩,
  ⟨2, 2, 2, 12, 6⟩,
  ⟨2, 0, 3, 12, 2⟩,
  ⟨1, 0, 6, 11, 0⟩,
  ⟨1, 1, 6, 11, 4⟩,
  ⟨4, 0, 0, 12, 4⟩]

private theorem rows2_checked : ∀ i : Fin 16,
    ((rows2[i.val]?).getD default).valid (145 + i.val) = true := by decide +kernel

private def rows3 : List Row := [
  ⟨1, 0, 4, 12, 0⟩,
  ⟨1, 1, 4, 12, 4⟩,
  ⟨1, 0, 9, 9, 0⟩,
  ⟨1, 1, 9, 9, 4⟩,
  ⟨1, 0, 8, 10, 0⟩,
  ⟨1, 1, 8, 10, 4⟩,
  ⟨2, 1, 9, 9, 3⟩,
  ⟨2, 0, 8, 10, 2⟩,
  ⟨2, 1, 8, 10, 3⟩,
  ⟨1, 0, 0, 13, 0⟩,
  ⟨1, 0, 1, 13, 0⟩,
  ⟨1, 1, 1, 13, 4⟩,
  ⟨2, 0, 0, 13, 2⟩,
  ⟨1, 0, 2, 13, 0⟩,
  ⟨1, 1, 2, 13, 4⟩,
  ⟨4, 0, 4, 12, 4⟩]

private theorem rows3_checked : ∀ i : Fin 16,
    ((rows3[i.val]?).getD default).valid (161 + i.val) = true := by decide +kernel

private def rows4 : List Row := [
  ⟨2, 0, 2, 13, 2⟩,
  ⟨2, 1, 2, 13, 3⟩,
  ⟨1, 0, 3, 13, 0⟩,
  ⟨1, 1, 3, 13, 4⟩,
  ⟨1, 0, 6, 12, 0⟩,
  ⟨1, 0, 9, 10, 0⟩,
  ⟨1, 1, 9, 10, 4⟩,
  ⟨2, 0, 6, 12, 2⟩,
  ⟨2, 0, 9, 10, 2⟩,
  ⟨1, 0, 4, 13, 0⟩,
  ⟨1, 1, 4, 13, 4⟩,
  ⟨2, 2, 6, 12, 6⟩,
  ⟨2, 0, 4, 13, 2⟩,
  ⟨2, 1, 4, 13, 3⟩,
  ⟨3, 1, 9, 10, 1⟩,
  ⟨4, 4, 4, 12, 8⟩]

private theorem rows4_checked : ∀ i : Fin 16,
    ((rows4[i.val]?).getD default).valid (177 + i.val) = true := by decide +kernel

private def rows5 : List Row := [
  ⟨2, 2, 4, 13, 6⟩,
  ⟨1, 0, 7, 12, 0⟩,
  ⟨1, 0, 5, 13, 0⟩,
  ⟨1, 1, 5, 13, 4⟩,
  ⟨1, 0, 0, 14, 0⟩,
  ⟨1, 0, 1, 14, 0⟩,
  ⟨1, 1, 1, 14, 4⟩,
  ⟨2, 0, 0, 14, 2⟩,
  ⟨1, 0, 2, 14, 0⟩,
  ⟨1, 1, 2, 14, 4⟩,
  ⟨1, 0, 9, 11, 0⟩,
  ⟨1, 1, 9, 11, 4⟩,
  ⟨2, 1, 2, 14, 3⟩,
  ⟨1, 0, 3, 14, 0⟩,
  ⟨1, 1, 3, 14, 4⟩,
  ⟨2, 2, 2, 14, 6⟩]

private theorem rows5_checked : ∀ i : Fin 16,
    ((rows5[i.val]?).getD default).valid (193 + i.val) = true := by decide +kernel

private def rows6 : List Row := [
  ⟨1, 0, 8, 12, 0⟩,
  ⟨1, 1, 8, 12, 4⟩,
  ⟨8, 1, 5, 11, 1⟩,
  ⟨2, 0, 8, 12, 2⟩,
  ⟨1, 0, 4, 14, 0⟩,
  ⟨1, 1, 4, 14, 4⟩,
  ⟨3, 1, 3, 14, 1⟩,
  ⟨2, 0, 4, 14, 2⟩,
  ⟨2, 1, 4, 14, 3⟩,
  ⟨3, 1, 8, 12, 1⟩,
  ⟨1, 0, 7, 13, 0⟩,
  ⟨1, 1, 7, 13, 4⟩,
  ⟨4, 0, 3, 14, 4⟩,
  ⟨1, 0, 5, 14, 0⟩,
  ⟨1, 1, 5, 14, 4⟩,
  ⟨4, 0, 8, 12, 4⟩]

private theorem rows6_checked : ∀ i : Fin 16,
    ((rows6[i.val]?).getD default).valid (209 + i.val) = true := by decide +kernel

private def rows7 : List Row := [
  ⟨2, 0, 5, 14, 2⟩,
  ⟨1, 0, 0, 15, 0⟩,
  ⟨1, 0, 1, 15, 0⟩,
  ⟨1, 1, 1, 15, 4⟩,
  ⟨2, 0, 0, 15, 2⟩,
  ⟨1, 0, 2, 15, 0⟩,
  ⟨1, 1, 2, 15, 4⟩,
  ⟨4, 2, 4, 14, 5⟩,
  ⟨1, 0, 6, 14, 0⟩,
  ⟨1, 0, 8, 13, 0⟩,
  ⟨1, 0, 3, 15, 0⟩,
  ⟨1, 1, 3, 15, 4⟩,
  ⟨2, 0, 8, 13, 2⟩,
  ⟨2, 0, 3, 15, 2⟩,
  ⟨2, 1, 3, 15, 3⟩,
  ⟨2, 2, 6, 14, 6⟩]

private theorem rows7_checked : ∀ i : Fin 16,
    ((rows7[i.val]?).getD default).valid (225 + i.val) = true := by decide +kernel

private def rows8 : List Row := [
  ⟨2, 2, 8, 13, 6⟩,
  ⟨1, 0, 4, 15, 0⟩,
  ⟨1, 0, 11, 11, 0⟩,
  ⟨1, 1, 11, 11, 4⟩,
  ⟨1, 0, 10, 12, 0⟩,
  ⟨1, 0, 7, 14, 0⟩,
  ⟨1, 1, 7, 14, 4⟩,
  ⟨2, 0, 10, 12, 2⟩,
  ⟨2, 0, 7, 14, 2⟩,
  ⟨2, 1, 7, 14, 3⟩,
  ⟨1, 0, 5, 15, 0⟩,
  ⟨1, 1, 5, 15, 4⟩,
  ⟨2, 2, 7, 14, 6⟩,
  ⟨2, 0, 5, 15, 2⟩,
  ⟨2, 1, 5, 15, 3⟩,
  ⟨8, 8, 8, 8, 10⟩]

private theorem rows8_checked : ∀ i : Fin 16,
    ((rows8[i.val]?).getD default).valid (241 + i.val) = true := by decide +kernel

private def rows9 : List Row := [
  ⟨1, 0, 0, 16, 0⟩,
  ⟨1, 0, 1, 16, 0⟩,
  ⟨1, 1, 1, 16, 4⟩,
  ⟨2, 0, 0, 16, 2⟩,
  ⟨1, 0, 2, 16, 0⟩,
  ⟨1, 0, 6, 15, 0⟩,
  ⟨1, 1, 6, 15, 4⟩,
  ⟨2, 0, 2, 16, 2⟩,
  ⟨2, 0, 6, 15, 2⟩,
  ⟨1, 0, 3, 16, 0⟩,
  ⟨1, 1, 3, 16, 4⟩,
  ⟨2, 2, 2, 16, 6⟩,
  ⟨2, 0, 3, 16, 2⟩,
  ⟨1, 0, 10, 13, 0⟩,
  ⟨1, 1, 10, 13, 4⟩,
  ⟨4, 0, 0, 16, 4⟩]

private theorem rows9_checked : ∀ i : Fin 16,
    ((rows9[i.val]?).getD default).valid (257 + i.val) = true := by decide +kernel

private def rows10 : List Row := [
  ⟨1, 0, 4, 16, 0⟩,
  ⟨1, 1, 4, 16, 4⟩,
  ⟨1, 0, 7, 15, 0⟩,
  ⟨1, 1, 7, 15, 4⟩,
  ⟨2, 1, 4, 16, 3⟩,
  ⟨1, 0, 9, 14, 0⟩,
  ⟨1, 1, 9, 14, 4⟩,
  ⟨2, 2, 4, 16, 6⟩,
  ⟨2, 0, 9, 14, 2⟩,
  ⟨1, 0, 5, 16, 0⟩,
  ⟨1, 1, 5, 16, 4⟩,
  ⟨3, 1, 7, 15, 1⟩,
  ⟨2, 0, 5, 16, 2⟩,
  ⟨2, 1, 5, 16, 3⟩,
  ⟨3, 1, 9, 14, 1⟩,
  ⟨4, 0, 4, 16, 4⟩]

private theorem rows10_checked : ∀ i : Fin 16,
    ((rows10[i.val]?).getD default).valid (273 + i.val) = true := by decide +kernel

private def rows11 : List Row := [
  ⟨1, 0, 12, 12, 0⟩,
  ⟨1, 0, 0, 17, 0⟩,
  ⟨1, 0, 1, 17, 0⟩,
  ⟨1, 1, 1, 17, 4⟩,
  ⟨1, 0, 6, 16, 0⟩,
  ⟨1, 0, 2, 17, 0⟩,
  ⟨1, 1, 2, 17, 4⟩,
  ⟨2, 0, 6, 16, 2⟩,
  ⟨1, 0, 10, 14, 0⟩,
  ⟨1, 1, 10, 14, 4⟩,
  ⟨1, 0, 3, 17, 0⟩,
  ⟨1, 1, 3, 17, 4⟩]

private theorem rows11_checked : ∀ i : Fin 12,
    ((rows11[i.val]?).getD default).valid (289 + i.val) = true := by decide +kernel

private theorem bridgeRow {size : ℕ} (n lo : ℕ) (rows : List Row)
    (hrows : ∀ i : Fin size, ((rows[i.val]?).getD default).valid (lo + i.val) = true)
    (hl : lo ≤ n) (hh : n < lo + size) : Good n := by
  let i : Fin size := ⟨n - lo, by omega⟩
  have he : lo + i.val = n := by dsimp [i]; omega
  rw [← he]
  exact Row.good _ (hrows i)

private theorem bridge (n : ℕ) (hl : 113 ≤ n) (hh : n ≤ 300) : Good n := by
  by_cases h0 : n ≤ 128
  · exact bridgeRow n 113 rows0 rows0_checked (by omega) (by omega)
  by_cases h1 : n ≤ 144
  · exact bridgeRow n 129 rows1 rows1_checked (by omega) (by omega)
  by_cases h2 : n ≤ 160
  · exact bridgeRow n 145 rows2 rows2_checked (by omega) (by omega)
  by_cases h3 : n ≤ 176
  · exact bridgeRow n 161 rows3 rows3_checked (by omega) (by omega)
  by_cases h4 : n ≤ 192
  · exact bridgeRow n 177 rows4 rows4_checked (by omega) (by omega)
  by_cases h5 : n ≤ 208
  · exact bridgeRow n 193 rows5 rows5_checked (by omega) (by omega)
  by_cases h6 : n ≤ 224
  · exact bridgeRow n 209 rows6 rows6_checked (by omega) (by omega)
  by_cases h7 : n ≤ 240
  · exact bridgeRow n 225 rows7 rows7_checked (by omega) (by omega)
  by_cases h8 : n ≤ 256
  · exact bridgeRow n 241 rows8 rows8_checked (by omega) (by omega)
  by_cases h9 : n ≤ 272
  · exact bridgeRow n 257 rows9 rows9_checked (by omega) (by omega)
  by_cases h10 : n ≤ 288
  · exact bridgeRow n 273 rows10 rows10_checked (by omega) (by omega)
  exact bridgeRow n 289 rows11 rows11_checked (by omega) (by omega)


/-- The even branch after reduction by four and removal of fixed shifts. -/
def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n % 4 = 2 →
    (¬ ∃ b z w : ℕ, ((∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10) ∧
      n = b + z ^ 2 + w ^ 2) →
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

/-- The odd branch with the same shift families removed. -/
def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n % 2 = 1 →
    (¬ ∃ b z w : ℕ, ((∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10) ∧
      n = b + z ^ 2 + w ^ 2) →
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

theorem main : H1 → H2 → OMA.R_oeis_a338139_R1_H2_R1.H2 := by
  intro he ho n hn _
  suffices hs : ∀ m : ℕ, 113 ≤ m → Good m from hs n (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hl
    by_cases hb : m ≤ 450
    · by_cases hc : m ≤ 300
      · exact bridge m hl hc
      · exact OMA.R_oeis_a338139_R1_H2_R1.H1_holds m (by omega) hb (by omega)
    by_cases hf : m % 4 = 0
    · have hm : 4 * (m / 4) = m := by omega
      rw [← hm]
      exact scale4 (ih (m / 4) (by omega) (by omega))
    by_cases hs : ∃ b z w : ℕ, ((∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10) ∧
      m = b + z ^ 2 + w ^ 2
    · obtain ⟨b, z, w, h, hsum⟩ := hs
      exact from_shift h hsum
    by_cases hm : m % 4 = 2
    · exact he m (by omega) hm hs
    · exact ho m (by omega) (by omega) hs

end OMA.R_oeis_a338139_R1_H2_R1_H2_R1
