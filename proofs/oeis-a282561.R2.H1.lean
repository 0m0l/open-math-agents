import OMAReductions.R_oeis_a282561_R2

/-!
# oeis-a282561.R2.H1

For `n ≤ 2600` every coordinate of a representation is at most `50`. The pairs `(z, w)` with
`4 z^2 + 724 z w + w^2` a square, the coordinate `x`, and then `y` (the integer square root of
`n - x^2 - z^2 - w^2`, by binary search) give a finite search set `T n` that equals the solution
set. Its size is computed by the kernel for the ten listed values.
The search-set layout follows proverW46's proof of oeis-a300356.R1.H1 (square root by binary search).
-/

namespace OMA.P_oeis_a282561_R2_H1

open OMA.S_oeis_a282561

/-- Binary search for the integer square root (structural, so the kernel evaluates it fast). -/
def bs (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi => if (lo + hi) / 2 * ((lo + hi) / 2) ≤ r then bs r f ((lo + hi) / 2) hi
      else bs r f lo ((lo + hi) / 2)

def sq (r : ℕ) : ℕ := bs r 11 0 2048

theorem bs_eq (w : ℕ) : ∀ f lo hi, lo ≤ w → w < hi → hi ≤ lo + 2 ^ f → bs (w * w) f lo hi = w := by
  intro f
  induction f with
  | zero => intro lo hi h1 h2 h3; simp only [bs]; simp at h3; omega
  | succ f ih =>
    intro lo hi h1 h2 h3
    simp only [bs]
    rw [pow_succ] at h3
    split_ifs with h
    · exact ih _ _ (Nat.mul_self_le_mul_self_iff.1 h) h2 (by omega)
    · push Not at h
      exact ih _ _ h1 (Nat.mul_self_lt_mul_self_iff.1 h) (by omega)

theorem sq_eq (w : ℕ) (hw : w < 2048) : sq (w ^ 2) = w := by
  rw [sq, pow_two]
  exact bs_eq w 11 0 2048 (Nat.zero_le _) hw (by norm_num)

theorem ltB {a n B : ℕ} (h : a ^ 2 ≤ n) (hn : n < (B + 1) ^ 2) : a < B + 1 := by
  by_contra hc
  push Not at hc
  have := Nat.pow_le_pow_left hc 2
  omega

/-- A natural number below `2048^2` is a square iff its binary-search root squares back to it. -/
theorem isSquare_iff (m : ℕ) (hm : m < 4194304) : IsSquare m ↔ sq m ^ 2 = m := by
  constructor
  · rintro ⟨r, rfl⟩
    have hr : r < 2048 := by
      by_contra hc
      push Not at hc
      have : 2048 * 2048 ≤ r * r := Nat.mul_le_mul hc hc
      omega
    rw [← pow_two, sq_eq r hr]
  · intro h
    exact ⟨sq m, by rw [← pow_two, h]⟩

theorem isSquare_int_iff (x y : ℕ) :
    IsSquare (2 * (x : ℤ) - y) ↔ y ≤ 2 * x ∧ IsSquare (2 * x - y) := by
  constructor
  · rintro ⟨r, hr⟩
    have hle : y ≤ 2 * x := by
      have : (0 : ℤ) ≤ r * r := mul_self_nonneg r
      omega
    refine ⟨hle, r.natAbs, ?_⟩
    have h1 : ((2 * x - y : ℕ) : ℤ) = 2 * (x : ℤ) - y := by push_cast [Nat.cast_sub hle]; ring
    have h2 : ((r.natAbs * r.natAbs : ℕ) : ℤ) = r * r := by
      rw [Nat.cast_mul]
      exact Int.natAbs_mul_self' r
    exact_mod_cast h1.trans (hr.trans h2.symm)
  · rintro ⟨hle, r, hr⟩
    refine ⟨(r : ℤ), ?_⟩
    have h1 : ((2 * x - y : ℕ) : ℤ) = 2 * (x : ℤ) - y := by push_cast [Nat.cast_sub hle]; ring
    rw [← h1, hr]
    push_cast
    ring

def Y (n x z w : ℕ) : ℕ := sq (n - x ^ 2 - z ^ 2 - w ^ 2)

def T (n B : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).filter fun p : ℕ × ℕ =>
      p.1 ^ 2 + p.2 ^ 2 ≤ n ∧
      sq (4 * p.1 ^ 2 + 724 * p.1 * p.2 + p.2 ^ 2) ^ 2 = 4 * p.1 ^ 2 + 724 * p.1 * p.2 + p.2 ^ 2).biUnion
    fun p => ((Finset.range (B + 1)).filter fun x =>
      x ^ 2 + p.1 ^ 2 + p.2 ^ 2 ≤ n ∧
      Y n x p.1 p.2 ^ 2 = n - x ^ 2 - p.1 ^ 2 - p.2 ^ 2 ∧
      Y n x p.1 p.2 ≤ 2 * x ∧ sq (2 * x - Y n x p.1 p.2) ^ 2 = 2 * x - Y n x p.1 p.2).image
      fun x => (x, Y n x p.1 p.2, p.1, p.2)

theorem mem_T (n B : ℕ) (hn : n < (B + 1) ^ 2) (hB : B ≤ 50) (x y z w : ℕ) :
    (x, y, z, w) ∈ T n B ↔ P n x y z w := by
  simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Finset.mem_product, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨z', w', ⟨⟨hz, hw⟩, hzw, hq⟩, x', ⟨hx, hsum, hY, hle, hq2⟩, rfl, rfl, rfl, rfl⟩
    have hm : 4 * z' ^ 2 + 724 * z' * w' + w' ^ 2 < 4194304 := by
      have h1 : z' * w' ≤ 50 * 50 := Nat.mul_le_mul (by omega) (by omega)
      have h2 : z' * z' ≤ 50 * 50 := Nat.mul_le_mul (by omega) (by omega)
      have h3 : w' * w' ≤ 50 * 50 := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    refine ⟨by omega, (isSquare_int_iff _ _).2 ⟨hle, (isSquare_iff _ (by omega)).2 hq2⟩,
      (isSquare_iff _ hm).2 hq⟩
  · rintro ⟨hs, h1, h2⟩
    have hx : x < B + 1 := ltB (n := n) (by omega) hn
    have hy : y < B + 1 := ltB (n := n) (by omega) hn
    have hz : z < B + 1 := ltB (n := n) (by omega) hn
    have hw : w < B + 1 := ltB (n := n) (by omega) hn
    have hm : 4 * z ^ 2 + 724 * z * w + w ^ 2 < 4194304 := by
      have h1 : z * w ≤ 50 * 50 := Nat.mul_le_mul (by omega) (by omega)
      have h2 : z * z ≤ 50 * 50 := Nat.mul_le_mul (by omega) (by omega)
      have h3 : w * w ≤ 50 * 50 := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hYv : Y n x z w = y := by
      unfold Y
      rw [show n - x ^ 2 - z ^ 2 - w ^ 2 = y ^ 2 by omega]
      exact sq_eq y (by omega)
    obtain ⟨hle, h1'⟩ := (isSquare_int_iff _ _).1 h1
    refine ⟨z, w, ⟨⟨hz, hw⟩, by omega, (isSquare_iff _ hm).1 h2⟩, x, ⟨hx, by omega, ?_, ?_, ?_⟩,
      rfl, hYv, rfl, rfl⟩
    · rw [hYv]; omega
    · rw [hYv]; exact hle
    · rw [hYv]; exact (isSquare_iff _ (by omega)).1 h1'

theorem a_eq (n B : ℕ) (hn : n < (B + 1) ^ 2) (hB : B ≤ 50) : a n = (T n B).card := by
  unfold a
  have : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} = ↑(T n B) := by
    ext ⟨x, y, z, w⟩
    simp only [Finset.mem_coe]
    exact (mem_T n B hn hB x y z w).symm
  rw [this, Set.ncard_coe_finset]

theorem counts1 : (T 0 0).card = 1 ∧ (T 7 2).card = 1 ∧ (T 19 4).card = 1 ∧ (T 67 8).card = 1 ∧
    (T 191 13).card = 1 ∧ (T 235 15).card = 1 ∧ (T 265 16).card = 1 ∧ (T 347 18).card = 1 := by
  decide +kernel

theorem counts2 : (T 888 29).card = 1 := by
  decide +kernel

theorem counts3 : (T 2559 50).card = 1 := by
  decide +kernel

end OMA.P_oeis_a282561_R2_H1

open OMA.P_oeis_a282561_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a282561_R2.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  obtain ⟨c0, c7, c19, c67, c191, c235, c265, c347⟩ := counts1
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [a_eq 0 0 (by norm_num) (by norm_num)]; exact c0
  · rw [a_eq 7 2 (by norm_num) (by norm_num)]; exact c7
  · rw [a_eq 19 4 (by norm_num) (by norm_num)]; exact c19
  · rw [a_eq 67 8 (by norm_num) (by norm_num)]; exact c67
  · rw [a_eq 191 13 (by norm_num) (by norm_num)]; exact c191
  · rw [a_eq 235 15 (by norm_num) (by norm_num)]; exact c235
  · rw [a_eq 265 16 (by norm_num) (by norm_num)]; exact c265
  · rw [a_eq 347 18 (by norm_num) (by norm_num)]; exact c347
  · rw [a_eq 888 29 (by norm_num) (by norm_num)]; exact counts2
  · rw [a_eq 2559 50 (by norm_num) (by norm_num)]; exact counts3
