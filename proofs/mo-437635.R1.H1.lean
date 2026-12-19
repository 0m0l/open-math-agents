import OMAReductions.R_mo_437635_R1

/-!
Proof of `mo-437635.R1.H1` (Thue's lemma):
for `q ≥ 1` and `a : ℕ`, pigeonhole on `Fin (Nat.sqrt q + 1) × Fin (Nat.sqrt q + 1) → ZMod q`
yields `(x, y) ≠ (0, 0)` with `x^2 ≤ q`, `y^2 ≤ q`, and `(q : ℤ) ∣ x - a * y`.
-/

theorem OMA.solution : OMA.R_mo_437635_R1.H1 := by
  intro q a hq
  have _ : NeZero q := ⟨hq.ne'⟩
  let m := Nat.sqrt q
  have hgt : q < (m + 1) * (m + 1) := Nat.lt_succ_sqrt q
  let f : Fin (m + 1) × Fin (m + 1) → ZMod q :=
    fun p => ((p.1.val : ℤ) - (a : ℤ) * (p.2.val : ℤ) : ZMod q)
  have hcard : Fintype.card (ZMod q) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact hgt
  obtain ⟨p₁, p₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (p₁.1.val : ℤ) - (p₂.1.val : ℤ)
  let y : ℤ := (p₁.2.val : ℤ) - (p₂.2.val : ℤ)
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hne
    apply Prod.ext
    · apply Fin.ext; omega
    · apply Fin.ext; omega
  have hmsq : m * m ≤ q := Nat.sqrt_le q
  have hx_abs : |x| ≤ (m : ℤ) := by
    rw [abs_le]
    have h1 : p₁.1.val ≤ m := Nat.lt_succ_iff.mp p₁.1.isLt
    have h2 : p₂.1.val ≤ m := Nat.lt_succ_iff.mp p₂.1.isLt
    omega
  have hy_abs : |y| ≤ (m : ℤ) := by
    rw [abs_le]
    have h1 : p₁.2.val ≤ m := Nat.lt_succ_iff.mp p₁.2.isLt
    have h2 : p₂.2.val ≤ m := Nat.lt_succ_iff.mp p₂.2.isLt
    omega
  have hx2 : x ^ 2 ≤ (q : ℤ) := by
    calc
      x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ (m : ℤ) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
      _ = ((m * m : ℕ) : ℤ) := by rw [sq, Nat.cast_mul]
      _ ≤ (q : ℤ) := by exact_mod_cast hmsq
  have hy2 : y ^ 2 ≤ (q : ℤ) := by
    calc
      y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      _ ≤ (m : ℤ) ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
      _ = ((m * m : ℕ) : ℤ) := by rw [sq, Nat.cast_mul]
      _ ≤ (q : ℤ) := by exact_mod_cast hmsq
  have hdvd : (q : ℤ) ∣ x - (a : ℤ) * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsub : f p₁ - f p₂ = 0 := sub_eq_zero.mpr hfeq
    dsimp only [f, x, y] at hsub ⊢
    push_cast at hsub ⊢
    linear_combination hsub
  exact ⟨x, y, hxy, hx2, hy2, hdvd⟩
