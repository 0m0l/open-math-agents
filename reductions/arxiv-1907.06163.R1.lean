import OMAStatements.S_arxiv_1907_06163

/-!
# Reduction of arxiv-1907.06163: coprime scaling and unconditional 2-color regularity

Reduces `OMA.S_arxiv_1907_06163.main` (Barrett–Lupini–Moreira, Problem 2.23, partition regularity
of `x(x - y) + a(y - z) + bx = 0` for `a, b ∈ ℤ \ {0}`) by proving unconditionally:
1. **Homogeneous scaling & coprime reduction** (`scale_solution_colors`, `exists_coprime_factor`):
   scaling `(a, b)` and `(x, y, z)` by `d = gcd(a, b) > 0` scales the polynomial by `d²`, reducing
   every `(a, b) ∈ (ℤ \ {0})²` to coprime pairs `Int.gcd a b = 1`.
2. **Unconditional `1`-color closure** (`case_one_color`): explicit solutions `(x, x + b, x + b)`.
3. **Unconditional `2`-color closure** (`case_two_colors`): for EVERY `a, b ∈ ℤ \ {0}` and EVERY
   `2`-coloring `color : ℕ → Fin 2`, avoiding the degenerate solutions `{x, x + b}` above `B + |b|`
   forces `2|b|`-periodicity on `n ≥ B + |b| + 1`, and an explicit parametric solution with
   `x ≡ y ≡ z (mod 2|b|)` gives arbitrarily large monochromatic solutions.

Splits the remaining coprime frontier (`3 ≤ r`) into:
- `H1`: `3`-colorings (`r = 3`) for coprime nonzero `a, b : ℤ`.
- `H2`: `r`-colorings (`4 ≤ r`) for coprime nonzero `a, b : ℤ`.
-/

namespace OMA.R_arxiv_1907_06163_R1

open OMA.S_arxiv_1907_06163

/-! ### Section 1: Scaling invariance and coprime reduction -/

private lemma polynomial_mul_scale (d : ℕ) (a b x y z : ℤ) :
    polynomial ((d : ℤ) * a) ((d : ℤ) * b) ((d : ℤ) * x) ((d : ℤ) * y) ((d : ℤ) * z) =
      (d : ℤ) ^ 2 * polynomial a b x y z := by
  unfold polynomial
  ring

private lemma scale_solution_colors {a b : ℤ} {r : ℕ} (d : ℕ) (hd : 0 < d)
    (hcol : ∀ color : ℕ → Fin r, ∀ B : ℕ,
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < max x (max y z) ∧
        color x = color y ∧ color y = color z ∧ polynomial a b x y z = 0) :
    ∀ color : ℕ → Fin r, ∀ B : ℕ,
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < max x (max y z) ∧
        color x = color y ∧ color y = color z ∧
        polynomial ((d : ℤ) * a) ((d : ℤ) * b) x y z = 0 := by
  intro color B
  obtain ⟨x, y, z, hx, hy, hz, hB, hc1, hc2, hp⟩ := hcol (fun n => color (d * n)) B
  refine ⟨d * x, d * y, d * z, Nat.mul_pos hd hx, Nat.mul_pos hd hy, Nat.mul_pos hd hz,
    ?_, hc1, hc2, ?_⟩
  · have hxle : x ≤ d * x := Nat.le_mul_of_pos_left x hd
    have hyle : y ≤ d * y := Nat.le_mul_of_pos_left y hd
    have hzle : z ≤ d * z := Nat.le_mul_of_pos_left z hd
    have hmax : max x (max y z) ≤ max (d * x) (max (d * y) (d * z)) :=
      max_le_max hxle (max_le_max hyle hzle)
    exact lt_of_lt_of_le hB hmax
  · push_cast
    rw [polynomial_mul_scale, hp, mul_zero]

private lemma exists_coprime_factor (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (d : ℕ) (a' b' : ℤ), 0 < d ∧ a' ≠ 0 ∧ b' ≠ 0 ∧ Int.gcd a' b' = 1 ∧
      a = (d : ℤ) * a' ∧ b = (d : ℤ) * b' := by
  let d : ℕ := Int.gcd a b
  have hd : 0 < d := Int.gcd_pos_of_ne_zero_left b ha
  obtain ⟨a', ha'eq⟩ := Int.gcd_dvd_left a b
  obtain ⟨b', hb'eq⟩ := Int.gcd_dvd_right a b
  have ha'ne : a' ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at ha'eq
    exact ha ha'eq
  have hb'ne : b' ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hb'eq
    exact hb hb'eq
  have hcop : Int.gcd a' b' = 1 := by
    let g : ℕ := Int.gcd a' b'
    have hdg_a : ((d * g : ℕ) : ℤ) ∣ a := by
      obtain ⟨ka, hka⟩ := Int.gcd_dvd_left a' b'
      refine ⟨ka, ?_⟩
      push_cast
      rw [ha'eq, hka]
      ring
    have hdg_b : ((d * g : ℕ) : ℤ) ∣ b := by
      obtain ⟨kb, hkb⟩ := Int.gcd_dvd_right a' b'
      refine ⟨kb, ?_⟩
      push_cast
      rw [hb'eq, hkb]
      ring
    have hdvd : d * g ∣ d * 1 := by
      have h : d * g ∣ Int.gcd a b := Int.dvd_gcd hdg_a hdg_b
      simpa [d, mul_one] using h
    have hg1 : g ∣ 1 := Nat.dvd_of_mul_dvd_mul_left hd hdvd
    exact Nat.dvd_one.mp hg1
  exact ⟨d, a', b', hd, ha'ne, hb'ne, hcop, ha'eq, hb'eq⟩

/-! ### Section 2: Unconditional 1-color closure -/

private lemma case_one_color {a b : ℤ} (hb : b ≠ 0) (color : ℕ → Fin 1) (B : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < max x (max y z) ∧
      color x = color y ∧ color y = color z ∧ polynomial a b x y z = 0 := by
  let M : ℕ := b.natAbs
  have hM : 1 ≤ M := Int.natAbs_pos.mpr hb
  by_cases hbs : 0 < b
  · have hbM : (M : ℤ) = b := Int.natAbs_of_nonneg hbs.le
    refine ⟨B + 1, B + 1 + M, B + 1 + M, by omega, by omega, by omega, ?_,
      Subsingleton.elim _ _, Subsingleton.elim _ _, ?_⟩
    · have : B < B + 1 := by omega
      exact lt_of_lt_of_le this (le_max_left _ _)
    · unfold polynomial
      push_cast
      rw [← hbM]
      ring
  · have hblt : b < 0 := lt_of_le_of_ne (le_of_not_gt hbs) hb
    have hbM : -(M : ℤ) = b := by
      have h := Int.ofNat_natAbs_of_nonpos hblt.le
      omega
    refine ⟨B + 1 + M, B + 1, B + 1, by omega, by omega, by omega, ?_,
      Subsingleton.elim _ _, Subsingleton.elim _ _, ?_⟩
    · have : B < B + 1 + M := by omega
      exact lt_of_lt_of_le this (le_max_left _ _)
    · unfold polynomial
      push_cast
      rw [← hbM]
      ring

/-! ### Section 3: Unconditional 2-color closure for all nonzero `(a, b)` -/

private lemma fin2_eq_of_ne_of_ne {u v w : Fin 2} (h1 : u ≠ v) (h2 : v ≠ w) : u = w := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

private lemma case_two_colors {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (color : ℕ → Fin 2) (B : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < max x (max y z) ∧
      color x = color y ∧ color y = color z ∧ polynomial a b x y z = 0 := by
  by_contra hno
  let A : ℕ := a.natAbs
  let M : ℕ := b.natAbs
  have hA : 1 ≤ A := Int.natAbs_pos.mpr ha
  have hM : 1 ≤ M := Int.natAbs_pos.mpr hb
  have hanti : ∀ n : ℕ, B + M + 1 ≤ n → color n ≠ color (n + M) := by
    intro n hn heq
    apply hno
    by_cases hbs : 0 < b
    · have hbM : (M : ℤ) = b := Int.natAbs_of_nonneg hbs.le
      refine ⟨n, n + M, n + M, by omega, by omega, by omega, ?_, heq, rfl, ?_⟩
      · exact lt_of_lt_of_le (by omega : B < n) (le_max_left _ _)
      · unfold polynomial
        push_cast
        rw [← hbM]
        ring
    · have hblt : b < 0 := lt_of_le_of_ne (le_of_not_gt hbs) hb
      have hbM : -(M : ℤ) = b := by
        have h := Int.ofNat_natAbs_of_nonpos hblt.le
        omega
      refine ⟨n + M, n, n, by omega, by omega, by omega, ?_, heq.symm, rfl, ?_⟩
      · exact lt_of_lt_of_le (by omega : B < n + M) (le_max_left _ _)
      · unfold polynomial
        push_cast
        rw [← hbM]
        ring
  have hper : ∀ (j n : ℕ), B + M + 1 ≤ n → color (n + 2 * M * j) = color n := by
    intro j
    induction j with
    | zero =>
      intro n _
      simp
    | succ j ih =>
      intro n hn
      have h1 : n + 2 * M * (j + 1) = (n + 2 * M * j + M) + M := by ring
      have h2 : color (n + 2 * M * j) = color ((n + 2 * M * j + M) + M) :=
        fin2_eq_of_ne_of_ne (hanti (n + 2 * M * j) (by omega))
          (hanti (n + 2 * M * j + M) (by omega))
      rw [h1, ← h2, ih n hn]
  let t : ℕ := B + 3 * M + 2
  have h2At : 2 * t ≤ 2 * A * t := by
    have : 2 * 1 * t ≤ 2 * A * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 hA)
    linarith
  have h2M_le : 2 * M ≤ 2 * A * t := by
    dsimp only [t] at h2At ⊢
    omega
  apply hno
  by_cases has : 0 < a
  · have haA : (A : ℤ) = a := Int.natAbs_of_nonneg has.le
    let x : ℕ := 2 * A * t
    let y : ℕ := 2 * A * t - 2 * M
    have hy_low : B + M + 1 ≤ y := by
      dsimp only [y, t] at h2At ⊢
      omega
    have hx_eq : x = y + 2 * M * 1 := by
      dsimp only [x, y]
      omega
    have hcx : color x = color y := by
      rw [hx_eq]
      exact hper 1 y hy_low
    have hBx : B < max x (max y (y + 2 * M * (3 * t))) :=
      lt_of_lt_of_le (by dsimp only [x]; omega : B < x) (le_max_left _ _)
    by_cases hbs : 0 < b
    · have hbM : (M : ℤ) = b := Int.natAbs_of_nonneg hbs.le
      let z : ℕ := y + 2 * M * (3 * t)
      have hcz : color y = color z := (hper (3 * t) y hy_low).symm
      refine ⟨x, y, z, by omega, by omega, by omega, hBx, hcx, hcz, ?_⟩
      unfold polynomial
      have hxz : (y : ℤ) = (2 * A * t : ℤ) - 2 * M := by
        dsimp only [y]
        zify [h2M_le]
      rw [← haA, ← hbM]
      dsimp only [x, z]
      push_cast
      rw [hxz]
      ring
    · have hblt : b < 0 := lt_of_le_of_ne (le_of_not_gt hbs) hb
      have hbM : -(M : ℤ) = b := by
        have h := Int.ofNat_natAbs_of_nonpos hblt.le
        omega
      let z : ℕ := y + 2 * M * t
      have hcz : color y = color z := (hper t y hy_low).symm
      have hBz : B < max x (max y z) :=
        lt_of_lt_of_le (by dsimp only [x]; omega : B < x) (le_max_left _ _)
      refine ⟨x, y, z, by omega, by omega, by omega, hBz, hcx, hcz, ?_⟩
      unfold polynomial
      have hxz : (y : ℤ) = (2 * A * t : ℤ) - 2 * M := by
        dsimp only [y]
        zify [h2M_le]
      rw [← haA, ← hbM]
      dsimp only [x, z]
      push_cast
      rw [hxz]
      ring
  · have halt : a < 0 := lt_of_le_of_ne (le_of_not_gt has) ha
    have haA : -(A : ℤ) = a := by
      have h := Int.ofNat_natAbs_of_nonpos halt.le
      omega
    let x : ℕ := 2 * A * t
    let y : ℕ := x + 2 * M * 1
    have hx_low : B + M + 1 ≤ x := by
      dsimp only [x, t] at h2At ⊢
      omega
    have hy_low : B + M + 1 ≤ y := by dsimp only [y]; omega
    have hcx : color x = color y := (hper 1 x hx_low).symm
    by_cases hbs : 0 < b
    · have hbM : (M : ℤ) = b := Int.natAbs_of_nonneg hbs.le
      let z : ℕ := y + 2 * M * t
      have hcz : color y = color z := (hper t y hy_low).symm
      have hBx : B < max x (max y z) :=
        lt_of_lt_of_le (by omega : B < x) (le_max_left _ _)
      refine ⟨x, y, z, by omega, by omega, by omega, hBx, hcx, hcz, ?_⟩
      unfold polynomial
      rw [← haA, ← hbM]
      dsimp only [x, y, z]
      push_cast
      ring
    · have hblt : b < 0 := lt_of_le_of_ne (le_of_not_gt hbs) hb
      have hbM : -(M : ℤ) = b := by
        have h := Int.ofNat_natAbs_of_nonpos hblt.le
        omega
      let z : ℕ := y + 2 * M * (3 * t)
      have hcz : color y = color z := (hper (3 * t) y hy_low).symm
      have hBx : B < max x (max y z) :=
        lt_of_lt_of_le (by omega : B < x) (le_max_left _ _)
      refine ⟨x, y, z, by omega, by omega, by omega, hBx, hcx, hcz, ?_⟩
      unfold polynomial
      rw [← haA, ← hbM]
      dsimp only [x, y, z]
      push_cast
      ring

/-! ### Section 4: Hypotheses and main reduction theorem -/

/-- Remaining `3`-coloring case for coprime nonzero parameters `(a, b)`. -/
def H1 : Prop :=
  ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → Int.gcd a b = 1 →
    ∀ color : ℕ → Fin 3, ∀ B : ℕ,
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < max x (max y z) ∧
        color x = color y ∧ color y = color z ∧ polynomial a b x y z = 0

/-- Remaining `r ≥ 4` coloring case for coprime nonzero parameters `(a, b)`. -/
def H2 : Prop :=
  ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → Int.gcd a b = 1 →
    ∀ r : ℕ, 4 ≤ r → ∀ color : ℕ → Fin r, ∀ B : ℕ,
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < max x (max y z) ∧
        color x = color y ∧ color y = color z ∧ polynomial a b x y z = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1907_06163.main := by
  intro h1 h2 a b ha hb r hr color B
  by_cases hr1 : r = 1
  · subst hr1
    exact case_one_color hb color B
  · by_cases hr2 : r = 2
    · subst hr2
      exact case_two_colors ha hb color B
    · obtain ⟨d, a', b', hd, ha', hb', hcop, rfl, rfl⟩ := exists_coprime_factor a b ha hb
      by_cases hr3 : r = 3
      · subst hr3
        exact scale_solution_colors d hd (h1 a' b' ha' hb' hcop) color B
      · exact scale_solution_colors d hd (h2 a' b' ha' hb' hcop r (by omega)) color B

end OMA.R_arxiv_1907_06163_R1
