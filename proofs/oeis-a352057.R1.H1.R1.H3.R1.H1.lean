import OMAReductions.R_oeis_a352057_R1_H1_R1_H3_R1

/-!
A352057 — step `H1.R1.H3.R1.H1`.

Cores of at most seven decimal digits whose digits are all `0` or `3` and whose units digit is `3`
never make `320 * 10 ^ k * u + 1` a square.  The proof is a finite check:

* `peel` (merged reduction) reads off the seven digit choices; the units digit is forced to be the
  coefficient of `1` because `u % 10 = 3`, so `u = 3 * (1 + 10 b₁ + … + 10⁶ b₆)`;
* `five_gap` (same file) forces `5 ^ (k+1) ≤ y + 1`, which with `u < 10⁷` bounds `k ≤ 21`;
* the remaining `2⁶ × 22` cases are closed by one kernel `decide` on `Nat.sqrt`.
-/

open OMA.S_oeis_a352057
open OMA.R_oeis_a352057_R1_H1_R1_H3_R1

/-- The finite table: for every digit core below `10⁷` with digits in `{0,3}`, units digit `3`, and
every shift the 5-adic gap allows (`k ≤ 21`), `320 * 10 ^ k * u + 1` is not a square. -/
lemma core_table : ∀ b₁ b₂ b₃ b₄ b₅ b₆ : Fin 2, ∀ k : Fin 22,
    let u := 3 * (1 + 10 * b₁.val + 100 * b₂.val + 1000 * b₃.val + 10000 * b₄.val +
      100000 * b₅.val + 1000000 * b₆.val)
    let C := 320 * (10 ^ k.val * u) + 1
    1000 ≤ 10 ^ k.val * u → Nat.sqrt C * Nat.sqrt C ≠ C := by
  decide +kernel

/-- For shifts `k ≥ 22` the power of five forced by `five_gap` exceeds the crude bound coming from
`u < 10⁷`, so no core of at most seven digits can work. -/
lemma gap_dominates {k : ℕ} (hk : 22 ≤ k) :
    320 * (10 ^ k * 10 ^ 7) + 1 < (5 ^ (k + 1) - 1) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 22 + j := ⟨k - 22, by omega⟩
  -- `25 ^ (22+j+1) = 5 ^ (22+j+1) * 5 ^ (22+j+1)` outgrows the crude bound
  have hratio : 6400000000 * 2 ^ (22 + j) < 25 * 5 ^ (22 + j) := by
    have h1 : 6400000000 * 2 ^ (22 + j) = (6400000000 * 2 ^ 22) * 2 ^ j := by
      rw [pow_add]; ring
    have h2 : 25 * 5 ^ (22 + j) = (25 * 5 ^ 22) * 5 ^ j := by
      rw [pow_add]; ring
    rw [h1, h2]
    have hbase : 6400000000 * 2 ^ 22 < 25 * 5 ^ 22 := by norm_num
    have hmono : 2 ^ j ≤ 5 ^ j := Nat.pow_le_pow_left (by norm_num) j
    calc (6400000000 * 2 ^ 22) * 2 ^ j ≤ (6400000000 * 2 ^ 22) * 5 ^ j :=
          Nat.mul_le_mul_left _ hmono
      _ < (25 * 5 ^ 22) * 5 ^ j := Nat.mul_lt_mul_of_pos_right hbase (by positivity)
  have h10 : (10 : ℕ) ^ (22 + j) = 2 ^ (22 + j) * 5 ^ (22 + j) := by
    rw [← mul_pow]; norm_num
  have hsq : (5 : ℕ) ^ (22 + j) * 5 ^ (22 + j) = 25 ^ (22 + j) := by
    rw [← mul_pow]; norm_num
  -- step one: `6.4e9 * 10 ^ m` is below the squared power of five
  have hbig : 6400000000 * 10 ^ (22 + j) < 5 ^ (22 + j + 1) * 5 ^ (22 + j + 1) := by
    have hstep : (5 : ℕ) ^ (22 + j + 1) * 5 ^ (22 + j + 1) =
        25 * (5 ^ (22 + j) * 5 ^ (22 + j)) := by
      rw [show 22 + j + 1 = (22 + j) + 1 by omega, pow_succ]; ring
    rw [h10, hstep, hsq]
    have hp : 0 < (5 : ℕ) ^ (22 + j) := by positivity
    calc 6400000000 * (2 ^ (22 + j) * 5 ^ (22 + j))
        = (6400000000 * 2 ^ (22 + j)) * 5 ^ (22 + j) := by ring
      _ < (25 * 5 ^ (22 + j)) * 5 ^ (22 + j) := Nat.mul_lt_mul_of_pos_right hratio hp
      _ = 25 * 25 ^ (22 + j) := by rw [mul_assoc, hsq]
  -- step two: `2 * 5 ^ (k+1)` stays well below the crude bound
  have hsmall : 2 * 5 ^ (22 + j + 1) ≤ 3200000000 * 10 ^ (22 + j) := by
    have hstep : 2 * (5 : ℕ) ^ (22 + j + 1) = 10 * 5 ^ (22 + j) := by
      rw [pow_succ]; ring
    have hle : (10 : ℕ) ≤ 3200000000 * 2 ^ (22 + j) := by
      have h1 : (1 : ℕ) ≤ 2 ^ (22 + j) := Nat.one_le_pow _ _ (by norm_num)
      calc (10 : ℕ) ≤ 3200000000 * 1 := by norm_num
        _ ≤ 3200000000 * 2 ^ (22 + j) := Nat.mul_le_mul_left _ h1
    rw [hstep, h10]
    calc (10 : ℕ) * 5 ^ (22 + j) = 10 * 5 ^ (22 + j) := rfl
      _ ≤ (3200000000 * 2 ^ (22 + j)) * 5 ^ (22 + j) :=
          Nat.mul_le_mul_right _ hle
      _ = 3200000000 * (2 ^ (22 + j) * 5 ^ (22 + j)) := by ring
  -- conclude `(5 ^ (k+1) - 1) ^ 2 > 3.2e9 * 10 ^ k + 1`
  have hexp : 320 * (10 ^ (22 + j) * 10 ^ 7) = 3200000000 * 10 ^ (22 + j) := by
    rw [show (10 : ℕ) ^ 7 = 10000000 by norm_num]; ring
  rw [hexp]
  obtain ⟨a, ha⟩ : ∃ a, (5 : ℕ) ^ (22 + j + 1) = a + 1 := ⟨5 ^ (22 + j + 1) - 1, by omega⟩
  have hgoal : (5 : ℕ) ^ (22 + j + 1) - 1 = a := by omega
  rw [ha] at hbig hsmall
  rw [hgoal]
  -- `a ^ 2 = (a+1) ^ 2 - (2a+1)` and `2a+1 ≤ 3.2e9 * 10 ^ k`
  have hkey : (a + 1) * (a + 1) = a * a + (2 * a + 1) := by ring
  rw [hkey] at hbig
  nlinarith [hbig, hsmall]

/-- The 5-adic gap plus `u < 10⁷` bounds the shift: `k ≤ 21`. -/
lemma shift_bound {k u y : ℕ} (hu : u < 10 ^ 7) (hu3 : u % 10 = 3)
    (hy : y ^ 2 = 320 * (10 ^ k * u) + 1) : k ≤ 21 := by
  have hu0 : 0 < u := by omega
  have hgap : (5 ^ (k + 1) - 1) ^ 2 ≤ 320 * (10 ^ k * u) + 1 := five_gap hu0 hy
  have hcrude : 320 * (10 ^ k * u) + 1 < 320 * (10 ^ k * 10 ^ 7) + 1 := by
    have hlt : 10 ^ k * u < 10 ^ k * 10 ^ 7 :=
      Nat.mul_lt_mul_of_pos_left hu (by positivity)
    have := Nat.mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℕ) < 320)
    omega
  by_contra h
  have hk : 22 ≤ k := by omega
  have hbeat := gap_dominates hk
  omega

/-- Cores of at most seven digits, all of them `0` or `3`. -/
theorem OMA.solution : OMA.R_oeis_a352057_R1_H1_R1_H3_R1.H1 := by
  intro k u hu7 hu3 hd hk y hy
  -- read the seven digit choices; the units digit is the coefficient of `1`
  obtain ⟨⟨b₀, hb₀⟩, h₁⟩ := OMA.R_oeis_a352057_R1.peel hd
  obtain ⟨⟨b₁, hb₁⟩, h₂⟩ := OMA.R_oeis_a352057_R1.peel h₁
  obtain ⟨⟨b₂, hb₂⟩, h₃⟩ := OMA.R_oeis_a352057_R1.peel h₂
  obtain ⟨⟨b₃, hb₃⟩, h₄⟩ := OMA.R_oeis_a352057_R1.peel h₃
  obtain ⟨⟨b₄, hb₄⟩, h₅⟩ := OMA.R_oeis_a352057_R1.peel h₄
  obtain ⟨⟨b₅, hb₅⟩, h₆⟩ := OMA.R_oeis_a352057_R1.peel h₅
  obtain ⟨⟨b₆, hb₆⟩, _⟩ := OMA.R_oeis_a352057_R1.peel h₆
  have hdec : u = 3 * (1 + 10 * b₁.val + 100 * b₂.val + 1000 * b₃.val + 10000 * b₄.val +
      100000 * b₅.val + 1000000 * b₆.val) := by
    have e₁ := b₁.isLt
    have e₂ := b₂.isLt
    have e₃ := b₃.isLt
    have e₄ := b₄.isLt
    have e₅ := b₅.isLt
    have e₆ := b₆.isLt
    simp only [Nat.div_div_eq_div_mul] at hb₁ hb₂ hb₃ hb₄ hb₅ hb₆
    norm_num at hb₁ hb₂ hb₃ hb₄ hb₅ hb₆
    have c₁ : u = 10 * (u / 10) + 3 := by
      have := Nat.div_add_mod u 10
      omega
    have c₂ : u / 10 = 10 * (u / 100) + 3 * b₁.val := by
      have h := Nat.div_add_mod (u / 10) 10
      have hd' : u / 10 / 10 = u / 100 := by rw [Nat.div_div_eq_div_mul]
      omega
    have c₃ : u / 100 = 10 * (u / 1000) + 3 * b₂.val := by
      have h := Nat.div_add_mod (u / 100) 10
      have hd' : u / 100 / 10 = u / 1000 := by rw [Nat.div_div_eq_div_mul]
      omega
    have c₄ : u / 1000 = 10 * (u / 10000) + 3 * b₃.val := by
      have h := Nat.div_add_mod (u / 1000) 10
      have hd' : u / 1000 / 10 = u / 10000 := by rw [Nat.div_div_eq_div_mul]
      omega
    have c₅ : u / 10000 = 10 * (u / 100000) + 3 * b₄.val := by
      have h := Nat.div_add_mod (u / 10000) 10
      have hd' : u / 10000 / 10 = u / 100000 := by rw [Nat.div_div_eq_div_mul]
      omega
    have c₆ : u / 100000 = 10 * (u / 1000000) + 3 * b₅.val := by
      have h := Nat.div_add_mod (u / 100000) 10
      have hd' : u / 100000 / 10 = u / 1000000 := by rw [Nat.div_div_eq_div_mul]
      omega
    have c₇ : u / 1000000 = 3 * b₆.val := by
      have hm : u / 1000000 < 10 := by omega
      omega
    rw [c₁, c₂, c₃, c₄, c₅, c₆, c₇]
    ring
  have hk21 := shift_bound (k := k) (u := u) (y := y) hu7 hu3 hy
  have htab := core_table b₁ b₂ b₃ b₄ b₅ b₆ ⟨k, by omega⟩
  rw [← hdec] at htab
  exact htab hk (by rw [show Nat.sqrt (320 * (10 ^ k * u) + 1) = y from by
    rw [← hy]; exact Nat.sqrt_eq' y]; rw [← hy, pow_two])
