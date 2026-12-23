import OMAStatements.S_oeis_a062964

-- Reduction oeis-a062964.R3 of A062964: Pi in hexadecimal.
-- Credit: @nixhound
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a062964_R3

open OMA.S_oeis_a062964 Filter Topology

/-- A coarse analytic estimate for the truncation of the BBP series. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → |Real.pi * 16^n - 16 * (x n : ℝ)| ≤ 2

/-- One-sided separation of π from rationals with denominator a power of 16. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  64 / (256 * (n : ℝ)^2 + 224*n - 24) ≤ Int.fract (Real.pi * 16^n)

-- The digit identity also appears in the first reduction of this problem.
lemma floor_digit (y : ℚ) : ⌊16*Int.fract y⌋ = ⌊16*y⌋ % 16 := by
  have lo : 0 ≤ ⌊16*Int.fract y⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (by decide) (Int.fract_nonneg y))
  have hi : ⌊16*Int.fract y⌋ < 16 := by
    apply Int.floor_lt.mpr
    norm_num
    linarith [Int.fract_lt_one y]
  have e : 16*Int.fract y = 16*y - ((16*⌊y⌋ : ℤ) : ℚ) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_ofNat]
    ring
  have ef : ⌊16*Int.fract y⌋ = ⌊16*y⌋ - 16*⌊y⌋ := by rw [e, Int.floor_sub_intCast]
  omega

/-- Discounted one-step bounds telescope, with a geometrically vanishing endpoint. -/
lemma enclosure (T L U : ℕ → ℝ) (b : ℕ → ℝ)
    (rec : ∀ n, T n = b n + T (n+1)/16)
    (step : ∀ n, L n - L (n+1)/16 ≤ b n ∧ b n ≤ U n - U (n+1)/16)
    (bounds : ∀ n, L n ≤ 2 ∧ 0 ≤ U n ∧ |T n| ≤ 2) (n : ℕ) :
    L n ≤ T n ∧ T n ≤ U n := by
  have residual (j k : ℕ) : L j - T j ≤ 4/(16:ℝ)^k ∧ T j - U j ≤ 4/(16:ℝ)^k := by
    induction k generalizing j with
    | zero =>
      obtain ⟨hl,hu,ht⟩ := bounds j
      obtain ⟨htl,htu⟩ := abs_le.mp ht
      norm_num
      constructor <;> linarith
    | succ k ih =>
      obtain ⟨hl,hu⟩ := ih (j+1)
      rw [rec j, pow_succ, ← div_div]
      constructor <;> linarith [(step j).1, (step j).2]
  have conv := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<16)).const_div_atTop (4:ℝ)
  have hl := ge_of_tendsto conv (Eventually.of_forall (fun k => (residual n k).1))
  have hu := ge_of_tendsto conv (Eventually.of_forall (fun k => (residual n k).2))
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a062964.main := by
  intro coarse separation n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let T (j : ℕ) := Real.pi * 16^(j+1) - 16*(x (j+1) : ℝ)
  let L (j : ℕ) := 64 / (16*((j:ℝ)+1)+7)^2
  let U (j : ℕ) := 64 / (256*((j:ℝ)+1)^2+224*(j+1)-24)
  let b (j : ℕ) := (120*((j:ℝ)+1)^2+151*(j+1)+47) /
    (512*((j:ℝ)+1)^4+1024*(j+1)^3+712*(j+1)^2+194*(j+1)+15)
  have recurrence (j : ℕ) : T j = b j + T (j+1)/16 := by
    simp only [T, b, pow_succ]
    conv_rhs => enter [2,1,2,2]; rw [x]
    push_cast
    ring_nf
  have step (j : ℕ) : L j - L (j+1)/16 ≤ b j ∧ b j ≤ U j - U (j+1)/16 := by
    dsimp [L,U,b]
    push_cast
    constructor <;> apply sub_nonneg.mp <;> ring_nf <;> field_simp <;> ring_nf <;> positivity
  have bounds (j : ℕ) : L j ≤ 2 ∧ 0 ≤ U j ∧ |T j| ≤ 2 := by
    refine ⟨?_, ?_, coarse (j+1) (by omega)⟩
    · dsimp [L]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ)]
    · dsimp [U]
      apply div_nonneg (by norm_num)
      ring_nf
      positivity
  obtain ⟨lo,hi⟩ := enclosure T L U b recurrence step bounds k
  have hL : 0 ≤ L k := by dsimp [L]; positivity
  have sep := separation (k+1) (by omega)
  push_cast at sep
  change U k ≤ Int.fract _ at sep
  have flo : ⌊16*(x (k+1) : ℝ)⌋ = ⌊Real.pi * 16^(k+1)⌋ := by
    apply Int.floor_eq_iff.mpr
    dsimp [T] at lo hi
    constructor
    · unfold Int.fract at sep
      linarith
    · linarith [Int.lt_floor_add_one (Real.pi * 16^(k+1))]
  have eq : ⌊16*x (k+1)⌋ = ⌊Real.pi * 16^(k+1)⌋ := by exact_mod_cast flo
  simpa only [a, Nat.add_sub_cancel, eq] using floor_digit (x (k+1))

end OMA.R_oeis_a062964_R3
