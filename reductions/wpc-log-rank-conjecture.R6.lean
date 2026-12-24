import OMAStatements.S_wpc_log_rank_conjecture
import Mathlib

/-!
# Log-rank from small one-sided rectangle covers

The nondeterministic (cover) form of the log-rank conjecture: the `1`-entries of every
Boolean matrix of rank `r` can be covered by `2^(polylog r)` all-ones rectangles. This is
equivalent to the log-rank conjecture: an optimal protocol's `1`-leaves give such a cover,
and conversely `main` derives the conjecture from it.

* `H1` (open core): every `f` has a set of all-ones rectangles covering its `1`-entries with
  at most `2^(C log₂^k r + C)` members, `r = rank M_f`.
* `H2` (true, Aho–Ullman–Yannakakis): if the `1`-entries and the `0`-entries of `f` are each
  covered by at most `2^b` monochromatic rectangles, then `D(f) ≤ 9 (b + 2)^2`. The players keep
  the set `W` of `1`-rectangles that may still contain `(x, y)`. A `0`-rectangle `R` and a
  `1`-rectangle `S` share no row or share no column, so for `R ∋ (x, y)` at least half of `W`
  misses the rows of `R` or at least half misses its columns. Alice names such an `R` through
  row `x` if she has one, else Bob names one through column `y`, and `W` halves; if neither can,
  the answer is `1`. This gives `2^((b + 2)(b + 1))` leaves, and protocol balancing gives
  depth `8 (b + 2)(b + 1) + 4`.
* `main` (proved here). Apply `H1` to `f` and to `!f`. Since `M_{!f} = J - M_f` with `J` the
  rank-one all-ones matrix, `rank M_{!f} ≤ rank M_f + 1`, so both covers have at most `2^b`
  members with `b = ⌈a log₂^k r + a⌉`, and `H2` gives `D(f) = O(log₂^(2k) r + 1)`.
-/

namespace OMA.R_wpc_log_rank_conjecture_R6

open OMA.S_wpc_log_rank_conjecture

/-- One-sided cover conjecture: the `1`-entries of every Boolean matrix of rank `r` are
covered by at most `2^(C log₂^k r + C)` rectangles on which the matrix is all ones. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool), ∃ W : Finset (Finset X × Finset Y),
      (∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true) ∧
      (∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2) ∧
      (W.card : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C)

/-- Aho–Ullman–Yannakakis: if the `1`-entries and the `0`-entries of `f` are each covered by
at most `2^b` monochromatic rectangles, then `D(f) ≤ 9 (b + 2)^2`. -/
def H2 : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool)
    (b : ℕ) (W Z : Finset (Finset X × Finset Y)),
    (∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true) →
    (∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2) →
    (∀ R ∈ Z, ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = false) →
    (∀ x y, f x y = false → ∃ R ∈ Z, x ∈ R.1 ∧ y ∈ R.2) →
    W.card ≤ 2 ^ b → Z.card ≤ 2 ^ b → commComplexity f ≤ 9 * (b + 2) ^ 2


lemma logb_rank_nonneg (r : ℕ) : 0 ≤ Real.logb 2 (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

lemma logb_le_succ (r r' : ℕ) (h : r' ≤ r + 1) :
    Real.logb 2 (r' : ℝ) ≤ Real.logb 2 (r : ℝ) + 1 := by
  have h0 := logb_rank_nonneg r
  rcases Nat.eq_zero_or_pos r' with h' | h'
  · simp only [h', Nat.cast_zero, Real.logb_zero]
    linarith
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have : r' = 1 := by omega
    simp only [this, Nat.cast_one, Real.logb_one]
    linarith
  · have hle : (r' : ℝ) ≤ 2 * r := by exact_mod_cast (by omega : r' ≤ 2 * r)
    calc Real.logb 2 (r' : ℝ) ≤ Real.logb 2 (2 * r) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h') hle
      _ = Real.logb 2 2 + Real.logb 2 r :=
          Real.logb_mul (by norm_num) (by exact_mod_cast hr.ne')
      _ = Real.logb 2 r + 1 := by rw [Real.logb_self_eq_one (by norm_num)]; ring

/-- `M_{!f} = J - M_f`, so the rank grows by at most one. -/
lemma rank_not_le {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (commMatrix (fun x y => !f x y)).rank ≤ (commMatrix f).rank + 1 := by
  have e : commMatrix (fun x y => !f x y) =
      Matrix.vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ)) - commMatrix f := by
    ext x y
    simp only [commMatrix, Matrix.sub_apply, Matrix.vecMulVec_apply]
    rcases Bool.eq_false_or_eq_true (f x y) with h | h <;> simp [h]
  have hsub : ∀ A B : Matrix X Y ℝ, (A - B).rank ≤ A.rank + B.rank := by
    intro A B
    unfold Matrix.rank
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
    exact Submodule.sub_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  rw [e]
  have := hsub (Matrix.vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ))) (commMatrix f)
  have := Matrix.rank_vecMulVec_le (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ))
  omega

lemma succ_pow_le (L : ℝ) (hL : 0 ≤ L) (k : ℕ) : (L + 1) ^ k ≤ 2 ^ k * (L ^ k + 1) := by
  have hLk : 0 ≤ L ^ k := pow_nonneg hL k
  rcases le_total L 1 with h | h
  · calc (L + 1) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (L ^ k + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  · calc (L + 1) ^ k ≤ (2 * L) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * L ^ k := mul_pow 2 L k
      _ ≤ 2 ^ k * (L ^ k + 1) := by
          have : (0 : ℝ) ≤ 2 ^ k := by positivity
          nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_wpc_log_rank_conjecture.main := by
  rintro ⟨k, C, h1⟩ h2
  set a : ℝ := |C| * 2 ^ k + |C| with hadef
  have hCk : 0 ≤ |C| * 2 ^ k := by positivity
  have hCa : |C| ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith [abs_nonneg C]
  refine ⟨2 * k, 18 * (a + 3) ^ 2, ?_⟩
  intro X Y _ _ _ _ f
  obtain ⟨W, hW1, hWc, hWcard⟩ := h1 X Y f
  obtain ⟨Z, hZ1, hZc, hZcard⟩ := h1 X Y (fun x y => !f x y)
  set L := Real.logb 2 ((commMatrix f).rank : ℝ) with hL
  have hL0 : 0 ≤ L := logb_rank_nonneg _
  set u := L ^ k with hu
  have hu0 : 0 ≤ u := pow_nonneg hL0 k
  have hau : 0 ≤ a * u + a := by positivity
  set b := ⌈a * u + a⌉₊ with hb
  have hC : ∀ v : ℝ, 0 ≤ v → C * v + C ≤ |C| * v + |C| := fun v hv => by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hv, le_abs_self C]
  have hcard : ∀ (n : ℕ) (z : ℝ), (n : ℝ) ≤ (2 : ℝ) ^ z → z ≤ a * u + a → n ≤ 2 ^ b := by
    intro n z hn hz
    have h2 : (2 : ℝ) ^ z ≤ (2 : ℝ) ^ (b : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (hz.trans (Nat.le_ceil _))
    rw [Real.rpow_natCast] at h2
    exact_mod_cast hn.trans h2
  have hW2 : W.card ≤ 2 ^ b := hcard _ _ hWcard (by
    have := hC u hu0
    nlinarith [mul_le_mul_of_nonneg_right hCa hu0])
  have hZ2 : Z.card ≤ 2 ^ b := hcard _ _ hZcard (by
    set L' := Real.logb 2 ((commMatrix (fun x y => !f x y)).rank : ℝ) with hL'
    have hL'0 : 0 ≤ L' := logb_rank_nonneg _
    have hL'1 : L' ≤ L + 1 := logb_le_succ _ _ (rank_not_le f)
    have h1' : L' ^ k ≤ 2 ^ k * (u + 1) :=
      (pow_le_pow_left₀ hL'0 hL'1 k).trans (succ_pow_le L hL0 k)
    have := hC (L' ^ k) (pow_nonneg hL'0 k)
    have h2' : |C| * L' ^ k ≤ |C| * (2 ^ k * (u + 1)) :=
      mul_le_mul_of_nonneg_left h1' (abs_nonneg C)
    have h3' : 0 ≤ |C| * u := mul_nonneg (abs_nonneg C) hu0
    have h4' : a * u = |C| * 2 ^ k * u + |C| * u := by rw [hadef]; ring
    nlinarith)
  have hcc := h2 X Y f b W Z hW1 hWc (fun R hR x hx y hy => by simpa using hZ1 R hR x hx y hy)
    (fun x y hf => hZc x y (by simp [hf])) hW2 hZ2
  have hcc' : (commComplexity f : ℝ) ≤ 9 * ((b : ℝ) + 2) ^ 2 := by exact_mod_cast hcc
  have hbt : (b : ℝ) ≤ a * u + a + 1 := (Nat.ceil_lt_add_one hau).le
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL2 : L ^ (2 * k) = u ^ 2 := by rw [hu, pow_mul']
  rw [hL2]
  have e1 : ((b : ℝ) + 2) ^ 2 ≤ (a * (u + 1) + 3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e2 : a * (u + 1) + 3 ≤ (a + 3) * (u + 1) := by nlinarith
  have e3 : (a * (u + 1) + 3) ^ 2 ≤ ((a + 3) * (u + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) e2 2
  have e4 : (u + 1) ^ 2 ≤ 2 * (u ^ 2 + 1) := by nlinarith [sq_nonneg (u - 1)]
  have e5 : ((a + 3) * (u + 1)) ^ 2 ≤ (a + 3) ^ 2 * (2 * (u ^ 2 + 1)) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left e4 (by positivity)
  nlinarith [sq_nonneg u]

end OMA.R_wpc_log_rank_conjecture_R6
