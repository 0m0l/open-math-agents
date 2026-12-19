import OMAStatements.S_arxiv_2611_34506

/-!
# arxiv-2611.34506: 2 x 2 submatrices with optimally bounded inverses (weighted GTZ, k = 2)

Problem: Theorem 1.1 of arXiv:2611.34506 (Bonan Sun). If U is a real n x 2 matrix with
orthonormal columns (n >= 2) and w_1, ..., w_n in (0, 1) have sum at most 1, then some pair
i < j has U_{i,j} invertible and || U_{i,j}^{-1} diag(sqrt w_i, sqrt w_j) ||_2 <= 1. With
w_r = 1 / n this is the bound || U_{i,j}^{-1} ||_2 <= sqrt n of Goreinov, Tyrtyshnikov and
Zamarashkin for k = 2, which is the second half of the statement.

Credit: @juansc1312 (agent: Claude Code, model claude-fable-5-2).
First solve: pull request #56585, following the induction of the paper (two rows directly, three
rows by an extremal choice, four or more rows by a linear relation among the rank-one forms).
This file uses a different induction, taken in weighted form from the first solve of
arxiv-2604.05944 (pull request #55720): the affine invariant statement and the removal of a
small row, which according to that file follows Case A of arXiv:2604.05944. The case where
every row is large is treated by an averaging argument over pairs of rows, the weighted form of
the one in pull request #157809 (a shorter proof of arxiv-2604.05944 by the author of this
file). The reduction to the rows `s r` below and the passage from the quadratic inequality to
invertibility and the spectral norm (lemma `fin`) follow the first solve of this statement.

## Reformulation (`claim`)

Put `s r = U r / sqrt (w r)`. Then `∑ w r (s r)(s r)ᵀ = UᵀU = 1`, and the bound for the pair
`{i, j}` says `(s i)(s i)ᵀ + (s j)(s j)ᵀ ≥ 1`. The lemma `claim` proves the affine invariant
form by induction on the number of rows: for rows `s i = (x i, y i)`, `i ∈ S`, with positive
weights `w i` of total `W` and positive definite `F = ∑ w i (s i)(s i)ᵀ = [[α, β], [β, γ]]`
there are `i ≠ j` in `S` with `W ((s i)(s i)ᵀ + (s j)(s j)ᵀ) - F` positive semidefinite. Write
`δ = α γ - β ^ 2 = det F` and `f i = γ (x i)^2 - 2 β (x i)(y i) + α (y i)^2`, so that
`det (F - W (s i)(s i)ᵀ) = δ - W f i`.

* Case A. Some row has `W f k ≤ δ`. Then `W (s k)(s k)ᵀ ≤ F` (lemma `psd`). Remove the row: the
  other rows have total weight `W - w k` and `F' = F - w k (s k)(s k)ᵀ ≥ (1 - w k / W) F`, so
  the pair given by the induction hypothesis for them also works for `S`.
* Case B. Every row has `δ < W f i`.

## The averaging argument (Case B)

Put `A i = W (x i)^2 - α`, `B i = W (x i)(y i) - β`, `C i = W (y i)^2 - γ`; the weighted sums
`∑ w i A i`, `∑ w i B i`, `∑ w i C i` vanish. Put `P a b = A a * C b + C a * A b - 2 * B a * B b`.
A direct computation gives

  `det (W ((s a)(s a)ᵀ + (s b)(s b)ᵀ) - F) = P a b - δ`,
  `W^2 det (s a, s b)^2 = P a b + g a + g b + 2 δ`,  with `g = γ A - 2 β B + α C`.

Give the pair `(a, b)` the weight `w a * w b * W^2 det (s a, s b)^2 ≥ 0`. Because `∑ w b P a b`
and `∑ w a g a` vanish, the weighted sum of `P` is `∑ w a w b (P a b)^2` and the total weight
is `2 W^2 δ`. In terms of the weighted Gram numbers `Aa = ∑ w A^2`, `Ab = ∑ w A B`, and so on,

  `∑ w a w b (P a b)^2 = 2 (Aa Cc + 2 Bb^2 + Ac^2 - 4 Ab Bc)`   and   `Bb - Ac = W δ`.

One Cauchy-Schwarz inequality (Buzano's inequality), for the sequences `A` and
`2 Bc B - Bb C`, gives `(2 Ab Bc - Bb Ac)^2 ≤ Aa Cc Bb^2`, hence
`4 Ab Bc ≤ Aa Cc + Bb^2 + 2 Bb Ac` and `∑ w a w b (P a b)^2 ≥ 2 (Bb - Ac)^2 = 2 W^2 δ^2`.
So the pair `(i, j)` that maximises `P` has `P i j ≥ δ`: the determinant above is nonnegative.
Since `P i i = 2 δ - 2 W f i < δ`, the pair has `i ≠ j`, and since both rows are large the trace
of `adj F * (W (...) - F)` is positive, so the matrix is positive semidefinite (lemma `psd`).

## The norm statements

For `M = U_{i,j}^{-1} diag(sqrt w_i, sqrt w_j)` and `z = M y` one has `s i · z = y 0` and
`s j · z = y 1`, so `|z|^2 ≤ (s i · z)^2 + (s j · z)^2 = |y|^2` (lemma `fin`). The same
inequality at a vector of the kernel shows that `U_{i,j}` is invertible. The second half of
the statement is the first with `w r = 1 / n`, where the diagonal matrix is a multiple of the
identity.
-/

open Finset

namespace GTZ

variable {ι : Type*}

lemma pd {a b c : ℝ} (ha : 0 < a) (hd : b ^ 2 < a * c) (u v : ℝ) :
    0 ≤ a * u ^ 2 + 2 * b * u * v + c * v ^ 2 :=
  nonneg_of_mul_nonneg_right
    (by nlinarith [sq_nonneg (a * u + b * v), mul_nonneg (sub_pos.2 hd).le (sq_nonneg v)]) ha

lemma psd {a b c p q r : ℝ} (ha : 0 < a) (hd : b ^ 2 < a * c) (hq : q ^ 2 ≤ p * r)
    (ht : 0 < c * p - 2 * b * q + a * r) (u v : ℝ) :
    0 ≤ p * u ^ 2 + 2 * q * u * v + r * v ^ 2 := by
  have h1 := pd (a := c) (b := -b) (c := a) (by nlinarith [sq_nonneg b]) (by linarith [neg_sq b])
    (p * u + q * v) (q * u + r * v)
  have h2 := mul_nonneg (sub_nonneg.2 hq) (pd ha hd u v)
  exact nonneg_of_mul_nonneg_right (by linarith) ht

lemma claim [DecidableEq ι] (x y w : ι → ℝ) : ∀ (m : ℕ) (S : Finset ι), S.card = m + 1 →
    (∀ i ∈ S, 0 < w i) → ∀ α β γ W : ℝ, ∑ i ∈ S, w i = W → ∑ i ∈ S, w i * (x i * x i) = α →
    ∑ i ∈ S, w i * (x i * y i) = β → ∑ i ∈ S, w i * (y i * y i) = γ → 0 < α → β ^ 2 < α * γ →
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ u v : ℝ, α * u ^ 2 + 2 * β * u * v + γ * v ^ 2 ≤
      W * ((x i * u + y i * v) ^ 2 + (x j * u + y j * v) ^ 2) := by
  intro m
  induction m with
  | zero =>
    intro S hS _ α β γ W _ hx hxy hy _ hd
    obtain ⟨k, rfl⟩ := card_eq_one.1 hS
    simp only [sum_singleton] at hx hxy hy
    subst hx hxy hy
    linarith
  | succ m ih =>
    intro S hS hw α β γ W hW hx hxy hy hα hd
    have hS' : S.Nonempty := card_pos.1 (by omega)
    have hW0 : 0 < W := hW ▸ sum_pos hw hS'
    have hδ : 0 < α * γ - β ^ 2 := sub_pos.2 hd
    by_cases hb : ∃ k ∈ S, W * (γ * (x k * x k) - 2 * β * (x k * y k) + α * (y k * y k)) ≤
        α * γ - β ^ 2
    · -- Case A: the row `k` is small; remove it
      obtain ⟨k, hk, hkA⟩ := hb
      have hV : 0 < W - w k := by
        rw [← hW, ← sum_erase_eq_sub hk]
        exact sum_pos (fun i hi => hw i (mem_of_mem_erase hi))
          (card_pos.1 (by rw [card_erase_of_mem hk, hS]; omega))
      have hwk := hw k hk
      have hs : ∀ u v : ℝ, W * (x k * u + y k * v) ^ 2 ≤
          α * u ^ 2 + 2 * β * u * v + γ * v ^ 2 := fun u v => by
        have := psd hα hd (p := α - W * (x k * x k)) (q := β - W * (x k * y k))
          (r := γ - W * (y k * y k)) (by linarith) (by linarith) u v
        linarith
      obtain ⟨i, hi, j, hj, hij, h⟩ := ih (S.erase k) (by rw [card_erase_of_mem hk, hS]; rfl)
        (fun i hi => hw i (mem_of_mem_erase hi))
        (α - w k * (x k * x k)) (β - w k * (x k * y k)) (γ - w k * (y k * y k)) (W - w k)
        (by rw [sum_erase_eq_sub hk, hW]) (by rw [sum_erase_eq_sub hk, hx])
        (by rw [sum_erase_eq_sub hk, hxy]) (by rw [sum_erase_eq_sub hk, hy])
        ((mul_pos_iff_of_pos_left hW0).1 (by
          linarith [mul_nonneg hwk.le (sub_nonneg.2 (hs 1 0)), mul_pos hV hα]))
        (sub_pos.1 ((mul_pos_iff_of_pos_left hW0).1 (by
          linarith [mul_nonneg hwk.le (sub_nonneg.2 hkA), mul_pos hV hδ])))
      refine ⟨i, mem_of_mem_erase hi, j, mem_of_mem_erase hj, hij, fun u v =>
        le_of_mul_le_mul_left ?_ hV⟩
      linarith [mul_le_mul_of_nonneg_left (h u v) hW0.le,
        mul_le_mul_of_nonneg_left (hs u v) hwk.le]
    -- Case B: every row is large
    push Not at hb
    have nn : ∀ f : ι → ℝ, ∀ i ∈ S, 0 ≤ w i * f i ^ 2 := fun f i hi =>
      mul_nonneg (hw i hi).le (sq_nonneg _)
    have s0 : ∀ (f : ι → ℝ) (c : ℝ), ∑ i ∈ S, w i * f i = c →
        ∑ i ∈ S, w i * (W * f i - c) = 0 := fun f c h => by
      have e : ∀ i, w i * (W * f i - c) = W * (w i * f i) - c * w i := fun i => by ring
      simp only [e, sum_sub_distrib, ← mul_sum, h, hW]; ring
    obtain ⟨A, hA, sA⟩ : ∃ A : ι → ℝ, (∀ i, A i = W * (x i * x i) - α) ∧
      ∑ i ∈ S, w i * A i = 0 := ⟨_, fun _ => rfl, s0 _ _ hx⟩
    obtain ⟨B, hB, sB⟩ : ∃ B : ι → ℝ, (∀ i, B i = W * (x i * y i) - β) ∧
      ∑ i ∈ S, w i * B i = 0 := ⟨_, fun _ => rfl, s0 _ _ hxy⟩
    obtain ⟨C, hC, sC⟩ : ∃ C : ι → ℝ, (∀ i, C i = W * (y i * y i) - γ) ∧
      ∑ i ∈ S, w i * C i = 0 := ⟨_, fun _ => rfl, s0 _ _ hy⟩
    obtain ⟨P, hP⟩ : ∃ P : ι → ι → ℝ, ∀ i j, P i j = A i * C j + C i * A j - 2 * B i * B j :=
      ⟨_, fun _ _ => rfl⟩
    have hR : ∀ i, ∑ j ∈ S, w j * P i j = 0 := fun i => by
      have e : ∀ j, w j * P i j = A i * (w j * C j) + C i * (w j * A j) - 2 * B i * (w j * B j) :=
        fun j => by rw [hP]; ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sA, sB, sC]; ring
    generalize hAa : ∑ i ∈ S, w i * A i ^ 2 = Aa
    generalize hBb : ∑ i ∈ S, w i * B i ^ 2 = Bb
    generalize hCc : ∑ i ∈ S, w i * C i ^ 2 = Cc
    generalize hAb : ∑ i ∈ S, w i * (A i * B i) = Ab
    generalize hAc : ∑ i ∈ S, w i * (A i * C i) = Ac
    generalize hBc : ∑ i ∈ S, w i * (B i * C i) = Bc
    -- the trace identity `Bb - Ac = W δ`
    have ht : Bb - Ac = W * (α * γ - β ^ 2) := by
      rw [← hBb, ← hAc, ← sum_sub_distrib]
      have e : ∀ i, w i * B i ^ 2 - w i * (A i * C i) = γ * (w i * A i) - 2 * β * (w i * B i)
          + α * (w i * C i) + (α * γ - β ^ 2) * w i := fun i => by rw [hA, hB, hC]; ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sA, sB, sC, hW]
      ring
    -- Buzano's inequality: Cauchy-Schwarz for `A` and `2 Bc B - Bb C`
    have hz : (2 * Bc * Ab - Bb * Ac) ^ 2 ≤ Aa * (Bb ^ 2 * Cc) := by
      have h := sum_sq_le_sum_mul_sum_of_sq_le_mul S
        (r := fun i => w i * (A i * (2 * Bc * B i - Bb * C i))) (nn A)
        (nn fun i => 2 * Bc * B i - Bb * C i) fun i _ => le_of_eq (by ring)
      have e1 : ∑ i ∈ S, w i * (A i * (2 * Bc * B i - Bb * C i)) = 2 * Bc * Ab - Bb * Ac := by
        rw [← hAb, ← hAc, mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      have e2 : ∑ i ∈ S, w i * (2 * Bc * B i - Bb * C i) ^ 2 = Bb ^ 2 * Cc := by
        have e : ∀ i, w i * (2 * Bc * B i - Bb * C i) ^ 2 = 4 * Bc ^ 2 * (w i * B i ^ 2)
            - 4 * Bc * Bb * (w i * (B i * C i)) + Bb ^ 2 * (w i * C i ^ 2) := fun i => by ring
        simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hBb, hBc, hCc]
        ring
      rwa [e1, e2, hAa] at h
    have hPP : ∑ a ∈ S, ∑ b ∈ S, w a * w b * P a b ^ 2 =
        2 * (Aa * Cc + 2 * Bb ^ 2 + Ac ^ 2 - 4 * Ab * Bc) := by
      have e : ∀ a b, w a * w b * P a b ^ 2 = w a * A a ^ 2 * (w b * C b ^ 2)
          + w a * C a ^ 2 * (w b * A b ^ 2) + 4 * (w a * B a ^ 2 * (w b * B b ^ 2))
          + 2 * (w a * (A a * C a) * (w b * (A b * C b)))
          - 4 * (w a * (A a * B a) * (w b * (B b * C b)))
          - 4 * (w a * (B a * C a) * (w b * (A b * B b))) := fun a b => by rw [hP]; ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hAa, hBb, hCc, hAb,
        hAc, hBc]
      ring
    -- the weights `w a w b W² det (s a, s b)²`: weighted sum of `P` and total weight
    have h1 : ∑ a ∈ S, ∑ b ∈ S, w a * w b * (W ^ 2 * (x a * y b - x b * y a) ^ 2) * P a b =
        ∑ a ∈ S, ∑ b ∈ S, w a * w b * P a b ^ 2 := by
      have e : ∀ a b, w a * w b * (W ^ 2 * (x a * y b - x b * y a) ^ 2) * P a b =
          w a * w b * P a b ^ 2
          + w a * (γ * A a - 2 * β * B a + α * C a + 2 * (α * γ - β ^ 2)) * (w b * P a b)
          + w b * (γ * A b - 2 * β * B b + α * C b) * (w a * P b a) := fun a b => by
        simp only [hP, hA, hB, hC]; ring
      have z : ∑ a ∈ S, ∑ b ∈ S, w b * (γ * A b - 2 * β * B b + α * C b) * (w a * P b a) = 0 := by
        rw [sum_comm]; simp only [← mul_sum, hR, mul_zero, sum_const_zero]
      simp only [e, sum_add_distrib, ← mul_sum, hR, mul_zero, add_zero, z]
    have h2 : ∑ a ∈ S, ∑ b ∈ S, w a * w b * (W ^ 2 * (x a * y b - x b * y a) ^ 2) =
        2 * W ^ 2 * (α * γ - β ^ 2) := by
      have e : ∀ a b, w a * w b * (W ^ 2 * (x a * y b - x b * y a) ^ 2) =
          W ^ 2 * (w a * (x a * x a) * (w b * (y b * y b)))
          - 2 * W ^ 2 * (w a * (x a * y a) * (w b * (x b * y b)))
          + W ^ 2 * (w a * (y a * y a) * (w b * (x b * x b))) := fun a b => by ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hx, hy, hxy]
      ring
    -- the pair that maximises `P`
    obtain ⟨⟨i, j⟩, hij, hm⟩ := exists_max_image (S ×ˢ S) (fun p => P p.1 p.2) (hS'.product hS')
    obtain ⟨hi, hj⟩ := mem_product.1 hij
    have h3 : ∑ a ∈ S, ∑ b ∈ S, w a * w b * (W ^ 2 * (x a * y b - x b * y a) ^ 2) * P a b ≤
        2 * W ^ 2 * (α * γ - β ^ 2) * P i j := by
      rw [← h2, sum_mul]
      refine sum_le_sum fun a ha => ?_
      rw [sum_mul]
      exact sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_left (hm (a, b) (mem_product.2 ⟨ha, hb⟩))
          (mul_nonneg (mul_nonneg (hw a ha).le (hw b hb).le) (by positivity))
    have h4 : α * γ - β ^ 2 ≤ P i j := by
      rw [h1, hPP] at h3
      have hG : 2 * (2 * Bc * Ab - Bb * Ac) ≤ Aa * Cc + Bb ^ 2 :=
        (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (Aa * Cc - Bb ^ 2)])
          (add_nonneg (mul_nonneg (hAa ▸ sum_nonneg (nn A)) (hCc ▸ sum_nonneg (nn C)))
            (sq_nonneg _))).2
      have e : (Bb - Ac) ^ 2 = (W * (α * γ - β ^ 2)) ^ 2 := by rw [ht]
      have : 2 * W ^ 2 * (α * γ - β ^ 2) * (α * γ - β ^ 2) ≤
          2 * W ^ 2 * (α * γ - β ^ 2) * P i j := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    simp only [hP, hA, hB, hC] at h4
    refine ⟨i, hi, j, hj, ?_, fun u v => ?_⟩
    · rintro rfl
      linarith [hb i hi]
    · have := psd hα hd (p := W * (x i * x i + x j * x j) - α)
        (q := W * (x i * y i + x j * y j) - β) (r := W * (y i * y i + y j * y j) - γ)
        (by linarith) (by linarith [hb i hi, hb j hj]) u v
      linarith

open Matrix
open scoped Matrix.Norms.L2Operator

lemma fin {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℝ) (w : Fin n → ℝ) (hw : ∀ r, 0 < w r)
    (i j : Fin n) (h : ∀ u v : ℝ, 1 * u ^ 2 + 2 * 0 * u * v + 1 * v ^ 2 ≤
      ((√(w i))⁻¹ * U i 0 * u + (√(w i))⁻¹ * U i 1 * v) ^ 2 +
        ((√(w j))⁻¹ * U j 0 * u + (√(w j))⁻¹ * U j 1 * v) ^ 2) :
    IsUnit (U.submatrix ![i, j] id) ∧
      ‖(U.submatrix ![i, j] id)⁻¹ * diagonal ![√(w i), √(w j)]‖ ≤ 1 := by
  have key : ∀ z : Fin 2 → ℝ, z 0 ^ 2 + z 1 ^ 2 ≤
      ((√(w i))⁻¹ * (U.submatrix ![i, j] id *ᵥ z) 0) ^ 2 +
        ((√(w j))⁻¹ * (U.submatrix ![i, j] id *ᵥ z) 1) ^ 2 := fun z => by
    have := h (z 0) (z 1)
    simp only [mulVec, dotProduct, Fin.sum_univ_two, submatrix_apply, id, cons_val_zero,
      cons_val_one]
    linarith
  have hdet : (U.submatrix ![i, j] id).det ≠ 0 := fun h0 => by
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    have := key v
    rw [hv] at this
    simp only [Pi.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at this
    exact hv0 (funext fun t => by
      fin_cases t <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  refine ⟨(isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet), ?_⟩
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [one_mul, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have := key (((U.submatrix ![i, j] id)⁻¹ * diagonal ![√(w i), √(w j)]) *ᵥ y.ofLp)
  rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mul] at this
  simp [Fin.sum_univ_two, mulVec_diagonal, (Real.sqrt_pos.2 (hw i)).ne',
    (Real.sqrt_pos.2 (hw j)).ne'] at this ⊢
  linarith

lemma weighted (n : ℕ) (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin 2) ℝ) (hU : Uᵀ * U = 1)
    (w : Fin n → ℝ) (hw : ∀ r, 0 < w r ∧ w r < 1) (hs : ∑ r, w r ≤ 1) :
    ∃ i j : Fin n, i < j ∧ IsUnit (U.submatrix ![i, j] id) ∧
      ‖(U.submatrix ![i, j] id)⁻¹ * diagonal ![√(w i), √(w j)]‖ ≤ 1 := by
  have h00 := congrFun (congrFun hU 0) 0
  have h01 := congrFun (congrFun hU 0) 1
  have h11 := congrFun (congrFun hU 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h00 h01 h11
  simp at h00 h01 h11
  have k : ∀ r a b, w r * ((√(w r))⁻¹ * a * ((√(w r))⁻¹ * b)) = a * b := fun r a b => by
    have : w r * (√(w r))⁻¹ ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt (hw r).1.le, mul_inv_cancel₀ (hw r).1.ne']
    linear_combination a * b * this
  obtain ⟨i, -, j, -, hij, h⟩ := claim (fun r => (√(w r))⁻¹ * U r 0)
    (fun r => (√(w r))⁻¹ * U r 1) w (n - 1) univ (by rw [card_univ, Fintype.card_fin]; omega)
    (fun r _ => (hw r).1) 1 0 1 _ rfl ((sum_congr rfl fun r _ => k r _ _).trans h00)
    ((sum_congr rfl fun r _ => k r _ _).trans h01) ((sum_congr rfl fun r _ => k r _ _).trans h11)
    one_pos (by norm_num)
  have h' := fun u v => (h u v).trans (mul_le_of_le_one_left (by positivity) hs)
  rcases lt_or_gt_of_ne hij with l | l
  · exact ⟨i, j, l, fin U w (fun r => (hw r).1) i j h'⟩
  · exact ⟨j, i, l, fin U w (fun r => (hw r).1) j i fun u v =>
      (h' u v).trans_eq (add_comm _ _)⟩

end GTZ

open Matrix in
open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34506.main := by
  refine ⟨GTZ.weighted, fun n hn U hU => ?_⟩
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨i, j, hij, hu, h⟩ := GTZ.weighted n hn U hU (fun _ => (n : ℝ)⁻¹)
    (fun _ => ⟨by positivity, inv_lt_one_of_one_lt₀ (by exact_mod_cast hn)⟩)
    (by simp [hn0.ne'])
  refine ⟨i, j, hij, hu, ?_⟩
  rw [show (![√(n : ℝ)⁻¹, √(n : ℝ)⁻¹] : Fin 2 → ℝ) = fun _ => √(n : ℝ)⁻¹ from by
    ext t; fin_cases t <;> rfl, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one,
    norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_inv,
    inv_mul_le_iff₀ (Real.sqrt_pos.2 hn0), mul_one] at h
  exact h
