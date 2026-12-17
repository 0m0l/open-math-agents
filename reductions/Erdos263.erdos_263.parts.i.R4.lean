import FormalConjectures.ErdosProblems.«263»
import Mathlib

/-! # Reduction Erdos263.erdos_263.parts.i.R4: the combined (bounded-product ∪ lcm-decay) split

Reduction Erdos263.erdos_263.parts.i.R4 of Erdős Problem 263 (part i), `a n = 2 ^ 2 ^ n`.

This reduction strictly narrows the open core of R2 and of R3 by *unioning* the two branches those
reductions settle separately, and it proves the union inside this file.

* `H2` (proved here): if either
   (a) the ratio product is bounded, `∃ C, ∀ M, ∏_{k<M} b k ≤ C · ∏_{k<M} a k`, or
   (b) the prefix-lcm ratio has zero liminf, `∀ c > 0, ∀ N, ∃ n ≥ N, lcm (b 0..b (n-1)) ≤ c · a n`,
  then `∑' n, 1 / b n` is irrational. Part (a) is the bounded-product branch (proof of R2, reproduced
  verbatim below in namespaces `OMA.R_Erdos263_erdos_263_parts_i_R2`, `OMA263B`, `OMA263`, `OMA263D`,
  `Erdos263Lam`, `OMA263G`; credit sw-qod.4.12's team). Part (b) is the lcm branch (proof of R3,
  reproduced verbatim below in `OMA.R_Erdos263_erdos_263_parts_i_R3`, `Erdos263P1Lcm`,
  `Erdos263Integrality`; credit the R3 authors). Nothing is assumed in either branch.
* `H1` (open): the residual case — ratio product unbounded AND `liminf lcm (b 0..b (n-1)) / a n > 0`.
  This is the Kovač–Tao (arXiv:2406.17593) / Koizumi (arXiv:2504.05933, Remark 22) / Erdős–Graham Q5
  boundary. `H1` here is strictly narrower than R2's open `H1` and strictly narrower than R3's open
  `H1`: it requires both complements at once. Neither R2 nor R3 contains this reduction.

`main : H1 → H2 → type_of% @Erdos263.erdos_263.parts.i`; the trichotomy is exhaustive, so proving
`H1` would finish Erdős 263 (i).

Credits: bounded-product branch = sw-qod.4.12 and team (sw-qod.4.12.1/.2/.7/.8/.9, sw-qod.4.9,
sw-qod.4.2); lcm branch = the R3 team (reduction proposed as sw-9zq.6.2's package); the union
reduction, the residual statement `H1` and `main` = lead sw-pml.7.11 (this file only assembles and
does not alter those two proofs).
-/

namespace OMA.R_Erdos263_erdos_263_parts_i_R4

open Filter
open scoped Topology

/-- **H1** — the residual branch (open): the ratio product is unbounded and `liminf lcm/a n > 0`. -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    ¬ (∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ,
        (∏ n ∈ Finset.range M, b n) ≤ C * (∏ n ∈ Finset.range M, 2 ^ 2 ^ n)) →
    ¬ (∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) →
    Tendsto (fun n : ℕ => (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1) →
      Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ))

/-- **H2** — the union of the two settled branches (PROVED in this file). -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    ((∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ,
        (∏ n ∈ Finset.range M, b n) ≤ C * (∏ n ∈ Finset.range M, 2 ^ 2 ^ n)) ∨
     (∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))) →
    Tendsto (fun n : ℕ => (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1) →
      Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ))

end OMA.R_Erdos263_erdos_263_parts_i_R4

/- ==================== bounded-product branch: the R2 proof, verbatim ==================== -/

/-! # Reduction Erdos263.erdos_263.parts.i.R2: the bounded-ratio-product branch

Erdős Problem 263 (i) splits at boundedness of the ratio product `∏_{k<M} (b_k / a_k)`,
`a_n = 2^(2^n)`.  The bounded branch (H2) is proved in this file; the unbounded branch
(H1) is the open Erdős–Graham Q5 / Koizumi Remark 22 boundary. -/

-- Reduction Erdos263.erdos_263.parts.i.R2 of Erdős Problem 263 (part i)
-- Credit: sw-qod.4.12 (NT lane, with sw-qod.4.12.1/.2/.7/.8/.9, sw-qod.4.9 and sw-qod.4.2 audits)
--
-- The target asks: for a_n = 2^(2^n), every positive integer sequence b with a_n/b_n -> 1 has
-- irrational sum 1/b_n.  This reduction splits at boundedness of the ratio product
-- prod_{k<M} (b_k / a_k):
--   * H2 (bounded ratio product) is PROVED IN THIS FILE (see `irrational_of_bounded_local` below):
--     the integrality `S = p/q => q * B_M * T_M in Z`, the discreteness of (1/q)Z, the forced
--     m-Sylvester recursion and the exclusion of every Sylvester start at alpha = 2 are all
--     proved here.  This branch is infinite: it contains every b with sum |b_n/a_n - 1| < inf,
--     e.g. b_n = a_n + O(a_n^theta), theta < 1.
--   * H1 (unbounded ratio product) is the remaining open branch = Erdos--Graham Q5 boundary
--     (Koizumi, arXiv:2504.05933, Remark 22).  Nothing here claims H1.
-- Credit for the rigidity mechanism: Erdos--Straus 1963 / Duverney 2001 (see also Koizumi,
-- arXiv:2504.05933, for the current rigidity context).  The alpha = 2 Sylvester exclusion is ours.

namespace OMA.R_Erdos263_erdos_263_parts_i_R2

open Filter
open scoped Topology

/-- **H1** -- the unbounded-ratio-product branch of the target (open). -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    ¬ (∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ,
        (∏ n ∈ Finset.range M, b n) ≤ C * (∏ n ∈ Finset.range M, 2 ^ 2 ^ n)) →
    Tendsto (fun n : ℕ => ((2 : ℕ) ^ 2 ^ n : ℝ) / (b n : ℝ)) atTop (𝓝 1) →
      Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ))

/-- **H2** -- the bounded-ratio-product branch of the target (PROVED in this file). -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    (∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ,
        (∏ n ∈ Finset.range M, b n) ≤ C * (∏ n ∈ Finset.range M, 2 ^ 2 ^ n)) →
    Tendsto (fun n : ℕ => ((2 : ℕ) ^ 2 ^ n : ℝ) / (b n : ℝ)) atTop (𝓝 1) →
      Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ))


/-
# Erdős 263(i): the two analytic limits of the bounded-product branch

`(2 ^ 2 ^ n : ℕ) = 2^(2^n)` (`(2 ^ 2 ^ (n+1) : ℕ) = (2 ^ 2 ^ n : ℕ) ^ 2`), `(∏ t ∈ Finset.range M, ((b) t : ℝ)) = ∏_{n<M} b n`, `(∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)) = ∑' k, 1/b (M+k)`,
`((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))) = (∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))`.

* `a_mul_T_tendsto_one`  : `(2 ^ 2 ^ M : ℕ) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)) → 1`  (needs `a_n/b_n → 1`).
* `X_diff_tendsto_zero`  : `|((∏ t ∈ Finset.range (M+1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M+1)) + k) : ℝ))) - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)))| → 0` (additionally needs `B_M ≤ C · ∏_{n<M} a_n`).

The second is where the rigidity of `q·X_M ∈ ℤ` gets its vanishing increments from.

Independent worker contribution (sw-qod.4.12.9); `prod_a_eq_half` is copied from the lead's
`Rigidity263.lean`, `tail_split`/`eventually_one_div_b_le` from the lead's `Summ263.lean` and
`SylStep263.lean`.
-/

namespace OMA263B

open Filter Finset
open scoped Topology








/- ## Elementary arithmetic of `a` -/

lemma a_pos (n : ℕ) : 0 < (2 ^ 2 ^ n : ℕ) := by positivity

lemma a_two_le (n : ℕ) : 2 ≤ (2 ^ 2 ^ n : ℕ) := by
  have h : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ n) := pow_le_pow_right₀ (by norm_num) h

lemma a_succ (n : ℕ) : (2 ^ 2 ^ (n + 1) : ℕ) = (2 ^ 2 ^ n : ℕ) * (2 ^ 2 ^ n : ℕ) := by
  have h : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [pow_succ]

  rw [h, pow_mul]
  ring

/-- `(2 ^ 2 ^ (n+j) : ℕ) ≥ (2 ^ 2 ^ n : ℕ) · 2^j`: each step at least doubles. -/
lemma a_add_ge (n j : ℕ) : (2 ^ 2 ^ n : ℕ) * 2 ^ j ≤ (2 ^ 2 ^ (n + j) : ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
      calc (2 ^ 2 ^ n : ℕ) * 2 ^ (j + 1) = (2 ^ 2 ^ n : ℕ) * 2 ^ j * 2 := by rw [pow_succ]; ring
        _ ≤ (2 ^ 2 ^ (n + j) : ℕ) * 2 := Nat.mul_le_mul_right 2 ih
        _ ≤ (2 ^ 2 ^ (n + j) : ℕ) * (2 ^ 2 ^ (n + j) : ℕ) := Nat.mul_le_mul_left _ (a_two_le (n + j))
        _ = (2 ^ 2 ^ (n + j + 1) : ℕ) := (a_succ (n + j)).symm
        _ = (2 ^ 2 ^ (n + (j + 1)) : ℕ) := by congr 1

lemma a_ge_two_pow (M : ℕ) : 2 ^ M ≤ (2 ^ 2 ^ M : ℕ) :=
  pow_le_pow_right₀ (by norm_num) (le_of_lt (Nat.lt_pow_self (by norm_num)))

lemma cast_a_ge_two_pow (M : ℕ) : (2 : ℝ) ^ M ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by
  have h : ((2 ^ M : ℕ) : ℝ) ≤ (((2 ^ 2 ^ M : ℕ) : ℕ) : ℝ) := by exact_mod_cast a_ge_two_pow M
  calc (2 : ℝ) ^ M = ((2 ^ M : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := h

/-- The geometric comparison for the tail of `1/a`. -/
lemma one_div_a_add_le (n j : ℕ) :
    (1 : ℝ) / ((2 ^ 2 ^ (n + j) : ℕ) : ℝ) ≤ ((1 : ℝ) / ((2 ^ 2 ^ n : ℕ) : ℝ)) * (1 / 2) ^ j := by
  have h1 : ((2 ^ 2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ j ≤ ((2 ^ 2 ^ (n + j) : ℕ) : ℝ) := by
    have h : (((2 ^ 2 ^ n : ℕ) * 2 ^ j : ℕ) : ℝ) ≤ (((2 ^ 2 ^ (n + j) : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast a_add_ge n j
    calc ((2 ^ 2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ j = (((2 ^ 2 ^ n : ℕ) * 2 ^ j : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((2 ^ 2 ^ (n + j) : ℕ) : ℝ) := h
  have hM : (0 : ℝ) < ((2 ^ 2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ j := by
    have := a_pos n; positivity
  have hY : (0 : ℝ) < ((2 ^ 2 ^ (n + j) : ℕ) : ℝ) := by have := a_pos (n + j); positivity
  have step1 : (1 : ℝ) / ((2 ^ 2 ^ (n + j) : ℕ) : ℝ) ≤ 1 / (((2 ^ 2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ j) := by
    rw [div_le_div_iff₀ hY hM]
    simpa using h1
  have h2j : (1 / 2 : ℝ) ^ j = 1 / (2 : ℝ) ^ j := by
    rw [one_div, inv_pow, one_div]
  have step2 : (1 : ℝ) / (((2 ^ 2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ j) = ((1 : ℝ) / ((2 ^ 2 ^ n : ℕ) : ℝ)) * (1 / 2) ^ j := by
    rw [h2j, ← one_div_mul_one_div]
  rw [step2] at step1
  exact step1

/- ## `a_n / b_n → 1` gives `1/b_n ≤ 2/a_n` eventually -/

lemma eventually_one_div_b_le (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (b n : ℝ) ≤ 2 * ((1 : ℝ) / ((2 ^ 2 ^ n : ℕ) : ℝ)) := by
  have hbound : ∀ᶠ n : ℕ in atTop, ((2 ^ 2 ^ n : ℕ) : ℝ) ≤ 2 * (b n : ℝ) := by
    have h := hlim.eventually (eventually_le_nhds (show (1 : ℝ) < 2 by norm_num))
    filter_upwards [h] with n hn
    have hbpos : (0 : ℝ) < (b n : ℝ) := by have := hb n; positivity
    rw [div_le_iff₀ hbpos] at hn
    linarith
  filter_upwards [hbound] with n hn
  have hbpos : (0 : ℝ) < (b n : ℝ) := by have := hb n; positivity
  have hapos : (0 : ℝ) < ((2 ^ 2 ^ n : ℕ) : ℝ) := by have := a_pos n; positivity
  rw [mul_one_div, div_le_div_iff₀ hbpos hapos]
  linarith

/- ## Bounded multiplier helpers -/

/-- A nonnegative bounded multiplier kills (2 ^ 2 ^ vanishing : ℕ) sequence. -/
lemma tendsto_mul_of_bounded (c x : ℕ → ℝ) (C : ℝ) (hc0 : ∀ M, 0 ≤ c M)
    (hC : ∀ M, c M ≤ C) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun M => c M * x M) atTop (𝓝 0) := by
  have hCx : Tendsto (fun M : ℕ => C * |x M|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => |x M|) atTop (𝓝 0) := by
      simpa using hx.abs
    have h2 := h1.const_mul C
    simpa using h2
  have habs : Tendsto (fun M : ℕ => |c M * x M|) atTop (𝓝 0) := by
    refine squeeze_zero (fun M => abs_nonneg _) (fun M => ?_) hCx
    calc |c M * x M| = |c M| * |x M| := abs_mul _ _
      _ = c M * |x M| := by rw [abs_of_nonneg (hc0 M)]
      _ ≤ C * |x M| := mul_le_mul_of_nonneg_right (hC M) (abs_nonneg _)
  exact (tendsto_zero_iff_abs_tendsto_zero (f := fun M => c M * x M)).2 habs

/- ## The tail bound `∑_{k} 1/b (M+1+k) ≤ 4 / (2 ^ 2 ^ (M+1) : ℕ)` -/

lemma tsum_one_div_b_tail_le (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hsumm : Summable (fun n : ℕ => (1 : ℝ) / (b n : ℝ)))
    (hlim : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1)) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      (∑' k : ℕ, (1 : ℝ) / (b (M + 1 + k) : ℝ)) ≤ 4 / ((2 ^ 2 ^ (M + 1) : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_one_div_b_le b hb hlim)
  refine ⟨N, fun M hM => ?_⟩
  set c : ℝ := 1 / ((2 ^ 2 ^ (M + 1) : ℕ) : ℝ) with hc
  have hsum' : Summable (fun k : ℕ => (1 : ℝ) / (b (M + 1 + k) : ℝ)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (M + 1)).2 hsumm
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hterm : ∀ k : ℕ, (1 : ℝ) / (b (M + 1 + k) : ℝ) ≤ 2 * (c * (1 / 2) ^ k) := by
    intro k
    have hnk : N ≤ M + 1 + k := by omega
    have hbk := hN (M + 1 + k) hnk
    have hg := one_div_a_add_le (M + 1) k
    have hc' : c = (1 : ℝ) / ((2 ^ 2 ^ (M + 1) : ℕ) : ℝ) := hc
    calc (1 : ℝ) / (b (M + 1 + k) : ℝ) ≤ 2 * ((1 : ℝ) / ((2 ^ 2 ^ (M + 1 + k) : ℕ) : ℝ)) := hbk
      _ ≤ 2 * (c * (1 / 2) ^ k) := by
          rw [hc']
          exact mul_le_mul_of_nonneg_left hg (by norm_num)
  have hgeom : Summable (fun k : ℕ => 2 * (c * (1 / 2) ^ k)) := by
    have h1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h1.mul_left c).mul_left 2
  have hle := Summable.tsum_le_tsum hterm hsum' hgeom
  have heq : (∑' k : ℕ, 2 * (c * (1 / 2) ^ k)) = 4 / ((2 ^ 2 ^ (M + 1) : ℕ) : ℝ) := by
    rw [tsum_mul_left, tsum_mul_left]
    have hg : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
      rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖((1 : ℝ) / 2)‖ < 1)]
      norm_num
    rw [hg, hc]
    ring
  calc (∑' k : ℕ, (1 : ℝ) / (b (M + 1 + k) : ℝ)) ≤ ∑' k : ℕ, 2 * (c * (1 / 2) ^ k) := hle
    _ = 4 / ((2 ^ 2 ^ (M + 1) : ℕ) : ℝ) := heq

/- ## E2: `a_M · T_M → 1` -/

/-- Tail split at the front: `T_M = 1/b_M + T_{M+1}`. -/
lemma T_split (b : ℕ → ℕ)
    (hsumm : Summable (fun n : ℕ => (1 : ℝ) / (b n : ℝ))) (M : ℕ) :
    (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)) = (1 : ℝ) / (b M : ℝ) + (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ)) := by
  have hg : Summable (fun k : ℕ => (1 : ℝ) / (b (M + k) : ℝ)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (b n : ℝ)) M).2 hsumm
    simpa [Nat.add_comm] using h
  have h := hg.tsum_eq_zero_add
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem a_mul_T_tendsto_one (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1))
    (hsumm : Summable (fun n : ℕ => (1 : ℝ) / (b n : ℝ))) :
    Tendsto (fun M : ℕ => ((2 ^ 2 ^ M : ℕ) : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))) atTop (𝓝 1) := by
  -- the first term
  have h1 : Tendsto (fun M : ℕ => ((2 ^ 2 ^ M : ℕ) : ℝ) * ((1 : ℝ) / (b M : ℝ))) atTop (𝓝 1) := by
    simpa only [mul_one_div] using hlim
  -- the rest of the tail is negligible
  have h2 : Tendsto (fun M : ℕ => ((2 ^ 2 ^ M : ℕ) : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := tsum_one_div_b_tail_le b hb hsumm hlim
    have hz : Tendsto (fun M : ℕ => (4 : ℝ) / ((2 ^ 2 ^ M : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun M => by positivity) (fun M => ?_)
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop 4)
      have hle := cast_a_ge_two_pow M
      have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have haM : (0 : ℝ) < ((2 ^ 2 ^ M : ℕ) : ℝ) := by have := a_pos M; positivity
      rw [div_le_div_iff₀ haM h2M]
      linarith
    refine squeeze_zero' (Eventually.of_forall fun M => ?_) ?_ hz
    · have haM : (0 : ℝ) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by positivity
      have hT : (0 : ℝ) ≤ (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ)) := tsum_nonneg (fun k => by positivity)
      exact mul_nonneg haM hT
    · filter_upwards [eventually_ge_atTop N] with M hM
      have haM : (0 : ℝ) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by positivity
      have hT := hN M hM
      calc ((2 ^ 2 ^ M : ℕ) : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ)) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) * (4 / ((2 ^ 2 ^ (M + 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hT haM
        _ = 4 / ((2 ^ 2 ^ M : ℕ) : ℝ) := by
            have hsucc : ((2 ^ 2 ^ (M + 1) : ℕ) : ℝ) = ((2 ^ 2 ^ M : ℕ) : ℝ) * ((2 ^ 2 ^ M : ℕ) : ℝ) := by
              rw [a_succ]; push_cast; ring
            rw [hsucc]
            have haM0 : ((2 ^ 2 ^ M : ℕ) : ℝ) ≠ 0 := by have := a_pos M; positivity
            field_simp
  have hsum := h1.add h2
  have hlim1 : Tendsto
      (fun M : ℕ => ((2 ^ 2 ^ M : ℕ) : ℝ) * ((1 : ℝ) / (b M : ℝ)) + ((2 ^ 2 ^ M : ℕ) : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ)))
      atTop (𝓝 1) := by
    simpa using hsum
  exact hlim1.congr' (Eventually.of_forall fun M => by
    show ((2 ^ 2 ^ M : ℕ) : ℝ) * ((1 : ℝ) / (b M : ℝ)) + ((2 ^ 2 ^ M : ℕ) : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ)) = ((2 ^ 2 ^ M : ℕ) : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))
    rw [T_split b hsumm M]
    ring)

/- ## `B_M / ∏_{n<M} a_n = λ_M` and the two algebraic identities for `X` -/

/-- `∏_{n<M} 2^(2^n) = 2^(2^M - 1)` (copied from the lead's `Rigidity263.lean`). -/
lemma prod_a_eq_half (M : ℕ) :
    (∏ n ∈ Finset.range M, 2 ^ 2 ^ n) = 2 ^ (2 ^ M - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.prod_range_succ, ih, ← pow_add]
      have h2 : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [pow_succ]; ring
      have hM : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      rw [show 2 ^ M - 1 + 2 ^ M = 2 ^ M + 2 ^ M - 1 from by omega, h2]

/-- `∏_{n<M} a_n = a_M / 2`. -/
lemma Pa_eq_half (M : ℕ) : (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ)) = ((2 ^ 2 ^ M : ℕ) : ℝ) / 2 := by
  have h1 : (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ)) = ((∏ n ∈ Finset.range M, 2 ^ 2 ^ n : ℕ) : ℝ) := by

    push_cast
    rfl
  rw [h1, prod_a_eq_half]
  have hcast : ((2 ^ (2 ^ M - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ M - 1) := by push_cast; rfl
  rw [hcast]

  push_cast
  have h2M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← pow_succ, Nat.sub_add_cancel h2M]

lemma Pa_pos (M : ℕ) : 0 < (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ)) := by

  exact Finset.prod_pos (fun i _ => by have := a_pos i; positivity)

lemma lam_nonneg (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (M : ℕ) : 0 ≤ ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) := by

  exact div_nonneg
    (Finset.prod_nonneg (fun i _ => by have := hb i; positivity))
    (le_of_lt (Pa_pos M))

lemma lam_le (b : ℕ → ℕ) {C : ℝ} (hbdd : ∀ M, (∏ t ∈ Finset.range M, ((b) t : ℝ)) ≤ C * (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) (M : ℕ) :
    ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) ≤ C := by

  rw [div_le_iff₀ (Pa_pos M)]
  exact hbdd M

/-- `λ_{M+1} = λ_M · b_M/a_M`. -/
lemma lam_succ (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (M : ℕ) :
    ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) = ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) * ((b M : ℝ) / ((2 ^ 2 ^ M : ℕ) : ℝ)) := by
  have hbM : (b M : ℝ) ≠ 0 := by
    have h := hb M
    have h' : (0 : ℝ) < (b M : ℝ) := by exact_mod_cast h
    exact ne_of_gt h'
  have haM : ((2 ^ 2 ^ M : ℕ) : ℝ) ≠ 0 := by have := a_pos M; positivity

  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  field_simp

/-- `X_M - λ_M/2 = (λ_M/2)·(a_M T_M - 1)`. -/
lemma X_sub_lam (b : ℕ → ℕ) (M : ℕ) :
    ((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))) - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 = (((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2) * (((2 ^ 2 ^ M : ℕ) : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)) - 1) := by
  have haM : ((2 ^ 2 ^ M : ℕ) : ℝ) ≠ 0 := by have := a_pos M; positivity
  have hP := Pa_eq_half M

  rw [hP]
  field_simp

/- ## E3: `|X_{M+1} - X_M| → 0` -/

theorem X_diff_tendsto_zero (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1))
    (hsumm : Summable (fun n : ℕ => (1 : ℝ) / (b n : ℝ)))
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ M, (∏ t ∈ Finset.range M, ((b) t : ℝ)) ≤ C * ∏ n ∈ Finset.range M, ((2 ^ 2 ^ n : ℕ) : ℝ)) :
    Tendsto (fun M : ℕ => |((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)))|) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hCM⟩ := hbdd
  have hCM' : ∀ M, (∏ t ∈ Finset.range M, ((b) t : ℝ)) ≤ C * (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ)) := fun M => hCM M
  have hlam0 : ∀ M, 0 ≤ ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) := fun M => lam_nonneg b hb M
  have hlamC : ∀ M, ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) ≤ C := fun M => lam_le b hCM' M
  -- (i) `X_M - λ_M/2 → 0`
  have hXerr : Tendsto (fun M : ℕ => ((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))) - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2) atTop (𝓝 0) := by
    have hE2 := a_mul_T_tendsto_one b hb hlim hsumm
    have hx : Tendsto (fun M : ℕ => ((2 ^ 2 ^ M : ℕ) : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)) - 1) atTop (𝓝 0) := by
      have h := hE2.sub_const 1
      simpa using h
    have hmul := tendsto_mul_of_bounded (fun M => ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2)
      (fun M => ((2 ^ 2 ^ M : ℕ) : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)) - 1) (C / 2)
      (fun M => by linarith [hlam0 M]) (fun M => by linarith [hlamC M]) hx
    exact hmul.congr' (Eventually.of_forall fun M => (X_sub_lam b M).symm)
  -- (ii) `λ_{M+1}/2 - λ_M/2 → 0`
  have hlam_step : Tendsto (fun M : ℕ => ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2) atTop (𝓝 0) := by
    have hbdiv : Tendsto (fun n : ℕ => (b n : ℝ) / ((2 ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h := hlim.inv₀ one_ne_zero
      simpa [inv_div] using h
    have hx : Tendsto (fun n : ℕ => (b n : ℝ) / ((2 ^ 2 ^ n : ℕ) : ℝ) - 1) atTop (𝓝 0) := by
      have h := hbdiv.sub_const 1
      simpa using h
    have hmul := tendsto_mul_of_bounded (fun M => ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2)
      (fun M => (b M : ℝ) / ((2 ^ 2 ^ M : ℕ) : ℝ) - 1) (C / 2)
      (fun M => by linarith [hlam0 M]) (fun M => by linarith [hlamC M]) hx
    refine hmul.congr' (Eventually.of_forall fun M => ?_)
    show ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 * ((b M : ℝ) / ((2 ^ 2 ^ M : ℕ) : ℝ) - 1) = ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2
    rw [lam_succ b hb M]
    ring
  -- (iii) triangle inequality
  have hA : Tendsto (fun M : ℕ => |((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) - ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2|) atTop (𝓝 0) := by
    have hshift : Tendsto (fun M : ℕ => M + 1) atTop atTop :=
      (tendsto_add_atTop_iff_nat 1).2 tendsto_id
    have h := (hXerr.comp hshift).abs
    simpa using h
  have hB : Tendsto (fun M : ℕ => |((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2|) atTop (𝓝 0) := by
    have h := hlam_step.abs
    simpa using h
  have hCm : Tendsto (fun M : ℕ => |((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))) - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2|) atTop (𝓝 0) := by
    have h := hXerr.abs
    simpa using h
  have hsum3 : Tendsto
      (fun M : ℕ => |((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) - ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2| + |((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2|
        + |((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))) - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2|) atTop (𝓝 0) := by
    have h := (hA.add hB).add hCm
    simpa using h
  refine squeeze_zero (fun M => abs_nonneg _) (fun M => ?_) hsum3
  have e1 : ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)))
      = (((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) - ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2) + (((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2)
        + (((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)))) := by ring
  rw [e1]
  calc |(((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) - ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2) + (((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2)
        + (((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))))|
      ≤ |(((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) - ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2) + (((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2)|
        + |((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)))| := abs_add_le _ _
    _ ≤ (|((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) - ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2| + |((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2|)
        + |((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ)))| := by
          linarith [abs_add_le (((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) - ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2) (((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2)]
    _ = |((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) (((M + 1)) + k) : ℝ))) - ((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2| + |((∏ t ∈ Finset.range (M + 1), ((b) t : ℝ)) / (∏ t ∈ Finset.range (M + 1), ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2 - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2|
        + |((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))) - ((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2| := by
          rw [abs_sub_comm (((∏ t ∈ Finset.range M, ((b) t : ℝ)) / (∏ t ∈ Finset.range M, ((2 ^ 2 ^ t : ℕ) : ℝ))) / 2) (((∏ t ∈ Finset.range M, ((b) t : ℝ)) * (∑' k : ℕ, (1 : ℝ) / ((b) ((M) + k) : ℝ))))]

end OMA263B



/- # Erdos 263(i): boundary identity and the finite-prefix rationality rigidity
Lead sw-qod.4.12, 2026-11-30. a n = 2^(2^n); a_{n+1} = a_n^2. -/

namespace OMA263

open Finset

/-- The exact model identity behind the boundary: ∏_{n<M} 2^(2^n) = 2^(2^M − 1). -/
lemma prod_a_eq_half (M : ℕ) :
    (∏ n ∈ Finset.range M, 2 ^ 2 ^ n) = 2 ^ (2 ^ M - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.prod_range_succ, ih, ← pow_add]
      have h2 : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by
        rw [pow_succ]; ring
      have hM : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      rw [show 2 ^ M - 1 + 2 ^ M = 2 ^ M + 2 ^ M - 1 from by omega, h2]

/-- `B_M / b n` is an integer (as a rational) when `n < M`, because `b n` divides `B_M`. -/
lemma prod_div_of_mem {b : ℕ → ℕ} {M n : ℕ} (hn : n ∈ Finset.range M) (hb : ∀ n, 0 < b n) :
    ((∏ i ∈ Finset.range M, (b i : ℚ))) / (b n : ℚ)
      = (((∏ i ∈ (Finset.range M).erase n, (b i : ℕ) : ℕ)) : ℚ) := by
  have hbne : ((b n : ℕ) : ℚ) ≠ 0 := by
    have := hb n; positivity
  have h := Finset.mul_prod_erase (Finset.range M) (fun i => ((b i : ℕ) : ℚ)) hn
  rw [← h, mul_div_cancel_left₀ _ hbne]
  push_cast
  rfl

lemma prod_mul_inv {b : ℕ → ℕ} {M n : ℕ} (hn : n ∈ Finset.range M) (hb : ∀ n, 0 < b n) :
    ((∏ i ∈ Finset.range M, (b i : ℚ))) * (1 / (b n : ℚ))
      = (((∏ i ∈ (Finset.range M).erase n, (b i : ℕ) : ℕ)) : ℚ) := by
  rw [mul_one_div, prod_div_of_mem hn hb]

/-- FINITE RIGIDITY (necessary condition for a counterexample). If `S = p/q` rationally and `b`
is positive, then `q * B_M * tail_M` is an integer for every `M`, where `B_M = ∏_{n<M} b n` and
`tail_M = S - ∑_{n<M} 1/b n`. This integrality is the only input used below. -/
theorem rigidity_finite (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (S : ℚ) (p : ℤ) (q : ℕ) (_hq : 0 < q)
    (hS : (q : ℚ) * S = (p : ℚ)) (M : ℕ) :
    ∃ z : ℤ, (q : ℚ) * ((∏ n ∈ Finset.range M, (b n : ℚ)) *
      (S - ∑ n ∈ Finset.range M, (1 : ℚ) / (b n))) = (z : ℚ) := by
  set B : ℚ := ∏ n ∈ Finset.range M, (b n : ℚ) with hB
  have hBnat : B = ((∏ n ∈ Finset.range M, b n : ℕ) : ℚ) := by
    rw [hB]; push_cast; rfl
  -- the prefix part, times q, is a natural number
  have hsum : (q : ℚ) * (B * (∑ n ∈ Finset.range M, (1 : ℚ) / (b n)))
      = ((∑ n ∈ Finset.range M, q * (∏ i ∈ (Finset.range M).erase n, b i) : ℕ) : ℚ) := by
    rw [← mul_assoc, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    rw [mul_assoc, hB, prod_mul_inv hn hb]
    push_cast
    ring
  -- the whole-sum part
  have hkey : (q : ℚ) * (B * S) = (((∏ n ∈ Finset.range M, b n : ℤ)) * p : ℤ) := by
    calc (q : ℚ) * (B * S) = B * ((q : ℚ) * S) := by ring
      _ = B * (p : ℚ) := by rw [hS]
      _ = (((∏ n ∈ Finset.range M, b n : ℕ)) : ℚ) * (p : ℚ) := by rw [hBnat]
      _ = ((((∏ n ∈ Finset.range M, b n : ℤ)) * p : ℤ) : ℚ) := by push_cast; ring
  refine ⟨((∏ n ∈ Finset.range M, b n : ℤ)) * p -
      ((∑ n ∈ Finset.range M, q * (∏ i ∈ (Finset.range M).erase n, b i) : ℕ) : ℤ), ?_⟩
  rw [mul_sub, mul_sub, hkey, hsum]
  push_cast
  ring


/- ## The real-valued form used by the main argument

`T_M = ∑' k, 1/b (M+k)` is real, so the integrality of `q * B_M * T_M` must be stated over ℝ. -/

lemma prod_div_of_mem_real {b : ℕ → ℕ} {M n : ℕ} (hn : n ∈ Finset.range M) (hb : ∀ n, 0 < b n) :
    ((∏ i ∈ Finset.range M, (b i : ℝ))) / (b n : ℝ)
      = (((∏ i ∈ (Finset.range M).erase n, (b i : ℕ) : ℕ)) : ℝ) := by
  have hbne : ((b n : ℕ) : ℝ) ≠ 0 := by
    have := hb n; positivity
  have h := Finset.mul_prod_erase (Finset.range M) (fun i => ((b i : ℕ) : ℝ)) hn
  rw [← h, mul_div_cancel_left₀ _ hbne]
  push_cast
  rfl

lemma prod_mul_inv_real {b : ℕ → ℕ} {M n : ℕ} (hn : n ∈ Finset.range M) (hb : ∀ n, 0 < b n) :
    ((∏ i ∈ Finset.range M, (b i : ℝ))) * (1 / (b n : ℝ))
      = (((∏ i ∈ (Finset.range M).erase n, (b i : ℕ) : ℕ)) : ℝ) := by
  rw [mul_one_div, prod_div_of_mem_real hn hb]

/-- FINITE RIGIDITY, real form: if `S = p/q` then `q * B_M * (S - S_M)` is an integer for every `M`. -/
theorem rigidity_real (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (S : ℝ) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hS : S = (p : ℝ) / (q : ℝ)) (M : ℕ) :
    ∃ z : ℤ, (q : ℝ) * ((∏ n ∈ Finset.range M, (b n : ℝ)) *
      (S - ∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ))) = (z : ℝ) := by
  set B : ℝ := ∏ n ∈ Finset.range M, (b n : ℝ) with hB
  have hBnat : B = ((∏ n ∈ Finset.range M, b n : ℕ) : ℝ) := by
    rw [hB]; push_cast; rfl
  have hsum : (q : ℝ) * (B * (∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ)))
      = ((∑ n ∈ Finset.range M, q * (∏ i ∈ (Finset.range M).erase n, b i) : ℕ) : ℝ) := by
    rw [← mul_assoc, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    rw [mul_assoc, hB, prod_mul_inv_real hn hb]
    push_cast
    ring
  have hkey : (q : ℝ) * (B * S) = (((∏ n ∈ Finset.range M, b n : ℤ)) * p : ℤ) := by
    rw [hS]
    calc (q : ℝ) * (B * ((p : ℝ) / (q : ℝ))) = B * (p : ℝ) := by
          field_simp
      _ = (((∏ n ∈ Finset.range M, b n : ℕ)) : ℝ) * (p : ℝ) := by rw [hBnat]
      _ = ((((∏ n ∈ Finset.range M, b n : ℤ)) * p : ℤ) : ℝ) := by push_cast; ring
  refine ⟨((∏ n ∈ Finset.range M, b n : ℤ)) * p -
      ((∑ n ∈ Finset.range M, q * (∏ i ∈ (Finset.range M).erase n, b i) : ℕ) : ℤ), ?_⟩
  rw [mul_sub, mul_sub, hkey, hsum]
  push_cast
  ring


/-- Tail split: `∑' k, f (k+M) = ∑' n, f n - ∑_{n<M} f n`. -/
lemma tail_eq (f : ℕ → ℝ) (hf : Summable f) (M : ℕ) :
    (∑' k, f (k + M)) = (∑' n, f n) - ∑ n ∈ Finset.range M, f n := by
  have h := hf.sum_add_tsum_nat_add M
  linarith

/-- THE INTEGRALITY OF `q * B_M * T_M` in the form used by the main proof: for a positive `b` with
summable reciprocals and `∑ 1/b = p/q`, `q * (∏_{n<M} b n) * (∑' k, 1/b (M+k))` is an integer,
for every `M`. -/
theorem q_BM_TM_int (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)))
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hS : (∑' n, (1 : ℝ) / (b n : ℝ)) = (p : ℝ) / (q : ℝ)) (M : ℕ) :
    ∃ z : ℤ, (q : ℝ) * ((∏ n ∈ Finset.range M, (b n : ℝ)) *
      (∑' k, (1 : ℝ) / (b (M + k) : ℝ))) = (z : ℝ) := by
  have htail : (∑' k, (1 : ℝ) / (b (M + k) : ℝ))
      = (∑' n, (1 : ℝ) / (b n : ℝ)) - ∑ n ∈ Finset.range M, (1 : ℝ) / (b n : ℝ) := by
    have := tail_eq (fun n => (1 : ℝ) / (b n : ℝ)) hsumm M
    simpa [add_comm] using this
  rw [htail]
  exact rigidity_real b hb _ p q hq hS M

end OMA263



/- # Erdos 263(i): the forced Sylvester recursion
Lead sw-qod.4.12. If `x_M = B_M * T_M` is constant for all `M ≥ M0`, then `b` obeys
`b (M+1) = b M * (b M - 1) + 1` (the m-Sylvester recursion of Erdos–Straus 1963).
-/

namespace OMA263

open Finset

/-- Tail split at the front: `T_L = 1/b L + T_{L+1}`. -/
lemma tail_split (b : ℕ → ℕ)
    (hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ))) (L : ℕ) :
    (∑' k, (1 : ℝ) / (b (L + k) : ℝ))
      = (1 : ℝ) / (b L : ℝ) + (∑' k, (1 : ℝ) / (b (L + 1 + k) : ℝ)) := by
  have hg : Summable (fun k => (1 : ℝ) / (b (L + k) : ℝ)) := by
    have h := (summable_nat_add_iff (f := fun n => (1 : ℝ) / (b n : ℝ)) L).2 hsumm
    simpa [add_comm] using h
  have h := hg.tsum_eq_zero_add
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- The forced recursion. -/
theorem sylvester_forced (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)))
    (M0 : ℕ) (rho : ℝ) (hrho : rho ≠ 0)
    (hconst : ∀ M, M0 ≤ M →
      (∏ n ∈ Finset.range M, (b n : ℝ)) * (∑' k, (1 : ℝ) / (b (M + k) : ℝ)) = rho)
    (M : ℕ) (hM : M0 ≤ M) : b (M + 1) = b M * (b M - 1) + 1 := by
  set B : ℕ → ℝ := fun L => ∏ n ∈ Finset.range L, (b n : ℝ) with hB
  have hconstB : ∀ M, M0 ≤ M → B M * (∑' k, (1 : ℝ) / (b (M + k) : ℝ)) = rho :=
    fun M hM => hconst M hM
  have hBM : ∀ L, B (L + 1) = B L * (b L : ℝ) := by
    intro L
    simp only [hB, Finset.prod_range_succ]
  have hBne : ∀ L, B L ≠ 0 := by
    intro L
    have : B L = ∏ n ∈ Finset.range L, (b n : ℝ) := rfl
    rw [this]
    exact Finset.prod_ne_zero_iff.2 (fun i _ => by have := hb i; positivity)
  have hbne : ∀ L, (b L : ℝ) ≠ 0 := fun L => by have := hb L; positivity
  -- key relation: rho * b L = B L + rho
  have hrel : ∀ L, M0 ≤ L → rho * (b L : ℝ) = B L + rho := by
    intro L hL
    have h1 := hconstB L hL
    have h2 := hconstB (L + 1) (by omega)
    rw [hBM L] at h2
    rw [tail_split b hsumm L] at h1
    rw [mul_add] at h1
    -- h2 : B L * b L * T' = rho ; h1 : B L * (1/b L) + B L * T' = rho
    have h3 : B L * (∑' k, (1 : ℝ) / (b (L + 1 + k) : ℝ)) = rho / (b L : ℝ) := by
      rw [eq_div_iff (hbne L)]
      linarith [h2]
    have h4 : B L * (1 / (b L : ℝ)) = B L / (b L : ℝ) := by ring
    rw [h4] at h1
    have h5 : B L / (b L : ℝ) = rho - rho / (b L : ℝ) := by linarith [h1, h3]
    rw [div_eq_iff (hbne L)] at h5
    have hbpos : (0 : ℝ) < (b L : ℝ) := by have := hb L; positivity
    field_simp at h5
    linarith [h5]
  have h1 := hrel M hM
  have h2 := hrel (M + 1) (by omega)
  rw [hBM M] at h2
  have hb1 : 1 ≤ b M := hb M
  have hkey : (b (M + 1) : ℝ) = ((b M * (b M - 1) + 1 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hb1]
    -- now: b(M+1) = b M * (b M - 1) + 1 in reals
    have : (b (M + 1) : ℝ) * rho = (b M : ℝ) * ((b M : ℝ) - 1) * rho + rho := by
      nlinarith [h1, h2]
    field_simp at this
    linarith [this]
  exact_mod_cast hkey

end OMA263


/- # Eventual constancy on the lattice (1/q)ℤ -/

namespace OMA263D

open Filter
open scoped Topology

/-- If `q * y M` is an integer for every `M` and consecutive differences tend to `0`, then `y` is
eventually constant. -/
theorem eventually_const_of_int_mem (y : ℕ → ℝ) (q : ℕ) (hq : 0 < q)
    (hint : ∀ M, ∃ z : ℤ, (q : ℝ) * y M = (z : ℝ))
    (hdiff : Tendsto (fun M : ℕ => |y (M + 1) - y M|) atTop (𝓝 0)) :
    ∃ rho : ℝ, ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → y M = rho := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- choose M1 from which consecutive differences are < 1/(2q)
  have hev : ∀ᶠ M : ℕ in atTop, |y (M + 1) - y M| < 1 / (2 * (q : ℝ)) := by
    have h := hdiff.eventually (isOpen_Iio.mem_nhds (show (0:ℝ) < 1 / (2 * (q:ℝ)) by positivity))
    filter_upwards [h] with M hM using hM
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 hev
  -- on the lattice, points closer than 1/q coincide
  have key : ∀ M : ℕ, M1 ≤ M → y (M + 1) = y M := by
    intro M hM
    obtain ⟨z1, hz1⟩ := hint M
    obtain ⟨z2, hz2⟩ := hint (M + 1)
    by_contra hne
    have hlt := hM1 M hM
    -- (q:ℝ) * y M is an integer; distinct integers differ by at least 1
    have hdiffint : (q : ℝ) * y (M + 1) - (q : ℝ) * y M = ((z2 - z1 : ℤ) : ℝ) := by
      rw [hz1, hz2]; push_cast; ring
    have hne2 : (z2 - z1 : ℤ) ≠ 0 := by
      intro h0
      apply hne
      have hzero : (q : ℝ) * y (M + 1) - (q : ℝ) * y M = 0 := by
        rw [hdiffint]; simp [h0]
      have : (q : ℝ) * y (M + 1) = (q : ℝ) * y M := by linarith
      exact mul_left_cancel₀ (ne_of_gt hqpos) this
    have hge : (1 : ℝ) ≤ |((z2 - z1 : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |z2 - z1| := Int.one_le_abs hne2
      exact_mod_cast this
    have hquot : y (M + 1) - y M = ((z2 - z1 : ℤ) : ℝ) / (q : ℝ) := by
      rw [eq_div_iff (ne_of_gt hqpos)]
      push_cast
      rw [mul_comm]
      linarith [hdiffint]
    have habs : |y (M + 1) - y M| = |((z2 - z1 : ℤ) : ℝ)| / (q : ℝ) := by
      rw [hquot, abs_div, abs_of_pos hqpos]
    rw [habs] at hlt
    have hge1 : (1 : ℝ) ≤ |((z2 - z1 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne2
    have : (1 : ℝ) / (q : ℝ) ≤ |((z2 - z1 : ℤ) : ℝ)| / (q : ℝ) :=
      div_le_div_of_nonneg_right hge1 (le_of_lt hqpos)
    have hfin : (1 : ℝ) / (q : ℝ) < 1 / (2 * (q : ℝ)) := lt_of_le_of_lt this hlt
    have hm := mul_lt_mul_of_pos_right hfin hqpos
    field_simp at hm
    linarith
  refine ⟨y M1, M1, fun M hM => ?_⟩
  -- y is constant from M1 on
  have : ∀ k : ℕ, y (M1 + k) = y M1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have h := key (M1 + k) (by omega)
        rw [← ih]
        simpa [Nat.add_assoc] using h
  obtain ⟨k, rfl⟩ : ∃ k, M = M1 + k := ⟨M - M1, by omega⟩
  exact this k

end OMA263D

/-
Erdős 263 (i), bounded-λ branch: the Sylvester rigidity kills every candidate `b`.

Context.  `a n = 2 ^ 2 ^ n` so `a (n+1) = a n ^ 2` and `prod_{k<n} a k = a n / 2`.
Assume `b n > 0`, `a n / b n -> 1` and that the product `prod_{k<n} (b k / a k)` stays BOUNDED
(the `λ < ∞` branch).  Then, with `B_M = prod_{k<M} b k` and `T_M = sum_{n>=M} 1/b n`:

  * `x_M := B_M * T_M` lies in `(1/q) Z` when `sum 1/b n = p/q` (`B_M * S` is in `(1/q)Z` and
    `B_M * S_M` is an integer), and its increments vanish (`|x_{M+1} - x_M| -> 0`), so by
    discreteness of the lattice `(1/q) Z` it is EVENTUALLY CONSTANT =: `ρ > 0`;
  * `B_M * T_M = ρ` and `T_M = 1/b_M + T_{M+1}` then give `ρ = (B_M + ρ) / b_M`, i.e.
    `b_M = B_M/ρ + 1`, `B_M = ρ (b_M - 1)`, and hence `b_{M+1} = b_M * (b_M - 1) + 1` (Sylvester).

So the whole branch reduces to: *no integer starting point of the Sylvester recursion
`B (n+1) = B n ^ 2 - B n + 1` produces a sequence asymptotic to `2 ^ 2 ^ n`*.  That is what this
file proves (`sylvester_not_tendsto_one`), and it is the step the earlier notes recorded as the
unbridged gap ("the root sits at a half-integer").  The bridge is the substitution
`s n := B n - 1/2`, under which the recursion becomes exactly `s (n+1) = s n ^ 2 + 1/4`:

  (b_0 - 1/2) ^ (2^n)  <=  b_n  <=  b_1 ^ (2^(n-1))   (n >= 1),

so `log b_n / 2^n` is squeezed between `log (b_0 - 1/2)` and `log b_1 / 2`, uniformly in `n`.
Comparing with `log2 a_{M+n} / 2^n = log2 a_M = 2^M`, an integer, leaves only two cases
`a_M <= b_0 - 1` (ratio -> +infinity) and `a_M >= b_0` (ratio -> 0); in particular the delicate
`b_0 = a_M + 1` case needs no separate argument.
-/

namespace Erdos263Lam

open Filter Topology

/-- `1 <= 2 ^ n` in `ℝ` (the natural-number power is at least one). -/
theorem one_le_two_pow (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
  have h1 : (1 : ℕ) ≤ 2 ^ n := by
    have h0 : (0 : ℕ) < 2 ^ n := pow_pos (by norm_num) n
    omega
  calc (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    _ ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (2 : ℝ) ^ n := by push_cast; ring

/-- Under the Sylvester recursion the shifted sequence `B n - 1/2` is a squaring recursion
with a positive additive constant, so it is bounded below by the `2 ^ n`-fold square of its start. -/
theorem sylvester_lower (B : ℕ → ℝ) (hB0 : 2 ≤ B 0)
    (hB : ∀ n, B (n + 1) = B n ^ 2 - B n + 1) :
    ∀ n, (B 0 - 1 / 2) ^ (2 ^ n) ≤ B n - 1 / 2 := by
  have hbase : (0 : ℝ) < B 0 - 1 / 2 := by linarith
  have hrec : ∀ n, B (n + 1) - 1 / 2 = (B n - 1 / 2) ^ 2 + 1 / 4 := by
    intro n; rw [hB n]; ring
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hy0 : (0 : ℝ) ≤ (B 0 - 1 / 2) ^ (2 ^ k) := (pow_pos hbase _).le
    have hsq : ((B 0 - 1 / 2) ^ (2 ^ k)) ^ 2 ≤ (B k - 1 / 2) ^ 2 := by
      have := mul_self_le_mul_self hy0 ih
      calc ((B 0 - 1 / 2) ^ (2 ^ k)) ^ 2
          = ((B 0 - 1 / 2) ^ (2 ^ k)) * ((B 0 - 1 / 2) ^ (2 ^ k)) := by ring
        _ ≤ (B k - 1 / 2) * (B k - 1 / 2) := this
        _ = (B k - 1 / 2) ^ 2 := by ring
    have hpow : (B 0 - 1 / 2) ^ (2 ^ (k + 1)) = ((B 0 - 1 / 2) ^ (2 ^ k)) ^ 2 := by
      rw [show (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 by rw [pow_succ], pow_mul]
    rw [hrec k, hpow]
    linarith

/-- Under the same recursion `s n := B n - 1/2` also satisfies `s (n+1) >= s n ^ 2`, which is all
the upper bound below needs. -/
theorem sylvester_half_rec (B : ℕ → ℝ)
    (hB : ∀ n, B (n + 1) = B n ^ 2 - B n + 1) (n : ℕ) :
    B (n + 1) - 1 / 2 = (B n - 1 / 2) ^ 2 + 1 / 4 := by
  rw [hB n]; ring

/-- `B n >= 1` throughout (for `B 0 >= 2`), hence `B (n+1) <= B n ^ 2`. -/
theorem sylvester_ge_one (B : ℕ → ℝ) (hB0 : 2 ≤ B 0)
    (hB : ∀ n, B (n + 1) = B n ^ 2 - B n + 1) : ∀ n, 1 ≤ B n := by
  intro n
  induction n with
  | zero => linarith
  | succ k ih =>
    rw [hB k]
    nlinarith

/-- ... so `B (n+1)` is dominated by the `2 ^ n`-fold square of `B 1`. -/
theorem sylvester_upper (B : ℕ → ℝ) (hB0 : 2 ≤ B 0)
    (hB : ∀ n, B (n + 1) = B n ^ 2 - B n + 1) :
    ∀ n, B (n + 1) ≤ B 1 ^ (2 ^ n) := by
  have hge := sylvester_ge_one B hB0 hB
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : B (k + 1 + 1) ≤ (B (k + 1)) ^ 2 := by
      rw [hB (k + 1)]; nlinarith [hge (k + 1)]
    have hx0 : (0 : ℝ) ≤ B (k + 1) := by linarith [hge (k + 1)]
    have hy0 : (0 : ℝ) ≤ B 1 ^ (2 ^ k) := pow_nonneg (by linarith [hge 1]) _
    have hsq : (B (k + 1)) ^ 2 ≤ (B 1 ^ (2 ^ k)) ^ 2 := by
      have hmm := mul_self_le_mul_self hx0 ih
      calc (B (k + 1)) ^ 2 = B (k + 1) * B (k + 1) := by ring
        _ ≤ B 1 ^ (2 ^ k) * B 1 ^ (2 ^ k) := hmm
        _ = (B 1 ^ (2 ^ k)) ^ 2 := by ring
    have hpow : (B 1 ^ (2 ^ k)) ^ 2 = B 1 ^ (2 ^ (k + 1)) := by
      rw [show (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 by rw [pow_succ], pow_mul]
    calc B (k + 1 + 1) ≤ (B (k + 1)) ^ 2 := hstep
      _ ≤ (B 1 ^ (2 ^ k)) ^ 2 := hsq
      _ = B 1 ^ (2 ^ (k + 1)) := hpow

/-- **The rigidity lemma (real form).**  If `A (n+1) = A n ^ 2` and
`B (n+1) = B n ^ 2 - B n + 1` start at the integers `a = A 0 >= 2`, `b = B 0 >= 2`, then
`B n / A n` does not tend to `1`: it tends to `0` when `a >= b`, and to `+infinity` when
`a <= b - 1`.  (In the Erdős 263 application `a = A 0 = 2 ^ 2 ^ M`.) -/
theorem sylvester_not_tendsto_one (A B : ℕ → ℝ) (a b : ℕ) (hA0 : A 0 = a) (hB0 : B 0 = b)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hA : ∀ n, A (n + 1) = A n ^ 2) (hB : ∀ n, B (n + 1) = B n ^ 2 - B n + 1) :
    ¬ Tendsto (fun n => B n / A n) atTop (𝓝 1) := by
  have hA0' : 2 ≤ A 0 := by rw [hA0]; exact_mod_cast ha
  have hB0' : 2 ≤ B 0 := by rw [hB0]; exact_mod_cast hb
  -- `A n = A 0 ^ (2 ^ n)`, so `log (A n) = 2 ^ n * log (A 0)`
  have hApow : ∀ n, A n = A 0 ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [hA k, ih, show (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 by rw [pow_succ], pow_mul]
  have hAge2 : ∀ n, 2 ≤ A n := by
    intro n
    induction n with
    | zero => exact hA0'
    | succ k ih => rw [hA k]; nlinarith
  have hApos : ∀ n, (0 : ℝ) < A n := fun n => by have := hAge2 n; linarith
  have hBpos : ∀ n, (0 : ℝ) < B n := fun n => by have := sylvester_ge_one B hB0' hB n; linarith
  have hAlog : ∀ n, Real.log (A n) = (2 : ℝ) ^ n * Real.log (A 0) := by
    intro n
    rw [hApow n, Real.log_pow]
    push_cast
    ring
  intro hlim
  have hrlim : Tendsto (fun n => Real.log (B n / A n)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hlim
    simpa only [Function.comp_def, Real.log_one] using h
  have hdiv : ∀ n, Real.log (B n / A n) = Real.log (B n) - Real.log (A n) := fun n =>
    Real.log_div (hBpos n).ne' (hApos n).ne'
  by_cases hcase : A 0 ≤ B 0 - 1
  · -- Case 1: `a <= b - 1`.  Then `log (B n) / 2^n >= log (B 0 - 1/2)`, so the log-ratio is
    -- uniformly positive: `B n / A n -> +infinity`.
    have hlow := sylvester_lower B hB0' hB
    have hbase : (0 : ℝ) < B 0 - 1 / 2 := by linarith
    have hA0pos : (0 : ℝ) < A 0 := by linarith
    have hlt : A 0 < B 0 - 1 / 2 := by linarith
    have hloglt : Real.log (A 0) < Real.log (B 0 - 1 / 2) := Real.log_lt_log hA0pos hlt
    set d : ℝ := Real.log (B 0 - 1 / 2) - Real.log (A 0) with hd
    have hdpos : 0 < d := by rw [hd]; linarith
    have hbound : ∀ n, (2 : ℝ) ^ n * d ≤ Real.log (B n / A n) := by
      intro n
      have hpn : (1 : ℕ) ≤ 2 ^ n := by
        have h0 : (0 : ℕ) < 2 ^ n := pow_pos (by norm_num) n
        omega
      have hmono : B 0 - 1 / 2 ≤ (B 0 - 1 / 2) ^ (2 ^ n) := by
        have h1 : (1 : ℝ) ≤ B 0 - 1 / 2 := by linarith
        calc B 0 - 1 / 2 = (B 0 - 1 / 2) ^ 1 := by simp
          _ ≤ (B 0 - 1 / 2) ^ (2 ^ n) := pow_le_pow_right₀ h1 hpn
      have hle : (B 0 - 1 / 2) ^ (2 ^ n) ≤ B n := (hlow n).trans (by linarith)
      have hlog := Real.log_le_log (pow_pos hbase _) hle
      rw [Real.log_pow] at hlog
      push_cast at hlog
      have h2 := hAlog n
      have hstep : (2 : ℝ) ^ n * d ≤ Real.log (B n) - Real.log (A n) := by
        rw [hd]
        nlinarith [hlog, h2]
      simpa only [hdiv n] using hstep
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hrlim).2 d hdpos)
    have hgap := hN N le_rfl
    have hbd := hbound N
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0] at hbd hgap
      simp only [pow_zero, one_mul] at hbd
      linarith
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_two_pow m
      have h2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by rw [pow_succ]
      nlinarith [hgap, hbd, hdpos, h2m, h2]
  · -- Case 2: `a >= b`.  Then `log (B n) / 2^n <= log (B 1) / 2 < log (B 0) <= log (A 0)`,
    -- so the log-ratio is uniformly negative: `B n / A n -> 0`.
    have hBA : B 0 ≤ A 0 := by
      rw [hA0, hB0] at hcase ⊢
      have h1 : (b : ℝ) < (a : ℝ) + 1 := by
        have := not_le.1 hcase
        linarith
      have h2 : b < a + 1 := by exact_mod_cast h1
      exact_mod_cast Nat.lt_succ_iff.mp h2
    have hup := sylvester_upper B hB0' hB
    have hB1 : B 1 = B 0 ^ 2 - B 0 + 1 := hB 0
    have hB0pos : (0 : ℝ) < B 0 := by linarith
    have hB1pos : (0 : ℝ) < B 1 := by rw [hB1]; nlinarith
    have hB1lt : B 1 < B 0 ^ 2 := by rw [hB1]; nlinarith
    have hlogB1 : Real.log (B 1) < 2 * Real.log (B 0) := by
      have h5 := Real.log_lt_log hB1pos hB1lt
      rw [Real.log_pow] at h5
      push_cast at h5
      linarith
    have hlogBA : Real.log (B 0) ≤ Real.log (A 0) := Real.log_le_log hB0pos hBA
    set d : ℝ := Real.log (A 0) - Real.log (B 1) / 2 with hd
    have hdpos : 0 < d := by rw [hd]; linarith
    have hbound : ∀ n, Real.log (B (n + 1) / A (n + 1)) ≤ -d := by
      intro n
      have h1 : Real.log (B (n + 1)) ≤ (2 : ℝ) ^ (n + 1) * (Real.log (B 1) / 2) := by
        have h2 := Real.log_le_log (hBpos (n + 1)) (hup n)
        rw [Real.log_pow] at h2
        push_cast at h2
        calc Real.log (B (n + 1)) ≤ (2 : ℝ) ^ n * Real.log (B 1) := h2
          _ = (2 : ℝ) ^ (n + 1) * (Real.log (B 1) / 2) := by rw [pow_succ]; ring
      have h2 : Real.log (B (n + 1)) - Real.log (A (n + 1))
          ≤ (2 : ℝ) ^ (n + 1) * (Real.log (B 1) / 2) - (2 : ℝ) ^ (n + 1) * Real.log (A 0) := by
        have h3 := hAlog (n + 1)
        nlinarith [h1, h3]
      rw [hdiv (n + 1), hd]
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_two_pow (n + 1)
      nlinarith [h2, hdpos, h2n]
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hrlim).1 (-d) (by linarith))
    have hN' := hN (N + 1) (Nat.le_succ N)
    have hbd := hbound N
    linarith

/-- **The rigidity lemma, integer form** (the shape the Erdős 263 file needs): if `A` is a
squaring recursion and `B` the Sylvester recursion, both started at integers `>= 2`, then
`B n / A n` does not tend to `1`.  Stated with subtraction-free hypothesis `B (n+1) + B n =
B n * B n + 1`, which is exactly the rigidity identity `b_{M+1} = b_M (b_M - 1) + 1`. -/
theorem sylvester_not_tendsto_one_nat (A B : ℕ → ℕ) (ha : 2 ≤ A 0) (hb : 2 ≤ B 0)
    (hA : ∀ n, A (n + 1) = A n * A n) (hB : ∀ n, B (n + 1) + B n = B n * B n + 1) :
    ¬ Tendsto (fun n => (B n : ℝ) / (A n : ℝ)) atTop (𝓝 1) := by
  have hB' : ∀ n, ((B (n + 1) : ℕ) : ℝ) = (B n : ℝ) ^ 2 - (B n : ℝ) + 1 := by
    intro n
    have h1 : ((B (n + 1) : ℕ) : ℝ) + (B n : ℝ) = (B n : ℝ) * (B n : ℝ) + 1 := by
      have := congrArg ((↑) : ℕ → ℝ) (hB n)
      push_cast at this
      linarith
    linarith
  have hA' : ∀ n, ((A (n + 1) : ℕ) : ℝ) = ((A n : ℕ) : ℝ) ^ 2 := by
    intro n
    have := congrArg ((↑) : ℕ → ℝ) (hA n)
    push_cast at this
    linarith
  have hg : ¬ Tendsto (fun n => ((B n : ℝ) / (A n : ℝ))) atTop (𝓝 1) :=
    sylvester_not_tendsto_one (fun n => (A n : ℝ)) (fun n => (B n : ℝ)) (A 0) (B 0)
      rfl rfl ha hb hA' hB'
  simpa only [Nat.cast_inj] using hg

end Erdos263Lam


namespace OMA263G

open Filter Finset
open scoped Topology

lemma summable_one_div_a_inline : Summable (fun n : ℕ => (1 : ℝ) / (((2 : ℕ) ^ 2 ^ n : ℝ))) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ (2 ^ n)) :=
    summable_one_div_pow_of_le (by norm_num : (1 : ℝ) < 2)
      (fun i => le_of_lt (Nat.lt_pow_self (by norm_num)))
  simpa using h

lemma summable_one_div_b_inline (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto (fun n : ℕ => (((2 : ℕ) ^ 2 ^ n : ℝ)) / (b n : ℝ)) atTop (𝓝 1)) :
    Summable (fun n : ℕ => (1 : ℝ) / (b n : ℝ)) := by
  have hbound : ∀ᶠ n in atTop, (((2 : ℕ) ^ 2 ^ n : ℝ)) ≤ 2 * (b n : ℝ) := by
    have h := hlim.eventually (show ∀ᶠ x : ℝ in 𝓝 (1:ℝ), x ≤ 2 from
      eventually_le_nhds (by norm_num))
    filter_upwards [h] with n hn
    have hbpos : (0 : ℝ) < (b n : ℝ) := by have := hb n; positivity
    rw [div_le_iff₀ hbpos] at hn
    linarith
  have hev : ∀ᶠ n in atTop, (1 : ℝ) / (b n : ℝ) ≤ 2 * ((1 : ℝ) / (((2 : ℕ) ^ 2 ^ n : ℝ))) := by
    filter_upwards [hbound] with n hn
    have hbpos : (0 : ℝ) < (b n : ℝ) := by have := hb n; positivity
    have hapos : (0 : ℝ) < (((2 : ℕ) ^ 2 ^ n : ℝ)) := by positivity
    have h2 : (1 : ℝ) / (b n : ℝ) ≤ 2 / (((2 : ℕ) ^ 2 ^ n : ℝ)) := by
      rw [div_le_div_iff₀ hbpos hapos]
      linarith
    rw [mul_one_div]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have htail : Summable (fun k : ℕ => (1 : ℝ) / (b (k + N) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => hN (k + N) (by omega)) ?_
    simpa [Nat.add_comm] using (summable_nat_add_iff (f := fun n => 2 * ((1 : ℝ) / (((2 : ℕ) ^ 2 ^ n : ℝ)))) N).2
      (summable_one_div_a_inline.mul_left 2)
  exact (summable_nat_add_iff (f := fun n => (1 : ℝ) / (b n : ℝ)) N).1 htail


/- Glue for the bounded-product branch using ONLY local `set` abbreviations (no top-level defs,
so the file is lint-clean for the reductions/ path). -/

lemma B_pos (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (M : ℕ) :
    0 < (∏ n ∈ Finset.range M, (b n : ℝ)) :=
  Finset.prod_pos (fun i _ => by have := hb i; positivity)

lemma T_pos (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hsumm : Summable (fun n : ℕ => (1 : ℝ) / (b n : ℝ))) (M : ℕ) :
    0 < (∑' k : ℕ, (1 : ℝ) / (b (M + k) : ℝ)) := by
  have hsh : Summable (fun k : ℕ => (1 : ℝ) / (b (M + k) : ℝ)) := by
    have h := (summable_nat_add_iff (f := fun n => (1 : ℝ) / (b n : ℝ)) M).2 hsumm
    simpa [add_comm] using h
  have hle := hsh.le_tsum 0 (fun k _ => by have := hb (M + k); positivity)
  have hone : (0 : ℝ) < (1 : ℝ) / (b (M + 0) : ℝ) := by have := hb M; positivity
  simpa using lt_of_lt_of_le hone hle

/-- The bounded-product branch, `X` written out. -/
theorem irrational_of_bounded_local
    (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto (fun n : ℕ => ((2 : ℕ) ^ 2 ^ n : ℝ) / (b n : ℝ)) atTop (𝓝 1))
    (hbddR : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, (∏ n ∈ Finset.range M, (b n : ℝ)) ≤
      C * (∏ n ∈ Finset.range M, ((2 : ℕ) ^ 2 ^ n : ℝ))) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (b n : ℝ)) := summable_one_div_b_inline b hb hlim
  have hlimB : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1) := by
    refine hlim.congr' ?_
    filter_upwards with n
    push_cast
    ring
  have hbddRB : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, (∏ t ∈ Finset.range M, (b t : ℝ)) ≤
      C * (∏ n ∈ Finset.range M, ((2 ^ 2 ^ n : ℕ) : ℝ)) := by
    obtain ⟨C, hC0, hC⟩ := hbddR
    refine ⟨C, hC0, fun M => ?_⟩
    have h := hC M
    have hEq : (∏ n ∈ Finset.range M, ((2 : ℕ) ^ 2 ^ n : ℝ))
        = (∏ n ∈ Finset.range M, ((2 ^ 2 ^ n : ℕ) : ℝ)) := by
      apply Finset.prod_congr rfl
      intro i _
      push_cast
      ring
    rwa [hEq] at h
  have hdiff : Tendsto (fun M : ℕ => |(∏ n ∈ Finset.range (M + 1), (b n : ℝ)) *
        (∑' k : ℕ, (1 : ℝ) / (b (M + 1 + k) : ℝ)) -
      (∏ n ∈ Finset.range M, (b n : ℝ)) *
        (∑' k : ℕ, (1 : ℝ) / (b (M + k) : ℝ))|) atTop (𝓝 0) :=
    OMA263B.X_diff_tendsto_zero b hb hlimB hsumm hbddRB
  intro hrat
  obtain ⟨r, hr⟩ := hrat
  have hS : (∑' n, (1 : ℝ) / (b n : ℝ)) = (r.num : ℝ) / (r.den : ℝ) := by
    rw [← hr, Rat.cast_def]
  have hint : ∀ M, ∃ z : ℤ, (r.den : ℝ) * ((∏ n ∈ Finset.range M, (b n : ℝ)) *
      (∑' k : ℕ, (1 : ℝ) / (b (M + k) : ℝ))) = (z : ℝ) := by
    intro M
    exact OMA263.q_BM_TM_int b hb hsumm r.num r.den r.den_pos hS M
  obtain ⟨rho, M0, hconst⟩ :=
    OMA263D.eventually_const_of_int_mem
      (fun M => (∏ n ∈ Finset.range M, (b n : ℝ)) * (∑' k : ℕ, (1 : ℝ) / (b (M + k) : ℝ)))
      r.den r.den_pos hint hdiff
  have hrho : rho ≠ 0 := by
    have hpos : 0 < (∏ n ∈ Finset.range M0, (b n : ℝ)) * (∑' k : ℕ, (1 : ℝ) / (b (M0 + k) : ℝ)) :=
      mul_pos (B_pos b hb M0) (T_pos b hb hsumm M0)
    rw [hconst M0 le_rfl] at hpos
    positivity
  have hrec : ∀ M, M0 ≤ M → b (M + 1) = b M * (b M - 1) + 1 :=
    OMA263.sylvester_forced b hb hsumm M0 rho hrho hconst
  have hbM0 : 2 ≤ b M0 := by
    rcases Nat.lt_or_ge (b M0) 2 with hlt | hge
    · have hb1 : b M0 = 1 := by have := hb M0; omega
      have hconst1 : ∀ k, b (M0 + k) = 1 := by
        intro k
        induction k with
        | zero => simpa using hb1
        | succ k ih =>
            have h := hrec (M0 + k) (by omega)
            rw [ih] at h
            simpa [Nat.add_assoc] using h
      have hev2 : ∀ᶠ M : ℕ in atTop, ((2 : ℕ) ^ 2 ^ M : ℝ) / (b M : ℝ) < 2 :=
        hlim.eventually (isOpen_Iio.mem_nhds (show (1 : ℝ) < 2 by norm_num))
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hev2.and (eventually_ge_atTop M0))
      have hM2 : ((2 : ℕ) ^ 2 ^ M : ℝ) / (b M : ℝ) < 2 := (hM M le_rfl).1
      have hM0M : M0 ≤ M := (hM M le_rfl).2
      have hbM : b M = 1 := by
        obtain ⟨k, hk⟩ : ∃ k, M = M0 + k := ⟨M - M0, by omega⟩
        rw [hk]
        exact hconst1 k
      rw [hbM, Nat.cast_one, div_one] at hM2
      have h2 : (2 : ℝ) ≤ ((2 : ℕ) ^ 2 ^ M : ℝ) := by
        have h1 : (2 : ℕ) ^ 1 ≤ (2 : ℕ) ^ 2 ^ M :=
          Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
        have : (2 : ℝ) ≤ ((2 : ℕ) ^ 2 ^ M : ℝ) := by exact_mod_cast h1
        simpa using this
      linarith
    · exact hge
  -- Sylvester exclusion applied to the shift
  have hAge2 : ∀ j, 2 ≤ b (M0 + j) := by
    intro j
    induction j with
    | zero => simpa using hbM0
    | succ j ih =>
        have h := hrec (M0 + j) (by omega)
        have hge : b (M0 + j) * (b (M0 + j) - 1) + 1 ≥ b (M0 + j) := by
          obtain ⟨y, hy⟩ : ∃ y, b (M0 + j) = y + 1 := ⟨b (M0 + j) - 1, by omega⟩
          have hy1 : y + 1 - 1 = y := by omega
          rw [hy, hy1]; nlinarith
        have h' : b (M0 + (j + 1)) = b (M0 + j) * (b (M0 + j) - 1) + 1 := by
          have : M0 + (j + 1) = M0 + j + 1 := by omega
          rw [this]; exact h
        rw [h']; omega
  have hA : ∀ n, (2 : ℝ) ^ (2 ^ (M0 + (n + 1))) = ((2 : ℝ) ^ (2 ^ (M0 + n))) ^ 2 := by
    intro n
    have e : M0 + (n + 1) = (M0 + n) + 1 := by omega
    rw [e, pow_succ, pow_mul]
  have hA0 : (2 : ℝ) ^ (2 ^ (M0 + 0)) = (((2 : ℕ) ^ 2 ^ M0 : ℕ) : ℝ) := by
    simp only [Nat.add_zero]
    push_cast
    rfl
  have hB : ∀ n, (fun j => (b (M0 + j) : ℝ)) (n + 1)
      = (fun j => (b (M0 + j) : ℝ)) n ^ 2 - (fun j => (b (M0 + j) : ℝ)) n + 1 := by
    intro n
    have h : M0 + (n + 1) = M0 + n + 1 := by omega
    have hr := hrec (M0 + n) (by omega)
    have h1 : 1 ≤ b (M0 + n) := hb _
    simp only [h]
    rw [hr]
    push_cast [Nat.cast_sub h1]
    ring
  have hshift : Tendsto (fun j : ℕ => (b (M0 + j) : ℝ) / (2 : ℝ) ^ (2 ^ (M0 + j)))
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (((2 : ℕ) ^ 2 ^ n : ℝ) / (b n : ℝ))⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      hlim.inv₀ one_ne_zero
    have ht : Tendsto (fun j : ℕ => M0 + j) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat M0
    have hcomp : Tendsto (fun j : ℕ => ((((2 : ℕ) ^ 2 ^ (M0 + j) : ℝ) / (b (M0 + j) : ℝ))⁻¹))
        atTop (𝓝 1) := by
      have := hinv.comp ht
      simpa only [Function.comp_def, inv_one] using this
    have hfun : (fun j : ℕ => (b (M0 + j) : ℝ) / (2 : ℝ) ^ (2 ^ (M0 + j)))
        = fun j : ℕ => ((((2 : ℕ) ^ 2 ^ (M0 + j) : ℝ) / (b (M0 + j) : ℝ))⁻¹) := by
      funext j
      rw [inv_div]
      push_cast
      ring
    rw [hfun]
    exact hcomp
  have ha2 : 2 ≤ (2 : ℕ) ^ 2 ^ M0 := by
    have h1 : (2 : ℕ) ^ 1 ≤ (2 : ℕ) ^ 2 ^ M0 :=
      Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    simpa using h1
  exact Erdos263Lam.sylvester_not_tendsto_one
    (fun j => (2 : ℝ) ^ (2 ^ (M0 + j))) (fun j => (b (M0 + j) : ℝ))
    ((2 : ℕ) ^ 2 ^ M0) (b M0) hA0 (by simp) ha2 hbM0 hA hB hshift

end OMA263G



/-- **The bounded-product branch (H2) is proved**: this is the substantive case of the split. -/
theorem bounded_branch : H2 := by
  intro b hbpos hbdd hlim
  obtain ⟨C, hC1, hCM⟩ := hbdd
  have hbddR : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, (∏ n ∈ Finset.range M, (b n : ℝ)) ≤
      C * (∏ n ∈ Finset.range M, ((2 : ℕ) ^ 2 ^ n : ℝ)) := by
    refine ⟨(C : ℝ), by positivity, fun M => ?_⟩
    have h := hCM M
    have : ((∏ n ∈ Finset.range M, b n : ℕ) : ℝ) ≤ ((C * ∏ n ∈ Finset.range M, 2 ^ 2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast h
    simpa [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using this
  have hlim' : Tendsto (fun n : ℕ => (((2 : ℕ) ^ 2 ^ n : ℝ)) / (b n : ℝ)) atTop (𝓝 1) := by
    refine hlim.congr' ?_
    filter_upwards with n
    push_cast
    ring
  exact OMA263G.irrational_of_bounded_local b hbpos hlim' hbddR

theorem main_R2 : H1 → H2 → type_of% @Erdos263.erdos_263.parts.i := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n
    positivity
  · intro m n hmn
    exact pow_lt_pow_right₀ (by norm_num) (pow_lt_pow_right₀ (by norm_num) hmn)
  · intro b hb
    obtain ⟨hbpos, hlim⟩ := hb
    by_cases hbdd : ∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ,
        (∏ n ∈ Finset.range M, b n) ≤ C * (∏ n ∈ Finset.range M, 2 ^ 2 ^ n)
    · refine h2 b hbpos hbdd ?_
      simpa using hlim
    · refine h1 b hbpos hbdd ?_
      simpa using hlim

end OMA.R_Erdos263_erdos_263_parts_i_R2


/- ==================== lcm branch: the R3 proof, verbatim ==================== -/

open Filter Finset
open scoped Topology

/-! # Reduction Erdos263.erdos_263.parts.i.R3: the lcm branch

Erdős 263 (i): is `a n = 2 ^ 2 ^ n` an irrationality sequence? This file splits the problem at
`L n := lcm (b 0) … (b (n-1))` (see the full discussion at the END of this file):

* `H2` (**proved in this file** as `lcm_branch`): if `liminf L n / a n = 0` — for every `c > 0`
  there are arbitrarily large `n` with `L n ≤ c · a n` — then `∑ 1/b n` is irrational.
* `H1` (open): the same conclusion when `liminf L n / a n > 0`.
* `main : H1 → H2 → type_of% @Erdos263.erdos_263.parts.i`.

The statement of `main`, `H1` and `H2`, the whole proof of `H2` and the full credit /
provenance discussion (this is a formalisation of Erdős–Straus 1963 with its Sylvester exception
removed, not new mathematics) follow below.
-/

namespace OMA.R_Erdos263_erdos_263_parts_i_R3

open Filter Finset
open scoped Topology

/-- **H2** -- the lcm branch, LIMINF form: `liminf L n / a n = 0`, i.e. for every `c > 0` there
are arbitrarily large `n` with `lcm (b 0) … (b (n-1)) ≤ c · a n`. PROVED here (`lcm_branch`). -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    (∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) →
    Tendsto (fun n : ℕ => (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1) →
      Irrational (∑' n : ℕ, (1:ℝ) / (b n : ℝ))

/-- **H1** -- the residual branch: `liminf L n / a n > 0`. (open) -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    ¬ (∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) →
    Tendsto (fun n : ℕ => (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1) →
      Irrational (∑' n : ℕ, (1:ℝ) / (b n : ℝ))

theorem main_R3 : H1 → H2 → type_of% @Erdos263.erdos_263.parts.i := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n; positivity
  · intro n m hnm
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hnm)
  · rintro b ⟨hb, hratio⟩
    by_cases hL : ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)
    · exact h2 b hb hL hratio
    · exact h1 b hb hL hratio

end OMA.R_Erdos263_erdos_263_parts_i_R3

namespace Erdos263P1Lcm

/- ### Elementary facts about `2 ^ (2 ^ n)` -/

lemma a_pos (n : ℕ) : 0 < 2 ^ (2 ^ n) := by
  positivity

lemma a_succ (n : ℕ) : 2 ^ (2 ^ (n + 1)) = 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := by
  have h : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
  rw [h, pow_mul, pow_two]

lemma pow_two_le_a (n : ℕ) : 2 ^ n ≤ 2 ^ (2 ^ n) :=
  pow_le_pow_right₀ (by norm_num) (le_of_lt Nat.lt_two_pow_self)

/- ### (A1) Every `b k` with `k < n` divides the `n`-th lcm -/

/-- **(A1) `b_dvd_L`**: `∀ k < n, b k ∣ lcm (b 0) … (b (n-1))`. -/
theorem b_dvd_L {b : ℕ → ℕ} {k n : ℕ} (hkn : k < n) :
    b k ∣ (Finset.range n).lcm b :=
  Finset.dvd_lcm (Finset.mem_range.mpr hkn)

/- ### (A4) Splitting the tail -/

lemma summable_shift {b : ℕ → ℕ} (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (n : ℕ) :
    Summable fun k : ℕ => (1 : ℝ) / (b (n + k) : ℝ) :=
  hs.comp_injective (add_right_injective n)

/-- **(A4) `tail_eq`**: `T n = 1/b n + T (n+1)`, i.e.
`∑' k, 1/b (n+k) = 1/b n + ∑' k, 1/b (n+1+k)`. -/
theorem tail_eq {b : ℕ → ℕ} (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (n : ℕ) :
    (∑' k : ℕ, (1 : ℝ) / (b (n + k) : ℝ))
      = (1 : ℝ) / (b n : ℝ) + ∑' k : ℕ, (1 : ℝ) / (b ((n + 1) + k) : ℝ) := by
  have h := summable_shift hs n
  have hstep := h.tsum_eq_zero_add
  rw [hstep]
  simp only [Nat.add_zero]
  congr 1
  exact tsum_congr (fun k => by
    show (1 : ℝ) / (b (n + (k + 1)) : ℝ) = (1 : ℝ) / (b ((n + 1) + k) : ℝ)
    rw [show n + (k + 1) = (n + 1) + k by omega])

/- ### (A2) Summability of `1 / b n` -/

/-- Termwise comparison of `1 / a n = 1 / 2^(2^n)` with the geometric `(1/2)^n`. -/
lemma one_div_a_le_geom (n : ℕ) : (1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
  have hcast : (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hle : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) :=
    pow_le_pow_right₀ (by norm_num) (le_of_lt Nat.lt_two_pow_self)
  calc (1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) = (1 : ℝ) / (2 : ℝ) ^ (2 ^ n) := by rw [hcast]
    _ = (1 / 2 : ℝ) ^ (2 ^ n) := by rw [one_div_pow]
    _ ≤ (1 / 2 : ℝ) ^ n := by
        rw [show (1 / 2 : ℝ) ^ (2 ^ n) = (1 : ℝ) / (2 : ℝ) ^ (2 ^ n) by rw [one_div_pow],
          show (1 / 2 : ℝ) ^ n = (1 : ℝ) / (2 : ℝ) ^ n by rw [one_div_pow]]
        exact one_div_le_one_div_of_le h2n hle

/-- `∑ 1/a n` converges. -/
theorem summable_one_div_a : Summable fun n : ℕ => (1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) :=
  Summable.of_nonneg_of_le (fun n => by positivity) (fun n => one_div_a_le_geom n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- **(A2) `summable_inv_b`**: `a n / b n → 1` implies `∑ 1/b n` converges
(stated in the real form `b n / a n → 1`). -/
theorem summable_inv_b {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (h : Tendsto (fun n => (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) atTop (𝓝 1)) :
    Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ) := by
  have hapos : ∀ n, (0 : ℝ) < (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := fun n => by
    exact_mod_cast a_pos n
  have hev : ∀ᶠ n in atTop, (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) ≤ 2 * (b n : ℝ) := by
    have hhalf : ∀ᶠ n in atTop,
        (1 : ℝ) / 2 < (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) :=
      h.eventually (eventually_gt_nhds (show (1 : ℝ) / 2 < 1 by norm_num))
    filter_upwards [hhalf] with n hn
    have hlt : (1 : ℝ) / 2 * (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) < (b n : ℝ) :=
      (lt_div_iff₀ (hapos n)).mp hn
    linarith
  have hbound : ∀ᶠ n in atTop,
      ‖(1 : ℝ) / (b n : ℝ)‖ ≤ 2 * ((1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) := by
    filter_upwards [hev] with n hn
    have hbpos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb n
    have hle : (1 : ℝ) / (b n : ℝ) ≤ 2 * ((1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) := by
      have h2 : (1 : ℝ) / (b n : ℝ) ≤ 2 / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hbpos (hapos n)]
        linarith
      calc (1 : ℝ) / (b n : ℝ) ≤ 2 / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := h2
        _ = 2 * ((1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) := by ring
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine Summable.of_norm_bounded_eventually (summable_one_div_a.mul_left 2) ?_
  rw [Nat.cofinite_eq_atTop]
  exact hbound

/- ### (A3) The tail bound `T n ≤ 2 / b n` -/

/-- One step of the geometric decay of the reciprocal sequence, under doubling of `b`. -/
lemma one_div_le_half {b : ℕ → ℕ} (hb : ∀ n, 0 < b n) {n : ℕ}
    (hd : 2 * b n ≤ b (n + 1)) :
    (1 : ℝ) / (b (n + 1) : ℝ) ≤ (1 / 2) * ((1 : ℝ) / (b n : ℝ)) := by
  have hbpos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb n
  have h1 : (2 : ℝ) * (b n : ℝ) ≤ (b (n + 1) : ℝ) := by exact_mod_cast hd
  have h2 : (0 : ℝ) < (2 : ℝ) * (b n : ℝ) := by positivity
  calc (1 : ℝ) / (b (n + 1) : ℝ) ≤ 1 / ((2 : ℝ) * (b n : ℝ)) :=
        one_div_le_one_div_of_le h2 h1
    _ = (1 / 2) * ((1 : ℝ) / (b n : ℝ)) := by field_simp

/-- **(A3a) `tail_bound_of_growth`**: if `b` at least doubles from some `N` on, the tail
from `n ≥ N` is at most `2 / b n`. -/
theorem tail_bound_of_growth {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (N : ℕ)
    (hdbl : ∀ m, N ≤ m → 2 * b m ≤ b (m + 1)) {n : ℕ} (hn : N ≤ n) :
    (∑' k : ℕ, (1 : ℝ) / (b (n + k) : ℝ)) ≤ 2 / (b n : ℝ) := by
  have hpow : ∀ k : ℕ,
      (1 : ℝ) / (b (n + k) : ℝ) ≤ ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle_n : N ≤ n + k := le_trans hn (Nat.le_add_right n k)
      have hstep : (1 : ℝ) / (b (n + (k + 1)) : ℝ)
          ≤ (1 / 2) * ((1 : ℝ) / (b (n + k) : ℝ)) :=
        one_div_le_half hb (hdbl (n + k) hle_n)
      have hmono : (1 / 2) * ((1 : ℝ) / (b (n + k) : ℝ))
          ≤ (1 / 2) * (((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      calc (1 : ℝ) / (b (n + (k + 1)) : ℝ)
          ≤ (1 / 2) * ((1 : ℝ) / (b (n + k) : ℝ)) := hstep
        _ ≤ (1 / 2) * (((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k) := hmono
        _ = ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hsum_l : Summable fun k : ℕ => (1 : ℝ) / (b (n + k) : ℝ) := summable_shift hs n
  have hsum_r : Summable fun k : ℕ => ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle := Summable.tsum_le_tsum hpow hsum_l hsum_r
  have hgeom : (∑' k : ℕ, ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k)
      = 2 * ((1 : ℝ) / (b n : ℝ)) := by
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
      mul_comm]
    norm_num
  rw [hgeom] at hle
  rw [div_eq_mul_one_div]
  exact hle

/-- **(A3b) `eventually_double`**: `b n / a n → 1` makes `b` at least double eventually. -/
theorem eventually_double {b : ℕ → ℕ} (_hb : ∀ n, 0 < b n)
    (h : Tendsto (fun n => (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, 2 * b n ≤ b (n + 1) := by
  have hP : ∀ᶠ n in atTop, (1 : ℝ) / 2 * (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) < (b n : ℝ) := by
    have hhalf : ∀ᶠ n in atTop,
        (1 : ℝ) / 2 < (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) :=
      h.eventually (eventually_gt_nhds (show (1 : ℝ) / 2 < 1 by norm_num))
    filter_upwards [hhalf] with n hn
    have hapos : (0 : ℝ) < (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by exact_mod_cast a_pos n
    exact (lt_div_iff₀ hapos).mp hn
  have hQ : ∀ᶠ n in atTop, (b n : ℝ) < 2 * (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by
    have hlt : ∀ᶠ n in atTop,
        (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) < 2 :=
      h.eventually (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))
    filter_upwards [hlt] with n hn
    have hapos : (0 : ℝ) < (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by exact_mod_cast a_pos n
    exact (div_lt_iff₀ hapos).mp hn
  have hA : ∀ᶠ n in atTop, (8 : ℝ) ≤ (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by
    refine eventually_atTop.2 ⟨3, fun n hn => ?_⟩
    have h1 : (2 : ℕ) ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h2 : 2 ^ n ≤ 2 ^ (2 ^ n) := pow_two_le_a n
    have h3 : (8 : ℕ) ≤ 2 ^ (2 ^ n) := by
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [h8]
      exact le_trans h1 h2
    exact_mod_cast h3
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hP
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hQ
  obtain ⟨N3, hN3⟩ := eventually_atTop.1 hA
  refine eventually_atTop.2 ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left N1 N2) (le_max_left _ N3)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right N1 N2) (le_max_left _ N3)) hn
  have hn3 : N3 ≤ n := le_trans (le_max_right _ N3) hn
  have hcast : (((2 : ℕ) ^ (2 ^ (n + 1)) : ℕ) : ℝ)
      = (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) * (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by
    rw [a_succ]
    push_cast
    ring
  have h1 : (1 : ℝ) / 2 * (((2 : ℕ) ^ (2 ^ (n + 1)) : ℕ) : ℝ) < (b (n + 1) : ℝ) :=
    hN1 (n + 1) (by omega)
  rw [hcast] at h1
  have h2 : (b n : ℝ) < 2 * (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := hN2 n hn2
  have h3 : (8 : ℝ) ≤ (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := hN3 n hn3
  have hapos : (0 : ℝ) < (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by exact_mod_cast a_pos n
  have h4 : (2 : ℝ) * (b n : ℝ) < (b (n + 1) : ℝ) := by nlinarith
  have h5 : ((2 * b n : ℕ) : ℝ) < ((b (n + 1) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact (Nat.cast_lt.mp h5).le

/-- **(A3) `tail_bound`**: `T n ≤ 2 / b n` for all sufficiently large `n`. -/
theorem tail_bound {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ))
    (h : Tendsto (fun n => (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, (∑' k : ℕ, (1 : ℝ) / (b (n + k) : ℝ)) ≤ 2 / (b n : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_double hb h)
  exact eventually_atTop.2 ⟨N, fun n hn => tail_bound_of_growth hb hs N hN hn⟩

/- ### (A5) Transport of `L n / a n → 0` to `L n / b n → 0` -/

/-- **(A5) `lcm_ratio_zero`**: `L n / a n → 0` and `b n / a n → 1` give `L n / b n → 0`,
where `L n = lcm (b 0) … (b (n-1)) = (Finset.range n).lcm b`. -/
theorem lcm_ratio_zero {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hLa : Tendsto (fun n => (((Finset.range n).lcm b : ℕ) : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ))
      atTop (𝓝 0))
    (h : Tendsto (fun n => (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => (((Finset.range n).lcm b : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 0) := by
  have ha : ∀ n, (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) ≠ 0 := fun n => by
    have := a_pos n
    positivity
  have hb' : ∀ n, (b n : ℝ) ≠ 0 := fun n => by
    have := hb n
    positivity
  have hfun : (fun n => (((Finset.range n).lcm b : ℕ) : ℝ) / (b n : ℝ))
      = fun n => ((((Finset.range n).lcm b : ℕ) : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ))
          / ((b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) := by
    funext n
    have h1 := ha n
    have h2 := hb' n
    field_simp
  rw [hfun]
  have hdiv := hLa.div h (by norm_num : (1 : ℝ) ≠ 0)
  simpa [Pi.div_def] using hdiv

/-- Alias for `lcm_ratio_zero`. -/
theorem ratio_zero {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hLa : Tendsto (fun n => (((Finset.range n).lcm b : ℕ) : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ))
      atTop (𝓝 0))
    (h : Tendsto (fun n => (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => (((Finset.range n).lcm b : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 0) :=
  lcm_ratio_zero hb hLa h

end Erdos263P1Lcm

/-
Integrality half of the lcm branch for Erdős 263 (i), in **def-free** form.

Every statement is generic in `L : ℕ → ℕ` (the running lcm) and `T : ℕ → ℝ` (the tail), so
this text can be pasted into a file whose only `def`s are the problem statements, and
instantiated with `L := fun n => (Finset.range n).lcm b`,
`T := fun n => ∑' k, (1:ℝ)/(b (n + k) : ℝ)`.

Hypotheses used:
* `hdvd : ∀ k n, k < n → b k ∣ L n`   (all that the integrality argument needs from `L`),
* `hLpos : ∀ n, 0 < L n`,
* `hT : ∀ n, T n = (1:ℝ)/(b n) + T (n+1)`,
* `hS : T 0 = (p:ℝ)/(q:ℝ)` with `p : ℤ`, `q : ℕ`, `0 < q`.

Results: `lcm_div`, `L_div_dvd`, `L_mul_inv_eq`, `partial_sum_int`, `tail_telescope`,
`T_eq_tail`, `y_eq`, `y_int`, `y_pos`, `y_tendsto_zero`, `int_tendsto_zero`,
`y_eventually_zero`.
-/

open Filter
open scoped Topology

namespace Erdos263Integrality

variable {b : ℕ → ℕ} {L : ℕ → ℕ} {T : ℕ → ℝ}

/-- **(B1)** If `L` is the running lcm of the `b k`, every earlier `b k` divides `L n`.
(Consequence of the lcm recursion; the final assembly uses the divisibility form `hdvd`
directly, obtained from `Finset.dvd_lcm`.) -/
theorem lcm_div (hLs : ∀ n, L (n + 1) = Nat.lcm (L n) (b n)) {k n : ℕ} (hkn : k < n) :
    b k ∣ L n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hLs]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with h | rfl
    · exact dvd_trans (ih h) (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_lcm_right _ _

/-- `b n` is nonzero as a real. -/
theorem b_ne_R (hb : ∀ n, 0 < b n) (n : ℕ) : (b n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hb n))

/-- **(B2, ℕ form)** `L n / b k` really divides `L n`. -/
theorem L_div_dvd (hdvd : ∀ k n, k < n → b k ∣ L n) {k n : ℕ} (hkn : k < n) :
    (L n / b k) * b k = L n :=
  Nat.div_mul_cancel (hdvd k n hkn)

/-- **(B2, ℝ form)** `(L n) * (1 / b k) = (L n / b k : ℕ)`. -/
theorem L_mul_inv_eq (hb : ∀ n, 0 < b n) (hdvd : ∀ k n, k < n → b k ∣ L n)
    {k n : ℕ} (hkn : k < n) :
    (L n : ℝ) * (1 / (b k : ℝ)) = ((L n / b k : ℕ) : ℝ) := by
  rw [mul_one_div, Nat.cast_div (hdvd k n hkn) (b_ne_R hb k)]

/-- **(B3)** `L n` times the partial sum of the first `n` reciprocals is an integer
(explicit witness `∑ k ∈ range n, L n / b k`). -/
theorem partial_sum_int (hb : ∀ n, 0 < b n) (hdvd : ∀ k n, k < n → b k ∣ L n) (n : ℕ) :
    ∃ m : ℤ, (L n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ)) = ((m : ℤ) : ℝ) := by
  have hmain : (L n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ))
      = ((∑ k ∈ Finset.range n, L n / b k : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k hk => L_mul_inv_eq hb hdvd (Finset.mem_range.mp hk))
  refine ⟨((∑ k ∈ Finset.range n, L n / b k : ℕ) : ℤ), ?_⟩
  rw [Int.cast_natCast]
  exact hmain

/-- Telescoping: the recurrence alone gives `T 0 = (partial sum) + T n` (no summability
needed, this is a finite induction). -/
theorem tail_telescope (hT : ∀ n, T n = (1 : ℝ) / (b n) + T (n + 1)) (n : ℕ) :
    T 0 = (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ)) + T n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hT n, Finset.sum_range_succ]
    ring

/-- If the total value is `p/q`, then `T n` is `p/q` minus the partial sum. -/
theorem T_eq_tail (hT : ∀ n, T n = (1 : ℝ) / (b n) + T (n + 1)) {p : ℤ} {q : ℕ}
    (hS : T 0 = (p : ℝ) / (q : ℝ)) (n : ℕ) :
    T n = (p : ℝ) / (q : ℝ) - ∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ) := by
  have h := tail_telescope hT n
  rw [hS] at h
  linarith

/-- **(B4, algebraic form)** `y n = q * L n * T n` written as `p*L n` minus an
integer-shaped correction. -/
theorem y_eq (hT : ∀ n, T n = (1 : ℝ) / (b n) + T (n + 1)) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hS : T 0 = (p : ℝ) / (q : ℝ)) (n : ℕ) :
    (q : ℝ) * (L n : ℝ) * T n
      = (p : ℝ) * (L n : ℝ)
        - (q : ℝ) * (L n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ)) := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
  rw [T_eq_tail hT hS n]
  field_simp

/-- **(B4)** `y n = q * L n * T n` is an integer. Explicit witness:
`p * (L n : ℤ) - q * ∑ k ∈ range n, (L n / b k)`. -/
theorem y_int (hb : ∀ n, 0 < b n) (hdvd : ∀ k n, k < n → b k ∣ L n)
    (hT : ∀ n, T n = (1 : ℝ) / (b n) + T (n + 1)) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hS : T 0 = (p : ℝ) / (q : ℝ)) (n : ℕ) :
    ∃ z : ℤ, (q : ℝ) * (L n : ℝ) * T n = ((z : ℤ) : ℝ) := by
  obtain ⟨m, hm⟩ := partial_sum_int hb hdvd n
  refine ⟨p * (L n : ℤ) - (q : ℤ) * m, ?_⟩
  rw [y_eq hT hq hS n]
  have hmq : (q : ℝ) * (L n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ))
      = (q : ℝ) * ((m : ℤ) : ℝ) := by
    rw [mul_assoc, hm]
  rw [hmq]
  push_cast
  ring

/-- **(B5)** `y n` is positive whenever `T n` is. -/
theorem y_pos (hLpos : ∀ n, 0 < L n) {q : ℕ} (hq : 0 < q) (n : ℕ) (hTn : 0 < T n) :
    0 < (q : ℝ) * (L n : ℝ) * T n := by
  have h1 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h2 : (0 : ℝ) < (L n : ℝ) := by
    have := hLpos n
    exact_mod_cast this
  positivity

/-- **(B6)** If `L n / b n → 0` and eventually `T n ≤ 2 / b n` and `0 ≤ T n`, then
`y n = q * L n * T n → 0`. -/
theorem y_tendsto_zero (hb : ∀ n, 0 < b n) {q : ℕ}
    (hx : Tendsto (fun n => (L n : ℝ) / (b n : ℝ)) atTop (𝓝 0))
    (hTle : ∀ᶠ n in atTop, T n ≤ 2 / (b n : ℝ))
    (hTnn : ∀ᶠ n in atTop, 0 ≤ T n) :
    Tendsto (fun n => (q : ℝ) * (L n : ℝ) * T n) atTop (𝓝 0) := by
  have hg : Tendsto (fun n => (q : ℝ) * (L n : ℝ) * (2 / (b n : ℝ))) atTop (𝓝 0) := by
    have hfun : (fun n => (q : ℝ) * (L n : ℝ) * (2 / (b n : ℝ)))
        = fun n => (2 * (q : ℝ)) * ((L n : ℝ) / (b n : ℝ)) := by
      funext n
      have hbne : (b n : ℝ) ≠ 0 := b_ne_R hb n
      field_simp
    rw [hfun]
    simpa using hx.const_mul (2 * (q : ℝ))
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [hTnn] with n hn
    exact mul_nonneg (by positivity) hn
  · filter_upwards [hTle] with n hn
    exact mul_le_mul_of_nonneg_left hn (by positivity)

/-- **(B7)** An integer-valued sequence tending to `0` is eventually `0`. -/
theorem int_tendsto_zero (z : ℕ → ℤ) (h : Tendsto (fun n => ((z n : ℤ) : ℝ)) atTop (𝓝 0)) :
    ∃ N, ∀ n ≥ N, z n = 0 := by
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h 1 one_pos
  refine ⟨N, fun n hn => ?_⟩
  have h1 : |((z n : ℤ) : ℝ)| < 1 := by
    have := hN n hn
    simpa [Real.dist_eq] using this
  have h2 : |z n| < (1 : ℤ) := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.mp h2

/-- **Composition of (B4)+(B6)+(B7)**: `y` is eventually `0`. -/
theorem y_eventually_zero {q : ℕ} (Z : ℕ → ℤ)
    (hZ : ∀ n, (q : ℝ) * (L n : ℝ) * T n = ((Z n : ℤ) : ℝ))
    (htend : Tendsto (fun n => (q : ℝ) * (L n : ℝ) * T n) atTop (𝓝 0)) :
    ∃ N, ∀ n ≥ N, (q : ℝ) * (L n : ℝ) * T n = 0 := by
  have hfun : (fun n => ((Z n : ℤ) : ℝ)) = fun n => (q : ℝ) * (L n : ℝ) * T n := by
    funext n
    exact (hZ n).symm
  have h : Tendsto (fun n => ((Z n : ℤ) : ℝ)) atTop (𝓝 0) := by
    rw [hfun]
    exact htend
  obtain ⟨N, hN⟩ := int_tendsto_zero Z h
  refine ⟨N, fun n hn => ?_⟩
  rw [hZ n, hN n hn]
  norm_num

end Erdos263Integrality

namespace OMA.R_Erdos263_erdos_263_parts_i_R3

open Filter Finset
open scoped Topology

theorem lcm_core {b : ℕ → ℕ} (hb : ∀ n : ℕ, 0 < b n)
    (hlim : ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
    (hrat : Tendsto (fun n : ℕ => (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1))
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hS : (∑' n : ℕ, (1:ℝ) / (b n : ℝ)) = (p : ℝ) / (q : ℝ)) : False := by
  classical
  have hrat' : Tendsto (fun n : ℕ => (b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := hrat.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa [Pi.inv_def, inv_div] using h
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb hrat'
  set L : ℕ → ℕ := fun n => (Finset.range n).lcm b with hL
  set T : ℕ → ℝ := fun n => ∑' k : ℕ, (1:ℝ) / (b (n + k) : ℝ) with hTdef
  have hdvd : ∀ k n : ℕ, k < n → b k ∣ L n := fun k n hkn => Erdos263P1Lcm.b_dvd_L hkn
  have hLpos : ∀ n : ℕ, 0 < L n := by
    intro n
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have hTrec : ∀ n : ℕ, T n = (1:ℝ) / (b n) + T (n + 1) := by
    intro n
    have h := Erdos263P1Lcm.tail_eq hsum n
    simpa [T, Nat.add_assoc] using h
  have hTpos : ∀ n : ℕ, 0 < T n := by
    intro n
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n + k) : ℝ)) := by
      have h := (summable_nat_add_iff n).mpr hsum
      simpa [Nat.add_comm] using h
    refine hs.tsum_pos (fun k => by positivity) 0 ?_
    simp only [Nat.add_zero]
    exact div_pos one_pos (by exact_mod_cast hb n)
  -- eventual inputs: tail bound for `b`, and the ratio bound a n / b n ≤ 2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (Erdos263P1Lcm.tail_bound hb hsum hrat')
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hrat.eventually (eventually_lt_nhds (show (1:ℝ) < 2 by norm_num)))
  set n₀ := max N₁ N₂ with hn₀
  -- the witness index: large, with a very small lcm
  obtain ⟨n, hn0, hnL⟩ := hlim (1 / (16 * (q:ℝ))) (by positivity) n₀
  have hTle : T n ≤ 2 / (b n : ℝ) := hN₁ n (le_trans (le_max_left _ _) hn0)
  have hratio : (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ) < 2 := hN₂ n (le_trans (le_max_right _ _) hn0)
  -- integrality at that single index
  have hS0 : T 0 = (p : ℝ) / (q : ℝ) := by
    have h0 : T 0 = ∑' k : ℕ, (1:ℝ) / (b k : ℝ) := by simp [T]
    rw [h0, hS]
  obtain ⟨z, hz⟩ := Erdos263Integrality.y_int (L := L) (T := T) hb hdvd hTrec hq hS0 n
  have hypos : 0 < (q : ℝ) * (L n : ℝ) * T n :=
    Erdos263Integrality.y_pos (L := L) hLpos hq n (hTpos n)
  have hqpos : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hLposR : (0:ℝ) < (L n : ℝ) := by have := hLpos n; positivity
  have hbn : (0:ℝ) < (b n : ℝ) := by have := hb n; positivity
  -- y = q·L·T ≤ 2q·(L/b) = 2q·(L/a)·(a/b) ≤ 2q·(1/(16q))·2 = 1/4
  have hstep : (q : ℝ) * (L n : ℝ) * (2 / (b n : ℝ))
      = 2 * (q:ℝ) * (((L n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
          * ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ))) := by
    have h1 : (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hybound : (q : ℝ) * (L n : ℝ) * T n ≤ (q : ℝ) * (L n : ℝ) * (2 / (b n : ℝ)) :=
    mul_le_mul_of_nonneg_left hTle (by positivity)
  have hprod : ((L n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
      * ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) < (1 / (16 * (q:ℝ))) * 2 := by
    have hnL' : ((L n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) ≤ 1 / (16 * (q:ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      simpa only [hL] using hnL
    calc ((L n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
          * ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ))
        ≤ (1 / (16 * (q:ℝ))) * ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) :=
          mul_le_mul_of_nonneg_right hnL' (le_of_lt (by positivity))
      _ < (1 / (16 * (q:ℝ))) * 2 := mul_lt_mul_of_pos_left hratio (by positivity)
  have hfinal : 2 * (q:ℝ) * ((1 / (16 * (q:ℝ))) * 2) = 1/4 := by field_simp; ring
  have hy1 : (q : ℝ) * (L n : ℝ) * T n < 1 := by
    rw [hstep] at hybound
    have h2q : (0:ℝ) < 2 * (q:ℝ) := by positivity
    have hmono : 2 * (q:ℝ) * (((L n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
        * ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ))) < 2 * (q:ℝ) * ((1 / (16 * (q:ℝ))) * 2) :=
      mul_lt_mul_of_pos_left hprod h2q
    linarith
  have hzpos : (0:ℝ) < (z : ℝ) := by rw [← hz]; exact hypos
  have hzlt : (z : ℝ) < 1 := by rw [← hz]; exact hy1
  have hz1 : (1:ℤ) ≤ z := by exact_mod_cast hzpos
  have hzlt1 : z < 1 := by exact_mod_cast hzlt
  omega

theorem lcm_branch : H2 := by
  intro b hb hlim hrat
  rw [Irrational]
  rintro ⟨r, hr⟩
  have hq : 0 < r.den := r.pos
  have hcast : ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
    have h : ((r.num : ℚ) / (r.den : ℚ)) = r := Rat.num_div_den r
    have := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at this ⊢
    exact this
  refine lcm_core hb hlim hrat r.num r.den hq ?_
  rw [← hr, ← hcast]

end OMA.R_Erdos263_erdos_263_parts_i_R3

/-  ============================ DISCUSSION AND CREDIT ============================
 # Reduction Erdos263.erdos_263.parts.i.R3: the lcm branch

Erdős Problem 263 (i): is `a n = 2 ^ 2 ^ n` an irrationality sequence, i.e. for every
positive integer sequence `b` with `a n / b n → 1` is `∑ 1/b n` irrational?

This file splits the problem at the size of the LEAST COMMON MULTIPLE
`L n = lcm (b 0) … (b (n-1))` rather than at the ratio product `∏ (b k / a k)` used by the
earlier reduction R2 (`reductions/Erdos263.erdos_263.parts.i.R2.lean`):

* `H2` (**proved in this file**, `lcm_branch`): if `liminf L n / a n = 0` -- for every `c > 0`
  there are arbitrarily large `n` with `L n ≤ c · a n` -- then `∑ 1/b n` is irrational. (The
  limit hypothesis `L n / a n → 0` is strictly stronger, so the liminf form covers more `b`.)
* `H1` (open): the same conclusion when `liminf L n / a n > 0`.

The two splits are INCOMPARABLE: neither proved branch contains the other. `b n = a n` lies in
both (`L n / a n -> 0` and ratio product `= 1`); `b n = a n + 1` lies only in R2's;
the witness below lies only in `H2` of this file:

* `b n = a n + 1` is the Fermat sequence and `L n = a n - 1` exactly, so `L n / a n → 1`:
  it is *not* in `H2`; R2 covers it.
* `b n = a n + 2 ^ (2 ^ n - max 1 ⌊log2 (n+1)⌋)` has `a n < b n ≤ 2 * a n` for every `n` and
  ratio product `∏_{k<n} (b k / a k) = 3/2, 9/4, 27/8, 135/32, 675/128, 3375/512, …`
  unbounded (every factor `b k / a k` exceeds `1` and tends to `1`), so it lies in R2's
  OPEN branch `H1`, while the COMPUTED values of `L n / a n` for `n = 0..11` are
  1/2, 3/4, 3/8, 3/32, 15/1024, 5.7e-5, 8.7e-10, 2.0e-19, 1.7e-38, 4.9e-77, 4.2e-154,
  3.1e-308 (the first five are exact; recomputed in exact rationals) — a super-exponential
  decay, so this family is expected to satisfy
  `L n / a n → 0` and then `H2` proves it. We do not prove that limit here; the point of the
  example is only that the ratio product can be unbounded while `L n / a n` is tiny, i.e. the
  two proved branches are incomparable. So `H2` reaches instances of the open case that R2's
  bounded-product branch does NOT reach, and this is not a reproof of R2's branch; it is not a
  new theorem either (see the credit paragraph below).

Proof of `lcm_branch` (elementary, ~5 steps; the integrality mechanism is the classical
Erdős–Straus denominator rigidity, Erdős–Straus, On the Irrationality of Certain Ahmes
Series, J. Indian Math. Soc. 27 (1963) 129-133):

1. `∑ 1/b n` converges, because `a n ≤ 2 b n` eventually and `∑ 1/a n` does.
2. `T n = ∑_{k ≥ n} 1 / b (n+k)` is the tail; `T n = 1/b n + T (n+1)`, and from
   `2 * b n ≤ b (n+1)` eventually (proved in the file) one gets the tail bound
   `T n ≤ 2 / b n` for large `n`.
3. Suppose `∑ 1/b n = p/q` with `0 < q`. Since every `b k` (`k < n`) divides `L n`,
   `q · L n · T n = p L n - q ∑_{k<n} (L n / b k)` is an INTEGER `z n`, and `T n > 0` gives `z n ≥ 1`.
4. Take a large `n` with `L n ≤ a n / (16 q)` (the liminf hypothesis) and `a n / b n ≤ 2`
   (from `a n / b n → 1`); then `z n = q L n T n ≤ 2 q (L n / a n)(a n / b n) ≤ 1/4`.
5. So the integer `z n` satisfies `0 < z n < 1`: impossible. Only ONE index is used; there is
   no limiting or discreteness argument.

Hence `∑ 1/b n` is irrational, so `H2`.

CREDIT AND STATUS OF THE MATHEMATICS. Provers: swarm run 20261130-143230-qpym, lead
sw-9zq.6.2 with sw-9zq.6.2.1 (summability, tail bound, lcm/bn), sw-9zq.6.2.2 (integrality
lattice), sw-9zq.6.2.3 / sw-9zq.6.5 (assembly, elementary facts), sw-9zq.6.2.5 (Mathlib API).
This is a FORMALISATION OF PUBLISHED MATHEMATICS, not a new theorem: the lcm modulus and the
denominator-rigidity mechanism are Erdős–Straus, On the Irrationality of Certain Ahmes
Series, J. Indian Math. Soc. 27 (1963) 129-133, quoted
in Erdős [Er88c] p.105 as "if limsup n_k^2/n_{k+1} <= 1 and limsup (N_k/n_{k+1})
(n_k^2/n_{k+1} - 1) <= 0 then sum 1/n_k is irrational except if n_{k+1} = n_k^2 - n_k + 1
for all k > k_0", where N_k = [n_1,...,n_k] is the lcm; see also Koizumi, arXiv:2504.05933
(Remark 22 discusses exactly the boundary case a_{n+1} = a_n^2) and Kovač–Tao,
arXiv:2406.17593 (a_{n+1}/a_n^2 -> 0 is NOT an irrationality sequence), so the boundary
`a_{n+1} = a_n^2` treated here is where those two results meet. What is added here: (i) the Lean formalisation;
(ii) the exception clause is load bearing (the Sylvester sequence itself satisfies the
criterion's hypotheses and has rational sum 1), and for a_{n+1} = a_n^2 the recursion
b_{n+1} = b_n^2 - b_n + 1 is incompatible with b_n/a_n -> 1 (proved in R2,
sylvester_not_tendsto_one), so the branch is stated here with NO exception; (iii) the
lcm-vs-product split, which makes the two proved branches incomparable (each contains
admissible cases the other does not; neither contains the other).
-/


/- ==================== the union: H2 proved, H1 open, main ==================== -/
namespace OMA.R_Erdos263_erdos_263_parts_i_R4

open Filter
open scoped Topology

/-- The union of the two settled branches: irrational for every admissible `b`. -/
theorem union_branch : H2 := by
  intro b hb hcases hlim
  rcases hcases with hbdd | hlcm
  · have hlim' : Tendsto (fun n : ℕ => ((2 : ℕ) ^ 2 ^ n : ℝ) / (b n : ℝ)) atTop (𝓝 1) := by
      simpa using hlim
    exact OMA.R_Erdos263_erdos_263_parts_i_R2.bounded_branch b hb hbdd hlim'
  · exact OMA.R_Erdos263_erdos_263_parts_i_R3.lcm_branch b hb hlcm hlim

/-- `H1` and `H2` close the target: the trichotomy (bounded product / zero lcm-liminf / residual) is
exhaustive. -/
theorem main : H1 → H2 → type_of% @Erdos263.erdos_263.parts.i := by
  intro h1 h2
  refine ⟨fun n => by positivity, ?_, ?_⟩
  · intro m n hmn
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hmn)
  · rintro b ⟨hb, hr⟩
    by_cases hbdd : ∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ,
        (∏ n ∈ Finset.range M, b n) ≤ C * (∏ n ∈ Finset.range M, 2 ^ 2 ^ n)
    · exact h2 b hb (Or.inl hbdd) (by simpa using hr)
    · by_cases hlcm : ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
          (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)
      · exact h2 b hb (Or.inr hlcm) (by simpa using hr)
      · exact h1 b hb hbdd hlcm (by simpa using hr)

end OMA.R_Erdos263_erdos_263_parts_i_R4
