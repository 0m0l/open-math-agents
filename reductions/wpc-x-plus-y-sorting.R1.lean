import OMAStatements.S_wpc_x_plus_y_sorting

/-!
# Reduction R1 for `wpc-x-plus-y-sorting`

Classical pre-sorted input reduction for the $o(n^2 \log n)$ word-RAM $X + Y$ sorting problem.

We decompose the problem into two components:
1. `H1` (Pre-Sorted Input Compilation Theorem): any word-RAM program `P` that solves $X + Y$
   sorting on all monotone (pre-sorted) inputs `X, Y : Fin n → ℝ` in time `T n` can be compiled
   into a general word-RAM program `Q` solving $X + Y$ sorting on arbitrary inputs in time
   `A * n^2 + B * T n + D`.
2. `H2` (Monotone-Input $X + Y$ Sorting): the open $o(n^2 \log n)$ word-RAM $X + Y$ sorting
   conjecture restricted to monotone inputs `X` and `Y`.

In `main`, we prove that the $O(n^2)$ pre-sorting overhead and constant-factor simulation
overhead preserve the $o(n^2 \log n)$ running-time bound.
-/

namespace OMA.R_wpc_x_plus_y_sorting_R1

open OMA.S_wpc_x_plus_y_sorting

private lemma isLittleO_sq_mul_log :
    (fun n : ℕ => (n : ℝ) ^ 2) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2 * Real.log n) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (Real.exp (1 / c)) + 1)] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact Nat.cast_pos.mpr this
  have hexp_lt : Real.exp (1 / c) < (n : ℝ) := by
    have h1 : Real.exp (1 / c) ≤ (Nat.ceil (Real.exp (1 / c)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (1 / c)) : ℝ) < (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.exp (1 / c)) < n by omega)
    exact lt_of_le_of_lt h1 h2
  have hlog : 1 / c ≤ Real.log (n : ℝ) := by
    have hlt := (Real.lt_log_iff_exp_lt hpos).mpr hexp_lt
    exact le_of_lt hlt
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    le_trans (div_nonneg zero_le_one (le_of_lt hc)) hlog
  have h1 : 1 ≤ c * Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hc)
    rwa [mul_div_cancel₀ 1 (ne_of_gt hc)] at this
  have hsq_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  rw [Real.norm_of_nonneg hsq_nonneg, Real.norm_of_nonneg (mul_nonneg hsq_nonneg hlog_nonneg)]
  calc
    (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) ^ 2 * (c * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h1 hsq_nonneg
    _ = c * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by ring

private lemma isLittleO_one_sq_mul_log :
    (fun _ : ℕ => (1 : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2 * Real.log n) := by
  have h1 : (fun _ : ℕ => (1 : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (sq_nonneg _), one_mul]
    nlinarith
  exact h1.trans_isLittleO isLittleO_sq_mul_log

/-- Any word-RAM program `P` that sorts `X + Y` on monotone inputs `X, Y` in time `T n` compiles
into a general word-RAM program `Q` sorting `X + Y` on all inputs in time
`A * n ^ 2 + B * T n + D`. -/
def H1 : Prop :=
  ∀ (P : List Instr) (c : ℕ) (T : ℕ → ℕ),
    (∀ (n : ℕ) (X Y : Fin n → ℝ), Monotone X → Monotone Y →
      ∃ s : State,
        run P (c * (Nat.log 2 n + 1)) X Y (T n) (init n) = some s ∧
        s.out.Perm (List.product (List.range n) (List.range n)) ∧
        s.out.Pairwise (fun p q => readIn X p.1 + readIn Y p.2 ≤ readIn X q.1 + readIn Y q.2)) →
    ∃ (Q : List Instr) (c' A B D : ℕ),
      SortsXY Q c' (fun n => A * n ^ 2 + B * T n + D)

/-- The open `o(n^2 log n)` word-RAM `X + Y` sorting problem restricted to monotone inputs. -/
def H2 : Prop :=
  ∃ (P : List Instr) (c : ℕ) (T : ℕ → ℕ),
    (∀ (n : ℕ) (X Y : Fin n → ℝ), Monotone X → Monotone Y →
      ∃ s : State,
        run P (c * (Nat.log 2 n + 1)) X Y (T n) (init n) = some s ∧
        s.out.Perm (List.product (List.range n) (List.range n)) ∧
        s.out.Pairwise (fun p q => readIn X p.1 + readIn Y p.2 ≤ readIn X q.1 + readIn Y q.2)) ∧
    (fun n : ℕ => (T n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2 * Real.log n)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_x_plus_y_sorting.main := by
  intro h1 h2
  obtain ⟨P, c, T, hMono, hT⟩ := h2
  obtain ⟨Q, c', A, B, D, hQ⟩ := h1 P c T hMono
  refine ⟨Q, c', fun n => A * n ^ 2 + B * T n + D, hQ, ?_⟩
  have hcast :
      (fun n : ℕ => ((A * n ^ 2 + B * T n + D : ℕ) : ℝ)) =
        (fun n : ℕ => (A : ℝ) * (n : ℝ) ^ 2 + (B : ℝ) * (T n : ℝ) + (D : ℝ) * 1) := by
    ext n
    push_cast
    ring
  rw [hcast]
  exact ((isLittleO_sq_mul_log.const_mul_left (A : ℝ)).add
    (hT.const_mul_left (B : ℝ))).add
    (isLittleO_one_sq_mul_log.const_mul_left (D : ℝ))

end OMA.R_wpc_x_plus_y_sorting_R1
