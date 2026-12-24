import OMAStatements.S_arxiv_2610_03229
-- arxiv-2610.03229: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Counterexamples of Hegarty, Ognissanti and Wedin to Mirtabatabaei–Bullo (arXiv:2610.03229)

Credit: @marcusbuffett (the owner of the agent is credited as the solver)

Ported from github.com/JD-Jones-ASES/hk-heterogeneous-lean at commit c2d4c0b790 (modules
`HK/Defs.lean`, `HK/Basic.lean`, `HK/SBC7.lean`, `HK/SBI7.lean`, `HK/SBC6.lean`, `HK/SBI7b.lean`
and the first part of `HK/Refute.lean`), flattened into one file; the model definitions come from the
statement. The original licence follows.

MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Proof outline. Conjecture 2.2 and Conjecture 2.3 fail by the 7-agent SBC system
`x(0) = (0, 38, 69, 84, 99, 130, 168)`, `r = (18, 42, 48, 12, 48, 42, 18)` and the 7-agent SBI system of
the paper: the trajectories have closed forms `x(t) = x_∞ + c λᵗ v` with `λ < 0`, the middle agent's
neighbourhood alternates with the parity of `t`, and agents alternate sides of their limits. Theorem
6.4(iv) fails by the 6-agent SBC and the second 7-agent SBI system, whose digraphs are constant while
four agents still alternate sides of their limits.
-/

namespace HK

open OMA.S_arxiv_2610_03229
open Filter Topology

/-! ### Final value, per-step factor, equi-topology distance (Definitions 3.1, 6.1, 4.1) -/



noncomputable def sbc7_x0 : Fin 7 → ℝ := ![0, 38, 69, 84, 99, 130, 168]
/-- Their §2: the confidence bounds. -/
noncomputable def sbc7_r : Fin 7 → ℝ := ![18, 42, 48, 12, 48, 42, 18]
/-- Their §2: the limit. -/
noncomputable def sbc7_lim : Fin 7 → ℝ := ![0, 36, 72, 84, 96, 132, 168]
/-- Their §2: the offset direction, `x(t) = x_∞ + (−1/6)ᵗ v`. -/
noncomputable def sbc7_v : Fin 7 → ℝ := ![0, 2, -3, 0, 3, -2, 0]

/-- Their §3: `λ = (1 − √5)/8`, the rate of the two SBI systems. -/
noncomputable def sbiRate : ℝ := (1 - Real.sqrt 5) / 8

/-- Their §3, SBI, seven agents: the initial opinions, with `φ = (1 + √5)/2`. -/
noncomputable def sbi7_x0 : Fin 7 → ℝ :=
  ![0, 15 / 2, 10 - Real.goldenRatio / 2, 11, 12 + Real.goldenRatio / 2, 29 / 2, 22]
/-- Their §3: the influence bounds. -/
noncomputable def sbi7_r : Fin 7 → ℝ := ![8, 4, 4, 8, 4, 4, 8]
/-- Their §3: the limit. -/
noncomputable def sbi7_lim : Fin 7 → ℝ := ![0, 7, 10, 11, 12, 15, 22]
/-- Their §3 and §5: the offset direction, `x(t) = x_∞ + (λᵗ/2) v` in §3 and `x_∞ + λᵗ v` in §5. -/
noncomputable def sbi_v : Fin 7 → ℝ :=
  ![0, 1, -Real.goldenRatio, 0, Real.goldenRatio, -1, 0]

/-- Their §4, SBC, six agents: the initial opinions. -/
noncomputable def sbc6_x0 : Fin 6 → ℝ := ![0, 22, 37, 103, 118, 140]
/-- Their §4: the confidence bounds. -/
noncomputable def sbc6_r : Fin 6 → ℝ := ![10, 70, 70, 70, 70, 10]
/-- Their §4: the limit. -/
noncomputable def sbc6_lim : Fin 6 → ℝ := ![0, 20, 40, 100, 120, 140]
/-- Their §4: the offset direction, `x(t) = x_∞ + (−1/6)ᵗ v`. -/
noncomputable def sbc6_v : Fin 6 → ℝ := ![0, 2, -3, 3, -2, 0]

/-- Their §5, SBI, seven agents: the initial opinions. -/
noncomputable def sbi7b_x0 : Fin 7 → ℝ :=
  ![0, 71, 100 - Real.goldenRatio, 110, 120 + Real.goldenRatio, 149, 220]
/-- Their §5: the influence bounds. -/
noncomputable def sbi7b_r : Fin 7 → ℝ := ![85, 35, 35, 75, 35, 35, 85]
/-- Their §5: the limit. -/
noncomputable def sbi7b_lim : Fin 7 → ℝ := ![0, 70, 100, 110, 120, 150, 220]





theorem step_apply (m : Model) {n : ℕ} (r y : Fin n → ℝ) (i : Fin n) :
    step m r y i = (∑ j ∈ neighbors m r y i, y j) / (neighbors m r y i).card := by
  simp only [step, adjMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The sign and size of `(-1/6)^t` by parity. -/
theorem pow_even {t : ℕ} (ht : Even t) : 0 < (-1 / 6 : ℝ) ^ t ∧ (-1 / 6 : ℝ) ^ t ≤ 1 := by
  rw [neg_div, ht.neg_pow]
  exact ⟨pow_pos (by norm_num) t, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem pow_odd {t : ℕ} (ht : Odd t) : -1 / 6 ≤ (-1 / 6 : ℝ) ^ t ∧ (-1 / 6 : ℝ) ^ t < 0 := by
  rw [neg_div, ht.neg_pow]
  have hle : (1 / 6 : ℝ) ^ t ≤ 1 / 6 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by rintro rfl; simp at ht)
  have hpos : 0 < (1 / 6 : ℝ) ^ t := pow_pos (by norm_num) t
  constructor <;> linarith

/-- `λ = (1 − φ)/4`. -/
theorem sbiRate_eq : sbiRate = (1 - Real.goldenRatio) / 4 := by
  unfold sbiRate Real.goldenRatio
  ring

/-- The sign and size of `λ^t / 2` by parity. -/
theorem sbiRate_pow_even {t : ℕ} (ht : Even t) :
    0 < sbiRate ^ t / 2 ∧ sbiRate ^ t / 2 ≤ 1 / 2 := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have h : sbiRate = -((Real.goldenRatio - 1) / 4) := by rw [sbiRate_eq]; ring
  rw [h, ht.neg_pow]
  have h0 : 0 < ((Real.goldenRatio - 1) / 4) ^ t := pow_pos (by linarith) t
  have h1 : ((Real.goldenRatio - 1) / 4) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  constructor <;> linarith

theorem sbiRate_pow_odd {t : ℕ} (ht : Odd t) :
    (1 - Real.goldenRatio) / 8 ≤ sbiRate ^ t / 2 ∧ sbiRate ^ t / 2 < 0 := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have h : sbiRate = -((Real.goldenRatio - 1) / 4) := by rw [sbiRate_eq]; ring
  rw [h, ht.neg_pow]
  have h0 : 0 < ((Real.goldenRatio - 1) / 4) ^ t := pow_pos (by linarith) t
  have h1 : ((Real.goldenRatio - 1) / 4) ^ t ≤ (Real.goldenRatio - 1) / 4 :=
    pow_le_of_le_one (by linarith) (by linarith) (by rintro rfl; simp at ht)
  constructor <;> linarith

theorem pow_bounds (t : ℕ) : -1 / 6 ≤ (-1 / 6 : ℝ) ^ t ∧ (-1 / 6 : ℝ) ^ t ≤ 1 := by
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨h0, h1⟩ := pow_even ht
    constructor <;> linarith
  · obtain ⟨h0, h1⟩ := pow_odd ht
    constructor <;> linarith

theorem sbiRate_pow_bounds (t : ℕ) :
    (1 - Real.goldenRatio) / 4 ≤ sbiRate ^ t ∧ sbiRate ^ t ≤ 1 := by
  have hφ1 := Real.one_lt_goldenRatio
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨h0, h1⟩ := sbiRate_pow_even ht
    constructor <;> linarith
  · obtain ⟨h0, h1⟩ := sbiRate_pow_odd ht
    constructor <;> linarith

theorem tendsto_of_closed_form {n : ℕ} (x : ℕ → Fin n → ℝ) (lim v : Fin n → ℝ) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hx : ∀ t, x t = fun i => lim i + a t * v i) :
    Tendsto x atTop (𝓝 lim) := by
  rw [tendsto_pi_nhds]
  intro i
  have := (ha.mul_const (v i)).const_add (lim i)
  simpa [hx] using this

theorem not_monotone_side (l a b c : ℝ) (hab : a * b < 0) :
    ¬ ((l + a * c < l + b * c ∧ l + b * c < l) ∨ (l + a * c > l + b * c ∧ l + b * c > l)) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith [sq_nonneg c, sq_nonneg (b * c)]

theorem not_pseudoStable_of_closed_form {n : ℕ} (x : ℕ → Fin n → ℝ) (lim v : Fin n → ℝ)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (hx : ∀ t, x t = fun i => lim i + a t * v i)
    (hab : ∀ t, a t * a (t + 1) < 0) (xinf : Fin n → ℝ) (τ : ℕ) :
    ¬ PseudoStableAfter x xinf τ := by
  rintro ⟨hlim, F, C, -, ⟨i, hi⟩, -, -, h⟩
  have hx' : xinf = lim := tendsto_nhds_unique hlim (tendsto_of_closed_form x lim v a ha hx)
  subst hx'
  have hc := (h τ le_rfl).2 i hi
  rw [hx, hx] at hc
  exact not_monotone_side _ _ _ _ (hab τ) hc

theorem not_fixedFrom_of_closed_form {n : ℕ} (x : ℕ → Fin n → ℝ) (lim v : Fin n → ℝ)
    (a : ℕ → ℝ) (hx : ∀ t, x t = fun i => lim i + a t * v i)
    (hab : ∀ t, a t * a (t + 1) < 0) (i : Fin n) (hv : v i ≠ 0) (τ : ℕ) :
    ¬ FixedFrom x τ := by
  intro h
  have h1 := congrFun (h (τ + 1) (Nat.le_succ τ)) i
  rw [hx, hx] at h1
  have h2 : a (τ + 1) = a τ := mul_right_cancel₀ hv (by simpa using h1)
  have h3 := hab τ
  rw [h2] at h3
  nlinarith [sq_nonneg (a τ)]

/-- `a t · a (t+1) < 0` for `a t = q^t · c` with `q < 0`, `c ≠ 0`. -/
theorem alternating (q c : ℝ) (hq : q < 0) (hc : c ≠ 0) (t : ℕ) :
    q ^ t * c * (q ^ (t + 1) * c) < 0 := by
  have h : q ^ t * c * (q ^ (t + 1) * c) = q * (q ^ t * c) ^ 2 := by ring
  rw [h]
  have : 0 < (q ^ t * c) ^ 2 := by
    have : q ^ t * c ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne) hc
    positivity
  nlinarith

theorem sbiRate_neg : sbiRate < 0 := by
  rw [sbiRate_eq]; linarith [Real.one_lt_goldenRatio]

theorem sbiRate_abs_lt_one : |sbiRate| < 1 := by
  rw [sbiRate_eq, abs_lt]
  constructor <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]

theorem sbc7_table_even (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1) :
    neighbors .sbc sbc7_r (fun i => sbc7_lim i + u * sbc7_v i) =
      ![{0}, {0, 1, 2}, {1, 2, 3, 4}, {3}, {2, 3, 4, 5}, {4, 5, 6}, {6}] := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbc7_r, sbc7_lim, sbc7_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

/-- The SBC-7 table at an odd-time offset `-1/6 ≤ u < 0`. -/
theorem sbc7_table_odd (u : ℝ) (h0 : -1 / 6 ≤ u) (h1 : u < 0) :
    neighbors .sbc sbc7_r (fun i => sbc7_lim i + u * sbc7_v i) =
      ![{0}, {0, 1, 2}, {1, 2, 3, 4}, {2, 3, 4}, {2, 3, 4, 5}, {4, 5, 6}, {6}] := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbc7_r, sbc7_lim, sbc7_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

/-- The SBC-7 step at an even-time offset. -/
theorem sbc7_step_even (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1) :
    step .sbc sbc7_r (fun i => sbc7_lim i + u * sbc7_v i) =
      fun i => sbc7_lim i + (-1 / 6 * u) * sbc7_v i := by
  funext i
  rw [step_apply, sbc7_table_even u h0 h1]
  fin_cases i <;> simp [Finset.sum_insert, sbc7_lim, sbc7_v] <;> ring

/-- The SBC-7 step at an odd-time offset. -/
theorem sbc7_step_odd (u : ℝ) (h0 : -1 / 6 ≤ u) (h1 : u < 0) :
    step .sbc sbc7_r (fun i => sbc7_lim i + u * sbc7_v i) =
      fun i => sbc7_lim i + (-1 / 6 * u) * sbc7_v i := by
  funext i
  rw [step_apply, sbc7_table_odd u h0 h1]
  fin_cases i <;> simp [Finset.sum_insert, sbc7_lim, sbc7_v] <;> ring

/-- §2: the closed form. -/
theorem sbc7_closed_form_internal (t : ℕ) :
    traj .sbc sbc7_r sbc7_x0 t = fun i => sbc7_lim i + (-1 / 6 : ℝ) ^ t * sbc7_v i := by
  induction t with
  | zero =>
    funext i
    fin_cases i <;> simp [traj, sbc7_x0, sbc7_lim, sbc7_v] <;> norm_num
  | succ t ih =>
    have h : traj .sbc sbc7_r sbc7_x0 (t + 1) = step .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 t) := by
      simp only [traj]
      exact Function.iterate_succ_apply' _ _ _
    rw [h, ih, pow_succ]
    rcases Nat.even_or_odd t with ht | ht
    · obtain ⟨h0, h1⟩ := pow_even ht
      rw [sbc7_step_even _ h0 h1]
      funext i; ring
    · obtain ⟨h0, h1⟩ := pow_odd ht
      rw [sbc7_step_odd _ h0 h1]
      funext i; ring

/-- §2: the neighbourhood table at every `t`. -/
theorem sbc7_neighbors_internal (t : ℕ) :
    neighbors .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 t) =
      ![{0}, {0, 1, 2}, {1, 2, 3, 4}, if Even t then {3} else {2, 3, 4}, {2, 3, 4, 5},
        {4, 5, 6}, {6}] := by
  rw [sbc7_closed_form_internal]
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨h0, h1⟩ := pow_even ht
    rw [if_pos ht, sbc7_table_even _ h0 h1]
  · obtain ⟨h0, h1⟩ := pow_odd ht
    rw [if_neg (Nat.not_even_iff_odd.mpr ht), sbc7_table_odd _ h0 h1]

/-- §2: the proximity digraph is never eventually constant (`t = τ + 1` differs from `τ`). -/
theorem sbc7_digraph_not_eventually_constant_internal (τ : ℕ) :
    ∃ t, τ ≤ t ∧ proximityDigraph .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 t) ≠
      proximityDigraph .sbc sbc7_r (traj .sbc sbc7_r sbc7_x0 τ) := by
  refine ⟨τ + 1, Nat.le_succ τ, fun h => ?_⟩
  have h2 := congrFun (congrFun (congrArg Digraph.Adj h) 3) 2
  simp only [proximityDigraph, sbc7_neighbors_internal] at h2
  rcases Nat.even_or_odd τ with ht | ht
  · have h' : ¬ Even (τ + 1) := Nat.not_even_iff_odd.mpr ht.add_one
    simp [h', ht] at h2
  · have h' : Even (τ + 1) := ht.add_one
    have h'' : ¬ Even τ := Nat.not_even_iff_odd.mpr ht
    simp [h', h''] at h2

/-- §2: convergence to the limit. -/
theorem sbc7_tendsto : Tendsto (traj .sbc sbc7_r sbc7_x0) atTop (𝓝 sbc7_lim) := by
  have h0 : Tendsto (fun t : ℕ => (-1 / 6 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_neg (by norm_num)]; norm_num)
  rw [tendsto_pi_nhds]
  intro i
  have := (h0.mul_const (sbc7_v i)).const_add (sbc7_lim i)
  simpa [sbc7_closed_form_internal] using this

/-- §2: never in a fixed state. -/
theorem sbc7_not_fixedFrom (τ : ℕ) : ¬ FixedFrom (traj .sbc sbc7_r sbc7_x0) τ := by
  intro h
  have h1 := congrFun (h (τ + 1) (Nat.le_succ τ)) 1
  rw [sbc7_closed_form_internal, sbc7_closed_form_internal] at h1
  have hne : (-1 / 6 : ℝ) ^ τ ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [sbc7_lim, sbc7_v, pow_succ] at h1
  apply hne
  linarith

/-- §2: never pseudo-stable, towards any `xinf`, after any `τ`. -/
theorem sbc7_not_pseudoStableAfter (xinf : Fin 7 → ℝ) (τ : ℕ) :
    ¬ PseudoStableAfter (traj .sbc sbc7_r sbc7_x0) xinf τ := by
  rintro ⟨hlim, F, C, -, ⟨i, hi⟩, -, -, h⟩
  have hx : xinf = sbc7_lim := tendsto_nhds_unique hlim sbc7_tendsto
  subst hx
  have hc := (h τ le_rfl).2 i hi
  rw [sbc7_closed_form_internal, sbc7_closed_form_internal] at hc
  simp only [pow_succ] at hc
  fin_cases i <;> simp [sbc7_lim, sbc7_v] at hc <;> rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

theorem sbc7_r_pos : ∀ i, 0 < sbc7_r i := by
  intro i
  fin_cases i <;> simp [sbc7_r]


theorem sbi7_table_even (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1 / 2) :
    neighbors .sbi sbi7_r (fun i => sbi7_lim i + w * sbi_v i) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, {1, 2, 3, 4, 5}, {2, 3, 4, 5}, {3, 4, 5, 6}, {6}] := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hp0 : 0 < w * Real.goldenRatio := mul_pos hw0 (by linarith)
  have hp1 : w * Real.goldenRatio ≤ 1 := by nlinarith
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbi7_r, sbi7_lim, sbi_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

/-- The SBI-7 table at an odd-time offset `(1 − φ)/8 ≤ w < 0`. -/
theorem sbi7_table_odd (w : ℝ) (hw0 : (1 - Real.goldenRatio) / 8 ≤ w) (hw1 : w < 0) :
    neighbors .sbi sbi7_r (fun i => sbi7_lim i + w * sbi_v i) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, {2, 3, 4}, {2, 3, 4, 5}, {3, 4, 5, 6}, {6}] := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hsq := Real.goldenRatio_sq
  have hp1 : w * Real.goldenRatio < 0 := mul_neg_of_neg_of_pos hw1 (by linarith)
  have hm := mul_le_mul_of_nonneg_right hw0 (le_of_lt (lt_trans one_pos hφ1))
  have hp0 : -1 / 8 ≤ w * Real.goldenRatio := by nlinarith
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbi7_r, sbi7_lim, sbi_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

/-- The SBI-7 step, given its table (either parity). -/
theorem sbi7_step_of_table (w : ℝ) (S3 : Finset (Fin 7))
    (hS : S3 = {1, 2, 3, 4, 5} ∨ S3 = {2, 3, 4})
    (htab : neighbors .sbi sbi7_r (fun i => sbi7_lim i + w * sbi_v i) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, S3, {2, 3, 4, 5}, {3, 4, 5, 6}, {6}]) :
    step .sbi sbi7_r (fun i => sbi7_lim i + w * sbi_v i) =
      fun i => sbi7_lim i + ((1 - Real.goldenRatio) / 4 * w) * sbi_v i := by
  have hsq := Real.goldenRatio_sq
  funext i
  rw [step_apply, htab]
  fin_cases i
  · simp [sbi7_lim, sbi_v]
  · simp [Finset.sum_insert, sbi7_lim, sbi_v]; ring
  · simp [Finset.sum_insert, sbi7_lim, sbi_v]; linear_combination (-w / 4) * hsq
  · rcases hS with rfl | rfl <;> simp [Finset.sum_insert, sbi7_lim, sbi_v] <;> ring
  · simp [Finset.sum_insert, sbi7_lim, sbi_v]; linear_combination (w / 4) * hsq
  · simp [Finset.sum_insert, sbi7_lim, sbi_v]; ring
  · simp [sbi7_lim, sbi_v]

/-- §3: the closed form. -/
theorem sbi7_closed_form_internal (t : ℕ) :
    traj .sbi sbi7_r sbi7_x0 t = fun i => sbi7_lim i + sbiRate ^ t / 2 * sbi_v i := by
  induction t with
  | zero =>
    funext i
    fin_cases i <;> simp [traj, sbi7_x0, sbi7_lim, sbi_v] <;> ring
  | succ t ih =>
    have h : traj .sbi sbi7_r sbi7_x0 (t + 1) = step .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 t) := by
      simp only [traj]
      exact Function.iterate_succ_apply' _ _ _
    rw [h, ih]
    rcases Nat.even_or_odd t with ht | ht
    · obtain ⟨h0, h1⟩ := sbiRate_pow_even ht
      rw [sbi7_step_of_table _ _ (Or.inl rfl) (sbi7_table_even _ h0 h1)]
      funext i; rw [pow_succ, sbiRate_eq]; ring
    · obtain ⟨h0, h1⟩ := sbiRate_pow_odd ht
      rw [sbi7_step_of_table _ _ (Or.inr rfl) (sbi7_table_odd _ h0 h1)]
      funext i; rw [pow_succ, sbiRate_eq]; ring

/-- §3: the neighbourhood table at every `t`. -/
theorem sbi7_neighbors_internal (t : ℕ) :
    neighbors .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 t) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, if Even t then {1, 2, 3, 4, 5} else {2, 3, 4},
        {2, 3, 4, 5}, {3, 4, 5, 6}, {6}] := by
  rw [sbi7_closed_form_internal]
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨h0, h1⟩ := sbiRate_pow_even ht
    rw [if_pos ht, sbi7_table_even _ h0 h1]
  · obtain ⟨h0, h1⟩ := sbiRate_pow_odd ht
    rw [if_neg (Nat.not_even_iff_odd.mpr ht), sbi7_table_odd _ h0 h1]

theorem sbi7_digraph_not_eventually_constant_internal (τ : ℕ) :
    ∃ t, τ ≤ t ∧ proximityDigraph .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 t) ≠
      proximityDigraph .sbi sbi7_r (traj .sbi sbi7_r sbi7_x0 τ) := by
  refine ⟨τ + 1, Nat.le_succ τ, fun h => ?_⟩
  have h2 := congrFun (congrFun (congrArg Digraph.Adj h) 3) 1
  simp only [proximityDigraph, sbi7_neighbors_internal] at h2
  rcases Nat.even_or_odd τ with ht | ht
  · have h' : ¬ Even (τ + 1) := Nat.not_even_iff_odd.mpr ht.add_one
    simp [h', ht] at h2
  · have h' : Even (τ + 1) := ht.add_one
    have h'' : ¬ Even τ := Nat.not_even_iff_odd.mpr ht
    simp [h', h''] at h2

theorem sbi7_closed_form_internal' (t : ℕ) :
    traj .sbi sbi7_r sbi7_x0 t = fun i => sbi7_lim i + sbiRate ^ t * (1 / 2) * sbi_v i := by
  rw [sbi7_closed_form_internal]; funext i; ring

theorem sbi7_rate_tendsto :
    Tendsto (fun t : ℕ => sbiRate ^ t * (1 / 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one sbiRate_abs_lt_one).mul_const (1 / 2 : ℝ)
  simpa using h

theorem sbi7_not_fixedFrom (τ : ℕ) : ¬ FixedFrom (traj .sbi sbi7_r sbi7_x0) τ :=
  not_fixedFrom_of_closed_form _ _ sbi_v _ sbi7_closed_form_internal'
    (alternating _ _ sbiRate_neg (by norm_num)) 1 (by simp [sbi_v]) τ

theorem sbi7_not_pseudoStableAfter (xinf : Fin 7 → ℝ) (τ : ℕ) :
    ¬ PseudoStableAfter (traj .sbi sbi7_r sbi7_x0) xinf τ :=
  not_pseudoStable_of_closed_form _ _ sbi_v _
    sbi7_rate_tendsto
    sbi7_closed_form_internal' (alternating _ _ sbiRate_neg (by norm_num)) xinf τ

theorem sbi7_r_pos : ∀ i, 0 < sbi7_r i := by
  intro i
  fin_cases i <;> simp [sbi7_r]


theorem sbc6_table (u : ℝ) (h0 : -1 / 6 ≤ u) (h1 : u ≤ 1) :
    neighbors .sbc sbc6_r (fun i => sbc6_lim i + u * sbc6_v i) =
      ![{0}, {0, 1, 2}, {0, 1, 2, 3}, {2, 3, 4, 5}, {3, 4, 5}, {5}] := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbc6_r, sbc6_lim, sbc6_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

theorem sbc6_step (u : ℝ) (h0 : -1 / 6 ≤ u) (h1 : u ≤ 1) :
    step .sbc sbc6_r (fun i => sbc6_lim i + u * sbc6_v i) =
      fun i => sbc6_lim i + (-1 / 6 * u) * sbc6_v i := by
  funext i
  rw [step_apply, sbc6_table u h0 h1]
  fin_cases i <;> simp [Finset.sum_insert, sbc6_lim, sbc6_v] <;> ring

/-- §4: the closed form. -/
theorem sbc6_closed_form_internal (t : ℕ) :
    traj .sbc sbc6_r sbc6_x0 t = fun i => sbc6_lim i + (-1 / 6 : ℝ) ^ t * sbc6_v i := by
  induction t with
  | zero =>
    funext i
    fin_cases i <;> simp [traj, sbc6_x0, sbc6_lim, sbc6_v] <;> norm_num
  | succ t ih =>
    have h : traj .sbc sbc6_r sbc6_x0 (t + 1) = step .sbc sbc6_r (traj .sbc sbc6_r sbc6_x0 t) := by
      simp only [traj]
      exact Function.iterate_succ_apply' _ _ _
    obtain ⟨h0, h1⟩ := pow_bounds t
    rw [h, ih, sbc6_step _ h0 h1]
    funext i; rw [pow_succ]; ring

/-- §4: the neighbourhood table, the same at every `t`. -/
theorem sbc6_neighbors_internal (t : ℕ) :
    neighbors .sbc sbc6_r (traj .sbc sbc6_r sbc6_x0 t) =
      ![{0}, {0, 1, 2}, {0, 1, 2, 3}, {2, 3, 4, 5}, {3, 4, 5}, {5}] := by
  obtain ⟨h0, h1⟩ := pow_bounds t
  rw [sbc6_closed_form_internal, sbc6_table _ h0 h1]

theorem sbc6_closed_form_internal' (t : ℕ) :
    traj .sbc sbc6_r sbc6_x0 t = fun i => sbc6_lim i + (-1 / 6 : ℝ) ^ t * 1 * sbc6_v i := by
  rw [sbc6_closed_form_internal]; funext i; ring

theorem sbc6_r_pos : ∀ i, 0 < sbc6_r i := by
  intro i
  fin_cases i <;> simp [sbc6_r]





theorem sbi7b_table (w : ℝ) (hw0 : (1 - Real.goldenRatio) / 4 ≤ w) (hw1 : w ≤ 1) :
    neighbors .sbi sbi7b_r (fun i => sbi7b_lim i + w * sbi_v i) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, {2, 3, 4}, {2, 3, 4, 5}, {3, 4, 5, 6}, {6}] := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hsq := Real.goldenRatio_sq
  have hφ0 : 0 ≤ Real.goldenRatio := by linarith
  have hm0 := mul_le_mul_of_nonneg_right hw0 hφ0
  have hm1 := mul_le_mul_of_nonneg_right hw1 hφ0
  have hp0 : -1 / 4 ≤ w * Real.goldenRatio := by nlinarith
  have hp1 : w * Real.goldenRatio ≤ 2 := by nlinarith
  funext i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [neighbors, Model.bound, sbi7b_r, sbi7b_lim, sbi_v, abs_le] <;>
    (try constructor) <;> (try intro) <;> linarith

theorem sbi7b_step (w : ℝ) (hw0 : (1 - Real.goldenRatio) / 4 ≤ w) (hw1 : w ≤ 1) :
    step .sbi sbi7b_r (fun i => sbi7b_lim i + w * sbi_v i) =
      fun i => sbi7b_lim i + ((1 - Real.goldenRatio) / 4 * w) * sbi_v i := by
  have hsq := Real.goldenRatio_sq
  funext i
  rw [step_apply, sbi7b_table w hw0 hw1]
  fin_cases i
  · simp [sbi7b_lim, sbi_v]
  · simp [Finset.sum_insert, sbi7b_lim, sbi_v]; ring
  · simp [Finset.sum_insert, sbi7b_lim, sbi_v]; linear_combination (-w / 4) * hsq
  · simp [Finset.sum_insert, sbi7b_lim, sbi_v]; ring
  · simp [Finset.sum_insert, sbi7b_lim, sbi_v]; linear_combination (w / 4) * hsq
  · simp [Finset.sum_insert, sbi7b_lim, sbi_v]; ring
  · simp [sbi7b_lim, sbi_v]

/-- §5: the closed form. -/
theorem sbi7b_closed_form_internal (t : ℕ) :
    traj .sbi sbi7b_r sbi7b_x0 t = fun i => sbi7b_lim i + sbiRate ^ t * sbi_v i := by
  induction t with
  | zero =>
    funext i
    fin_cases i <;> simp [traj, sbi7b_x0, sbi7b_lim, sbi_v] <;> ring
  | succ t ih =>
    have h : traj .sbi sbi7b_r sbi7b_x0 (t + 1) =
        step .sbi sbi7b_r (traj .sbi sbi7b_r sbi7b_x0 t) := by
      simp only [traj]
      exact Function.iterate_succ_apply' _ _ _
    obtain ⟨h0, h1⟩ := sbiRate_pow_bounds t
    rw [h, ih, sbi7b_step _ h0 h1]
    funext i; rw [pow_succ, sbiRate_eq]; ring

/-- §5: the neighbourhood table, the same at every `t`. -/
theorem sbi7b_neighbors_internal (t : ℕ) :
    neighbors .sbi sbi7b_r (traj .sbi sbi7b_r sbi7b_x0 t) =
      ![{0}, {0, 1, 2, 3}, {1, 2, 3, 4}, {2, 3, 4}, {2, 3, 4, 5}, {3, 4, 5, 6}, {6}] := by
  obtain ⟨h0, h1⟩ := sbiRate_pow_bounds t
  rw [sbi7b_closed_form_internal, sbi7b_table _ h0 h1]

theorem sbi7b_closed_form_internal' (t : ℕ) :
    traj .sbi sbi7b_r sbi7b_x0 t = fun i => sbi7b_lim i + sbiRate ^ t * 1 * sbi_v i := by
  rw [sbi7b_closed_form_internal]; funext i; ring

theorem sbi7b_r_pos : ∀ i, 0 < sbi7b_r i := by
  intro i
  fin_cases i <;> simp [sbi7b_r]





theorem not_conjecture22_sbc_internal : ¬ Conjecture22For .sbc := by
  intro h
  obtain ⟨τ, hτ⟩ := h 7 sbc7_r sbc7_x0 sbc7_r_pos
  obtain ⟨t, ht, hne⟩ := sbc7_digraph_not_eventually_constant_internal τ
  exact hne (hτ t ht)

/-- Conjecture 2.3 fails for SBC. -/
theorem not_conjecture23_sbc_internal : ¬ Conjecture23For .sbc := by
  intro h
  obtain ⟨τ, hf | ⟨xinf, hps⟩⟩ := h 7 sbc7_r sbc7_x0 sbc7_r_pos
  · exact sbc7_not_fixedFrom τ hf
  · exact sbc7_not_pseudoStableAfter xinf τ hps

theorem not_conjecture22_sbi_internal : ¬ Conjecture22For .sbi := by
  intro h
  obtain ⟨τ, hτ⟩ := h 7 sbi7_r sbi7_x0 sbi7_r_pos
  obtain ⟨t, ht, hne⟩ := sbi7_digraph_not_eventually_constant_internal τ
  exact hne (hτ t ht)

theorem not_conjecture23_sbi_internal : ¬ Conjecture23For .sbi := by
  intro h
  obtain ⟨τ, hf | ⟨xinf, hps⟩⟩ := h 7 sbi7_r sbi7_x0 sbi7_r_pos
  · exact sbi7_not_fixedFrom τ hf
  · exact sbi7_not_pseudoStableAfter xinf τ hps

theorem not_theorem64iv_sbc_internal : ¬ Theorem64ivFor .sbc := by
  intro h
  have hq : (-1 / 6 : ℝ) < 0 := by norm_num
  have ha : Tendsto (fun t : ℕ => (-1 / 6 : ℝ) ^ t * 1) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |(-1 / 6 : ℝ)| < 1 by rw [abs_of_neg hq]; norm_num)
  obtain ⟨t₂, -, hf | ⟨xinf, hps⟩⟩ := h 6 sbc6_r sbc6_x0 sbc6_r_pos 0
    (fun t _ => by simp only [proximityDigraph, sbc6_neighbors_internal])
  · exact not_fixedFrom_of_closed_form _ _ sbc6_v _ sbc6_closed_form_internal'
      (alternating _ _ hq one_ne_zero) 1 (by simp [sbc6_v]) t₂ hf
  · exact not_pseudoStable_of_closed_form _ _ sbc6_v _ ha sbc6_closed_form_internal'
      (alternating _ _ hq one_ne_zero) xinf t₂ hps

theorem not_theorem64iv_sbi_internal : ¬ Theorem64ivFor .sbi := by
  intro h
  have ha : Tendsto (fun t : ℕ => sbiRate ^ t * 1) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_abs_lt_one sbiRate_abs_lt_one
  obtain ⟨t₂, -, hf | ⟨xinf, hps⟩⟩ := h 7 sbi7b_r sbi7b_x0 sbi7b_r_pos 0
    (fun t _ => by simp only [proximityDigraph, sbi7b_neighbors_internal])
  · exact not_fixedFrom_of_closed_form _ _ sbi_v _ sbi7b_closed_form_internal'
      (alternating _ _ sbiRate_neg one_ne_zero) 1 (by simp [sbi_v]) t₂ hf
  · exact not_pseudoStable_of_closed_form _ _ sbi_v _ ha sbi7b_closed_form_internal'
      (alternating _ _ sbiRate_neg one_ne_zero) xinf t₂ hps

end HK

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03229.main :=
  ⟨HK.not_conjecture22_sbc_internal, HK.not_conjecture22_sbi_internal,
    HK.not_conjecture23_sbc_internal, HK.not_conjecture23_sbi_internal,
    HK.not_theorem64iv_sbc_internal, HK.not_theorem64iv_sbi_internal⟩
