import OMAReductions.R_Erdos263_erdos_263_parts_i_R5

namespace OMA.R_Erdos263_erdos_263_parts_i_R5_H1_R1

open Filter BoundedLcmSylvester
open scoped Topology

/-- A slowly varying positive integer sequence either freezes or escapes. -/
def H1 : Prop :=
  ∀ z : ℕ → ℤ, (∀ n, 0 < z n) →
    Tendsto (fun n => (z (n+1) : ℝ) / z n) atTop (𝓝 1) →
    (∀ᶠ n in atTop, z (n+1) = z n) ∨ Tendsto z atTop atTop

/-- Exclude escaping orbits of a local second-order integer recurrence.
The difference b n * z n - z (n+1) grows by the factor b n each step. -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n, 0 < b n) →
    Tendsto (fun n => (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    ∀ z : ℕ → ℤ, (∀ n, 0 < z n) → Tendsto z atTop atTop →
    Tendsto (fun n => (z (n+1) : ℝ) / z n) atTop (𝓝 1) →
    (∀ n, (b (n+1) : ℤ) * z (n+1) - z (n+2) =
      b n * ((b n : ℤ) * z n - z (n+1))) → False

theorem H1_proof : H1 := by
  intro z hz h
  apply or_iff_not_imp_left.mpr
  intro hn
  apply tendsto_atTop.2
  intro k
  let K : ℝ := max (k : ℝ) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (1/K) (by positivity)
  have step (n : ℕ) (hn' : N ≤ n) (hk : z n < k) : z (n+1) = z n := by
    have hp : (0 : ℝ) < z n := by exact_mod_cast hz n
    have hl : (z n : ℝ) ≤ K := le_trans (by exact_mod_cast hk.le) (le_max_left _ _)
    have he := hN n hn'
    rw [Real.dist_eq, div_sub_one hp.ne', abs_div, abs_of_pos hp] at he
    have ha := (div_lt_iff₀ hp).mp he
    have hb : |(z (n+1) : ℝ) - z n| < 1 :=
      ha.trans_le ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1/K)).trans
        (by rw [one_div, inv_mul_cancel₀ hK.ne']))
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hb))
  filter_upwards [eventually_ge_atTop N] with n hnn
  by_contra! hk
  apply hn
  filter_upwards [eventually_ge_atTop n] with m hm
  apply step m (hnn.trans hm)
  induction m, hm using Nat.le_induction with
  | base => exact hk
  | succ m hm ih => rwa [step m (hnn.trans hm) ih]

private noncomputable def tail (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / b (n+k)

theorem main : H1 → H2 → OMA.R_Erdos263_erdos_263_parts_i_R5.H1 := by
  intro h1 h2 b hb ha _hlcm
  rintro ⟨r, hr⟩
  have hsumm := NL4.summable_one_div_of_ratio hb ha
  have hratio := NL1.square_ratio_fermat b hb ha
  have hbR (n : ℕ) : (0 : ℝ) < b n := by exact_mod_cast hb n
  have hscaled : Tendsto (fun n : ℕ => (b n : ℝ) * tail b n) atTop (𝓝 1) :=
    scaled_tail_tendsto_one hb hsumm hratio
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hscaled_succ : Tendsto (fun n : ℕ => (b (n + 1) : ℝ) * tail b (n + 1)) atTop (𝓝 1) := by
    simpa only [Function.comp_def] using hscaled.comp hsucc
  have hform : Tendsto (fun n : ℕ =>
      (((b n : ℝ) ^ 2 / (b (n + 1) : ℝ)) * ((b (n + 1) : ℝ) * tail b (n + 1))) /
        ((b n : ℝ) * tail b n)) atTop (𝓝 1) := by
    have hh := (hratio.mul hscaled_succ).div hscaled (by norm_num : (1 : ℝ) ≠ 0)
    change Tendsto (fun n : ℕ =>
      (((b n : ℝ) ^ 2 / (b (n + 1) : ℝ)) * ((b (n + 1) : ℝ) * tail b (n + 1))) /
        ((b n : ℝ) * tail b n)) atTop (𝓝 ((1 : ℝ) * 1 / 1)) at hh
    simpa using hh
  have hnext : Tendsto (fun n : ℕ => (b n : ℝ) * tail b (n + 1) / tail b n) atTop (𝓝 1) := by
    apply hform.congr'
    apply Filter.Eventually.of_forall
    intro n
    have hb0 : (b n : ℝ) ≠ 0 := (hbR n).ne'
    have hb1 : (b (n + 1) : ℝ) ≠ 0 := (hbR (n + 1)).ne'
    have ht : tail b n ≠ 0 := (tail_pos hb hsumm n).ne'
    field_simp
  let D (n : ℕ) : ℤ := r.den * ∏ i ∈ Finset.range n, (b i : ℤ)
  have hd (n : ℕ) : D (n+1) = D n * b n := by
    simp only [D, Finset.prod_range_succ, mul_assoc]
  have dp (n : ℕ) : (0 : ℝ) < D n := by
    induction n with
    | zero => simpa [D] using (show (0 : ℝ) < r.den by exact_mod_cast r.pos)
    | succ n ih => rw [hd, Int.cast_mul, Int.cast_natCast]; exact mul_pos ih (hbR n)
  have ident (n : ℕ) : (D (n+1) : ℝ) * tail b (n+1) =
      (b n : ℝ) * ((D n : ℝ) * tail b n) - D n := by
    have ht : tail b n = 1 / (b n : ℝ) + tail b (n+1) := tail_split hsumm n
    rw [hd, Int.cast_mul, Int.cast_natCast, ht]
    field_simp [(hbR n).ne']
    <;> ring
  have hint (n : ℕ) : ∃ t : ℤ, (t : ℝ) = (D n : ℝ) * tail b n := by
    induction n with
    | zero =>
      refine ⟨r.num, ?_⟩
      have ht : tail b 0 = (r : ℝ) := by simpa [tail] using hr.symm
      rw [ht]
      simp only [D, Finset.range_zero, Finset.prod_empty, mul_one, Int.cast_natCast]
      rw [Rat.cast_def]
      field_simp [show (r.den : ℝ) ≠ 0 by exact_mod_cast r.pos.ne']
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨b n * t - D n, ?_⟩
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ht, ident]
  choose z hz using hint
  have zp (n : ℕ) : 0 < z n := by
    have hp : (0 : ℝ) < z n := by rw [hz]; exact mul_pos (dp n) (tail_pos hb hsumm n)
    exact_mod_cast hp
  have zr (n : ℕ) : (b n : ℤ) * z n - z (n+1) = D n := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hz, hz, ident]
    ring
  have lim : Tendsto (fun n => (z (n+1) : ℝ) / z n) atTop (𝓝 1) := by
    apply hnext.congr'
    filter_upwards with n
    rw [hz, hz, hd, Int.cast_mul, Int.cast_natCast]
    have ht : tail b n ≠ 0 := (tail_pos hb hsumm n).ne'
    field_simp [(dp n).ne']
  have recu (n : ℕ) : (b (n+1) : ℤ) * z (n+1) - z (n+2) =
      b n * ((b n : ℤ) * z n - z (n+1)) := by
    rw [zr (n+1), zr, hd, mul_comm]
  rcases h1 z zp lim with he | he
  · apply NL3.fermat_sylvester_exclusion b hb ha
    filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he] with n hn hm
    change z (n+2) = z (n+1) at hm
    have e := recu n
    rw [hm, hn] at e
    have eq : ((b (n+1) : ℤ) + b n) * z n = ((b n : ℤ) * b n + 1) * z n := by
      linear_combination e
    exact_mod_cast mul_right_cancel₀ (zp n).ne' eq
  · exact h2 b hb ha z zp he lim recu

end OMA.R_Erdos263_erdos_263_parts_i_R5_H1_R1
