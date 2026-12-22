import OMAStatements.S_mse_1264972
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mse_1264972_R3

open Filter
open scoped BigOperators Topology

/-- Positive square discriminant: the limit is a specified finite rational sum. -/
def H1 : Prop :=
  ∀ a b k : ℕ, 0 < a → 0 < b → 0 < k →
    (a : ℤ) ^ 2 - (b : ℤ) = (k : ℤ) ^ 2 →
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2 + 2 * (a : ℝ) * (n : ℝ) + (b : ℝ)))
      (↑((1 / (2 * (k : ℚ))) *
        (∑ i ∈ Finset.range (2 * k), (1 : ℚ) / ((i : ℚ) + a - k))) : ℝ)

/-- Zero discriminant: the shifted Basel sum is irrational. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → Irrational (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + a) ^ 2)

/-- Nonzero discriminant other than a positive square: the completed-square sum is irrational. -/
def H3 : Prop :=
  ∀ (a : ℕ) (d : ℤ), 0 < a → d < (a : ℤ) ^ 2 → d ≠ 0 →
    (∀ k : ℕ, 0 < k → d ≠ (k : ℤ) ^ 2) →
    Irrational (∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + a) ^ 2 - (d : ℝ)))

section

private theorem block_limit {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range m, f (N + i)) atTop (𝓝 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : Tendsto (fun N : ℕ => f (N + m)) atTop (𝓝 0) :=
      hf.comp (tendsto_atTop_mono (fun N => Nat.le_add_right N m) tendsto_id)
    simpa only [Finset.sum_range_succ, add_zero] using ih.add hm

private theorem block_telescope {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (m : ℕ)
    (hn : ∀ n, 0 ≤ f n - f (n + m)) :
    HasSum (fun n : ℕ => f n - f (n + m)) (∑ i ∈ Finset.range m, f i) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg hn _).2
  have hN (N : ℕ) :
      (∑ n ∈ Finset.range N, (f n - f (n + m))) =
        (∑ i ∈ Finset.range m, f i) - (∑ i ∈ Finset.range m, f (N + i)) := by
    have hshift : (∑ i ∈ Finset.range N, f (i + m)) =
        (∑ i ∈ Finset.range (m + N), f i) - (∑ i ∈ Finset.range m, f i) := by
      simpa only [Nat.add_comm m] using (Finset.sum_range_add_sub_sum_range f m N).symm
    rw [Finset.sum_sub_distrib, hshift, ← Finset.sum_range_add_sub_sum_range f N m,
      Nat.add_comm m N]
    abel
  have hconst : Tendsto (fun _ : ℕ => ∑ i ∈ Finset.range m, f i) atTop
      (𝓝 (∑ i ∈ Finset.range m, f i)) := tendsto_const_nhds
  have hlim := hconst.sub (block_limit hf m)
  rw [sub_zero] at hlim
  exact hlim.congr (fun N => (hN N).symm)

end

/-- Partial fractions and finite-block telescoping prove the square case. -/
theorem square_case : H1 := by
  intro a b k ha hb hk hd
  have hdR : (a : ℝ) ^ 2 - (b : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hd
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hka : (k : ℝ) < a := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0 : ℝ) ≤ (k : ℝ) + a by positivity)]
  let f (n : ℕ) : ℝ := 1 / ((n : ℝ) + a - k)
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + ((a : ℝ) - k)) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) ≤ (n : ℝ) + ((a : ℝ) - k) by linarith)
      tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop (𝓝 0) := by
    have h := htop.inv_tendsto_atTop
    change Tendsto (fun n : ℕ => ((n : ℝ) + ((a : ℝ) - k))⁻¹) atTop (𝓝 0) at h
    simpa only [f, one_div, add_sub_assoc] using h
  have hpos (n : ℕ) : (0 : ℝ) < (n : ℝ) + a - k := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hn (n : ℕ) : 0 ≤ f n - f (n + 2 * k) := by
    apply sub_nonneg.mpr
    dsimp only [f]
    apply one_div_le_one_div_of_le (hpos n)
    push_cast
    linarith
  have hp (n : ℕ) :
      (1 : ℝ) / ((n : ℝ) ^ 2 + 2 * (a : ℝ) * (n : ℝ) + (b : ℝ)) =
        (1 / (2 * (k : ℝ))) * (f n - f (n + 2 * k)) := by
    have hden : (n : ℝ) ^ 2 + 2 * (a : ℝ) * (n : ℝ) + (b : ℝ) =
        ((n : ℝ) + a - k) * ((n : ℝ) + a + k) := by linarith only [hdR]
    have hp' : (0 : ℝ) < (n : ℝ) + a + k := by positivity
    rw [hden]
    dsimp only [f]
    push_cast
    rw [show (n : ℝ) + 2 * (k : ℝ) + a - k = (n : ℝ) + a + k by ring]
    field_simp [ne_of_gt (hpos n), ne_of_gt hp', ne_of_gt hkR] <;> ring
  push_cast
  simp only [hp]
  exact (block_telescope hf (2 * k) hn).mul_left _

/-- The three discriminant cases are disjoint and exhaust all positive pairs. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_1264972.main := by
  intro h1 h2 h3 a b ha hb
  constructor
  · intro hs
    rcases hs with ⟨q, hq⟩
    by_contra hsq
    let d : ℤ := (a : ℤ) ^ 2 - (b : ℤ)
    have hdR : (d : ℝ) = (a : ℝ) ^ 2 - (b : ℝ) := by push_cast [d]; rfl
    have hq' : HasSum (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + a) ^ 2 - (d : ℝ))) (q : ℝ) := by
      convert hq using 1
      funext n
      rw [hdR]
      congr 1
      ring
    by_cases hd : d = 0
    · have heq : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + a) ^ 2) = (q : ℝ) := by
        simpa only [hd, Int.cast_zero, sub_zero] using hq'.tsum_eq
      exact h2 a ha ⟨q, heq.symm⟩
    · have hlt : d < (a : ℤ) ^ 2 := by
        have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
        dsimp [d]
        linarith
      exact h3 a d ha hlt hd (fun k hk he => hsq ⟨k, hk, he⟩) ⟨q, hq'.tsum_eq.symm⟩
  · rintro ⟨k, hk, hd⟩
    exact ⟨_, h1 a b k ha hb hk hd⟩

end OMA.R_mse_1264972_R3
