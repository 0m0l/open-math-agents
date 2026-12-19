import OMAStatements.S_mo_412168
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Proof of `mo-412168`: addition theorem for the order-3 hyperbolic/trigonometric-like series
`t_k(z) = ∑' n, z ^ (3 * n + k) / (3 * n + k)!` (`k = 0, 1, 2`), proved by splitting the
exponential power series modulo 3, scaling by the primitive cube root of unity
`ω = Complex.exp (2 * π * I / 3)`, applying `Complex.exp_add`, and inverting the `3 × 3`
character table of `C_3`.
-/

namespace OMA.P_mo_412168

open Complex

private noncomputable def tFun (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (3 * n + k) / ((3 * n + k).factorial : ℂ)

private lemma hasSum_exp_series_ℂ (z : ℂ) :
    HasSum (fun m : ℕ => z ^ m / (m.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private lemma tFun_hasSum (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ => z ^ (3 * n + k) / ((3 * n + k).factorial : ℂ)) (tFun k z) := by
  have hsum : Summable (fun m : ℕ => z ^ m / (m.factorial : ℂ)) :=
    (hasSum_exp_series_ℂ z).summable
  have hinj : Function.Injective (fun n : ℕ => 3 * n + k) := fun a b hab => by
    dsimp only at hab
    omega
  exact (hsum.comp_injective hinj).hasSum

private lemma sum_range_three_mul (f : ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range (3 * N), f m =
      (∑ n ∈ Finset.range N, f (3 * n)) +
      (∑ n ∈ Finset.range N, f (3 * n + 1)) +
      (∑ n ∈ Finset.range N, f (3 * n + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = (3 * N + 2) + 1 by omega, Finset.sum_range_succ,
      show 3 * N + 2 = (3 * N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    ring

private lemma exp_eq_tFun_sum (z : ℂ) :
    Complex.exp z = tFun 0 z + tFun 1 z + tFun 2 z := by
  have h_tendsto_lhs :
      Filter.Tendsto
        (fun N : ℕ => ∑ m ∈ Finset.range (3 * N), z ^ m / (m.factorial : ℂ))
        Filter.atTop (nhds (Complex.exp z)) := by
    have hmul : Filter.Tendsto (fun N : ℕ => 3 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    exact (hasSum_exp_series_ℂ z).tendsto_sum_nat.comp hmul
  have h_tendsto_rhs :
      Filter.Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range N, z ^ (3 * n + 0) / ((3 * n + 0).factorial : ℂ)) +
          (∑ n ∈ Finset.range N, z ^ (3 * n + 1) / ((3 * n + 1).factorial : ℂ)) +
          (∑ n ∈ Finset.range N, z ^ (3 * n + 2) / ((3 * n + 2).factorial : ℂ)))
        Filter.atTop (nhds (tFun 0 z + tFun 1 z + tFun 2 z)) :=
    ((tFun_hasSum 0 z).tendsto_sum_nat.add (tFun_hasSum 1 z).tendsto_sum_nat).add
      (tFun_hasSum 2 z).tendsto_sum_nat
  have h_eq :
      (fun N : ℕ => ∑ m ∈ Finset.range (3 * N), z ^ m / (m.factorial : ℂ)) =
        (fun N : ℕ =>
          (∑ n ∈ Finset.range N, z ^ (3 * n + 0) / ((3 * n + 0).factorial : ℂ)) +
          (∑ n ∈ Finset.range N, z ^ (3 * n + 1) / ((3 * n + 1).factorial : ℂ)) +
          (∑ n ∈ Finset.range N, z ^ (3 * n + 2) / ((3 * n + 2).factorial : ℂ))) := by
    ext N
    simpa only [Nat.add_zero] using sum_range_three_mul (fun m => z ^ m / (m.factorial : ℂ)) N
  rw [h_eq] at h_tendsto_lhs
  exact tendsto_nhds_unique h_tendsto_lhs h_tendsto_rhs

private lemma tFun_mul_root (k : ℕ) (r z : ℂ) (hr : r ^ 3 = 1) :
    tFun k (r * z) = r ^ k * tFun k z := by
  unfold tFun
  have hterm :
      (fun n : ℕ => (r * z) ^ (3 * n + k) / ((3 * n + k).factorial : ℂ)) =
        (fun n : ℕ => r ^ k * (z ^ (3 * n + k) / ((3 * n + k).factorial : ℂ))) := by
    ext n
    rw [mul_pow, pow_add, pow_mul, hr, one_pow, one_mul]
    ring
  rw [hterm, tsum_mul_left]

end OMA.P_mo_412168

open OMA.S_mo_412168 OMA.P_mo_412168 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_412168.main := by
  intro x y
  dsimp only
  change tFun 0 (x + y) = tFun 0 x * tFun 0 y + tFun 2 x * tFun 1 y + tFun 1 x * tFun 2 y ∧
    tFun 1 (x + y) = tFun 1 x * tFun 0 y + tFun 0 x * tFun 1 y + tFun 2 x * tFun 2 y ∧
    tFun 2 (x + y) = tFun 2 x * tFun 0 y + tFun 1 x * tFun 1 y + tFun 0 x * tFun 2 y
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (↑(3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  have hω_ne_one : ω ≠ 1 := by
    intro h
    have him : ω.im = (1 : ℂ).im := congr_arg Complex.im h
    have hω_im : ω.im = Real.sin (2 * Real.pi / 3) := by
      dsimp [ω]
      rw [show (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im]
    rw [hω_im, Complex.one_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
    rw [hω3, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne_one)
  have hωsq3 : (ω ^ 2) ^ 3 = 1 := by
    calc
      (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3, one_pow]
  have heval1 : ∀ z : ℂ, Complex.exp z = tFun 0 z + tFun 1 z + tFun 2 z :=
    exp_eq_tFun_sum
  have hevalω : ∀ z : ℂ, Complex.exp (ω * z) = tFun 0 z + ω * tFun 1 z + ω ^ 2 * tFun 2 z := by
    intro z
    rw [exp_eq_tFun_sum, tFun_mul_root 0 ω z hω3, tFun_mul_root 1 ω z hω3,
      tFun_mul_root 2 ω z hω3]
    simp
  have hevalω2 : ∀ z : ℂ, Complex.exp (ω ^ 2 * z) =
      tFun 0 z + ω ^ 2 * tFun 1 z + ω * tFun 2 z := by
    intro z
    rw [exp_eq_tFun_sum, tFun_mul_root 0 (ω ^ 2) z hωsq3, tFun_mul_root 1 (ω ^ 2) z hωsq3,
      tFun_mul_root 2 (ω ^ 2) z hωsq3]
    have hω4 : (ω ^ 2) ^ 2 = ω := by
      calc
        (ω ^ 2) ^ 2 = ω * ω ^ 3 := by ring
        _ = ω := by rw [hω3, mul_one]
    simp [hω4]
  have eq0 :
      tFun 0 (x + y) + tFun 1 (x + y) + tFun 2 (x + y) =
        (tFun 0 x + tFun 1 x + tFun 2 x) * (tFun 0 y + tFun 1 y + tFun 2 y) := by
    rw [← heval1 (x + y), ← heval1 x, ← heval1 y, Complex.exp_add]
  have eq1 :
      tFun 0 (x + y) + ω * tFun 1 (x + y) + ω ^ 2 * tFun 2 (x + y) =
        (tFun 0 x + ω * tFun 1 x + ω ^ 2 * tFun 2 x) *
          (tFun 0 y + ω * tFun 1 y + ω ^ 2 * tFun 2 y) := by
    rw [← hevalω (x + y), ← hevalω x, ← hevalω y, mul_add, Complex.exp_add]
  have eq2 :
      tFun 0 (x + y) + ω ^ 2 * tFun 1 (x + y) + ω * tFun 2 (x + y) =
        (tFun 0 x + ω ^ 2 * tFun 1 x + ω * tFun 2 x) *
          (tFun 0 y + ω ^ 2 * tFun 1 y + ω * tFun 2 y) := by
    rw [← hevalω2 (x + y), ← hevalω2 x, ← hevalω2 y, mul_add, Complex.exp_add]
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have hω4 : ω ^ 4 = ω := by
    calc ω ^ 4 = ω * ω ^ 3 := by ring
      _ = ω := by rw [hω3, mul_one]
  have hω5 : ω ^ 5 = ω ^ 2 := by
    calc ω ^ 5 = ω ^ 2 * ω ^ 3 := by ring
      _ = ω ^ 2 := by rw [hω3, mul_one]
  have hω6 : ω ^ 6 = 1 := by
    calc ω ^ 6 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3, one_pow]
  have hω_sq : ω ^ 2 = -ω - 1 := by linear_combination hω2
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ h3
    calc
      3 * tFun 0 (x + y) =
          (tFun 0 (x + y) + tFun 1 (x + y) + tFun 2 (x + y)) +
          (tFun 0 (x + y) + ω * tFun 1 (x + y) + ω ^ 2 * tFun 2 (x + y)) +
          (tFun 0 (x + y) + ω ^ 2 * tFun 1 (x + y) + ω * tFun 2 (x + y)) := by
        ring_nf; simp only [hω_sq]; ring
      _ = (tFun 0 x + tFun 1 x + tFun 2 x) * (tFun 0 y + tFun 1 y + tFun 2 y) +
          (tFun 0 x + ω * tFun 1 x + ω ^ 2 * tFun 2 x) *
            (tFun 0 y + ω * tFun 1 y + ω ^ 2 * tFun 2 y) +
          (tFun 0 x + ω ^ 2 * tFun 1 x + ω * tFun 2 x) *
            (tFun 0 y + ω ^ 2 * tFun 1 y + ω * tFun 2 y) := by
        rw [eq0, eq1, eq2]
      _ = 3 * (tFun 0 x * tFun 0 y + tFun 2 x * tFun 1 y + tFun 1 x * tFun 2 y) := by
        ring_nf; simp only [hω4, hω3]; simp only [hω_sq]; ring
  · apply mul_left_cancel₀ h3
    calc
      3 * tFun 1 (x + y) =
          (tFun 0 (x + y) + tFun 1 (x + y) + tFun 2 (x + y)) +
          ω ^ 2 * (tFun 0 (x + y) + ω * tFun 1 (x + y) + ω ^ 2 * tFun 2 (x + y)) +
          ω * (tFun 0 (x + y) + ω ^ 2 * tFun 1 (x + y) + ω * tFun 2 (x + y)) := by
        ring_nf; simp only [hω4, hω3]; simp only [hω_sq]; ring
      _ = (tFun 0 x + tFun 1 x + tFun 2 x) * (tFun 0 y + tFun 1 y + tFun 2 y) +
          ω ^ 2 * ((tFun 0 x + ω * tFun 1 x + ω ^ 2 * tFun 2 x) *
            (tFun 0 y + ω * tFun 1 y + ω ^ 2 * tFun 2 y)) +
          ω * ((tFun 0 x + ω ^ 2 * tFun 1 x + ω * tFun 2 x) *
            (tFun 0 y + ω ^ 2 * tFun 1 y + ω * tFun 2 y)) := by
        rw [eq0, eq1, eq2]
      _ = 3 * (tFun 1 x * tFun 0 y + tFun 0 x * tFun 1 y + tFun 2 x * tFun 2 y) := by
        ring_nf; simp only [hω6, hω5, hω4, hω3]; simp only [hω_sq]; ring
  · apply mul_left_cancel₀ h3
    calc
      3 * tFun 2 (x + y) =
          (tFun 0 (x + y) + tFun 1 (x + y) + tFun 2 (x + y)) +
          ω * (tFun 0 (x + y) + ω * tFun 1 (x + y) + ω ^ 2 * tFun 2 (x + y)) +
          ω ^ 2 * (tFun 0 (x + y) + ω ^ 2 * tFun 1 (x + y) + ω * tFun 2 (x + y)) := by
        ring_nf; simp only [hω4, hω3]; simp only [hω_sq]; ring
      _ = (tFun 0 x + tFun 1 x + tFun 2 x) * (tFun 0 y + tFun 1 y + tFun 2 y) +
          ω * ((tFun 0 x + ω * tFun 1 x + ω ^ 2 * tFun 2 x) *
            (tFun 0 y + ω * tFun 1 y + ω ^ 2 * tFun 2 y)) +
          ω ^ 2 * ((tFun 0 x + ω ^ 2 * tFun 1 x + ω * tFun 2 x) *
            (tFun 0 y + ω ^ 2 * tFun 1 y + ω * tFun 2 y)) := by
        rw [eq0, eq1, eq2]
      _ = 3 * (tFun 2 x * tFun 0 y + tFun 1 x * tFun 1 y + tFun 0 x * tFun 2 y) := by
        ring_nf; simp only [hω6, hω5, hω4, hω3]; simp only [hω_sq]; ring
