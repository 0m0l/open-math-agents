import OMAReductions.R_mo_515540_R1
import Mathlib

-- Classical Fejer-kernel estimate for the reduction by @mwiederrecht (PR137539).
-- Credit: @bouchetcyril-commits

namespace FejerBridge

lemma cos_second (t a : ℝ) :
    Real.cos ((t + 2) * a) + Real.cos (t * a) =
      2 * Real.cos ((t + 1) * a) * Real.cos a := by
  rw [show (t + 2) * a = (t + 1) * a + a by ring,
    show t * a = (t + 1) * a - a by ring,
    Real.cos_add, Real.cos_sub]
  ring

lemma dirichlet_mul (N : ℕ) (a : ℝ) :
    (1 - Real.cos a) *
        (1 + 2 * ∑ h ∈ Finset.range N, Real.cos (((h : ℝ) + 1) * a)) =
      Real.cos ((N : ℝ) * a) - Real.cos (((N : ℝ) + 1) * a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    nlinarith [cos_second (N : ℝ) a]

noncomputable def weighted (N : ℕ) (a : ℝ) : ℝ :=
  (N : ℝ) + 1 + 2 * ∑ h ∈ Finset.range N,
    ((N : ℝ) - (h : ℝ)) * Real.cos (((h : ℝ) + 1) * a)

lemma weighted_succ (N : ℕ) (a : ℝ) :
    weighted (N + 1) a = weighted N a +
      (1 + 2 * ∑ h ∈ Finset.range (N + 1), Real.cos (((h : ℝ) + 1) * a)) := by
  simp only [weighted, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  have hsum :
      (∑ h ∈ Finset.range N, ((N : ℝ) + 1 - (h : ℝ)) *
        Real.cos (((h : ℝ) + 1) * a)) =
      (∑ h ∈ Finset.range N, ((N : ℝ) - (h : ℝ)) *
        Real.cos (((h : ℝ) + 1) * a)) +
      ∑ h ∈ Finset.range N, Real.cos (((h : ℝ) + 1) * a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    ring
  rw [hsum]
  ring

lemma weighted_mul (N : ℕ) (a : ℝ) :
    (1 - Real.cos a) * weighted N a =
      1 - Real.cos (((N : ℝ) + 1) * a) := by
  induction N with
  | zero => simp [weighted]
  | succ N ih =>
    rw [weighted_succ, mul_add, ih, dirichlet_mul]
    push_cast
    ring

end FejerBridge




namespace FejerBridge

/-- The chord bound for sine, reflected across the midpoint of the unit interval. -/
lemma sin_lower (q y : ℝ) (hq' : 1 ≤ q)
    (hylo : 1 / (2 * q) ≤ y) (hyhi : y ≤ 1 - 1 / (2 * q)) :
    1 / q ≤ Real.sin (Real.pi * y) := by
  have hq : 0 < q := by linarith
  have lower (z : ℝ) (hz : 1 / (2 * q) ≤ z) (hz' : z ≤ 1 / 2) :
      1 / q ≤ Real.sin (Real.pi * z) := by
    have hz0 : 0 ≤ z := le_trans (by positivity) hz
    have hs := Real.mul_le_sin
      (x := Real.pi * z) (by positivity) (by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * z) = 2 * z := by field_simp
    rw [he] at hs
    apply le_trans _ hs
    apply (div_le_iff₀ hq).2
    have h := (div_le_iff₀ (show 0 < 2 * q by positivity)).1 hz
    nlinarith
  by_cases hy : y ≤ 1 / 2
  · exact lower y hylo hy
  · have hs := lower (1 - y) (by linarith) (by linarith)
    have he : Real.pi * (1 - y) = Real.pi - Real.pi * y := by ring
    simpa only [he, Real.sin_pi_sub] using hs

end FejerBridge


namespace FejerBridge

lemma sum_Icc_one (N : ℕ) (f : ℕ → ℝ) :
    (∑ h ∈ Finset.Icc 1 N, f h) = ∑ h ∈ Finset.range N, f (h + 1) := by
  symm
  refine Finset.sum_bij (fun h _ => h + 1) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_range] at hh
    simp only [Finset.mem_Icc]
    omega
  · intro i hi j hj hij
    omega
  · intro h hh
    simp only [Finset.mem_Icc] at hh
    refine ⟨h - 1, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · omega
  · intro h hh
    rfl

noncomputable def kernel (N : ℕ) (a : ℝ) : ℝ :=
  1 + 2 * ∑ h ∈ Finset.Icc 1 N,
    (1 - (h : ℝ) / ((N : ℝ) + 1)) * Real.cos ((h : ℝ) * a)

lemma kernel_mul (N : ℕ) (a : ℝ) :
    kernel N a * ((N : ℝ) + 1) = weighted N a := by
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [kernel, sum_Icc_one]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ = (N : ℝ) + 1 + 2 * ∑ h ∈ Finset.range N,
        ((1 - ((h : ℝ) + 1) / ((N : ℝ) + 1)) *
          Real.cos (((h : ℝ) + 1) * a) * ((N : ℝ) + 1)) := by
      rw [← Finset.sum_mul]
      ring
    _ = weighted N a := by
      unfold weighted
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro h hh
      field_simp
      ring

lemma kernel_identity (N : ℕ) (a : ℝ) :
    (1 - Real.cos a) * ((N : ℝ) + 1) * kernel N a =
      1 - Real.cos (((N : ℝ) + 1) * a) := by
  calc
    _ = (1 - Real.cos a) * (kernel N a * ((N : ℝ) + 1)) := by ring
    _ = _ := by rw [kernel_mul, weighted_mul]

lemma kernel_off_peak (q : ℕ) (hq : 3 ≤ q) (y : ℝ)
    (hylo : 1 / (2 * (q : ℝ)) ≤ y)
    (hyhi : y ≤ 1 - 1 / (2 * (q : ℝ))) :
    kernel (2 * q ^ 2) (2 * Real.pi * y) < 1 / 2 := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqp : (0 : ℝ) < q := by linarith
  have hs := sin_lower (q : ℝ) y hqr hylo hyhi
  have hsp : 0 < Real.sin (Real.pi * y) := lt_of_lt_of_le (by positivity) hs
  have hqs : 1 ≤ (q : ℝ) * Real.sin (Real.pi * y) := by
    have h := (div_le_iff₀ hqp).mp hs
    nlinarith
  have hsq : 1 ≤ (q : ℝ)^2 * Real.sin (Real.pi * y)^2 := by
    nlinarith [sq_nonneg ((q : ℝ) * Real.sin (Real.pi * y) - 1)]
  have hcos : 1 - Real.cos (2 * Real.pi * y) =
      2 * Real.sin (Real.pi * y)^2 := by
    rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * y)]
  have hlarge : 4 < (1 - Real.cos (2 * Real.pi * y)) *
      (((2 * q ^ 2 : ℕ) : ℝ) + 1) := by
    rw [hcos]
    push_cast
    nlinarith [sq_pos_of_pos hsp]
  have hid := kernel_identity (2 * q^2) (2 * Real.pi * y)
  have hle : (1 - Real.cos (2 * Real.pi * y)) *
      (((2 * q^2 : ℕ) : ℝ) + 1) * kernel (2 * q^2) (2 * Real.pi * y) ≤ 2 := by
    rw [hid]
    linarith [Real.neg_one_le_cos ((((2 * q^2 : ℕ) : ℝ) + 1) * (2 * Real.pi * y))]
  by_contra hn
  have hhalf : (1 : ℝ) / 2 ≤ kernel (2 * q^2) (2 * Real.pi * y) := le_of_not_gt hn
  have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤
      (1 - Real.cos (2 * Real.pi * y)) * (((2 * q^2 : ℕ) : ℝ) + 1) by linarith)
  linarith

lemma kernel_fract (N : ℕ) (x c : ℝ) :
    kernel N (2 * Real.pi * (x + c)) =
      kernel N (2 * Real.pi * (Int.fract x + c)) := by
  unfold kernel
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  congr 1
  have heq : (h : ℝ) * (2 * Real.pi * (x + c)) =
      (h : ℝ) * (2 * Real.pi * (Int.fract x + c)) +
        (((h : ℤ) * Int.floor x : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_natCast]
    ring
  rw [heq, Real.cos_add_int_mul_two_pi]

end FejerBridge

theorem OMA.solution : OMA.R_mo_515540_R1.H1 := by
  intro q hq x hx
  have hqp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hylo : 1 / (2 * (q : ℝ)) ≤ Int.fract x + 1 / (2 * (q : ℝ)) := by
    linarith [Int.fract_nonneg x]
  have hyhi : Int.fract x + 1 / (2 * (q : ℝ)) ≤ 1 - 1 / (2 * (q : ℝ)) := by
    have he : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by field_simp
    linarith
  have h := FejerBridge.kernel_off_peak q hq _ hylo hyhi
  rw [← FejerBridge.kernel_fract] at h
  simpa only [FejerBridge.kernel, Nat.cast_add, Nat.cast_one,
    mul_assoc, mul_left_comm, mul_comm] using h
