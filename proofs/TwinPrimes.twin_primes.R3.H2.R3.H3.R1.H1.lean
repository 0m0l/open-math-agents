import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R3_H3_R1

-- Step TwinPrimes.twin_primes.R3.H2.R3.H3.R1.H1: hypothesis H1 of reduction TwinPrimes.twin_primes.R3.H2.R3.H3.R1
-- Credit: @Whiteoak789
-- H1 := let D := fun (a : ℝ) (f : ℝ → ℝ) (x : ℝ) => f (x + a) - f (x - a)   ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →     AntitoneOn (D a (D b (D c (fun x => (max x 0)^2)))) (Set.Ici 0)

namespace OMA.TwinPrimesR3H2R3H3R1H1Proof

theorem hd_sq (x : ℝ) : HasDerivAt (fun y : ℝ => (max y 0)^2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have : (fun y : ℝ => (max y 0)^2) =ᶠ[nhds x] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [max_eq_right (le_of_lt (Set.mem_Iio.mp hy))]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    have h1 : HasDerivWithinAt (fun y : ℝ => (max y 0)^2) (2 * max 0 0) (Set.Iic 0) 0 := by
      have := (hasDerivWithinAt_const (0:ℝ) (Set.Iic (0:ℝ)) (0:ℝ))
      simp only [max_self, mul_zero]
      exact this.congr (fun y hy => by simp [max_eq_right (Set.mem_Iic.mp hy)]) (by simp)
    have h2 : HasDerivWithinAt (fun y : ℝ => (max y 0)^2) (2 * max 0 0) (Set.Ici 0) 0 := by
      have := ((hasDerivAt_pow 2 (0:ℝ)).hasDerivWithinAt (s := Set.Ici 0))
      simp only [max_self, mul_zero]
      refine (this.congr (fun y hy => by simp [max_eq_left (Set.mem_Ici.mp hy)]) (by simp)).congr_deriv ?_
      simp
    have := h1.union h2
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have : (fun y : ℝ => (max y 0)^2) =ᶠ[nhds x] fun y => y^2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [max_eq_left (le_of_lt (Set.mem_Ioi.mp hy))]
    rw [max_eq_left h.le]
    have := (hasDerivAt_pow 2 x).congr_of_eventuallyEq this
    simpa using this

theorem hdD {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (a : ℝ) :
    ∀ x, HasDerivAt (fun x => f (x + a) - f (x - a)) (f' (x + a) - f' (x - a)) x := by
  intro x
  exact ((hf (x + a)).comp_add_const x a).sub ((hf (x - a)).comp_sub_const x a)

theorem ineq (x a b c : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ((max (x + a + b + c) 0 - max (x + a + b - c) 0) - (max (x + a - b + c) 0 - max (x + a - b - c) 0))
    - ((max (x - a + b + c) 0 - max (x - a + b - c) 0) - (max (x - a - b + c) 0 - max (x - a - b - c) 0)) ≤ 0 := by
  rcases le_total (x + a + b + c) 0 with h1 | h1 <;>
  rcases le_total (x + a + b - c) 0 with h2 | h2 <;>
  rcases le_total (x + a - b + c) 0 with h3 | h3 <;>
  rcases le_total (x + a - b - c) 0 with h4 | h4 <;>
  rcases le_total (x - a + b + c) 0 with h5 | h5 <;>
  rcases le_total (x - a + b - c) 0 with h6 | h6 <;>
  rcases le_total (x - a - b + c) 0 with h7 | h7 <;>
  rcases le_total (x - a - b - c) 0 with h8 | h8 <;>
  simp only [max_eq_left, max_eq_right, h1, h2, h3, h4, h5, h6, h7, h8] <;>
  linarith

end OMA.TwinPrimesR3H2R3H3R1H1Proof

open OMA.TwinPrimesR3H2R3H3R1H1Proof in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H3_R1.H1 := by
  show let D := fun (a : ℝ) (f : ℝ → ℝ) (x : ℝ) => f (x + a) - f (x - a)
    ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      AntitoneOn (D a (D b (D c (fun x => (max x 0)^2)))) (Set.Ici 0)
  intro D a b c ha hb hc
  have h3 := hdD (hdD (hdD hd_sq c) b) a
  have hF : ∀ x, HasDerivAt (D a (D b (D c (fun x => (max x 0)^2)))) _ x := h3
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact fun x _ => (hF x).continuousAt.continuousWithinAt
  · exact fun x _ => (hF x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hF x).deriv]
    have := ineq x a b c hx.le ha hb hc
    simp only [add_sub_assoc, add_assoc] at this ⊢
    nlinarith [this]
