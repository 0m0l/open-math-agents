import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

-- Reduction DirichletCharacter.simple_prop_one_hundred.R1.H2.R1.H2.R1 of step DirichletCharacter.simple_prop_one_hundred.R1.H2.R1.H2
-- Credit: @connoranderson

/-!
# A one-sided frequency criterion for almost all zeros to be distinct

The only analytic inputs are mean square upper bounds on triangular frequency
windows. The noncentral estimate is needed only along a fixed progression
chosen for each tolerance. There is no hypothesis locating the zeros within
the strip and no lower bound for positive spacings.
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1_H2_R1

open ZetaZeros Filter Finset MeasureTheory
open scoped Topology
open OMA.R_DirichletCharacter_simple_prop_one_hundred_R1 (finite_window_LFunction)

/-- The triangular window is the difference of two uniform unit intervals.
Its cosine transform is the inner product of two integrated unit vectors. -/
lemma window (a b d : ℝ) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a+t)-(b+u))*d)) =
    (∫ t in (0:ℝ)..1, Real.cos ((a+t)*d)) * (∫ u in (0:ℝ)..1, Real.cos ((b+u)*d)) +
    (∫ t in (0:ℝ)..1, Real.sin ((a+t)*d)) * (∫ u in (0:ℝ)..1, Real.sin ((b+u)*d)) := by
  have aux (t : ℝ) :
      (∫ u in (0:ℝ)..1, Real.cos (((a+t)-(b+u))*d)) =
      Real.cos ((a+t)*d) * (∫ u in (0:ℝ)..1, Real.cos ((b+u)*d)) +
      Real.sin ((a+t)*d) * (∫ u in (0:ℝ)..1, Real.sin ((b+u)*d)) := by
    simp_rw [sub_mul, Real.cos_sub]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] <;> exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [aux]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const] <;> exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma window_pos (r : ℕ) (a : ℕ → ℝ) (d : ℝ) :
    0 ≤ ∑ i ∈ range r, ∑ j ∈ range r,
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a i+t)-(a j+u))*d) := by
  simp_rw [window, sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma window_zero (r : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ range r, ∑ j ∈ range r,
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a i+t)-(a j+u))*0)) = (r:ℝ)^2 := by
  simp [intervalIntegral.integral_const, sq]

lemma reorder {ι : Type*} (s : Finset ι) (r : ℕ) (g : ℕ → ℕ → ι → ι → ℝ) :
    (∑ i ∈ range r, ∑ j ∈ range r, ∑ x ∈ s, ∑ y ∈ s, g i j x y) =
      ∑ x ∈ s, ∑ y ∈ s, ∑ i ∈ range r, ∑ j ∈ range r, g i j x y := by
  calc
    _ = ∑ i ∈ range r, ∑ x ∈ s, ∑ j ∈ range r, ∑ y ∈ s, g i j x y := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x ∈ s, ∑ i ∈ range r, ∑ j ∈ range r, ∑ y ∈ s, g i j x y := sum_comm
    _ = ∑ x ∈ s, ∑ i ∈ range r, ∑ y ∈ s, ∑ j ∈ range r, g i j x y := by
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := by exact sum_congr rfl fun _ _ => sum_comm

lemma diagonal {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ)
    (r : ℕ) (a : ℕ → ℝ) :
    (r:ℝ)^2 * (∑ x ∈ s, (m x : ℝ)^2) ≤
    ∑ i ∈ range r, ∑ j ∈ range r, ∑ x ∈ s, ∑ y ∈ s, (m x : ℝ) * m y *
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a i+t)-(a j+u))*(v x-v y)) := by
  rw [reorder, mul_sum]
  refine sum_le_sum (fun x hx => ?_)
  simp_rw [← mul_sum]
  apply le_trans _ (single_le_sum (fun y _ =>
    mul_nonneg (show 0 ≤ (m x : ℝ) * m y by positivity) (window_pos r a (v x-v y))) hx)
  rw [sub_self,window_zero,sq (m x : ℝ),mul_comm]

lemma tri_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ)
    (hf : ∀ x, Continuous (F x).uncurry) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, ∑ x ∈ s, F x t u) =
       ∑ x ∈ s, ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, F x t u := by
  have inner (t : ℝ) :
      (∫ u in (0:ℝ)..1, ∑ x ∈ s, F x t u) = ∑ x ∈ s, ∫ u in (0:ℝ)..1, F x t u := by
    apply intervalIntegral.integral_finsetSum
    intro x _
    exact ((hf x).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp_rw [inner]
  apply intervalIntegral.integral_finsetSum
  intro x _
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (hf x) 0 1).intervalIntegrable _ _

lemma expand_square {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ) (t : ℝ) :
    (∑ x ∈ s, (m x : ℝ) * Real.cos (t * v x))^2 +
    (∑ x ∈ s, (m x : ℝ) * Real.sin (t * v x))^2 =
    ∑ x ∈ s, ∑ y ∈ s, (m x : ℝ) * m y * Real.cos (t * (v x - v y)) := by
  simp only [sq, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_sub, Real.cos_sub]
  ring

lemma expand_window {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ) (a b : ℝ) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
      (∑ x ∈ s, (m x : ℝ) * Real.cos (((a+t)-(b+u)) * v x))^2 +
      (∑ x ∈ s, (m x : ℝ) * Real.sin (((a+t)-(b+u)) * v x))^2) =
    ∑ x ∈ s, ∑ y ∈ s, (m x : ℝ) * m y *
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, Real.cos (((a+t)-(b+u))*(v x-v y)) := by
  simp_rw [expand_square]
  rw [tri_sum s (fun x t u => ∑ y ∈ s, (m x : ℝ) * m y *
      Real.cos (((a+t)-(b+u))*(v x-v y))) (by intro x; unfold Function.uncurry; fun_prop)]
  refine sum_congr rfl fun x _ => ?_
  rw [tri_sum s (fun y t u => (m x : ℝ) * m y *
      Real.cos (((a+t)-(b+u))*(v x-v y))) (by intro y; unfold Function.uncurry; fun_prop)]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [intervalIntegral.integral_const_mul]

lemma block_upper (r : ℕ) (E : ℕ → ℕ → ℝ) (C B : ℝ) (hB : 0 ≤ B)
    (h0 : ∀ i ∈ range r, E i i ≤ C)
    (h1 : ∀ i ∈ range r, ∀ j ∈ range r, i ≠ j → E i j ≤ B) :
    (∑ i ∈ range r, ∑ j ∈ range r, E i j) ≤ (r:ℝ) * C + (r:ℝ)^2 * B := by
  calc
    _ ≤ ∑ i ∈ range r, ∑ j ∈ range r, ((if j = i then C else 0) + B) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      split
      · subst j; exact (h0 i hi).trans (le_add_of_nonneg_right hB)
      · rw [zero_add]; exact h1 i hi j hj (by tauto)
    _ = ∑ _i ∈ range r, (C + (r:ℝ)*B) := by
      refine sum_congr rfl fun i hi => ?_
      simp [sum_add_distrib, hi]
    _ = _ := by simp; ring

lemma integer_loss {ι : Type*} (s : Finset ι) (m : ι → ℕ) :
    3 * (∑ x ∈ s, (m x : ℝ)) - 2 * s.card ≤ ∑ x ∈ s, (m x : ℝ)^2 := by
  have aux (n : ℕ) : 3 * (n:ℝ) - 2 ≤ (n:ℝ)^2 := by
    rcases show n ≤ 1 ∨ 2 ≤ n by omega with hn|hn
    · have h : (n:ℝ) ≤ 1 := by exact_mod_cast hn
      nlinarith
    · have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
      nlinarith
  have hs := sum_le_sum (s := s) (fun x _ => aux (m x))
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm _ (2:ℝ)] at hs
  exact hs

lemma aggregate {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ) (a : ℕ → ℝ)
    (r : ℕ) (C k : ℝ) (hk : 0 < k) (hr : 0 < (r:ℝ)) (hr' : k*C ≤ (r:ℝ))
    (E : ℕ → ℕ → ℝ)
    (hE : ∀ i j, E i j =
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
        (∑ x ∈ s, (m x : ℝ) * Real.cos (((a i+t)-(a j+u)) * v x))^2 +
        (∑ x ∈ s, (m x : ℝ) * Real.sin (((a i+t)-(a j+u)) * v x))^2)
    (h0 : ∀ i ∈ range r, E i i ≤ C * (∑ x ∈ s, (m x:ℝ)))
    (h1 : ∀ i ∈ range r, ∀ j ∈ range r, i ≠ j →
      E i j ≤ (1 + 1/k) * (∑ x ∈ s, (m x:ℝ))) :
    (k-1) * (∑ x ∈ s, (m x:ℝ)) ≤ k * (s.card:ℝ) := by
  let W := ∑ x ∈ s, (m x:ℝ)
  have hw : 0 ≤ W := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hb := block_upper r E (C * W) ((1 + 1/k) * W) (by positivity) h0 h1
  simp_rw [hE, expand_window] at hb
  have ht := (mul_le_mul_of_nonneg_left (integer_loss s m) (sq_nonneg (r:ℝ))).trans
    ((diagonal s m v r a).trans hb)
  change (r:ℝ)^2 * (3*W - 2*s.card) ≤ _ at ht
  have hc : (r:ℝ)*C ≤ (r:ℝ)^2/k := by
    rw [le_div_iff₀ hk]
    nlinarith [mul_le_mul_of_nonneg_left hr' hr.le]
  have hq := mul_le_mul_of_nonneg_right hc hw
  have hs : 3*W - 2*s.card ≤ (1+2/k)*W := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    refine ht.trans ?_
    calc
      _ = (r:ℝ)*C*W + (r:ℝ)^2*((1+1/k)*W) := by ring
      _ ≤ (r:ℝ)^2/k*W + (r:ℝ)^2*((1+1/k)*W) := by gcongr
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left hs hk.le
  have heq : k * ((1 + 2/k) * W) = (k + 2)*W := by field_simp
  rw [heq] at hh
  change (k-1)*W ≤ k * (s.card:ℝ)
  linarith

/-- Bounded mean square in the central triangle. -/
def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℂ,
      (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2*T) →
      let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
      let v := fun z : ℂ => Real.log T * z.im
      (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
        (∑ z ∈ Z, (m z : ℝ) * Real.cos ((t-u) * v z))^2 +
        (∑ z ∈ Z, (m z : ℝ) * Real.sin ((t-u) * v z))^2)
      ≤ C * (N (DirichletCharacter.LFunction χ) T (2*T) : ℝ)

/-- For each tolerance, a progression of translates on which each fixed
noncentral triangle has mean square asymptotically at most one plus that
tolerance, in units of N. No uniformity in the frequency indices is required. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ i j : ℕ, i ≠ j →
    ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℂ,
      (Z : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2*T) →
      let m := analyticOrderNatAt (DirichletCharacter.LFunction χ)
      let v := fun z : ℂ => Real.log T * z.im
      (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
        (∑ z ∈ Z, (m z : ℝ) * Real.cos (((D*i+t)-(D*j+u)) * v z))^2 +
        (∑ z ∈ Z, (m z : ℝ) * Real.sin (((D*i+t)-(D*j+u)) * v z))^2)
      ≤ (1+ε) * (N (DirichletCharacter.LFunction χ) T (2*T) : ℝ)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1.H2 := by
  intro h0 h1 M _ χ hχ k hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨C,hC,hzero⟩ := h0 M χ hχ
  obtain ⟨D,_,hshift⟩ := h1 M χ hχ (1/(k:ℝ)) (by positivity)
  obtain ⟨r,hr⟩ := exists_nat_gt ((k:ℝ)*C)
  have hr' : 0 < (r:ℝ) := lt_of_le_of_lt (by positivity) hr
  let f := DirichletCharacter.LFunction χ
  let m := analyticOrderNatAt f
  let a (i : ℕ) := D * (i:ℝ)
  let v (T : ℝ) (z : ℂ) := Real.log T * z.im
  let E (T : ℝ) (Z : Finset ℂ) (i j : ℕ) :=
    ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1,
      (∑ z ∈ Z, (m z : ℝ) * Real.cos (((a i+t)-(a j+u)) * v T z))^2 +
      (∑ z ∈ Z, (m z : ℝ) * Real.sin (((a i+t)-(a j+u)) * v T z))^2
  have hall : ∀ᶠ T : ℝ in atTop, ∀ i ∈ range r, ∀ j ∈ range r, i ≠ j →
      ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros f T (2*T) →
        E T Z i j ≤ (1+1/(k:ℝ)) * (N f T (2*T):ℝ) := by
    apply (eventually_all_finset _).mpr
    intro i _
    apply (eventually_all_finset _).mpr
    intro j _
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hne => (hne hij).elim)
    exact (hshift i j hij).mono (fun _ h _ => h)
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop (0:ℝ), hzero, hall] with T hT hcentral hupper
  let Z := (finite_window_LFunction χ hχ hT).toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros f T (2*T) := Set.Finite.coe_toFinset _
  have hW : (∑ z ∈ Z, (m z : ℝ)) = (N f T (2*T) : ℝ) := by
    dsimp only [N, Complex.zeroCountOn, m]
    rw [← hZ, finsum_mem_coe_finset, Nat.cast_sum]
  have hN : Nd f T (2*T) = Z.card := by rw [Nd,← hZ,Set.ncard_coe_finset]
  have hlo (i : ℕ) (_ : i ∈ range r) : E T Z i i ≤ C * (∑ z ∈ Z, (m z : ℝ)) := by
    rw [hW]
    dsimp only [E]
    simp_rw [add_sub_add_left_eq_sub]
    exact hcentral Z hZ
  have hhi (i : ℕ) (hi : i ∈ range r) (j : ℕ) (hj : j ∈ range r) (hne : i ≠ j) :
      E T Z i j ≤ (1+1/(k:ℝ)) * (∑ z ∈ Z, (m z : ℝ)) := by
    rw [hW]
    exact hupper i hi j hj hne Z hZ
  have he := aggregate Z m (v T) a r C k hk' hr' hr.le (E T Z) (fun _ _ => rfl) hlo hhi
  rw [hW,← hN,← Nat.cast_one (R := ℝ),← Nat.cast_sub hk] at he
  exact_mod_cast he

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1_H2_R1
