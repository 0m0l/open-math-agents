import OMAReductions.R_wpc_lang_trotter_conjecture_R1
import Mathlib

-- Reduction wpc-lang-trotter-conjecture.R1.H1.R1 of step wpc-lang-trotter-conjecture.R1.H1
-- Credit: @kumagi

/-!
# A local recurrence and a Cesàro estimate for trace zero

Above an open-image level, a new prime p should contribute the factor
p²/(p²−1) since GL₂(F_p) has p²(p−1) trace-zero elements. Increasing
the powers of primes already present should leave the normalized density
unchanged. The first hypothesis isolates this finite-level assertion and
positivity. No convergence of the densities is assumed.

The analytic input compares a running mean with the finite density at
floor(x). The proof below obtains convergence from a telescoping upper
bound, and removes the averaging by comparing windows [x,u²x] with their
endpoints. This uses monotonicity of the underlying count only on a tail.
-/

namespace OMA.R_wpc_lang_trotter_conjecture_R1_H1_R1

open Filter MeasureTheory OMA.S_wpc_lang_trotter_conjecture
open scoped Topology

/-- Eventual local image rule for the factorial tower. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∃ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (a : ℕ), 1 ≤ a ∧ 0 < traceDensity (coordinates a) 0 ∧
      ∀ n ≥ a, traceDensity (coordinates (n+1)) 0 =
        if (n+1).Prime then traceDensity (coordinates n) 0 *
          (((n : ℝ)+1)^2 / (((n : ℝ)+1)^2-1))
        else traceDensity (coordinates n) 0

/-- A smoothed comparison against finite-level data. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
    Tendsto (fun x : ℝ =>
      (∫ t in (1 : ℝ)..x,
        ({v ∈ goodPlacesWithTrace E 0 | (residueSize v : ℝ) ≤ t}.ncard : ℝ) *
          Real.log t / Real.sqrt t) / x -
        (2 / Real.pi) * traceDensity (coordinates ⌊x⌋₊) 0) atTop (𝓝 0)

lemma local_step {x d e : ℝ} (hx : 0 < x) (hd : 0 < d)
    (rule : e = d * ((x+1)^2 / ((x+1)^2-1)) ∨ e = d) :
    d ≤ e ∧ e * ((x+1)+1) / (x+1) ≤ d * (x+1) / x := by
  have pos : 0 < (x+1)^2-1 := by nlinarith
  rcases rule with rfl|rfl
  · constructor
    · exact le_mul_of_one_le_right hd.le ((one_le_div pos).2 (by linarith))
    · apply le_of_eq
      field_simp
      ring
  · refine ⟨le_rfl,?_⟩
    rw [div_le_div_iff₀ (by positivity) hx]
    nlinarith


/-- An increasing sequence whose successive ratios are at most
(n+1)²/(n(n+2)) has a positive finite limit if it starts positive. -/
lemma density_limit (d : ℕ → ℝ) {a : ℕ} (ha : 1 ≤ a) (start : 0 < d a)
    (rule : ∀ n ≥ a, d (n+1) = d n * (((n : ℝ)+1)^2 / (((n : ℝ)+1)^2-1)) ∨
      d (n+1) = d n) :
    ∃ L : ℝ, 0 < L ∧ Tendsto d atTop (𝓝 L) := by
  have pos (n : ℕ) (h : a ≤ n) : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have bounds (n : ℕ) (h : a ≤ n) :
      0 < d n ∧ d n * (n+1 : ℝ) / n ≤ d a * (a+1 : ℝ) / a := by
    induction n, h using Nat.le_induction with
    | base => exact ⟨start, le_rfl⟩
    | succ n h ih =>
      obtain ⟨inc,dec⟩ := local_step (pos n h) ih.1 (rule n h)
      exact ⟨ih.1.trans_le inc, by push_cast; exact dec.trans ih.2⟩
  let f := fun n : ℕ => d (max a n)
  have mono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    unfold f
    by_cases h : a ≤ n
    · rw [max_eq_right h, max_eq_right (by omega : a ≤ n+1)]
      exact (local_step (pos n h) (bounds n h).1 (rule n h)).1
    · rw [max_eq_left (by omega : n ≤ a), max_eq_left (by omega : n+1 ≤ a)]
  have bdd : BddAbove (Set.range f) := by
    refine ⟨d a * (a+1 : ℝ) / a, ?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨hp,bd⟩ := bounds (max a n) (le_max_left _ _)
    apply le_trans _ bd
    rw [le_div_iff₀ (pos _ (le_max_left _ _))]
    unfold f
    nlinarith
  refine ⟨⨆ i, f i, ?_, ?_⟩
  · have : d a ≤ ⨆ i, f i := by simpa [f] using le_ciSup bdd a
    exact start.trans_le this
  · apply (tendsto_atTop_ciSup mono bdd).congr'
    filter_upwards [eventually_ge_atTop a] with n hn
    exact congrArg d (max_eq_right hn)

/-- For ncard counts, a hypothetical infinite sublevel set makes all
later counts zero. This observation avoids assuming local finiteness. -/
lemma tail_count {V : Type*} (S : ℝ → Set V) (inc : Monotone S) :
    ∃ b : ℝ, MonotoneOn (fun t => ((S t).ncard : ℝ)) (Set.Ici b) := by
  by_cases h : ∀ t, (S t).Finite
  · refine ⟨1,?_⟩
    intro x _ y _ hxy
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (inc hxy) (h y))
  · push Not at h
    obtain ⟨b,hb⟩ := h
    have zero (t : ℝ) (ht : t ∈ Set.Ici b) : (S t).ncard = 0 :=
      Set.Infinite.ncard (fun hf => hb (hf.subset (inc ht)))
    refine ⟨b,?_⟩
    intro x hx y hy _
    simp [zero x hx,zero y hy]

lemma window_bound {F : ℝ → ℝ} {b x y u : ℝ}
    (nonneg : ∀ t, 0 ≤ F t) (mono : MonotoneOn F (Set.Ici b))
    (hu : 1 < u) (hb : b ≤ x) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ u^2*x) :
    F x * Real.log x / Real.sqrt x ≤ u * (F y * Real.log y / Real.sqrt y) := by
  have xp : 0 < x := by linarith
  have yp := xp.trans_le hxy
  have up : 0 < u := by linarith
  have h := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq up.le] at h
  have inc : F x * Real.log x ≤ F y * Real.log y :=
    mul_le_mul (mono hb (hb.trans hxy) hxy) (Real.log_le_log xp hxy)
      (Real.log_nonneg hx) (nonneg y)
  rw [← mul_div_assoc,div_le_div_iff₀ (Real.sqrt_pos.2 xp) (Real.sqrt_pos.2 yp)]
  calc
    _ ≤ (F y * Real.log y) * (u * Real.sqrt x) :=
      mul_le_mul inc h (Real.sqrt_nonneg _) (mul_nonneg (nonneg _) (Real.log_nonneg (hx.trans hxy)))
    _ = _ := by ring


/-- The mean on a multiplicative window inherits the Cesàro limit. -/
lemma window_limit {f : ℝ → ℝ} {C u : ℝ} (hC : 0 < C) (hu : 1 < u)
    (avg : Tendsto (fun x => (∫ t in (1 : ℝ)..x, f t) / x) atTop (𝓝 C)) :
    Tendsto (fun x => (∫ t in x..u^2*x, f t) / (u^2*x-x)) atTop (𝓝 C) ∧
    ∀ᶠ x : ℝ in atTop, IntervalIntegrable f volume x (u^2*x) := by
  have up : 0 < u := by linarith
  have diff : 0 < u^2-1 := by nlinarith
  have big : Tendsto (fun x : ℝ => u^2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have good : ∀ᶠ x : ℝ in atTop, IntervalIntegrable f volume 1 x := by
    filter_upwards [avg.eventually (lt_mem_nhds hC)] with x hx
    by_contra h
    change 0 < (∫ t in (1 : ℝ)..x, f t) / x at hx
    rw [intervalIntegral.integral_undef h,zero_div] at hx
    exact lt_irrefl _ hx
  have both := good.and (big.eventually good)
  have integ : ∀ᶠ x : ℝ in atTop, IntervalIntegrable f volume x (u^2*x) := by
    filter_upwards [both] with x hx
    exact hx.1.symm.trans hx.2
  refine ⟨?_,integ⟩
  have ht := (((avg.comp big).const_mul (u^2)).sub avg).div_const (u^2-1)
  rw [show (u^2*C-C)/(u^2-1) = C by field_simp] at ht
  apply ht.congr'
  filter_upwards [good,integ,eventually_gt_atTop (0 : ℝ)] with x h1 h2 hx
  have add := intervalIntegral.integral_add_adjacent_intervals h1 h2
  change (u^2*((∫ t in (1 : ℝ)..u^2*x, f t)/(u^2*x)) -
    (∫ t in (1 : ℝ)..x, f t)/x)/(u^2-1) = _
  rw [← add, show u^2*x-x = (u^2-1)*x by ring]
  field_simp
  ring

lemma window_sandwich {f : ℝ → ℝ} {C u b : ℝ} (hC : 0 < C) (hu : 1 < u)
    (slow : ∀ x y : ℝ, b ≤ x → x ≤ y → y ≤ u^2*x → f x ≤ u*f y)
    (avg : Tendsto (fun x => (∫ t in (1 : ℝ)..x, f t) / x) atTop (𝓝 C)) :
    ∃ w : ℝ → ℝ, Tendsto w atTop (𝓝 C) ∧
      ∀ᶠ x : ℝ in atTop, f x ≤ u*w x ∧ w x ≤ u*f (u^2*x) := by
  obtain ⟨lim,integ⟩ := window_limit hC hu avg
  refine ⟨_,lim,?_⟩
  filter_upwards [integ,eventually_ge_atTop b,eventually_gt_atTop (0 : ℝ)] with x hi hx xp
  have up : 0 < u := by linarith
  have lt : x < u^2*x := by nlinarith [mul_pos (show 0 < u^2-1 by nlinarith) xp]
  have len := sub_pos.mpr lt
  have lo : ∀ t ∈ Set.Icc x (u^2*x), f x / u ≤ f t := by
    intro t ht
    rw [div_le_iff₀ up,mul_comm]
    exact slow x t hx ht.1 ht.2
  have high : ∀ t ∈ Set.Icc x (u^2*x), f t ≤ u*f (u^2*x) := by
    intro t ht
    exact slow t _ (hx.trans ht.1) ht.2 (mul_le_mul_of_nonneg_left ht.1 (sq_nonneg u))
  have l := intervalIntegral.integral_mono_on lt.le intervalIntegrable_const hi lo
  have h := intervalIntegral.integral_mono_on lt.le hi intervalIntegrable_const high
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm (u^2*x-x)] at l h
  constructor
  · rw [mul_comm,← div_le_iff₀ up]
    exact (le_div_iff₀ len).mpr l
  · exact (div_le_iff₀ len).mpr h


lemma choose_dilation {a b : ℝ} (lt : a < b) : ∃ u : ℝ, 1 < u ∧ u*a < b := by
  have cont : Tendsto (fun u : ℝ => u*a) (𝓝[>] 1) (𝓝 (1*a)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const a)
  rw [one_mul] at cont
  exact (Eventually.and (show ∀ᶠ u : ℝ in 𝓝[>] 1, 1 < u from self_mem_nhdsWithin)
    (cont.eventually (gt_mem_nhds lt))).exists

/-- A one-sided Tauberian argument. For nonnegative, eventually increasing
F, the normalized count F(x) log(x) / √x cannot fall rapidly. -/
lemma sharp_of_mean (F : ℝ → ℝ) (nonneg : ∀ t, 0 ≤ F t) {b C : ℝ}
    (mono : MonotoneOn F (Set.Ici b)) (hC : 0 < C)
    (avg : Tendsto (fun x => (∫ t in (1 : ℝ)..x, F t * Real.log t / Real.sqrt t) / x)
      atTop (𝓝 C)) :
    Tendsto (fun x => F x * Real.log x / Real.sqrt x) atTop (𝓝 C) := by
  let f := fun x => F x * Real.log x / Real.sqrt x
  have slow (u : ℝ) (hu : 1 < u) (x y : ℝ) (hx : max b 1 ≤ x)
      (le : x ≤ y) (cap : y ≤ u^2*x) : f x ≤ u*f y :=
    window_bound nonneg mono hu (le_of_max_le_left hx) (le_of_max_le_right hx) le cap
  apply tendsto_order.mpr
  constructor
  · intro a lt
    obtain ⟨u,hu,ua⟩ := choose_dilation lt
    have up : 0 < u := by linarith
    obtain ⟨w,lim,win⟩ := window_sandwich hC hu (slow u hu) avg
    have big : Tendsto (fun x : ℝ => x/u^2) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    filter_upwards [big.eventually win, big.eventually (lim.eventually (lt_mem_nhds ua))]
      with x hx hw
    have low : u*a < u*f (u^2*(x/u^2)) := lt_of_lt_of_le hw hx.2
    rw [show u^2*(x/u^2) = x by field_simp] at low
    exact lt_of_mul_lt_mul_left low up.le
  · intro a lt
    obtain ⟨u,hu,ua⟩ := choose_dilation lt
    obtain ⟨w,lim,win⟩ := window_sandwich hC hu (slow u hu) avg
    filter_upwards [win,(lim.const_mul u).eventually (gt_mem_nhds ua)] with x hx hw
    exact lt_of_le_of_lt hx.1 hw

theorem main : H1 → H2 → OMA.R_wpc_lang_trotter_conjecture_R1.H1 := by
  intro local_rule comparison E inst noncm _
  obtain ⟨coords,a,ha,start,rule⟩ := local_rule E noncm
  let d (n : ℕ) := traceDensity (coords n) 0
  obtain ⟨L,hL,lim⟩ := density_limit d ha start (by
    intro n hn
    unfold d
    have h := rule n hn
    split at h
    · exact Or.inl h
    · exact Or.inr h)
  let C := 2 / Real.pi * L
  have pos : 0 < C := by unfold C; positivity
  have scaled : Tendsto (fun n : ℕ => 2 / Real.pi * d n) atTop (𝓝 C) :=
    lim.const_mul _
  refine ⟨coords,C,scaled,?_,fun h => (pos.ne' h).elim⟩
  let S := fun t : ℝ => {v ∈ goodPlacesWithTrace E 0 | (residueSize v : ℝ) ≤ t}
  have inc : Monotone S := fun _ _ h _ hv => ⟨hv.1,hv.2.trans h⟩
  obtain ⟨b,mono⟩ := tail_count S inc
  apply sharp_of_mean (fun t => ((S t).ncard : ℝ)) (by intro t; positivity) mono pos
  have density : Tendsto (fun t : ℝ => 2 / Real.pi * d ⌊t⌋₊) atTop (𝓝 C) :=
    scaled.comp tendsto_nat_floor_atTop
  have h := (comparison E noncm coords).add density
  rw [zero_add] at h
  unfold d at h
  simpa only [sub_add_cancel] using h

end OMA.R_wpc_lang_trotter_conjecture_R1_H1_R1
